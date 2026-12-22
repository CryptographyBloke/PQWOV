//! T003 multi-process runtime: per-party protocol steps and the wire format.
//!
//! Each trustee runs in its own OS process with its own key share, its own preprocessing
//! randomness and its own Ligero commitment; parties exchange only protocol messages through a hub
//! (authenticated bulletin board + router with configurable one-way latency). A separate auditor
//! process receives only the public bundles and runs `pa::verify_transcript` on them.
//! The per-party steps below are the per-party projections of `pa::run_session` (same functions,
//! same transcript), so single- and multi-process runs are comparable.

use crate::field::FieldRng;
use crate::circuit::{build_dec_circuit_direct, Adder, Circuit, Node};
use crate::field::{Fp, Fx};
use crate::ligero::{self, Committed, ShotProof, Transcript, H};
use crate::ntt::NegacyclicNtt;
use crate::pa::{self, build_witness, gate_order, E3, GateOrder, Layout, PaParams, PublicTranscript, TrusteeStatement};
use crate::rlwe_p::{Ct, KeyShareWitness};
use rand::SeedableRng;
use rand_chacha::ChaCha20Rng;
use serde::{Deserialize, Serialize};
use std::io::{Read, Write};

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Cfg {
    pub n: usize,
    pub a: usize,
    pub lw: u32,
    pub ring_n: usize,
    pub eta: u32,
    pub sklansky: bool,
    pub lig_ell: usize,
    pub lig_t: usize,
    pub public_seed: u64,
    pub tau_mode: String,
    pub rtt_ms: u64,
    /// T004: actively secure preprocessing (mole.rs) instead of the T003 semi-honest OLE
    #[serde(default)]
    pub mal_offline: bool,
    /// repetitions ℓ of the OLE PoKs (0 = default 10: classical; 19 = QROM-strict, spec §24)
    #[serde(default)]
    pub pok_ell: usize,
    /// T005: reproduce the v0.4 preprocessing profile (f64 samplers, ε = 2^-140)
    #[serde(default)]
    pub legacy_v04: bool,
    /// T005: decision MPC over F_p with κ = 5 sacrifice checks per gate (spec §27)
    #[serde(default)]
    pub mpc_fp: bool,
    /// T006: send base-field openings as 8-byte `F_p` values (default off: v0.5 byte format)
    #[serde(default)]
    pub compact_wire: bool,
    /// T006: kernel pacing rate per party connection and direction in Mbit/s (0 = unlimited)
    #[serde(default)]
    pub bw_mbps: u64,
}

impl Cfg {
    /// Field of the decision MPC.
    pub fn mpc_field(&self) -> pa::MpcField {
        if self.mpc_fp {
            pa::MpcField::Base { kappa: 5 }
        } else {
            pa::MpcField::Ext
        }
    }
    pub fn params(&self) -> PaParams {
        PaParams::derive(self.n, self.a, self.lw, self.ring_n, self.eta).expect("parameter set")
    }
    pub fn adder(&self) -> Adder {
        if self.sklansky {
            Adder::Sklansky
        } else {
            Adder::Ripple
        }
    }
}

static COMPACT_OPENINGS: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Select the wire format of MPC openings for this process (T006). Every process of a run sets it
/// from the same `Cfg` before exchanging openings.
pub fn set_wire(cfg: &Cfg) {
    COMPACT_OPENINGS.store(cfg.compact_wire && cfg.mpc_fp, std::sync::atomic::Ordering::SeqCst);
}

/// Wire format of opening vectors. Default: `Vec<Fx>` (the v0.5 bytes). Compact (base-field MPC
/// only): `Vec<Fp>`, 8 instead of 40 bytes per value; a value outside `F_p` cannot be encoded, and a
/// decoded value is in `F_p` by construction (the verifier's base-field check is then implied).
mod openings_wire {
    use super::{Fp, Fx, COMPACT_OPENINGS};
    use serde::{Deserialize, Deserializer, Serialize, Serializer};
    pub fn serialize<S: Serializer>(v: &[Fx], s: S) -> Result<S::Ok, S::Error> {
        if COMPACT_OPENINGS.load(std::sync::atomic::Ordering::SeqCst) {
            let mut out = Vec::with_capacity(v.len());
            for x in v {
                if x.0[1..].iter().any(|y| *y != Fp::ZERO) {
                    return Err(serde::ser::Error::custom("opening outside F_p in compact mode"));
                }
                out.push(x.0[0]);
            }
            out.serialize(s)
        } else {
            v.serialize(s)
        }
    }
    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<Vec<Fx>, D::Error> {
        if COMPACT_OPENINGS.load(std::sync::atomic::Ordering::SeqCst) {
            Ok(Vec::<Fp>::deserialize(d)?.into_iter().map(Fx::from_base).collect())
        } else {
            Vec::<Fx>::deserialize(d)
        }
    }
}

/// Cap the kernel's TCP pacing rate of a socket (T006, `mpnode --bw`): every byte the socket sends
/// is paced at `mbps` Mbit/s by the TCP stack (SO_MAX_PACING_RATE). 0 leaves the socket unlimited.
pub fn pace_socket(s: &std::net::TcpStream, mbps: u64) {
    if mbps == 0 {
        return;
    }
    use std::os::fd::AsRawFd;
    let rate: u64 = mbps * 1_000_000 / 8;
    let r = unsafe {
        libc::setsockopt(
            s.as_raw_fd(),
            libc::SOL_SOCKET,
            libc::SO_MAX_PACING_RATE,
            &rate as *const u64 as *const libc::c_void,
            std::mem::size_of::<u64>() as libc::socklen_t,
        )
    };
    assert_eq!(r, 0, "SO_MAX_PACING_RATE not supported");
}

/// Binding of a trustee session to a sealed board (T006, audit A-1). Fields of the poll context
/// (whose digest is on the chain), the seal (on the chain) and the board audit's ciphertext sum.
#[derive(Clone, Serialize, Deserialize)]
pub struct BoardBinding {
    pub poll: [Fp; 2],
    pub snapshot_root: Vec<Fp>,
    pub tau: Vec<u8>,
    pub pk_hash: Vec<u8>,
    pub params_hash: Vec<u8>,
    pub capacity: usize,
    pub seal: Vec<u8>,
    pub sum_c0: Vec<Fp>,
    pub sum_c1: Vec<Fp>,
}

impl BoardBinding {
    pub fn new(pc: &crate::sealed_board::PollCtx, seal: &[u8; 64], sum_c0: Vec<Fp>, sum_c1: Vec<Fp>) -> BoardBinding {
        BoardBinding {
            poll: pc.poll,
            snapshot_root: pc.snapshot_root.to_vec(),
            tau: pc.tau.clone(),
            pk_hash: pc.pk_hash.to_vec(),
            params_hash: pc.params_hash.to_vec(),
            capacity: pc.capacity,
            seal: seal.to_vec(),
            sum_c0,
            sum_c1,
        }
    }
    fn poll_ctx(&self) -> Option<crate::sealed_board::PollCtx> {
        Some(crate::sealed_board::PollCtx {
            poll: self.poll,
            snapshot_root: self.snapshot_root.clone().try_into().ok()?,
            tau: self.tau.clone(),
            pk_hash: self.pk_hash.clone().try_into().ok()?,
            params_hash: self.params_hash.clone().try_into().ok()?,
            capacity: self.capacity,
        })
    }
    /// Session context for this board: H(poll-context digest, seal, ciphertext sum).
    pub fn session_ctx(&self) -> Option<[u8; 64]> {
        let pc = self.poll_ctx()?;
        let seal: [u8; 64] = self.seal.clone().try_into().ok()?;
        Some(crate::sealed_board::session_ctx(&pc.digest(), &seal, &self.sum_c0, &self.sum_c1))
    }
    /// What an honest trustee and the auditor check before using `(agg, ctx)`: the poll is for the
    /// joint key `pk`, `ctx` is the session context of this board, and `agg` is the board's
    /// ciphertext sum shifted by the poll's threshold τ.
    pub fn check(&self, p: &PaParams, pk: &crate::rlwe_p::PublicKey, agg: &Ct, ctx: &H) -> Result<(), String> {
        if self.pk_hash.as_slice() != crate::sealed_board::pk_hash(pk).as_slice() {
            return Err("poll context is not for the joint key".into());
        }
        if self.sum_c0.len() != p.ring_n || self.sum_c1.len() != p.ring_n {
            return Err("malformed ciphertext sum".into());
        }
        if self.session_ctx().as_ref() != Some(ctx) {
            return Err("session context not derived from (poll context, seal, audited sum)".into());
        }
        let tau = num_bigint::BigUint::from_bytes_le(&self.tau);
        let mut c0 = self.sum_c0.clone();
        for (k, s) in p.shift_digits(&tau).iter().enumerate() {
            c0[k] += crate::rlwe_p::encode_centered(*s, p.ell_p);
        }
        if c0 != agg.c0 || self.sum_c1 != agg.c1 {
            return Err("aggregate is not the audited ciphertext sum shifted by tau".into());
        }
        Ok(())
    }
}

#[derive(Clone, Serialize, Deserialize)]
pub enum Msg {
    Hello { trustee: Option<usize> },
    Setup(Cfg),
    KeyShare { l: usize, b_j: Vec<Fp>, kp_root: Vec<u8>, kp_proof: ShotProof },
    /// `binding` (T006, audit A-1): in the end-to-end pipeline, the poll context, seal and audited
    /// ciphertext sum from which `ctx` and the aggregate are re-derived by every trustee and the
    /// auditor ([`BoardBinding::check`]). `None` in the session-only experiments (no board).
    Agg { agg_c0: Vec<Fp>, agg_c1: Vec<Fp>, ctx: Vec<u8>, expected: bool, binding: Option<BoardBinding> },
    OleRound1 { l: usize, pk: crate::ole::PublicKey, cts: Vec<crate::ole::Ciphertext> },
    OleResp { from: usize, to: usize, cts: Vec<crate::ole::Ciphertext> },
    /// T004: round 1 of the actively secure OLE (pk, ciphertexts, PoK1), broadcast
    MoleRound1(Box<crate::mole::MoleR1>),
    /// T004: sender → receiver outputs + PoK2
    MoleResp(Box<crate::mole::MoleR2>),
    Root { l: usize, root: Vec<u8> },
    Sac1 {
        l: usize,
        #[serde(with = "openings_wire")]
        rho: Vec<Fx>,
        #[serde(with = "openings_wire")]
        sig: Vec<Fx>,
    },
    Sac2 {
        l: usize,
        #[serde(with = "openings_wire")]
        z: Vec<Fx>,
    },
    Beaver {
        l: usize,
        level: usize,
        #[serde(with = "openings_wire")]
        d: Vec<Fx>,
        #[serde(with = "openings_wire")]
        e: Vec<Fx>,
    },
    Proof0 { l: usize, proof: ShotProof },
    Output { l: usize, val: Fx, proof: ShotProof },
    Bundle { phase: String, msgs: Vec<Msg> },
    Audit { decision: Option<bool>, reason: Option<String>, secs: f64, transcript_bytes: usize },
    Abort { reason: String },
}

pub fn write_msg<W: Write>(w: &mut W, m: &Msg) -> std::io::Result<usize> {
    let bytes = bincode::serialize(m).expect("serialize");
    w.write_all(&(bytes.len() as u64).to_le_bytes())?;
    w.write_all(&bytes)?;
    w.flush()?;
    Ok(bytes.len() + 8)
}

pub fn read_msg<R: Read>(r: &mut R) -> std::io::Result<(Msg, usize)> {
    let mut len = [0u8; 8];
    r.read_exact(&mut len)?;
    let n = u64::from_le_bytes(len) as usize;
    let mut buf = vec![0u8; n];
    r.read_exact(&mut buf)?;
    Ok((bincode::deserialize(&buf).expect("deserialize"), n + 8))
}

pub fn to_h(v: &[u8]) -> H {
    let mut h = [0u8; ligero::HLEN];
    h.copy_from_slice(v);
    h
}

/// Public session data shared by trustees and auditor.
pub struct Public {
    pub cfg: Cfg,
    pub params: PaParams,
    pub nt: NegacyclicNtt,
    pub a_poly: Vec<Fp>,
    pub circ: Circuit,
    pub order: GateOrder,
    pub lay: Layout,
    pub sched: Vec<(Vec<usize>, Vec<usize>)>,
    pub gate_of: Vec<usize>,
}

impl Public {
    pub fn new(cfg: Cfg) -> Public {
        let params = cfg.params();
        let nt = NegacyclicNtt::new(params.ring_n);
        let mut rng = ChaCha20Rng::seed_from_u64(cfg.public_seed);
        let a_poly: Vec<Fp> = (0..params.ring_n).map(|_| rng.fp()).collect();
        let circ = build_dec_circuit_direct(&params.shape(), cfg.adder());
        let order = gate_order(&circ);
        let gates = order.mul_nodes.len();
        let lay = Layout::with_mpc(params.ring_n, params.eta as usize, params.k_limbs, params.ell, gates, cfg.lig_ell, cfg.lig_t, cfg.mpc_field());
        let sched = circ.schedule();
        let mut gate_of = vec![usize::MAX; circ.nodes.len()];
        for (g, &nid) in order.mul_nodes.iter().enumerate() {
            gate_of[nid] = g;
        }
        Public { cfg, params, nt, a_poly, circ, order, lay, sched, gate_of }
    }
    pub fn gates(&self) -> usize {
        self.order.mul_nodes.len()
    }
    pub fn session_input<'a>(&'a self, agg: &'a Ct, ctx: H, b_pub: &'a [Vec<Fp>]) -> pa::SessionInput<'a> {
        pa::SessionInput {
            params: &self.params,
            nt: &self.nt,
            a_poly: &self.a_poly,
            keys: &[],
            agg,
            ctx,
            adder: self.cfg.adder(),
            lig_ell: self.cfg.lig_ell,
            lig_t: self.cfg.lig_t,
            offline: pa::Offline::Ole,
            b_pub,
            mpc: self.cfg.mpc_field(),
        }
    }
}

/// One trustee's private state for the online session.
pub struct Party {
    pub l: usize,
    pub wit: Vec<Fp>,
    pub com: Committed,
    ex: Vec<Option<E3>>,
    pub d_pub: Vec<Fx>,
    pub e_pub: Vec<Fx>,
    out_form: Option<E3>,
    t0: Option<Transcript>,
    rng: ChaCha20Rng,
}

impl Party {
    pub fn new(pb: &Public, l: usize, key: &KeyShareWitness, agg: &Ct, tri: &[Vec<Fx>], seed: u64) -> Party {
        let mut rng = ChaCha20Rng::seed_from_u64(seed);
        let wit = build_witness(&pb.lay, key, agg, l, tri, None);
        let com = Committed::commit(&mut rng, pb.lay.lig, wit.clone(), pb.lay.m_bits);
        let g = pb.gates();
        Party {
            l,
            wit,
            com,
            ex: vec![None; pb.circ.nodes.len()],
            d_pub: vec![Fx::ZERO; g],
            e_pub: vec![Fx::ZERO; g],
            out_form: None,
            t0: None,
            rng,
        }
    }
    pub fn root(&self) -> H {
        self.com.root
    }
    /// Sacrifice openings (ρ, σ) for every (gate, check) pair, index g·κ + j.
    pub fn sacrifice1(&self, pb: &Public, chi: &[Fx]) -> (Vec<Fx>, Vec<Fx>) {
        let k = pb.lay.kappa;
        let nk = pb.gates() * k;
        let mut rho = Vec::with_capacity(nk);
        let mut sig = Vec::with_capacity(nk);
        for idx in 0..nk {
            let (rf, sf, _) = pa::sacrifice_forms(&pb.lay, self.l, idx / k, idx % k, chi[idx], None, None);
            rho.push(rf.eval(&self.wit));
            sig.push(sf.eval(&self.wit));
        }
        (rho, sig)
    }
    pub fn sacrifice2(&self, pb: &Public, chi: &[Fx], rho_pub: &[Fx], sig_pub: &[Fx]) -> Vec<Fx> {
        let k = pb.lay.kappa;
        (0..pb.gates() * k)
            .map(|idx| pa::sacrifice_forms(&pb.lay, self.l, idx / k, idx % k, chi[idx], Some(rho_pub[idx]), Some(sig_pub[idx])).2.unwrap().eval(&self.wit))
            .collect()
    }
    /// Openings (d_l, e_l) for the multiplication gates of schedule level `lv`.
    pub fn beaver_open(&self, pb: &Public, lv: usize) -> (Vec<Fx>, Vec<Fx>) {
        let (muls, _) = &pb.sched[lv];
        let mut d = Vec::with_capacity(muls.len());
        let mut e = Vec::with_capacity(muls.len());
        for &g_node in muls {
            if let Node::Mul(x, y) = pb.circ.nodes[g_node] {
                let g = pb.gate_of[g_node];
                let xv = self.ex[x].as_ref().unwrap().eval(&self.wit);
                let yv = self.ex[y].as_ref().unwrap().eval(&self.wit);
                let av = E3::mpc(&pb.lay, pb.lay.triple_var(g, 0)).eval(&self.wit);
                let bv = E3::mpc(&pb.lay, pb.lay.triple_var(g, 1)).eval(&self.wit);
                d.push(xv - av);
                e.push(yv - bv);
            }
        }
        (d, e)
    }
    /// Absorb the public openings of level `lv` and evaluate the linear nodes of that level.
    pub fn beaver_close(&mut self, pb: &Public, lv: usize, d_level: &[Fx], e_level: &[Fx]) {
        let (muls, others) = &pb.sched[lv];
        for (k, &g_node) in muls.iter().enumerate() {
            let g = pb.gate_of[g_node];
            self.d_pub[g] = d_level[k];
            self.e_pub[g] = e_level[k];
            let aa = E3::mpc(&pb.lay, pb.lay.triple_var(g, 0));
            let bb = E3::mpc(&pb.lay, pb.lay.triple_var(g, 1));
            let cc = E3::mpc(&pb.lay, pb.lay.triple_var(g, 2));
            let mut z = cc.add(&bb.mul_pub(self.d_pub[g])).add(&aa.mul_pub(self.e_pub[g]));
            if self.l == 0 {
                z = z.add(&E3::constant(self.d_pub[g] * self.e_pub[g]));
            }
            z.normalize();
            self.ex[g_node] = Some(z);
        }
        for &i in others {
            let e = match &pb.circ.nodes[i] {
                Node::Input { owner, index } => {
                    let k = index / pb.lay.ell as usize;
                    let bit = index % pb.lay.ell as usize;
                    if *owner == self.l {
                        E3::base_var(pb.lay.input_var(k, bit))
                    } else {
                        E3::zero()
                    }
                }
                Node::Lin { terms, c } => {
                    let mut acc = if self.l == 0 { E3::constant(Fx::from_base(Fp::from_i64(*c))) } else { E3::zero() };
                    for (k, j) in terms {
                        acc = acc.add(&self.ex[*j].as_ref().unwrap().scale(Fp::from_i64(*k)));
                    }
                    acc.normalize();
                    acc
                }
                Node::Mul(_, _) => unreachable!(),
            };
            self.ex[i] = Some(e);
        }
    }
    pub fn prove0(&mut self, pb: &Public, agg: &Ct, ctx: H, b_j: &[Fp], tr: &PublicTranscript, rho_pub: &[Fx], sig_pub: &[Fx]) -> ShotProof {
        let (rows, out) = pa::opening_rows(&pb.circ, &pb.order, &pb.lay, self.l, tr, &self.d_pub, &self.e_pub, rho_pub, sig_pub);
        self.out_form = Some(out);
        let st = TrusteeStatement { lay: &pb.lay, nt: &pb.nt, a_poly: &pb.a_poly, b_j, agg, j: self.l, ctx, openings: rows, include_rshare: true };
        let mut t = Transcript::new("PQWOV/trustee");
        let pr = ligero::prove_shot(&mut self.rng, &mut self.com, &st, &mut t);
        self.t0 = Some(t);
        pr
    }
    pub fn output(&mut self, pb: &Public, agg: &Ct, ctx: H, b_j: &[Fp]) -> (Fx, ShotProof) {
        let out = self.out_form.as_ref().unwrap();
        let val = out.eval(&self.wit);
        let st = TrusteeStatement {
            lay: &pb.lay,
            nt: &pb.nt,
            a_poly: &pb.a_poly,
            b_j,
            agg,
            j: self.l,
            ctx,
            openings: pa::e3_rows(&pb.lay, out, val),
            include_rshare: false,
        };
        let mut t = self.t0.take().unwrap();
        let pr = ligero::prove_shot(&mut self.rng, &mut self.com, &st, &mut t);
        (val, pr)
    }
}

/// Levels of the schedule that need a broadcast round (contain multiplications).
pub fn mul_levels(pb: &Public) -> Vec<usize> {
    (0..pb.sched.len()).filter(|&lv| !pb.sched[lv].0.is_empty()).collect()
}
