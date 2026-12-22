//! v0.2 — Publicly Auditable Decrypt-to-Decision (Π_PA-DtD).
//!
//! * Ballot key: RLWE over the Goldilocks prime (rlwe_p), threshold shift folded into the
//!   aggregate (direct predicate), general-modulus rounded phase shares (T-RPS-G).
//! * Decision MPC: additive sharing over F_{p^3}; each trustee's inputs are its OWN rounded-share
//!   bits (trivial sharing: the other parties' shares are 0), so there is no input phase and no
//!   cross-party input consistency problem. Products via Beaver triples (F_Offline, dealt here by a
//!   simulated dealer), every triple sacrificed against a second triple with an F_{p^3} challenge
//!   derived by Fiat–Shamir from all commitments.
//! * Public auditability: every trustee commits ONCE (Ligero) to its base vector
//!   [key-share bits | rounding witness | triple shares] and proves with ONE Ligero shot that
//!   (R_key) its key share opens its DKG contribution b_j, (R_phase) its phase share is computed from
//!   the exact aggregate, (R_round) its MPC input bits are the correctly rounded share, and (R_mpc)
//!   every value it broadcast is the prescribed affine function of its committed vector. The
//!   output share is released only after all shot-0 proofs verified, with a second shot.
//!   => committed-input linkage by construction (same witness), A-SHIFT impossible.
//! Spec: spec/pq-wov-spec.md §10–§12 (v0.2). Lean: RoundingGeneral.lean, Direct.lean, ProtocolV2.lean.

use crate::field::FieldRng;
use crate::circuit::{build_dec_circuit_direct, Adder, Circuit, DecShape, Node, W};
use crate::field::{Fp, Fx, EXT, P};
use crate::ligero::{self, Committed, LinearStatement, ShotProof, Transcript, VerifierCtx, H};
use crate::ntt::{negacyclic_transpose_apply_x, NegacyclicNtt};
use crate::rlwe_p::{self, Ct, KeyShareWitness};
use rand::SeedableRng;
#[cfg(test)]
use rand::Rng;
use rand_chacha::ChaCha20Rng;
use serde::Serialize;
use crate::ligero::Hasher;
use sha2::Digest;
use std::time::Instant;

pub const C_H: u64 = (P - 1) / 2; // (q-1)/2 = 2^63 - 2^31
/// Relaxed-rounding slack: |q h' - 2^ell phi| <= D for phi, rho in [0, 2^64).
pub const D_SLACK: u128 = (1u128 << 64) - 1 - C_H as u128;

// ===================================================================== linear forms
#[derive(Clone, Debug, Default)]
pub struct Lin {
    pub terms: Vec<(usize, Fp)>,
    pub c: Fp,
}

impl Lin {
    pub fn zero() -> Lin {
        Lin::default()
    }
    pub fn var(v: usize) -> Lin {
        Lin { terms: vec![(v, Fp::ONE)], c: Fp::ZERO }
    }
    pub fn constant(c: Fp) -> Lin {
        Lin { terms: vec![], c }
    }
    pub fn add(&self, o: &Lin) -> Lin {
        let mut t = self.terms.clone();
        t.extend_from_slice(&o.terms);
        Lin { terms: t, c: self.c + o.c }
    }
    pub fn scale(&self, k: Fp) -> Lin {
        if k == Fp::ZERO {
            return Lin::zero();
        }
        Lin { terms: self.terms.iter().map(|(v, c)| (*v, *c * k)).collect(), c: self.c * k }
    }
    pub fn eval(&self, w: &[Fp]) -> Fp {
        self.terms.iter().map(|(v, c)| w[*v] * *c).sum::<Fp>() + self.c
    }
    /// Merge duplicate variables (keeps expressions small).
    pub fn normalize(&mut self) {
        self.terms.sort_by_key(|x| x.0);
        let mut out: Vec<(usize, Fp)> = Vec::with_capacity(self.terms.len());
        for (v, c) in self.terms.drain(..) {
            if let Some(last) = out.last_mut() {
                if last.0 == v {
                    last.1 += c;
                    continue;
                }
            }
            out.push((v, c));
        }
        out.retain(|x| x.1 != Fp::ZERO);
        self.terms = out;
    }
}

/// F_{p^3}-valued affine form: three F_p-linear components.
#[derive(Clone, Debug)]
pub struct E3 {
    pub c: [Lin; EXT],
}

const W7: Fp = Fp(7);

impl Default for E3 {
    fn default() -> E3 {
        E3 { c: std::array::from_fn(|_| Lin::zero()) }
    }
}

impl E3 {
    pub fn zero() -> E3 {
        E3::default()
    }
    pub fn base_var(v: usize) -> E3 {
        let mut e = E3::zero();
        e.c[0] = Lin::var(v);
        e
    }
    /// The extension element stored in the EXT consecutive witness positions v0.. v0+EXT-1.
    pub fn var3(v0: usize) -> E3 {
        E3 { c: std::array::from_fn(|i| Lin::var(v0 + i)) }
    }
    /// An MPC value stored at witness position v0 (EXT coordinates, or one base coordinate).
    pub fn mpc(lay: &Layout, v0: usize) -> E3 {
        if lay.mpc_ext == 1 {
            E3::base_var(v0)
        } else {
            E3::var3(v0)
        }
    }
    pub fn constant(x: Fx) -> E3 {
        E3 { c: std::array::from_fn(|i| Lin::constant(x.0[i])) }
    }
    pub fn add(&self, o: &E3) -> E3 {
        E3 { c: std::array::from_fn(|i| self.c[i].add(&o.c[i])) }
    }
    pub fn sub(&self, o: &E3) -> E3 {
        self.add(&o.scale(-Fp::ONE))
    }
    pub fn scale(&self, k: Fp) -> E3 {
        E3 { c: std::array::from_fn(|i| self.c[i].scale(k)) }
    }
    /// Multiply by a public extension element u (in F_p[x]/(x^EXT − 7)).
    pub fn mul_pub(&self, u: Fx) -> E3 {
        let mut out: [Lin; EXT] = std::array::from_fn(|_| Lin::zero());
        for i in 0..EXT {
            for j in 0..EXT {
                if u.0[j] == Fp::ZERO {
                    continue;
                }
                let (k, f) = if i + j < EXT { (i + j, u.0[j]) } else { (i + j - EXT, W7 * u.0[j]) };
                out[k] = out[k].add(&self.c[i].scale(f));
            }
        }
        let mut e = E3 { c: out };
        e.normalize();
        e
    }
    pub fn eval(&self, w: &[Fp]) -> Fx {
        Fx::from_fn(|i| self.c[i].eval(w))
    }
    pub fn normalize(&mut self) {
        for l in self.c.iter_mut() {
            l.normalize();
        }
    }
}

// ===================================================================== parameters
#[derive(Clone, Debug, Serialize)]
pub struct PaParams {
    pub n: usize,
    pub a: usize,
    pub lw: u32,
    pub ring_n: usize,
    pub eta: u32,
    pub k_limbs: usize,
    pub beta: u32,
    pub ell_p: u32,
    pub gamma: u32,
    pub ell: u32,
    /// recombination width L'+1; output bit L'
    pub width: u32,
    pub b_noise: u128,
    pub gap_lhs_log2: f64,
    pub gap_rhs_log2: f64,
}

fn bits_of(x: u128) -> u32 {
    128 - x.leading_zeros()
}

impl PaParams {
    /// Smallest K such that T-RPS-G holds:  G' 2^{ell_p} (2B+1) + a D < q G'.
    pub fn derive(n: usize, a: usize, lw: u32, ring_n: usize, eta: u32) -> Option<PaParams> {
        let gamma = bits_of((a as u128) - 1).max(1) + 1; // G = 2^gamma >= 2a
        let b_ballot: u128 = 2 * (ring_n as u128) * (a as u128) * (eta as u128) + eta as u128;
        let b_noise = (n as u128) * b_ballot + (n as u128 + 2) / 2 + 1;
        // L' = bits(n (2^lw - 1)) so that W < 2^{L'}; shift C = 2^{L'} - tau in [0, 2^{L'}]
        let wmax_bits = if lw >= 120 { 0 } else { bits_of((n as u128) * ((1u128 << lw) - 1)) };
        let lprime = if lw >= 120 { lw + bits_of(n as u128) } else { wmax_bits.max(1) };
        for k in 1..=ring_n {
            let beta = (lw as usize).div_ceil(k) as u32;
            if beta * (k as u32) < lw || beta > 50 {
                continue;
            }
            // limb k < K-1: S'_k <= (n+1)(2^beta - 1); top limb also holds C >> beta(K-1)
            let low = (n as u128 + 1) * ((1u128 << beta) - 1);
            let top_shift_bits = (lprime + 1).saturating_sub(beta * (k as u32 - 1));
            if top_shift_bits > 60 {
                continue;
            }
            let top_w = lw - beta * (k as u32 - 1);
            let top = (n as u128) * ((1u128 << top_w) - 1) + (1u128 << top_shift_bits);
            let ell_p = bits_of(low.max(top)).max(2);
            let ell = ell_p + gamma;
            if ell > 62 {
                continue;
            }
            let gp: u128 = 1u128 << (gamma - 1);
            // lhs = G' * 2^{ell_p} * (2B+1) + a*D ; rhs = q*G'   (use f64 for the log report, u128 exact check)
            let lhs = gp.checked_mul(1u128 << ell_p).and_then(|x| x.checked_mul(2 * b_noise + 1));
            let lhs = match lhs.and_then(|x| x.checked_add((a as u128) * D_SLACK)) {
                Some(v) => v,
                None => continue,
            };
            let rhs = (P as u128) * gp;
            if lhs >= rhs {
                continue;
            }
            return Some(PaParams {
                n,
                a,
                lw,
                ring_n,
                eta,
                k_limbs: k,
                beta,
                ell_p,
                gamma,
                ell,
                width: lprime + 1,
                b_noise,
                gap_lhs_log2: (lhs as f64).log2(),
                gap_rhs_log2: (rhs as f64).log2(),
            });
        }
        None
    }
    pub fn shape(&self) -> DecShape {
        DecShape {
            a: self.a,
            k_limbs: self.k_limbs,
            ell: self.ell as usize,
            gamma: self.gamma as usize,
            beta: self.beta as usize,
            width: self.width as usize,
        }
    }
    /// Public threshold-shift digits c_k of C = 2^{L'} - tau (top limb takes the remainder).
    pub fn shift_digits(&self, tau: &num_bigint::BigUint) -> Vec<u64> {
        use num_bigint::BigUint;
        let lp = self.width - 1;
        let c = (BigUint::from(1u32) << lp as usize) - tau;
        let mask = (BigUint::from(1u32) << self.beta as usize) - 1u32;
        (0..self.k_limbs)
            .map(|k| {
                let v: BigUint = if k + 1 < self.k_limbs {
                    (&c >> (self.beta as usize * k)) & &mask
                } else {
                    &c >> (self.beta as usize * k)
                };
                v.iter_u64_digits().next().unwrap_or(0)
            })
            .collect()
    }
}

// ===================================================================== witness layout
#[derive(Clone, Debug)]
pub struct LimbVars {
    pub phi: usize,
    pub rho: usize,
    pub hp: usize,
    pub kap: [usize; 3],
}

/// Field of the decision MPC (spec §27). `Ext`: F_{p^5} values and one auxiliary triple per gate
/// (v0.4). `Base { kappa }`: F_p values (stored as F_{p^5} elements with zero extension
/// coordinates) and `kappa` auxiliary triples per gate, each checked with its own F_p challenge.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, serde::Deserialize, Default)]
pub enum MpcField {
    #[default]
    Ext,
    Base { kappa: usize },
}

impl MpcField {
    /// (coordinates per value, auxiliary triples per gate)
    pub fn dims(self) -> (usize, usize) {
        match self {
            MpcField::Ext => (EXT, 1),
            MpcField::Base { kappa } => (1, kappa),
        }
    }
}

#[derive(Clone, Debug)]
pub struct Layout {
    pub n: usize,
    pub eta: usize,
    pub ell: u32,
    pub s_plus: usize,
    pub s_minus: usize,
    pub e_bits: Vec<usize>,
    pub limbs: Vec<LimbVars>,
    pub m_bits: usize,
    pub field_off: usize,
    pub gates: usize,
    pub lig: ligero::Params,
    pub total: usize,
    /// coordinates per MPC value (EXT or 1) and auxiliary triples per gate (spec §27)
    pub mpc_ext: usize,
    pub kappa: usize,
}

impl Layout {
    pub fn new(n: usize, eta: usize, k_limbs: usize, ell: u32, gates: usize, lig_ell: usize, t: usize) -> Layout {
        Self::with_mpc(n, eta, k_limbs, ell, gates, lig_ell, t, MpcField::Ext)
    }
    #[allow(clippy::too_many_arguments)]
    pub fn with_mpc(n: usize, eta: usize, k_limbs: usize, ell: u32, gates: usize, lig_ell: usize, t: usize, mpc: MpcField) -> Layout {
        let (mpc_ext, kappa) = mpc.dims();
        let mut pos = 0;
        let s_plus = pos;
        pos += n;
        let s_minus = pos;
        pos += n;
        let mut e_bits = Vec::new();
        for _ in 0..2 * eta {
            e_bits.push(pos);
            pos += n;
        }
        let mut limbs = Vec::new();
        for _ in 0..k_limbs {
            let phi = pos;
            pos += 64;
            let rho = pos;
            pos += 64;
            let hp = pos;
            pos += ell as usize + 1;
            let kap = [pos, pos + 4, pos + 8];
            pos += 12;
            limbs.push(LimbVars { phi, rho, hp, kap });
        }
        let m_bits = pos.div_ceil(lig_ell);
        let field_off = m_bits * lig_ell;
        let m_field = (3 * (1 + kappa) * mpc_ext * gates).div_ceil(lig_ell);
        let total = (m_bits + m_field) * lig_ell;
        Layout {
            n,
            eta,
            ell,
            s_plus,
            s_minus,
            e_bits,
            limbs,
            m_bits,
            field_off,
            gates,
            lig: ligero::Params::new(lig_ell, t, 2),
            total,
            mpc_ext,
            kappa,
        }
    }
    /// witness positions per gate: (1 + κ) triples of 3 values, `mpc_ext` coordinates each
    pub fn per_gate(&self) -> usize {
        3 * (1 + self.kappa) * self.mpc_ext
    }
    /// values per gate (main triple + κ auxiliary triples)
    pub fn values_per_gate(&self) -> usize {
        3 * (1 + self.kappa)
    }
    pub fn mpc(&self) -> MpcField {
        if self.mpc_ext == EXT && self.kappa == 1 {
            MpcField::Ext
        } else {
            MpcField::Base { kappa: self.kappa }
        }
    }
    pub fn triple_var(&self, g: usize, which: usize) -> usize {
        self.field_off + self.per_gate() * g + self.mpc_ext * which
    }
    pub fn input_var(&self, k: usize, i: usize) -> usize {
        self.limbs[k].hp + i
    }
}

/// Terms of the 4 chunk equations of the integer relation
///   2^ell phi + (q-1)/2 - q h' - rho = 0,   q = 2^64 - 2^32 + 1,
/// written as E = sum_c 2^{32c} E_c and verified with carries kappa_1..3 in [-8, 7].
fn limb_chunks(lv: &LimbVars, ell: u32) -> ([Vec<(usize, i128)>; 4], [i128; 4]) {
    let mut ch: [Vec<(usize, i128)>; 4] = Default::default();
    let mut add = |pos: u32, var: usize, sign: i128| {
        let c = (pos / 32) as usize;
        ch[c].push((var, sign * (1i128 << (pos % 32))));
    };
    for i in 0..64u32 {
        add(ell + i, lv.phi + i as usize, 1);
        add(i, lv.rho + i as usize, -1);
    }
    for i in 0..=ell {
        let v = lv.hp + i as usize;
        add(64 + i, v, -1); // -2^64 h'
        add(32 + i, v, 1); //  +2^32 h'
        add(i, v, -1); //  -h'
    }
    let mut cst = [0i128; 4];
    cst[1] += 1i128 << 31; // +2^63
    cst[0] -= 1i128 << 31; // -2^31
    (ch, cst)
}

fn kappa_terms(base: usize) -> Vec<(usize, i128)> {
    (0..4).map(|b| (base + b, 1i128 << b)).collect()
}

/// The four limb constraints as F_p linear rows (terms, rhs).
fn limb_rows(lv: &LimbVars, ell: u32) -> Vec<(Vec<(usize, Fp)>, Fp)> {
    let (ch, cst) = limb_chunks(lv, ell);
    let two32: i128 = 1i128 << 32;
    let mut rows = Vec::new();
    for c in 0..4 {
        let mut terms: Vec<(usize, i128)> = ch[c].clone();
        let mut constant: i128 = cst[c];
        // + kappa_c (incoming), - 2^32 kappa_{c+1} (outgoing); kappa = sum 2^b kb - 8
        if c > 0 {
            for (v, k) in kappa_terms(lv.kap[c - 1]) {
                terms.push((v, k));
            }
            constant -= 8;
        }
        if c < 3 {
            for (v, k) in kappa_terms(lv.kap[c]) {
                terms.push((v, -two32 * k));
            }
            constant += 8 * two32;
        }
        let t: Vec<(usize, Fp)> = terms.into_iter().map(|(v, k)| (v, Fp::from_i64(k as i64))).collect();
        rows.push((t, Fp::from_i64(-(constant as i64))));
    }
    rows
}

fn set_bits(w: &mut [Fp], off: usize, x: u128, nbits: usize) {
    for i in 0..nbits {
        w[off + i] = Fp::new(((x >> i) & 1) as u64);
    }
}

/// Build trustee j's base witness (bits + triple shares).
pub fn build_witness(
    lay: &Layout,
    ks: &KeyShareWitness,
    agg: &Ct,
    j: usize,
    triples: &[Vec<Fx>],
    shift_h: Option<(usize, i64)>,
) -> Vec<Fp> {
    let mut w = vec![Fp::ZERO; lay.total];
    for t in 0..lay.n {
        w[lay.s_plus + t] = Fp::new(ks.s_plus[t] as u64);
        w[lay.s_minus + t] = Fp::new(ks.s_minus[t] as u64);
        for (i, off) in lay.e_bits.iter().enumerate() {
            w[off + t] = Fp::new(ks.e_bits[i][t] as u64);
        }
    }
    let s_fp = rlwe_p::to_fp(&ks.share.s);
    for (k, lv) in lay.limbs.iter().enumerate() {
        let phi = rlwe_p::phase_share(agg, &s_fp, j, k);
        let mut rw = rlwe_p::round_share(phi, lay.ell);
        if let Some((kk, d)) = shift_h {
            if kk == k {
                // A-SHIFT attempt: adversary changes h' (witness becomes inconsistent with R_round)
                rw.hprime = (rw.hprime as i64 + d).rem_euclid(1i64 << (lay.ell + 1)) as u64;
            }
        }
        set_bits(&mut w, lv.phi, rw.phi as u128, 64);
        set_bits(&mut w, lv.rho, rw.rho as u128, 64);
        set_bits(&mut w, lv.hp, rw.hprime as u128, lay.ell as usize + 1);
        // carries from the chunk sums
        let (ch, cst) = limb_chunks(lv, lay.ell);
        let mut kap = [0i128; 4];
        for c in 0..4 {
            let mut e: i128 = cst[c];
            for (v, k) in &ch[c] {
                e += (w[*v].0 as i128) * k;
            }
            if c > 0 {
                e += kap[c - 1];
            }
            if c < 3 {
                kap[c] = e.div_euclid(1i128 << 32);
                if shift_h.is_none() {
                    debug_assert_eq!(e.rem_euclid(1i128 << 32), 0);
                }
            }
        }
        for c in 0..3 {
            let kb = (kap[c] + 8).clamp(0, 15) as u128;
            set_bits(&mut w, lv.kap[c], kb, 4);
        }
    }
    for (g, tr) in triples.iter().enumerate() {
        assert_eq!(tr.len(), lay.values_per_gate(), "triple values per gate");
        for (which, x) in tr.iter().enumerate() {
            let v = lay.triple_var(g, which);
            for c in 0..lay.mpc_ext {
                w[v + c] = x.0[c];
            }
            debug_assert!(lay.mpc_ext == EXT || x.0[1..].iter().all(|y| *y == Fp::ZERO));
        }
    }
    w
}

// ===================================================================== statement
pub struct TrusteeStatement<'a> {
    pub lay: &'a Layout,
    pub nt: &'a NegacyclicNtt,
    pub a_poly: &'a [Fp],
    pub b_j: &'a [Fp],
    pub agg: &'a Ct,
    pub j: usize,
    pub ctx: H,
    pub openings: Vec<(Lin, Fp)>,
    pub include_rshare: bool,
}

impl TrusteeStatement<'_> {
    fn n_rshare(&self) -> usize {
        if self.include_rshare {
            self.lay.n + 5 * self.lay.limbs.len()
        } else {
            0
        }
    }
}

impl LinearStatement for TrusteeStatement<'_> {
    fn num_constraints(&self) -> usize {
        self.n_rshare() + self.openings.len()
    }
    fn apply_transpose(&self, r: &[Fx], wit_len: usize) -> (Vec<Fx>, Fx) {
        let lay = self.lay;
        let n = lay.n;
        let mut v = vec![Fx::ZERO; wit_len];
        let mut rhs = Fx::ZERO;
        let mut idx = 0;
        if self.include_rshare {
            let rk = &r[0..n];
            let vk = negacyclic_transpose_apply_x(self.nt, self.a_poly, rk);
            for u in 0..n {
                v[lay.s_plus + u] += vk[u];
                v[lay.s_minus + u] = v[lay.s_minus + u] - vk[u];
            }
            for i in 0..lay.eta {
                for t in 0..n {
                    v[lay.e_bits[2 * i] + t] += rk[t];
                    v[lay.e_bits[2 * i + 1] + t] = v[lay.e_bits[2 * i + 1] + t] - rk[t];
                }
            }
            for t in 0..n {
                rhs += rk[t].mul_base(self.b_j[t]);
            }
            idx = n;
            let kl = lay.limbs.len();
            let mut rpad = vec![Fx::ZERO; n];
            rpad[..kl].copy_from_slice(&r[idx..idx + kl]);
            let vp = negacyclic_transpose_apply_x(self.nt, &self.agg.c1, &rpad);
            for u in 0..n {
                v[lay.s_plus + u] += vp[u];
                v[lay.s_minus + u] = v[lay.s_minus + u] - vp[u];
            }
            for (k, lv) in lay.limbs.iter().enumerate() {
                let rk = r[idx + k];
                let mut pw = Fp::ONE;
                for i in 0..64 {
                    v[lv.phi + i] += rk.mul_base(pw);
                    pw = pw * Fp(2);
                }
                if self.j == 0 {
                    rhs += rk.mul_base(self.agg.c0[k]);
                }
            }
            idx += kl;
            for lv in lay.limbs.iter() {
                for (terms, b) in limb_rows(lv, lay.ell) {
                    let rr = r[idx];
                    idx += 1;
                    for (var, c) in terms {
                        v[var] += rr.mul_base(c);
                    }
                    rhs += rr.mul_base(b);
                }
            }
        }
        for (lin, val) in &self.openings {
            let rr = r[idx];
            idx += 1;
            for (var, c) in &lin.terms {
                v[*var] += rr.mul_base(*c);
            }
            rhs += rr.mul_base(*val - lin.c);
        }
        (v, rhs)
    }
    fn check(&self, w: &[Fp]) -> bool {
        let lay = self.lay;
        let n = lay.n;
        if self.include_rshare {
            let s: Vec<Fp> = (0..n).map(|u| w[lay.s_plus + u] - w[lay.s_minus + u]).collect();
            let as_ = self.nt.mul(self.a_poly, &s);
            for t in 0..n {
                let mut e = Fp::ZERO;
                for i in 0..lay.eta {
                    e = e + w[lay.e_bits[2 * i] + t] - w[lay.e_bits[2 * i + 1] + t];
                }
                if as_[t] + e != self.b_j[t] {
                    return false;
                }
            }
            let cs = self.nt.mul(&self.agg.c1, &s);
            for (k, lv) in lay.limbs.iter().enumerate() {
                let mut phi = Fp::ZERO;
                let mut pw = Fp::ONE;
                for i in 0..64 {
                    phi += w[lv.phi + i] * pw;
                    pw = pw * Fp(2);
                }
                let rhs = if self.j == 0 { self.agg.c0[k] } else { Fp::ZERO };
                if phi + cs[k] != rhs {
                    return false;
                }
                for (terms, b) in limb_rows(lv, lay.ell) {
                    if terms.iter().map(|(v, c)| w[*v] * *c).sum::<Fp>() != b {
                        return false;
                    }
                }
            }
        }
        self.openings.iter().all(|(lin, val)| lin.eval(w) == *val)
    }
    fn digest(&self) -> Vec<u8> {
        let mut h = Hasher::new();
        h.update(b"PQWOV/TrusteeStatement/v0.2");
        h.update(self.ctx);
        h.update((self.j as u64).to_le_bytes());
        h.update([self.include_rshare as u8]);
        h.update(ligero::fp_bytes(self.b_j));
        h.update(ligero::fp_bytes(&self.agg.c0[..self.lay.limbs.len()]));
        h.update(ligero::fp_bytes(&self.agg.c1));
        for (lin, val) in &self.openings {
            for (v, c) in &lin.terms {
                h.update((*v as u64).to_le_bytes());
                h.update(c.0.to_le_bytes());
            }
            h.update(lin.c.0.to_le_bytes());
            h.update(val.0.to_le_bytes());
        }
        h.finalize().to_vec()
    }
}

// ===================================================================== MPC session
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Attack {
    None,
    /// trustee changes its rounded share by delta (A-SHIFT)
    ShiftInput { party: usize, delta: i64 },
    /// trustee uses a different key share than the one committed in the DKG
    WrongKey { party: usize },
    /// trustee broadcasts a wrong Beaver opening but proves the honest one
    TamperOpening { party: usize },
    /// dealer hands out an incorrect triple (c != ab)
    BadTriple,
    /// trustee proves with a commitment different from the one it posted
    SubstituteRoot { party: usize },
    /// trustee replays its shot-0 proof from a previous session
    ReplayProof { party: usize },
    /// trustee withholds its output share (selective abort)
    WithholdOutput { party: usize },
    /// trustee publishes a wrong output share
    TamperOutput { party: usize },
}

#[derive(Clone, Debug, Default, Serialize)]
pub struct SessionMetrics {
    pub gates: usize,
    pub depth: u32,
    pub rounds: usize,
    pub witness_len: usize,
    pub ligero_rows: usize,
    pub lig_ell: usize,
    pub lig_k_dom: usize,
    pub lig_n: usize,
    pub lig_t: usize,
    pub lig_soundness_log2: f64,
    pub preprocessing_bytes_per_party: usize,
    pub offline_mode: String,
    pub offline_broadcast_bytes: usize,
    pub offline_p2p_bytes: usize,
    pub offline_secs: f64,
    pub offline_max_noise_bits: f64,
    pub online_broadcast_bytes: usize,
    pub proof_bytes_per_party: Vec<usize>,
    pub public_transcript_bytes: usize,
    pub secs_witness: f64,
    pub secs_commit: f64,
    pub secs_sacrifice: f64,
    pub secs_online: f64,
    pub secs_prove: f64,
    pub secs_verify_all: f64,
    pub secs_audit: f64,
}

#[derive(Debug, Serialize)]
pub struct SessionOutcome {
    pub decision: Option<bool>,
    pub abort: Option<String>,
    pub blamed: Vec<usize>,
    pub metrics: SessionMetrics,
}

/// Public transcript of a session (everything posted on the bulletin board).
pub struct PublicTranscript {
    pub ctx: H,
    pub roots: Vec<H>,
    pub chi: Vec<Fx>,
    pub sac_rho: Vec<Vec<Fx>>,  // [party][gate]
    pub sac_sig: Vec<Vec<Fx>>,
    pub sac_z: Vec<Vec<Fx>>,
    pub bd: Vec<Vec<Fx>>,  // [party][gate] Beaver d shares
    pub be: Vec<Vec<Fx>>,
    pub proofs0: Vec<ShotProof>,
    pub outputs: Vec<Option<Fx>>,
    pub proofs1: Vec<Option<ShotProof>>,
}

/// Symbolic evaluation of party l's wire shares as affine forms over its base vector, given the
/// public Beaver openings. Returns (opening forms in protocol order, output form).
/// Order per gate (topological = schedule order): d (3 comps), e (3 comps).
pub struct GateOrder {
    pub mul_nodes: Vec<usize>, // gate index -> node id
}

pub fn gate_order(circ: &Circuit) -> GateOrder {
    let mut mul_nodes = Vec::new();
    for (muls, _others) in circ.schedule() {
        mul_nodes.extend(muls);
    }
    GateOrder { mul_nodes }
}

fn share_forms(
    circ: &Circuit,
    order: &GateOrder,
    lay: &Layout,
    l: usize,
    d_pub: &[Fx],
    e_pub: &[Fx],
) -> (Vec<(E3, E3)>, E3) {
    let mut gate_of = vec![usize::MAX; circ.nodes.len()];
    for (g, &nid) in order.mul_nodes.iter().enumerate() {
        gate_of[nid] = g;
    }
    let mut ex: Vec<Option<E3>> = vec![None; circ.nodes.len()];
    let mut beaver_inputs: Vec<(E3, E3)> = vec![(E3::zero(), E3::zero()); order.mul_nodes.len()];
    for (muls, others) in circ.schedule() {
        for &g_node in &muls {
            if let Node::Mul(x, y) = circ.nodes[g_node] {
                let g = gate_of[g_node];
                let xe = ex[x].clone().expect("x");
                let ye = ex[y].clone().expect("y");
                let a = E3::mpc(lay, lay.triple_var(g, 0));
                let b = E3::mpc(lay, lay.triple_var(g, 1));
                let c = E3::mpc(lay, lay.triple_var(g, 2));
                beaver_inputs[g] = (xe.sub(&a), ye.sub(&b));
                let mut z = c.add(&b.mul_pub(d_pub[g])).add(&a.mul_pub(e_pub[g]));
                if l == 0 {
                    z = z.add(&E3::constant(d_pub[g] * e_pub[g]));
                }
                z.normalize();
                ex[g_node] = Some(z);
            }
        }
        for &i in &others {
            match &circ.nodes[i] {
                Node::Input { owner, index } => {
                    let k = index / lay.ell as usize;
                    let bit = index % lay.ell as usize;
                    ex[i] = Some(if *owner == l { E3::base_var(lay.input_var(k, bit)) } else { E3::zero() });
                }
                Node::Lin { terms, c } => {
                    let mut acc = if l == 0 {
                        E3::constant(Fx::from_base(Fp::from_i64(*c)))
                    } else {
                        E3::zero()
                    };
                    for (k, j) in terms {
                        acc = acc.add(&ex[*j].clone().expect("lin input").scale(Fp::from_i64(*k)));
                    }
                    acc.normalize();
                    ex[i] = Some(acc);
                }
                Node::Mul(_, _) => unreachable!(),
            }
        }
    }
    // inputs that are never scheduled (constant outputs) are handled by the caller
    let out = match circ.output {
        W::C(b) => {
            if l == 0 {
                E3::constant(Fx::from_base(Fp::new(b as u64)))
            } else {
                E3::zero()
            }
        }
        W::V(o) => ex[o].clone().unwrap_or_default(),
    };
    (beaver_inputs, out)
}

/// Opening rows of an MPC value: one per coordinate (EXT, or 1 in the base-field mode, where
/// the verifier separately rejects openings with non-zero extension coordinates).
pub fn e3_rows(lay: &Layout, e: &E3, val: Fx) -> Vec<(Lin, Fp)> {
    (0..lay.mpc_ext).map(|i| (e.c[i].clone(), val.0[i])).collect()
}

/// Sacrifice forms for party l, gate g and check j < κ: the main triple (values 0..2) is checked
/// against auxiliary triple j (values 3 + 3j .. 5 + 3j) with challenge chi.
#[allow(clippy::too_many_arguments)]
pub fn sacrifice_forms(lay: &Layout, l: usize, g: usize, j: usize, chi: Fx, rho: Option<Fx>, sig: Option<Fx>) -> (E3, E3, Option<E3>) {
    assert!(j < lay.kappa);
    let a = E3::mpc(lay, lay.triple_var(g, 0));
    let b = E3::mpc(lay, lay.triple_var(g, 1));
    let c = E3::mpc(lay, lay.triple_var(g, 2));
    let x = E3::mpc(lay, lay.triple_var(g, 3 + 3 * j));
    let y = E3::mpc(lay, lay.triple_var(g, 4 + 3 * j));
    let z = E3::mpc(lay, lay.triple_var(g, 5 + 3 * j));
    let rho_f = a.mul_pub(chi).sub(&x);
    let sig_f = b.sub(&y);
    let z_f = match (rho, sig) {
        (Some(r), Some(s)) => {
            let mut f = c.mul_pub(chi).sub(&z).sub(&x.mul_pub(s)).sub(&y.mul_pub(r));
            if l == 0 {
                f = f.sub(&E3::constant(s * r));
            }
            f.normalize();
            Some(f)
        }
        _ => None,
    };
    (rho_f, sig_f, z_f)
}

/// All shot-0 opening rows of party l (sacrifice + Beaver), reconstructed from public data.
pub(crate) fn opening_rows(
    circ: &Circuit,
    order: &GateOrder,
    lay: &Layout,
    l: usize,
    tr: &PublicTranscript,
    d_pub: &[Fx],
    e_pub: &[Fx],
    rho_pub: &[Fx],
    sig_pub: &[Fx],
) -> (Vec<(Lin, Fp)>, E3) {
    let mut rows = Vec::new();
    let k = lay.kappa;
    for idx in 0..lay.gates * k {
        let (g, j) = (idx / k, idx % k);
        let (rf, sf, zf) = sacrifice_forms(lay, l, g, j, tr.chi[idx], Some(rho_pub[idx]), Some(sig_pub[idx]));
        rows.extend(e3_rows(lay, &rf, tr.sac_rho[l][idx]));
        rows.extend(e3_rows(lay, &sf, tr.sac_sig[l][idx]));
        rows.extend(e3_rows(lay, &zf.unwrap(), tr.sac_z[l][idx]));
    }
    let (bin, out) = share_forms(circ, order, lay, l, d_pub, e_pub);
    for (g, (df, ef)) in bin.iter().enumerate() {
        rows.extend(e3_rows(lay, df, tr.bd[l][g]));
        rows.extend(e3_rows(lay, ef, tr.be[l][g]));
    }
    (rows, out)
}

pub(crate) fn sum_party(v: &[Vec<Fx>], g: usize) -> Fx {
    v.iter().fold(Fx::ZERO, |acc, x| acc + x[g])
}

pub struct SessionInput<'a> {
    pub params: &'a PaParams,
    pub nt: &'a NegacyclicNtt,
    pub a_poly: &'a [Fp],
    pub keys: &'a [KeyShareWitness],
    pub agg: &'a Ct,
    pub ctx: H,
    pub adder: Adder,
    pub lig_ell: usize,
    pub lig_t: usize,
    /// T003: triple source — ideal dealer (T002 baseline) or dealer-free RLWE-OLE.
    pub offline: Offline,
    /// T003: public key shares b_j for verifiers that hold no key witness (auditor process);
    /// empty ⇒ taken from `keys`.
    pub b_pub: &'a [Vec<Fp>],
    /// T005: field of the decision MPC (spec §27)
    pub mpc: MpcField,
}

impl<'a> SessionInput<'a> {
    pub fn b_j(&self, l: usize) -> &[Fp] {
        if self.b_pub.is_empty() {
            &self.keys[l].share.b_j
        } else {
            &self.b_pub[l]
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum Offline {
    Dealer,
    Ole,
    /// T004/T005: actively secure (classical) RLWE-OLE with PoK1/PoK2 (`mole.rs`, spec §21),
    /// v0.5 profile (exact samplers, ε = 2^-170; spec §26)
    MalOle,
    /// the same with the v0.4 profile (f64 samplers, ε = 2^-140), to reproduce T004
    MalOleV04,
}

pub fn ctx_digest(parts: &[&[u8]]) -> H {
    let mut h = Hasher::new();
    h.update(b"PQWOV/session-ctx/v0.2");
    for p in parts {
        h.update((p.len() as u64).to_le_bytes());
        h.update(p);
    }
    ligero::fin(h)
}

/// Verify everything public about the session (used by every trustee and by the auditor).
/// Returns the decision bit, or the reason for rejection and the blamed parties.
#[allow(clippy::too_many_arguments)]
pub fn verify_transcript(
    inp: &SessionInput,
    circ: &Circuit,
    order: &GateOrder,
    lay: &Layout,
    tr: &PublicTranscript,
    phase: u8, // 0: verify up to shot-0 proofs; 1: full (incl. outputs)
) -> Result<Option<bool>, (String, Vec<usize>)> {
    let a = inp.params.a;
    // challenges must be the FS function of ctx and roots
    let chi = derive_chi(&tr.ctx, &tr.roots, lay);
    if chi != tr.chi {
        return Err(("sacrifice challenges not derived from commitments".into(), vec![]));
    }
    let nk = lay.gates * lay.kappa;
    for l in 0..a {
        if tr.sac_rho[l].len() != nk || tr.sac_sig[l].len() != nk || tr.sac_z[l].len() != nk || tr.bd[l].len() != lay.gates || tr.be[l].len() != lay.gates {
            return Err(("malformed transcript (opening counts)".into(), vec![l]));
        }
        if lay.mpc_ext == 1 {
            // base-field MPC: every opening must lie in F_p (zero extension coordinates)
            let base = |v: &Vec<Fx>| v.iter().all(|x| x.0[1..].iter().all(|y| *y == Fp::ZERO));
            let out_ok = tr.outputs.get(l).and_then(|o| o.as_ref()).map(|x| x.0[1..].iter().all(|y| *y == Fp::ZERO)).unwrap_or(true);
            if !(base(&tr.sac_rho[l]) && base(&tr.sac_sig[l]) && base(&tr.sac_z[l]) && base(&tr.bd[l]) && base(&tr.be[l]) && out_ok) {
                return Err(("opening outside the base field".into(), vec![l]));
            }
        }
    }
    let rho_pub: Vec<Fx> = (0..nk).map(|i| sum_party(&tr.sac_rho, i)).collect();
    let sig_pub: Vec<Fx> = (0..nk).map(|i| sum_party(&tr.sac_sig, i)).collect();
    for i in 0..nk {
        if !sum_party(&tr.sac_z, i).is_zero() {
            return Err((format!("sacrifice check failed at gate {} (preprocessing tampering)", i / lay.kappa), vec![]));
        }
    }
    let d_pub: Vec<Fx> = (0..lay.gates).map(|g| sum_party(&tr.bd, g)).collect();
    let e_pub: Vec<Fx> = (0..lay.gates).map(|g| sum_party(&tr.be, g)).collect();
    let mut blamed = Vec::new();
    let mut outs = Vec::new();
    for l in 0..a {
        let (rows, out) = opening_rows(circ, order, lay, l, tr, &d_pub, &e_pub, &rho_pub, &sig_pub);
        let st = TrusteeStatement {
            lay,
            nt: inp.nt,
            a_poly: inp.a_poly,
            b_j: inp.b_j(l),
            agg: inp.agg,
            j: l,
            ctx: tr.ctx,
            openings: rows,
            include_rshare: true,
        };
        let vctx = VerifierCtx::new(lay.lig, lay.total / lay.lig.ell, lay.m_bits, tr.roots[l]);
        let mut t = Transcript::new("PQWOV/trustee");
        if let Err(e) = ligero::verify_shot(&vctx, &st, &tr.proofs0[l], &mut t) {
            blamed.push(l);
            let _ = e;
            continue;
        }
        outs.push((l, out, t, vctx));
    }
    if !blamed.is_empty() {
        return Err(("trustee proof (R_share ∧ R_mpc) rejected".into(), blamed));
    }
    if phase == 0 {
        return Ok(None);
    }
    let mut total = Fx::ZERO;
    for (l, out, mut t, vctx) in outs {
        let (val, pr) = match (&tr.outputs[l], &tr.proofs1[l]) {
            (Some(v), Some(p)) => (*v, p),
            _ => {
                blamed.push(l);
                continue;
            }
        };
        let st = TrusteeStatement {
            lay,
            nt: inp.nt,
            a_poly: inp.a_poly,
            b_j: inp.b_j(l),
            agg: inp.agg,
            j: l,
            ctx: tr.ctx,
            openings: e3_rows(lay, &out, val),
            include_rshare: false,
        };
        if ligero::verify_shot(&vctx, &st, pr, &mut t).is_err() {
            blamed.push(l);
            continue;
        }
        total += val;
    }
    if !blamed.is_empty() {
        return Err(("output share missing or rejected (abort)".into(), blamed));
    }
    if total == Fx::ZERO {
        Ok(Some(false))
    } else if total == Fx::ONE {
        Ok(Some(true))
    } else {
        Err(("output is not a bit".into(), vec![]))
    }
}

/// Sacrifice challenges, one per (gate, check): uniform in F_{p^5} (v0.4) or in F_p (base-field
/// mode; the first coordinate of an independent uniform F_{p^5} element).
pub fn derive_chi(ctx: &H, roots: &[H], lay: &Layout) -> Vec<Fx> {
    let mut t = Transcript::new("PQWOV/sacrifice");
    t.absorb("ctx", ctx);
    for r in roots {
        t.absorb("root", r);
    }
    let v = t.fx_vec(lay.gates * lay.kappa);
    if lay.mpc_ext == 1 {
        v.into_iter().map(|x| Fx::from_base(x.0[0])).collect()
    } else {
        v
    }
}

/// Run one auditable decision session with all trustees simulated in-process.
pub fn run_session(inp: &SessionInput, attack: &Attack, seed: u64) -> SessionOutcome {
    let mut rng = ChaCha20Rng::seed_from_u64(seed);
    let p = inp.params;
    let a = p.a;
    let shape = p.shape();
    let circ = build_dec_circuit_direct(&shape, inp.adder);
    let order = gate_order(&circ);
    let gates = order.mul_nodes.len();
    let lay = Layout::with_mpc(p.ring_n, p.eta as usize, p.k_limbs, p.ell, gates, inp.lig_ell, inp.lig_t, inp.mpc);
    let mut m = SessionMetrics {
        gates,
        depth: circ.stats().mul_depth,
        witness_len: lay.total,
        ligero_rows: lay.total / lay.lig.ell,
        lig_ell: lay.lig.ell,
        lig_k_dom: lay.lig.k_dom,
        lig_n: lay.lig.n,
        lig_t: lay.lig.t,
        lig_soundness_log2: lay.lig.soundness_log2(),
        preprocessing_bytes_per_party: gates * lay.per_gate() * 8,
        ..Default::default()
    };
    // ---- Preprocessing (main + sacrifice triple per gate), additive shares over F_{p^D}
    // per gate: the main triple and κ auxiliary triples (κ = 1 in the F_{p^5} mode)
    let per = 1 + lay.kappa;
    let base = lay.mpc_ext == 1;
    let mut tri: Vec<Vec<Vec<Fx>>> = vec![Vec::with_capacity(gates); a];
    if matches!(inp.offline, Offline::Ole | Offline::MalOle | Offline::MalOleV04) {
        // T003: dealer-free RLWE-OLE; T004: actively secure variant; T005: F_p triples. Each party's randomness is its own seed
        let seeds: Vec<u64> = (0..a).map(|l| seed.wrapping_mul(1_000_003).wrapping_add(17 * l as u64 + 1)).collect();
        let sh = if inp.offline == Offline::Ole {
            assert!(!base, "the T003 semi-honest OLE produces F_{{p^5}} triples only");
            let ctx = crate::ole::Ctx::new();
            let (sh, st) = crate::ole::gen_triples(&ctx, a, per * gates, &seeds);
            m.offline_mode = "ole".into();
            m.offline_broadcast_bytes = st.broadcast_bytes;
            m.offline_p2p_bytes = st.p2p_bytes;
            m.offline_secs = st.secs_total;
            m.offline_max_noise_bits = st.max_noise_bits;
            sh
        } else {
            let ctx = crate::mole::MCtx::new();
            let v04 = inp.offline == Offline::MalOleV04;
            assert!(!(v04 && base), "the v0.4 profile has no F_p mode");
            let prm = if base {
                crate::mole::MParams::fp(10, 4)
            } else if v04 {
                crate::mole::MParams::v04(10, 10)
            } else {
                crate::mole::MParams::new(10, 10)
            };
            let (sh, st) = crate::mole::gen_triples(&ctx, &prm, &inp.ctx, a, per * gates, &seeds).expect("honest preprocessing does not abort");
            m.offline_mode = if base { "malole_fp".into() } else if v04 { "malole_v04".into() } else { "malole".into() };
            m.offline_broadcast_bytes = st.broadcast_bytes;
            m.offline_p2p_bytes = st.p2p_bytes;
            m.offline_secs = st.secs_total;
            m.offline_max_noise_bits = st.max_noise_bits as f64;
            sh
        };
        for g in 0..gates {
            for l in 0..a {
                let mut v = Vec::with_capacity(3 * per);
                for i in 0..per {
                    let t = sh[l][per * g + i];
                    v.extend_from_slice(&[t[0], t[1], t[2]]);
                }
                if *attack == Attack::BadTriple && g == gates / 2 && l == 0 {
                    v[2] += Fx::ONE; // a malicious party shifts its c-share (detected by the sacrifice)
                }
                tri[l].push(v);
            }
        }
    } else {
        m.offline_mode = "dealer".into();
        // ---- F_Offline: dealer triples (main + κ auxiliary), additive shares
        let rnd = |rng: &mut ChaCha20Rng| if base { Fx::from_base(rng.fp()) } else { rng.fx() };
        for g in 0..gates {
            let mut vals = Vec::with_capacity(3 * per);
            for _ in 0..per {
                let ta = rnd(&mut rng);
                let tb = rnd(&mut rng);
                vals.extend_from_slice(&[ta, tb, ta * tb]);
            }
            if *attack == Attack::BadTriple && g == gates / 2 {
                vals[2] += Fx::ONE;
            }
            let mut shares = vec![vec![Fx::ZERO; 3 * per]; a];
            for (wi, v) in vals.iter().enumerate() {
                let mut acc = Fx::ZERO;
                for (l, sh) in shares.iter_mut().enumerate() {
                    if l + 1 < a {
                        let r = rnd(&mut rng);
                        sh[wi] = r;
                        acc += r;
                    } else {
                        sh[wi] = *v - acc;
                    }
                }
            }
            for (l, sh) in shares.into_iter().enumerate() {
                tri[l].push(sh);
            }
        }
    }
    // ---- witnesses
    let t0 = Instant::now();
    let mut wits: Vec<Vec<Fp>> = Vec::with_capacity(a);
    for l in 0..a {
        let shift = match attack {
            Attack::ShiftInput { party, delta } if *party == l => Some((0usize, *delta)),
            _ => None,
        };
        let mut w = build_witness(&lay, &inp.keys[l], inp.agg, l, &tri[l], shift);
        if let Attack::WrongKey { party } = attack {
            if *party == l {
                // use a fresh key share (not the one committed in the DKG)
                let fresh = rlwe_p::keygen_share(&mut rng, inp.nt, inp.a_poly, p.eta);
                w = build_witness(&lay, &fresh, inp.agg, l, &tri[l], None);
            }
        }
        wits.push(w);
    }
    m.secs_witness = t0.elapsed().as_secs_f64();
    // ---- commit
    let t0 = Instant::now();
    let mut coms: Vec<Committed> = wits
        .iter()
        .map(|w| Committed::commit(&mut rng, lay.lig, w.clone(), lay.m_bits))
        .collect();
    let mut roots: Vec<H> = coms.iter().map(|c| c.root).collect();
    if let Attack::SubstituteRoot { party } = attack {
        // posts a different root than the one it will prove against
        roots[*party][0] ^= 1;
    }
    m.secs_commit = t0.elapsed().as_secs_f64();
    m.rounds += 1;
    // ---- sacrifice (2 rounds)
    let t0 = Instant::now();
    let chi = derive_chi(&inp.ctx, &roots, &lay);
    let mut tr = PublicTranscript {
        ctx: inp.ctx,
        roots: roots.clone(),
        chi: chi.clone(),
        sac_rho: vec![vec![]; a],
        sac_sig: vec![vec![]; a],
        sac_z: vec![vec![]; a],
        bd: vec![vec![]; a],
        be: vec![vec![]; a],
        proofs0: vec![],
        outputs: vec![None; a],
        proofs1: vec![None; a],
    };
    let kk = lay.kappa;
    let nk = gates * kk;
    for l in 0..a {
        for idx in 0..nk {
            let (rf, sf, _) = sacrifice_forms(&lay, l, idx / kk, idx % kk, chi[idx], None, None);
            tr.sac_rho[l].push(rf.eval(&wits[l]));
            tr.sac_sig[l].push(sf.eval(&wits[l]));
        }
    }
    let rho_pub: Vec<Fx> = (0..nk).map(|i| sum_party(&tr.sac_rho, i)).collect();
    let sig_pub: Vec<Fx> = (0..nk).map(|i| sum_party(&tr.sac_sig, i)).collect();
    for l in 0..a {
        for idx in 0..nk {
            let (_, _, zf) = sacrifice_forms(&lay, l, idx / kk, idx % kk, chi[idx], Some(rho_pub[idx]), Some(sig_pub[idx]));
            tr.sac_z[l].push(zf.unwrap().eval(&wits[l]));
        }
    }
    m.rounds += 2;
    for idx in 0..nk {
        let g = idx / kk;
        if !sum_party(&tr.sac_z, idx).is_zero() {
            m.secs_sacrifice = t0.elapsed().as_secs_f64();
            return SessionOutcome {
                decision: None,
                abort: Some(format!("sacrifice check failed at gate {g}")),
                blamed: vec![],
                metrics: m,
            };
        }
    }
    m.secs_sacrifice = t0.elapsed().as_secs_f64();
    // ---- online Beaver evaluation, batch per depth (one broadcast round per depth level)
    let t0 = Instant::now();
    let mut d_pub = vec![Fx::ZERO; gates];
    let mut e_pub = vec![Fx::ZERO; gates];
    for l in 0..a {
        tr.bd[l] = vec![Fx::ZERO; gates];
        tr.be[l] = vec![Fx::ZERO; gates];
    }
    {
        // incremental symbolic evaluation, level by level
        let sched = circ.schedule();
        let mut gate_of = vec![usize::MAX; circ.nodes.len()];
        for (g, &nid) in order.mul_nodes.iter().enumerate() {
            gate_of[nid] = g;
        }
        let mut ex: Vec<Vec<Option<E3>>> = vec![vec![None; circ.nodes.len()]; a];
        for (muls, others) in &sched {
            if !muls.is_empty() {
                m.rounds += 1;
            }
            for &g_node in muls {
                if let Node::Mul(x, y) = circ.nodes[g_node] {
                    let g = gate_of[g_node];
                    for l in 0..a {
                        let xv = ex[l][x].as_ref().unwrap().eval(&wits[l]);
                        let yv = ex[l][y].as_ref().unwrap().eval(&wits[l]);
                        let av = E3::mpc(&lay, lay.triple_var(g, 0)).eval(&wits[l]);
                        let bv = E3::mpc(&lay, lay.triple_var(g, 1)).eval(&wits[l]);
                        let mut dl = xv - av;
                        if let Attack::TamperOpening { party } = attack {
                            if *party == l && g == 0 {
                                dl += Fx::ONE;
                            }
                        }
                        tr.bd[l][g] = dl;
                        tr.be[l][g] = yv - bv;
                    }
                    d_pub[g] = sum_party(&tr.bd, g);
                    e_pub[g] = sum_party(&tr.be, g);
                }
            }
            for &g_node in muls {
                let g = gate_of[g_node];
                for l in 0..a {
                    let aa = E3::mpc(&lay, lay.triple_var(g, 0));
                    let bb = E3::mpc(&lay, lay.triple_var(g, 1));
                    let cc = E3::mpc(&lay, lay.triple_var(g, 2));
                    let mut z = cc.add(&bb.mul_pub(d_pub[g])).add(&aa.mul_pub(e_pub[g]));
                    if l == 0 {
                        z = z.add(&E3::constant(d_pub[g] * e_pub[g]));
                    }
                    z.normalize();
                    ex[l][g_node] = Some(z);
                }
            }
            for &i in others {
                for l in 0..a {
                    let e = match &circ.nodes[i] {
                        Node::Input { owner, index } => {
                            let k = index / lay.ell as usize;
                            let bit = index % lay.ell as usize;
                            if *owner == l {
                                E3::base_var(lay.input_var(k, bit))
                            } else {
                                E3::zero()
                            }
                        }
                        Node::Lin { terms, c } => {
                            let mut acc = if l == 0 {
                                E3::constant(Fx::from_base(Fp::from_i64(*c)))
                            } else {
                                E3::zero()
                            };
                            for (k, j) in terms {
                                acc = acc.add(&ex[l][*j].as_ref().unwrap().scale(Fp::from_i64(*k)));
                            }
                            acc.normalize();
                            acc
                        }
                        Node::Mul(_, _) => unreachable!(),
                    };
                    ex[l][i] = Some(e);
                }
            }
        }
    }
    m.secs_online = t0.elapsed().as_secs_f64();
    // ---- shot-0 proofs
    let t0 = Instant::now();
    let mut proofs0 = Vec::with_capacity(a);
    let mut out_forms = Vec::with_capacity(a);
    for l in 0..a {
        let (mut rows, out) = opening_rows(&circ, &order, &lay, l, &tr, &d_pub, &e_pub, &rho_pub, &sig_pub);
        if let Attack::TamperOpening { party } = attack {
            if *party == l {
                // it proves the value it should have sent: d_0 (first 3 Beaver comps after sacrifice rows)
                let base = 3 * EXT * gates;
                let honest = rows[base].0.eval(&wits[l]);
                rows[base].1 = honest;
            }
        }
        out_forms.push(out);
        let st = TrusteeStatement {
            lay: &lay,
            nt: inp.nt,
            a_poly: inp.a_poly,
            b_j: inp.b_j(l),
            agg: inp.agg,
            j: l,
            ctx: inp.ctx,
            openings: rows,
            include_rshare: true,
        };
        let mut t = Transcript::new("PQWOV/trustee");
        let pr = ligero::prove_shot(&mut rng, &mut coms[l], &st, &mut t);
        proofs0.push((pr, t));
    }
    if let Attack::ReplayProof { party } = attack {
        // replay: a proof generated for a different session context
        let mut other_ctx = inp.ctx;
        other_ctx[0] ^= 0xff;
        let (rows, _) = opening_rows(&circ, &order, &lay, *party, &tr, &d_pub, &e_pub, &rho_pub, &sig_pub);
        let st = TrusteeStatement {
            lay: &lay,
            nt: inp.nt,
            a_poly: inp.a_poly,
            b_j: &inp.keys[*party].share.b_j,
            agg: inp.agg,
            j: *party,
            ctx: other_ctx,
            openings: rows,
            include_rshare: true,
        };
        let mut c2 = Committed::commit(&mut rng, lay.lig, wits[*party].clone(), lay.m_bits);
        let mut t = Transcript::new("PQWOV/trustee");
        let pr = ligero::prove_shot(&mut rng, &mut c2, &st, &mut t);
        proofs0[*party] = (pr, t);
    }
    m.secs_prove = t0.elapsed().as_secs_f64();
    tr.proofs0 = proofs0.iter().map(|(p, _)| p.clone()).collect();
    m.rounds += 1;
    // ---- everyone verifies shot-0 (honest trustees refuse to release outputs otherwise)
    let t0 = Instant::now();
    let v0 = verify_transcript(inp, &circ, &order, &lay, &tr, 0);
    m.secs_verify_all = t0.elapsed().as_secs_f64();
    let fill_sizes = |m: &mut SessionMetrics, tr: &PublicTranscript| {
        // per gate and party: ρ, σ, Z (sacrifice) and d, e (Beaver), each an F_{p^D} element
        let fe = 8 * EXT;
        let online = gates * a * 3 * fe + gates * a * 2 * fe;
        m.online_broadcast_bytes = online;
        m.proof_bytes_per_party = (0..a)
            .map(|l| {
                tr.proofs0.get(l).map(|p| p.bytes()).unwrap_or(0)
                    + tr.proofs1[l].as_ref().map(|p| p.bytes()).unwrap_or(0)
            })
            .collect();
        m.public_transcript_bytes =
            ligero::HLEN * a + online + m.proof_bytes_per_party.iter().sum::<usize>() + fe * a;
    };
    if let Err((reason, blamed)) = v0 {
        fill_sizes(&mut m, &tr);
        return SessionOutcome { decision: None, abort: Some(reason), blamed, metrics: m };
    }
    // ---- outputs (second shot)
    let t0 = Instant::now();
    for l in 0..a {
        if let Attack::WithholdOutput { party } = attack {
            if *party == l {
                continue;
            }
        }
        let mut val = out_forms[l].eval(&wits[l]);
        if let Attack::TamperOutput { party } = attack {
            if *party == l {
                val += Fx::ONE;
            }
        }
        let st = TrusteeStatement {
            lay: &lay,
            nt: inp.nt,
            a_poly: inp.a_poly,
            b_j: inp.b_j(l),
            agg: inp.agg,
            j: l,
            ctx: inp.ctx,
            openings: e3_rows(&lay, &out_forms[l], val),
            include_rshare: false,
        };
        let mut t = proofs0[l].1.clone();
        // a cheating party cannot produce a valid proof for a wrong value; it still posts one
        let tamper_party = match attack {
            Attack::TamperOutput { party } => Some(*party),
            _ => None,
        };
        let pr = if Some(l) == tamper_party {
            let honest = e3_rows(&lay, &out_forms[l], out_forms[l].eval(&wits[l]));
            let st_h = TrusteeStatement { openings: honest, ..st };
            ligero::prove_shot(&mut rng, &mut coms[l], &st_h, &mut t)
        } else {
            ligero::prove_shot(&mut rng, &mut coms[l], &st, &mut t)
        };
        tr.outputs[l] = Some(val);
        tr.proofs1[l] = Some(pr);
    }
    m.secs_prove += t0.elapsed().as_secs_f64();
    m.rounds += 1;
    // ---- public audit (from the transcript only)
    let t0 = Instant::now();
    let res = verify_transcript(inp, &circ, &order, &lay, &tr, 1);
    m.secs_audit = t0.elapsed().as_secs_f64();
    fill_sizes(&mut m, &tr);
    match res {
        Ok(b) => SessionOutcome { decision: b, abort: None, blamed: vec![], metrics: m },
        Err((reason, blamed)) => SessionOutcome { decision: None, abort: Some(reason), blamed, metrics: m },
    }
}

// ===================================================================== end-to-end setup helper
pub struct Election {
    pub params: PaParams,
    pub nt: NegacyclicNtt,
    pub a_poly: Vec<Fp>,
    pub keys: Vec<KeyShareWitness>,
    pub pk: rlwe_p::PublicKey,
}

impl Election {
    pub fn setup(seed: u64, params: PaParams) -> Election {
        let mut rng = ChaCha20Rng::seed_from_u64(seed);
        let nt = NegacyclicNtt::new(params.ring_n);
        let a_poly: Vec<Fp> = (0..params.ring_n).map(|_| rng.fp()).collect();
        let keys: Vec<KeyShareWitness> =
            (0..params.a).map(|_| rlwe_p::keygen_share(&mut rng, &nt, &a_poly, params.eta)).collect();
        let pk = rlwe_p::joint_pk(&a_poly, &keys.iter().map(|k| &k.share).collect::<Vec<_>>());
        Election { params, nt, a_poly, keys, pk }
    }

    /// Encrypt ballots (limb-encoded v*w) and aggregate with the public threshold shift.
    pub fn tally_ciphertext(&self, seed: u64, weights: &[num_bigint::BigUint], votes: &[u64], tau: &num_bigint::BigUint) -> (Ct, f64) {
        use rayon::prelude::*;
        let p = &self.params;
        let t0 = Instant::now();
        let cts: Vec<Ct> = (0..weights.len())
            .into_par_iter()
            .map(|i| {
                let mut rng = ChaCha20Rng::seed_from_u64(seed ^ ((i as u64 + 1) * 0x9E37_79B9));
                let x = if votes[i] == 1 { weights[i].clone() } else { num_bigint::BigUint::from(0u32) };
                let msg = crate::ballot::limbs(&x, p.beta, p.k_limbs);
                rlwe_p::encrypt(&mut rng, &self.nt, &self.pk, &msg, p.ell_p, p.eta).0
            })
            .collect();
        let secs = t0.elapsed().as_secs_f64();
        let refs: Vec<&Ct> = cts.iter().collect();
        let shift = p.shift_digits(tau);
        (rlwe_p::aggregate(&refs, p.ring_n, &shift, p.ell_p), secs)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_bigint::BigUint;

    fn small_election(a: usize, lw: u32, n: usize) -> (Election, Vec<BigUint>, Vec<u64>) {
        let params = PaParams::derive(n, a, lw, 1024, 2).unwrap();
        let el = Election::setup(1, params);
        let mut rng = ChaCha20Rng::seed_from_u64(2);
        let weights: Vec<BigUint> = (0..n).map(|_| BigUint::from(rng.gen_range(1u64..(1u64 << lw.min(60))))).collect();
        let votes: Vec<u64> = (0..n).map(|_| rng.gen_range(0..2)).collect();
        (el, weights, votes)
    }

    fn run(el: &Election, weights: &[BigUint], votes: &[u64], tau: &BigUint, attack: &Attack) -> SessionOutcome {
        let (agg, _) = el.tally_ciphertext(3, weights, votes, tau);
        let inp = SessionInput {
            params: &el.params,
            nt: &el.nt,
            a_poly: &el.a_poly,
            keys: &el.keys,
            agg: &agg,
            ctx: ctx_digest(&[b"test", &tau.to_bytes_le()]),
            adder: Adder::Ripple,
            lig_ell: 256,
            lig_t: 24,
            offline: Offline::Dealer,
            b_pub: &[],
            mpc: MpcField::Ext,
        };
        run_session(&inp, attack, 7)
    }

    /// T005 (spec §27): decision MPC over F_p with κ = 5 sacrifice checks per gate — honest
    /// sessions decide correctly at the threshold boundaries; a bad triple and an input shift
    /// are still caught.
    #[test]
    fn base_field_mpc_sessions() {
        let (el, weights, votes) = small_election(3, 8, 6);
        let w: BigUint = weights.iter().zip(&votes).filter(|(_, v)| **v == 1).map(|(x, _)| x.clone()).sum();
        let run_fp = |tau: &BigUint, attack: &Attack, offline: Offline| {
            let (agg, _) = el.tally_ciphertext(3, &weights, &votes, tau);
            let inp = SessionInput {
                params: &el.params,
                nt: &el.nt,
                a_poly: &el.a_poly,
                keys: &el.keys,
                agg: &agg,
                ctx: ctx_digest(&[b"test-fp", &tau.to_bytes_le()]),
                adder: Adder::Ripple,
                lig_ell: 256,
                lig_t: 24,
                offline,
                b_pub: &[],
                mpc: MpcField::Base { kappa: 5 },
            };
            run_session(&inp, attack, 11)
        };
        for (tau, want) in [(w.clone(), true), (&w + 1u32, false)] {
            let o = run_fp(&tau, &Attack::None, Offline::Dealer);
            assert_eq!(o.decision, Some(want), "dealer, tau = {tau}: {:?}", o.abort);
        }
        let o = run_fp(&w, &Attack::BadTriple, Offline::Dealer);
        assert!(o.decision.is_none() && o.abort.unwrap().contains("sacrifice"));
        let o = run_fp(&w, &Attack::ShiftInput { party: 1, delta: 1 }, Offline::Dealer);
        assert!(o.decision.is_none() && o.blamed == vec![1]);
        let o = run_fp(&w, &Attack::None, Offline::MalOle);
        assert_eq!(o.decision, Some(true), "malicious OLE (F_p triples): {:?}", o.abort);
        assert_eq!(o.metrics.offline_mode, "malole_fp");
    }

    #[test]
    fn honest_session_boundaries() {
        let (el, weights, votes) = small_election(3, 8, 6);
        let w: BigUint = weights.iter().zip(&votes).filter(|(_, v)| **v == 1).map(|(x, _)| x.clone()).sum();
        let mut taus = vec![w.clone(), w.clone() + 1u32, BigUint::from(0u32)];
        if w > BigUint::from(0u32) {
            taus.push(w.clone() - 1u32);
        }
        for tau in taus {
            let out = run(&el, &weights, &votes, &tau, &Attack::None);
            assert_eq!(out.abort, None, "{:?}", out.abort);
            assert_eq!(out.decision, Some(tau <= w), "tau={tau}");
        }
    }

    #[test]
    fn attacks_detected() {
        let (el, weights, votes) = small_election(3, 8, 6);
        let tau = BigUint::from(100u32);
        for (att, expect_blame) in [
            (Attack::ShiftInput { party: 1, delta: 16 }, Some(1)),
            (Attack::WrongKey { party: 2 }, Some(2)),
            (Attack::TamperOpening { party: 0 }, Some(0)),
            (Attack::SubstituteRoot { party: 1 }, Some(1)),
            (Attack::ReplayProof { party: 2 }, Some(2)),
            (Attack::WithholdOutput { party: 0 }, Some(0)),
            (Attack::TamperOutput { party: 1 }, Some(1)),
            (Attack::BadTriple, None),
        ] {
            let out = run(&el, &weights, &votes, &tau, &att);
            assert!(out.decision.is_none(), "{att:?} not detected");
            if let Some(b) = expect_blame {
                assert_eq!(out.blamed, vec![b], "{att:?}: {:?}", out.abort);
            }
        }
    }
}
