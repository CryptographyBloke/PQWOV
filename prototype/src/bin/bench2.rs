//! T002 benchmark driver (Π_PA-DtD). One configuration per process.
//! Modes:
//!   --pa N:LW:A:TAUMODE:ADDER      honest session; TAUMODE in {W, Wm1, Wp1, half}; ADDER ripple|sklansky
//!   --attacks N:LW:A               every attack, detection + blame
//!   --ballotproof N:LW             Ligero proof of the ballot encryption relation (linear + bits)
//! Common: --seed S --ring R (default 4096) --ligell L (default 2048) --t T (default 866 = T003 QROM budget;
//!         548 under feature ext3)
//! T003: --ballotfull N:LW:DEPTH  complete anonymous ballot relation (Poseidon2 Merkle, nullifier, v·w,
//!         integer rounding, RLWE) proven with Ligero; prints JSON with sizes and timings.

use pqwov::field::FieldRng;
use num_bigint::BigUint;
use pqwov::circuit::Adder;
use pqwov::field::Fp;
use pqwov::ligero::{self, Committed, SparseStatement, Transcript, VerifierCtx};
use pqwov::pa::{self, Attack, Election, PaParams, SessionInput};
use pqwov::rlwe_p;
use rand::{Rng, SeedableRng};
use rand_chacha::ChaCha20Rng;
use std::time::Instant;

fn peak_rss_kb() -> u64 {
    std::fs::read_to_string("/proc/self/status")
        .ok()
        .and_then(|s| {
            s.lines()
                .find(|l| l.starts_with("VmHWM:"))
                .and_then(|l| l.split_whitespace().nth(1).and_then(|x| x.parse().ok()))
        })
        .unwrap_or(0)
}

fn rand_weight<R: Rng>(rng: &mut R, lw: u32) -> BigUint {
    loop {
        let nbytes = (lw as usize).div_ceil(8);
        let mut b = vec![0u8; nbytes];
        rng.fill(&mut b[..]);
        let mut w = BigUint::from_bytes_le(&b);
        w %= BigUint::from(1u32) << lw as usize;
        if w > BigUint::from(0u32) {
            return w;
        }
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let get = |k: &str| args.iter().position(|a| a == k).map(|i| args[i + 1].clone());
    let seed: u64 = get("--seed").unwrap_or("1".into()).parse().unwrap();
    let ring: usize = get("--ring").unwrap_or("4096".into()).parse().unwrap();
    let lig_ell: usize = get("--ligell").unwrap_or("2048".into()).parse().unwrap();
    let default_t = if pqwov::field::EXT == 3 { "548" } else { "899" }; // T004: union over ≤ 1051 proofs per election (experiments/T004/budget.py)
    let offline = match get("--offline").as_deref() {
        Some("ole") => pa::Offline::Ole,
        Some("malole") => pa::Offline::MalOle,
        Some("malole_v04") => pa::Offline::MalOleV04,
        _ => pa::Offline::Dealer,
    };
    let lig_t: usize = get("--t").unwrap_or(default_t.into()).parse().unwrap();
    // T005 (spec §27): `--mpc fp` runs the decision MPC over F_p with κ = 5 sacrifice checks per gate
    let mpc = if get("--mpc").as_deref() == Some("fp") { pa::MpcField::Base { kappa: 5 } } else { pa::MpcField::Ext };

    if let Some(spec) = get("--rshare") {
        // B3b component: per-trustee proof of R_key ∧ R_phase ∧ R_round only (no MPC openings)
        let parts: Vec<usize> = spec.split(':').map(|x| x.parse().unwrap()).collect();
        rshare_only(parts[0], parts[1] as u32, parts[2], ring, lig_ell, lig_t, seed);
        return;
    }
    if let Some(spec) = get("--ballotfull") {
        let parts: Vec<usize> = spec.split(':').map(|x| x.parse().unwrap()).collect();
        ballot_full(parts[0], parts[1] as u32, parts[2], ring, lig_ell, lig_t, seed, get("--threads").map(|x| x.parse().unwrap()).unwrap_or(1));
        return;
    }
    if let Some(spec) = get("--ballotproof") {
        let p: Vec<&str> = spec.split(':').collect();
        let n: usize = p[0].parse().unwrap();
        let lw: u32 = p[1].parse().unwrap();
        ballot_proof(n, lw, ring, lig_ell, lig_t, seed);
        return;
    }
    let (spec, attacks) = if let Some(s) = get("--pa") {
        (s, false)
    } else if let Some(s) = get("--attacks") {
        (s, true)
    } else {
        eprintln!("usage: see source");
        return;
    };
    let p: Vec<&str> = spec.split(':').collect();
    let n: usize = p[0].parse().unwrap();
    let lw: u32 = p[1].parse().unwrap();
    let a: usize = p[2].parse().unwrap();
    let params = PaParams::derive(n, a, lw, ring, 2).expect("no parameters");
    let t_setup = Instant::now();
    let el = Election::setup(seed, params.clone());
    let secs_setup = t_setup.elapsed().as_secs_f64();
    let mut rng = ChaCha20Rng::seed_from_u64(seed ^ 0x55);
    let weights: Vec<BigUint> = (0..n).map(|_| rand_weight(&mut rng, lw)).collect();
    let votes: Vec<u64> = (0..n).map(|_| rng.gen_range(0..2)).collect();
    let mut w = BigUint::from(0u32);
    for (x, v) in weights.iter().zip(&votes) {
        if *v == 1 {
            w += x;
        }
    }
    let total: BigUint = weights.iter().sum();
    if attacks {
        let tau = &total / 2u32;
        let mut res = Vec::new();
        for att in [
            Attack::None,
            Attack::ShiftInput { party: 1 % a, delta: 1 << params.gamma },
            Attack::ShiftInput { party: 1 % a, delta: 1 },
            Attack::WrongKey { party: a - 1 },
            Attack::TamperOpening { party: 0 },
            Attack::BadTriple,
            Attack::SubstituteRoot { party: 1 % a },
            Attack::ReplayProof { party: a - 1 },
            Attack::WithholdOutput { party: 0 },
            Attack::TamperOutput { party: 1 % a },
        ] {
            let (agg, _) = el.tally_ciphertext(seed, &weights, &votes, &tau);
            let ctx = pa::ctx_digest(&[b"bench", &seed.to_le_bytes(), &tau.to_bytes_le()]);
            let inp = SessionInput {
                params: &el.params,
                nt: &el.nt,
                a_poly: &el.a_poly,
                keys: &el.keys,
                agg: &agg,
                ctx,
                adder: Adder::Ripple,
                lig_ell,
                lig_t,
                offline,
                b_pub: &[],
                mpc,
            };
            let t0 = Instant::now();
            let out = pa::run_session(&inp, &att, seed + 11);
            res.push(serde_json::json!({
                "attack": format!("{att:?}"), "decision": out.decision, "abort": out.abort,
                "blamed": out.blamed, "secs": t0.elapsed().as_secs_f64(),
                "expected_honest": tau <= w,
            }));
        }
        println!("{}", serde_json::json!({"mode": "attacks", "n": n, "lw": lw, "a": a,
            "params": el.params, "results": res, "peak_rss_kb": peak_rss_kb(), "seed": seed}));
        return;
    }
    let tau = match p[3] {
        "W" => w.clone(),
        "Wm1" => {
            if w > BigUint::from(0u32) {
                w.clone() - 1u32
            } else {
                w.clone()
            }
        }
        "Wp1" => w.clone() + 1u32,
        _ => &total / 2u32,
    };
    let adder = if p.get(4) == Some(&"sklansky") { Adder::Sklansky } else { Adder::Ripple };
    let (agg, secs_ballots) = el.tally_ciphertext(seed, &weights, &votes, &tau);
    let ctx = pa::ctx_digest(&[b"bench", &seed.to_le_bytes(), &tau.to_bytes_le()]);
    let inp = SessionInput {
        params: &el.params,
        nt: &el.nt,
        a_poly: &el.a_poly,
        keys: &el.keys,
        agg: &agg,
        ctx,
        adder,
        lig_ell,
        lig_t,
        offline,
        b_pub: &[],
        mpc,
    };
    let t0 = Instant::now();
    let out = pa::run_session(&inp, &Attack::None, seed + 7);
    let secs_session = t0.elapsed().as_secs_f64();
    let expected = tau <= w;
    println!(
        "{}",
        serde_json::json!({
            "mode": "pa", "n": n, "lw": lw, "a": a, "tau_mode": p[3], "adder": format!("{adder:?}"),
            "params": el.params, "tau": tau.to_string(), "tally": w.to_string(),
            "expected": expected, "decision": out.decision, "ok": out.decision == Some(expected),
            "abort": out.abort, "metrics": out.metrics,
            "ballot_ct_bytes": 16 * ring, "secs_setup": secs_setup,
            "secs_ballot_encrypt_total": secs_ballots, "secs_session": secs_session,
            "threads": rayon::current_num_threads(), "peak_rss_kb": peak_rss_kb(), "seed": seed,
        })
    );
}

/// Ligero proof of the (linear part of the) ballot relation:
///   c0 = b u + e1 + sum_k enc(x_k) X^k,  c1 = a u + e2,  u ternary, e1,e2 CBD(2), x_k = sum 2^i xbits.
/// The plaintext-encoding uses round(q x / M) which is not linear in x; we prove the variant
/// c0 - sum_k x_k * Delta_k - rho_k ... — here we use the exact linear map x -> floor(q/M) x
/// (a valid BFV encoding with Delta = floor(q/M)) to keep the relation linear, and report size.
/// Membership/nullifier hashing is NOT included (estimated separately).
fn ballot_proof(n_voters: usize, lw: u32, ring: usize, lig_ell: usize, lig_t: usize, seed: u64) {
    let params = PaParams::derive(n_voters, 5, lw, ring, 2).expect("params");
    let el = Election::setup(seed, params.clone());
    let mut rng = ChaCha20Rng::seed_from_u64(seed);
    let nn = ring;
    let eta = 2usize;
    let delta = Fp::new((pqwov::field::P as u128 / (1u128 << params.ell_p)) as u64);
    // witness layout: u+ (N), u- (N), e1 bits (4N), e2 bits (4N), x bits (K*beta)
    let kb = params.k_limbs * params.beta as usize;
    let nbits = 10 * nn + kb;
    let m_bits = nbits.div_ceil(lig_ell);
    let total = m_bits * lig_ell;
    let mut w = vec![Fp::ZERO; total];
    let u: Vec<i8> = rlwe_p::sample_ternary(&mut rng, nn);
    let (e1, e1b) = rlwe_p::sample_cbd_bits(&mut rng, nn, 2);
    let (e2, e2b) = rlwe_p::sample_cbd_bits(&mut rng, nn, 2);
    let x: Vec<u64> = (0..params.k_limbs).map(|_| rng.gen_range(0..(1u64 << params.beta))).collect();
    for t in 0..nn {
        w[t] = Fp::new((u[t] == 1) as u64);
        w[nn + t] = Fp::new((u[t] == -1) as u64);
        for i in 0..2 * eta {
            w[2 * nn + i * nn + t] = Fp::new(e1b[i][t] as u64);
            w[6 * nn + i * nn + t] = Fp::new(e2b[i][t] as u64);
        }
    }
    for k in 0..params.k_limbs {
        for i in 0..params.beta as usize {
            w[10 * nn + k * params.beta as usize + i] = Fp::new((x[k] >> i) & 1);
        }
    }
    let uf = rlwe_p::to_fp(&u);
    let bu = el.nt.mul(&el.pk.b, &uf);
    let au = el.nt.mul(&el.pk.a, &uf);
    let mut c0: Vec<Fp> = bu.iter().zip(&e1).map(|(a, b)| *a + Fp::from_i64(*b as i64)).collect();
    for k in 0..params.k_limbs {
        c0[k] += delta * Fp::new(x[k]);
    }
    let c1: Vec<Fp> = au.iter().zip(&e2).map(|(a, b)| *a + Fp::from_i64(*b as i64)).collect();
    // explicit sparse statement is O(N^2): instead build it via dense rows of the negacyclic matrices
    // only for verification-size accounting we use a structured statement:
    let st = BallotStatement { nn, k: params.k_limbs, beta: params.beta as usize, delta, a: &el.pk.a, b: &el.pk.b, c0: &c0, c1: &c1, nt: &el.nt };
    let lp = ligero::Params::new(lig_ell, lig_t, 1);
    let t0 = Instant::now();
    let mut com = Committed::commit(&mut rng, lp, w, m_bits);
    let mut tr = Transcript::new("PQWOV/ballot");
    let pr = ligero::prove_shot(&mut rng, &mut com, &st, &mut tr);
    let secs_prove = t0.elapsed().as_secs_f64();
    let v = VerifierCtx::new(lp, m_bits, m_bits, com.root);
    let t1 = Instant::now();
    let mut tv = Transcript::new("PQWOV/ballot");
    let ok = ligero::verify_shot(&v, &st, &pr, &mut tv).is_ok();
    let secs_verify = t1.elapsed().as_secs_f64();
    let _ = SparseStatement { rows: vec![], tag: vec![] };
    println!(
        "{}",
        serde_json::json!({"mode": "ballotproof", "n": n_voters, "lw": lw, "ring": ring, "ok": ok,
            "witness_len": total, "rows": m_bits, "proof_bytes": pr.bytes() + 32,
            "secs_prove": secs_prove, "secs_verify": secs_verify,
            "lig": lp, "soundness_log2": lp.soundness_log2(),
            "note": "linear encryption relation + bit decompositions only; registry membership, nullifier and v*w products not included",
            "peak_rss_kb": peak_rss_kb()})
    );
}

struct BallotStatement<'a> {
    nn: usize,
    k: usize,
    beta: usize,
    delta: Fp,
    a: &'a [Fp],
    b: &'a [Fp],
    c0: &'a [Fp],
    c1: &'a [Fp],
    nt: &'a pqwov::ntt::NegacyclicNtt,
}

impl ligero::LinearStatement for BallotStatement<'_> {
    fn num_constraints(&self) -> usize {
        2 * self.nn
    }
    fn apply_transpose(&self, r: &[pqwov::field::Fx], wit_len: usize) -> (Vec<pqwov::field::Fx>, pqwov::field::Fx) {
        use pqwov::field::Fx;
        use pqwov::ntt::negacyclic_transpose_apply_x;
        let nn = self.nn;
        let mut v = vec![Fx::ZERO; wit_len];
        let mut rhs = Fx::ZERO;
        let r0 = &r[..nn];
        let r1 = &r[nn..2 * nn];
        // rows c0: b*u + e1 + delta*x = c0 ; rows c1: a*u + e2 = c1
        let vb = negacyclic_transpose_apply_x(self.nt, self.b, r0);
        let va = negacyclic_transpose_apply_x(self.nt, self.a, r1);
        for t in 0..nn {
            let s = vb[t] + va[t];
            v[t] += s;
            v[nn + t] = v[nn + t] - s;
            for i in 0..2 {
                v[2 * nn + 2 * i * nn + t] += r0[t];
                v[2 * nn + (2 * i + 1) * nn + t] = v[2 * nn + (2 * i + 1) * nn + t] - r0[t];
                v[6 * nn + 2 * i * nn + t] += r1[t];
                v[6 * nn + (2 * i + 1) * nn + t] = v[6 * nn + (2 * i + 1) * nn + t] - r1[t];
            }
            rhs += r0[t].mul_base(self.c0[t]) + r1[t].mul_base(self.c1[t]);
        }
        for k in 0..self.k {
            let mut pw = Fp::ONE;
            for i in 0..self.beta {
                v[10 * nn + k * self.beta + i] += r0[k].mul_base(self.delta * pw);
                pw = pw * Fp(2);
            }
        }
        (v, rhs)
    }
    fn check(&self, _w: &[Fp]) -> bool {
        true
    }
    fn digest(&self) -> Vec<u8> {
        let mut v = ligero::fp_bytes(self.c0);
        v.extend(ligero::fp_bytes(self.c1));
        v
    }
}

/// T003: complete ballot relation (R_ballot, spec §15) proven and verified with Ligero.
#[allow(clippy::too_many_arguments)]
fn ballot_full(n_voters: usize, lw: u32, depth: usize, ring: usize, lig_ell: usize, lig_t: usize, seed: u64, threads: usize) {
    use pqwov::ballot_full::*;
    use pqwov::field::Fp;
    use pqwov::ntt::NegacyclicNtt;
    use pqwov::rlwe_p;
    use rand::{Rng, SeedableRng};
    use rand_chacha::ChaCha20Rng;
    use std::time::Instant;
    let pp = pqwov::pa::PaParams::derive(n_voters, 5, lw, ring, 2).expect("no parameter set");
    let bp = BallotParams {
        ring_n: ring,
        eta: 2,
        depth,
        lw,
        beta: pp.beta,
        k_limbs: pp.k_limbs,
        ell_p: pp.ell_p,
        lig_ell,
        lig_t,
    };
    let mut rng = ChaCha20Rng::seed_from_u64(seed);
    let nt = NegacyclicNtt::new(ring);
    let a: Vec<Fp> = (0..ring).map(|_| rng.fp()).collect();
    let ks = rlwe_p::keygen_share(&mut rng, &nt, &a, 2);
    let pk = rlwe_p::joint_pk(&a, &[&ks.share]);
    // registry with n_voters registered credentials
    let t0 = Instant::now();
    let mut reg = Registry::new(depth);
    let mut voters = Vec::new();
    for i in 0..n_voters.min(64) {
        let sigma = [0; 4].map(|_| rng.fp());
        let w: Vec<bool> = (0..lw as usize).map(|_| rng.gen::<bool>()).collect();
        reg.insert(i, leaf_of(&cred_of(&sigma), &w));
        voters.push(VoterSecret { sigma, w_bits: w, index: i });
    }
    let secs_registry = t0.elapsed().as_secs_f64();
    let poll = [Fp(2026), Fp(12)];
    let ctx = b"bench-ballotfull";
    let (publ, wit) = honest_witness(&mut rng, &bp, &nt, &pk, &reg, &voters[0], true, poll);
    let t1 = Instant::now();
    let sq0 = pqwov::ligero::SQUEEZES.load(std::sync::atomic::Ordering::Relaxed);
    let (pr, st) = prove(&mut rng, &bp, &nt, &pk, &publ, &wit, ctx);
    let secs_prove = t1.elapsed().as_secs_f64();
    let fs_squeezes_prove = pqwov::ligero::SQUEEZES.load(std::sync::atomic::Ordering::Relaxed) - sq0;
    let t2 = Instant::now();
    let ok = verify(&bp, &nt, &pk, &publ, &pr, ctx).is_ok();
    let secs_verify = t2.elapsed().as_secs_f64();
    // parallel throughput: verify `threads` copies concurrently (rayon)
    let tp = Instant::now();
    let nver = threads.max(1) * 2;
    let pool = rayon::ThreadPoolBuilder::new().num_threads(threads.max(1)).build().unwrap();
    let all_ok = pool.install(|| {
        use rayon::prelude::*;
        (0..nver).into_par_iter().all(|_| verify(&bp, &nt, &pk, &publ, &pr, ctx).is_ok())
    });
    let secs_par = tp.elapsed().as_secs_f64();
    let ct_bytes = pqwov::rlwe_p::Ct::bytes(&publ.ct);
    let lp = pqwov::ligero::Params::new(lig_ell, lig_t, 1);
    let out = serde_json::json!({
        "mode": "ballotfull", "n": n_voters, "lw": lw, "depth": depth, "ring": ring,
        "ext": pqwov::field::EXT, "hash_bytes": pqwov::ligero::HLEN,
        "params": bp, "lig": lp, "lig_rbr_log2": lp.rbr_log2(),
        "rows": st.rows, "bits": st.n_bits, "mults": st.n_mul, "free": st.n_free, "lin_constraints": st.n_lin,
        "proof_bytes": pr.bytes(), "ct_bytes": ct_bytes, "fs_squeezes_prove": fs_squeezes_prove,
        "secs_registry_64": secs_registry, "secs_prove": secs_prove, "secs_verify": secs_verify,
        "verify_threads": threads, "verifies_in_parallel": nver, "secs_parallel_verify": secs_par,
        "verify_throughput_per_s": nver as f64 / secs_par,
        "ok": ok && all_ok, "peak_rss_kb": peak_rss_kb(),
    });
    println!("{}", out);
}

/// B3b component measurement: the input-consistency proof alone (R_key ∧ R_phase ∧ R_round), i.e.
/// what a generic PA-MPC with local rounding would additionally need per trustee and session.
fn rshare_only(n: usize, lw: u32, a: usize, ring: usize, lig_ell: usize, lig_t: usize, seed: u64) {
    use pqwov::ligero::{self, Committed, Transcript, VerifierCtx};
    use std::time::Instant;
    let params = pa::PaParams::derive(n, a, lw, ring, 2).expect("params");
    let el = pa::Election::setup(seed, params.clone());
    let mut rng = rand_chacha::ChaCha20Rng::seed_from_u64(seed);
    let weights: Vec<num_bigint::BigUint> = (0..n).map(|_| num_bigint::BigUint::from(rand::Rng::gen::<u64>(&mut rng) >> (64 - lw.min(63)))).collect();
    let votes: Vec<u64> = (0..n).map(|_| rand::Rng::gen_range(&mut rng, 0..2)).collect();
    let tau = num_bigint::BigUint::from(1u8);
    let (agg, _) = el.tally_ciphertext(seed, &weights, &votes, &tau);
    let lay = pa::Layout::new(params.ring_n, params.eta as usize, params.k_limbs, params.ell, 0, lig_ell, lig_t);
    let ctx = pa::ctx_digest(&[b"rshare", &seed.to_le_bytes()]);
    let w = pa::build_witness(&lay, &el.keys[0], &agg, 0, &[], None);
    let st = pa::TrusteeStatement { lay: &lay, nt: &el.nt, a_poly: &el.a_poly, b_j: &el.keys[0].share.b_j, agg: &agg, j: 0, ctx, openings: vec![], include_rshare: true };
    let t0 = Instant::now();
    let mut com = Committed::commit(&mut rng, lay.lig, w, lay.m_bits);
    let mut tr = Transcript::new("PQWOV/trustee");
    let pr = ligero::prove_shot(&mut rng, &mut com, &st, &mut tr);
    let secs_prove = t0.elapsed().as_secs_f64();
    let t1 = Instant::now();
    let v = VerifierCtx::new(lay.lig, lay.total / lay.lig.ell, lay.m_bits, com.root);
    let mut tv = Transcript::new("PQWOV/trustee");
    let ok = ligero::verify_shot(&v, &st, &pr, &mut tv).is_ok();
    let out = serde_json::json!({"mode": "rshare_only", "n": n, "lw": lw, "a": a, "ext": pqwov::field::EXT, "t": lig_t,
        "rows": lay.total / lay.lig.ell, "proof_bytes": pr.bytes() + ligero::HLEN, "secs_prove": secs_prove,
        "secs_verify": t1.elapsed().as_secs_f64(), "ok": ok});
    println!("{}", out);
}
