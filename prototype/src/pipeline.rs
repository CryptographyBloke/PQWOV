//! End-to-end pipeline: Setup → Register → BallotGen/Admission → Seal → Evaluate →
//! RoundShare → DecCirc (ideal F_DMPC or semi-honest lattice gates) → Release → PublicVerify.
//! Spec: spec/pq-wov-spec.md §4–§5.

use crate::ballot::{self, Ballot, Credential, Registry, Witness, H256};
use crate::board::{pk_hash, Board, Context};
use crate::circuit::{build_dec_circuit, word_bits, Adder, CircuitStats, DecShape};
use crate::gates::{self, BitKey, EngineCfg, EngineStats};
use crate::params::Params;
use crate::rlwe::{self, Ct, KeyShare, PublicKey};
use num_bigint::BigUint;
use rand::{Rng, SeedableRng};
use rand_chacha::ChaCha20Rng;
use rayon::prelude::*;
use serde::Serialize;
use std::time::Instant;

pub struct Setup {
    pub params: Params,
    pub pk: PublicKey,
    pub shares: Vec<KeyShare>,
    pub creds: Vec<Credential>,
    pub registry: Registry,
    pub ctx: Context,
}

pub fn setup<R: Rng>(rng: &mut R, params: Params, weights: &[BigUint], tau: BigUint) -> Setup {
    params.setup_valid().expect("SetupValid");
    let (pk, shares) = rlwe::dkg(rng, params.a, params.ring_n, params.eta);
    let creds: Vec<Credential> = weights
        .iter()
        .map(|w| {
            let mut s = [0u8; 32];
            rng.fill(&mut s);
            Credential { secret: s, weight: w.clone() }
        })
        .collect();
    let registry = Registry::build(&creds);
    let mut poll_id = [0u8; 32];
    rng.fill(&mut poll_id);
    let ctx = Context {
        poll_id,
        root: registry.root(),
        tau,
        pk_hash: pk_hash(&pk),
        capacity: params.n,
    };
    Setup { params, pk, shares, creds, registry, ctx }
}

/// Voters cast ballots (parallel, per-voter deterministic RNG from `seed`).
pub fn cast_all(s: &Setup, votes: &[u64], seed: u64) -> Vec<(Ballot, Witness)> {
    (0..votes.len())
        .into_par_iter()
        .map(|i| {
            let mut rng = ChaCha20Rng::seed_from_u64(seed ^ ((i as u64 + 1) * 0x9E37_79B9_7F4A_7C15));
            ballot::cast(&mut rng, &s.params, &s.pk, &s.registry, &s.creds[i], i, votes[i], &s.ctx.poll_id)
        })
        .collect()
}

/// Rounded phase shares of all trustees: inputs[j][k*ell + i] = bit i of h_{j,k}.
pub fn round_shares(p: &Params, agg: &Ct, shares: &[KeyShare]) -> Vec<Vec<bool>> {
    let ell = p.ell() as usize;
    shares
        .par_iter()
        .enumerate()
        .map(|(j, ks)| {
            let mut bits = Vec::with_capacity(p.k_limbs * ell);
            for k in 0..p.k_limbs {
                let phi = rlwe::phase_share_coeff(agg, &ks.s, j, k);
                let h = rlwe::round_share(phi, p.r, p.ell());
                bits.extend(word_bits(h, ell));
            }
            bits
        })
        .collect()
}

pub fn dec_shape(p: &Params) -> DecShape {
    DecShape {
        a: p.a,
        k_limbs: p.k_limbs,
        ell: p.ell() as usize,
        gamma: p.gamma as usize,
        beta: p.beta as usize,
        width: p.width as usize,
    }
}

pub fn agg_digest(ct: &Ct) -> H256 {
    let mut v = Vec::with_capacity(16 * ct.c0.len());
    for x in ct.c0.iter().chain(ct.c1.iter()) {
        v.extend_from_slice(&x.to_le_bytes());
    }
    ballot::hash("PQWOV/agg", &[&v])
}

/// Transcript of a tally (what PublicVerify consumes). Trustee-share NIZKs and DMPC NIZKs are
/// not implemented (fields record their absence explicitly).
pub struct Transcript {
    pub seal: H256,
    pub agg_digest: H256,
    pub b: bool,
    pub nizk_trustee_shares: Option<()>,
    pub nizk_dmpc: Option<()>,
}

#[derive(Debug, Serialize, Default)]
pub struct VerifyReport {
    pub setup_valid: bool,
    pub admission_replay: bool,
    pub binding: bool,
    pub aggregate: bool,
    pub claim: bool,
    pub unimplemented_checks: Vec<String>,
    pub secs: f64,
}

/// PublicVerify (implemented parts). Admission replay uses the witness oracle as a stand-in for
/// NIZK verification (PO-ZK-B); trustee-share and DMPC NIZK checks are reported as unimplemented.
pub fn public_verify(
    s: &Setup,
    ballots: &[Ballot],
    witnesses: &[Witness],
    tr: &Transcript,
) -> VerifyReport {
    let t0 = Instant::now();
    let mut r = VerifyReport { setup_valid: s.params.setup_valid().is_ok(), ..Default::default() };
    // replay admission
    let mut seen = std::collections::HashSet::new();
    let rel_ok = ballots.par_iter().zip(witnesses.par_iter()).all(|(b, w)| {
        ballot::relation_check(&s.params, &s.pk, &s.ctx.root, &s.ctx.poll_id, b, w).is_ok()
    });
    let uniq = ballots.iter().all(|b| seen.insert(b.nullifier));
    r.admission_replay = rel_ok && uniq && ballots.len() <= s.params.n;
    r.binding = Board::recompute_seal(&s.ctx, ballots) == tr.seal;
    let refs: Vec<&Ct> = ballots.iter().map(|b| &b.ct).collect();
    let agg = rlwe::aggregate(&refs, s.params.ring_n, s.params.k_limbs, s.params.delta_log());
    r.aggregate = agg_digest(&agg) == tr.agg_digest;
    r.claim = true;
    if tr.nizk_trustee_shares.is_none() {
        r.unimplemented_checks.push("NIZK of correctly rounded phase shares (PO-ZK-T)".into());
    }
    if tr.nizk_dmpc.is_none() {
        r.unimplemented_checks.push("DMPC transcript NIZKs (PO-DMPC)".into());
    }
    r.secs = t0.elapsed().as_secs_f64();
    r
}

#[derive(Debug, Serialize)]
pub struct RunReport {
    pub n: usize,
    pub lw: u32,
    pub a: usize,
    pub pattern: String,
    pub params: Params,
    pub tau: String,
    pub tally: String,
    pub expected: bool,
    pub decided_ideal: bool,
    pub ok_ideal: bool,
    pub decided_lattice: Option<bool>,
    pub circuit_ripple: CircuitStats,
    pub circuit_sklansky: CircuitStats,
    pub ballot_ct_bytes: usize,
    pub secs_setup: f64,
    pub secs_ballotgen_total: f64,
    pub threads: usize,
    pub secs_admission_total: f64,
    pub secs_seal: f64,
    pub secs_aggregate: f64,
    pub secs_round_shares: f64,
    pub secs_circuit_build: f64,
    pub secs_ideal_eval: f64,
    pub max_agg_noise_log2: f64,
    pub noise_tolerance_log2: f64,
    pub verify: VerifyReport,
    pub lattice: Option<EngineStats>,
    pub extra_tau_checks: Vec<(String, bool, bool)>,
}

/// One full run. `extra_taus` are re-checked on the same board (boundary tests).
#[allow(clippy::too_many_arguments)]
pub fn run(
    seed: u64,
    n: usize,
    a: usize,
    lw: u32,
    weights: Vec<BigUint>,
    votes: Vec<u64>,
    tau: BigUint,
    extra_taus: Vec<BigUint>,
    pattern: &str,
    lattice: Option<(usize, u32, Adder)>,
) -> RunReport {
    let mut rng = ChaCha20Rng::seed_from_u64(seed);
    let params = Params::derive(n, a, lw, 4096, 2).expect("no parameters");
    let t = Instant::now();
    let s = setup(&mut rng, params.clone(), &weights, tau.clone());
    let secs_setup = t.elapsed().as_secs_f64();

    let t = Instant::now();
    let cast = cast_all(&s, &votes, seed);
    let secs_ballotgen_total = t.elapsed().as_secs_f64();

    let t = Instant::now();
    let mut board = Board::new(s.ctx.clone());
    let mut witnesses = Vec::with_capacity(cast.len());
    // relation checks in parallel (NIZK-verification stand-in), then sequential append
    let checks: Vec<bool> = cast
        .par_iter()
        .map(|(b, w)| ballot::relation_check(&params, &s.pk, &s.ctx.root, &s.ctx.poll_id, b, w).is_ok())
        .collect();
    for ((b, w), ok) in cast.into_iter().zip(checks) {
        assert!(ok);
        assert!(!board.nullifiers.contains(&b.nullifier));
        board.nullifiers.insert(b.nullifier);
        board.acc = ballot::hash("PQWOV/acc", &[&board.acc, &b.digest()]);
        board.ballots.push(b);
        witnesses.push(w);
    }
    let secs_admission_total = t.elapsed().as_secs_f64();
    let t = Instant::now();
    let seal = board.seal();
    let secs_seal = t.elapsed().as_secs_f64();

    let t = Instant::now();
    let refs: Vec<&Ct> = board.ballots.iter().map(|b| &b.ct).collect();
    let agg = rlwe::aggregate(&refs, params.ring_n, params.k_limbs, params.delta_log());
    let secs_aggregate = t.elapsed().as_secs_f64();

    // harness-only: aggregated noise (requires joint secret)
    let mut s_full = crate::ring::zero(params.ring_n);
    for k in &s.shares {
        crate::ring::add_assign(&mut s_full, &k.s);
    }
    let ph = rlwe::phase_full(&agg, &s_full);
    let mut expected_w = BigUint::from(0u32);
    for (w, v) in weights.iter().zip(&votes) {
        if *v == 1 {
            expected_w += w;
        }
    }
    let mut max_noise: u64 = 1;
    for k in 0..params.k_limbs {
        let limb_sum: u64 = weights
            .iter()
            .zip(&votes)
            .map(|(w, v)| if *v == 1 { ballot::limbs(w, params.beta, params.k_limbs)[k] } else { 0 })
            .sum();
        let ideal = (limb_sum << params.delta_log()).wrapping_add(1u64 << (params.delta_log() - 1));
        let e = ph[k].wrapping_sub(ideal) as i64;
        max_noise = max_noise.max(e.unsigned_abs());
    }

    let t = Instant::now();
    let inputs = round_shares(&params, &agg, &s.shares);
    let secs_round_shares = t.elapsed().as_secs_f64();

    let sh = dec_shape(&params);
    let t = Instant::now();
    let c_r = build_dec_circuit(&sh, &tau, Adder::Ripple);
    let secs_circuit_build = t.elapsed().as_secs_f64();
    let c_s = build_dec_circuit(&sh, &tau, Adder::Sklansky);
    let t = Instant::now();
    let decided = c_r.eval(&inputs);
    let secs_ideal_eval = t.elapsed().as_secs_f64();
    let d2 = c_s.eval(&inputs);
    assert_eq!(decided, d2, "ripple and Sklansky circuits disagree");
    let expected = tau <= expected_w;

    let mut extra = Vec::new();
    for t2 in &extra_taus {
        if t2.bits() > params.width as u64 {
            continue;
        }
        let c = build_dec_circuit(&sh, t2, Adder::Ripple);
        extra.push((t2.to_string(), c.eval(&inputs), *t2 <= expected_w));
    }

    let (decided_lattice, lat_stats) = match lattice {
        Some((n2, flood_log, adder)) => {
            let key = BitKey::gen(&mut rng, a, n2, 2);
            let c = if adder == Adder::Ripple { &c_r } else { &c_s };
            let (b, st) = gates::evaluate(&mut rng, c, &inputs, &key, &EngineCfg { flood_log });
            (Some(b), Some(st))
        }
        None => (None, None),
    };

    let tr = Transcript {
        seal,
        agg_digest: agg_digest(&agg),
        b: decided,
        nizk_trustee_shares: None,
        nizk_dmpc: None,
    };
    let verify = public_verify(&s, &board.ballots, &witnesses, &tr);

    RunReport {
        n,
        lw,
        a,
        pattern: pattern.to_string(),
        params: params.clone(),
        tau: tau.to_string(),
        tally: expected_w.to_string(),
        expected,
        decided_ideal: decided,
        ok_ideal: decided == expected,
        decided_lattice,
        circuit_ripple: c_r.stats(),
        circuit_sklansky: c_s.stats(),
        ballot_ct_bytes: board.ballots.first().map(|b| b.ct.bytes()).unwrap_or(0),
        secs_setup,
        secs_ballotgen_total,
        threads: rayon::current_num_threads(),
        secs_admission_total,
        secs_seal,
        secs_aggregate,
        secs_round_shares,
        secs_circuit_build,
        secs_ideal_eval,
        max_agg_noise_log2: (max_noise as f64).log2(),
        noise_tolerance_log2: (params.b_tol as f64).log2(),
        verify,
        lattice: lat_stats,
        extra_tau_checks: extra,
    }
}
