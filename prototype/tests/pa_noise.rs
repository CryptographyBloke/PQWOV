//! v0.2 noise-boundary tests: maximal *legal* (adversarially aligned) ballot noise must not change
//! the decision; out-of-bound noise (which R_ballot / pi^B forbids) can flip it.

use num_bigint::BigUint;
use pqwov::circuit::Adder;
use pqwov::field::Fp;
use pqwov::pa::{self, Attack, Election, PaParams, SessionInput};
use pqwov::rlwe_p::{self, Ct};
use rand::{Rng, SeedableRng};
use rand_chacha::ChaCha20Rng;

/// Ballot whose phase noise in coefficient 0 is maximal under the legal bounds
/// (u ternary, e1/e2 in [-eta, eta]), aligned with the (test-known) joint secrets.
fn aligned_ballot(el: &Election, s_joint: &[i64], e_joint: &[i64], msg: &[u64]) -> Ct {
    let n = el.params.ring_n;
    let eta = el.params.eta as i64;
    // coefficient 0 of e*u = e_0 u_0 - sum_{k>0} e_{n-k} u_k
    let mut u = vec![0i8; n];
    u[0] = if e_joint[0] >= 0 { 1 } else { -1 };
    for k in 1..n {
        u[k] = if e_joint[n - k] <= 0 { 1 } else { -1 };
    }
    // -(e2*s)_0 = -(e2_0 s_0 - sum_{k>0} e2_k s_{n-k}): choose e2_k to make every term positive
    let mut e2 = vec![0i8; n];
    e2[0] = if s_joint[0] <= 0 { eta as i8 } else { -(eta as i8) };
    for k in 1..n {
        e2[k] = if s_joint[n - k] >= 0 { eta as i8 } else { -(eta as i8) };
    }
    let mut e1 = vec![0i8; n];
    e1[0] = eta as i8;
    rlwe_p::encrypt_with(&el.nt, &el.pk, msg, el.params.ell_p, &u, &e1, &e2)
}

fn decide(el: &Election, agg: &Ct, tau: &BigUint) -> Option<bool> {
    let inp = SessionInput {
        params: &el.params,
        nt: &el.nt,
        a_poly: &el.a_poly,
        keys: &el.keys,
        agg,
        ctx: pa::ctx_digest(&[b"noise", &tau.to_bytes_le()]),
        adder: Adder::Ripple,
        lig_ell: 512,
        lig_t: 40,
        offline: pa::Offline::Dealer,
        b_pub: &[],
        mpc: pqwov::pa::MpcField::Ext,
    };
    pa::run_session(&inp, &Attack::None, 3).decision
}

#[test]
fn max_legal_noise_keeps_decision_and_over_bound_noise_breaks_it() {
    let n = 32;
    let params = PaParams::derive(n, 3, 8, 1024, 2).unwrap();
    let el = Election::setup(4, params);
    let ring = el.params.ring_n;
    let mut s_joint = vec![0i64; ring];
    let mut e_joint = vec![0i64; ring];
    for k in &el.keys {
        for t in 0..ring {
            s_joint[t] += k.share.s[t] as i64;
            e_joint[t] += k.share.e[t] as i64;
        }
    }
    let mut rng = ChaCha20Rng::seed_from_u64(9);
    let weights: Vec<u64> = (0..n).map(|_| rng.gen_range(1..256)).collect();
    let votes: Vec<u64> = (0..n).map(|_| rng.gen_range(0..2)).collect();
    let w: u64 = weights.iter().zip(&votes).map(|(a, b)| a * b).sum();
    let p = el.params.clone();
    // aligned maximal-noise ballots
    let cts: Vec<Ct> = (0..n)
        .map(|i| {
            let msg = pqwov::ballot::limbs(&BigUint::from(weights[i] * votes[i]), p.beta, p.k_limbs);
            aligned_ballot(&el, &s_joint, &e_joint, &msg)
        })
        .collect();
    // measured noise of the aggregate is close to the worst case
    let s_fp: Vec<Fp> = s_joint.iter().map(|x| Fp::from_i64(*x)).collect();
    let refs: Vec<&Ct> = cts.iter().collect();
    let agg0 = rlwe_p::aggregate(&refs, ring, &vec![0; p.k_limbs], p.ell_p);
    let ph = rlwe_p::phase_full(&el.nt, &agg0, &s_fp);
    let ideal = rlwe_p::encode_centered(w, p.ell_p);
    let noise = (ph[0] - ideal).centered().unsigned_abs();
    assert!(noise as f64 > 0.5 * (n as f64) * (2.0 * ring as f64 * 3.0 * 2.0) * 0.5, "noise {noise} not near worst case");
    for tau in [w, w + 1, w.saturating_sub(1)] {
        let tb = BigUint::from(tau);
        let agg = rlwe_p::aggregate(&refs, ring, &p.shift_digits(&tb), p.ell_p);
        assert_eq!(decide(&el, &agg, &tb), Some(tau <= w), "max-legal noise, tau={tau}");
    }
    // out-of-bound noise in ONE ballot (forbidden by R_ballot): shift the phase by ~Delta
    let delta = (pqwov::field::P as u128 >> p.ell_p) as u64;
    let mut bad = cts.clone();
    bad[0].c0[0] = bad[0].c0[0] + Fp::new(delta);
    let refs_b: Vec<&Ct> = bad.iter().collect();
    let tb = BigUint::from(w + 1);
    let agg = rlwe_p::aggregate(&refs_b, ring, &p.shift_digits(&tb), p.ell_p);
    assert_eq!(decide(&el, &agg, &tb), Some(true), "over-bound noise should flip [W >= W+1] to true");
}
