//! Integration tests: end-to-end correctness, boundary cases, malicious ballots, and
//! counterexamples showing that the SetupValid conditions are necessary.

use num_bigint::BigUint;
use pqwov::ballot::{self, BallotError};
use pqwov::board::Board;
use pqwov::circuit::{build_dec_circuit, word_bits, Adder};
use pqwov::params::Params;
use pqwov::pipeline::{self, dec_shape, round_shares};
use pqwov::rlwe::{self, Ct};
use rand::{Rng, SeedableRng};
use rand_chacha::ChaCha20Rng;

fn big(x: u64) -> BigUint {
    BigUint::from(x)
}

/// WOV's n = 8 profile: weights (60,45,40,30,25,20,15,10), τ = 100; plus τ ∈ {W-1, W, W+1}.
#[test]
fn wov_profile_n8_all_vote_vectors_sampled() {
    let weights: Vec<BigUint> = [60u64, 45, 40, 30, 25, 20, 15, 10].iter().map(|w| big(*w)).collect();
    let mut rng = ChaCha20Rng::seed_from_u64(42);
    for trial in 0..8u64 {
        let votes: Vec<u64> = (0..8).map(|_| rng.gen_range(0..2)).collect();
        let w: u64 = [60u64, 45, 40, 30, 25, 20, 15, 10]
            .iter()
            .zip(&votes)
            .map(|(a, b)| a * b)
            .sum();
        let mut extra = vec![big(w), big(w + 1), big(0)];
        if w > 0 {
            extra.push(big(w - 1));
        }
        let rep = pipeline::run(
            100 + trial,
            8,
            5,
            8,
            weights.clone(),
            votes,
            big(100),
            extra,
            "wov-n8",
            None,
        );
        assert!(rep.ok_ideal, "decision mismatch");
        for (t, got, exp) in &rep.extra_tau_checks {
            assert_eq!(got, exp, "tau={t}");
        }
        assert!(rep.verify.admission_replay && rep.verify.binding && rep.verify.aggregate);
    }
}

#[test]
fn wide_weights_256_bit_boundaries() {
    let mut rng = ChaCha20Rng::seed_from_u64(9);
    let n = 8;
    let weights: Vec<BigUint> = (0..n)
        .map(|i| {
            if i == 0 {
                (BigUint::from(1u32) << 256usize) - 1u32 // maximal 256-bit weight (whale)
            } else {
                let mut b = [0u8; 32];
                rng.fill(&mut b);
                BigUint::from_bytes_le(&b)
            }
        })
        .collect();
    let votes: Vec<u64> = vec![1, 0, 1, 1, 0, 1, 0, 1];
    let mut w = BigUint::from(0u32);
    for (x, v) in weights.iter().zip(&votes) {
        if *v == 1 {
            w += x;
        }
    }
    let extra = vec![w.clone() - 1u32, w.clone(), w.clone() + 1u32];
    let rep = pipeline::run(7, n, 5, 256, weights, votes, w.clone(), extra, "w256", None);
    assert!(rep.ok_ideal && rep.decided_ideal);
    for (t, got, exp) in &rep.extra_tau_checks {
        assert_eq!(got, exp, "tau={t}");
    }
    assert!(rep.params.k_limbs > 1, "multi-limb mode expected");
}

#[test]
fn lattice_engine_end_to_end_n8() {
    let weights: Vec<BigUint> = [60u64, 45, 40, 30, 25, 20, 15, 10].iter().map(|w| big(*w)).collect();
    let votes = vec![1, 1, 0, 0, 0, 0, 0, 0]; // W = 105 >= 100
    let rep = pipeline::run(5, 8, 5, 8, weights.clone(), votes, big(100), vec![], "lat-n8", Some((1024, 58, Adder::Sklansky)));
    assert_eq!(rep.decided_lattice, Some(true));
    assert!(rep.lattice.as_ref().unwrap().correct_openings);
    let votes = vec![1, 0, 1, 0, 0, 0, 0, 0]; // W = 100 >= 100 (equality boundary)
    let rep = pipeline::run(6, 8, 5, 8, weights.clone(), votes, big(100), vec![], "lat-n8", Some((1024, 58, Adder::Ripple)));
    assert_eq!(rep.decided_lattice, Some(true));
    let votes = vec![0, 1, 0, 1, 0, 1, 0, 0]; // W = 95 < 100
    let rep = pipeline::run(8, 8, 5, 8, weights, votes, big(100), vec![], "lat-n8", Some((1024, 58, Adder::Ripple)));
    assert_eq!(rep.decided_lattice, Some(false));
}

#[test]
fn malicious_ballots_rejected() {
    let mut rng = ChaCha20Rng::seed_from_u64(77);
    let params = Params::derive(8, 3, 8, 4096, 2).unwrap();
    let weights: Vec<BigUint> = (1..=8u64).map(big).collect();
    let s = pipeline::setup(&mut rng, params.clone(), &weights, big(5));
    let mut board = Board::new(s.ctx.clone());
    let poll = s.ctx.poll_id;
    // honest ballot
    let (b0, w0) = ballot::cast(&mut rng, &params, &s.pk, &s.registry, &s.creds[0], 0, 1, &poll);
    assert!(board.submit(&params, &s.pk, b0.clone(), &w0).is_ok());
    // duplicate nullifier (same credential again)
    let (b1, w1) = ballot::cast(&mut rng, &params, &s.pk, &s.registry, &s.creds[0], 0, 0, &poll);
    assert_eq!(board.submit(&params, &s.pk, b1, &w1), Err(BallotError::DuplicateNullifier));
    // illegal vote v = 2 (contribution 2w)
    let (mut b2, mut w2) = ballot::cast(&mut rng, &params, &s.pk, &s.registry, &s.creds[1], 1, 1, &poll);
    w2.vote = 2;
    b2.ct = rlwe::encrypt_with(&s.pk, &ballot::limbs(&(big(2) * &weights[1]), params.beta, params.k_limbs), params.delta_log(), &w2.rnd);
    assert_eq!(board.submit(&params, &s.pk, b2, &w2), Err(BallotError::IllegalVote));
    // inflated weight (not the registered one)
    let (b3, mut w3) = ballot::cast(&mut rng, &params, &s.pk, &s.registry, &s.creds[2], 2, 1, &poll);
    w3.weight = big(200);
    assert_eq!(board.submit(&params, &s.pk, b3, &w3), Err(BallotError::NotRegistered));
    // ciphertext encrypting a different value than v*w
    let (mut b4, w4) = ballot::cast(&mut rng, &params, &s.pk, &s.registry, &s.creds[3], 3, 0, &poll);
    b4.ct.c0[0] = b4.ct.c0[0].wrapping_add(1u64 << params.delta_log());
    assert_eq!(board.submit(&params, &s.pk, b4, &w4), Err(BallotError::BadCiphertext));
    // nullifier for another poll (replay across contexts)
    let (mut b5, w5) = ballot::cast(&mut rng, &params, &s.pk, &s.registry, &s.creds[4], 4, 1, &poll);
    b5.nullifier = ballot::nullifier(&s.creds[4].secret, &[9u8; 32]);
    assert_eq!(board.submit(&params, &s.pk, b5, &w5), Err(BallotError::BadNullifier));
    // oversized encryption noise (would break the RPS gap)
    let (mut b6, mut w6) = ballot::cast(&mut rng, &params, &s.pk, &s.registry, &s.creds[5], 5, 1, &poll);
    w6.rnd.e1[0] = 1u64 << 40;
    let msg = ballot::limbs(&weights[5], params.beta, params.k_limbs);
    b6.ct = rlwe::encrypt_with(&s.pk, &msg, params.delta_log(), &w6.rnd);
    assert_eq!(board.submit(&params, &s.pk, b6, &w6), Err(BallotError::RandomnessTooLarge));
    // board binding: substituting / reordering changes the seal
    let (b7, w7) = ballot::cast(&mut rng, &params, &s.pk, &s.registry, &s.creds[6], 6, 1, &poll);
    board.submit(&params, &s.pk, b7, &w7).unwrap();
    let seal = board.seal();
    let mut reordered = board.ballots.clone();
    reordered.swap(0, 1);
    assert_ne!(Board::recompute_seal(&s.ctx, &reordered), seal);
    assert_eq!(Board::recompute_seal(&s.ctx, &board.ballots), seal);
    let mut omitted = board.ballots.clone();
    omitted.pop();
    assert_ne!(Board::recompute_seal(&s.ctx, &omitted), seal);
}

/// Necessity of the gap condition (C3): with too much aggregate noise the rounded shares decode
/// to the wrong limb sum and the decision flips. Uses a deliberately mis-parameterised r.
#[test]
fn gap_violation_counterexample() {
    let mut rng = ChaCha20Rng::seed_from_u64(5);
    let mut p = Params::derive(8, 5, 8, 4096, 2).unwrap();
    // pretend the noise bound is tiny so a wrongly large r would be "accepted"
    let r_ok = p.r;
    let (pk, shares) = rlwe::dkg(&mut rng, p.a, p.ring_n, p.eta);
    // honest encryption of S = 100 in limb 0 with a large injected noise e = +Δ/2 - 1
    let (mut ct, _) = rlwe::encrypt(&mut rng, &pk, &[100], p.delta_log(), p.eta);
    ct.c0[0] = ct.c0[0].wrapping_add((1u64 << (p.delta_log() - 1)) - 1);
    let agg = rlwe::aggregate(&[&ct], p.ring_n, 1, p.delta_log());
    let inputs = round_shares(&p, &agg, &shares);
    let sh = dec_shape(&p);
    // decision for tau = 101 must be false (100 < 101) but noise pushed S to 101
    let c = build_dec_circuit(&sh, &big(101), Adder::Ripple);
    assert!(c.eval(&inputs), "expected the gap violation to flip the decision");
    // and SetupValid rejects parameters whose noise bound exceeds the tolerance
    p.b_agg = p.b_tol + 1;
    assert!(p.setup_valid().is_err());
    let _ = r_ok;
}

/// Necessity of the no-wrap condition (C2): if n(2^β-1) ≥ 2^ell_p the limb sum wraps.
#[test]
fn limb_wrap_counterexample() {
    let mut p = Params::derive(8, 5, 8, 4096, 2).unwrap();
    // force a too-small plaintext space: ell_p = 8 while 8 voters * 255 = 2040 >= 256
    p.ell_p = 8;
    p.r = 64 - p.ell_p - p.gamma;
    assert!(p.setup_valid().is_err());
    let mut rng = ChaCha20Rng::seed_from_u64(6);
    let (pk, shares) = rlwe::dkg(&mut rng, p.a, p.ring_n, p.eta);
    let cts: Vec<Ct> = (0..8).map(|_| rlwe::encrypt(&mut rng, &pk, &[255], p.delta_log(), p.eta).0).collect();
    let refs: Vec<&Ct> = cts.iter().collect();
    let agg = rlwe::aggregate(&refs, p.ring_n, 1, p.delta_log());
    let inputs = round_shares(&p, &agg, &shares);
    let mut sh = dec_shape(&p);
    sh.width = 12;
    // true W = 2040 ≥ 1000, but the wrapped limb gives 2040 mod 256 = 248 < 1000
    let c = build_dec_circuit(&sh, &big(1000), Adder::Ripple);
    assert!(!c.eval(&inputs), "wrap-around must corrupt the decision");
    let _ = word_bits(0, 1);
}
