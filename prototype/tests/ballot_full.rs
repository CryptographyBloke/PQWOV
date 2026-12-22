//! T003: complete ballot relation — honest proofs verify; each class of illegal ballot is rejected
//! by the Ligero verifier (not by a plaintext witness check).
use pqwov::ballot_full::*;
use pqwov::field::{Fp, P};
use pqwov::ntt::NegacyclicNtt;
use pqwov::rlwe_p;
use rand::{Rng, SeedableRng};
use rand_chacha::ChaCha20Rng;

fn setup() -> (BallotParams, NegacyclicNtt, rlwe_p::PublicKey, Registry, Vec<VoterSecret>, ChaCha20Rng) {
    let bp = BallotParams { ring_n: 512, eta: 2, depth: 6, lw: 64, beta: 22, k_limbs: 3, ell_p: 31, lig_ell: 1024, lig_t: 40 };
    let mut rng = ChaCha20Rng::seed_from_u64(31);
    let nt = NegacyclicNtt::new(bp.ring_n);
    let a: Vec<Fp> = (0..bp.ring_n).map(|_| Fp::new(rng.gen::<u64>() % P)).collect();
    let ks = rlwe_p::keygen_share(&mut rng, &nt, &a, bp.eta);
    let pk = rlwe_p::joint_pk(&a, &[&ks.share]);
    let mut reg = Registry::new(bp.depth);
    let mut voters = Vec::new();
    for i in 0..5 {
        let sigma = [Fp::new(rng.gen::<u64>() % P), Fp::new(rng.gen::<u64>() % P), Fp::new(rng.gen::<u64>() % P), Fp::new(rng.gen::<u64>() % P)];
        let w: u64 = rng.gen::<u64>() >> 3;
        let w_bits: Vec<bool> = (0..bp.lw as usize).map(|j| (w >> j) & 1 == 1).collect();
        reg.insert(i, leaf_of(&cred_of(&sigma), &w_bits));
        voters.push(VoterSecret { sigma, w_bits, index: i });
    }
    (bp, nt, pk, reg, voters, rng)
}

const POLL: [Fp; 2] = [Fp(2026), Fp(3)];
const CTX: &[u8] = b"poll-2026-3";

#[test]
fn honest_ballot_verifies() {
    let (bp, nt, pk, reg, voters, mut rng) = setup();
    for v in [false, true] {
        let (publ, wit) = honest_witness(&mut rng, &bp, &nt, &pk, &reg, &voters[2], v, POLL);
        assert!(witness_satisfies(&bp, &nt, &pk, &publ, &wit));
        let (pr, st) = prove(&mut rng, &bp, &nt, &pk, &publ, &wit, CTX);
        verify(&bp, &nt, &pk, &publ, &pr, CTX).expect("honest ballot must verify");
        assert!(st.n_mul > 0);
    }
}

#[cfg(not(debug_assertions))]
fn rejected(bp: &BallotParams, nt: &NegacyclicNtt, pk: &rlwe_p::PublicKey, publ: &BallotPublic, wit: &BallotWitness, ctx: &[u8], rng: &mut ChaCha20Rng) -> bool {
    assert!(!witness_satisfies(bp, nt, pk, publ, wit), "malformed witness unexpectedly satisfies R_ballot");
    let (pr, _) = prove(rng, bp, nt, pk, publ, wit, ctx);
    verify(bp, nt, pk, publ, &pr, ctx).is_err()
}

#[cfg(not(debug_assertions))]
#[test]
fn illegal_ballots_rejected() {
    let (bp, nt, pk, reg, voters, mut rng) = setup();
    let (publ, wit) = honest_witness(&mut rng, &bp, &nt, &pk, &reg, &voters[1], true, POLL);
    // (a) v = 2 (ciphertext encrypts 2·w consistently)
    {
        let mut w2 = wit.clone();
        w2.v = Fp(2);
        assert!(rejected(&bp, &nt, &pk, &publ, &w2, CTX, &mut rng), "v=2");
    }
    // (b) forged registered weight (bits flipped; Merkle root no longer matches)
    {
        let mut w2 = wit.clone();
        w2.w_bits[3] = Fp::ONE - w2.w_bits[3];
        assert!(rejected(&bp, &nt, &pk, &publ, &w2, CTX, &mut rng), "forged weight");
    }
    // (c) over-bound weight: top weight bit carries value 2 (= 2^{L_w})
    {
        let mut w2 = wit.clone();
        let top = w2.w_bits.len() - 1;
        w2.w_bits[top] = Fp(2);
        assert!(rejected(&bp, &nt, &pk, &publ, &w2, CTX, &mut rng), "over-bound weight");
    }
    // (d) over-bound error: an e1 bit with value 2 (|e1| = 3)
    {
        let mut w2 = wit.clone();
        w2.e1_bits[0][5] = Fp(2);
        assert!(rejected(&bp, &nt, &pk, &publ, &w2, CTX, &mut rng), "over-bound error");
    }
    // (e) unauthorised coefficient: message in coefficient K
    {
        let mut p2 = publ.clone();
        p2.ct.c0[bp.k_limbs] = p2.ct.c0[bp.k_limbs] + rlwe_p::encode(1, bp.ell_p);
        assert!(rejected(&bp, &nt, &pk, &p2, &wit, CTX, &mut rng), "extra coefficient");
    }
    // (f) forged Merkle path
    {
        let mut w2 = wit.clone();
        w2.siblings[2][0] = w2.siblings[2][0] + Fp::ONE;
        assert!(rejected(&bp, &nt, &pk, &publ, &w2, CTX, &mut rng), "forged path");
    }
    // (h) cross-poll replay: honest proof for POLL presented for another poll
    {
        let (pr, _) = prove(&mut rng, &bp, &nt, &pk, &publ, &wit, CTX);
        let mut p2 = publ.clone();
        p2.poll = [Fp(2027), Fp(3)];
        assert!(verify(&bp, &nt, &pk, &p2, &pr, b"poll-2027-3").is_err(), "cross-poll replay");
        assert!(verify(&bp, &nt, &pk, &publ, &pr, b"poll-2027-3").is_err(), "context mismatch");
    }
    // (i) non-canonical encoding: enc' = enc + p (same value in F_p) with any remainder
    {
        let mut w2 = wit.clone();
        w2.enc[0] += P as u128;
        w2.rem[0] = 0;
        assert!(rejected(&bp, &nt, &pk, &publ, &w2, CTX, &mut rng), "enc + p");
    }
    // (j) v·w inconsistency: vote bit 1 but limb product forged through the remainder
    {
        let mut w2 = wit.clone();
        w2.rem[1] = (w2.rem[1] + 1) % (1u128 << bp.ell_p);
        assert!(rejected(&bp, &nt, &pk, &publ, &w2, CTX, &mut rng), "rounding remainder");
    }
}

/// (g) duplicate nullifier: admission keeps the set of accepted nullifiers.
#[test]
fn duplicate_nullifier_rejected_at_admission() {
    let (bp, nt, pk, reg, voters, mut rng) = setup();
    let mut seen = std::collections::HashSet::new();
    let mut admit = |publ: &BallotPublic, pr: &BallotProof| -> bool {
        verify(&bp, &nt, &pk, publ, pr, CTX).is_ok() && seen.insert(publ.nullifier.iter().map(|x| x.0).collect::<Vec<u64>>())
    };
    let (p1, w1) = honest_witness(&mut rng, &bp, &nt, &pk, &reg, &voters[0], true, POLL);
    let (pr1, _) = prove(&mut rng, &bp, &nt, &pk, &p1, &w1, CTX);
    let (p2, w2) = honest_witness(&mut rng, &bp, &nt, &pk, &reg, &voters[0], false, POLL); // re-vote
    let (pr2, _) = prove(&mut rng, &bp, &nt, &pk, &p2, &w2, CTX);
    assert!(admit(&p1, &pr1));
    assert!(!admit(&p2, &pr2), "same credential, same poll => same nullifier => rejected");
}
