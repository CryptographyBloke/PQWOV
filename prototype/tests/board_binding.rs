//! T006 (audit A-1): a trustee session is bound to exactly one sealed board.
//! `BoardBinding::check` must accept the honest (ctx, aggregate) and reject any change to the
//! seal, the threshold, the ciphertext sum, the aggregate or the key the poll is for.
use pqwov::field::Fp;
use pqwov::node::BoardBinding;
use pqwov::ntt::NegacyclicNtt;
use pqwov::pa::PaParams;
use pqwov::rlwe_p::{self, Ct};
use pqwov::sealed_board::{pk_hash, PollCtx};
use rand::SeedableRng;
use rand_chacha::ChaCha20Rng;

#[test]
fn session_is_bound_to_the_sealed_board() {
    let p = PaParams::derive(16, 3, 8, 1024, 2).expect("params");
    let nt = NegacyclicNtt::new(p.ring_n);
    let mut rng = ChaCha20Rng::seed_from_u64(1);
    let a: Vec<Fp> = (0..p.ring_n).map(|_| pqwov::field::FieldRng::fp(&mut rng)).collect();
    let shares: Vec<_> = (0..3).map(|_| rlwe_p::keygen_share(&mut rng, &nt, &a, p.eta)).collect();
    let pk = rlwe_p::joint_pk(&a, &shares.iter().map(|s| &s.share).collect::<Vec<_>>());
    let cts: Vec<Ct> = (0..4)
        .map(|i| {
            let msg = pqwov::ballot::limbs(&num_bigint::BigUint::from(10u32 + i), p.beta, p.k_limbs);
            rlwe_p::encrypt(&mut rng, &nt, &pk, &msg, p.ell_p, p.eta).0
        })
        .collect();
    let tau = num_bigint::BigUint::from(25u32);
    let pc = PollCtx {
        poll: [Fp(2026), Fp(1)],
        snapshot_root: [Fp(7); 6],
        tau: tau.to_bytes_le(),
        pk_hash: pk_hash(&pk),
        params_hash: [0u8; 64],
        capacity: 4,
    };
    let seal = [9u8; 64];
    let mut s0 = vec![Fp::ZERO; p.ring_n];
    let mut s1 = vec![Fp::ZERO; p.ring_n];
    for c in &cts {
        for i in 0..p.ring_n {
            s0[i] += c.c0[i];
            s1[i] += c.c1[i];
        }
    }
    let refs: Vec<&Ct> = cts.iter().collect();
    let agg = rlwe_p::aggregate(&refs, p.ring_n, &p.shift_digits(&tau), p.ell_p);
    let b = BoardBinding::new(&pc, &seal, s0.clone(), s1.clone());
    let ctx = b.session_ctx().unwrap();
    assert_eq!(b.check(&p, &pk, &agg, &ctx), Ok(()));

    // another seal (another board for the same poll) gives another session context
    let other = BoardBinding::new(&pc, &[8u8; 64], s0.clone(), s1.clone());
    assert!(other.check(&p, &pk, &agg, &ctx).is_err());
    // an aggregate that is not the audited sum shifted by τ (one ballot dropped)
    let fewer: Vec<&Ct> = cts.iter().take(3).collect();
    let agg3 = rlwe_p::aggregate(&fewer, p.ring_n, &p.shift_digits(&tau), p.ell_p);
    assert!(b.check(&p, &pk, &agg3, &ctx).is_err());
    // a different threshold in the poll context
    let mut pc2 = pc.clone();
    pc2.tau = num_bigint::BigUint::from(26u32).to_bytes_le();
    let b2 = BoardBinding::new(&pc2, &seal, s0.clone(), s1.clone());
    assert!(b2.check(&p, &pk, &agg, &b2.session_ctx().unwrap()).is_err());
    // a tampered ciphertext sum, with the context recomputed for it
    let mut s0x = s0.clone();
    s0x[0] += Fp(1);
    let b3 = BoardBinding::new(&pc, &seal, s0x, s1.clone());
    assert!(b3.check(&p, &pk, &agg, &b3.session_ctx().unwrap()).is_err());
    // a poll for a different key
    let shares2: Vec<_> = (0..3).map(|_| rlwe_p::keygen_share(&mut rng, &nt, &a, p.eta)).collect();
    let pk2 = rlwe_p::joint_pk(&a, &shares2.iter().map(|s| &s.share).collect::<Vec<_>>());
    assert!(b.check(&p, &pk2, &agg, &ctx).is_err());
}
