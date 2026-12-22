//! T004: sealed-board system (spec §23) — content-addressed storage, manifest, seal, independent
//! auditor; rejection of missing data, reordering, substitution, cross-poll replay, duplicate
//! nullifiers and injection after sealing.
use pqwov::ballot_full::*;
use pqwov::field::{Fp, P};
use pqwov::ntt::NegacyclicNtt;
use pqwov::rlwe_p;
use pqwov::sealed_board::*;
use rand::{Rng, SeedableRng};
use rand_chacha::ChaCha20Rng;

struct Env {
    bp: BallotParams,
    nt: NegacyclicNtt,
    pk: rlwe_p::PublicKey,
    reg: Registry,
    voters: Vec<VoterSecret>,
    rng: ChaCha20Rng,
}

fn env() -> Env {
    let bp = BallotParams { ring_n: 512, eta: 2, depth: 6, lw: 64, beta: 22, k_limbs: 3, ell_p: 31, lig_ell: 1024, lig_t: 40 };
    let mut rng = ChaCha20Rng::seed_from_u64(404);
    let nt = NegacyclicNtt::new(bp.ring_n);
    let a: Vec<Fp> = (0..bp.ring_n).map(|_| Fp::new(rng.gen::<u64>() % P)).collect();
    let ks = rlwe_p::keygen_share(&mut rng, &nt, &a, bp.eta);
    let pk = rlwe_p::joint_pk(&a, &[&ks.share]);
    let mut reg = Registry::new(bp.depth);
    let mut voters = Vec::new();
    for i in 0..6 {
        let sigma = std::array::from_fn(|_| Fp::new(rng.gen::<u64>() % P));
        let w: u64 = rng.gen::<u64>() >> 3;
        let w_bits: Vec<bool> = (0..bp.lw as usize).map(|j| (w >> j) & 1 == 1).collect();
        reg.insert(i, leaf_of(&cred_of(&sigma), &w_bits));
        voters.push(VoterSecret { sigma, w_bits, index: i });
    }
    Env { bp, nt, pk, reg, voters, rng }
}

fn ctx_for(e: &Env, poll: [Fp; 2]) -> PollCtx {
    PollCtx { poll, snapshot_root: e.reg.root(), tau: 12345u64.to_le_bytes().to_vec(), pk_hash: pk_hash(&e.pk), params_hash: [7u8; 64], capacity: 5 }
}

fn ballot(e: &mut Env, ctx: &PollCtx, voter: usize, v: bool) -> (BallotPublic, BallotProof) {
    let (publ, wit) = honest_witness(&mut e.rng, &e.bp, &e.nt, &e.pk, &e.reg, &e.voters[voter], v, ctx.poll);
    let (pr, _) = prove(&mut e.rng, &e.bp, &e.nt, &e.pk, &publ, &wit, &ctx.fs_tag());
    (publ, pr)
}

const POLL_A: [Fp; 2] = [Fp(2026), Fp(4)];
const POLL_B: [Fp; 2] = [Fp(2026), Fp(5)];

/// Honest board with four ballots, sealed and posted; returns everything needed by the tests.
fn honest_board(e: &mut Env) -> (PollCtx, Manifest, BlobStore, ChainRecord, Vec<(BallotPublic, BallotProof)>) {
    let ctx = ctx_for(e, POLL_A);
    let ballots: Vec<_> = (0..4).map(|i| ballot(e, &ctx, i, i % 2 == 0)).collect();
    let mut chain = ChainRecord::default();
    assert!(chain.post_ctx(ctx.digest()));
    let (bp, nt, pk) = (e.bp, NegacyclicNtt::new(e.bp.ring_n), e.pk.clone());
    let mut board = Board::new(ctx.clone(), &bp, &nt, &pk);
    for (publ, pr) in &ballots {
        board.submit(publ, pr).expect("honest ballot admitted");
    }
    let seal = board.seal();
    assert!(chain.post_seal(seal.seal));
    assert!(!chain.post_seal([0u8; 64]), "seal is write-once");
    (ctx, board.manifest(), board.store.clone(), chain, ballots)
}

#[test]
fn honest_board_audits_and_codec_roundtrips() {
    let mut e = env();
    let (ctx, man, store, chain, ballots) = honest_board(&mut e);
    let rep = audit(&ctx, &e.bp, &e.nt, &e.pk, &chain, &man, &store).expect("honest audit");
    assert_eq!(rep.count, 4);
    let bytes = encode_ballot(&ballots[0].0, &ballots[0].1);
    let (p2, r2) = decode_ballot(&bytes).expect("decode");
    assert_eq!(encode_ballot(&p2, &r2), bytes);
    let mut chain2 = chain.clone();
    assert!(chain2.post_claim(true, [9u8; 64]));
    chain2.attest(0);
    assert!(!chain2.accepted_by_attestation(2));
    chain2.attest(1);
    assert!(chain2.accepted_by_attestation(2));
}

#[test]
fn missing_data_aborts_audit() {
    let mut e = env();
    let (ctx, man, mut store, chain, _) = honest_board(&mut e);
    store.withhold(&man.entries[2].addr);
    assert_eq!(audit(&ctx, &e.bp, &e.nt, &e.pk, &chain, &man, &store).unwrap_err(), BoardError::DataUnavailable { seq: 2 });
}

#[test]
fn reordering_is_detected() {
    let mut e = env();
    let (ctx, mut man, store, chain, _) = honest_board(&mut e);
    man.entries.swap(0, 1);
    man.entries[0].seq = 0;
    man.entries[1].seq = 1;
    assert_eq!(audit(&ctx, &e.bp, &e.nt, &e.pk, &chain, &man, &store).unwrap_err(), BoardError::SealMismatch);
}

#[test]
fn substitution_is_detected() {
    let mut e = env();
    let (ctx, man, store, chain, _) = honest_board(&mut e);
    // (a) storage node serves different bytes under a committed address
    let mut bad = store.clone();
    let mut other = bad.get(&man.entries[0].addr).unwrap().clone();
    other.push(0);
    bad.corrupt(&man.entries[1].addr, other);
    assert_eq!(audit(&ctx, &e.bp, &e.nt, &e.pk, &chain, &man, &bad).unwrap_err(), BoardError::AddressMismatch { seq: 1 });
    // (b) publisher swaps in another valid ballot (voter 4) after sealing
    let (p4, r4) = ballot(&mut e, &ctx, 4, true);
    let mut store2 = store.clone();
    let a4 = store2.put(encode_ballot(&p4, &r4));
    let mut man2 = man.clone();
    man2.entries[1].addr = a4;
    man2.entries[1].nullifier = p4.nullifier;
    assert_eq!(audit(&ctx, &e.bp, &e.nt, &e.pk, &chain, &man2, &store2).unwrap_err(), BoardError::SealMismatch);
}

#[test]
fn cross_poll_replay_rejected() {
    let mut e = env();
    let ctx_a = ctx_for(&e, POLL_A);
    let ctx_b = ctx_for(&e, POLL_B);
    let (pb_publ, pb_pr) = ballot(&mut e, &ctx_b, 0, true);
    let (bp, nt, pk) = (e.bp, NegacyclicNtt::new(e.bp.ring_n), e.pk.clone());
    let mut board = Board::new(ctx_a.clone(), &bp, &nt, &pk);
    assert_eq!(board.submit(&pb_publ, &pb_pr).unwrap_err(), BoardError::WrongPoll);
    let mut relabelled = pb_publ.clone();
    relabelled.poll = POLL_A;
    assert!(matches!(board.submit(&relabelled, &pb_pr).unwrap_err(), BoardError::BadProof(_)));
}

#[test]
fn duplicate_nullifier_rejected_at_admission_and_audit() {
    let mut e = env();
    let ctx = ctx_for(&e, POLL_A);
    let (p1, r1) = ballot(&mut e, &ctx, 3, true);
    let (p2, r2) = ballot(&mut e, &ctx, 3, false); // same voter, second ballot: same nullifier
    let (bp, nt, pk) = (e.bp, NegacyclicNtt::new(e.bp.ring_n), e.pk.clone());
    let mut board = Board::new(ctx.clone(), &bp, &nt, &pk);
    board.submit(&p1, &r1).unwrap();
    assert_eq!(board.submit(&p2, &r2).unwrap_err(), BoardError::DuplicateNullifier { seq: 1 });
    // a colluding publisher forges a manifest containing both and posts its seal: the auditor rejects
    let mut store = board.store.clone();
    let a2 = store.put(encode_ballot(&p2, &r2));
    let mut man = board.manifest();
    man.entries.push(Entry { seq: 1, addr: a2, nullifier: p2.nullifier });
    let mut chain = ChainRecord::default();
    chain.post_ctx(ctx.digest());
    chain.post_seal(compute_seal(&ctx.digest(), &man.entries).seal);
    assert_eq!(audit(&ctx, &e.bp, &e.nt, &e.pk, &chain, &man, &store).unwrap_err(), BoardError::DuplicateNullifier { seq: 1 });
}

#[test]
fn injection_after_seal_rejected() {
    let mut e = env();
    let ctx = ctx_for(&e, POLL_A);
    let (p0, r0) = ballot(&mut e, &ctx, 0, true);
    let (p5, r5) = ballot(&mut e, &ctx, 5, true);
    let (bp, nt, pk) = (e.bp, NegacyclicNtt::new(e.bp.ring_n), e.pk.clone());
    let mut board = Board::new(ctx.clone(), &bp, &nt, &pk);
    board.submit(&p0, &r0).unwrap();
    let seal = board.seal();
    assert_eq!(board.submit(&p5, &r5).unwrap_err(), BoardError::Sealed);
    let mut chain = ChainRecord::default();
    chain.post_ctx(ctx.digest());
    chain.post_seal(seal.seal);
    let mut store = board.store.clone();
    let a5 = store.put(encode_ballot(&p5, &r5));
    let mut man = board.manifest();
    man.entries.push(Entry { seq: 1, addr: a5, nullifier: p5.nullifier });
    assert_eq!(audit(&ctx, &e.bp, &e.nt, &e.pk, &chain, &man, &store).unwrap_err(), BoardError::SealMismatch);
}

#[test]
fn parallel_audit_agrees_with_sequential_audit() {
    let mut e = env();
    let (ctx, man, store, chain, _) = honest_board(&mut e);
    let r1 = audit(&ctx, &e.bp, &e.nt, &e.pk, &chain, &man, &store).unwrap();
    let r2 = audit_par(&ctx, &e.bp, &e.nt, &e.pk, &chain, &man, &store, 3).unwrap();
    assert_eq!((r1.count, r1.seal, r1.aggregate_c0_hash), (r2.count, r2.seal, r2.aggregate_c0_hash));
    // a colluding publisher seals a ballot whose proof does not verify (tampered ciphertext)
    let (mut p4, r4) = ballot(&mut e, &ctx, 4, true);
    p4.ct.c0[0] += Fp(1);
    let mut store2 = store.clone();
    let a4 = store2.put(encode_ballot(&p4, &r4));
    let mut man2 = man.clone();
    man2.entries.push(Entry { seq: man.entries.len(), addr: a4, nullifier: p4.nullifier });
    let mut chain2 = ChainRecord::default();
    chain2.post_ctx(ctx.digest());
    chain2.post_seal(compute_seal(&ctx.digest(), &man2.entries).seal);
    assert!(matches!(audit(&ctx, &e.bp, &e.nt, &e.pk, &chain2, &man2, &store2).unwrap_err(), BoardError::BadProof(_)));
    assert!(matches!(audit_par(&ctx, &e.bp, &e.nt, &e.pk, &chain2, &man2, &store2, 3).unwrap_err(), BoardError::BadProof(_)));
}
