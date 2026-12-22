//! T004: minimal sealed-board system with data-availability checks (spec §23).
//!
//! * Content-addressed ballot storage (`BlobStore`): address = SHA-512(domain ‖ len ‖ bytes).
//! * Immutable manifest: ordered entries (seq, address, nullifier) and an order-binding accumulator
//!   acc_i = H(acc_{i−1} ‖ seq ‖ addr_i ‖ nullifier_i); the seal binds the poll context digest
//!   (poll id, snapshot root, threshold τ, public-key hash, parameter hash, capacity), the ballot
//!   count and the final accumulator.
//! * Admission (publisher): poll id and snapshot root must match the context, the full ballot proof
//!   must verify against the context's Fiat–Shamir tag, nullifiers must be fresh, capacity respected.
//! * Independent auditor: fetches every ballot by address (abort on missing data or address
//!   mismatch), re-verifies every proof and the nullifier uniqueness, recomputes the accumulator and
//!   the seal, compares with the seal recorded on the (simulated) chain, recomputes the aggregate.
//! * Chain record (`ChainRecord`): stores ctx digest, seal and the decision claim with the
//!   transcript hash. Three verification modes are distinguished (spec §23): public verifiability
//!   (anyone runs `audit`), trusted attestation (k-of-m auditor attestations), contract-enforced
//!   verification (NOT provided: ~1.4 MB of proof per ballot exceeds on-chain budgets).
//! Hash commitments do not provide availability: the auditor aborts (no decision is accepted) when
//! any committed ballot cannot be retrieved within the audit window (assumption: ≥ 1 honest
//! storage node serves all committed blobs).

use crate::ballot_full::{self, BallotParams, BallotProof, BallotPublic};
use crate::field::Fp;
use crate::ligero::ShotProof;
use crate::ntt::NegacyclicNtt;
use crate::poseidon2::{Digest, DIGEST};
use crate::rlwe_p::{Ct, PublicKey};
use sha2::{Digest as _, Sha512};
use std::collections::{HashMap, HashSet};

pub type Addr = [u8; 64];

fn h512(parts: &[&[u8]]) -> [u8; 64] {
    let mut h = Sha512::new();
    for p in parts {
        h.update((p.len() as u64).to_le_bytes());
        h.update(p);
    }
    let mut o = [0u8; 64];
    o.copy_from_slice(&h.finalize());
    o
}

pub fn addr_of(bytes: &[u8]) -> Addr {
    h512(&[b"PQWOV/blob/v1", bytes])
}

/// One storage node's content-addressed store.
#[derive(Default, Clone)]
pub struct BlobStore {
    blobs: HashMap<Addr, Vec<u8>>,
}
impl BlobStore {
    pub fn put(&mut self, bytes: Vec<u8>) -> Addr {
        let a = addr_of(&bytes);
        self.blobs.insert(a, bytes);
        a
    }
    pub fn get(&self, a: &Addr) -> Option<&Vec<u8>> {
        self.blobs.get(a)
    }
    /// test helpers: a storage node that withholds or corrupts data
    pub fn withhold(&mut self, a: &Addr) {
        self.blobs.remove(a);
    }
    pub fn corrupt(&mut self, a: &Addr, bytes: Vec<u8>) {
        self.blobs.insert(*a, bytes);
    }
}

// ----------------------------------------------------------------------------- canonical codec
fn put_fp(v: &mut Vec<u8>, x: Fp) {
    v.extend_from_slice(&x.0.to_le_bytes());
}
fn put_fps(v: &mut Vec<u8>, xs: &[Fp]) {
    v.extend_from_slice(&(xs.len() as u64).to_le_bytes());
    for x in xs {
        put_fp(v, *x);
    }
}
struct Rd<'a> {
    b: &'a [u8],
    i: usize,
}
impl Rd<'_> {
    fn u64(&mut self) -> Option<u64> {
        let s = self.b.get(self.i..self.i + 8)?;
        self.i += 8;
        Some(u64::from_le_bytes(s.try_into().ok()?))
    }
    fn fp(&mut self) -> Option<Fp> {
        let x = self.u64()?;
        (x < crate::field::P).then_some(Fp(x))
    }
    fn fps(&mut self) -> Option<Vec<Fp>> {
        let n = self.u64()? as usize;
        if n > (1 << 24) {
            return None;
        }
        (0..n).map(|_| self.fp()).collect()
    }
}

/// Canonical encoding of a ballot (public part + proof); the blob address is its hash.
pub fn encode_ballot(publ: &BallotPublic, pr: &BallotProof) -> Vec<u8> {
    let mut v = b"PQWOV/ballot/v1".to_vec();
    for x in publ.poll.iter().chain(publ.root.iter()).chain(publ.nullifier.iter()) {
        put_fp(&mut v, *x);
    }
    put_fps(&mut v, &publ.ct.c0);
    put_fps(&mut v, &publ.ct.c1);
    v.extend_from_slice(&pr.root);
    let pb = bincode::serialize(&pr.proof).expect("proof");
    v.extend_from_slice(&(pb.len() as u64).to_le_bytes());
    v.extend_from_slice(&pb);
    v
}

pub fn decode_ballot(b: &[u8]) -> Option<(BallotPublic, BallotProof)> {
    let tag = b"PQWOV/ballot/v1";
    if !b.starts_with(tag) {
        return None;
    }
    let mut r = Rd { b, i: tag.len() };
    let poll = [r.fp()?, r.fp()?];
    let mut root = [Fp(0); DIGEST];
    for x in root.iter_mut() {
        *x = r.fp()?;
    }
    let mut nullifier = [Fp(0); DIGEST];
    for x in nullifier.iter_mut() {
        *x = r.fp()?;
    }
    let c0 = r.fps()?;
    let c1 = r.fps()?;
    let proot: [u8; 64] = b.get(r.i..r.i + 64)?.try_into().ok()?;
    r.i += 64;
    let n = r.u64()? as usize;
    let proof: ShotProof = bincode::deserialize(b.get(r.i..r.i + n)?).ok()?;
    if r.i + n != b.len() {
        return None;
    }
    Some((BallotPublic { poll, root, nullifier, ct: Ct { c0, c1 } }, BallotProof { root: proot, proof }))
}

// ----------------------------------------------------------------------------- context / manifest
#[derive(Clone, Debug)]
pub struct PollCtx {
    pub poll: [Fp; 2],
    pub snapshot_root: Digest,
    /// threshold τ as a little-endian magnitude (exact for any weight width; T005)
    pub tau: Vec<u8>,
    pub pk_hash: [u8; 64],
    pub params_hash: [u8; 64],
    pub capacity: usize,
}
impl PollCtx {
    pub fn digest(&self) -> [u8; 64] {
        let mut b = Vec::new();
        for x in self.poll.iter().chain(self.snapshot_root.iter()) {
            put_fp(&mut b, *x);
        }
        h512(&[b"PQWOV/poll-ctx/v5", &b, &(self.tau.len() as u64).to_le_bytes(), &self.tau, &self.pk_hash, &self.params_hash, &(self.capacity as u64).to_le_bytes()])
    }
    /// Fiat–Shamir tag every ballot proof of this poll is bound to.
    pub fn fs_tag(&self) -> Vec<u8> {
        self.digest().to_vec()
    }
}
/// Public SHA-512 helper with the board's domain-separation conventions (T006).
pub fn h512_pub(parts: &[&[u8]]) -> [u8; 64] {
    h512(parts)
}
pub fn pk_hash(pk: &PublicKey) -> [u8; 64] {
    let mut v = Vec::new();
    put_fps(&mut v, &pk.a);
    put_fps(&mut v, &pk.b);
    h512(&[b"PQWOV/pk/v4", &v])
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Entry {
    pub seq: usize,
    pub addr: Addr,
    pub nullifier: Digest,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Seal {
    pub count: usize,
    pub acc: [u8; 64],
    pub seal: [u8; 64],
}
#[derive(Clone, Debug)]
pub struct Manifest {
    pub ctx_digest: [u8; 64],
    pub entries: Vec<Entry>,
}

fn acc_step(acc: &[u8; 64], e: &Entry) -> [u8; 64] {
    let mut nb = Vec::new();
    for x in e.nullifier.iter() {
        put_fp(&mut nb, *x);
    }
    h512(&[b"PQWOV/acc/v4", acc, &(e.seq as u64).to_le_bytes(), &e.addr, &nb])
}
pub fn compute_seal(ctx_digest: &[u8; 64], entries: &[Entry]) -> Seal {
    let mut acc = h512(&[b"PQWOV/acc0/v4", ctx_digest]);
    for e in entries {
        acc = acc_step(&acc, e);
    }
    let seal = h512(&[b"PQWOV/seal/v4", ctx_digest, &(entries.len() as u64).to_le_bytes(), &acc]);
    Seal { count: entries.len(), acc, seal }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoardError {
    WrongPoll,
    WrongSnapshot,
    BadProof(String),
    DuplicateNullifier { seq: usize },
    Sealed,
    CapacityExceeded,
    DataUnavailable { seq: usize },
    AddressMismatch { seq: usize },
    Malformed { seq: usize },
    BadSequence { seq: usize },
    SealMismatch,
    ContextMismatch,
}

/// Publisher-side board: admission, storage, sealing.
pub struct Board<'a> {
    pub ctx: PollCtx,
    pub bp: &'a BallotParams,
    pub nt: &'a NegacyclicNtt,
    pub pk: &'a PublicKey,
    pub store: BlobStore,
    pub entries: Vec<Entry>,
    nullifiers: HashSet<Digest>,
    pub sealed: Option<Seal>,
}

impl<'a> Board<'a> {
    pub fn new(ctx: PollCtx, bp: &'a BallotParams, nt: &'a NegacyclicNtt, pk: &'a PublicKey) -> Board<'a> {
        Board { ctx, bp, nt, pk, store: BlobStore::default(), entries: Vec::new(), nullifiers: HashSet::new(), sealed: None }
    }
    pub fn submit(&mut self, publ: &BallotPublic, pr: &BallotProof) -> Result<usize, BoardError> {
        if self.sealed.is_some() {
            return Err(BoardError::Sealed);
        }
        if self.entries.len() >= self.ctx.capacity {
            return Err(BoardError::CapacityExceeded);
        }
        if publ.poll != self.ctx.poll {
            return Err(BoardError::WrongPoll);
        }
        if publ.root != self.ctx.snapshot_root {
            return Err(BoardError::WrongSnapshot);
        }
        if self.nullifiers.contains(&publ.nullifier) {
            return Err(BoardError::DuplicateNullifier { seq: self.entries.len() });
        }
        ballot_full::verify(self.bp, self.nt, self.pk, publ, pr, &self.ctx.fs_tag()).map_err(BoardError::BadProof)?;
        let addr = self.store.put(encode_ballot(publ, pr));
        let seq = self.entries.len();
        self.nullifiers.insert(publ.nullifier);
        self.entries.push(Entry { seq, addr, nullifier: publ.nullifier });
        Ok(seq)
    }
    /// Admission of a ballot whose proof the caller has already verified (e.g. in parallel with
    /// `ballot_full::verify` and the same `fs_tag`): every other admission check is performed.
    pub fn submit_preverified(&mut self, publ: &BallotPublic, pr: &BallotProof) -> Result<usize, BoardError> {
        if self.sealed.is_some() {
            return Err(BoardError::Sealed);
        }
        if self.entries.len() >= self.ctx.capacity {
            return Err(BoardError::CapacityExceeded);
        }
        if publ.poll != self.ctx.poll {
            return Err(BoardError::WrongPoll);
        }
        if publ.root != self.ctx.snapshot_root {
            return Err(BoardError::WrongSnapshot);
        }
        if self.nullifiers.contains(&publ.nullifier) {
            return Err(BoardError::DuplicateNullifier { seq: self.entries.len() });
        }
        let addr = self.store.put(encode_ballot(publ, pr));
        let seq = self.entries.len();
        self.nullifiers.insert(publ.nullifier);
        self.entries.push(Entry { seq, addr, nullifier: publ.nullifier });
        Ok(seq)
    }
    pub fn seal(&mut self) -> Seal {
        let s = compute_seal(&self.ctx.digest(), &self.entries);
        self.sealed = Some(s.clone());
        s
    }
    pub fn manifest(&self) -> Manifest {
        Manifest { ctx_digest: self.ctx.digest(), entries: self.entries.clone() }
    }
}

/// The (simulated) on-chain record: written once per field, read by everyone.
#[derive(Default, Debug, Clone)]
pub struct ChainRecord {
    pub ctx_digest: Option<[u8; 64]>,
    pub seal: Option<[u8; 64]>,
    pub claim: Option<(bool, [u8; 64])>,
    pub attestations: HashSet<usize>,
}
impl ChainRecord {
    pub fn post_ctx(&mut self, d: [u8; 64]) -> bool {
        self.ctx_digest.is_none() && {
            self.ctx_digest = Some(d);
            true
        }
    }
    pub fn post_seal(&mut self, s: [u8; 64]) -> bool {
        self.ctx_digest.is_some() && self.seal.is_none() && {
            self.seal = Some(s);
            true
        }
    }
    pub fn post_claim(&mut self, b: bool, transcript: [u8; 64]) -> bool {
        self.seal.is_some() && self.claim.is_none() && {
            self.claim = Some((b, transcript));
            true
        }
    }
    /// Trusted-attestation mode: accepted once k distinct auditors attested the claim.
    pub fn attest(&mut self, auditor: usize) {
        self.attestations.insert(auditor);
    }
    pub fn accepted_by_attestation(&self, k: usize) -> bool {
        self.claim.is_some() && self.attestations.len() >= k
    }
}

#[derive(Debug, Clone)]
pub struct AuditReport {
    pub count: usize,
    pub seal: [u8; 64],
    pub aggregate_c0_hash: [u8; 64],
    /// T006 (audit A-2): the full ciphertext sum (Σ c0, Σ c1) of the sealed ballots, so that the
    /// trustee session can be bound to exactly this board (see [`session_ctx`]).
    pub sum_c0: Vec<Fp>,
    pub sum_c1: Vec<Fp>,
}

/// Session context of the trustee session for a sealed board (T006, audit A-1): every trustee
/// proof and the sacrifice challenges are bound to the poll context, the seal and the audited
/// ciphertext sum. Verifiers recompute it from the chain record and the board audit.
pub fn session_ctx(poll_digest: &[u8; 64], seal: &[u8; 64], sum_c0: &[Fp], sum_c1: &[Fp]) -> [u8; 64] {
    let mut v = Vec::new();
    put_fps(&mut v, sum_c0);
    put_fps(&mut v, sum_c1);
    h512(&[b"PQWOV/session/v1", poll_digest, seal, &v])
}

fn ct_sums<'a, I: Iterator<Item = &'a BallotPublic>>(n: usize, it: I) -> (Vec<Fp>, Vec<Fp>) {
    let mut c0 = vec![Fp(0); n];
    let mut c1 = vec![Fp(0); n];
    for publ in it {
        for (a, b) in c0.iter_mut().zip(&publ.ct.c0) {
            *a += *b;
        }
        for (a, b) in c1.iter_mut().zip(&publ.ct.c1) {
            *a += *b;
        }
    }
    (c0, c1)
}

/// Same checks as [`audit`], with the proof verifications run on `threads` worker threads.
/// It rejects exactly when [`audit`] rejects (only the reported error may differ when several
/// entries are bad: within a chunk, structural errors are reported before proof errors).
/// T006: the board is processed in chunks of `8·threads` ballots, so at most one chunk of decoded
/// ballots is held in memory next to the store (streaming audit).
pub fn audit_par(ctx: &PollCtx, bp: &BallotParams, nt: &NegacyclicNtt, pk: &PublicKey, chain: &ChainRecord, manifest: &Manifest, store: &BlobStore, threads: usize) -> Result<AuditReport, BoardError> {
    use rayon::prelude::*;
    if chain.ctx_digest != Some(ctx.digest()) || manifest.ctx_digest != ctx.digest() {
        return Err(BoardError::ContextMismatch);
    }
    let seal = compute_seal(&ctx.digest(), &manifest.entries);
    if chain.seal != Some(seal.seal) {
        return Err(BoardError::SealMismatch);
    }
    let tag = ctx.fs_tag();
    let pool = rayon::ThreadPoolBuilder::new().num_threads(threads.max(1)).build().expect("thread pool");
    let n = bp.ring_n;
    let (mut c0, mut c1) = (vec![Fp(0); n], vec![Fp(0); n]);
    let mut seen = HashSet::new();
    let chunk = 8 * threads.max(1);
    for (ci, entries) in manifest.entries.chunks(chunk).enumerate() {
        let mut decoded = Vec::with_capacity(entries.len());
        for (j, e) in entries.iter().enumerate() {
            let i = ci * chunk + j;
            if e.seq != i {
                return Err(BoardError::BadSequence { seq: i });
            }
            let bytes = store.get(&e.addr).ok_or(BoardError::DataUnavailable { seq: i })?;
            if addr_of(bytes) != e.addr {
                return Err(BoardError::AddressMismatch { seq: i });
            }
            let (publ, pr) = decode_ballot(bytes).ok_or(BoardError::Malformed { seq: i })?;
            if publ.poll != ctx.poll {
                return Err(BoardError::WrongPoll);
            }
            if publ.root != ctx.snapshot_root {
                return Err(BoardError::WrongSnapshot);
            }
            if publ.nullifier != e.nullifier || !seen.insert(publ.nullifier) {
                return Err(BoardError::DuplicateNullifier { seq: i });
            }
            decoded.push((publ, pr));
        }
        let bad: Option<(usize, String)> = pool.install(|| {
            decoded
                .par_iter()
                .enumerate()
                .filter_map(|(i, (publ, pr))| ballot_full::verify(bp, nt, pk, publ, pr, &tag).err().map(|e| (i, e)))
                .min_by_key(|(i, _)| *i)
        });
        if let Some((_, e)) = bad {
            return Err(BoardError::BadProof(e));
        }
        let (s0, s1) = ct_sums(n, decoded.iter().map(|(p, _)| p));
        for k in 0..n {
            c0[k] += s0[k];
            c1[k] += s1[k];
        }
    }
    let mut v = Vec::new();
    put_fps(&mut v, &c0);
    Ok(AuditReport { count: manifest.entries.len(), seal: seal.seal, aggregate_c0_hash: h512(&[b"PQWOV/agg-c0", &v]), sum_c0: c0, sum_c1: c1 })
}

/// Independent auditor: everything is re-derived from the chain record and the storage network.
pub fn audit(ctx: &PollCtx, bp: &BallotParams, nt: &NegacyclicNtt, pk: &PublicKey, chain: &ChainRecord, manifest: &Manifest, store: &BlobStore) -> Result<AuditReport, BoardError> {
    if chain.ctx_digest != Some(ctx.digest()) || manifest.ctx_digest != ctx.digest() {
        return Err(BoardError::ContextMismatch);
    }
    let seal = compute_seal(&ctx.digest(), &manifest.entries);
    if chain.seal != Some(seal.seal) {
        return Err(BoardError::SealMismatch);
    }
    let mut seen = HashSet::new();
    let mut cts = Vec::new();
    for (i, e) in manifest.entries.iter().enumerate() {
        if e.seq != i {
            return Err(BoardError::BadSequence { seq: i });
        }
        let bytes = store.get(&e.addr).ok_or(BoardError::DataUnavailable { seq: i })?;
        if addr_of(bytes) != e.addr {
            return Err(BoardError::AddressMismatch { seq: i });
        }
        let (publ, pr) = decode_ballot(bytes).ok_or(BoardError::Malformed { seq: i })?;
        if publ.poll != ctx.poll {
            return Err(BoardError::WrongPoll);
        }
        if publ.root != ctx.snapshot_root {
            return Err(BoardError::WrongSnapshot);
        }
        if publ.nullifier != e.nullifier || !seen.insert(publ.nullifier) {
            return Err(BoardError::DuplicateNullifier { seq: i });
        }
        ballot_full::verify(bp, nt, pk, &publ, &pr, &ctx.fs_tag()).map_err(BoardError::BadProof)?;
        cts.push(publ);
    }
    // aggregate (component-wise sum; the threshold shift is applied by the DtD session)
    let (c0, c1) = ct_sums(bp.ring_n, cts.iter());
    let mut v = Vec::new();
    put_fps(&mut v, &c0);
    Ok(AuditReport { count: manifest.entries.len(), seal: seal.seal, aggregate_c0_hash: h512(&[b"PQWOV/agg-c0", &v]), sum_c0: c0, sum_c1: c1 })
}
