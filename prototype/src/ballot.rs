//! Registry (snapshot), credentials, nullifiers, weighted ballots and the ballot relation.
//! Spec: spec/pq-wov-spec.md §4.2 (Register, BallotGen, R_ballot) and S1.
//! Lean: lean/PQWOV/Semantics.lean (`ValidContribution`, limbs), Protocol.lean (`cred_injOn`).
//!
//! PROTOTYPE NOTE: `relation_check` evaluates R_ballot on the witness. In the protocol this is
//! replaced by verifying a post-quantum NIZK (e.g. Ligero/Aurora-style hash-based proof) of the
//! *same* relation (proof obligation PO-ZK-B). No NIZK is implemented in T001.

use crate::params::Params;
use crate::rlwe::{self, Ct, EncRand, PublicKey};
use num_bigint::BigUint;
use num_traits::{One, Zero};
use rand::Rng;
use sha2::{Digest, Sha256};

pub type H256 = [u8; 32];

/// Domain-separated, length-prefixed SHA-256 (prefix-free framing).
pub fn hash(domain: &str, parts: &[&[u8]]) -> H256 {
    let mut h = Sha256::new();
    h.update((domain.len() as u32).to_le_bytes());
    h.update(domain.as_bytes());
    for p in parts {
        h.update((p.len() as u64).to_le_bytes());
        h.update(p);
    }
    h.finalize().into()
}

/// Fixed-width (32-byte little-endian) encoding of a weight < 2^256.
pub fn weight_bytes(w: &BigUint) -> [u8; 32] {
    let mut out = [0u8; 32];
    let b = w.to_bytes_le();
    assert!(b.len() <= 32, "weight exceeds 256 bits");
    out[..b.len()].copy_from_slice(&b);
    out
}

#[derive(Clone, Debug)]
pub struct Credential {
    pub secret: H256,
    pub weight: BigUint,
}

pub fn cred_commit(secret: &H256) -> H256 {
    hash("PQWOV/cred", &[secret])
}

pub fn leaf(secret: &H256, w: &BigUint) -> H256 {
    hash("PQWOV/leaf", &[&cred_commit(secret), &weight_bytes(w)])
}

pub fn nullifier(secret: &H256, poll_id: &H256) -> H256 {
    hash("PQWOV/nullifier", &[secret, poll_id])
}

/// Snapshot registry: Merkle tree (SHA-256) over leaves H(H(secret), w).
pub struct Registry {
    pub levels: Vec<Vec<H256>>,
}

impl Registry {
    pub fn build(creds: &[Credential]) -> Registry {
        let mut lvl: Vec<H256> = creds.iter().map(|c| leaf(&c.secret, &c.weight)).collect();
        let size = lvl.len().next_power_of_two().max(1);
        while lvl.len() < size {
            lvl.push(hash("PQWOV/emptyleaf", &[]));
        }
        let mut levels = vec![lvl];
        while levels.last().unwrap().len() > 1 {
            let prev = levels.last().unwrap();
            let next: Vec<H256> =
                prev.chunks(2).map(|c| hash("PQWOV/node", &[&c[0], &c[1]])).collect();
            levels.push(next);
        }
        Registry { levels }
    }
    pub fn root(&self) -> H256 {
        self.levels.last().unwrap()[0]
    }
    pub fn path(&self, mut idx: usize) -> Vec<H256> {
        let mut p = Vec::new();
        for lvl in &self.levels[..self.levels.len() - 1] {
            p.push(lvl[idx ^ 1]);
            idx >>= 1;
        }
        p
    }
}

pub fn verify_path(root: &H256, lf: &H256, mut idx: usize, path: &[H256]) -> bool {
    let mut cur = *lf;
    for sib in path {
        cur = if idx & 1 == 0 {
            hash("PQWOV/node", &[&cur, sib])
        } else {
            hash("PQWOV/node", &[sib, &cur])
        };
        idx >>= 1;
    }
    &cur == root
}

/// Radix-2^beta limbs of a weight (K limbs).
pub fn limbs(w: &BigUint, beta: u32, k: usize) -> Vec<u64> {
    let mask = (BigUint::one() << beta) - BigUint::one();
    (0..k)
        .map(|i| {
            let l: BigUint = (w >> (beta as usize * i)) & &mask;
            l.iter_u64_digits().next().unwrap_or(0)
        })
        .collect()
}

/// Public part of a ballot (what is posted on the board).
#[derive(Clone, Debug)]
pub struct Ballot {
    pub ct: Ct,
    pub nullifier: H256,
}

impl Ballot {
    pub fn digest(&self) -> H256 {
        let mut c0b = Vec::with_capacity(8 * self.ct.c0.len());
        for x in &self.ct.c0 {
            c0b.extend_from_slice(&x.to_le_bytes());
        }
        let mut c1b = Vec::with_capacity(8 * self.ct.c1.len());
        for x in &self.ct.c1 {
            c1b.extend_from_slice(&x.to_le_bytes());
        }
        hash("PQWOV/ballot", &[&self.nullifier, &c0b, &c1b])
    }
}

/// Witness of R_ballot (private to the voter; a NIZK proves knowledge of it).
#[derive(Clone, Debug)]
pub struct Witness {
    pub secret: H256,
    pub weight: BigUint,
    pub vote: u64,
    pub leaf_index: usize,
    pub path: Vec<H256>,
    pub rnd: EncRand,
}

/// BallotGen: contribution x = v·w, limb-encoded, encrypted under the joint key.
pub fn cast<R: Rng>(
    rng: &mut R,
    p: &Params,
    pk: &PublicKey,
    reg: &Registry,
    cred: &Credential,
    leaf_index: usize,
    vote: u64,
    poll_id: &H256,
) -> (Ballot, Witness) {
    let x = if vote == 1 { cred.weight.clone() } else { BigUint::zero() };
    let msg = limbs(&x, p.beta, p.k_limbs);
    let (ct, rnd) = rlwe::encrypt(rng, pk, &msg, p.delta_log(), p.eta);
    let b = Ballot { ct, nullifier: nullifier(&cred.secret, poll_id) };
    let w = Witness {
        secret: cred.secret,
        weight: cred.weight.clone(),
        vote,
        leaf_index,
        path: reg.path(leaf_index),
        rnd,
    };
    (b, w)
}

#[derive(Debug, PartialEq, Eq)]
pub enum BallotError {
    IllegalVote,
    WeightTooWide,
    NotRegistered,
    BadNullifier,
    BadCiphertext,
    RandomnessTooLarge,
    DuplicateNullifier,
}

fn small(poly: &[u64], bound: u64) -> bool {
    poly.iter().all(|x| crate::ring::centered(*x).unsigned_abs() <= bound)
}

/// R_ballot: statement (pk, root, poll, ballot); witness (secret, w, v, path, randomness).
pub fn relation_check(
    p: &Params,
    pk: &PublicKey,
    root: &H256,
    poll_id: &H256,
    b: &Ballot,
    w: &Witness,
) -> Result<(), BallotError> {
    if w.vote > 1 {
        return Err(BallotError::IllegalVote);
    }
    if w.weight.bits() > p.lw as u64 {
        return Err(BallotError::WeightTooWide);
    }
    if !verify_path(root, &leaf(&w.secret, &w.weight), w.leaf_index, &w.path) {
        return Err(BallotError::NotRegistered);
    }
    if b.nullifier != nullifier(&w.secret, poll_id) {
        return Err(BallotError::BadNullifier);
    }
    if !(small(&w.rnd.u, 1) && small(&w.rnd.e1, p.eta as u64) && small(&w.rnd.e2, p.eta as u64)) {
        return Err(BallotError::RandomnessTooLarge);
    }
    let x = if w.vote == 1 { w.weight.clone() } else { BigUint::zero() };
    let msg = limbs(&x, p.beta, p.k_limbs);
    let ct = rlwe::encrypt_with(pk, &msg, p.delta_log(), &w.rnd);
    if ct.c0 != b.ct.c0 || ct.c1 != b.ct.c1 {
        return Err(BallotError::BadCiphertext);
    }
    Ok(())
}
