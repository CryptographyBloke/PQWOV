//! Sealed board with exact binding (S4).
//! Spec: spec/pq-wov-spec.md §4.3 (Seal) and §5 (PublicVerify: Binding).

use crate::ballot::{hash, relation_check, Ballot, BallotError, Witness, H256};
use crate::params::Params;
use crate::rlwe::PublicKey;
use num_bigint::BigUint;
use std::collections::HashSet;

/// Poll context fixed before voting: poll id, snapshot root, threshold, key hash, capacity.
#[derive(Clone, Debug)]
pub struct Context {
    pub poll_id: H256,
    pub root: H256,
    pub tau: BigUint,
    pub pk_hash: H256,
    pub capacity: usize,
}

impl Context {
    pub fn digest(&self) -> H256 {
        hash(
            "PQWOV/context",
            &[
                &self.poll_id,
                &self.root,
                &self.tau.to_bytes_le(),
                &self.pk_hash,
                &(self.capacity as u64).to_le_bytes(),
            ],
        )
    }
}

pub fn pk_hash(pk: &PublicKey) -> H256 {
    let mut v = Vec::with_capacity(16 * pk.a.len());
    for x in pk.a.iter().chain(pk.b.iter()) {
        v.extend_from_slice(&x.to_le_bytes());
    }
    hash("PQWOV/pk", &[&v])
}

pub struct Board {
    pub ctx: Context,
    pub ballots: Vec<Ballot>,
    pub nullifiers: HashSet<H256>,
    pub acc: H256,
    pub sealed: Option<H256>,
}

impl Board {
    pub fn new(ctx: Context) -> Board {
        let acc = hash("PQWOV/acc0", &[&ctx.digest()]);
        Board { ctx, ballots: Vec::new(), nullifiers: HashSet::new(), acc, sealed: None }
    }

    /// Admission: relation check (stand-in for NIZK verification), nullifier uniqueness,
    /// append-only accumulator.
    pub fn submit(
        &mut self,
        p: &Params,
        pk: &PublicKey,
        b: Ballot,
        w: &Witness,
    ) -> Result<(), BallotError> {
        assert!(self.sealed.is_none(), "board already sealed");
        relation_check(p, pk, &self.ctx.root, &self.ctx.poll_id, &b, w)?;
        if self.nullifiers.contains(&b.nullifier) {
            return Err(BallotError::DuplicateNullifier);
        }
        self.nullifiers.insert(b.nullifier);
        self.acc = hash("PQWOV/acc", &[&self.acc, &b.digest()]);
        self.ballots.push(b);
        Ok(())
    }

    /// Seal: binds context, ordered ballot digests (via accumulator) and count.
    pub fn seal(&mut self) -> H256 {
        let h = hash(
            "PQWOV/seal",
            &[&self.ctx.digest(), &self.acc, &(self.ballots.len() as u64).to_le_bytes()],
        );
        self.sealed = Some(h);
        h
    }

    /// Recompute the sealed hash from an ordered ballot list (used by PublicVerify / Binding).
    pub fn recompute_seal(ctx: &Context, ballots: &[Ballot]) -> H256 {
        let mut acc = hash("PQWOV/acc0", &[&ctx.digest()]);
        for b in ballots {
            acc = hash("PQWOV/acc", &[&acc, &b.digest()]);
        }
        hash("PQWOV/seal", &[&ctx.digest(), &acc, &(ballots.len() as u64).to_le_bytes()])
    }
}
