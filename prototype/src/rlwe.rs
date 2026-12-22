//! Ballot key: RLWE (LPR/BFV-style) public-key encryption over Z_{2^64}[X]/(X^N+1) with an
//! a-of-a additive threshold key generated without a dealer.
//! Spec: spec/pq-wov-spec.md §4.1 (DKG), §4.2 (Enc), §4.3 (Evaluate), §4.4 (PhaseShare/RoundShare).
//! Lean: lean/PQWOV/Phase.lean (`enc_phase`, `agg_phase`, `phaseShare_sum`, `joint_pk`),
//!       lean/PQWOV/Rounding.lean (`roundShare`, `rps_exact`).

use crate::ring::{self, Poly};
use rand::Rng;

#[derive(Clone, Debug)]
pub struct PublicKey {
    pub a: Poly,
    pub b: Poly,
}

#[derive(Clone, Debug)]
pub struct Ct {
    pub c0: Poly,
    pub c1: Poly,
}

impl Ct {
    pub fn zero(n: usize) -> Ct {
        Ct { c0: ring::zero(n), c1: ring::zero(n) }
    }
    pub fn add_assign(&mut self, o: &Ct) {
        ring::add_assign(&mut self.c0, &o.c0);
        ring::add_assign(&mut self.c1, &o.c1);
    }
    /// Serialized size in bytes (2 N 64-bit words).
    pub fn bytes(&self) -> usize {
        16 * self.c0.len()
    }
}

/// One trustee's DKG contribution: secret share s_j (ternary), noise e_j, public b_j = a s_j + e_j.
#[derive(Clone, Debug)]
pub struct KeyShare {
    pub s: Poly,
    pub e: Poly,
    pub b_j: Poly,
}

/// Dealer-free additive DKG: common uniform `a` (in deployment: hash of a public seed),
/// each trustee publishes b_j = a s_j + e_j (with a PQ NIZK of shortness, PO-ZK-K, not implemented);
/// pk = (a, Σ b_j). Lean: `joint_pk`.
pub fn dkg<R: Rng>(rng: &mut R, a_count: usize, n: usize, eta: u32) -> (PublicKey, Vec<KeyShare>) {
    let a = ring::sample_uniform(rng, n);
    let mut b = ring::zero(n);
    let mut shares = Vec::with_capacity(a_count);
    for _ in 0..a_count {
        let s = ring::sample_ternary(rng, n);
        let e = ring::sample_cbd(rng, n, eta);
        let b_j = ring::add(&ring::mul(&a, &s), &e);
        ring::add_assign(&mut b, &b_j);
        shares.push(KeyShare { s, e, b_j });
    }
    (PublicKey { a, b }, shares)
}

/// Randomness of one encryption (kept by tests to check noise bounds; a PQ NIZK proves its
/// shortness in deployment, PO-ZK-B).
#[derive(Clone, Debug)]
pub struct EncRand {
    pub u: Poly,
    pub e1: Poly,
    pub e2: Poly,
}

/// Enc(m) = (b u + e1 + Δ m, a u + e2), Δ = 2^delta_log, m given by its first coefficients.
pub fn encrypt<R: Rng>(
    rng: &mut R,
    pk: &PublicKey,
    msg: &[u64],
    delta_log: u32,
    eta: u32,
) -> (Ct, EncRand) {
    let scaled: Vec<u64> = msg.iter().map(|m| m.wrapping_shl(delta_log)).collect();
    encrypt_raw(rng, pk, &scaled, eta)
}

/// Encryption of already-scaled message words (used by the bit key with Δ2 = ⌊2^64/3⌋).
pub fn encrypt_raw<R: Rng>(rng: &mut R, pk: &PublicKey, scaled: &[u64], eta: u32) -> (Ct, EncRand) {
    let n = pk.a.len();
    let u = ring::sample_ternary(rng, n);
    let e1 = ring::sample_cbd(rng, n, eta);
    let e2 = ring::sample_cbd(rng, n, eta);
    let mut c0 = ring::add(&ring::mul(&pk.b, &u), &e1);
    for (k, m) in scaled.iter().enumerate() {
        c0[k] = c0[k].wrapping_add(*m);
    }
    let c1 = ring::add(&ring::mul(&pk.a, &u), &e2);
    (Ct { c0, c1 }, EncRand { u, e1, e2 })
}

/// Deterministic re-encryption with given randomness (used by the relation check).
pub fn encrypt_with(pk: &PublicKey, msg: &[u64], delta_log: u32, rnd: &EncRand) -> Ct {
    let mut c0 = ring::add(&ring::mul(&pk.b, &rnd.u), &rnd.e1);
    for (k, m) in msg.iter().enumerate() {
        c0[k] = c0[k].wrapping_add(m.wrapping_shl(delta_log));
    }
    let c1 = ring::add(&ring::mul(&pk.a, &rnd.u), &rnd.e2);
    Ct { c0, c1 }
}

/// Public deterministic aggregation + centring offset Δ/2 on the first `k` coefficients.
/// Lean: `Ct.phase_sum`, `Ct.phase_addConst`.
pub fn aggregate(cts: &[&Ct], n: usize, k: usize, delta_log: u32) -> Ct {
    let mut acc = Ct::zero(n);
    for c in cts {
        acc.add_assign(c);
    }
    let half = 1u64 << (delta_log - 1);
    for i in 0..k {
        acc.c0[i] = acc.c0[i].wrapping_add(half);
    }
    acc
}

/// Local phase share of trustee `j` on coefficient `i`: [j = 0]·c0[i] − (c1 s_j)[i].
/// Never published. Lean: `phaseShare`, `phaseShare_sum`.
pub fn phase_share_coeff(ct: &Ct, s_j: &Poly, j: usize, i: usize) -> u64 {
    let t = ring::mul_coeff(&ct.c1, s_j, i);
    let base = if j == 0 { ct.c0[i] } else { 0 };
    base.wrapping_sub(t)
}

/// Local rounding: h = ⌊(φ + 2^(r-1)) / 2^r⌋ mod 2^ell. Lean: `roundShare` (+ `inputBits`).
/// Wrapping mod 2^64 changes the result by multiples of 2^(64-r) = 2^ell, invisible mod 2^ell.
pub fn round_share(phi: u64, r: u32, ell: u32) -> u64 {
    let x = phi.wrapping_add(1u64 << (r - 1)) >> r;
    if ell >= 64 {
        x
    } else {
        x & ((1u64 << ell) - 1)
    }
}

/// Test-only full decryption phase c0 − c1 s (needs the joint secret).
pub fn phase_full(ct: &Ct, s: &Poly) -> Poly {
    ring::sub(&ct.c0, &ring::mul(&ct.c1, s))
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::SeedableRng;
    use rand_chacha::ChaCha20Rng;

    #[test]
    fn enc_phase_and_noise_bound() {
        let mut rng = ChaCha20Rng::seed_from_u64(7);
        let n = 256;
        let a = 3;
        let eta = 2;
        let (pk, shares) = dkg(&mut rng, a, n, eta);
        let mut s = ring::zero(n);
        for sh in &shares {
            ring::add_assign(&mut s, &sh.s);
        }
        let dl = 40;
        let msg = vec![5u64, 7, 0, 1];
        let (ct, _) = encrypt(&mut rng, &pk, &msg, dl, eta);
        let ph = phase_full(&ct, &s);
        let bound = 2 * (n as u64) * (a as u64) * (eta as u64) + eta as u64;
        for k in 0..n {
            let m = if k < msg.len() { msg[k] } else { 0 };
            let e = ph[k].wrapping_sub(m << dl);
            assert!(ring::centered(e).unsigned_abs() <= bound);
        }
        // phase shares sum to the phase
        for k in 0..4 {
            let mut acc = 0u64;
            for (j, sh) in shares.iter().enumerate() {
                acc = acc.wrapping_add(phase_share_coeff(&ct, &sh.s, j, k));
            }
            assert_eq!(acc, ph[k]);
        }
    }
}
