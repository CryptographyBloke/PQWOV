//! Poseidon2 permutation over Goldilocks (t = 12, d = 7, R_F = 8, R_P = 22), following the
//! reference implementation HorizenLabs/poseidon2 (`poseidon2.rs::permutation`) exactly, and the
//! hash modes used by the T003 ballot relation (spec §15):
//! * `compress(l, r)`  = Trunc_6(P(l ‖ r) + (l ‖ r))          — Merkle 2-to-1 (6-element digests);
//! * `hash_fixed(tag, x)` = Trunc_6(P(x ‖ 0… ‖ tag)), |x| ≤ 11 — credential, leaf, nullifier.
//! 6 Goldilocks elements ≈ 384 bits: generic collision resistance 2^192 classical / ≈2^128 quantum
//! (BHT); the permutation itself is designed for 128-bit classical security (CONDITIONAL, spec §16).

use crate::field::Fp;
#[path = "poseidon2_consts.rs"]
mod consts;
pub use consts::{DIAG12_M_1, RC12};

pub const T: usize = 12;
pub const RF_BEGIN: usize = 4;
pub const RP: usize = 22;
pub const ROUNDS: usize = 30;
pub const DIGEST: usize = 6;

pub type Digest = [Fp; DIGEST];

pub fn sbox(x: Fp) -> Fp {
    let x2 = x * x;
    let x4 = x2 * x2;
    x4 * x2 * x
}

fn matmul_m4(s: &mut [Fp]) {
    for c in 0..T / 4 {
        let i = 4 * c;
        let t0 = s[i] + s[i + 1];
        let t1 = s[i + 2] + s[i + 3];
        let t2 = s[i + 1] + s[i + 1] + t1;
        let t3 = s[i + 3] + s[i + 3] + t0;
        let t4 = t1 + t1 + t1 + t1 + t3;
        let t5 = t0 + t0 + t0 + t0 + t2;
        let t6 = t3 + t5;
        let t7 = t2 + t4;
        s[i] = t6;
        s[i + 1] = t5;
        s[i + 2] = t7;
        s[i + 3] = t4;
    }
}

pub fn matmul_external(s: &mut [Fp]) {
    matmul_m4(s);
    let mut stored = [Fp::ZERO; 4];
    for (l, st) in stored.iter_mut().enumerate() {
        for j in 0..T / 4 {
            *st += s[4 * j + l];
        }
    }
    for (i, x) in s.iter_mut().enumerate() {
        *x += stored[i % 4];
    }
}

pub fn matmul_internal(s: &mut [Fp]) {
    let sum: Fp = s.iter().copied().sum();
    for (i, x) in s.iter_mut().enumerate() {
        *x = *x * Fp(DIAG12_M_1[i]) + sum;
    }
}

pub fn permutation(input: &[Fp; T]) -> [Fp; T] {
    let mut s = *input;
    matmul_external(&mut s);
    for r in 0..ROUNDS {
        let full = !(RF_BEGIN..RF_BEGIN + RP).contains(&r);
        if full {
            for (i, x) in s.iter_mut().enumerate() {
                *x = sbox(*x + Fp(RC12[r][i]));
            }
            matmul_external(&mut s);
        } else {
            s[0] = sbox(s[0] + Fp(RC12[r][0]));
            matmul_internal(&mut s);
        }
    }
    s
}

pub fn compress(l: &Digest, r: &Digest) -> Digest {
    let mut x = [Fp::ZERO; T];
    x[..DIGEST].copy_from_slice(l);
    x[DIGEST..].copy_from_slice(r);
    let y = permutation(&x);
    std::array::from_fn(|i| y[i] + x[i])
}

pub fn hash_fixed(tag: u64, inputs: &[Fp]) -> Digest {
    assert!(inputs.len() < T);
    let mut x = [Fp::ZERO; T];
    x[..inputs.len()].copy_from_slice(inputs);
    x[T - 1] = Fp::new(tag);
    let y = permutation(&x);
    std::array::from_fn(|i| y[i])
}

/// Domain tags.
pub const TAG_CRED: u64 = 0x5051574f_43524544; // "PQWOCRED"
pub const TAG_LEAF: u64 = 0x5051574f_4c454146; // "PQWOLEAF"
pub const TAG_NULL: u64 = 0x5051574f_4e554c4c; // "PQWONULL"

#[cfg(test)]
mod tests {
    use super::*;
    /// Known-answer test from the reference implementation (`kats`, input 0..11).
    #[test]
    fn poseidon2_goldilocks12_kat() {
        let input: [Fp; T] = std::array::from_fn(|i| Fp::new(i as u64));
        let out = permutation(&input);
        let expect: [u64; 12] = [
            0x01eaef96bdf1c0c1,
            0x1f0d2cc525b2540c,
            0x6282c1dfe1e0358d,
            0xe780d721f698e1e6,
            0x280c0b6f753d833b,
            0x1b942dd5023156ab,
            0x43f0df3fcccb8398,
            0xe8e8190585489025,
            0x56bdbf72f77ada22,
            0x7911c32bf9dcd705,
            0xec467926508fbe67,
            0x6a50450ddf85a6ed,
        ];
        for i in 0..T {
            assert_eq!(out[i].0, expect[i], "lane {i}");
        }
    }
}
