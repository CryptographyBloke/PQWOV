//! v0.2 ballot key: RLWE over R_q = F_q[X]/(X^N+1) with q = Goldilocks prime (NTT-friendly),
//! a-of-a dealer-free additive key, BFV-style rounded-scaling encoding, public threshold
//! shift folded into the aggregate ("direct predicate"), and general-modulus rounded phase
//! shares (T-RPS-G, lean/PQWOV/RoundingGeneral.lean).
//! Spec: spec/pq-wov-spec.md §10 (v0.2).

use crate::field::{Fp, P};
use crate::ntt::{negacyclic_coeff, NegacyclicNtt};
use rand::Rng;

pub const Q: u64 = P;

#[derive(Clone, Debug)]
pub struct PublicKey {
    pub a: Vec<Fp>,
    pub b: Vec<Fp>,
}

#[derive(Clone, Debug)]
pub struct Ct {
    pub c0: Vec<Fp>,
    pub c1: Vec<Fp>,
}

impl Ct {
    pub fn bytes(&self) -> usize {
        16 * self.c0.len()
    }
}

/// Long-term key share of trustee j: ternary s_j, CBD(eta) e_j, public b_j = a s_j + e_j.
#[derive(Clone, Debug)]
pub struct KeyShare {
    pub s: Vec<i8>,
    pub e: Vec<i8>,
    pub b_j: Vec<Fp>,
}

pub fn to_fp(v: &[i8]) -> Vec<Fp> {
    v.iter().map(|x| Fp::from_i64(*x as i64)).collect()
}

pub fn sample_ternary<R: Rng>(rng: &mut R, n: usize) -> Vec<i8> {
    (0..n).map(|_| rng.gen_range(-1i8..=1)).collect()
}

pub fn sample_cbd<R: Rng>(rng: &mut R, n: usize, eta: u32) -> Vec<i8> {
    (0..n)
        .map(|_| {
            let mut s = 0i8;
            for _ in 0..eta {
                s += rng.gen::<bool>() as i8;
                s -= rng.gen::<bool>() as i8;
            }
            s
        })
        .collect()
}

/// CBD(eta) sample together with its 2*eta defining bits (needed as Ligero witness).
pub fn sample_cbd_bits<R: Rng>(rng: &mut R, n: usize, eta: u32) -> (Vec<i8>, Vec<Vec<bool>>) {
    let mut bits = vec![vec![false; n]; 2 * eta as usize];
    let mut e = vec![0i8; n];
    for t in 0..n {
        let mut s = 0i8;
        for i in 0..eta as usize {
            let x = rng.gen::<bool>();
            let y = rng.gen::<bool>();
            bits[2 * i][t] = x;
            bits[2 * i + 1][t] = y;
            s += x as i8 - y as i8;
        }
        e[t] = s;
    }
    (e, bits)
}

pub struct KeyShareWitness {
    pub share: KeyShare,
    /// ternary s = s_plus - s_minus with disjoint bits
    pub s_plus: Vec<bool>,
    pub s_minus: Vec<bool>,
    /// e = sum_i (bits[2i] - bits[2i+1])
    pub e_bits: Vec<Vec<bool>>,
}

pub fn keygen_share<R: Rng>(rng: &mut R, nt: &NegacyclicNtt, a: &[Fp], eta: u32) -> KeyShareWitness {
    let n = a.len();
    let s = sample_ternary(rng, n);
    let (e, e_bits) = sample_cbd_bits(rng, n, eta);
    let as_ = nt.mul(a, &to_fp(&s));
    let b_j: Vec<Fp> = as_.iter().zip(&e).map(|(x, ei)| *x + Fp::from_i64(*ei as i64)).collect();
    let s_plus = s.iter().map(|x| *x == 1).collect();
    let s_minus = s.iter().map(|x| *x == -1).collect();
    KeyShareWitness { share: KeyShare { s, e, b_j }, s_plus, s_minus, e_bits }
}

pub fn joint_pk(a: &[Fp], shares: &[&KeyShare]) -> PublicKey {
    let n = a.len();
    let mut b = vec![Fp::ZERO; n];
    for sh in shares {
        for (x, y) in b.iter_mut().zip(&sh.b_j) {
            *x += *y;
        }
    }
    PublicKey { a: a.to_vec(), b }
}

/// Rounded scaling: round(q * x / M) for x < M (M a power of two).
pub fn encode(x: u64, m_log: u32) -> Fp {
    let m = 1u128 << m_log;
    Fp::new((((Q as u128) * (x as u128) + m / 2) / m) as u64)
}

/// round(q * (2x + 1) / (2M)): plaintext x plus the centring offset 1/2.
pub fn encode_centered(x: u64, m_log: u32) -> Fp {
    let den = 1u128 << (m_log + 1);
    Fp::new((((Q as u128) * (2 * x as u128 + 1) + den / 2) / den) as u64)
}

pub struct EncRand {
    pub u: Vec<i8>,
    pub e1: Vec<i8>,
    pub e2: Vec<i8>,
}

/// Enc(m) = (b u + e1 + enc(m), a u + e2).
pub fn encrypt<R: Rng>(
    rng: &mut R,
    nt: &NegacyclicNtt,
    pk: &PublicKey,
    msg: &[u64],
    m_log: u32,
    eta: u32,
) -> (Ct, EncRand) {
    let n = pk.a.len();
    let u = sample_ternary(rng, n);
    let e1 = sample_cbd(rng, n, eta);
    let e2 = sample_cbd(rng, n, eta);
    let ct = encrypt_with(nt, pk, msg, m_log, &u, &e1, &e2);
    (ct, EncRand { u, e1, e2 })
}

pub fn encrypt_with(
    nt: &NegacyclicNtt,
    pk: &PublicKey,
    msg: &[u64],
    m_log: u32,
    u: &[i8],
    e1: &[i8],
    e2: &[i8],
) -> Ct {
    let uf = to_fp(u);
    let bu = nt.mul(&pk.b, &uf);
    let au = nt.mul(&pk.a, &uf);
    let mut c0: Vec<Fp> = bu.iter().zip(e1).map(|(x, e)| *x + Fp::from_i64(*e as i64)).collect();
    for (k, m) in msg.iter().enumerate() {
        c0[k] += encode(*m, m_log);
    }
    let c1: Vec<Fp> = au.iter().zip(e2).map(|(x, e)| *x + Fp::from_i64(*e as i64)).collect();
    Ct { c0, c1 }
}

/// Public, deterministic Evaluate with threshold shift: C_agg = sum C_i + (sum_k enc_c(shift_k) X^k, 0)
/// where enc_c(c) = round(q (2c+1)/(2M)) adds the plaintext shift c (digit of 2^{L'} - tau) and the
/// centring offset. Lean: `phase_sum`, `phase_addConst`.
pub fn aggregate(cts: &[&Ct], n: usize, shift: &[u64], m_log: u32) -> Ct {
    let mut c0 = vec![Fp::ZERO; n];
    let mut c1 = vec![Fp::ZERO; n];
    for c in cts {
        for i in 0..n {
            c0[i] += c.c0[i];
            c1[i] += c.c1[i];
        }
    }
    for (k, s) in shift.iter().enumerate() {
        c0[k] += encode_centered(*s, m_log);
    }
    Ct { c0, c1 }
}

/// Phase share of trustee j on coefficient k (never published).
pub fn phase_share(ct: &Ct, s_j: &[Fp], j: usize, k: usize) -> Fp {
    let t = negacyclic_coeff(&ct.c1, s_j, k);
    let base = if j == 0 { ct.c0[k] } else { Fp::ZERO };
    base - t
}

/// Witness of the (relaxed) rounding relation  2^ell * phi + (q-1)/2 = q * h' + rho,
/// with phi, rho in [0, 2^64) and h' in [0, 2^{ell+1}); the MPC input is h = h' mod 2^ell.
#[derive(Clone, Debug)]
pub struct RoundWitness {
    pub phi: u64,
    pub hprime: u64,
    pub rho: u64,
    pub h: u64,
}

/// General-modulus rounding (T-RPS-G): h = floor((2^ell phi + (q-1)/2)/q) mod 2^ell.
pub fn round_share(phi: Fp, ell: u32) -> RoundWitness {
    assert!(ell <= 62);
    let x = ((phi.0 as u128) << ell) + ((Q as u128 - 1) / 2);
    let hprime = (x / Q as u128) as u64;
    let rho = (x % Q as u128) as u64;
    RoundWitness { phi: phi.0, hprime, rho, h: hprime & ((1u64 << ell) - 1) }
}

/// Test-only: full phase c0 - c1 s.
pub fn phase_full(nt: &NegacyclicNtt, ct: &Ct, s: &[Fp]) -> Vec<Fp> {
    let cs = nt.mul(&ct.c1, s);
    ct.c0.iter().zip(&cs).map(|(x, y)| *x - *y).collect()
}

#[cfg(test)]
mod tests {
    use crate::field::FieldRng;
    use super::*;
    use rand::SeedableRng;
    use rand_chacha::ChaCha20Rng;

    #[test]
    fn rps_general_recovers_limb_sums() {
        let mut rng = ChaCha20Rng::seed_from_u64(5);
        let n = 1024;
        let a_cnt = 5;
        let eta = 2;
        let nt = NegacyclicNtt::new(n);
        let a: Vec<Fp> = (0..n).map(|_| rng.fp()).collect();
        let ks: Vec<KeyShareWitness> = (0..a_cnt).map(|_| keygen_share(&mut rng, &nt, &a, eta)).collect();
        let pk = joint_pk(&a, &ks.iter().map(|k| &k.share).collect::<Vec<_>>());
        let m_log = 20u32;
        let gamma = 4u32;
        let ell = m_log + gamma;
        // 37 ballots with limb values < 2^12, plus a public shift digit
        let mut sums = vec![0u64; 3];
        let mut cts = Vec::new();
        for _ in 0..37 {
            let msg: Vec<u64> = (0..3).map(|_| rng.gen_range(0..4096)).collect();
            for k in 0..3 {
                sums[k] += msg[k];
            }
            cts.push(encrypt(&mut rng, &nt, &pk, &msg, m_log, eta).0);
        }
        let shift = vec![5u64, 0, 77];
        let refs: Vec<&Ct> = cts.iter().collect();
        let agg = aggregate(&refs, n, &shift, m_log);
        let mut s_fp: Vec<Vec<Fp>> = Vec::new();
        for k in &ks {
            s_fp.push(to_fp(&k.share.s));
        }
        for k in 0..3 {
            let mut hsum: u64 = 0;
            for j in 0..a_cnt {
                let phi = phase_share(&agg, &s_fp[j], j, k);
                let w = round_share(phi, ell);
                // relation check
                let lhs = ((w.phi as u128) << ell) + (Q as u128 - 1) / 2;
                assert_eq!(lhs, (Q as u128) * (w.hprime as u128) + w.rho as u128);
                hsum = hsum.wrapping_add(w.h);
            }
            let dec = (hsum & ((1u64 << ell) - 1)) >> gamma;
            assert_eq!(dec, sums[k] + shift[k], "limb {k}");
        }
    }
}
