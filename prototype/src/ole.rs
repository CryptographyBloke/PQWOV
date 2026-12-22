//! T003: dealer-free Beaver-triple preprocessing from pairwise packed RLWE-OLE (spec §17).
//!
//! Linearly homomorphic BFV-style encryption with plaintext modulus t = p (Goldilocks) and RNS
//! ciphertext modulus Q = p·q2·q3·q4 (q_i ≈ 2^63, NTT-friendly for N = 16384), so Δ = Q/p exactly
//! (no plaintext-multiplication rounding error). Slots: F_p^N via the negacyclic NTT over F_p.
//!
//! Triples over F_{p^D} (D = EXT): every party l samples its OWN shares a_l, b_l (never seen by
//! anyone else); for each ordered pair (i, j), i ≠ j, a packed OLE gives i and j additive shares of
//! a_i·b_j: i broadcasts Enc_{sk_i}(A_{i,u}) for the D components; j returns, for each output
//! component c, Σ_u Enc(A_{i,u})·coef·B_{j,c−u} + Enc_{pk_i}(0) + flood − Δ·R_{ij,c}; i decrypts
//! α_{ij} = (a_i b_j) − R_{ij}, j keeps β_{ij} = R_{ij}. Then c_l = a_l b_l + Σ α + Σ β.
//!
//! Security (precise labels, spec §17): correctness of every accepted triple is enforced
//! publicly by the session's sacrifice check (any party may deviate). Privacy holds against
//! SEMI-HONEST parties under RLWE (N = 16384, log Q ≈ 253) with statistical flooding
//! (SD ≤ 2^-40 per response ciphertext). A MALICIOUS encryptor can send a high-noise ciphertext and
//! read j's input out of the decrypted noise (`malicious_noise_leaks_b` test): malicious privacy
//! needs a proof of well-formed ciphertexts (ZKPoPK) — OPEN. No claim of quantum UC security.

use crate::field::FieldRng;
use crate::field::{Fp, Fx, EXT, P};
use crate::ntt::NegacyclicNtt;
use num_bigint::{BigInt, BigUint, Sign};
use num_traits::{One, Signed, ToPrimitive, Zero};
use rand::{Rng, SeedableRng};
use rand_chacha::ChaCha20Rng;

pub const N: usize = 16384;
pub const PRIMES: [u64; 4] = [P, 0x7fffffffffef0001, 0x7fffffffffe88001, 0x7fffffffffe10001];
const PSIS: [u64; 3] = [867845005999003323, 5726005320285737278, 471087273093930720];
pub const L: usize = 4;
/// Flooding bound F = 2^FLOOD_BITS (uniform integer noise in [−F, F]).
pub const FLOOD_BITS: u32 = 136;
/// Encryption noise: CBD(ETA_E).
pub const ETA_E: u32 = 8;

fn mulmod(a: u64, b: u64, q: u64) -> u64 {
    ((a as u128 * b as u128) % q as u128) as u64
}
fn addmod(a: u64, b: u64, q: u64) -> u64 {
    let s = a as u128 + b as u128;
    (if s >= q as u128 { s - q as u128 } else { s }) as u64
}
fn submod(a: u64, b: u64, q: u64) -> u64 {
    if a >= b {
        a - b
    } else {
        (a as u128 + q as u128 - b as u128) as u64
    }
}
fn powmod(mut a: u64, mut e: u64, q: u64) -> u64 {
    let mut r = 1u64;
    while e > 0 {
        if e & 1 == 1 {
            r = mulmod(r, a, q);
        }
        a = mulmod(a, a, q);
        e >>= 1;
    }
    r
}
fn reduce_i128(x: i128, q: u64) -> u64 {
    let r = x.rem_euclid(q as i128);
    r as u64
}

/// Negacyclic NTT modulo a 63/64-bit prime (generic, u128 reduction).
pub struct NttQ {
    pub q: u64,
    psi: Vec<u64>,
    psi_inv: Vec<u64>,
    roots: Vec<u64>,
    inv_roots: Vec<u64>,
    n_inv: u64,
}

impl NttQ {
    pub fn new(q: u64, psi: u64) -> NttQ {
        let psi_inv = powmod(psi, q - 2, q);
        let w = mulmod(psi, psi, q); // primitive N-th root
        let w_inv = powmod(w, q - 2, q);
        let mut ps = Vec::with_capacity(N);
        let mut pis = Vec::with_capacity(N);
        let (mut a, mut b) = (1u64, 1u64);
        for _ in 0..N {
            ps.push(a);
            pis.push(b);
            a = mulmod(a, psi, q);
            b = mulmod(b, psi_inv, q);
        }
        let mut roots = Vec::with_capacity(N / 2);
        let mut inv_roots = Vec::with_capacity(N / 2);
        let (mut r, mut ri) = (1u64, 1u64);
        for _ in 0..N / 2 {
            roots.push(r);
            inv_roots.push(ri);
            r = mulmod(r, w, q);
            ri = mulmod(ri, w_inv, q);
        }
        NttQ { q, psi: ps, psi_inv: pis, roots, inv_roots, n_inv: powmod(N as u64, q - 2, q) }
    }
    fn bitrev(a: &mut [u64]) {
        let n = a.len();
        let bits = n.trailing_zeros();
        for i in 0..n {
            let j = i.reverse_bits() >> (usize::BITS - bits);
            if i < j {
                a.swap(i, j);
            }
        }
    }
    fn core(&self, a: &mut [u64], roots: &[u64]) {
        let q = self.q;
        Self::bitrev(a);
        let mut len = 2;
        while len <= N {
            let step = N / len;
            for s in (0..N).step_by(len) {
                for k in 0..len / 2 {
                    let w = roots[k * step];
                    let u = a[s + k];
                    let v = mulmod(a[s + k + len / 2], w, q);
                    a[s + k] = addmod(u, v, q);
                    a[s + k + len / 2] = submod(u, v, q);
                }
            }
            len <<= 1;
        }
    }
    pub fn forward(&self, a: &[u64]) -> Vec<u64> {
        let mut v: Vec<u64> = a.iter().zip(&self.psi).map(|(x, p)| mulmod(*x, *p, self.q)).collect();
        self.core(&mut v, &self.roots);
        v
    }
    pub fn inverse(&self, a: &[u64]) -> Vec<u64> {
        let mut v = a.to_vec();
        self.core(&mut v, &self.inv_roots);
        v.iter().zip(&self.psi_inv).map(|(x, p)| mulmod(mulmod(*x, self.n_inv, self.q), *p, self.q)).collect()
    }
}

/// RNS polynomial in NTT (evaluation) form: limbs[l][i].
#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub struct Rns {
    pub limbs: Vec<Vec<u64>>,
}

pub struct Ctx {
    pub ntt: Vec<NttQ>,
    pub slots: NegacyclicNtt,
    /// Δ mod q_l
    pub delta: [u64; L],
    pub q_big: BigUint,
    pub delta_big: BigUint,
    /// CRT helpers: (Q/q_l) and ((Q/q_l)^{-1} mod q_l)
    crt: Vec<(BigUint, u64)>,
}

impl Ctx {
    pub fn new() -> Ctx {
        let goldilocks_psi = {
            // primitive 2N-th root of unity in F_p
            Fp::root_of_unity(N.trailing_zeros() + 1).0
        };
        let mut ntt = vec![NttQ::new(PRIMES[0], goldilocks_psi)];
        for i in 1..L {
            ntt.push(NttQ::new(PRIMES[i], PSIS[i - 1]));
        }
        let q_big: BigUint = PRIMES.iter().fold(BigUint::one(), |acc, q| acc * BigUint::from(*q));
        let delta_big = &q_big / BigUint::from(P);
        let delta: [u64; L] = std::array::from_fn(|l| (&delta_big % BigUint::from(PRIMES[l])).to_u64().unwrap());
        let crt = PRIMES
            .iter()
            .map(|q| {
                let qi = &q_big / BigUint::from(*q);
                let r = (&qi % BigUint::from(*q)).to_u64().unwrap();
                (qi, powmod(r, *q - 2, *q))
            })
            .collect();
        Ctx { ntt, slots: NegacyclicNtt::new(N), delta, q_big, delta_big, crt }
    }
    /// Integer coefficient vector (small, signed) → RNS NTT form.
    pub fn from_small(&self, c: &[i64]) -> Rns {
        Rns {
            limbs: (0..L)
                .map(|l| {
                    let q = PRIMES[l];
                    let v: Vec<u64> = c.iter().map(|x| reduce_i128(*x as i128, q)).collect();
                    self.ntt[l].forward(&v)
                })
                .collect(),
        }
    }
    pub fn from_i128(&self, c: &[i128]) -> Rns {
        Rns {
            limbs: (0..L)
                .map(|l| {
                    let q = PRIMES[l];
                    let v: Vec<u64> = c.iter().map(|x| reduce_i128(*x, q)).collect();
                    self.ntt[l].forward(&v)
                })
                .collect(),
        }
    }
    pub fn uniform<R: Rng>(&self, rng: &mut R) -> Rns {
        Rns { limbs: (0..L).map(|l| (0..N).map(|_| rng.gen_range(0..PRIMES[l])).collect()).collect() }
    }
    /// Slot vector (F_p values; length ≤ N, zero-padded) → centred plaintext coefficients.
    pub fn encode_slots(&self, slots: &[Fp]) -> Vec<i64> {
        let mut s = slots.to_vec();
        s.resize(N, Fp::ZERO);
        let coef = self.slots.inverse(&s);
        coef.iter().map(|x| if x.0 > P / 2 { x.0 as i64 - P as i64 } else { x.0 as i64 }).collect()
    }
    pub fn decode_slots(&self, coef: &[Fp]) -> Vec<Fp> {
        self.slots.forward(coef)
    }
    fn add(&self, a: &Rns, b: &Rns) -> Rns {
        Rns { limbs: (0..L).map(|l| a.limbs[l].iter().zip(&b.limbs[l]).map(|(x, y)| addmod(*x, *y, PRIMES[l])).collect()).collect() }
    }
    fn sub(&self, a: &Rns, b: &Rns) -> Rns {
        Rns { limbs: (0..L).map(|l| a.limbs[l].iter().zip(&b.limbs[l]).map(|(x, y)| submod(*x, *y, PRIMES[l])).collect()).collect() }
    }
    fn mul(&self, a: &Rns, b: &Rns) -> Rns {
        Rns { limbs: (0..L).map(|l| a.limbs[l].iter().zip(&b.limbs[l]).map(|(x, y)| mulmod(*x, *y, PRIMES[l])).collect()).collect() }
    }
    fn scale_delta(&self, a: &Rns) -> Rns {
        Rns { limbs: (0..L).map(|l| a.limbs[l].iter().map(|x| mulmod(*x, self.delta[l], PRIMES[l])).collect()).collect() }
    }
    /// Inverse NTT + CRT → centred big integers.
    fn to_ints(&self, a: &Rns) -> Vec<BigInt> {
        let coefs: Vec<Vec<u64>> = (0..L).map(|l| self.ntt[l].inverse(&a.limbs[l])).collect();
        let half = &self.q_big >> 1u32;
        (0..N)
            .map(|i| {
                let mut acc = BigUint::zero();
                for l in 0..L {
                    let (qi, inv) = &self.crt[l];
                    acc += qi * BigUint::from(mulmod(coefs[l][i], *inv, PRIMES[l]));
                }
                acc %= &self.q_big;
                if acc > half {
                    BigInt::from_biguint(Sign::Minus, &self.q_big - acc)
                } else {
                    BigInt::from_biguint(Sign::Plus, acc)
                }
            })
            .collect()
    }
}

impl Default for Ctx {
    fn default() -> Self {
        Self::new()
    }
}

pub fn ternary<R: Rng>(rng: &mut R) -> Vec<i64> {
    (0..N).map(|_| rng.gen_range(-1i64..=1)).collect()
}
pub fn cbd<R: Rng>(rng: &mut R, eta: u32) -> Vec<i64> {
    (0..N)
        .map(|_| (0..eta).map(|_| rng.gen::<bool>() as i64 - rng.gen::<bool>() as i64).sum())
        .collect()
}

pub struct SecretKey {
    pub s: Rns,
}
#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub struct PublicKey {
    pub b: Rns,
    pub a: Rns,
}
#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub struct Ciphertext {
    pub c0: Rns,
    pub c1: Rns,
}

pub const CT_BYTES: usize = 2 * L * N * 8;
pub const CT_SEEDED_BYTES: usize = L * N * 8 + 32;

pub fn keygen<R: Rng>(ctx: &Ctx, rng: &mut R) -> (SecretKey, PublicKey) {
    let s = ctx.from_small(&ternary(rng));
    let a = ctx.uniform(rng);
    let e = ctx.from_small(&cbd(rng, ETA_E));
    let b = ctx.sub(&e, &ctx.mul(&a, &s));
    (SecretKey { s }, PublicKey { b, a })
}

/// Secret-key encryption of a plaintext (centred coefficients); c1 is pseudorandom from a seed
/// (only the seed is transmitted: CT_SEEDED_BYTES).
pub fn encrypt_sk<R: Rng>(ctx: &Ctx, rng: &mut R, sk: &SecretKey, m: &[i64]) -> Ciphertext {
    let seed: [u8; 32] = rng.gen();
    let mut srng = ChaCha20Rng::from_seed(seed);
    let c1 = ctx.uniform(&mut srng);
    let e = ctx.from_small(&cbd(rng, ETA_E));
    let dm = ctx.scale_delta(&ctx.from_small(m));
    let c0 = ctx.add(&ctx.sub(&e, &ctx.mul(&c1, &sk.s)), &dm);
    Ciphertext { c0, c1 }
}

pub fn decrypt(ctx: &Ctx, sk: &SecretKey, ct: &Ciphertext) -> (Vec<Fp>, f64) {
    let x = ctx.add(&ct.c0, &ctx.mul(&ct.c1, &sk.s));
    let ints = ctx.to_ints(&x);
    let d = BigInt::from_biguint(Sign::Plus, ctx.delta_big.clone());
    let half = &d >> 1u32;
    let p = BigInt::from(P);
    let mut max_noise = 0f64;
    let m: Vec<Fp> = ints
        .iter()
        .map(|v| {
            // m = round(v / Δ) mod p ; noise = v − Δ·m
            let (q, r) = (v + &half).div_rem_floor_like(&d);
            let noise = r - &half;
            let nb = noise.abs().bits() as f64;
            if nb > max_noise {
                max_noise = nb;
            }
            let mm = ((q % &p) + &p) % &p;
            Fp::new(mm.to_u64().unwrap())
        })
        .collect();
    (m, max_noise)
}

trait DivRemFloor {
    fn div_rem_floor_like(&self, d: &BigInt) -> (BigInt, BigInt);
}
impl DivRemFloor for BigInt {
    fn div_rem_floor_like(&self, d: &BigInt) -> (BigInt, BigInt) {
        let q = num_integer_floor_div(self, d);
        let r = self - &q * d;
        (q, r)
    }
}
fn num_integer_floor_div(a: &BigInt, d: &BigInt) -> BigInt {
    let q = a / d;
    if (a.sign() == Sign::Minus) && (&q * d != *a) {
        q - 1
    } else {
        q
    }
}

/// Uniform integer in [−2^bits, 2^bits] (bits ≤ 126 fits i128).
fn flood_coeff<R: Rng>(rng: &mut R, bits: u32) -> i128 {
    assert!(bits <= 126);
    let mag: u128 = rng.gen::<u128>() & ((1u128 << (bits + 1)) - 1);
    mag as i128 - (1i128 << bits)
}

/// Party j's response: Σ_u Enc(A_u)·(coef_u · B_{c−u}) + Enc_{pk_i}(0) + flood − Δ·R_c.
/// Flooding: FLOOD_BITS ≥ 127 is represented as the sum of 2^(FLOOD_BITS−126) uniform i128 draws
/// is NOT uniform; instead we draw high and low parts independently (uniform in [−2^b, 2^b) up
/// to an O(2^-126) boundary effect).
pub fn respond<R: Rng>(ctx: &Ctx, rng: &mut R, pk_i: &PublicKey, cts: &[Ciphertext], b_comp: &[Vec<Fp>], r_comp: &[Vec<Fp>]) -> Vec<Ciphertext> {
    let w7 = 7i64;
    let bs: Vec<Rns> = b_comp.iter().map(|b| ctx.from_small(&ctx.encode_slots(b))).collect();
    let bs7: Vec<Rns> = b_comp
        .iter()
        .map(|b| {
            let seven: Vec<Fp> = b.iter().map(|x| *x * Fp(w7 as u64)).collect();
            ctx.from_small(&ctx.encode_slots(&seven))
        })
        .collect();
    (0..EXT)
        .map(|c| {
            let mut c0 = Rns { limbs: vec![vec![0; N]; L] };
            let mut c1 = Rns { limbs: vec![vec![0; N]; L] };
            for u in 0..EXT {
                // component c receives A_u·B_v with u + v = c (coef 1) or u + v = c + D (coef 7)
                let (v, bpoly) = if u <= c { (c - u, &bs[c - u]) } else { (c + EXT - u, &bs7[c + EXT - u]) };
                let _ = v;
                c0 = ctx.add(&c0, &ctx.mul(&cts[u].c0, bpoly));
                c1 = ctx.add(&c1, &ctx.mul(&cts[u].c1, bpoly));
            }
            // re-randomise with an encryption of zero under pk_i and flood
            let uu = ctx.from_small(&ternary(rng));
            let e1 = ctx.from_small(&cbd(rng, ETA_E));
            let e2 = ctx.from_small(&cbd(rng, ETA_E));
            // flood E = hi·2^20 + lo, hi uniform in [−2^116, 2^116], lo uniform in [0, 2^20):
            // |E| ≤ 2^136 — reduced limb-wise (never materialised as an i128, which would overflow)
            let hi: Vec<i128> = (0..N).map(|_| flood_coeff(rng, FLOOD_BITS - 20)).collect();
            let lo: Vec<i128> = (0..N).map(|_| rng.gen_range(0..(1i128 << 20))).collect();
            let fl = ctx.from_split(&hi, 20, &lo);
            let mr = ctx.scale_delta(&ctx.from_small(&ctx.encode_slots(&r_comp[c])));
            c0 = ctx.sub(&ctx.add(&ctx.add(&c0, &ctx.add(&ctx.mul(&pk_i.b, &uu), &e1)), &fl), &mr);
            c1 = ctx.add(&c1, &ctx.add(&ctx.mul(&pk_i.a, &uu), &e2));
            Ciphertext { c0, c1 }
        })
        .collect()
}

impl Ctx {
    /// Exact RNS image of hi·2^shift + lo (per limb, no wide integer is formed).
    pub fn from_split(&self, hi: &[i128], shift: u32, lo: &[i128]) -> Rns {
        Rns {
            limbs: (0..L)
                .map(|l| {
                    let q = PRIMES[l];
                    let s = powmod(2, shift as u64, q);
                    let v: Vec<u64> = hi
                        .iter()
                        .zip(lo)
                        .map(|(h, w)| addmod(mulmod(reduce_i128(*h, q), s, q), reduce_i128(*w, q), q))
                        .collect();
                    self.ntt[l].forward(&v)
                })
                .collect(),
        }
    }
}

// =========================================================================== triple protocol
#[derive(Clone, Debug, Default, serde::Serialize)]
pub struct OleStats {
    pub parties: usize,
    pub triples: usize,
    pub batches: usize,
    pub broadcast_bytes: usize,
    pub p2p_bytes: usize,
    pub max_noise_bits: f64,
    pub noise_budget_bits: f64,
    pub secs_total: f64,
}

/// Each party's private triple shares: per triple (a, b, c) ∈ F_{p^D}^3.
pub type Shares = Vec<Vec<[Fx; 3]>>;

/// Run the dealer-free protocol for `count` triples among `a` parties. `seeds[l]` is party l's
/// private randomness (independent per party). Returns per-party shares and communication.
pub fn gen_triples(ctx: &Ctx, a: usize, count: usize, seeds: &[u64]) -> (Shares, OleStats) {
    let t0 = std::time::Instant::now();
    let mut rngs: Vec<ChaCha20Rng> = seeds.iter().map(|s| ChaCha20Rng::seed_from_u64(*s)).collect();
    let mut stats = OleStats { parties: a, triples: count, ..Default::default() };
    let mut shares: Shares = vec![Vec::with_capacity(count); a];
    let batches = count.div_ceil(N);
    stats.batches = batches;
    // per-party keys (each party alone)
    let keys: Vec<(SecretKey, PublicKey)> = (0..a).map(|l| keygen(ctx, &mut rngs[l])).collect();
    stats.broadcast_bytes += a * CT_SEEDED_BYTES; // public keys (b; a from a seed)
    for bt in 0..batches {
        let m = (count - bt * N).min(N);
        // local inputs
        let rnd = |rng: &mut ChaCha20Rng| Fx::from_fn(|_| rng.fp());
        let ab: Vec<(Vec<Fx>, Vec<Fx>)> = (0..a)
            .map(|l| ((0..m).map(|_| rnd(&mut rngs[l])).collect(), (0..m).map(|_| rnd(&mut rngs[l])).collect()))
            .collect();
        let comp = |v: &Vec<Fx>, u: usize| -> Vec<Fp> { v.iter().map(|x| x.0[u]).collect() };
        // c_l starts with the local product
        let mut cs: Vec<Vec<Fx>> = (0..a).map(|l| (0..m).map(|k| ab[l].0[k] * ab[l].1[k]).collect()).collect();
        // i broadcasts encryptions of its A components (seeded c1)
        let cts: Vec<Vec<Ciphertext>> = (0..a)
            .map(|i| (0..EXT).map(|u| encrypt_sk(ctx, &mut rngs[i], &keys[i].0, &ctx.encode_slots(&comp(&ab[i].0, u)))).collect())
            .collect();
        stats.broadcast_bytes += a * EXT * CT_SEEDED_BYTES;
        for i in 0..a {
            for j in 0..a {
                if i == j {
                    continue;
                }
                // j's mask R (its share of a_i b_j)
                let r: Vec<Fx> = (0..m).map(|_| rnd(&mut rngs[j])).collect();
                let bcomp: Vec<Vec<Fp>> = (0..EXT).map(|u| comp(&ab[j].1, u)).collect();
                let rcomp: Vec<Vec<Fp>> = (0..EXT).map(|u| comp(&r, u)).collect();
                let resp = respond(ctx, &mut rngs[j], &keys[i].1, &cts[i], &bcomp, &rcomp);
                stats.p2p_bytes += EXT * CT_BYTES;
                // i decrypts α = a_i b_j − R
                let mut alpha = vec![Fx::ZERO; m];
                for (c, ct) in resp.iter().enumerate() {
                    let (dec_coef, nb) = decrypt(ctx, &keys[i].0, ct);
                    let dec = ctx.decode_slots(&dec_coef);
                    if nb > stats.max_noise_bits {
                        stats.max_noise_bits = nb;
                    }
                    for k in 0..m {
                        alpha[k].0[c] = dec[k];
                    }
                }
                for k in 0..m {
                    cs[i][k] += alpha[k];
                    cs[j][k] += r[k];
                }
            }
        }
        for l in 0..a {
            for k in 0..m {
                shares[l].push([ab[l].0[k], ab[l].1[k], cs[l][k]]);
            }
        }
    }
    stats.noise_budget_bits = (ctx.delta_big.bits() - 1) as f64;
    stats.secs_total = t0.elapsed().as_secs_f64();
    (shares, stats)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ntt_roundtrip_and_slots() {
        let ctx = Ctx::new();
        let mut rng = ChaCha20Rng::seed_from_u64(1);
        for l in 0..L {
            let v: Vec<u64> = (0..N).map(|_| rng.gen_range(0..PRIMES[l])).collect();
            assert_eq!(ctx.ntt[l].inverse(&ctx.ntt[l].forward(&v)), v);
        }
        // slot multiplicativity: encode(x)·encode(y) decodes to x⊙y (mod p)
        let x: Vec<Fp> = (0..N).map(|_| rng.fp()).collect();
        let cx = ctx.encode_slots(&x);
        let back: Vec<Fp> = ctx.decode_slots(&cx.iter().map(|c| Fp::from_i64(*c)).collect::<Vec<_>>());
        assert_eq!(back, x);
    }

    #[test]
    fn ole_triples_correct_and_noise_within_budget() {
        let ctx = Ctx::new();
        let (shares, st) = gen_triples(&ctx, 3, 50, &[11, 22, 33]);
        for k in 0..50 {
            let (mut sa, mut sb, mut sc) = (Fx::ZERO, Fx::ZERO, Fx::ZERO);
            for l in 0..3 {
                sa += shares[l][k][0];
                sb += shares[l][k][1];
                sc += shares[l][k][2];
            }
            assert_eq!(sa * sb, sc, "triple {k}");
        }
        assert!(st.max_noise_bits + 1.0 < st.noise_budget_bits, "noise {} vs budget {}", st.max_noise_bits, st.noise_budget_bits);
        println!("OLE stats: {st:?}");
    }

    /// Counterexample for MALICIOUS privacy (kept on purpose): an encryptor who sends a ciphertext
    /// with huge noise e* reads j's input from the decrypted noise, because flooding only hides
    /// e·B for honestly small e. (Malicious privacy needs a ZK proof of well-formedness — OPEN.)
    #[test]
    fn malicious_noise_leaks_b() {
        let ctx = Ctx::new();
        let mut rng = ChaCha20Rng::seed_from_u64(9);
        let (sk, pk) = keygen(&ctx, &mut rng);
        // malicious ciphertext of A = 0 with noise polynomial e* = 2^150 (constant term)
        let mut big = vec![0i128; N];
        big[0] = 1i128 << 100;
        let mut e = ctx.from_i128(&big);
        let pow50 = ctx.from_i128(&{
            let mut v = vec![0i128; N];
            v[0] = 1i128 << 50;
            v
        });
        e = ctx.mul(&e, &pow50); // 2^150
        let c1 = ctx.uniform(&mut rng);
        let c0 = ctx.sub(&e, &ctx.mul(&c1, &sk.s));
        let zero = Ciphertext { c0: ctx.from_small(&vec![0; N]), c1: ctx.from_small(&vec![0; N]) };
        let mut cts = vec![zero.clone(); EXT];
        cts[0] = Ciphertext { c0, c1 };
        // j's secret input (slot 0 of component 0 determines B's constant coefficient structure)
        let b0: Vec<Fp> = (0..N).map(|_| rng.fp()).collect();
        let mut bcomp = vec![vec![Fp::ZERO; N]; EXT];
        bcomp[0] = b0.clone();
        let rcomp = vec![vec![Fp::ZERO; N]; EXT];
        let resp = respond(&ctx, &mut rng, &pk, &cts, &bcomp, &rcomp);
        // i computes the raw phase of component 0: ≈ 2^150·B(X) + small terms; dividing by 2^150
        // recovers B's coefficients (rounded) — j's private input.
        let x = ctx.add(&resp[0].c0, &ctx.mul(&resp[0].c1, &sk.s));
        let ints = ctx.to_ints(&x);
        let bcoef = ctx.encode_slots(&b0);
        let scale = BigInt::from(1u8) << 150u32;
        let mut recovered = 0;
        for i in 0..32 {
            let est = (&ints[i] + (&scale >> 1u32)) / &scale;
            let est_i = est.to_i128().unwrap_or(i128::MAX);
            // phase = 2^150·B + Δ·(…) mod Q with Δ ≈ 2^189: reduce the estimate mod (Δ/2^150) is
            // unnecessary here because |2^150·B| < Q/2 only for |B| < 2^102; compare modulo 2^39
            let diff = (est_i - bcoef[i] as i128).rem_euclid(1 << 39);
            if diff == 0 || diff == (1 << 39) - 1 || diff == 1 {
                recovered += 1;
            }
        }
        assert!(recovered >= 30, "malicious encryptor recovers j's plaintext coefficients ({recovered}/32 low bits)");
    }
}

// =========================================================================== per-party API (multi-process)
/// One party's state in the dealer-free triple protocol (used by the multi-process runtime).
pub struct OleParty {
    pub l: usize,
    pub sk: SecretKey,
    pub pk: PublicKey,
    pub a: Vec<Fx>,
    pub b: Vec<Fx>,
    pub c: Vec<Fx>,
    pub rng: ChaCha20Rng,
    pub max_noise_bits: f64,
}

impl OleParty {
    /// Round 1: own keys, own random inputs, local product, encryptions of the A components.
    pub fn new(ctx: &Ctx, l: usize, count: usize, seed: u64) -> (OleParty, Vec<Ciphertext>) {
        assert!(count <= N, "one batch per call");
        let mut rng = ChaCha20Rng::seed_from_u64(seed);
        let (sk, pk) = keygen(ctx, &mut rng);
        let rnd = |rng: &mut ChaCha20Rng| Fx::from_fn(|_| rng.fp());
        let a: Vec<Fx> = (0..count).map(|_| rnd(&mut rng)).collect();
        let b: Vec<Fx> = (0..count).map(|_| rnd(&mut rng)).collect();
        let c: Vec<Fx> = (0..count).map(|k| a[k] * b[k]).collect();
        let cts: Vec<Ciphertext> = (0..EXT)
            .map(|u| {
                let comp: Vec<Fp> = a.iter().map(|x| x.0[u]).collect();
                encrypt_sk(ctx, &mut rng, &sk, &ctx.encode_slots(&comp))
            })
            .collect();
        (OleParty { l, sk, pk, a, b, c, rng, max_noise_bits: 0.0 }, cts)
    }
    /// As responder j for encryptor i: returns the response ciphertexts; keeps its mask R.
    pub fn respond_to(&mut self, ctx: &Ctx, pk_i: &PublicKey, cts_i: &[Ciphertext]) -> Vec<Ciphertext> {
        let m = self.b.len();
        let r: Vec<Fx> = (0..m).map(|_| Fx::from_fn(|_| self.rng.fp())).collect();
        let bcomp: Vec<Vec<Fp>> = (0..EXT).map(|u| self.b.iter().map(|x| x.0[u]).collect()).collect();
        let rcomp: Vec<Vec<Fp>> = (0..EXT).map(|u| r.iter().map(|x| x.0[u]).collect()).collect();
        let resp = respond(ctx, &mut self.rng, pk_i, cts_i, &bcomp, &rcomp);
        for k in 0..m {
            self.c[k] += r[k];
        }
        resp
    }
    /// As encryptor i: absorb j's response α = a_i b_j − R.
    pub fn absorb(&mut self, ctx: &Ctx, resp: &[Ciphertext]) {
        let m = self.a.len();
        for (comp, ct) in resp.iter().enumerate() {
            let (coef, nb) = decrypt(ctx, &self.sk, ct);
            if nb > self.max_noise_bits {
                self.max_noise_bits = nb;
            }
            let slots = ctx.decode_slots(&coef);
            for k in 0..m {
                self.c[k].0[comp] += slots[k];
            }
        }
    }
    pub fn triples(&self) -> Vec<[Fx; 3]> {
        (0..self.a.len()).map(|k| [self.a[k], self.b[k], self.c[k]]).collect()
    }
}
