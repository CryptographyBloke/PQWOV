//! T004: actively secure (classical) dealer-free Beaver-triple preprocessing (spec §21).
//!
//! Construction: circuit-private BFV linear evaluation and the two proofs of knowledge of
//! dCKKLMS24 (ePrint 2024/1534): `RandLinEval` (§3.2: r ← D_{a+tZⁿ,σ}, e′ ← D³_{Zⁿ,τ},
//! c′ = r·c + Enc_p(b, e′)), the receiver proof Π_PoK1 (Fig. 5) and the sender proof Π_PoK2
//! (Fig. 6). Changes made here, each with its own argument in `research/malicious-preprocessing.md`:
//!  * non-interactive: Fiat–Shamir with SHA-512 and commitment recovery (the verifier recomputes the
//!    first messages from the responses and checks the hash);
//!  * monomial challenges X^j (j < 2n) with the ×2 extraction trick: the proofs certify 2c and 2c′
//!    (extraction multiplies by 2(X^i − X^j)^{-1}, which has coefficients in {−1, 0, 1}), so the
//!    sender evaluates on C = 2c and the receiver decrypts 2c′;
//!  * PoK1 is batched over all U ciphertexts of a receiver (one mask per repetition, an independent
//!    monomial per ciphertext); PoK2 over all outputs of a pair (one challenge per repetition);
//!  * triples over F_{p^5} = F_p[ω]/(ω⁵ − 7): the sender's five components b_v act through five
//!    shared r_v (output k = Σ_u w_{k,u} r_{k−u} C_u + Enc(β_k, e′_k), w ∈ {1, 7}), so the
//!    circuit-privacy matrix is the stacked E of `mole_params.py` (W = 35).
//! Parameters (`experiments/T004/mole_params.py`, `results/T004/mole_params.json`): n = 2^14,
//! q = p·q2·q3·q4 (log q ≈ 222), ℓ = 10 repetitions (classical 128-bit soundness), U ≤ 10.
//!
//! Security labels (precise): sender privacy against a malicious receiver = PoK1 soundness +
//! statistical circuit privacy (dCKKLMS24 Thm 1 / Lem 14, CONDITIONAL on our batched/monomial
//! generalisation, PROVED ON PAPER); receiver privacy = RLWE + PoK1 leakage lemma (Lem 11–13);
//! no secret-dependent decryption failure for an honest receiver = PoK2 soundness. Classical
//! security only (FS in the ROM; no QROM online extraction for these Σ-protocols). Gaussian
//! samplers use f64 arithmetic (statistical distance to the ideal discrete Gaussian ≈ 2^-50, not
//! 2^-128) and are not constant time: prototype only.

use crate::field::FieldRng;
use crate::field::{Fp, Fx, EXT, P};
use crate::ntt::NegacyclicNtt;
use crate::ole::{NttQ, N};
use num_bigint::{BigInt, BigUint, Sign};
use num_traits::{One, Signed, ToPrimitive, Zero};
use rand::{Rng, SeedableRng};
use rand_chacha::ChaCha20Rng;
use crate::dgauss;
use sha2::{Digest, Sha512};

pub const MPRIMES: [u64; 4] = [P, 0x7fffffffffef0001, 0x7fffffffffe88001, 0xfff88001];
const MPSIS: [u64; 3] = [867845005999003323, 5726005320285737278, 2178823240];
pub const ML: usize = 4;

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
fn red128(x: i128, q: u64) -> u64 {
    x.rem_euclid(q as i128) as u64
}

// =========================================================================== parameters
/// Gaussian parameters s (ρ_s(x) = exp(−π x²/s²)) and verification bounds.
#[derive(Clone, Debug, serde::Serialize)]
pub struct MParams {
    pub ell1: usize,
    pub ell2: usize,
    pub u_max: usize,
    pub rho1: f64,
    pub rho2: f64,
    /// σ1/t and σ2 (absolute) — r ← D_{a+tZ, σ1} is sampled as a + t·D_{Z, σ1/t, −a/t}
    pub sigma1_over_t: f64,
    pub sigma2: f64,
    pub tau1: f64,
    pub tau2: f64,
    pub kappa: f64,
    pub b_g: f64,
    pub b_v: f64,
    pub b_gg: f64,
    /// smoothing error ε = 2^-smooth_log2 (v0.4: 140; v0.5: 170, spec §26)
    pub smooth_log2: i32,
    /// triple field: EXT (F_{p^5} triples, ω-structured evaluation) or 1 (F_p triples; spec §27)
    pub dim: usize,
    pub sampler: Sampler,
    #[serde(skip)]
    pub samp: Option<Samplers>,
}

/// Which discrete Gaussian samplers to use (T005). `Legacy` reproduces v0.4 (f64 Box–Muller /
/// f64 CDT / f64 rejection: statistical distance ≈ 2^-50 per sample); `Exact` uses
/// `dgauss` (CKS20 in exact rational arithmetic: statistical distance 0 given uniform bits).
#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize)]
pub enum Sampler {
    Legacy,
    Exact,
}

/// Exact samplers at the realised widths (each ≥ the requested width).
#[derive(Clone, Debug)]
pub struct Samplers {
    pub rho1: dgauss::CenteredGauss,
    pub rho2: dgauss::CenteredGauss,
    pub coset: dgauss::ShiftedGauss,
    pub sigma2: dgauss::WideGauss,
    pub tau1: dgauss::WideGauss,
    pub tau2: dgauss::WideGauss,
}

impl MParams {
    /// v0.5 default (T005, spec §26): ε = 2^-170 and exact samplers. Mirrors
    /// `experiments/T004/mole_params.py::params(..., lam_tail=160, lam_smooth=170)`.
    pub fn new(ell: usize, u_max: usize) -> MParams {
        Self::with(ell, u_max, 170, Sampler::Exact, EXT)
    }
    /// v0.5 with F_p triples (T005 optimisation, spec §27): one ciphertext per batch, no
    /// ω-structure (W = 1).
    pub fn fp(ell: usize, u_max: usize) -> MParams {
        Self::with(ell, u_max, 170, Sampler::Exact, 1)
    }
    /// v0.4 profile (T004): ε = 2^-140 and the f64 samplers — kept to reproduce T004 results.
    pub fn v04(ell: usize, u_max: usize) -> MParams {
        Self::with(ell, u_max, 140, Sampler::Legacy, EXT)
    }
    pub fn with(ell: usize, u_max: usize, smooth_log2: i32, sampler: Sampler, dim: usize) -> MParams {
        assert!(dim == 1 || dim == EXT);
        let n = N as f64;
        let eps = 2f64.powi(-smooth_log2);
        let eta = ((2.0 * n * (1.0 + 1.0 / eps)).ln() / std::f64::consts::PI).sqrt();
        let kappa = ((161.0 * 2f64.ln()) / std::f64::consts::PI).sqrt();
        let t = P as f64;
        let rho0 = 2.0 * eta;
        let mut rho1 = 2f64.sqrt() * rho0;
        let mut rho2 = (2.0 * (ell * u_max) as f64).sqrt() * rho0;
        let mut samp = None;
        if sampler == Sampler::Exact {
            // round the noise widths up to exactly representable ones before deriving bounds
            let r1 = dgauss::CenteredGauss::from_s(rho1);
            let r2 = dgauss::CenteredGauss::from_s(rho2);
            rho1 = r1.s();
            rho2 = r2.s();
            samp = Some((r1, r2));
        }
        let b_g = kappa * rho2 + u_max as f64 * kappa * rho1;
        let b_in = n * 2.0 * b_g;
        // ‖E‖ ≤ W·√3·n·B_in with W = Σ of the ω-structure weights (35 for F_{p^5}, 1 for F_p)
        let w_struct = if dim == 1 { 1.0 } else { 35.0 };
        let e_norm = w_struct * 3f64.sqrt() * n * b_in;
        let sigma0 = 2f64.sqrt() * t * eta;
        let tau0 = 2f64.sqrt() * e_norm * t * eta;
        let mut sigma1 = 2f64.sqrt() * sigma0;
        let mut sigma2 = (2.0 * ell as f64).sqrt() * sigma0;
        let mut tau1 = 2f64.sqrt() * tau0;
        let mut tau2 = (2.0 * ell as f64).sqrt() * tau0;
        let samp = samp.map(|(r1, r2)| {
            let coset = dgauss::ShiftedGauss::from_s(sigma1 / t);
            let s2 = dgauss::WideGauss::from_s(sigma2);
            let t1 = dgauss::WideGauss::from_s(tau1);
            let t2 = dgauss::WideGauss::from_s(tau2);
            sigma1 = coset.s() * t;
            sigma2 = s2.s();
            tau1 = t1.s();
            tau2 = t2.s();
            Samplers { rho1: r1, rho2: r2, coset, sigma2: s2, tau1: t1, tau2: t2 }
        });
        MParams {
            ell1: ell,
            ell2: ell,
            u_max,
            rho1,
            rho2,
            sigma1_over_t: sigma1 / t,
            sigma2,
            tau1,
            tau2,
            kappa,
            b_g,
            b_v: kappa * (sigma1 + sigma2),
            b_gg: kappa * (tau1 + tau2),
            smooth_log2,
            dim,
            sampler,
            samp,
        }
    }
    /// e ← D_{Z,ρ1} (key and encryption noise).
    pub fn sample_rho1<R: Rng>(&self, rng: &mut R, n: usize) -> Vec<i128> {
        match &self.samp {
            Some(sm) => (0..n).map(|_| sm.rho1.sample(rng)).collect(),
            None => {
                let cdt = Cdt::new(self.rho1);
                (0..n).map(|_| cdt.sample(rng) as i128).collect()
            }
        }
    }
    /// f ← D_{Z,ρ2} (PoK1 masks).
    pub fn sample_rho2<R: Rng>(&self, rng: &mut R, n: usize) -> Vec<i128> {
        match &self.samp {
            Some(sm) => (0..n).map(|_| sm.rho2.sample(rng)).collect(),
            None => {
                let cdt = Cdt::new(self.rho2);
                (0..n).map(|_| cdt.sample(rng) as i128).collect()
            }
        }
    }
    /// r ← D_{a + tZ, σ1} coefficient-wise for residues a ∈ [0, t) (sender witness).
    pub fn sample_coset<R: Rng>(&self, rng: &mut R, a: u64) -> i128 {
        match &self.samp {
            Some(sm) => dgauss::coset_sample(rng, &sm.coset, a, P),
            None => a as i128 + (P as i128) * gauss_center(rng, self.sigma1_over_t, -(a as f64) / P as f64) as i128,
        }
    }
    /// Wide centred samples: which ∈ {σ2, τ1, τ2}.
    pub fn sample_wide<R: Rng>(&self, rng: &mut R, which: Wide, n: usize) -> Vec<i128> {
        match &self.samp {
            Some(sm) => {
                let g = match which {
                    Wide::Sigma2 => &sm.sigma2,
                    Wide::Tau1 => &sm.tau1,
                    Wide::Tau2 => &sm.tau2,
                };
                (0..n).map(|_| g.sample(rng)).collect()
            }
            None => {
                let s = match which {
                    Wide::Sigma2 => self.sigma2,
                    Wide::Tau1 => self.tau1,
                    Wide::Tau2 => self.tau2,
                };
                (0..n).map(|_| gauss_wide(rng, s)).collect()
            }
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub enum Wide {
    Sigma2,
    Tau1,
    Tau2,
}

// =========================================================================== Gaussian sampling
fn std_normal<R: Rng>(rng: &mut R) -> f64 {
    // Box–Muller (f64): u1 ∈ (0, 1]
    let u1: f64 = 1.0 - rng.gen::<f64>();
    let u2: f64 = rng.gen::<f64>();
    (-2.0 * u1.ln()).sqrt() * (2.0 * std::f64::consts::PI * u2).cos()
}

/// D_{Z,s} by inversion of a cumulative table (moderate s).
pub struct Cdt {
    cum: Vec<f64>,
    lo: i64,
}
impl Cdt {
    pub fn new(s: f64) -> Cdt {
        let half = (12.0 * s).ceil() as i64 + 1;
        let w: Vec<f64> = (-half..=half).map(|k| (-std::f64::consts::PI * (k as f64).powi(2) / (s * s)).exp()).collect();
        let tot: f64 = w.iter().sum();
        let mut acc = 0.0;
        let cum = w.iter().map(|x| {
            acc += x / tot;
            acc
        }).collect();
        Cdt { cum, lo: -half }
    }
    pub fn sample<R: Rng>(&self, rng: &mut R) -> i64 {
        let u: f64 = rng.gen::<f64>();
        let idx = self.cum.partition_point(|c| *c < u).min(self.cum.len() - 1);
        self.lo + idx as i64
    }
}

/// D_{Z,s,c} (centre c) by rejection from a uniform window (small s).
fn gauss_center<R: Rng>(rng: &mut R, s: f64, c: f64) -> i64 {
    let lo = (c - 12.0 * s).floor() as i64;
    let hi = (c + 12.0 * s).ceil() as i64;
    loop {
        let k = rng.gen_range(lo..=hi);
        let d = k as f64 - c;
        if rng.gen::<f64>() < (-std::f64::consts::PI * d * d / (s * s)).exp() {
            return k;
        }
    }
}

/// D_{Z,s} for large s (≥ 2^20): rounded continuous Gaussian up to 2^50, above that the
/// convolution y0 + 2^40·y1 with y0 ~ D_{Z,2^43} (≥ √2·η(2^40 Z)) and y1 ~ D_{Z,√(s²−2^86)/2^40}.
pub fn gauss_wide<R: Rng>(rng: &mut R, s: f64) -> i128 {
    if s <= 2f64.powi(50) {
        let std = s / (2.0 * std::f64::consts::PI).sqrt();
        return (std * std_normal(rng)).round() as i128;
    }
    let s0 = 2f64.powi(43);
    let y0 = gauss_wide(rng, s0);
    let s1 = (s * s - s0 * s0).sqrt() / 2f64.powi(40);
    y0 + (gauss_wide(rng, s1) << 40)
}

// =========================================================================== ring context
/// RNS polynomial in NTT form (limbs[l][i]).
#[derive(Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct MRns {
    pub limbs: Vec<Vec<u64>>,
}

impl MRns {
    /// Canonical form (T006 audit A-4): `ML` limbs of `N` residues, each below its limb modulus.
    /// Received keys and ciphertexts are checked before any proof verification or decryption.
    pub fn is_canonical(&self, ctx: &MCtx) -> bool {
        self.limbs.len() == ML && self.limbs.iter().zip(&ctx.ntt).all(|(l, q)| l.len() == N && l.iter().all(|x| *x < q.q))
    }
}
impl MCt {
    pub fn is_canonical(&self, ctx: &MCtx) -> bool {
        self.c0.is_canonical(ctx) && self.c1.is_canonical(ctx)
    }
}

pub struct MCtx {
    pub ntt: Vec<NttQ>,
    pub slots: NegacyclicNtt,
    pub delta: [u64; ML],
    pub q_big: BigUint,
    pub delta_big: BigUint,
    crt: Vec<(BigUint, u64)>,
    pub two_inv: Fp,
}

impl Default for MCtx {
    fn default() -> Self {
        Self::new()
    }
}

impl MCtx {
    pub fn new() -> MCtx {
        let psi0 = Fp::root_of_unity(N.trailing_zeros() + 1).0;
        let mut ntt = vec![NttQ::new(MPRIMES[0], psi0)];
        for i in 1..ML {
            ntt.push(NttQ::new(MPRIMES[i], MPSIS[i - 1]));
        }
        let q_big: BigUint = MPRIMES.iter().fold(BigUint::one(), |acc, q| acc * BigUint::from(*q));
        let delta_big = &q_big / BigUint::from(P);
        let delta = std::array::from_fn(|l| (&delta_big % BigUint::from(MPRIMES[l])).to_u64().unwrap());
        let crt = MPRIMES
            .iter()
            .map(|q| {
                let qi = &q_big / BigUint::from(*q);
                let r = (&qi % BigUint::from(*q)).to_u64().unwrap();
                (qi, powmod(r, *q - 2, *q))
            })
            .collect();
        MCtx { ntt, slots: NegacyclicNtt::new(N), delta, q_big, delta_big, crt, two_inv: Fp::new((P + 1) / 2) }
    }
    pub fn zero(&self) -> MRns {
        MRns { limbs: vec![vec![0; N]; ML] }
    }
    pub fn from_i128(&self, c: &[i128]) -> MRns {
        MRns { limbs: (0..ML).map(|l| self.ntt[l].forward(&c.iter().map(|x| red128(*x, MPRIMES[l])).collect::<Vec<_>>())).collect() }
    }
    /// Plaintext R_t coefficients (residues in [0, p)), lifted as integers.
    pub fn from_plain(&self, c: &[u64]) -> MRns {
        MRns { limbs: (0..ML).map(|l| self.ntt[l].forward(&c.iter().map(|x| x % MPRIMES[l]).collect::<Vec<_>>())).collect() }
    }
    pub fn uniform<R: Rng>(&self, rng: &mut R) -> MRns {
        MRns { limbs: (0..ML).map(|l| (0..N).map(|_| rng.gen_range(0..MPRIMES[l])).collect()).collect() }
    }
    pub fn add(&self, a: &MRns, b: &MRns) -> MRns {
        MRns { limbs: (0..ML).map(|l| a.limbs[l].iter().zip(&b.limbs[l]).map(|(x, y)| addmod(*x, *y, MPRIMES[l])).collect()).collect() }
    }
    pub fn sub(&self, a: &MRns, b: &MRns) -> MRns {
        MRns { limbs: (0..ML).map(|l| a.limbs[l].iter().zip(&b.limbs[l]).map(|(x, y)| submod(*x, *y, MPRIMES[l])).collect()).collect() }
    }
    pub fn mul(&self, a: &MRns, b: &MRns) -> MRns {
        MRns { limbs: (0..ML).map(|l| a.limbs[l].iter().zip(&b.limbs[l]).map(|(x, y)| mulmod(*x, *y, MPRIMES[l])).collect()).collect() }
    }
    pub fn scale(&self, a: &MRns, k: u64) -> MRns {
        MRns { limbs: (0..ML).map(|l| a.limbs[l].iter().map(|x| mulmod(*x, k % MPRIMES[l], MPRIMES[l])).collect()).collect() }
    }
    fn scale_delta(&self, a: &MRns) -> MRns {
        MRns { limbs: (0..ML).map(|l| a.limbs[l].iter().map(|x| mulmod(*x, self.delta[l], MPRIMES[l])).collect()).collect() }
    }
    /// NTT image of the signed monomial X^j, j ∈ [0, 2n) (X^n = −1).
    pub fn monomial(&self, j: usize) -> MRns {
        let mut v = vec![0i128; N];
        if j < N {
            v[j] = 1;
        } else {
            v[j - N] = -1;
        }
        self.from_i128(&v)
    }
    fn to_ints(&self, a: &MRns) -> Vec<BigInt> {
        let coefs: Vec<Vec<u64>> = (0..ML).map(|l| self.ntt[l].inverse(&a.limbs[l])).collect();
        let half = &self.q_big >> 1u32;
        (0..N)
            .map(|i| {
                let mut acc = BigUint::zero();
                for l in 0..ML {
                    let (qi, inv) = &self.crt[l];
                    acc += qi * BigUint::from(mulmod(coefs[l][i], *inv, MPRIMES[l]));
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
    /// Slot vector → plaintext coefficients (residues mod p).
    pub fn encode(&self, slots: &[Fp]) -> Vec<u64> {
        let mut s = slots.to_vec();
        s.resize(N, Fp::ZERO);
        self.slots.inverse(&s).iter().map(|x| x.0).collect()
    }
    pub fn decode(&self, coef: &[u64]) -> Vec<Fp> {
        self.slots.forward(&coef.iter().map(|x| Fp::new(*x)).collect::<Vec<_>>())
    }
}

/// Negacyclic multiplication of an i128 vector by the monomial X^j (exact, no reduction).
pub fn mono_i128(v: &[i128], j: usize) -> Vec<i128> {
    let n = v.len();
    let (sh, neg) = if j < n { (j, false) } else { (j - n, true) };
    let mut out = vec![0i128; n];
    for (i, x) in v.iter().enumerate() {
        let k = i + sh;
        let (idx, s) = if k < n { (k, neg) } else { (k - n, !neg) };
        out[idx] = if s { -*x } else { *x };
    }
    out
}
/// Same for a plaintext vector mod p.
pub fn mono_plain(v: &[u64], j: usize) -> Vec<u64> {
    let n = v.len();
    let (sh, neg) = if j < n { (j, false) } else { (j - n, true) };
    let mut out = vec![0u64; n];
    for (i, x) in v.iter().enumerate() {
        let k = i + sh;
        let (idx, s) = if k < n { (k, neg) } else { (k - n, !neg) };
        out[idx] = if s && *x != 0 { P - *x } else { *x };
    }
    out
}
fn add_plain(a: &[u64], b: &[u64]) -> Vec<u64> {
    a.iter().zip(b).map(|(x, y)| addmod(*x, *y, P)).collect()
}
fn inf_norm(v: &[i128]) -> i128 {
    v.iter().map(|x| x.abs()).max().unwrap_or(0)
}

// =========================================================================== BFV (t = p, t | q)
#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub struct MPk {
    pub p0: MRns,
    pub p1: MRns,
}
pub struct MSk {
    pub s: MRns,
}
#[derive(Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct MCt {
    pub c0: MRns,
    pub c1: MRns,
}
/// Encryption randomness e = (e0, e1, e2) ∈ R³ (integer coefficients).
pub type Rand3 = [Vec<i128>; 3];

pub fn mct_bytes() -> usize {
    2 * ML * N * 8
}

impl MCtx {
    /// p1 is derived from a public seed (common random string per party and session).
    pub fn keygen<R: Rng>(&self, rng: &mut R, prm: &MParams, p1_seed: [u8; 32]) -> (MSk, MPk) {
        let s: Vec<i128> = (0..N).map(|_| rng.gen_range(-1i128..=1)).collect();
        let ep: Vec<i128> = prm.sample_rho1(rng, N);
        let p1 = self.uniform(&mut ChaCha20Rng::from_seed(p1_seed));
        let s_n = self.from_i128(&s);
        let p0 = self.sub(&self.from_i128(&ep), &self.mul(&p1, &s_n));
        (MSk { s: s_n }, MPk { p0, p1 })
    }
    /// Enc_p(x, e) = e2·p + (Δx + e0, e1).
    pub fn enc(&self, pk: &MPk, x: &[u64], e: &Rand3) -> MCt {
        let e2 = self.from_i128(&e[2]);
        let c0 = self.add(&self.add(&self.mul(&e2, &pk.p0), &self.scale_delta(&self.from_plain(x))), &self.from_i128(&e[0]));
        let c1 = self.add(&self.mul(&e2, &pk.p1), &self.from_i128(&e[1]));
        MCt { c0, c1 }
    }
    pub fn ct_add(&self, a: &MCt, b: &MCt) -> MCt {
        MCt { c0: self.add(&a.c0, &b.c0), c1: self.add(&a.c1, &b.c1) }
    }
    pub fn ct_sub(&self, a: &MCt, b: &MCt) -> MCt {
        MCt { c0: self.sub(&a.c0, &b.c0), c1: self.sub(&a.c1, &b.c1) }
    }
    pub fn ct_mul(&self, a: &MCt, r: &MRns) -> MCt {
        MCt { c0: self.mul(&a.c0, r), c1: self.mul(&a.c1, r) }
    }
    pub fn ct_scale(&self, a: &MCt, k: u64) -> MCt {
        MCt { c0: self.scale(&a.c0, k), c1: self.scale(&a.c1, k) }
    }
    /// Decrypt: m = round((c0 + c1 s)/Δ) mod p; also returns the max noise bit length.
    pub fn dec(&self, sk: &MSk, ct: &MCt) -> (Vec<u64>, u64) {
        let x = self.add(&ct.c0, &self.mul(&ct.c1, &sk.s));
        let ints = self.to_ints(&x);
        let d = BigInt::from_biguint(Sign::Plus, self.delta_big.clone());
        let half = &d >> 1u32;
        let p = BigInt::from(P);
        let mut maxb = 0u64;
        let m = ints
            .iter()
            .map(|v| {
                let shifted = v + &half;
                let mut q = &shifted / &d;
                if shifted.sign() == Sign::Minus && &q * &d != shifted {
                    q -= 1;
                }
                let noise = v - &q * &d;
                maxb = maxb.max(noise.abs().bits());
                (((q % &p) + &p) % &p).to_u64().unwrap()
            })
            .collect();
        (m, maxb)
    }
    pub fn noise_budget_bits(&self) -> u64 {
        self.delta_big.bits() - 1
    }
}

// =========================================================================== Fiat–Shamir
fn h_rns(h: &mut Sha512, a: &MRns) {
    for l in &a.limbs {
        for x in l {
            h.update(x.to_le_bytes());
        }
    }
}
fn h_ct(h: &mut Sha512, c: &MCt) {
    h_rns(h, &c.c0);
    h_rns(h, &c.c1);
}
fn digest(h: Sha512) -> [u8; 64] {
    let mut out = [0u8; 64];
    out.copy_from_slice(&h.finalize());
    out
}
/// Monomial exponents in [0, 2n) expanded from a challenge digest.
fn monomials(h: &[u8; 64], count: usize) -> Vec<usize> {
    let mut seed = [0u8; 32];
    seed.copy_from_slice(&h[..32]);
    let mut rng = ChaCha20Rng::from_seed(seed);
    (0..count).map(|_| rng.gen_range(0..2 * N)).collect()
}

// =========================================================================== PoK1 (receiver)
/// Batched Π_PoK1: proves Enc_p(w_i, g_i) = d_i + Σ_u X^{α_{i,u}}·c_u with ‖g_i‖∞ ≤ B_g.
#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub struct Pok1 {
    #[serde(with = "serde_bytes64")]
    pub h: [u8; 64],
    pub w: Vec<Vec<u64>>,
    pub g: Vec<[Vec<i128>; 3]>,
}
mod serde_bytes64 {
    use serde::{Deserialize, Deserializer, Serializer};
    pub fn serialize<S: Serializer>(v: &[u8; 64], s: S) -> Result<S::Ok, S::Error> {
        s.serialize_bytes(v)
    }
    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<[u8; 64], D::Error> {
        let v: Vec<u8> = Vec::deserialize(d)?;
        let mut o = [0u8; 64];
        o.copy_from_slice(&v);
        Ok(o)
    }
}
impl Pok1 {
    pub fn bytes(&self) -> usize {
        64 + self.w.len() * N * 8 + self.g.len() * 3 * N * 16
    }
}

fn pok1_statement(ctx_tag: &[u8], pk: &MPk, cts: &[MCt]) -> Sha512 {
    let mut h = Sha512::new();
    h.update(b"PQWOV/T004/PoK1");
    h.update((ctx_tag.len() as u64).to_le_bytes());
    h.update(ctx_tag);
    h_rns(&mut h, &pk.p0);
    h_rns(&mut h, &pk.p1);
    h.update((cts.len() as u64).to_le_bytes());
    for c in cts {
        h_ct(&mut h, c);
    }
    h
}

pub fn pok1_prove<R: Rng>(ctx: &MCtx, prm: &MParams, rng: &mut R, tag: &[u8], pk: &MPk, cts: &[MCt], xs: &[Vec<u64>], es: &[Rand3]) -> Pok1 {
    let u = cts.len();
    assert!(u <= prm.u_max);
    let mut zs = Vec::new();
    let mut fs: Vec<Rand3> = Vec::new();
    let mut st = pok1_statement(tag, pk, cts);
    for _ in 0..prm.ell1 {
        let z: Vec<u64> = (0..N).map(|_| rng.gen_range(0..P)).collect();
        let f: Rand3 = std::array::from_fn(|_| prm.sample_rho2(rng, N));
        let d = ctx.enc(pk, &z, &f);
        h_ct(&mut st, &d);
        zs.push(z);
        fs.push(f);
    }
    let h = digest(st);
    let al = monomials(&h, prm.ell1 * u);
    let mut w = Vec::new();
    let mut g = Vec::new();
    for i in 0..prm.ell1 {
        let mut wi = zs[i].clone();
        let mut gi = fs[i].clone();
        for k in 0..u {
            let a = al[i * u + k];
            wi = add_plain(&wi, &mono_plain(&xs[k], a));
            for c in 0..3 {
                let m = mono_i128(&es[k][c], a);
                for (x, y) in gi[c].iter_mut().zip(&m) {
                    *x += *y;
                }
            }
        }
        w.push(wi);
        g.push(gi);
    }
    Pok1 { h, w, g }
}

pub fn pok1_verify(ctx: &MCtx, prm: &MParams, tag: &[u8], pk: &MPk, cts: &[MCt], pf: &Pok1) -> bool {
    let u = cts.len();
    if u > prm.u_max || pf.w.len() != prm.ell1 || pf.g.len() != prm.ell1 {
        return false;
    }
    let bound = (prm.kappa * prm.rho2 + u as f64 * prm.kappa * prm.rho1).ceil() as i128;
    let al = monomials(&pf.h, prm.ell1 * u);
    let mut st = pok1_statement(tag, pk, cts);
    for i in 0..prm.ell1 {
        if pf.w[i].len() != N || pf.w[i].iter().any(|x| *x >= P) || pf.g[i].iter().any(|v| v.len() != N || inf_norm(v) > bound) {
            return false;
        }
        // d_i = Enc_p(w_i, g_i) − Σ_u X^{α}·c_u
        let mut d = ctx.enc(pk, &pf.w[i], &pf.g[i]);
        for k in 0..u {
            let m = ctx.monomial(al[i * u + k]);
            d = ctx.ct_sub(&d, &ctx.ct_mul(&cts[k], &m));
        }
        h_ct(&mut st, &d);
    }
    digest(st) == pf.h
}

// =========================================================================== structured evaluation
/// Weight of input component u in output component k for F_{p^5} = F_p[ω]/(ω⁵ − 7).
fn wt(dim: usize, k: usize, u: usize) -> (usize, u64) {
    if u <= k {
        (k - u, 1)
    } else {
        (k + dim - u, 7)
    }
}

/// Sender's secret for one batch: r_v (v < EXT, integer lifts of b_v/2), β_k (plaintexts −R_k),
/// e′_k ∈ R³.
pub struct EvalWitness {
    pub r: Vec<Vec<i128>>,
    pub beta: Vec<Vec<u64>>,
    pub e: Vec<Rand3>,
}

/// c′_k = Σ_u w_{k,u}·r_{v(k,u)}·C_u + Enc_p(β_k, e′_k), C_u = 2c_u.
pub fn eval_outputs(ctx: &MCtx, pk: &MPk, big_c: &[MCt], wit: &EvalWitness) -> Vec<MCt> {
    let rn: Vec<MRns> = wit.r.iter().map(|r| ctx.from_i128(r)).collect();
    let dim = big_c.len();
    (0..dim)
        .map(|k| {
            let mut acc = ctx.enc(pk, &wit.beta[k], &wit.e[k]);
            for u in 0..dim {
                let (v, w) = wt(dim, k, u);
                acc = ctx.ct_add(&acc, &ctx.ct_scale(&ctx.ct_mul(&big_c[u], &rn[v]), w));
            }
            acc
        })
        .collect()
}

/// Sample the sender's witness for one batch: r_v ← D_{b_v/2 + tZⁿ, σ1}, e′ ← D³_{τ1}.
pub fn sample_eval_witness<R: Rng>(ctx: &MCtx, prm: &MParams, rng: &mut R, b_slots: &[Vec<Fp>], r_slots: &[Vec<Fp>]) -> EvalWitness {
    let r = (0..prm.dim)
        .map(|v| {
            let coef = ctx.encode(&b_slots[v]);
            coef.iter()
                .map(|c| {
                    let a = mulmod(*c, ctx.two_inv.0, P); // residue of b/2
                    prm.sample_coset(rng, a)
                })
                .collect()
        })
        .collect();
    let beta = (0..prm.dim)
        .map(|k| ctx.encode(&r_slots[k].iter().map(|x| -*x).collect::<Vec<_>>()))
        .collect();
    let e = (0..prm.dim).map(|_| std::array::from_fn(|_| prm.sample_wide(rng, Wide::Tau1, N))).collect();
    EvalWitness { r, beta, e }
}

// =========================================================================== PoK2 (sender)
/// Batched Π_PoK2 over all batches of one ordered pair (one monomial challenge per repetition).
#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub struct Pok2 {
    #[serde(with = "serde_bytes64")]
    pub h: [u8; 64],
    /// [rep][batch][v]
    pub v: Vec<Vec<Vec<Vec<i128>>>>,
    /// [rep][batch][k]
    pub k: Vec<Vec<Vec<Vec<u64>>>>,
    /// [rep][batch][k]
    pub g: Vec<Vec<Vec<Rand3>>>,
}
impl Pok2 {
    pub fn bytes(&self) -> usize {
        let reps = self.v.len();
        let b = self.v.first().map(|x| x.len()).unwrap_or(0);
        let dim = self.v.first().and_then(|x| x.first()).map(|x| x.len()).unwrap_or(0);
        64 + reps * b * (dim * N * 16 + dim * N * 8 + dim * 3 * N * 16)
    }
}

fn pok2_statement(tag: &[u8], pk: &MPk, big_c: &[Vec<MCt>], outs: &[Vec<MCt>]) -> Sha512 {
    let mut h = Sha512::new();
    h.update(b"PQWOV/T004/PoK2");
    h.update((tag.len() as u64).to_le_bytes());
    h.update(tag);
    h_rns(&mut h, &pk.p0);
    h_rns(&mut h, &pk.p1);
    for (cs, os) in big_c.iter().zip(outs) {
        for c in cs {
            h_ct(&mut h, c);
        }
        for o in os {
            h_ct(&mut h, o);
        }
    }
    h
}

/// D_k = Σ_u w_{k,u} V_{v(k,u)} C_u + Enc_p(K_k, G_k) − X^α c′_k (recomputed by the verifier).
fn pok2_first(ctx: &MCtx, pk: &MPk, big_c: &[MCt], v: &[Vec<i128>], kk: &[Vec<u64>], g: &[Rand3], outs: Option<(&[MCt], &MRns)>) -> Vec<MCt> {
    let vn: Vec<MRns> = v.iter().map(|x| ctx.from_i128(x)).collect();
    let dim = big_c.len();
    (0..dim)
        .map(|k| {
            let mut acc = ctx.enc(pk, &kk[k], &g[k]);
            for u in 0..dim {
                let (vi, w) = wt(dim, k, u);
                acc = ctx.ct_add(&acc, &ctx.ct_scale(&ctx.ct_mul(&big_c[u], &vn[vi]), w));
            }
            if let Some((o, mono)) = outs {
                acc = ctx.ct_sub(&acc, &ctx.ct_mul(&o[k], mono));
            }
            acc
        })
        .collect()
}

pub fn pok2_prove<R: Rng>(ctx: &MCtx, prm: &MParams, rng: &mut R, tag: &[u8], pk: &MPk, big_c: &[Vec<MCt>], outs: &[Vec<MCt>], wit: &[EvalWitness]) -> Pok2 {
    let nb = big_c.len();
    let mut st = pok2_statement(tag, pk, big_c, outs);
    let mut masks = Vec::new();
    for _ in 0..prm.ell2 {
        let mut per_b = Vec::new();
        for b in 0..nb {
            let uu: Vec<Vec<i128>> = (0..prm.dim).map(|_| prm.sample_wide(rng, Wide::Sigma2, N)).collect();
            let hh: Vec<Vec<u64>> = (0..prm.dim).map(|_| (0..N).map(|_| rng.gen_range(0..P)).collect()).collect();
            let ff: Vec<Rand3> = (0..prm.dim).map(|_| std::array::from_fn(|_| prm.sample_wide(rng, Wide::Tau2, N))).collect();
            for d in pok2_first(ctx, pk, &big_c[b], &uu, &hh, &ff, None) {
                h_ct(&mut st, &d);
            }
            per_b.push((uu, hh, ff));
        }
        masks.push(per_b);
    }
    let h = digest(st);
    let al = monomials(&h, prm.ell2);
    let (mut vv, mut kk, mut gg) = (Vec::new(), Vec::new(), Vec::new());
    for (i, per_b) in masks.into_iter().enumerate() {
        let a = al[i];
        let (mut vb, mut kb, mut gb) = (Vec::new(), Vec::new(), Vec::new());
        for (b, (uu, hh, ff)) in per_b.into_iter().enumerate() {
            vb.push(uu.iter().zip(&wit[b].r).map(|(m, r)| m.iter().zip(mono_i128(r, a)).map(|(x, y)| x + y).collect()).collect::<Vec<Vec<i128>>>());
            kb.push(hh.iter().zip(&wit[b].beta).map(|(m, be)| add_plain(m, &mono_plain(be, a))).collect::<Vec<Vec<u64>>>());
            gb.push(
                ff.iter()
                    .zip(&wit[b].e)
                    .map(|(m, e)| std::array::from_fn(|c| m[c].iter().zip(mono_i128(&e[c], a)).map(|(x, y)| x + y).collect()))
                    .collect::<Vec<Rand3>>(),
            );
        }
        vv.push(vb);
        kk.push(kb);
        gg.push(gb);
    }
    Pok2 { h, v: vv, k: kk, g: gg }
}

pub fn pok2_verify(ctx: &MCtx, prm: &MParams, tag: &[u8], pk: &MPk, big_c: &[Vec<MCt>], outs: &[Vec<MCt>], pf: &Pok2) -> bool {
    let nb = big_c.len();
    if pf.v.len() != prm.ell2 || pf.k.len() != prm.ell2 || pf.g.len() != prm.ell2 || outs.len() != nb {
        return false;
    }
    let bv = prm.b_v.ceil() as i128;
    let bg = prm.b_gg.min(1.6e38).ceil() as i128;
    let al = monomials(&pf.h, prm.ell2);
    let mut st = pok2_statement(tag, pk, big_c, outs);
    for i in 0..prm.ell2 {
        if pf.v[i].len() != nb || pf.k[i].len() != nb || pf.g[i].len() != nb {
            return false;
        }
        let mono = ctx.monomial(al[i]);
        for b in 0..nb {
            let dim = prm.dim;
            if big_c[b].len() != dim || outs[b].len() != dim || pf.v[i][b].len() != dim || pf.k[i][b].len() != dim || pf.g[i][b].len() != dim {
                return false;
            }
            if pf.v[i][b].iter().any(|x| x.len() != N || inf_norm(x) > bv) || pf.g[i][b].iter().any(|e| e.iter().any(|x| x.len() != N || inf_norm(x) > bg)) || pf.k[i][b].iter().any(|x| x.len() != N || x.iter().any(|y| *y >= P)) {
                return false;
            }
            for d in pok2_first(ctx, pk, &big_c[b], &pf.v[i][b], &pf.k[i][b], &pf.g[i][b], Some((&outs[b], &mono))) {
                h_ct(&mut st, &d);
            }
        }
    }
    digest(st) == pf.h
}

// =========================================================================== triple protocol (per party)
/// Round-1 broadcast of party i.
#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub struct MoleR1 {
    pub l: usize,
    pub pk: MPk,
    /// [batch][u]
    pub cts: Vec<Vec<MCt>>,
    pub pok1: Pok1,
}
impl MoleR1 {
    /// p1 is derived from the public seed (sid, l) and need not be sent.
    pub fn bytes(&self) -> usize {
        ML * N * 8 + self.cts.iter().map(|r| r.len()).sum::<usize>() * mct_bytes() + self.pok1.bytes()
    }
}
/// Round-2 message of sender j to receiver i.
#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub struct MoleR2 {
    pub from: usize,
    pub to: usize,
    /// [batch][k]
    pub outs: Vec<Vec<MCt>>,
    pub pok2: Pok2,
}
impl MoleR2 {
    pub fn bytes(&self) -> usize {
        self.outs.iter().map(|r| r.len()).sum::<usize>() * mct_bytes() + self.pok2.bytes()
    }
}
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize)]
pub enum MoleAbort {
    BadPok1 { from: usize },
    BadPok2 { from: usize },
}

pub fn p1_seed(sid: &[u8], l: usize) -> [u8; 32] {
    let mut h = Sha512::new();
    h.update(b"PQWOV/T004/p1");
    h.update(sid);
    h.update((l as u64).to_le_bytes());
    let d = h.finalize();
    let mut s = [0u8; 32];
    s.copy_from_slice(&d[..32]);
    s
}
fn tag1(sid: &[u8], i: usize) -> Vec<u8> {
    [sid, &(i as u64).to_le_bytes()].concat()
}
fn tag2(sid: &[u8], j: usize, i: usize) -> Vec<u8> {
    [sid, &(j as u64).to_le_bytes(), &(i as u64).to_le_bytes()].concat()
}

pub struct MoleParty {
    pub l: usize,
    pub sid: Vec<u8>,
    pub sk: MSk,
    pub pk: MPk,
    pub a: Vec<Fx>,
    pub b: Vec<Fx>,
    pub c: Vec<Fx>,
    pub rng: ChaCha20Rng,
    pub max_noise_bits: u64,
    pub batches: usize,
    pub secs_prove: f64,
    pub secs_verify: f64,
}

impl MoleParty {
    /// Round 1: keys, own random a, b, local product, encryptions of the a-components, PoK1.
    pub fn new(ctx: &MCtx, prm: &MParams, sid: &[u8], l: usize, count: usize, seed: u64) -> (MoleParty, MoleR1) {
        let t0 = std::time::Instant::now();
        let mut rng = ChaCha20Rng::seed_from_u64(seed);
        let (sk, pk) = ctx.keygen(&mut rng, prm, p1_seed(sid, l));
        let dim = prm.dim;
        // F_{p^5} triples (dim = EXT) or F_p triples embedded in F_{p^5} (dim = 1)
        let rnd = |rng: &mut ChaCha20Rng| if dim == 1 { Fx::from_base(rng.fp()) } else { rng.fx() };
        let a: Vec<Fx> = (0..count).map(|_| rnd(&mut rng)).collect();
        let b: Vec<Fx> = (0..count).map(|_| rnd(&mut rng)).collect();
        let c: Vec<Fx> = (0..count).map(|k| a[k] * b[k]).collect();
        let batches = count.div_ceil(N).max(1);
        assert!(batches * dim <= prm.u_max, "U = {} exceeds u_max {}", batches * dim, prm.u_max);
        let mut cts = Vec::new();
        let mut xs = Vec::new();
        let mut es = Vec::new();
        for bt in 0..batches {
            let lo = bt * N;
            let hi = ((bt + 1) * N).min(count);
            let mut row = Vec::new();
            for u in 0..dim {
                let slots: Vec<Fp> = (lo..hi).map(|k| a[k].0[u]).collect();
                let x = ctx.encode(&slots);
                let e: Rand3 = std::array::from_fn(|_| prm.sample_rho1(&mut rng, N));
                row.push(ctx.enc(&pk, &x, &e));
                xs.push(x);
                es.push(e);
            }
            cts.push(row);
        }
        let flat: Vec<MCt> = cts.iter().flatten().cloned().collect();
        let pok1 = pok1_prove(ctx, prm, &mut rng, &tag1(sid, l), &pk, &flat, &xs, &es);
        let secs_prove = t0.elapsed().as_secs_f64();
        (
            MoleParty { l, sid: sid.to_vec(), sk, pk: pk.clone(), a, b, c, rng, max_noise_bits: 0, batches, secs_prove, secs_verify: 0.0 },
            MoleR1 { l, pk, cts, pok1 },
        )
    }

    /// Verify a round-1 message (PoK1 and that p1 is the public seed's expansion).
    pub fn check_r1(&mut self, ctx: &MCtx, prm: &MParams, m: &MoleR1) -> Result<(), MoleAbort> {
        let t0 = std::time::Instant::now();
        let p1 = ctx.uniform(&mut ChaCha20Rng::from_seed(p1_seed(&self.sid, m.l)));
        let flat: Vec<MCt> = m.cts.iter().flatten().cloned().collect();
        let ok = p1 == m.pk.p1
            && m.pk.p0.is_canonical(ctx)
            && m.cts.len() == self.batches
            && m.cts.iter().all(|r| r.len() == prm.dim)
            && flat.iter().all(|c| c.is_canonical(ctx))
            && pok1_verify(ctx, prm, &tag1(&self.sid, m.l), &m.pk, &flat, &m.pok1);
        self.secs_verify += t0.elapsed().as_secs_f64();
        if ok {
            Ok(())
        } else {
            Err(MoleAbort::BadPok1 { from: m.l })
        }
    }

    /// As sender j for receiver i (after `check_r1`): outputs + PoK2; keeps the mask R.
    pub fn respond_to(&mut self, ctx: &MCtx, prm: &MParams, m: &MoleR1) -> MoleR2 {
        let t0 = std::time::Instant::now();
        let count = self.b.len();
        let mut outs = Vec::new();
        let mut wits = Vec::new();
        let mut big = Vec::new();
        for bt in 0..self.batches {
            let lo = bt * N;
            let hi = ((bt + 1) * N).min(count);
            let dim = prm.dim;
            let r: Vec<Fx> = (lo..hi).map(|_| if dim == 1 { Fx::from_base(self.rng.fp()) } else { self.rng.fx() }).collect();
            let bs: Vec<Vec<Fp>> = (0..dim).map(|v| (lo..hi).map(|k| self.b[k].0[v]).collect()).collect();
            let rs: Vec<Vec<Fp>> = (0..dim).map(|k| r.iter().map(|x| x.0[k]).collect()).collect();
            let big_c: Vec<MCt> = m.cts[bt].iter().map(|c| ctx.ct_scale(c, 2)).collect();
            let wit = sample_eval_witness(ctx, prm, &mut self.rng, &bs, &rs);
            outs.push(eval_outputs(ctx, &m.pk, &big_c, &wit));
            for (k, x) in (lo..hi).zip(&r) {
                self.c[k] += *x;
            }
            wits.push(wit);
            big.push(big_c);
        }
        let pok2 = pok2_prove(ctx, prm, &mut self.rng, &tag2(&self.sid, self.l, m.l), &m.pk, &big, &outs, &wits);
        self.secs_prove += t0.elapsed().as_secs_f64();
        MoleR2 { from: self.l, to: m.l, outs, pok2 }
    }

    /// As receiver i: verify PoK2 of sender j against its own round-1 ciphertexts, decrypt 2c′.
    pub fn absorb(&mut self, ctx: &MCtx, prm: &MParams, own: &MoleR1, m: &MoleR2) -> Result<(), MoleAbort> {
        let t0 = std::time::Instant::now();
        let big: Vec<Vec<MCt>> = own.cts.iter().map(|row| row.iter().map(|c| ctx.ct_scale(c, 2)).collect()).collect();
        let ok = m.to == self.l
            && m.outs.len() == self.batches
            && m.outs.iter().flatten().all(|c| c.is_canonical(ctx))
            && pok2_verify(ctx, prm, &tag2(&self.sid, m.from, self.l), &self.pk, &big, &m.outs, &m.pok2);
        self.secs_verify += t0.elapsed().as_secs_f64();
        if !ok {
            return Err(MoleAbort::BadPok2 { from: m.from });
        }
        let count = self.a.len();
        for bt in 0..self.batches {
            let lo = bt * N;
            let hi = ((bt + 1) * N).min(count);
            for k in 0..prm.dim {
                let (m2, nb) = ctx.dec(&self.sk, &ctx.ct_scale(&m.outs[bt][k], 2));
                self.max_noise_bits = self.max_noise_bits.max(nb);
                let y: Vec<u64> = m2.iter().map(|x| mulmod(*x, ctx.two_inv.0, P)).collect();
                let slots = ctx.decode(&y);
                for (idx, kk) in (lo..hi).enumerate() {
                    self.c[kk].0[k] += slots[idx];
                }
            }
        }
        Ok(())
    }

    pub fn triples(&self) -> Vec<[Fx; 3]> {
        (0..self.a.len()).map(|k| [self.a[k], self.b[k], self.c[k]]).collect()
    }
}

// =========================================================================== single-process driver
#[derive(Clone, Debug, Default, serde::Serialize)]
pub struct MoleStats {
    pub parties: usize,
    pub triples: usize,
    pub batches: usize,
    pub ell: usize,
    pub broadcast_bytes: usize,
    pub pok1_bytes: usize,
    pub p2p_bytes: usize,
    pub pok2_bytes: usize,
    pub max_noise_bits: u64,
    pub noise_budget_bits: u64,
    pub secs_total: f64,
}

/// All parties in one process (message sizes counted as serialized). Aborts are returned.
pub fn gen_triples(ctx: &MCtx, prm: &MParams, sid: &[u8], a: usize, count: usize, seeds: &[u64]) -> Result<(Vec<Vec<[Fx; 3]>>, MoleStats), MoleAbort> {
    let t0 = std::time::Instant::now();
    let mut st = MoleStats { parties: a, triples: count, ell: prm.ell1, noise_budget_bits: ctx.noise_budget_bits(), ..Default::default() };
    let (mut parties, r1): (Vec<MoleParty>, Vec<MoleR1>) = (0..a).map(|l| MoleParty::new(ctx, prm, sid, l, count, seeds[l])).unzip();
    st.batches = parties[0].batches;
    for m in &r1 {
        st.broadcast_bytes += m.bytes();
        st.pok1_bytes += m.pok1.bytes();
    }
    for j in 0..a {
        for i in 0..a {
            if i == j {
                continue;
            }
            parties[j].check_r1(ctx, prm, &r1[i])?;
            let r2 = parties[j].respond_to(ctx, prm, &r1[i]);
            st.p2p_bytes += r2.bytes();
            st.pok2_bytes += r2.pok2.bytes();
            parties[i].absorb(ctx, prm, &r1[i], &r2)?;
        }
    }
    st.max_noise_bits = parties.iter().map(|p| p.max_noise_bits).max().unwrap_or(0);
    st.secs_total = t0.elapsed().as_secs_f64();
    Ok((parties.iter().map(|p| p.triples()).collect(), st))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn samplers_have_the_right_spread() {
        let mut rng = ChaCha20Rng::seed_from_u64(5);
        for s in [15.83f64, 158.3] {
            let cdt = Cdt::new(s);
            let n = 200_000;
            let v: f64 = (0..n).map(|_| (cdt.sample(&mut rng) as f64).powi(2)).sum::<f64>() / n as f64;
            let want = s * s / (2.0 * std::f64::consts::PI);
            assert!((v / want - 1.0).abs() < 0.02, "CDT var {v} vs {want}");
        }
        let n = 100_000;
        for s in [2f64.powi(70), 2f64.powi(113)] {
            let v: f64 = (0..n).map(|_| (gauss_wide(&mut rng, s) as f64 / s).powi(2)).sum::<f64>() / n as f64;
            let want = 1.0 / (2.0 * std::f64::consts::PI);
            assert!((v / want - 1.0).abs() < 0.03, "wide var {v} vs {want}");
        }
        // coset sampler stays in the coset a + tZ
        let a = 123456789u64;
        for _ in 0..1000 {
            let k = gauss_center(&mut rng, 11.19, -(a as f64) / P as f64);
            let r = a as i128 + P as i128 * k as i128;
            assert_eq!(r.rem_euclid(P as i128) as u64, a);
        }
    }

    /// 2/(X^k − 1) has coefficients in {−1, 0, 1} in Z[X]/(X^n + 1) (n a power of two, 0 < k < 2n):
    /// the fact behind the ×2 extraction for monomial challenges (BCKLN14), checked for n = 2^14.
    #[test]
    fn two_over_monomial_difference_is_short() {
        let n = N;
        for &k in &[1usize, 2, 3, 7, 4096, 12345, n - 1, n, n + 1, 2 * n - 1] {
            // S = Σ_{j<m} X^{jk}: (X^k − 1)·S = X^{mk} − 1 = −2 when X^{mk} = −1, m = n / gcd(k, n)·…
            let g = num_gcd(k, 2 * n);
            let m = n / g; // X^{k m}: k m = (k/g)·n ≡ n (mod 2n) iff k/g odd
            if (k / g) % 2 == 0 {
                continue;
            }
            let mut s = vec![0i64; n];
            for j in 0..m {
                let e = (j * k) % (2 * n);
                if e < n {
                    s[e] += 1;
                } else {
                    s[e - n] -= 1;
                }
            }
            // check (X^k − 1)·S = −2 and coefficients of −S in {−1,0,1}
            let mut prod = vec![0i64; n];
            for (i, c) in s.iter().enumerate() {
                if *c == 0 {
                    continue;
                }
                let e = i + k % (2 * n);
                let (idx, sg) = if e < n { (e, 1) } else if e < 2 * n { (e - n, -1) } else { (e - 2 * n, 1) };
                prod[idx] += sg * c;
                prod[i] -= c;
            }
            assert_eq!(prod[0], -2, "k = {k}");
            assert!(prod[1..].iter().all(|x| *x == 0), "k = {k}");
            assert!(s.iter().all(|x| x.abs() <= 1), "k = {k}");
        }
    }
    fn num_gcd(a: usize, b: usize) -> usize {
        if b == 0 {
            a
        } else {
            num_gcd(b, a % b)
        }
    }

    #[test]
    fn mole_triples_correct_with_proofs() {
        let ctx = MCtx::new();
        let prm = MParams::new(10, 10);
        let (shares, st) = gen_triples(&ctx, &prm, b"test-sid", 2, 40, &[3, 4]).expect("honest run");
        for k in 0..40 {
            let (mut sa, mut sb, mut sc) = (Fx::ZERO, Fx::ZERO, Fx::ZERO);
            for l in 0..2 {
                sa += shares[l][k][0];
                sb += shares[l][k][1];
                sc += shares[l][k][2];
            }
            assert_eq!(sa * sb, sc, "triple {k}");
        }
        assert!(st.max_noise_bits + 1 < st.noise_budget_bits, "noise {} vs budget {}", st.max_noise_bits, st.noise_budget_bits);
        println!("MOLE stats: {st:?}");
    }

    /// F_p triples (spec §27): one ciphertext per batch, triples in the base field (embedded in
    /// F_{p^5} with zero extension coordinates), three parties, two batches.
    #[test]
    fn mole_fp_triples_correct_with_proofs() {
        let ctx = MCtx::new();
        let prm = MParams::fp(10, 4);
        assert_eq!(prm.dim, 1);
        let count = N + 37; // two batches
        let (shares, st) = gen_triples(&ctx, &prm, b"test-sid-fp", 3, count, &[5, 6, 7]).expect("honest run");
        for k in [0, 1, 17, N - 1, N, N + 36] {
            let (mut sa, mut sb, mut sc) = (Fx::ZERO, Fx::ZERO, Fx::ZERO);
            for l in 0..3 {
                for v in 0..3 {
                    assert!(shares[l][k][v].0[1..].iter().all(|x| *x == Fp::ZERO), "base-field share");
                }
                sa += shares[l][k][0];
                sb += shares[l][k][1];
                sc += shares[l][k][2];
            }
            assert_eq!(sa * sb, sc, "triple {k}");
        }
        assert_eq!(st.batches, 2);
        assert!(st.max_noise_bits + 1 < st.noise_budget_bits, "noise {} vs budget {}", st.max_noise_bits, st.noise_budget_bits);
        println!("MOLE-Fp stats: {st:?}");
    }

    /// The T003 counterexample (encryptor with huge noise) is now rejected: the honest prover
    /// algorithm run on the malformed witness produces responses above the PoK1 bound.
    #[test]
    fn t003_attack_blocked_by_pok1() {
        let ctx = MCtx::new();
        let prm = MParams::new(10, 10);
        let mut rng = ChaCha20Rng::seed_from_u64(77);
        let (_sk, pk) = ctx.keygen(&mut rng, &prm, p1_seed(b"s", 0));
        let cdt1 = Cdt::new(prm.rho1);
        let mut xs = Vec::new();
        let mut es: Vec<Rand3> = Vec::new();
        let mut cts = Vec::new();
        for u in 0..EXT {
            let x: Vec<u64> = (0..N).map(|_| rng.gen_range(0..P)).collect();
            let mut e: Rand3 = std::array::from_fn(|_| (0..N).map(|_| cdt1.sample(&mut rng) as i128).collect());
            if u == 0 {
                e[0][0] = 1i128 << 100; // the T003 high-noise ciphertext
            }
            cts.push(ctx.enc(&pk, &x, &e));
            xs.push(x);
            es.push(e);
        }
        let pf = pok1_prove(&ctx, &prm, &mut rng, b"tag", &pk, &cts, &xs, &es);
        assert!(!pok1_verify(&ctx, &prm, b"tag", &pk, &cts, &pf), "malformed ciphertext must be rejected");
        // honest ciphertexts pass
        es[0][0][0] = 0;
        cts[0] = ctx.enc(&pk, &xs[0], &es[0]);
        let pf = pok1_prove(&ctx, &prm, &mut rng, b"tag", &pk, &cts, &xs, &es);
        assert!(pok1_verify(&ctx, &prm, b"tag", &pk, &cts, &pf));
        // a proof does not transfer to another session tag or another ciphertext vector
        assert!(!pok1_verify(&ctx, &prm, b"tag2", &pk, &cts, &pf));
        let mut cts2 = cts.clone();
        cts2.swap(0, 1);
        assert!(!pok1_verify(&ctx, &prm, b"tag", &pk, &cts2, &pf));
    }

    /// Exhaustive check of the property used for ×2 extraction (`research/t005-audit.md` §2.2;
    /// the BCKLN14 Lemma 3.2 statement could not be consulted): in R = Z[X]/(X^n + 1),
    /// n = 2^14, for every k ∈ [1, 2n) the element S_k = −(1 + X^k + … + X^{k(r−1)}), where r is
    /// least with X^{kr} = −1, satisfies (X^k − 1)·S_k = 2 and has all coefficients in {−1, 0, 1};
    /// hence 2/(X^i − X^j) = X^{−j}·S_{i−j} has coefficients in {−1, 0, 1} for all i ≠ j mod 2n.
    #[test]
    fn two_over_monomial_difference_all_k_exhaustive() {
        let n = N;
        let mut s = vec![0i8; n];
        for k in 1..2 * n {
            s.iter_mut().for_each(|c| *c = 0);
            // S_k = −Σ_{j<r} X^{kj}; X^e = X^e (e < n) or −X^{e−n} (n ≤ e < 2n)
            let mut e = 0usize;
            let mut terms = 0usize;
            loop {
                if e == n {
                    break; // X^{kr} = −1 reached
                }
                assert!(terms < 2 * n, "k = {k}: X^k never reaches −1");
                let (idx, sign) = if e < n { (e, 1i8) } else { (e - n, -1i8) };
                s[idx] -= sign;
                assert!(s[idx].abs() <= 1, "k = {k}: coefficient {} out of range", s[idx]);
                terms += 1;
                e = (e + k) % (2 * n);
            }
            // (X^k − 1)·S = X^k·S − S must equal the constant 2
            for i in 0..n {
                // coefficient i of X^k·S: X^k·X^m = X^{k+m}; reduce k+m mod 2n with sign
                let m = (i + 2 * n - (k % (2 * n))) % (2 * n); // X^{k+m} ≡ ±X^i
                let (src, sign) = if m < n { (m, 1i32) } else { (m - n, -1i32) };
                let xk_s = sign * s[src] as i32;
                let want = if i == 0 { 2 } else { 0 };
                assert_eq!(xk_s - s[i] as i32, want, "k = {k}, coefficient {i}");
            }
        }
    }

    /// A round-1 message from another session, or re-labelled as coming from another party, is
    /// rejected: both p1 = Expand(H(sid ‖ l)) and the PoK1 Fiat–Shamir tag bind (sid, l).
    #[test]
    fn cross_session_and_relabelled_round1_rejected() {
        let ctx = MCtx::new();
        let prm = MParams::new(10, 10);
        let (_p0, r1_a) = MoleParty::new(&ctx, &prm, b"session-A", 0, 4, 1);
        let (mut other_session, _) = MoleParty::new(&ctx, &prm, b"session-B", 1, 4, 2);
        assert_eq!(other_session.check_r1(&ctx, &prm, &r1_a), Err(MoleAbort::BadPok1 { from: 0 }));
        let (mut same_session, _) = MoleParty::new(&ctx, &prm, b"session-A", 1, 4, 3);
        assert_eq!(same_session.check_r1(&ctx, &prm, &r1_a), Ok(()));
        let mut relabelled = r1_a.clone();
        relabelled.l = 2;
        assert_eq!(same_session.check_r1(&ctx, &prm, &relabelled), Err(MoleAbort::BadPok1 { from: 2 }));
    }

    /// T006 audit A-4: a residue equal to its limb modulus (non-canonical, ≡ 0) is rejected before
    /// PoK verification, in the round-1 key, a round-1 ciphertext and a round-2 response.
    #[test]
    fn noncanonical_residues_rejected() {
        let ctx = MCtx::new();
        let prm = MParams::new(10, 10);
        let (mut rcv, r1) = MoleParty::new(&ctx, &prm, b"nc", 0, 4, 1);
        let (mut snd, _) = MoleParty::new(&ctx, &prm, b"nc", 1, 4, 2);
        assert_eq!(snd.check_r1(&ctx, &prm, &r1), Ok(()));
        let q0 = ctx.ntt[0].q;
        let mut bad_pk = r1.clone();
        bad_pk.pk.p0.limbs[0][3] = q0;
        assert_eq!(snd.check_r1(&ctx, &prm, &bad_pk), Err(MoleAbort::BadPok1 { from: 0 }));
        let mut bad_ct = r1.clone();
        bad_ct.cts[0][0].c1.limbs[0][5] = q0;
        assert_eq!(snd.check_r1(&ctx, &prm, &bad_ct), Err(MoleAbort::BadPok1 { from: 0 }));
        let r2 = snd.respond_to(&ctx, &prm, &r1);
        let mut bad_r2 = r2.clone();
        bad_r2.outs[0][0].c0.limbs[0][7] = q0;
        assert_eq!(rcv.absorb(&ctx, &prm, &r1, &bad_r2), Err(MoleAbort::BadPok2 { from: 1 }));
        assert_eq!(rcv.absorb(&ctx, &prm, &r1, &r2), Ok(()));
    }

    /// Without PoK2 a malicious sender controls the honest receiver's decryption noise: shifting one
    /// coefficient of the response by ⌊Δ/2⌋ makes it decrypt to x₀ + [ν₀ > 0], where ν₀ is the
    /// receiver's secret noise, so the resulting triple share is wrong (and the later sacrifice
    /// aborts) iff ν₀ > 0 — the abort pattern is a function of the honest party's secret state.
    /// With PoK2 the same tampered response is rejected before anything is decrypted.
    #[test]
    fn selective_failure_channel_closed_by_pok2() {
        let ctx = MCtx::new();
        let prm = MParams::new(10, 10);
        let sid = b"sf";
        let (mut rcv, r1) = MoleParty::new(&ctx, &prm, sid, 0, 8, 1);
        let (mut snd, _) = MoleParty::new(&ctx, &prm, sid, 1, 8, 2);
        snd.check_r1(&ctx, &prm, &r1).unwrap();
        let mut r2 = snd.respond_to(&ctx, &prm, &r1);
        let half_delta = (&ctx.delta_big >> 1u32).clone();
        let shift_by = |c: &MRns, amount: &BigUint| -> MRns {
            let mut sh = ctx.zero();
            for l in 0..ML {
                let q = MPRIMES[l];
                let mut coef = vec![0u64; N];
                coef[0] = (amount % BigUint::from(q)).to_u64().unwrap();
                sh.limbs[l] = ctx.ntt[l].forward(&coef);
            }
            ctx.add(c, &sh)
        };
        r2.outs[0][0].c0 = shift_by(&r2.outs[0][0].c0, &half_delta);
        assert_eq!(rcv.absorb(&ctx, &prm, &r1, &r2), Err(MoleAbort::BadPok2 { from: 1 }));
        // T003 behaviour (no response proof): the decrypted coefficient now reveals sign(ν₀)
        let mut rng = ChaCha20Rng::seed_from_u64(78);
        let cdt1 = Cdt::new(prm.rho1);
        let (mut wrong, trials) = (0, 24);
        for t in 0..trials {
            let (sk, pk) = ctx.keygen(&mut rng, &prm, p1_seed(b"sf2", t));
            let x: Vec<u64> = (0..N).map(|_| rng.gen_range(0..P)).collect();
            let e: Rand3 = std::array::from_fn(|_| (0..N).map(|_| cdt1.sample(&mut rng) as i128).collect());
            let mut c = ctx.enc(&pk, &x, &e);
            c.c0 = shift_by(&c.c0, &half_delta);
            let (m, _) = ctx.dec(&sk, &c);
            if m[0] != x[0] {
                wrong += 1;
            }
            assert_eq!(&m[1..], &x[1..]);
        }
        assert!(wrong > 0 && wrong < trials, "abort decided by the receiver's secret noise: {wrong}/{trials}");
    }
}
