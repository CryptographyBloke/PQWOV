//! Exact discrete Gaussian sampling (T005, spec §26, `research/sampler.md`).
//!
//! Algorithms 1–3 of Canonne–Kamath–Steinke, "The Discrete Gaussian for Differential Privacy"
//! (NeurIPS 2020, arXiv 2004.00010v6 §5), in exact rational arithmetic, with Algorithm 3
//! generalised to rational centres. Given uniform random bits, every sampler below outputs
//! *exactly* the target distribution (statistical distance 0); the only approximation in the
//! implementation is the PRG that supplies the bits (ChaCha20). The running time is random and
//! data dependent: **not constant time**.
//!
//! Conventions: N_Z(μ, σ²)(x) ∝ exp(−(x − μ)²/(2σ²)) ("standard deviation" form). The lattice
//! literature (and `mole.rs`) uses D_{Z,s,μ}(x) ∝ exp(−π(x − μ)²/s²); the two coincide for
//! σ² = s²/(2π). Requested widths are rounded *up* to a rational σ² (never down), which keeps
//! every lower-bound condition on the width (smoothing, leakage lemmas) satisfied.
use num_bigint::{BigInt, BigUint, Sign};
use num_traits::{One, ToPrimitive, Zero};
use rand::RngCore;

// ----------------------------------------------------------------------------- uniform & Bernoulli
fn rand_u128<R: RngCore>(rng: &mut R) -> u128 {
    ((rng.next_u64() as u128) << 64) | rng.next_u64() as u128
}

/// Uniform integer in [0, d), d ≥ 1, by rejection from ⌈log2 d⌉ random bits (exact).
pub fn uniform_below_u128<R: RngCore>(rng: &mut R, d: u128) -> u128 {
    assert!(d >= 1);
    if d == 1 {
        return 0;
    }
    let bits = 128 - (d - 1).leading_zeros();
    let mask = if bits == 128 { u128::MAX } else { (1u128 << bits) - 1 };
    loop {
        let x = rand_u128(rng) & mask;
        if x < d {
            return x;
        }
    }
}

/// Uniform integer in [0, d), d ≥ 1 (exact, rejection).
pub fn uniform_below_big<R: RngCore>(rng: &mut R, d: &BigUint) -> BigUint {
    assert!(!d.is_zero());
    let dm1 = d - 1u32;
    let bits = dm1.bits() as usize;
    if bits == 0 {
        return BigUint::zero();
    }
    let words = bits.div_ceil(32);
    let top = bits - 32 * (words - 1);
    let mask: u32 = if top == 32 { u32::MAX } else { (1u32 << top) - 1 };
    let mut buf = vec![0u32; words];
    loop {
        for w in buf.iter_mut() {
            *w = rng.next_u32();
        }
        buf[words - 1] &= mask;
        let x = BigUint::from_slice(&buf);
        if &x < d {
            return x;
        }
    }
}

/// Bernoulli(n/d), 0 ≤ n ≤ d, d ≥ 1.
fn bern_u128<R: RngCore>(rng: &mut R, n: u128, d: u128) -> bool {
    uniform_below_u128(rng, d) < n
}

fn bern_big<R: RngCore>(rng: &mut R, n: &BigUint, d: &BigUint) -> bool {
    &uniform_below_big(rng, d) < n
}

/// Bernoulli(exp(−n/d)) for rational γ = n/d ≥ 0 (CKS20 Algorithm 1; Prop. 33).
pub fn bern_exp_neg_u128<R: RngCore>(rng: &mut R, n: u128, d: u128) -> bool {
    assert!(d >= 1);
    if n <= d {
        // γ ∈ [0, 1]: K ← 1; loop { A ← Bern(γ/K); if A = 0 break; K ← K + 1 }; return K odd
        let mut k: u128 = 1;
        loop {
            match d.checked_mul(k) {
                Some(dk) => {
                    if !bern_u128(rng, n, dk) {
                        break;
                    }
                }
                None => {
                    if !bern_big(rng, &BigUint::from(n), &(BigUint::from(d) * BigUint::from(k))) {
                        break;
                    }
                }
            }
            k += 1;
        }
        return k % 2 == 1;
    }
    let fl = n / d;
    let mut i = 0u128;
    while i < fl {
        if !bern_exp_neg_u128(rng, 1, 1) {
            return false;
        }
        i += 1;
    }
    bern_exp_neg_u128(rng, n - fl * d, d)
}

/// Bernoulli(exp(−n/d)) for big rationals (CKS20 Algorithm 1).
pub fn bern_exp_neg_big<R: RngCore>(rng: &mut R, n: &BigUint, d: &BigUint) -> bool {
    assert!(!d.is_zero());
    if let (Some(n1), Some(d1)) = (n.to_u128(), d.to_u128()) {
        return bern_exp_neg_u128(rng, n1, d1);
    }
    let fl = n / d;
    let rem = n - &fl * d;
    // ⌊γ⌋ independent Bernoulli(exp(−1)); stop at the first 0
    let mut i = BigUint::zero();
    while i < fl {
        if !bern_exp_neg_u128(rng, 1, 1) {
            return false;
        }
        i += 1u32;
    }
    // fractional part γ' = rem/d ∈ [0, 1)
    let mut k: u64 = 1;
    loop {
        let dk = d * BigUint::from(k);
        if !bern_big(rng, &rem, &dk) {
            break;
        }
        k += 1;
    }
    k % 2 == 1
}

/// Discrete Laplace Lap_Z(t) for an integer scale t ≥ 1: P(Y = y) ∝ exp(−|y|/t)
/// (CKS20 Algorithm 2 with s = 1; Prop. 34). Requires t·(geometric) to fit in i128
/// (t < 2^120 in practice).
pub fn dlap_u128<R: RngCore>(rng: &mut R, t: u128) -> i128 {
    assert!(t >= 1);
    loop {
        let u = uniform_below_u128(rng, t);
        if !bern_exp_neg_u128(rng, u, t) {
            continue;
        }
        let mut v: u128 = 0;
        while bern_exp_neg_u128(rng, 1, 1) {
            v += 1;
        }
        let x = u + t.checked_mul(v).expect("discrete Laplace overflow");
        let b = rng.next_u32() & 1 == 1;
        if b && x == 0 {
            continue;
        }
        let xi = i128::try_from(x).expect("discrete Laplace overflow");
        return if b { -xi } else { xi };
    }
}

// ----------------------------------------------------------------------------- Gaussians
/// t = ⌊σ⌋ + 1 for σ² = a/b: the least integer t with t²·b > a.
fn floor_sqrt_plus_one(a: &BigUint, b: &BigUint) -> BigUint {
    // integer square root of ⌊a/b⌋, then adjust: σ ≥ t' ⟺ t'²·b ≤ a
    let q = a / b;
    let mut t = q.sqrt();
    while &(&t * &t * b) <= a {
        t += 1u32;
    }
    while t > BigUint::one() && &((&t - 1u32) * (&t - 1u32) * b) > a {
        t -= 1u32;
    }
    t
}

/// Rational σ² = a/b ≥ s²/(2π)·(1 + 2^-30) with b = 2^20 (rounded up; see module docs).
fn std2_from_s(s: f64) -> (BigUint, BigUint) {
    assert!(s > 0.0 && s.is_finite());
    let std2 = s * s / (2.0 * std::f64::consts::PI) * (1.0 + 2f64.powi(-30));
    let b = BigUint::one() << 20;
    // a = ⌈std2 · 2^20⌉ computed exactly from the f64 mantissa
    let scaled = std2 * 2f64.powi(20);
    let a = ceil_f64_to_big(scaled);
    (a, b)
}

/// ⌈x⌉ for a positive finite f64, as a BigUint (exact for any magnitude).
fn ceil_f64_to_big(x: f64) -> BigUint {
    assert!(x > 0.0 && x.is_finite());
    let bits = x.to_bits();
    let exp = ((bits >> 52) & 0x7ff) as i64;
    let mant = if exp == 0 { (bits & ((1u64 << 52) - 1)) << 1 } else { (bits & ((1u64 << 52) - 1)) | (1u64 << 52) };
    let e = exp - 1075; // x = mant · 2^e
    if e >= 0 {
        BigUint::from(mant) << (e as usize)
    } else {
        let sh = (-e) as usize;
        if sh >= 64 {
            return BigUint::one();
        }
        let q = mant >> sh;
        let r = mant & ((1u64 << sh) - 1);
        BigUint::from(q + u64::from(r != 0))
    }
}

/// N_Z(0, σ²) for a rational σ² = a/b (CKS20 Algorithm 3, u128 fast path, BigUint fallback).
#[derive(Clone, Debug)]
pub struct CenteredGauss {
    a: BigUint,
    b: BigUint,
    t: BigUint,
    small: Option<(u128, u128, u128)>,
}

impl CenteredGauss {
    /// Width with Gaussian parameter at least `s` (lattice convention exp(−π x²/s²)).
    pub fn from_s(s: f64) -> CenteredGauss {
        let (a, b) = std2_from_s(s);
        Self::from_std2(a, b)
    }
    /// σ² = a/b exactly.
    pub fn from_std2(a: BigUint, b: BigUint) -> CenteredGauss {
        let t = floor_sqrt_plus_one(&a, &b);
        let small = match (a.to_u128(), b.to_u128(), t.to_u128()) {
            // the u128 path needs |Y|·b·t and its square to fit: guarded per sample below
            (Some(a1), Some(b1), Some(t1)) if a1 < (1 << 60) && b1 <= (1 << 20) && t1 < (1 << 30) => Some((a1, b1, t1)),
            _ => None,
        };
        CenteredGauss { a, b, t, small }
    }
    /// The realised Gaussian parameter s = σ·√(2π) (≥ the requested one).
    pub fn s(&self) -> f64 {
        (self.a.to_f64().unwrap() / self.b.to_f64().unwrap() * 2.0 * std::f64::consts::PI).sqrt()
    }
    pub fn std2(&self) -> (BigUint, BigUint) {
        (self.a.clone(), self.b.clone())
    }
    pub fn sample<R: RngCore>(&self, rng: &mut R) -> i128 {
        if let Some((a, b, t)) = self.small {
            loop {
                let y = dlap_u128(rng, t);
                let uy = y.unsigned_abs();
                // γ = (|Y| − σ²/t)²/(2σ²) = (|Y|·b·t − a)² / (2·a·b·t²)
                let lin = uy.checked_mul(b).and_then(|x| x.checked_mul(t));
                let num = lin.and_then(|l| {
                    let d = l.abs_diff(a);
                    d.checked_mul(d)
                });
                let den = 2 * a * b * t * t;
                let acc = match num {
                    Some(n) => bern_exp_neg_u128(rng, n, den),
                    None => {
                        let l = BigUint::from(uy) * BigUint::from(b) * BigUint::from(t);
                        let ab = BigUint::from(a);
                        let d = if l >= ab { l - ab } else { ab - l };
                        bern_exp_neg_big(rng, &(&d * &d), &BigUint::from(den))
                    }
                };
                if acc {
                    return y;
                }
            }
        }
        let t = self.t.to_u128().expect("width too large for the discrete Laplace step");
        let den = BigUint::from(2u32) * &self.a * &self.b * &self.t * &self.t;
        loop {
            let y = dlap_u128(rng, t);
            let l = BigUint::from(y.unsigned_abs()) * &self.b * &self.t;
            let d = if l >= self.a { l - &self.a } else { &self.a - l };
            if bern_exp_neg_big(rng, &(&d * &d), &den) {
                return y;
            }
        }
    }
}

/// N_Z(0, σ²) for very wide σ with σ² = t(t − 1) (so that ⌊σ⌋ + 1 = t and σ²/t = t − 1 are
/// integers): γ = (|Y| − (t − 1))² / (2t(t − 1)). Used for widths ≥ 2^40.
#[derive(Clone, Debug)]
pub struct WideGauss {
    t: u128,
    den: BigUint,
}

impl WideGauss {
    /// σ² = t(t−1) ≥ s²/(2π): t = ⌈√(s²/(2π)·(1 + 2^-30))⌉ + 1.
    pub fn from_s(s: f64) -> WideGauss {
        let std = (s * s / (2.0 * std::f64::consts::PI) * (1.0 + 2f64.powi(-30))).sqrt();
        let t = ceil_f64_to_big(std) + 1u32;
        let t = t.to_u128().expect("width too large (σ ≥ 2^127)");
        assert!(t >= 2);
        let den = BigUint::from(2u32) * BigUint::from(t) * BigUint::from(t - 1);
        WideGauss { t, den }
    }
    pub fn s(&self) -> f64 {
        let t = self.t as f64;
        (t * (t - 1.0) * 2.0 * std::f64::consts::PI).sqrt()
    }
    pub fn t(&self) -> u128 {
        self.t
    }
    pub fn sample<R: RngCore>(&self, rng: &mut R) -> i128 {
        loop {
            let y = dlap_u128(rng, self.t);
            let d = y.unsigned_abs().abs_diff(self.t - 1);
            let num = BigUint::from(d) * BigUint::from(d);
            if bern_exp_neg_big(rng, &num, &self.den) {
                return y;
            }
        }
    }
}

/// N_Z(μ, σ²) with σ² = a/b and a rational centre μ = cn/cd (cd ≥ 1), exactly.
///
/// Generalisation of CKS20 Algorithm 3 (`research/sampler.md` §2): with m the integer nearest
/// to μ and δ = μ − m ∈ [−1/2, 1/2], propose u ← Lap_Z(t) (t = ⌊σ⌋ + 1) and accept m + u with
/// probability exp(−γ(u)), where
///   γ(u) = (u − δ − σ²/t)²/(2σ²) + (|δ| − δ)/t   (u ≥ 0),
///   γ(u) = (u − δ + σ²/t)²/(2σ²) + (|δ| + δ)/t   (u < 0).
/// Then exp(−γ(u) − |u|/t) = exp(−(u − δ)²/(2σ²)) · exp(−σ²/(2t²) − |δ|/t), so the accepted
/// output is exactly N_Z(μ, σ²); γ(u) ≥ 0 always.
#[derive(Clone, Debug)]
pub struct ShiftedGauss {
    a: BigUint,
    b: BigUint,
    t: BigUint,
}

impl ShiftedGauss {
    pub fn from_s(s: f64) -> ShiftedGauss {
        let (a, b) = std2_from_s(s);
        let t = floor_sqrt_plus_one(&a, &b);
        ShiftedGauss { a, b, t }
    }
    pub fn s(&self) -> f64 {
        (self.a.to_f64().unwrap() / self.b.to_f64().unwrap() * 2.0 * std::f64::consts::PI).sqrt()
    }
    /// One sample of N_Z(cn/cd, σ²).
    pub fn sample<R: RngCore>(&self, rng: &mut R, cn: i128, cd: u128) -> i128 {
        assert!(cd >= 1);
        let cdi = i128::try_from(cd).expect("centre denominator too large");
        // m = ⌊μ + 1/2⌋ = ⌊(2cn + cd) / (2cd)⌋, δ = dn/cd with dn = cn − m·cd ∈ [−cd/2, cd/2)
        let m = (2 * cn + cdi).div_euclid(2 * cdi);
        let dn = cn - m * cdi;
        let t = self.t.to_u128().expect("width too large");
        let cdb = BigInt::from(cd);
        let a = BigInt::from_biguint(Sign::Plus, self.a.clone());
        let b = BigInt::from_biguint(Sign::Plus, self.b.clone());
        let tb = BigInt::from(t);
        let dnb = BigInt::from(dn);
        let den = (BigInt::from(2) * &a * &cdb * &cdb * &b * &tb * &tb).to_biguint().unwrap();
        let two_a_cd_b_t = BigInt::from(2) * &a * &cdb * &b * &tb;
        let base = &dnb * &b * &tb; // dn·b·t
        let a_cd = &a * &cdb;
        loop {
            let u = dlap_u128(rng, t);
            let ub = BigInt::from(u);
            let (n1, s2) = if u >= 0 {
                (&ub * &cdb * &b * &tb - &base - &a_cd, BigInt::from(dn.abs() - dn))
            } else {
                (&ub * &cdb * &b * &tb - &base + &a_cd, BigInt::from(dn.abs() + dn))
            };
            let num = (&n1 * &n1 + &s2 * &two_a_cd_b_t).to_biguint().expect("γ ≥ 0");
            if bern_exp_neg_big(rng, &num, &den) {
                return m + u;
            }
        }
    }
}

/// Coset Gaussian D_{r0 + qZ, s} for an integer r0 ∈ [0, q) (lattice convention): returns
/// r0 + q·k with k ← N_Z(−r0/q, σ_k²), σ_k² ≥ (s/q)²/(2π).
pub fn coset_sample<R: RngCore>(rng: &mut R, sg: &ShiftedGauss, r0: u64, q: u64) -> i128 {
    let k = sg.sample(rng, -(r0 as i128), q as u128);
    r0 as i128 + q as i128 * k
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::SeedableRng;
    use rand_chacha::ChaCha20Rng;

    /// Exact pmf of N_Z(μ, σ²) on a window (for the χ² sanity checks).
    fn pmf(mu: f64, var: f64, lo: i64, hi: i64) -> Vec<f64> {
        let w: Vec<f64> = (lo..=hi).map(|x| (-(x as f64 - mu).powi(2) / (2.0 * var)).exp()).collect();
        let z: f64 = w.iter().sum();
        w.iter().map(|x| x / z).collect()
    }

    fn chi2(counts: &[u64], p: &[f64], n: u64) -> (f64, usize) {
        let mut c = 0.0;
        let mut df: usize = 0;
        for (o, q) in counts.iter().zip(p) {
            let e = q * n as f64;
            if e >= 20.0 {
                c += (*o as f64 - e).powi(2) / e;
                df += 1;
            }
        }
        (c, df.saturating_sub(1))
    }

    #[test]
    fn bern_exp_matches_exp() {
        let mut rng = ChaCha20Rng::seed_from_u64(1);
        for (n, d) in [(0u128, 1u128), (1, 3), (1, 1), (7, 3), (25, 4)] {
            let trials = 400_000;
            let hits = (0..trials).filter(|_| bern_exp_neg_u128(&mut rng, n, d)).count() as f64;
            let p = (-(n as f64) / d as f64).exp();
            let sd = (p * (1.0 - p) / trials as f64).sqrt().max(1e-6);
            assert!((hits / trials as f64 - p).abs() < 6.0 * sd, "γ = {n}/{d}: {} vs {p}", hits / trials as f64);
        }
    }

    #[test]
    fn centred_gauss_chi_square() {
        let mut rng = ChaCha20Rng::seed_from_u64(2);
        let g = CenteredGauss::from_std2(BigUint::from(9u32), BigUint::from(4u32)); // σ² = 2.25
        let n = 400_000u64;
        let (lo, hi) = (-12i64, 12i64);
        let mut cnt = vec![0u64; (hi - lo + 1) as usize];
        for _ in 0..n {
            let x = g.sample(&mut rng) as i64;
            assert!((lo..=hi).contains(&x), "far tail sample {x}");
            cnt[(x - lo) as usize] += 1;
        }
        let (c, df) = chi2(&cnt, &pmf(0.0, 2.25, lo, hi), n);
        assert!(c < df as f64 + 6.0 * (2.0 * df as f64).sqrt(), "χ² = {c}, df = {df}");
    }

    #[test]
    fn shifted_gauss_chi_square_rational_centre() {
        let mut rng = ChaCha20Rng::seed_from_u64(3);
        let g = ShiftedGauss { a: BigUint::from(13u32), b: BigUint::from(4u32), t: floor_sqrt_plus_one(&BigUint::from(13u32), &BigUint::from(4u32)) };
        for (cn, cd) in [(1i128, 3u128), (-5, 7), (11, 2), (-1, 1_000_003)] {
            let mu = cn as f64 / cd as f64;
            let n = 300_000u64;
            let (lo, hi) = ((mu - 14.0).floor() as i64, (mu + 14.0).ceil() as i64);
            let mut cnt = vec![0u64; (hi - lo + 1) as usize];
            for _ in 0..n {
                let x = g.sample(&mut rng, cn, cd) as i64;
                cnt[(x - lo) as usize] += 1;
            }
            let (c, df) = chi2(&cnt, &pmf(mu, 13.0 / 4.0, lo, hi), n);
            assert!(c < df as f64 + 6.0 * (2.0 * df as f64).sqrt(), "μ = {mu}: χ² = {c}, df = {df}");
        }
    }

    #[test]
    fn wide_gauss_moments() {
        let mut rng = ChaCha20Rng::seed_from_u64(4);
        for s in [2f64.powi(45), 2f64.powi(113)] {
            let g = WideGauss::from_s(s);
            assert!(g.s() >= s);
            let n = 20_000;
            let std = g.s() / (2.0 * std::f64::consts::PI).sqrt();
            let v: f64 = (0..n).map(|_| (g.sample(&mut rng) as f64 / std).powi(2)).sum::<f64>() / n as f64;
            let m: f64 = (0..n).map(|_| g.sample(&mut rng) as f64 / std).sum::<f64>() / n as f64;
            assert!((v - 1.0).abs() < 0.05, "variance ratio {v}");
            assert!(m.abs() < 0.05, "mean {m}");
        }
    }

    #[test]
    fn coset_sample_lies_in_coset() {
        let mut rng = ChaCha20Rng::seed_from_u64(5);
        let q = crate::field::P;
        let sg = ShiftedGauss::from_s(11.3);
        for r0 in [0u64, 1, q / 2, q - 1, 123456789] {
            for _ in 0..200 {
                let r = coset_sample(&mut rng, &sg, r0, q);
                assert_eq!(r.rem_euclid(q as i128), r0 as i128);
            }
        }
    }

    #[test]
    fn widths_round_up() {
        for s in [1.5, 11.19, 15.83, 165.4, 228.0] {
            assert!(CenteredGauss::from_s(s).s() >= s);
            assert!(ShiftedGauss::from_s(s).s() >= s);
        }
    }
}

#[cfg(test)]
mod bench {
    use super::*;
    use rand::SeedableRng;
    use rand_chacha::ChaCha20Rng;

    /// Throughput of the exact samplers at the widths used by Π_MalOLE (run with --ignored).
    #[test]
    #[ignore]
    fn sampler_throughput() {
        let mut rng = ChaCha20Rng::seed_from_u64(9);
        let p = crate::field::P;
        let n = 200_000;
        let time = |name: &str, f: &mut dyn FnMut() -> i128| {
            let t0 = std::time::Instant::now();
            let mut acc = 0i128;
            for _ in 0..n {
                acc = acc.wrapping_add(f());
            }
            println!("{name}: {:.3} µs/sample (checksum {})", t0.elapsed().as_secs_f64() * 1e6 / n as f64, acc & 1);
        };
        let g1 = CenteredGauss::from_s(16.54);
        time("centred s=16.5 (rho1)", &mut || g1.sample(&mut rng));
        let g2 = CenteredGauss::from_s(228.0);
        time("centred s=228 (rho2, l=19)", &mut || g2.sample(&mut rng));
        let sg = ShiftedGauss::from_s(11.7 * 2f64.sqrt());
        let mut r0 = 12345u64;
        time("coset k (s=16.5, centre -r0/p)", &mut || {
            r0 = r0.wrapping_mul(6364136223846793005).wrapping_add(1) % p;
            sg.sample(&mut rng, -(r0 as i128), p as u128)
        });
        let w1 = WideGauss::from_s(2f64.powi(69));
        time("wide s=2^69 (sigma2)", &mut || w1.sample(&mut rng));
        let w2 = WideGauss::from_s(2f64.powf(113.4));
        time("wide s=2^113.4 (tau1)", &mut || w2.sample(&mut rng));
    }
}
