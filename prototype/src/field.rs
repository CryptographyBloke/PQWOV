//! Goldilocks prime field F_p, p = 2^64 - 2^32 + 1, and its quadratic extension
//! F_{p^2} = F_p[x]/(x^2 - 7). Used by (i) the v0.2 ballot key (q = p), (ii) the Ligero
//! proofs (witness over F_p, challenges over F_{p^2}), (iii) the auditable decision MPC.
//! Spec: spec/pq-wov-spec.md §3 (v0.2), §9.

pub const P: u64 = 0xFFFF_FFFF_0000_0001;
const EPS: u64 = 0xFFFF_FFFF; // 2^32 - 1 = 2^64 mod p

#[derive(Clone, Copy, Debug, PartialEq, Eq, Default, Hash, PartialOrd, Ord, serde::Serialize)]
pub struct Fp(pub u64); // always canonical (< P)

/// Deserialization enforces the canonical form `x < P` (T006 audit A-3): proofs and wire messages
/// are untrusted, and the field arithmetic below assumes reduced inputs. The byte format is the
/// same as the derived implementation (a newtype around `u64`).
impl<'de> serde::Deserialize<'de> for Fp {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        let x = u64::deserialize(d)?;
        if x < P {
            Ok(Fp(x))
        } else {
            Err(serde::de::Error::custom("non-canonical field element"))
        }
    }
}

#[inline]
fn reduce128(x: u128) -> u64 {
    let lo = x as u64;
    let hi = (x >> 64) as u64;
    let hi_hi = hi >> 32;
    let hi_lo = hi & EPS;
    // x = lo + 2^64 hi_lo + 2^96 hi_hi ≡ lo + EPS*hi_lo - hi_hi
    let (mut t0, borrow) = lo.overflowing_sub(hi_hi);
    if borrow {
        t0 = t0.wrapping_sub(EPS); // add p (mod 2^64): -2^32+1 ≡ ... (t0 + p) mod 2^64
    }
    let t1 = hi_lo * EPS;
    let (mut r, carry) = t0.overflowing_add(t1);
    if carry {
        r = r.wrapping_add(EPS);
    }
    if r >= P {
        r - P
    } else {
        r
    }
}

/// Exact uniform sampling of field elements by rejection (T005 audit fix: reducing 64 random
/// bits modulo P is biased — the first 2^32 − 1 residues get twice the weight — which costs a
/// statistical distance of ≈ 2^-32 per element; rejection makes the distribution exactly uniform,
/// with acceptance probability P/2^64 > 1 − 2^-32).
pub trait FieldRng {
    fn fp(&mut self) -> Fp;
    fn fx(&mut self) -> Fx;
}
impl<R: rand::RngCore + ?Sized> FieldRng for R {
    fn fp(&mut self) -> Fp {
        loop {
            let x = self.next_u64();
            if x < P {
                return Fp(x);
            }
        }
    }
    fn fx(&mut self) -> Fx {
        Fx::from_fn(|_| self.fp())
    }
}

impl Fp {
    pub const ZERO: Fp = Fp(0);
    pub const ONE: Fp = Fp(1);
    #[inline]
    pub fn new(x: u64) -> Fp {
        Fp(if x >= P { x - P } else { x })
    }
    pub fn from_i64(x: i64) -> Fp {
        if x >= 0 {
            Fp::new(x as u64)
        } else {
            -Fp::new(x.unsigned_abs())
        }
    }
    pub fn from_u128(x: u128) -> Fp {
        Fp(reduce128(x))
    }
    #[inline]
    pub fn add(self, o: Fp) -> Fp {
        let (s, c) = self.0.overflowing_add(o.0);
        let mut s = s;
        if c {
            s = s.wrapping_add(EPS);
        }
        Fp::new(s)
    }
    #[inline]
    pub fn sub(self, o: Fp) -> Fp {
        let (s, b) = self.0.overflowing_sub(o.0);
        Fp(if b { s.wrapping_add(P) } else { s })
    }
    #[inline]
    pub fn mul(self, o: Fp) -> Fp {
        Fp(reduce128((self.0 as u128) * (o.0 as u128)))
    }
    pub fn pow(self, mut e: u64) -> Fp {
        let mut b = self;
        let mut r = Fp::ONE;
        while e > 0 {
            if e & 1 == 1 {
                r = r.mul(b);
            }
            b = b.mul(b);
            e >>= 1;
        }
        r
    }
    pub fn inv(self) -> Fp {
        assert!(self.0 != 0, "inverse of zero");
        self.pow(P - 2)
    }
    /// Signed (centered) representative in (-p/2, p/2].
    pub fn centered(self) -> i128 {
        if self.0 > P / 2 {
            self.0 as i128 - P as i128
        } else {
            self.0 as i128
        }
    }
    /// Multiplicative generator of F_p^*.
    pub fn generator() -> Fp {
        Fp(7)
    }
    /// Primitive 2^k-th root of unity (k <= 32).
    pub fn root_of_unity(k: u32) -> Fp {
        assert!(k <= 32);
        Fp::generator().pow((P - 1) >> k)
    }
}

impl std::ops::Add for Fp {
    type Output = Fp;
    fn add(self, o: Fp) -> Fp {
        Fp::add(self, o)
    }
}
impl std::ops::Sub for Fp {
    type Output = Fp;
    fn sub(self, o: Fp) -> Fp {
        Fp::sub(self, o)
    }
}
impl std::ops::Mul for Fp {
    type Output = Fp;
    fn mul(self, o: Fp) -> Fp {
        Fp::mul(self, o)
    }
}
impl std::ops::Neg for Fp {
    type Output = Fp;
    fn neg(self) -> Fp {
        Fp::ZERO.sub(self)
    }
}
impl std::ops::AddAssign for Fp {
    fn add_assign(&mut self, o: Fp) {
        *self = *self + o;
    }
}
impl std::ops::SubAssign for Fp {
    fn sub_assign(&mut self, o: Fp) {
        *self = *self - o;
    }
}
impl std::iter::Sum for Fp {
    fn sum<I: Iterator<Item = Fp>>(it: I) -> Fp {
        it.fold(Fp::ZERO, |a, b| a + b)
    }
}

/// Quadratic extension element a + b·x with x^2 = 7.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Fp2(pub Fp, pub Fp);

const W: Fp = Fp(7);

impl Fp2 {
    pub const ZERO: Fp2 = Fp2(Fp::ZERO, Fp::ZERO);
    pub const ONE: Fp2 = Fp2(Fp::ONE, Fp::ZERO);
    pub fn from_base(a: Fp) -> Fp2 {
        Fp2(a, Fp::ZERO)
    }
    pub fn add(self, o: Fp2) -> Fp2 {
        Fp2(self.0 + o.0, self.1 + o.1)
    }
    pub fn sub(self, o: Fp2) -> Fp2 {
        Fp2(self.0 - o.0, self.1 - o.1)
    }
    pub fn mul(self, o: Fp2) -> Fp2 {
        Fp2(self.0 * o.0 + W * self.1 * o.1, self.0 * o.1 + self.1 * o.0)
    }
    pub fn mul_base(self, s: Fp) -> Fp2 {
        Fp2(self.0 * s, self.1 * s)
    }
    pub fn inv(self) -> Fp2 {
        // (a + bx)^{-1} = (a - bx) / (a^2 - 7 b^2)
        let n = self.0 * self.0 - W * self.1 * self.1;
        let ni = n.inv();
        Fp2(self.0 * ni, -(self.1 * ni))
    }
    pub fn is_zero(self) -> bool {
        self.0 == Fp::ZERO && self.1 == Fp::ZERO
    }
}

impl std::ops::Add for Fp2 {
    type Output = Fp2;
    fn add(self, o: Fp2) -> Fp2 {
        Fp2::add(self, o)
    }
}
impl std::ops::Sub for Fp2 {
    type Output = Fp2;
    fn sub(self, o: Fp2) -> Fp2 {
        Fp2::sub(self, o)
    }
}
impl std::ops::Mul for Fp2 {
    type Output = Fp2;
    fn mul(self, o: Fp2) -> Fp2 {
        Fp2::mul(self, o)
    }
}
impl std::ops::Neg for Fp2 {
    type Output = Fp2;
    fn neg(self) -> Fp2 {
        Fp2::ZERO - self
    }
}
impl std::ops::AddAssign for Fp2 {
    fn add_assign(&mut self, o: Fp2) {
        *self = *self + o;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::{Rng, SeedableRng};
    use rand_chacha::ChaCha20Rng;

    /// T006 audit A-3: deserialization accepts exactly the canonical representatives.
    #[test]
    fn fp_deserialize_rejects_noncanonical() {
        for x in [0u64, 1, P - 1] {
            let b = bincode::serialize(&x).unwrap();
            assert_eq!(bincode::deserialize::<Fp>(&b).unwrap(), Fp(x));
        }
        for x in [P, P + 1, u64::MAX] {
            let b = bincode::serialize(&x).unwrap();
            assert!(bincode::deserialize::<Fp>(&b).is_err(), "accepted {x}");
        }
        // the byte format is unchanged: a serialized Fp is its u64
        assert_eq!(bincode::serialize(&Fp(12345)).unwrap(), bincode::serialize(&12345u64).unwrap());
    }

    fn naive_mul(a: u64, b: u64) -> u64 {
        ((a as u128 * b as u128) % (P as u128)) as u64
    }

    #[test]
    fn field_ops_match_bigint() {
        let mut rng = ChaCha20Rng::seed_from_u64(1);
        for _ in 0..20000 {
            let a = rng.gen_range(0..P);
            let b = rng.gen_range(0..P);
            assert_eq!((Fp(a) * Fp(b)).0, naive_mul(a, b));
            assert_eq!((Fp(a) + Fp(b)).0, ((a as u128 + b as u128) % P as u128) as u64);
            assert_eq!((Fp(a) - Fp(b)).0, ((a as u128 + P as u128 - b as u128) % P as u128) as u64);
        }
        // edge cases
        for &a in &[0u64, 1, P - 1, P - 2, 1 << 32, (1 << 32) - 1, 1 << 63] {
            for &b in &[0u64, 1, P - 1, P - 2, 1 << 32, (1 << 32) - 1, 1 << 63] {
                assert_eq!((Fp(a) * Fp(b)).0, naive_mul(a, b));
            }
        }
        let x = Fp(123456789);
        assert_eq!(x * x.inv(), Fp::ONE);
        // roots of unity
        let w = Fp::root_of_unity(12);
        assert_eq!(w.pow(1 << 12), Fp::ONE);
        assert_ne!(w.pow(1 << 11), Fp::ONE);
        // extension
        let e = Fp2(Fp(5), Fp(9));
        assert_eq!(e * e.inv(), Fp2::ONE);
    }
}

/// Cubic extension element a0 + a1 x + a2 x^2 with x^3 = 7 (7 generates F_p^*, hence is a
/// non-cube; p ≡ 1 mod 3 so x^3 - 7 is irreducible). |F_{p^3}| ≈ 2^192: used for all
/// Fiat–Shamir challenges (Ligero tests, sacrifice checks).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Fp3(pub Fp, pub Fp, pub Fp);

impl Fp3 {
    pub const ZERO: Fp3 = Fp3(Fp::ZERO, Fp::ZERO, Fp::ZERO);
    pub const ONE: Fp3 = Fp3(Fp::ONE, Fp::ZERO, Fp::ZERO);
    pub fn from_base(a: Fp) -> Fp3 {
        Fp3(a, Fp::ZERO, Fp::ZERO)
    }
    pub fn add(self, o: Fp3) -> Fp3 {
        Fp3(self.0 + o.0, self.1 + o.1, self.2 + o.2)
    }
    pub fn sub(self, o: Fp3) -> Fp3 {
        Fp3(self.0 - o.0, self.1 - o.1, self.2 - o.2)
    }
    pub fn mul(self, o: Fp3) -> Fp3 {
        let (a0, a1, a2) = (self.0, self.1, self.2);
        let (b0, b1, b2) = (o.0, o.1, o.2);
        Fp3(
            a0 * b0 + W * (a1 * b2 + a2 * b1),
            a0 * b1 + a1 * b0 + W * (a2 * b2),
            a0 * b2 + a1 * b1 + a2 * b0,
        )
    }
    pub fn mul_base(self, s: Fp) -> Fp3 {
        Fp3(self.0 * s, self.1 * s, self.2 * s)
    }
    pub fn is_zero(self) -> bool {
        self.0 == Fp::ZERO && self.1 == Fp::ZERO && self.2 == Fp::ZERO
    }
    /// Exponentiation by a 192-bit exponent given as little-endian u64 limbs.
    pub fn pow_limbs(self, e: &[u64]) -> Fp3 {
        let mut r = Fp3::ONE;
        for limb in e.iter().rev() {
            for bit in (0..64).rev() {
                r = r.mul(r);
                if (limb >> bit) & 1 == 1 {
                    r = r.mul(self);
                }
            }
        }
        r
    }
    pub fn inv(self) -> Fp3 {
        // exponent p^3 - 2
        let p = P as u128;
        let p2: u128 = p * p; // < 2^128
        // p^3 = p2 * p as 192-bit: split
        let lo = (p2 & 0xFFFF_FFFF_FFFF_FFFF) * p;
        let hi = (p2 >> 64) * p;
        let mut l0 = lo as u64;
        let mut l1 = ((lo >> 64) + (hi & 0xFFFF_FFFF_FFFF_FFFF)) as u64;
        let carry = (((lo >> 64) + (hi & 0xFFFF_FFFF_FFFF_FFFF)) >> 64) as u64;
        let mut l2 = ((hi >> 64) as u64) + carry;
        // subtract 2
        let (n0, b0) = l0.overflowing_sub(2);
        l0 = n0;
        if b0 {
            let (n1, b1) = l1.overflowing_sub(1);
            l1 = n1;
            if b1 {
                l2 -= 1;
            }
        }
        self.pow_limbs(&[l0, l1, l2])
    }
}

impl std::ops::Add for Fp3 {
    type Output = Fp3;
    fn add(self, o: Fp3) -> Fp3 {
        Fp3::add(self, o)
    }
}
impl std::ops::Sub for Fp3 {
    type Output = Fp3;
    fn sub(self, o: Fp3) -> Fp3 {
        Fp3::sub(self, o)
    }
}
impl std::ops::Mul for Fp3 {
    type Output = Fp3;
    fn mul(self, o: Fp3) -> Fp3 {
        Fp3::mul(self, o)
    }
}
impl std::ops::Neg for Fp3 {
    type Output = Fp3;
    fn neg(self) -> Fp3 {
        Fp3::ZERO - self
    }
}
impl std::ops::AddAssign for Fp3 {
    fn add_assign(&mut self, o: Fp3) {
        *self = *self + o;
    }
}

#[cfg(test)]
mod tests3 {
    use super::*;
    #[test]
    fn cubic_extension_inverse() {
        let e = Fp3(Fp(5), Fp(9), Fp(11));
        assert_eq!(e * e.inv(), Fp3::ONE);
        let f = Fp3(Fp(123), Fp::ZERO, Fp(P - 1));
        assert_eq!(f * f.inv(), Fp3::ONE);
    }
}

// ===================================================================== generic extension F_{p^D}
/// Extension degree used for challenges and the decision MPC (T003 default 5; feature `ext3` → 3).
#[cfg(feature = "ext3")]
pub const EXT: usize = 3;
#[cfg(not(feature = "ext3"))]
pub const EXT: usize = 5;

/// `F_{p^D} = F_p[x]/(x^D − 7)`, `D = EXT ∈ {3, 4, 5}`. 7 generates `F_p^*`, so it is neither a cube,
/// a square nor a fifth power; since `D | p − 1` and (for D = 4) 7 is a non-square with p ≡ 1 mod 4,
/// `x^D − 7` is irreducible (Capelli). |F_{p^5}| ≈ 2^320.
#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Fx(pub [Fp; EXT]);

impl Default for Fx {
    fn default() -> Fx {
        Fx::ZERO
    }
}

impl Fx {
    pub const ZERO: Fx = Fx([Fp::ZERO; EXT]);
    pub const ONE: Fx = {
        let mut a = [Fp::ZERO; EXT];
        a[0] = Fp::ONE;
        Fx(a)
    };
    pub fn from_base(a: Fp) -> Fx {
        let mut r = Fx::ZERO;
        r.0[0] = a;
        r
    }
    pub fn from_fn<F: FnMut(usize) -> Fp>(f: F) -> Fx {
        Fx(std::array::from_fn(f))
    }
    pub fn add(self, o: Fx) -> Fx {
        Fx(std::array::from_fn(|i| self.0[i] + o.0[i]))
    }
    pub fn sub(self, o: Fx) -> Fx {
        Fx(std::array::from_fn(|i| self.0[i] - o.0[i]))
    }
    pub fn mul(self, o: Fx) -> Fx {
        let mut lo = [Fp::ZERO; EXT];
        let mut hi = [Fp::ZERO; EXT];
        for i in 0..EXT {
            for j in 0..EXT {
                let t = self.0[i] * o.0[j];
                if i + j < EXT {
                    lo[i + j] += t;
                } else {
                    hi[i + j - EXT] += t;
                }
            }
        }
        Fx(std::array::from_fn(|i| lo[i] + W * hi[i]))
    }
    pub fn mul_base(self, s: Fp) -> Fx {
        Fx(std::array::from_fn(|i| self.0[i] * s))
    }
    pub fn is_zero(self) -> bool {
        self.0.iter().all(|x| *x == Fp::ZERO)
    }
    /// Frobenius `a ↦ a^{p^j}`: `x^{p} = ω x` with `ω = 7^{(p−1)/D}`.
    pub fn frobenius(self, j: u32) -> Fx {
        let w = W.pow((P - 1) / EXT as u64); // ω = 7^{(p−1)/D}, a primitive D-th root of unity
        // x^{p^j} = ω^{(p^j − 1)/(p − 1)} x  and (p^j − 1)/(p − 1) ≡ j (mod D) since p ≡ 1 (mod D)
        let wj = w.pow(j as u64);
        let mut out = Fx::ZERO;
        let mut f = Fp::ONE;
        for i in 0..EXT {
            out.0[i] = self.0[i] * f;
            f = f * wj;
        }
        out
    }
    /// Inverse via the norm: `a^{-1} = (Π_{j=1}^{D−1} φ^j(a)) / N(a)`, `N(a) ∈ F_p`.
    pub fn inv(self) -> Fx {
        assert!(!self.is_zero(), "inverse of zero");
        let mut prod = Fx::ONE;
        for j in 1..EXT as u32 {
            prod = prod.mul(self.frobenius(j));
        }
        let norm = self.mul(prod);
        debug_assert!(norm.0[1..].iter().all(|x| *x == Fp::ZERO), "norm not in base field");
        prod.mul_base(norm.0[0].inv())
    }
    pub fn to_bytes(self) -> Vec<u8> {
        self.0.iter().flat_map(|x| x.0.to_le_bytes()).collect()
    }
}

impl std::ops::Add for Fx {
    type Output = Fx;
    fn add(self, o: Fx) -> Fx {
        Fx::add(self, o)
    }
}
impl std::ops::Sub for Fx {
    type Output = Fx;
    fn sub(self, o: Fx) -> Fx {
        Fx::sub(self, o)
    }
}
impl std::ops::Mul for Fx {
    type Output = Fx;
    fn mul(self, o: Fx) -> Fx {
        Fx::mul(self, o)
    }
}
impl std::ops::Neg for Fx {
    type Output = Fx;
    fn neg(self) -> Fx {
        Fx::ZERO - self
    }
}
impl std::ops::AddAssign for Fx {
    fn add_assign(&mut self, o: Fx) {
        *self = *self + o;
    }
}
impl std::ops::SubAssign for Fx {
    fn sub_assign(&mut self, o: Fx) {
        *self = *self - o;
    }
}

#[cfg(test)]
mod tests_x {
    use super::*;
    use rand::SeedableRng;
    use rand_chacha::ChaCha20Rng;
    #[test]
    fn generic_extension_field_axioms() {
        let mut rng = ChaCha20Rng::seed_from_u64(77);
        let rnd = |rng: &mut ChaCha20Rng| Fx::from_fn(|_| rng.fp());
        for _ in 0..200 {
            let (a, b, c) = (rnd(&mut rng), rnd(&mut rng), rnd(&mut rng));
            assert_eq!(a * (b + c), a * b + a * c);
            assert_eq!((a * b) * c, a * (b * c));
            assert_eq!(a * b, b * a);
            if !a.is_zero() {
                assert_eq!(a * a.inv(), Fx::ONE);
            }
            // Frobenius is a ring homomorphism and φ^D = id
            assert_eq!((a * b).frobenius(1), a.frobenius(1) * b.frobenius(1));
            assert_eq!(a.frobenius(EXT as u32), a);
        }
        // x^D = 7
        let mut x = Fx::ZERO;
        x.0[1] = Fp::ONE;
        let mut xd = Fx::ONE;
        for _ in 0..EXT {
            xd = xd * x;
        }
        assert_eq!(xd, Fx::from_base(Fp(7)));
        // irreducibility sanity: the only base-field roots of unity of order dividing D... x^D − 7
        // has no root in F_p (7 is not a D-th power): 7^((p−1)/D) != 1
        assert_ne!(Fp(7).pow((P - 1) / EXT as u64), Fp::ONE);
    }
}
