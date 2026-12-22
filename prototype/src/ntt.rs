//! Radix-2 NTT over Goldilocks, coset evaluation/interpolation (for Reed–Solomon encoding in
//! Ligero) and negacyclic polynomial multiplication in F_p[X]/(X^N+1) (v0.2 ballot key).

use crate::field::{Fp, Fp2};

fn bit_reverse<T>(a: &mut [T]) {
    let n = a.len();
    let mut j = 0usize;
    for i in 1..n {
        let mut bit = n >> 1;
        while j & bit != 0 {
            j ^= bit;
            bit >>= 1;
        }
        j |= bit;
        if i < j {
            a.swap(i, j);
        }
    }
}

/// In-place forward NTT: a[i] <- sum_j a[j] w^{ij}, w a primitive n-th root (n power of 2).
pub fn ntt(a: &mut [Fp]) {
    let n = a.len();
    assert!(n.is_power_of_two());
    if n == 1 {
        return;
    }
    let logn = n.trailing_zeros();
    bit_reverse(a);
    let mut len = 2;
    let mut lg = 1;
    while len <= n {
        let w = Fp::root_of_unity(lg);
        let half = len / 2;
        // precompute twiddles for this stage
        let mut tw = Vec::with_capacity(half);
        let mut t = Fp::ONE;
        for _ in 0..half {
            tw.push(t);
            t = t * w;
        }
        for start in (0..n).step_by(len) {
            for k in 0..half {
                let u = a[start + k];
                let v = a[start + k + half] * tw[k];
                a[start + k] = u + v;
                a[start + k + half] = u - v;
            }
        }
        len <<= 1;
        lg += 1;
    }
    let _ = logn;
}

/// In-place inverse NTT.
pub fn intt(a: &mut [Fp]) {
    let n = a.len();
    if n == 1 {
        return;
    }
    ntt(a);
    a[1..].reverse();
    let ninv = Fp::new(n as u64).inv();
    for x in a.iter_mut() {
        *x = *x * ninv;
    }
}

/// Evaluate polynomial (coefficients `coef`, len <= n) on the coset g·<w_n>: out[i] = p(g w^i).
pub fn coset_eval(coef: &[Fp], n: usize, g: Fp) -> Vec<Fp> {
    assert!(coef.len() <= n);
    let mut a = vec![Fp::ZERO; n];
    let mut gp = Fp::ONE;
    for (i, c) in coef.iter().enumerate() {
        a[i] = *c * gp;
        gp = gp * g;
    }
    ntt(&mut a);
    a
}

/// Interpolate from evaluations on the coset g·<w_n> back to coefficients.
pub fn coset_interp(evals: &[Fp], g: Fp) -> Vec<Fp> {
    let mut a = evals.to_vec();
    intt(&mut a);
    let ginv = g.inv();
    let mut gp = Fp::ONE;
    for x in a.iter_mut() {
        *x = *x * gp;
        gp = gp * ginv;
    }
    a
}

/// Same for extension-field vectors (componentwise, since the transform is F_p-linear).
pub fn coset_eval2(coef: &[Fp2], n: usize, g: Fp) -> Vec<Fp2> {
    let a: Vec<Fp> = coef.iter().map(|x| x.0).collect();
    let b: Vec<Fp> = coef.iter().map(|x| x.1).collect();
    let ea = coset_eval(&a, n, g);
    let eb = coset_eval(&b, n, g);
    ea.into_iter().zip(eb).map(|(x, y)| Fp2(x, y)).collect()
}

pub fn coset_interp2(evals: &[Fp2], g: Fp) -> Vec<Fp2> {
    let a: Vec<Fp> = evals.iter().map(|x| x.0).collect();
    let b: Vec<Fp> = evals.iter().map(|x| x.1).collect();
    let ca = coset_interp(&a, g);
    let cb = coset_interp(&b, g);
    ca.into_iter().zip(cb).map(|(x, y)| Fp2(x, y)).collect()
}

/// Evaluate an extension-field polynomial at a point (Horner).
pub fn eval_poly2(coef: &[Fp2], x: Fp) -> Fp2 {
    let mut acc = Fp2::ZERO;
    for c in coef.iter().rev() {
        acc = acc.mul_base(x) + *c;
    }
    acc
}

/// Negacyclic multiplication in F_p[X]/(X^N + 1) via the psi-twisted NTT.
pub struct NegacyclicNtt {
    pub n: usize,
    psi_pows: Vec<Fp>,
    psi_inv_pows: Vec<Fp>,
}

impl NegacyclicNtt {
    pub fn new(n: usize) -> Self {
        assert!(n.is_power_of_two());
        let k = n.trailing_zeros() + 1;
        let psi = Fp::root_of_unity(k); // primitive 2N-th root
        let psi_inv = psi.inv();
        let mut psi_pows = Vec::with_capacity(n);
        let mut psi_inv_pows = Vec::with_capacity(n);
        let (mut a, mut b) = (Fp::ONE, Fp::ONE);
        for _ in 0..n {
            psi_pows.push(a);
            psi_inv_pows.push(b);
            a = a * psi;
            b = b * psi_inv;
        }
        NegacyclicNtt { n, psi_pows, psi_inv_pows }
    }
    pub fn forward(&self, a: &[Fp]) -> Vec<Fp> {
        let mut v: Vec<Fp> = a.iter().zip(&self.psi_pows).map(|(x, p)| *x * *p).collect();
        ntt(&mut v);
        v
    }
    pub fn inverse(&self, a: &[Fp]) -> Vec<Fp> {
        let mut v = a.to_vec();
        intt(&mut v);
        v.iter().zip(&self.psi_inv_pows).map(|(x, p)| *x * *p).collect()
    }
    pub fn mul(&self, a: &[Fp], b: &[Fp]) -> Vec<Fp> {
        let fa = self.forward(a);
        let fb = self.forward(b);
        let prod: Vec<Fp> = fa.iter().zip(&fb).map(|(x, y)| *x * *y).collect();
        self.inverse(&prod)
    }
}

/// Coefficient i of the negacyclic product a*b, computed directly in O(N).
pub fn negacyclic_coeff(a: &[Fp], b: &[Fp], i: usize) -> Fp {
    let n = a.len();
    let mut acc = Fp::ZERO;
    for k in 0..n {
        if k <= i {
            acc += a[i - k] * b[k];
        } else {
            acc -= a[n + i - k] * b[k];
        }
    }
    acc
}

/// For a public polynomial `a` and a vector `r` (length N), compute v = r^T M_a where M_a is the
/// negacyclic multiplication matrix (row t = coefficient t of a*s as a linear form in s):
/// v_u = sum_t r_t * M_a[t][u].  Uses one negacyclic product with the "reversed" a.
pub fn negacyclic_transpose_apply(nt: &NegacyclicNtt, a: &[Fp], r: &[Fp]) -> Vec<Fp> {
    // M_a[t][u] = a_{t-u} if t >= u, -a_{N+t-u} otherwise.
    // v_u = sum_t r_t M_a[t][u] = coefficient u of (r * a~) where a~(X) = a(X^{-1}) in the ring:
    // a~_0 = a_0, a~_k = -a_{N-k}.
    let n = a.len();
    let mut at = vec![Fp::ZERO; n];
    at[0] = a[0];
    for k in 1..n {
        at[k] = -a[n - k];
    }
    nt.mul(r, &at)
}

#[cfg(test)]
mod tests {
    use crate::field::FieldRng;
    use super::*;
    use rand::SeedableRng;
    use rand_chacha::ChaCha20Rng;

    fn rnd(rng: &mut ChaCha20Rng, n: usize) -> Vec<Fp> {
        (0..n).map(|_| rng.fp()).collect()
    }

    #[test]
    fn ntt_roundtrip_and_negacyclic() {
        let mut rng = ChaCha20Rng::seed_from_u64(2);
        for &n in &[1usize, 2, 8, 64, 1024] {
            let a = rnd(&mut rng, n);
            let mut b = a.clone();
            ntt(&mut b);
            intt(&mut b);
            assert_eq!(a, b);
        }
        // coset eval / interp
        let c = rnd(&mut rng, 100);
        let g = Fp::generator();
        let e = coset_eval(&c, 256, g);
        let back = coset_interp(&e, g);
        assert_eq!(&back[..100], &c[..]);
        assert!(back[100..].iter().all(|x| *x == Fp::ZERO));
        // direct evaluation check
        let w = Fp::root_of_unity(8);
        let x = g * w.pow(5);
        let direct: Fp = c.iter().enumerate().map(|(i, ci)| *ci * x.pow(i as u64)).sum();
        assert_eq!(direct, e[5]);
        // negacyclic
        let n = 64;
        let nt = NegacyclicNtt::new(n);
        let a = rnd(&mut rng, n);
        let s = rnd(&mut rng, n);
        let prod = nt.mul(&a, &s);
        for i in 0..n {
            assert_eq!(prod[i], negacyclic_coeff(&a, &s, i));
        }
        // transpose apply: r^T (M_a s) == (r^T M_a) s
        let r = rnd(&mut rng, n);
        let v = negacyclic_transpose_apply(&nt, &a, &r);
        let lhs: Fp = r.iter().zip(&prod).map(|(x, y)| *x * *y).sum();
        let rhs: Fp = v.iter().zip(&s).map(|(x, y)| *x * *y).sum();
        assert_eq!(lhs, rhs);
    }
}

use crate::field::Fp3;

pub fn coset_eval3(coef: &[Fp3], n: usize, g: Fp) -> Vec<Fp3> {
    let a: Vec<Fp> = coef.iter().map(|x| x.0).collect();
    let b: Vec<Fp> = coef.iter().map(|x| x.1).collect();
    let c: Vec<Fp> = coef.iter().map(|x| x.2).collect();
    let (ea, eb, ec) = (coset_eval(&a, n, g), coset_eval(&b, n, g), coset_eval(&c, n, g));
    (0..n).map(|i| Fp3(ea[i], eb[i], ec[i])).collect()
}

pub fn coset_interp3(evals: &[Fp3], g: Fp) -> Vec<Fp3> {
    let a: Vec<Fp> = evals.iter().map(|x| x.0).collect();
    let b: Vec<Fp> = evals.iter().map(|x| x.1).collect();
    let c: Vec<Fp> = evals.iter().map(|x| x.2).collect();
    let (ca, cb, cc) = (coset_interp(&a, g), coset_interp(&b, g), coset_interp(&c, g));
    (0..ca.len()).map(|i| Fp3(ca[i], cb[i], cc[i])).collect()
}

pub fn eval_poly3(coef: &[Fp3], x: Fp) -> Fp3 {
    let mut acc = Fp3::ZERO;
    for c in coef.iter().rev() {
        acc = acc.mul_base(x) + *c;
    }
    acc
}

/// Interpolate (values on H_ell in natural order) -> coefficients, componentwise.
pub fn interp_subgroup3(vals: &[Fp3]) -> Vec<Fp3> {
    let mut a: Vec<Fp> = vals.iter().map(|x| x.0).collect();
    let mut b: Vec<Fp> = vals.iter().map(|x| x.1).collect();
    let mut c: Vec<Fp> = vals.iter().map(|x| x.2).collect();
    intt(&mut a);
    intt(&mut b);
    intt(&mut c);
    (0..a.len()).map(|i| Fp3(a[i], b[i], c[i])).collect()
}

/// F_{p^3}-vector version of `negacyclic_transpose_apply` (componentwise, F_p-linear).
pub fn negacyclic_transpose_apply3(nt: &NegacyclicNtt, a: &[Fp], r: &[Fp3]) -> Vec<Fp3> {
    let c0: Vec<Fp> = r.iter().map(|x| x.0).collect();
    let c1: Vec<Fp> = r.iter().map(|x| x.1).collect();
    let c2: Vec<Fp> = r.iter().map(|x| x.2).collect();
    let v0 = negacyclic_transpose_apply(nt, a, &c0);
    let v1 = negacyclic_transpose_apply(nt, a, &c1);
    let v2 = negacyclic_transpose_apply(nt, a, &c2);
    (0..v0.len()).map(|i| Fp3(v0[i], v1[i], v2[i])).collect()
}

// ---------------------------------------------------------------- generic F_{p^D} helpers (T003)
use crate::field::{Fx, EXT};

fn split_x(v: &[Fx]) -> Vec<Vec<Fp>> {
    (0..EXT).map(|c| v.iter().map(|x| x.0[c]).collect()).collect()
}
fn join_x(parts: &[Vec<Fp>]) -> Vec<Fx> {
    let len = parts[0].len();
    (0..len).map(|i| Fx::from_fn(|c| parts[c][i])).collect()
}

pub fn coset_eval_x(coef: &[Fx], n: usize, g: Fp) -> Vec<Fx> {
    let parts: Vec<Vec<Fp>> = split_x(coef).iter().map(|p| coset_eval(p, n, g)).collect();
    join_x(&parts)
}

pub fn coset_interp_x(evals: &[Fx], g: Fp) -> Vec<Fx> {
    let parts: Vec<Vec<Fp>> = split_x(evals).iter().map(|p| coset_interp(p, g)).collect();
    join_x(&parts)
}

pub fn eval_poly_x(coef: &[Fx], x: Fp) -> Fx {
    let mut acc = Fx::ZERO;
    for c in coef.iter().rev() {
        acc = acc.mul_base(x) + *c;
    }
    acc
}

/// Interpolate (values on H_ell in natural order) -> coefficients, componentwise.
pub fn interp_subgroup_x(vals: &[Fx]) -> Vec<Fx> {
    let mut parts = split_x(vals);
    for p in parts.iter_mut() {
        intt(p);
    }
    join_x(&parts)
}

/// `F_{p^D}`-vector version of `negacyclic_transpose_apply` (componentwise, F_p-linear).
pub fn negacyclic_transpose_apply_x(nt: &NegacyclicNtt, a: &[Fp], r: &[Fx]) -> Vec<Fx> {
    let parts: Vec<Vec<Fp>> = split_x(r).iter().map(|c| negacyclic_transpose_apply(nt, a, c)).collect();
    join_x(&parts)
}
