//! Negacyclic polynomial ring Z_{2^64}[X]/(X^N + 1) with wrapping u64 arithmetic.
//! Spec: spec/pq-wov-spec.md §3.1. Lean counterpart: lean/PQWOV/Phase.lean (ring identities).

use rand::Rng;

pub type Poly = Vec<u64>;

pub fn zero(n: usize) -> Poly {
    vec![0u64; n]
}

pub fn add(a: &[u64], b: &[u64]) -> Poly {
    a.iter().zip(b).map(|(x, y)| x.wrapping_add(*y)).collect()
}

pub fn sub(a: &[u64], b: &[u64]) -> Poly {
    a.iter().zip(b).map(|(x, y)| x.wrapping_sub(*y)).collect()
}

pub fn add_assign(a: &mut [u64], b: &[u64]) {
    for (x, y) in a.iter_mut().zip(b) {
        *x = x.wrapping_add(*y);
    }
}

/// Full (non-reduced) product of two length-n vectors, result length 2n-1, by Karatsuba.
fn karatsuba(a: &[u64], b: &[u64], out: &mut [u64]) {
    let n = a.len();
    debug_assert_eq!(n, b.len());
    if n <= 32 {
        for o in out.iter_mut().take(2 * n - 1) {
            *o = 0;
        }
        for i in 0..n {
            let ai = a[i];
            if ai == 0 {
                continue;
            }
            for j in 0..n {
                out[i + j] = out[i + j].wrapping_add(ai.wrapping_mul(b[j]));
            }
        }
        return;
    }
    let h = n / 2;
    let (a0, a1) = a.split_at(h);
    let (b0, b1) = b.split_at(h);
    let mut z0 = vec![0u64; 2 * h - 1];
    let mut z2 = vec![0u64; 2 * h - 1];
    karatsuba(a0, b0, &mut z0);
    karatsuba(a1, b1, &mut z2);
    let sa: Vec<u64> = a0.iter().zip(a1).map(|(x, y)| x.wrapping_add(*y)).collect();
    let sb: Vec<u64> = b0.iter().zip(b1).map(|(x, y)| x.wrapping_add(*y)).collect();
    let mut z1 = vec![0u64; 2 * h - 1];
    karatsuba(&sa, &sb, &mut z1);
    for i in 0..2 * h - 1 {
        z1[i] = z1[i].wrapping_sub(z0[i]).wrapping_sub(z2[i]);
    }
    for o in out.iter_mut().take(2 * n - 1) {
        *o = 0;
    }
    for i in 0..2 * h - 1 {
        out[i] = out[i].wrapping_add(z0[i]);
        out[i + h] = out[i + h].wrapping_add(z1[i]);
        out[i + 2 * h] = out[i + 2 * h].wrapping_add(z2[i]);
    }
}

/// Negacyclic product in Z_{2^64}[X]/(X^N+1) (N a power of two).
pub fn mul(a: &[u64], b: &[u64]) -> Poly {
    let n = a.len();
    let mut full = vec![0u64; 2 * n - 1];
    karatsuba(a, b, &mut full);
    let mut r = vec![0u64; n];
    for i in 0..n {
        r[i] = full[i];
    }
    for i in n..2 * n - 1 {
        r[i - n] = r[i - n].wrapping_sub(full[i]);
    }
    r
}

/// Coefficient `i` of the negacyclic product `a * b` in O(N) (used for phase shares of a few limbs).
pub fn mul_coeff(a: &[u64], b: &[u64], i: usize) -> u64 {
    let n = a.len();
    let mut acc = 0u64;
    for k in 0..n {
        if k <= i {
            acc = acc.wrapping_add(a[i - k].wrapping_mul(b[k]));
        } else {
            acc = acc.wrapping_sub(a[n + i - k].wrapping_mul(b[k]));
        }
    }
    acc
}

/// Signed (centered) interpretation of a u64 residue mod 2^64.
#[inline]
pub fn centered(x: u64) -> i64 {
    x as i64
}

pub fn from_i64(x: i64) -> u64 {
    x as u64
}

/// Uniform polynomial.
pub fn sample_uniform<R: Rng>(rng: &mut R, n: usize) -> Poly {
    (0..n).map(|_| rng.gen::<u64>()).collect()
}

/// Uniform ternary polynomial (coefficients in {-1, 0, 1}).
pub fn sample_ternary<R: Rng>(rng: &mut R, n: usize) -> Poly {
    (0..n).map(|_| from_i64(rng.gen_range(-1i64..=1))).collect()
}

/// Centered binomial distribution CBD(eta): |x| <= eta.
pub fn sample_cbd<R: Rng>(rng: &mut R, n: usize, eta: u32) -> Poly {
    (0..n)
        .map(|_| {
            let mut s = 0i64;
            for _ in 0..eta {
                s += rng.gen::<bool>() as i64;
                s -= rng.gen::<bool>() as i64;
            }
            from_i64(s)
        })
        .collect()
}

/// Infinity norm of a polynomial interpreted with centered representatives.
pub fn inf_norm(a: &[u64]) -> u64 {
    a.iter().map(|x| centered(*x).unsigned_abs()).max().unwrap_or(0)
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::SeedableRng;
    use rand_chacha::ChaCha20Rng;

    fn schoolbook(a: &[u64], b: &[u64]) -> Poly {
        let n = a.len();
        let mut r = vec![0u64; n];
        for i in 0..n {
            for j in 0..n {
                let p = a[i].wrapping_mul(b[j]);
                if i + j < n {
                    r[i + j] = r[i + j].wrapping_add(p);
                } else {
                    r[i + j - n] = r[i + j - n].wrapping_sub(p);
                }
            }
        }
        r
    }

    #[test]
    fn karatsuba_matches_schoolbook() {
        let mut rng = ChaCha20Rng::seed_from_u64(1);
        for &n in &[1usize, 2, 32, 64, 256] {
            let a = sample_uniform(&mut rng, n);
            let b = sample_uniform(&mut rng, n);
            assert_eq!(mul(&a, &b), schoolbook(&a, &b));
            for i in 0..n {
                assert_eq!(mul_coeff(&a, &b, i), schoolbook(&a, &b)[i]);
            }
        }
    }
}
