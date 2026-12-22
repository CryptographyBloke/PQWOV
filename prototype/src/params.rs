//! Parameter derivation and the `SetupValid` arithmetic checks.
//! Spec: spec/pq-wov-spec.md §3 (parameters) and §4.0 (SetupValid conditions C1–C5).
//! Lean: the gap condition is hypothesis `hgap` of `rps_exact` / `accepted_result_correct`.

use serde::Serialize;

/// Ballot-key parameters (RLWE, q = 2^64) and decision-encoding parameters.
#[derive(Clone, Debug, Serialize)]
pub struct Params {
    /// maximal number of accepted ballots `n`
    pub n: usize,
    /// number of trustees `a` (a-of-a additive key)
    pub a: usize,
    /// ring degree N
    pub ring_n: usize,
    /// CBD parameter for all errors
    pub eta: u32,
    /// weight bit-width L_w (weights in [0, 2^L_w))
    pub lw: u32,
    /// radix bits per limb
    pub beta: u32,
    /// number of limbs K
    pub k_limbs: usize,
    /// per-limb plaintext bits: M = 2^ell_p > n (2^beta - 1)
    pub ell_p: u32,
    /// guard bits: G = 2^gamma
    pub gamma: u32,
    /// rounding shift: P = 2^r, r = 64 - ell_p - gamma
    pub r: u32,
    /// recombination width L_w' (tally and tau must be < 2^width)
    pub width: u32,
    /// worst-case per-coefficient noise of one honestly-bounded ballot
    pub b_ballot: u128,
    /// worst-case aggregated noise n * b_ballot
    pub b_agg: u128,
    /// noise tolerance of the RPS decoding: largest B with 2B + aP < GP
    pub b_tol: u128,
}

fn ceil_log2(x: u128) -> u32 {
    if x <= 1 {
        0
    } else {
        128 - (x - 1).leading_zeros()
    }
}

impl Params {
    /// Derive parameters for `n` voters, `a` trustees, weight width `lw`, ring degree `ring_n`.
    /// Chooses the smallest number of limbs K for which the gap condition holds with q = 2^64.
    pub fn derive(n: usize, a: usize, lw: u32, ring_n: usize, eta: u32) -> Option<Params> {
        assert!(n >= 1 && a >= 1 && lw >= 1);
        let gamma = ceil_log2(a as u128) + 1; // 2^gamma >= 2a
        // ||e u + e1 - e2 s||_inf <= N*(a*eta)*1 + eta + N*eta*a  (e = sum e_j, s = sum s_j)
        let b_ballot: u128 = 2 * (ring_n as u128) * (a as u128) * (eta as u128) + eta as u128;
        let b_agg = (n as u128) * b_ballot;
        for k in 1..=ring_n {
            let beta = (lw as usize).div_ceil(k) as u32;
            if beta > 60 {
                continue;
            }
            // smallest ell_p with 2^ell_p > n (2^beta - 1)
            let maxlimb: u128 = (n as u128) * ((1u128 << beta) - 1);
            let ell_p = ceil_log2(maxlimb + 1).max(1);
            if ell_p + gamma >= 64 {
                continue;
            }
            let r = 64 - ell_p - gamma;
            if r < 1 {
                continue;
            }
            let p: u128 = 1u128 << r;
            let g: u128 = 1u128 << gamma;
            // gap: 2 B + a P < G P
            if 2 * b_agg + (a as u128) * p >= g * p {
                continue;
            }
            let b_tol = (g * p - (a as u128) * p - 1) / 2;
            // W_max = n (2^lw - 1) < n 2^lw ; width = ceil_log2(n) + lw + 1 (room for tau)
            let width = ceil_log2(n as u128) + lw + 1;
            return Some(Params {
                n,
                a,
                ring_n,
                eta,
                lw,
                beta,
                k_limbs: k,
                ell_p,
                gamma,
                r,
                width,
                b_ballot,
                b_agg,
                b_tol,
            });
        }
        None
    }

    /// Bits per MPC input word: ell = ell_p + gamma.
    pub fn ell(&self) -> u32 {
        self.ell_p + self.gamma
    }

    /// Plaintext scale Delta = 2^(64 - ell_p).
    pub fn delta_log(&self) -> u32 {
        64 - self.ell_p
    }

    /// SetupValid arithmetic conditions (C1–C5 of the spec).
    pub fn setup_valid(&self) -> Result<(), String> {
        let p: u128 = 1u128 << self.r;
        let g: u128 = 1u128 << self.gamma;
        if self.ell_p + self.gamma + self.r != 64 {
            return Err("C1: ell_p + gamma + r != log q".into());
        }
        if (self.n as u128) * ((1u128 << self.beta) - 1) >= (1u128 << self.ell_p) {
            return Err("C2: limb sum may wrap modulo 2^ell_p".into());
        }
        if 2 * self.b_agg + (self.a as u128) * p >= g * p {
            return Err("C3: RPS gap condition 2B + aP < GP violated".into());
        }
        if (self.beta as usize) * self.k_limbs < self.lw as usize {
            return Err("C4: limbs do not cover the weight width".into());
        }
        if self.k_limbs > self.ring_n {
            return Err("C5: more limbs than ring coefficients".into());
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn derive_reference_configs() {
        for &n in &[8usize, 64, 256, 1024] {
            for &lw in &[8u32, 32, 64, 128, 256] {
                let p = Params::derive(n, 5, lw, 4096, 2).expect("params");
                p.setup_valid().unwrap();
            }
        }
    }
}
