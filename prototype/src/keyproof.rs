//! T003: setup-time key-share proof π^K_j (PO-ZK-K, spec §11.1/§15.4).
//! Relation R_key: b_j = a·(s⁺ − s⁻) + Σ_i (e_{2i} − e_{2i+1}) in R_p with all of s⁺, s⁻, e_* bits
//! (⇒ ‖s_j‖∞ ≤ 1, ‖e_j‖∞ ≤ η exactly). Combined with commit-then-reveal of b_j, a valid π^K for a
//! rogue key b_c = a·s' + e' − b_h would yield a short representation of the honest b_h (RLWE search).
use crate::field::{Fp, Fx};
use crate::ligero::{self, Committed, LinearStatement, ShotProof, Transcript, VerifierCtx};
use crate::ntt::{negacyclic_transpose_apply_x, NegacyclicNtt};
use crate::rlwe_p::KeyShareWitness;
use rand::Rng;
use sha2::Digest as _;

pub struct KeyStatement<'a> {
    pub nt: &'a NegacyclicNtt,
    pub a: &'a [Fp],
    pub b_j: &'a [Fp],
    pub eta: u32,
    pub ctx: Vec<u8>,
}

impl<'a> KeyStatement<'a> {
    fn n(&self) -> usize {
        self.a.len()
    }
    pub fn wit_len(&self) -> usize {
        (2 + 2 * self.eta as usize) * self.n()
    }
}

impl<'a> LinearStatement for KeyStatement<'a> {
    fn num_constraints(&self) -> usize {
        self.n()
    }
    fn apply_transpose(&self, r: &[Fx], wit_len: usize) -> (Vec<Fx>, Fx) {
        let n = self.n();
        let mut v = vec![Fx::ZERO; wit_len];
        let va = negacyclic_transpose_apply_x(self.nt, self.a, r);
        for t in 0..n {
            v[t] += va[t];
            v[n + t] -= va[t];
        }
        for i in 0..2 * self.eta as usize {
            let s = if i % 2 == 0 { Fp::ONE } else { -Fp::ONE };
            for t in 0..n {
                v[(2 + i) * n + t] += r[t].mul_base(s);
            }
        }
        let rhs = r.iter().zip(self.b_j).fold(Fx::ZERO, |acc, (ri, b)| acc + ri.mul_base(*b));
        (v, rhs)
    }
    fn check(&self, w: &[Fp]) -> bool {
        let n = self.n();
        let s: Vec<Fp> = (0..n).map(|t| w[t] - w[n + t]).collect();
        let as_ = self.nt.mul(self.a, &s);
        (0..n).all(|t| {
            let e: Fp = (0..2 * self.eta as usize).map(|i| if i % 2 == 0 { w[(2 + i) * n + t] } else { -w[(2 + i) * n + t] }).sum();
            as_[t] + e == self.b_j[t]
        })
    }
    fn digest(&self) -> Vec<u8> {
        let mut h = ligero::Hasher::new();
        h.update(b"PQWOV/KeyStatement/v0.3");
        h.update(&self.ctx);
        h.update(ligero::fp_bytes(self.a));
        h.update(ligero::fp_bytes(self.b_j));
        h.finalize().to_vec()
    }
}

pub fn key_witness(ks: &KeyShareWitness) -> Vec<Fp> {
    let fb = |b: &bool| Fp::new(*b as u64);
    let mut w: Vec<Fp> = ks.s_plus.iter().map(fb).collect();
    w.extend(ks.s_minus.iter().map(fb));
    for v in &ks.e_bits {
        w.extend(v.iter().map(fb));
    }
    w
}

pub fn prove_key<R: Rng>(rng: &mut R, st: &KeyStatement, w: Vec<Fp>, ell: usize, t: usize) -> (ligero::H, ShotProof) {
    let p = ligero::Params::new(ell, t, 1);
    let m = w.len() / ell;
    let mut com = Committed::commit(rng, p, w, m);
    let mut tr = Transcript::new("PQWOV/keyproof/v0.3");
    let pr = ligero::prove_shot(rng, &mut com, st, &mut tr);
    (com.root, pr)
}

pub fn verify_key(st: &KeyStatement, root: ligero::H, pr: &ShotProof, ell: usize, t: usize) -> Result<(), String> {
    let p = ligero::Params::new(ell, t, 1);
    let m = st.wit_len() / ell;
    let v = VerifierCtx::new(p, m, m, root);
    let mut tr = Transcript::new("PQWOV/keyproof/v0.3");
    ligero::verify_shot(&v, st, pr, &mut tr)
}

#[cfg(test)]
mod tests {
    use crate::field::FieldRng;
    use super::*;
    use crate::rlwe_p;
    use rand::SeedableRng;
    use rand_chacha::ChaCha20Rng;

    #[test]
    fn key_proof_and_rogue_key() {
        let mut rng = ChaCha20Rng::seed_from_u64(5);
        let n = 512;
        let nt = NegacyclicNtt::new(n);
        let a: Vec<Fp> = (0..n).map(|_| rng.fp()).collect();
        let honest = rlwe_p::keygen_share(&mut rng, &nt, &a, 2);
        let st = KeyStatement { nt: &nt, a: &a, b_j: &honest.share.b_j, eta: 2, ctx: b"setup".to_vec() };
        let (root, pr) = prove_key(&mut rng, &st, key_witness(&honest), 512, 40);
        verify_key(&st, root, &pr, 512, 40).expect("honest key proof");
        // rogue key: b_c = a s' + e' − b_h; the adversary knows only (s', e') — its best witness
        // satisfies the relation for a s' + e', not for the published rogue b_c.
        let other = rlwe_p::keygen_share(&mut rng, &nt, &a, 2);
        let rogue: Vec<Fp> = other.share.b_j.iter().zip(&honest.share.b_j).map(|(x, y)| *x - *y).collect();
        let st_r = KeyStatement { nt: &nt, a: &a, b_j: &rogue, eta: 2, ctx: b"setup".to_vec() };
        assert!(!st_r.check(&key_witness(&other)));
        #[cfg(not(debug_assertions))]
        {
            let (root_r, pr_r) = prove_key(&mut rng, &st_r, key_witness(&other), 512, 40);
            assert!(verify_key(&st_r, root_r, &pr_r, 512, 40).is_err(), "rogue key must be rejected");
        }
    }
}
