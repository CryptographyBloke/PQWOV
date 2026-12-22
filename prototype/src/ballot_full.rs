//! T003: the complete anonymous ballot relation R_ballot (spec §15) proven with Ligero.
//!
//! Public: params, pk = (a, b), ciphertext (c0, c1), snapshot root rt, nullifier ν, poll id.
//! Witness: credential secret σ ∈ F_p^4, weight bits w (L_w), vote v, Merkle path (siblings,
//! direction bits), encryption randomness u = u⁺ − u⁻ (ternary), e1, e2 (CBD(2) bit form),
//! encoded limbs enc_k with rounding remainders.
//! Relation (all proven inside ONE Ligero commitment):
//!  (1) cred = H_cred(σ); leaf = H_leaf(cred, w); MerklePath(leaf, dirs, siblings) = rt;
//!  (2) ν = H_null(σ, poll);
//!  (3) v ∈ {0,1}; w ∈ [0, 2^{L_w}) (bits); x_k = v·w_k (limbs of β bits; bits beyond L_w are 0);
//!  (4) enc_k = round(p·x_k / M) as an INTEGER relation p·x + M/2 = M·enc + rem, 0 ≤ rem < M,
//!      proven with bits and 32-bit chunk equations (q = p makes p·x ≡ 0 in F_p, so a single field
//!      equation would be vacuous);
//!  (5) c1 = a·u + e2,  c0 = b·u + e1 + Σ_{k<K} enc_k X^k  in R_p  — all N coefficients, so every
//!      coefficient j ≥ K carries no message (no unauthorised coefficients);
//!  (6) u⁺, u⁻, e-bits ∈ {0,1} ⇒ ‖u‖∞ ≤ 1, ‖e‖∞ ≤ 2 exactly (no norm slack).
//! Context binding: the Fiat–Shamir transcript absorbs (poll, rt, H(pk), params, ν, H(ct)).

use crate::cs::{Compiled, Cs, Expr, SparseLin};
use crate::field::{Fp, Fx, P};
use crate::ligero::{self, Committed, LinearStatement, ShotProof, Transcript, VerifierCtx};
use crate::ntt::{negacyclic_transpose_apply_x, NegacyclicNtt};
use crate::poseidon2::{self as p2, Digest, DIGEST, T as PT};
use crate::rlwe_p::{self, Ct, PublicKey};
use rand::Rng;
use sha2::Digest as _;
use std::collections::HashMap;

#[derive(Clone, Copy, Debug, serde::Serialize)]
pub struct BallotParams {
    pub ring_n: usize,
    pub eta: u32,
    pub depth: usize,
    pub lw: u32,
    pub beta: u32,
    pub k_limbs: usize,
    pub ell_p: u32,
    pub lig_ell: usize,
    pub lig_t: usize,
}

/// Chunking of the weight into field elements for the leaf hash (52-bit limbs).
const WCHUNK: usize = 52;

// =========================================================================== registry
pub struct Registry {
    pub depth: usize,
    defaults: Vec<Digest>,
    levels: Vec<HashMap<usize, Digest>>,
}

impl Registry {
    pub fn new(depth: usize) -> Registry {
        let mut defaults = vec![[Fp::ZERO; DIGEST]];
        for i in 0..depth {
            defaults.push(p2::compress(&defaults[i], &defaults[i]));
        }
        Registry { depth, defaults, levels: vec![HashMap::new(); depth + 1] }
    }
    pub fn insert(&mut self, index: usize, leaf: Digest) {
        let mut cur = leaf;
        let mut idx = index;
        self.levels[0].insert(idx, cur);
        for d in 0..self.depth {
            let sib = *self.levels[d].get(&(idx ^ 1)).unwrap_or(&self.defaults[d]);
            cur = if idx & 1 == 0 { p2::compress(&cur, &sib) } else { p2::compress(&sib, &cur) };
            idx >>= 1;
            self.levels[d + 1].insert(idx, cur);
        }
    }
    pub fn root(&self) -> Digest {
        *self.levels[self.depth].get(&0).unwrap_or(&self.defaults[self.depth])
    }
    /// (siblings, direction bits: 1 if the current node is the RIGHT child)
    pub fn path(&self, index: usize) -> (Vec<Digest>, Vec<bool>) {
        let mut sibs = Vec::with_capacity(self.depth);
        let mut dirs = Vec::with_capacity(self.depth);
        let mut idx = index;
        for d in 0..self.depth {
            sibs.push(*self.levels[d].get(&(idx ^ 1)).unwrap_or(&self.defaults[d]));
            dirs.push(idx & 1 == 1);
            idx >>= 1;
        }
        (sibs, dirs)
    }
}

pub fn weight_chunks(w_bits: &[bool]) -> Vec<Fp> {
    w_bits
        .chunks(WCHUNK)
        .map(|c| Fp::new(c.iter().enumerate().fold(0u64, |a, (i, b)| a | ((*b as u64) << i))))
        .collect()
}

pub fn cred_of(sigma: &[Fp; 4]) -> Digest {
    p2::hash_fixed(p2::TAG_CRED, sigma)
}
pub fn leaf_of(cred: &Digest, w_bits: &[bool]) -> Digest {
    let mut inp = cred.to_vec();
    let wc = weight_chunks(w_bits);
    inp.extend(wc);
    p2::hash_fixed(p2::TAG_LEAF, &inp)
}
pub fn nullifier_of(sigma: &[Fp; 4], poll: &[Fp; 2]) -> Digest {
    let mut inp = sigma.to_vec();
    inp.extend_from_slice(poll);
    p2::hash_fixed(p2::TAG_NULL, &inp)
}

// =========================================================================== gadgets
fn mat_external(s: &[Expr]) -> Vec<Expr> {
    // m4 on each chunk
    let mut s: Vec<Expr> = s.to_vec();
    for c in 0..PT / 4 {
        let i = 4 * c;
        let t0 = s[i].add(&s[i + 1]);
        let t1 = s[i + 2].add(&s[i + 3]);
        let t2 = s[i + 1].scale(Fp(2)).add(&t1);
        let t3 = s[i + 3].scale(Fp(2)).add(&t0);
        let t4 = t1.scale(Fp(4)).add(&t3);
        let t5 = t0.scale(Fp(4)).add(&t2);
        let t6 = t3.add(&t5);
        let t7 = t2.add(&t4);
        s[i] = t6;
        s[i + 1] = t5;
        s[i + 2] = t7;
        s[i + 3] = t4;
    }
    let stored: Vec<Expr> = (0..4).map(|l| Expr::sum(&(0..PT / 4).map(|j| s[4 * j + l].clone()).collect::<Vec<_>>())).collect();
    (0..PT).map(|i| s[i].add(&stored[i % 4])).collect()
}

fn mat_internal(s: &[Expr]) -> Vec<Expr> {
    let sum = Expr::sum(s);
    (0..PT).map(|i| s[i].scale(Fp(p2::DIAG12_M_1[i])).add(&sum)).collect()
}

fn sbox_gadget(cs: &mut Cs, x: &Expr) -> Expr {
    let x2 = cs.mul(x, x);
    let x3 = cs.mul(&x2, x);
    let x4 = cs.mul(&x2, &x2);
    cs.mul(&x4, &x3)
}

pub fn perm_gadget(cs: &mut Cs, input: &[Expr]) -> Vec<Expr> {
    let mut s: Vec<Expr> = mat_external(input).iter().map(|e| cs.materialize(e)).collect();
    for r in 0..p2::ROUNDS {
        let full = !(p2::RF_BEGIN..p2::RF_BEGIN + p2::RP).contains(&r);
        if full {
            let sb: Vec<Expr> = (0..PT).map(|i| sbox_gadget(cs, &s[i].add_const(Fp(p2::RC12[r][i])))).collect();
            s = mat_external(&sb).iter().map(|e| cs.materialize(e)).collect();
        } else {
            let mut t = s.clone();
            t[0] = sbox_gadget(cs, &s[0].add_const(Fp(p2::RC12[r][0])));
            s = mat_internal(&t).iter().map(|e| cs.materialize(e)).collect();
        }
    }
    s
}

fn hash_fixed_gadget(cs: &mut Cs, tag: u64, inputs: &[Expr]) -> Vec<Expr> {
    let mut x: Vec<Expr> = inputs.to_vec();
    while x.len() < PT - 1 {
        x.push(Expr::constant(Fp::ZERO));
    }
    x.push(Expr::constant(Fp::new(tag)));
    perm_gadget(cs, &x)[..DIGEST].to_vec()
}

fn compress_gadget(cs: &mut Cs, l: &[Expr], r: &[Expr]) -> Vec<Expr> {
    let x: Vec<Expr> = l.iter().chain(r.iter()).cloned().collect();
    let y = perm_gadget(cs, &x);
    (0..DIGEST).map(|i| y[i].add(&x[i])).collect()
}

// =========================================================================== witness / public
#[derive(Clone)]
pub struct BallotPublic {
    pub poll: [Fp; 2],
    pub root: Digest,
    pub nullifier: Digest,
    pub ct: Ct,
}

/// Witness values (as field elements so that malformed witnesses can be expressed in tests).
#[derive(Clone)]
pub struct BallotWitness {
    pub sigma: [Fp; 4],
    pub w_bits: Vec<Fp>,
    pub v: Fp,
    pub siblings: Vec<Digest>,
    pub dirs: Vec<Fp>,
    pub u_plus: Vec<Fp>,
    pub u_minus: Vec<Fp>,
    pub e1_bits: Vec<Vec<Fp>>,
    pub e2_bits: Vec<Vec<Fp>>,
    /// encoded limbs claimed by the prover (honest: round(p·x/M)) and rounding remainders
    pub enc: Vec<u128>,
    pub rem: Vec<u128>,
}

pub struct RlwePos {
    pub u_plus: usize,
    pub u_minus: usize,
    pub e1: usize,
    pub e2: usize,
    pub enc_bits: Vec<Vec<usize>>, // [k][i] bit index
}

/// Build the constraint system (values from `wit`; structure from public data only).
pub fn build_cs(bp: &BallotParams, publ: &BallotPublic, wit: &BallotWitness) -> (Cs, RlwePos) {
    let mut cs = Cs::new();
    let n = bp.ring_n;
    // (1) credential, weight, leaf, Merkle path
    let sigma: Vec<Expr> = wit.sigma.iter().map(|x| cs.free(*x)).collect();
    let cred = hash_fixed_gadget(&mut cs, p2::TAG_CRED, &sigma);
    let w_bits: Vec<Expr> = wit.w_bits.iter().map(|b| cs.bit_val(*b)).collect();
    assert_eq!(w_bits.len(), bp.lw as usize);
    let w_chunks: Vec<Expr> = w_bits.chunks(WCHUNK).map(Cs::pack).collect();
    let mut leaf_in = cred.clone();
    leaf_in.extend(w_chunks);
    let mut cur = hash_fixed_gadget(&mut cs, p2::TAG_LEAF, &leaf_in);
    for d in 0..bp.depth {
        let dir = cs.bit_val(wit.dirs[d]);
        let sib: Vec<Expr> = wit.siblings[d].iter().map(|x| cs.free(*x)).collect();
        let mut left = Vec::with_capacity(DIGEST);
        let mut right = Vec::with_capacity(DIGEST);
        for i in 0..DIGEST {
            let t = cs.mul(&dir, &sib[i].sub(&cur[i]));
            left.push(cur[i].add(&t));
            right.push(sib[i].sub(&t));
        }
        cur = compress_gadget(&mut cs, &left, &right);
    }
    for i in 0..DIGEST {
        cs.enforce_const(&cur[i], publ.root[i]);
    }
    // (2) nullifier
    let mut nf_in = sigma.clone();
    nf_in.extend(publ.poll.iter().map(|x| Expr::constant(*x)));
    let nf = hash_fixed_gadget(&mut cs, p2::TAG_NULL, &nf_in);
    for i in 0..DIGEST {
        cs.enforce_const(&nf[i], publ.nullifier[i]);
    }
    // (3) vote bit and x = v·w (per bit)
    let v = cs.bit_val(wit.v);
    let mut x_bits: Vec<Vec<Expr>> = Vec::with_capacity(bp.k_limbs);
    for k in 0..bp.k_limbs {
        let mut xb = Vec::with_capacity(bp.beta as usize);
        for i in 0..bp.beta as usize {
            let idx = k * bp.beta as usize + i;
            if idx < w_bits.len() {
                xb.push(cs.mul(&v, &w_bits[idx]));
            } else {
                xb.push(Expr::constant(Fp::ZERO));
            }
        }
        x_bits.push(xb);
    }
    // (4) integer encoding relation per limb: p·x + 2^{ℓp−1} − 2^{ℓp}·enc − rem = 0
    let lp = bp.ell_p as usize;
    let mut enc_bit_idx = Vec::with_capacity(bp.k_limbs);
    for k in 0..bp.k_limbs {
        let enc_b = cs.bits_of(wit.enc[k], 64);
        let rem_b = cs.bits_of(wit.rem[k], lp);
        enc_bit_idx.push(
            enc_b.iter().map(|e| match e.terms[0].0 {
                crate::cs::Var::Bit(i) => i,
                _ => unreachable!(),
            }).collect(),
        );
        let mut terms: Vec<(Expr, usize, i64)> = Vec::new();
        for (i, xb) in x_bits[k].iter().enumerate() {
            if xb.terms.is_empty() {
                continue; // structural zero (bit beyond L_w)
            }
            terms.push((xb.clone(), i, 1));
            terms.push((xb.clone(), i + 32, -1));
            terms.push((xb.clone(), i + 64, 1));
        }
        for (i, b) in enc_b.iter().enumerate() {
            terms.push((b.clone(), i + lp, -1));
        }
        for (i, b) in rem_b.iter().enumerate() {
            terms.push((b.clone(), i, -1));
        }
        cs.int_relation(&terms, &[(lp - 1, 1)], 64 + lp.max(bp.beta as usize) + 2);
    }
    // (5)+(6) RLWE bits (contiguous)
    let u_plus = cs.bits.len();
    for t in 0..n {
        cs.bit_val(wit.u_plus[t]);
    }
    let u_minus = cs.bits.len();
    for t in 0..n {
        cs.bit_val(wit.u_minus[t]);
    }
    let e1 = cs.bits.len();
    for vec in &wit.e1_bits {
        for t in 0..n {
            cs.bit_val(vec[t]);
        }
    }
    let e2 = cs.bits.len();
    for vec in &wit.e2_bits {
        for t in 0..n {
            cs.bit_val(vec[t]);
        }
    }
    (cs, RlwePos { u_plus, u_minus, e1, e2, enc_bits: enc_bit_idx })
}

// =========================================================================== statement
pub struct BallotStatement<'a> {
    pub bp: &'a BallotParams,
    pub nt: &'a NegacyclicNtt,
    pub pk: &'a PublicKey,
    pub publ: &'a BallotPublic,
    pub comp: &'a Compiled,
    pub pos: &'a RlwePos,
    pub ctx: Vec<u8>,
}

impl<'a> BallotStatement<'a> {
    fn ebit_sign(i: usize) -> Fp {
        if i % 2 == 0 {
            Fp::ONE
        } else {
            -Fp::ONE
        }
    }
}

impl<'a> LinearStatement for BallotStatement<'a> {
    fn num_constraints(&self) -> usize {
        self.comp.lin.len() + 2 * self.bp.ring_n
    }
    fn apply_transpose(&self, r: &[Fx], wit_len: usize) -> (Vec<Fx>, Fx) {
        let n = self.bp.ring_n;
        let ns = self.comp.lin.len();
        let mut v = vec![Fx::ZERO; wit_len];
        let mut rhs = SparseLin { rows: &self.comp.lin }.apply(&r[..ns], &mut v);
        let r1 = &r[ns..ns + n]; // c1 rows
        let r2 = &r[ns + n..ns + 2 * n]; // c0 rows
        let va = negacyclic_transpose_apply_x(self.nt, &self.pk.a, r1);
        let vb = negacyclic_transpose_apply_x(self.nt, &self.pk.b, r2);
        let bo = self.comp.bit_off;
        for t in 0..n {
            let vu = va[t] + vb[t];
            v[bo + self.pos.u_plus + t] += vu;
            v[bo + self.pos.u_minus + t] -= vu;
        }
        let nb = 2 * self.bp.eta as usize;
        for i in 0..nb {
            let s = Self::ebit_sign(i);
            for t in 0..n {
                v[bo + self.pos.e2 + i * n + t] += r1[t].mul_base(s);
                v[bo + self.pos.e1 + i * n + t] += r2[t].mul_base(s);
            }
        }
        for (k, bits) in self.pos.enc_bits.iter().enumerate() {
            let mut pw = Fp::ONE;
            for &bi in bits {
                v[bo + bi] += r2[k].mul_base(pw);
                pw = pw + pw;
            }
        }
        for t in 0..n {
            rhs += r1[t].mul_base(self.publ.ct.c1[t]) + r2[t].mul_base(self.publ.ct.c0[t]);
        }
        (v, rhs)
    }
    fn check(&self, w: &[Fp]) -> bool {
        if (SparseLin { rows: &self.comp.lin }).check(w).is_some() {
            return false;
        }
        let n = self.bp.ring_n;
        let bo = self.comp.bit_off;
        let u: Vec<Fp> = (0..n).map(|t| w[bo + self.pos.u_plus + t] - w[bo + self.pos.u_minus + t]).collect();
        let nb = 2 * self.bp.eta as usize;
        let e = |off: usize, t: usize| -> Fp { (0..nb).map(|i| w[bo + off + i * n + t] * Self::ebit_sign(i)).sum() };
        let au = self.nt.mul(&self.pk.a, &u);
        let bu = self.nt.mul(&self.pk.b, &u);
        for t in 0..n {
            if au[t] + e(self.pos.e2, t) != self.publ.ct.c1[t] {
                return false;
            }
            let mut m = Fp::ZERO;
            if t < self.pos.enc_bits.len() {
                let mut pw = Fp::ONE;
                for &bi in &self.pos.enc_bits[t] {
                    m += w[bo + bi] * pw;
                    pw = pw + pw;
                }
            }
            if bu[t] + e(self.pos.e1, t) + m != self.publ.ct.c0[t] {
                return false;
            }
        }
        true
    }
    fn digest(&self) -> Vec<u8> {
        let mut h = ligero::Hasher::new();
        h.update(b"PQWOV/BallotStatement/v0.3");
        h.update(&self.ctx);
        h.update((self.comp.lin.len() as u64).to_le_bytes());
        h.update(serde_json::to_vec(self.bp).unwrap());
        for x in self.publ.poll.iter().chain(self.publ.root.iter()).chain(self.publ.nullifier.iter()) {
            h.update(x.0.to_le_bytes());
        }
        h.update(ligero::fp_bytes(&self.publ.ct.c0));
        h.update(ligero::fp_bytes(&self.publ.ct.c1));
        h.update(ligero::fp_bytes(&self.pk.a));
        h.update(ligero::fp_bytes(&self.pk.b));
        h.finalize().to_vec()
    }
}

// =========================================================================== honest witness
pub struct VoterSecret {
    pub sigma: [Fp; 4],
    pub w_bits: Vec<bool>,
    pub index: usize,
}

pub fn honest_witness<R: Rng>(
    rng: &mut R,
    bp: &BallotParams,
    nt: &NegacyclicNtt,
    pk: &PublicKey,
    reg: &Registry,
    voter: &VoterSecret,
    v: bool,
    poll: [Fp; 2],
) -> (BallotPublic, BallotWitness) {
    let n = bp.ring_n;
    let (siblings, dirs) = reg.path(voter.index);
    // limbs x_k = v·w_k
    let mut msg = vec![0u64; bp.k_limbs];
    for (k, m) in msg.iter_mut().enumerate() {
        let mut x = 0u64;
        for i in 0..bp.beta as usize {
            let idx = k * bp.beta as usize + i;
            if idx < voter.w_bits.len() && voter.w_bits[idx] && v {
                x |= 1 << i;
            }
        }
        *m = x;
    }
    let u = rlwe_p::sample_ternary(rng, n);
    let (e1, e1b) = rlwe_p::sample_cbd_bits(rng, n, bp.eta);
    let (e2, e2b) = rlwe_p::sample_cbd_bits(rng, n, bp.eta);
    let ct = rlwe_p::encrypt_with(nt, pk, &msg, bp.ell_p, &u, &e1, &e2);
    let lp = bp.ell_p;
    let enc: Vec<u128> = msg.iter().map(|x| rlwe_p::encode(*x, lp).0 as u128).collect();
    let rem: Vec<u128> = msg
        .iter()
        .zip(&enc)
        .map(|(x, e)| (P as u128) * (*x as u128) + (1u128 << (lp - 1)) - (*e << lp))
        .collect();
    let fb = |b: bool| Fp::new(b as u64);
    let publ = BallotPublic { poll, root: reg.root(), nullifier: nullifier_of(&voter.sigma, &poll), ct };
    let wit = BallotWitness {
        sigma: voter.sigma,
        w_bits: voter.w_bits.iter().map(|b| fb(*b)).collect(),
        v: fb(v),
        siblings,
        dirs: dirs.iter().map(|b| fb(*b)).collect(),
        u_plus: u.iter().map(|x| fb(*x == 1)).collect(),
        u_minus: u.iter().map(|x| fb(*x == -1)).collect(),
        e1_bits: e1b.iter().map(|v| v.iter().map(|b| fb(*b)).collect()).collect(),
        e2_bits: e2b.iter().map(|v| v.iter().map(|b| fb(*b)).collect()).collect(),
        enc,
        rem,
    };
    (publ, wit)
}

pub fn dummy_witness(bp: &BallotParams) -> BallotWitness {
    let n = bp.ring_n;
    let nb = 2 * bp.eta as usize;
    BallotWitness {
        sigma: [Fp::ZERO; 4],
        w_bits: vec![Fp::ZERO; bp.lw as usize],
        v: Fp::ZERO,
        siblings: vec![[Fp::ZERO; DIGEST]; bp.depth],
        dirs: vec![Fp::ZERO; bp.depth],
        u_plus: vec![Fp::ZERO; n],
        u_minus: vec![Fp::ZERO; n],
        e1_bits: vec![vec![Fp::ZERO; n]; nb],
        e2_bits: vec![vec![Fp::ZERO; n]; nb],
        enc: vec![0; bp.k_limbs],
        rem: vec![0; bp.k_limbs],
    }
}

// =========================================================================== prove / verify
pub struct BallotProof {
    pub root: ligero::H,
    pub proof: ShotProof,
}

impl BallotProof {
    pub fn bytes(&self) -> usize {
        ligero::HLEN + self.proof.bytes()
    }
}

pub struct ProofStats {
    pub rows: usize,
    pub n_bits: usize,
    pub n_mul: usize,
    pub n_free: usize,
    pub n_lin: usize,
}

pub fn prove<R: Rng>(
    rng: &mut R,
    bp: &BallotParams,
    nt: &NegacyclicNtt,
    pk: &PublicKey,
    publ: &BallotPublic,
    wit: &BallotWitness,
    ctx: &[u8],
) -> (BallotProof, ProofStats) {
    let (cs, pos) = build_cs(bp, publ, wit);
    let comp = cs.compile(bp.lig_ell, 0);
    let st = BallotStatement { bp, nt, pk, publ, comp: &comp, pos: &pos, ctx: ctx.to_vec() };
    let lp = ligero::Params::new(bp.lig_ell, bp.lig_t, 1);
    let mut com = Committed::commit_quads(rng, lp, comp.witness.clone(), comp.quads.clone());
    let mut tr = Transcript::new("PQWOV/ballot/v0.3");
    tr.absorb("ctx", ctx);
    let proof = ligero::prove_shot(rng, &mut com, &st, &mut tr);
    let stats = ProofStats { rows: comp.rows, n_bits: comp.n_bits, n_mul: comp.n_mul, n_free: comp.n_free, n_lin: comp.lin.len() };
    (BallotProof { root: com.root, proof }, stats)
}

pub fn verify(bp: &BallotParams, nt: &NegacyclicNtt, pk: &PublicKey, publ: &BallotPublic, pr: &BallotProof, ctx: &[u8]) -> Result<(), String> {
    let (cs, pos) = build_cs(bp, publ, &dummy_witness(bp));
    let comp = cs.compile(bp.lig_ell, 0);
    let st = BallotStatement { bp, nt, pk, publ, comp: &comp, pos: &pos, ctx: ctx.to_vec() };
    let lp = ligero::Params::new(bp.lig_ell, bp.lig_t, 1);
    let v = VerifierCtx { params: lp, m: comp.rows, quads: comp.quads.clone(), root: pr.root };
    let mut tr = Transcript::new("PQWOV/ballot/v0.3");
    tr.absorb("ctx", ctx);
    ligero::verify_shot(&v, &st, &pr.proof, &mut tr)
}

/// Statement-only check (prover-side sanity): true iff the witness satisfies every constraint.
pub fn witness_satisfies(bp: &BallotParams, nt: &NegacyclicNtt, pk: &PublicKey, publ: &BallotPublic, wit: &BallotWitness) -> bool {
    let (cs, pos) = build_cs(bp, publ, wit);
    let comp = cs.compile(bp.lig_ell, 0);
    let st = BallotStatement { bp, nt, pk, publ, comp: &comp, pos: &pos, ctx: vec![] };
    let bits_ok = comp.witness[comp.bit_off..comp.x_off].iter().all(|x| *x == Fp::ZERO || *x == Fp::ONE);
    let mul_ok = (0..comp.n_mul).all(|j| comp.witness[comp.x_off + j] * comp.witness[comp.y_off + j] == comp.witness[comp.z_off + j]);
    bits_ok && mul_ok && st.check(&comp.witness)
}
