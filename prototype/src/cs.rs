//! Witness-carrying, data-oblivious constraint builder for the Ligero backend (T003).
//!
//! Variables: bits (rows with b² = b), free field elements, and multiplication slots laid out in
//! three row-aligned blocks X, Y, Z with X ⊙ Y = Z (Ligero quadratic test). Linear constraints are
//! sparse rows Σ c_v·x_v = rhs over F_p. The constraint STRUCTURE depends only on public data: the
//! verifier rebuilds it by running the same gadget code on a dummy witness (all gadgets are
//! branch-free in the witness), so `compile` yields identical statements for prover and verifier.
//!
//! Integer semantics over F_p (q = p!): every integer relation is proven by bit decompositions and
//! 32-bit chunk equations with bounded carries, so each field equation has integer magnitude < p/2
//! and lifts to an integer equation (Lean `PQWOV.Lifting.int_eq_of_zmod_eq_of_small`).

use crate::field::{Fp, Fx};
use crate::ligero::{LinearStatement, QuadRow};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Var {
    Bit(usize),
    Free(usize),
    Mx(usize),
    My(usize),
    Mz(usize),
}

/// Affine expression Σ c_i·v_i + c with its value under the current witness.
#[derive(Clone, Debug)]
pub struct Expr {
    pub terms: Vec<(Var, Fp)>,
    pub c: Fp,
    pub val: Fp,
}

impl Expr {
    pub fn constant(c: Fp) -> Expr {
        Expr { terms: vec![], c, val: c }
    }
    pub fn var(v: Var, val: Fp) -> Expr {
        Expr { terms: vec![(v, Fp::ONE)], c: Fp::ZERO, val }
    }
    pub fn add(&self, o: &Expr) -> Expr {
        let mut terms = self.terms.clone();
        terms.extend(o.terms.iter().copied());
        Expr { terms, c: self.c + o.c, val: self.val + o.val }.normalized()
    }
    pub fn sub(&self, o: &Expr) -> Expr {
        self.add(&o.scale(-Fp::ONE))
    }
    pub fn scale(&self, k: Fp) -> Expr {
        Expr { terms: self.terms.iter().map(|(v, c)| (*v, *c * k)).collect(), c: self.c * k, val: self.val * k }
    }
    pub fn add_const(&self, k: Fp) -> Expr {
        Expr { terms: self.terms.clone(), c: self.c + k, val: self.val + k }
    }
    /// Merge duplicate variables; drop zero coefficients (structure-only, never value-dependent).
    fn normalized(mut self) -> Expr {
        self.terms.sort_by_key(|t| t.0);
        let mut out: Vec<(Var, Fp)> = Vec::with_capacity(self.terms.len());
        for (v, c) in self.terms {
            if let Some(last) = out.last_mut() {
                if last.0 == v {
                    last.1 += c;
                    continue;
                }
            }
            out.push((v, c));
        }
        out.retain(|(_, c)| *c != Fp::ZERO);
        self.terms = out;
        self
    }
    pub fn sum(es: &[Expr]) -> Expr {
        es.iter().fold(Expr::constant(Fp::ZERO), |a, b| a.add(b))
    }
}

#[derive(Default)]
pub struct Cs {
    pub bits: Vec<Fp>,
    pub free: Vec<Fp>,
    pub mx: Vec<Fp>,
    pub my: Vec<Fp>,
    pub mz: Vec<Fp>,
    pub lin: Vec<(Vec<(Var, Fp)>, Fp)>,
}

impl Cs {
    pub fn new() -> Cs {
        Cs::default()
    }
    /// Allocate a bit variable (value as given; a non-bit value makes the quadratic test fail).
    pub fn bit_val(&mut self, v: Fp) -> Expr {
        self.bits.push(v);
        Expr::var(Var::Bit(self.bits.len() - 1), v)
    }
    pub fn bit(&mut self, b: bool) -> Expr {
        self.bit_val(Fp::new(b as u64))
    }
    /// Allocate `n` bits of `x` (LSB first).
    pub fn bits_of(&mut self, x: u128, n: usize) -> Vec<Expr> {
        (0..n).map(|i| self.bit(i < 128 && (x >> i) & 1 == 1)).collect()
    }
    pub fn free(&mut self, v: Fp) -> Expr {
        self.free.push(v);
        Expr::var(Var::Free(self.free.len() - 1), v)
    }
    /// a·b via a multiplication slot (copy constraints tie X, Y to a, b).
    pub fn mul(&mut self, a: &Expr, b: &Expr) -> Expr {
        let j = self.mx.len();
        self.mx.push(a.val);
        self.my.push(b.val);
        self.mz.push(a.val * b.val);
        self.enforce_eq(&Expr::var(Var::Mx(j), a.val), a);
        self.enforce_eq(&Expr::var(Var::My(j), b.val), b);
        Expr::var(Var::Mz(j), a.val * b.val)
    }
    /// Linear constraint a = b.
    pub fn enforce_eq(&mut self, a: &Expr, b: &Expr) {
        let d = a.sub(b);
        self.lin.push((d.terms, -d.c));
    }
    pub fn enforce_const(&mut self, a: &Expr, k: Fp) {
        self.enforce_eq(a, &Expr::constant(k));
    }
    /// New free variable equal to a (keeps expressions short).
    pub fn materialize(&mut self, a: &Expr) -> Expr {
        let v = self.free(a.val);
        self.enforce_eq(&v, a);
        v
    }
    /// Σ 2^i b_i.
    pub fn pack(bits: &[Expr]) -> Expr {
        let mut acc = Expr::constant(Fp::ZERO);
        let mut pw = Fp::ONE;
        for b in bits {
            acc = acc.add(&b.scale(pw));
            pw = pw + pw;
        }
        acc
    }
    /// Signed small integer as 4 bits of (k + 8), k ∈ [−8, 7]; returns the expression for k.
    pub fn small_signed(&mut self, k: i64) -> Expr {
        assert!((-8..=7).contains(&k), "carry out of range: {k}");
        let b = self.bits_of((k + 8) as u128, 4);
        Cs::pack(&b).add_const(-Fp::new(8))
    }
    /// Integer equation Σ_terms ±bit·2^pos (+ const·2^pos) = 0 over Z, proven with 32-bit chunk
    /// equations and carries in [−8, 7]. `terms`: (bit expression, position, sign); `consts`:
    /// (position, value ≥ 0). Each chunk equation has |integer value| < 2^40 ≪ p/2, so the field
    /// equation lifts to Z; telescoping the chunks gives the full equation.
    pub fn int_relation(&mut self, terms: &[(Expr, usize, i64)], consts: &[(usize, u64)], top_bits: usize) -> () {
        let nchunks = top_bits.div_ceil(32) + 1;
        // per-chunk integer values (witness) to derive carries
        let mut chunk_exprs: Vec<Expr> = vec![Expr::constant(Fp::ZERO); nchunks];
        let mut chunk_vals: Vec<i128> = vec![0; nchunks];
        for (e, pos, sign) in terms {
            let (c, off) = (pos / 32, pos % 32);
            let coef = (1i128 << off) * (*sign as i128);
            chunk_exprs[c] = chunk_exprs[c].add(&e.scale(Fp::from_i64(coef as i64)));
            let bitv: i128 = if e.val == Fp::ZERO { 0 } else if e.val == Fp::ONE { 1 } else { 0 };
            chunk_vals[c] += coef * bitv;
        }
        for (pos, v) in consts {
            let (c, off) = (pos / 32, pos % 32);
            let coef = (*v as i128) << off;
            chunk_exprs[c] = chunk_exprs[c].add_const(Fp::from_i64(coef as i64));
            chunk_vals[c] += coef;
        }
        let mut carry_in = Expr::constant(Fp::ZERO);
        let mut carry_val: i128 = 0;
        for c in 0..nchunks {
            let total = chunk_vals[c] + carry_val;
            let last = c + 1 == nchunks;
            let k_out: i128 = if last { 0 } else { total.div_euclid(1i128 << 32) };
            let k_out = k_out.clamp(-8, 7);
            let carry_out = if last { Expr::constant(Fp::ZERO) } else { self.small_signed(k_out as i64) };
            // chunk + carry_in − 2^32·carry_out = 0
            let lhs = chunk_exprs[c].add(&carry_in).sub(&carry_out.scale(Fp::new(1u64 << 32)));
            self.enforce_eq(&lhs, &Expr::constant(Fp::ZERO));
            carry_in = carry_out;
            carry_val = k_out;
        }
    }
}

/// Positions of the compiled witness.
#[derive(Clone, Debug)]
pub struct Compiled {
    pub ell: usize,
    pub witness: Vec<Fp>,
    pub quads: Vec<QuadRow>,
    pub bit_off: usize,
    pub x_off: usize,
    pub y_off: usize,
    pub z_off: usize,
    pub free_off: usize,
    pub rows: usize,
    pub lin: Vec<(Vec<(usize, Fp)>, Fp)>,
    pub n_mul: usize,
    pub n_bits: usize,
    pub n_free: usize,
}

impl Compiled {
    pub fn pos(&self, v: Var) -> usize {
        match v {
            Var::Bit(i) => self.bit_off + i,
            Var::Mx(j) => self.x_off + j,
            Var::My(j) => self.y_off + j,
            Var::Mz(j) => self.z_off + j,
            Var::Free(i) => self.free_off + i,
        }
    }
}

impl Cs {
    pub fn compile(&self, ell: usize, extra_bit_rows: usize) -> Compiled {
        let bit_rows = self.bits.len().div_ceil(ell).max(1) + extra_bit_rows;
        let mul_rows = self.mx.len().div_ceil(ell).max(1);
        let free_rows = self.free.len().div_ceil(ell).max(1);
        let bit_off = 0;
        let x_off = bit_rows * ell;
        let y_off = x_off + mul_rows * ell;
        let z_off = y_off + mul_rows * ell;
        let free_off = z_off + mul_rows * ell;
        let rows = bit_rows + 3 * mul_rows + free_rows;
        let mut w = vec![Fp::ZERO; rows * ell];
        w[bit_off..bit_off + self.bits.len()].copy_from_slice(&self.bits);
        w[x_off..x_off + self.mx.len()].copy_from_slice(&self.mx);
        w[y_off..y_off + self.my.len()].copy_from_slice(&self.my);
        w[z_off..z_off + self.mz.len()].copy_from_slice(&self.mz);
        w[free_off..free_off + self.free.len()].copy_from_slice(&self.free);
        let mut quads: Vec<QuadRow> = (0..bit_rows).map(|r| (r, r, r)).collect();
        for r in 0..mul_rows {
            quads.push((bit_rows + r, bit_rows + mul_rows + r, bit_rows + 2 * mul_rows + r));
        }
        let mut c = Compiled {
            ell,
            witness: w,
            quads,
            bit_off,
            x_off,
            y_off,
            z_off,
            free_off,
            rows,
            lin: vec![],
            n_mul: self.mx.len(),
            n_bits: self.bits.len(),
            n_free: self.free.len(),
        };
        c.lin = self.lin.iter().map(|(t, rhs)| (t.iter().map(|(v, k)| (c.pos(*v), *k)).collect(), *rhs)).collect();
        c
    }
}

/// Sparse linear statement over compiled positions.
pub struct SparseLin<'a> {
    pub rows: &'a [(Vec<(usize, Fp)>, Fp)],
}

impl<'a> SparseLin<'a> {
    pub fn apply(&self, r: &[Fx], v: &mut [Fx]) -> Fx {
        let mut rhs = Fx::ZERO;
        for (ri, (terms, b)) in r.iter().zip(self.rows) {
            for (idx, c) in terms {
                v[*idx] += ri.mul_base(*c);
            }
            rhs += ri.mul_base(*b);
        }
        rhs
    }
    pub fn check(&self, w: &[Fp]) -> Option<usize> {
        self.rows.iter().position(|(terms, b)| terms.iter().map(|(i, c)| w[*i] * *c).sum::<Fp>() != *b)
    }
}

/// Convenience wrapper implementing `LinearStatement` for a compiled system only.
pub struct CompiledStatement<'a> {
    pub c: &'a Compiled,
    pub tag: Vec<u8>,
}

impl<'a> LinearStatement for CompiledStatement<'a> {
    fn num_constraints(&self) -> usize {
        self.c.lin.len()
    }
    fn apply_transpose(&self, r: &[Fx], wit_len: usize) -> (Vec<Fx>, Fx) {
        let mut v = vec![Fx::ZERO; wit_len];
        let rhs = SparseLin { rows: &self.c.lin }.apply(r, &mut v);
        (v, rhs)
    }
    fn check(&self, w: &[Fp]) -> bool {
        SparseLin { rows: &self.c.lin }.check(w).is_none()
    }
    fn digest(&self) -> Vec<u8> {
        let mut d = self.tag.clone();
        d.extend((self.c.lin.len() as u64).to_le_bytes());
        d
    }
}
