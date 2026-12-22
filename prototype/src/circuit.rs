//! Decision circuit `DecCirc` in arithmetic encoding (bits as {0,1}; free affine maps;
//! one secure product per `Mul`). Mirrors lean/PQWOV/Circuit.lean + Protocol.lean (`decCirc`):
//! Wallace layers of 3:2 compressors (consecutive triples), ripple-carry final adder (proved in
//! Lean) or Sklansky parallel-prefix adder (tested against ripple), guard-bit drop, limb placement,
//! recombination and comparison with the public threshold τ.
//! Spec: spec/pq-wov-spec.md §4.5.

use num_bigint::BigUint;
use serde::Serialize;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum W {
    C(bool),
    V(usize),
}

#[derive(Clone, Debug)]
pub enum Node {
    Input { owner: usize, index: usize },
    Lin { terms: Vec<(i64, usize)>, c: i64 },
    Mul(usize, usize),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum Adder {
    Ripple,
    Sklansky,
}

pub struct Circuit {
    pub nodes: Vec<Node>,
    pub depth: Vec<u32>,
    /// number of *live* products (dead nodes are never evaluated)
    pub n_mul: usize,
    pub live: Vec<bool>,
    pub output: W,
    pub n_owners: usize,
    pub inputs_per_owner: usize,
}

#[derive(Clone, Debug, Serialize)]
pub struct CircuitStats {
    pub mul_gates: usize,
    pub mul_depth: u32,
    pub lin_nodes: usize,
    pub inputs: usize,
}

pub struct Builder {
    pub nodes: Vec<Node>,
    pub depth: Vec<u32>,
    pub n_mul: usize,
}

impl Builder {
    pub fn new() -> Builder {
        Builder { nodes: Vec::new(), depth: Vec::new(), n_mul: 0 }
    }

    fn push(&mut self, n: Node, d: u32) -> W {
        self.nodes.push(n);
        self.depth.push(d);
        W::V(self.nodes.len() - 1)
    }

    pub fn input(&mut self, owner: usize, index: usize) -> W {
        self.push(Node::Input { owner, index }, 0)
    }

    fn dep(&self, w: W) -> u32 {
        match w {
            W::C(_) => 0,
            W::V(i) => self.depth[i],
        }
    }

    /// Affine combination with constant folding; result must be a bit.
    pub fn lin(&mut self, terms: &[(i64, W)], c: i64) -> W {
        let mut c = c;
        let mut t: Vec<(i64, usize)> = Vec::new();
        for &(k, w) in terms {
            if k == 0 {
                continue;
            }
            match w {
                W::C(b) => c += k * (b as i64),
                W::V(i) => {
                    if let Some(e) = t.iter_mut().find(|e| e.1 == i) {
                        e.0 += k;
                    } else {
                        t.push((k, i));
                    }
                }
            }
        }
        t.retain(|e| e.0 != 0);
        if t.is_empty() {
            assert!(c == 0 || c == 1, "constant folding produced non-bit {c}");
            return W::C(c == 1);
        }
        if t.len() == 1 && t[0].0 == 1 && c == 0 {
            return W::V(t[0].1);
        }
        let d = t.iter().map(|e| self.depth[e.1]).max().unwrap();
        self.push(Node::Lin { terms: t, c }, d)
    }

    pub fn mul(&mut self, x: W, y: W) -> W {
        match (x, y) {
            (W::C(false), _) | (_, W::C(false)) => W::C(false),
            (W::C(true), o) | (o, W::C(true)) => o,
            (W::V(i), W::V(j)) => {
                if i == j {
                    return x; // x*x = x for bits
                }
                let d = self.dep(x).max(self.dep(y)) + 1;
                self.n_mul += 1;
                self.push(Node::Mul(i, j), d)
            }
        }
    }

    pub fn xor(&mut self, x: W, y: W) -> W {
        let m = self.mul(x, y);
        self.lin(&[(1, x), (1, y), (-2, m)], 0)
    }

    pub fn not(&mut self, x: W) -> W {
        self.lin(&[(-1, x)], 1)
    }

    /// Full adder: 2 products (xy and (x⊕y)c). Lean: `fa`, `fa_spec`.
    pub fn fa(&mut self, x: W, y: W, c: W) -> (W, W) {
        let m1 = self.mul(x, y);
        let t = self.lin(&[(1, x), (1, y), (-2, m1)], 0);
        let m2 = self.mul(t, c);
        let s = self.lin(&[(1, t), (1, c), (-2, m2)], 0);
        let co = self.lin(&[(1, m1), (1, m2)], 0);
        (s, co)
    }

    /// Ripple-carry adder mod 2^n. Lean: `ripple`, `ripple_mod`.
    pub fn ripple(&mut self, xs: &[W], ys: &[W]) -> Vec<W> {
        let mut c = W::C(false);
        let mut out = Vec::with_capacity(xs.len());
        for i in 0..xs.len() {
            let (s, co) = self.fa(xs[i], ys[i], c);
            out.push(s);
            c = co;
        }
        out
    }

    /// Sklansky parallel-prefix adder mod 2^n (depth O(log n)).
    pub fn sklansky(&mut self, xs: &[W], ys: &[W]) -> Vec<W> {
        let n = xs.len();
        let mut g: Vec<W> = Vec::with_capacity(n);
        let mut p: Vec<W> = Vec::with_capacity(n);
        for i in 0..n {
            let gi = self.mul(xs[i], ys[i]);
            let pi = self.lin(&[(1, xs[i]), (1, ys[i]), (-2, gi)], 0);
            g.push(gi);
            p.push(pi);
        }
        let p0 = p.clone();
        // prefix (G, P) over [0..i]
        let mut gg = g.clone();
        let mut pp = p.clone();
        let mut span = 1;
        while span < n {
            let mut ng = gg.clone();
            let mut np = pp.clone();
            for i in 0..n {
                if (i / span) % 2 == 1 {
                    let j = (i / span) * span - 1; // last index of the lower block
                    let t = self.mul(pp[i], gg[j]);
                    ng[i] = self.lin(&[(1, gg[i]), (1, t)], 0);
                    if span * 2 < n {
                        np[i] = self.mul(pp[i], pp[j]);
                    }
                }
            }
            gg = ng;
            pp = np;
            span *= 2;
        }
        let mut out = Vec::with_capacity(n);
        for i in 0..n {
            let carry_in = if i == 0 { W::C(false) } else { gg[i - 1] };
            out.push(self.xor(p0[i], carry_in));
        }
        out
    }

    fn final_add(&mut self, xs: &[W], ys: &[W], adder: Adder) -> Vec<W> {
        match adder {
            Adder::Ripple => self.ripple(xs, ys),
            Adder::Sklansky => self.sklansky(xs, ys),
        }
    }

    /// 3:2 compressor mod 2^n. Lean: `csa`, `csa_spec`.
    pub fn csa(&mut self, x: &[W], y: &[W], z: &[W]) -> (Vec<W>, Vec<W>) {
        let n = x.len();
        let mut s = Vec::with_capacity(n);
        let mut c = Vec::with_capacity(n);
        for i in 0..n {
            let (si, ci) = self.fa(x[i], y[i], z[i]);
            s.push(si);
            c.push(ci);
        }
        let mut sh = vec![W::C(false)];
        sh.extend_from_slice(&c[..n - 1]);
        (s, sh)
    }

    /// Multi-operand addition mod 2^n with Wallace layers. Lean: `layer`, `addMany`, `addMany_spec`.
    pub fn add_many(&mut self, n: usize, mut ops: Vec<Vec<W>>, adder: Adder) -> Vec<W> {
        while ops.len() >= 3 {
            let mut next = Vec::new();
            let mut i = 0;
            while i + 3 <= ops.len() {
                let (s, c) = self.csa(&ops[i], &ops[i + 1], &ops[i + 2]);
                next.push(s);
                next.push(c);
                i += 3;
            }
            while i < ops.len() {
                next.push(ops[i].clone());
                i += 1;
            }
            ops = next;
        }
        match ops.len() {
            0 => vec![W::C(false); n],
            1 => ops.pop().unwrap(),
            _ => {
                let y = ops.pop().unwrap();
                let x = ops.pop().unwrap();
                self.final_add(&x, &y, adder)
            }
        }
    }

    /// Comparator with a public threshold: [τ ≤ value(xs)] via the borrow chain of xs − τ
    /// (one product per bit). Lean: `fs`, `borrow`, `geqPub_spec`.
    pub fn geq_pub(&mut self, xs: &[W], tau: &BigUint) -> W {
        let mut beta = W::C(false);
        for (i, &x) in xs.iter().enumerate() {
            let t = tau.bit(i as u64);
            let m = self.mul(x, beta);
            beta = if t {
                // borrow' = !x || β = 1 - x + xβ
                self.lin(&[(-1, x), (1, m)], 1)
            } else {
                // borrow' = !x && β = β - xβ
                self.lin(&[(1, beta), (-1, m)], 0)
            };
        }
        self.not(beta)
    }
}

impl Builder {
    /// Log-depth comparator with a public threshold: borrow-out of `xs − τ` computed by a
    /// generate/propagate tree. With τ public, (g_i, p_i) are free: t_i = 1 ⇒ (¬x_i, x_i),
    /// t_i = 0 ⇒ (0, ¬x_i). Combining (G_hi + P_hi G_lo, P_hi P_lo) costs ≤ 2 products per node
    /// (G_hi and P_hi·G_lo are mutually exclusive, so OR = sum). Tested against `geq_pub`.
    pub fn geq_pub_tree(&mut self, xs: &[W], tau: &BigUint) -> W {
        let mut gp: Vec<(W, W)> = xs
            .iter()
            .enumerate()
            .map(|(i, &x)| {
                let nx = self.not(x);
                if tau.bit(i as u64) {
                    (nx, x)
                } else {
                    (W::C(false), nx)
                }
            })
            .collect();
        while gp.len() > 1 {
            let mut next = Vec::with_capacity(gp.len().div_ceil(2));
            let mut i = 0;
            while i + 1 < gp.len() {
                let (gl, pl) = gp[i];
                let (gh, ph) = gp[i + 1];
                let t = self.mul(ph, gl);
                let g = self.lin(&[(1, gh), (1, t)], 0);
                // the propagate of the top-most block is never needed
                let p = if i + 2 >= gp.len() && next.is_empty() && gp.len() == 2 {
                    W::C(false)
                } else {
                    self.mul(ph, pl)
                };
                next.push((g, p));
                i += 2;
            }
            if i < gp.len() {
                next.push(gp[i]);
            }
            gp = next;
        }
        let borrow = if xs.is_empty() { W::C(false) } else { gp[0].0 };
        self.not(borrow)
    }
}

impl Default for Builder {
    fn default() -> Self {
        Self::new()
    }
}

/// Shape of the decision circuit.
#[derive(Clone, Debug)]
pub struct DecShape {
    pub a: usize,
    pub k_limbs: usize,
    pub ell: usize,
    pub gamma: usize,
    pub beta: usize,
    pub width: usize,
}

/// Build `DecCirc`. Input (owner j, index k*ell + i) is bit i of trustee j's rounded share of limb k.
pub fn build_dec_circuit(sh: &DecShape, tau: &BigUint, adder: Adder) -> Circuit {
    assert!(tau.bits() <= sh.width as u64, "tau must be < 2^width");
    let mut b = Builder::new();
    let mut placed: Vec<Vec<W>> = Vec::new();
    for k in 0..sh.k_limbs {
        let ops: Vec<Vec<W>> = (0..sh.a)
            .map(|j| (0..sh.ell).map(|i| b.input(j, k * sh.ell + i)).collect())
            .collect();
        let sum = b.add_many(sh.ell, ops, adder);
        let limb = &sum[sh.gamma..]; // drop guard bits (Lean: bval_drop)
        let off = sh.beta * k;
        let mut v = vec![W::C(false); sh.width];
        for (i, w) in limb.iter().enumerate() {
            if off + i < sh.width {
                v[off + i] = *w;
            }
        }
        placed.push(v);
    }
    let wbits = b.add_many(sh.width, placed, adder);
    let out = match adder {
        Adder::Ripple => b.geq_pub(&wbits, tau),
        Adder::Sklansky => b.geq_pub_tree(&wbits, tau),
    };
    Circuit::finish(b, out, sh.a, sh.k_limbs * sh.ell)
}

impl Circuit {
    /// Freeze a builder: compute the live set (nodes reachable from the output).
    pub fn finish(b: Builder, output: W, n_owners: usize, inputs_per_owner: usize) -> Circuit {
        let mut live = vec![false; b.nodes.len()];
        if let W::V(o) = output {
            live[o] = true;
        }
        for i in (0..b.nodes.len()).rev() {
            if !live[i] {
                continue;
            }
            match &b.nodes[i] {
                Node::Input { .. } => {}
                Node::Lin { terms, .. } => {
                    for (_, j) in terms {
                        live[*j] = true;
                    }
                }
                Node::Mul(x, y) => {
                    live[*x] = true;
                    live[*y] = true;
                }
            }
        }
        // inputs are always "live" (they are provided by trustees)
        for (i, n) in b.nodes.iter().enumerate() {
            if matches!(n, Node::Input { .. }) {
                live[i] = true;
            }
        }
        let n_mul = b
            .nodes
            .iter()
            .enumerate()
            .filter(|(i, n)| live[*i] && matches!(n, Node::Mul(_, _)))
            .count();
        Circuit { nodes: b.nodes, depth: b.depth, n_mul, live, output, n_owners, inputs_per_owner }
    }

    pub fn stats(&self) -> CircuitStats {
        let mul_depth = self
            .nodes
            .iter()
            .enumerate()
            .filter(|(i, n)| self.live[*i] && matches!(n, Node::Mul(_, _)))
            .map(|(i, _)| self.depth[i])
            .max()
            .unwrap_or(0);
        CircuitStats {
            mul_gates: self.n_mul,
            mul_depth,
            lin_nodes: self
                .nodes
                .iter()
                .enumerate()
                .filter(|(i, n)| self.live[*i] && matches!(n, Node::Lin { .. }))
                .count(),
            inputs: self.n_owners * self.inputs_per_owner,
        }
    }

    /// Plaintext evaluation (= ideal decision MPC functionality F_DMPC).
    pub fn eval(&self, inputs: &[Vec<bool>]) -> bool {
        let mut val = vec![0i64; self.nodes.len()];
        for (i, n) in self.nodes.iter().enumerate() {
            val[i] = match n {
                Node::Input { owner, index } => inputs[*owner][*index] as i64,
                Node::Lin { terms, c } => terms.iter().map(|(k, j)| k * val[*j]).sum::<i64>() + c,
                Node::Mul(x, y) => val[*x] * val[*y],
            };
            debug_assert!(val[i] == 0 || val[i] == 1, "non-bit wire value");
        }
        match self.output {
            W::C(b) => b,
            W::V(i) => val[i] == 1,
        }
    }

    /// Node ids grouped by depth, creation order preserved (dataflow schedule).
    pub fn schedule(&self) -> Vec<(Vec<usize>, Vec<usize>)> {
        let dmax = self.depth.iter().copied().max().unwrap_or(0) as usize;
        let mut muls = vec![Vec::new(); dmax + 1];
        let mut others = vec![Vec::new(); dmax + 1];
        for (i, n) in self.nodes.iter().enumerate() {
            if !self.live[i] {
                continue;
            }
            let d = self.depth[i] as usize;
            match n {
                Node::Mul(_, _) => muls[d].push(i),
                _ => others[d].push(i),
            }
        }
        muls.into_iter().zip(others).collect()
    }
}

/// v0.2 direct-predicate DecCirc: the plaintext limbs already contain the public threshold shift
/// (S_k' = S_k + c_k with sum_k 2^(beta k) S_k' = W + 2^(L') - tau, width = L' + 1), so the circuit
/// is: per-limb a-operand sum mod 2^ell, drop gamma guard bits, place at beta*k, recombine,
/// output bit L' (= [tau <= W]). No comparator. Lean: `decCircDirect_correct`.
pub fn build_dec_circuit_direct(sh: &DecShape, adder: Adder) -> Circuit {
    let mut b = Builder::new();
    let mut placed: Vec<Vec<W>> = Vec::new();
    for k in 0..sh.k_limbs {
        let ops: Vec<Vec<W>> = (0..sh.a)
            .map(|j| (0..sh.ell).map(|i| b.input(j, k * sh.ell + i)).collect())
            .collect();
        let sum = b.add_many(sh.ell, ops, adder);
        let limb = &sum[sh.gamma..];
        let off = sh.beta * k;
        let mut v = vec![W::C(false); sh.width];
        for (i, w) in limb.iter().enumerate() {
            if off + i < sh.width {
                v[off + i] = *w;
            }
        }
        placed.push(v);
    }
    let wbits = b.add_many(sh.width, placed, adder);
    let out = wbits[sh.width - 1];
    Circuit::finish(b, out, sh.a, sh.k_limbs * sh.ell)
}

/// Baseline B1: the original WOV circuit (per-voter bit-decomposed contributions, balanced tree
/// of CGY ripple adders with growing width, comparison with τ) in the same gate model.
/// Owner i = voter i, inputs = the L_vote bits of x_i. WOV's subtractor uses zero-randomness
/// encryptions of τ (2 gates/bit); here the public-τ comparator (1 gate/bit) is used, so this
/// builder slightly *under*-counts WOV's C_tot = (2 L_vote + 1) n − 2.
pub fn build_wov_circuit(n: usize, lvote: usize, tau: &BigUint) -> Circuit {
    assert!(n.is_power_of_two());
    let mut b = Builder::new();
    let mut level: Vec<Vec<W>> =
        (0..n).map(|i| (0..lvote).map(|j| b.input(i, j)).collect()).collect();
    while level.len() > 1 {
        let mut next = Vec::with_capacity(level.len() / 2);
        for pair in level.chunks(2) {
            let mut x = pair[0].clone();
            let mut y = pair[1].clone();
            x.push(W::C(false));
            y.push(W::C(false));
            next.push(b.ripple(&x, &y));
        }
        level = next;
    }
    let out = b.geq_pub(&level[0], tau);
    Circuit::finish(b, out, n, lvote)
}

/// Bits (LSB first) of a u64 word.
pub fn word_bits(x: u64, n: usize) -> Vec<bool> {
    (0..n).map(|i| (x >> i) & 1 == 1).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::{Rng, SeedableRng};
    use rand_chacha::ChaCha20Rng;

    fn val(bits: &[bool]) -> u128 {
        bits.iter().enumerate().map(|(i, b)| (*b as u128) << i).sum()
    }

    #[test]
    fn adders_and_comparator_exhaustive_small() {
        for adder in [Adder::Ripple, Adder::Sklansky] {
            for n in 1..=5usize {
                for a in 1..=4usize {
                    let mut b = Builder::new();
                    let ops: Vec<Vec<W>> =
                        (0..a).map(|j| (0..n).map(|i| b.input(j, i)).collect()).collect();
                    let out = b.add_many(n, ops, adder);
                    let c = Circuit {
                        n_mul: b.n_mul,
                        live: vec![true; b.nodes.len()],
                        nodes: b.nodes.clone(),
                        depth: b.depth.clone(),
                        output: W::C(false),
                        n_owners: a,
                        inputs_per_owner: n,
                    };
                    let total = 1usize << (n * a);
                    for code in 0..total.min(4096) {
                        let inputs: Vec<Vec<bool>> = (0..a)
                            .map(|j| (0..n).map(|i| (code >> (j * n + i)) & 1 == 1).collect())
                            .collect();
                        // evaluate all nodes
                        let mut v = vec![0i64; c.nodes.len()];
                        for (i, nd) in c.nodes.iter().enumerate() {
                            v[i] = match nd {
                                Node::Input { owner, index } => inputs[*owner][*index] as i64,
                                Node::Lin { terms, c } => {
                                    terms.iter().map(|(k, j)| k * v[*j]).sum::<i64>() + c
                                }
                                Node::Mul(x, y) => v[*x] * v[*y],
                            };
                            assert!(v[i] == 0 || v[i] == 1);
                        }
                        let bits: Vec<bool> = out
                            .iter()
                            .map(|w| match w {
                                W::C(x) => *x,
                                W::V(i) => v[*i] == 1,
                            })
                            .collect();
                        let expect: u128 =
                            inputs.iter().map(|x| val(x)).sum::<u128>() % (1u128 << n);
                        assert_eq!(val(&bits), expect, "adder {adder:?} n={n} a={a}");
                    }
                }
            }
        }
    }

    #[test]
    fn tree_comparator_exhaustive() {
        for n in 1..=7usize {
            for tau in 0..(1u64 << n) {
                let mut b = Builder::new();
                let xs: Vec<W> = (0..n).map(|i| b.input(0, i)).collect();
                let o1 = b.geq_pub(&xs, &BigUint::from(tau));
                let o2 = b.geq_pub_tree(&xs, &BigUint::from(tau));
                let c1 = Circuit::finish(Builder { nodes: b.nodes.clone(), depth: b.depth.clone(), n_mul: 0 }, o1, 1, n);
                let c2 = Circuit::finish(b, o2, 1, n);
                for x in 0..(1u64 << n) {
                    let inp = vec![(0..n).map(|i| (x >> i) & 1 == 1).collect::<Vec<bool>>()];
                    assert_eq!(c1.eval(&inp), x >= tau);
                    assert_eq!(c2.eval(&inp), x >= tau, "n={n} tau={tau} x={x}");
                }
            }
        }
    }

    #[test]
    fn dec_circuit_random() {
        let mut rng = ChaCha20Rng::seed_from_u64(3);
        for adder in [Adder::Ripple, Adder::Sklansky] {
            for _ in 0..200 {
                let a = rng.gen_range(2..=5);
                let k = rng.gen_range(1..=3);
                let beta = rng.gen_range(2..=6);
                let ell_p = beta + 3;
                let gamma = 4;
                let ell = ell_p + gamma;
                let width = beta * k + 4;
                let sh = DecShape { a, k_limbs: k, ell, gamma, beta, width };
                // random limb sums S_k < 2^(beta+3); random shares with sum = g S + g/2 + eps
                let g = 1u64 << gamma;
                let mut inputs = vec![vec![false; k * ell]; a];
                let mut wsum = BigUint::from(0u32);
                for kk in 0..k {
                    let s: u64 = rng.gen_range(0..(1u64 << (beta + 2)));
                    wsum += BigUint::from(s) << (beta * kk);
                    let eps: i64 = rng.gen_range(-((g / 2) as i64)..((g / 2) as i64));
                    let target = ((g * s + g / 2) as i64 + eps) as u64;
                    let mut acc = 0u64;
                    for j in 0..a {
                        let h = if j + 1 < a {
                            rng.gen::<u64>() & ((1 << ell) - 1)
                        } else {
                            target.wrapping_sub(acc) & ((1 << ell) - 1)
                        };
                        acc = acc.wrapping_add(h);
                        for i in 0..ell {
                            inputs[j][kk * ell + i] = (h >> i) & 1 == 1;
                        }
                    }
                }
                for dt in [-1i64, 0, 1] {
                    let tau_i = (&wsum).clone();
                    let tau = if dt < 0 {
                        if tau_i == BigUint::from(0u32) {
                            continue;
                        }
                        tau_i - 1u32
                    } else {
                        tau_i + (dt as u32)
                    };
                    let c = build_dec_circuit(&sh, &tau, adder);
                    assert_eq!(c.eval(&inputs), tau <= wsum);
                }
            }
        }
    }
}
