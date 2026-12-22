//! Ligero commit-and-prove (Ames–Hazay–Ishai–Venkitasubramaniam, CCS'17) over Goldilocks with
//! F_{p^D} challenges (D = `field::EXT`; T003 default D = 5, feature `ext3` → T002 setting),
//! made non-interactive with a Fiat–Shamir hash chain (T003: SHA-512; `ext3`: SHA-256), supporting
//! several "shots" (proofs of different linear statements) on ONE witness commitment.
//!
//! * Witness: m rows of `ell` F_p entries. Quadratic constraints are row triples (x, y, z) with
//!   U_x ⊙ U_y = U_z on the message positions (bits are triples (i, i, i)).
//! * Encoding: each row is interpolated on the subgroup H_k (|H_k| = k_dom) with the message on the
//!   sub-subgroup H_ell and fresh random values elsewhere (degree < k_dom, k_dom − ell ≥ shots·t
//!   random points), then evaluated on the coset 7·L_n (rate k_dom/n).
//! * Blinding rows (CCS'17 §4.6): proximity (deg < k_dom), quadratic (deg < 2k_dom − 1, vanishing on
//!   H_ell) — both used ONLY in shot 0 — and one linear-test row per shot (deg < k_dom + ell − 1,
//!   message sum 0); each as D F_p rows because challenges live in F_{p^D}.
//! * Multi-shot security (T003 audit, `research/multishot-ligero.md`): joint ZK of all shots holds
//!   iff the cumulative opened columns stay within the masking budget (k_dom − ell ≥ shots·t) and no
//!   blinding row is used by two responses; checked by the exact rank test `multishot_rank_audit`.
//! * Soundness (CCS'17 Thm 4.3, Lemma 4.6, Lemma 4.8, Thm 4.6) with e < (n − k_dom)/4.
//! Spec: spec/pq-wov-spec.md §11, §14.

use crate::field::FieldRng;
use crate::field::{Fp, Fx, EXT};
use crate::ntt::{coset_eval, coset_eval_x, coset_interp, coset_interp_x, interp_subgroup_x, intt, ntt};
use rand::Rng;
use sha2::Digest;

#[cfg(feature = "ext3")]
pub type Hasher = sha2::Sha256;
#[cfg(feature = "ext3")]
pub const HLEN: usize = 32;
#[cfg(feature = "ext3")]
pub const SALT_LEN: usize = 16;
#[cfg(not(feature = "ext3"))]
pub type Hasher = sha2::Sha512;
#[cfg(not(feature = "ext3"))]
pub const HLEN: usize = 64;
#[cfg(not(feature = "ext3"))]
pub const SALT_LEN: usize = 32;

pub type H = [u8; HLEN];
pub type Salt = [u8; SALT_LEN];

pub fn fin(h: Hasher) -> H {
    let out = h.finalize();
    let mut a = [0u8; HLEN];
    a.copy_from_slice(&out);
    a
}

/// Domain-separated hash of arbitrary bytes to `H` (used by the protocol layer for digests).
pub fn hash_bytes(label: &str, data: &[u8]) -> H {
    let mut h = Hasher::new();
    h.update((label.len() as u32).to_le_bytes());
    h.update(label.as_bytes());
    h.update((data.len() as u64).to_le_bytes());
    h.update(data);
    fin(h)
}

// ------------------------------------------------------------------ transcript
/// Number of Fiat–Shamir squeezes (random-oracle evaluations deriving challenges) performed by this
/// process; measurement only (T007: counts the programmed points of the zero-knowledge simulator).
pub static SQUEEZES: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

#[derive(Clone)]
pub struct Transcript {
    state: H,
    ctr: u64,
}

impl Transcript {
    pub fn new(domain: &str) -> Transcript {
        let mut h = Hasher::new();
        h.update(b"PQWOV-Ligero-v3/");
        h.update(domain.as_bytes());
        Transcript { state: fin(h), ctr: 0 }
    }
    pub fn absorb(&mut self, label: &str, data: &[u8]) {
        let mut h = Hasher::new();
        h.update(self.state);
        h.update((label.len() as u32).to_le_bytes());
        h.update(label.as_bytes());
        h.update((data.len() as u64).to_le_bytes());
        h.update(data);
        self.state = fin(h);
        self.ctr = 0;
    }
    fn squeeze(&mut self) -> H {
        SQUEEZES.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let mut h = Hasher::new();
        h.update(self.state);
        h.update(b"squeeze");
        h.update(self.ctr.to_le_bytes());
        self.ctr += 1;
        fin(h)
    }
    pub fn fp(&mut self) -> Fp {
        loop {
            let b = self.squeeze();
            let x = u64::from_le_bytes(b[..8].try_into().unwrap());
            if x < crate::field::P {
                return Fp(x);
            }
        }
    }
    pub fn fx(&mut self) -> Fx {
        Fx::from_fn(|_| self.fp())
    }
    pub fn fx_vec(&mut self, n: usize) -> Vec<Fx> {
        (0..n).map(|_| self.fx()).collect()
    }
    /// Current chain value (for deriving protocol challenges from the same hash chain).
    pub fn state(&self) -> H {
        self.state
    }
    pub fn indices(&mut self, t: usize, n: usize) -> Vec<usize> {
        let mut out = Vec::with_capacity(t);
        let mut seen = std::collections::HashSet::new();
        while out.len() < t {
            let b = self.squeeze();
            for c in b.chunks(8) {
                let x = (u64::from_le_bytes(c.try_into().unwrap()) % n as u64) as usize;
                if seen.insert(x) {
                    out.push(x);
                    if out.len() == t {
                        break;
                    }
                }
            }
        }
        out
    }
}

pub fn fp_bytes(v: &[Fp]) -> Vec<u8> {
    let mut b = Vec::with_capacity(8 * v.len());
    for x in v {
        b.extend_from_slice(&x.0.to_le_bytes());
    }
    b
}
pub fn fx_bytes(v: &[Fx]) -> Vec<u8> {
    let mut b = Vec::with_capacity(8 * EXT * v.len());
    for x in v {
        for c in x.0.iter() {
            b.extend_from_slice(&c.0.to_le_bytes());
        }
    }
    b
}

// ------------------------------------------------------------------ merkle
fn hash2(a: &H, b: &H) -> H {
    let mut h = Hasher::new();
    h.update(b"node");
    h.update(a);
    h.update(b);
    fin(h)
}
fn leaf_hash(salt: &Salt, col: &[Fp]) -> H {
    let mut h = Hasher::new();
    h.update(b"leaf");
    h.update(salt);
    h.update(fp_bytes(col));
    fin(h)
}

pub struct Merkle {
    levels: Vec<Vec<H>>,
}
impl Merkle {
    fn build(leaves: Vec<H>) -> Merkle {
        let mut levels = vec![leaves];
        while levels.last().unwrap().len() > 1 {
            let prev = levels.last().unwrap();
            levels.push(prev.chunks(2).map(|c| hash2(&c[0], &c[1])).collect());
        }
        Merkle { levels }
    }
    fn root(&self) -> H {
        self.levels.last().unwrap()[0]
    }
    /// Multiproof: sibling hashes not derivable from the opened leaves, level by level.
    fn multiproof(&self, idx: &[usize]) -> Vec<H> {
        let mut known: std::collections::BTreeSet<usize> = idx.iter().copied().collect();
        let mut out = Vec::new();
        for lvl in &self.levels[..self.levels.len() - 1] {
            let mut next = std::collections::BTreeSet::new();
            for &i in &known {
                let sib = i ^ 1;
                if !known.contains(&sib) {
                    out.push(lvl[sib]);
                }
                next.insert(i >> 1);
            }
            known = next;
        }
        out
    }
}
fn verify_multiproof(root: &H, n: usize, leaves: &[(usize, H)], proof: &[H]) -> bool {
    let mut known: std::collections::BTreeMap<usize, H> = leaves.iter().copied().collect();
    let mut pi = 0;
    let mut size = n;
    while size > 1 {
        let mut next = std::collections::BTreeMap::new();
        let keys: Vec<usize> = known.keys().copied().collect();
        for i in keys {
            if next.contains_key(&(i >> 1)) {
                continue;
            }
            let sib = i ^ 1;
            let sh = match known.get(&sib) {
                Some(h) => *h,
                None => {
                    if pi >= proof.len() {
                        return false;
                    }
                    pi += 1;
                    proof[pi - 1]
                }
            };
            let me = known[&i];
            let parent = if i & 1 == 0 { hash2(&me, &sh) } else { hash2(&sh, &me) };
            next.insert(i >> 1, parent);
        }
        known = next;
        size /= 2;
    }
    pi == proof.len() && known.get(&0) == Some(root)
}

// ------------------------------------------------------------------ parameters
#[derive(Clone, Copy, Debug, serde::Serialize)]
pub struct Params {
    pub ell: usize,
    pub k_dom: usize,
    pub n: usize,
    pub t: usize,
    pub shots: usize,
}

impl Params {
    /// Choose parameters: ell message entries per row, t column queries per shot, rate 1/4,
    /// enough random padding for `shots` proofs (masking budget k_dom − ell ≥ shots·t).
    pub fn new(ell: usize, t: usize, shots: usize) -> Params {
        let mut k_dom = ell.next_power_of_two();
        while k_dom < ell + shots * t {
            k_dom *= 2;
        }
        Params { ell, k_dom, n: 4 * k_dom, t, shots }
    }
    /// log2 of the Ligero soundness bound per proof attempt (CCS'17 Thm 4.6 with |F| = p^D,
    /// e = floor((n − k)/4) − 1, k = k_dom (degree bound)).
    pub fn soundness_log2(&self) -> f64 {
        let n = self.n as f64;
        let k = self.k_dom as f64;
        let e = ((self.n - self.k_dom) / 4 - 1) as f64;
        let log_f = 64.0 * EXT as f64 - 1e-9;
        let t = self.t as i32;
        let term1 = (e + 6.0) * 2f64.powf(-log_f);
        let term2 = (1.0 - e / n).powi(t);
        let term3 = 5.0 * ((e + 2.0 * k) / n).powi(t);
        (term1 + term2 + term3).log2()
    }
    /// Round-by-round soundness error (max over the two verifier rounds; CCS'17 terms; the
    /// field round also covers the blinding-offset events, ≤ 3/|F|): used with CMS19 Thm 8.6.
    pub fn rbr_log2(&self) -> f64 {
        let n = self.n as f64;
        let k = self.k_dom as f64;
        let e = ((self.n - self.k_dom) / 4 - 1) as f64;
        let log_f = 64.0 * EXT as f64 - 1e-9;
        let field = ((e + 9.0) * 2f64.powf(-log_f)).log2();
        let query = ((1.0 - e / n).powi(self.t as i32) + 5.0 * ((e + 2.0 * k) / n).powi(self.t as i32)).log2();
        field.max(query)
    }
    /// Number of blinding rows (F_p rows): proximity D, quadratic D, linear D per shot.
    pub fn blind_rows(&self) -> usize {
        EXT * (2 + self.shots)
    }
}

// ------------------------------------------------------------------ witness / constraints
/// Linear constraint system  sum_v A[c][v] x_v = rhs[c]  over F_p, given implicitly by an
/// "apply transposed" oracle: for a challenge vector r (length = number of constraints) return
/// (r^T A as a dense vector over witness positions, r^T rhs).
pub trait LinearStatement {
    fn num_constraints(&self) -> usize;
    fn apply_transpose(&self, r: &[Fx], wit_len: usize) -> (Vec<Fx>, Fx);
    /// Prover-side sanity: evaluate all constraints on the witness (true iff satisfied).
    fn check(&self, w: &[Fp]) -> bool;
    fn digest(&self) -> Vec<u8>;
}

/// Quadratic constraint on rows: U_x ⊙ U_y − U_z = 0 on H_ell.
pub type QuadRow = (usize, usize, usize);

pub fn bit_rows(m_bits: usize) -> Vec<QuadRow> {
    (0..m_bits).map(|i| (i, i, i)).collect()
}

pub struct Committed {
    pub params: Params,
    pub m: usize,
    pub quads: Vec<QuadRow>,
    rows_coef: Vec<Vec<Fp>>,  // witness rows (degree < k_dom)
    rows_eval: Vec<Vec<Fp>>,  // witness rows on the coset
    blind_coef: Vec<Vec<Fp>>, // [prox (D) | quad (D) | lin shot 0 (D) | lin shot 1 (D) ...]
    blind_eval: Vec<Vec<Fp>>,
    salts: Vec<Salt>,
    tree: Merkle,
    pub root: H,
    pub witness: Vec<Fp>,
    shots_used: usize,
}

fn h_points(k_dom: usize, ell: usize) -> usize {
    k_dom / ell // stride of H_ell inside H_k
}

fn encode_row<R: Rng>(rng: &mut R, p: &Params, msg: &[Fp]) -> (Vec<Fp>, Vec<Fp>) {
    let stride = h_points(p.k_dom, p.ell);
    let mut vals = vec![Fp::ZERO; p.k_dom];
    for i in 0..p.k_dom {
        if i % stride == 0 && i / stride < msg.len() {
            vals[i] = msg[i / stride];
        } else if i % stride == 0 {
            vals[i] = Fp::ZERO;
        } else {
            vals[i] = rng.fp();
        }
    }
    // values on H_k (natural order w^i) -> coefficients
    intt(&mut vals);
    let coef = vals;
    let eval = coset_eval(&coef, p.n, Fp::generator());
    (coef, eval)
}

/// Random polynomial of degree < deg (no constraint).
fn rand_poly<R: Rng>(rng: &mut R, deg: usize) -> Vec<Fp> {
    (0..deg).map(|_| rng.fp()).collect()
}

/// Sum of a polynomial over H_ell: ell * (sum of coefficients with index ≡ 0 mod ell).
fn sum_over_h(coef: &[Fx], ell: usize) -> Fx {
    let mut s = Fx::ZERO;
    let mut i = 0;
    while i < coef.len() {
        s += coef[i];
        i += ell;
    }
    s.mul_base(Fp::new(ell as u64))
}
fn sum_over_h_base(coef: &[Fp], ell: usize) -> Fp {
    let mut s = Fp::ZERO;
    let mut i = 0;
    while i < coef.len() {
        s += coef[i];
        i += ell;
    }
    s * Fp::new(ell as u64)
}

/// Vanishing on H_ell <=> p mod (X^ell - 1) == 0 <=> folded coefficient sums are zero.
fn vanishes_on_h(coef: &[Fx], ell: usize) -> bool {
    let mut fold = vec![Fx::ZERO; ell];
    for (i, c) in coef.iter().enumerate() {
        fold[i % ell] += *c;
    }
    fold.iter().all(|x| x.is_zero())
}

fn fx_of(rows: &[Vec<Fp>], off: usize, j: usize) -> Fx {
    Fx::from_fn(|c| rows[off + c][j])
}

impl Committed {
    /// Commit to a witness (length m*ell); rows [0, m_bits) must be bits.
    pub fn commit<R: Rng>(rng: &mut R, params: Params, witness: Vec<Fp>, m_bits: usize) -> Committed {
        Committed::commit_quads(rng, params, witness, bit_rows(m_bits))
    }

    /// Commit to a witness with general quadratic row constraints.
    pub fn commit_quads<R: Rng>(rng: &mut R, params: Params, witness: Vec<Fp>, quads: Vec<QuadRow>) -> Committed {
        let ell = params.ell;
        assert!(witness.len() % ell == 0);
        assert!(params.k_dom >= ell + params.shots * params.t, "masking budget k_dom - ell >= shots*t violated");
        let m = witness.len() / ell;
        assert!(quads.iter().all(|&(x, y, z)| x < m && y < m && z < m));
        let mut rows_coef = Vec::with_capacity(m);
        let mut rows_eval = Vec::with_capacity(m);
        for i in 0..m {
            let (c, e) = encode_row(rng, &params, &witness[i * ell..(i + 1) * ell]);
            rows_coef.push(c);
            rows_eval.push(e);
        }
        // blinding rows
        let g = Fp::generator();
        let mut blind_coef = Vec::new();
        // proximity: D random rows of degree < k_dom
        for _ in 0..EXT {
            blind_coef.push(rand_poly(rng, params.k_dom));
        }
        // quadratic: degree < 2k-1, vanishing on H_ell: (X^ell - 1) * random(deg < 2k-1-ell)
        for _ in 0..EXT {
            let r = rand_poly(rng, 2 * params.k_dom - 1 - ell);
            let mut c = vec![Fp::ZERO; 2 * params.k_dom - 1];
            for (i, x) in r.iter().enumerate() {
                c[i + ell] += *x;
                c[i] -= *x;
            }
            blind_coef.push(c);
        }
        // linear: per shot, degree < k + ell - 1 with zero sum over H_ell
        for _ in 0..params.shots {
            for _ in 0..EXT {
                let mut c = rand_poly(rng, params.k_dom + ell - 1);
                let s = sum_over_h_base(&c, ell);
                // fix coefficient 0 to make the H-sum vanish
                c[0] -= s * Fp::new(ell as u64).inv();
                blind_coef.push(c);
            }
        }
        let blind_eval: Vec<Vec<Fp>> = blind_coef.iter().map(|c| coset_eval(c, params.n, g)).collect();
        let mut salts = Vec::with_capacity(params.n);
        let mut leaves = Vec::with_capacity(params.n);
        for j in 0..params.n {
            let mut s = [0u8; SALT_LEN];
            rng.fill(&mut s[..]);
            let col: Vec<Fp> = rows_eval.iter().chain(blind_eval.iter()).map(|r| r[j]).collect();
            leaves.push(leaf_hash(&s, &col));
            salts.push(s);
        }
        let tree = Merkle::build(leaves);
        let root = tree.root();
        Committed {
            params,
            m,
            quads,
            rows_coef,
            rows_eval,
            blind_coef,
            blind_eval,
            salts,
            tree,
            root,
            witness,
            shots_used: 0,
        }
    }

    fn column(&self, j: usize) -> Vec<Fp> {
        self.rows_eval.iter().chain(self.blind_eval.iter()).map(|r| r[j]).collect()
    }
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct Opening {
    pub idx: Vec<usize>,
    pub cols: Vec<Vec<Fp>>,
    pub salts: Vec<Salt>,
    #[serde(with = "hser")]
    pub merkle: Vec<H>,
}

/// serde helpers for 64-byte digests (serde implements arrays only up to 32).
pub mod hser {
    use super::{H, HLEN};
    use serde::{Deserialize, Deserializer, Serialize, Serializer};
    pub fn serialize<S: Serializer>(v: &[H], s: S) -> Result<S::Ok, S::Error> {
        let vv: Vec<Vec<u8>> = v.iter().map(|h| h.to_vec()).collect();
        vv.serialize(s)
    }
    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<Vec<H>, D::Error> {
        let vv: Vec<Vec<u8>> = Vec::deserialize(d)?;
        Ok(vv
            .into_iter()
            .map(|x| {
                let mut h = [0u8; HLEN];
                h.copy_from_slice(&x);
                h
            })
            .collect())
    }
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct ShotProof {
    pub shot: usize,
    pub prox: Option<Vec<Fx>>, // coefficients, degree < k_dom (shot 0 only)
    pub quad: Option<Vec<Fx>>, // degree < 2k-1 (shot 0 only)
    pub lin: Vec<Fx>,          // degree < k + ell - 1
    pub open: Opening,
}

impl ShotProof {
    pub fn bytes(&self) -> usize {
        let fe = 8 * EXT;
        let mut b = fe * self.lin.len();
        if let Some(p) = &self.prox {
            b += fe * p.len();
        }
        if let Some(q) = &self.quad {
            b += fe * q.len();
        }
        b += self.open.cols.iter().map(|c| 8 * c.len() + SALT_LEN).sum::<usize>();
        b += HLEN * self.open.merkle.len() + 4 * self.open.idx.len();
        b
    }
}

/// Interpolate a challenge-weighted row vector (one row of length ell) on H_ell and evaluate on
/// the coset (returns evaluations) — used for the linear test.
fn lin_row_eval(rvec: &[Fx], p: &Params) -> Vec<Fx> {
    let coef = interp_subgroup_x(rvec);
    coset_eval_x(&coef, p.n, Fp::generator())
}

/// Column index layout: [witness m | prox D | quad D | lin shot0 D | lin shot1 D | ...].
fn off_prox(m: usize) -> usize {
    m
}
fn off_quad(m: usize) -> usize {
    m + EXT
}
fn off_lin(m: usize, shot: usize) -> usize {
    m + 2 * EXT + EXT * shot
}

pub fn prove_shot<R: Rng>(
    _rng: &mut R,
    c: &mut Committed,
    stmt: &dyn LinearStatement,
    tr: &mut Transcript,
) -> ShotProof {
    let p = c.params;
    let shot = c.shots_used;
    assert!(shot < p.shots, "ZK budget exhausted");
    c.shots_used += 1;
    debug_assert!(stmt.check(&c.witness), "statement not satisfied by witness");
    tr.absorb("root", &c.root);
    tr.absorb("stmt", &stmt.digest());
    tr.absorb("shot", &(shot as u64).to_le_bytes());
    let g = Fp::generator();
    let ell = p.ell;
    // ---- proximity + quadratic (shot 0 only: their blinding rows are single-use)
    let (prox, quad) = if shot == 0 {
        let rp = tr.fx_vec(c.m);
        let mut w = vec![Fx::ZERO; p.k_dom];
        for i in 0..c.m {
            for (k, x) in c.rows_coef[i].iter().enumerate() {
                w[k] += rp[i].mul_base(*x);
            }
        }
        for (k, wk) in w.iter_mut().enumerate() {
            *wk += fx_of(&c.blind_coef, 0, k);
        }
        let rq = tr.fx_vec(c.quads.len());
        // evaluate sum r_q (U_x U_y - U_z) + blind on the coset, interpolate
        let mut ev = vec![Fx::ZERO; p.n];
        for (qi, &(x, y, z)) in c.quads.iter().enumerate() {
            for j in 0..p.n {
                let v = c.rows_eval[x][j] * c.rows_eval[y][j] - c.rows_eval[z][j];
                ev[j] += rq[qi].mul_base(v);
            }
        }
        for (j, e) in ev.iter_mut().enumerate() {
            *e += fx_of(&c.blind_eval, EXT, j);
        }
        let mut qc = coset_interp_x(&ev, g);
        qc.truncate(2 * p.k_dom - 1);
        tr.absorb("prox", &fx_bytes(&w));
        tr.absorb("quad", &fx_bytes(&qc));
        (Some(w), Some(qc))
    } else {
        (None, None)
    };
    // ---- linear test
    let rl = tr.fx_vec(stmt.num_constraints());
    let (rta, _rhs) = stmt.apply_transpose(&rl, c.m * ell);
    let mut ev = vec![Fx::ZERO; p.n];
    for i in 0..c.m {
        let row = &rta[i * ell..(i + 1) * ell];
        if row.iter().all(|x| x.is_zero()) {
            continue;
        }
        let re = lin_row_eval(row, &p);
        for j in 0..p.n {
            ev[j] += re[j].mul_base(c.rows_eval[i][j]);
        }
    }
    let bi = 2 * EXT + EXT * shot;
    for (j, e) in ev.iter_mut().enumerate() {
        *e += fx_of(&c.blind_eval, bi, j);
    }
    let mut lc = coset_interp_x(&ev, g);
    lc.truncate(p.k_dom + ell - 1);
    tr.absorb("lin", &fx_bytes(&lc));
    // ---- column openings
    let idx = tr.indices(p.t, p.n);
    let cols = idx.iter().map(|&j| c.column(j)).collect();
    let salts = idx.iter().map(|&j| c.salts[j]).collect();
    let merkle = c.tree.multiproof(&idx);
    ShotProof { shot, prox, quad, lin: lc, open: Opening { idx, cols, salts, merkle } }
}

pub struct VerifierCtx {
    pub params: Params,
    pub m: usize,
    pub quads: Vec<QuadRow>,
    pub root: H,
}

impl VerifierCtx {
    pub fn new(params: Params, m: usize, m_bits: usize, root: H) -> VerifierCtx {
        VerifierCtx { params, m, quads: bit_rows(m_bits), root }
    }
}

pub fn verify_shot(
    v: &VerifierCtx,
    stmt: &dyn LinearStatement,
    pr: &ShotProof,
    tr: &mut Transcript,
) -> Result<(), String> {
    let p = v.params;
    let ell = p.ell;
    tr.absorb("root", &v.root);
    tr.absorb("stmt", &stmt.digest());
    tr.absorb("shot", &(pr.shot as u64).to_le_bytes());
    if pr.shot >= p.shots {
        return Err("shot index beyond the masking budget".into());
    }
    let width = v.m + p.blind_rows();
    let (rp, rq) = if pr.shot == 0 {
        let rp = tr.fx_vec(v.m);
        let rq = tr.fx_vec(v.quads.len());
        let w = pr.prox.as_ref().ok_or("missing prox")?;
        let q = pr.quad.as_ref().ok_or("missing quad")?;
        if w.len() != p.k_dom || q.len() != 2 * p.k_dom - 1 {
            return Err("bad degree".into());
        }
        if !vanishes_on_h(q, ell) {
            return Err("quadratic test: p0 does not vanish on H_ell".into());
        }
        tr.absorb("prox", &fx_bytes(w));
        tr.absorb("quad", &fx_bytes(q));
        (Some(rp), Some(rq))
    } else {
        if pr.prox.is_some() || pr.quad.is_some() {
            return Err("unexpected prox/quad".into());
        }
        (None, None)
    };
    let rl = tr.fx_vec(stmt.num_constraints());
    let (rta, rhs) = stmt.apply_transpose(&rl, v.m * ell);
    if pr.lin.len() != p.k_dom + ell - 1 {
        return Err("bad lin degree".into());
    }
    if sum_over_h(&pr.lin, ell) != rhs {
        return Err("linear test: sum over H_ell != r^T b".into());
    }
    tr.absorb("lin", &fx_bytes(&pr.lin));
    let idx = tr.indices(p.t, p.n);
    if idx != pr.open.idx {
        return Err("column indices mismatch".into());
    }
    if pr.open.cols.len() != idx.len() || pr.open.salts.len() != idx.len() {
        return Err("bad opening length".into());
    }
    // merkle
    if pr.open.cols.iter().any(|c| c.len() != width) {
        return Err("bad column width".into());
    }
    let leaves: Vec<(usize, H)> = pr
        .open
        .idx
        .iter()
        .zip(&pr.open.cols)
        .zip(&pr.open.salts)
        .map(|((&j, c), s)| (j, leaf_hash(s, c)))
        .collect();
    if !verify_multiproof(&v.root, p.n, &leaves, &pr.open.merkle) {
        return Err("merkle verification failed".into());
    }
    // Evaluate everything on the whole coset by NTT (O(n log n) per polynomial) and index the opened
    // points: identical checks to direct evaluation, much cheaper when t·deg > n·log n.
    let mut lin_at = vec![Fx::ZERO; idx.len()];
    for i in 0..v.m {
        let row = &rta[i * ell..(i + 1) * ell];
        if row.iter().all(|x| x.is_zero()) {
            continue;
        }
        let re = lin_row_eval(row, &p);
        for (q, (&j, col)) in idx.iter().zip(&pr.open.cols).enumerate() {
            lin_at[q] += re[j].mul_base(col[i]);
        }
    }
    let g = Fp::generator();
    let lin_ev = coset_eval_x(&pr.lin, p.n, g);
    let prox_ev = pr.prox.as_ref().map(|w| coset_eval_x(w, p.n, g));
    let quad_ev = pr.quad.as_ref().map(|q| coset_eval_x(q, p.n, g));
    let bi = off_lin(v.m, pr.shot);
    for (q, (&j, col)) in idx.iter().zip(&pr.open.cols).enumerate() {
        let expect = lin_at[q] + Fx::from_fn(|c| col[bi + c]);
        if lin_ev[j] != expect {
            return Err(format!("linear test: column {} inconsistent", idx[q]));
        }
        if let (Some(rp), Some(rq)) = (&rp, &rq) {
            let mut acc = Fx::from_fn(|c| col[off_prox(v.m) + c]);
            for i in 0..v.m {
                acc += rp[i].mul_base(col[i]);
            }
            if prox_ev.as_ref().unwrap()[j] != acc {
                return Err(format!("proximity test: column {} inconsistent", idx[q]));
            }
            let mut qa = Fx::from_fn(|c| col[off_quad(v.m) + c]);
            for (qi, &(a, b, z)) in v.quads.iter().enumerate() {
                qa += rq[qi].mul_base(col[a] * col[b] - col[z]);
            }
            if quad_ev.as_ref().unwrap()[j] != qa {
                return Err(format!("quadratic test: column {} inconsistent", idx[q]));
            }
        }
    }
    Ok(())
}

/// Convenience: dense sparse-row linear statement (used in tests and small relations).
pub struct SparseStatement {
    pub rows: Vec<(Vec<(usize, Fp)>, Fp)>,
    pub tag: Vec<u8>,
}

impl LinearStatement for SparseStatement {
    fn num_constraints(&self) -> usize {
        self.rows.len()
    }
    fn apply_transpose(&self, r: &[Fx], wit_len: usize) -> (Vec<Fx>, Fx) {
        let mut v = vec![Fx::ZERO; wit_len];
        let mut rhs = Fx::ZERO;
        for (ri, (terms, b)) in r.iter().zip(&self.rows) {
            for (idx, c) in terms {
                v[*idx] += ri.mul_base(*c);
            }
            rhs += ri.mul_base(*b);
        }
        (v, rhs)
    }
    fn check(&self, w: &[Fp]) -> bool {
        self.rows.iter().all(|(terms, b)| terms.iter().map(|(i, c)| w[*i] * *c).sum::<Fp>() == *b)
    }
    fn digest(&self) -> Vec<u8> {
        let mut h = Hasher::new();
        h.update(&self.tag);
        for (terms, b) in &self.rows {
            for (i, c) in terms {
                h.update((*i as u64).to_le_bytes());
                h.update(c.0.to_le_bytes());
            }
            h.update(b.0.to_le_bytes());
        }
        h.finalize().to_vec()
    }
}

#[allow(dead_code)]
fn _unused() {
    let mut v = vec![Fp::ZERO; 2];
    ntt(&mut v);
    let _ = coset_interp(&v, Fp::ONE);
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::SeedableRng;
    use rand_chacha::ChaCha20Rng;

    fn setup(m_bits: usize, m_field: usize, p: &Params, rng: &mut ChaCha20Rng) -> Vec<Fp> {
        let mut w = Vec::new();
        for _ in 0..m_bits * p.ell {
            w.push(Fp::new(rng.gen::<bool>() as u64));
        }
        for _ in 0..m_field * p.ell {
            w.push(rng.fp());
        }
        w
    }

    #[test]
    fn ligero_complete_sound_two_shots() {
        let mut rng = ChaCha20Rng::seed_from_u64(9);
        let p = Params::new(64, 20, 2);
        let w = setup(2, 1, &p, &mut rng);
        // statements: x0 + x1 = w0 + w1 ; 3*x5 - x70 = ...
        let s1 = SparseStatement {
            rows: vec![
                (vec![(0, Fp::ONE), (1, Fp::ONE)], w[0] + w[1]),
                (vec![(5, Fp(3)), (130, -Fp::ONE)], Fp(3) * w[5] - w[130]),
            ],
            tag: b"s1".to_vec(),
        };
        let s2 = SparseStatement { rows: vec![(vec![(150, Fp(7))], Fp(7) * w[150])], tag: b"s2".to_vec() };
        let mut c = Committed::commit(&mut rng, p, w.clone(), 2);
        let mut tp = Transcript::new("test");
        let pr1 = prove_shot(&mut rng, &mut c, &s1, &mut tp);
        let pr2 = prove_shot(&mut rng, &mut c, &s2, &mut tp);
        let v = VerifierCtx::new(p, c.m, 2, c.root);
        let mut tv = Transcript::new("test");
        verify_shot(&v, &s1, &pr1, &mut tv).unwrap();
        verify_shot(&v, &s2, &pr2, &mut tv).unwrap();
        // wrong statement must fail
        let bad = SparseStatement { rows: vec![(vec![(150, Fp(7))], Fp(7) * w[150] + Fp::ONE)], tag: b"s2".to_vec() };
        let mut tv = Transcript::new("test");
        verify_shot(&v, &s1, &pr1, &mut tv).unwrap();
        assert!(verify_shot(&v, &bad, &pr2, &mut tv).is_err());
        // tampered column must fail
        let mut prt = pr1.clone();
        prt.open.cols[0][0] = prt.open.cols[0][0] + Fp::ONE;
        let mut tv = Transcript::new("test");
        assert!(verify_shot(&v, &s1, &prt, &mut tv).is_err());
    }

    #[test]
    fn ligero_rejects_non_bit_witness() {
        let mut rng = ChaCha20Rng::seed_from_u64(10);
        let p = Params::new(64, 20, 1);
        let mut w = setup(1, 1, &p, &mut rng);
        w[3] = Fp(2); // not a bit in the bit block
        let s = SparseStatement { rows: vec![(vec![(3, Fp::ONE)], Fp(2))], tag: b"x".to_vec() };
        let mut c = Committed::commit(&mut rng, p, w, 1);
        let mut tp = Transcript::new("t");
        let pr = prove_shot(&mut rng, &mut c, &s, &mut tp);
        let v = VerifierCtx::new(p, c.m, 1, c.root);
        let mut tv = Transcript::new("t");
        assert!(verify_shot(&v, &s, &pr, &mut tv).is_err());
    }
}

// =====================================================================================
// T003 multi-shot audit: exact linear-algebra leakage test on real transcripts.
// Secret coordinates X = (witness messages | witness padding | blinding coefficients).
// For fixed challenges and query sets every non-quadratic disclosure is linear in X, so the
// disclosure map is a matrix M = [M_W | M_R]. The linear part of the transcript is independent of
// the witness iff range(M_W) ⊆ range(M_R) iff rank(M) = rank(M_R) (masking lemma, Lean
// `PQWOVProb.disclosure_masking`). leak = rank(M) − rank(M_R) counts exactly-revealed witness
// functionals. The quadratic response is handled analytically (single-use (X^ell−1)·r blinding).
// =====================================================================================
#[cfg(test)]
mod multishot_audit {
    use super::*;
    use rand::SeedableRng;
    use rand_chacha::ChaCha20Rng;

    /// Protocol variants (V1 = implemented protocol; V2–V4 deliberately broken controls).
    #[derive(Clone, Copy, PartialEq, Debug)]
    pub enum Variant {
        Implemented,
        SharedLinearBlinding,
        ProxInEveryShot,
    }

    pub struct Layout {
        pub p: Params,
        pub m: usize,
        pub nw: usize, // message coordinates (secret witness)
        pub nx: usize, // total coordinates
    }

    impl Layout {
        pub fn new(p: Params, m: usize) -> Layout {
            let k = p.k_dom;
            let ell = p.ell;
            let nw = m * ell;
            let nx = m * k + EXT * k + EXT * (2 * k - 1 - ell) + EXT * p.shots * (k + ell - 2);
            Layout { p, m, nw, nx }
        }
        /// index of message coordinate (row i, position c) — first block
        fn msg(&self, i: usize, c: usize) -> usize {
            i * self.p.ell + c
        }
        /// padding coordinates for row i: after all messages
        fn pad(&self, i: usize, r: usize) -> usize {
            self.nw + i * (self.p.k_dom - self.p.ell) + r
        }
        fn prox(&self, comp: usize, d: usize) -> usize {
            self.m * self.p.k_dom + comp * self.p.k_dom + d
        }
        fn quad(&self, comp: usize, d: usize) -> usize {
            let k = self.p.k_dom;
            self.m * k + EXT * k + comp * (2 * k - 1 - self.p.ell) + d
        }
        fn lin(&self, shot: usize, comp: usize, d: usize) -> usize {
            let k = self.p.k_dom;
            let ell = self.p.ell;
            self.m * k + EXT * k + EXT * (2 * k - 1 - ell) + (shot * EXT + comp) * (k + ell - 2) + d
        }
    }

    pub struct Chal {
        pub rp: Vec<Fx>,
        pub rl: Vec<Vec<Fx>>, // per shot: r^T A rows (dense over witness positions)
        pub idx: Vec<Vec<usize>>,
    }

    /// Rows (H_k values) of witness row i from coordinates.
    fn row_values(l: &Layout, x: &[Fp], i: usize) -> Vec<Fp> {
        let p = l.p;
        let stride = p.k_dom / p.ell;
        let mut vals = vec![Fp::ZERO; p.k_dom];
        let mut r = 0;
        for (pos, v) in vals.iter_mut().enumerate() {
            if pos % stride == 0 {
                *v = x[l.msg(i, pos / stride)];
            } else {
                *v = x[l.pad(i, r)];
                r += 1;
            }
        }
        vals
    }

    /// All linear disclosures (as F_p values) for coordinates x, challenges ch, variant v.
    pub fn disclose(l: &Layout, x: &[Fp], ch: &Chal, v: Variant) -> Vec<Fp> {
        let p = l.p;
        let k = p.k_dom;
        let ell = p.ell;
        let g = Fp::generator();
        let mut out = Vec::new();
        // witness rows
        let mut coefs = Vec::new();
        let mut evals = Vec::new();
        for i in 0..l.m {
            let mut vals = row_values(l, x, i);
            intt(&mut vals);
            evals.push(coset_eval(&vals, p.n, g));
            coefs.push(vals);
        }
        // blinding rows
        let prox: Vec<Vec<Fp>> = (0..EXT).map(|c| (0..k).map(|d| x[l.prox(c, d)]).collect()).collect();
        let quad: Vec<Vec<Fp>> = (0..EXT)
            .map(|c| {
                let r: Vec<Fp> = (0..2 * k - 1 - ell).map(|d| x[l.quad(c, d)]).collect();
                let mut q = vec![Fp::ZERO; 2 * k - 1];
                for (i, xi) in r.iter().enumerate() {
                    q[i + ell] += *xi;
                    q[i] -= *xi;
                }
                q
            })
            .collect();
        let lin: Vec<Vec<Vec<Fp>>> = (0..p.shots)
            .map(|s| {
                (0..EXT)
                    .map(|c| {
                        let mut q = vec![Fp::ZERO; k + ell - 1];
                        for d in 1..k + ell - 1 {
                            q[d] = x[l.lin(s, c, d - 1)];
                        }
                        // zero H-sum: c0 = −Σ_{i ≡ 0 mod ell, i > 0} c_i
                        let mut acc = Fp::ZERO;
                        let mut i = ell;
                        while i < q.len() {
                            acc += q[i];
                            i += ell;
                        }
                        q[0] = -acc;
                        q
                    })
                    .collect()
            })
            .collect();
        let blind_all: Vec<Vec<Fp>> =
            prox.iter().chain(quad.iter()).chain(lin.iter().flatten()).cloned().collect();
        let blind_eval: Vec<Vec<Fp>> = blind_all.iter().map(|c| coset_eval(c, p.n, g)).collect();
        for s in 0..p.shots {
            // proximity response
            if s == 0 || v == Variant::ProxInEveryShot {
                let mut w = vec![Fx::ZERO; k];
                for i in 0..l.m {
                    let r = if s == 0 { ch.rp[i] } else { ch.rp[i] * ch.rp[i] + Fx::ONE }; // fresh-looking challenge
                    for (d, c) in coefs[i].iter().enumerate() {
                        w[d] += r.mul_base(*c);
                    }
                }
                for (d, wd) in w.iter_mut().enumerate() {
                    *wd += Fx::from_fn(|c| prox[c][d]);
                }
                out.extend(w.iter().flat_map(|e| e.0));
            }
            // linear response
            let rta = &ch.rl[s];
            let mut ev = vec![Fx::ZERO; p.n];
            for i in 0..l.m {
                let re = lin_row_eval(&rta[i * ell..(i + 1) * ell], &p);
                for j in 0..p.n {
                    ev[j] += re[j].mul_base(evals[i][j]);
                }
            }
            let bshot = if v == Variant::SharedLinearBlinding { 0 } else { s };
            for (j, e) in ev.iter_mut().enumerate() {
                *e += Fx::from_fn(|c| blind_eval[2 * EXT + EXT * bshot + c][j]);
            }
            let mut lc = coset_interp_x(&ev, g);
            lc.truncate(k + ell - 1);
            out.extend(lc.iter().flat_map(|e| e.0));
            // columns
            for &j in &ch.idx[s] {
                for e in evals.iter() {
                    out.push(e[j]);
                }
                for b in blind_eval.iter() {
                    out.push(b[j]);
                }
            }
        }
        out
    }

    /// Rank over F_p by Gaussian elimination (rows given as dense vectors).
    pub fn rank(mut rows: Vec<Vec<Fp>>) -> usize {
        let ncols = rows.first().map_or(0, |r| r.len());
        let mut r = 0;
        for c in 0..ncols {
            let piv = (r..rows.len()).find(|&i| rows[i][c] != Fp::ZERO);
            let Some(pi) = piv else { continue };
            rows.swap(r, pi);
            let inv = rows[r][c].inv();
            for x in rows[r].iter_mut() {
                *x = *x * inv;
            }
            let pr = rows[r].clone();
            for i in 0..rows.len() {
                if i != r && rows[i][c] != Fp::ZERO {
                    let f = rows[i][c];
                    for (a, b) in rows[i].iter_mut().zip(&pr) {
                        *a = *a - f * *b;
                    }
                }
            }
            r += 1;
            if r == rows.len() {
                break;
            }
        }
        r
    }

    /// Build M (disclosures × coordinates). Returns (leak, allowed, excess):
    /// leak = rank M − rank M_R = dim of exactly-revealed witness functionals; allowed = dim of the
    /// public statement functionals (components of rᵀA per shot; Aw = b is public); excess =
    /// dim(leak + allowed) − allowed, which is 0 iff everything revealed is implied by the statements.
    pub fn leakage(l: &Layout, ch: &Chal, v: Variant) -> (usize, usize, usize) {
        let zero = vec![Fp::ZERO; l.nx];
        let nd = disclose(l, &zero, ch, v).len();
        let mut cols: Vec<Vec<Fp>> = Vec::with_capacity(l.nx);
        for i in 0..l.nx {
            let mut e = zero.clone();
            e[i] = Fp::ONE;
            cols.push(disclose(l, &e, ch, v));
        }
        let m_full: Vec<Vec<Fp>> = (0..nd).map(|d| (0..l.nx).map(|i| cols[i][d]).collect()).collect();
        let m_r: Vec<Vec<Fp>> = (0..nd).map(|d| (l.nw..l.nx).map(|i| cols[i][d]).collect()).collect();
        // statement functionals (witness part only, zero on random coordinates)
        let mut allowed_rows: Vec<Vec<Fp>> = Vec::new();
        for rta in &ch.rl {
            for c in 0..EXT {
                let mut row = vec![Fp::ZERO; l.nx];
                for (i, x) in rta.iter().enumerate() {
                    row[i] = x.0[c];
                }
                allowed_rows.push(row);
            }
        }
        let rf = rank(m_full.clone());
        let rr = rank(m_r);
        let allowed = rank(allowed_rows.iter().map(|r| r[..l.nw].to_vec()).collect());
        let mut aug = m_full;
        aug.extend(allowed_rows);
        let ra = rank(aug);
        (rf - rr, allowed, ra - rr - allowed)
    }

    fn sample_chal<R: Rng>(rng: &mut R, p: &Params, m: usize) -> Chal {
        let rfx = |rng: &mut R| Fx::from_fn(|_| rng.fp());
        let rp = (0..m).map(|_| rfx(rng)).collect();
        let rl = (0..p.shots).map(|_| (0..m * p.ell).map(|_| rfx(rng)).collect()).collect();
        let idx = (0..p.shots)
            .map(|_| {
                let mut s = std::collections::BTreeSet::new();
                while s.len() < p.t {
                    s.insert(rng.gen::<usize>() % p.n);
                }
                s.into_iter().collect()
            })
            .collect();
        Chal { rp, rl, idx }
    }

    /// Challenges for statements with ONE F_p constraint row per shot (rᵀA = r ⊗ a_s).
    fn struct_chal<R: Rng>(rng: &mut R, p: &Params, m: usize) -> Chal {
        let mut ch = sample_chal(rng, p, m);
        for s in 0..p.shots {
            let r = Fx::from_fn(|_| rng.fp());
            let a: Vec<Fp> = (0..m * p.ell).map(|_| rng.fp()).collect();
            ch.rl[s] = a.iter().map(|x| r.mul_base(*x)).collect();
        }
        ch
    }

    /// Reconstruct the coordinate vector of a real commitment (inverse of `commit`).
    fn coords_of(c: &Committed, l: &Layout) -> Vec<Fp> {
        let p = c.params;
        let k = p.k_dom;
        let ell = p.ell;
        let stride = k / ell;
        let mut x = vec![Fp::ZERO; l.nx];
        for i in 0..c.m {
            let mut vals = c.rows_coef[i].clone();
            ntt(&mut vals);
            let mut r = 0;
            for (pos, v) in vals.iter().enumerate() {
                if pos % stride == 0 {
                    x[l.msg(i, pos / stride)] = *v;
                } else {
                    x[l.pad(i, r)] = *v;
                    r += 1;
                }
            }
        }
        for cc in 0..EXT {
            for d in 0..k {
                x[l.prox(cc, d)] = c.blind_coef[cc][d];
            }
            // quad: recover r from c = (X^ell − 1) r  (c[i] = r[i−ell] − r[i])
            let q = &c.blind_coef[EXT + cc];
            let mut r = vec![Fp::ZERO; 2 * k - 1 - ell];
            for i in 0..r.len() {
                // c[i] = (i >= ell ? r[i-ell] : 0) − r[i]
                let prev = if i >= ell { r[i - ell] } else { Fp::ZERO };
                r[i] = prev - q[i];
            }
            for (d, rv) in r.iter().enumerate() {
                x[l.quad(cc, d)] = *rv;
            }
            for s in 0..p.shots {
                let lc = &c.blind_coef[2 * EXT + EXT * s + cc];
                for d in 1..k + ell - 1 {
                    x[l.lin(s, cc, d - 1)] = lc[d];
                }
            }
        }
        x
    }

    #[test]
    fn multishot_rank_audit() {
        let mut rng = ChaCha20Rng::seed_from_u64(2026);
        // tiny parameters: ell = 4, t = 3 per shot, 2 shots => k_dom = 16 (budget 12 >= 6)
        let p = Params::new(4, 3, 2);
        let m = 3;
        let l = Layout::new(p, m);
        // ---- (a) the model reproduces the REAL prover's transcript exactly
        let mut w: Vec<Fp> = (0..m * p.ell).map(|i| if i < p.ell { Fp::new(rng.gen::<bool>() as u64) } else { rng.fp() }).collect();
        w[0] = Fp::ONE;
        let s0 = SparseStatement { rows: vec![(vec![(0, Fp::ONE), (5, Fp(3))], w[0] + Fp(3) * w[5])], tag: b"a0".to_vec() };
        let s1 = SparseStatement { rows: vec![(vec![(9, Fp(2))], Fp(2) * w[9])], tag: b"a1".to_vec() };
        let mut com = Committed::commit_quads(&mut rng, p, w.clone(), vec![]);
        let mut tp = Transcript::new("audit");
        let pr0 = prove_shot(&mut rng, &mut com, &s0, &mut tp);
        let pr1 = prove_shot(&mut rng, &mut com, &s1, &mut tp);
        // replay challenges as the verifier does
        let mut tv = Transcript::new("audit");
        tv.absorb("root", &com.root);
        tv.absorb("stmt", &s0.digest());
        tv.absorb("shot", &0u64.to_le_bytes());
        let rp = tv.fx_vec(m);
        let _rq = tv.fx_vec(0);
        tv.absorb("prox", &fx_bytes(pr0.prox.as_ref().unwrap()));
        tv.absorb("quad", &fx_bytes(pr0.quad.as_ref().unwrap()));
        let rl0 = tv.fx_vec(1);
        let (rta0, _) = s0.apply_transpose(&rl0, m * p.ell);
        tv.absorb("lin", &fx_bytes(&pr0.lin));
        let _ = tv.indices(p.t, p.n);
        tv.absorb("root", &com.root);
        tv.absorb("stmt", &s1.digest());
        tv.absorb("shot", &1u64.to_le_bytes());
        let rl1 = tv.fx_vec(1);
        let (rta1, _) = s1.apply_transpose(&rl1, m * p.ell);
        let ch = Chal { rp, rl: vec![rta0, rta1], idx: vec![pr0.open.idx.clone(), pr1.open.idx.clone()] };
        let x = coords_of(&com, &l);
        let model = disclose(&l, &x, &ch, Variant::Implemented);
        let mut real = Vec::new();
        real.extend(pr0.prox.as_ref().unwrap().iter().flat_map(|e| e.0));
        real.extend(pr0.lin.iter().flat_map(|e| e.0));
        for c in &pr0.open.cols {
            real.extend(c.iter().copied());
        }
        real.extend(pr1.lin.iter().flat_map(|e| e.0));
        for c in &pr1.open.cols {
            real.extend(c.iter().copied());
        }
        assert_eq!(model, real, "disclosure model must reproduce the real prover");
        // ---- (b) implemented protocol: no linear leakage
        let (leak, allowed, excess) = leakage(&l, &ch, Variant::Implemented);
        println!("V1 implemented: revealed = {leak}, statement = {allowed}, excess = {excess}, coords = {}", l.nx);
        assert_eq!(excess, 0);
        // ---- (c) controls: the test detects real leaks
        let (lv3, av3, ev3) = leakage(&l, &ch, Variant::SharedLinearBlinding);
        println!("V3 shared linear blinding: revealed = {lv3}, statement = {av3}, excess = {ev3}");
        assert!(ev3 > 0);
        let (lv4, av4, ev4) = leakage(&l, &ch, Variant::ProxInEveryShot);
        println!("V4 proximity test repeated with one blinding row: revealed = {lv4}, statement = {av4}, excess = {ev4}");
        assert!(ev4 > 0);
        // ---- (d) budget violation: shots·t > k_dom − ell
        let pbad = Params { ell: 4, k_dom: 16, n: 64, t: 7, shots: 2 }; // 14 > 12
        let lb = Layout::new(pbad, m);
        let mut leaks = Vec::new();
        for _ in 0..5 {
            let chb = sample_chal(&mut rng, &pbad, m);
            leaks.push(leakage(&lb, &chb, Variant::Implemented).2);
        }
        println!("V2 budget violated (2t = 14 > k − ell = 12): excess over 5 random query sets = {leaks:?}");
        assert!(leaks.iter().any(|&x| x > 0));
        // ---- (e) random challenges/query sets within budget: never leaks
        for _ in 0..10 {
            let chg = sample_chal(&mut rng, &p, m);
            assert_eq!(leakage(&l, &chg, Variant::Implemented).2, 0);
        }
    }

    /// Concrete witness recovery from the V3 transcript: find y with yᵀM_R = 0, yᵀM_W ≠ 0 and read
    /// off yᵀM_W·w from the disclosed values (exact, for any randomness).
    #[test]
    fn shared_blinding_recovers_witness_functional() {
        let mut rng = ChaCha20Rng::seed_from_u64(7);
        let p = Params::new(4, 2, 2);
        let m = 2;
        let l = Layout::new(p, m);
        let ch = struct_chal(&mut rng, &p, m);
        assert_eq!(leakage(&l, &ch, Variant::Implemented).2, 0);
        assert!(leakage(&l, &ch, Variant::SharedLinearBlinding).2 > 0);
        let nd = disclose(&l, &vec![Fp::ZERO; l.nx], &ch, Variant::SharedLinearBlinding).len();
        let cols: Vec<Vec<Fp>> = (0..l.nx)
            .map(|i| {
                let mut e = vec![Fp::ZERO; l.nx];
                e[i] = Fp::ONE;
                disclose(&l, &e, &ch, Variant::SharedLinearBlinding)
            })
            .collect();
        // augmented system [M_R | M_W | I]: eliminate on the M_R block, then any row whose M_R part is
        // zero but M_W part non-zero gives y (the identity block records the combination).
        let nr = l.nx - l.nw;
        let mut aug: Vec<Vec<Fp>> = (0..nd)
            .map(|d| {
                let mut row: Vec<Fp> = (l.nw..l.nx).map(|i| cols[i][d]).collect();
                row.extend((0..l.nw).map(|i| cols[i][d]));
                row.extend((0..nd).map(|j| if j == d { Fp::ONE } else { Fp::ZERO }));
                row
            })
            .collect();
        let mut r = 0;
        for c in 0..nr {
            let Some(pi) = (r..nd).find(|&i| aug[i][c] != Fp::ZERO) else { continue };
            aug.swap(r, pi);
            let inv = aug[r][c].inv();
            for x in aug[r].iter_mut() {
                *x = *x * inv;
            }
            let pr = aug[r].clone();
            for i in 0..nd {
                if i != r && aug[i][c] != Fp::ZERO {
                    let f = aug[i][c];
                    for (a, b) in aug[i].iter_mut().zip(&pr) {
                        *a = *a - f * *b;
                    }
                }
            }
            r += 1;
        }
        let stmt_rows: Vec<Vec<Fp>> = ch
            .rl
            .iter()
            .flat_map(|rta| (0..EXT).map(move |c| rta.iter().map(|x| x.0[c]).collect::<Vec<Fp>>()))
            .collect();
        let base = rank(stmt_rows.clone());
        let leak_row = (r..nd)
            .find(|&i| {
                let f: Vec<Fp> = aug[i][nr..nr + l.nw].to_vec();
                let mut t = stmt_rows.clone();
                t.push(f);
                rank(t) > base
            })
            .expect("a revealed functional outside the statement span");
        let f: Vec<Fp> = aug[leak_row][nr..nr + l.nw].to_vec();
        let y: Vec<Fp> = aug[leak_row][nr + l.nw..].to_vec();
        // two independent executions with the same witness and fresh randomness: y·disclosure = f·w
        let w: Vec<Fp> = (0..l.nw).map(|_| rng.fp()).collect();
        let fw: Fp = f.iter().zip(&w).map(|(a, b)| *a * *b).sum();
        for _ in 0..2 {
            let mut x: Vec<Fp> = (0..l.nx).map(|_| rng.fp()).collect();
            x[..l.nw].copy_from_slice(&w);
            let d = disclose(&l, &x, &ch, Variant::SharedLinearBlinding);
            let yd: Fp = y.iter().zip(&d).map(|(a, b)| *a * *b).sum();
            assert_eq!(yd, fw, "the adversary recovers the witness functional f·w exactly");
        }
        println!("V3: recovered a witness functional outside span(statements) from fresh executions");
    }
}
