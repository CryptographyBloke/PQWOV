//! Semi-honest lattice instantiation of the decision MPC: threshold LWE "bit key" over Z_{2^64}
//! with plaintext space Z_3, Schoenmakers–Tuyls/CGY conditional gates (sequential random sign
//! flips + flooded threshold opening of the masked selector) and masked noise refresh.
//! Spec: spec/pq-wov-spec.md §4.6 (Π_DMPC-LCG). Lean: L-SMUDGE (lean/PQWOV/Security.lean).
//!
//! PROTOTYPE LIMITS (explicit): semi-honest only — no NIZKs for sign consistency, rerandomization
//! bounds, decryption shares or input/rounded-share consistency (PO-ZK-T, PO-ZK-G); single process;
//! the full secret is reconstructed **only** by the test harness to measure noise.

use crate::circuit::{Circuit, Node, W};
use crate::rlwe::{self, PublicKey};
use crate::ring::{self, Poly};
use rand::Rng;
use serde::Serialize;

/// Δ2 = ⌊2^64 / 3⌋ (plaintext modulus 3, so that 2 is invertible: 2^{-1} = 2 mod 3).
pub const DELTA2: u64 = u64::MAX / 3;

#[derive(Clone, Debug)]
pub struct Lwe {
    pub a: Vec<u64>,
    pub b: u64,
}

impl Lwe {
    pub fn triv(n: usize, m: u64) -> Lwe {
        Lwe { a: vec![0; n], b: (m % 3).wrapping_mul(DELTA2) }
    }
    pub fn add_assign(&mut self, o: &Lwe) {
        for (x, y) in self.a.iter_mut().zip(&o.a) {
            *x = x.wrapping_add(*y);
        }
        self.b = self.b.wrapping_add(o.b);
    }
    pub fn scaled(&self, k: i64) -> Lwe {
        let k = k as u64;
        Lwe { a: self.a.iter().map(|x| x.wrapping_mul(k)).collect(), b: self.b.wrapping_mul(k) }
    }
    pub fn bytes(&self) -> usize {
        8 * (self.a.len() + 1)
    }
}

/// Sample extraction of coefficient i of an RLWE ciphertext: phase_i = c0[i] − <a^(i), s>.
pub fn extract(ct: &rlwe::Ct, i: usize) -> Lwe {
    let n = ct.c1.len();
    let mut a = vec![0u64; n];
    for (k, ak) in a.iter_mut().enumerate() {
        *ak = if k <= i { ct.c1[i - k] } else { 0u64.wrapping_sub(ct.c1[n + i - k]) };
    }
    Lwe { a, b: ct.c0[i] }
}

pub fn inner(a: &[u64], s: &[u64]) -> u64 {
    a.iter().zip(s).fold(0u64, |acc, (x, y)| acc.wrapping_add(x.wrapping_mul(*y)))
}

pub fn decode3(phase: u64) -> u64 {
    // round(phase * 3 / 2^64) mod 3
    let v = ((phase as u128) * 3 + (1u128 << 63)) >> 64;
    (v % 3) as u64
}

pub struct BitKey {
    pub n2: usize,
    pub eta: u32,
    pub pk: PublicKey,
    pub shares: Vec<Poly>,
    /// joint secret — ONLY for noise measurement in the test harness
    pub s_full: Poly,
}

impl BitKey {
    pub fn gen<R: Rng>(rng: &mut R, a: usize, n2: usize, eta: u32) -> BitKey {
        let (pk, ks) = rlwe::dkg(rng, a, n2, eta);
        let mut s_full = ring::zero(n2);
        for k in &ks {
            ring::add_assign(&mut s_full, &k.s);
        }
        BitKey { n2, eta, pk, shares: ks.into_iter().map(|k| k.s).collect(), s_full }
    }
}

/// Per-trustee supply of fresh LWE encryptions (zero or known random Z_3 values), produced
/// in batches of n2 by one RLWE public-key encryption; LWE samples are extracted lazily.
pub struct Pool {
    cur: Option<(rlwe::Ct, Vec<u64>)>,
    next: usize,
    random: bool,
    pub rlwe_encs: usize,
}

impl Pool {
    pub fn new(random: bool) -> Pool {
        Pool { cur: None, next: 0, random, rlwe_encs: 0 }
    }
    pub fn take<R: Rng>(&mut self, rng: &mut R, key: &BitKey) -> (Lwe, u64) {
        if self.cur.is_none() || self.next == key.n2 {
            let vals: Vec<u64> =
                (0..key.n2).map(|_| if self.random { rng.gen_range(0..3) } else { 0 }).collect();
            let scaled: Vec<u64> = vals.iter().map(|v| v.wrapping_mul(DELTA2)).collect();
            let (ct, _) = rlwe::encrypt_raw(rng, &key.pk, &scaled, key.eta);
            self.rlwe_encs += 1;
            self.cur = Some((ct, vals));
            self.next = 0;
        }
        let (ct, vals) = self.cur.as_ref().unwrap();
        let i = self.next;
        self.next += 1;
        (extract(ct, i), vals[i])
    }
}

#[derive(Clone, Debug, Default, Serialize)]
pub struct EngineStats {
    pub gates: usize,
    pub depth: u32,
    pub rounds: usize,
    pub openings: usize,
    pub broadcast_bytes: u64,
    pub per_trustee_sent_bytes: u64,
    pub rlwe_encryptions: usize,
    pub max_noise_log2_at_opening: f64,
    /// provable worst-case bound on |noise| at any opening (static analysis)
    pub noise_bound_log2_at_opening: f64,
    /// statistical parameter from the worst-case bound: log2(2C+1) - log2(bound)
    pub kappa_s_worst: f64,
    pub sd_bound_total_worst_log2: f64,
    pub flood_log2: u32,
    pub kappa_s_per_opening: f64,
    pub sd_bound_total_log2: f64,
    pub secs_total: f64,
    pub correct_openings: bool,
}

pub struct EngineCfg {
    pub flood_log: u32,
}

/// Flooded threshold opening of an LWE ciphertext. Returns (message in Z_3, |noise| before flooding).
fn open<R: Rng>(rng: &mut R, key: &BitKey, ct: &Lwe, flood_log: u32) -> (u64, u64) {
    let a = key.shares.len();
    let mut sum = 0u64;
    for j in 0..a {
        let base = if j == 0 { ct.b } else { 0 };
        let e: i64 = rng.gen_range(-(1i64 << flood_log)..=(1i64 << flood_log));
        let d = base.wrapping_sub(inner(&ct.a, &key.shares[j])).wrapping_add(e as u64);
        sum = sum.wrapping_add(d);
    }
    let m = decode3(sum);
    // harness-only noise measurement (unflooded phase)
    let ph = ct.b.wrapping_sub(inner(&ct.a, &key.s_full));
    let e = ph.wrapping_sub(m.wrapping_mul(DELTA2)) as i64;
    (m, e.unsigned_abs())
}

/// Evaluate `circ` on trustee inputs with conditional gates + refresh. Returns (bit, stats).
pub fn evaluate<R: Rng>(
    rng: &mut R,
    circ: &Circuit,
    inputs: &[Vec<bool>],
    key: &BitKey,
    cfg: &EngineCfg,
) -> (bool, EngineStats) {
    let t0 = std::time::Instant::now();
    let a = key.shares.len();
    let n2 = key.n2;
    let ct_bytes = 8 * (n2 as u64 + 1);
    let mut st = EngineStats { flood_log2: cfg.flood_log, correct_openings: true, ..Default::default() };
    let mut zero_pools: Vec<Pool> = (0..a).map(|_| Pool::new(false)).collect();
    let mut rand_pools: Vec<Pool> = (0..a).map(|_| Pool::new(true)).collect();
    let mut max_noise: u64 = 1;

    // remaining-use counters for memory release
    let mut uses = vec![0usize; circ.nodes.len()];
    for (i, n) in circ.nodes.iter().enumerate() {
        if !circ.live[i] {
            continue;
        }
        match n {
            Node::Lin { terms, .. } => terms.iter().for_each(|(_, j)| uses[*j] += 1),
            Node::Mul(x, y) => {
                uses[*x] += 1;
                uses[*y] += 1;
            }
            _ => {}
        }
    }
    if let W::V(o) = circ.output {
        uses[o] += 1;
    }
    let mut val: Vec<Option<Lwe>> = vec![None; circ.nodes.len()];
    // worst-case noise bounds (u128): fresh B0 = 2 N2 a eta + eta; refreshed = a B0 + a
    let b0: u128 = 2 * (n2 as u128) * (a as u128) * (key.eta as u128) + key.eta as u128;
    let mut nb: Vec<u128> = vec![0; circ.nodes.len()];
    let mut max_bound: u128 = 1;
    let mut plain: Vec<u8> = vec![0; circ.nodes.len()]; // harness reference values

    // Inputs: each trustee encrypts its bits packed in RLWE ciphertexts (posted once).
    for (j, bits) in inputs.iter().enumerate() {
        let chunks = bits.len().div_ceil(n2);
        st.broadcast_bytes += (chunks as u64) * 16 * n2 as u64;
        st.per_trustee_sent_bytes = st.per_trustee_sent_bytes.max((chunks as u64) * 16 * n2 as u64);
        let mut extracted: Vec<Lwe> = Vec::with_capacity(bits.len());
        for c in 0..chunks {
            let lo = c * n2;
            let hi = ((c + 1) * n2).min(bits.len());
            let scaled: Vec<u64> = bits[lo..hi].iter().map(|b| (*b as u64) * DELTA2).collect();
            let (ct, _) = rlwe::encrypt_raw(rng, &key.pk, &scaled, key.eta);
            st.rlwe_encryptions += 1;
            for i in 0..(hi - lo) {
                extracted.push(extract(&ct, i));
            }
        }
        for (i, n) in circ.nodes.iter().enumerate() {
            if let Node::Input { owner, index } = n {
                if *owner == j && uses[i] > 0 {
                    val[i] = Some(extracted[*index].clone());
                    plain[i] = bits[*index] as u8;
                    nb[i] = b0;
                }
            }
        }
    }
    st.rounds += 1;

    let release = |val: &mut Vec<Option<Lwe>>, uses: &mut Vec<usize>, j: usize| {
        uses[j] -= 1;
        if uses[j] == 0 {
            val[j] = None;
        }
    };

    let sched = circ.schedule();
    for (d, (muls, others)) in sched.iter().enumerate() {
        if !muls.is_empty() {
            st.depth = d as u32;
            st.gates += muls.len();
            // X0 = x, Y0 = 2y - 1
            let mut xs: Vec<Lwe> = Vec::with_capacity(muls.len());
            let mut x0s: Vec<Lwe> = Vec::with_capacity(muls.len());
            let mut ys: Vec<Lwe> = Vec::with_capacity(muls.len());
            let mut refs: Vec<(u8, u8)> = Vec::with_capacity(muls.len());
            let mut bnds: Vec<(u128, u128)> = Vec::with_capacity(muls.len());
            for &g in muls {
                if let Node::Mul(x, y) = circ.nodes[g] {
                    let cx = val[x].as_ref().unwrap().clone();
                    let mut cy = val[y].as_ref().unwrap().scaled(2);
                    let minus1 = Lwe::triv(n2, 2); // -1 = 2 mod 3
                    cy.add_assign(&minus1);
                    x0s.push(cx.clone());
                    xs.push(cx);
                    ys.push(cy);
                    refs.push((plain[x], plain[y]));
                    bnds.push((nb[x], nb[y]));
                    release(&mut val, &mut uses, x);
                    release(&mut val, &mut uses, y);
                }
            }
            // sequential sign flips: one round per trustee
            for j in 0..a {
                for gi in 0..muls.len() {
                    let sgn: i64 = if rng.gen::<bool>() { 1 } else { -1 };
                    let (z1, _) = zero_pools[j].take(rng, key);
                    let (z2, _) = zero_pools[j].take(rng, key);
                    let mut nx = xs[gi].scaled(sgn);
                    nx.add_assign(&z1);
                    let mut ny = ys[gi].scaled(sgn);
                    ny.add_assign(&z2);
                    xs[gi] = nx;
                    ys[gi] = ny;
                }
                st.rounds += 1;
                st.broadcast_bytes += (muls.len() as u64) * 2 * ct_bytes;
            }
            // flooded opening of selectors
            let mut outs: Vec<Lwe> = Vec::with_capacity(muls.len());
            for gi in 0..muls.len() {
                let (m, e) = open(rng, key, &ys[gi], cfg.flood_log);
                max_noise = max_noise.max(e);
                // Y_a: 2 e_y + 1 (encoding of -1) + a B0 + a (wrap errors)
                max_bound = max_bound.max(2 * bnds[gi].1 + 1 + (a as u128) * (b0 + 1));
                st.openings += 1;
                let yp: i64 = match m {
                    1 => 1,
                    2 => -1,
                    _ => {
                        st.correct_openings = false;
                        1
                    }
                };
                // Z = 2 (X0 + y' Xa)  encrypts 4xy = xy (mod 3)
                let mut z = xs[gi].scaled(yp);
                z.add_assign(&x0s[gi]);
                outs.push(z.scaled(2));
            }
            st.rounds += 1;
            st.broadcast_bytes += (muls.len() as u64) * (a as u64) * 8;
            // masked refresh: M = Z + Σ R_j, open, Z' = triv(m) − Σ R_j
            for (gi, &g) in muls.iter().enumerate() {
                let mut masked = outs[gi].clone();
                let mut rsum = 0u64;
                let mut rcts: Vec<Lwe> = Vec::with_capacity(a);
                for pool in rand_pools.iter_mut() {
                    let (r, v) = pool.take(rng, key);
                    masked.add_assign(&r);
                    rsum += v;
                    rcts.push(r);
                }
                let (m, e) = open(rng, key, &masked, cfg.flood_log);
                max_noise = max_noise.max(e);
                // Z = 2(X0 + y'Xa): 2(2 e_x + a B0 + a) + 2 ; masks: a B0 + a
                let bz = 2 * (2 * bnds[gi].0 + (a as u128) * (b0 + 1)) + 2;
                max_bound = max_bound.max(bz + (a as u128) * (b0 + 1));
                st.openings += 1;
                let expect = (refs[gi].0 * refs[gi].1) as u64;
                if (m + 3 - rsum % 3) % 3 != expect {
                    st.correct_openings = false;
                }
                let mut fresh = Lwe::triv(n2, m);
                for r in &rcts {
                    fresh.add_assign(&r.scaled(-1));
                }
                val[g] = Some(fresh);
                plain[g] = expect as u8;
                nb[g] = (a as u128) * (b0 + 1) + 1;
            }
            st.rounds += 1;
            // masks are fresh encryptions: posted packed as RLWE (16 bytes per mask amortized)
            st.broadcast_bytes += (muls.len() as u64) * (a as u64) * (16 + 8);
        }
        for &i in others {
            if let Node::Lin { terms, c } = &circ.nodes[i] {
                if uses[i] == 0 {
                    continue;
                }
                let mut acc = Lwe::triv(n2, (*c).rem_euclid(3) as u64);
                let mut pv: i64 = *c;
                let mut bnd: u128 = 1;
                for (k, j) in terms {
                    acc.add_assign(&val[*j].as_ref().unwrap().scaled(*k));
                    pv += k * (plain[*j] as i64);
                    bnd += (k.unsigned_abs() as u128) * (nb[*j] + 1);
                }
                nb[i] = bnd;
                for (_, j) in terms {
                    release(&mut val, &mut uses, *j);
                }
                val[i] = Some(acc);
                plain[i] = pv as u8;
            }
        }
    }
    // final opening of the decision bit
    let out = match circ.output {
        W::C(b) => b,
        W::V(o) => {
            let (m, e) = open(rng, key, val[o].as_ref().unwrap(), cfg.flood_log);
            max_noise = max_noise.max(e);
            max_bound = max_bound.max(nb[o]);
            st.openings += 1;
            st.rounds += 1;
            st.broadcast_bytes += (a as u64) * 8;
            if m as u8 != plain[o] {
                st.correct_openings = false;
            }
            m == 1
        }
    };
    st.rlwe_encryptions += zero_pools.iter().map(|p| p.rlwe_encs).sum::<usize>()
        + rand_pools.iter().map(|p| p.rlwe_encs).sum::<usize>();
    st.max_noise_log2_at_opening = (max_noise as f64).log2();
    let lc = ((2u128 << cfg.flood_log) + 1) as f64;
    st.kappa_s_per_opening = lc.log2() - st.max_noise_log2_at_opening;
    // L-SMUDGE + hybrid over all openings: SD <= Q * B / (2C+1)
    st.sd_bound_total_log2 = (st.openings as f64).log2() - st.kappa_s_per_opening;
    st.noise_bound_log2_at_opening = (max_bound as f64).log2();
    st.kappa_s_worst = lc.log2() - st.noise_bound_log2_at_opening;
    st.sd_bound_total_worst_log2 = (st.openings as f64).log2() - st.kappa_s_worst;
    // decryption correctness needs a*C + bound < Δ2/2
    assert!((a as u128) * (1u128 << cfg.flood_log) + max_bound < (DELTA2 / 2) as u128,
        "flooding too large for correctness");
    st.per_trustee_sent_bytes += st.broadcast_bytes / (a as u64);
    st.secs_total = t0.elapsed().as_secs_f64();
    (out, st)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::circuit::{build_dec_circuit, Adder, DecShape};
    use num_bigint::BigUint;
    use rand::SeedableRng;
    use rand_chacha::ChaCha20Rng;

    #[test]
    fn lattice_gates_match_ideal_small() {
        let mut rng = ChaCha20Rng::seed_from_u64(11);
        let key = BitKey::gen(&mut rng, 3, 256, 2);
        let sh = DecShape { a: 3, k_limbs: 1, ell: 6, gamma: 3, beta: 3, width: 4 };
        for trial in 0..6u64 {
            let inputs: Vec<Vec<bool>> =
                (0..3).map(|_| (0..6).map(|_| rng.gen::<bool>()).collect()).collect();
            let tau = BigUint::from(trial % 8);
            for adder in [Adder::Ripple, Adder::Sklansky] {
                let c = build_dec_circuit(&sh, &tau, adder);
                let ideal = c.eval(&inputs);
                let (b, st) = evaluate(&mut rng, &c, &inputs, &key, &EngineCfg { flood_log: 58 });
                assert!(st.correct_openings);
                assert_eq!(b, ideal);
            }
        }
    }
}
