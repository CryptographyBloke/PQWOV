//! T004 evaluation: ballot generation, admission (publisher-side verification), sealing and the
//! independent audit of the sealed board (spec §23), with real full ballots (R_ballot, Ligero).
//!
//!   boardbench --n 1024 --lw 64 [--t 899] [--depth 20] [--threads 4] [--seed 1] [--noseq]
//!
//! Prints one JSON line. Ballots are proved in parallel (`--threads`); admission is sequential
//! (one verification per submitted ballot, as a single publisher core would do); the audit is run
//! sequentially (single core) and in parallel (`--threads`), both re-deriving everything from the
//! simulated chain record and the content-addressed store.
use pqwov::field::FieldRng;
use pqwov::ballot_full::*;
use pqwov::field::Fp;
use pqwov::ntt::NegacyclicNtt;
use pqwov::rlwe_p;
use pqwov::sealed_board::*;
use rand::{Rng, SeedableRng};
use rand_chacha::ChaCha20Rng;
use rayon::prelude::*;
use std::time::Instant;

fn vm_hwm_kb() -> u64 {
    std::fs::read_to_string("/proc/self/status")
        .ok()
        .and_then(|t| t.lines().find(|l| l.starts_with("VmHWM:")).and_then(|l| l.split_whitespace().nth(1)?.parse().ok()))
        .unwrap_or(0)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let get = |k: &str| args.iter().position(|a| a == k).map(|i| args[i + 1].clone());
    let n: usize = get("--n").unwrap_or("64".into()).parse().unwrap();
    let lw: u32 = get("--lw").unwrap_or("64".into()).parse().unwrap();
    let default_t = if pqwov::field::EXT == 3 { "548" } else { "899" };
    let lig_t: usize = get("--t").unwrap_or(default_t.into()).parse().unwrap();
    let depth: usize = get("--depth").unwrap_or("20".into()).parse().unwrap();
    let threads: usize = get("--threads").unwrap_or("4".into()).parse().unwrap();
    let seed: u64 = get("--seed").unwrap_or("1".into()).parse().unwrap();
    let noseq = args.iter().any(|a| a == "--noseq");
    let ring = 4096;
    let pp = pqwov::pa::PaParams::derive(n, 5, lw, ring, 2).expect("no parameter set");
    let bp = BallotParams { ring_n: ring, eta: 2, depth, lw, beta: pp.beta, k_limbs: pp.k_limbs, ell_p: pp.ell_p, lig_ell: 2048, lig_t };
    let mut rng = ChaCha20Rng::seed_from_u64(seed);
    let nt = NegacyclicNtt::new(ring);
    let a: Vec<Fp> = (0..ring).map(|_| rng.fp()).collect();
    let ks = rlwe_p::keygen_share(&mut rng, &nt, &a, 2);
    let pk = rlwe_p::joint_pk(&a, &[&ks.share]);

    // registration snapshot: n credentials with L_w-bit weights in a depth-`depth` tree
    let t0 = Instant::now();
    let mut reg = Registry::new(depth);
    let mut voters = Vec::with_capacity(n);
    for i in 0..n {
        let sigma = std::array::from_fn(|_| rng.fp());
        let w_bits: Vec<bool> = (0..lw as usize).map(|_| rng.gen::<bool>()).collect();
        reg.insert(i, leaf_of(&cred_of(&sigma), &w_bits));
        voters.push(VoterSecret { sigma, w_bits, index: i });
    }
    let secs_registry = t0.elapsed().as_secs_f64();
    let ctx = PollCtx { poll: [Fp(2026), Fp(1215)], snapshot_root: reg.root(), tau: vec![1], pk_hash: pk_hash(&pk), params_hash: [0u8; 64], capacity: n };
    let tag = ctx.fs_tag();

    // ballot generation (voters work independently; parallel here only to save wall time)
    let pool = rayon::ThreadPoolBuilder::new().num_threads(threads.max(1)).build().unwrap();
    let t1 = Instant::now();
    let ballots: Vec<(BallotPublic, BallotProof, f64)> = pool.install(|| {
        voters
            .par_iter()
            .enumerate()
            .map(|(i, v)| {
                let mut r = ChaCha20Rng::seed_from_u64(seed.wrapping_mul(1_000_003).wrapping_add(i as u64));
                let tb = Instant::now();
                let (publ, wit) = honest_witness(&mut r, &bp, &nt, &pk, &reg, v, i % 2 == 0, ctx.poll);
                let (pr, _) = prove(&mut r, &bp, &nt, &pk, &publ, &wit, &tag);
                (publ, pr, tb.elapsed().as_secs_f64())
            })
            .collect()
    });
    let secs_gen_wall = t1.elapsed().as_secs_f64();
    let mut gen_lat: Vec<f64> = ballots.iter().map(|b| b.2).collect();
    gen_lat.sort_by(|x, y| x.partial_cmp(y).unwrap());

    // admission: the publisher verifies every submission before appending it
    let mut chain = ChainRecord::default();
    chain.post_ctx(ctx.digest());
    let mut board = Board::new(ctx.clone(), &bp, &nt, &pk);
    let t2 = Instant::now();
    let mut adm_lat = Vec::with_capacity(n);
    for (publ, pr, _) in &ballots {
        let ta = Instant::now();
        board.submit(publ, pr).expect("honest ballot admitted");
        adm_lat.push(ta.elapsed().as_secs_f64());
    }
    let secs_admit = t2.elapsed().as_secs_f64();
    adm_lat.sort_by(|x, y| x.partial_cmp(y).unwrap());
    let t3 = Instant::now();
    let seal = board.seal();
    chain.post_seal(seal.seal);
    let man = board.manifest();
    let secs_seal = t3.elapsed().as_secs_f64();
    let store_bytes: usize = man.entries.iter().map(|e| board.store.get(&e.addr).unwrap().len()).sum();
    let manifest_bytes = 64 + man.entries.len() * (8 + 64 + 48); // ctx digest + (seq, address, nullifier)
    drop(ballots);

    // independent audit
    let (secs_audit_seq, ok_seq) = if noseq {
        (f64::NAN, true)
    } else {
        let t4 = Instant::now();
        let r = audit(&ctx, &bp, &nt, &pk, &chain, &man, &board.store);
        (t4.elapsed().as_secs_f64(), r.map(|x| x.count == n).unwrap_or(false))
    };
    let t5 = Instant::now();
    let rp = audit_par(&ctx, &bp, &nt, &pk, &chain, &man, &board.store, threads);
    let secs_audit_par = t5.elapsed().as_secs_f64();
    let ok_par = rp.map(|x| x.count == n).unwrap_or(false);
    let med = |v: &Vec<f64>| v[v.len() / 2];
    let out = serde_json::json!({
        "mode": "board", "n": n, "lw": lw, "t": lig_t, "depth": depth, "ring": ring, "threads": threads,
        "ext": pqwov::field::EXT, "seed": seed,
        "secs_registry": secs_registry,
        "secs_gen_wall": secs_gen_wall, "gen_latency_median": med(&gen_lat), "gen_latency_max": gen_lat[gen_lat.len() - 1],
        "secs_admit_total": secs_admit, "admit_latency_median": med(&adm_lat), "admit_latency_max": adm_lat[adm_lat.len() - 1],
        "secs_seal": secs_seal,
        "secs_audit_seq": if noseq { serde_json::Value::Null } else { serde_json::json!(secs_audit_seq) },
        "secs_audit_par": secs_audit_par,
        "audit_ok": ok_seq && ok_par,
        "ballot_bytes_mean": store_bytes as f64 / n as f64, "store_bytes": store_bytes, "manifest_bytes": manifest_bytes,
        "chain_bytes": 64 + 64 + 1 + 64,
        "peak_rss_kb": vm_hwm_kb(),
    });
    println!("{}", out);
}
