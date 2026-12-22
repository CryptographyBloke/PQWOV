//! Benchmark driver: one configuration per process (so peak RSS is per configuration).
//! Usage: bench --n N --lw LW [--a A] [--pattern P] [--seed S] [--lattice N2:FLOODLOG:ripple|sklansky]
//! Prints one JSON object (RunReport + peak RSS) to stdout.

use num_bigint::BigUint;
use pqwov::circuit::Adder;
use pqwov::pipeline;
use rand::{Rng, SeedableRng};
use rand_chacha::ChaCha20Rng;

fn rand_weight<R: Rng>(rng: &mut R, lw: u32) -> BigUint {
    // uniform in [1, 2^lw - 1]
    loop {
        let nbytes = (lw as usize).div_ceil(8);
        let mut b = vec![0u8; nbytes];
        rng.fill(&mut b[..]);
        let mut w = BigUint::from_bytes_le(&b);
        w %= BigUint::from(1u32) << lw as usize;
        if w > BigUint::from(0u32) {
            return w;
        }
    }
}

fn peak_rss_kb() -> u64 {
    std::fs::read_to_string("/proc/self/status")
        .ok()
        .and_then(|s| {
            s.lines()
                .find(|l| l.starts_with("VmHWM:"))
                .and_then(|l| l.split_whitespace().nth(1).and_then(|x| x.parse().ok()))
        })
        .unwrap_or(0)
}

/// Baseline B1: WOV circuit evaluated with the same lattice conditional-gate engine.
fn wov_baseline(n: usize, lvote: u32, a: usize, seed: u64, n2: usize, flood: u32) {
    use pqwov::circuit::build_wov_circuit;
    use pqwov::gates::{evaluate, BitKey, EngineCfg};
    let mut rng = ChaCha20Rng::seed_from_u64(seed);
    let weights: Vec<u64> = (0..n).map(|_| rng.gen_range(1..(1u64 << lvote))).collect();
    let votes: Vec<u64> = (0..n).map(|_| rng.gen_range(0..2)).collect();
    let total: u64 = weights.iter().sum();
    let w: u64 = weights.iter().zip(&votes).map(|(x, v)| x * v).sum();
    let tau = BigUint::from(total / 2);
    let t = std::time::Instant::now();
    let c = build_wov_circuit(n, lvote as usize, &tau);
    let build = t.elapsed().as_secs_f64();
    let inputs: Vec<Vec<bool>> = weights
        .iter()
        .zip(&votes)
        .map(|(x, v)| (0..lvote).map(|j| ((x * v) >> j) & 1 == 1).collect())
        .collect();
    let ideal = c.eval(&inputs);
    let key = BitKey::gen(&mut rng, a, n2, 2);
    let (bit, st) = evaluate(&mut rng, &c, &inputs, &key, &EngineCfg { flood_log: flood });
    let v = serde_json::json!({
        "baseline": "B1-WOV-circuit-lattice-gates", "n": n, "lvote": lvote, "a": a,
        "wov_formula_gates": (2 * lvote as usize + 1) * n - 2,
        "circuit": c.stats(), "build_secs": build,
        "expected": (w as u128) >= (total / 2) as u128, "ideal": ideal, "lattice": bit,
        "engine": st, "peak_rss_kb": peak_rss_kb(), "seed": seed, "n2": n2,
    });
    println!("{}", serde_json::to_string(&v).unwrap());
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let get = |k: &str| args.iter().position(|a| a == k).map(|i| args[i + 1].clone());
    if let Some(spec) = get("--wov") {
        // --wov N:LVOTE:N2:FLOOD
        let p: Vec<usize> = spec.split(':').map(|x| x.parse().unwrap()).collect();
        let a: usize = get("--a").unwrap_or("5".into()).parse().unwrap();
        let seed: u64 = get("--seed").unwrap_or("1".into()).parse().unwrap();
        wov_baseline(p[0], p[1] as u32, a, seed, p[2], p[3] as u32);
        return;
    }
    let n: usize = get("--n").unwrap_or("8".into()).parse().unwrap();
    let lw: u32 = get("--lw").unwrap_or("8".into()).parse().unwrap();
    let a: usize = get("--a").unwrap_or("5".into()).parse().unwrap();
    let pattern = get("--pattern").unwrap_or("random".into());
    let seed: u64 = get("--seed").unwrap_or("1".into()).parse().unwrap();
    let lattice = get("--lattice").map(|s| {
        let p: Vec<&str> = s.split(':').collect();
        let adder = if p[2] == "ripple" { Adder::Ripple } else { Adder::Sklansky };
        (p[0].parse::<usize>().unwrap(), p[1].parse::<u32>().unwrap(), adder)
    });

    let mut rng = ChaCha20Rng::seed_from_u64(seed.wrapping_mul(0xA24B_AED4_963E_E407));
    let maxw = (BigUint::from(1u32) << lw as usize) - 1u32;
    let one = BigUint::from(1u32);
    let (weights, votes): (Vec<BigUint>, Vec<u64>) = match pattern.as_str() {
        "all-yes" => ((0..n).map(|_| rand_weight(&mut rng, lw)).collect(), vec![1; n]),
        "all-no" => ((0..n).map(|_| rand_weight(&mut rng, lw)).collect(), vec![0; n]),
        "whale" => (
            (0..n).map(|i| if i == 0 { maxw.clone() } else { one.clone() }).collect(),
            (0..n).map(|_| rng.gen_range(0..2)).collect(),
        ),
        "single-large" => (
            (0..n).map(|i| if i == 0 { maxw.clone() } else { rand_weight(&mut rng, lw) }).collect(),
            (0..n).map(|i| if i == 0 { 1 } else { 0 }).collect(),
        ),
        _ => (
            (0..n).map(|_| rand_weight(&mut rng, lw)).collect(),
            (0..n).map(|_| rng.gen_range(0..2)).collect(),
        ),
    };
    let total: BigUint = weights.iter().sum();
    let mut w = BigUint::from(0u32);
    for (x, v) in weights.iter().zip(&votes) {
        if *v == 1 {
            w += x;
        }
    }
    // WOV convention: tau = floor(sum w / 2); boundary taus re-checked on the same board
    let tau: BigUint = &total / 2u32;
    let mut extra = vec![w.clone(), w.clone() + 1u32, BigUint::from(0u32), &maxw * n + 1u32];
    if w > BigUint::from(0u32) {
        extra.push(w.clone() - 1u32);
    }
    let rep = pipeline::run(seed, n, a, lw, weights, votes, tau, extra, &pattern, lattice);
    let mut v = serde_json::to_value(&rep).unwrap();
    v["peak_rss_kb"] = serde_json::json!(peak_rss_kb());
    v["seed"] = serde_json::json!(seed);
    println!("{}", serde_json::to_string(&v).unwrap());
}
