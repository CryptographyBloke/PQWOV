//! T003 multi-process experiment: `mpnode --n N --lw LW --a A [--rtt MS] [--sklansky] [--t T]`
//! starts a hub (bulletin board + router, this process), spawns A trustee processes and one auditor
//! process (`--role trustee|auditor`), runs DKG (with π^K), dealer-free RLWE-OLE preprocessing,
//! the decision MPC and the public audit, and prints one JSON line with per-phase wall-clock times
//! and byte counts. Trustees' key shares, preprocessing randomness and commitments never leave
//! their processes. Latency: every message forwarded by the hub is delayed by RTT/2.

use pqwov::field::{Fp, Fx};
use pqwov::keyproof::{self, KeyStatement};
use pqwov::ligero::{self, H};
use pqwov::node::*;
use pqwov::pa::{self, PublicTranscript};
use pqwov::rlwe_p::{self, Ct};
use rand::{Rng, SeedableRng};
use rand_chacha::ChaCha20Rng;
use std::collections::BTreeMap;
use std::io::{BufReader, BufWriter};
use std::net::{TcpListener, TcpStream};
use std::sync::mpsc;
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

const KP_ELL: usize = 2048;

fn arg(args: &[String], k: &str) -> Option<String> {
    args.iter().position(|a| a == k).and_then(|i| args.get(i + 1).cloned())
}

/// Peak resident set size of this process (VmHWM, kB) from /proc.
fn vm_hwm_kb() -> u64 {
    std::fs::read_to_string("/proc/self/status")
        .ok()
        .and_then(|t| t.lines().find(|l| l.starts_with("VmHWM:")).and_then(|l| l.split_whitespace().nth(1)?.parse().ok()))
        .unwrap_or(0)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    match arg(&args, "--role").as_deref() {
        Some("trustee") => {
            trustee(&args);
            eprintln!("FS_SQUEEZES {}", pqwov::ligero::SQUEEZES.load(std::sync::atomic::Ordering::Relaxed));
            eprintln!("PEAK_RSS_KB {}", vm_hwm_kb());
        }
        Some("auditor") => {
            auditor(&args);
            eprintln!("FS_SQUEEZES {}", pqwov::ligero::SQUEEZES.load(std::sync::atomic::Ordering::Relaxed));
            eprintln!("PEAK_RSS_KB {}", vm_hwm_kb());
        }
        _ => coordinator(&args),
    }
}

// ======================================================================= hub / coordinator
struct Conn {
    w: Arc<Mutex<BufWriter<TcpStream>>>,
}

fn coordinator(args: &[String]) {
    let n: usize = arg(args, "--n").unwrap_or("64".into()).parse().unwrap();
    let lw: u32 = arg(args, "--lw").unwrap_or("8".into()).parse().unwrap();
    let a: usize = arg(args, "--a").unwrap_or("3".into()).parse().unwrap();
    let rtt: u64 = arg(args, "--rtt").unwrap_or("0".into()).parse().unwrap();
    let t: usize = arg(args, "--t").unwrap_or(if pqwov::field::EXT == 3 { "548".into() } else { "899".into() }).parse().unwrap();
    let seed: u64 = arg(args, "--seed").unwrap_or("1".into()).parse().unwrap();
    let tau_mode = arg(args, "--tau").unwrap_or("W".into());
    let cfg = Cfg {
        n,
        a,
        lw,
        ring_n: 4096,
        eta: 2,
        sklansky: args.iter().any(|x| x == "--sklansky"),
        lig_ell: 2048,
        lig_t: t,
        public_seed: seed,
        tau_mode,
        rtt_ms: rtt,
        mal_offline: arg(args, "--offline").as_deref() == Some("mal"),
        pok_ell: arg(args, "--pokell").map(|x| x.parse().unwrap()).unwrap_or(0),
        legacy_v04: arg(args, "--profile").as_deref() == Some("v04"),
        mpc_fp: arg(args, "--mpc").as_deref() == Some("fp"),
        compact_wire: arg(args, "--wire").as_deref() == Some("compact"),
        bw_mbps: arg(args, "--bw").map(|x| x.parse().unwrap()).unwrap_or(0),
    };
    pqwov::node::set_wire(&cfg);
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    let exe = std::env::current_exe().unwrap();
    let mut children = Vec::new();
    let mut seedrng = ChaCha20Rng::seed_from_u64(seed ^ 0xA5A5);
    for l in 0..a {
        // each trustee's private seed is generated here and passed only to that process
        let s: u64 = seedrng.gen();
        children.push(
            std::process::Command::new(&exe)
                .args(["--role", "trustee", "--id", &l.to_string(), "--hub", &addr, "--seed", &s.to_string()])
                .stderr(std::process::Stdio::piped())
                .spawn()
                .expect("spawn trustee"),
        );
    }
    children.push(
        std::process::Command::new(&exe).args(["--role", "auditor", "--hub", &addr]).stderr(std::process::Stdio::piped()).spawn().expect("spawn auditor"),
    );
    // stream every child's stderr: echo it at once (a panicking trustee is visible immediately)
    // and keep its self-reported peak memory (VmHWM)
    let peak_handles: Vec<std::thread::JoinHandle<(u64, u64)>> = children
        .iter_mut()
        .enumerate()
        .map(|(ci, c)| {
            let e = c.stderr.take().expect("piped stderr");
            std::thread::spawn(move || {
                let (mut peak, mut squeezes) = (0u64, 0u64);
                for line in std::io::BufRead::lines(std::io::BufReader::new(e)).map_while(Result::ok) {
                    if let Some(v) = line.strip_prefix("PEAK_RSS_KB ") {
                        peak = v.trim().parse().unwrap_or(0);
                    } else if let Some(v) = line.strip_prefix("FS_SQUEEZES ") {
                        squeezes = v.trim().parse().unwrap_or(0);
                    } else {
                        eprintln!("[child {ci}] {line}");
                    }
                }
                (peak, squeezes)
            })
        })
        .collect();
    // accept connections; identify by Hello
    let (tx, rx) = mpsc::channel::<(usize, Msg, usize)>();
    let mut conns: BTreeMap<usize, Conn> = BTreeMap::new(); // key: trustee id, or usize::MAX for auditor
    for _ in 0..a + 1 {
        let (s, _) = listener.accept().unwrap();
        s.set_nodelay(true).ok();
        // T006: the relay's link to each party is paced at the configured rate (downlink)
        pqwov::node::pace_socket(&s, cfg.bw_mbps);
        let mut r = BufReader::new(s.try_clone().unwrap());
        let (hello, _) = read_msg(&mut r).unwrap();
        let id = match hello {
            Msg::Hello { trustee: Some(l) } => l,
            _ => usize::MAX,
        };
        conns.insert(id, Conn { w: Arc::new(Mutex::new(BufWriter::new(s))) });
        let tx2 = tx.clone();
        std::thread::spawn(move || loop {
            match read_msg(&mut r) {
                Ok((m, nb)) => {
                    if tx2.send((id, m, nb)).is_err() {
                        break;
                    }
                }
                Err(_) => break,
            }
        });
    }
    let half = Duration::from_millis(rtt / 2);
    let mut stats: BTreeMap<String, (f64, usize, usize)> = BTreeMap::new(); // phase -> (secs, bytes in, bytes out)
    let send_all = |conns: &BTreeMap<usize, Conn>, m: &Msg, to_auditor: bool| -> usize {
        std::thread::sleep(half);
        let mut out = 0;
        for (id, c) in conns {
            if *id == usize::MAX && !to_auditor {
                continue;
            }
            out += write_msg(&mut *c.w.lock().unwrap(), m).unwrap();
        }
        out
    };
    // messages that arrived early (e.g. a fast trustee's Root while OLE responses are still being
    // forwarded) are kept here and consumed by the next phase
    let backlog: std::cell::RefCell<std::collections::VecDeque<(usize, Msg, usize)>> = Default::default();
    // collect one message per trustee for `phase`
    let collect = |rx: &mpsc::Receiver<(usize, Msg, usize)>, a: usize| -> (Vec<Msg>, usize) {
        let mut got: BTreeMap<usize, Msg> = BTreeMap::new();
        let mut bytes = 0;
        while got.len() < a {
            let next = backlog.borrow_mut().pop_front();
            let (id, m, nb) = match next {
                Some(x) => x,
                None => rx.recv().unwrap(),
            };
            if let Msg::Abort { reason } = &m {
                panic!("trustee {id} aborted: {reason}");
            }
            bytes += nb;
            got.insert(id, m);
        }
        (got.into_values().collect(), bytes)
    };
    let t_all = Instant::now();
    // Setup
    let t0 = Instant::now();
    let o = send_all(&conns, &Msg::Setup(cfg.clone()), true);
    stats.insert("0_setup".into(), (t0.elapsed().as_secs_f64(), 0, o));
    // DKG with key proofs
    let t0 = Instant::now();
    let (ks, bin) = collect(&rx, a);
    let b_list: Vec<Vec<Fp>> = ks.iter().map(|m| if let Msg::KeyShare { b_j, .. } = m { b_j.clone() } else { unreachable!() }).collect();
    let o = send_all(&conns, &Msg::Bundle { phase: "keys".into(), msgs: ks }, true);
    stats.insert("1_dkg".into(), (t0.elapsed().as_secs_f64(), bin, o));
    // voters (public ballots) and aggregation by the board
    let t0 = Instant::now();
    let pb = Public::new(cfg.clone());
    let p = &pb.params;
    let mut b = vec![Fp::ZERO; p.ring_n];
    for bj in &b_list {
        for i in 0..p.ring_n {
            b[i] += bj[i];
        }
    }
    let pk = rlwe_p::PublicKey { a: pb.a_poly.clone(), b };
    let full_ballots = arg(args, "--ballots").as_deref() == Some("full");
    let mut board_stats = serde_json::Value::Null;
    let mut binding: Option<pqwov::node::BoardBinding> = None;
    let (weights, votes, mut pre_cts): (Vec<num_bigint::BigUint>, Vec<u64>, Option<Vec<Ct>>, ) = if full_ballots {
        // T005 end-to-end pipeline: registration snapshot, proof-carrying ballots under the joint
        // DKG key, admission into the sealed board, seal, independent audit; the trustees then
        // decide on the aggregate of exactly the sealed ballots.
        let (w, v, c, st, bnd) = full_ballot_phase(&pb, &pk, n, lw, seed, &cfg.tau_mode);
        board_stats = st;
        binding = Some(bnd);
        (w, v, Some(c))
    } else {
        let mut vr = ChaCha20Rng::seed_from_u64(seed ^ 0x5157);
        let weights: Vec<num_bigint::BigUint> =
            (0..n).map(|_| num_bigint::BigUint::from(vr.gen::<u64>()) % (num_bigint::BigUint::from(1u8) << lw.min(64))).collect();
        let votes: Vec<u64> = (0..n).map(|_| vr.gen_range(0..2)).collect();
        (weights, votes, None)
    };
    let mut vr = ChaCha20Rng::seed_from_u64(seed ^ 0x5157);
    let w: num_bigint::BigUint = weights.iter().zip(&votes).filter(|(_, v)| **v == 1).map(|(x, _)| x.clone()).sum();
    let tau = match cfg.tau_mode.as_str() {
        "Wm1" => {
            if w > num_bigint::BigUint::from(0u8) {
                &w - 1u32
            } else {
                w.clone()
            }
        }
        "Wp1" => &w + 1u32,
        _ => w.clone(),
    };
    let expected = tau <= w;
    let cts: Vec<Ct> = match pre_cts.take() {
        Some(c) => c,
        None => (0..n)
            .map(|i| {
                let x = if votes[i] == 1 { weights[i].clone() } else { num_bigint::BigUint::from(0u8) };
                let msg = pqwov::ballot::limbs(&x, p.beta, p.k_limbs);
                rlwe_p::encrypt(&mut vr, &pb.nt, &pk, &msg, p.ell_p, p.eta).0
            })
            .collect(),
    };
    let refs: Vec<&Ct> = cts.iter().collect();
    let agg = rlwe_p::aggregate(&refs, p.ring_n, &p.shift_digits(&tau), p.ell_p);
    // session context: bound to the sealed board in the pipeline (T006, audit A-1); the session-only
    // experiments have no board and use a seed-derived context
    let ctx = match &binding {
        Some(b) => {
            let c = b.session_ctx().expect("binding");
            b.check(&p, &pk, &agg, &c).expect("coordinator: aggregate must be the audited board sum");
            c
        }
        None => pa::ctx_digest(&[b"mpnode", &seed.to_le_bytes(), &tau.to_bytes_le()]),
    };
    let o = send_all(&conns, &Msg::Agg { agg_c0: agg.c0.clone(), agg_c1: agg.c1.clone(), ctx: ctx.to_vec(), expected, binding: binding.clone() }, true);
    stats.insert("2_ballots_aggregate".into(), (t0.elapsed().as_secs_f64(), 0, o));
    // OLE round 1 (broadcast among trustees) and pairwise responses
    let t0 = Instant::now();
    let (r1, bin) = collect(&rx, a);
    let o = send_all(&conns, &Msg::Bundle { phase: "ole1".into(), msgs: r1 }, false);
    let mut fwd = 0;
    let mut fwd_in = 0;
    let mut pending = a * (a - 1);
    let mut handles = Vec::new();
    while pending > 0 {
        let (src, m, nb) = rx.recv().unwrap();
        if !matches!(m, Msg::OleResp { .. } | Msg::MoleResp(_)) {
            backlog.borrow_mut().push_back((src, m, nb));
            continue;
        }
        fwd_in += nb;
        let dest = match &m {
            Msg::OleResp { to, .. } => Some(*to),
            Msg::MoleResp(r) => Some(r.to),
            _ => None,
        };
        if let Some(to) = dest {
            let wtr = conns[&to].w.clone();
            let bytes = bincode::serialized_size(&m).unwrap() as usize + 8;
            fwd += bytes;
            let d = half;
            handles.push(std::thread::spawn(move || {
                std::thread::sleep(d);
                write_msg(&mut *wtr.lock().unwrap(), &m).unwrap();
            }));
            pending -= 1;
        }
    }
    for h in handles {
        h.join().unwrap();
    }
    stats.insert("3_offline_ole".into(), (t0.elapsed().as_secs_f64(), bin + fwd_in, o + fwd));
    // online rounds
    let online_phase = |name: &str, stats: &mut BTreeMap<String, (f64, usize, usize)>| {
        let t0 = Instant::now();
        let (msgs, bin) = collect(&rx, a);
        let o = send_all(&conns, &Msg::Bundle { phase: name.into(), msgs }, true);
        let e = stats.entry(name.into()).or_insert((0.0, 0, 0));
        e.0 += t0.elapsed().as_secs_f64();
        e.1 += bin;
        e.2 += o;
    };
    online_phase("4_commit", &mut stats);
    online_phase("5_sacrifice", &mut stats);
    online_phase("5_sacrifice", &mut stats);
    for _ in mul_levels(&pb) {
        online_phase("6_beaver", &mut stats);
    }
    online_phase("7_proof0", &mut stats);
    online_phase("8_output", &mut stats);
    // audit result
    let t0 = Instant::now();
    let (_, m, _) = loop {
        let x = rx.recv().unwrap();
        if x.0 == usize::MAX {
            break x;
        }
    };
    let total = t_all.elapsed().as_secs_f64();
    // peak resident memory (VmHWM) of every child, reported on its stderr
    for c in children.iter_mut() {
        let _ = c.wait();
    }
    let child_stats: Vec<(u64, u64)> = peak_handles.into_iter().map(|h| h.join().unwrap_or((0, 0))).collect();
    let child_peaks: Vec<u64> = child_stats.iter().map(|x| x.0).collect();
    // T007: Fiat–Shamir squeezes per process (trustees: as provers; auditor: as verifier)
    let fs_trustees: Vec<u64> = child_stats.iter().take(a).map(|x| x.1).collect();
    let fs_auditor = child_stats.last().map(|x| x.1).unwrap_or(0);
    let auditor_peak = child_peaks.last().copied().unwrap_or(0);
    let trustee_peak = child_peaks.iter().take(a).copied().max().unwrap_or(0);
    if let Msg::Audit { decision, reason, secs, transcript_bytes } = m {
        let net: usize = stats.values().map(|v| v.1 + v.2).sum();
        let out = serde_json::json!({
            "mode": "mpnode", "n": n, "lw": lw, "a": a, "rtt_ms": rtt, "bw_mbps": cfg.bw_mbps,
            "fs_squeezes": {"trustees": fs_trustees, "auditor": fs_auditor},
            "wire": if cfg.compact_wire && cfg.mpc_fp { "compact" } else { "v5" }, "ext": pqwov::field::EXT, "t": t,
            "gates": pb.gates(), "beaver_rounds": mul_levels(&pb).len(),
            "decision": decision, "expected": expected, "ok": decision == Some(expected), "abort": reason,
            "secs_total": total, "secs_audit": secs, "secs_wait_audit": t0.elapsed().as_secs_f64(),
            "phases": stats.iter().map(|(k, v)| (k.clone(), serde_json::json!({"secs": v.0, "bytes_in": v.1, "bytes_out": v.2}))).collect::<serde_json::Map<_, _>>(),
            "network_bytes_total": net, "public_transcript_bytes": transcript_bytes,
            "offline": if cfg.mal_offline { "mal" } else { "ole" },
            "pok_ell": if cfg.mal_offline { if cfg.pok_ell == 0 { 10 } else { cfg.pok_ell } } else { 0 },
            "profile": if cfg.legacy_v04 { "v04" } else { "v05" },
            "mpc": if cfg.mpc_fp { "fp_kappa5" } else { "ext5" },
            "ballots": if full_ballots { "full" } else { "ciphertext_only" },
            "board": board_stats,
            "peak_rss_kb": {"hub": vm_hwm_kb(), "trustee_max": trustee_peak, "auditor": auditor_peak},
        });
        println!("{}", out);
    }
}

fn connect(args: &[String], trustee: Option<usize>) -> (BufReader<TcpStream>, BufWriter<TcpStream>) {
    let hub = arg(args, "--hub").unwrap();
    let s = TcpStream::connect(hub).unwrap();
    s.set_nodelay(true).ok();
    let r = BufReader::new(s.try_clone().unwrap());
    let mut w = BufWriter::new(s);
    write_msg(&mut w, &Msg::Hello { trustee }).unwrap();
    (r, w)
}

fn expect_bundle(r: &mut BufReader<TcpStream>) -> Vec<Msg> {
    match read_msg(r).unwrap().0 {
        Msg::Bundle { msgs, .. } => msgs,
        _ => panic!("expected bundle"),
    }
}

// ======================================================================= trustee process
fn trustee(args: &[String]) {
    let l: usize = arg(args, "--id").unwrap().parse().unwrap();
    let seed: u64 = arg(args, "--seed").unwrap().parse().unwrap();
    let (mut r, mut w) = connect(args, Some(l));
    let cfg = match read_msg(&mut r).unwrap().0 {
        Msg::Setup(c) => c,
        _ => panic!("setup"),
    };
    pqwov::node::set_wire(&cfg);
    pqwov::node::pace_socket(w.get_ref(), cfg.bw_mbps);
    let pb = Public::new(cfg.clone());
    let p = &pb.params;
    let mut rng = ChaCha20Rng::seed_from_u64(seed);
    // DKG: own key share + π^K
    let key = rlwe_p::keygen_share(&mut rng, &pb.nt, &pb.a_poly, p.eta);
    let kst = KeyStatement { nt: &pb.nt, a: &pb.a_poly, b_j: &key.share.b_j, eta: p.eta, ctx: b"pqwov-dkg".to_vec() };
    let (kp_root, kp_proof) = keyproof::prove_key(&mut rng, &kst, keyproof::key_witness(&key), KP_ELL, cfg.lig_t);
    write_msg(&mut w, &Msg::KeyShare { l, b_j: key.share.b_j.clone(), kp_root: kp_root.to_vec(), kp_proof }).unwrap();
    let keys = expect_bundle(&mut r);
    let mut b_list = vec![vec![]; cfg.a];
    for m in &keys {
        if let Msg::KeyShare { l: j, b_j, kp_root, kp_proof } = m {
            let st = KeyStatement { nt: &pb.nt, a: &pb.a_poly, b_j, eta: p.eta, ctx: b"pqwov-dkg".to_vec() };
            if keyproof::verify_key(&st, to_h(kp_root), kp_proof, KP_ELL, cfg.lig_t).is_err() {
                write_msg(&mut w, &Msg::Abort { reason: format!("bad key proof from {j}") }).unwrap();
                return;
            }
            b_list[*j] = b_j.clone();
        }
    }
    let (agg, ctx, binding) = match read_msg(&mut r).unwrap().0 {
        Msg::Agg { agg_c0, agg_c1, ctx, binding, .. } => (Ct { c0: agg_c0, c1: agg_c1 }, to_h(&ctx), binding),
        _ => panic!("agg"),
    };
    // T006 (audit A-1): an honest trustee decides only for the sealed board of a poll for its key
    if let Some(bnd) = &binding {
        let mut bsum = vec![Fp::ZERO; p.ring_n];
        for bj in &b_list {
            for i in 0..p.ring_n {
                bsum[i] += bj[i];
            }
        }
        let jpk = rlwe_p::PublicKey { a: pb.a_poly.clone(), b: bsum };
        if let Err(e) = bnd.check(&p, &jpk, &agg, &ctx) {
            write_msg(&mut w, &Msg::Abort { reason: format!("board binding: {e}") }).unwrap();
            return;
        }
    }
    // dealer-free preprocessing (2 triples per gate)
    let gates = pb.gates();
    let per = 1 + pb.lay.kappa; // triples per gate (main + κ auxiliary)
    let t3 = if cfg.mal_offline {
        // T004: actively secure preprocessing — verify every PoK1 before responding and every PoK2
        // before decrypting; any failure aborts the session (identifying the prover)
        let mctx = pqwov::mole::MCtx::new();
        let ell = if cfg.pok_ell == 0 { 10 } else { cfg.pok_ell };
        let prm = if cfg.mpc_fp {
            assert!(!cfg.legacy_v04, "the v0.4 profile has no F_p mode");
            pqwov::mole::MParams::fp(ell, 4)
        } else if cfg.legacy_v04 {
            pqwov::mole::MParams::v04(ell, 10)
        } else {
            pqwov::mole::MParams::new(ell, 10)
        };
        let sid: Vec<u8> = ctx.to_vec();
        let (mut mp, own) = pqwov::mole::MoleParty::new(&mctx, &prm, &sid, l, per * gates, rng.gen());
        write_msg(&mut w, &Msg::MoleRound1(Box::new(own.clone()))).unwrap();
        let r1 = expect_bundle(&mut r);
        for m in &r1 {
            if let Msg::MoleRound1(m1) = m {
                if m1.l != l {
                    if let Err(e) = mp.check_r1(&mctx, &prm, m1) {
                        write_msg(&mut w, &Msg::Abort { reason: format!("{e:?}") }).unwrap();
                        return;
                    }
                    let resp = mp.respond_to(&mctx, &prm, m1);
                    write_msg(&mut w, &Msg::MoleResp(Box::new(resp))).unwrap();
                }
            }
        }
        for _ in 0..cfg.a - 1 {
            match read_msg(&mut r).unwrap().0 {
                Msg::MoleResp(m2) if m2.to == l => {
                    if let Err(e) = mp.absorb(&mctx, &prm, &own, &m2) {
                        write_msg(&mut w, &Msg::Abort { reason: format!("{e:?}") }).unwrap();
                        return;
                    }
                }
                _ => panic!("mole response"),
            }
        }
        mp.triples()
    } else {
        let octx = pqwov::ole::Ctx::new();
        assert!(!cfg.mpc_fp, "the T003 semi-honest OLE produces F_{{p^5}} triples only");
        let (mut op, cts) = pqwov::ole::OleParty::new(&octx, l, per * gates, rng.gen());
        write_msg(&mut w, &Msg::OleRound1 { l, pk: op.pk.clone(), cts }).unwrap();
        let r1 = expect_bundle(&mut r);
        for m in &r1 {
            if let Msg::OleRound1 { l: i, pk, cts } = m {
                if *i != l {
                    let resp = op.respond_to(&octx, pk, cts);
                    write_msg(&mut w, &Msg::OleResp { from: l, to: *i, cts: resp }).unwrap();
                }
            }
        }
        for _ in 0..cfg.a - 1 {
            match read_msg(&mut r).unwrap().0 {
                Msg::OleResp { to, cts, .. } if to == l => op.absorb(&octx, &cts),
                _ => panic!("ole response"),
            }
        }
        op.triples()
    };
    // per gate: the main triple followed by κ auxiliary triples
    let tri: Vec<Vec<Fx>> = (0..gates).map(|g| (0..per).flat_map(|i| t3[per * g + i]).collect()).collect();
    // online
    let mut party = Party::new(&pb, l, &key, &agg, &tri, rng.gen());
    write_msg(&mut w, &Msg::Root { l, root: party.root().to_vec() }).unwrap();
    let roots: Vec<H> = expect_bundle(&mut r).iter().map(|m| if let Msg::Root { root, .. } = m { to_h(root) } else { unreachable!() }).collect();
    let chi = pa::derive_chi(&ctx, &roots, &pb.lay);
    let (rho, sig) = party.sacrifice1(&pb, &chi);
    write_msg(&mut w, &Msg::Sac1 { l, rho, sig }).unwrap();
    let s1 = expect_bundle(&mut r);
    let nk = gates * pb.lay.kappa; // one sacrifice check per (gate, auxiliary triple)
    let mut rho_pub = vec![Fx::ZERO; nk];
    let mut sig_pub = vec![Fx::ZERO; nk];
    let mut tr = PublicTranscript {
        ctx,
        roots: roots.clone(),
        chi: chi.clone(),
        sac_rho: vec![vec![]; cfg.a],
        sac_sig: vec![vec![]; cfg.a],
        sac_z: vec![vec![]; cfg.a],
        bd: vec![vec![Fx::ZERO; gates]; cfg.a],
        be: vec![vec![Fx::ZERO; gates]; cfg.a],
        proofs0: vec![],
        outputs: vec![None; cfg.a],
        proofs1: vec![None; cfg.a],
    };
    for m in &s1 {
        if let Msg::Sac1 { l: j, rho, sig } = m {
            for i in 0..nk {
                rho_pub[i] += rho[i];
                sig_pub[i] += sig[i];
            }
            tr.sac_rho[*j] = rho.clone();
            tr.sac_sig[*j] = sig.clone();
        }
    }
    let z = party.sacrifice2(&pb, &chi, &rho_pub, &sig_pub);
    write_msg(&mut w, &Msg::Sac2 { l, z }).unwrap();
    let s2 = expect_bundle(&mut r);
    let mut zsum = vec![Fx::ZERO; nk];
    for m in &s2 {
        if let Msg::Sac2 { l: j, z } = m {
            for i in 0..nk {
                zsum[i] += z[i];
            }
            tr.sac_z[*j] = z.clone();
        }
    }
    if zsum.iter().any(|x| !x.is_zero()) {
        write_msg(&mut w, &Msg::Abort { reason: "sacrifice".into() }).unwrap();
        return;
    }
    for lv in 0..pb.sched.len() {
        if pb.sched[lv].0.is_empty() {
            party.beaver_close(&pb, lv, &[], &[]);
            continue;
        }
        let (d, e) = party.beaver_open(&pb, lv);
        write_msg(&mut w, &Msg::Beaver { l, level: lv, d, e }).unwrap();
        let bb = expect_bundle(&mut r);
        let k = pb.sched[lv].0.len();
        let mut dsum = vec![Fx::ZERO; k];
        let mut esum = vec![Fx::ZERO; k];
        for m in &bb {
            if let Msg::Beaver { l: j, d, e, .. } = m {
                for i in 0..k {
                    dsum[i] += d[i];
                    esum[i] += e[i];
                    let g = pb.gate_of[pb.sched[lv].0[i]];
                    tr.bd[*j][g] = d[i];
                    tr.be[*j][g] = e[i];
                }
            }
        }
        party.beaver_close(&pb, lv, &dsum, &esum);
    }
    let pr0 = party.prove0(&pb, &agg, ctx, &b_list[l], &tr, &rho_pub, &sig_pub);
    write_msg(&mut w, &Msg::Proof0 { l, proof: pr0 }).unwrap();
    let p0 = expect_bundle(&mut r);
    // honest trustees verify every shot-0 proof before releasing their output share
    tr.proofs0 = p0.iter().map(|m| if let Msg::Proof0 { proof, .. } = m { proof.clone() } else { unreachable!() }).collect();
    let inp = pb.session_input(&agg, ctx, &b_list);
    if let Err((reason, _)) = pa::verify_transcript(&inp, &pb.circ, &pb.order, &pb.lay, &tr, 0) {
        write_msg(&mut w, &Msg::Abort { reason }).unwrap();
        return;
    }
    let (val, pr1) = party.output(&pb, &agg, ctx, &b_list[l]);
    write_msg(&mut w, &Msg::Output { l, val, proof: pr1 }).unwrap();
    let _ = expect_bundle(&mut r);
}

// ======================================================================= auditor process
fn auditor(args: &[String]) {
    let (mut r, mut w) = connect(args, None);
    let cfg = match read_msg(&mut r).unwrap().0 {
        Msg::Setup(c) => c,
        _ => panic!(),
    };
    pqwov::node::set_wire(&cfg);
    pqwov::node::pace_socket(w.get_ref(), cfg.bw_mbps);
    let pb = Public::new(cfg.clone());
    let mut tbytes = 0usize;
    let keys = expect_bundle(&mut r);
    let mut b_list = vec![vec![]; cfg.a];
    for m in &keys {
        if let Msg::KeyShare { l, b_j, .. } = m {
            b_list[*l] = b_j.clone();
        }
        tbytes += bincode::serialized_size(m).unwrap() as usize;
    }
    let (agg, ctx, binding) = match read_msg(&mut r).unwrap().0 {
        Msg::Agg { agg_c0, agg_c1, ctx, binding, .. } => (Ct { c0: agg_c0, c1: agg_c1 }, to_h(&ctx), binding),
        _ => panic!(),
    };
    let gates = pb.gates();
    let mut bundles = Vec::new();
    // roots, sac1, sac2, one per multiplication level, proof0, outputs
    let nphase = 5 + mul_levels(&pb).len();
    for _ in 0..nphase {
        let b = expect_bundle(&mut r);
        tbytes += b.iter().map(|m| bincode::serialized_size(m).unwrap() as usize).sum::<usize>();
        bundles.push(b);
    }
    let t0 = Instant::now();
    let a = cfg.a;
    let roots: Vec<H> = bundles[0].iter().map(|m| if let Msg::Root { root, .. } = m { to_h(root) } else { unreachable!() }).collect();
    let mut tr = PublicTranscript {
        ctx,
        roots: roots.clone(),
        chi: pa::derive_chi(&ctx, &roots, &pb.lay),
        sac_rho: vec![vec![]; a],
        sac_sig: vec![vec![]; a],
        sac_z: vec![vec![]; a],
        bd: vec![vec![Fx::ZERO; gates]; a],
        be: vec![vec![Fx::ZERO; gates]; a],
        proofs0: vec![],
        outputs: vec![None; a],
        proofs1: vec![None; a],
    };
    for m in &bundles[1] {
        if let Msg::Sac1 { l, rho, sig } = m {
            tr.sac_rho[*l] = rho.clone();
            tr.sac_sig[*l] = sig.clone();
        }
    }
    for m in &bundles[2] {
        if let Msg::Sac2 { l, z } = m {
            tr.sac_z[*l] = z.clone();
        }
    }
    let mut bi = 3;
    for lv in mul_levels(&pb) {
        for m in &bundles[bi] {
            if let Msg::Beaver { l, d, e, .. } = m {
                for (i, &node) in pb.sched[lv].0.iter().enumerate() {
                    let g = pb.gate_of[node];
                    tr.bd[*l][g] = d[i];
                    tr.be[*l][g] = e[i];
                }
            }
        }
        bi += 1;
    }
    tr.proofs0 = bundles[bi].iter().map(|m| if let Msg::Proof0 { proof, .. } = m { proof.clone() } else { unreachable!() }).collect();
    for m in &bundles[bi + 1] {
        if let Msg::Output { l, val, proof } = m {
            tr.outputs[*l] = Some(*val);
            tr.proofs1[*l] = Some(proof.clone());
        }
    }
    let inp = pb.session_input(&agg, ctx, &b_list);
    // T006 (audit A-1): the auditor accepts a decision only for the sealed board of the poll
    let bound = match &binding {
        Some(bnd) => {
            let mut bsum = vec![Fp::ZERO; pb.params.ring_n];
            for bj in &b_list {
                for i in 0..pb.params.ring_n {
                    bsum[i] += bj[i];
                }
            }
            let jpk = rlwe_p::PublicKey { a: pb.a_poly.clone(), b: bsum };
            bnd.check(&pb.params, &jpk, &agg, &ctx).map_err(|e| (format!("board binding: {e}"), vec![]))
        }
        None => Ok(()),
    };
    let res = bound.and_then(|_| pa::verify_transcript(&inp, &pb.circ, &pb.order, &pb.lay, &tr, 1));
    let secs = t0.elapsed().as_secs_f64();
    let (decision, reason) = match res {
        Ok(b) => (b, None),
        Err((e, _)) => (None, Some(e)),
    };
    write_msg(&mut w, &Msg::Audit { decision, reason, secs, transcript_bytes: tbytes + ligero::HLEN }).unwrap();
}

/// Threshold τ for the given mode relative to W.
fn tau_for(w: &num_bigint::BigUint, mode: &str) -> num_bigint::BigUint {
    match mode {
        "Wm1" if *w > num_bigint::BigUint::from(0u8) => w - 1u32,
        "Wp1" => w + 1u32,
        _ => w.clone(),
    }
}

/// T005 end-to-end ballot phase (runs in the coordinator, i.e. voters + publisher + auditor):
/// registration of n credentials with L_w-bit weights, proof-carrying ballots (R_ballot, Ligero),
/// admission with parallel proof verification, seal, independent (parallel) audit.
fn full_ballot_phase(
    pb: &Public,
    pk: &rlwe_p::PublicKey,
    n: usize,
    lw: u32,
    seed: u64,
    tau_mode: &str,
) -> (Vec<num_bigint::BigUint>, Vec<u64>, Vec<Ct>, serde_json::Value, pqwov::node::BoardBinding) {
    use pqwov::ballot_full::{cred_of, honest_witness, leaf_of, prove, verify, BallotParams, Registry, VoterSecret};
    use pqwov::field::FieldRng;
    use pqwov::sealed_board::{audit_par, pk_hash, Board, ChainRecord, PollCtx};
    use rayon::prelude::*;
    let p = &pb.params;
    let threads = 4;
    let pool = rayon::ThreadPoolBuilder::new().num_threads(threads).build().unwrap();
    let bp = BallotParams { ring_n: p.ring_n, eta: p.eta, depth: 20, lw, beta: p.beta, k_limbs: p.k_limbs, ell_p: p.ell_p, lig_ell: 2048, lig_t: pb.cfg.lig_t };
    let mut vr = ChaCha20Rng::seed_from_u64(seed ^ 0xB0A7D);
    let t0 = Instant::now();
    let mut reg = Registry::new(bp.depth);
    let mut voters = Vec::with_capacity(n);
    for i in 0..n {
        let sigma = std::array::from_fn(|_| vr.fp());
        let w_bits: Vec<bool> = (0..lw as usize).map(|_| vr.gen::<bool>()).collect();
        reg.insert(i, leaf_of(&cred_of(&sigma), &w_bits));
        voters.push(VoterSecret { sigma, w_bits, index: i });
    }
    let secs_registry = t0.elapsed().as_secs_f64();
    let votes: Vec<u64> = (0..n).map(|_| vr.gen_range(0..2)).collect();
    let weights: Vec<num_bigint::BigUint> = voters
        .iter()
        .map(|v| v.w_bits.iter().enumerate().fold(num_bigint::BigUint::from(0u8), |acc, (j, b)| if *b { acc + (num_bigint::BigUint::from(1u8) << j) } else { acc }))
        .collect();
    let w: num_bigint::BigUint = weights.iter().zip(&votes).filter(|(_, v)| **v == 1).map(|(x, _)| x.clone()).sum();
    let tau = tau_for(&w, tau_mode);
    let ctxp = PollCtx {
        poll: [Fp(2026), Fp(seed % 1_000_000)],
        snapshot_root: reg.root(),
        tau: tau.to_bytes_le(),
        pk_hash: pk_hash(pk),
        // T006 (audit A-5): bind the poll to the full parameter set (ring, Ligero, MPC, OLE, profile)
        params_hash: pqwov::sealed_board::h512_pub(&[b"PQWOV/params/v5", &bincode::serialize(&pb.cfg).expect("cfg")]),
        capacity: n,
    };
    let tag = ctxp.fs_tag();
    // voters: proof-carrying ballots (independent, parallel only to save wall time)
    let t1 = Instant::now();
    let ballots: Vec<_> = pool.install(|| {
        voters
            .par_iter()
            .enumerate()
            .map(|(i, v)| {
                let mut r = ChaCha20Rng::seed_from_u64(seed.wrapping_mul(1_000_003).wrapping_add(i as u64));
                let (publ, wit) = honest_witness(&mut r, &bp, &pb.nt, pk, &reg, v, votes[i] == 1, ctxp.poll);
                let (pr, _) = prove(&mut r, &bp, &pb.nt, pk, &publ, &wit, &tag);
                (publ, pr)
            })
            .collect()
    });
    let secs_gen = t1.elapsed().as_secs_f64();
    // publisher: verify every ballot (parallel), then admit in arrival order and seal
    let t2 = Instant::now();
    let ok_all = pool.install(|| ballots.par_iter().all(|(publ, pr)| verify(&bp, &pb.nt, pk, publ, pr, &tag).is_ok()));
    assert!(ok_all, "honest ballot rejected");
    let mut board = Board::new(ctxp.clone(), &bp, &pb.nt, pk);
    // T006: admission consumes the ballots; after a ballot is stored (encoded) on the board only its
    // ciphertext is kept for the session, so no second full copy of the proofs stays in memory
    let mut cts: Vec<Ct> = Vec::with_capacity(ballots.len());
    for (publ, pr) in ballots {
        board.submit_preverified(&publ, &pr).expect("admission");
        cts.push(publ.ct);
    }
    let seal = board.seal();
    let mut chain = ChainRecord::default();
    chain.post_ctx(ctxp.digest());
    chain.post_seal(seal.seal);
    let man = board.manifest();
    let secs_admit = t2.elapsed().as_secs_f64();
    // independent auditor: re-derive everything from the chain record and the store
    let t3 = Instant::now();
    let rep = audit_par(&ctxp, &bp, &pb.nt, pk, &chain, &man, &board.store, threads).expect("board audit");
    let secs_audit = t3.elapsed().as_secs_f64();
    assert_eq!(rep.count, n);
    let store_bytes: usize = man.entries.iter().map(|e| board.store.get(&e.addr).unwrap().len()).sum();
    // ciphertexts in seal order; T006: they must sum to the audited board sum (checked again by
    // every trustee and the auditor through the session context, `BoardBinding::check`)
    let (mut s0, mut s1) = (vec![Fp::ZERO; pb.params.ring_n], vec![Fp::ZERO; pb.params.ring_n]);
    for c in &cts {
        for i in 0..pb.params.ring_n {
            s0[i] += c.c0[i];
            s1[i] += c.c1[i];
        }
    }
    assert!(s0 == rep.sum_c0 && s1 == rep.sum_c1, "session ciphertexts differ from the audited board");
    let binding = pqwov::node::BoardBinding::new(&ctxp, &rep.seal, rep.sum_c0.clone(), rep.sum_c1.clone());
    let st = serde_json::json!({
        "secs_registry": secs_registry, "secs_ballot_gen_wall": secs_gen, "secs_admission_wall": secs_admit,
        "secs_board_audit_wall": secs_audit, "threads": threads, "store_bytes": store_bytes,
        "chain_bytes": 64 + 64 + 1 + 64, "manifest_entries": man.entries.len(),
    });
    (weights, votes, cts, st, binding)
}
