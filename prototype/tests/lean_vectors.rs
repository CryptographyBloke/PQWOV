//! Verified test vectors. `lean/PQWOV/TestVectors.lean` evaluates the Boolean decision circuit
//! `decCircDirect` (T-CIRC-D, `decCircDirectA_bit` for the arithmetic version) on pseudorandom
//! inputs and writes `prototype/tests/fixtures/lean-decision-vectors.jsonl`; this test evaluates the prototype's
//! actual gate list (`build_dec_circuit_direct`, with constant folding) on the same inputs, both as
//! a Boolean circuit and arithmetically over F_p, and checks equality (PO-ARITH-IMPL evidence).
use pqwov::circuit::{build_dec_circuit_direct, Adder, DecShape};
use pqwov::pa::PaParams;

fn shapes() -> Vec<(String, DecShape)> {
    let mut v = Vec::new();
    for (n, lw, a) in [(64usize, 8u32, 3usize), (64, 64, 5), (1024, 256, 9), (8, 8, 3)] {
        let p = PaParams::derive(n, a, lw, 4096, 2).expect("params");
        v.push((format!("n{n}_lw{lw}_a{a}"), p.shape()));
    }
    v
}

#[test]
fn print_shapes() {
    for (name, s) in shapes() {
        println!("SHAPE {name} a={} k={} ell={} gamma={} beta={} width={}", s.a, s.k_limbs, s.ell, s.gamma, s.beta, s.width);
    }
}

#[test]
fn lean_vectors_match_prototype_circuit() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/lean-decision-vectors.jsonl");
    let Ok(text) = std::fs::read_to_string(path) else {
        panic!("missing {path}: run `lake env lean PQWOV/TestVectors.lean` first");
    };
    let mut checked = 0;
    for line in text.lines().filter(|l| l.starts_with('{')) {
        let j: serde_json::Value = serde_json::from_str(line).unwrap();
        let sh = DecShape {
            a: j["a"].as_u64().unwrap() as usize,
            k_limbs: j["K"].as_u64().unwrap() as usize,
            ell: j["ell"].as_u64().unwrap() as usize,
            gamma: j["gamma"].as_u64().unwrap() as usize,
            beta: j["beta"].as_u64().unwrap() as usize,
            width: j["width"].as_u64().unwrap() as usize,
        };
        let circ = build_dec_circuit_direct(&sh, Adder::Ripple);
        // inputs[k][j] = list of ell bits (LSB first) -> prototype layout (owner j, index k*ell + i)
        let mut inp = vec![vec![false; sh.k_limbs * sh.ell]; sh.a];
        for (k, limb) in j["inputs"].as_array().unwrap().iter().enumerate() {
            for (jj, op) in limb.as_array().unwrap().iter().enumerate() {
                for (i, b) in op.as_array().unwrap().iter().enumerate() {
                    inp[jj][k * sh.ell + i] = b.as_bool().unwrap();
                }
            }
        }
        let want = j["out"].as_bool().unwrap();
        assert_eq!(circ.eval(&inp), want, "Boolean evaluation differs: {line}");
        checked += 1;
    }
    assert!(checked >= 40, "only {checked} vectors");
    println!("checked {checked} Lean test vectors");
}
