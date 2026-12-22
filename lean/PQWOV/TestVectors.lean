/-
PQ-WOV — Verified test-vector generation (PO-ARITH-IMPL evidence).

Evaluates the Boolean decision circuit `decCircDirect` (whose integer semantics is T-CIRC-D and whose
arithmetic version is `ArithLift.decCircDirectA_bit`) on pseudorandom inputs for the shapes the
prototype derives (`prototype/tests/lean_vectors.rs::shapes`) and prints JSON lines. The prototype
test evaluates its real gate list (with constant folding) on the same inputs.
Not part of the library build. Run:  lake env lean PQWOV/TestVectors.lean > ../prototype/tests/fixtures/lean-decision-vectors.jsonl
-/
import PQWOV.Direct

open PQWOV Circ

def lcgStep (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

/-- `count` pseudorandom bits (LSB-first lists) from a seed. -/
def randBits (s : UInt64) (count : Nat) : List Bool × UInt64 :=
  (List.range count).foldl
    (fun acc _ => let s' := lcgStep acc.2; (acc.1 ++ [((s' >>> 33) &&& 1) == 1], s')) ([], s)

def boolsJson (bs : List Bool) : String := "[" ++ ",".intercalate (bs.map toString) ++ "]"

/-- one vector: inputs[k][j] has `ell` bits. -/
def vector (a K ell gamma beta width : Nat) (seed : UInt64) : String :=
  let (inp, _) := (List.range K).foldl (fun (acc : List (List (List Bool)) × UInt64) _ =>
      let (ops, s) := (List.range a).foldl (fun (acc2 : List (List Bool) × UInt64) _ =>
          let (bs, s2) := randBits acc2.2 ell
          (acc2.1 ++ [bs], s2)) ([], acc.2)
      (acc.1 ++ [ops], s)) ([], seed)
  let out := decCircDirect ell gamma beta width K (fun k => inp.getD k [])
  "{\"a\":" ++ toString a ++ ",\"K\":" ++ toString K ++ ",\"ell\":" ++ toString ell ++
    ",\"gamma\":" ++ toString gamma ++ ",\"beta\":" ++ toString beta ++ ",\"width\":" ++ toString width ++
    ",\"seed\":" ++ toString seed.toNat ++
    ",\"inputs\":[" ++ ",".intercalate (inp.map (fun ops => "[" ++ ",".intercalate (ops.map boolsJson) ++ "]")) ++
    "],\"out\":" ++ toString out ++ "}"

def shapesT004 : List (Nat × Nat × Nat × Nat × Nat × Nat) :=
  [(3, 1, 19, 3, 8, 15), (5, 2, 44, 4, 32, 71), (9, 11, 40, 5, 24, 268), (3, 1, 16, 3, 8, 12)]

#eval IO.println ("\n".intercalate (shapesT004.flatMap (fun (a, K, ell, g, b, w) =>
  (List.range 12).map (fun i => vector a K ell g b w (UInt64.ofNat (1000 * a + 31 * i + 7))))))
