/-
PQ-WOV — T004: correctness of the prototype builder's constant folding (PO-ARITH-IMPL, gate level).

`prototype/src/circuit.rs::Builder` creates nodes `Input | Lin {terms, c} | Mul(i, j)` and folds
constants: `mul` returns `C false` if a factor is the constant 0, the other factor if one is the
constant 1, and `x` for `x·x` (bits are idempotent); `lin` moves constant wires into `c`, merges
repeated node indices, drops zero coefficients, returns a constant if no term remains and the
single wire itself for `1·x + 0`. These lemmas show that every folding rule preserves the
arithmetic value of the wire in any commutative ring (the multiplication rule needs the wire to
carry a bit, which holds on all wires of DecCirc-D). The correspondence of these Lean rules to the
Rust code is by inspection (rules quoted above); the gate list itself is checked against
`decCircDirect` by verified test vectors (`TestVectors.lean`, `prototype/tests/lean_vectors.rs`).
-/
import Mathlib
import PQWOV.MPC

namespace PQWOV.Gates

/-- A wire: a constant bit or a node index (Rust `W`). -/
inductive W
  | C (b : Bool)
  | V (i : ℕ)
  deriving DecidableEq

variable {R : Type*} [CommRing R]

/-- Value of a wire given node values. -/
def wval (val : ℕ → R) : W → R
  | .C b => bitR b
  | .V i => val i

/-- Rust `Builder::mul`: `some w` = folded to an existing wire, `none` = a `Mul` node is created. -/
def foldMul : W → W → Option W
  | .C false, _ => some (.C false)
  | .C true, o => some o
  | .V _, .C false => some (.C false)
  | .V i, .C true => some (.V i)
  | .V i, .V j => if i = j then some (.V i) else none

theorem foldMul_correct (val : ℕ → R) (hbit : ∀ i, val i * val i = val i) :
    ∀ (x y w : W), foldMul x y = some w → wval val w = wval val x * wval val y
  | .C false, y, w, h => by
    simp only [foldMul, Option.some.injEq] at h; subst h; simp [wval, bitR]
  | .C true, y, w, h => by
    simp only [foldMul, Option.some.injEq] at h; subst h; simp [wval, bitR]
  | .V i, .C false, w, h => by
    simp only [foldMul, Option.some.injEq] at h; subst h; simp [wval, bitR]
  | .V i, .C true, w, h => by
    simp only [foldMul, Option.some.injEq] at h; subst h; simp [wval, bitR]
  | .V i, .V j, w, h => by
    by_cases hij : i = j
    · subst hij
      simp only [foldMul, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp [wval, hbit]
    · simp [foldMul, hij] at h

/-- Value of an affine combination over node indices. -/
def linVal (val : ℕ → R) (ts : List (ℤ × ℕ)) (c : ℤ) : R :=
  (ts.map (fun t => (t.1 : R) * val t.2)).sum + c

/-- Insert a term, merging with an existing entry for the same index (Rust `iter_mut().find`). -/
def insertTerm : List (ℤ × ℕ) → ℤ × ℕ → List (ℤ × ℕ)
  | [], t => [t]
  | e :: es, t => if e.2 = t.2 then (e.1 + t.1, e.2) :: es else e :: insertTerm es t

theorem insertTerm_val (val : ℕ → R) :
    ∀ (ts : List (ℤ × ℕ)) (t : ℤ × ℕ),
      ((insertTerm ts t).map (fun t => (t.1 : R) * val t.2)).sum
        = (ts.map (fun t => (t.1 : R) * val t.2)).sum + (t.1 : R) * val t.2
  | [], t => by simp [insertTerm]
  | e :: es, t => by
    by_cases h : e.2 = t.2
    · simp only [insertTerm, h, ↓reduceIte, List.map_cons, List.sum_cons]
      push_cast
      rw [← h]
      ring
    · simp only [insertTerm, h, ↓reduceIte, List.map_cons, List.sum_cons]
      rw [insertTerm_val val es t]
      ring

/-- Rust `Builder::lin` before the final case split: constants folded into `c`, node terms merged,
zero coefficients dropped. -/
def foldLin (ts : List (ℤ × W)) (c : ℤ) : List (ℤ × ℕ) × ℤ :=
  let step := fun (acc : List (ℤ × ℕ) × ℤ) (t : ℤ × W) =>
    if t.1 = 0 then acc else
      match t.2 with
      | .C b => (acc.1, acc.2 + t.1 * (if b then 1 else 0))
      | .V i => (insertTerm acc.1 (t.1, i), acc.2)
  let r := ts.foldl step ([], c)
  (r.1.filter (fun e => e.1 ≠ 0), r.2)

theorem filter_val (val : ℕ → R) (p : ℤ × ℕ → Bool) (hp : ∀ e, p e = false → e.1 = 0)
    (ts : List (ℤ × ℕ)) :
    ((ts.filter p).map (fun t => (t.1 : R) * val t.2)).sum
      = (ts.map (fun t => (t.1 : R) * val t.2)).sum := by
  induction ts with
  | nil => simp
  | cons e es ih =>
    rw [List.filter_cons]
    by_cases h : p e = true
    · simp [h, ih]
    · have h0 := hp e (by simpa using h)
      simp [h, ih, h0]

theorem foldLin_correct (val : ℕ → R) (ts : List (ℤ × W)) (c : ℤ) :
    linVal val (foldLin ts c).1 (foldLin ts c).2
      = (ts.map (fun t => (t.1 : R) * wval val t.2)).sum + c := by
  unfold foldLin linVal
  simp only
  rw [filter_val val _ (fun e he => by simpa using he)]
  -- generalise the accumulator
  suffices H : ∀ (acc : List (ℤ × ℕ) × ℤ),
      ((ts.foldl (fun (acc : List (ℤ × ℕ) × ℤ) (t : ℤ × W) =>
          if t.1 = 0 then acc else
            match t.2 with
            | .C b => (acc.1, acc.2 + t.1 * (if b then 1 else 0))
            | .V i => (insertTerm acc.1 (t.1, i), acc.2)) acc).1.map (fun t => (t.1 : R) * val t.2)).sum
        + (((ts.foldl (fun (acc : List (ℤ × ℕ) × ℤ) (t : ℤ × W) =>
          if t.1 = 0 then acc else
            match t.2 with
            | .C b => (acc.1, acc.2 + t.1 * (if b then 1 else 0))
            | .V i => (insertTerm acc.1 (t.1, i), acc.2)) acc).2 : ℤ) : R)
      = (acc.1.map (fun t => (t.1 : R) * val t.2)).sum + (acc.2 : R)
          + (ts.map (fun t => (t.1 : R) * wval val t.2)).sum by
    have := H ([], c)
    simp only [List.map_nil, List.sum_nil, zero_add] at this
    rw [this]; ring
  induction ts with
  | nil => intro acc; simp
  | cons t ts ih =>
    intro acc
    rw [List.foldl_cons, ih]
    by_cases h0 : t.1 = 0
    · simp only [h0, ↓reduceIte, List.map_cons, List.sum_cons, Int.cast_zero, zero_mul, zero_add]
    · simp only [h0, ↓reduceIte, List.map_cons, List.sum_cons]
      match t with
      | (k, .C b) =>
        simp only [wval]
        cases b
        · simp [bitR]
        · simp [bitR]
          ring
      | (k, .V i) =>
        simp only [wval]
        rw [insertTerm_val]
        ring

/-- The two final cases of `lin`: no term left ⇒ the constant `c ∈ {0,1}`; a single term `1·x`
with `c = 0` ⇒ the wire `x` itself. -/
theorem lin_const_case (val : ℕ → R) (c : ℤ) (hc : c = 0 ∨ c = 1) :
    linVal val [] c = wval val (.C (c == 1)) := by
  rcases hc with h | h <;> subst h <;> simp [linVal, wval, bitR]

theorem lin_single_case (val : ℕ → R) (i : ℕ) :
    linVal val [(1, i)] 0 = wval val (.V i) := by
  simp [linVal, wval]

end PQWOV.Gates
