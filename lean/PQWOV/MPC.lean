/-
PQ-WOV Lean formalization — T002: algebra of the publicly auditable decision MPC (Mathlib only).

Spec: spec/pq-wov-spec.md §11 (Π_PA-DtD, decision MPC); prototype: prototype/src/pa.rs,
prototype/src/circuit.rs (`Builder::xor`, `Builder::fa`).

* `arithXor_bit`, `arithFA_bit` — the arithmetic gates evaluated by the MPC (bits in {0,1} of a
  commutative ring, one secure product per `Mul`) compute the Boolean gates of `Circuit.lean`
  (cell-level bridge; the structural lift over the whole circuit is PO-ARITH-LIFT, see README).
* `beaver_correct` — Beaver multiplication on additive shares; an additive error `δ` in the triple
  becomes exactly an additive error `δ` on the product (the additive-attack model).
* `sacrifice_value` — the sacrifice check of the prototype evaluates to `χ·δ − δ'`.
* `sacrifice_card_le_one` — over a field, a corrupted triple (`δ ≠ 0`) passes the sacrifice check
  for at most one challenge. The probability statements (≤ 1/|F| for a uniform challenge, the
  Fiat–Shamir grinding bound, uniformity of fresh masked openings) are proved with VCVio's
  `ProbComp` semantics in `PQWOVProb/MPCProb.lean`.
-/
import Mathlib
import PQWOV.Circuit

namespace PQWOV

open Finset Circ

/-! ## Arithmetic encoding of Boolean gates -/

section Arith

variable {R : Type*} [CommRing R]

/-- Bit embedding `false ↦ 0`, `true ↦ 1`. -/
def bitR (b : Bool) : R := if b then 1 else 0

/-- Arithmetic XOR gate (`Builder::xor`): one product. -/
def arithXor (x y : R) : R := x + y - 2 * (x * y)

/-- Arithmetic full adder (`Builder::fa`): `m1 = xy`, `t = x + y − 2 m1`, `m2 = t c`,
`s = t + c − 2 m2`, `co = m1 + m2`; two products. -/
def arithFA (x y c : R) : R × R :=
  ((x + y - 2 * (x * y)) + c - 2 * ((x + y - 2 * (x * y)) * c),
    x * y + (x + y - 2 * (x * y)) * c)

theorem arithXor_bit (x y : Bool) : arithXor (bitR x) (bitR y) = (bitR (xor x y) : R) := by
  cases x <;> cases y <;> norm_num [arithXor, bitR]

/-- **Cell bridge.** On bits, the arithmetic full adder computes the Boolean full adder `fa` of
`Circuit.lean` (whose correctness `fa_spec` is proved there). -/
theorem arithFA_bit (x y c : Bool) :
    arithFA (bitR x : R) (bitR y) (bitR c) = (bitR (fa x y c).1, bitR (fa x y c).2) := by
  cases x <;> cases y <;> cases c <;> norm_num [arithFA, fa, bitR]

end Arith

/-! ## Beaver multiplication with additive errors -/

section Beaver

variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]

/-- **Beaver correctness / additive-attack model.** Parties `j ∈ T` hold additive shares of `x, y`
and of a triple `(a, b, c)` with `Σc = (Σa)(Σb) + δ`. After opening `d = x − a`, `e = y − b`, the
local outputs `z_j = c_j + d b_j + e a_j (+ d e for j₀)` are additive shares of `xy + δ`.
With `δ = 0` this is correctness; with `δ ≠ 0` the error is exactly additive (caught by the
sacrifice check below). -/
theorem beaver_correct (T : Finset ι) (j₀ : ι) (hj₀ : j₀ ∈ T) (x y a b c : ι → R) (δ : R)
    (hc : ∑ j ∈ T, c j = (∑ j ∈ T, a j) * (∑ j ∈ T, b j) + δ) :
    ∑ j ∈ T, (c j + (∑ i ∈ T, x i - ∑ i ∈ T, a i) * b j + (∑ i ∈ T, y i - ∑ i ∈ T, b i) * a j
        + if j = j₀ then (∑ i ∈ T, x i - ∑ i ∈ T, a i) * (∑ i ∈ T, y i - ∑ i ∈ T, b i) else 0)
      = (∑ j ∈ T, x j) * (∑ j ∈ T, y j) + δ := by
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', hj₀, ↓reduceIte]
  rw [hc]
  ring

/-- **Sacrifice identity.** Checking triple `(a,b,c)` with triple `(x,y,z)` under challenge `χ`:
open `ρ = χa − x`, `σ = b − y` and check `χc − z − σx − ρy − σρ = 0`. The checked value equals
`χ(c − ab) − (z − xy)`, i.e. `χδ − δ'` for triple errors `δ, δ'`. -/
theorem sacrifice_value (χ a b c x y z : R) :
    χ * c - z - (b - y) * x - (χ * a - x) * y - (b - y) * (χ * a - x)
      = χ * (c - a * b) - (z - x * y) := by
  ring

end Beaver

/-! ## Sacrifice soundness (probability over the challenge) -/

section Sacrifice

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- A corrupted triple (`δ ≠ 0`) passes the sacrifice check for at most one challenge. -/
theorem sacrifice_card_le_one (δ δ' : F) (hδ : δ ≠ 0) :
    (Finset.univ.filter (fun χ : F => χ * δ - δ' = 0)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro u hu v hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  have h : (u - v) * δ = 0 := by linear_combination hu - hv
  rcases mul_eq_zero.mp h with h' | h'
  · exact sub_eq_zero.mp h'
  · exact absurd h' hδ

end Sacrifice

end PQWOV
