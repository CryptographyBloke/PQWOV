/-
PQ-WOV — T003: PO-ARITH-LIFT: the arithmetic decision circuit equals the Boolean one.

The MPC evaluates the decision circuit DecCirc-D in arithmetic encoding: bits are 0/1 elements of a
commutative ring (the prototype uses `F_p` shares), every full adder is `arithFA` (two products),
and the remaining operations (shift with a 0 fill, limb placement with zero padding, dropping the
guard bits, selecting the top bit) move data. This file defines the arithmetic circuit
`decCircDirectA` with exactly that dataflow (Wallace layers of 3:2 compressors, then one ripple
adder; per limb, then over the placed limbs) and proves, by structural / well-founded induction,
that on bit inputs it computes the bit embedding of the Boolean circuit `decCircDirect`
(`Direct.lean`), whose integer semantics is T-CIRC-D. Combined with `decCircDirect_decision`, the
arithmetic circuit outputs `bitR [τ ≤ W]` (`decCircDirectA_decision`).

Not covered (stated as the remaining interface in the spec): that the prototype's gate list
(`prototype/src/circuit.rs`) is this dataflow, and that the shared Beaver evaluation of each
product returns the product (that is `beaver_correct`, per gate).
-/
import Mathlib
import PQWOV.MPC
import PQWOV.Direct

namespace PQWOV

open Circ

variable {R : Type*} [CommRing R]

/-- Arithmetic ripple-carry adder: one `arithFA` per position. -/
def rippleA : List R → List R → R → List R × R
  | x :: xs, y :: ys, c =>
      let r := rippleA xs ys (arithFA x y c).2
      ((arithFA x y c).1 :: r.1, r.2)
  | _, _, c => ([], c)

/-- Arithmetic 3:2 compressor: one `arithFA` per position. -/
def csaRawA : List R → List R → List R → List R × List R
  | x :: xs, y :: ys, z :: zs =>
      let r := csaRawA xs ys zs
      ((arithFA x y z).1 :: r.1, (arithFA x y z).2 :: r.2)
  | _, _, _ => ([], [])

theorem rippleA_bit : ∀ (xs ys : List Bool) (c : Bool),
    rippleA (xs.map bitR) (ys.map bitR) (bitR c : R)
      = ((ripple xs ys c).1.map bitR, bitR (ripple xs ys c).2)
  | x :: xs, y :: ys, c => by
    simp only [List.map_cons, rippleA, ripple, arithFA_bit]
    rw [rippleA_bit xs ys]
  | [], ys, c => by cases ys <;> simp [rippleA, ripple]
  | _ :: _, [], c => by simp [rippleA, ripple]

theorem csaRawA_bit : ∀ (xs ys zs : List Bool),
    csaRawA (xs.map bitR) (ys.map bitR) (zs.map (bitR : Bool → R))
      = ((csaRaw xs ys zs).1.map bitR, (csaRaw xs ys zs).2.map bitR)
  | x :: xs, y :: ys, z :: zs => by
    simp only [List.map_cons, csaRawA, csaRaw, arithFA_bit]
    rw [csaRawA_bit xs ys zs]
  | [], ys, zs => by simp [csaRawA, csaRaw]
  | _ :: _, [], zs => by simp [csaRawA, csaRaw]
  | _ :: _, _ :: _, [] => by simp [csaRawA, csaRaw]

/-- Consequence: the arithmetic ripple adder computes (x + y) mod 2^len on bit inputs. -/
theorem rippleA_mod (xs ys : List Bool) (h : xs.length = ys.length) :
    rippleA (xs.map bitR) (ys.map bitR) (bitR false : R) = ((ripple xs ys false).1.map bitR, bitR (ripple xs ys false).2)
      ∧ bval (ripple xs ys false).1 = (bval xs + bval ys) % 2 ^ xs.length :=
  ⟨rippleA_bit xs ys false, ripple_mod xs ys h⟩

/-! ### Data movement and Wallace layers -/

omit [CommRing R] in
private lemma map_bitR_replicate_false [CommRing R] (n : ℕ) :
    (List.replicate n false).map (bitR : Bool → R) = List.replicate n 0 := by
  simp [bitR]

/-- Shift by one inside a fixed width, 0 fill (`shl1`). -/
def shl1A (cs : List R) : List R := ((0 : R) :: cs).take cs.length

theorem shl1A_bit (cs : List Bool) :
    shl1A (cs.map (bitR : Bool → R)) = (shl1 cs).map bitR := by
  simp [shl1A, shl1, List.map_take, bitR]

/-- Arithmetic 3:2 compression modulo `2^len` (`csa`). -/
def csaA (xs ys zs : List R) : List R × List R :=
  ((csaRawA xs ys zs).1, shl1A (csaRawA xs ys zs).2)

theorem csaA_bit (xs ys zs : List Bool) :
    csaA (xs.map bitR) (ys.map bitR) (zs.map (bitR : Bool → R))
      = ((csa xs ys zs).1.map bitR, (csa xs ys zs).2.map bitR) := by
  simp only [csaA, csa, csaRawA_bit, shl1A_bit]

/-- One arithmetic Wallace layer (`layer`). -/
def layerA : List (List R) → List (List R)
  | x :: y :: z :: rest => (csaA x y z).1 :: (csaA x y z).2 :: layerA rest
  | rest => rest

theorem layerA_bit : ∀ ops : List (List Bool),
    layerA (ops.map (List.map (bitR : Bool → R))) = (layer ops).map (List.map bitR)
  | x :: y :: z :: rest => by
    simp only [List.map_cons, layerA, layer, csaA_bit, layerA_bit rest]
  | [] => by simp [layerA, layer]
  | [_] => by simp [layerA, layer]
  | [_, _] => by simp [layerA, layer]

lemma layerA_length_le : ∀ ops : List (List R), (layerA ops).length ≤ ops.length
  | _ :: _ :: _ :: rest => by
    simp only [layerA, List.length_cons]; have := layerA_length_le rest; omega
  | [] => by simp [layerA]
  | [_] => by simp [layerA]
  | [_, _] => by simp [layerA]

lemma layerA_length_lt : ∀ ops : List (List R), 3 ≤ ops.length → (layerA ops).length < ops.length
  | _ :: _ :: _ :: rest, _ => by
    simp only [layerA, List.length_cons]; have := layerA_length_le rest; omega
  | [], h => by simp at h
  | [_], h => by simp at h
  | [_, _], h => by simp at h

/-- Arithmetic multi-operand addition modulo `2^n` (`addMany`): Wallace layers, then one
ripple adder with carry-in 0. -/
def addManyA (n : ℕ) (ops : List (List R)) : List R :=
  if h : 3 ≤ ops.length then
    have := layerA_length_lt ops h
    addManyA n (layerA ops)
  else
    match ops with
    | [] => List.replicate n 0
    | [x] => x
    | x :: y :: _ => (rippleA x y 0).1
termination_by ops.length

theorem addManyA_bit (n : ℕ) : ∀ ops : List (List Bool),
    addManyA n (ops.map (List.map (bitR : Bool → R))) = (addMany n ops).map bitR := by
  intro ops
  induction ops using (measure List.length).wf.induction with
  | h ops ih =>
    rw [addManyA, addMany]
    by_cases h3 : 3 ≤ ops.length
    · have h3' : 3 ≤ (ops.map (List.map (bitR : Bool → R))).length := by simpa using h3
      simp only [h3, h3', ↓reduceDIte]
      rw [layerA_bit]
      exact ih (layer ops) (layer_length_lt ops h3)
    · have h3' : ¬ 3 ≤ (ops.map (List.map (bitR : Bool → R))).length := by simpa using h3
      simp only [h3, h3', ↓reduceDIte]
      match ops, h3 with
      | [], _ => simp only [List.map_replicate, bitR, Bool.false_eq_true, ↓reduceIte]; rfl
      | [x], _ => rfl
      | [x, y], _ =>
        have h0 : (0 : R) = bitR false := by simp [bitR]
        show (rippleA (x.map bitR) (y.map bitR) 0).1 = (ripple x y false).1.map bitR
        rw [h0, rippleA_bit]
      | _ :: _ :: _ :: _, h => exact absurd (by simp) h

/-- Limb placement at bit offset `off` inside width `n`, zero padding (`place`). -/
def placeA (n off : ℕ) (bs : List R) : List R :=
  (List.replicate off 0 ++ bs ++ List.replicate n 0).take n

theorem placeA_bit (n off : ℕ) (bs : List Bool) :
    placeA n off (bs.map (bitR : Bool → R)) = (place n off bs).map bitR := by
  simp only [placeA, place, List.map_take, List.map_append, map_bitR_replicate_false]

/-- Per-limb sum with the `γ` guard bits dropped (`limbBits`). -/
def limbBitsA (ℓ γ : ℕ) (ops : List (List R)) : List R := (addManyA ℓ ops).drop γ

theorem limbBitsA_bit (ℓ γ : ℕ) (ops : List (List Bool)) :
    limbBitsA ℓ γ (ops.map (List.map (bitR : Bool → R))) = (limbBits ℓ γ ops).map bitR := by
  simp only [limbBitsA, limbBits, addManyA_bit, List.map_drop]

/-- Top bit of a width-`n` vector (`topBit`), default 0. -/
def topBitA (n : ℕ) (xs : List R) : R := xs.getD (n - 1) 0

theorem topBitA_bit (n : ℕ) (xs : List Bool) :
    topBitA n (xs.map (bitR : Bool → R)) = bitR (topBit n xs) := by
  have h0 : (0 : R) = bitR false := by simp [bitR]
  rw [topBitA, topBit, h0, List.getD_map]

/-! ### The whole circuit -/

/-- Arithmetic DecCirc-D, the circuit the MPC evaluates (`build_dec_circuit_direct`). -/
def decCircDirectA (ℓ γ β Lw K : ℕ) (inputs : ℕ → List (List R)) : R :=
  topBitA Lw (addManyA Lw
    ((List.range K).map (fun k => placeA Lw (β * k) (limbBitsA ℓ γ (inputs k)))))

/-- **PO-ARITH-LIFT (whole circuit).** On bit inputs, in every commutative ring, the arithmetic
decision circuit computes the bit embedding of the Boolean decision circuit. -/
theorem decCircDirectA_bit (ℓ γ β Lw K : ℕ) (inputs : ℕ → List (List Bool)) :
    decCircDirectA ℓ γ β Lw K (fun k => (inputs k).map (List.map (bitR : Bool → R)))
      = bitR (decCircDirect ℓ γ β Lw K inputs) := by
  simp only [decCircDirectA, decCircDirect, limbBitsA_bit, placeA_bit]
  have hops : ((List.range K).map fun k => (place Lw (β * k) (limbBits ℓ γ (inputs k))).map
      (bitR : Bool → R)) = ((List.range K).map fun k => place Lw (β * k)
        (limbBits ℓ γ (inputs k))).map (List.map bitR) := by
    simp [List.map_map, Function.comp_def]
  rw [hops, addManyA_bit, topBitA_bit]

/-- **Corollary.** Under the hypotheses of T-CIRC-D (`decCircDirect_decision`), the arithmetic
circuit evaluated on the committed bits outputs `1` iff `τ ≤ W` and `0` otherwise. -/
theorem decCircDirectA_decision (ℓ γ β L' K : ℕ) (inputs : ℕ → List (List Bool)) (S : ℕ → ℕ)
    (W τ : ℕ) (hW : W < 2 ^ L') (hτ : τ ≤ 2 ^ L')
    (hLen : ∀ k < K, AllLen ℓ (inputs k))
    (hDec : ∀ k < K, (vsum (inputs k) % 2 ^ ℓ) / 2 ^ γ = S k)
    (hsum : ∑ k ∈ Finset.range K, 2 ^ (β * k) * S k = W + 2 ^ L' - τ) :
    decCircDirectA ℓ γ β (L' + 1) K (fun k => (inputs k).map (List.map (bitR : Bool → R)))
      = if τ ≤ W then 1 else 0 := by
  rw [decCircDirectA_bit, decCircDirect_decision ℓ γ β L' K inputs S W τ hW hτ hLen hDec hsum]
  by_cases h : τ ≤ W <;> simp [h, bitR]

end PQWOV
