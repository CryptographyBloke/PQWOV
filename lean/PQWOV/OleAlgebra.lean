/-
PQ-WOV — T003: algebra of dealer-free Beaver triples from pairwise OLE (spec §17).

Party l samples a_l, b_l; for each ordered pair i ≠ j an OLE gives α_ij + β_ij = a_i b_j (+ ε_ij if a
party deviates); c_l = a_l b_l + Σ_{j≠l} α_lj + Σ_{i≠l} β_il.
* `ole_triple_sum`     — Σ c = (Σ a)(Σ b) + Σ ε  (exact; ε = 0 for honest parties);
* `ole_triple_correct` — honest case: a valid triple;
* `ole_then_beaver`    — composed with Beaver (MPC.lean), the online output shares sum to x·y + Σ ε:
  any deviation in preprocessing is an ADDITIVE triple error, caught by the sacrifice check
  (`sacrifice_value`, `PQWOVProb.sacrifice_prob_le`). Privacy is NOT addressed here.
-/
import Mathlib
import PQWOV.MPC

namespace PQWOV

open Finset

variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]

theorem ole_triple_sum (T : Finset ι) (a b : ι → R) (α β ε : ι → ι → R)
    (hole : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → α i j + β i j = a i * b j + ε i j) :
    ∑ l ∈ T, (a l * b l + ∑ j ∈ T.erase l, α l j + ∑ i ∈ T.erase l, β i l)
      = (∑ l ∈ T, a l) * (∑ l ∈ T, b l) + ∑ i ∈ T, ∑ j ∈ T.erase i, ε i j := by
  -- Σ_l Σ_{i≠l} β i l = Σ_i Σ_{j≠i} β i j  (swap the roles of the summation indices)
  have hswap : ∑ l ∈ T, ∑ i ∈ T.erase l, β i l = ∑ i ∈ T, ∑ j ∈ T.erase i, β i j := by
    rw [Finset.sum_comm' (t' := T) (s' := fun i => T.erase i)]
    intro l i
    simp only [Finset.mem_erase]
    constructor
    · rintro ⟨hl, hi, hil⟩; exact ⟨⟨fun h => hi (h.symm), hl⟩, hil⟩
    · rintro ⟨⟨hli, hl⟩, hi⟩; exact ⟨hl, fun h => hli h.symm, hi⟩
  have hcross : ∑ i ∈ T, ∑ j ∈ T.erase i, (α i j + β i j)
      = ∑ i ∈ T, ∑ j ∈ T.erase i, (a i * b j + ε i j) := by
    refine Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => ?_))
    have hj' := Finset.mem_erase.mp hj
    exact hole i hi j hj'.2 (fun h => hj'.1 h.symm)
  have hprod : (∑ l ∈ T, a l) * (∑ l ∈ T, b l)
      = ∑ i ∈ T, a i * b i + ∑ i ∈ T, ∑ j ∈ T.erase i, a i * b j := by
    rw [Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [← Finset.add_sum_erase T _ hi]
  simp only [Finset.sum_add_distrib] at hcross ⊢
  rw [hswap, hprod]
  linear_combination hcross

theorem ole_triple_correct (T : Finset ι) (a b : ι → R) (α β : ι → ι → R)
    (hole : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → α i j + β i j = a i * b j) :
    ∑ l ∈ T, (a l * b l + ∑ j ∈ T.erase l, α l j + ∑ i ∈ T.erase l, β i l)
      = (∑ l ∈ T, a l) * (∑ l ∈ T, b l) := by
  have := ole_triple_sum T a b α β (fun _ _ => 0) (fun i hi j hj hij => by rw [hole i hi j hj hij, add_zero])
  simpa using this

/-- Dealer-free preprocessing composed with Beaver multiplication: online output shares sum to
`x·y + Σ ε` (exactly additive in the preprocessing deviations). -/
theorem ole_then_beaver (T : Finset ι) (j₀ : ι) (hj₀ : j₀ ∈ T) (x y a b : ι → R) (α β ε : ι → ι → R)
    (hole : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → α i j + β i j = a i * b j + ε i j) :
    let c := fun l => a l * b l + ∑ j ∈ T.erase l, α l j + ∑ i ∈ T.erase l, β i l
    ∑ j ∈ T, (c j + (∑ i ∈ T, x i - ∑ i ∈ T, a i) * b j + (∑ i ∈ T, y i - ∑ i ∈ T, b i) * a j
        + if j = j₀ then (∑ i ∈ T, x i - ∑ i ∈ T, a i) * (∑ i ∈ T, y i - ∑ i ∈ T, b i) else 0)
      = (∑ j ∈ T, x j) * (∑ j ∈ T, y j) + ∑ i ∈ T, ∑ j ∈ T.erase i, ε i j := by
  intro c
  exact beaver_correct T j₀ hj₀ x y a b c _ (ole_triple_sum T a b α β ε hole)

end PQWOV
