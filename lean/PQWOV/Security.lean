/-
PQ-WOV Lean formalization — Level 4: information-theoretic security lemmas.

Spec mapping: spec/pq-wov-spec.md §6.3 (privacy proof sketch), lemmas L-SHARE and L-SMUDGE.

* L-SHARE (perfect privacy of additive `a`-of-`a` sharing): for every secret and every view of a
  coalition missing at least one party there is exactly one consistent sharing; hence under a
  uniformly random sharing the coalition view is uniform and independent of the secret.
  Used for: zero-sharings / key-share simulation in the DKG and in the MPC layer.
* L-SMUDGE (uniform noise flooding): the statistical distance between `U[-C, C]` and its shift by
  `δ` is at most `|δ| / (2C+1)`. Used for: flooded openings in the lattice conditional gates of the
  decision MPC (Q openings ⇒ total distance ≤ Q·B/(2C+1) by the hybrid argument, stated in the spec).

These are exact, kernel-checked finite statements; computational (LWE/RLWE) and QROM steps are
listed as open proof obligations in the spec.
-/
import Mathlib

namespace PQWOV.Sec

open Finset

/-! ## L-SHARE: additive secret sharing -/

section Share

variable {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup G]

/-- Unique completion: for every secret `s`, honest index `h` and coalition view `y`
(values on all indices `≠ h`), there is exactly one sharing `x` with `Σ x = s` agreeing with `y`. -/
theorem share_unique_completion (h : ι) (s : G) (y : ι → G) :
    ∃! x : ι → G, (∑ j, x j = s) ∧ ∀ j, j ≠ h → x j = y j := by
  classical
  let x : ι → G := Function.update y h (s - ∑ j ∈ univ.erase h, y j)
  have hx_ne : ∀ j, j ≠ h → x j = y j := fun j hj => Function.update_of_ne hj _ _
  have hx_h : x h = s - ∑ j ∈ univ.erase h, y j := Function.update_self _ _ _
  refine ⟨x, ⟨?_, hx_ne⟩, ?_⟩
  · rw [← Finset.add_sum_erase _ _ (mem_univ h), hx_h]
    rw [Finset.sum_congr rfl (fun j hj => hx_ne j (Finset.ne_of_mem_erase hj))]
    abel
  · rintro x' ⟨hsum, hagree⟩
    funext j
    by_cases hj : j = h
    · subst hj
      rw [hx_h, ← hsum, ← Finset.add_sum_erase _ _ (mem_univ j)]
      rw [Finset.sum_congr rfl (fun k hk => hagree k (Finset.ne_of_mem_erase hk))]
      abel
    · rw [hagree j hj, hx_ne j hj]

variable [Fintype G] [DecidableEq G]

/-- Counting form: the number of sharings of `s` consistent with a coalition view is exactly 1,
for every secret `s`. Hence the conditional probability of any view is the same for all secrets
(perfect privacy against any coalition that misses one party). -/
theorem share_view_count (h : ι) (s : G) (y : ι → G) :
    (univ.filter (fun x : ι → G => (∑ j, x j = s) ∧ ∀ j, j ≠ h → x j = y j)).card = 1 := by
  classical
  obtain ⟨x, hx, huniq⟩ := share_unique_completion h s y
  rw [Finset.card_eq_one]
  refine ⟨x, ?_⟩
  ext x'
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  exact ⟨fun hx' => huniq x' hx', fun hx' => hx' ▸ hx⟩

/-- Secret-independence of the view distribution: for any two secrets `s, s'` the number of
consistent sharings agrees (both equal 1). -/
theorem share_view_indep (h : ι) (s s' : G) (y : ι → G) :
    (univ.filter (fun x : ι → G => (∑ j, x j = s) ∧ ∀ j, j ≠ h → x j = y j)).card
      = (univ.filter (fun x : ι → G => (∑ j, x j = s') ∧ ∀ j, j ≠ h → x j = y j)).card := by
  rw [share_view_count, share_view_count]

end Share

/-! ## L-SMUDGE: uniform noise flooding -/

section Smudge

/-- Support of the uniform flooding distribution `U[-C, C]`. -/
def floodSupp (C : ℕ) : Finset ℤ := Icc (-(C : ℤ)) C

lemma floodSupp_card (C : ℕ) : (floodSupp C).card = 2 * C + 1 := by
  simp [floodSupp]; omega

/-- Shifted support `δ + U[-C, C]`. -/
def floodShift (C : ℕ) (δ : ℤ) : Finset ℤ := Icc (-(C : ℤ) + δ) (C + δ)

/-- Points of `U[-C,C]` not covered by the shift: at most `|δ|` of them. -/
lemma card_sdiff_shift_le (C : ℕ) (δ : ℤ) :
    (floodSupp C \ floodShift C δ).card ≤ |δ|.toNat := by
  rcases le_or_gt 0 δ with hδ | hδ
  · have hsub : floodSupp C \ floodShift C δ ⊆ Ico (-(C : ℤ)) (-(C : ℤ) + δ) := by
      intro z hz
      simp only [floodSupp, floodShift, mem_sdiff, mem_Icc, mem_Ico] at hz ⊢
      omega
    calc _ ≤ (Ico (-(C : ℤ)) (-(C : ℤ) + δ)).card := card_le_card hsub
      _ = |δ|.toNat := by rw [Int.card_Ico, abs_of_nonneg hδ]; congr 1; ring
  · have hsub : floodSupp C \ floodShift C δ ⊆ Ioc ((C : ℤ) + δ) C := by
      intro z hz
      simp only [floodSupp, floodShift, mem_sdiff, mem_Icc, mem_Ioc] at hz ⊢
      omega
    calc _ ≤ (Ioc ((C : ℤ) + δ) C).card := card_le_card hsub
      _ = |δ|.toNat := by rw [Int.card_Ioc, abs_of_neg hδ]; congr 1; ring

/-- Probability mass function of `U[-C, C]` (as rationals). -/
def floodPMF (C : ℕ) (z : ℤ) : ℚ := if z ∈ floodSupp C then (1 : ℚ) / (2 * C + 1) else 0

/-- `floodPMF` shifted by `δ` is the uniform distribution on `floodShift C δ`. -/
lemma floodPMF_shift (C : ℕ) (δ z : ℤ) :
    floodPMF C (z - δ) = if z ∈ floodShift C δ then (1 : ℚ) / (2 * C + 1) else 0 := by
  unfold floodPMF
  have hiff : z - δ ∈ floodSupp C ↔ z ∈ floodShift C δ := by
    simp only [floodSupp, floodShift, mem_Icc]
    omega
  simp only [hiff]

/-- **Lemma L-SMUDGE.** Total-variation distance between `U[-C,C]` and `δ + U[-C,C]`:
`½ Σ_z |μ(z) − μ(z − δ)| ≤ |δ| / (2C + 1)`, the sum ranging over the union of both supports. -/
theorem smudge_tv_le (C : ℕ) (δ : ℤ) :
    (1 / 2 : ℚ) * ∑ z ∈ floodSupp C ∪ floodShift C δ, |floodPMF C z - floodPMF C (z - δ)|
      ≤ (|δ| : ℚ) / (2 * C + 1) := by
  classical
  have hcpos : (0 : ℚ) < 1 / (2 * C + 1) := by positivity
  -- pointwise: |1_A c − 1_B c| = c · 1_{A \ B} + c · 1_{B \ A}
  have hpt : ∀ z ∈ floodSupp C ∪ floodShift C δ, |floodPMF C z - floodPMF C (z - δ)|
      = (if z ∈ floodSupp C \ floodShift C δ then (1 : ℚ) / (2 * C + 1) else 0)
        + (if z ∈ floodShift C δ \ floodSupp C then (1 : ℚ) / (2 * C + 1) else 0) := by
    intro z _
    rw [floodPMF_shift]
    unfold floodPMF
    simp only [mem_sdiff]
    have h0 : (0 : ℚ) ≤ 2 * C + 1 := by positivity
    by_cases ha : z ∈ floodSupp C <;> by_cases hb : z ∈ floodShift C δ <;>
      simp [ha, hb, h0]
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
  rw [Finset.sum_ite_mem, Finset.sum_ite_mem]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hAB : (floodSupp C ∪ floodShift C δ) ∩ (floodSupp C \ floodShift C δ)
      = floodSupp C \ floodShift C δ := by
    ext z; simp only [mem_inter, mem_union, mem_sdiff]; tauto
  have hBA : (floodSupp C ∪ floodShift C δ) ∩ (floodShift C δ \ floodSupp C)
      = floodShift C δ \ floodSupp C := by
    ext z; simp only [mem_inter, mem_union, mem_sdiff]; tauto
  rw [hAB, hBA]
  -- |B \ A| = |A \ B| since |A| = |B|
  have hcardA : (floodSupp C).card = 2 * C + 1 := floodSupp_card C
  have hcardB : (floodShift C δ).card = 2 * C + 1 := by
    simp only [floodShift, Int.card_Icc]
    rw [show (C : ℤ) + δ + 1 - (-(C : ℤ) + δ) = ((2 * C + 1 : ℕ) : ℤ) by push_cast; ring]
    exact Int.toNat_natCast _
  have hsym : (floodShift C δ \ floodSupp C).card = (floodSupp C \ floodShift C δ).card := by
    have h1 := Finset.card_sdiff_add_card_inter (floodSupp C) (floodShift C δ)
    have h2 := Finset.card_sdiff_add_card_inter (floodShift C δ) (floodSupp C)
    rw [Finset.inter_comm] at h2
    omega
  rw [hsym]
  have hle := card_sdiff_shift_le C δ
  have hle' : ((floodSupp C \ floodShift C δ).card : ℚ) ≤ |δ| := by
    have h0 : 0 ≤ |δ| := abs_nonneg δ
    have : ((floodSupp C \ floodShift C δ).card : ℤ) ≤ |δ| := by
      have := Int.toNat_of_nonneg h0
      omega
    exact_mod_cast this
  have : (1 / 2 : ℚ) * (((floodSupp C \ floodShift C δ).card : ℚ) * (1 / (2 * C + 1)) +
      ((floodSupp C \ floodShift C δ).card : ℚ) * (1 / (2 * C + 1)))
      = ((floodSupp C \ floodShift C δ).card : ℚ) / (2 * C + 1) := by ring
  rw [this]
  have hcast : ((|δ| : ℤ) : ℚ) = |(δ : ℚ)| := by push_cast; rfl
  rw [hcast] at hle'
  exact div_le_div_of_nonneg_right hle' (by positivity)

end Smudge

end PQWOV.Sec
