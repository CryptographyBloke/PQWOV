/-
PQ-WOV — T005: κ-fold sacrifice over a base field (spec §27, `research/preprocessing-fp.md`).

The v0.5 decision MPC runs over `F = F_p` and checks the main triple of every gate against κ
auxiliary triples, check `j` with its own challenge `χ j`. With `δ = c − ab` and `δ_j` the error of
auxiliary triple `j`, check `j` passes iff `χ j · δ − δ_j = 0` (`PQWOV.sacrifice_value`).

* `repeatedPasses_card_le_one`: if `δ ≠ 0`, at most one challenge *vector* in `F^κ` passes all
  checks — a counting statement about the vector, not a product of per-check probabilities; it
  holds for arbitrary (malicious) auxiliary errors.
* `repeated_sacrifice_prob_le`: hence a uniform challenge vector passes with probability
  `≤ 1/|F|^κ`.
* `repeatedSacrificeGrind_le`: QROM grinding, `Adv ≤ |F|^{-κ} · (1 + 2√(qQ))²`, by the
  address-dependent search bound of `QromSacrifice.lean` with answer type `Fin κ → F`
  (same modelling assumptions as `sacrificeGrind_le`: errors are a function of the hashed address,
  the challenge vector is the oracle answer).
* `sacrifice_openings_bijective`: with fresh masks `(x, y)` the openings `(χ_j a − x_j, b − y_j)_j`
  are a bijective image of the masks, hence uniform and independent of `(a, b)`.
* `reused_mask_reveals_difference`: reusing a mask reveals the difference of the masked values
  (freshness is necessary).
-/
import PQWOVProb.QromSacrifice

open MeasureTheory ProbabilityTheory Quantum
open scoped ENNReal

namespace PQWOV.Qrom

universe u v w

section Repeated

variable {X F : Type} [Fintype X] [DecidableEq X] [Field F] [Fintype F] [DecidableEq F]
  {κ : ℕ} {L : LocalSig.{u, v}} {W : QReg → Type w} {A : QReg}

/-- All κ sacrifice checks of transcript `z` pass with challenge vector `χ` although the main triple
is bad (`d z ≠ 0`); `d' z j` is the error of auxiliary triple `j` (arbitrary). -/
def repeatedPasses (d : X → F) (d' : X → Fin κ → F) (z : X) (χ : Fin κ → F) : Prop :=
  d z ≠ 0 ∧ ∀ j, χ j * d z - d' z j = 0

instance (d : X → F) (d' : X → Fin κ → F) (z : X) : DecidablePred (repeatedPasses d d' z) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

instance [NeZero κ] (d : X → F) (d' : X → Fin κ → F) (z : X) :
    Nonempty {χ : Fin κ → F // ¬ repeatedPasses d d' z χ} := by
  by_cases h : d z = 0
  · exact ⟨⟨0, fun hp ↦ hp.1 h⟩⟩
  · refine ⟨⟨fun _ ↦ d' z 0 / d z + 1, fun hp ↦ h ?_⟩⟩
    have h2 := hp.2 0
    rw [add_mul, div_mul_cancel₀ _ h, one_mul] at h2
    linear_combination h2

omit [Fintype X] [DecidableEq X] in
/-- At most one challenge vector passes all κ checks on a bad triple. -/
lemma repeatedPasses_card_le_one (d : X → F) (d' : X → Fin κ → F) (z : X) :
    (Finset.univ.filter (repeatedPasses d d' z)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro u hu v hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, repeatedPasses] at hu hv
  funext j
  have h : (u j - v j) * d z = 0 := by linear_combination hu.2 j - hv.2 j
  rcases mul_eq_zero.mp h with h' | h'
  · exact sub_eq_zero.mp h'
  · exact absurd h' hu.1

omit [Fintype X] [DecidableEq X] in
/-- A uniform challenge vector passes all κ checks on a bad triple with probability `≤ 1/|F|^κ`. -/
lemma repeated_sacrifice_prob_le (d : X → F) (d' : X → Fin κ → F) (z : X) :
    ((Finset.univ.filter (repeatedPasses d d' z)).card : ℝ) / Fintype.card (Fin κ → F) ≤
      ((Fintype.card F : ℝ) ^ κ)⁻¹ := by
  have hc : ((Finset.univ.filter (repeatedPasses d d' z)).card : ℝ) ≤ 1 := by
    exact_mod_cast repeatedPasses_card_le_one d d' z
  rw [Fintype.card_fun, Fintype.card_fin, div_eq_mul_inv]
  push_cast
  have hpos : (0 : ℝ) ≤ ((Fintype.card F : ℝ) ^ κ)⁻¹ := by positivity
  exact mul_le_of_le_one_left hpos hc

/-- **κ-fold sacrifice grinding in the QROM.** Whatever transcript-dependent errors the cheater
commits (main error `d`, auxiliary errors `d'`), a quantum adversary with total query bound `q` and
point bound `Q` finds a transcript whose challenge vector passes all κ checks on a bad triple with
probability at most `|F|^{-κ} · (1 + 2√(qQ))²`. For `F = F_p`, κ = 5 this equals the v0.4 bound
for one check over `F_{p^5}`. -/
theorem repeatedSacrificeGrind_le [NeZero κ] (d : X → F) (d' : X → Fin κ → F) (I : L.Interp)
    {x : QuantumComp L (qromBatchSpec X (Fin κ → F)) W A} {q Q : ℕ}
    (hq : x.IsTotalQueryBound q) (hQ : x.IsPointBound Q)
    (ρ : SubState A) (guess : (Σ B, W B) → X) :
    markedAnswerAdvantage (repeatedPasses d d') I x ρ guess ≤
      ENNReal.ofReal (((Fintype.card F : ℝ) ^ κ)⁻¹) *
        ENNReal.ofReal ((1 + 2 * Real.sqrt ((q : ℝ) * Q)) ^ 2) :=
  markedAnswerAdvantage_le_of_isPointBound (repeatedPasses d d') _ (by positivity)
    (fun z ↦ repeated_sacrifice_prob_le d d' z) I hq hQ ρ guess

/-- **Multi-gate, multi-session form.** The challenge vector of gate `g` of transcript `z` is the
oracle answer at address `(z, g)`; `firstBad z` is the first bad gate. Since every session's
context is part of `z`, the bound covers all gates of all sessions simultaneously (it does not grow
with their number). -/
theorem repeatedSacrificeGrind_multigate_le [NeZero κ] {G : ℕ} (firstBad : X → Option (Fin G))
    (d : X → F) (d' : X → Fin κ → F) (I : L.Interp)
    {x : QuantumComp L (qromBatchSpec (X × Fin G) (Fin κ → F)) W A} {q Q : ℕ}
    (hq : x.IsTotalQueryBound q) (hQ : x.IsPointBound Q)
    (ρ : SubState A) (guess : (Σ B, W B) → X × Fin G) :
    markedAnswerAdvantage
        (repeatedPasses (fun zg : X × Fin G => if firstBad zg.1 = some zg.2 then d zg.1 else 0)
          (fun zg => d' zg.1)) I x ρ guess ≤
      ENNReal.ofReal (((Fintype.card F : ℝ) ^ κ)⁻¹) *
        ENNReal.ofReal ((1 + 2 * Real.sqrt ((q : ℝ) * Q)) ^ 2) :=
  repeatedSacrificeGrind_le _ _ I hq hQ ρ guess

end Repeated

end PQWOV.Qrom

namespace PQWOVProb

/-- **Fresh masks make the κ sacrifice openings uniform.** For fixed `(a, b, χ)` the map from the
auxiliary masks `(x, y) ∈ R^κ × R^κ` to the openings `((χ_j a − x_j)_j, (b − y_j)_j)` is a
bijection; with uniform fresh masks the openings are therefore uniform and independent of `(a, b)`,
which stay uniform for the Beaver opening (`openings_indep`). -/
theorem sacrifice_openings_bijective {R : Type*} [CommRing R] {κ : ℕ} (χ : Fin κ → R) (a b : R) :
    Function.Bijective (fun xy : (Fin κ → R) × (Fin κ → R) ↦
      ((fun j ↦ χ j * a - xy.1 j), (fun j ↦ b - xy.2 j))) := by
  constructor
  · rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
    · have h1j := congrFun h1 j
      show x₁ j = x₂ j
      linear_combination -h1j
    · have h2j := congrFun h2 j
      show y₁ j = y₂ j
      linear_combination -h2j
  · rintro ⟨r, s⟩
    refine ⟨(fun j ↦ χ j * a - r j, fun j ↦ b - s j), ?_⟩
    simp only [Prod.mk.injEq]
    constructor <;> funext j <;> ring

/-- **Freshness is necessary.** Two openings that reuse the mask `m` reveal `x₁ − x₂`. -/
theorem reused_mask_reveals_difference {R : Type*} [CommRing R] (x₁ x₂ m : R) :
    (x₁ - m) - (x₂ - m) = x₁ - x₂ := by
  ring

end PQWOVProb
