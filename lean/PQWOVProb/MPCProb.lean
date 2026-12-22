/-
PQ-WOV — T002: probability lemmas for the decision MPC, stated in VCVio's `ProbComp` semantics
(VCVio 27feb655, same Lean v4.36.0 / Mathlib fc4f59e5 pin as the core library).

* `sacrifice_prob_le`     — a corrupted Beaver triple passes the sacrifice check with probability
                            ≤ 1/|F| over a uniform challenge.
* `fs_grinding_bound`     — classical-ROM grinding: an adversary that makes `Q` attempts, each
                            fixing (δ, δ') adaptively before receiving a fresh uniform challenge,
                            wins with probability ≤ Q/|F|. (QROM: OPEN; see spec §12.)
* `masked_uniform`        — one-time pad: `x + r` for `r ← $ᵗ G` is uniform.
* `openings_indep`        — adaptive composition: the honest party's sequence of masked MPC
                            broadcasts `wire k prev − a_k` (fresh masks `a_k`) has a distribution
                            independent of the wire functions, i.e. of the honest inputs.
                            This is the only use of sharing uniformity in the privacy argument
                            (fresh MPC openings); phase shares are never opened (spec §11.6).
-/
import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.EvalDist.ProbabilityBounds
import PQWOV.MPC

open OracleComp
open scoped ENNReal

namespace PQWOVProb

/-! ## Sacrifice soundness -/

section Sacrifice

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F]

/-- **Sacrifice soundness.** If the checked triple is corrupted (`δ ≠ 0`), a uniform challenge
makes the check value `χδ − δ'` vanish with probability at most `1/|F|`. -/
theorem sacrifice_prob_le (δ δ' : F) (hδ : δ ≠ 0) :
    Pr{let χ ← $ᵗ F}[χ * δ - δ' = 0] ≤ 1 / (Fintype.card F : ℝ≥0∞) := by
  classical
  rw [SampleableType.prEvent_uniformSample]
  gcongr
  exact_mod_cast PQWOV.sacrifice_card_le_one δ δ' hδ

/-- The winning predicate of one grinding attempt with commitment `(δ, δ')`. -/
def wins (d : F × F) (χ : F) : Bool := decide (d.1 ≠ 0 ∧ χ * d.1 = d.2)

theorem wins_prob_le (d : F × F) :
    Pr{let χ ← $ᵗ F}[wins d χ = true] ≤ 1 / (Fintype.card F : ℝ≥0∞) := by
  classical
  by_cases hd : d.1 = 0
  · have : ∀ χ : F, (wins d χ = true) ↔ False := by
      intro χ; simp [wins, hd]
    simp only [this]
    simp
  · calc Pr{let χ ← $ᵗ F}[wins d χ = true]
        ≤ Pr{let χ ← $ᵗ F}[χ * d.1 - d.2 = 0] := by
          apply prEvent_mono
          intro χ h
          simp only [wins, decide_eq_true_eq] at h
          rw [h.2, sub_self]
      _ ≤ 1 / (Fintype.card F : ℝ≥0∞) := sacrifice_prob_le d.1 d.2 hd

/-- `Q`-attempt grinding game in the (classical) random-oracle model: attempt `k` fixes its
commitment `D hs` as a function of all earlier challenges `hs`, then receives a fresh uniform
challenge. -/
def grind (D : List F → F × F) : ℕ → ProbComp (List F × Bool)
  | 0 => pure ([], false)
  | k + 1 => do
      let r ← grind D k
      let χ ← $ᵗ F
      return (r.1 ++ [χ], r.2 || wins (D r.1) χ)

/-- **Fiat–Shamir grinding bound (classical ROM).** `Pr[win] ≤ Q/|F|`. For `F = F_{p^3}` and
`Q = 2^64` queries this is `< 2^-127`. -/
theorem fs_grinding_bound (D : List F → F × F) (Q : ℕ) :
    Pr{let r ← grind D Q}[r.2 = true] ≤ Q * (1 / (Fintype.card F : ℝ≥0∞)) := by
  induction Q with
  | zero => simp [grind]
  | succ k ih =>
    have step : Pr{let r ← grind D (k + 1)}[r.2 = true]
        ≤ Pr{let r ← grind D k}[r.2 = true] + 1 / (Fintype.card F : ℝ≥0∞) := by
      have h := prEvent_bind_le_add_of_forall_le (grind D k)
        (fun r => do let χ ← $ᵗ F; return (r.1 ++ [χ], r.2 || wins (D r.1) χ))
        (fun r => (pure r : ProbComp (List F × Bool)))
        (fun r => do let χ ← $ᵗ F; return (r, χ))
        (fun y => y.2 = true) (fun y => y.2 = true) (fun y => wins (D y.1.1) y.2 = true)
        (by
          intro r
          rcases r with ⟨hs, won⟩
          cases won
          · simp only [Bool.false_or, prEvent_norm]
            simp
          · simp only [Bool.true_or, prEvent_norm]
            simp)
      refine h.trans ?_
      gcongr
      · simp [prEvent_norm]
      · refine prEvent_bind_le_of_forall_le _ _ _ (fun r => ?_)
        simpa [prEvent_norm] using wins_prob_le (D r.1)
    calc Pr{let r ← grind D (k + 1)}[r.2 = true]
        ≤ Pr{let r ← grind D k}[r.2 = true] + 1 / (Fintype.card F : ℝ≥0∞) := step
      _ ≤ k * (1 / (Fintype.card F : ℝ≥0∞)) + 1 / (Fintype.card F : ℝ≥0∞) := by gcongr
      _ = ((k + 1 : ℕ) : ℝ≥0∞) * (1 / (Fintype.card F : ℝ≥0∞)) := by push_cast; ring

end Sacrifice

/-! ## Masked openings -/

section Masking

variable {G : Type} [AddCommGroup G] [SampleableType G]

/-- **One-time pad.** -/
theorem masked_uniform (x : G) :
    ((fun r => x + r) <$> ($ᵗ G : ProbComp G)) =ᵈ ($ᵗ G : ProbComp G) :=
  SampleableType.map_uniformSample_evalDistEq_of_bijective (Equiv.addLeft x).bijective

/-- A value minus a fresh uniform mask is uniform. -/
theorem sub_mask_uniform (x : G) :
    ((fun a => x - a) <$> ($ᵗ G : ProbComp G)) =ᵈ ($ᵗ G : ProbComp G) :=
  SampleableType.map_uniformSample_evalDistEq_of_bijective (Equiv.subLeft x).bijective

/-- Honest party's broadcasts in `k` sequential masked openings: the `k`-th broadcast is
`wire k prev − a_k`, where `prev` are all earlier public openings (so the wire value may depend
adaptively on the adversary's earlier messages, which are functions of `prev`) and `a_k` is a
fresh mask from the preprocessing. -/
def openings (wire : ℕ → List G → G) : ℕ → ProbComp (List G)
  | 0 => pure []
  | k + 1 => do
      let prev ← openings wire k
      let a ← $ᵗ G
      return prev ++ [wire k prev - a]

/-- **Adaptive composition of masked openings.** The distribution of the honest party's masked
broadcasts does not depend on the wire values (hence not on its inputs): for any two wire
functions the transcripts are equal in distribution. -/
theorem openings_indep (wire wire' : ℕ → List G → G) (k : ℕ) :
    openings wire k =ᵈ openings wire' k := by
  induction k with
  | zero => exact EvalDistEq.rfl
  | succ k ih =>
    simp only [openings]
    refine ih.bind_congr (fun prev => ?_)
    have h1 : (do let a ← ($ᵗ G : ProbComp G); return prev ++ [wire k prev - a])
        = (fun u => prev ++ [u]) <$> ((fun a => wire k prev - a) <$> ($ᵗ G : ProbComp G)) := by
      simp [map_eq_bind_pure_comp]
    have h2 : (do let a ← ($ᵗ G : ProbComp G); return prev ++ [wire' k prev - a])
        = (fun u => prev ++ [u]) <$> ((fun a => wire' k prev - a) <$> ($ᵗ G : ProbComp G)) := by
      simp [map_eq_bind_pure_comp]
    rw [h1, h2]
    exact (((sub_mask_uniform (wire k prev)).trans
      (sub_mask_uniform (wire' k prev)).symm).map_congr (fun u => prev ++ [u]))

end Masking

end PQWOVProb
