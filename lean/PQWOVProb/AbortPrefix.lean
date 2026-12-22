/-
PQ-WOV — T004: abort-prefix masking (T-PRIV-3, H5; spec §22).

The honest party's masked broadcasts `wire k prev − a_k` (fresh mask `a_k` per opening) are
observed by an adversary who may STOP the protocol at a time it chooses adaptively from the
openings seen so far (selective abort, or an abort after a failed verification). The stopped
transcript is equal in distribution for any two wire functions — so neither the content of the
prefix nor the abort time can depend on the honest party's inputs. This strengthens
`MPCProb.openings_indep` (fixed length) to adversarial stopping rules.
-/
import VCVio.OracleComp.Constructions.SampleableType.Measure
import PQWOVProb.MPCProb

open OracleComp

namespace PQWOVProb

variable {G : Type} [AddCommGroup G] [SampleableType G]

/-- Masked openings with an adversarial stopping rule `stop` evaluated on the public prefix. -/
def stoppedOpenings (wire : ℕ → List G → G) (stop : List G → Bool) : ℕ → ProbComp (List G)
  | 0 => pure []
  | k + 1 => do
      let prev ← stoppedOpenings wire stop k
      if stop prev then return prev
      else do
        let a ← $ᵗ G
        return prev ++ [wire k prev - a]

/-- **Abort-prefix masking.** For any stopping rule, the stopped transcript does not depend on the
wire values. -/
theorem stoppedOpenings_indep (wire wire' : ℕ → List G → G) (stop : List G → Bool) (k : ℕ) :
    stoppedOpenings wire stop k =ᵈ stoppedOpenings wire' stop k := by
  induction k with
  | zero => exact EvalDistEq.rfl
  | succ k ih =>
    simp only [stoppedOpenings]
    refine ih.bind_congr (fun prev => ?_)
    by_cases hs : stop prev = true
    · simp only [hs, ↓reduceIte]
      exact EvalDistEq.rfl
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      have h1 : (do let a ← ($ᵗ G : ProbComp G); return prev ++ [wire k prev - a])
          = (fun u => prev ++ [u]) <$> ((fun a => wire k prev - a) <$> ($ᵗ G : ProbComp G)) := by
        simp [map_eq_bind_pure_comp]
      have h2 : (do let a ← ($ᵗ G : ProbComp G); return prev ++ [wire' k prev - a])
          = (fun u => prev ++ [u]) <$> ((fun a => wire' k prev - a) <$> ($ᵗ G : ProbComp G)) := by
        simp [map_eq_bind_pure_comp]
      rw [h1, h2]
      exact (((sub_mask_uniform (wire k prev)).trans
        (sub_mask_uniform (wire' k prev)).symm).map_congr (fun u => prev ++ [u]))

/-- The OLE receiver's output share `x·b − R` (sender's fresh mask `R`) is uniform whatever `x, b`
are: the cross-term shares reveal nothing about the other party's triple share. -/
theorem ole_share_uniform (x : G) :
    ((fun R => x - R) <$> ($ᵗ G : ProbComp G)) =ᵈ ($ᵗ G : ProbComp G) :=
  sub_mask_uniform x

end PQWOVProb
