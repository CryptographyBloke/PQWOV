/-
PQ-WOV — T003: disclosure masking (the formal basis of the multi-shot Ligero rank audit).

A transcript's linear part is `fW w + fR r` (w = witness, r = prover randomness, fR additive). If every
witness disclosure lies in the range of the randomness map, the transcript distribution does not depend
on the witness (`disclosure_masking`, `two_witness_indist`). With public statements: if
`fW w − h (S w)` lies in range fR, witnesses with the same public statement value S w give identical
transcripts (`statement_masking`). The Rust test `ligero::multishot_audit::multishot_rank_audit`
checks the hypothesis for the real two-shot transcript by linear algebra ("excess = 0").
-/
import VCVio.OracleComp.Constructions.SampleableType.Measure
import PQWOVProb.MPCProb

open OracleComp
open scoped ENNReal

namespace PQWOVProb

variable {W R V S : Type} [AddCommGroup R] [AddCommGroup V] [SampleableType R]

theorem disclosure_masking (fW : W → V) (fR : R →+ V) (w : W) (hw : ∃ r0, fR r0 = fW w) :
    ((fun r => fW w + fR r) <$> ($ᵗ R : ProbComp R)) =ᵈ (fR <$> ($ᵗ R : ProbComp R)) := by
  obtain ⟨r0, hr0⟩ := hw
  have hfun : (fun r => fW w + fR r) = fR ∘ (fun r => r0 + r) := by
    funext r; simp [hr0]
  rw [hfun, comp_map]
  exact (masked_uniform r0).map_congr fR

theorem two_witness_indist (fW : W → V) (fR : R →+ V) (hrange : ∀ w, ∃ r0, fR r0 = fW w) (w w' : W) :
    ((fun r => fW w + fR r) <$> ($ᵗ R : ProbComp R)) =ᵈ ((fun r => fW w' + fR r) <$> ($ᵗ R : ProbComp R)) :=
  (disclosure_masking fW fR w (hrange w)).trans (disclosure_masking fW fR w' (hrange w')).symm

/-- Allowed leakage: only the public statement value `S w` may be revealed. -/
theorem statement_masking (fW : W → V) (fR : R →+ V) (stmt : W → S) (h : S → V)
    (hrange : ∀ w, ∃ r0, fR r0 = fW w - h (stmt w)) (w w' : W) (hs : stmt w = stmt w') :
    ((fun r => fW w + fR r) <$> ($ᵗ R : ProbComp R)) =ᵈ ((fun r => fW w' + fR r) <$> ($ᵗ R : ProbComp R)) := by
  have key : ∀ x : W, ((fun r => fW x + fR r) <$> ($ᵗ R : ProbComp R))
      =ᵈ ((fun v => h (stmt x) + v) <$> (fR <$> ($ᵗ R : ProbComp R))) := by
    intro x
    obtain ⟨r0, hr0⟩ := hrange x
    have hfun : (fun r => fW x + fR r) = (fun v => h (stmt x) + v) ∘ (fR ∘ fun r => r0 + r) := by
      funext r; simp only [Function.comp, map_add, hr0]; abel
    rw [hfun, comp_map, comp_map]
    exact ((masked_uniform r0).map_congr fR).map_congr _
  exact (key w).trans (by rw [hs]; exact (key w').symm)

end PQWOVProb
