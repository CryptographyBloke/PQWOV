/-
PQ-WOV — T003: a machine-checked QROM bound for grinding the sacrifice challenge.

The sacrifice check of the decision MPC derives its challenge `χ ∈ F` from a hash of the
public transcript (Fiat–Shamir). A cheating trustee who committed a bad triple (error `δ ≠ 0`)
passes the check exactly when `χ·δ − δ' = 0`, i.e. for at most one challenge
(`sacrifice_card_le_one`). In the QROM the cheater may grind: it searches, with quantum
queries to the random oracle, for a transcript `z` whose challenge `H z` is the bad challenge of
`z` itself. The target therefore depends on the queried address, so VCVio's fixed-target
`preimageSearchAdvantage_le_of_isPointBound` does not apply directly.

This file proves the address-dependent version on top of VCVio's machine-checked QROM finding
theorem (`Quantum.sum_mul_evalDistMap_mem_parallel_le_of_isPointBound`) and its predicate-patch
law for uniform tables (`ProbabilityTheory.average_predicatePatch_with_matches`):

* `markedAnswerAdvantage_le_of_isPointBound`: if, for every address `z`, the answers marked for
  `z` have density at most `δ` in `Y`, any quantum adversary with total query bound `q` and point
  bound `Q` returns an address whose answer is marked with probability
  `≤ δ · (1 + 2√(qQ))²`;
* `sacrificeGrind_le`: instantiated with `Y = F` and the sacrifice predicate, the bound is
  `(1/|F|)·(1 + 2√(qQ))²`.

Modelling assumptions (stated, not proved here): the triple errors `(d z, d' z)` are a function
of the hashed address `z` (binding of the committed transcript), and the challenge is the oracle
answer itself (the prototype samples each coordinate of `χ` by rejection, so the answer is uniform
on `F`). This is a statistical bound over all query-bounded adversaries in the pure QROM, the one
setting where such a universally quantified statement is meaningful.
-/
import VCVio.Quantum.Oracle.ParallelPreimage
import PQWOV.MPC

open MeasureTheory ProbabilityTheory Quantum
open scoped ENNReal

namespace PQWOV.Qrom

universe u v w

section Marked

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] {L : LocalSig.{u, v}} {W : QReg → Type w} {A : QReg}

/-- Success at returning an oracle input whose answer lies in that input's own marked set,
against one uniform random function that answers every parallel quantum call. -/
noncomputable def markedAnswerAdvantage (marked : X → Y → Prop) [∀ z, DecidablePred (marked z)]
    (I : L.Interp) (x : QuantumComp L (qromBatchSpec X Y) W A) (ρ : SubState A)
    (guess : (Σ B, W B) → X) : ℝ≥0∞ :=
  sampledEvalDistMap parallelOracleRuntime I x ρ
    (fun H leaf ↦ marked (guess leaf) (H (guess leaf))) {True}

/-- **Address-dependent QROM search bound.** If every address has a marked-answer density at most
`δ`, a quantum adversary with total query bound `q` and point bound `Q` finds an address whose
answer is marked with probability at most `δ · (1 + 2√(qQ))²`. -/
theorem markedAnswerAdvantage_le_of_isPointBound (marked : X → Y → Prop)
    [∀ z, DecidablePred (marked z)] [∀ z, Nonempty {y : Y // ¬ marked z y}]
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hdens : ∀ z, ((Finset.univ.filter (marked z)).card : ℝ) / Fintype.card Y ≤ δ)
    (I : L.Interp) {x : QuantumComp L (qromBatchSpec X Y) W A} {q Q : ℕ}
    (hq : x.IsTotalQueryBound q) (hQ : x.IsPointBound Q)
    (ρ : SubState A) (guess : (Σ B, W B) → X) :
    markedAnswerAdvantage marked I x ρ guess ≤
      ENNReal.ofReal δ * ENNReal.ofReal ((1 + 2 * Real.sqrt ((q : ℝ) * Q)) ^ 2) := by
  let F (H : X → Y) (S : Set X) :=
    (parallelOracleRuntime H).evalDistMap I x ρ (fun leaf ↦ guess leaf ∈ S) {True}
  rw [markedAnswerAdvantage, sampledEvalDistMap_apply _ _ _ _ _ (MeasurableSet.singleton True)]
  change (∑ H : X → Y, (Fintype.card (X → Y) : ℝ≥0∞)⁻¹ * F H {z | marked z (H z)}) ≤ _
  rw [average_predicatePatch_with_matches marked F]
  have hw : ENNReal.ofReal ((Fintype.card (X → Y) : ℝ)⁻¹) =
      (Fintype.card (X → Y) : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast Fintype.card_pos),
      ENNReal.ofReal_natCast]
  have hb (base : ∀ z, {y : Y // ¬ marked z y}) :
      (∑ labels : X → Y, (Fintype.card (X → Y) : ℝ≥0∞)⁻¹ *
        F (predicatePatch marked base labels) {z | marked z (labels z)}) ≤
      ENNReal.ofReal δ * ENNReal.ofReal ((1 + 2 * Real.sqrt ((q : ℝ) * Q)) ^ 2) := by
    have h := sum_mul_evalDistMap_mem_parallel_le_of_isPointBound I
      (fun z ↦ (base z : Y)) (predicatePatch marked base)
      (fun _ : X → Y ↦ (Fintype.card (X → Y) : ℝ)⁻¹) (fun _ ↦ by positivity)
      (fun labels ↦ {z | marked z (labels z)})
      (fun labels z hz ↦ predicatePatch_eq_base_of_not marked base labels z hz)
      δ hδ (fun z ↦ (sum_indicator_predicate_eq marked z).le.trans (hdens z))
      hq hQ ρ guess
    simpa only [hw] using h
  calc
    _ ≤ ∑ _base : ∀ z, {y : Y // ¬ marked z y},
        (Fintype.card (∀ z, {y : Y // ¬ marked z y}) : ℝ≥0∞)⁻¹ *
          (ENNReal.ofReal δ * ENNReal.ofReal ((1 + 2 * Real.sqrt ((q : ℝ) * Q)) ^ 2)) := by
      apply Finset.sum_le_sum
      intro base _
      exact mul_le_mul le_rfl (hb base) bot_le bot_le
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _), one_mul]

end Marked

section Sacrifice

variable {X F : Type} [Fintype X] [DecidableEq X] [Field F] [Fintype F] [DecidableEq F]
  {L : LocalSig.{u, v}} {W : QReg → Type w} {A : QReg}

/-- The sacrifice check on transcript `z` passes with challenge `χ` although the committed
triple is bad (`d z ≠ 0`): `χ · d z − d' z = 0`. -/
def sacrificePasses (d d' : X → F) (z : X) (χ : F) : Prop := d z ≠ 0 ∧ χ * d z - d' z = 0

instance (d d' : X → F) (z : X) : DecidablePred (sacrificePasses d d' z) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

instance (d d' : X → F) (z : X) : Nonempty {χ : F // ¬ sacrificePasses d d' z χ} := by
  by_cases h : d z = 0
  · exact ⟨⟨0, fun hp ↦ hp.1 h⟩⟩
  · refine ⟨⟨d' z / d z + 1, fun hp ↦ h ?_⟩⟩
    have h2 := hp.2
    rw [add_mul, div_mul_cancel₀ _ h, one_mul] at h2
    linear_combination h2

omit [Fintype X] [DecidableEq X] in
lemma sacrificePasses_card_le_one (d d' : X → F) (z : X) :
    (Finset.univ.filter (sacrificePasses d d' z)).card ≤ 1 := by
  by_cases h : d z = 0
  · rw [Finset.card_le_one]
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sacrificePasses] at ha
    exact absurd h ha.1
  · refine le_trans (Finset.card_le_card ?_) (sacrifice_card_le_one (d z) (d' z) h)
    intro χ hχ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sacrificePasses] at hχ ⊢
    exact hχ.2

/-- **Sacrifice grinding in the QROM.** Whatever transcript-dependent triple errors `(d, d')` the
cheater commits, a quantum adversary with total query bound `q` and point bound `Q` finds a
transcript whose challenge passes the sacrifice check on a bad triple with probability at most
`(1/|F|) · (1 + 2√(qQ))²`. For a sequential adversary (`Q = q`) this is `(1 + 2q)²/|F|`. -/
theorem sacrificeGrind_le (d d' : X → F) (I : L.Interp)
    {x : QuantumComp L (qromBatchSpec X F) W A} {q Q : ℕ}
    (hq : x.IsTotalQueryBound q) (hQ : x.IsPointBound Q)
    (ρ : SubState A) (guess : (Σ B, W B) → X) :
    markedAnswerAdvantage (sacrificePasses d d') I x ρ guess ≤
      ENNReal.ofReal ((Fintype.card F : ℝ)⁻¹) *
        ENNReal.ofReal ((1 + 2 * Real.sqrt ((q : ℝ) * Q)) ^ 2) := by
  refine markedAnswerAdvantage_le_of_isPointBound (sacrificePasses d d') _ (by positivity)
    (fun z ↦ ?_) I hq hQ ρ guess
  rw [div_eq_mul_inv]
  have hc : ((Finset.univ.filter (sacrificePasses d d' z)).card : ℝ) ≤ 1 := by
    exact_mod_cast sacrificePasses_card_le_one d d' z
  have hpos : (0 : ℝ) ≤ (Fintype.card F : ℝ)⁻¹ := by positivity
  nlinarith

/-- **Multi-gate sacrifice grinding.** The challenge of gate g of transcript z is the oracle answer at
the address (z, g) (the prototype squeezes one challenge per gate from the transcript chain).
`firstBad z` is the first gate whose committed triple is bad, with errors (d z, d' z) there. The
cheater wins if the challenge of (z, firstBad z) passes that gate's check — necessary for all bad
gates to pass. Whatever the transcript-dependent errors, Adv ≤ (1/|F|)·(1 + 2√(qQ))²,
independently of the number of gates. -/
theorem sacrificeGrind_multigate_le {G : ℕ} (firstBad : X → Option (Fin G)) (d d' : X → F)
    (I : L.Interp) {x : QuantumComp L (qromBatchSpec (X × Fin G) F) W A} {q Q : ℕ}
    (hq : x.IsTotalQueryBound q) (hQ : x.IsPointBound Q)
    (ρ : SubState A) (guess : (Σ B, W B) → X × Fin G) :
    markedAnswerAdvantage
        (sacrificePasses (fun zg : X × Fin G => if firstBad zg.1 = some zg.2 then d zg.1 else 0)
          (fun zg => d' zg.1)) I x ρ guess ≤
      ENNReal.ofReal ((Fintype.card F : ℝ)⁻¹) *
        ENNReal.ofReal ((1 + 2 * Real.sqrt ((q : ℝ) * Q)) ^ 2) :=
  sacrificeGrind_le _ _ I hq hQ ρ guess

end Sacrifice

end PQWOV.Qrom
