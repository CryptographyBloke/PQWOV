/-
PQ-WOV — T006: a general machine-checked QROM bound for Fiat–Shamir-derived algebraic checks.

Many protocols end with a check of the form "a committed object `e`, fixed before the
challenge, must satisfy a public equation at a Fiat–Shamir challenge `y = H(z)`": SPDZ-style
sacrifice and MAC checks, batched zero checks, polynomial identity tests, the linear and
quadratic tests of Ligero. If the committed object is wrong, the challenges at which the check
still passes form a *bad set* `bad z ⊆ Y` determined by the hashed address `z`. A cheater who
grinds over addresses must find `z` with `H z ∈ bad z`.

* `fsCheckGrind_le` (general form): if every address has at most `k < |Y|` bad challenges, a
  quantum adversary with total query bound `q` and point bound `Q` succeeds with probability at
  most `(k/|Y|) · (1 + 2√(qQ))²`. It is `markedAnswerAdvantage_le_of_isPointBound`
  (`QromSacrifice.lean`) with the density written as a count, and with the technical
  non-emptiness side condition discharged from `k < |Y|`.
* `repeatedSacrifice_fsCheck`: the κ-fold sacrifice of the v0.5 decision MPC is the instance
  `Y = F^κ`, `k = 1` (`repeatedPasses_card_le_one`).
* `polyCheckGrind_le`: a polynomial identity test (a committed polynomial of degree `≤ d` must
  vanish at the challenge) is the instance `Y = F`, `k = d` (at most `d` roots); this covers
  batched zero checks with powers of one challenge and Schwartz–Zippel style evaluation checks.

Modelling assumptions are those of `QromSacrifice.lean`: the bad set is a function of the hashed
address (binding of what was committed before the challenge), and the challenge is the oracle
answer itself (uniform on `Y`). The search bound is an on-paper folklore result (generic search
with per-input marked sets); what is new here is only the machine-checked form on top of VCVio.
-/
import PQWOVProb.RepeatedSacrifice
import Mathlib.Algebra.Polynomial.Roots

open MeasureTheory ProbabilityTheory Quantum
open scoped ENNReal

namespace PQWOV.Qrom

universe u v w

section FsCheck

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] {L : LocalSig.{u, v}} {W : QReg → Type w} {A : QReg}

omit [Fintype X] [DecidableEq X] [DecidableEq Y] [AddCommGroup Y] in
/-- If no address has `|Y|` or more bad challenges, every address has a good challenge. -/
lemma nonempty_not_bad (bad : X → Y → Prop) [∀ z, DecidablePred (bad z)] (k : ℕ)
    (hk : ∀ z, (Finset.univ.filter (bad z)).card ≤ k) (hkY : k < Fintype.card Y) (z : X) :
    Nonempty {y : Y // ¬ bad z y} := by
  by_contra hcon
  rw [not_nonempty_iff, isEmpty_subtype] at hcon
  have hall : Finset.univ.filter (bad z) = Finset.univ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact not_not.mp (hcon y)
  have h1 := hk z
  rw [hall, Finset.card_univ] at h1
  omega

/-- **Fiat–Shamir check with a bounded bad set, QROM.** For any check whose bad challenges at
address `z` number at most `k < |Y|`, a quantum adversary with total query bound `q` and point
bound `Q` outputs an address whose challenge is bad with probability at most
`(k/|Y|)·(1 + 2√(qQ))²`. -/
theorem fsCheckGrind_le (bad : X → Y → Prop) [∀ z, DecidablePred (bad z)] (k : ℕ)
    (hk : ∀ z, (Finset.univ.filter (bad z)).card ≤ k) (hkY : k < Fintype.card Y)
    (I : L.Interp) {x : QuantumComp L (qromBatchSpec X Y) W A} {q Q : ℕ}
    (hq : x.IsTotalQueryBound q) (hQ : x.IsPointBound Q)
    (ρ : SubState A) (guess : (Σ B, W B) → X) :
    markedAnswerAdvantage bad I x ρ guess ≤
      ENNReal.ofReal ((k : ℝ) / Fintype.card Y) *
        ENNReal.ofReal ((1 + 2 * Real.sqrt ((q : ℝ) * Q)) ^ 2) := by
  have : ∀ z, Nonempty {y : Y // ¬ bad z y} := nonempty_not_bad bad k hk hkY
  refine markedAnswerAdvantage_le_of_isPointBound bad _ (by positivity) (fun z ↦ ?_) I hq hQ ρ
    guess
  have hc : ((Finset.univ.filter (bad z)).card : ℝ) ≤ k := by exact_mod_cast hk z
  exact div_le_div_of_nonneg_right hc (Nat.cast_nonneg _)

end FsCheck

section Instances

variable {X : Type} [Fintype X] [DecidableEq X] {F : Type} [Field F] [Fintype F] [DecidableEq F]
  {L : LocalSig.{u, v}} {W : QReg → Type w} {A : QReg}

/-- **Instance 1: the κ-fold sacrifice** (`Y = F^κ`, `k = 1`). Same bound as
`repeatedSacrificeGrind_le`, now obtained from the general theorem. -/
theorem repeatedSacrifice_fsCheck {κ : ℕ} [NeZero κ] (d : X → F) (d' : X → Fin κ → F)
    (I : L.Interp) {x : QuantumComp L (qromBatchSpec X (Fin κ → F)) W A} {q Q : ℕ}
    (hq : x.IsTotalQueryBound q) (hQ : x.IsPointBound Q)
    (ρ : SubState A) (guess : (Σ B, W B) → X) :
    markedAnswerAdvantage (repeatedPasses d d') I x ρ guess ≤
      ENNReal.ofReal (((1 : ℕ) : ℝ) / Fintype.card (Fin κ → F)) *
        ENNReal.ofReal ((1 + 2 * Real.sqrt ((q : ℝ) * Q)) ^ 2) := by
  have hF : 1 < Fintype.card F := Fintype.one_lt_card
  have hY : 1 < Fintype.card (Fin κ → F) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact one_lt_pow₀ hF (NeZero.ne κ)
  exact fsCheckGrind_le (repeatedPasses d d') 1 (fun z ↦ repeatedPasses_card_le_one d d' z) hY
    I hq hQ ρ guess

/-- Bad challenges of a polynomial identity test: the committed polynomial is nonzero but vanishes
at the challenge. -/
def polyBad (P : X → Polynomial F) (z : X) (y : F) : Prop :=
  P z ≠ 0 ∧ (P z).eval y = 0

noncomputable instance (P : X → Polynomial F) (z : X) : DecidablePred (polyBad P z) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

omit [Fintype X] [DecidableEq X] in
/-- A nonzero polynomial of degree `≤ d` has at most `d` bad challenges (its roots). -/
lemma polyBad_card_le (P : X → Polynomial F) {d : ℕ} (hd : ∀ z, (P z).natDegree ≤ d) (z : X) :
    (Finset.univ.filter (polyBad P z)).card ≤ d := by
  by_cases h0 : P z = 0
  · have he : Finset.univ.filter (polyBad P z) = ∅ := by
      ext y
      simp [polyBad, h0]
    rw [he, Finset.card_empty]
    exact Nat.zero_le d
  · calc (Finset.univ.filter (polyBad P z)).card
          ≤ (P z).roots.toFinset.card := by
            apply Finset.card_le_card
            intro y hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, polyBad] at hy
            rw [Multiset.mem_toFinset, Polynomial.mem_roots h0]
            exact hy.2
        _ ≤ Multiset.card (P z).roots := Multiset.toFinset_card_le _
        _ ≤ (P z).natDegree := Polynomial.card_roots' _
        _ ≤ d := hd z

/-- **Instance 2: polynomial identity tests** (`Y = F`, `k = d`). Grinding a Fiat–Shamir
evaluation challenge for a committed nonzero polynomial of degree `≤ d < |F|` succeeds with
probability at most `(d/|F|)·(1 + 2√(qQ))²`. -/
theorem polyCheckGrind_le (P : X → Polynomial F) {d : ℕ} (hd : ∀ z, (P z).natDegree ≤ d)
    (hdF : d < Fintype.card F) (I : L.Interp) {x : QuantumComp L (qromBatchSpec X F) W A}
    {q Q : ℕ} (hq : x.IsTotalQueryBound q) (hQ : x.IsPointBound Q)
    (ρ : SubState A) (guess : (Σ B, W B) → X) :
    markedAnswerAdvantage (polyBad P) I x ρ guess ≤
      ENNReal.ofReal ((d : ℝ) / Fintype.card F) *
        ENNReal.ofReal ((1 + 2 * Real.sqrt ((q : ℝ) * Q)) ^ 2) :=
  fsCheckGrind_le (polyBad P) d (polyBad_card_le P hd) hdF I hq hQ ρ guess

end Instances

end PQWOV.Qrom
