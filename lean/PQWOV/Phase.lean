/-
PQ-WOV Lean formalization — Level 2: algebra of (R)LWE phases over an arbitrary commutative ring.

Spec mapping: spec/pq-wov-spec.md §4.1 (KeyGen/DKG), §4.2 (Enc), §4.3 (Evaluate), §4.4 (phase shares).

`R` stands for `Z_q[X]/(X^N+1)` (RLWE) or `Z_q` (LWE coefficient); everything below is a ring
identity, so it holds verbatim for both. Norm bounds on noise terms (e.g. `‖e·u‖∞ ≤ N‖e‖∞‖u‖∞`)
are *not* formalized here; they are listed as proof obligation PO-NORM in the spec.
-/
import Mathlib

namespace PQWOV

open Finset

variable {R : Type*} [CommRing R]

/-- A ciphertext `(c0, c1) ∈ R × R` (we reuse `Prod`, which already carries the
componentwise additive group used by homomorphic evaluation). -/
abbrev Ct (R : Type*) := R × R

namespace Ct

/-- Phase of a ciphertext under secret `s`: `c0 - c1 * s`. -/
def phase (s : R) (c : Ct R) : R := c.1 - c.2 * s

@[simp] lemma phase_add (s : R) (x y : Ct R) : phase s (x + y) = phase s x + phase s y := by
  simp only [phase, Prod.fst_add, Prod.snd_add]; ring

@[simp] lemma phase_zero (s : R) : phase s (0 : Ct R) = 0 := by simp [phase]

/-- Phase is additive over any finite aggregate (public homomorphic `Evaluate`). -/
lemma phase_sum {ι : Type*} (s : R) (t : Finset ι) (c : ι → Ct R) :
    phase s (∑ i ∈ t, c i) = ∑ i ∈ t, phase s (c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, phase_add, ih]

/-- Adding a public plaintext constant `κ` to `c0` adds `κ` to the phase (used to add the
`Δ/2` centring offset and, in single-limb mode, the threshold shift). -/
lemma phase_addConst (s κ : R) (c : Ct R) : phase s (c.1 + κ, c.2) = phase s c + κ := by
  simp [phase]; ring

end Ct

open Ct

/-- LPR/BFV-style public-key encryption with public key `(a, b)`, `b = a s + e`.
`Enc(m; u, e1, e2) = (b u + e1 + Δ m, a u + e2)`. -/
def enc (a b Δ m u e1 e2 : R) : Ct R := (b * u + e1 + Δ * m, a * u + e2)

/-- Encryption phase identity: `phase = Δ m + (e u + e1 - e2 s)` whenever `b = a s + e`. -/
theorem enc_phase (a s e Δ m u e1 e2 : R) :
    phase s (enc a (a * s + e) Δ m u e1 e2) = Δ * m + (e * u + e1 - e2 * s) := by
  simp [phase, enc]; ring

/-- Aggregation correctness: the phase of the sum of honestly formed ballot ciphertexts is
`Δ Σ m_i + Σ noise_i`. -/
theorem agg_phase {ι : Type*} (t : Finset ι) (a s e Δ : R) (m u e1 e2 : ι → R) :
    phase s (∑ i ∈ t, enc a (a * s + e) Δ (m i) (u i) (e1 i) (e2 i))
      = Δ * (∑ i ∈ t, m i) + ∑ i ∈ t, (e * u i + e1 i - e2 i * s) := by
  rw [phase_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => enc_phase a s e Δ (m i) (u i) (e1 i) (e2 i))

/-! ## Additive (a-of-a) threshold key and local phase shares -/

/-- Phase share of trustee `j` for key share `s_j`; the designated trustee `j₀` also takes `c0`. -/
def phaseShare {ι : Type*} [DecidableEq ι] (j₀ : ι) (c : Ct R) (sj : ι → R) (j : ι) : R :=
  (if j = j₀ then c.1 else 0) - c.2 * sj j

/-- The local phase shares of all trustees sum to the phase under the joint key `Σ s_j`.
No interaction and nothing is published. -/
theorem phaseShare_sum {ι : Type*} [DecidableEq ι] (t : Finset ι) (j₀ : ι) (hj₀ : j₀ ∈ t)
    (c : Ct R) (sj : ι → R) :
    ∑ j ∈ t, phaseShare j₀ c sj j = phase (∑ j ∈ t, sj j) c := by
  simp only [phaseShare, phase, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_ite_eq' t j₀ (fun _ => c.1)]
  simp [hj₀]

/-- Joint public key from trustee contributions `b_j = a s_j + e_j` (DKG without dealer):
`Σ b_j = a (Σ s_j) + Σ e_j`, i.e. a well-formed key for secret `Σ s_j` and noise `Σ e_j`. -/
theorem joint_pk {ι : Type*} (t : Finset ι) (a : R) (sj ej : ι → R) :
    ∑ j ∈ t, (a * sj j + ej j) = a * (∑ j ∈ t, sj j) + ∑ j ∈ t, ej j := by
  rw [Finset.sum_add_distrib, Finset.mul_sum]

end PQWOV
