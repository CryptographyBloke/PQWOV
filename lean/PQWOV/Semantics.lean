/-
PQ-WOV Lean formalization — Level 1: mathematical semantics.

Spec mapping: spec/pq-wov-spec.md §2 (decision rule), §3.2 (radix-limb encoding).
All statements here are exact integer/natural-number facts; no cryptographic assumptions.
-/
import Mathlib

namespace PQWOV

open Finset

/-! ## Votes, weights, contributions -/

/-- A legal binary vote. -/
def LegalVote (v : ℕ) : Prop := v = 0 ∨ v = 1

/-- Ballot relation on plaintexts (the part of `R_ballot` that concerns values):
the contribution `x` equals `v * w` for a legal vote `v` and registered weight `w`. -/
def ValidContribution (v w x : ℕ) : Prop := LegalVote v ∧ x = v * w

/-- S1 (value part): a valid contribution is exactly `0` or the authorised weight. -/
theorem validContribution_zero_or_weight {v w x : ℕ} (h : ValidContribution v w x) :
    x = 0 ∨ x = w := by
  rcases h with ⟨hv | hv, hx⟩ <;> subst hv <;> simp [hx]

/-- Weighted yes-tally `W = Σ_i v_i w_i` over a finite index set of accepted ballots. -/
def tally {ι : Type*} (s : Finset ι) (v w : ι → ℕ) : ℕ := ∑ i ∈ s, v i * w i

/-- The unique specified output `b = [W ≥ τ]`. -/
def decision {ι : Type*} (s : Finset ι) (v w : ι → ℕ) (τ : ℕ) : Bool :=
  decide (τ ≤ tally s v w)

/-- Tally upper bound: with legal votes and weights `< 2^L`, `W ≤ n (2^L - 1)`. -/
theorem tally_le {ι : Type*} (s : Finset ι) (v w : ι → ℕ) (L : ℕ)
    (hv : ∀ i ∈ s, LegalVote (v i)) (hw : ∀ i ∈ s, w i < 2 ^ L) :
    tally s v w ≤ s.card * (2 ^ L - 1) := by
  unfold tally
  have : ∀ i ∈ s, v i * w i ≤ 2 ^ L - 1 := by
    intro i hi
    rcases hv i hi with h | h <;> rw [h]
    · simp
    · have := hw i hi; omega
  calc ∑ i ∈ s, v i * w i ≤ ∑ _i ∈ s, (2 ^ L - 1) := Finset.sum_le_sum this
    _ = s.card * (2 ^ L - 1) := by simp

/-- Strict version: `W < n · 2^L` when `n ≥ 1`. -/
theorem tally_lt {ι : Type*} (s : Finset ι) (v w : ι → ℕ) (L : ℕ)
    (hv : ∀ i ∈ s, LegalVote (v i)) (hw : ∀ i ∈ s, w i < 2 ^ L) (hn : 0 < s.card) :
    tally s v w < s.card * 2 ^ L := by
  have h1 := tally_le s v w L hv hw
  have h2 : s.card * (2 ^ L - 1) < s.card * 2 ^ L :=
    Nat.mul_lt_mul_of_pos_left (by have := Nat.one_le_two_pow (n := L); omega) hn
  omega

/-- No modulus wrap-around: if the plaintext modulus exceeds the tally bound,
reduction modulo `p` is the identity. -/
theorem no_wrap {W p : ℕ} (h : W < p) : W % p = W := Nat.mod_eq_of_lt h

/-! ## Threshold decision as a top-bit extraction -/

/-- Shifted encoding `D = W + 2^L - τ`. If `W < 2^L` and `τ ≤ 2^L` then `D < 2^(L+1)` and
its top bit `D / 2^L` is exactly the decision. -/
theorem shifted_topbit {W τ L : ℕ} (hW : W < 2 ^ L) (hτ : τ ≤ 2 ^ L) :
    (W + 2 ^ L - τ) / 2 ^ L = if τ ≤ W then 1 else 0 := by
  have hpos : 0 < 2 ^ L := Nat.two_pow_pos L
  split_ifs with h
  · exact Nat.div_eq_of_lt_le (by omega) (by omega)
  · exact Nat.div_eq_of_lt (by omega)

theorem shifted_lt {W τ L : ℕ} (hW : W < 2 ^ L) (hτ : τ ≤ 2 ^ L) :
    W + 2 ^ L - τ < 2 ^ (L + 1) := by
  rw [pow_succ]; omega

/-- Boundary cases `W = τ`, `W = τ - 1`, `W = τ + 1` are instances of `shifted_topbit`. -/
example (τ L : ℕ) (hτ : τ < 2 ^ L) : (τ + 2 ^ L - τ) / 2 ^ L = 1 := by
  rw [shifted_topbit hτ (le_of_lt hτ)]; simp
example (τ L : ℕ) (hτ : τ < 2 ^ L) (h0 : 0 < τ) : ((τ - 1) + 2 ^ L - τ) / 2 ^ L = 0 := by
  rw [shifted_topbit (by omega) (le_of_lt hτ)]; simp; omega
example (τ L : ℕ) (hτ : τ + 1 < 2 ^ L) : ((τ + 1) + 2 ^ L - τ) / 2 ^ L = 1 := by
  rw [shifted_topbit hτ (by omega)]; simp

/-! ## Radix-limb encoding of weights (high bit-width weights) -/

/-- Value of a limb vector with radix `2^β`: `Σ_k 2^(β k) x_k`. -/
def limbVal (β K : ℕ) (x : ℕ → ℕ) : ℕ := ∑ k ∈ range K, 2 ^ (β * k) * x k

/-- Per-limb sums `S_k = Σ_i v_i w_{i,k}`. -/
def limbSum {ι : Type*} (s : Finset ι) (v : ι → ℕ) (wl : ι → ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ s, v i * wl i k

/-- Limb-wise aggregation is exact: `Σ_i v_i w_i = Σ_k 2^(βk) S_k`
(no carries between limbs are needed during aggregation). -/
theorem tally_limbs {ι : Type*} (s : Finset ι) (v : ι → ℕ) (wl : ι → ℕ → ℕ) (β K : ℕ) :
    tally s v (fun i => limbVal β K (wl i)) = limbVal β K (limbSum s v wl) := by
  unfold tally limbVal limbSum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun i _ => by ring))

/-- Each limb sum is bounded, so a per-coefficient plaintext modulus `p > n (2^β - 1)`
never wraps. -/
theorem limbSum_le {ι : Type*} (s : Finset ι) (v : ι → ℕ) (wl : ι → ℕ → ℕ) (β k : ℕ)
    (hv : ∀ i ∈ s, LegalVote (v i)) (hw : ∀ i ∈ s, wl i k < 2 ^ β) :
    limbSum s v wl k ≤ s.card * (2 ^ β - 1) :=
  tally_le s v (fun i => wl i k) β hv hw

/-- Even/odd limb split: `W = E + O` where `E` (resp. `O`) collects even (resp. odd) limbs.
When `2β ≥` limb-sum width, `E` and `O` are plain bit-concatenations, so the
recombination costs one 2-operand addition. -/
theorem limbVal_even_odd (β K : ℕ) (x : ℕ → ℕ) :
    limbVal β K x = (∑ k ∈ (range K).filter (fun k => k % 2 = 0), 2 ^ (β * k) * x k)
      + (∑ k ∈ (range K).filter (fun k => ¬ k % 2 = 0), 2 ^ (β * k) * x k) := by
  unfold limbVal
  rw [Finset.sum_filter_add_sum_filter_not]

end PQWOV
