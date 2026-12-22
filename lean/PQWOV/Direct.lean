/-
PQ-WOV Lean formalization — v0.2 direct-predicate decision circuit.

Spec mapping: spec/pq-wov-spec.md §10.4–10.5. Prototype: `build_dec_circuit_direct`
(prototype/src/circuit.rs) — per-limb a-operand sums, drop γ guard bits, place limbs at β·k,
recombine modulo 2^Lw, output the top bit. The threshold never enters the circuit: it is folded
into the ciphertext as the public shift C = 2^(Lw-1) − τ (digits c_k), so the recombined value is
W + 2^(Lw-1) − τ and its top bit is [τ ≤ W].
-/
import Mathlib
import PQWOV.Protocol

namespace PQWOV

open Finset Circ

/-- Top bit of a width-`n` vector. -/
def topBit (n : ℕ) (xs : List Bool) : Bool := xs.getD (n - 1) false

lemma bval_singleton (b : Bool) : bval [b] = b.toNat := by simp

lemma topBit_spec (n : ℕ) (xs : List Bool) (hn : 0 < n) (hl : xs.length = n) :
    (topBit n xs).toNat = bval xs / 2 ^ (n - 1) := by
  rw [← bval_drop]
  have hdrop : xs.drop (n - 1) = [xs.getD (n - 1) false] := by
    have hlt : n - 1 < xs.length := by omega
    rw [List.drop_eq_getElem_cons hlt]
    have : xs.drop (n - 1 + 1) = [] := by
      apply List.drop_eq_nil_of_le; omega
    rw [this, List.getD_eq_getElem _ _ hlt]
  rw [hdrop, bval_singleton]
  rfl

/-- Direct decision circuit (mirrors `build_dec_circuit_direct`). -/
def decCircDirect (ℓ γ β Lw K : ℕ) (inputs : ℕ → List (List Bool)) : Bool :=
  topBit Lw (addMany Lw ((List.range K).map (fun k => place Lw (β * k) (limbBits ℓ γ (inputs k)))))

/-- **Theorem T-CIRC-D.** If every limb decodes to `S k` and the recombined value
`Y = Σ_k 2^(βk) S_k` fits in `Lw` bits, the circuit outputs the top bit of `Y`. -/
theorem decCircDirect_spec (ℓ γ β Lw K : ℕ) (inputs : ℕ → List (List Bool)) (S : ℕ → ℕ)
    (hLw : 0 < Lw)
    (hLen : ∀ k < K, AllLen ℓ (inputs k))
    (hDec : ∀ k < K, (vsum (inputs k) % 2 ^ ℓ) / 2 ^ γ = S k)
    (hY : ∑ k ∈ range K, 2 ^ (β * k) * S k < 2 ^ Lw) :
    (decCircDirect ℓ γ β Lw K inputs).toNat = (∑ k ∈ range K, 2 ^ (β * k) * S k) / 2 ^ (Lw - 1) := by
  have hbits : ∀ k < K, bval (limbBits ℓ γ (inputs k)) = S k := by
    intro k hk
    rw [limbBits, bval_drop, (addMany_spec ℓ (inputs k) (hLen k hk)).1, hDec k hk]
  have hterm : ∀ k < K, 2 ^ (β * k) * S k < 2 ^ Lw := by
    intro k hk
    exact lt_of_le_of_lt (Finset.single_le_sum (f := fun k => 2 ^ (β * k) * S k)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk)) hY
  have hall : AllLen Lw ((List.range K).map
      (fun k => place Lw (β * k) (limbBits ℓ γ (inputs k)))) := by
    intro o ho
    simp only [List.mem_map] at ho
    obtain ⟨k, _, rfl⟩ := ho
    exact (place_spec _ _ _).2
  obtain ⟨hv, hl⟩ := addMany_spec Lw _ hall
  unfold decCircDirect
  rw [topBit_spec Lw _ hLw hl, hv, vsum_map_place ℓ γ β Lw inputs S K hbits hterm,
    Nat.mod_eq_of_lt hY]

/-- **Corollary (decision).** With the public shift folded in, i.e. `Σ_k 2^(βk) S_k = W + 2^L' − τ`
where `Lw = L' + 1`, `W < 2^L'` and `τ ≤ 2^L'`, the circuit outputs exactly `[τ ≤ W]`. -/
theorem decCircDirect_decision (ℓ γ β L' K : ℕ) (inputs : ℕ → List (List Bool)) (S : ℕ → ℕ)
    (W τ : ℕ) (hW : W < 2 ^ L') (hτ : τ ≤ 2 ^ L')
    (hLen : ∀ k < K, AllLen ℓ (inputs k))
    (hDec : ∀ k < K, (vsum (inputs k) % 2 ^ ℓ) / 2 ^ γ = S k)
    (hsum : ∑ k ∈ range K, 2 ^ (β * k) * S k = W + 2 ^ L' - τ) :
    decCircDirect ℓ γ β (L' + 1) K inputs = decide (τ ≤ W) := by
  have hY : ∑ k ∈ range K, 2 ^ (β * k) * S k < 2 ^ (L' + 1) := by
    rw [hsum, pow_succ]; omega
  have h := decCircDirect_spec ℓ γ β (L' + 1) K inputs S (by omega) hLen hDec hY
  rw [hsum, show L' + 1 - 1 = L' by omega, shifted_topbit hW hτ] at h
  by_cases hc : τ ≤ W
  · simp only [hc, ite_true] at h; simp [hc]; cases hb : decCircDirect ℓ γ β (L' + 1) K inputs
    · simp [hb] at h
    · rfl
  · simp only [hc, ite_false] at h; simp [hc]; cases hb : decCircDirect ℓ γ β (L' + 1) K inputs
    · rfl
    · simp [hb] at h

/-- Plaintext limbs with the public shift: if `S_k = T_k + c_k` where `Σ 2^(βk) T_k = W` (true
limb sums) and `Σ 2^(βk) c_k = C` (public digits of `C = 2^L' − τ`), then
`Σ 2^(βk) S_k = W + C`. -/
theorem shift_limbs (β K : ℕ) (T c : ℕ → ℕ) (W C : ℕ)
    (hT : ∑ k ∈ range K, 2 ^ (β * k) * T k = W) (hc : ∑ k ∈ range K, 2 ^ (β * k) * c k = C) :
    ∑ k ∈ range K, 2 ^ (β * k) * (T k + c k) = W + C := by
  rw [← hT, ← hc, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun k _ => by ring)

end PQWOV
