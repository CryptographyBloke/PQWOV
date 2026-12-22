/-
PQ-WOV Lean formalization — Level 2: Rounded Phase Sharing (RPS).

Spec mapping: spec/pq-wov-spec.md §4.4 (algorithm `RoundShare`) and Theorem T-RPS.

Setting (abstracted from (R)LWE decryption, one plaintext coefficient):
* ciphertext modulus `q = P * G * M`, plaintext modulus `M`, scale `Δ = P * G`;
* the (public) aggregate ciphertext has phase `φ ≡ Δ S + Δ/2 + e (mod q)` with message `S ∈ [0, M)`
  and noise `|e| ≤ B` (the `Δ/2` offset is added publicly during `Evaluate`);
* trustee `j` holds an additive share `φ_j` of the phase (`Σ_j φ_j ≡ φ mod q`), obtained locally
  from its key share — it is *never published*;
* trustee `j` locally rounds: `h_j = ⌊(φ_j + P/2) / P⌋`.

Theorem `rps_exact`: if `2B + a P < G P` then `((Σ_j h_j) mod (G M)) / G = S` exactly.
So the `a` small rounded shares (`log₂(G M)` bits each) determine the plaintext exactly, with
no noise flooding and no decryption ever being published.  `P = 2^r`, `G = 2^γ`, `M = 2^ℓp`
in the instantiation; the theorem holds for any positive even `P`, `G`.
-/
import Mathlib

namespace PQWOV

open Finset

/-- Local rounding of a phase share: `⌊(φ + P') / (2 P')⌋` (round-to-nearest by `P = 2P'`). -/
def roundShare (P' : ℤ) (φ : ℤ) : ℤ := (φ + P') / (2 * P')

/-- Decoding inside the decision MPC: `((Σ h) mod (G M)) / G` with `G = 2 G'`. -/
def decodeRounded (G' M : ℤ) (H : ℤ) : ℤ := (H % (2 * G' * M)) / (2 * G')

/-- Core algebraic lemma: an integer `T` with `-G' < T < G'` (scaled by `P > 0`). -/
private lemma bound_of_scaled {P G' T ε : ℤ} (hP : 0 < P) (hT : P * T = ε)
    (hlo : -(P * G') < ε) (hhi : ε < P * G') : -G' < T ∧ T < G' := by
  constructor
  · by_contra h
    push Not at h
    have : P * T ≤ P * (-G') := mul_le_mul_of_nonneg_left h hP.le
    linarith
  · by_contra h
    push Not at h
    have : P * G' ≤ P * T := mul_le_mul_of_nonneg_left h hP.le
    linarith

/-- **Theorem T-RPS (rounded phase-share exactness).**
Let `P = 2P'`, `G = 2G'` with `P', G' > 0`, plaintext modulus `M > 0`, `q = P G M`.
Let `a` trustees hold integers `φ j` whose sum is congruent mod `q` to `P G S + P G' + e`
with `0 ≤ S < M` and `|e| ≤ B`. If `2B + a·P < G·P`, then decoding the sum of the
locally rounded shares returns exactly `S`. -/
theorem rps_exact {ι : Type*} (s : Finset ι) (φ : ι → ℤ) (P' G' M S e B : ℤ)
    (hP' : 0 < P') (hG' : 0 < G') (hS0 : 0 ≤ S) (hSM : S < M)
    (he : |e| ≤ B)
    (hgap : 2 * B + (s.card : ℤ) * (2 * P') < (2 * G') * (2 * P'))
    (hsum : (∑ j ∈ s, φ j) ≡ (2 * P') * (2 * G') * S + (2 * P') * G' + e
      [ZMOD (2 * P') * (2 * G') * M]) :
    decodeRounded G' M (∑ j ∈ s, roundShare P' (φ j)) = S := by
  set P := 2 * P' with hPdef
  set G := 2 * G' with hGdef
  have hP : 0 < P := by omega
  have hG : 0 < G := by omega
  -- write the congruence as an exact equation with an integer multiple `m` of `q`
  obtain ⟨m, hm⟩ := (Int.ModEq.dvd hsum.symm)
  -- hm : Σ φ - (P G S + P G' + e) = P G M * m
  -- per-share Euclidean division: φ_j + P' = P * h_j + ρ_j, 0 ≤ ρ_j < P
  set ρ : ι → ℤ := fun j => (φ j + P') % P with hρ
  have hdiv : ∀ j, φ j + P' = P * roundShare P' (φ j) + ρ j := by
    intro j
    simp only [roundShare, hρ, ← hPdef]
    rw [Int.emod_def]; ring
  have hρ0 : ∀ j, 0 ≤ ρ j := fun j => Int.emod_nonneg _ (by omega)
  have hρP : ∀ j, ρ j ≤ P - 1 := fun j => by
    have := Int.emod_lt_of_pos (φ j + P') hP; simp only [hρ]; omega
  set H := ∑ j ∈ s, roundShare P' (φ j) with hH
  set R := ∑ j ∈ s, ρ j with hR
  have hR0 : 0 ≤ R := Finset.sum_nonneg (fun j _ => hρ0 j)
  have hRle : R ≤ (s.card : ℤ) * (P - 1) := by
    have := Finset.sum_le_card_nsmul s ρ (P - 1) (fun j _ => hρP j)
    simpa [hR, nsmul_eq_mul] using this
  -- summing the per-share identities
  have hsumdiv : (∑ j ∈ s, φ j) + (s.card : ℤ) * P' = P * H + R := by
    rw [hH, hR, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [show (s.card : ℤ) * P' = ∑ _j ∈ s, P' by simp]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => hdiv j)
  -- define the scaled error ε and the integer T = H - G S - G' - G M m
  set T := H - G * S - G' - G * M * m with hT
  set ε := e + (s.card : ℤ) * P' - R with hε
  have hPT : P * T = ε := by
    have h1 : (∑ j ∈ s, φ j) = P * G * S + P * G' + e + P * G * M * m := by linarith
    rw [hT, hε]
    have : P * H = (∑ j ∈ s, φ j) + (s.card : ℤ) * P' - R := by linarith
    rw [mul_sub, mul_sub, mul_sub, this, h1]; ring
  have heabs := abs_le.mp he
  have hεhi : ε < P * G' := by
    have : 2 * ε < 2 * (P * G') := by
      rw [hε]; nlinarith [heabs.2, hR0]
    linarith
  have hεlo : -(P * G') < ε := by
    have : -(2 * (P * G')) < 2 * ε := by
      rw [hε]; nlinarith [heabs.1, hRle]
    linarith
  obtain ⟨hTlo, hThi⟩ := bound_of_scaled hP hPT hεlo hεhi
  -- H = G S + (G' + T) + (G M) m with 0 ≤ G' + T < G
  have hHeq : H = (G * S + (G' + T)) + (G * M) * m := by rw [hT]; ring
  have hlow0 : 0 ≤ G * S + (G' + T) := by nlinarith
  have hlowlt : G * S + (G' + T) < G * M := by
    have : G * S ≤ G * (M - 1) := mul_le_mul_of_nonneg_left (by omega) hG.le
    nlinarith
  unfold decodeRounded
  rw [hHeq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hlow0 hlowlt]
  rw [show G * S + (G' + T) = (G' + T) + G * S by ring, Int.add_mul_ediv_left _ _ (by omega)]
  rw [Int.ediv_eq_zero_of_lt (by omega) (by omega)]
  ring

/-- Corollary (decision from a single shifted limb): if the encrypted value is
`D = W + 2^L - τ` with `M = 2^(L+1)`, the MPC obtains `D` exactly and the decision is
`D / 2^L`. Stated with `S = D`. -/
theorem rps_decision {ι : Type*} (s : Finset ι) (φ : ι → ℤ) (P' G' e B : ℤ) (W τ L : ℕ)
    (hP' : 0 < P') (hG' : 0 < G') (hW : W < 2 ^ L) (hτ : τ ≤ 2 ^ L) (he : |e| ≤ B)
    (hgap : 2 * B + (s.card : ℤ) * (2 * P') < (2 * G') * (2 * P'))
    (hsum : (∑ j ∈ s, φ j) ≡ (2 * P') * (2 * G') * ((W + 2 ^ L - τ : ℕ) : ℤ) + (2 * P') * G' + e
      [ZMOD (2 * P') * (2 * G') * (2 ^ (L + 1) : ℕ)]) :
    (decodeRounded G' (2 ^ (L + 1) : ℕ) (∑ j ∈ s, roundShare P' (φ j))).toNat / 2 ^ L
      = if τ ≤ W then 1 else 0 := by
  have hD : ((W + 2 ^ L - τ : ℕ) : ℤ) < ((2 ^ (L + 1) : ℕ) : ℤ) := by
    have := shifted_lt' hW hτ; exact_mod_cast this
  rw [rps_exact s φ P' G' _ _ e B hP' hG' (by positivity) hD he hgap hsum]
  simp only [Int.toNat_natCast]
  exact shifted_topbit' hW hτ
where
  shifted_lt' {W τ L : ℕ} (hW : W < 2 ^ L) (hτ : τ ≤ 2 ^ L) : W + 2 ^ L - τ < 2 ^ (L + 1) := by
    rw [pow_succ]; omega
  shifted_topbit' {W τ L : ℕ} (hW : W < 2 ^ L) (hτ : τ ≤ 2 ^ L) :
      (W + 2 ^ L - τ) / 2 ^ L = if τ ≤ W then 1 else 0 := by
    split_ifs with h
    · exact Nat.div_eq_of_lt_le (by omega) (by omega)
    · exact Nat.div_eq_of_lt (by omega)

/-- Special case `a = 1`: ordinary (non-threshold) rounding decryption is correct. -/
theorem decrypt_exact (φ P' G' M S e B : ℤ) (hP' : 0 < P') (hG' : 0 < G') (hS0 : 0 ≤ S)
    (hSM : S < M) (he : |e| ≤ B) (hgap : 2 * B + 2 * P' < (2 * G') * (2 * P'))
    (hφ : φ ≡ (2 * P') * (2 * G') * S + (2 * P') * G' + e [ZMOD (2 * P') * (2 * G') * M]) :
    decodeRounded G' M (roundShare P' φ) = S := by
  have := rps_exact ({()} : Finset Unit) (fun _ => φ) P' G' M S e B hP' hG' hS0 hSM he
    (by simpa using hgap) (by simpa using hφ)
  simpa using this

end PQWOV
