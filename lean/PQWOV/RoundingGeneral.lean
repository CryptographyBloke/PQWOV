/-
PQ-WOV Lean formalization — v0.2: general-modulus rounded phase sharing (T-RPS-G) and the
direct-predicate corollary.

Spec mapping: spec/pq-wov-spec.md §10.3 (RoundShare-G), §10.4 (direct predicate), Theorem T-RPS-G.
Prototype: prototype/src/rlwe_p.rs (`round_share`, `encode_centered`), prototype/src/pa.rs (R_round).

Differences from T001's `rps_exact` (which needs q = P·G·M):
* any modulus `q > 0` (in particular the prime q = 2^64 - 2^32 + 1 used in v0.2);
* each trustee's share `h j` only has to be within slack `D` of the scaled phase share,
  `|q·h j − L·φ j| ≤ D` with `L = 2G'·M` — this is exactly what the relaxed relation R_round proves
  (`round_slack` below), so a malicious trustee holding a *valid* proof can deviate only inside D;
* the message is encoded with BFV-style rounding `|2M·enc − q(2S+1)| ≤ M` (no divisibility).
-/
import Mathlib
import PQWOV.Semantics

namespace PQWOV

open Finset

/-- If `L·φ + c = q·h + ρ` with `0 ≤ ρ < R` and `0 ≤ c < R`, then `|q·h − L·φ| ≤ max c (R − 1 − c)`.
This turns the relation proved in R_round (with `R = 2^64`, `c = (q−1)/2`) into a slack bound. -/
theorem round_slack (L φ c q h ρ R : ℤ) (hrel : L * φ + c = q * h + ρ) (hρ0 : 0 ≤ ρ) (hρR : ρ < R)
    (_hc0 : 0 ≤ c) (_hcR : c < R) : |q * h - L * φ| ≤ max c (R - 1 - c) := by
  rw [abs_le]
  constructor
  · have : q * h - L * φ = c - ρ := by linarith
    rw [this]
    have : -(max c (R - 1 - c)) ≤ -(R - 1 - c) := neg_le_neg (le_max_right _ _)
    linarith
  · have : q * h - L * φ = c - ρ := by linarith
    rw [this]
    have := le_max_left c (R - 1 - c)
    linarith

/-- **Theorem T-RPS-G.** General modulus, slack-tolerant rounded phase sharing.
Let `G = 2G'`, `L = G·M`. Trustee shares `φ j` sum (mod q) to `enc + e`, where `enc` is the
rounded centred encoding of `S ∈ [0, M)` and `|e| ≤ B`. If every MPC input `h j` satisfies
`|q·h j − L·φ j| ≤ D` and `G'·M·(2B+1) + a·D < q·G'`, then `((Σ h) mod L) / G = S`. -/
theorem rps_general {ι : Type*} (s : Finset ι) (φ h : ι → ℤ) (q G' M S enc e B D : ℤ)
    (hq : 0 < q) (hG' : 0 < G') (hS0 : 0 ≤ S) (hSM : S < M)
    (hround : ∀ j ∈ s, |q * h j - (2 * G' * M) * φ j| ≤ D)
    (hsum : (∑ j ∈ s, φ j) ≡ enc + e [ZMOD q])
    (henc : |2 * M * enc - q * (2 * S + 1)| ≤ M)
    (he : |e| ≤ B)
    (hgap : G' * M * (2 * B + 1) + (s.card : ℤ) * D < q * G') :
    ((∑ j ∈ s, h j) % (2 * G' * M)) / (2 * G') = S := by
  set L := 2 * G' * M with hL
  obtain ⟨m, hm⟩ := Int.ModEq.dvd hsum.symm
  -- hm : Σ φ - (enc + e) = q * m
  set δ : ι → ℤ := fun j => q * h j - L * φ j with hδ
  have hδb : ∀ j ∈ s, |δ j| ≤ D := hround
  have hsumδ : |∑ j ∈ s, δ j| ≤ (s.card : ℤ) * D := by
    calc |∑ j ∈ s, δ j| ≤ ∑ j ∈ s, |δ j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ s, D := Finset.sum_le_sum hδb
      _ = (s.card : ℤ) * D := by simp
  have hqh : q * (∑ j ∈ s, h j) = L * (∑ j ∈ s, φ j) + ∑ j ∈ s, δ j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by simp only [hδ]; ring)
  -- error terms
  set εenc := 2 * M * enc - q * (2 * S + 1) with hεenc
  set T := (∑ j ∈ s, h j) - G' * (2 * S + 1) - L * m with hT
  have hX : q * T = G' * εenc + L * e + ∑ j ∈ s, δ j := by
    have h1 : (∑ j ∈ s, φ j) = enc + e + q * m := by linarith
    have : q * T = q * (∑ j ∈ s, h j) - q * (G' * (2 * S + 1)) - q * (L * m) := by rw [hT]; ring
    rw [this, hqh, h1, hεenc, hL]; ring
  have hXb : |q * T| < q * G' := by
    rw [hX]
    have h1 : |G' * εenc| ≤ G' * M := by
      rw [abs_mul, abs_of_pos hG']; exact mul_le_mul_of_nonneg_left henc hG'.le
    have hM : 0 < M := by linarith
    have hLpos : 0 < L := by rw [hL]; positivity
    have h2 : |L * e| ≤ L * B := by
      rw [abs_mul, abs_of_pos hLpos]; exact mul_le_mul_of_nonneg_left he hLpos.le
    calc |G' * εenc + L * e + ∑ j ∈ s, δ j|
        ≤ |G' * εenc| + |L * e| + |∑ j ∈ s, δ j| := by
          have := abs_add_le (G' * εenc + L * e) (∑ j ∈ s, δ j)
          have := abs_add_le (G' * εenc) (L * e)
          linarith
      _ ≤ G' * M + L * B + (s.card : ℤ) * D := by linarith
      _ = G' * M * (2 * B + 1) + (s.card : ℤ) * D := by rw [hL]; ring
      _ < q * G' := hgap
  have hTb : -G' < T ∧ T < G' := by
    rw [abs_lt] at hXb
    constructor
    · by_contra hc; push Not at hc
      have : q * T ≤ q * (-G') := mul_le_mul_of_nonneg_left hc hq.le
      linarith
    · by_contra hc; push Not at hc
      have : q * G' ≤ q * T := mul_le_mul_of_nonneg_left hc hq.le
      linarith
  -- Σ h = 2G'·S + (G' + T) + L·m with 0 ≤ G' + T < 2G'
  have hH : (∑ j ∈ s, h j) = (2 * G' * S + (G' + T)) + L * m := by rw [hT]; ring
  have hlo : 0 ≤ 2 * G' * S + (G' + T) := by nlinarith
  have hhi : 2 * G' * S + (G' + T) < L := by
    have : 2 * G' * S ≤ 2 * G' * (M - 1) := by nlinarith
    rw [hL]; nlinarith
  rw [hH, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hlo hhi]
  rw [show 2 * G' * S + (G' + T) = (G' + T) + (2 * G') * S by ring,
    Int.add_mul_ediv_left _ _ (by omega)]
  rw [Int.ediv_eq_zero_of_lt (by omega) (by omega)]
  ring

/-- Residues only matter modulo `L`: replacing each `h j` by any `h' j ≡ h j (mod L)` (e.g. the
`ℓ` low bits fed to the MPC) does not change the decoded value. -/
theorem decode_congr {ι : Type*} (s : Finset ι) (h h' : ι → ℤ) (L : ℤ)
    (hc : ∀ j ∈ s, h' j ≡ h j [ZMOD L]) :
    (∑ j ∈ s, h' j) % L = (∑ j ∈ s, h j) % L := by
  have : (∑ j ∈ s, h' j) ≡ (∑ j ∈ s, h j) [ZMOD L] := Int.ModEq.sum (fun j hj => hc j hj)
  exact this

/-- **Direct predicate (single limb).** With `M = 2^(Lb+1)` and the encrypted plaintext
`S = W + 2^Lb − τ` (public shift folded into the ciphertext), the top bit of the decoded value is
exactly the threshold decision; in the MPC this is bit `ℓ−1` of `(Σ h) mod 2^ℓ`. -/
theorem direct_decision (W τ Lb : ℕ) (hW : W < 2 ^ Lb) (hτ : τ ≤ 2 ^ Lb) (S : ℤ)
    (hS : S = ((W + 2 ^ Lb - τ : ℕ) : ℤ)) :
    S.toNat / 2 ^ Lb = if τ ≤ W then 1 else 0 := by
  subst hS
  simp only [Int.toNat_natCast]
  exact shifted_topbit hW hτ

/-- Bit extraction from the scaled value: if `x % (G·2^(Lb+1))` decodes to `S` (i.e. `x % (G 2^(Lb+1)) / G = S`)
then `(x % (G·2^(Lb+1))) / (G·2^Lb) = S / 2^Lb` — the MPC only needs the top bit of the `ℓ`-bit sum. -/
theorem topbit_of_decode (v G S Lb : ℕ) (hG : 0 < G) (hdec : v / G = S) :
    v / (G * 2 ^ Lb) = S / 2 ^ Lb := by
  rw [← Nat.div_div_eq_div_mul, hdec]

end PQWOV
