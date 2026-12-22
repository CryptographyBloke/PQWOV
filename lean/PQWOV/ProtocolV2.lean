/-
PQ-WOV Lean formalization — T002: Theorem T-ARC-2 (accepted-result correctness of Π_PA-DtD v0.2).

Spec: spec/pq-wov-spec.md §11 (Π_PA-DtD), §11.4 (R_share = R_key ∧ R_phase ∧ R_round),
§11.5 (R_mpc); prototype: prototype/src/pa.rs (`build_witness`, `TrusteeStatement`,
`verify_transcript`).

Differences to T-ARC (Protocol.lean, T001):
* plaintext modulus no longer a power of two times the guard: ciphertext modulus `q` is an
  arbitrary positive integer (Goldilocks prime in the prototype), messages encoded by rounding
  `round(q·x/M)` (`hEnc`), shift digits encoded as `round(q(2c+1)/(2M))` (`hOff`);
* rounding by the relaxed integer relation `R_round : 2^ℓ φ + c0 = q h' + ρ, 0 ≤ ρ < R`
  (`hRound`) — exactly the relation proved by each trustee in Ligero; the MPC input is
  `h' mod 2^ℓ` (`inputBits`);
* threshold folded into the aggregate (public shift `C = 2^{L'} − τ`, `hShift`), decision circuit
  `decCircDirect` = most significant bit, no comparator;
* the noise/encoding residuals are combined explicitly (`encStar`, `hB`).

Hypotheses = named cryptographic properties (NOT proved here):
* `hBallot`, `hEnc`, `hν`   — knowledge soundness of the ballot proof (validity, encoding, norm
                               bounds; the norm bound itself is `RingLink.ballot_noise_bound`);
* `hLink`                    — R_key ∧ R_phase (trustee proofs) pushed through the ring identities:
                               this is exactly `RingLink.coeff_congr_link` (PO-LINK) applied to the
                               committed key shares;
* `hRound`                   — R_round (trustee proofs, Ligero knowledge soundness);
* `hOut`                     — R_mpc + sacrifice soundness + Beaver correctness + arithmetic
                               bridge (`MPC.lean`, `PQWOVProb/MPCProb.lean`): the published bit is
                               the output of `decCircDirect` on the committed inputs.
Everything else (encoding errors, rounding slack, gap, limb recombination, threshold) is proved.
-/
import Mathlib
import PQWOV.Protocol
import PQWOV.RoundingGeneral
import PQWOV.Direct
import PQWOV.RingLink

namespace PQWOV

open Finset Circ

/-- Ideal rounded encoding of the centred message `(2S+1)/2`: `⌊(q(2S+1) + M)/(2M)⌋`. -/
def encStar (q M S : ℤ) : ℤ := (q * (2 * S + 1) + M) / (2 * M)

lemma encStar_spec (q M S : ℤ) (hM : 0 < M) :
    |2 * M * encStar q M S - q * (2 * S + 1)| ≤ M := by
  unfold encStar
  have h2M : (0 : ℤ) < 2 * M := by linarith
  have hdm := Int.emod_add_mul_ediv (q * (2 * S + 1) + M) (2 * M)
  have hr0 := Int.emod_nonneg (q * (2 * S + 1) + M) (ne_of_gt h2M)
  have hr1 := Int.emod_lt_of_pos (q * (2 * S + 1) + M) h2M
  rw [abs_le]
  constructor <;> linarith

/-- **Theorem T-ARC-2 (accepted-result correctness of Π_PA-DtD; all trustees may be corrupt).**
If every check of the public verifier passed (hypotheses), the published bit is the exact
weighted threshold decision over the accepted board. -/
theorem accepted_result_correct_v2 {ι : Type*}
    (s : Finset ι) (T : List ℕ) (v : ι → ℕ) (wl : ι → ℕ → ℕ)
    (encB ν : ι → ℕ → ℤ) (off : ℕ → ℤ) (c : ℕ → ℕ)
    (φ hp ρ : ℕ → ℕ → ℤ)
    (q R c0 D Bb B : ℤ) (γ ℓp β L' K τ : ℕ) (b : Bool)
    (hq : 0 < q) (hγ : 0 < γ)
    -- ballot proof (validity, encoding, noise)
    (hBallot : ∀ i ∈ s, LegalVote (v i) ∧ ∀ k < K, wl i k < 2 ^ β)
    (hEnc : ∀ i ∈ s, ∀ k < K,
      |2 * 2 ^ ℓp * encB i k - 2 * q * ((v i * wl i k : ℕ) : ℤ)| ≤ 2 ^ ℓp)
    (hν : ∀ i ∈ s, ∀ k < K, |ν i k| ≤ Bb)
    -- public threshold shift `C = 2^{L'} − τ` in radix-`2^β` digits, rounded encodings
    (hShift : ∑ k ∈ range K, 2 ^ (β * k) * c k = 2 ^ L' - τ)
    (hOff : ∀ k < K, |2 * 2 ^ ℓp * off k - q * (2 * (c k : ℤ) + 1)| ≤ 2 ^ ℓp)
    -- PO-LINK ∘ (R_key ∧ R_phase): coefficient congruence of the (never published) phase shares
    (hLink : ∀ k < K, (T.map (fun j => φ j k)).sum
      ≡ ∑ i ∈ s, encB i k + off k + ∑ i ∈ s, ν i k [ZMOD q])
    -- R_round (trustee proofs)
    (hRound : ∀ j ∈ T, ∀ k < K,
      2 ^ (ℓp + γ) * φ j k + c0 = q * hp j k + ρ j k ∧ 0 ≤ ρ j k ∧ ρ j k < R)
    (hc0 : 0 ≤ c0) (hc0R : c0 < R) (hD : max c0 (R - 1 - c0) ≤ D)
    -- parameter conditions checked by SetupValid
    (hB : 2 * ((s.card : ℤ) * Bb) + s.card + 2 ≤ 2 * B)
    (hgap : 2 ^ (γ - 1) * 2 ^ ℓp * (2 * B + 1) + (T.length : ℤ) * D < q * 2 ^ (γ - 1))
    (hLimb : ∀ k < K, s.card * (2 ^ β - 1) + c k < 2 ^ ℓp)
    (hWfit : tally s v (fun i => limbVal β K (wl i)) < 2 ^ L') (hτ : τ ≤ 2 ^ L')
    -- R_mpc ∧ sacrifice ∧ Beaver ∧ arithmetic bridge
    (hOut : b = decCircDirect (ℓp + γ) γ β (L' + 1) K
        (fun k => T.map (fun j => inputBits (ℓp + γ) (hp j k)))) :
    b = decision s v (fun i => limbVal β K (wl i)) τ := by
  have hM : (0 : ℤ) < 2 ^ ℓp := by positivity
  have hG' : (0 : ℤ) < 2 ^ (γ - 1) := by positivity
  have hG : (2 : ℤ) * 2 ^ (γ - 1) = 2 ^ γ := by
    rw [← pow_succ']; congr 1; omega
  have hL : (2 : ℤ) ^ (ℓp + γ) = 2 * 2 ^ (γ - 1) * 2 ^ ℓp := by
    rw [hG, pow_add]; ring
  have hrec : ∀ k < K, (vsum (T.map (fun j => inputBits (ℓp + γ) (hp j k)))
      % 2 ^ (ℓp + γ)) / 2 ^ γ = limbSum s v wl k + c k := by
    intro k hk
    set S' : ℤ := ((limbSum s v wl k + c k : ℕ) : ℤ) with hS'
    set encT : ℤ := ∑ i ∈ s, encB i k + off k with hencT
    -- encoding error of the aggregate (n ballots + public shift)
    have hEncT : |2 * 2 ^ ℓp * encT - q * (2 * S' + 1)| ≤ ((s.card : ℤ) + 1) * 2 ^ ℓp := by
      have h := encoding_error s (fun i => encB i k) (fun i => ((v i * wl i k : ℕ) : ℤ))
        (off k) (c k) q (2 ^ ℓp) (fun i hi => hEnc i hi k hk) (hOff k hk)
      have hx : ∑ i ∈ s, ((v i * wl i k : ℕ) : ℤ) + (c k : ℤ) = S' := by
        simp only [hS', limbSum]; push_cast; ring
      rw [hx] at h
      exact h
    set es : ℤ := encStar q (2 ^ ℓp) S' with hes_def
    have hes := encStar_spec q (2 ^ ℓp) S' hM
    set e' : ℤ := ∑ i ∈ s, ν i k + (encT - es) with he'_def
    have hsumν : |∑ i ∈ s, ν i k| ≤ s.card * Bb :=
      agg_noise_bound s (fun i => ν i k) Bb (fun i hi => hν i hi k hk)
    have hdiff : 2 * |encT - es| ≤ (s.card : ℤ) + 2 := by
      have h1 : |2 * 2 ^ ℓp * (encT - es)| ≤ ((s.card : ℤ) + 2) * 2 ^ ℓp := by
        have hsplit : 2 * 2 ^ ℓp * (encT - es)
            = (2 * 2 ^ ℓp * encT - q * (2 * S' + 1)) - (2 * 2 ^ ℓp * es - q * (2 * S' + 1)) := by
          ring
        rw [hsplit]
        calc _ ≤ |2 * 2 ^ ℓp * encT - q * (2 * S' + 1)| + |2 * 2 ^ ℓp * es - q * (2 * S' + 1)| :=
              abs_sub _ _
          _ ≤ ((s.card : ℤ) + 1) * 2 ^ ℓp + 2 ^ ℓp := add_le_add hEncT hes
          _ = ((s.card : ℤ) + 2) * 2 ^ ℓp := by ring
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2), abs_of_pos hM] at h1
      have h2 : (2 * |encT - es|) * 2 ^ ℓp ≤ ((s.card : ℤ) + 2) * 2 ^ ℓp := by linarith
      exact le_of_mul_le_mul_right h2 hM
    have he' : |e'| ≤ B := by
      have h1 : |e'| ≤ |∑ i ∈ s, ν i k| + |encT - es| := abs_add_le _ _
      have h2 : 2 * |e'| ≤ 2 * B := by linarith
      linarith
    have hcong : (T.map (fun j => φ j k)).sum ≡ es + e' [ZMOD q] := by
      have h := hLink k hk
      have heq : ∑ i ∈ s, encB i k + off k + ∑ i ∈ s, ν i k = es + e' := by
        simp only [he'_def, hencT]; ring
      rwa [heq] at h
    -- rounding slack from R_round
    have hround : ∀ idx ∈ Finset.range T.length,
        |q * hp (T.getD idx 0) k - (2 * 2 ^ (γ - 1) * 2 ^ ℓp) * φ (T.getD idx 0) k| ≤ D := by
      intro idx hidx
      have hmem : T.getD idx 0 ∈ T := by
        rw [List.getD_eq_getElem _ _ (Finset.mem_range.mp hidx)]
        exact List.getElem_mem _
      obtain ⟨hrel, hρ0, hρR⟩ := hRound _ hmem k hk
      have h := round_slack (2 ^ (ℓp + γ)) (φ (T.getD idx 0) k) c0 q (hp (T.getD idx 0) k)
        (ρ (T.getD idx 0) k) R hrel hρ0 hρR hc0 hc0R
      rw [← hL]
      exact le_trans h hD
    have hS0 : 0 ≤ S' := by positivity
    have hSM : S' < 2 ^ ℓp := by
      have hle := limbSum_le s v wl β k (fun i hi => (hBallot i hi).1)
        (fun i hi => (hBallot i hi).2 k hk)
      have h : limbSum s v wl k + c k < 2 ^ ℓp := by have := hLimb k hk; omega
      simp only [hS']
      exact_mod_cast h
    have hR := rps_general (Finset.range T.length) (fun idx => φ (T.getD idx 0) k)
      (fun idx => hp (T.getD idx 0) k) q (2 ^ (γ - 1)) (2 ^ ℓp) S' es e' B D hq hG' hS0 hSM
      hround (by rw [← list_map_sum_eq_range T (fun j => φ j k)]; exact hcong)
      hes he' (by rw [Finset.card_range]; exact hgap)
    -- from the integer decoding to the bit-level decoding of the MPC inputs
    have hv := vsum_inputBits (ℓp + γ) T (fun j => hp j k)
    rw [list_map_sum_eq_range T (fun j => hp j k)] at hv
    rw [← hL, hG] at hR
    have hpow : ((2 ^ (ℓp + γ) : ℕ) : ℤ) = (2 : ℤ) ^ (ℓp + γ) := by push_cast; ring
    rw [hpow] at hv
    rw [← hv] at hR
    have hfin : (((vsum (T.map (fun j => inputBits (ℓp + γ) (hp j k))) % 2 ^ (ℓp + γ))
        / 2 ^ γ : ℕ) : ℤ) = S' := by
      rw [Int.natCast_div]; push_cast at hR ⊢; exact hR
    rw [hS'] at hfin
    exact_mod_cast hfin
  -- limb recombination with the public shift
  have hTL := tally_limbs s v wl β K
  have hY : ∑ k ∈ range K, 2 ^ (β * k) * (limbSum s v wl k + c k)
      = tally s v (fun i => limbVal β K (wl i)) + 2 ^ L' - τ := by
    have h := shift_limbs β K (limbSum s v wl) c (tally s v (fun i => limbVal β K (wl i)))
      (2 ^ L' - τ) (by rw [hTL]; rfl) hShift
    rw [h]
    omega
  rw [hOut, decCircDirect_decision (ℓp + γ) γ β L' K _ (fun k => limbSum s v wl k + c k)
    (tally s v (fun i => limbVal β K (wl i))) τ hWfit hτ
    (fun k _ o ho => by
      simp only [List.mem_map] at ho
      obtain ⟨j, _, rfl⟩ := ho
      simp [inputBits])
    hrec hY]
  rfl

end PQWOV
