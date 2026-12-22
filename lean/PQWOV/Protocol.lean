/-
PQ-WOV Lean formalization — Level 3: protocol correctness (accepted-result correctness, S2)
and the value/uniqueness part of ballot validity (S1).

Spec mapping: spec/pq-wov-spec.md §4.5 (`DecCirc`), §5 (PublicVerify), Theorem T-ARC.

What is *assumed* (explicit hypotheses, each corresponding to a named cryptographic property
in the spec, NOT proved here):
* `hBallot`  — knowledge soundness of the ballot NIZK (PO-ZK-B): accepted ballots have witnesses
               with legal votes and limb-decomposed registered weights;
* `hNoise`   — knowledge soundness of the ballot NIZK for the encryption relation (bounded noise)
               together with the ring identities of `Phase.lean` and the norm bound PO-NORM;
* `hShares`  — knowledge soundness of the trustees' rounded-share proofs (PO-ZK-T), i.e. the MPC
               inputs are the correctly rounded phase shares under the committed key shares;
* `hOut`     — soundness / public verifiability of the decision MPC transcript (PO-DMPC):
               the published bit is the output of `decCirc` on those inputs.
Everything else (arithmetic, rounding, circuit, aggregation) is proved.
-/
import Mathlib
import PQWOV.Semantics
import PQWOV.Rounding
import PQWOV.Circuit

namespace PQWOV

open Finset Circ

/-! ## The decision circuit `DecCirc` -/

/-- Limb sum bits after removing the `γ` guard bits. -/
def limbBits (ℓ γ : ℕ) (ops : List (List Bool)) : List Bool := (addMany ℓ ops).drop γ

/-- Full decision circuit: per-limb `a`-operand addition, guard-bit removal, placement at offset
`β k`, multi-operand recombination into an `Lw`-bit integer, comparison with public `τ`. -/
def decCirc (ℓ γ β Lw K τ : ℕ) (inputs : ℕ → List (List Bool)) : Bool :=
  geqPub (addMany Lw ((List.range K).map (fun k => place Lw (β * k) (limbBits ℓ γ (inputs k))))) τ

lemma vsum_map_place (ℓ γ β Lw : ℕ) (inputs : ℕ → List (List Bool)) (S : ℕ → ℕ) :
    ∀ K : ℕ, (∀ k < K, bval (limbBits ℓ γ (inputs k)) = S k) →
    (∀ k < K, 2 ^ (β * k) * S k < 2 ^ Lw) →
    vsum ((List.range K).map (fun k => place Lw (β * k) (limbBits ℓ γ (inputs k))))
      = ∑ k ∈ range K, 2 ^ (β * k) * S k
  | 0, _, _ => by simp [vsum]
  | K + 1, hS, hB => by
    rw [List.range_succ, List.map_append, Finset.sum_range_succ]
    have ih := vsum_map_place ℓ γ β Lw inputs S K (fun k hk => hS k (by omega))
      (fun k hk => hB k (by omega))
    simp only [vsum, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero] at ih ⊢
    rw [ih, (place_spec Lw (β * K) _).1, hS K (by omega), Nat.mod_eq_of_lt (hB K (by omega))]

/-- **Theorem T-CIRC (decision circuit correctness).** If every limb's operands have width `ℓ`
and decode (sum mod `2^ℓ`, drop `γ` bits) to `S k`, and the recombined tally fits in `Lw` bits,
then `decCirc` outputs exactly `[τ ≤ Σ_k 2^(βk) S_k]`. -/
theorem decCirc_correct (ℓ γ β Lw K τ : ℕ) (inputs : ℕ → List (List Bool)) (S : ℕ → ℕ)
    (hLen : ∀ k < K, AllLen ℓ (inputs k))
    (hDec : ∀ k < K, (vsum (inputs k) % 2 ^ ℓ) / 2 ^ γ = S k)
    (hW : ∑ k ∈ range K, 2 ^ (β * k) * S k < 2 ^ Lw) (hτ : τ < 2 ^ Lw) :
    decCirc ℓ γ β Lw K τ inputs = decide (τ ≤ ∑ k ∈ range K, 2 ^ (β * k) * S k) := by
  have hbits : ∀ k < K, bval (limbBits ℓ γ (inputs k)) = S k := by
    intro k hk
    rw [limbBits, bval_drop, (addMany_spec ℓ (inputs k) (hLen k hk)).1, hDec k hk]
  have hterm : ∀ k < K, 2 ^ (β * k) * S k < 2 ^ Lw := by
    intro k hk
    exact lt_of_le_of_lt (Finset.single_le_sum (f := fun k => 2 ^ (β * k) * S k)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk)) hW
  have hall : AllLen Lw ((List.range K).map
      (fun k => place Lw (β * k) (limbBits ℓ γ (inputs k)))) := by
    intro o ho
    simp only [List.mem_map] at ho
    obtain ⟨k, _, rfl⟩ := ho
    exact (place_spec _ _ _).2
  obtain ⟨hv, hl⟩ := addMany_spec Lw _ hall
  unfold decCirc
  rw [geqPub_spec _ τ (by rw [hl]; exact hτ), hv,
    vsum_map_place ℓ γ β Lw inputs S K hbits hterm, Nat.mod_eq_of_lt hW]

/-! ## From integer rounded shares to MPC input bits -/

/-- MPC input of a trustee: the `ℓ` low bits of its rounded share. -/
def inputBits (ℓ : ℕ) (h : ℤ) : List Bool := toBits ℓ (h % (2 ^ ℓ : ℕ)).toNat

lemma vsum_inputBits {ι : Type*} (ℓ : ℕ) (l : List ι) (h : ι → ℤ) :
    ((vsum (l.map (fun j => inputBits ℓ (h j))) % 2 ^ ℓ : ℕ) : ℤ)
      = ((l.map h).sum) % (2 ^ ℓ : ℕ) := by
  have hN : (0 : ℤ) < ((2 ^ ℓ : ℕ) : ℤ) := by positivity
  have key : ∀ l : List ι, ((vsum (l.map (fun j => inputBits ℓ (h j))) : ℕ) : ℤ)
      = (l.map (fun j => h j % (2 ^ ℓ : ℕ))).sum := by
    intro l
    induction l with
    | nil => simp [vsum]
    | cons j l ih =>
      simp only [vsum, List.map_cons, List.sum_cons, Nat.cast_add] at ih ⊢
      rw [ih, inputBits, bval_toBits]
      have h0 : 0 ≤ h j % ((2 ^ ℓ : ℕ) : ℤ) := Int.emod_nonneg _ (by omega)
      have hlt : h j % ((2 ^ ℓ : ℕ) : ℤ) < ((2 ^ ℓ : ℕ) : ℤ) := Int.emod_lt_of_pos _ hN
      rw [Nat.mod_eq_of_lt (by omega), Int.toNat_of_nonneg h0]
  rw [Int.natCast_mod, key l]
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [Int.add_emod, Int.emod_emod, ih, ← Int.add_emod]

/-! ## S1 (uniqueness part): distinct nullifiers ⇒ distinct credentials -/

/-- If accepted nullifiers are pairwise distinct and the nullifier is an injective function of the
credential (collision resistance, modelled as injectivity on the used domain), then each
credential is used at most once. -/
theorem cred_injOn {ι C N : Type*} (s : Finset ι) (cred : ι → C) (Hn : C → N)
    (_hHn : Set.InjOn Hn (cred '' s)) (hdistinct : Set.InjOn (fun i => Hn (cred i)) s) :
    Set.InjOn cred s := by
  intro i hi j hj hij
  exact hdistinct hi hj (by simp [hij])

/-- No double counting: if credentials are used injectively and each accepted ballot's credential is
registered, the accepted weighted tally is bounded by the total registered weight. -/
theorem tally_le_registered {ι C : Type*} [DecidableEq C] (s : Finset ι) (reg : Finset C)
    (cred : ι → C) (wt : C → ℕ) (v : ι → ℕ) (hv : ∀ i ∈ s, LegalVote (v i))
    (hinj : Set.InjOn cred s) (hreg : ∀ i ∈ s, cred i ∈ reg) :
    tally s v (fun i => wt (cred i)) ≤ ∑ c ∈ reg, wt c := by
  unfold tally
  calc ∑ i ∈ s, v i * wt (cred i) ≤ ∑ i ∈ s, wt (cred i) := by
        apply Finset.sum_le_sum; intro i hi
        rcases hv i hi with h | h <;> simp [h]
    _ = ∑ c ∈ s.image cred, wt c := (Finset.sum_image (fun i hi j hj h => hinj hi hj h)).symm
    _ ≤ ∑ c ∈ reg, wt c := Finset.sum_le_sum_of_subset (by
        intro c hc; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc; exact hreg i hi)

/-- Sum over a list equals the sum over its positions. -/
lemma list_map_sum_eq_range (T : List ℕ) (f : ℕ → ℤ) :
    (T.map f).sum = ∑ idx ∈ Finset.range T.length, f (T.getD idx 0) := by
  induction T with
  | nil => simp
  | cons j T ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ', ih]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

/-! ## Theorem T-ARC: accepted-result correctness -/

/-- **Theorem T-ARC (accepted-result correctness, all trustees may be malicious).**

Board: accepted ballots `s` (exactly the sealed board after `BallotVerify`), voter `i` has vote
`v i`, credential `cred i`, registered weight `wt (cred i)` with radix-`2^β` limbs `wl i k`.
Trustees: list `T` (length `a`) with rounded shares `hsh j k` of limb `k`.
Parameters: `P = 2P'`, `G = 2G' = 2^γ`, `M = 2^ℓp`, `ℓ = ℓp + γ`, `q = P G M`.

If the cryptographic checks hold (hypotheses below), the published bit equals the true
weighted threshold decision over the exact accepted board. -/
theorem accepted_result_correct {ι : Type*}
    (s : Finset ι) (T : List ℕ) (v : ι → ℕ) (wl : ι → ℕ → ℕ)
    (φ : ℕ → ℕ → ℤ)        -- φ j k : phase share of trustee j for limb k (never published)
    (ν : ι → ℕ → ℤ)        -- ν i k : noise of ballot i in limb k
    (P' γ ℓp β Lw K τ : ℕ) (Bb : ℤ) (b : Bool)
    (hP' : 0 < P') (hγ : 0 < γ)
    -- S1 / ZK soundness of ballots: legal votes, limbs < 2^β
    (hBallot : ∀ i ∈ s, LegalVote (v i) ∧ ∀ k < K, wl i k < 2 ^ β)
    -- size conditions: no limb wrap, tally fits, threshold representable
    (hLimb : s.card * (2 ^ β - 1) < 2 ^ ℓp)
    (hWfit : tally s v (fun i => limbVal β K (wl i)) < 2 ^ Lw) (hτ : τ < 2 ^ Lw)
    -- encryption + aggregation + key-share relation (ZK soundness of ballots and of key setup):
    (hNoise : ∀ k < K, ((T.map (fun j => φ j k)).sum) ≡
        ((2 * P') * 2 ^ γ) * (limbSum s v wl k : ℤ) + (2 * P') * 2 ^ (γ - 1) + ∑ i ∈ s, ν i k
        [ZMOD ((2 * P') * 2 ^ γ) * 2 ^ ℓp])
    (hν : ∀ i ∈ s, ∀ k < K, |ν i k| ≤ Bb)
    -- correctness gap (parameter condition checked by SetupValid)
    (hgap : 2 * (s.card * Bb) + (T.length : ℤ) * (2 * P') < 2 ^ γ * (2 * P'))
    -- ZK soundness of trustee share proofs + public verifiability of the decision MPC
    (hOut : b = decCirc (ℓp + γ) γ β Lw K τ
        (fun k => T.map (fun j => inputBits (ℓp + γ) (roundShare P' (φ j k))))) :
    b = decision s v (fun i => limbVal β K (wl i)) τ := by
  -- per-limb exact recovery via T-RPS
  have hG' : (0 : ℤ) < 2 ^ (γ - 1) := by positivity
  have hG : (2 : ℤ) * 2 ^ (γ - 1) = 2 ^ γ := by
    rw [← pow_succ']; congr 1; omega
  have hrec : ∀ k < K, (vsum (T.map (fun j => inputBits (ℓp + γ) (roundShare P' (φ j k))))
      % 2 ^ (ℓp + γ)) / 2 ^ γ = limbSum s v wl k := by
    intro k hk
    have hSM : (limbSum s v wl k : ℤ) < (2 : ℤ) ^ ℓp := by
      have := limbSum_le s v wl β k (fun i hi => (hBallot i hi).1)
        (fun i hi => (hBallot i hi).2 k hk)
      exact_mod_cast (lt_of_le_of_lt this hLimb)
    have hsumν : |∑ i ∈ s, ν i k| ≤ s.card * Bb := by
      calc |∑ i ∈ s, ν i k| ≤ ∑ i ∈ s, |ν i k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ s, Bb := Finset.sum_le_sum (fun i hi => hν i hi k hk)
        _ = s.card * Bb := by simp
    -- apply T-RPS to the trustee list (as a Finset over list positions)
    have hR := rps_exact (Finset.range T.length) (fun idx => φ (T.getD idx 0) k)
      (P' : ℤ) (2 ^ (γ - 1)) (2 ^ ℓp) (limbSum s v wl k) (∑ i ∈ s, ν i k) (s.card * Bb)
      (by exact_mod_cast hP') hG' (by positivity) hSM hsumν
      (by rw [Finset.card_range, hG]; exact hgap)
      (by
        rw [← list_map_sum_eq_range T (fun j => φ j k), hG]
        simpa [mul_assoc] using hNoise k hk)
    unfold decodeRounded at hR
    rw [hG] at hR
    -- relate integer decoding to the bit-level decoding
    have hv := vsum_inputBits (ℓp + γ) T (fun j => roundShare P' (φ j k))
    have hsum : (T.map (fun j => roundShare P' (φ j k))).sum
        = ∑ idx ∈ Finset.range T.length, roundShare P' (φ (T.getD idx 0) k) :=
      list_map_sum_eq_range T (fun j => roundShare P' (φ j k))
    rw [hsum] at hv
    have hpow : ((2 : ℤ) ^ γ * 2 ^ ℓp) = ((2 ^ (ℓp + γ) : ℕ) : ℤ) := by
      push_cast; ring
    rw [hpow, ← hv] at hR
    have : (((vsum (T.map (fun j => inputBits (ℓp + γ) (roundShare P' (φ j k)))) % 2 ^ (ℓp + γ))
        / 2 ^ γ : ℕ) : ℤ) = limbSum s v wl k := by
      rw [Int.natCast_div]; push_cast at hR ⊢; exact hR
    exact_mod_cast this
  have hTL := tally_limbs s v wl β K
  simp only [limbVal] at hTL hWfit
  rw [hOut, decCirc_correct (ℓp + γ) γ β Lw K τ _ (limbSum s v wl)
    (fun k _ o ho => by
      simp only [List.mem_map] at ho; obtain ⟨j, _, rfl⟩ := ho; simp [inputBits])
    hrec (by rw [← hTL]; exact hWfit) hτ]
  simp only [decision, limbVal, hTL]

end PQWOV
