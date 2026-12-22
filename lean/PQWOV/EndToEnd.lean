/-
PQ-WOV — T004: end-to-end accepted-result correctness (T-ARC-3) with fewer hypotheses matched
"by shape".

T-ARC-2 (`ProtocolV2.accepted_result_correct_v2`) takes six named hypotheses. Two of them are
discharged here from the relations the proofs actually certify:

* `hEnc` (rounded encoding of each limb) is derived from the ballot's integer rounding relation
  `q·x + 2^{ℓp−1} = 2^{ℓp}·enc + rem, 0 ≤ rem < 2^{ℓp}` (R_ballot, proven in the ballot proof with
  bits and 32-bit chunk equations; `Lifting.enc_bound_of_relation`);
* `hOut` is replaced by the statement about the ARITHMETIC circuit the MPC evaluates: the published
  ring element equals `decCircDirectA` on the bit embeddings of the committed rounded shares
  (`ArithLift.decCircDirectA_bit`), so the arithmetic-to-Boolean bridge is no longer assumed.

In addition, `ballot_phase_coord_bound` composes PO-LINK-MUL with PO-NORM for the noise of one
RLWE ballot phase coefficient (`hν` form): the R_q coordinate of e·u + e₁ + e₂·s is the reduction of
an integer of absolute value ≤ N·A·B_u + A₁ + N·A₂·B_s.

Remaining hypotheses (unchanged in meaning): `hBallot` (bits of v, w), `hLink` (R_key ∧ R_phase
through the ring identities), `hν`, `hRound` (R_round), parameter conditions, and the MPC
statement `hOutA` (Beaver correctness gate by gate on the implemented gate list = PO-ARITH-IMPL).
-/
import Mathlib
import PQWOV.ProtocolV2
import PQWOV.Lifting
import PQWOV.ArithLift
import PQWOV.LinkMul

namespace PQWOV

open Finset Circ

/-- **Theorem T-ARC-3.** -/
theorem accepted_result_correct_v3 {ι : Type*} {Rg : Type*} [CommRing Rg]
    (s : Finset ι) (T : List ℕ) (v : ι → ℕ) (wl : ι → ℕ → ℕ)
    (encB ν remB : ι → ℕ → ℤ) (off : ℕ → ℤ) (c : ℕ → ℕ)
    (φ hp ρ : ℕ → ℕ → ℤ)
    (q R c0 D Bb B : ℤ) (γ ℓp β L' K τ : ℕ) (out : Rg)
    (hq : 0 < q) (hγ : 0 < γ) (hℓp : 0 < ℓp)
    (hBallot : ∀ i ∈ s, LegalVote (v i) ∧ ∀ k < K, wl i k < 2 ^ β)
    -- R_ballot: integer rounding relation of every limb (q = p in the prototype)
    (hRel : ∀ i ∈ s, ∀ k < K,
      q * ((v i * wl i k : ℕ) : ℤ) + 2 ^ (ℓp - 1) = 2 ^ ℓp * encB i k + remB i k ∧
        0 ≤ remB i k ∧ remB i k < 2 ^ ℓp)
    (hν : ∀ i ∈ s, ∀ k < K, |ν i k| ≤ Bb)
    (hShift : ∑ k ∈ range K, 2 ^ (β * k) * c k = 2 ^ L' - τ)
    (hOff : ∀ k < K, |2 * 2 ^ ℓp * off k - q * (2 * (c k : ℤ) + 1)| ≤ 2 ^ ℓp)
    (hLink : ∀ k < K, (T.map (fun j => φ j k)).sum
      ≡ ∑ i ∈ s, encB i k + off k + ∑ i ∈ s, ν i k [ZMOD q])
    (hRound : ∀ j ∈ T, ∀ k < K,
      2 ^ (ℓp + γ) * φ j k + c0 = q * hp j k + ρ j k ∧ 0 ≤ ρ j k ∧ ρ j k < R)
    (hc0 : 0 ≤ c0) (hc0R : c0 < R) (hD : max c0 (R - 1 - c0) ≤ D)
    (hB : 2 * ((s.card : ℤ) * Bb) + s.card + 2 ≤ 2 * B)
    (hgap : 2 ^ (γ - 1) * 2 ^ ℓp * (2 * B + 1) + (T.length : ℤ) * D < q * 2 ^ (γ - 1))
    (hLimb : ∀ k < K, s.card * (2 ^ β - 1) + c k < 2 ^ ℓp)
    (hWfit : tally s v (fun i => limbVal β K (wl i)) < 2 ^ L') (hτ : τ ≤ 2 ^ L')
    -- the MPC computes the arithmetic decision circuit on the committed bits
    (hOutA : out = decCircDirectA (ℓp + γ) γ β (L' + 1) K
        (fun k => (T.map (fun j => inputBits (ℓp + γ) (hp j k))).map (List.map (bitR : Bool → Rg)))) :
    out = bitR (decision s v (fun i => limbVal β K (wl i)) τ) := by
  have h2 : (2 : ℤ) * 2 ^ (ℓp - 1) = 2 ^ ℓp := by
    rw [← pow_succ']; congr 1; omega
  have hEnc : ∀ i ∈ s, ∀ k < K,
      |2 * 2 ^ ℓp * encB i k - 2 * q * ((v i * wl i k : ℕ) : ℤ)| ≤ 2 ^ ℓp := by
    intro i hi k hk
    obtain ⟨hrel, h0, h1⟩ := hRel i hi k hk
    have hb := Lifting.enc_bound_of_relation q ((v i * wl i k : ℕ) : ℤ) (2 ^ (ℓp - 1)) (encB i k)
      (remB i k) (by rw [h2]; exact hrel) h0 (by rw [h2]; exact h1)
    rw [h2] at hb
    exact hb
  have hdec := accepted_result_correct_v2 s T v wl encB ν off c φ hp ρ q R c0 D Bb B γ ℓp β L' K τ
    (decCircDirect (ℓp + γ) γ β (L' + 1) K (fun k => T.map (fun j => inputBits (ℓp + γ) (hp j k))))
    hq hγ hBallot hEnc hν hShift hOff hLink hRound hc0 hc0R hD hB hgap hLimb hWfit hτ rfl
  rw [hOutA, decCircDirectA_bit, hdec]

/-- In a nontrivial ring the published element determines the decision: `out = 1 ↔ decision`. -/
theorem accepted_result_correct_v3_iff {Rg : Type*} [CommRing Rg] [Nontrivial Rg] (out : Rg)
    (d : Bool) (h : out = bitR d) : (out = 1 ↔ d = true) := by
  subst h
  cases d <;> simp [bitR]

/-- PO-LINK-MUL ∘ PO-NORM for one ballot phase coefficient: the R_q coordinate of
`e·u + e₁ + e₂·s` (short coefficient vectors) is the reduction mod q of an integer of absolute value
at most `N·A·Bu + A₁ + N·A₂·Bs` (the form of `hν`). -/
theorem ballot_phase_coord_bound (q N : ℕ) [Fact (1 < q)] (hN : 0 < N)
    (e u e1 e2 s : ℕ → ℤ) (A Bu A1 A2 Bs : ℤ)
    (he : ∀ i < N, |e i| ≤ A) (hu : ∀ i < N, |u i| ≤ Bu) (he1 : ∀ i < N, |e1 i| ≤ A1)
    (he2 : ∀ i < N, |e2 i| ≤ A2) (hs : ∀ i < N, |s i| ≤ Bs)
    (k : Fin (AdjoinRoot.powerBasis' (Polynomial.monic_X_pow_add
      (show (Polynomial.C (1 : ZMod q)).degree < (N : WithBot ℕ) by
        rw [Polynomial.degree_C one_ne_zero]; exact_mod_cast hN) :
          (Polynomial.X ^ N + Polynomial.C (1 : ZMod q)).Monic)).dim) :
    ∃ z : ℤ, |z| ≤ N * (A * Bu) + A1 + N * (A2 * Bs) ∧
      rqCoeff q N hN k
        (AdjoinRoot.mk _ (polyOf N (fun i => (e i : ZMod q))) * AdjoinRoot.mk _ (polyOf N (fun i => (u i : ZMod q)))
          + AdjoinRoot.mk _ (polyOf N (fun i => (e1 i : ZMod q)))
          + AdjoinRoot.mk _ (polyOf N (fun i => (e2 i : ZMod q))) * AdjoinRoot.mk _ (polyOf N (fun i => (s i : ZMod q))))
        = (z : ZMod q) := by
  have hk : (k : ℕ) < N := by
    have h := k.isLt
    simp only [AdjoinRoot.powerBasis'_dim, Polynomial.natDegree_X_pow_add_C] at h
    exact h
  obtain ⟨z1, hz1, h1⟩ := rq_coord_mul_bound q N hN e u A Bu he hu k
  obtain ⟨z2, hz2, h2⟩ := rq_coord_mul_bound q N hN e2 s A2 Bs he2 hs k
  -- the coordinate of a single short element is its own coefficient
  have hlin : rqCoeff q N hN k (AdjoinRoot.mk _ (polyOf N (fun i => (e1 i : ZMod q)))) = ((e1 k : ℤ) : ZMod q) := by
    unfold rqCoeff
    rw [Module.Basis.coord_apply]
    erw [AdjoinRoot.powerBasisAux'_repr_apply_to_fun]
    have hmon : (Polynomial.X ^ N + Polynomial.C (1 : ZMod q)).Monic :=
      Polynomial.monic_X_pow_add ((Polynomial.degree_C_le).trans_lt (by exact_mod_cast hN))
    have hdeg : (polyOf N (fun i => (e1 i : ZMod q))).degree < (Polynomial.X ^ N + Polynomial.C (1 : ZMod q)).degree := by
      rw [Polynomial.degree_X_pow_add_C hN, Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      rw [coeff_polyOf, ite_eq_right (by omega)]
    rw [AdjoinRoot.modByMonicHom_mk, (Polynomial.modByMonic_eq_self_iff hmon).mpr hdeg, coeff_polyOf,
      ite_eq_left hk]
  refine ⟨z1 + e1 k + z2, ?_, ?_⟩
  · have := he1 k hk
    calc |z1 + e1 ↑k + z2| ≤ |z1| + |e1 ↑k| + |z2| := by
          have := abs_add_le (z1 + e1 ↑k) z2
          have := abs_add_le z1 (e1 ↑k)
          linarith
      _ ≤ _ := by linarith
  · rw [map_add, map_add, h1, h2, hlin]
    push_cast
    ring

end PQWOV
