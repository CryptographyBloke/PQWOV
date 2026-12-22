/-
PQ-WOV — T003: PO-LINK-MUL.

`RingLink.lean` (T002) proved PO-LINK: the ring identities of the protocol, pushed through the
power-basis coordinate functionals `rqCoeff` of R_q = Z_q[X]/(X^N + 1), give coefficient-level
congruences mod q. It also proved PO-NORM for the *explicit* negacyclic convolution `ncConv`, the
formula the prototype implements (`prototype/src/ntt.rs`). The missing link (PO-LINK-MUL) was that
the coordinates of a product in `AdjoinRoot (X^N + 1)` are this explicit convolution. This file
proves it for any commutative coefficient ring:

* `modByMonic_negacyclic`: `(A·B) mod (X^N + 1) = Σ_t (A ⋆ B)_t X^t` for coefficient vectors of
  length `N`;
* `rq_coord_mul`: the `rqCoeff` coordinates of `mk A * mk B` in R_q are `ncConvR N a b`;
* `rq_coord_mul_int`: for integer vectors, the coordinate is the reduction mod q of the integer
  `ncConv N a b t` of `RingLink.lean`;
* `rq_coord_mul_bound`: hence each coordinate of a product of short elements is the reduction mod q
  of an integer `z` with `|z| ≤ N·A·B` (PO-NORM), which is the form the noise analysis uses.
-/
import Mathlib
import PQWOV.RingLink

namespace PQWOV

open Finset Polynomial

section LinkMul

variable {K : Type*} [CommRing K]

/-- The polynomial with coefficient vector `a` on the positions `< N`. -/
noncomputable def polyOf (N : ℕ) (a : ℕ → K) : K[X] := ∑ i ∈ range N, C (a i) * X ^ i

theorem coeff_polyOf (N : ℕ) (a : ℕ → K) (n : ℕ) :
    (polyOf N a).coeff n = if n < N then a n else 0 := by
  simp only [polyOf, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

/-- The negacyclic convolution in a commutative ring (the formula of `ncConv`). -/
def ncConvR (N : ℕ) (a b : ℕ → K) (t : ℕ) : K :=
  ∑ u ∈ range N, if u ≤ t then a (t - u) * b u else -(a (N + t - u) * b u)

theorem ncConv_cast (N : ℕ) (a b : ℕ → ℤ) (t : ℕ) :
    ((ncConv N a b t : ℤ) : K) = ncConvR N (fun i => (a i : K)) (fun i => (b i : K)) t := by
  rw [ncConv, ncConvR, Int.cast_sum]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  split_ifs <;> push_cast <;> ring

lemma coeff_prod (N : ℕ) (a b : ℕ → K) (n : ℕ) :
    (polyOf N a * polyOf N b).coeff n
      = ∑ u ∈ range (n + 1), (polyOf N a).coeff (n - u) * (polyOf N b).coeff u := by
  rw [mul_comm, coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (polyOf N b).coeff i * (polyOf N a).coeff j) n]
  exact Finset.sum_congr rfl (fun u _ => mul_comm _ _)

lemma coeff_prod_vanish (N : ℕ) (a b : ℕ → K) (n : ℕ) (hn : 2 * N ≤ n) :
    (polyOf N a * polyOf N b).coeff n = 0 := by
  rw [coeff_prod]
  refine Finset.sum_eq_zero (fun u _ => ?_)
  rw [coeff_polyOf, coeff_polyOf]
  by_cases h : u < N
  · rw [ite_eq_right (by omega : ¬ (n - u < N)), zero_mul]
  · rw [ite_eq_right h, mul_zero]

lemma coeff_prod_low (N : ℕ) (a b : ℕ → K) (t : ℕ) (ht : t < N) :
    (polyOf N a * polyOf N b).coeff t = ∑ u ∈ range N, if u ≤ t then a (t - u) * b u else 0 := by
  rw [coeff_prod, ← Finset.sum_filter]
  have hf : (range N).filter (fun u => u ≤ t) = range (t + 1) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hf]
  refine Finset.sum_congr rfl (fun u hu => ?_)
  rw [Finset.mem_range] at hu
  rw [coeff_polyOf, coeff_polyOf, ite_eq_left (by omega), ite_eq_left (by omega)]

lemma coeff_prod_high (N : ℕ) (a b : ℕ → K) (t : ℕ) :
    (polyOf N a * polyOf N b).coeff (t + N)
      = ∑ u ∈ range N, if u ≤ t then 0 else a (N + t - u) * b u := by
  rw [coeff_prod]
  have hsub : ∑ u ∈ range N, (polyOf N a).coeff (t + N - u) * (polyOf N b).coeff u
      = ∑ u ∈ range (t + N + 1), (polyOf N a).coeff (t + N - u) * (polyOf N b).coeff u :=
    Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) (fun u _ hu => by
      rw [Finset.mem_range] at hu
      rw [coeff_polyOf N b, ite_eq_right hu, mul_zero])
  rw [← hsub]
  refine Finset.sum_congr rfl (fun u hu => ?_)
  rw [Finset.mem_range] at hu
  rw [coeff_polyOf, coeff_polyOf, ite_eq_left hu]
  by_cases h : u ≤ t
  · rw [ite_eq_right (by omega : ¬ (t + N - u < N)), ite_eq_left h, zero_mul]
  · rw [ite_eq_left (by omega : t + N - u < N), ite_eq_right h, show t + N - u = N + t - u by omega]

/-- Coefficient `t < N` of the negacyclic product = low coefficient − wrapped high coefficient. -/
theorem ncConvR_eq (N : ℕ) (a b : ℕ → K) (t : ℕ) (ht : t < N) :
    ncConvR N a b t
      = (polyOf N a * polyOf N b).coeff t - (polyOf N a * polyOf N b).coeff (t + N) := by
  rw [coeff_prod_low N a b t ht, coeff_prod_high N a b t, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  split_ifs <;> ring

/-- **Reduction modulo `X^N + 1`.** The remainder of the product of two length-`N` coefficient
vectors is the negacyclic convolution. -/
theorem modByMonic_negacyclic (N : ℕ) (hN : 0 < N) (a b : ℕ → K) :
    (polyOf N a * polyOf N b) %ₘ (X ^ N + C 1) = polyOf N (ncConvR N a b) := by
  nontriviality K
  have hmon : (X ^ N + C (1 : K)).Monic :=
    monic_X_pow_add ((degree_C_le).trans_lt (by exact_mod_cast hN))
  refine (div_modByMonic_unique (polyOf N (fun t => (polyOf N a * polyOf N b).coeff (t + N))) _
    hmon ⟨?_, ?_⟩).2
  · ext n
    simp only [map_one, add_mul, one_mul, coeff_add, coeff_X_pow_mul', coeff_polyOf]
    rcases Nat.lt_or_ge n N with h1 | h1
    · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_left h1, ncConvR_eq N a b n h1]
      ring
    · rcases Nat.lt_or_ge n (2 * N) with h2 | h2
      · rw [ite_eq_right (by omega), ite_eq_left h1, ite_eq_left (by omega), ite_eq_right (by omega),
          Nat.sub_add_cancel h1]
        ring
      · rw [ite_eq_right (by omega), ite_eq_left h1, ite_eq_right (by omega), ite_eq_right (by omega),
          coeff_prod_vanish N a b n h2]
        ring
  · rw [degree_X_pow_add_C hN, degree_lt_iff_coeff_zero]
    intro m hm
    rw [coeff_polyOf, ite_eq_right (by omega)]

end LinkMul

/-! ## PO-LINK-MUL in R_q -/

/-- **PO-LINK-MUL.** The power-basis coordinates (`rqCoeff`) of a product in
R_q = Z_q[X]/(X^N + 1) are the negacyclic convolution of the coefficient vectors. -/
theorem rq_coord_mul (q N : ℕ) [Fact (1 < q)] (hN : 0 < N) (a b : ℕ → ZMod q)
    (k : Fin (AdjoinRoot.powerBasis' (Polynomial.monic_X_pow_add
      (show (C (1 : ZMod q)).degree < (N : WithBot ℕ) by
        rw [degree_C one_ne_zero]; exact_mod_cast hN) : (X ^ N + C (1 : ZMod q)).Monic)).dim) :
    rqCoeff q N hN k (AdjoinRoot.mk _ (polyOf N a) * AdjoinRoot.mk _ (polyOf N b))
      = ncConvR N a b k := by
  have hk : (k : ℕ) < N := by
    have h := k.isLt
    simp only [AdjoinRoot.powerBasis'_dim, natDegree_X_pow_add_C] at h
    exact h
  unfold rqCoeff
  rw [Module.Basis.coord_apply, ← map_mul]
  erw [AdjoinRoot.powerBasisAux'_repr_apply_to_fun]
  rw [AdjoinRoot.modByMonicHom_mk, modByMonic_negacyclic N hN, coeff_polyOf, ite_eq_left hk]

/-- Integer form: the coordinate is the reduction mod `q` of the integer convolution `ncConv`
(the quantity bounded by PO-NORM). -/
theorem rq_coord_mul_int (q N : ℕ) [Fact (1 < q)] (hN : 0 < N) (a b : ℕ → ℤ)
    (k : Fin (AdjoinRoot.powerBasis' (Polynomial.monic_X_pow_add
      (show (C (1 : ZMod q)).degree < (N : WithBot ℕ) by
        rw [degree_C one_ne_zero]; exact_mod_cast hN) : (X ^ N + C (1 : ZMod q)).Monic)).dim) :
    rqCoeff q N hN k (AdjoinRoot.mk _ (polyOf N (fun i => (a i : ZMod q)))
        * AdjoinRoot.mk _ (polyOf N (fun i => (b i : ZMod q))))
      = ((ncConv N a b k : ℤ) : ZMod q) := by
  rw [rq_coord_mul, ncConv_cast]

/-- **PO-LINK-MUL + PO-NORM.** Each R_q coordinate of a product of short elements
(`‖a‖∞ ≤ A`, `‖b‖∞ ≤ B`) is the reduction mod `q` of an integer `z` with `|z| ≤ N·A·B`. -/
theorem rq_coord_mul_bound (q N : ℕ) [Fact (1 < q)] (hN : 0 < N) (a b : ℕ → ℤ) (A Bb : ℤ)
    (ha : ∀ i < N, |a i| ≤ A) (hb : ∀ i < N, |b i| ≤ Bb)
    (k : Fin (AdjoinRoot.powerBasis' (Polynomial.monic_X_pow_add
      (show (C (1 : ZMod q)).degree < (N : WithBot ℕ) by
        rw [degree_C one_ne_zero]; exact_mod_cast hN) : (X ^ N + C (1 : ZMod q)).Monic)).dim) :
    ∃ z : ℤ, |z| ≤ N * (A * Bb) ∧
      rqCoeff q N hN k (AdjoinRoot.mk _ (polyOf N (fun i => (a i : ZMod q)))
        * AdjoinRoot.mk _ (polyOf N (fun i => (b i : ZMod q)))) = (z : ZMod q) := by
  have hk : (k : ℕ) < N := by
    have h := k.isLt
    simp only [AdjoinRoot.powerBasis'_dim, natDegree_X_pow_add_C] at h
    exact h
  exact ⟨ncConv N a b k, ncConv_bound N a b A Bb k hk ha hb, rq_coord_mul_int q N hN a b k⟩

end PQWOV
