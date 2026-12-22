/-
PQ-WOV Lean formalization — closing PO-LINK and PO-NORM (T002).

PO-LINK: from the ring identities of `Phase.lean` (valid in any commutative ring, in particular in
R_q = Z_q[X]/(X^N+1)) to the *coefficient-level congruence modulo q* used as hypothesis `hsum` of
T-RPS / T-RPS-G. Coefficient extraction is a Z_q-linear functional; for R_q we instantiate it with
the coordinate functionals of the power basis of `AdjoinRoot (X^N + 1)`.

PO-NORM: the explicit negacyclic convolution (the formula the prototype implements) satisfies
`|(a ⋆ b)_t| ≤ N·‖a‖∞·‖b‖∞`, giving the worst-case ballot noise `2Naη + η` per coefficient and
`n(2Naη + η)` for the aggregate, plus the BFV rounded-encoding error.

Remaining at T002 (documented as PO-LINK-MUL): the identification of coefficient-of-product in
AdjoinRoot with the explicit negacyclic convolution (tested in prototype/src/ntt.rs against
schoolbook multiplication). T003: proved in `LinkMul.lean` (`rq_coord_mul`, `rq_coord_mul_bound`).
-/
import Mathlib
import PQWOV.Phase

namespace PQWOV

open Finset Polynomial

/-! ## PO-LINK -/

section Link

variable {q : ℕ} {R : Type*} [CommRing R] [Algebra (ZMod q) R]

/-- Ring-level aggregation + phase-share identity pushed through any Z_q-linear coefficient map. -/
theorem coeff_phase_link {ι κ : Type*} [DecidableEq κ] (coeff : R →ₗ[ZMod q] ZMod q)
    (T : Finset κ) (j₀ : κ) (hj₀ : j₀ ∈ T) (sj : κ → R)
    (V : Finset ι) (a e : R) (Δ : ZMod q) (m u e1 e2 : ι → R) (off : R) :
    let s := ∑ j ∈ T, sj j
    let C : Ct R := (∑ i ∈ V, enc a (a * s + e) (algebraMap (ZMod q) R Δ) (m i) (u i) (e1 i) (e2 i)) +
      (off, 0)
    ∑ j ∈ T, coeff (phaseShare j₀ C sj j)
      = Δ * (∑ i ∈ V, coeff (m i)) + coeff off + ∑ i ∈ V, coeff (e * u i + e1 i - e2 i * s) := by
  intro s C
  have hring : ∑ j ∈ T, phaseShare j₀ C sj j
      = algebraMap (ZMod q) R Δ * (∑ i ∈ V, m i) + (∑ i ∈ V, (e * u i + e1 i - e2 i * s)) + off := by
    rw [phaseShare_sum T j₀ hj₀ C sj]
    have : C = ((∑ i ∈ V, enc a (a * s + e) (algebraMap (ZMod q) R Δ) (m i) (u i) (e1 i) (e2 i)).1 + off,
        (∑ i ∈ V, enc a (a * s + e) (algebraMap (ZMod q) R Δ) (m i) (u i) (e1 i) (e2 i)).2) :=
      Prod.ext (by simp [C]) (by simp [C])
    rw [this, Ct.phase_addConst, agg_phase]
  rw [← map_sum, hring, map_add, map_add, map_sum, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul, map_smul, map_sum, smul_eq_mul]
  ring

/-- From an equality in Z_q to a congruence of integer representatives. -/
theorem int_congr_of_zmod (x y : ℤ) (h : (x : ZMod q) = (y : ZMod q)) : x ≡ y [ZMOD q] :=
  (ZMod.intCast_eq_intCast_iff x y q).mp h

/-- **PO-LINK (closed).** Coefficient-level congruence for integer lifts: if the lifts of each
coefficient are chosen, then `Σ φ̃_j ≡ Δ̃ Σ m̃_i + õff + Σ ν̃_i (mod q)` — exactly the hypothesis
`hsum` of T-RPS(-G) with message part `Δ̃ Σ m̃ + õff` and noise part `Σ ν̃`. -/
theorem coeff_congr_link {ι κ : Type*} [DecidableEq κ] (coeff : R →ₗ[ZMod q] ZMod q)
    (T : Finset κ) (j₀ : κ) (hj₀ : j₀ ∈ T) (sj : κ → R)
    (V : Finset ι) (a e : R) (Δ : ZMod q) (m u e1 e2 : ι → R) (off : R)
    (φt : κ → ℤ) (mt : ι → ℤ) (νt : ι → ℤ) (Δt offt : ℤ)
    (hφ : ∀ j ∈ T, (φt j : ZMod q) = coeff (phaseShare j₀
        ((∑ i ∈ V, enc a (a * (∑ j ∈ T, sj j) + e) (algebraMap (ZMod q) R Δ) (m i) (u i) (e1 i) (e2 i))
          + (off, 0)) sj j))
    (hm : ∀ i ∈ V, (mt i : ZMod q) = coeff (m i))
    (hν : ∀ i ∈ V, (νt i : ZMod q) = coeff (e * u i + e1 i - e2 i * (∑ j ∈ T, sj j)))
    (hΔ : (Δt : ZMod q) = Δ) (hoff : (offt : ZMod q) = coeff off) :
    (∑ j ∈ T, φt j) ≡ Δt * (∑ i ∈ V, mt i) + offt + ∑ i ∈ V, νt i [ZMOD q] := by
  apply int_congr_of_zmod
  push_cast
  rw [Finset.sum_congr rfl hφ, Finset.sum_congr rfl hm, Finset.sum_congr rfl hν, hΔ, hoff]
  exact coeff_phase_link coeff T j₀ hj₀ sj V a e Δ m u e1 e2 off

end Link

/-- R_q = Z_q[X]/(X^N + 1) has Z_q-linear coefficient functionals (power-basis coordinates);
hence `coeff_congr_link` applies to the actual RLWE ring. -/
noncomputable def rqCoeff (q N : ℕ) [Fact (1 < q)] (hN : 0 < N) :
    Fin (AdjoinRoot.powerBasis' (Polynomial.monic_X_pow_add
      (show (C (1 : ZMod q)).degree < (N : WithBot ℕ) by
        rw [degree_C one_ne_zero]; exact_mod_cast hN) : (X ^ N + C (1 : ZMod q)).Monic)).dim →
      (AdjoinRoot (X ^ N + C (1 : ZMod q)) →ₗ[ZMod q] ZMod q) :=
  fun k => (AdjoinRoot.powerBasis' (Polynomial.monic_X_pow_add
      (show (C (1 : ZMod q)).degree < (N : WithBot ℕ) by
        rw [degree_C one_ne_zero]; exact_mod_cast hN))).basis.coord k

theorem rq_dim (q N : ℕ) [Fact (1 < q)] (hN : 0 < N) :
    (AdjoinRoot.powerBasis' (Polynomial.monic_X_pow_add
      (show (C (1 : ZMod q)).degree < (N : WithBot ℕ) by
        rw [degree_C one_ne_zero]; exact_mod_cast hN) : (X ^ N + C (1 : ZMod q)).Monic)).dim = N := by
  rw [AdjoinRoot.powerBasis'_dim, natDegree_X_pow_add_C]

/-! ## PO-NORM: explicit negacyclic convolution bounds -/

/-- Coefficient `t` of the negacyclic product of coefficient vectors `a`, `b` (length `N`). -/
def ncConv (N : ℕ) (a b : ℕ → ℤ) (t : ℕ) : ℤ :=
  ∑ u ∈ range N, if u ≤ t then a (t - u) * b u else -(a (N + t - u) * b u)

theorem ncConv_bound (N : ℕ) (a b : ℕ → ℤ) (A Bb : ℤ) (t : ℕ) (ht : t < N)
    (ha : ∀ i < N, |a i| ≤ A) (hb : ∀ i < N, |b i| ≤ Bb) :
    |ncConv N a b t| ≤ N * (A * Bb) := by
  unfold ncConv
  have hA : 0 ≤ A := le_trans (abs_nonneg _) (ha 0 (by omega))
  have hterm : ∀ u ∈ range N,
      |(if u ≤ t then a (t - u) * b u else -(a (N + t - u) * b u))| ≤ A * Bb := by
    intro u hu
    have hu' : u < N := Finset.mem_range.mp hu
    split_ifs with h
    · rw [abs_mul]
      exact mul_le_mul (ha _ (by omega)) (hb _ hu') (abs_nonneg _) hA
    · rw [abs_neg, abs_mul]
      exact mul_le_mul (ha _ (by omega)) (hb _ hu') (abs_nonneg _) hA
  calc |∑ u ∈ range N, (if u ≤ t then a (t - u) * b u else -(a (N + t - u) * b u))|
      ≤ ∑ u ∈ range N, |(if u ≤ t then a (t - u) * b u else -(a (N + t - u) * b u))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _u ∈ range N, A * Bb := Finset.sum_le_sum hterm
    _ = N * (A * Bb) := by simp

/-- Sum of `a` short vectors: `|Σ_j v_j(t)| ≤ a·b` (joint key share / joint noise). -/
theorem sum_bound {κ : Type*} (T : Finset κ) (v : κ → ℕ → ℤ) (b : ℤ) (t : ℕ)
    (hv : ∀ j ∈ T, |v j t| ≤ b) : |∑ j ∈ T, v j t| ≤ T.card * b := by
  calc |∑ j ∈ T, v j t| ≤ ∑ j ∈ T, |v j t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ T, b := Finset.sum_le_sum hv
    _ = T.card * b := by simp

/-- **PO-NORM (single ballot).** With `‖e‖∞ ≤ Ae`, `‖u‖∞ ≤ 1`, `‖e1‖∞,‖e2‖∞ ≤ η`, `‖s‖∞ ≤ As`,
the phase noise coefficient `ν_t = (e⋆u)_t + e1_t − (e2⋆s)_t` satisfies
`|ν_t| ≤ N·Ae + η + N·η·As` (= `2Naη + η` for `Ae = As·η = aη`, `As = a`). -/
theorem ballot_noise_bound (N : ℕ) (e u e1 e2 s : ℕ → ℤ) (Ae As η : ℤ) (t : ℕ) (ht : t < N)
    (he : ∀ i < N, |e i| ≤ Ae) (hu : ∀ i < N, |u i| ≤ 1) (he1 : |e1 t| ≤ η)
    (he2 : ∀ i < N, |e2 i| ≤ η) (hs : ∀ i < N, |s i| ≤ As) :
    |ncConv N e u t + e1 t - ncConv N e2 s t| ≤ N * Ae + η + N * (η * As) := by
  have h1 := ncConv_bound N e u Ae 1 t ht he hu
  have h2 := ncConv_bound N e2 s η As t ht he2 hs
  have := abs_add_le (ncConv N e u t + e1 t) (-ncConv N e2 s t)
  have := abs_add_le (ncConv N e u t) (e1 t)
  rw [abs_neg] at *
  simp only [mul_one] at h1
  have : ncConv N e u t + e1 t - ncConv N e2 s t = ncConv N e u t + e1 t + -ncConv N e2 s t := by ring
  rw [this]
  linarith [abs_add_le (ncConv N e u t + e1 t) (-ncConv N e2 s t), abs_neg (ncConv N e2 s t)]

/-- **PO-NORM (aggregate).** `n` ballots each with `|ν_i,t| ≤ Bb` give `|Σ ν_i,t| ≤ n·Bb`. -/
theorem agg_noise_bound {ι : Type*} (V : Finset ι) (ν : ι → ℤ) (Bb : ℤ) (hν : ∀ i ∈ V, |ν i| ≤ Bb) :
    |∑ i ∈ V, ν i| ≤ V.card * Bb := by
  calc |∑ i ∈ V, ν i| ≤ ∑ i ∈ V, |ν i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ V, Bb := Finset.sum_le_sum hν
    _ = V.card * Bb := by simp

/-- **Rounded encoding error.** If each ballot limb is encoded as `enc_i` with
`|2M·enc_i − 2q·x_i| ≤ M` (round(q x/M)) and the public shift as `off` with
`|2M·off − q(2c+1)| ≤ M` (round(q(2c+1)/(2M))), then the total encodes `S' = Σ x_i + c` up to
`|2M(Σ enc_i + off) − q(2S'+1)| ≤ (n+1)·M`. Together with `|2M·enc* − q(2S'+1)| ≤ M` for the
correctly rounded `enc*`, the residual `Σenc + off − enc*` is at most `(n+2)/2` in absolute
value and is absorbed into the noise bound `B` of T-RPS-G. -/
theorem encoding_error {ι : Type*} (V : Finset ι) (encx x : ι → ℤ) (off c q M : ℤ)
    (hx : ∀ i ∈ V, |2 * M * encx i - 2 * q * x i| ≤ M)
    (hoff : |2 * M * off - q * (2 * c + 1)| ≤ M) :
    |2 * M * (∑ i ∈ V, encx i + off) - q * (2 * (∑ i ∈ V, x i + c) + 1)| ≤ (V.card + 1) * M := by
  have hsum : |∑ i ∈ V, (2 * M * encx i - 2 * q * x i)| ≤ V.card * M := agg_noise_bound V _ M hx
  have : 2 * M * (∑ i ∈ V, encx i + off) - q * (2 * (∑ i ∈ V, x i + c) + 1)
      = (∑ i ∈ V, (2 * M * encx i - 2 * q * x i)) + (2 * M * off - q * (2 * c + 1)) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  rw [this]
  calc _ ≤ |∑ i ∈ V, (2 * M * encx i - 2 * q * x i)| + |2 * M * off - q * (2 * c + 1)| :=
        abs_add_le _ _
    _ ≤ V.card * M + M := add_le_add hsum hoff
    _ = (V.card + 1) * M := by ring

end PQWOV
