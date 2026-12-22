/-
PQ-WOV — T003: field-to-integer lifting and the integer relations of the ballot proof (spec §15).

With q = p (Goldilocks), an integer relation containing a multiple of q collapses in F_p (q·x ≡ 0),
so the ballot and trustee proofs state integer relations through bits and 32-bit chunk equations
with bounded carries. These lemmas justify that design:
* `int_eq_of_zmod_eq_of_small` — a congruence mod p between integers that are < p apart is an
  equality (each chunk equation has |value| < 2^40 ≪ p);
* `chunks_telescope`         — chunk equations v_i + κ_{i−1} − B·κ_i = 0 with κ_{−1} = κ_{m−1} = 0
  imply Σ B^i v_i = 0 (the full integer relation);
* `enc_bound_of_relation`    — the ballot's rounding relation p·x + M/2 = M·enc + rem, 0 ≤ rem < M,
  implies |2M·enc − 2p·x| ≤ M, which is exactly hypothesis `hEnc` of T-ARC-2 (ProtocolV2);
* `limb_product`             — bitwise x_i = v·w_i with v ∈ {0,1} gives Σ 2^i x_i = v·Σ 2^i w_i.
-/
import Mathlib

namespace PQWOV.Lifting

open Finset

/-- Field-to-integer lifting. -/
theorem int_eq_of_zmod_eq_of_small (p : ℕ) (x y : ℤ) (h : (x : ZMod p) = (y : ZMod p))
    (hxy : |x - y| < p) : x = y := by
  have hmod : x ≡ y [ZMOD p] := (ZMod.intCast_eq_intCast_iff x y p).mp h
  obtain ⟨k, hk⟩ := (Int.ModEq.dvd hmod.symm)
  -- hk : x − y = p * k
  have hk' : x - y = (p : ℤ) * k := by linarith
  by_cases hk0 : k = 0
  · subst hk0; linarith
  · exfalso
    have : (p : ℤ) ≤ |x - y| := by
      rw [hk', abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ p)]
      have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
      nlinarith [abs_nonneg k]
    linarith

/-- Carry telescoping for chunk equations (base B, m chunks, carries κ with κ_{m−1} = 0). -/
theorem chunks_telescope (B : ℤ) (m : ℕ) (v κ : ℕ → ℤ)
    (hchunk : ∀ i < m, v i + (if i = 0 then 0 else κ (i - 1)) - B * κ i = 0)
    (hlast : κ (m - 1) = 0) (hm : 0 < m) :
    ∑ i ∈ range m, B ^ i * v i = 0 := by
  -- Σ_{i<j} B^i v_i = B^j κ_{j−1}  for 1 ≤ j ≤ m
  have key : ∀ j, 1 ≤ j → j ≤ m → ∑ i ∈ range j, B ^ i * v i = B ^ j * κ (j - 1) := by
    intro j hj1 hjm
    induction j with
    | zero => omega
    | succ j ih =>
      rw [Finset.sum_range_succ]
      have hv := hchunk j (by omega)
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · subst h0
        simp only [↓reduceIte, add_zero] at hv
        simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, one_mul, pow_one, Nat.sub_self]
        linarith
      · rw [ih (by omega) (by omega)]
        have hne : j ≠ 0 := by omega
        simp only [hne, ↓reduceIte] at hv
        have : v j = B * κ j - κ (j - 1) := by linarith
        rw [this, show j + 1 - 1 = j by omega, pow_succ]
        ring
  rw [key m hm le_rfl, hlast, mul_zero]

/-- The ballot rounding relation implies the encoding bound used by T-ARC-2 (`hEnc`). -/
theorem enc_bound_of_relation (p x M2 enc rem : ℤ)
    (h : p * x + M2 = 2 * M2 * enc + rem) (h0 : 0 ≤ rem) (h1 : rem < 2 * M2) :
    |2 * (2 * M2) * enc - 2 * p * x| ≤ 2 * M2 := by
  have : 2 * (2 * M2) * enc - 2 * p * x = 2 * M2 - 2 * rem := by linarith
  rw [this, abs_le]
  constructor <;> linarith

/-- Bitwise limb product: x_i = v·w_i for a bit v. -/
theorem limb_product (n : ℕ) (v : ℤ) (w x : ℕ → ℤ) (hx : ∀ i < n, x i = v * w i) :
    ∑ i ∈ range n, 2 ^ i * x i = v * ∑ i ∈ range n, 2 ^ i * w i := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [hx i (Finset.mem_range.mp hi)]
  ring

end PQWOV.Lifting
