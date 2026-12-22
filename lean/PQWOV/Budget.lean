/-
PQ-WOV — T005: the arithmetic behind the v0.5 concrete security budget (spec §26.3,
`research/budget-v05.md`, `experiments/T005/budget.py`).

Each inequality `A · 2^-e ≤ 2^-f` is stated in the equivalent cleared-denominator form
`A · 2^f ≤ 2^e` over ℕ (exact). Every term uses a conservative integer exponent (e.g. the Ligero
RBR error for t = 899 is 2^-269.2, used as ≤ 2^-269). These lemmas certify the *composition* of the
per-component bounds; the bounds themselves come from CMS19 (Ligero/BCS and the OLE proofs as
one-round IOPs), `repeatedSacrificeGrind_le` (sacrifice) and the statistical lemmas cited in the
budget document.
-/
import Mathlib.Tactic

set_option exponentiation.threshold 512

namespace PQWOV.Budget

/-- QROM, Ligero/BCS, union over the k = n + 3a ≤ 1051 proofs of an election:
`k · 6 · T² · 2^-269 ≤ 2^-128` with T = 2^64 (t = 899). -/
theorem ligero_qrom_union_t899 : 1051 * 6 * (2 ^ 64) ^ 2 * 2 ^ 128 ≤ (2 : ℕ) ^ 269 := by
  norm_num

/-- κ = 5 sacrifice checks over F_p in the QROM (`repeatedSacrificeGrind_le`) with q = Q = 2^64:
`(1 + 2·2^64)² / p^5 ≤ 2^-189`, p = 2^64 − 2^32 + 1. -/
theorem sacrifice_qrom_kappa5 : (1 + 2 * 2 ^ 64) ^ 2 * 2 ^ 189 ≤ ((2 : ℕ) ^ 64 - 2 ^ 32 + 1) ^ 5 := by
  norm_num

/-- The a² ≤ 81 OLE proofs of a session (PoK1 per party, PoK2 per ordered pair), QROM form
`6 · T² · (2n)^-ℓ` with 2n = 2^15, ℓ = 19, T = 2^64: `≤ 2^-148`. -/
theorem pok_qrom_ell19 : 81 * 6 * (2 ^ 64) ^ 2 * 2 ^ 148 ≤ ((2 : ℕ) ^ 15) ^ 19 := by
  norm_num

/-- With ℓ = 10 the same QROM bound exceeds 2^-14 (useless): the classical configuration must not
be read as QROM-secure. -/
theorem pok_qrom_ell10_useless : ((2 : ℕ) ^ 15) ^ 10 ≤ 81 * 6 * (2 ^ 64) ^ 2 * 2 ^ 14 := by
  norm_num

/-- Per-election soundness of the QROM-strict configuration at T = 2^64:
`k·6·T²·2^-269 + 2^-189 + 2^-148 ≤ 2^-128` (Ligero union + sacrifice + OLE proofs), scaled by 2^269. -/
theorem soundness_per_election :
    1051 * 6 * (2 ^ 64) ^ 2 + 2 ^ (269 - 189) + 2 ^ (269 - 148) ≤ (2 : ℕ) ^ (269 - 128) := by
  norm_num

/-- Accepted-result correctness alone (T005 review R1-3), QROM, T = 2^64, scaled by 2^512:
the Ligero union including its Merkle-collision term `k·6·(T²·2^-269 + 4·T³·2^-512)`, the κ = 5
sacrifice `2^-189`, the Poseidon2 BHT collision bound `2^-192` and the SHA-512 collision bound
`2^-320` sum to at most `2^-128`. The OLE proofs do not occur: correctness holds with the same
bound in C-CLASSICAL (ℓ = 10) and C-QROM (ℓ = 19). -/
theorem correctness_per_election_qrom :
    1051 * 6 * ((2 ^ 64) ^ 2 * 2 ^ 243 + 4 * (2 ^ 64) ^ 3) + 2 ^ 323 + 2 ^ 320 + 2 ^ 192
      ≤ (2 : ℕ) ^ 384 := by
  norm_num

/-- Statistical (smoothing) terms over the system lifetime with ε = 2^-170: 8ε per smoothing
application, ≤ 5 outputs per pair and batch, a(a−1) ≤ 72 pairs, ≤ 3 batches, ≤ 16 sessions per
election and 2^20 elections: `≤ 2^-128`. -/
theorem stat_budget_lifetime : 8 * 5 * 72 * 3 * 16 * 2 ^ 20 * 2 ^ 128 ≤ (2 : ℕ) ^ 170 := by
  norm_num

/-- The v0.4 smoothing error ε = 2^-140 gives more than 2^-108 over the same lifetime. -/
theorem stat_budget_lifetime_v04_fails : (2 : ℕ) ^ 140 ≤ 8 * 5 * 72 * 3 * 16 * 2 ^ 20 * 2 ^ 108 := by
  norm_num

/-! ### T007: statistical, completeness and HNDL failure-event totals

All terms are scaled by `2^256` and every component is replaced by an upper bound with an integer
exponent (conservative rounding of `budget.py`'s values). Per session: circuit privacy `8640·ε`
and PoK leakage `162·ε` with `ε = 2^-170`; QROM reprogramming `1051·4·2^-224`; honest-abort
(completeness) `816218112 · 2^-160`; at most 16 sessions per election. Union-form soundness terms
with `q₁ = 2^64`; `N_prog ≤ 2^31` programmed points per election (measured over-count,
`results/T007/raw/fs_points.jsonl`). -/

/-- Circuit privacy plus PoK leakage over `2^20` elections: `(8640 + 162)·16·2^20·2^-170 ≤ 2^-132`. -/
theorem stat_budget_lifetime_all : (8640 + 162) * 16 * 2 ^ 20 * 2 ^ 132 ≤ (2 : ℕ) ^ 170 := by
  norm_num

/-- Honest aborts (completeness) per election: `16 · 816218112 · 2^-160 ≤ 2^-126`. -/
theorem completeness_per_election : 16 * 816218112 * 2 ^ 126 ≤ (2 : ℕ) ^ 160 := by
  norm_num

/-- HNDL failure events per election, C-QROM (ℓ = 19), scaled by `2^256`: honest aborts
(`16·816218112·2^96`), statistical terms (`140832·2^86` and reprogramming `67264·2^32`), prior
queries to programmed points (`2^64·2^31`), programming collisions (`2^62`), Ligero extraction
(`≤ 2^52`), OLE extraction (`≤ 2^36`), sacrifice, collisions and leaves (`≤ 5`) total at most
`2^130`, i.e. at most `2^-126`. -/
theorem hndl_per_election_cqrom :
    13059489792 * 2 ^ 96 + 140832 * 2 ^ 86 + 67264 * 2 ^ 32 + 2 ^ 95 + 2 ^ 62 + 2 ^ 52 + 2 ^ 36 + 5
      ≤ (2 : ℕ) ^ 130 := by
  norm_num

/-- The same over `2^20` elections, C-QROM: at most `2^-106`. -/
theorem hndl_lifetime_cqrom :
    13059489792 * 2 ^ 116 + 140832 * 2 ^ 106 + 67264 * 2 ^ 52 + 2 ^ 115 + 2 ^ 102 + 2 ^ 52 + 2 ^ 36 + 5
      ≤ (2 : ℕ) ^ 150 := by
  norm_num

/-- HNDL failure events per election, C-CLASSICAL (ℓ = 10): the OLE extraction term
`(2^64 + 81·16)·2^-150` dominates; the total is at most `2^-85`. -/
theorem hndl_per_election_cclassical :
    (2 ^ 64 + 1296) * 2 ^ 106 + 13059489792 * 2 ^ 96 + 140832 * 2 ^ 86 + 67264 * 2 ^ 32 + 2 ^ 95
      + 2 ^ 62 + 2 ^ 52 + 5 ≤ (2 : ℕ) ^ 171 := by
  norm_num

/-- The same over `2^20` elections, C-CLASSICAL: `(2^64 + 81·16·2^20)·2^-150` still dominates;
the total is at most `2^-85`. -/
theorem hndl_lifetime_cclassical :
    (2 ^ 64 + 1296 * 2 ^ 20) * 2 ^ 106 + 13059489792 * 2 ^ 116 + 140832 * 2 ^ 106 + 67264 * 2 ^ 52
      + 2 ^ 115 + 2 ^ 102 + 2 ^ 52 + 5 ≤ (2 : ℕ) ^ 171 := by
  norm_num

end PQWOV.Budget
