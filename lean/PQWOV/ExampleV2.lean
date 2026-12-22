/-
PQ-WOV — T002: finite-instance checks of the T-ARC-2 parameter conditions for the extreme
configuration of experiment E1 (n = 1024 ballots, 256-bit weights, a = 9 trustees, N = 4096,
η = 2, Goldilocks q). Kernel-checked arithmetic (`norm_num`/`decide`), i.e. "finite instance
computation" in the claim taxonomy, not a general theorem.
Values from results/T002/raw/e1_sessions.jsonl (params of (n, lw, a) = (1024, 256, 9)).
-/
import Mathlib
import PQWOV.ProtocolV2

namespace PQWOV.ExampleV2

/-- Goldilocks prime. -/
def qG : ℤ := 2 ^ 64 - 2 ^ 32 + 1
/-- Rounding constant `c0 = (q − 1)/2` and slack `D = 2^64 − 1 − c0`. -/
def c0G : ℤ := (qG - 1) / 2
def DG : ℤ := 2 ^ 64 - 1 - c0G
/-- Worst-case per-ballot noise `2Naη + η` and aggregate bound `B = n·Bb + (n+2)/2 + 1`. -/
def BbG : ℤ := 2 * 4096 * 9 * 2 + 2
def BG : ℤ := 1024 * BbG + (1024 + 2) / 2 + 1

theorem B_value : BG = 150997506 := by norm_num [BG, BbG]

/-- `hB` of T-ARC-2. -/
theorem hB_instance : 2 * ((1024 : ℤ) * BbG) + 1024 + 2 ≤ 2 * BG := by norm_num [BG, BbG]

/-- `hD` of T-ARC-2 with `R = 2^64`. -/
theorem hD_instance : max c0G (2 ^ 64 - 1 - c0G) ≤ DG := by norm_num [c0G, DG, qG]

/-- `hgap` of T-ARC-2 with γ = 5 (G' = 16), ℓp = 35, a = 9. -/
theorem hgap_instance : (2 : ℤ) ^ (5 - 1) * 2 ^ 35 * (2 * BG + 1) + (9 : ℤ) * DG < qG * 2 ^ (5 - 1) := by
  norm_num [BG, BbG, DG, c0G, qG]

/-- `hLimb` of T-ARC-2 with β = 24, ℓp = 35, any digit `c < 2^24`. -/
theorem hLimb_instance (c : ℕ) (hc : c < 2 ^ 24) : 1024 * (2 ^ 24 - 1) + c < 2 ^ 35 := by
  omega

end PQWOV.ExampleV2
