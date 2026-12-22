/-
Non-vacuity check for T-ARC: a concrete instance where all hypotheses of
`accepted_result_correct` hold (2 trustees, 1 ballot, toy modulus q = 512), and the circuit
output is also evaluated by the kernel.
-/
import PQWOV.Protocol

namespace PQWOV.Example

open PQWOV PQWOV.Circ

/-- Phase shares: Δ = 32, S = 5, Δ/2 = 16, e = 3 ⇒ phase 179 = 100 + 79. -/
def φ : ℕ → ℕ → ℤ := fun j _ => if j = 0 then 100 else 79

/-- All hypotheses of T-ARC are satisfiable (instantiated and discharged). -/
theorem tarc_instance : decCirc (4 + 2) 2 3 4 1 4
    (fun k => [0, 1].map (fun j => inputBits (4 + 2) (roundShare 4 (φ j k))))
      = decision ({0} : Finset ℕ) (fun _ => 1) (fun i => limbVal 3 1 (fun _ => 5)) 4 :=
  accepted_result_correct ({0} : Finset ℕ) [0, 1] (fun _ => 1) (fun _ _ => 5) φ (fun _ _ => 3)
    4 2 4 3 4 1 4 3 _ (by norm_num) (by norm_num)
    (by intro i _; exact ⟨Or.inr rfl, by intro k _; norm_num⟩)
    (by norm_num)
    (by simp [tally, limbVal])
    (by norm_num)
    (by intro k hk
        have : k = 0 := by omega
        subst this
        simp [φ, limbSum])
    (by intro i _ k _; norm_num)
    (by norm_num)
    rfl

/-- Consequently the circuit output on these rounded shares is `true` (W = 5 ≥ τ = 4). -/
example : decCirc (4 + 2) 2 3 4 1 4
    (fun k => [0, 1].map (fun j => inputBits (4 + 2) (roundShare 4 (φ j k)))) = true := by
  rw [tarc_instance]; simp [decision, tally, limbVal]

end PQWOV.Example
