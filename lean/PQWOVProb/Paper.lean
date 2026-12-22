/-
PQ-WOV — public entry points for the paper (T006).

Every declaration below is an `alias` of the Lean theorem a paper statement rests on, under a name
that follows the paper (paper/main.tex, T006 revision). Reviewers can start here; the statements,
hypotheses and trusted base are described in `lean/THEOREMS.md`, and `#print axioms` for every
alias is in `PQWOVProb/Audit.lean` (all use only `propext`, `Classical.choice`, `Quot.sound`).

What is *not* here, because it is not machine-checked: knowledge extraction from the ballot and
trustee proofs, the probabilistic composition of Theorem 1's hypotheses, Ligero soundness, the
privacy theorems (T-OLE-MAL, T-PRIV-3, T-HNDL-2) and the Rust implementation.
-/
import PQWOV
import PQWOVProb.FsCheck
import PQWOVProb.AbortPrefix
import PQWOVProb.Masking

namespace PQWOVPaper

/-! ### Semantics and the decision circuit (Section 7, Appendix C) -/

/-- A legal contribution is `0` or the registered weight. -/
alias contribution_zero_or_weight := PQWOV.validContribution_zero_or_weight
/-- The top bit of the shifted tally `W + 2^L − τ` is the decision `[W ≥ τ]`. -/
alias shifted_topbit_is_decision := PQWOV.shifted_topbit
/-- Locally rounded decryption shares add up exactly to the limbs (under the gap condition). -/
alias rounded_shares_exact := PQWOV.rps_exact
/-- Chunk equations over `F_p` with small ranges imply integer equality (ballot relation lifting). -/
alias integer_lifting := PQWOV.Lifting.int_eq_of_zmod_eq_of_small
/-- The arithmetic decision circuit outputs the decision over any commutative ring. -/
alias decision_circuit_correct := PQWOV.decCircDirectA_decision
/-- Constant folding of the gate list preserves the semantics. -/
alias gate_folding_correct := PQWOV.Gates.foldMul_correct

/-! ### Theorem 1: accepted-result correctness (T-ARC-3) -/

/-- Theorem 1: under the extracted integer ballot relation and the MPC output relation, every
output accepted by public verification is `[W ≥ τ]` for the sealed board. -/
alias thm1_accepted_result_correct := PQWOV.accepted_result_correct_v3

/-! ### Theorem 2 and the general Fiat–Shamir check bound (QROM) -/

/-- Theorem 2: κ-fold sacrifice grinding in the QROM, `|F|^{-κ}(1 + 2√(qQ))²`. -/
alias thm2_repeated_sacrifice_qrom := PQWOV.Qrom.repeatedSacrificeGrind_le
/-- Theorem 2, all gates and sessions at once. -/
alias thm2_repeated_sacrifice_qrom_multigate := PQWOV.Qrom.repeatedSacrificeGrind_multigate_le
/-- At most one challenge vector passes all κ checks on a bad triple. -/
alias sacrifice_one_passing_vector := PQWOV.Qrom.repeatedPasses_card_le_one
/-- General form: a Fiat–Shamir check with at most `k` bad challenges per address. -/
alias fs_check_qrom := PQWOV.Qrom.fsCheckGrind_le
/-- Instance: polynomial identity tests of degree `≤ d`. -/
alias poly_check_qrom := PQWOV.Qrom.polyCheckGrind_le

/-! ### Lemmas used in the privacy proofs -/

/-- Fresh masks make the κ sacrifice openings uniform and independent of the triple. -/
alias sacrifice_openings_uniform := PQWOVProb.sacrifice_openings_bijective
/-- Reusing a mask reveals a difference of masked values (freshness is necessary). -/
alias mask_reuse_leaks := PQWOVProb.reused_mask_reveals_difference
/-- Openings made before an abort are independent of the honest inputs. -/
alias abort_prefix_openings_independent := PQWOVProb.stoppedOpenings_indep

/-! ### Concrete budget arithmetic (budget table) -/

/-- Correctness terms of one election sum to at most `2^-128` in the QROM at `T = 2^64`. -/
alias budget_correctness_qrom := PQWOV.Budget.correctness_per_election_qrom
/-- OLE proofs with `ℓ = 19` stay below `2^-148` in the QROM at `T = 2^64`. -/
alias budget_ole_proofs_qrom_ell19 := PQWOV.Budget.pok_qrom_ell19
/-- With `ℓ = 10` the QROM bound for the OLE proofs is useless (classical claims only). -/
alias budget_ole_proofs_qrom_ell10_useless := PQWOV.Budget.pok_qrom_ell10_useless
/-- Statistical terms over `2^20` elections stay below `2^-128` with `ε = 2^-170`. -/
alias budget_statistical_lifetime := PQWOV.Budget.stat_budget_lifetime

/-- Circuit privacy plus PoK leakage over `2^20` elections stay below `2^-132` (budget table). -/
alias budget_statistical_lifetime_all := PQWOV.Budget.stat_budget_lifetime_all
/-- Honest aborts (completeness) per election stay below `2^-126` (HNDL failure-event table). -/
alias budget_completeness_per_election := PQWOV.Budget.completeness_per_election
/-- Theorem 6, failure events per election: at most `2^-126` in C-QROM (HNDL failure-event table). -/
alias thm6_events_per_election_cqrom := PQWOV.Budget.hndl_per_election_cqrom
/-- Theorem 6, failure events over `2^20` elections: at most `2^-106` in C-QROM (HNDL failure-event table). -/
alias thm6_events_lifetime_cqrom := PQWOV.Budget.hndl_lifetime_cqrom
/-- Theorem 6, failure events per election: at most `2^-85` in C-CLASSICAL (HNDL failure-event table). -/
alias thm6_events_per_election_cclassical := PQWOV.Budget.hndl_per_election_cclassical
/-- Theorem 6, failure events over `2^20` elections: at most `2^-85` in C-CLASSICAL (HNDL failure-event table). -/
alias thm6_events_lifetime_cclassical := PQWOV.Budget.hndl_lifetime_cclassical

end PQWOVPaper
