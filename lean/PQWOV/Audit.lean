/- Axiom audit for the key theorems (run: `lake env lean PQWOV/Audit.lean`). -/
import PQWOV

open PQWOV PQWOV.Circ PQWOV.Sec

#print axioms PQWOV.validContribution_zero_or_weight
#print axioms PQWOV.tally_le
#print axioms PQWOV.shifted_topbit
#print axioms PQWOV.tally_limbs
#print axioms PQWOV.rps_exact
#print axioms PQWOV.rps_decision
#print axioms PQWOV.decrypt_exact
#print axioms PQWOV.Ct.phase_sum
#print axioms PQWOV.enc_phase
#print axioms PQWOV.agg_phase
#print axioms PQWOV.phaseShare_sum
#print axioms PQWOV.joint_pk
#print axioms PQWOV.Circ.ripple_spec
#print axioms PQWOV.Circ.addMany_spec
#print axioms PQWOV.Circ.geqPub_spec
#print axioms PQWOV.decCirc_correct
#print axioms PQWOV.cred_injOn
#print axioms PQWOV.tally_le_registered
#print axioms PQWOV.accepted_result_correct
#print axioms PQWOV.Sec.share_unique_completion
#print axioms PQWOV.Sec.share_view_count
#print axioms PQWOV.Sec.smudge_tv_le
#print axioms PQWOV.Example.tarc_instance

-- T002 (core library, Mathlib only)
#print axioms PQWOV.round_slack
#print axioms PQWOV.rps_general
#print axioms PQWOV.direct_decision
#print axioms PQWOV.decCircDirect_spec
#print axioms PQWOV.decCircDirect_decision
#print axioms PQWOV.coeff_phase_link
#print axioms PQWOV.coeff_congr_link
#print axioms PQWOV.rq_dim
#print axioms PQWOV.ncConv_bound
#print axioms PQWOV.ballot_noise_bound
#print axioms PQWOV.agg_noise_bound
#print axioms PQWOV.encoding_error
#print axioms PQWOV.arithXor_bit
#print axioms PQWOV.arithFA_bit
#print axioms PQWOV.beaver_correct
#print axioms PQWOV.sacrifice_value
#print axioms PQWOV.sacrifice_card_le_one
#print axioms PQWOV.encStar_spec
#print axioms PQWOV.accepted_result_correct_v2
#print axioms PQWOV.ExampleV2.hgap_instance
#print axioms PQWOV.ExampleV2.hB_instance
#print axioms PQWOV.ExampleV2.hD_instance

-- T003 (core library)
#print axioms PQWOV.Lifting.int_eq_of_zmod_eq_of_small
#print axioms PQWOV.Lifting.chunks_telescope
#print axioms PQWOV.Lifting.enc_bound_of_relation
#print axioms PQWOV.Lifting.limb_product
#print axioms PQWOV.ole_triple_sum
#print axioms PQWOV.ole_triple_correct
#print axioms PQWOV.ole_then_beaver
#print axioms PQWOV.rippleA_bit
#print axioms PQWOV.csaRawA_bit
#print axioms PQWOV.rippleA_mod
#print axioms PQWOV.addManyA_bit
#print axioms PQWOV.decCircDirectA_bit
#print axioms PQWOV.decCircDirectA_decision
#print axioms PQWOV.modByMonic_negacyclic
#print axioms PQWOV.rq_coord_mul
#print axioms PQWOV.rq_coord_mul_int
#print axioms PQWOV.rq_coord_mul_bound
-- T004
#print axioms PQWOV.accepted_result_correct_v3
#print axioms PQWOV.accepted_result_correct_v3_iff
#print axioms PQWOV.ballot_phase_coord_bound
#print axioms PQWOV.Gates.foldMul_correct
#print axioms PQWOV.Gates.foldLin_correct
#print axioms PQWOV.Gates.lin_const_case
#print axioms PQWOV.Gates.lin_single_case
-- T005
#print axioms PQWOV.Budget.ligero_qrom_union_t899
#print axioms PQWOV.Budget.sacrifice_qrom_kappa5
#print axioms PQWOV.Budget.pok_qrom_ell19
#print axioms PQWOV.Budget.pok_qrom_ell10_useless
#print axioms PQWOV.Budget.soundness_per_election
#print axioms PQWOV.Budget.correctness_per_election_qrom
#print axioms PQWOV.Budget.stat_budget_lifetime
#print axioms PQWOV.Budget.stat_budget_lifetime_v04_fails
-- T007: statistical, completeness and HNDL failure-event totals
#print axioms PQWOV.Budget.stat_budget_lifetime_all
#print axioms PQWOV.Budget.completeness_per_election
#print axioms PQWOV.Budget.hndl_per_election_cqrom
#print axioms PQWOV.Budget.hndl_lifetime_cqrom
#print axioms PQWOV.Budget.hndl_per_election_cclassical
#print axioms PQWOV.Budget.hndl_lifetime_cclassical
