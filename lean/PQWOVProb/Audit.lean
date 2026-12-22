/- Axiom audit for the VCVio-based probability lemmas (run: `lake env lean PQWOVProb/Audit.lean`). -/
import PQWOVProb

#print axioms PQWOVProb.sacrifice_prob_le
#print axioms PQWOVProb.wins_prob_le
#print axioms PQWOVProb.fs_grinding_bound
#print axioms PQWOVProb.masked_uniform
#print axioms PQWOVProb.sub_mask_uniform
#print axioms PQWOVProb.openings_indep
-- T003
#print axioms PQWOVProb.disclosure_masking
#print axioms PQWOVProb.two_witness_indist
#print axioms PQWOVProb.statement_masking
#print axioms PQWOV.Qrom.markedAnswerAdvantage_le_of_isPointBound
#print axioms PQWOV.Qrom.sacrificePasses_card_le_one
#print axioms PQWOV.Qrom.sacrificeGrind_le
#print axioms PQWOVProb.stoppedOpenings_indep
#print axioms PQWOVProb.ole_share_uniform
#print axioms PQWOV.Qrom.sacrificeGrind_multigate_le
-- T005
#print axioms PQWOV.Qrom.repeatedPasses_card_le_one
#print axioms PQWOV.Qrom.repeated_sacrifice_prob_le
#print axioms PQWOV.Qrom.repeatedSacrificeGrind_le
#print axioms PQWOV.Qrom.repeatedSacrificeGrind_multigate_le
#print axioms PQWOVProb.sacrifice_openings_bijective
#print axioms PQWOVProb.reused_mask_reveals_difference
-- T006: general Fiat–Shamir check bound and the paper's public entry points
#print axioms PQWOV.Qrom.nonempty_not_bad
#print axioms PQWOV.Qrom.fsCheckGrind_le
#print axioms PQWOV.Qrom.repeatedSacrifice_fsCheck
#print axioms PQWOV.Qrom.polyBad_card_le
#print axioms PQWOV.Qrom.polyCheckGrind_le
#print axioms PQWOVPaper.contribution_zero_or_weight
#print axioms PQWOVPaper.shifted_topbit_is_decision
#print axioms PQWOVPaper.rounded_shares_exact
#print axioms PQWOVPaper.integer_lifting
#print axioms PQWOVPaper.decision_circuit_correct
#print axioms PQWOVPaper.gate_folding_correct
#print axioms PQWOVPaper.thm1_accepted_result_correct
#print axioms PQWOVPaper.thm2_repeated_sacrifice_qrom
#print axioms PQWOVPaper.thm2_repeated_sacrifice_qrom_multigate
#print axioms PQWOVPaper.sacrifice_one_passing_vector
#print axioms PQWOVPaper.fs_check_qrom
#print axioms PQWOVPaper.poly_check_qrom
#print axioms PQWOVPaper.sacrifice_openings_uniform
#print axioms PQWOVPaper.mask_reuse_leaks
#print axioms PQWOVPaper.abort_prefix_openings_independent
#print axioms PQWOVPaper.budget_correctness_qrom
#print axioms PQWOVPaper.budget_ole_proofs_qrom_ell19
#print axioms PQWOVPaper.budget_ole_proofs_qrom_ell10_useless
#print axioms PQWOVPaper.budget_statistical_lifetime
-- T007
#print axioms PQWOVPaper.budget_statistical_lifetime_all
#print axioms PQWOVPaper.budget_completeness_per_election
#print axioms PQWOVPaper.thm6_events_per_election_cqrom
#print axioms PQWOVPaper.thm6_events_lifetime_cqrom
#print axioms PQWOVPaper.thm6_events_per_election_cclassical
#print axioms PQWOVPaper.thm6_events_lifetime_cclassical
