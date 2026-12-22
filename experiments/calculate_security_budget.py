#!/usr/bin/env python3
"""Whole-protocol concrete security budget for PQ-WOV v0.5 (spec §26.3, docs/security-budget-derivation.md).

Configurations (same protocol, different proof repetitions for the OLE PoKs):
  C-CLASSICAL  l = 10   classical ROM claims only
  C-QROM       l = 19   QROM-strict configuration (correctness against active quantum adversaries)
Both: t = 899 Ligero columns over F_{p^5}, SHA-512, F_p decision MPC with kappa = 5 sacrifice checks,
Pi_MalOLE with exact samplers and smoothing error eps = 2^-170.

Kept separate, as required (task 基域会话实验 §4):
  * success probability at a fixed query budget T (classical ROM: linear forms; QROM: CMS19 forms),
  * strict work factor (min over T <= 2^128 of T - log2 Adv(T)), QROM only,
  * statistical distance (independent of the adversary's power),
  * computational attack cost (lattice-estimator / generic hash bounds) -- NOT an advantage,
  * per session, per election (<= R sessions after aborts) and lifetime (2^20 elections).
Worst case over the evaluated grid: a = 9 trustees, n = 1024 ballots, L_w = 256 (G = 7551 gates),
B = 3 OLE batches (F_p mode).
Usage: python3 experiments/calculate_security_budget.py
"""
import json, math, os, sys
import ligero_bounds as qp

LOG_P = math.log2(2**64 - 2**32 + 1)
A, N_BALLOTS, G, B = 9, 1024, 7551, 3
K_PROOFS = N_BALLOTS + 3 * A           # ballots + key proof + two shots per trustee
N_POK = A + A * (A - 1)                # PoK1 per party + PoK2 per ordered pair
KAPPA = 5
TWO_N = 2 * 16384
SESSIONS_PER_ELECTION = 16
ELECTIONS = 2**20
EPS_SMOOTH = -170
LAM = 512                              # SHA-512 output bits


def l2(x):
    return math.log2(x) if x > 0 else float("-inf")


def l2sum(*xs):
    s = sum(2.0 ** x for x in xs if x > -1e9)
    return math.log2(s) if s > 0 else float("-inf")


def ligero_eps(t=899):
    return qp.ligero_rbr(4096, 2048, t, 5)[0]


def soundness(T, ell, qrom):
    """log2 advantages at T queries (per election)."""
    eps_rbr = ligero_eps()
    eps_pok = -ell * math.log2(TWO_N)
    if qrom:
        lig = l2(K_PROOFS) + l2(6) + l2sum(2 * T + eps_rbr, l2(4) + 3 * T - LAM)
        sac = -KAPPA * LOG_P + 2 * l2(1 + 2 * 2.0 ** T)            # repeatedSacrificeGrind_le, q = Q = T
        pok = l2(N_POK) + l2(6) + l2sum(2 * T + eps_pok, l2(4) + 3 * T - LAM)
        sha = 3 * T - LAM                                         # BHT-type quantum collision bound
        pos = 3 * T - 384                                         # Poseidon2 384-bit digests (generic)
    else:
        lig = l2(K_PROOFS) + l2sum(T + eps_rbr, 2 * T - LAM)
        sac = l2(2.0 ** T + 1) - KAPPA * LOG_P                    # one challenge vector per query
        pok = l2(N_POK) + l2(2.0 ** T + 1) + eps_pok
        sha = 2 * T - LAM
        pos = 2 * T - 384
    total = l2sum(lig, sac, pok, sha, pos)
    return {"ligero_union": round(lig, 1), "sacrifice_kappa5": round(sac, 1), "ole_poks": round(pok, 1),
            "sha512_collision": round(sha, 1), "poseidon2_generic_collision": round(pos, 1), "total": round(total, 1)}


def strict_work(ell, qrom=True):
    """min over T <= 2^128 of T - log2 Adv(T), with Adv capped at 1 (a probability); >= 128 means
    Adv(T) <= T/2^128 for every T <= 2^128. QROM forms (qrom=True) or classical ROM forms."""
    return round(min(T - min(soundness(T, ell, qrom)["total"], 0.0) for T in range(1, 129)), 1)


CORRECTNESS_TERMS = ("ligero_union", "sacrifice_kappa5", "sha512_collision", "poseidon2_generic_collision")
POK_TERMS = ("ole_poks",)


def split_work(ell, qrom, keys):
    """Work factor (as strict_work) restricted to the listed soundness terms."""
    return round(min(T - min(l2sum(*[soundness(T, ell, qrom)[k] for k in keys]), 0.0) for T in range(1, 129)), 1)


def split(ell):
    """基域会话实验 review (R1-3): accepted-result correctness uses only the Ligero proofs, the sacrifice and
    hash collision resistance; the OLE proofs enter only the privacy argument (extraction of the
    OLE inputs). Report the two groups separately."""
    out = {}
    for name, keys in (("correctness", CORRECTNESS_TERMS), ("ole_proofs_privacy", POK_TERMS)):
        out[name] = {
            "terms": list(keys),
            "classical_rom_T=2^64": round(l2sum(*[soundness(64, ell, False)[k] for k in keys]), 1),
            "qrom_T=2^64": round(l2sum(*[soundness(64, ell, True)[k] for k in keys]), 1),
            "classical_work_bits": split_work(ell, False, keys),
            "qrom_strict_work_bits": split_work(ell, True, keys),
        }
    return out


def privacy_statistical():
    eps = EPS_SMOOTH
    per_session = {
        # Thm 1 / Cor 2 of dCKKLMS24: 8*eps per smoothing application; one output per pair and
        # batch in F_p mode (5 per batch in the F_{p^5} mode, kept as the conservative count)
        "circuit_privacy": round(l2(8 * 5 * A * (A - 1) * B) + eps, 1),
        "pok_leakage_lemma": round(l2(2 * N_POK) + eps, 1),
        "ligero_iop_hvzk": "0 (perfect: k_dom - ell = 2048 >= 2t = 1798 masking budget, docs/multi-stage-commitment-proof.md)",
        # an unopened column has >= 64*13 bits of min-entropy from the masking (<= k_dom - ell columns
        # known) plus a 256-bit salt; quantum multi-target preimage search over M leaves: M q^2 / 2^H
        "salted_leaf_hiding_qrom_T64": round(l2(K_PROOFS * 16384) + 128 - (256 + 64 * 13), 1),
        "qrom_reprogramming_T64": round(l2(K_PROOFS * 4) + 0.5 * (64 - LAM), 1),
        "gaussian_sampling": "0 (exact samplers; only the PRG ChaCha20 remains, computational)",
        "uniform_field_sampling": "0 (exact rejection sampling, audit fix F1)",
    }
    num = [v for v in per_session.values() if isinstance(v, float)]
    s = l2sum(*num)
    return {
        "per_session": per_session,
        "per_session_total": round(s, 1),
        "per_election_total": round(s + l2(SESSIONS_PER_ELECTION), 1),
        "lifetime_total": round(s + l2(SESSIONS_PER_ELECTION) + l2(ELECTIONS), 1),
        "assumptions": {"sessions_per_election": SESSIONS_PER_ELECTION, "elections": "2^20", "eps": "2^-170"},
        "v04_eps_2^-140_for_comparison": {
            "circuit_privacy_per_session": round(l2(8 * 5 * A * (A - 1) * 1) - 140, 1),
            "lifetime_total": round(l2(8 * 5 * A * (A - 1) * 1) - 140 + l2(SESSIONS_PER_ELECTION) + l2(ELECTIONS), 1),
            "note": "Earlier baseline reported the PoK-leakage term as 2^-120.7 using eps = 2^-128 although its implementation used 2^-140 (audit F3)",
        },
    }


# 安全审计: programmed random-oracle points per election, measured (`mpnode`/`bench2` FS_SQUEEZES,
# data/security-bounds/random-oracle-call-counts.jsonl): 196,865 squeezes per ballot proof (L_w = 256), at most 7,216,550
# per trustee process and session at a = 9 (proving its key proof and both shots, deriving chi and
# verifying the others: an over-count), one SHA-512 per OLE proof. Over n = 1024 ballots and at most
# 16 sessions: 1024*196865 + 16*(9*7216550 + 81) = 1,240,774,256 < 2^31 per election.
SQUEEZES_BALLOT, SQUEEZES_TRUSTEE = 196865, 7216550
N_PROG = N_BALLOTS * SQUEEZES_BALLOT + SESSIONS_PER_ELECTION * (A * SQUEEZES_TRUSTEE + N_POK)
LOG_N_PROG = math.ceil(math.log2(N_PROG))            # = 31
N_L_ELEC = N_BALLOTS + SESSIONS_PER_ELECTION * 3 * A  # Ligero proofs per election, over all sessions
H_MIN = 256           # min-entropy of every programmed input (salted Merkle root; PoK first messages >= n log p)


def hndl_events(ell):
    """安全审计: every failure event in the HNDL advantage (Theorem 6), log2, for an execution adversary
    with q1 = 2^64 classical oracle queries in total and a later distinguisher with q2 = 2^64 quantum
    queries. Soundness-type events use the union form (q1 + N) * eps, where N counts every proof
    (or gate) the bound must cover: each oracle query hits its own bad set with probability <= eps.
    (Table 1 uses the looser per-proof form k * (q + 1) * eps.) Per election (<= 16 sessions) and
    over 2^20 elections."""
    T = 64
    eps_pok = -ell * math.log2(TWO_N)
    stat = privacy_statistical()
    comp = completeness()["honest_abort_probability_log2"]

    def events(log_elec):
        se = l2(SESSIONS_PER_ELECTION) + log_elec
        return {
            "prog_prior_query": T + LOG_N_PROG + log_elec - H_MIN,
            "prog_collision": 2 * (LOG_N_PROG + log_elec) - H_MIN,
            "ext_ligero": l2sum(T, l2(N_L_ELEC) + log_elec) + ligero_eps(),
            "ext_ole_proofs": l2sum(T, l2(N_POK) + se) + eps_pok,
            "sacrifice": l2sum(T, l2(G) + se) - KAPPA * LOG_P,
            "hash_collisions": l2sum(2 * T - LAM, 2 * T - 384),
            "completeness_abort": comp + se,
            "statistical": stat["per_election_total"] + log_elec,
            "leaf_search_q2": l2(N_L_ELEC * 16384) + log_elec + 2 * T - (256 + 64 * 13),
        }
    r = lambda d: {k: round(v, 1) for k, v in d.items()}
    ev, life = events(0), events(20)
    return {"programmed_points_per_election": N_PROG, "log2_bound_programmed_points": LOG_N_PROG,
            "ligero_proofs_per_election": N_L_ELEC, "salted_leaves_per_election": N_L_ELEC * 16384,
            "per_election": r(ev), "per_election_total": round(l2sum(*ev.values()), 1),
            "lifetime_2^20": r(life), "lifetime_total": round(l2sum(*life.values()), 1),
            "note": "plus the QPT advantages against RLWE (ballot/DKG key, OLE keys, OLE leakage instance) and "
                    "the PRG (ChaCha20: honest randomness and OLE challenge expansion), for reductions that run the "
                    "expected-polynomial-time classical simulation and then the distinguisher once"}


def completeness():
    # verification bounds use kappa*s tails with lambda_tail = 160: per checked coordinate <= 2^-160
    coords = 16384 * 3 * (19 * (1 + 3 * B) + A * (A - 1) * 19 * 4 * B)
    return {"per_coordinate": -160, "checked_coordinates_per_session_upper": coords,
            "honest_abort_probability_log2": round(l2(coords) - 160, 1)}


def main():
    out = {"method": __doc__.strip().splitlines()[0],
           "worst_case_instance": {"a": A, "n": N_BALLOTS, "L_w": 256, "gates": G, "batches": B, "bcs_proofs": K_PROOFS, "ole_poks": N_POK},
           "ligero_rbr_log2_t899": round(ligero_eps(), 1)}
    for name, ell in (("C_CLASSICAL", 10), ("C_QROM", 19)):
        out[name] = {
            "ell": ell,
            "classical_rom": {f"T=2^{T}": soundness(T, ell, False) for T in (64, 80, 128)},
            "qrom": {f"T=2^{T}": soundness(T, ell, True) for T in (64, 80, 128)},
            "qrom_strict_work_bits": strict_work(ell, True),
            "classical_work_bits": strict_work(ell, False),
            "by_property": split(ell),
        }
    out["privacy_statistical"] = privacy_statistical()
    out["hndl_events"] = {"C_CLASSICAL": hndl_events(10), "C_QROM": hndl_events(19)}
    out["completeness"] = completeness()
    out["computational_attack_cost_bits"] = {
        "note": "attack-cost estimates, not advantages (data/security-bounds/parameter-estimates.json)",
        "ballot_key_rlwe": {"classical": 216.6, "quantum": 205.1},
        "malole_key_rlwe": {"classical": 268.5, "quantum": 254.2},
        "malole_leakage_rlwe": {"classical": 270.0, "quantum": 256.4},
        "sha512": {"collision_classical": 256, "collision_quantum_BHT": 170.7, "preimage_quantum_grover": 256},
        "poseidon2_384": {"collision_classical": 192, "collision_quantum_BHT": 128, "algebraic_design_target_classical": 128},
        "chacha20_prg": {"key_bits": 256, "note": "deployment must seed from 256 bits of OS entropy (experiments use 64-bit seeds)"},
    }
    out["lean"] = "lean/PQWOV/Budget.lean (composition inequalities), lean/PQWOVProb/RepeatedSacrifice.lean (sacrifice bound)"
    print(json.dumps(out, indent=1))


if __name__ == "__main__":
    main()
