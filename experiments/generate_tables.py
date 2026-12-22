"""Generate paper tables from the recorded benchmark matrix."""
import argparse
import json, os, statistics as st

ROOT = os.path.join(os.path.dirname(__file__), "..")
parser = argparse.ArgumentParser(description="Generate manuscript tables from published benchmark data.")
parser.add_argument("--output-dir", default=os.path.join(ROOT, "paper", "tables"))
TAB = parser.parse_args().output_dir
RAW = os.path.join(ROOT, "data", "benchmarks", "i7-14650hx-wsl2")
os.makedirs(TAB, exist_ok=True)


def load(name):
    p = os.path.join(RAW, name)
    return [json.loads(l) for l in open(p) if l.strip()] if os.path.exists(p) else []


e4 = [r for r in load("trustee-sessions.jsonl") if not r.get("failed")]
e4_failed = [r for r in load("trustee-sessions.jsonl") if r.get("failed")]
pipe = [r for r in load("baseline-pipeline.jsonl") if not r.get("failed")]
e3 = load("ballot-proofs.jsonl")
e5 = load("input-consistency-proofs.jsonl")
e1 = load("dealer-sessions.jsonl")
budget = json.load(open(os.path.join(ROOT, "data", "security-bounds", "protocol-budget.json")))
RAW6 = RAW
def load6(name):
    p = os.path.join(RAW6, name)
    return [json.loads(l) for l in open(p) if l.strip()] if os.path.exists(p) else []
wire6 = [r for r in load6("compact-encoding.jsonl") if not r.get("failed")]
bw6 = [r for r in load6("bandwidth.jsonl") if not r.get("failed")]
pipe6 = [r for r in load6("sealed-board-pipeline.jsonl") if not r.get("failed")]
failed6 = [r for f in ("compact-encoding.jsonl", "bandwidth.jsonl", "sealed-board-pipeline.jsonl") for r in load6(f) if r.get("failed")]


def ph(r, k, f="secs"):
    return r["phases"].get(k, {}).get(f, 0.0)


def online(r):
    return sum(ph(r, k) for k in ("4_commit", "5_sacrifice", "6_beaver", "7_proof0", "8_output"))


def session_secs(r):
    """trustee session: everything after the ballot/aggregate phase (DKG excluded)."""
    return r["secs_total"] - ph(r, "2_ballots_aggregate") - ph(r, "1_dkg") - ph(r, "0_setup")


def med(xs):
    return st.median(xs) if xs else float("nan")


def sel(rows, **kw):
    return [r for r in rows if all(r.get(k) == v for k, v in kw.items())]


def fmt(x, d=1):
    return f"{x:.{d}f}"


def mmm(xs, d=1):
    if not xs:
        return "--"
    if len(xs) == 1:
        return fmt(xs[0], d)
    return f"{fmt(med(xs), d)} [{fmt(min(xs), d)}, {fmt(max(xs), d)}]"


VARS = [("v04", "v0.4"), ("v05ext", "v0.5-ext"), ("v05", "v0.5")]
COL = {"v05": "#257de0", "v05ext": "#f47230", "v04": "#00b894"}   # validated slots 1-3
HATCH = {"v05": "", "v05ext": "//", "v04": "\\\\"}
TXT, TXT2, GRID = "#191919", "#666666", "#e3e3e3"
KEYS = [("K3", 3), ("K5", 5), ("K9", 9)]

# ------------------------------------------------------------------ number macros
macros = {}
def K(exp, var, field):
    rs = sel(e4, exp=exp, variant=var)
    if field == "time":
        return [session_secs(r) for r in rs]
    if field == "net":
        return [r["network_bytes_total"] / 1e9 for r in rs]
    if field == "off":
        return [ph(r, "3_offline_ole") for r in rs]
for exp, a in KEYS:
    nm = {3: "Three", 5: "Five", 9: "Nine"}[a]
    for var, suf in (("v05", ""), ("v05ext", "Ext"), ("v04", "Vfour")):
        t, nt = K(exp, var, "time"), K(exp, var, "net")
        macros[f"K{nm}Time{suf}"] = fmt(med(t), 1) if t else "--"
        macros[f"K{nm}Net{suf}"] = fmt(med(nt), 2) if nt else "--"
for a, nm in ((3, "Three"), (9, "Nine")):
    tv5, tv4 = K(f"K{a}", "v05", "time"), K(f"K{a}", "v04", "time")
    nv5, nv4 = K(f"K{a}", "v05", "net"), K(f"K{a}", "v04", "net")
    macros[f"Speed{nm}"] = fmt(med(tv4) / med(tv5), 1) if tv5 and tv4 else "--"
    macros[f"Traffic{nm}"] = fmt(med(nv4) / med(nv5), 1) if nv5 and nv4 else "--"
q3 = sel(e4, exp="Q", a=3)
macros["QThreeTime"] = fmt(med([session_secs(r) for r in q3]), 1) if q3 else "--"
macros["QThreeNet"] = fmt(med([r["network_bytes_total"] / 1e9 for r in q3]), 2) if q3 else "--"
p1024_t5 = [r for r in pipe if r["n"] == 1024 and r["a"] == 3]
p1024_t6 = [r for r in pipe6 if r["n"] == 1024 and r["a"] == 3]
p1024 = p1024_t6 or p1024_t5
def pb(r, k):
    return (r.get("board") or {}).get(k, 0.0)
macros["PipeTotal"] = fmt(med([r["secs_total"] for r in p1024]), 0) if p1024 else "--"
macros["PipeGen"] = fmt(med([pb(r, "secs_ballot_gen_wall") for r in p1024]), 0) if p1024 else "--"
macros["PipeAdmit"] = fmt(med([pb(r, "secs_admission_wall") for r in p1024]), 0) if p1024 else "--"
macros["PipeAudit"] = fmt(med([pb(r, "secs_board_audit_wall") for r in p1024]), 0) if p1024 else "--"
macros["PipeSession"] = fmt(med([session_secs(r) for r in p1024]), 1) if p1024 else "--"
lw64 = [r for r in e3 if r["lw"] == 64]
macros["BallotProof"] = fmt(med([r["proof_bytes"] / 2**20 for r in lw64]), 2)
macros["BallotProve"] = fmt(med([r["secs_prove"] for r in lw64]), 2)
macros["BallotVerify"] = fmt(med([r["secs_verify"] for r in lw64]), 2)
macros["BthreebProof"] = fmt(med([r["proof_bytes"] / 1e6 for r in e5]), 2)
tp = [max(r["metrics"]["proof_bytes_per_party"]) / 1e6 for r in e1 if r.get("variant") == "v05"]
macros["TrusteeProofMin"] = fmt(min(tp), 2) if tp else "--"
macros["TrusteeProofMax"] = fmt(max(tp), 2) if tp else "--"
g8 = {r["a"]: r for r in sel(e4, exp="G", n=1024, lw=8)}
macros["TranscriptThree"] = fmt(g8[3]["public_transcript_bytes"] / 1e6, 1) if 3 in g8 else "--"
macros["TranscriptNine"] = fmt(g8[9]["public_transcript_bytes"] / 1e6, 1) if 9 in g8 else "--"
bp = {c: budget[c]["by_property"] for c in ("C_CLASSICAL", "C_QROM")}
macros["CorrAdvClassical"] = str(bp["C_CLASSICAL"]["correctness"]["classical_rom_T=2^64"])
macros["CorrAdvQrom"] = str(bp["C_CLASSICAL"]["correctness"]["qrom_T=2^64"])
macros["CorrWorkQ"] = str(bp["C_CLASSICAL"]["correctness"]["qrom_strict_work_bits"])
assert bp["C_CLASSICAL"]["correctness"] == bp["C_QROM"]["correctness"]      # independent of ell
macros["PokAdvTen"] = str(bp["C_CLASSICAL"]["ole_proofs_privacy"]["classical_rom_T=2^64"])
macros["PokWorkTen"] = str(bp["C_CLASSICAL"]["ole_proofs_privacy"]["classical_work_bits"])
macros["PokAdvQNineteen"] = str(bp["C_QROM"]["ole_proofs_privacy"]["qrom_T=2^64"])
macros["PokWorkQNineteen"] = str(bp["C_QROM"]["ole_proofs_privacy"]["qrom_strict_work_bits"])
macros["StatLifetime"] = str(budget["privacy_statistical"]["lifetime_total"])
macros["PipeStore"] = fmt(med([pb(r, "store_bytes") / 1e9 for r in p1024]), 2) if p1024 else "--"
def sess_med(rs):
    return fmt(med([session_secs(r) for r in rs]), 1) if rs else "--"
w3_old = sel(e4, exp="K3", variant="v05")
w3_new = sel(wire6, exp="W3")
macros["WireThreeOld"] = fmt(med([r["public_transcript_bytes"] / 1e6 for r in w3_old]), 1) if w3_old else "--"
macros["WireThreeNew"] = fmt(med([r["public_transcript_bytes"] / 1e6 for r in w3_new]), 1) if w3_new else "--"
w9_old, w9_new = sel(e4, exp="K9", variant="v05"), sel(wire6, exp="W9")
macros["WireNineOld"] = fmt(med([r["public_transcript_bytes"] / 1e6 for r in w9_old]), 1) if w9_old else "--"
macros["WireNineNew"] = fmt(med([r["public_transcript_bytes"] / 1e6 for r in w9_new]), 1) if w9_new else "--"
for a, nm in ((3, "Three"), (5, "Five"), (9, "Nine")):
    macros[f"Bw{nm}Gig"] = sess_med([r for r in bw6 if r["a"] == a and r.get("bw_mbps") == 1000])
    macros[f"Bw{nm}Hundred"] = sess_med([r for r in bw6 if r["a"] == a and r.get("bw_mbps") == 100])
macros["PipePeakOld"] = fmt(med([r["peak_rss_kb"]["hub"] / 1e6 for r in p1024_t5]), 1) if p1024_t5 else "--"
macros["PipePeakNew"] = fmt(med([r["peak_rss_kb"]["hub"] / 1e6 for r in p1024_t6]), 1) if p1024_t6 else "--"
macros["NumRunsAll"] = str(len(e4) + len(pipe) + len(wire6) + len(bw6) + len(pipe6) + len(e4_failed) + len(failed6))
assert all(r.get("ok") for r in e4 + pipe + wire6 + bw6 + pipe6), "a run decided incorrectly"
assert not any(r.get("abort") for r in e4 + pipe + wire6 + bw6 + pipe6), "a run aborted"
for cfg, nm in (("C_CLASSICAL", "Classical"), ("C_QROM", "Qrom")):
    he = budget["hndl_events"][cfg]
    macros[f"HndlElec{nm}"] = str(he["per_election_total"])
    macros[f"HndlLife{nm}"] = str(he["lifetime_total"])
macros["LeanAudited"] = str(sum(1 for f in ("lean/PQWOV/Audit.lean", "lean/PQWOVProb/Audit.lean")
                                for l in open(os.path.join(ROOT, f)) if l.startswith("#print axioms") and "PQWOVPaper." not in l))
allrun = e4 + pipe
macros["NumRuns"] = str(len(allrun) + len(e4_failed))
macros["NumRunsCorrect"] = str(sum(1 for r in allrun if r.get("ok")))
macros["NumRunsAbort"] = str(sum(1 for r in allrun if r.get("abort")))
with open(os.path.join(TAB, "numbers.tex"), "w") as f:
    f.write("% generated by experiments/generate_tables.py -- do not edit\n")
    for k, v in sorted(macros.items()):
        f.write(f"\\newcommand{{\\{k}}}{{{v}}}\n")

# ------------------------------------------------------------------ tables
def write(name, s):
    open(os.path.join(TAB, name), "w").write("% generated by experiments/generate_tables.py\n" + s)

rows = []
for exp, a in KEYS:
    for var, lab in VARS:
        rs = sel(e4, exp=exp, variant=var)
        if not rs:
            continue
        rows.append(f"{a} & {lab} & {len(rs)} & {mmm([session_secs(r) for r in rs])} & {mmm([ph(r, '3_offline_ole') for r in rs])} & {fmt(med([online(r) for r in rs]), 1)} & "
                    f"{fmt(med([r['network_bytes_total'] / 1e9 for r in rs]), 2)} & {fmt(med([r['public_transcript_bytes'] / 1e6 for r in rs]), 1)} & "
                    f"{fmt(med([r['peak_rss_kb']['trustee_max'] / 1e3 for r in rs]), 0)} \\\\")
write("variants.tex", r"""\begin{table}[t]\centering
\caption{Trustee session for $n=1024$, $L_w=64$ at 50\,ms RTT (C-CLASSICAL): median [min, max] over the
runs listed. The session runs from the start of preprocessing to the auditor's verdict (DKG and
ballot encryption excluded). Network counts every byte on the relay's links (sent to the relay
plus forwarded by it); peak memory is the largest trustee's resident set.}\label{tab:variants}
\scriptsize\setlength{\tabcolsep}{3pt}
\begin{adjustbox}{max width=\linewidth}\begin{tabular}{@{}rlrllrrrr@{}}\toprule
$a$ & variant & runs & session (s) & preproc.\ (s) & online (s) & net (GB) & transcript (MB) & trustee RSS (MB)\\\midrule
""" + "\n".join(rows) + r"""
\bottomrule\end{tabular}\end{adjustbox}\end{table}
""")

prow = []
for r in sorted(pipe6 or pipe, key=lambda r: (r["n"], r["a"], r["rtt_ms"], r["rep"])):
    prow.append(f"{r['n']} & {r['a']} & {r['rtt_ms']} & {fmt(pb(r, 'secs_ballot_gen_wall'), 1)} & {fmt(pb(r, 'secs_admission_wall'), 1)} & "
                f"{fmt(pb(r, 'secs_board_audit_wall'), 1)} & {fmt(ph(r, '1_dkg'), 2)} & {fmt(session_secs(r), 1)} & {fmt(r['secs_total'], 1)} & "
                f"{fmt(pb(r, 'store_bytes') / 1e6, 0)} & {fmt(r['peak_rss_kb']['hub'] / 1e6, 1)} & {'yes' if r['ok'] else 'no'} \\\\")
write("pipeline.tex", r"""\begin{table}[t]\centering
\caption{End-to-end pipeline (v0.5 with compact openings, $L_w=64$): registration, proof-carrying ballots under the
joint key (4 threads), admission with parallel verification, seal, independent board audit
(4 threads, streaming), DKG and the trustee session bound to the sealed board. Times in seconds;
storage is the content-addressed ballot store; peak is the coordinator's resident set (it plays
voters, publisher and board auditor).}\label{tab:pipeline}
\scriptsize\setlength{\tabcolsep}{3pt}
\begin{adjustbox}{max width=\linewidth}\begin{tabular}{@{}rrrrrrrrrrrl@{}}\toprule
$n$ & $a$ & RTT & ballots & admit & audit & DKG & session & total & store (MB) & peak (GB) & correct\\\midrule
""" + "\n".join(prow) + r"""
\bottomrule\end{tabular}\end{adjustbox}\end{table}
""")

grow = []
for r in sorted(sel(e4, exp="G"), key=lambda r: (r["a"], r["n"], r["lw"])):
    grow.append(f"{r['n']} & {r['lw']} & {r['a']} & {r['gates']} & {fmt(ph(r, '1_dkg'), 2)} & {fmt(session_secs(r), 1)} & {fmt(ph(r, '3_offline_ole'), 1)} & "
                f"{fmt(online(r), 1)} & {fmt(r['secs_audit'], 2)} & {fmt(r['network_bytes_total'] / 1e9, 2)} & {fmt(r['public_transcript_bytes'] / 1e6, 1)} & "
                f"{r['peak_rss_kb']['trustee_max'] // 1000} \\\\")
write("grid.tex", r"""\begin{table}[p]\centering
\caption{v0.5 grid at zero RTT, single runs (C-CLASSICAL). Times in seconds; the session
excludes DKG and ballot encryption; RSS is the largest trustee's peak resident set.}\label{tab:grid}
\scriptsize\setlength{\tabcolsep}{3pt}
\begin{adjustbox}{max width=\linewidth}\begin{tabular}{@{}rrrrrrrrrrrr@{}}\toprule
$n$ & $L_w$ & $a$ & gates & DKG & session & preproc. & online & audit & net (GB) & transcript (MB) & RSS (MB)\\\midrule
""" + "\n".join(grow) + r"""
\bottomrule\end{tabular}\end{adjustbox}\end{table}
""")

urow = []
for a in (3, 5, 9):
    for lw in (8, 64, 256):
        g = sel(e4, exp="G", n=1024, lw=lw, a=a)
        if not g:
            continue
        G = g[0]["gates"]
        e_tr, e_b = 2 * G, -(-2 * G // 16384)
        f_tr, f_b = 6 * G, -(-6 * G // 16384)
        urow.append(f"{a} & {lw} & {G} & {e_tr} & {e_b} & {100 * e_tr / (16384 * e_b):.1f}\\% & {f_tr} & {f_b} & {100 * f_tr / (16384 * f_b):.1f}\\% \\\\")
write("utilization.tex", r"""\begin{table}[t]\centering
\caption{OLE batch utilisation at $n=1024$ (16384 slots per batch). The extension-field mode needs
$2G$ triples over $\F_{p^5}$ (five ciphertexts per batch); the base-field mode needs $6G$ triples
over $\F_p$ (one ciphertext per batch).}\label{tab:util}
\scriptsize
\begin{adjustbox}{max width=\linewidth}\begin{tabular}{@{}rrrrrrrrr@{}}\toprule
 & & & \multicolumn{3}{c}{$\F_{p^5}$ (v0.4)} & \multicolumn{3}{c}{$\F_p$, $\kappa=5$ (v0.5)}\\\cmidrule(lr){4-6}\cmidrule(l){7-9}
$a$ & $L_w$ & $G$ & triples & batches & used & triples & batches & used\\\midrule
""" + "\n".join(urow) + r"""
\bottomrule\end{tabular}\end{adjustbox}\end{table}
""")

brow = []
for lw in sorted({r["lw"] for r in e3}):
    rs = [r for r in e3 if r["lw"] == lw]
    brow.append(f"{lw} & {fmt(rs[0]['proof_bytes'] / 2**20, 3)} & 64 & {mmm([r['secs_prove'] for r in rs], 2)} & {mmm([r['secs_verify'] for r in rs], 3)} \\\\")
write("ballots.tex", r"""\begin{table}[t]\centering
\caption{One ballot (full relation, depth-20 registration tree, $t=899$; single core; five runs).}\label{tab:ballots}
\scriptsize
\begin{adjustbox}{max width=\linewidth}\begin{tabular}{@{}rrrll@{}}\toprule
$L_w$ & proof (MiB) & ciphertext (KiB) & prove (s) & verify (s)\\\midrule
""" + "\n".join(brow) + r"""
\bottomrule\end{tabular}\end{adjustbox}\end{table}
""")

b3 = []
for r in sorted(e5, key=lambda r: (r["a"], r["lw"])):
    ours = [max(x["metrics"]["proof_bytes_per_party"]) / 1e6 for x in e1 if x.get("variant") == "v05" and x["lw"] == r["lw"] and x["metrics"].get("gates") and x["params"]["a"] == r["a"]]
    b3.append(f"{r['a']} & {r['lw']} & {fmt(r['proof_bytes'] / 1e6, 2)} & {fmt(ours[0], 2) if ours else '--'} \\\\")
write("b3b.tex", r"""\begin{table}[t]\centering
\caption{Per-trustee proof size (MB, $n=1024$): the B3b component (input consistency only, no MPC
openings) versus the complete PA-DtD trustee proof of v0.5 (both shots, all openings).}\label{tab:b3b}
\scriptsize
\begin{adjustbox}{max width=\linewidth}\begin{tabular}{@{}rrrr@{}}\toprule
$a$ & $L_w$ & B3b component & PA-DtD trustee\\\midrule
""" + "\n".join(b3) + r"""
\bottomrule\end{tabular}\end{adjustbox}\end{table}
""")

wr = []
for exp, a in (("3", 3), ("5", 5), ("9", 9)):
    old = sel(e4, exp=f"K{exp}", variant="v05")
    new = sel(wire6, exp=f"W{exp}")
    if not new:
        continue
    wr.append(f"{a} & {len(old)} / {len(new)} & {fmt(med([r['public_transcript_bytes'] / 1e6 for r in old]), 2)} & {fmt(med([r['public_transcript_bytes'] / 1e6 for r in new]), 2)} & "
              f"{fmt(med([r['network_bytes_total'] / 1e9 for r in old]), 3)} & {fmt(med([r['network_bytes_total'] / 1e9 for r in new]), 3)} & "
              f"{mmm([session_secs(r) for r in old])} & {mmm([session_secs(r) for r in new])} \\\\")
write("wire.tex", r"""\begin{table}[t]\centering
\caption{Compact encoding of base-field openings (8 instead of 40 bytes per value): v0.5 runs of
\cref{tab:variants} versus the same configuration with compact openings ($n=1024$, $L_w=64$, 50\,ms
RTT). Transcript is the auditor's public record; relay traffic counts both directions.}\label{tab:wire}
\scriptsize\setlength{\tabcolsep}{3pt}
\begin{adjustbox}{max width=\linewidth}\begin{tabular}{@{}rrrrrrll@{}}\toprule
 & & \multicolumn{2}{c}{transcript (MB)} & \multicolumn{2}{c}{relay (GB)} & \multicolumn{2}{c}{session (s)}\\\cmidrule(lr){3-4}\cmidrule(lr){5-6}\cmidrule(l){7-8}
$a$ & runs & v0.5 & compact & v0.5 & compact & v0.5 & compact\\\midrule
""" + "\n".join(wr) + r"""
\bottomrule\end{tabular}\end{adjustbox}\end{table}
""")
br = []
for a in (3, 5, 9):
    unl = sel(wire6, exp=f"W{a}")
    g = [r for r in bw6 if r["a"] == a and r.get("bw_mbps") == 1000]
    h = [r for r in bw6 if r["a"] == a and r.get("bw_mbps") == 100]
    if not (g or h):
        continue
    off = lambda rs: fmt(med([ph(r, "3_offline_ole") for r in rs]), 1) if rs else "--"
    br.append(f"{a} & {mmm([session_secs(r) for r in unl])} & {mmm([session_secs(r) for r in g])} & {mmm([session_secs(r) for r in h])} & "
              f"{off(unl)} / {off(g)} / {off(h)} \\\\")
write("bw.tex", r"""\begin{table}[t]\centering
\caption{Trustee session with every party's connection to the relay paced by the kernel at the
given rate in both directions ($n=1024$, $L_w=64$, 50\,ms RTT, compact openings; median [min, max]
of three runs; the unpaced column repeats \cref{tab:wire}). Single-machine emulation, not a wide-area
measurement.}\label{tab:bw}
\scriptsize\setlength{\tabcolsep}{3pt}
\begin{adjustbox}{max width=\linewidth}\begin{tabular}{@{}rllll@{}}\toprule
$a$ & unpaced (s) & 1\,Gbit/s (s) & 100\,Mbit/s (s) & preprocessing (s): unpaced / 1\,G / 100\,M\\\midrule
""" + "\n".join(br) + r"""
\bottomrule\end{tabular}\end{adjustbox}\end{table}
""")

hc, hq = budget["hndl_events"]["C_CLASSICAL"], budget["hndl_events"]["C_QROM"]
EVROWS = [
    ("ext_ligero", r"$\varepsilon_{\mathrm{ext}}$: Ligero proof accepted, witness not extractable", r"$(q_1+N_{\mathrm{L}})\,\varepsilon_{\mathrm{rbr}}$"),
    ("ext_ole_proofs", r"$\varepsilon_{\mathrm{ext}}$: OLE proof accepted, rewinding fails", r"$(q_1+N_{\mathrm{PoK}})\,((2n)^{-\ell}+\varepsilon^{\mathrm{PRG}})$"),
    ("sacrifice", r"$\varepsilon_{\mathrm{sac}}$: deviated triple passes all $\kappa$ checks", r"$(q_1+N_{\mathrm{G}})\,p^{-\kappa}$"),
    ("prog_prior_query", r"$\varepsilon_{\mathrm{prog}}$: $A_1$ queried a programmed point first", r"$q_1N_{\mathrm{prog}}2^{-256}$"),
    ("prog_collision", r"$\varepsilon_{\mathrm{prog}}$: two programmed points collide", r"$N_{\mathrm{prog}}^2\,2^{-256}$"),
    ("hash_collisions", r"$\varepsilon_{\mathrm{coll}}$: SHA-512 or Poseidon2 collision", r"$q_1^2(2^{-512}+2^{-384})$"),
    ("completeness_abort", r"$\varepsilon_{\mathrm{abort}}$: honest proof exceeds a verification bound", r"$N_{\mathrm{S}}\,2^{-130.4}$"),
    ("statistical", r"$\varepsilon_{\mathrm{stat}}$: simulated messages", r"statistical rows of \cref{tab:budget}"),
    ("leaf_search_q2", r"$\varepsilon_{\mathrm{leaf}}$: $A_2$ finds an unopened leaf", r"$M q_2^2\,2^{-1088}$"),
]
hrows = []
for key, label, form in EVROWS:
    hrows.append(f"{label} & {form} & {hc['per_election'][key]:.1f} & {hc['lifetime_2^20'][key]:.1f} & {hq['per_election'][key]:.1f} & {hq['lifetime_2^20'][key]:.1f} \\\\")
hrows.append(r"\midrule\multicolumn{2}{@{}l}{total (without RLWE and PRG advantages)} & " + f"{hc['per_election_total']:.1f} & {hc['lifetime_total']:.1f} & {hq['per_election_total']:.1f} & {hq['lifetime_total']:.1f}" + r" \\")
write("hndl.tex", r"""\begin{table}[t]\centering
\caption{Failure events in the HNDL advantage (\cref{thm:hndl}), $\log_2$, at cumulative budgets
$q_1=2^{64}$ classical queries of $A_1$ and $q_2=2^{64}$ quantum queries of $A_2$, evaluated for $1$
election (at most $16$ sessions) and over $2^{20}$ sequential elections. $N_{\mathrm{L}}$,
$N_{\mathrm{PoK}}$, $N_{\mathrm{G}}$, $N_{\mathrm{S}}$, $N_{\mathrm{prog}}$, $M$: cumulative Ligero
proofs, OLE proofs, gates, sessions, programmed points ($\le 2^{31}$/election, empirical squeeze bound),
and salted leaves ($\le 2^{25}$/election) over the horizon; $n=2^{14}$ is the OLE ring dimension.
Soundness-type rows use the union form $(q_1+N)\varepsilon$.}\label{tab:hndl}
\scriptsize\setlength{\tabcolsep}{3pt}
\begin{tabular}{@{}>{\raggedright\arraybackslash}p{4.3cm}>{\raggedright\arraybackslash}p{3.3cm}rrrr@{}}\toprule
& & \multicolumn{2}{c}{C-CLASSICAL} & \multicolumn{2}{c@{}}{C-QROM}\\\cmidrule(lr){3-4}\cmidrule(l){5-6}
Event & Bound & election & $2^{20}$ & election & $2^{20}$\\\midrule
""" + "\n".join(hrows) + r"""
\bottomrule\end{tabular}\end{table}
""")

cc, cq = budget["C_CLASSICAL"], budget["C_QROM"]
ps = budget["privacy_statistical"]
c64, q64 = cq["classical_rom"]["T=2^64"], cq["qrom"]["T=2^64"]
corr = cc["by_property"]["correctness"]
p10, p19 = cc["by_property"]["ole_proofs_privacy"], cq["by_property"]["ole_proofs_privacy"]
write("budget.tex", r"""\begin{table}[t]\centering
\caption{Concrete budget, worst case $a=9$, $n=1024$, $L_w=256$ ($\log_2$), grouped by the property
each term protects. Advantages at $2^{64}$ oracle queries per election (QROM rows: total and point
bound $2^{64}$); work factor $W=\min_{t\le128}\bigl(t-\log_2\min(1,\mathrm{Adv}(2^t))\bigr)$, so
$W\ge128$ means $\mathrm{Adv}(2^t)\le2^{t-128}$ for every $t\le128$. Soundness rows use the per-proof
union $k(q+1)\varepsilon$. Statistical terms are independent of the adversary.}\label{tab:budget}
\scriptsize\setlength{\tabcolsep}{3pt}
\begin{adjustbox}{max width=\linewidth}\begin{tabular}{@{}lrr@{}}\toprule
Term (per election) & classical ROM & QROM\\\midrule
\multicolumn{3}{@{}l}{\emph{Accepted-result correctness} (both configurations)}\\
\quad Ligero union over 1051 proofs ($t=899$) & """ + f"{c64['ligero_union']} & {q64['ligero_union']}" + r""" \\
\quad sacrifice, $\F_p$, $\kappa=5$ & """ + f"{c64['sacrifice_kappa5']} & {q64['sacrifice_kappa5']}" + r""" \\
\quad SHA-512 / Poseidon2 collisions & """ + f"{c64['sha512_collision']} / {c64['poseidon2_generic_collision']} & {q64['sha512_collision']} / {q64['poseidon2_generic_collision']}" + r""" \\
\quad work factor & """ + f"{corr['classical_work_bits']} & {corr['qrom_strict_work_bits']}" + r""" \\\midrule
\multicolumn{3}{@{}l}{\emph{OLE proofs} (extraction in the privacy proofs)}\\
\quad $\ell=10$ (C-CLASSICAL): advantage / work & """ + f"{p10['classical_rom_T=2^64']} / {p10['classical_work_bits']} & {p10['qrom_T=2^64']} / {p10['qrom_strict_work_bits']} (no claim)" + r""" \\
\quad $\ell=19$ (C-QROM): advantage / work & """ + f"{p19['classical_rom_T=2^64']} / {p19['classical_work_bits']} & {p19['qrom_T=2^64']} / {p19['qrom_strict_work_bits']}" + r""" \\\midrule
\multicolumn{3}{@{}l}{\emph{Statistical} (privacy), $\varepsilon=2^{-170}$}\\
\quad circuit privacy / PoK leakage (per session) & \multicolumn{2}{r}{""" + f"{ps['per_session']['circuit_privacy']} / {ps['per_session']['pok_leakage_lemma']}" + r"""} \\
\quad sampling (exact samplers) & \multicolumn{2}{r}{0} \\
\quad per session / election / $2^{20}$ elections & \multicolumn{2}{r}{""" + f"{ps['per_session_total']} / {ps['per_election_total']} / {ps['lifetime_total']}" + r"""} \\
\bottomrule\end{tabular}\end{adjustbox}\end{table}
""")
