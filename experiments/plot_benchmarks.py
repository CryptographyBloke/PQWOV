"""Generate the trustee-session and latency figures."""
from pathlib import Path
import argparse
import json
import statistics as st
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Patch

ROOT = Path(__file__).resolve().parents[1]
RAW5 = ROOT / "data" / "benchmarks" / "i7-14650hx-wsl2"
RAW6 = RAW5
parser = argparse.ArgumentParser(description="Regenerate the two measured figures.")
parser.add_argument("--output-dir", type=Path, default=ROOT / "paper" / "figures")
FIG = parser.parse_args().output_dir
FIG.mkdir(parents=True, exist_ok=True)


def load_jsonl(path: Path):
    return [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines() if line.strip()]


e4 = [r for r in load_jsonl(RAW5 / "trustee-sessions.jsonl") if not r.get("failed")]
wire6 = [r for r in load_jsonl(RAW6 / "compact-encoding.jsonl") if not r.get("failed")]
bw6 = [r for r in load_jsonl(RAW6 / "bandwidth.jsonl") if not r.get("failed")]


def ph(r, k, f="secs"):
    return r["phases"].get(k, {}).get(f, 0.0)


def session_secs(r):
    return r["secs_total"] - ph(r, "2_ballots_aggregate") - ph(r, "1_dkg") - ph(r, "0_setup")


def med(xs):
    return st.median(xs) if xs else float("nan")


def sel(rows, **kw):
    return [r for r in rows if all(r.get(k) == v for k, v in kw.items())]


plt.rcParams.update({
    "font.family": "serif",
    "mathtext.fontset": "cm",
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "font.size": 8.0,
    "axes.titlesize": 8.5,
    "axes.labelsize": 8.2,
    "xtick.labelsize": 7.8,
    "ytick.labelsize": 7.8,
    "axes.edgecolor": "#555555",
    "axes.linewidth": 0.7,
    "axes.labelcolor": "#191919",
    "xtick.color": "#333333",
    "ytick.color": "#333333",
})

TXT = "#191919"
MUTED = "#555555"
GRID = "#E5E7EB"

# ---------------------------------------------------------------------------
# Figure 2: Preprocessing variants (session time & relay traffic)
# ---------------------------------------------------------------------------
VARS = [
    ("v04", r"v0.4 ($\mathbb{F}_{p^5}$, float64)"),
    ("v05ext", r"v0.5-ext ($\mathbb{F}_{p^5}$, exact)"),
    ("v05", r"v0.5 ($\mathbb{F}_p, \kappa{=}5$, exact)"),
]
COL = {"v04": "#0D9488", "v05ext": "#EA580C", "v05": "#1D4ED8"}
HATCH = {"v04": "\\\\", "v05ext": "//", "v05": ""}
KEYS = [("K3", 3), ("K5", 5), ("K9", 9)]

fig, axes = plt.subplots(1, 2, figsize=(6.5, 2.45))
width = 0.235

for pi, (field, title, ylabel, ylim_top) in enumerate([
    ("time", "(a) Trustee session wall time (50 ms RTT)", "Wall time (s)", 74.0),
    ("net", "(b) Total star-relay traffic", "Relay traffic (GB)", 12.4),
]):
    ax = axes[pi]
    v04_meds, v05_meds, v05_xs = {}, {}, {}
    for vi, (var, lab) in enumerate(VARS):
        xs, ys, lo, hi, offs = [], [], [], [], []
        for ki, (exp, a) in enumerate(KEYS):
            rs = sel(e4, exp=exp, variant=var)
            vals = [session_secs(r) if field == "time" else r["network_bytes_total"] / 1e9 for r in rs]
            m = med(vals)
            x = ki + (vi - 1) * (width + 0.025)
            xs.append(x)
            ys.append(m)
            lo.append(m - min(vals))
            hi.append(max(vals) - m)
            if field == "time":
                offs.append(med([ph(r, "3_offline_ole") for r in rs]))
            if var == "v04":
                v04_meds[a] = m
            elif var == "v05":
                v05_meds[a] = m
                v05_xs[a] = x

        bars = ax.bar(
            xs, ys, width,
            color=COL[var], hatch=HATCH[var],
            edgecolor="white", linewidth=0.6,
            label=lab, zorder=3,
        )
        # Mark offline preprocessing boundary subtly on time bars
        if field == "time":
            for x, off_val, tot_val in zip(xs, offs, ys):
                if off_val < tot_val:
                    ax.plot(
                        [x - width * 0.44, x + width * 0.44],
                        [off_val, off_val],
                        color="white", linestyle=":", linewidth=0.9, zorder=4,
                    )
        ax.errorbar(
            xs, ys, yerr=[lo, hi],
            fmt="none", ecolor=TXT, elinewidth=0.75, capsize=1.8, zorder=5,
        )

    # Annotate v0.5 vs v0.4 speedup / traffic reduction ratios directly above v0.5 bars
    for ki, (_, a) in enumerate(KEYS):
        ratio = v04_meds[a] / v05_meds[a]
        y_pos = v05_meds[a] + (2.4 if field == "time" else 0.36)
        val_str = f"{v05_meds[a]:.1f}s" if field == "time" else f"{v05_meds[a]:.2f}"
        ax.text(
            v05_xs[a] + 0.045, y_pos,
            f"{val_str}\n({ratio:.1f}×)",
            ha="center", va="bottom", fontsize=6.2,
            color="#1E3A8A", fontweight="bold", linespacing=1.05, zorder=6,
        )

    ax.set_title(title, pad=5, color=TXT)
    ax.set_xticks(range(len(KEYS)))
    ax.set_xticklabels([f"$a = {a}$ trustees" for _, a in KEYS])
    ax.set_ylabel(ylabel)
    ax.set_xlim(-0.48, 2.58)
    ax.set_ylim(0, ylim_top)
    ax.grid(axis="y", color=GRID, linewidth=0.6, zorder=0)
    ax.spines[["top", "right"]].set_visible(False)

axes[0].legend(frameon=False, fontsize=7.0, loc="upper left", handlelength=1.5, labelspacing=0.3)
fig.tight_layout(pad=0.6, w_pad=1.1)
fig.savefig(FIG / "fig_variants.pdf")
plt.close(fig)

# ---------------------------------------------------------------------------
# Figure 3: Network constraints — (a) RTT sweep, (b) Kernel-paced bandwidth
# ---------------------------------------------------------------------------
RAMP = {3: "#60A5FA", 5: "#2563EB", 9: "#1E3A8A"}
MARKERS = {3: "o", 5: "s", 9: "^"}

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.5, 2.45))

# Panel (a): Unpaced RTT sensitivity
for a in (3, 5, 9):
    pts = {}
    for r in e4:
        if (
            r["variant"] == "v05"
            and r["n"] == 1024
            and r["lw"] == 64
            and r["a"] == a
            and r["exp"] in ("R", f"K{a}", "K0", "G")
            and r.get("pok_ell", 10) == 10
        ):
            pts.setdefault(r["rtt_ms"], []).append(session_secs(r))
    xs = sorted(pts)
    ys = [med(pts[x]) for x in xs]
    ax1.plot(
        xs, ys,
        color=RAMP[a], linewidth=1.8,
        marker=MARKERS[a], markersize=4.2,
        label=f"$a = {a}$", zorder=3,
    )
    ax1.annotate(
        f"$a={a}$ ({ys[-1]:.1f}s)",
        (xs[-1], ys[-1]),
        xytext=(4, 0), textcoords="offset points",
        va="center", color=TXT, fontsize=6.9,
    )

ax1.set_title("(a) Simulated RTT sensitivity (unpaced)", pad=5, color=TXT)
ax1.set_xlabel("Simulated round-trip time (ms)")
ax1.set_ylabel("Session wall time (s)")
ax1.set_xticks([0, 20, 50, 100])
ax1.set_xlim(-5, 142)
ax1.set_ylim(0, 22.0)
ax1.grid(axis="y", color=GRID, linewidth=0.6, zorder=0)
ax1.spines[["top", "right"]].set_visible(False)

# Panel (b): Bandwidth pacing decomposition (offline MalOLE vs rest of session) at 50 ms RTT
BW_MODES = [
    ("unpaced", "Unpaced"),
    (1000, "1 Gbit/s"),
    (100, "100 Mbit/s"),
]
bw_width = 0.24
COL_OFF = {"unpaced": "#93C5FD", 1000: "#3B82F6", 100: "#1E40AF"}
COL_ONL = {"unpaced": "#DBEAFE", 1000: "#BFDBFE", 100: "#93C5FD"}

for bi, (bm, blab) in enumerate(BW_MODES):
    xs, off_ys, rem_ys, lo, hi, tots = [], [], [], [], [], []
    for ki, a in enumerate((3, 5, 9)):
        if bm == "unpaced":
            rs = [r for r in wire6 if r["a"] == a]
        else:
            rs = [r for r in bw6 if r["a"] == a and r.get("bw_mbps") == bm]
        tot_vals = [session_secs(r) for r in rs]
        off_vals = [ph(r, "3_offline_ole") for r in rs]
        m_tot = med(tot_vals)
        m_off = med(off_vals)
        x = ki + (bi - 1) * (bw_width + 0.025)
        xs.append(x)
        off_ys.append(m_off)
        rem_ys.append(max(0.0, m_tot - m_off))
        tots.append(m_tot)
        lo.append(m_tot - min(tot_vals))
        hi.append(max(tot_vals) - m_tot)

    ax2.bar(
        xs, off_ys, bw_width,
        color=COL_OFF[bm], edgecolor="white", linewidth=0.5,
        label=f"{blab} (offline OLE)", zorder=3,
    )
    ax2.bar(
        xs, rem_ys, bw_width, bottom=off_ys,
        color=COL_ONL[bm], hatch="//", edgecolor=COL_OFF[bm], linewidth=0.5,
        zorder=3,
    )
    ax2.errorbar(
        xs, tots, yerr=[lo, hi],
        fmt="none", ecolor=TXT, elinewidth=0.7, capsize=1.6, zorder=5,
    )
    for x, tot in zip(xs, tots):
        ax2.text(
            x, tot + 1.8, f"{tot:.1f}",
            ha="center", va="bottom", fontsize=6.4, color=TXT, zorder=6,
        )

legend_handles = [
    Patch(facecolor=COL_OFF["unpaced"], edgecolor="white", label="Unpaced"),
    Patch(facecolor=COL_OFF[1000], edgecolor="white", label="1 Gbit/s paced"),
    Patch(facecolor=COL_OFF[100], edgecolor="white", label="100 Mbit/s paced"),
    Patch(facecolor="#E5E7EB", edgecolor="#4B5563", hatch="//", label="Online MPC + audit"),
]
ax2.legend(handles=legend_handles, frameon=False, fontsize=6.7, loc="upper left", handlelength=1.4, labelspacing=0.25)
ax2.set_title("(b) Link pacing at 50 ms RTT (solid: OLE)", pad=5, color=TXT)
ax2.set_xticks([0, 1, 2])
ax2.set_xticklabels(["$a = 3$", "$a = 5$", "$a = 9$"])
ax2.set_ylabel("Session wall time (s)")
ax2.set_ylim(0, 122.0)
ax2.grid(axis="y", color=GRID, linewidth=0.6, zorder=0)
ax2.spines[["top", "right"]].set_visible(False)

fig.tight_layout(pad=0.6, w_pad=1.0)
fig.savefig(FIG / "fig_rtt.pdf")
plt.close(fig)
print("Generated paper/figures/fig_variants.pdf and paper/figures/fig_rtt.pdf successfully.")
