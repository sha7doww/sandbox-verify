"""SandCert Figure 4 (quiet native 4.93 x 1.78 in two-panel figure).
Reads verified CSVs directly from paper-scaffold/data/scale-s2-rules.csv & scale-s3-contraction.csv.
Placed at true 1:1 physical size (90% of 5.477 in column), Palette A (Fjord & Porcelain)."""
import csv
import os
from pathlib import Path

out_dir = Path(__file__).resolve().parent
os.environ.setdefault("MPLCONFIGDIR", "/tmp/sandcert-mpl")

import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt

# Palette A — Fjord & Porcelain
INK = "#181C20"
WHITE = "#FFFFFF"
GRID = "#DCE3E9"
SBPL = "#33416F"
BWRAP = "#427781"
LANDLOCK = "#A99CCE"
SAFE = "#3D7B69"
BYPASS = "#682646"

mpl.rcParams.update({
    "font.family": "DejaVu Sans",
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "text.color": INK,
    "axes.labelcolor": INK,
    "axes.edgecolor": INK,
    "xtick.color": INK,
    "ytick.color": INK,
    "axes.linewidth": 0.6,
    "xtick.major.width": 0.5,
    "ytick.major.width": 0.5,
    "xtick.major.size": 2.5,
    "ytick.major.size": 2.5,
    "savefig.bbox": None,
})

data_dir = Path(__file__).resolve().parents[2] / "data"

s2 = {"sbpl": ([], []), "bwrap": ([], []), "landlock": ([], [])}
dsel_vals = set()
with (data_dir / "scale-s2-rules.csv").open() as f:
    for row in csv.DictReader(f):
        b = row["backend"]
        s2[b][0].append(int(row["rules"]))
        s2[b][1].append(float(row["solve_ms"]))
        dsel_vals.add(int(row["d_sel"]))
assert dsel_vals == {2}

s3 = {"raw": ([], [], []), "hardened": ([], [], [])}
with (data_dir / "scale-s3-contraction.csv").open() as f:
    for row in csv.DictReader(f):
        p = row["profile"]
        s3[p][0].append(int(row["depth"]))
        s3[p][1].append(float(row["solve_ms"]))
        s3[p][2].append(float(row["contracted_ms"]))

# Native 4.93 x 1.78 in (90% textwidth, quiet editorial proportions)
W_IN, H_IN = 4.93, 1.78
fig = plt.figure(figsize=(W_IN, H_IN), facecolor=WHITE)

ax1 = fig.add_axes([0.115, 0.24, 0.370, 0.61])
ax2 = fig.add_axes([0.600, 0.24, 0.375, 0.61])

# --- Panel (a): Policy size ---
specs_a = [
    ("sbpl",     "Seatbelt",   SBPL,     "o", "-"),
    ("bwrap",    "Bubblewrap", BWRAP,    "s", "--"),
    ("landlock", "Landlock",   LANDLOCK, "^", "-."),
]
for key, lbl, col, mk, ls in specs_a:
    xs, ys = s2[key]
    ax1.plot(xs, ys, color=col, marker=mk, linestyle=ls, lw=1.15, ms=3.8,
             markerfacecolor=col, markeredgecolor=WHITE, markeredgewidth=0.4,
             label=lbl, zorder=3)

ax1.set_title("(a) Policy size", loc="left", fontsize=8.5, fontweight="bold", pad=5)
ax1.set_xlabel("Policy rules", fontsize=8.0, labelpad=3)
ax1.set_ylabel("Z3 solve time (ms)", fontsize=8.0, labelpad=3)
ax1.set_xticks([5, 25, 50, 75, 100])
ax1.set_xlim(0, 106)
ax1.set_ylim(0, 320)
ax1.set_yticks([0, 100, 200, 300])
ax1.tick_params(labelsize=8.0)
ax1.spines["top"].set_visible(False)
ax1.spines["right"].set_visible(False)
ax1.yaxis.grid(True, color=GRID, lw=0.4, zorder=0)
ax1.set_axisbelow(True)

ax1.legend(loc="upper left", frameon=False, fontsize=8.0, handlelength=1.55,
           handletextpad=0.38, labelspacing=0.18, borderpad=0.10)

# Quiet unboxed note inside open sky
ax1.text(28, 105, r"$D_{\mathrm{sel}}=2$ flat", ha="center", va="center",
         fontsize=8.0, color=INK, zorder=4)

# --- Panel (b): Tree contraction ---
depths, raw_un, raw_co = s3["raw"]
_, hrd_un, hrd_co = s3["hardened"]

ax2.plot(depths, raw_un, color=BYPASS, marker="o", linestyle="-", lw=1.15, ms=3.8,
         markerfacecolor=BYPASS, markeredgecolor=WHITE, markeredgewidth=0.4, label="Full (raw)", zorder=3)
ax2.plot(depths, hrd_un, color=BYPASS, marker="s", linestyle="--", lw=1.05, ms=3.5,
         markerfacecolor=WHITE, markeredgecolor=BYPASS, markeredgewidth=0.85, label="Full (hard.)", zorder=3)
ax2.plot(depths, raw_co, color=SAFE, marker="o", linestyle="-", lw=1.15, ms=3.8,
         markerfacecolor=SAFE, markeredgecolor=WHITE, markeredgewidth=0.4, label="Contr. (raw)", zorder=4)
ax2.plot(depths, hrd_co, color=SAFE, marker="s", linestyle="--", lw=1.05, ms=3.5,
         markerfacecolor=WHITE, markeredgecolor=SAFE, markeredgewidth=0.85, label="Contr. (hard.)", zorder=4)

# Quiet unboxed speedup note right above the flat contracted curve
ax2.text(11.6, 3.6, "7.7–7.9× at d=15", ha="center", va="center",
         fontsize=8.0, fontweight="bold", color=SAFE, zorder=5)

ax2.set_title("(b) Tree contraction", loc="left", fontsize=8.5, fontweight="bold", pad=5)
ax2.set_xlabel("Initial directory depth", fontsize=8.0, labelpad=3)
ax2.set_ylabel("Z3 solve time (ms)", fontsize=8.0, labelpad=3)
ax2.set_xticks([3, 6, 10, 15])
ax2.set_xlim(2.2, 16.0)
ax2.set_ylim(0, 14.5)
ax2.set_yticks([0, 4, 8, 12])
ax2.tick_params(labelsize=8.0)
ax2.spines["top"].set_visible(False)
ax2.spines["right"].set_visible(False)
ax2.yaxis.grid(True, color=GRID, lw=0.4, zorder=0)
ax2.set_axisbelow(True)

ax2.legend(loc="upper left", frameon=False, fontsize=8.0, handlelength=1.55,
           handletextpad=0.38, labelspacing=0.14, borderpad=0.08)

fig.canvas.draw()
renderer = fig.canvas.get_renderer()
fw, fh = fig.get_size_inches() * fig.dpi
for t in fig.findobj(mpl.text.Text):
    if t.get_visible() and (t.get_text() or "").strip():
        assert t.get_fontsize() >= 8.0, f"Undersized: {t.get_text()!r}"
        bb = t.get_window_extent(renderer=renderer)
        assert bb.x0 >= 1 and bb.x1 <= fw - 1 and bb.y0 >= 1 and bb.y1 <= fh - 1, (
            f"Clipped: {t.get_text()!r}"
        )

fig_dir = out_dir.parent
fig.savefig(fig_dir / "fig4-scalability.pdf", format="pdf", facecolor=WHITE)
if os.environ.get("SANDCERT_PREVIEW") == "1":
    fig.savefig(out_dir / "fig4_preview.png", format="png", dpi=300, facecolor=WHITE)
print(f"Saved quiet fig4-scalability.pdf ({W_IN}x{H_IN} in, 0 clips, >=8pt).")
