"""SandCert Figure 3 (Option 3C — native 5.477 x 1.88 in two-panel figure).
Panel (a): Benign writes preserved across backends & Landlock split tiers.
Panel (b): Zoomed breakdown of the 42 (11.7%) irreducible lost writes.
Reads the OSS report or the bundled summary."""
import json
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
SLATE_100 = "#E0E6EB"
SLATE_600 = "#536574"
SBPL = "#33416F"
BWRAP = "#427781"
LANDLOCK = "#A99CCE"
SAFE = "#3D7B69"
BYPASS = "#682646"
CAUTION = "#C99C42"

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
    "savefig.bbox": None,
})

repo_root = Path(__file__).resolve().parents[3]
report_path = repo_root / "runs/stage3-oss-corpus/oss-eval-report.json"
if not report_path.is_file():
    report_path = Path(__file__).resolve().parents[2] / "data/oss-eval-summary.json"
report = json.loads(report_path.read_text(encoding="utf-8"))
ll = report["summary"]["landlock_theorem_7_24"]
part = ll["theorem_7_24_partition"]
n_total = part["benign_total"]  # 360

sib_n = part["irreducible_immediate_parent_sibling_loss"]   # 37
anc_n = part["ancestor_of_deep_protected_loss"]             # 5
irred_n = part["irreducible_directory_rule_loss"]           # 42
sib_pct = 100.0 * sib_n / n_total
anc_pct = 100.0 * anc_n / n_total
irred_pct = 100.0 * irred_n / n_total

top_saved = 100.0 * ll["top_level_dir_split"]["benign_write_saved"] / n_total
max_saved = 100.0 * ll["maximal_clean_subtree_split"]["benign_write_saved"] / n_total

rows = [
    ("Seatbelt",        SBPL,     "o", 100.0,     0.0,               0.0,     0.0,     "100%"),
    ("Bubblewrap",      BWRAP,    "s", 100.0,     0.0,               0.0,     0.0,     "100%"),
    ("LL · Single",     LANDLOCK, "^", 0.0,       100.0 - irred_pct, sib_pct, anc_pct, "0.0%"),
    ("LL · Top (+246)", LANDLOCK, "^", top_saved, max_saved - top_saved, sib_pct, anc_pct, "79.7%"),
    ("LL · Max (+953)", LANDLOCK, "^", max_saved, 0.0,               sib_pct, anc_pct, "88.3%"),
]

# Exact 5.477 x 1.75 in — sleek, compact, two-panel (60:40 split)
W_IN, H_IN = 5.477, 1.75
fig = plt.figure(figsize=(W_IN, H_IN), facecolor=WHITE)

ax1 = fig.add_axes([0.240, 0.24, 0.315, 0.60])
ax2 = fig.add_axes([0.665, 0.24, 0.315, 0.60])

# --- Panel (a): Benign writes preserved (0-100%) ---
ys = [4.30, 3.45, 2.15, 1.30, 0.45]
bar_h = 0.56

ax1.axhline(2.80, color=GRID, lw=0.65, ls="--", zorder=1)
ax1.axvline(max_saved, color=BYPASS, lw=0.75, ls=":", zorder=2)

for y, (lbl, mcol, mk, saved, recov, sib, anc, pct_str) in zip(ys, rows):
    if saved > 0:
        ax1.barh(y, saved, height=bar_h, left=0.0, color=SAFE, edgecolor=WHITE, lw=0.35, zorder=3)
    if recov > 0:
        ax1.barh(y, recov, height=bar_h, left=saved, color=SLATE_100, edgecolor=WHITE, lw=0.35, zorder=3)
    if sib > 0:
        ax1.barh(y, sib, height=bar_h, left=saved + recov, color=BYPASS, edgecolor=WHITE, lw=0.35, zorder=3)
    if anc > 0:
        ax1.barh(y, anc, height=bar_h, left=saved + recov + sib, color=CAUTION, edgecolor=WHITE, lw=0.35, zorder=3)

    ax1.scatter(-5.5, y, s=18, color=mcol, marker=mk, clip_on=False, zorder=5)
    ax1.text(-11.5, y, lbl, ha="right", va="center", fontsize=8.0, color=INK,
             fontweight="bold" if "Max" in lbl else "normal", clip_on=False)
    ax1.text(103.0, y, pct_str, ha="left", va="center", fontsize=8.0,
             fontweight="bold" if saved >= 88 else "normal",
             color=SAFE if saved > 0 else BYPASS, clip_on=False)

ax1.set_title("(a) Writes preserved (n=360)", loc="left", fontsize=8.5, fontweight="bold", pad=6)
ax1.set_xlim(0, 100)
ax1.set_ylim(-0.05, 4.78)
ax1.set_yticks([])
ax1.set_xticks([0, 50, 100])
ax1.set_xticklabels(["0%", "50%", "100%"], fontsize=8.0)
ax1.set_xlabel("Share of benign writes", fontsize=8.0, labelpad=3)
ax1.spines["top"].set_visible(False)
ax1.spines["right"].set_visible(False)
ax1.spines["left"].set_visible(False)
ax1.xaxis.grid(True, color=GRID, lw=0.4, zorder=0)
ax1.set_axisbelow(True)

# --- Panel (b): Zoomed breakdown of the 42 (11.7%) irreducible lost writes ---
y2 = [1.45, 0.45]
counts = [sib_n, anc_n]
cols2 = [BYPASS, CAUTION]
titles2 = ["Root siblings (Thm. 4.3b)", "Deep .env* ancestors"]
vals2 = [f"{sib_n} ({sib_pct:.1f}%)", f"{anc_n} ({anc_pct:.1f}%)"]

for y, cnt, col, tlbl, vlbl in zip(y2, counts, cols2, titles2, vals2):
    ax2.barh(y, cnt, height=0.42, color=col, edgecolor=WHITE, lw=0.35, zorder=3)
    ax2.text(0.6, y + 0.31, tlbl, ha="left", va="bottom", fontsize=8.0, color=INK, zorder=4)
    ax2.text(cnt + 1.6, y, vlbl, ha="left", va="center", fontsize=8.0,
             fontweight="bold", color=col, zorder=4)

ax2.set_title("(b) Dir-rule loss (11.7%)", loc="left", fontsize=8.5, fontweight="bold", pad=6)
ax2.set_xlim(0, 62)
ax2.set_ylim(0.0, 2.20)
ax2.set_yticks([])
ax2.set_xticks([0, 20, 40])
ax2.set_xticklabels(["0", "20", "40"], fontsize=8.0)
ax2.set_xlabel("Lost writes (count; n=360)", fontsize=8.0, labelpad=3)
ax2.spines["top"].set_visible(False)
ax2.spines["right"].set_visible(False)
ax2.spines["left"].set_visible(False)
ax2.xaxis.grid(True, color=GRID, lw=0.4, zorder=0)
ax2.set_axisbelow(True)

# Subtle visual note linking Panel (a) right tip to Panel (b)
fig.canvas.draw()
renderer = fig.canvas.get_renderer()
fw, fh = fig.get_size_inches() * fig.dpi
for t in fig.findobj(mpl.text.Text):
    if t.get_visible() and (t.get_text() or "").strip():
        assert t.get_fontsize() >= 8.0, f"Undersized: {t.get_text()!r}"
        bb = t.get_window_extent(renderer=renderer)
        assert bb.x0 >= 1 and bb.x1 <= fw - 1 and bb.y0 >= 1 and bb.y1 <= fh - 1, (
            f"Clipped: {t.get_text()!r} bbox=({bb.x0:.1f},{bb.y0:.1f},{bb.x1:.1f},{bb.y1:.1f}) vs ({fw:.1f},{fh:.1f})"
        )

fig_dir = out_dir.parent
fig.savefig(fig_dir / "fig3-landlock-bound.pdf", format="pdf", facecolor=WHITE)
if os.environ.get("SANDCERT_PREVIEW") == "1":
    fig.savefig(out_dir / "fig3_preview.png", format="png", dpi=300, facecolor=WHITE)
print(f"Saved Option 3C fig3-landlock-bound.pdf ({W_IN}x{H_IN} in, 0 clips, >=8pt).")
