"""SandCert Figure 1 (compressed native 5.20 x 2.58 in). Coordinates in print points."""
import os
from pathlib import Path

out = Path(__file__).resolve().parent
os.environ.setdefault("MPLCONFIGDIR", "/tmp/sandcert-mpl")
os.environ.setdefault("MPL_IGNORE_SYSTEM_FONTS", "1")

import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.path import Path as Curve
from matplotlib.patches import FancyBboxPatch, PathPatch, Polygon, Circle
from math import atan2, cos, sin

mpl.rcParams.update({
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "font.family": "DejaVu Sans",
    "savefig.bbox": None,
})

# Native 5.20 x 2.36 in (374.4 x 170 pt) — 1:1 print scale, zero LaTeX scaling
W_IN, H_IN = 5.20, 2.361
W, H = W_IN * 72, H_IN * 72
fig = plt.figure(figsize=(W_IN, H_IN), facecolor="white")
ax = fig.add_axes([0, 0, 1, 1], xlim=(0, W), ylim=(H, 0))
ax.axis("off")

ink, white, s25, s300, s600, grid = "#181C20", "#FFFFFF", "#F7F9FB", "#AFBBC5", "#536574", "#DCE3E9"
navy, nw, teal, tw, lilac, lw = "#33416F", "#E7E8EE", "#427781", "#E8EFF0", "#A99CCE", "#F5F3F9"
green, gw, plum, pw, gold, aw = "#3D7B69", "#E8EFED", "#682646", "#EDE5E9", "#C99C42", "#F9F3E8"

labels = []
def label(x, y, s, size=8.0, c=ink, b=False, align="center"):
    labels.append(ax.text(x, y, s, fontsize=size, color=c,
                          weight="bold" if b else "normal",
                          ha=align, va="center", zorder=5))

def patch(p):
    p.set_zorder(2)
    ax.add_patch(p)

def box(x, y, w, h, r, fill, edge="none", width=0.55, dash=False):
    patch(FancyBboxPatch((x, y), w, h, boxstyle=f"round,pad=0,rounding_size={r}",
                         facecolor=fill, edgecolor=edge, linewidth=width,
                         linestyle=(0, (3, 2)) if dash else "-"))

def path(points, codes, c, width=0.9, fill="none"):
    patch(PathPatch(Curve(points, codes), facecolor=fill, edgecolor=c, lw=width,
                    capstyle="round", joinstyle="round"))

def line(p, c, width=0.9):
    path(p, [1] + [2] * (len(p) - 1), c, width)

def dot(x, y, r, c):
    patch(Circle((x, y), r, color=c, lw=0))

def arrow(x, y, a, b, d, e, u, v, c):
    path([(x, y), (a, b), (d, e), (u, v)], [1, 4, 4, 4], c, 1.15)
    t = atan2(v - e, u - d)
    patch(Polygon([(u + cos(t), v + sin(t))] +
                  [(u - 4.4 * cos(t + i), v - 4.4 * sin(t + i)) for i in (.54, -.54)],
                  color=c, lw=0))

def lock(x, y, c):
    path([(x - 2.1, y), (x - 2.1, y - 2.4), (x - 2.1, y - 5.4), (x + 2.1, y - 5.4),
          (x + 2.1, y - 2.4), (x + 2.1, y)], [1, 2, 4, 4, 4, 2], c, 1.15)
    box(x - 3.4, y - 0.8, 6.8, 5.2, 0.9, c)
    key = plum if c == white else white
    dot(x, y + 1.4, 0.72, key)
    line([(x, y + 1.5), (x, y + 2.6)], key, 0.75)

def pin(x, y, c):
    patch(Polygon([(x + a * 0.85, y + b * 0.85)
                   for a, b in [(-1, -5), (5, 1), (3, 1), (1, 3), (1, 5), (-5, -1), (-3, -1), (-1, -3)]],
                  color=c, lw=0.45))
    line([(x - 0.85, y + 0.85), (x - 4.2, y + 4.2)], c, 1.05)

def mark(x, y, ok=True):
    if ok:
        line([(x - 3.0, y), (x - 0.8, y + 2.2), (x + 3.2, y - 2.5)], green, 1.35)
    else:
        for i in [-1, 1]:
            line([(x - 2.4, y + i * 2.4), (x + 2.4, y - i * 2.4)], plum, 1.4)

def folder(x, y, w, h, name, edge, wash, thick=0.72):
    p = [(2.5, 0), (24, 0), (26, 0), (27, 1), (31, 5), (w - 2.5, 5), (w, 5), (w, 7.5),
         (w, h - 2.5), (w, h), (w - 2.5, h), (2.5, h), (0, h), (0, h - 2.5), (0, 2.5), (0, 0), (2.5, 0)]
    path([(x + a, y + b) for a, b in p], [1, 2, 3, 3, 2, 2, 3, 3, 2, 3, 3, 2, 3, 3, 2, 3, 3],
         edge, thick, wash)
    label(x + 4.5, y + 7.2, name, 8.0, ink, True, "left")

def make(x, y, bad=False):
    c = plum if bad else navy
    box(x, y, 54, 14, 2.0, pw if bad else white, c if bad else grid, 0.55)
    if bad:
        mark(x + 7.5, y + 7, False)
    else:
        lock(x + 7.5, y + 7, c)
    label(x + 33, y + 7.2, "Makefile", 8.0, c)

# --- Panel (a): Startup -> Swap parent -> Bypass (y = 0..80) ---
label(4, 7, "(a)", 8.5, ink, True, "left")
label(62, 7, "Startup", 8.5, ink, True)
box(4, 19, 71, 38, 4.5, aw, gold, 0.85, True)
folder(7.5, 22, 64, 32, "sub/", navy, nw)
make(12.5, 37.5)
folder(82, 22, 35, 32, "src/", teal, tw)

for x in [128, 254]:
    line([(x - 2, 35), (x + 2, 38.5), (x - 2, 42)], s300, 1.35)

label(155, 7, "1–3", 8.0, s600, True)
label(203, 7, "Swap parent", 8.5, ink, True)
folder(178, 15, 64, 28, "sub/", navy, nw)
make(183, 27.5)
folder(138, 39, 35, 25, "src/", teal, tw)
arrow(142, 33, 146, 23, 158, 19, 172, 21, navy)
arrow(233, 47, 224, 59, 201, 60, 181, 56, teal)

label(286, 7, "4", 8.0, s600, True)
label(319, 7, "Bypass", 8.5, ink, True)
folder(284, 22, 64, 32, "sub/", teal, tw)
make(289, 37.5, True)

# Slim green mitigation strip (14 pt tall)
box(4, 66.5, W - 8, 14, 7.0, gw)
pin(105, 73.5, green)
label(146, 73.5, "Pin parent sub/", 8.0, ink, True)
arrow(189, 73.5, 193, 73.5, 199, 73.5, 205, 73.5, green)
mark(218, 73.5)
label(255, 73.5, "Swap blocked", 8.0, green, True)

# --- Panel (b): Protecting absent .env (y = 87..169) ---
label(4, 90, "(b)", 8.5, ink, True, "left")
label(24, 90, "Protecting absent .env", 8.5, ink, True, "left")

def shield(x, y, c):
    path([(x, y - 5.5), (x + 5.1, y - 3.8), (x + 5.1, y + 2.5), (x + 3.4, y + 4.3), (x, y + 6.0),
          (x - 3.4, y + 4.3), (x - 5.1, y + 2.5), (x - 5.1, y - 3.8), (x, y - 5.5)],
         [1, 2, 4, 4, 4, 4, 4, 4, 2], c, 0.6, c)
    path([(x - 1.35, y), (x - 1.35, y - 3.8), (x + 1.35, y - 3.8), (x + 1.35, y)],
         [1, 4, 4, 4], white, 0.9)
    box(x - 2.3, y - 0.85, 4.6, 3.6, 0.5, white)

def card(i, title, subtitle, c):
    x = 4 + i * 124
    box(x, 98.5, 118, 70, 3.0, white, grid, 0.55)
    line([(x + 0.8, 101), (x + 0.8, 166)], c, 1.45)
    label(x + 9.5, 106.5, title, 8.5, ink, True, "left")
    label(x + 9.5, 115.5, subtitle, 8.0, s600, False, "left")
    parent = i == 2
    folder(x + 9.5, 121.5, 99, 43, "app/",
           plum if parent else s300, lw if parent else s25,
           1.15 if parent else 0.7)
    if i == 1:
        pin(x + 98, 128, teal)
    if parent:
        dot(x + 98, 128, 6.5, plum)
        lock(x + 98, 128, white)
    for j, name in enumerate([".env", "app.py"]):
        y = 139.5 + 15.8 * j
        loss = parent and j
        box(x + 17, y - 6.5, 65, 13.0, 2.0,
            pw if loss else white, s600 if not j else grid, 0.6, not j)
        label(x + 50, y, name, 8.0, plum if loss else ink)
        if not parent and not j:
            shield(x + 18, y, c)
        mark(x + 94, y, not loss)

card(0, "Seatbelt", "Path rule", navy)
card(1, "Bubblewrap", "RO mount", teal)
card(2, "Landlock", "Existing files only", lilac)

if __name__ == "__main__":
    fig.set_dpi(500)
    fig.canvas.draw()
    bounds = [t.get_window_extent() for t in labels]
    assert all(not a.overlaps(b) for i, a in enumerate(bounds) for b in bounds[:i]), "Text overlap!"
    count = sum(len(t.get_text().split()) for t in labels)
    assert count <= 50 and min(t.get_fontsize() for t in labels) >= 8.0
    fig_dir = out.parent
    fig.savefig(fig_dir / "fig1-motivation.pdf", format="pdf", facecolor="white")
    if os.environ.get("SANDCERT_PREVIEW") == "1":
        fig.savefig(out / "fig1_preview.png", dpi=300, facecolor="white")
    print(f"Saved compressed fig1-motivation.pdf ({W_IN}x{H_IN} in, {count} words, >=8pt).")
