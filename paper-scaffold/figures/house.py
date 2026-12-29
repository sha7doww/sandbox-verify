#!/usr/bin/env python3
"""house — SandCert visual grammar (Palette A: Fjord & Porcelain)."""
from __future__ import annotations

SCALE = {
    "title": 9.5,
    "module": 9.0,
    "axis_label": 8.5,
    "tick": 8.0,
    "legend": 8.0,
    "annotation": 8.0,
}
TYPE_FLOOR = 8.0

INK = "#181C20"
GREY_TEXT = False

OWNER_WORDS: list = [
    ("2026-12-29", "Adopt Palette A (Fjord & Porcelain): cool architectural slate, indigo/petrol/lavender for Seatbelt/Bubblewrap/Landlock, eucalyptus safe, aubergine bypass, muted brass caution."),
    ("2026-12-29", "Co-design prose and exhibits together per section; keep every figure clean, refined, and free of cramped text walls or stock matplotlib/TikZ styling."),
]

RC = {
    "font.family": "sans-serif",
    "font.sans-serif": ["Linux Biolinum O", "Helvetica Neue", "Helvetica", "DejaVu Sans"],
    "mathtext.fontset": "stixsans",
    "text.color": INK,
    "axes.labelcolor": INK,
    "axes.edgecolor": INK,
    "xtick.color": INK,
    "ytick.color": INK,
    "xtick.labelcolor": INK,
    "ytick.labelcolor": INK,
    "axes.labelsize": SCALE["axis_label"],
    "xtick.labelsize": SCALE["tick"],
    "ytick.labelsize": SCALE["tick"],
    "legend.fontsize": SCALE["legend"],
    "legend.title_fontsize": SCALE["legend"],
    "legend.frameon": False,
    "axes.linewidth": 0.6,
    "xtick.major.width": 0.5,
    "ytick.major.width": 0.5,
    "xtick.major.size": 2.5,
    "ytick.major.size": 2.5,
    "xtick.direction": "out",
    "ytick.direction": "out",
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
}


def panel_title(ax, text: str) -> None:
    ax.set_title(text, loc="left", fontsize=SCALE["title"], fontweight="bold", pad=6, color=INK)


def _is_grey(colour) -> bool:
    from matplotlib.colors import to_rgb
    r, g, b = to_rgb(colour)
    return max(r, g, b) - min(r, g, b) < 0.04 and 0.2 < (r + g + b) / 3 < 0.95


def audit(fig, venue: str = "acmsmall") -> list:
    from matplotlib.text import Text
    try:
        import wl_style
        floor = max(TYPE_FLOOR, wl_style.type_floor(venue))
    except ImportError:
        floor = TYPE_FLOOR
    fig.canvas.draw()
    problems = []
    for t in fig.findobj(Text):
        s = (t.get_text() or "").strip()
        if not t.get_visible() or not s:
            continue
        if t.get_fontsize() < floor - 1e-9:
            problems.append(f"type below floor {floor:g}pt: {s!r} at {t.get_fontsize():g}pt")
        if not GREY_TEXT and _is_grey(t.get_color()):
            problems.append(f"grey text: {s!r} ({t.get_color()}) -- use INK {INK}")
    return problems
