# /// script
# requires-python = ">=3.11,<3.14"
# dependencies = ["matplotlib==3.10.7", "python-flint==0.9.0"]
# ///
"""Run 'uv run figures/draw.py' to render the N=6 example for print and mobile."""

from math import prod
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle
from flint import fmpz, fmpz_mat

OUT = Path(__file__).resolve().parent
LABELS = range(2, 7)
TABLE = [[i % j for j in LABELS] for i in LABELS]
INK = "#192e36"
MUTED = "#455d64"
TEAL = "#006960"
ORANGE = "#a74519"
PAPER = "#faf8f2"


def panel(width, height):
    fig = plt.figure(figsize=(width / 80, height / 80), facecolor=PAPER)
    ax = fig.add_axes((0, 0, 1, 1))
    ax.set(xlim=(0, width), ylim=(height, 0))
    ax.axis("off")
    return fig, ax


def label(ax, x, y, text, size=15, color=INK, align="center", bold=False, serif=False):
    ax.text(x, y, text, ha=align, va="center", fontsize=size,
            fontfamily="DejaVu Serif" if serif else "DejaVu Sans",
            color=color, weight="bold" if bold else "normal")


def cell(ax, x, y, w, h, fill, edge=PAPER, lw=1):
    ax.add_patch(Rectangle((x, y), w, h, facecolor=fill, edgecolor=edge, linewidth=lw))


def columns(mobile=False):
    width, height = (384, 680) if mobile else (780, 360)
    fig, ax = panel(width, height)
    step = 43
    shades = ["#e7eeea", "#d6e5de", "#b8d9ca", "#8ec3ae", "#5fa48d", "#327e70"]
    origins = [(104, 0), (104, 330)] if mobile else [(101, 0), (500, 0)]
    for reduced, (left, top) in zip((False, True), origins):
        label(ax, left - 49, top + 32, "Reduced modulo 3" if reduced else "Remainder table", 22,
              align="left", serif=True)
        label(ax, left, top + 70, "Divisor", 13, MUTED, "left")
        for col, j in enumerate(LABELS):
            x = left + col * step
            highlight = reduced and j % 3 == 0
            label(ax, x + step/2, top + 94, j, color=TEAL if highlight else MUTED, bold=True)
            for row, values in enumerate(TABLE):
                y = top + 109 + row * step
                value = values[col]
                if reduced:
                    value %= 3
                fill = (TEAL if highlight else "#e7eeea") if reduced else shades[value]
                cell(ax, x, y, step, step, fill)
                label(ax, x + step/2, y + step/2, value, 19,
                      "white" if highlight or (not reduced and value == 5) else INK)
        for row, i in enumerate(LABELS):
            label(ax, left - 22, top + 109 + (row + 0.5) * step, i, color=MUTED, bold=True)
        ax.text(left - 49, top + 217, "Dividend", ha="center", va="center",
                rotation=90, fontsize=13, color=MUTED)
    if not mobile:
        ax.annotate("", xy=(417, 217), xytext=(343, 217),
                    arrowprops=dict(arrowstyle="-|>", color=ORANGE, lw=2, mutation_scale=19))
    fig.savefig(OUT / ("columns-mobile.png" if mobile else "columns.png"), dpi=180)
    plt.close(fig)


def smith_factors(matrix):
    smith = matrix.snf()
    return [abs(int(smith[i, i])) for i in range(len(LABELS))]


def factor_steps():
    diagonal = [1 if j == 4 or (j > 2 and fmpz(j).is_prime()) else j for j in LABELS]
    modified = fmpz_mat([[x if i == j else 0 for j in LABELS] for i, x in zip(LABELS, diagonal)])
    factors = smith_factors(modified)
    matrix = fmpz_mat(TABLE)
    actual = smith_factors(matrix)
    assert actual[:-1] == factors[:-1]
    assert abs(matrix.det()) == prod(actual)
    return [("Labels", list(LABELS)), ("Modified diagonal", diagonal),
            ("Its Smith factors", factors), ("Table’s Smith factors", actual)]


def draw_factors(rows, mobile=False):
    width, height = (384, 398) if mobile else (780, 259)
    fig, ax = panel(width, height)
    label(ax, 28, 34, "From labels to Smith factors", 19 if mobile else 22,
          align="left", serif=True)
    for row, (title, values) in enumerate(rows):
        y = 96 + row * 82 if mobile else 72 + row * 44
        label(ax, 30, y - 16 if mobile else y + 17, title, 15, align="left", bold=row == 3)
        for col, value in enumerate(values):
            x, w = (30 + col * 66, 60) if mobile else (298 + col * 87, 77)
            replaced = row == 1 and value != LABELS[col]
            changed = row == 3 and col == len(LABELS) - 1
            fill = ORANGE if changed else TEAL if replaced else "#e6ece7"
            cell(ax, x, y, w, 35, fill)
            label(ax, x + w/2, y + 17.5, value, 17,
                  "white" if replaced or changed else INK, bold=changed)
    fig.savefig(OUT / ("smith-factors-mobile.png" if mobile else "smith-factors.png"), dpi=180)
    plt.close(fig)


if __name__ == "__main__":
    rows = factor_steps()
    for mobile in (False, True):
        columns(mobile)
        draw_factors(rows, mobile)
