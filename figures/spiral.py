# /// script
# requires-python = ">=3.11,<3.14"
# dependencies = ["numpy==2.3.4", "pillow==12.0.0"]
# ///
"""Render integer cells of the 2..257 remainder table in polar coordinates."""

from math import ceil, pi
from pathlib import Path

import numpy as np
from PIL import Image, ImageFilter

N = 257
SIZE = 1800
SCALE = SIZE * 0.466 / N
PALETTE = np.array([
    [1.00, 0.49, 0.14], [0.12, 0.88, 0.76], [0.45, 0.32, 0.98],
    [0.99, 0.38, 0.47], [0.16, 0.53, 0.92], [0.88, 0.71, 0.36],
])


def polar(row, column, step):
    angle = step * (column - 2) - 2.34
    radius = SCALE * row
    return SIZE / 2 + radius * np.cos(angle), SIZE / 2 + radius * np.sin(angle)


def expose(field, x, y, light):
    """Distribute light across neighboring pixels, adding it at crossings."""
    ix, iy = x.astype(int), y.astype(int)
    fx, fy = x - ix, y - iy
    for dx, wx in ((0, 1 - fx), (1, fx)):
        for dy, wy in ((0, 1 - fy), (1, fy)):
            np.add.at(field, (iy + dy, ix + dx), light * (wx * wy)[:, None])


def portrait(turns):
    # Each odd winding visits all 256 column angles exactly once.
    step = 2 * pi * turns / (N - 1)
    light = np.zeros((SIZE, SIZE, 3), dtype=np.float32)
    dots = np.zeros_like(light)
    for k in range(1, N // 2 + 1):
        pigment = PALETTE[(k - 1) % len(PALETTE)]
        for r in range(25):
            first = max(2, r + 1)
            last = (N - r) // k
            if last < first:
                continue
            if r == 0:
                columns = np.arange(first, last + 1)
                x, y = polar(k * columns, columns, step)
                expose(dots, x, y, 3.9 * pigment + 0.55)
            if first == last:
                continue
            # Sample the smooth guide densely enough for a continuous stroke.
            max_speed = SCALE * np.hypot(k, step * (k * last + r))
            steps = ceil(2 * (last - first) * max_speed)
            j = np.linspace(first, last, steps + 1)
            row = k * j + r
            x, y = polar(row, j, step)
            length = SCALE * np.hypot(k, step * row) * (last - first) / steps
            # Space the accented strands so the ribbon texture survives page-size display.
            weight = (2.2 if r % 6 == 0 else 0.72) * (1 - r / 36)
            if r == 0:
                weight = 3.8
            sheen = 0.70 + 0.30 * np.cos(step * j - k * 0.7)
            expose(light, x, y, (length * weight * sheen)[:, None] * pigment)

    # Shorten the exposure for more tightly wound, overlapping tracks.
    exposure = 1 - np.exp(-light * min(1, 5 / turns))
    points = Image.fromarray(np.uint8(255 * (1 - np.exp(-dots))))
    points = np.asarray(points.filter(ImageFilter.MaxFilter(5))) / 255
    neon = Image.fromarray(np.uint8(255 * exposure))
    near = np.asarray(neon.filter(ImageFilter.GaussianBlur(2.5))) / 255
    chroma = 1.8 * exposure + 0.85 * points + 1.15 * near
    background = np.array([7, 12, 28]) / 255
    rgb = background + (1 - background) * (1 - np.exp(-1.38 * chroma))
    return Image.fromarray(np.uint8(255 * rgb))


if __name__ == "__main__":
    output = Path(__file__).resolve().parent
    side = 1440
    gallery = Image.new("RGB", (3 * side, side))
    for panel, turns in enumerate((1, 5, 13)):
        art = portrait(turns)
        if turns == 5:
            art.save(output / "remainder-spirals.png", optimize=True)
        gallery.paste(art.resize((side, side), Image.Resampling.LANCZOS), (panel * side, 0))
    gallery.save(output / "spiral-windings.webp", lossless=True, method=4)
