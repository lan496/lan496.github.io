# /// script
# requires-python = ">=3.10"
# dependencies = ["matplotlib", "seaborn"]
# ///
"""Schematic of the rounding error of a floating-point sum, for a >= b > 0.

Toy doubles with a 6-bit significand: a = 45, b = 5.375, fl(a + b) = 50, error 0.375.
Writes assets/images/dot2/two_sum_bits.png for _posts/2026-11-29-dot2-accurate-dot-product.md.

    uv run _scripts/dot2_two_sum_bits.py
"""

from fractions import Fraction
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import seaborn as sns  # noqa: E402
from matplotlib.patches import Rectangle  # noqa: E402

sns.set_context("poster")
plt.rcParams["axes.grid"] = True
plt.rcParams["grid.linewidth"] = 0.2

OUTPUT = Path(__file__).resolve().parent.parent / "assets/images/dot2/two_sum_bits.png"
PRECISION = 6  # bits of the toy significand, standing for the 53 of a double
TOP_EXPONENT = 5  # weight of the leftmost column is 2^TOP_EXPONENT
NUM_COLUMNS = 9
A = Fraction(45)
B = Fraction(43, 8)
COLOR_A = "#2a78d6"
COLOR_B = "#eb6834"
COLOR_NEUTRAL = "#8a8983"
INK = "#0b0b0b"
MUTED = "#52514e"


def main():
    exact = A + B
    x = Fraction(round(exact))  # the grid of x has unit 1; no tie occurs for these values
    y = exact - x
    assert bits(x)[PRECISION:] == [0] * (NUM_COLUMNS - PRECISION)
    assert y > 0

    fig, ax = plt.subplots(figsize=(13, 8.5))
    ax.grid(False)
    ax.axis("off")
    ax.set_xlim(-2.6, NUM_COLUMNS + 2.6)
    ax.set_ylim(-3.4, 6.2)

    for column in range(NUM_COLUMNS):
        exponent = TOP_EXPONENT - column
        ax.text(column + 0.5, 5.55, f"$2^{{{exponent}}}$", ha="center", va="center", color=MUTED, fontsize=18)

    draw_row(ax, 4.2, "$a$", A, columns=range(0, PRECISION), color=COLOR_A)
    draw_row(ax, 3.0, "$b$", B, columns=range(3, 3 + PRECISION), color=COLOR_B)
    ax.plot([-0.2, NUM_COLUMNS + 0.2], [2.55, 2.55], color=INK, linewidth=1.5)
    draw_row(ax, 1.2, "$a + b$", exact, columns=range(0, NUM_COLUMNS), color=COLOR_NEUTRAL)
    draw_row(ax, 0.0, r"$x = \mathrm{fl}(a + b)$", x, columns=range(0, PRECISION), color=COLOR_NEUTRAL)
    draw_row(ax, -1.2, "$y = a + b - x$", y, columns=range(PRECISION, NUM_COLUMNS), color=COLOR_B, hatch="//")

    ax.plot([PRECISION, PRECISION], [-1.35, 2.35], color=INK, linestyle="--", linewidth=2)
    ax.text(PRECISION / 2, 2.2, f"the {PRECISION} bits that $x$ can keep", ha="center", va="bottom", color=MUTED, fontsize=18)
    ax.text(
        (PRECISION + NUM_COLUMNS) / 2, 2.2, "do not fit", ha="center", va="bottom", color=MUTED, fontsize=18
    )
    ax.annotate(
        "the bits of $b$ that did not fit in $x$:\n3 units of $b$, fewer bits than $b$ itself",
        xy=((PRECISION + NUM_COLUMNS) / 2, -1.3),
        xytext=((PRECISION + NUM_COLUMNS) / 2 - 1.0, -2.9),
        ha="center",
        va="center",
        color=INK,
        fontsize=20,
        arrowprops={"arrowstyle": "->", "color": INK, "linewidth": 1.5},
    )
    ax.set_title(f"Toy doubles with {PRECISION} significant bits (standing for 53)", color=INK)
    fig.tight_layout()
    OUTPUT.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(OUTPUT, dpi=100)
    print(f"a = {float(A)}, b = {float(B)}, a + b = {float(exact)}, x = {float(x)}, y = {float(y)}")
    print(f"wrote {OUTPUT}")


def draw_row(ax, bottom, label, value, columns, color, hatch=None):
    """Draw the binary digits of `value` in the given columns, with its name and decimal value."""
    digits = bits(value)
    for column in columns:
        ax.add_patch(
            Rectangle(
                (column, bottom), 1, 0.9, facecolor=color, alpha=0.3, edgecolor="none", hatch=hatch
            )
        )
        ax.add_patch(Rectangle((column, bottom), 1, 0.9, facecolor="none", edgecolor=color, linewidth=2))
        ax.text(column + 0.5, bottom + 0.45, str(digits[column]), ha="center", va="center", color=INK)
    ax.text(-0.3, bottom + 0.45, label, ha="right", va="center", color=INK)
    ax.text(NUM_COLUMNS + 0.3, bottom + 0.45, f"$= {float(value):g}$", ha="left", va="center", color=INK)


def bits(value):
    """Binary digits of a nonnegative `value`, one per column, most significant first."""
    scaled = value * 2 ** (NUM_COLUMNS - 1 - TOP_EXPONENT)
    assert scaled.denominator == 1 and 0 <= scaled < 2**NUM_COLUMNS
    return [(int(scaled) >> (NUM_COLUMNS - 1 - column)) & 1 for column in range(NUM_COLUMNS)]


if __name__ == "__main__":
    main()
