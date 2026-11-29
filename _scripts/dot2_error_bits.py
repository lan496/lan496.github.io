# /// script
# requires-python = ">=3.10"
# dependencies = ["matplotlib", "seaborn"]
# ///
"""Schematics of the rounding error of a floating-point sum and product.

Toy doubles with a 6-bit significand, for positive operands:
- sum: a = 45, b = 5.375, fl(a + b) = 50, error 0.375
- product: a = 45, b = 43, fl(a b) = 1920, error 15

Writes assets/images/dot2/two_sum_bits.png and two_product_bits.png for
_posts/2026-11-29-dot2-accurate-dot-product.md.

    uv run _scripts/dot2_error_bits.py
"""

from dataclasses import dataclass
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

OUTPUT_DIR = Path(__file__).resolve().parent.parent / "assets/images/dot2"
PRECISION = 6  # bits of the toy significand, standing for the 53 of a double
COLOR_A = "#2a78d6"
COLOR_B = "#eb6834"
COLOR_NEUTRAL = "#8a8983"
INK = "#0b0b0b"
MUTED = "#52514e"


@dataclass(frozen=True)
class Layout:
    """Bit columns of one figure: the leftmost has weight 2^top_exponent."""

    top_exponent: int
    num_columns: int

    def bits(self, value):
        """Binary digits of a nonnegative `value`, one per column, most significant first."""
        scaled = value * 2 ** (self.num_columns - 1 - self.top_exponent)
        assert scaled.denominator == 1 and 0 <= scaled < 2**self.num_columns
        return [(int(scaled) >> (self.num_columns - 1 - c)) & 1 for c in range(self.num_columns)]

    def columns(self, value):
        """Columns from the leading to the trailing nonzero bit of `value`, at least PRECISION wide."""
        digits = self.bits(value)
        first = digits.index(1)
        last = max(self.num_columns - 1 - digits[::-1].index(1), first + PRECISION - 1)
        return range(first, last + 1)


def main():
    draw_figure(
        name="two_sum_bits.png",
        layout=Layout(top_exponent=5, num_columns=9),
        a=Fraction(45),
        b=Fraction(43, 8),
        exact_label="$a + b$",
        x_label=r"$x = \mathrm{fl}(a + b)$",
        y_label="$y = a + b - x$",
        combine=lambda a, b: a + b,
        y_color=COLOR_B,
        note="the bits of $b$ that did not fit in $x$:\n3 units of $b$, fewer bits than $b$ itself",
    )
    draw_figure(
        name="two_product_bits.png",
        layout=Layout(top_exponent=10, num_columns=11),
        a=Fraction(45),
        b=Fraction(43),
        exact_label="$a b$",
        x_label=r"$x = \mathrm{fl}(a b)$",
        y_label="$y = a b - x$",
        combine=lambda a, b: a * b,
        y_color=COLOR_NEUTRAL,
        note=f"the bits of $a b$ that did not fit in $x$:\nat most {PRECISION}, so they fit in a toy double",
    )


def draw_figure(name, layout, a, b, exact_label, x_label, y_label, combine, y_color, note):
    exact = combine(a, b)
    kept = layout.columns(exact)[:PRECISION]
    unit = Fraction(2) ** (layout.top_exponent - kept[-1])  # weight of the last bit that x keeps
    x = (exact // unit) * unit
    y = exact - x
    assert 0 < y < unit / 2, "the figures show the round-down case"
    dropped = range(kept[-1] + 1, layout.num_columns)
    boundary = kept[-1] + 1

    fig, ax = plt.subplots(figsize=(13 + 1.2 * (layout.num_columns - 9), 8.5))
    ax.grid(False)
    ax.axis("off")
    ax.set_xlim(-2.6, layout.num_columns + 2.8)
    ax.set_ylim(-3.4, 6.2)

    for column in range(layout.num_columns):
        exponent = layout.top_exponent - column
        ax.text(column + 0.5, 5.55, f"$2^{{{exponent}}}$", ha="center", va="center", color=MUTED, fontsize=18)

    draw_row(ax, layout, 4.2, "$a$", a, layout.columns(a), COLOR_A)
    draw_row(ax, layout, 3.0, "$b$", b, layout.columns(b), COLOR_B)
    ax.plot([-0.2, layout.num_columns + 0.2], [2.55, 2.55], color=INK, linewidth=1.5)
    draw_row(ax, layout, 1.2, exact_label, exact, range(kept[0], layout.num_columns), COLOR_NEUTRAL)
    draw_row(ax, layout, 0.0, x_label, x, kept, COLOR_NEUTRAL)
    draw_row(ax, layout, -1.2, y_label, y, dropped, y_color, hatch="//")

    ax.plot([boundary, boundary], [-1.35, 2.35], color=INK, linestyle="--", linewidth=2)
    ax.text(
        (kept[0] + boundary) / 2,
        2.2,
        f"the {PRECISION} bits that $x$ can keep",
        ha="center",
        va="bottom",
        color=MUTED,
        fontsize=18,
    )
    ax.text(
        (boundary + layout.num_columns) / 2, 2.2, "do not fit", ha="center", va="bottom", color=MUTED, fontsize=18
    )
    ax.annotate(
        note,
        xy=((boundary + layout.num_columns) / 2, -1.3),
        xytext=((boundary + layout.num_columns) / 2 - 1.0, -2.9),
        ha="center",
        va="center",
        color=INK,
        fontsize=20,
        arrowprops={"arrowstyle": "->", "color": INK, "linewidth": 1.5},
    )
    ax.set_title(f"Toy doubles with {PRECISION} significant bits (standing for 53)", color=INK)
    fig.tight_layout()
    OUTPUT_DIR.mkdir(parents=True, exist_ok=True)
    fig.savefig(OUTPUT_DIR / name, dpi=100)
    plt.close(fig)
    print(f"{name}: a = {float(a):g}, b = {float(b):g}, exact = {float(exact):g}, x = {float(x):g}, y = {float(y):g}")


def draw_row(ax, layout, bottom, label, value, columns, color, hatch=None):
    """Draw the binary digits of `value` in the given columns, with its name and decimal value."""
    digits = layout.bits(value)
    for column in columns:
        ax.add_patch(
            Rectangle((column, bottom), 1, 0.9, facecolor=color, alpha=0.3, edgecolor="none", hatch=hatch)
        )
        ax.add_patch(Rectangle((column, bottom), 1, 0.9, facecolor="none", edgecolor=color, linewidth=2))
        ax.text(column + 0.5, bottom + 0.45, str(digits[column]), ha="center", va="center", color=INK)
    ax.text(-0.3, bottom + 0.45, label, ha="right", va="center", color=INK)
    ax.text(layout.num_columns + 0.3, bottom + 0.45, f"$= {float(value):g}$", ha="left", va="center", color=INK)


if __name__ == "__main__":
    main()
