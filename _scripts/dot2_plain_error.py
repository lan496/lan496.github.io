# /// script
# requires-python = ">=3.10"
# dependencies = ["matplotlib", "seaborn"]
# ///
"""Relative error of the plain floating-point dot product against its condition number.

Writes assets/images/dot2/plain_error.png for _posts/2026-11-29-dot2-accurate-dot-product.md.

    uv run _scripts/dot2_plain_error.py
"""

import math
import random
from fractions import Fraction
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import seaborn as sns  # noqa: E402

sns.set_context("poster")
plt.rcParams["axes.grid"] = True
plt.rcParams["grid.linewidth"] = 0.2

OUTPUT = Path(__file__).resolve().parent.parent / "assets/images/dot2/plain_error.png"
LENGTH = 10
NUM_SAMPLES = 2000
MAX_BITS = 66
EPS = 2.0**-53
SERIES_COLOR = "#2a78d6"
REFERENCE_COLOR = "#0b0b0b"


def main():
    rng = random.Random(0)
    conds = []
    errors = []
    num_exact = 0
    for _ in range(NUM_SAMPLES):
        xs, ys = generate_dot(rng, LENGTH, rng.uniform(2, MAX_BITS))
        exact = dot_exact(xs, ys)
        if exact == 0:
            continue
        abs_dot = sum(abs(Fraction(x) * Fraction(y)) for x, y in zip(xs, ys))
        error = abs(Fraction(dot_plain(xs, ys)) - exact) / abs(exact)
        if error == 0:
            num_exact += 1
            continue
        conds.append(float(2 * abs_dot / abs(exact)))
        errors.append(float(error))
    print(f"plotted {len(conds)} samples, skipped {num_exact} with zero error")
    print(f"condition number: {min(conds):.1e} to {max(conds):.1e}")
    print(f"relative error: {min(errors):.1e} to {max(errors):.1e}")

    gamma = LENGTH * EPS / (1 - LENGTH * EPS)
    x_low, x_high = 0, 20
    y_low, y_high = -18, 6
    bound_x = [10.0**x_low, 10.0**x_high]
    bound_y = [gamma * c / 2 for c in bound_x]

    fig, ax = plt.subplots(figsize=(11, 9))
    ax.scatter(conds, errors, s=14, color=SERIES_COLOR, alpha=0.5, linewidths=0, label="plain dot product")
    ax.plot(bound_x, bound_y, color=REFERENCE_COLOR, linestyle="--", label=r"bound $\gamma_n\,\mathrm{cond}/2$")
    ax.axhline(1.0, color=REFERENCE_COLOR, linestyle=":")
    ax.annotate("no correct digit", xy=(10.0**x_low, 1.0), xytext=(10, 8), textcoords="offset points")
    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_xlim(10.0**x_low, 10.0**x_high)
    ax.set_ylim(10.0**y_low, 10.0**y_high)
    ax.set_xticks([10.0**e for e in range(x_low, x_high + 1, 4)])
    ax.set_yticks([10.0**e for e in range(y_low, y_high + 1, 4)])
    ax.minorticks_off()
    ax.set_xlabel("condition number")
    ax.set_ylabel("relative error")
    ax.set_title(f"Plain dot product, double precision, n = {LENGTH}")
    ax.legend(loc="lower right", markerscale=3)
    fig.tight_layout()
    OUTPUT.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(OUTPUT, dpi=100)
    print(f"wrote {OUTPUT}")


def generate_dot(rng, length, bits):
    """Return vectors whose dot product has a condition number of roughly 2^bits.

    The first half has exponents up to bits / 2. Each element of the second half is chosen so
    that the exact partial dot product shrinks towards order 1, which forces the cancellation.
    """
    half = length // 2
    top = bits / 2
    exponents = [rng.uniform(0, top) for _ in range(half)]
    exponents[0] = top
    xs = [rng.uniform(-1, 1) * 2.0**e for e in exponents]
    ys = [rng.uniform(-1, 1) * 2.0**e for e in exponents]
    for i in range(half, length):
        e = top * (length - 1 - i) / (length - 1 - half)
        x = rng.uniform(-1, 1) * 2.0**e
        target = Fraction(rng.uniform(-1, 1) * 2.0**e)
        xs.append(x)
        ys.append(float((target - dot_exact(xs[:-1], ys)) / Fraction(x)))
    return xs, ys


def dot_plain(xs, ys):
    acc = 0.0
    for x, y in zip(xs, ys):
        acc += x * y
    return acc


def dot_exact(xs, ys):
    return sum(Fraction(x) * Fraction(y) for x, y in zip(xs, ys))


if __name__ == "__main__":
    main()
