# /// script
# requires-python = ">=3.10"
# dependencies = ["matplotlib", "seaborn"]
# ///
"""Relative error of the plain dot product and of Dot2 against the condition number.

Writes two figures for _posts/2026-11-29-dot2-accurate-dot-product.md:
- assets/images/dot2/plain_error.png: the plain dot product alone
- assets/images/dot2/dot2_error.png: the plain dot product and Dot2

    uv run _scripts/dot2_error_vs_cond.py
"""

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

OUTPUT_DIR = Path(__file__).resolve().parent.parent / "assets/images/dot2"
LENGTH = 10
NUM_SAMPLES = 2000
EPS = 2.0**-53
GAMMA = LENGTH * EPS / (1 - LENGTH * EPS)
PLAIN_COLOR = "#2a78d6"
DOT2_COLOR = "#eb6834"
REFERENCE_COLOR = "#0b0b0b"


def main():
    # Plain dot product alone, up to a condition number of 2^66.
    samples = measure(random.Random(0), max_bits=66)
    fig, ax = plt.subplots(figsize=(11, 9))
    scatter(ax, samples, "plain", "o", PLAIN_COLOR, "plain dot product")
    plot_bound(ax, 20, lambda c: GAMMA * c / 2, "--", r"bound $\gamma_n\,\mathrm{cond}/2$")
    finish(ax, x_high=20, y_high=6, title=f"Plain dot product, double precision, n = {LENGTH}")
    save(fig, "plain_error.png")

    # Plain dot product and Dot2, up to a condition number of 2^106.
    samples = measure(random.Random(1), max_bits=106)
    fig, ax = plt.subplots(figsize=(13, 10))
    scatter(ax, samples, "plain", "o", PLAIN_COLOR, "plain dot product")
    scatter(ax, samples, "dot2", "s", DOT2_COLOR, "Dot2")
    plot_bound(ax, 32, lambda c: GAMMA * c / 2, "--", r"plain bound $\gamma_n\,\mathrm{cond}/2$")
    plot_bound(
        ax, 32, lambda c: EPS + GAMMA**2 * c / 2, "-.", r"Dot2 bound $\mathrm{eps} + \gamma_n^2\,\mathrm{cond}/2$"
    )
    finish(
        ax,
        x_high=32,
        y_high=18,
        title=f"Plain dot product and Dot2, double precision, n = {LENGTH}",
        legend_loc="upper left",
    )
    save(fig, "dot2_error.png")

    for low, high in [(0, 12), (12, 16)]:
        worst = max(s["dot2"] for s in samples if 10.0**low <= s["cond"] < 10.0**high)
        print(f"largest Dot2 error for cond in [1e{low}, 1e{high}): {worst:.2e} = {worst / EPS:.2f} eps")


def measure(rng, max_bits):
    """Condition number and relative errors of both algorithms for random dot products."""
    samples = []
    for _ in range(NUM_SAMPLES):
        xs, ys = generate_dot(rng, LENGTH, rng.uniform(2, max_bits))
        exact = dot_exact(xs, ys)
        if exact == 0:
            continue
        abs_dot = sum(abs(Fraction(x) * Fraction(y)) for x, y in zip(xs, ys))
        samples.append(
            {
                "cond": float(2 * abs_dot / abs(exact)),
                "plain": float(abs(Fraction(dot_plain(xs, ys)) - exact) / abs(exact)),
                "dot2": float(abs(Fraction(dot2(xs, ys)) - exact) / abs(exact)),
            }
        )
    return samples


def scatter(ax, samples, key, marker, color, label):
    """Plot the nonzero errors; a zero cannot be shown on a logarithmic axis."""
    shown = [s for s in samples if s[key] > 0]
    print(f"{label}: plotted {len(shown)} samples, skipped {len(samples) - len(shown)} with zero error")
    ax.scatter(
        [s["cond"] for s in shown],
        [s[key] for s in shown],
        s=14,
        marker=marker,
        color=color,
        alpha=0.5,
        linewidths=0,
        label=label,
    )


def plot_bound(ax, x_high, bound, linestyle, label):
    conds = [10.0 ** (x_high * i / 200) for i in range(201)]
    ax.plot(conds, [bound(c) for c in conds], color=REFERENCE_COLOR, linestyle=linestyle, label=label)


def finish(ax, x_high, y_high, title, legend_loc="lower right"):
    x_low, y_low = 0, -18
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
    ax.set_title(title)
    ax.legend(loc=legend_loc, markerscale=3)


def save(fig, name):
    fig.tight_layout()
    OUTPUT_DIR.mkdir(parents=True, exist_ok=True)
    fig.savefig(OUTPUT_DIR / name, dpi=100)
    plt.close(fig)
    print(f"wrote {OUTPUT_DIR / name}")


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


def dot2(xs, ys):
    p, s = two_product(xs[0], ys[0])
    for x, y in zip(xs[1:], ys[1:]):
        h, r = two_product(x, y)
        p, q = two_sum(p, h)
        s += q + r
    return p + s


def two_sum(a, b):
    x = a + b
    z = x - a
    return x, (a - (x - z)) + (b - z)


def two_product(a, b):
    x = a * b
    # The error of a product is a double, so this conversion is exact, like a fused multiply-add.
    return x, float(Fraction(a) * Fraction(b) - Fraction(x))


def dot_exact(xs, ys):
    return sum(Fraction(x) * Fraction(y) for x, y in zip(xs, ys))


if __name__ == "__main__":
    main()
