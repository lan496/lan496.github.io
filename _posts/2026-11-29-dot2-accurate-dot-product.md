---
title: "2Sum and Dot2: a dot product as if in twice the working precision"
excerpt: "Dot2 computes a dot product in plain doubles and still gets the answer a 106-bit computation would give. It works because the rounding error of a floating-point sum or product is itself a double, and 2Sum returns it exactly."
---

I recently fixed a rounding problem in [moyo](https://github.com/spglib/moyo) by replacing a 3x3 matrix product with a compensated one ([PR #536](https://github.com/spglib/moyo/pull/536)).
The compensated product is Algorithm 5.3 (Dot2) of Ogita, Rump, and Oishi, ["Accurate Sum and Dot Product"](https://doi.org/10.1137/030601818), SIAM J. Sci. Comput. 26(6), 1955-1988 (2005).
It is a short loop with no branches, and it returns the dot product as if it had been computed in twice the working precision and then rounded to a double.

This post is my attempt to understand why it works.
The whole algorithm rests on one building block, [2Sum](https://en.wikipedia.org/wiki/2Sum), so most of the post is about that.

## The problem: cancellation

Take `n = 2^27` and compute `(n + 1)^2 + 0.5^2 - n (n + 2)` as a dot product:

```text
x = (n + 1,  0.5,  -n)
y = (n + 1,  0.5,  n + 2)
```

Since `(n + 1)^2 - n (n + 2) = 1`, the exact answer is 1.25.
In double precision the plain loop returns 0.

Two things go wrong.
`(n + 1)^2 = 2^54 + 2^28 + 1` needs 55 bits, so the product is rounded and the final 1 is lost.
Then 0.25 is added to a number of size 2^54, where the spacing between doubles is 4, and it is lost as well.
The last term cancels everything that is left.

The standard error bound says the same thing in general.
With `eps = 2^-53` and `gamma_n = n eps / (1 - n eps)`, the plain dot product of length `n` satisfies

```text
|res - x.y| <= gamma_n |x|.|y|
```

where `|x|.|y|` is the dot product of the absolute values.
The error is small relative to the terms, not relative to the result.
Dividing by `|x.y|` gives a relative error of about `eps * cond`, where `cond = 2 |x|.|y| / |x.y|` is the condition number of the dot product.
In the example `|x|.|y|` is about 3.6e16 and the result is 1.25, so nothing is left.

## 2Sum: the rounding error of a sum is a double

Let `s = fl(a + b)` be the floating-point sum of two doubles, rounded to nearest.
The rounding error `t = a + b - s` is itself a double, and it can be computed with five more floating-point operations:

```rust
/// Return `(x, y)` with `x = fl(a + b)` and `x + y = a + b` exactly.
fn two_sum(a: f64, b: f64) -> (f64, f64) {
    let x = a + b;
    let z = x - a;
    let y = (a - (x - z)) + (b - z);
    (x, y)
}
```

This is 2Sum.
The pair `(x, y)` represents `a + b` with no error at all, which is why the operation is called an error-free transformation.
For example, `two_sum(0.1, 0.2)` returns `(0.30000000000000004, -2.7755575615628914e-17)`: the familiar wrong digit and, next to it, exactly how wrong it is.

Why is the error representable?
It is a multiple of the last bit of the smaller operand, since `a`, `b`, and `s` all are.
And it is no larger in magnitude than the smaller operand, because rounding to nearest never does worse than returning the larger operand unchanged.
A multiple of the last bit of `b` that is no larger than `b` fits in the significand of a double.

The five extra operations recover that error without leaving double precision.
`z = x - a` is the amount that was actually added to `a`, and `x - z` is the amount of `a` that actually survived in `x`.
The differences `b - z` and `a - (x - z)` are what each operand lost, and their sum is the error.
The Wikipedia article writes the same computation with the roles of `a` and `b` swapped (it subtracts `b` first); both orders work, since the algorithm is symmetric.

The guarantee holds under round-to-nearest, which is the IEEE 754 default, as long as the sum does not overflow.

## Dekker's version and Knuth's version

There are two algorithms for the error of a sum, and the paper lists both: TwoSum, credited to Knuth, is the six-operation one above, and FastTwoSum, credited to Dekker, takes three.
Wikipedia calls them 2Sum and Fast2Sum.

```rust
/// Return `(x, y)` with `x = fl(a + b)` and `x + y = a + b` exactly, provided `|a| >= |b|`.
fn fast_two_sum(a: f64, b: f64) -> (f64, f64) {
    let x = a + b;
    let z = x - a;
    let y = b - z;
    (x, y)
}
```

The two start the same way: `z = x - a` is the part of `b` that arrived in `x`, and `b - z` is the part that did not.
Dekker's version stops there.
That is correct when `a` is the larger operand, because then `x - a` is computed without rounding.

When `a` is the smaller operand, `x - a` can round, and the result is wrong.
For `a = 1e-16` and `b = 1.0`, the sum is `x = 1.0`, but `x - a` rounds to `0.9999999999999999`, and Dekker's version returns an error of 1.11e-16 where the true error is 1e-16.
On 200,000 random pairs with no ordering, it was inexact for 46% of them.

Knuth's version adds the mirror-image term `a - (x - z)`: the part of `a` that did not arrive in `x`.
When `|a| >= |b|`, `x - z` returns `a` exactly, this term is zero, and the two algorithms return the same result.
So Knuth's version is Dekker's plus three operations that repair the case Dekker's excludes.

| | Dekker (FastTwoSum) | Knuth (TwoSum) |
| --- | --- | --- |
| floating-point operations | 3 | 6 |
| precondition | `a` is the larger operand in magnitude | none |
| for unordered input | compare and swap first | nothing to do |

The choice is between a branch and three additions.
In Dot2 the operands are the running sum `p` and the next product `h`, and either can be the larger one, so Dekker's version would need a comparison in every iteration.
A branch that the processor cannot predict costs more than three additions and prevents the loop from being vectorized, which is why the paper uses Knuth's version, and so does moyo.
Dekker's version is the right one where the ordering comes for free, for example when renormalizing a double-double number whose high part dominates by construction.

On the history, the Wikipedia article says that both algorithms were first published by Ole Møller in 1965.
The three-operation form is implicit in Kahan's [compensated summation](https://en.wikipedia.org/wiki/Kahan_summation_algorithm) of the same year, Dekker factored it out in 1971 for double-double arithmetic, and the names 2Sum and Fast2Sum seem to go back to Shewchuk in 1997.

## TwoProduct: the same for a product

A product has the same property: if `x = fl(a * b)`, then `a * b - x` is a double, provided nothing underflows.
With a fused multiply-add the error takes one operation.
`a.mul_add(b, -x)` computes `a * b - x` with a single rounding at the end, and since the exact value is representable, that rounding changes nothing:

```rust
/// Return `(x, y)` with `x = fl(a * b)` and `x + y = a * b` exactly, if no underflow occurs.
fn two_product(a: f64, b: f64) -> (f64, f64) {
    let x = a * b;
    let y = a.mul_add(b, -x);
    (x, y)
}
```

This is Algorithm 3.5 (TwoProductFMA) of the paper.
In the example above, `two_product(n + 1, n + 1)` returns `(2^54 + 2^28, 1)`: the lost 1 is back.

## Dot2

With the two helpers, the algorithm is short:

```rust
fn dot2(x: &[f64], y: &[f64]) -> f64 {
    let (mut p, mut s) = two_product(x[0], y[0]);
    for k in 1..x.len() {
        let (h, r) = two_product(x[k], y[k]);
        let (next_p, q) = two_sum(p, h);
        p = next_p;
        s += q + r;
    }
    p + s
}
```

Two accumulators run side by side.

`p` goes through exactly the operations of the plain loop: round each product, add it to the running sum, round again.
At the end of the loop, `p` is the plain dot product, bit for bit.

`s` collects what those operations throw away: `r` is the rounding error of the product, and `q` is the rounding error of adding it to `p`.

## The identity behind it

Write `h_k`, `r_k`, `p_k`, `q_k` for the values in iteration `k`.
The two error-free transformations say, exactly,

```text
x_k y_k       = h_k + r_k     (two_product)
p_{k-1} + h_k = p_k + q_k     (two_sum)
```

Summing the first line over `k` and telescoping the second gives

```text
x.y = p_n + (r_1 + q_2 + r_2 + ... + q_n + r_n)
```

This is an equality between real numbers, with no approximation in it.
The exact dot product is the plain result `p_n` plus a sum of `2n - 1` doubles, and the algorithm holds every one of them in its hands.
The sum in parentheses is precisely the error of the plain dot product.

So Dot2 does not compute the dot product more carefully.
It computes it as carelessly as the plain loop does, computes the resulting error on the side, and adds the two at the end.

The trace of the example shows it:

| k | exact product | h | r | p | q | s |
| --- | --- | --- | --- | --- | --- | --- |
| 1 | 2^54 + 2^28 + 1 | 2^54 + 2^28 | 1 | 2^54 + 2^28 | | 1 |
| 2 | 0.25 | 0.25 | 0 | 2^54 + 2^28 | 0.25 | 1.25 |
| 3 | -(2^54 + 2^28) | -(2^54 + 2^28) | 0 | 0 | 0 | 1.25 |

The plain result is `p = 0`, its error is `s = 1.25`, and `p + s = 1.25` is the exact answer.

## What still rounds

If the identity is exact, where does Dot2 lose anything?
Only in two places: the additions that accumulate `s`, and the final `p + s`.

The terms of `s` are rounding errors, so each is smaller than the quantity it came from by a factor of `eps`: `|r_k| <= eps |h_k|` and `|q_k| <= eps |p_k|`.
Their absolute values add up to something of order `n eps |x|.|y|`, the same size as the plain error bound.
Summing them with ordinary floating-point additions commits a relative error of order `n eps` again, so the error of `s` is of order `(n eps)^2 |x|.|y|`.
The final addition rounds `p + s` once, which costs a relative `eps` of the result.

That sketch is mine; the paper proves the precise statement (Proposition 5.5, if no underflow occurs):

```text
|res - x.y| <= eps |x.y| + gamma_n^2 |x|.|y|
```

The first term is the unavoidable rounding of the result to a double.
The second is the plain bound with one more factor of `gamma_n`, which is what a computation with 106 bits would give.
Dividing by `|x.y|`, the relative error is at most `eps + gamma_n^2 cond / 2`.

This also says where Dot2 stops helping.
As long as `cond` is well below `1 / eps`, about 1e16, the second term is negligible and the result is accurate to the last bit or so.
Beyond that the error grows like `eps^2 cond`, and near `cond = 1 / eps^2`, about 1e32, no digit is left.
Dot2 buys one extra factor of `eps`, not exactness.
The same paper gives DotK for K-fold precision when that is not enough.

## Measuring it

I generated dot products of length 10 with prescribed cancellation and compared both algorithms against rational arithmetic in Python.
The table shows the median relative error; each sample is assigned to the nearest label on a logarithmic scale.

| cond | plain | Dot2 |
| --- | --- | --- |
| 1e4 | 4.3e-13 | 3.6e-17 |
| 1e8 | 4.0e-9 | 3.6e-17 |
| 1e12 | 4.4e-5 | 3.8e-17 |
| 1e16 | 0.5 | 7.6e-17 |
| 1e20 | 5e3 | 4.2e-13 |
| 1e24 | 4e7 | 3.6e-9 |
| 1e28 | 4e11 | 3.9e-5 |
| 1e32 | 4e15 | 0.4 |

The Dot2 column is the plain column shifted down by sixteen orders of magnitude, with a floor near `eps = 1.1e-16`.
Up to `cond = 1e12`, every one of the Dot2 results in the sample was within `eps` relative error of the exact value.

## What it costs

Per term, the plain loop does a multiplication and an addition.
Dot2 does a multiplication, a fused multiply-add, the six operations of 2Sum, and two more additions: ten operations instead of two, no branches, no extra memory, and no sorting of the input.
Without a fused multiply-add, the product error has to be computed by splitting each factor into two halves, a technique that also goes back to Dekker and that the paper counts as 17 operations for TwoProduct.

Compared with Kahan's compensated summation, the error of each addition is captured exactly by 2Sum and kept in a separate accumulator, instead of being computed by Dekker's three operations, whose precondition the loop does not guarantee, and fed back into the next term.
Compared with a double-double accumulator, the low-order part is summed with plain additions and never renormalized, which makes it cheaper.

## Where I needed it

In moyo, the [Niggli reduction](https://github.com/spglib/moyo/issues/532) recomputes the cell after every step as `basis * trans_mat`, where `trans_mat` is an exact integer matrix.
For a heavily sheared basis, both factors have entries of a few thousand while the reduced cell has entries of order 1 to 30, so every entry of the product is a dot product of length 3 whose terms, of order 1e7, cancel almost completely.
The plain product left errors of about 1e-9 that differed from one `trans_mat` to the next, and the reduction, which compares cells with a tolerance of 1e-8, ended up cycling.

For the transformation that takes the basis of the issue to its reduced cell, I measured:

| | bound | maximum error of an entry |
| --- | --- | --- |
| plain product | 4.3e-9 | 2.5e-10 |
| Dot2 | 1.4e-24 plus the final rounding | 0 |

Every entry computed by Dot2 equals the exact product rounded to a double.
Its absolute bound of 1.4e-24 is far below anything the reduction compares, so for this use it behaves as an exact product.
