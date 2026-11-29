---
title: "A Niggli reduction that cycled, and the 2Sum that fixed it"
excerpt: "A rounding error of 1e-8 broke the Niggli reduction in moyo. The fix is a dot product built on 2Sum, which returns the rounding error of a floating-point addition exactly."
---

[moyo](https://github.com/spglib/moyo) is a crystal symmetry library I write in Rust.
Its property tests recently found a lattice that `niggli_reduce` refuses to reduce: a primitive tetragonal lattice, about as harmless as lattices get, given in a heavily sheared basis ([issue #532](https://github.com/spglib/moyo/issues/532)).
About one generated basis in a million failed this way.

The fix ([PR #536](https://github.com/spglib/moyo/pull/536)) does not touch the tolerance or the reduction steps.
It replaces one matrix product with a compensated one, and the compensated product rests on a six-operation algorithm called [2Sum](https://en.wikipedia.org/wiki/2Sum).
This post explains both halves: why the reduction cycled, and how 2Sum removes the cause.

## Why the reduction cycled

Niggli reduction works on six numbers computed from the basis vectors `a`, `b`, `c`:

```text
A = a.a    B = b.b    C = c.c
xi = 2 b.c    eta = 2 c.a    zeta = 2 a.b
```

The Krivy-Gruber algorithm applies eight steps in a loop until none fires.
Each step compares these numbers and, if a condition holds, changes the basis by an integer matrix.
moyo accumulates the integer matrices in `trans_mat`, which is exact, and recomputes the cell after every step as `basis * trans_mat`.
Comparisons use an absolute tolerance `EPS = 1e-8`.

Step 5 is the one that matters here.
It fires if `|xi| > B`, or if `xi = -B` and `zeta < 0` (there is a third clause that plays no role here), and replaces `c` with `c - sign(xi) b`.
In exact arithmetic this sends `xi` to `xi - 2 sign(xi) B`.

The failing reduction cycled between two cells, both with `B = 80`:

```text
cell 1:  xi = -80 + 2e-9     equal to -B within EPS, so Step 5 fires and c becomes c + b
cell 2:  xi =  80 + 1.1e-8   above B + EPS, so Step 5 fires again and c becomes c - b
```

Exactly, the second `xi` is the first plus `2B`, so it should be `80 + 2e-9`: equal to `B` within the tolerance, and Step 5 should stay quiet.
The computed value was off by 9e-9, which was enough to cross `EPS`.
The cycle checker stopped the loop, and the basis left over (A = 8, B = 80, C = 1000, for a lattice whose reduced cell has A = B = 8, C = 800) is not reduced.

The 9e-9 comes from the product `basis * trans_mat`.
For the sheared basis, the entries of `basis` are a few thousand, the entries of `trans_mat` are also a few thousand, and the entries of the reduced cell are of order 1 to 30.
Each entry of the product is therefore a sum of three terms of order 1e7 that cancel almost completely.
A double carries about 16 digits, the cancellation eats 7 of them, and what is left is an entry good to about 1e-9.
Worse, the error is different for every `trans_mat`, so two cells related by an exact identity get unrelated errors.

A larger `EPS` only moves the problem to a more sheared basis.
What the algorithm needs is that the cells it compares are consistent with each other, and that means computing the product accurately.

## 2Sum: the rounding error of a sum is a float

The starting point is a fact that surprised me when I first met it.
Let `s = fl(a + b)` be the floating-point sum of two doubles, rounded to nearest.
Then the rounding error `t = a + b - s` is itself a double, and it can be computed with five more floating-point operations:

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
The pair `(x, y)` represents `a + b` with no error at all, which is why such an operation is called an error-free transformation.
For example, `two_sum(0.1, 0.2)` returns `(0.30000000000000004, -2.7755575615628914e-17)`: the familiar wrong digit and, next to it, exactly how wrong it is.

Why is the error representable?
It is a multiple of the last bit of the smaller operand, since `a`, `b`, and `s` all are.
And it is no larger in magnitude than the smaller operand, because rounding to nearest never does worse than returning the larger operand unchanged.
A multiple of the last bit of `b` that is no larger than `b` fits in the significand of a double.

The five extra operations recover that error without leaving double precision.
`z = x - a` is the amount that was actually added to `a`, and `x - z` is the amount of `a` that actually survived in `x`.
The differences `b - z` and `a - (x - z)` are what each operand lost, and their sum is the error.
The Wikipedia article writes the same computation with the roles of `a` and `b` swapped (it subtracts `b` first); both orders work, since the algorithm is symmetric.

If `|a| >= |b|` is known in advance, three operations suffice: `s = a + b`, `z = s - a`, `t = b - z`.
This is Fast2Sum.
Its precondition is real: `fast_two_sum(1e-16, 1.0)` returns an error term of 1.11e-16 where the true error is 1e-16.
2Sum costs twice as much and needs neither a comparison nor a branch, which is the better deal in an inner loop where the operands arrive in no particular order.

The guarantee holds under round-to-nearest, which is the IEEE 754 default, as long as the sum does not overflow.

According to the Wikipedia article, both algorithms were first published by Ole Møller in 1965.
Fast2Sum is implicit in Kahan's [compensated summation](https://en.wikipedia.org/wiki/Kahan_summation_algorithm) of the same year, Dekker factored it out in 1971 for double-double arithmetic, and the names 2Sum and Fast2Sum seem to go back to Shewchuk in 1997.
The paper I followed credits TwoSum to Knuth, who treats it in Volume 2 of The Art of Computer Programming.

## The same trick for a product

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

## Dot2: a dot product that keeps what it would have thrown away

With the two helpers, the accurate dot product is short.
This is Algorithm 5.3 (Dot2) of Ogita, Rump, and Oishi, ["Accurate Sum and Dot Product"](https://doi.org/10.1137/030601818), SIAM J. Sci. Comput. 26(6), 1955-1988 (2005), as it appears in moyo for each entry of `basis * trans_mat`:

```rust
fn transform_basis(basis: &Matrix3<f64>, trans_mat: &Matrix3<i32>) -> Matrix3<f64> {
    Matrix3::from_fn(|i, j| {
        let (mut p, mut s) = two_product(basis[(i, 0)], trans_mat[(0, j)] as f64);
        for k in 1..3 {
            let (h, r) = two_product(basis[(i, k)], trans_mat[(k, j)] as f64);
            let (next_p, q) = two_sum(p, h);
            p = next_p;
            s += q + r;
        }
        p + s
    })
}
```

`p` goes through exactly the operations of the plain dot product, so at the end of the loop it is the plain result.
`s` collects everything the plain evaluation discards: `r` from each product and `q` from each addition into `p`.
The only operations that still round are the additions into `s` and the final `p + s`, and they act on terms that are smaller than `p` by a factor of about 1e-16.
Their errors are second order.

The paper makes this precise.
With `eps = 2^-53` and `gamma_n = n eps / (1 - n eps)`, the plain dot product of length `n` satisfies

```text
|res - x.y| <= gamma_n |x|.|y|
```

where `|x|.|y|` is the dot product of the absolute values, and Dot2 satisfies (Proposition 5.5, if no underflow occurs)

```text
|res - x.y| <= eps |x.y| + gamma_n^2 |x|.|y|
```

The first term is the unavoidable rounding of the result itself.
The second is the plain bound with one more factor of `gamma_n`: the result is as good as if it had been computed in twice the working precision and rounded back.

The cost is ten floating-point operations per term instead of two, on a 3x3 matrix, once per reduction step.
It does not show up anywhere.

## What it does to the failing lattice

I checked the numbers in Python, with rational arithmetic as the reference, on the transformation that takes the sheared basis of the issue to its reduced cell.
There the entries of the basis reach 2800, those of the transformation 5200, and `|x|.|y|` is 1.3e7 for results of magnitude 3 to 28.

| | bound | measured maximum error |
| --- | --- | --- |
| plain product | 4.3e-9 | 2.5e-10 |
| Dot2 | 1.4e-24 plus the final rounding | 0 |

Every entry computed by Dot2 equals the exact product rounded to a double.
An error of 2.5e-10 in the entries looks small next to `EPS = 1e-8`, but `xi = 2 b.c` multiplies it by the lengths of the vectors, and with `c` around 30 that is already of order 1e-8.

In moyo, the reproducer now reduces to A = B = 8 and C = 800.
The pull request also reports a stress run over ten million random sheared bases of tetragonal, cubic, and orthorhombic lattices: 332 unreduced results with the plain product, none with the compensated one.

## What I take from it

The reduction never needed more than double precision in its inputs or outputs.
It needed two computed cells to agree on an identity, `xi -> xi - 2B`, that holds exactly for the true cells.
A tolerance cannot buy that, because the errors of the two cells are unrelated; a product that is correct to the last bit can, because then both cells carry the same error, namely almost none.

2Sum is the smallest piece of that.
It takes an operation that everyone knows is inexact and returns, at the price of five more additions, the exact amount by which it is inexact.
