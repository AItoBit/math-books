# Exact remainder

**Prerequisites.** The derivative of the square, expansion of a binomial,
and the order rules for absolute values and squares of nonnegative reals.

A tangent-line estimate saves an evaluation of the square. A certified
estimate also tells us how far the tangent value can lie from the true value.
We will calculate that distance exactly, then turn a bound on the input
increment into a bound on the output error. This gives a model for using a
first-order approximation with a stated tolerance.

## Isolating the tangent error

At base point \(x\), the first-order prediction for the value at \(x+h\)
is the base value \(x^2\) plus the slope \(2x\) times the signed increment
\(h\). The remainder is the true value minus that prediction.

**Exact remainder.** **(N1-ER-01)** For all real \(x,h\),
\((x+h)^2-x^2-2xh=h^2\). Expand the first square into
\(x^2+2xh+h^2\) and cancel the base term and linear term. In particular,
on either side of the base point the prediction lies at or below the true
value, because the remainder is a square. At \(h=0\) the two values coincide.

**Error per unit increment.** **(N1-ER-02)** For \(h\ne0\), the absolute
remainder divided by \(|h|\) is exactly \(|h|\). By the remainder identity
the numerator is \(|h^2|=|h|^2\). Divide by the nonzero factor \(|h|\),
leaving one copy. This equality isolates the quantity to control when choosing a small increment.

**Uniform absolute budget.** **(N1-ER-03)** If \(|h|\le\delta\), then the
absolute remainder is at most \(\delta^2\). Indeed, the assumption sandwiches
\(|h|\) between zero and \(\delta\), so squaring preserves the inequality.
The absolute remainder is exactly \(|h|^2\), giving the bound independently
of the base point.

## A numerical estimate

**Worked example.** **(N1-ER-04)** At \(x=3\), use the tangent to approximate
\((3+1/10)^2\). The estimate is \(9+6/10=48/5=9.6\).
The remainder is \((1/10)^2=1/100\). Adding it gives the exact
value \(961/100=9.61\). Subtraction gives the same error with positive
sign.

[Figure 1. The square and its tangent at three](../figures/quadratic-remainder.svg) shows the vertical gap at a separate sample with increment one.

## Exercises

### E1 · ★ Reverse the increment

At the same base point \(x=3\), take \(h=-1/5\). Calculate the prediction,
the true value and the signed remainder. [Solution](#solution-e1)

**Hint 1.** Multiply the slope by the signed increment.

**Hint 2.** Add \(h^2\) to the prediction to recover the true value.

### E2 · ★★ Can the budget be improved?

For an arbitrary base point and a radius \(\delta\ge 0\), exhibit an
increment with \(|h|\le\delta\) whose absolute remainder equals \(\delta^2\).
[Solution](#solution-e2)

**Hint 1.** Look at the endpoints of the allowed increment interval.

**Hint 2.** Take \(h=\delta\) and use nonnegativity before taking its absolute value.

## Solutions

### Solution E1

The tangent prediction is \(9+6(-1/5)=39/5=195/25\).
The exact remainder is \((-1/5)^2=1/25\). Adding gives the true
value \(196/25\), also obtained by squaring \(14/5\).
The prediction moved down from the base value, and the true value
still lies above the prediction. [Exercise](#e1---reverse-the-increment)

### Solution E2

Choose \(h=\delta\). Since \(\delta\ge0\), we have \(|h|=\delta\),
so this increment is admissible, including when \(\delta=0\).
The remainder identity gives \(\delta^2\), already nonnegative, so its
absolute value is \(\delta^2\). Every smaller bound therefore fails
at this increment. [Exercise](#e2---can-the-budget-be-improved)
