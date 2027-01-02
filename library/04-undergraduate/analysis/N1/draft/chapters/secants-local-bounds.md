# Secants and local bounds

**Prerequisites.** The increment quotient and the derivative of the square
from [The square function](square-derivative.md), plus the product rule.
In this lesson you will recover an exact slope from two samples, decide
whether their order matters, and test whether the same slope occurs at
the midpoint.

Two readings fix the rise and the run of a chord. For the square, the
slope of that chord identifies where to find a parallel tangent. A cubic
will show which part of this conclusion depends on the shape of the graph.

## A quotient in endpoint coordinates

**N1-SL-01 · Secant slope.** For a real function \(f\) and distinct real
points \(x,y\), write
\[
S_f(x,y)=\frac{f(y)-f(x)}{y-x}.
\]
The numerator measures the signed rise in function value. The denominator
measures the signed horizontal displacement. Lean's real division is
total, so the definition can be evaluated at equal endpoints, though the
geometric notion requires distinct points.

**N1-SL-02 · Two coordinates for one secant.** For \(x\ne y\), the secant
slope is the increment quotient with base \(x\) and increment \(y-x\):
\(S_f(x,y)=Q_f(x,y-x)\). Substitute \(h=y-x\) in the earlier formula.
Then \(x+h=x+(y-x)=y\), so the two numerator terms and the denominator
are identical. Lean also verifies the algebraic equality for the total
quotients at \(x=y\). No geometric slope is assigned there. \(\square\)

**N1-SL-03 · Factorization.** For all \(x,y\),
\(y^2-x^2=(y-x)(y+x)\). Expanding the product gives
\(y^2+yx-xy-x^2\). The middle terms cancel by commutativity. This
identity remains valid at equal points. \(\square\)

**N1-SL-04 · Secant of the square.** For \(x\ne y\), the function
\(q(t)=t^2\) satisfies \(S_q(x,y)=y+x\). Insert the factorization
into the numerator and cancel the nonzero factor \(y-x\). In Lean,
`div_eq_iff` makes the nonzero hypothesis explicit and asks for the
identity after multiplication. \(\square\)

**N1-SL-05 · Reversing the readings.** For distinct endpoints,
\(S_f(y,x)=S_f(x,y)\). Reversing the endpoints negates both the numerator
and the denominator. The two negatives cancel. Consequently, a negative
run alone tells you nothing about the sign of a slope: inspect the rise
as well. The same algebraic identity also holds for Lean's total version
at equal endpoints. \(\square\)

## The square and the midpoint

**N1-SL-06 · A tangent parallel to the chord.** Suppose \(x<y\). Then
the midpoint \(m=(x+y)/2\) lies strictly between the endpoints, and the
derivative of the square at \(m\) equals \(S_q(x,y)\). Indeed, both
\(m-x\) and \(y-m\) equal \((y-x)/2>0\). The square derivative
at \(m\) is \(2m=x+y\), and the secant calculation gives the same
value. Lean builds the two strict inequalities before applying
`square_derivative`. \(\square\)

[Figure SL.1 — Parallel chord and midpoint tangent on the square](../figures/secant-midpoint.svg) shows the chord from zero to two and the tangent at one.

A tempting rule is to sample the derivative at the midpoint of any
interval to recover the average rate. Try that rule on the cubic.

**N1-SL-07 · Derivative of the cubic.** For \(g(t)=t^3\), write
\(g(t)=t^2t\). The two product-rule contributions at \(t\) are
\((2t)t\) and \(t^2\cdot1\). Their sum is \(3t^2\). The Lean
proof applies the product rule to the square and the identity function,
then verifies the algebraic simplification. \(\square\)

**N1-SL-08 · Counterexample to a prescribed midpoint.** The cubic is
continuous and differentiable everywhere by the derivative just obtained.
On \([0,2]\) its secant slope is \((8-0)/2=4\), and its derivative
at the midpoint \(1\) is \(3\). Their inequality disproves the
midpoint rule even for a differentiable polynomial. The next lesson
proves an existence statement that allows the interior point to vary.
\(\square\)

## Exercises

### E1 · ★ Read the square at two and five

Compute the secant slope of the square between \(2\) and \(5\).
Give the displacement and the change in value. [Solution](#solution-e1)

**Hint 1.** Subtract the endpoints in the same order in both differences.

**Hint 2.** Check the division using the factorization.

### E2 · ★★ Symmetric readings

Let \(a>0\). Compute the slope of the chord from \(-a\) to \(a\)
on the square. Explain why the two distinct readings give a horizontal
chord. [Solution](#solution-e2)

**Hint 1.** The horizontal displacement is positive.

**Hint 2.** Apply the square's secant formula and add the two coordinates.

## Solutions

### Solution E1

The displacement is \(5-2=3\) and the rise is \(25-4=21\).
By the factorization the rise is \(3(5+2)\), so the quotient is
\(7\). A rise of \(21\) over a run of \(3\) agrees with seven
units of rise per unit of run. [Exercise](#e1---read-the-square-at-two-and-five)

### Solution E2

Since \(a>0\), the run \(a-(-a)=2a\) is positive. The sum of the
endpoints is \(a+(-a)=0\), so the secant formula gives slope zero.
The factorization then also gives zero rise. This is a horizontal
chord even though the graph bends between its ends.
[Exercise](#e2---symmetric-readings)
