# Endpoint certificates for signed area

The [Newton lessons](newton-stopping.md) used two endpoints to locate an unknown number. Can sampled heights do the same for the integral of a function? Suppose a sensor records a nondecreasing rate \(f\) over an interval \([a,b]\). The height at the start gives a conservative total, and the height at the end gives an upper total. This inference uses the order of the intervening heights. The rate may be negative, as happens when a tank is draining.

We assume \(a\le b\), and write \(I=\int_a^b f(x)\,dx\), with \(f\) integrable on the interval. Use order preservation of integration and the formula \(\int_a^b c\,dx=(b-a)c\) for a constant. These are the only integral rules needed for the single-panel bound. The formal source uses Mathlib's real interval integral with volume measure. For the continuous examples here this is the usual definite integral.

After this lesson you should be able to certify an interval from ordered samples, explain why signed areas cause no change in the inequalities, and construct an example in which equal endpoint readings fail to certify the integral.

## The first panel

**N1-QE-01 · Endpoint sums.** Start with one panel, the interval \([a,b]\). Its left and right rectangle contributions are
\[
L_0(a,b)=(b-a)f(a),\qquad U_0(a,b)=(b-a)f(b).
\]
For \(n+1\) rounds, split the interval at \(m=(a+b)/2\) and apply \(n\) more rounds in each half. Thus
\[
L_{n+1}(a,b)=L_n(a,m)+L_n(m,b),\qquad
U_{n+1}(a,b)=U_n(a,m)+U_n(m,b).
\]
This recursion defines both sums for every natural number \(n\), including \(0\). The first argument of Lean's `rectangles` chooses the sampled endpoint in the base case.

**N1-QE-02 · One-panel enclosure.** If \(f\) is nondecreasing on \([a,b]\), then \(L_0(a,b)\le I\le U_0(a,b)\).

*Proof.* Every \(x\in[a,b]\) satisfies \(a\le x\le b\). All three points belong to the interval. The hypothesis therefore gives \(f(a)\le f(x)\le f(b)\). Integrate each inequality on the same oriented interval with \(a\le b\). The two constant integrals are \((b-a)f(a)\) and \((b-a)f(b)\), which gives the enclosure. The Lean proof constructs both pointwise comparisons before applying order preservation of integration. \(\square\)

[Figure N1-QE-F1](../figures/quadrature-endpoints.svg) shows the comparison for a positive increasing graph. The proof uses the same inequalities when a height lies below the axis. In that case the products represent signed contributions.

## Why the ordering assumption matters

**N1-QE-03 · Equal readings with nonzero integral.** Let \(f(x)=x^2-x\) on \([0,1]\). Both endpoint readings are \(0\), so the two rectangle sums are \(0\). The function is a continuous polynomial. By linearity and the power rule for integration,
\[
\int_0^1 (x^2-x)\,dx
=\left[\frac{x^3}{3}\right]_0^1-\left[\frac{x^2}{2}\right]_0^1
=\frac13-\frac12=-\frac16 .
\]
Thus the single point supplied by the two endpoint sums fails to enclose this integral. Endpoint agreement constrains two values of \(f\). Monotonicity supplies the comparisons throughout the interval, which is exactly the step that requires a hypothesis beyond integrability. The Lean proof checks the endpoint arithmetic and computes the two integrals separately. \(\square\)

### Exercise N1-QE-E1

★ · Degenerate interval. Suppose both endpoints equal \(a\). Show that every left and right rectangle sum and the integral are zero at all refinement depths.

*Hint 1.* Begin with the width of the sole panel.

*Hint 2.* Find the midpoint of \([a,a]\) before applying the recursion.

[Solution N1-QE-E1](#solution-n1-qe-e1)

### Solution N1-QE-E1

[Exercise N1-QE-E1](#exercise-n1-qe-e1). At depth \(0\) the width is \(a-a=0\), and multiplying either sample by zero gives zero. At depth \(n+1\) the midpoint is \((a+a)/2=a\). Both child sums are depth-\(n\) sums on \([a,a]\), so both are zero by induction. The integral with equal endpoints is zero by the definition of the oriented integral. This conclusion needs no order hypothesis on \(f\). \(\square\)

Continue to [a provable trapezoid error budget](quadrature-dyadic.md) to choose a refinement depth and to account for error introduced by evaluation or arithmetic.
