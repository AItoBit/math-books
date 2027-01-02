# Differentiating accumulation

A flow meter records a rate \(f(t)\), while a counter records the net amount that has passed since the initial time \(a\). Can you recover the rate at time \(x\) by watching the counter over a short interval? The interval can end before \(x\). At the start or end of the observation you can approach from only one side. This lesson turns both facts into a single slope estimate.

You will need the secant slope from [The square function](square-derivative.md), subtraction of interval integrals from [Integrating a sum](integrating-a-sum.md), the rectangle formula from [Constant accumulation](constant-accumulation.md), and the signed partition rule from [Reversing endpoints](reversing-endpoints.md). We use the ordinary integral bound that an integrand of absolute value at most \(K\) on a set of length \(L\) has an integral of absolute value at most \(KL\). It follows from the triangle inequality for integrals followed by comparison with the constant \(K\).

**N1-DA-01 · Definition.** For a real rate \(f\) and a reference point \(a\), let
\[
A_a(x)=\int_a^x f(t)\,dt.
\]
We use the oriented integral. If \(x<a\), interchange endpoints and change the sign. Integrability requirements belong to the results that use this function. Lean represents it as a total function on \(\mathbb R\), so its type alone supplies no integrability assumption.

**N1-DA-02 · Local change.** If \(f\) is interval-integrable from \(a\) to \(x\) and from \(x\) to \(y\), then \(A_a(y)-A_a(x)=\int_x^y f\).

*Proof.* Signed interval additivity applies to the two consecutive segments \(a\to x\) and \(x\to y\). It also covers overlapping segments traversed in opposite directions, since their contributions cancel. Thus \(A_a(x)+\int_x^y f=A_a(y)\). Subtract \(A_a(x)\). The Lean proof rewrites with the arbitrary-order version of the partition law and cancels that same term. \(\square\)

**N1-DA-03 · Distance inside a segment.** If \(t\) belongs to the closed segment with endpoints \(x,y\), then \(|t-x|\le |y-x|\).

*Proof.* When \(x\le t\le y\), both differences are nonnegative and \(t-x\le y-x\). When \(y\le t\le x\), the absolute values are \(x-t\) and \(x-y\), respectively, and \(x-t\le x-y\). Lean splits the membership proposition into these two orders. \(\square\)

[Figure DA.1 — A short interval to the left of the observation point and the strip of rates within K of f(x)](../figures/accumulation-local-strip.svg) shows the comparison with the horizontal line of height \(f(x)\).

**N1-DA-04 · Error in a secant reading.** Let \(y\ne x\), and assume the two integrability hypotheses of N1-DA-02. If \(|f(t)-f(x)|\le K\) throughout the closed segment with endpoints \(x,y\), then
\[
\left|\frac{A_a(y)-A_a(x)}{y-x}-f(x)\right|\le K.
\]

*Proof.* Replace the change in \(A_a\) by the integral over \(x\to y\). Put \(f(x)\) over the common denominator and recognise the product \((y-x)f(x)\) as the oriented integral of the constant \(f(x)\). Subtraction passes inside the integral, giving the quotient of \(\int_x^y(f(t)-f(x))\,dt\) by \(y-x\). The absolute value of this numerator is at most \(K|y-x|\). Indeed, orientation disappears under absolute value, and the half-open slice between the endpoints has length \(|y-x|\) and is inside the closed segment in the hypothesis. Divide by the strictly positive number \(|y-x|\). Lean follows these steps with the integral subtraction lemma, the constant formula, and Mathlib's integral norm bound. Using the absolute width at the last step handles decreasing endpoints without reversing an inequality. \(\square\)

## The derivative at an observation point

**N1-DA-05 · Differentiating within a closed interval.** Suppose \(f\) is continuous on \([a,b]\), and let \(x\in[a,b]\). The slope of \(A_a\) from \(x\) to \(y\) tends to \(f(x)\) as \(y\to x\) through \(y\in[a,b]\) with \(y\ne x\). Equivalently, \(A_a\) has derivative \(f(x)\) within \([a,b]\) at \(x\).

*Proof.* Let \(\varepsilon>0\). Continuity within \([a,b]\) at \(x\) supplies \(\delta>0\) such that \(|f(t)-f(x)|<\varepsilon/2\) whenever \(t\in[a,b]\) and \(|t-x|<\delta\). Pick \(y\) in the punctured interval with \(|y-x|<\delta\). The segments joining \(a\) to \(x\) and \(x\) to \(y\) lie inside \([a,b]\). The restrictions of the continuous rate to these compact segments are integrable. Each \(t\) between \(x\) and \(y\) obeys \(|t-x|\le |y-x|<\delta\) by N1-DA-03. Apply N1-DA-04 with \(K=\varepsilon/2\). The slope differs from \(f(x)\) by at most \(\varepsilon/2<\varepsilon\), which is the claimed limit. Lean opens the metric definitions of continuity and convergence to keep the same \(\delta\) and restricts the continuity hypothesis to the segments that supply integrability. \(\square\)

**N1-DA-06 · Direction at the endpoints.** A point \(y\in[a,b]\) distinct from \(a\) satisfies \(y-a>0\). A point \(y\in[a,b]\) distinct from \(b\) satisfies \(y-b<0\).

*Proof.* Membership gives \(a\le y\le b\). In the first case \(y\ne a\) makes the lower inequality strict. In the second case \(y\ne b\) makes the upper inequality strict. Subtract the corresponding endpoint. Thus for \(a<b\), N1-DA-05 gives the right derivative at \(a\) and the left derivative at \(b\). \(\square\)

**N1-DA-06A · The degenerate observation interval.** Deleting \(a\) from \([a,a]\) leaves the empty set.

*Proof.* Membership in \([a,a]\) forces equality to \(a\) by antisymmetry, and the deleted singleton contains exactly that point. There are no admissible secants, so the slope limit condition in N1-DA-05 supplies no information about the rate in this case. \(\square\)

**N1-DA-07 · Interior derivative.** Under the same continuity hypothesis, if \(a<x<b\), then \(A_a\) has the ordinary two-sided derivative \(f(x)\).

*Proof.* The open interval \((a,b)\) is a neighborhood of \(x\) contained in \([a,b]\). Points on either side sufficiently close to \(x\) therefore satisfy the same conditions used in N1-DA-05. The slope limit within that interval is the ordinary punctured limit. Lean transfers the within-derivative using the neighborhood inclusion. \(\square\)

**N1-DA-08 · Worked example.** Start a counter at \(0\) and feed it the affine rate \(f(t)=2t+1\) on \([0,2]\). Its right derivative at \(0\) is \(1\), and its left derivative at \(2\) is \(5\).

*Solution.* An affine function is continuous because the identity and the constants are continuous and addition and multiplication preserve continuity. Evaluate \(2(0)+1=1\) and \(2(2)+1=5\). Apply N1-DA-05 at each endpoint. At \(2\), the numerator \(A_0(y)-A_0(2)\) is taken in the direction of decreasing time. The denominator \(y-2\) has the same direction. The result is a rate expressed per unit of increasing time, so the endpoint value is \(5\). \(\square\)

## Exercises

### Exercise E1 — Move the reference point ★★★

Take two anchors \(a,b\) and two observation points \(x,y\). Assume interval integrability on the segments \(a\to x\), \(b\to x\), and \(x\to y\). Prove \(A_a(y)-A_b(y)=A_a(x)-A_b(x)\).

*Hint 1.* Compare the two changes before expanding the individual amounts.

*Hint 2.* Apply N1-DA-02 twice to the same segment \(x\to y\).

[Solution E1](#solution-e1)

### Exercise E2 — A constant rate ★★

For \(f(t)=c\), prove that the secant slope of \(A_a\) from \(x\) to \(y\) is exactly \(c\) whenever \(y\ne x\). Include the case \(y<x\).

*Hint 1.* Write the numerator as one signed integral.

*Hint 2.* Use the rectangle formula with signed width \(y-x\).

[Solution E2](#solution-e2)

### Exercise E3 — A negative instantaneous rate ★★

For \(f(t)=t^2-3\) and anchor \(0\), show that the ordinary derivative of \(A_0\) at \(1\) is \(-2\).

*Hint 1.* Find a closed observation interval containing \(1\) in its interior.

*Hint 2.* Prove continuity of the rate using the power and subtraction rules for continuous functions.

[Solution E3](#solution-e3)

## Solutions

### Solution E1

The two changes \(A_a(y)-A_a(x)\) and \(A_b(y)-A_b(x)\) are both \(\int_x^y f\) by N1-DA-02. Subtract these equations. The difference is zero, so regrouping gives \(A_a(y)-A_b(y)=A_a(x)-A_b(x)\). The initial reference shifts the value of the counter by a constant over such a comparison. \(\square\)

[Exercise E1](#exercise-e1--move-the-reference-point-)

### Solution E2

The constant rate is continuous and hence integrable on each of the segments. N1-DA-02 and the constant formula give \(A_a(y)-A_a(x)=(y-x)c\). Since \(y-x\ne0\), division yields \(c\). If the interval is traversed from right to left, \(y-x<0\), and the same factor cancels. No positivity hypothesis on \(c\) or on \(y-x\) is needed. \(\square\)

[Exercise E2](#exercise-e2--a-constant-rate-)

### Solution E3

On \([0,2]\) the function \(t\mapsto t^2-3\) is continuous as the difference of the square of the continuous identity and the constant \(3\). Since \(0<1<2\), N1-DA-07 gives the two-sided derivative \(1^2-3=-2\). The sign describes the local direction of change and can be found without evaluating the total accumulated amount. \(\square\)

[Exercise E3](#exercise-e3--a-negative-instantaneous-rate-)
