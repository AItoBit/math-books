# When a Newton computation is guaranteed to stop

A stopping test can tell us that a computed answer is accurate. A termination proof tells us that the test will eventually succeed. We now prove termination for both the absolute and relative midpoint tests, using only the widths and endpoint estimates developed in the preceding lessons.

**Prerequisites.** Positive division, induction, the Archimedean property of the real numbers, and [the enclosure](newton-enclosures.md) and [relative accuracy](newton-relative-accuracy.md) lessons. Fix \(r>0\), \(a=r^2\), and an initial upper estimate \(u_0\ge r\). Use N1-NE-07 for \(u_n\), N1-NE-01 for \(l_n=L_a(u_n)\), and let \(w_n=u_n-l_n\) denote their difference. These widths are nonnegative by N1-NE-08. A positive starting value below the root can be converted to an upper estimate by a single Newton step (N1-NT-09), before indexing this lesson's brackets. The [nested-endpoints diagram](../figures/newton-enclosures.svg) shows the ordering behind the proof.

**Objectives.** Find an advance bound on the number of updates, derive simultaneous absolute and relative stopping guarantees, and explain when the quadratic estimate improves the global halving estimate. The termination argument uses exact real arithmetic. It provides the mathematical test that a finite-precision implementation would have to certify with its own rounding analysis.

## From halving to a finite budget

**N1-NS-01 · A dyadic comparison.** For each natural number \(n\),
\[
2^{-n}(n+1)\le1,\qquad 2^{-n}=(1/2)^n.
\]
At \(n=0\) the product is \(1\). Suppose it is at most \(1\) at \(n\). Because \(n\ge0\), \((n+2)/2\le n+1\). Multiply by the positive number \(2^{-n}\) and use the induction hypothesis to obtain \(2^{-(n+1)}(n+2)\le2^{-n}(n+1)\le1\). The Lean induction follows the same comparison of successive products. \(\square\)

**N1-NS-02 · A sufficient number of steps.** Let \(g\ge0\) be a requested width. If \(w_0\le(n+1)g\), then \(w_n\le g\). Indeed, N1-NE-09 gives \(w_n\le2^{-n}w_0\), and multiplication of the proposed initial bound by \(2^{-n}>0\) gives
\[
w_n\le2^{-n}w_0\le 2^{-n}(n+1)g\le g.
\]
The last comparison uses N1-NS-01 and the nonnegativity of \(g\). This estimate uses a linear condition on the step count to make the existence argument simple. For a numerical budget, use the sharper \(2^{-n}w_0\) directly. \(\square\)

**N1-NS-03 · Attainment of a positive width.** For \(g>0\), there is a natural number \(N\) such that \(w_n\le g\) for every \(n\ge N\). By the Archimedean property, choose \(N>w_0/g\). Then \(w_0/g<n+1\) for every \(n\ge N\). Multiply by the positive \(g\) and apply N1-NS-02. Lean uses Mathlib's Archimedean property for this choice and the separately proved dyadic bound for the convergence estimate. The positivity assumption belongs to the division and witness selection and will be examined in [Exercise N1-NS-E3](#exercise-n1-ns-e3). \(\square\)

## One bracket for two error tolerances

**N1-NS-04 · A fixed positive lower bound.** For every \(n\), \(l_n\ge l_0\). At \(n=0\) this is equality. For the induction step, N1-NE-05 gives \(l_n\le l_{n+1}\) and transitivity proves \(l_0\le l_{n+1}\). The initial bound is positive because \(a=r^2>0\) and \(u_0\ge r>0\). Thus later lower endpoints never approach zero. \(\square\)

**N1-NS-05 · Simultaneous stopping.** Given positive absolute tolerance \(\varepsilon\) and positive relative tolerance \(\delta\), there is a natural number \(N\) such that every \(n\ge N\) returns a midpoint \(m_n=(l_n+u_n)/2\) satisfying
\[
|m_n-r|\le\varepsilon,\qquad \frac{|m_n-r|}{r}\le\delta.
\]

*Proof.* The absolute stopping test needs \(w_n\le2\varepsilon\). The relative test needs \(w_n\le 2l_n\delta\). Use the initial lower endpoint to pick a single positive width goal
\[
g=\min(2\varepsilon,\,2l_0\delta).
\]
Its two arguments are positive, so N1-NS-03 supplies an index \(N\) from which \(w_n\le g\). By the minimum property, \(w_n\le 2\varepsilon\) and \(w_n\le2l_0\delta\). Multiplication of \(l_0\le l_n\) by \(2\delta>0\) gives \(2l_0\delta\le2l_n\delta\), and \(l_n\ge l_0>0\). Apply N1-NE-11 and N1-NC-05 with the enclosure \(l_n\le r\le u_n\). In Lean, the witnesses and both comparisons appear before the separate calls to the stopping lemmas. \(\square\)

For computation, keep applying the update until the two certificate inequalities hold. The proof guarantees that this first passing index exists. The coefficients in the width goal use only the positive target and initial estimate. The true root is used in the correctness proof and need not be supplied to the stopping test.

## What the quadratic bound improves

**N1-NS-06 · A narrow bracket gains a factor of four.** If the current width \(w=u-l\) satisfies \(w\le l\), then the next width is at most \(w/4\). To see this, multiply \(w\le l\) by \(w\ge0\) to get \(w^2\le wl\). The bound N1-NC-02 gives \(w_{\mathrm{next}}\le w^2/(4l)\le wl/(4l)=w/4\), using \(l>0\) to divide and cancel. The proof applies to a collapsed bracket as well. If the width is still large compared to the lower endpoint, the earlier halving estimate supplies the global guarantee. [Exercise N1-NS-E2](#exercise-n1-ns-e2) establishes that the narrow-bracket hypothesis persists. \(\square\)

**N1-NS-07 · Worked example with two accuracy requirements.** Certify an approximation of the positive root of \(2\) with \(\varepsilon=1/400\) and \(\delta=1/560\), starting from \(u_0=3/2\). If the root exceeded \(3/2\), both \(r-3/2\) and \(r+3/2\) would be positive. Their product equals \(r^2-9/4=-1/4\), a contradiction. Hence \(u_0\ge r\). Here are the exact endpoints.

| Step | Lower endpoint | Upper endpoint | Width |
| --- | ---: | ---: | ---: |
| 0 | \(2/(3/2)=4/3\) | \(3/2\) | \(1/6\) |
| 1 | \(2/(17/12)=24/17\) | \((3/2+4/3)/2=17/12\) | \(1/204\) |

Enclosure follows from N1-NE-05. The midpoint of the second row has absolute certificate \(w_1/2=1/408\le1/400\), and relative certificate \(w_1/(2l_1)=1/576\le1/560\). The exact comparisons can all be made by positive cross multiplication. The code checks the endpoint calculations and applies the two previously proved stopping lemmas. The first row shows a useful distinction: it supplies an enclosure, while its width alone is too large to certify the requested midpoint accuracy by these tests. A failed certificate leaves the actual error undecided. \(\square\)

## Exercises

### Exercise N1-NS-E1

★ · Boundary case. If the initial upper estimate equals \(r>0\), prove that the step-zero midpoint has absolute and relative errors both equal to zero. Use N1-NE-E1 rather than running an update.

*Hint 1.* Find the lower endpoint at step zero.

*Hint 2.* Substitute both endpoints before evaluating the absolute value.

[Solution N1-NS-E1](#solution-n1-ns-e1)

### Exercise N1-NS-E2

★★ · Invariant. Prove that if an upper bracket for \(r>0\) has width at most its lower endpoint, its next bracket also has width at most its own lower endpoint.

*Hint 1.* The next width is at most a quarter of the current width by N1-NS-06.

*Hint 2.* Use N1-NE-05 to compare the lower endpoints.

[Solution N1-NS-E2](#solution-n1-ns-e2)

### Exercise N1-NS-E3

★★★ · Necessity of a hypothesis. Starting with \(u_0>r>0\), prove by induction that \(u_n>r\) at every finite index. Deduce \(w_n>0\) for every \(n\) and explain why a zero width goal cannot be promised by N1-NS-03.

*Hint 1.* Use the exact upper error formula N1-NT-08. When is its numerator strictly positive?

*Hint 2.* Combine strict upper comparison with the weak lower comparison in N1-NE-08.

[Solution N1-NS-E3](#solution-n1-ns-e3)

## Solutions

### Solution N1-NS-E1

The upper endpoint is \(r\) because \(u_0\) is the initial estimate. The lower endpoint is \(r\) by N1-NE-E1. Their midpoint is \((r+r)/2=r\), giving absolute error \(0\). The relative error is \(0/r=0\), with nonzero denominator because \(r>0\). Thus the first certificate is already exact. \(\square\)

[Back to Exercise N1-NS-E1](#exercise-n1-ns-e1)

### Solution N1-NS-E2

Write \(w,l\) for the old width and lower endpoint and \(w',l'\) for the new ones. Since \(w\ge0\), the estimate in N1-NS-06 gives \(w'\le w/4\le w\). The hypothesis gives \(w\le l\) and the enclosure nesting gives \(l\le l'\). Consequently \(w'\le l'\). This shows that the condition can be used again after taking the next step. \(\square\)

[Back to Exercise N1-NS-E2](#exercise-n1-ns-e2)

### Solution N1-NS-E3

The initial strict comparison is assumed. Suppose \(u_n>r>0\). The difference \(u_n-r\) is positive, so its square is positive. Since \(2u_n>0\), N1-NT-08 gives \(u_{n+1}-r=(u_n-r)^2/(2u_n)>0\). This proves \(u_n>r\) at all finite indices by induction. The weak comparison \(l_n\le r\) now gives \(l_n\le r<u_n\), hence \(w_n=u_n-l_n>0\). Therefore a width-based test with zero goal need not succeed at any finite step, even though arbitrarily small positive width goals are attainable. \(\square\)

[Back to Exercise N1-NS-E3](#exercise-n1-ns-e3)
