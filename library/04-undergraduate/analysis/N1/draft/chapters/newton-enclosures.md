# Guaranteed accuracy from two Newton endpoints

How can a calculator prove it is finished when it does not know the root it is approximating? In the [previous lesson](newton-square-root.md) we measured a Newton step against the unknown root. Here both endpoints can be computed without knowing it. The distance between them gives an error certificate.

**Prerequisites.** Positive division, the tangent-step identity from the previous lesson, and induction on the natural numbers. Fix a positive target \(a\) and its positive square root \(r\), so \(r^2=a\). An *upper estimate* \(u\) satisfies \(u\ge r\); in particular \(u>0\). In the algorithm \(r\) occurs only in the proof. The input supplies \(a\) and a positive starting value.

**Objectives.** Construct a bracket, prove that repeated steps nest the brackets, derive a finite error budget, and return a midpoint with a certified absolute error.

## Construct the missing endpoint

**N1-NE-01 · Lower endpoint.** Define \(L_a(u)=a/u\) for \(u>0\). The definition is totalized in Lean, as is ordinary division on reals in Mathlib. Every interval argument below uses a positive divisor.

**N1-NE-02 · Why it is a lower estimate.** If \(r\le u\), multiply by \(r>0\) to obtain \(r^2\le ru\), then divide by \(u>0\) to get \(L_a(u)\le r\). Thus a single positive upper endpoint yields a lower endpoint through one division. The two endpoints now enclose \(r\).

**N1-NE-03 · Where the new upper endpoint lies.** Put \(v=N_a(u)\). The previous lesson's square-over-positive-denominator identity gives \(r\le v\). The definition of the step gives \(v=(u+L_a(u))/2\), and \(L_a(u)\le r\le u\) gives \(v\le u\). Therefore the midpoint of the old interval is itself an upper estimate. The key distinction is between the midpoint used as a *Newton update* and a midpoint returned as a final answer with a known absolute error.

**N1-NE-04 · Why the lower endpoint rises.** For \(a\ge0\) and \(0<v\le u\), multiply \(v\le u\) by the nonnegative number \(a/u\). This gives \((a/u)v\le(a/u)u=a\). Divide by \(v>0\) to get \(L_a(u)\le L_a(v)\).

**N1-NE-05 · Nested interval theorem.** When \(r\le u\), the previous two results give \(0<v\le u\), since \(v\ge r>0\). Apply the reciprocal comparison to \(v,u\), and the lower-estimate proof to \(v\). The combined inequalities are
\[
L_a(u)\le L_a(v)\le r\le v\le u .
\]
This certifies containment of the new interval in the old one. Figure N1-NE-F1 shows the order schematically. Adjacent labels can coincide.

![Schematic order on a line from left to right: the old lower endpoint, the new lower endpoint, the root, the new upper endpoint, and the old upper endpoint.](../figures/newton-enclosures.svg)

**Figure N1-NE-F1.** The new interval lies inside the old one. The diagram encodes order, and its horizontal spacing has no numerical meaning.

## Budget the error without knowing the root

**N1-NE-06 · One-step width bound.** The new lower endpoint moves right, so
\[
v-L_a(v)\le v-L_a(u)
=\frac{u+L_a(u)}2-L_a(u)
=\frac{u-L_a(u)}2.
\]
Only the movement of the lower endpoint and the midpoint formula enter this calculation. A reader who proves only that the upper error decreases has yet to obtain a computable stopping criterion.

**N1-NE-07 · Repeated updates.** For \(u_0=u\), define \(u_{n+1}=N_a(u_n)\) for natural numbers \(n\), with lower endpoint \(L_a(u_n)\) at stage \(n\). Here and below \(u_0\ge r\).

**N1-NE-08 · The enclosure survives iteration.** At stage zero the lower-estimate lemma and the initial upper bound give \(L_a(u_0)\le r\le u_0\). If the stage-\(n\) upper endpoint bounds \(r\), N1-NE-05 supplies both inequalities at stage \(n+1\). This proves \(L_a(u_n)\le r\le u_n\) by induction and ensures that every denominator \(u_n\) is positive.

**N1-NE-09 · Finite budget.** At every stage,
\[
u_n-L_a(u_n)\le (1/2)^n\bigl(u_0-L_a(u_0)\bigr).
\]
At \(n=0\) both sides are the same. In the induction step the new width is at most half the preceding width by N1-NE-06. Dividing the induction hypothesis by two preserves its direction and changes the factor \((1/2)^n\) to \((1/2)^{n+1}\). The Lean proof uses separate declarations for the invariant and the width so the hypothesis needed by each step stays visible.

**N1-NE-10 · The midpoint certificate.** If \(l\le r\le u\) and \(m=(l+u)/2\), then \(|m-r|\le(u-l)/2\). Indeed, \(r\le u\) gives \(m-r\ge m-u=-(u-l)/2\), and \(l\le r\) gives \(m-r\le m-l=(u-l)/2\). These inequalities are the two sides of the absolute-value bound.

**N1-NE-11 · Stopping test.** Given a tolerance \(\tau>0\), test \(u-l\le2\tau\) using only the computed endpoints. When the test succeeds, N1-NE-10 and division of the test inequality by two give \(|m-r|\le\tau\). For a planned iteration budget, N1-NE-09 supplies a sufficient bound on the width before the iteration runs. The proof here concerns exact arithmetic. A floating-point implementation needs independently justified bounds for the rounded endpoints.

## Worked example and exercises

**N1-NE-12 · Worked example.** For the target \(7\), begin at \(x=3\). The one-step upper-bound lemma applies to any positive input, so it suffices to compute \(N_7(3)=(3+7/3)/2=8/3\). Then \(L_7(8/3)=7/(8/3)=21/8\). The lower-estimate proof gives \(21/8\le\sqrt7\le8/3\). These rational endpoints are useful even when we decline to round the answer to decimals.

### Problems

**N1-NE-E1 · ★ Exact input.** Suppose the first upper endpoint equals \(r\). Find both endpoints after one step. See [Solution E1](#solution-e1).

- Hint 1. Substitute \(u=r\) into the reciprocal endpoint.
- Hint 2. Use \(r>0\) to cancel a factor of \(r\), then use the fixed-point result.

**N1-NE-E2 · ★★ Start below the root.** Assume \(0<x<r\). Prove that \(N_a(x)>r\). See [Solution E2](#solution-e2).

- Hint 1. Use the exact error identity from the previous lesson.
- Hint 2. The numerator is a square of a nonzero number. Check the denominator separately.

**N1-NE-E3 · ★★★ Choose an output for \(\sqrt7\).** Continue the worked example for one step. Give a rational midpoint with absolute error strictly less than \(1/10000\), using no decimal approximations to the root. See [Solution E3](#solution-e3).

- Hint 1. Average \(8/3\) and \(21/8\) first, then divide \(7\) by the resulting upper endpoint.
- Hint 2. Use a common denominator for the width. Compare half that width with \(1/10000\) by cross-multiplication.

### Solutions

#### Solution E1

For [N1-NE-E1](#problems), \(L_a(r)=r^2/r=r\) because \(r>0\). The fixed-point property gives \(N_a(r)=r\); hence the newly paired lower endpoint is again \(L_a(r)=r\). Both endpoints coincide. This is the zero-width boundary case.

#### Solution E2

For [N1-NE-E2](#problems), \(x-r<0\), so its square is strictly positive. The denominator \(2x\) is strictly positive because \(x>0\). The exact identity gives \(N_a(x)-r=(x-r)^2/(2x)>0\). Thus the first step from a positive underestimate produces a strict upper estimate and supplies a valid starting point for the interval construction.

#### Solution E3

For [N1-NE-E3](#problems), the next upper endpoint is \((8/3+21/8)/2=127/48\), and its reciprocal lower endpoint is \(7/(127/48)=336/127\). The nested interval theorem encloses \(r\) between them. The width is
\[
\frac{127}{48}-\frac{336}{127}
=\frac{127^2-48\cdot336}{48\cdot127}
=\frac{1}{6096}.
\]
Return \(m=(336/127+127/48)/2\). Its error is at most \(1/12192<1/10000\) by the midpoint certificate. The strict comparison follows by cross-multiplying the positive denominators. A comparison of consecutive upper iterates alone would omit the step that turns the numbers into a bound on the unknown root.

The [obligation registry](../newton-enclosures.tsv) resolves every identifier in this chapter to the [canonical Lean source](https://github.com/AItoBit/math-books/blob/main/MathBooks/Studies/CalculusNewton.lean). It is also the extraction map for the inline listings when the companion is assembled.
