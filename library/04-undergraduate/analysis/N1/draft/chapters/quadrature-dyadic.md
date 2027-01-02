# A provable trapezoid error budget

A single panel can give a safe yet wide enclosure. Midpoint refinement adds samples while preserving the proof of enclosure. For equally sized panels the difference between the two sums depends only on the two outermost heights. We will use that cancellation to pick a depth before sampling the interior, and then combine the resulting certificate with an independent estimate of arithmetic error.

**Prerequisites.** [Endpoint sums and the one-panel enclosure](quadrature-endpoints.md), additivity of the interval integral, induction and the triangle inequality. Keep \(a\le b\), \(f\) integrable on \([a,b]\) and \(f\) nondecreasing there whenever we use the enclosure. In \(L_n(a,b)\) and \(U_n(a,b)\) the function \(f\) is fixed. Here \(n\) counts rounds of simultaneous bisection. The actual integral stays the same through all rounds.

## Enclosure through subdivision

**N1-QD-01 · Order of the cut.** If \(a\le b\) and \(m=(a+b)/2\), then \(a\le m\le b\). Indeed, \(m-a=(b-a)/2=b-m\), and the common value is nonnegative. \(\square\)

**N1-QD-02 · Integral enclosure at depth \(n\).** At every depth,
\[
L_n(a,b)\le \int_a^b f(x)\,dx\le U_n(a,b).
\]

*Proof.* At depth \(0\) apply N1-QE-02. Suppose the claim holds at depth \(n\) on every ordered interval where the hypotheses hold. The cut given by N1-QD-01 makes \([a,m]\) and \([m,b]\) subintervals of \([a,b]\). Restriction preserves integrability and the inequalities defining monotonicity on each child. By the induction hypothesis, the integrals on each child lie between the respective left and right sums. Add the lower inequalities and the upper inequalities separately. The two child integrals add to \(\int_a^b f(x)\,dx\), and the sums add as in N1-QE-01. This proves the claim at depth \(n+1\). Lean generalizes the two interval endpoints during induction so that the same hypothesis can be applied to both children. \(\square\)

## Why the interior cancels

**N1-QD-03 · Exact width.** For every \(n\) the signed difference of the endpoint sums is
\[
U_n(a,b)-L_n(a,b)=2^{-n}(b-a)\bigl(f(b)-f(a)\bigr),
\qquad 2^{-n}=(1/2)^n.
\]
This identity is algebraic and holds for arbitrary real endpoints and any function \(f:\mathbb R\to\mathbb R\). For the enclosure of N1-QD-02, the signed difference is its nonnegative width.

*Proof.* At depth \(0\) factor out \(b-a\) from the difference. At depth \(n+1\), subtract the two sums by first subtracting the child contributions on each side of the cut. By induction the result is
\[
2^{-n}(m-a)(f(m)-f(a))+
2^{-n}(b-m)(f(b)-f(m)).
\]
Use \(m-a=b-m=(b-a)/2\) to factor out \(2^{-n}(b-a)/2\). The two remaining terms add to \(f(b)-f(a)\). This yields the claimed expression. In the formal argument, rewriting the two half-widths makes the cancellation a ring identity. Unequal weights would prevent that cancellation in this proof. \(\square\)

**N1-QD-04A · Center estimate.** Define the composite trapezoid estimate as \(T_n=(L_n+U_n)/2\). Each panel contributes its width times the average of its two heights, since averaging distributes over the sums of the panel contributions.

**N1-QD-04 · Certified error.** With the hypotheses of N1-QD-02,
\[
\left|T_n-\int_a^b f(x)\,dx\right|
\le \frac{2^{-n}(b-a)(f(b)-f(a))}{2}.
\]
Indeed, if \(I\) lies between \(L_n\) and \(U_n\), then \(T_n-I\le T_n-L_n=(U_n-L_n)/2\), and \(T_n-I\ge T_n-U_n=-(U_n-L_n)/2\). The absolute-value inequality follows, and N1-QD-03 gives its displayed right-hand side. The code proves the two one-sided estimates after rewriting by the exact width. To certify an absolute tolerance, choose a depth at which the displayed budget is at most that tolerance. Only the two original endpoint heights enter this test. \(\square\)

## A signed example

**N1-QD-05 · A shifted square on \([0,1]\).** Let \(f(x)=x^2-1\). This polynomial is continuous. If \(0\le x\le y\le1\), then \((y-x)(y+x)\ge0\), and expansion gives \(x^2-1\le y^2-1\). Thus the hypotheses hold despite the negative samples. After one round the sample heights are \(-1\), \(-3/4\) and \(0\). The left sum is \((-1-3/4)/2=-7/8\), while the right sum is \((-3/4+0)/2=-3/8\). The estimate is the average of these sums, so its possible error is at most \(({-3/8}+7/8)/2=1/4\). The proof in Lean evaluates the two sums and applies N1-QD-04 using the factored monotonicity argument. \(\square\)

## Exercises

### Exercise N1-QD-E1

★★ · Exactness. Prove that for a constant function \(f(x)=c\), the estimate \(T_n\) equals \((b-a)c\) at any depth on an ordered interval.

*Hint 1.* Compute the factor \(f(b)-f(a)\) in N1-QD-03.

*Hint 2.* Apply N1-QD-04 and evaluate the integral of \(c\).

[Solution N1-QD-E1](#solution-n1-qd-e1)

### Exercise N1-QD-E2

★★★ · Error composition. Write \(B_n=2^{-n}(b-a)(f(b)-f(a))/2\). Under the hypotheses of N1-QD-02, suppose a reported value \(R\) satisfies \(|R-T_n|\le\eta\). Show that \(|R-I|\le\eta+B_n\). The premise is a bound supplied by an evaluation or arithmetic analysis.

*Hint 1.* Insert \(T_n\) into the difference \(R-I\).

*Hint 2.* Use the triangle inequality and then N1-QD-04.

[Solution N1-QD-E2](#solution-n1-qd-e2)

### Solution N1-QD-E1

[Exercise N1-QD-E1](#exercise-n1-qd-e1). A constant is integrable and nondecreasing on the interval. Its endpoint difference is \(c-c=0\). N1-QD-04 gives \(|T_n-I|\le0\), which implies \(T_n=I\) because the absolute value is nonnegative and vanishes only at zero. The constant integral is \((b-a)c\), giving the asserted exactness. This proof includes \(a=b\). \(\square\)

### Solution N1-QD-E2

[Exercise N1-QD-E2](#exercise-n1-qd-e2). The identity \(R-I=(R-T_n)+(T_n-I)\) is obtained by adding and subtracting \(T_n\). The triangle inequality gives
\[
|R-I|\le |R-T_n|+|T_n-I|\le \eta+B_n .
\]
The two summands in the final bound come from different sources. The first is a bound on computing the estimate, and the second is a bound on replacing the integral by that exact estimate. Both are needed to certify the reported number. \(\square\)

## Reading notes

Duc-Tam Nguyen, *Math 3.0, Volume N1: Calculus*, v0.1.90 (2026), §§10.2–10.5 and 13.5, provides the surrounding course sequence on partitions, order of integration and trapezoidal quadrature. See the [reading's license](https://creativecommons.org/licenses/by-nc-sa/4.0/). The companion's [Real Analysis reading](https://aitobit.github.io/math-books/read/real-analysis/) supplies examples of signed integration, Darboux gaps and trapezoidal calculations. The lessons above develop their certificate through the same interval-enclosure reasoning as the earlier Newton lessons.
