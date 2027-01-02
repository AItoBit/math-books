# Which side of the integral is the trapezoid on?

An integrating instrument reports a rate at equally spaced times. The recorded heights give a trapezoid estimate of the accumulated quantity. If the rate first decreases and then increases, the two endpoint rectangles need not enclose the integral. Yet a bound on how quickly the slope bends can still locate the integral and can sometimes determine which way the instrument's estimate is biased.

**Prerequisites.** Derivatives of products, the fundamental theorem of calculus, integration by parts and the [dyadic trapezoid estimate](quadrature-dyadic.md). In this lesson \(a\le b\), \(f:\mathbb R\to\mathbb R\), \(f_1\) is the derivative of \(f\) at each point of \([a,b]\), and \(g\) is the derivative of \(f_1\) there. Assume \(g\) is continuous on that interval. All integral comparisons use this ordered interval. The error is \(T_n-I\), where \(T_n\) is the trapezoid estimate at bisection depth \(n\), and \(I=\int_a^b f(x)\,dx\). A positive error gives an upper estimate of \(I\).

After this lesson you should be able to derive the one-panel signed error, use separate lower and upper bounds on \(g\), and explain the factor of four in the guaranteed error budget when the mesh is halved.

## The weight carried by one panel

**N1-QS-01 · Definition.** Set \(w(x)=(x-a)(b-x)\). Each factor is the distance from \(x\) to one endpoint when \(x\in[a,b]\). The product makes the endpoint contributions of \(w\) vanish when integrating by parts, while retaining the effect of curvature in the interior.

**N1-QS-02 · Positivity.** If \(a\le x\le b\), then both \(x-a\) and \(b-x\) are nonnegative, so \(w(x)\ge0\). This allows us to multiply a pointwise lower or upper curvature bound by \(w(x)\) without reversing the inequality. The proof in Lean uses exactly the two inequalities from interval membership.

![A parabolic weight that is zero at both endpoints and positive between them.](../figures/quadrature-weight.svg)

*Figure N1-QS-1. The weight over the normalized panel \([0,2]\). Its peak is \(1\), and the dashed line shows the midpoint. The shading indicates where the curvature enters the signed error.*

**N1-QS-03 · Total weight.** For real endpoints,
\[
\int_a^b w(x)\,dx=\frac{(b-a)^3}{6}.
\]
Expand \(w(x)\) to \((a+b)x-x^2-ab\). Use the integrals of \(x\), \(x^2\) and the constant \(ab\) to get
\[
\frac{(a+b)(b^2-a^2)}2-\frac{b^3-a^3}3-ab(b-a).
\]
Writing each difference of powers with a factor \(b-a\) gives
\[
(b-a)\left(\frac{(a+b)^2}{2}-\frac{b^2+ab+a^2}{3}-ab\right)
=(b-a)\frac{b^2-2ab+a^2}{6}.
\]
The last numerator is \((b-a)^2\), giving the formula. The Lean proof uses the same polynomial expansion and integrates its three terms separately. \(\square\)

## How the curvature determines the error

**N1-QS-04 · Derivatives and boundary values.** The product rule gives
\(w'(x)=1\cdot(b-x)+(x-a)(-1)=a+b-2x\). Differentiating this affine expression gives \(w''(x)=-2\). Also \(w(a)=w(b)=0\), \(w'(a)=b-a\), and \(w'(b)=-(b-a)\). These are the derivative and endpoint rewrites inside the proof below.

**N1-QS-05 · Signed error identity.** With the hypotheses given above,
\[
2\left(T_0-I\right)=\int_a^b w(x)g(x)\,dx.
\]
To discover the identity, look for a weight that removes endpoint derivatives on the first integration by parts. A quadratic vanishing at the two ends does that, and its constant second derivative then leaves a multiple of \(I\).

*Proof.* The first integration by parts gives
\[
\int_a^b w(x)g(x)\,dx
=[wf_1]_a^b-\int_a^b w'(x)f_1(x)\,dx
=-\int_a^b w'(x)f_1(x)\,dx.
\]
Use integration by parts again, with \(w'\) and \(f\), and substitute \(w''=-2\). The result is
\[
-[w'f]_a^b+\int_a^b w''(x)f(x)\,dx
=(b-a)\bigl(f(a)+f(b)\bigr)-2I.
\]
Since \(T_0=(b-a)(f(a)+f(b))/2\) by the endpoint-sum definition, this is \(2(T_0-I)\). In Lean, the witnesses for the derivatives of \(w\) and \(w'\) come before the two integration-by-parts calls. Differentiability gives continuity of \(f\) and \(f_1\) on the panel, and continuity of \(g\) supplies the remaining integrability condition. The derivation also covers \(a=b\), with zero interval integral and zero trapezoid estimate. \(\square\)

**N1-QS-06 · One-panel signed enclosure.** If \(L\le g(x)\le U\) for each \(x\in[a,b]\), then
\[
L\frac{(b-a)^3}{12}\le T_0-I\le U\frac{(b-a)^3}{12}.
\]
Indeed, N1-QS-02 gives \(Lw(x)\le w(x)g(x)\le Uw(x)\). The integral preserves both pointwise inequalities. Pull \(L,U\) out of their integrals, substitute N1-QS-03 for the total weight, and divide by \(2\) using N1-QS-05. The two comparisons in the code follow the lower and upper inequalities individually. When \(L\) is positive and \(a<b\), the lower bound is positive and certifies the direction of the bias. \(\square\)

## Carry the sign through bisection

**N1-QS-07 · Additivity of the signed error.** Cut at \(m=(a+b)/2\). The depth-\(n+1\) endpoint sums add the two depth-\(n\) sums of the children. Averaging the lower and upper sums therefore gives the sum of the two depth-\(n\) trapezoid estimates. Since the two child integrals add to the parent integral, subtracting gives
\[
T_{n+1}(a,b)-I(a,b)=\bigl(T_n(a,m)-I(a,m)\bigr)+\bigl(T_n(m,b)-I(m,b)\bigr),
\]
where the signal \(f\) is fixed. The Lean proof shows this equality before adding the inductive bounds. \(\square\)

**N1-QS-08 · Composite signed enclosure.** Under the same hypotheses as N1-QS-06, let \(C_n=4^{-n}(b-a)^3/12\), with \(4^{-n}=(1/4)^n\). Then
\[
LC_n\le T_n-I\le UC_n.
\]

*Proof.* The one-panel result supplies the base case. For the inductive step, both child intervals inherit the derivative, continuity and curvature hypotheses by restriction. The two lower bounds can be added, as can the two upper bounds, because N1-QS-07 says the errors themselves add. The two children have the same width, \((b-a)/2\), so their two weight factors sum to
\[
\frac{4^{-n}}{12}\left(\left(\frac{b-a}{2}\right)^3+
                         \left(\frac{b-a}{2}\right)^3\right)
=\frac{4^{-(n+1)}(b-a)^3}{12}=C_{n+1}.
\]
Factoring out \(L\) and \(U\) gives the two asserted bounds at depth \(n+1\). Lean generalizes the interval endpoints before induction so the induction hypothesis can be applied to either child. \(\square\)

**N1-QS-08A · Enclosure for the integral.** This enclosure describes the signed error using \([LC_n,UC_n]\). The enclosure for the integral itself is \([T_n-UC_n,T_n-LC_n]\), obtained by solving the two inequalities for \(I\). Reversing the sign on subtracting the error also exchanges the roles of the lower and upper curvature bounds. An arithmetic error in the reported \(T_n\) can be charged separately as in [N1-QD-E2](quadrature-dyadic.md#exercise-n1-qd-e2).

## Worked example. A bowl without monotonicity

**N1-QS-09 · The monotone certificate is inapplicable.** For \(f(x)=x^2\) on \([-1,1]\), compare \(-1\) with \(0\) to disprove nondecreasing behavior: \(1>0\). Compare \(0\) with \(1\) to disprove nonincreasing behavior: \(0<1\). The two failures correspond to the two comparisons in the Lean proof.

**N1-QS-10 · The signed certificate can be exact.** Differentiating \(x^2\) gives \(2x\), whose derivative is the continuous function \(2\). Take \(L=U=2\). The two bounds coincide at every depth, proving \(T_n-I=2C_n\). This predicts an error of \(2(2^3/12)=4/3\) at depth \(0\) and \(1/3\) at depth \(1\).

**N1-QS-10/direct · Direct calculation.** The antiderivative \(x^3/3\) gives \(I=2/3\). The original panel of width \(2\) samples height \(1\) at both endpoints and gives \(T_0=2\). The two child panels have width \(1\) and endpoint heights \(1,0\) and \(0,1\), giving \(T_1=1/2+1/2=1\). Subtracting \(2/3\) gives \(4/3\) and \(1/3\) respectively. The Lean example computes the integral and the trapezoid estimates independently, leaving the composite theorem available as a separate proof of the predicted values.

## Exercises

### Exercise N1-QS-E1

★★ · Direction of the bias. Under the derivative and continuity hypotheses of this lesson, suppose \(L\le g(x)\le0\) throughout \([a,b]\) for a specified real number \(L\). Show that every \(T_n\) is a lower estimate of the integral.

*Hint 1.* Identify the upper curvature bound in the composite enclosure.

*Hint 2.* Put that value into the upper error inequality and isolate \(T_n\).

[Solution N1-QS-E1](#solution-n1-qs-e1)

### Exercise N1-QS-E2

★★★ · An exact accumulation. Let \(f(x)=p x+q\) on \([a,b]\), where \(p,q\) are real. Use the signed enclosure to show \(T_n=I\) for every \(n\). Include a constant rate and a zero-width interval in your argument.

*Hint 1.* Differentiate twice. The sign of \(p\) does not enter the second derivative.

*Hint 2.* Use the same lower and upper curvature bound.

[Solution N1-QS-E2](#solution-n1-qs-e2)

### Solution N1-QS-E1

[Exercise N1-QS-E1](#exercise-n1-qs-e1). Take \(U=0\) and use N1-QS-08. Its right inequality is \(T_n-I\le 0\cdot C_n=0\). Adding \(I\) to both sides gives \(T_n\le I\). Taking the absolute value at the start would erase the sign needed for this conclusion. \(\square\)

### Solution N1-QS-E2

[Exercise N1-QS-E2](#exercise-n1-qs-e2). Differentiating \(px+q\) gives \(p\), and differentiating the constant \(p\) gives the continuous second derivative \(0\). Set both curvature bounds to zero in N1-QS-08. The enclosed error is simultaneously nonnegative and nonpositive, hence zero. This argument permits \(p=0\), because the second derivative remains zero. It also permits \(a=b\), because N1-QS-08 includes equality of the endpoints. Lean proves the two derivative premises for the affine rate before using the two sides of the error bound. \(\square\)

## Reading notes

- The [Real Analysis reading](https://aitobit.github.io/math-books/read/real-analysis/) introduces trapezoidal quadrature in §75 and evaluates the positive square-function bias on \([0,1]\). The symmetric-panel example above removes monotonicity and illustrates a two-sided certificate based on curvature.
- Duc-Tam Nguyen, *Math 3.0, Volume N1: Calculus*, v0.1.90 (2026), §13.5, gives the standard absolute-error treatment. The [reading’s license](https://creativecommons.org/licenses/by-nc-sa/4.0/) is CC BY-NC-SA 4.0.
- The [pinned Mathlib integration-by-parts source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/IntegrationByParts.lean) supplies the interval integration-by-parts lemma. The manuscript derives the signed identity and estimates from it.

The [obligation registry](../quadrature-signed.tsv) points to the canonical declarations. The Lean replay and listing extraction are pending.
