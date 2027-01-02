# Integrating across a change of curvature

The preceding lesson gave a signed trapezoid error bound from two bounds on the second derivative. Here a single interval contains a concave stretch followed by a convex one. Where should we place the breakpoints, and how should we spend an extra refinement? We will combine separate intervals of possible error. Our decision will depend on the widths of those intervals and on the panel lengths.

**Prerequisites.** Use the interval integral of a continuous function, additivity of integrals over adjacent intervals, and the signed dyadic bound N1-QS-08 from [the preceding lesson](quadrature-signed.md). A *block* below is a closed subinterval of the original interval. On each block we use a dyadic mesh: depth \(n\) means bisecting every panel \(n\) times, then adding the endpoint trapezoids. Different blocks may use different depths.

After this lesson you should be able to compose certificates without dropping their signs, turn a signed error range into an estimate and a radius, and compare the benefit of refining two different blocks.

## A certificate for one block

**N1-QC-01 · The scale.** For a depth \(n\ge0\) on an ordered block \([a,b]\), write
\[
C_n(a,b)=\frac{(b-a)^3}{12\cdot4^n}.
\]
It is the factor that multiplies a curvature bound to give a bound in units of area. Lean writes the factor as \((1/4)^n(b-a)^3/12\) in the definition of *curvatureScale*.

**N1-QC-02 · The signed certificate.** Let \(f\) be interval integrable, \(S\) an estimate, and \(\ell,u\) two real numbers. A certificate on \([a,b]\) consists of the integrability of \(f\) there and the two inequalities
\[
\ell\le S-\int_a^b f(x)\,dx\le u.
\]
We use the convention “estimate minus integral” throughout. **N1-QC-02A.** Thus the same certificate gives \(S-u\le\int_a^b f\le S-\ell\), by subtracting each inequality from \(S\). Lean proves this conversion in *SignedCertificate.integral_bounds*. The definition records integrability because we will need that premise when removing a shared endpoint. Lean's *SignedCertificate* has one field for each of the three premises.

**N1-QC-03 · Constructing a block certificate.** Suppose \(a\le b\), \(f\) has derivative \(f_1\) at each point of \([a,b]\), \(f_1\) has continuous derivative \(g\) there, and \(L\le g(x)\le U\) throughout \([a,b]\). Differentiability gives continuity of \(f\) at each point and hence continuity on the block. The function is therefore interval integrable. The signed dyadic bound gives the other two fields, with estimate \(T_n\), lower bound \(LC_n(a,b)\), and upper bound \(UC_n(a,b)\). The Lean proof *dyadic_certificate* explicitly obtains continuity before applying the previous bound. \(\square\)

## How adjacent certificates combine

**N1-QC-04 · Composition.** Suppose that the left block \([a,b]\) has a certificate with estimate \(S_1\) and error bounds \([\ell_1,u_1]\), and that the right block \([b,c]\) has one with estimate \(S_2\) and bounds \([\ell_2,u_2]\). A certificate on \([a,c]\) has estimate \(S_1+S_2\) and bounds \([\ell_1+\ell_2,u_1+u_2]\).

**Proof.** Integrability on the two adjacent blocks gives integrability on the combined interval. **N1-QC-04A.** Additivity gives
\[
(S_1+S_2)-\int_a^c f
 =\left(S_1-\int_a^b f\right)+\left(S_2-\int_b^c f\right).
\]
Add the two lower inequalities and, separately, the two upper inequalities. Substituting the displayed equality puts the two sums around the combined error. The proof in *SignedCertificate.append* mirrors this order. The shared point must be the same endpoint in both certificates for the integrals to add in this way. \(\square\)

**N1-QC-05 · A centered estimate.** Suppose \(\ell\le S-I\le u\) for the integral \(I\). Report \(S-(\ell+u)/2\) and take the radius \((u-\ell)/2\). Subtracting \((\ell+u)/2\) from both sides of the error range gives
\[
-\frac{u-\ell}{2}
 \le S-\frac{\ell+u}{2}-I
 \le\frac{u-\ell}{2}.
\]
This is the asserted absolute error bound. In *SignedCertificate.centered*, the absolute-value bound is opened into the same pair of inequalities. \(\square\)

**N1-QC-06 · Using coarser bounds.** If \(\ell'\le\ell\) and \(u\le u'\), chaining inequalities on both sides gives the certificate \([\ell',u']\) for the same estimate. The integrability field is independent of the two error bounds. The Lean proof *SignedCertificate.widen* uses both chains directly. \(\square\)

## Worked example · A cubic with unequal refinement

We want a certified integral of \(f(x)=x^3\) over \([-2,1]\). The second derivative \(g(x)=6x\) changes sign at zero. Use depth \(1\) on \([-2,0]\) and depth \(0\) on \([0,1]\).

![Number line with quadrature nodes at minus two, minus one, zero and one. The two left panels share bounds minus twelve and zero on curvature. The right panel has bounds zero and six.](../figures/quadrature-split.svg)

*Figure N1-QC-F1. Sample locations and curvature ranges for the split at zero. Tick marks are equally spaced. The labels above the line describe whole blocks, not sampled curvature values.*

**N1-QC-07 · Derivatives and local ranges.** The power rule gives \(f_1(x)=3x^2\), and applying the power and constant-multiple rules again gives \(g(x)=6x\), a continuous linear function. **N1-QC-07A.** Multiplying \(-2\le x\le0\) by the positive constant \(6\) gives \(-12\le 6x\le0\). Multiplying \(0\le x\le1\) by the same constant gives \(0\le 6x\le6\). The formal proof of the derivatives is *cubic_derivatives*. The range comparisons are inside *cubic_split_certificate*.

**N1-QC-08 · Local signed error.** **N1-QC-08A.** On the left block, \(C_1(-2,0)=2^3/(12\cdot4)=1/6\), so the error lies in \([-12/6,0]=[-2,0]\). On the right, \(C_0(0,1)=1/12\), so the error lies in \([0,6/12]=[0,1/2]\). Composition gives \([-2,1/2]\) for the error of the sum. The two signs alone do not tell us the sign of that sum. *cubic_split_certificate* establishes the composed bound with both depths as parameters. *cubic_split_enclosure* substitutes the chosen depths and evaluates the constants.

**N1-QC-09 · The samples and an independent check.** **N1-QC-09A.** The three unit-width panels have endpoint heights \((-8,-1)\), \((-1,0)\), and \((0,1)\). Their areas are \(-9/2,-1/2,1/2\), with sum \(S=-9/2\). Independently, the power integral gives \(I=[x^4/4]_{-2}^1=(1-16)/4=-15/4\). The actual signed error is \(S-I=-3/4\). Lean evaluates the three panel contributions in *cubic_panel_values*, then computes the sum and the power integral independently in *cubic_split_values*.

**N1-QC-10 · Converting the certificate.** From \(S=-9/2\) and \([\ell,u]=[-2,1/2]\) we get \([S-u,S-\ell]=[-5,-5/2]\). The midpoint correction uses \((\ell+u)/2=-3/4\) and gives \(-15/4\) with radius \((u-\ell)/2=5/4\). Its exact agreement with the integral in this example is established independently by N1-QC-09. The error bound required only derivative ranges and samples.

**N1-QC-11 · Comparing the same samples with a global range.** The coarser curvature bounds \(-12\le6x\le6\) apply on each block. Using them, the scale is \(1/6+1/12=1/4\), and the combined error range is \([-12/4,6/4]=[-3,3/2]\). This strictly contains the local range \([-2,1/2]\) because \(-3<-2\) and \(1/2<3/2\). Thus the improvement comes from supplying separate bounds. The sample locations and trapezoid estimate are identical. *cubic_coarse_budget* checks the two endpoints and the two strict comparisons.

## Exercises

### Exercise N1-QC-E1

★ · Inserting a zero-width block. For a real function \(f\) and a point \(a\), show that the depth-zero trapezoid on \([a,a]\), the integral there, and the factor \(C_n(a,a)\) for any depth \(n\) all vanish. Use the definitions, including the zero-width case of the oriented integral.

*Hint 1.* Both endpoint samples are multiplied by the panel width.

*Hint 2.* The two primitive endpoints of the interval integral coincide, so the two contributions in its oriented definition cancel.

[Solution N1-QC-E1](#solution-n1-qc-e1)

### Exercise N1-QC-E2

★★ · Oddness on an asymmetric mesh. Show that \(x^3\) has integral zero over \([-1,1]\) but its composite trapezoid estimate is \(-3/16\) if the depths on \([-1,0]\) and \([0,1]\) are \(0\) and \(1\), respectively. Explain which hypothesis a symmetry argument for the sampled sum would require.

*Hint 1.* The nodes on the right are \(0,1/2,1\).

*Hint 2.* Use the same power integral on the whole interval that was used in the worked example.

[Solution N1-QC-E2](#solution-n1-qc-e2)

### Exercise N1-QC-E3

★★★ · Spend one level of refinement. Start from the depths \((1,0)\) in the worked example. Using the same curvature bounds, compare the certified radii for depths \((2,0)\) and \((1,1)\). Choose the smaller radius under this restriction of one extra level in one block.

*Hint 1.* Each extra depth divides that block's curvature factor by \(4\).

*Hint 2.* Recompute the signed range before taking half of its width.

[Solution N1-QC-E3](#solution-n1-qc-e3)

### Solution N1-QC-E1

[Exercise N1-QC-E1](#exercise-n1-qc-e1). The depth-zero trapezoid is \((a-a)(f(a)+f(a))/2=0\). The oriented integral is a difference of two integrals over the same empty half-open interval, so it is zero for every \(f\). The scale is \((a-a)^3/(12\cdot4^n)=0\), since the denominator is positive and the numerator vanishes. The formal solution is *zero_width_panel*. \(\square\)

### Solution N1-QC-E2

[Exercise N1-QC-E2](#exercise-n1-qc-e2). The trapezoid on \([-1,0]\) gives \(-1/2\). The right-hand panels have width \(1/2\), with successive heights \(0,1/8,1\). Their combined contribution is \((0+1/8+1/8+1)/4=5/16\). Adding the left contribution gives \(-3/16\). The exact integral is \((1^4-(-1)^4)/4=0\). The reflected right-hand node \(1/2\) has no counterpart at \(-1/2\) on this mesh. Pairwise cancellation of weighted samples would require both reflected nodes and matching weights. Lean computes the sample sum and integral in *cubic_asymmetric_mesh*. \(\square\)

### Solution N1-QC-E3

[Exercise N1-QC-E3](#exercise-n1-qc-e3). With the extra depth on the left, its factor becomes \(1/24\), so the new lower bound is \(-12/24=-1/2\). The upper bound from the right stays at \(1/2\). The radius is \((1/2-(-1/2))/2=1/2\). With the extra depth on the right, the lower bound stays at \(-2\), while the upper bound becomes \(6/48=1/8\). The radius is \((1/8+2)/2=17/16>1/2\). Choose the left refinement for the smaller certified radius. This compares the two choices under the stated depth rule. In terms of the number of new panels, the choices use different budgets, since the left block started at depth \(1\). Lean checks both radii and the strict comparison in *cubic_refinement_radii*. \(\square\)

## Notes for further reading

- [Real Analysis, §75](https://aitobit.github.io/math-books/read/real-analysis/) supplies examples of composite quadrature and the usual uniform-mesh setup. This lesson carries distinct signed ranges over adjacent blocks.
- The [pinned Mathlib interval-integral source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean) gives integrability across adjacent intervals and interval-integral additivity. These are the library ingredients in the composition proof.

The [obligation registry](../quadrature-composite.tsv) points to the one canonical Lean source. Complete listing extraction follows the pinned Lean replay and semantic comparison.
