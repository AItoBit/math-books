# Spending panels to meet an error tolerance

A controller accumulates a signed rate over two time intervals. It already has a trapezoid table for each interval, with a bound on the second derivative on each block. One extra level of refinement costs more samples on a block whose table is already finer. How should the controller spend a limited budget, and how can it tell whether an answer is accurate enough?

Use the signed certificate and midpoint correction from [Integrating across a change of curvature](quadrature-composite.md). Throughout this lesson the block endpoints and their certified curvature ranges stay fixed. Only the dyadic depths change. After the lesson you should be able to compute both the gain in certified accuracy and the cost of a refinement, stop at a requested tolerance, and identify where a comparison of gains per sample is insufficient.

## A radius that can be budgeted

**N1-QR-01 · Block radius.** On a block \([a,b]\), write \(m\le f''(x)\le M\) for the certified range of the second derivative. With \(a\le b\), \(m\le M\), and depth \(n\), the radius contributed by this block is
\[
 R_n(a,b;m,M)=\frac{M-m}{2}\,C_n(a,b),
 \qquad C_n(a,b)=\frac{(b-a)^3}{12}\left(\frac14\right)^n .
\]
**N1-QR-01A.** This is half the width of the block's signed error interval, obtained by subtracting \(m C_n\) from \(M C_n\) and dividing by two. The width is nonnegative because both \(C_n\) and \(M-m\) are nonnegative. **N1-QR-01B.** It is zero on a collapsed block or when the two curvature bounds coincide. These cases are checked by *blockRadius_nonneg* and *blockRadius_vanishes*.

**N1-QR-02 · One level buys three quarters of the old radius.** With the same endpoints and curvature range, \(R_{n+1}=R_n/4\). **N1-QR-02A.** The new factor \(C_{n+1}\) equals \(C_n/4\) by the power law, and the curvature spread is fixed. Subtract the new radius from the old to obtain a gain of \(3R_n/4\). A zero radius also satisfies these equalities. The Lean proof rewrites the power in *curvatureScale_succ* and then substitutes that identity into *blockRadius_refine*. \(\square\)

**N1-QR-03 · The whole interval has the sum of the two radii.** For adjacent blocks \([a,b]\), \([b,c]\), suppose each satisfies the hypotheses of the signed dyadic theorem, including twice differentiability with a continuous second derivative there. Let \(S\) be the sum of the sampled trapezoids and \(\ell,u\) the sums of the signed lower and upper error bounds. The corrected value is \(A=S-(\ell+u)/2\). The signed certificate encloses the integral \(I\) with \(|A-I|\le R_{\mathrm L}+R_{\mathrm R}\). To see this, append the local certificates, apply the centered bound \(|A-I|\le(u-\ell)/2\), and regroup the difference of the two endpoint sums as the sum of the two local widths. Here \(R_{\mathrm L}\) and \(R_{\mathrm R}\) denote the local radii at their current depths. Lean carries out these three steps in *dyadic_split_centered*. \(\square\)

**N1-QR-04 · A stopping and rejection test for the bound.** For a tolerance \(\varepsilon\ge0\), \(R_{\mathrm L}+R_{\mathrm R}\le\varepsilon\) certifies the current corrected value. If only the left-hand block is refined once, the new test is \(R_{\mathrm L}/4+R_{\mathrm R}\le\varepsilon\). Equivalently, \(3R_{\mathrm L}/4\ge R_{\mathrm L}+R_{\mathrm R}-\varepsilon\), by subtracting the new radius from the old total. Interchanging the blocks gives the right-hand test. A failed test only says that these curvature ranges and depths have failed to certify the tolerance. The integral may still lie close to the corrected sample value.

![Two adjacent blocks. The left has two panels and costs two added midpoint samples to refine once. The right has one panel and costs one added midpoint sample.](../figures/quadrature-refinement.svg)

*Figure N1-QR-1.* Each old panel receives one midpoint. Circles are old nodes. The marked crosses are the new nodes for the corresponding refinement. The geometry is schematic.

## Compare gain and cost

**N1-QR-05 · New panels.** **N1-QR-05A.** At depth zero the panel count is one. Each increase in depth splits every current panel in two. **N1-QR-05B.** Thus the panel count at depth \(n\) is \(2^n\) by induction, and the number of added panels is \(2^{n+1}-2^n=2^n\). **N1-QR-05C.** For a panel \([u,v]\) with \(u<v\), the midpoint lies strictly between the endpoints because both gaps equal \((v-u)/2>0\). If a second panel has left endpoint \(w\ge v\), its midpoint is strictly beyond \(w\). Thus the new nodes of distinct panels are distinct, and each falls between consecutive old nodes. A table containing the old nodes uses exactly one new evaluation per old panel. Lean makes the strict order explicit in *midpoint_nodes_distinct*. Skip collapsed blocks when counting operations on distinct nodes. Lean proves the doubling and net increase in *dyadicPanelCount_eq_pow* and *dyadicPanelCount_added*.

**N1-QR-06 · One-step efficiency.** Write \(k_{\mathrm L},k_{\mathrm R}>0\) for the two costs, measured in added panels, and let \(g_i=3R_i/4\) be the corresponding decrease in radius. The right refinement has at least as much certificate gain per panel as the left exactly when
\[
 R_{\mathrm L} k_{\mathrm R}\le R_{\mathrm R} k_{\mathrm L}.
\]
Multiply the comparison \(g_{\mathrm L}/k_{\mathrm L}\le g_{\mathrm R}/k_{\mathrm R}\) by the positive product \(k_{\mathrm L}k_{\mathrm R}\), then cancel \(3/4\). The converse reverses the same operations. With unequal costs, this is a rate comparison. An absolute tolerance and a budget require separate checks. **N1-QR-06A.** If the costs are equal, one compares the two radii directly, because multiplying by their common positive cost preserves and reflects order. \(\square\)

**N1-QR-07 · Stop the cubic calculation at tolerance \(3/4\).** Keep the example \(f(x)=x^3\) on \([-2,1]\), split at zero with depths \((1,0)\). **N1-QR-07A.** The left spread is 12 and its factor is \(1/6\), so its radius is \(12(1/6)/2=1\). The right spread is 6 and its factor is \(1/12\), giving radius \(1/4\). One left refinement costs two panels and gives a radius of \(1/4+1/4=1/2\). One right refinement costs one panel and gives \(1+1/16=17/16\). The rate of gain is \(3/8\) for the left and \(3/16\) for the right. With two extra panels available, the left choice reaches tolerance \(3/4\) since \(1/2\le3/4\), whereas \(17/16>3/4\). The conclusion certifies the corrected estimate using the new samples.

**N1-QR-08 · A counterexample to spending a whole budget by rate.** Consider two blocks with initial radii \(1\) and \(3/5\) and respective depths 1 and 0. **N1-QR-08A.** Such radii can arise even for \(f=0\) on two unit intervals. For the constant function both derivatives vanish by the constant derivative rule (**N1-QR-08B**, *greedy_zero_derivatives*). Take a lower curvature bound of zero on each and upper bounds \(96\) and \(72/5\), respectively. The factors \(1/48\) and \(1/12\) give the specified radii. The gains per new panel are \(3/8\) and \(9/20\). A rule that spends first on the higher rate chooses the right block and spends one of its two available panels. Both blocks then cost two panels to refine once, so the remaining single panel permits no further refinement under the rule. The resulting radius is \(1+3/20=23/20\). Spending the original two panels on the left gives \(1/4+3/5=17/20\), which is strictly smaller and passes tolerance \(1\). The failed greedy choice is a consequence of indivisible refinement steps. This compares the specified certificates with their fixed, deliberately loose curvature bounds. \(\square\)

## Exercises

### Exercise N1-QR-E1

★ · Zero gain. If the curvature bounds agree on the left, prove that refining the left block once leaves the composite radius unchanged, including when both blocks have zero radius.

*Hint 1.* Substitute \(M=m\) into the left radius.

*Hint 2.* The right radius appears unchanged in both sums.

[Solution N1-QR-E1](#solution-n1-qr-e1)

### Exercise N1-QR-E2

★★ · A tolerance without the integral. The current component radii are \(3/5\) and \(2/5\) with tolerance \(1/2\). Show that neither single refinement certifies the tolerance, but refining both blocks once does.

*Hint 1.* A block quartering its radius leaves the other block's radius unchanged.

*Hint 2.* Compare all three resulting totals with \(1/2\) by using denominator 20.

[Solution N1-QR-E2](#solution-n1-qr-e2)

### Exercise N1-QR-E3

★★★ · An impossible one-sided budget. Prove that if the right-hand contribution \(R_{\mathrm R}\) exceeds the tolerance, refining the left block to any depth with its fixed curvature range cannot certify the tolerance. Show why the strict inequality matters by considering a left block whose curvature bounds agree.

*Hint 1.* Use the nonnegativity of the left radius at arbitrary depth.

*Hint 2.* If the left radius vanishes and \(R_{\mathrm R}=\varepsilon\), substitute into the weak stopping test.

[Solution N1-QR-E3](#solution-n1-qr-e3)

### Solution N1-QR-E1

[Exercise N1-QR-E1](#exercise-n1-qr-e1). The old left radius vanishes because its curvature spread is zero. Its new radius is \(0/4=0\), so the total equals the right radius both times. This proof includes the case where that radius is zero. Lean verifies the comparison in *refine_exact_left*. \(\square\)

### Solution N1-QR-E2

[Exercise N1-QR-E2](#exercise-n1-qr-e2). Left-only refinement leaves \(3/20+2/5=11/20>1/2\). Right-only refinement leaves \(3/5+1/10=7/10>1/2\). Refining both gives \(3/20+1/10=1/4\le1/2\). These comparisons use certified bounds alone. Lean checks the three cases in *two_refinements_required*. \(\square\)

### Solution N1-QR-E3

[Exercise N1-QR-E3](#exercise-n1-qr-e3). With \(a\le b\) and an ordered curvature range, \(R_n(a,b;m,M)\ge0\) for every \(n\). Hence \(R_n+R_{\mathrm R}\ge R_{\mathrm R}>\varepsilon\) for every choice of depth on the left. **N1-QR-E3A.** If instead \(R_{\mathrm R}=\varepsilon\) and the left curvature bounds agree, the radius is \(0+\varepsilon=\varepsilon\) and the tolerance test passes with equality. Lean separates the strict obstruction and the equality calculation in *fixed_right_obstructs* and *refine_exact_left*. \(\square\)

The [obligation registry](../quadrature-refinement.tsv) locates the canonical proofs. The following lesson will consider a finite set of blocks and a work budget under which each allowed refinement has a different integer cost.

## Further reading

- [Mathlib, ordered-field division at the repository's pinned revision](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/GroupWithZero/Basic.lean). The declaration `div_le_div_iff₀` gives the cross-multiplication step and states both positivity hypotheses.
