# Which refinements fit a fixed panel budget?

A signed quadrature certificate tells us how much uncertainty remains after we sample a block. Suppose two tables are already in memory and we can afford only two more evaluations. In the [previous lesson](quadrature-refinement.md#compare-gain-and-cost), choosing the refinement with the greatest gain per evaluation could leave us unable to reach an attainable tolerance. Here we will find an allocation with the smallest certified radius by accounting for every feasible choice.

The prerequisites are the centered two-block estimate, the quartering law, and the dyadic panel count from the previous lesson. The adjacent blocks have positive length, and the curvature bounds used for their certificates are fixed. An old table retains its nodes when refined. Our budget counts *new* evaluations of the integrand at those nodes, with the shared endpoint already stored. The initial depths and the numbers of further levels are nonnegative integers. The initial radii are nonnegative real numbers.

## From depths to a finite search

**N1-QA-01 · The cost of reaching a deeper mesh.** Write \(P(n)=2^n\) for the number of panels at depth \(n\). Let \(C_s(k)\) count the additions needed to go from the initial depth \(s\) to \(s+k\). Define
\[
C_s(0)=0,\qquad C_s(k+1)=C_s(k)+P(s+k).
\]
The term \(P(s+k)\) counts the distinct midpoint evaluations at the last step. Earlier levels have already supplied all the other nodes.

**N1-QA-02 · Telescoping cost.** For all \(s,k\ge0\), \(C_s(k)+P(s)=P(s+k)\). When \(k=0\) the identity reads \(0+P(s)=P(s)\). If it holds for \(k\), add \(P(s+k)\) to both sides. The left side becomes \(C_s(k+1)+P(s)\) by the cost recurrence. The right side becomes \(2P(s+k)=P(s+k+1)\) by doubling. This proves the identity by induction. Lean keeps the panel counts as natural numbers and normalizes addition after applying the induction hypothesis. \(\square\)

**N1-QA-03 · Bounding the search by the budget.** Every step adds at least one node because \(P(s+k)=2^{s+k}\ge1\). Consequently \(k\le C_s(k)\): start with \(0\le C_s(0)\), and add at least one to the upper bound whenever the number of levels grows by one. This remains a cost bound when a block's radius is zero, because that does not change its mesh. \(\square\)

**N1-QA-04 · Affordable pairs.** Let \(s,t\) be the initial left and right depths and \(B\) the available budget. Define \(F_{s,t}(B)\) by taking all pairs \((i,j)\) from \(\{0,\ldots,B\}^2\) and keeping the ones with \(C_s(i)+C_t(j)\le B\). The coordinates describe *extra* levels.

**N1-QA-05 · Completeness of the filter.** A pair of extra depths is in \(F_{s,t}(B)\) exactly when its combined cost is at most \(B\). Membership supplies the inequality by definition. For the converse, each individual cost is at most the combined cost because both costs are nonnegative. By N1-QA-03 each depth is at most the corresponding cost, so \(i,j\le B\) and the grid contains the pair. Lean uses the same bounds when introducing membership in the product of ranges. \(\square\)

## What the minimum certifies

**N1-QA-06 · Radius at an allocation.** Write \(r_{\mathrm L},r_{\mathrm R}\) for the two starting radii. At extra depths \((i,j)\), use the radius
\[
Q(i,j)=r_{\mathrm L}(1/4)^i+r_{\mathrm R}(1/4)^j.
\]

**N1-QA-07 · Shifting the initial depth.** A local radius at depth \(s+k\) is the local radius at depth \(s\) times \((1/4)^k\): the curvature factor contains \((1/4)^{s+k}=(1/4)^s(1/4)^k\), with the width and curvature spread unchanged. Lean proves the identity by expanding the local radius and distributing the power over the sum of exponents. The two-block result from [the previous lesson](quadrature-refinement.md#a-radius-that-can-be-budgeted) adds those local radii. The corrected estimate for the chosen pair uses the samples and signed certificate *at that pair*, so one cannot take the radius from one row and attach it to the value from another. \(\square\)

**N1-QA-08 · A minimum exists and can be found by a scan.** There is an affordable pair \(p\) for which \(Q(p)\le Q(q)\) for every affordable pair \(q\). In fact \((0,0)\) is affordable. Put \((0,0)\) first and record its radius as the least radius seen so far. Visit each remaining affordable pair once. If its radius is smaller, keep the new pair. Otherwise keep the saved pair, which covers equality. After each visit the register still contains a visited pair, and its radius is at most every visited radius. This holds initially. After a replacement it holds by transitivity through the old minimum, and without replacement it holds by the comparison that kept the old minimum. The finite scan ends at the stated minimizer. Lean uses the same invariant in finite-set induction. It treats a singleton as the starting case and compares a newly inserted pair with the minimum of the other pairs. With rational input radii these comparisons can be implemented exactly. For arbitrary real input the mathematical existence statement does not promise that exact real comparisons can be performed on rounded data. \(\square\)

**N1-QA-09 · The optimal tolerance test.** Given a minimizer \(p\) and tolerance \(\varepsilon\), an affordable certificate reaches that tolerance exactly when \(Q(p)\le\varepsilon\). If the inequality holds, \(p\) is a witness. If an affordable \(q\) reaches the tolerance, \(Q(p)\le Q(q)\le\varepsilon\). If the test fails, every affordable pair fails for these particular curvature bounds. A smaller actual integration error or a tighter certificate with different bounds remains possible. \(\square\)

## Worked example — use the full two-panel decision

Continue with initial depths \((1,0)\) and radii \((1,3/5)\) from the earlier example. Use \(B=2\), so the left block's first increment costs \(2\) and the right block's costs \(1\). The left block's second increment costs \(4\) and the right block's costs \(2\).

**N1-QA-10 · The feasible grid.** Two steps on the left cost \(2+4=6\). Two steps on the right cost \(1+2=3\). A step on each costs \(2+1=3\). Thus the affordable pairs are exactly \((0,0),(0,1),(1,0)\). Lean uses \(i,j\le2\) from the budget inequality and evaluates the resulting nine cases.

![Feasible depth pairs for budget two: the origin and one step along each axis. The other six grid points exceed the budget.](../figures/quadrature-allocation.svg)

*Figure N1-QA-1.* Rows count additional levels on the right and columns count additional levels on the left. The label on each point is its total cost in new evaluations. Filled dots mark affordable choices.

**N1-QA-11 · Minimal radius.** Doing nothing gives \(1+3/5=8/5\). Refining the right once gives \(1+3/20=23/20\). Refining the left once gives \(1/4+3/5=17/20\). Since \(17/20\le23/20\) and \(17/20\le8/5\), the left-only choice minimizes the radius over the feasible grid. In particular it passes tolerance \(1\), as checked in the [rate counterexample](quadrature-refinement.md#compare-gain-and-cost). The finite search proves in addition that no allocation can certify a smaller radius with two new panels. \(\square\)

## Exercises

### Exercise N1-QA-E1

★ · No remaining sample budget. Prove that the only affordable pair for \(B=0\) is \((0,0)\), regardless of the initial depths.

*Hint 1.* Apply the completeness of the filter to an arbitrary affordable pair.

*Hint 2.* Compare the sum of the two costs with zero, then bound each depth by its cost.

[Solution N1-QA-E1](#solution-n1-qa-e1)

### Exercise N1-QA-E2

★★ · Same cost, different mesh. In the worked example, compare \((0,2)\) with \((1,1)\) under a budget of three. Show they have the same cost and determine which certifies the smaller radius.

*Hint 1.* The two successive right refinements cost \(1\) and \(2\).

*Hint 2.* For \((0,2)\), apply the quartering factor twice to \(3/5\). For \((1,1)\), apply it once to both radii.

[Solution N1-QA-E2](#solution-n1-qa-e2)

### Exercise N1-QA-E3

★★★ · Carry a certificate forward. For the same initial depths show that every affordable candidate at budget \(B\) is still available at budget \(B'\ge B\), even though the grid and the minimizing pair may change.

*Hint 1.* Work with the cost inequality in N1-QA-05.

*Hint 2.* Apply the converse direction of N1-QA-05 at the larger budget.

[Solution N1-QA-E3](#solution-n1-qa-e3)

### Solution N1-QA-E1

[Exercise N1-QA-E1](#exercise-n1-qa-e1). An affordable pair has total cost at most zero. Each cost is a nonnegative integer, so each must vanish. Each depth is bounded above by its cost and therefore also vanishes. Conversely the two zero depths give zero cost by the recurrence. The Lean proof uses the depth bounds and the combined cost before concluding equality of pairs. \(\square\)

### Solution N1-QA-E2

[Exercise N1-QA-E2](#exercise-n1-qa-e2). The cost of \((0,2)\) is \(0+1+2=3\), and the cost of \((1,1)\) is \(2+1=3\). Their radii are \(1+(3/5)(1/4)^2=83/80\) and \(1/4+3/20=2/5\), respectively. Since \(2/5=32/80<83/80\), the balanced choice gives the smaller certificate. The comparison illustrates why the count of new evaluations alone does not identify a mesh. Lean evaluates the same cost recurrences and rational arithmetic. \(\square\)

### Solution N1-QA-E3

[Exercise N1-QA-E3](#exercise-n1-qa-e3). If \((i,j)\) is available at budget \(B\), its cost satisfies \(C_s(i)+C_t(j)\le B\le B'\). By the reverse membership implication of N1-QA-05, \((i,j)\) belongs to \(F_{s,t}(B')\). This establishes set inclusion, so the certificate attached to the original pair remains available. The Lean proof applies transitivity to the same inequalities. \(\square\)

The [obligation registry](../quadrature-allocation.tsv) identifies the canonical declarations. A [remaining-budget recurrence](quadrature-budget.md) for several adjacent blocks can keep a table indexed by the remaining budget and the number of blocks already considered. [Mathlib’s finite extrema chapter](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finset/Max.lean) gives a reusable minimum lemma for any real-valued score on a nonempty finite set.
