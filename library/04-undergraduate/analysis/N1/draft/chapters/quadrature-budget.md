# A remaining-budget recurrence for several blocks

Suppose a measurement is split into many adjacent blocks. Each block comes with
its own starting dyadic mesh and curvature bounds. One extra level might cost
one new evaluation on a coarse block and eight on an already refined block.
The two-block search in [the previous lesson](quadrature-allocation.md)
examined complete depth pairs. For many blocks, a shorter question can recur
several times: what can the same suffix of blocks achieve with the same
remaining budget?

Use the local quartering law and the telescoping refinement cost from
N1-QA-02 and N1-QA-07. The input is a list of pairs \((s,r)\), where \(s\) is
a starting depth and \(r\) is the corresponding certified radius. The
result allocates extra levels. Once the levels are chosen, obtain the
numerical estimate from the samples at those levels and the corresponding
signed corrections. Here we optimize the radius of that certificate.
After this lesson you should be able to construct an optimality argument
by cutting a plan into its first decision and the remaining decisions.

## A decision and its remainder

**N1-QB-01 · Affordable first depths.** For starting depth \(s\) and
budget \(b\), take \(k\) from \(0,\ldots,b\) and keep it when
\(C_s(k)\le b\). Here \(C_s(k)\) counts the added midpoints needed for
\(k\) extra levels. The set always contains zero because \(C_s(0)=0\).

**N1-QB-02 · Why the filter is exhaustive.** A chosen \(k\) is in this
filter exactly when its cost fits. Membership gives the inequality. In the
opposite direction N1-QA-03 gives \(k\le C_s(k)\), so \(C_s(k)\le b\)
also places \(k\) in the initial range. This argument also applies if a
zero-radius block has an unused refinement budget. \(\square\)

**N1-QB-03 · A feasible plan and its achieved radius.** The empty list has
plan \([]\) and radius zero for every budget. For a first block \((s,r)\)
followed by \(L\), first choose \(k\) with \(C_s(k)\le b\). Take a plan
for \(L\) at the remaining budget \(b-C_s(k)\), with achieved radius
\(q\). Prepend \(k\) to that plan. The new achieved radius is
\(r(1/4)^k+q\). These two rules generate the feasible plans. The
subtraction on natural numbers is safe because the first rule for a
nonempty list requires the cost check. The sum uses the local radius law
at each step.

**N1-QB-04 · The recurrence.** Write \(V(L,b)\) for the value obtained by
the following rule. For the empty list put \(V([],b)=0\). For a nonempty
list put
\[
V([(s,r)]\mathbin{+\!+}L,b)=
\min_{k\, :\, C_s(k)\le b}
\left(r(1/4)^k+V(L,b-C_s(k))\right).
\]
The minimum is over the finite filter of N1-QB-01. The predecessor
state uses the tail, even when \(k=0\) leaves the budget unchanged. One
can fill a table from the empty suffix toward the full list and save any
minimizing first depth at each state. Following those saved depths from
the initial state recovers a plan. The mathematical recurrence takes
minima of exact reals. In computations with rational radii the same
comparisons may use rational arithmetic.

![A budget state branches to two tail states. Leaving the block unchanged preserves the budget; choosing an affordable extra depth subtracts its cost.](../figures/quadrature-budget.svg)

*Figure N1-QB-F1.* A transition always drops one block, even when it spends
nothing. Each eligible extra depth has a transition of the second form.

**N1-QB-05 · A first decision attains the minimum.** The candidates form a
nonempty finite set of real scores. In Lean this is the image of the
affordable depths under the scoring function. Its minimum belongs to the
image, so it has at least one preimage \(k\). Because the minimum is
at most every score in the image, the value is also at most the score for
each affordable \(k\). A tie may supply more than one first decision. \(\square\)

**N1-QB-06 · Optimality with a witness.** For every list and budget,
some feasible plan attains \(V\), and every feasible plan has radius at
least \(V\). Prove the statements together by induction on the list,
keeping the budget arbitrary. For the empty list the only plan has
radius zero. In the nonempty case take an affordable \(k\) attaining
the least candidate. At the budget left after \(k\), the induction
hypothesis gives a tail plan attaining the tail value. Prefixing \(k\)
gives an attainable radius equal to the least candidate. Now take any
feasible plan and let its first depth be \(j\). Its tail radius is at
least the value at budget \(b-C_s(j)\). Adding the same local radius to
both sides shows that the plan's radius is at least the candidate for
\(j\). The minimum is at most that candidate. These two inequalities
prove the lower bound. The Lean proof uses the plan constructors in
exactly these two directions. \(\square\)

## Worked example

**N1-QB-07 · Where can one new midpoint go?** Take starting depths
\((0,1,1)\), initial radii \((1,2,3)\), and budget one. A first
refinement on either of the last two blocks costs two, so we can buy a
refinement only on the first block. The feasible plan \([1,0,0]\) costs
one there and zero on the suffix. Build the suffix from the last block,
with radius \(3\), then prepend the second block, giving \(2+3=5\).
The first block's radius becomes \(1/4\), giving \(21/4\) for the
whole interval. The witness is enough to certify a tolerance of \(11/2\),
since \(21/4\le11/2\). The Lean calculation constructs the plan from
its last block forward.

## Exercises

### Exercise N1-QB-E1

★ · Empty plan. Prove that any feasible plan for an empty list has no
depths and has radius zero, even when the remaining budget is positive.

**Hint 1.** Look at the input list in each plan rule.

**Hint 2.** A step requires a first block.

[Solution](#solution-n1-qb-e1)

### Exercise N1-QB-E2

★★ · Zero budget. Prove that every depth of a feasible plan at budget
zero is zero and its radius is the sum of the starting radii.

**Hint 1.** A first choice satisfies \(k\le C_s(k)\).

**Hint 2.** After choosing zero, apply induction to the tail at zero budget.

[Solution](#solution-n1-qb-e2)

### Exercise N1-QB-E3

★★★ · An extra evaluation. Prove that every plan feasible under budget
\(b\) remains feasible under any larger budget \(b'\), with the same
depths and radius. Deduce \(V(L,b')\le V(L,b)\).

**Hint 1.** Compare the two remaining budgets after paying the same cost.

**Hint 2.** Apply the result to an attaining witness at the smaller budget.

[Solution](#solution-n1-qb-e3)

### Exercise N1-QB-E4

★★★ · An exact tolerance test. Show that some feasible plan attains a
radius at most \(\varepsilon\) if and only if \(V(L,b)\le\varepsilon\).

**Hint 1.** Use the two parts of the optimality theorem for different implications.

**Hint 2.** In one direction choose its witness. In the other use transitivity.

[Solution](#solution-n1-qb-e4)

### Solution N1-QB-E1

[Exercise N1-QB-E1](#exercise-n1-qb-e1). The step rule has a nonempty
input list, so it cannot produce a plan for the empty list. The empty
rule gives exactly \([]\) and radius zero, independently of the budget.
Lean eliminates the impossibility by case analysis on the plan. \(\square\)

### Solution N1-QB-E2

[Exercise N1-QB-E2](#exercise-n1-qb-e2). Induct through the rules of the
plan. The empty rule has no depths and the empty sum is zero. At a step,
\(k\le C_s(k)\le 0\), so \(k=0\). The remaining budget is zero and
the local radius is \(r(1/4)^0=r\). Induction gives zero depths in the
tail and the sum of its starting radii. Prefixing zero and adding \(r\)
proves both assertions. \(\square\)

### Solution N1-QB-E3

[Exercise N1-QB-E3](#exercise-n1-qb-e3). Induct through the plan. The
empty case admits any budget. At a step the same first depth is
affordable because \(C_s(k)\le b\le b'\), and subtracting the same
natural number preserves the order of the budgets. The tail induction
hypothesis therefore keeps the old depths and radius at the new
remainder. The step rule then keeps the total radius. In particular use
a plan attaining \(V(L,b)\) and regard it as feasible at \(b'\).
The lower-bound half of N1-QB-06 at budget \(b'\) gives the claimed
inequality. \(\square\)

### Solution N1-QB-E4

[Exercise N1-QB-E4](#exercise-n1-qb-e4). If the value passes the test,
the attaining plan in N1-QB-06 passes with that exact radius. If some
plan of radius \(q\) passes, then the lower-bound property gives
\(V(L,b)\le q\le\varepsilon\). A failed test excludes feasible
certificates with these inputs. It leaves open whether tighter curvature
bounds would yield a different answer. \(\square\)
