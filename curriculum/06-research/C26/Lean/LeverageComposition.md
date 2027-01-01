# C26 Chapter 22 — Composition of leverage estimates

This supplement proves the arithmetic of combining two relative estimates. It assumes the first transformation and second sketch satisfy their respective bounds. The construction of those maps and the probability that the bounds hold remain separate obligations.

## From a rough basis to safe weights

Let x be a row's squared leverage, y its squared norm after the change of basis, and z its squared norm after the second sketch. The chapter's estimates are 3x ≤ 4y, 2y ≤ 3x, 2y ≤ 3z, and 3z ≤ 4y. Multiplying the first and third inequalities by 2 and 4 respectively gives 6x ≤ 12z. Multiplying the fourth and second by 2 and 4 respectively gives 6z ≤ 12x. Thus x ≤ 2z and z ≤ 2x. When x is zero, the upper bound forces z to be zero.

The proof uses integer scaling. It also gives general composition lemmas for nonnegative integer certificates with arbitrary scaling factors. The real inequalities follow by the same multiplication and transitivity argument.

## Worked exercises

1. Take x=4, y=3, z=2. Check the four hypotheses. They read 12 ≤ 12, 6 ≤ 12, 6 ≤ 6 and 6 ≤ 12. The lower bound is attained because 4=2·2.
2. Take x=2, y=3, z=4. The hypotheses read 6 ≤ 12, 6 ≤ 6, 6 ≤ 12 and 12 ≤ 12. The upper bound is attained because 4=2·2.
3. Suppose x=0. The composed upper bound reads z ≤ 0. Nonnegativity forces z=0. A relative error ratio z/x is undefined here, so use the inequalities directly.

## Verification

[Lean source](C26LeverageComposition.lean) uses Lean 4.36.0 and Std. Run `lean C26LeverageComposition.lean`. The source prints the axiom dependencies of all six results. The endpoint witnesses show the constants are sharp for these inequalities alone. This supplement does not establish a full chapter or book audit.

For the conditional rank argument and a coordinate-deletion counterexample, see [Sketch rank](SketchRank.md).
