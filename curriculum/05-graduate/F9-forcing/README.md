# F9 · Forcing

**Chapter draft** · Graduate foundations · 139 of 510 target pages

[PDF](Forcing.pdf) · [LaTeX](Forcing.tex) · [EPUB](Forcing.epub) · [Web reader source](index.html) · [Literate Lean 4 for Verso](../../../MathBooks/Forcing.lean) · [Declaration map and axioms](audit.json) · [Scope and roadmap](STATUS.md) · [Review record](REVIEW.md)

The first eight chapters lead from finite binary strings to the evaluation of forcing names. They start from the bits fixed by a finite observation, construct a branch meeting countably many dense sets and turn the branch into a filter. The examples distinguish a decision from failure to decide, and a filter meeting each set from a condition in their intersection.

1. **Finite information** covers cylinders, persistence, the coordinate test, splitting and compatibility.
2. **Meeting countably many requests** covers successive extensions, the limit branch, avoidance and genericity relative to a prescribed list.
3. **Recovering a branch from a filter** proves reconstruction and uniqueness, tests the length hypothesis, and transfers the Rasiowa–Sikorski lemma from Mathlib’s dual convention.
4. **External enumerations** screens blank and nondense requests, separates coverage from accuracy and proves a genericity criterion for externally coded families. An explicit two-branch example explains why closure under selected diagonal operations does not prohibit an external enumeration.
5. **Local density and dense embeddings** compares density and predensity, moves tests between orders and identifies the additional hypothesis needed to recover a filter from its trace.
6. **Names and well-founded recursion** evaluates a tree of condition-labelled edges. An exercise recovers the selection predicate by asking whether the empty set belongs to particular values.
7. **Check names and the generic object** passes to sets, recovers the generic family from tags and reads off the on positions of a branch.
8. **Atomic forcing** uses descent on pairs of names for the simultaneous definition of forced membership and equality. A filter that stops at zero demonstrates the need for a dense test.

The [authoring directory](../../../library/05-graduate/foundations/F9/draft/) gives build instructions. The bounded interpretation in Chapter 5 and the calculations in Chapters 6–8 take place in the external universe. Soundness for a closed collection of names, the full forcing theorem and preservation of axioms are outstanding. Deployment follows integration into the main branch.
