# F9 · Forcing

**Chapter draft** · Graduate foundations · 283 of 510 target pages

[PDF](Forcing.pdf) · [LaTeX](Forcing.tex) · [EPUB](Forcing.epub) · [Web reader source](index.html) · [Literate Lean 4 for Verso](../../../MathBooks/Forcing.lean) · [Declaration map and axioms](audit.json) · [Scope and roadmap](STATUS.md) · [Review record](REVIEW.md)

The first ten chapters lead from finite binary strings to the truth of formulas and the interpretation of set-theoretic axioms over an explicit domain. They start from the bits fixed by a finite observation, construct a branch meeting countably many dense sets and turn the branch into a filter. The examples distinguish a decision from failure to decide, and a filter meeting each set from a condition in their intersection.

1. **Finite information** covers cylinders, persistence, the coordinate test, splitting and compatibility.
2. **Meeting countably many requests** covers successive extensions, the limit branch, avoidance and genericity relative to a prescribed list.
3. **Recovering a branch from a filter** proves reconstruction and uniqueness, tests the length hypothesis, and transfers the Rasiowa–Sikorski lemma from Mathlib’s dual convention.
4. **External enumerations** screens blank and nondense requests, separates coverage from accuracy and proves a genericity criterion for externally coded families. An explicit two-branch example explains why closure under selected diagonal operations does not prohibit an external enumeration.
5. **Local density and dense embeddings** compares density and predensity, moves tests between orders and identifies the additional hypothesis needed to recover a filter from its trace.
6. **Names and well-founded recursion** evaluates a tree of condition-labelled edges. An exercise recovers the selection predicate by asking whether the empty set belongs to particular values.
7. **Check names and the generic object** passes to sets, recovers the generic family from tags and reads off the on positions of a branch.
8. **Atomic forcing** uses descent on pairs of names for the simultaneous definition of forced membership and equality. The atomic truth lemma identifies the exact role of the two test families. An example with a leaf and a single gate locates a dense request missed by the filter at zero.
9. **Formulas and the forcing theorem** interprets variable binding over a specified domain of values. It proves truth for a prepared generic filter, constructs a schedule through any base under explicit encodability hypotheses and obtains a fixed-condition criterion. Free-variable agreement then lets one filter handle every formula and admissible assignment at once. A three-condition example separates forcing a disjunction from forcing a disjunct.
10. **Preservation of axioms** starts with a transitive value domain, interprets extensionality, the empty set and foundation, and tests the additional closure required for pairs, unions, separation, power sets, infinity and Replacement. A domain of finite ordinals separates the ability to name each stage from the ability to collect them. The image argument uses uniqueness only when recovering an output from a chosen representative. All claims are relative to the stated domain of names.

The [authoring directory](../../../library/05-graduate/foundations/F9/draft/) gives build instructions. The bounded interpretation in Chapter 5 and the calculations in Chapters 6–10 take place in the external universe. The fixed-condition criteria require a closed collection of names with enough generic filters. Section 9.14 uses formula-specific preparation. The simultaneous construction in Section 9.37 assumes an externally indexed closed family with a default index and encodings of both index and condition types. The internal hierarchy and the preservation of the remaining axioms remain open. Deployment follows integration into the main branch.
