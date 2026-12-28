# F16 · Large Cardinals and Inner Models

[PDF](F16.pdf) · [EPUB](F16.epub) · [Lean 4 with Verso](F16.lean) · [Axiom report](axioms.txt) · [Research library](../)

**Working edition** · 72 PDF pages · 450 planned pages · 93 checked declarations

From intersections and diagonal closure to ultrapowers, constructibility and the argument for Scott’s theorem.

This is a reading snapshot of [the draft in PR 52](https://github.com/AItoBit/math-books/pull/52) at [5cbd1eb](https://github.com/AItoBit/math-books/commit/5cbd1eb842a344977bf56229a9c70cc2b41dc4a7). The development distinguishes formal conditional results from set-theoretic arguments in prose.

## Inside this edition

- Opening question
- 1. Deciding which sets are large
- 2. How many decisions can coexist?
- 3. The two obstructions to measurability
- 4. One constraint for each earlier stage
- 5. Building an ultrapower
- 6. What normality means inside the quotient
- 7. Detecting a descending staircase
- 8. Passing a formula through a quotient
- 9. The boundary of a transitive world
- 10. Giving each point its set of predecessors
- 11. Subsets made by definitions
- 12. From a single definition to L
- 13. The ultrapower of the universe
- 14. The least measurable cardinal

## Check the source

Use Lean 4.36.0 from this directory. The source imports the standard library. The compiler checks the documentation in Verso mode and the proofs in the same file.

```sh
lean -Ddoc.verso=true -DwarningAsError=true F16.lean
```

The adjacent report records the source digest and the axiom dependencies of every named theorem and lemma. Results apply under the hypotheses in the formal statements.
