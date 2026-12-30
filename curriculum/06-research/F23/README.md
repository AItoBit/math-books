# F23 · Univalent Foundations

**Research mathematics · English working edition** · 400 pages · 70 chapters · 429 checked results including 159 solved exercises.

[PDF](F23.pdf) · [EPUB](F23.epub) · [Standalone HTML](F23.html) · [Verso source](F23.lean) · [Canonical Lean module](../../../MathBooks/Research/F23.lean)

If two boxes exchange places, what can their labels tell us about the journey? A single swap leads from transport in a dependent family to the univalence axiom, the classification of structures and the computation of paths.

## Reading paths

| Chapters | Main question |
| --- | --- |
| 1–12 | What can equality induction do, and where does proof irrelevance enter? |
| 13–19 | How do the fibers of the canonical comparison give equivalence induction and function extensionality? |
| 20–28 | How can a groupoid of sets retain distinct loops at one object? |
| 29–36 | When does a path of structures correspond to a structure-preserving isomorphism? |
| 37–42 | What does the integer cover of the circle measure? |
| 43–48 | What changes when isomorphic objects can be identified in a category? |
| 49–54 | How do local choices of origin affect the classification of torsors? |
| 55–58 | What is the difference between supplied witnesses, mere existence and choice? |
| 59–66 | How do families classify maps, and what survives reflection and base change? |
| 67–70 | What does transport compute, and which observations determine a path? Includes the index and reading guide. |

## Verification boundary

The book pairs every numbered result with an English proof or solution and a Lean declaration. Lean 4.36.0 checks the module with native Verso documentation and warnings treated as errors. It imports only Std. The audit covers 107 theorems, 73 lemmas, 55 propositions, 19 corollaries, 8 examples, 8 counterexamples and 159 exercises.

The intensional arguments use the assumptions specified in the text. Lean checks explicit reports, ordinary equality, structured arrows, groupoid models and other concrete calculations. The checked groupoid comparison presents a univalent universe of sets at that level. The book does not add univalence for Lean equality or claim a machine verification of the higher inductive circle, general Rezk completion or cubical type theory.

[Proof index with page and line references](proofs.md) · [Axiom report](axioms.txt) · [Machine-readable dependencies](audit.json) · [Edition hashes and chapter starts](edition.json) · [Build instructions](../../../tools/research_inline/README.md)

This edition expands the five chapters from [PR #62](https://github.com/AItoBit/math-books/pull/62). It remains a working draft pending independent mathematical and editorial review.

[Batch register](../F22-A12-progress.md) · [Research catalogue](../README.md)
