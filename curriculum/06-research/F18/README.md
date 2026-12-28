# F18 · O-Minimality and Diophantine Geometry

[PDF](F18.pdf) · [EPUB](F18.epub) · [Lean 4 with Verso](F18.lean) · [Proof index](proofs.md) · [Axiom report](axioms.txt) · [Research library](../)

**Working edition** · 27 PDF pages · 400 planned pages · 41 checked declarations

How convex pieces constrain observations and how rational points accumulate on a parabola.

[Authoring source](../../../MathBooks/Research/F18.lean). The PDF and EPUB interleave the explanation and the full Lean listings in source order.

## Inside this edition

- Opening question
- 1. What can happen near the end of a line?
- 2. A height for the parabola
- 3. A list with a proof of completeness
- 4. When an arc defeats a counting bound
- 5. An enumerator for every power graph
- 6. Two ways to compare height searches
- 7. Measuring growth with explicit witnesses
- 8. One threshold for finitely many tests
- 9. Intersecting two finite decompositions
- 10. A determinant test on the parabola

## Check the source

Use Lean 4.36.0 from this directory. The source imports the standard library. The compiler checks the documentation in Verso mode and the proofs in the same file.

```sh
lean -Ddoc.verso=true -DwarningAsError=true F18.lean
```

The adjacent report records the source digest and the axiom dependencies of every named theorem and lemma. Results apply under the hypotheses in the formal statements.

## Prerequisites and plan for the 400-page edition

The catalog lists F8 Model Theory, G7 Algebraic Varieties and T7
Modular Forms. Use F8 for structures and definability, G7 for
dimension and algebraic examples, and T7 for the planned arithmetic
applications involving modular functions.

| Part | Target pages | Contents |
| --- | ---: | --- |
| I | 65 | Ordered structures, definability, monotonicity and one-dimensional examples |
| II | 70 | Cells, dimension, definable maps and semialgebraic sets |
| III | 65 | Rational height, exact enumeration and counting on algebraic arcs |
| IV | 80 | Parametrization, determinant estimates and the Pila–Wilkie theorem |
| V | 65 | From rational-point bounds to Diophantine problems and modular examples |
| VI | 40 | Worked problems, formalization coverage and further reading |
| Front and back matter | 15 | Notation, bibliographic notes and index |
| Total | 400 | Planned length |

This working edition develops elementary material from Parts I and III and a determinant example for Part IV.
The Lean audit covers finite decompositions, reduced fractions and
exact height searches. Parts II and V–VI and most of Part IV remain planned. For the
general counting theorem see [Pila and Wilkie (2006)](https://doi.org/10.1215/S0012-7094-06-13336-7).
