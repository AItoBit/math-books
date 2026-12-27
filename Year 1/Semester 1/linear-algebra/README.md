# Linear Algebra · Reading and checking a proof

[Book](../Linear_Algebra.pdf) · [Chapter reader](https://aitobit.github.io/math-books/read/linear-algebra/) · [Verso](https://aitobit.github.io/math-books/MathBooks/LinearAlgebra/) · [Proof index](https://aitobit.github.io/math-books/verification/LinearAlgebra/) · [Manuscript](../../../MathBooks/LinearAlgebra.lean)

Start with Chapters 1–40 for a first course. Each of Chapters 41–120 introduces a more specialized subject. Read the prerequisites first. The **Scope** link on each chapter page leads to a single note explaining the hypotheses and limits of the results. **Hint and solution** opens the matching worked answer. Its return link goes straight back to the question. In Appendix D, select a heading to return to the statement.

## A route through seven proofs

The following checkpoints connect the English argument to its Lean statement. Page numbers refer to the 644-page edition.

| Question | English text | Lean declaration and printed page |
| --- | --- | --- |
| Can three vectors be dependent when every pair is independent? | Example 13.1 on p. 59 gives a relation. Exercise 13.2 on p. 60 tests independence by a coordinate. | `f13Three`, p. 590, proves dependence for the whole triple. `independentAxisPair`, p. 430, treats a pair over any field. |
| How many solutions can five equations in eight unknowns have? | Lemma 17.1 and Theorem 17.2 on p. 84 give a parametrization and a finite-field count. Exercises 17.5–17.6 on p. 85 distinguish inconsistent systems and consistent real systems. | `fiberParameters`, `fiberCount`, `binaryTargetCounts`, `binaryFiberCount`, p. 593. See also `impossibleFiber`, p. 440, and `fiveByEightInfinite`, p. 441. |
| When does a composition preserve rank? | Lemma 18.2 on p. 88 measures the lost dimension. Exercises 18.5–18.6 on p. 89 give the exact criterion and a full-column-rank test. | `rankLostInProduct`, p. 594. `rankKeptInProduct` and `rankAfterFullColumn`, p. 442. |
| How do two boundary maps determine homology dimension? | Theorem 84.2 on p. 325 identifies the incoming image with its copy inside the cycle space. | `homologyDimensionOfPair`, p. 612, uses the hypothesis that the composite vanishes. |
| Why does a Sylvester equation have a unique solution for disjoint complex spectra? | Theorem 92.3 on p. 344 uses generalized eigenspaces and finite-dimensional injectivity. | `sylvesterDisjoint`, p. 615. The Lyapunov integral is discussed separately in prose. |
| Why does the Toeplitz displacement have rank at most two? | Theorem 93.2 on p. 347 computes the shifted entries, then factors the boundary through two coordinates. | `toeplitzBoundaryRank`, p. 615, and `toeplitzDisplacementRank`, p. 616. The latter constructs the shift itself. |
| How does stable rank differ from a threshold count? | Theorem 116.2 and Example 116.2 on p. 397 use the positive singular values, including repetitions. | `stableRankBounds`, p. 621, accepts a finite list of positive singular values and an index attaining their maximum. `stableRankDiagonal`, p. 397, checks the arithmetic. |

## What the checks cover

The [page map](edition.json) records chapter starts, scope notes, statements, solutions and displayed Lean proofs. The [verification report](verification.json) identifies the source line, statement number, printed listing, axiom dependencies and file checksums. The 1,162 numbered items have 1,171 named declarations, including nine supporting proofs. A declaration certifies its precise type. Assess the surrounding explanation and any broader interpretation separately.

Run these commands at the repository root with its pinned Lean toolchain. The last command requires PyMuPDF and checks the rendered pages in addition to the Lean audit.

```sh
lake exe cache get
lake build MathBooks.LinearAlgebra
python3 tools/check_linear.py
python3 tools/check_linear.py --pdf
```

To revise the manuscript, use the four TrueType fonts named in `tools/print_year4.py` and ReportLab. After editing, regenerate the book and its indexes in this order.

```sh
python3 tools/print_linear.py /path/to/fonts
python3 tools/catalog.py
lake build MathBooks.LinearAlgebra
python3 tools/check_linear.py --pdf --update
python3 tools/build.py
```
