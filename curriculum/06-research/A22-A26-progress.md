# A22–A26 working editions

[Research catalogue](README.md) · [Draft pull request #72](https://github.com/AItoBit/math-books/pull/72)

The page counts come from the generated PDFs. The Verso source and the two portable editions share the same proof listings. Each title is a working draft.

| Code | Title | Pages / target | Status | Reading files | Proofs |
| --- | --- | ---: | --- | --- | ---: |
| A22 | [Constraint Satisfaction](A22/) | 9 / 400 | Draft | [PDF](A22/A22.pdf) · [EPUB](A22/A22.epub) · [Verso](A22/A22.lean) | [7](A22/proofs.md) |
| A23 | [Orderable Groups](A23/) | 9 / 300 | Draft | [PDF](A23/A23.pdf) · [EPUB](A23/A23.epub) · [Verso](A23/A23.lean) | [6](A23/proofs.md) |
| A24 | [Asymptotic Group Theory](A24/) | 9 / 400 | Draft | [PDF](A24/A24.pdf) · [EPUB](A24/A24.epub) · [Verso](A24/A24.lean) | [7](A24/proofs.md) |
| A25 | [Hyperbolic and Cubulated Groups](A25/) | 10 / 450 | Draft | [PDF](A25/A25.pdf) · [EPUB](A25/A25.epub) · [Verso](A25/A25.lean) | [7](A25/proofs.md) |
| A26 | [Representations of Finite Groups of Lie Type](A26/) | 10 / 450 | Draft | [PDF](A26/A26.pdf) · [EPUB](A26/A26.epub) · [Verso](A26/A26.lean) | [6](A26/proofs.md) |

## Build

Use the Lean version pinned in the repository and install [the Python dependencies](../../tools/research_inline/requirements.txt). Use the font paths and hashes in [the font manifest](../../tools/research_inline/fonts.sha256). From the repository root, regenerate each manuscript with `python tools/research_inline/build.py CODE`, using its code in place of CODE. The canonical sources are in [MathBooks/Research](../../MathBooks/Research/).

## Scope

- **A22** From local support to the global obstruction on a triangle, then sound filtering of domains along a chain.
- **A23** Translation-invariant integer comparisons from cones, followed by a finite-order obstruction.
- **A24** Exact word balls on the line and comparison of budgets under a change of generators.
- **A25** Metric intervals and quantified failure of uniform thinness in a grid.
- **A26** The projective action of two elementary determinant-one matrices and the integral obstruction to subtracting a mean.

The manuscripts need additional chapters, full editorial review and the exact target pagination before release. The source CSV remains at Git blob `e920a45c4217540053ef806fd96a5456557332da`.
