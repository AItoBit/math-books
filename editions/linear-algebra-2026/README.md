# Linear algebra through checked problems

**Status: selective study companion.** This edition has 35 theorems
and one noncomputable basis construction, organized around the 14
subjects of A1 with an additional worked-problems section. It does
not formalize the entire 629-page source volume.

- [Online reading copy](index.html)
- [PDF](LinearAlgebraStudy2026.pdf)
- [EPUB](LinearAlgebraStudy2026.epub)
- [Literate Lean source for Verso](../../MathBooks/LinearAlgebraStudy2026.lean)
- [Axiom audit](Audit.lean)
- [Existing linear algebra course](../../MathBooks/LinearAlgebra.lean)

The existing course remains intact. This companion adds a selection of
new exercises and checked statements, including rank-nullity, projection,
a spectral basis, and singular-value facts. The advanced results use
Mathlib's proofs. Full statement and exercise correspondence with A1
remains outstanding.

From the repository root run

    lake build MathBooks.LinearAlgebraStudy2026
    lake env lean editions/linear-algebra-2026/Audit.lean
    python3 editions/linear-algebra-2026/render.py

Rendering requires Pandoc and WeasyPrint. The website's Verso build
reads the same literate Lean source.

## Attribution

Adapted in subject and scope from Duc-Tam Nguyen, *Math 3.0, Volume A1:
Linear Algebra*, version 0.1.93 (2026-12-31). The original is licensed
CC BY-NC-SA 4.0. This newly written companion is offered under
[CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/).
Text, organization and problems have been revised. No independent
peer review is claimed.
