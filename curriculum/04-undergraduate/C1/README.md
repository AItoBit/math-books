# C1 · Numerical Analysis

Year 2. The curriculum targets 400 print pages. Prerequisites: N2 A2.

Existing edition: **Numerical Analysis**, 70 PDF pages.

- [PDF](Numerical.pdf)
- [Lean 4 source](Numerical.lean)
- [Verso](https://aitobit.github.io/math-books/MathBooks/Numerical/)
- [EPUB](https://aitobit.github.io/math-books/read/numerical/Numerical.epub)

The PDF and Lean files are snapshots of [the repository edition](../../../Year%203/Semester%202/Numerical.pdf). The Verso and EPUB links point to the public edition maintained by the site build.

## December 2026 study draft

**Certified error bounds.** Original English companion with 2 print pages and machine-checked proofs. The draft covers selected chapters and exercises.

- [PDF](NumericalError.pdf)
- [EPUB](NumericalError.epub)
- [Verso](https://aitobit.github.io/math-books/MathBooks/NumericalError/)
- [Lean 4 source](../../../MathBooks/NumericalError.lean)

From the repository root, check the source with `lake env lean MathBooks/NumericalError.lean`. Rebuild both downloads with `python tools/undergraduate_print.py MathBooks/NumericalError.lean curriculum/04-undergraduate/C1/NumericalError` after installing Pandoc, WeasyPrint, and DejaVu fonts.
