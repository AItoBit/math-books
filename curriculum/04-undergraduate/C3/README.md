# C3 · Numerical Linear Algebra

Year 3. The curriculum targets 400 print pages. Prerequisites: C1.

Existing edition: **Numerical Linear Algebra**, 20 PDF pages.

- [PDF](NumericalLinearAlgebra.pdf)
- [Lean 4 source](NumericalLinearAlgebra.lean)
- [Verso](https://aitobit.github.io/math-books/MathBooks/NumericalLinearAlgebra/)
- [EPUB](https://aitobit.github.io/math-books/read/numerical-linear-algebra/NumericalLinearAlgebra.epub)

The PDF and Lean files are snapshots of [the repository edition](../../../Year%202/Semester%202/NumericalLinearAlgebra.pdf). The Verso and EPUB links point to the public edition maintained by the site build.

## December 2026 study edition

**Numerical Linear Algebra · Computation and Error Certificates.** Original English edition with 13 chapters, 26 solved exercises, and 39 checked theorems in 16 print pages. It covers conditioning, residuals, factorizations, singular directions, eigenvalues, sparse systems, and iterative methods through the models and estimates stated in the book. The further-study notes identify general results outside the formal scope.

- [PDF](NumericalLinearAlgebraCertificates.pdf)
- [EPUB](NumericalLinearAlgebraCertificates.epub)
- [Verso](https://aitobit.github.io/math-books/MathBooks/NumericalLinearAlgebraCertificates/)
- [Lean 4 source](../../../MathBooks/NumericalLinearAlgebraCertificates.lean)

From the repository root, verify with `lake build MathBooks.NumericalLinearAlgebraCertificates`. Rebuild both downloads with `python tools/undergraduate_print.py MathBooks/NumericalLinearAlgebraCertificates.lean curriculum/04-undergraduate/C3/NumericalLinearAlgebraCertificates` after installing Pandoc, WeasyPrint, and DejaVu fonts.
