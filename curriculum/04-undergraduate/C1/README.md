# C1 · Numerical Analysis

Year 2. The curriculum targets 400 print pages. Prerequisites: N2 A2.

Existing edition: **Numerical Analysis**, 70 PDF pages.

- [PDF](Numerical.pdf)
- [Lean 4 source](Numerical.lean)
- [Verso](https://aitobit.github.io/math-books/MathBooks/Numerical/)
- [EPUB](https://aitobit.github.io/math-books/read/numerical/Numerical.epub)

The PDF and Lean files are snapshots of [the repository edition](../../../Year%203/Semester%202/Numerical.pdf). The Verso and EPUB links point to the public edition maintained by the site build.

## December 2026 study edition

**Numerical Analysis · Algorithms and Certificates** develops twelve chapters and 24 solved exercises in English. Its 22 print pages and Verso text come from the same literate Lean module. Lean 4.36.0 checks 47 theorem declarations, including every exercise solution. The axiom audit allows only the standard foundational axioms.

The study edition covers rounding, nonlinear equations, interpolation, uniform approximation, Fourier recombination, differentiation and quadrature, direct and iterative solves, eigenvalue iterations, one-step methods, multistep recurrences and stiffness. The formal scope includes the models and estimates stated in the book. Further work includes a full floating-point format, general interpolation convergence, FFT complexity, general smooth quadrature error, and the general Dahlquist theorems.

- [PDF](NumericalError.pdf)
- [EPUB](NumericalError.epub)
- [Verso](https://aitobit.github.io/math-books/MathBooks/NumericalError/)
- [Lean 4 source](../../../MathBooks/NumericalError.lean)

From the repository root, compile with `lake build MathBooks.NumericalError`. Rebuild both downloads with `python tools/undergraduate_print.py MathBooks/NumericalError.lean curriculum/04-undergraduate/C1/NumericalError` after installing Pandoc, WeasyPrint, and DejaVu fonts.
