# C4 · Optimization

Year 3. The curriculum targets 450 print pages. Prerequisites: N2 N3 A2.

Related material: **Linear Optimization**, 55 PDF pages.

- [PDF](LinearOptimization.pdf)
- [Lean 4 source](LinearOptimization.lean)
- [Verso](https://aitobit.github.io/math-books/MathBooks/LinearOptimization/)
- [EPUB](https://aitobit.github.io/math-books/read/linear-optimization/LinearOptimization.epub)

The PDF and Lean files are snapshots of [the repository edition](../../../Year%202/Semester%202/LinearOptimization.pdf). The Verso and EPUB links point to the public edition maintained by the site build.

## December 2026 study edition

**Optimization · Models, Algorithms, and Certificates.** Original English edition with 12 chapters, 24 solved exercises, and 36 checked theorems in 12 print pages. It covers convexity, dual bounds, descent, interior-point models, proximal maps, and stochastic perturbations through the models and estimates stated in the book. The further-study notes identify general results outside the formal scope.

- [PDF](ConvexOptimization.pdf)
- [EPUB](ConvexOptimization.epub)
- [Verso](https://aitobit.github.io/math-books/MathBooks/ConvexOptimization/)
- [Lean 4 source](../../../MathBooks/ConvexOptimization.lean)

From the repository root, verify with `lake build MathBooks.ConvexOptimization`. Rebuild both downloads with `python tools/undergraduate_print.py MathBooks/ConvexOptimization.lean curriculum/04-undergraduate/C4/ConvexOptimization` after installing Pandoc, WeasyPrint, and DejaVu fonts.
