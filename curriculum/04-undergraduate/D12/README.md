# D12 · Algorithms

Year 2. Prerequisite P1. The curriculum target is 450 pages.

## December 2026 study draft

Eight print pages cover insertion sort, binary search and potential-based
amortized bounds. The source proves sortedness and permutation, the search
specification and the telescoping bound. These are selected topics from the
planned volume. The proofs use Lean 4.36.0 and Std.

- [PDF](AlgorithmsStudy.pdf)
- [EPUB](https://aitobit.github.io/math-books/previews/D12/AlgorithmsStudy.epub)
- [Verso](https://aitobit.github.io/math-books/MathBooks/AlgorithmsStudy/)
- [Lean 4 source](../../../MathBooks/AlgorithmsStudy.lean)

From the repository root, run `lake env lean MathBooks/AlgorithmsStudy.lean`.
Rebuild the downloads with `python tools/undergraduate_print.py MathBooks/AlgorithmsStudy.lean curriculum/04-undergraduate/D12/AlgorithmsStudy` after installing Pandoc, WeasyPrint and DejaVu fonts.

Topic reference: Duc-Tam Nguyen, *Math 3.0, Volume D12: Algorithms*,
version 0.1.89 (2026), CC BY-NC-SA 4.0. The draft uses newly written
exposition, implementations and proofs and is distributed under CC BY-NC-SA 4.0.
