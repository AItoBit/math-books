# Linear Systems in Lean

[Study reader](https://aitobit.github.io/math-books/read/linear-systems/) · [Verso](https://aitobit.github.io/math-books/MathBooks/LinearSystems/) · [Lean](../../MathBooks/LinearSystems.lean) · [PDF](https://aitobit.github.io/math-books/read/linear-systems/LinearSystems.pdf) · [EPUB](https://aitobit.github.io/math-books/read/linear-systems/LinearSystems.epub)

This is an independent English proof companion with selected material from all 26 chapters. Reference numbers follow George J. Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*, Pella Press, 2027, [DOI 10.5281/zenodo.23087184](https://doi.org/10.5281/zenodo.23087184). Use the [author’s PDF](https://georgejpappas.org/book/Pappas-LinearSystemsTheory-2027.pdf) for the full statements and exposition. The original book carries the [CC BY-NC-ND 4.0 license](https://creativecommons.org/licenses/by-nc-nd/4.0/). Its pages, figures and prose are not bundled here.

## How to read the index

[pages.csv](pages.csv) locates the 703 PDF sheets, including front matter, part dividers and end matter. The printed numbering starts on PDF sheet 17. [targets.csv](targets.csv) records the first page of each detected numbered heading. The initial inventory was obtained from the text layer and checked for gaps in each exercise sequence. Unnumbered arguments and parts of multi-part problems are outside the counts.

Each row with a declaration names an entry point in the Lean module. The reader links directly to the corresponding source line.

| Status | Meaning |
| --- | --- |
| solution | Worked answer for a numbered exercise, including a refutation when the unrestricted claim fails. |
| linked | A result, problem or example with a corresponding formal argument. |
| partial | Selected parts or an intermediate result. |
| pending | No claim of separate coverage yet. |

The distinction is important. For example, the formal calculation for Exercise 24.1 works with the supplied second moments. A derivation from measurable random variables would still be needed to close the probabilistic part. The algebra for Exercises 13.1 and 14.1 uses the rank criteria as background. The proofs of the continuous-time criteria are separate obligations.

The first three chapters now have a worked solution for each of their 45 numbered end exercises. This count excludes inline problems and separate theory statements. The PDF includes bookmarks for the sections and a linked exercise index at the back. The Lean source is the record of the precise hypotheses and conclusions.

## Points to check alongside the reference

- In 1.2 the singular family changes behavior between sizes zero, one and two.
- In 1.13 the integral formula uses a positive index. The extension to index zero has no effect on convergence.
- In 2.9 the exact induced gains are given by upper bounds with equality witnesses. Exercise 2.10 also checks the supremum over the closed unit ball.
- The positive horizon in 2.8(a) matters. The empty record cannot separate any states.
- The trace argument in 2.14(c) assumes positive matrix size.
- In 3.12 the control vector is in reverse chronological order. In 3.15 the nonzero regressor is the vector of current output samples.
- In 17.2(d) the unrestricted proportional-gain assertion fails at a gain of negative three quarters. The damping ratio doubles from one tenth to one fifth. The upper bound holds for nonnegative gains.
- In 21.1 clearing the feedback denominator requires it to be nonzero. The positive branch satisfies this condition automatically.

## Reproduce the checks

Use the repository root, the pinned Lean 4.36.0 toolchain, Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and Verso revision `6674cf83c82a2c260bf5827d44e58f26568f7cbe`.

```sh
lake exe cache get $(awk '/^import Mathlib\./ {print $2}' MathBooks/LinearSystems.lean)
lake build MathBooks.LinearSystems
python3 editions/linear-systems/check.py
python3 tools/linear_systems.py
```

The focused build checks the declarations, inspects axiom dependencies, reconciles each name against the index, and compares the EPUB code with the Lean source. The preview is written under `.lake/linear-systems-preview/read/linear-systems/`. The full site build uses `python3 tools/build.py` and runs the repository's Verso renderer. Compilation checks the mathematical statements in the code. The semantic match to the printed question also requires reading the corresponding statements and conventions.
