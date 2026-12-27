# Discrete Mathematics with Lean 4

Second edition · Year 1, Semester 1 · December 2026

[Read the course](https://aitobit.github.io/math-books/read/discrete/) · [Verso](https://aitobit.github.io/math-books/MathBooks/Discrete/) · [Print edition](../Discrete_Mathematics_with_Lean_4.pdf) · [EPUB](https://aitobit.github.io/math-books/read/discrete/Discrete.epub) · [Lean project](https://aitobit.github.io/math-books/verification/Discrete/Discrete.zip) · [Proof index](https://aitobit.github.io/math-books/verification/Discrete/)

## Study

Start at 1.1 with the two ways of passing a pair of assumptions. In each lesson read the statement, try a proof and compare it with the English argument. Open the Lean block to see the proof term or tactics. Try the two exercises with their hints before opening the solutions. The print edition links each exercise heading to the solutions and the solution paragraphs back to the questions.

There are 13 core chapters, three mathematical appendices collected in Chapter 14, and six extensions in Chapter 15. The last chapter download includes Chapters 4, 5, 8, 13 and 14 for its prerequisites. Each chapter file can be checked on its own with Lean 4.36.0 and Std.

The edition contains 94 lessons, 188 solved exercises, 25 tables, 24 diagrams in print and 399 named proofs. The workshops include both inverse maps for separator words, exact generation of tilings, feasible joint probabilities and the order on components. The Euler counting argument is conditional on the stated moves. The parent-chain argument checks termination. Minimum-cost tree comparisons are for a triangle.

To explore the link between counting and recurrences, open [Section 8.1](https://aitobit.github.io/math-books/read/discrete/8/#lesson-8.1) and then [Section E.3](https://aitobit.github.io/math-books/read/discrete/15/#lesson-E.3). The [Chapter 15 Lean download](https://aitobit.github.io/math-books/read/discrete/15/Chapter.lean) contains both the tiling count and the proof of its Fibonacci formula.

## Check the standalone project

Extract the ZIP, open its Discrete directory and run

```sh
lake build
lake env lean Audit.lean
lake env leanchecker -v Discrete
```

The audit prints every type and axiom dependency. Kernel replay checks the compiled module. The verification report identifies the source line and the page on which each declaration starts. A proof applies to its formal statement under its stated assumptions.

## Maintain the edition

The [literate source](../../../MathBooks/Discrete.lean) contains the text and all Lean declarations. Each lesson has its own namespace. Figure captions and tabular data are in [figures.json](figures.json). The print renderer also draws the diagrams as SVG for web and EPUB publication.

To change the text or figures, run these commands from the repository root with ReportLab 4.4.9 and the font directory described in [print_year4.py](../../../tools/print_year4.py).

```sh
python3 tools/print_discrete.py /path/to/print-fonts
python3 tools/check_discrete.py
python3 tools/catalog.py
python3 tools/build.py
```

The print step recalculates internal PDF destinations, refreshes the [page map](edition.json) and writes the new page links into the source. Review the generated report in `.lake/build/discrete-verification.json` before committing. The normal publication build publishes the [source and artifact checksums](https://aitobit.github.io/math-books/verification/Discrete/verification.json), builds the standalone project and checks its declarations again. It uses the committed PDF and SVGs and does not require the print fonts.
