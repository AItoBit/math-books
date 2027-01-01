# D24 · Circuit and Proof Complexity

[PDF](D24.pdf) · [EPUB](D24.epub) · [HTML](D24.html) · [Verso source](D24.lean) · [Proof index](proofs.md)

This 2026 study draft contains fourteen chapters on Boolean formulas, valid straight-line circuits, resolution trees, truth-table search, CNF translation and the parity lower bound for adaptive decision trees. The target is 400 pages. General circuit lower bounds, complexity classes and stronger proof systems remain to be developed.

The source contains 56 named theorems. The [recorded axiom report](axioms.txt) covers the original 29 declarations. The [CI audit](check.py) compiles and checks the axioms of every named theorem, including the new chapters. The parity bound concerns decision-tree depth, and the CNF translation can have exponential size.

## Rebuild

Edit the canonical manuscript at `MathBooks/Research/D24.lean`, then copy it to this directory as `D24.lean`. With Lean 4.36.0, Python 3, Pandoc, WeasyPrint and Poppler installed, run `python3 publish.py` here to regenerate the reading formats, full axiom report and edition manifest. The PDF uses the DejaVu Sans Mono font and its [license](DejaVu-COPYRIGHT.txt).

The repository Pages build reads this edition from the research catalogue. The proof index points to exact source lines. Independent mathematical and editorial review remains open.
