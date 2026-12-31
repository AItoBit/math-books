# D24 · Circuit and Proof Complexity

[PDF](D24.pdf) · [EPUB](D24.epub) · [HTML](D24.html) · [Verso source](D24.lean) · [Proof index](proofs.md)

This 2026 study draft contains eight chapters on Boolean formulas, straight-line circuits, clauses, tree resolution and truth-table enumeration. It is an initial part of the 400-page research volume. The general theory of circuit lower bounds, complexity classes and stronger proof systems remains to be written and formalized.

The Lean source uses the standard library with Lean 4.36.0, matching the repository toolchain. The [axiom report](axioms.txt) records the dependencies of each checked theorem. The circuit interpreter uses false as the default for an invalid wire, so its general results do not assert well-formedness.

## Rebuild

Edit the canonical manuscript at `MathBooks/Research/D24.lean`, then copy it to this directory as `D24.lean`. With Lean 4.36.0, Python 3, Pandoc 3.1 or later, WeasyPrint and Poppler installed, run `python3 publish.py` here. The script compiles the source, checks theorem axioms, and regenerates the reading formats and edition manifest. Copy the updated source back to the canonical location if editing this directory directly.

The repository's normal Pages build reads this edition from the research catalogue. The standalone HTML embeds its stylesheet. The proof index points to the exact source lines. Independent mathematical and editorial review remains open.
