# D26 · Fine-Grained Complexity

[PDF](D26.pdf) · [EPUB](D26.epub) · [Verso source](D26.lean) · [HTML](D26.html) · [Proof index](proofs.md)

English research study draft. The 20 chapters develop finite cost models,
Boolean vector searches, assignment enumeration, route relaxation and
logical composition of reductions. The manuscript contains 59 named
theorems, including worked exercises.

The PDF has 22 pages. The catalogue target is 350 pages. General machine
models, full fine-grained reductions, conditional lower bounds and advanced
algorithms remain to be developed. The finite statements do not prove SETH
or the Orthogonal Vectors conjecture. Independent review remains open.

## Rebuild

Use Lean 4.36.0, Python 3, Pandoc 3.1 or later, WeasyPrint and Poppler.
Run `python3 publish.py` from this directory. The script compiles the source,
checks the axioms of every named theorem, and regenerates the reading formats
and checksums. The canonical source is `MathBooks/Research/D26.lean`.
