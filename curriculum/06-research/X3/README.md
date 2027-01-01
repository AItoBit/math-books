# X3 · The Langlands Program

[PDF](X3.pdf) · [EPUB](X3.epub) · [Verso source](X3.lean) · [HTML](X3.html) · [Proof index](proofs.md)

English research study draft with 5 chapters, 7 checked declarations and 7 PDF pages. Representations and intertwining maps The catalogue target is 500 pages. Independent review remains open.

## Rebuild

With the pinned Lean toolchain, Python 3, Pandoc, WeasyPrint and Poppler installed, run `lake update`, `lake exe cache get`, then `lake env python3 curriculum/06-research/X3/publish.py` from the repository root. The script checks the source and its axiom dependencies and regenerates the reading formats and checksums. The canonical manuscript is `MathBooks/Research/X3.lean`.
