# X8 · Homogeneous Dynamics

[PDF](X8.pdf) · [EPUB](X8.epub) · [Verso source](X8.lean) · [HTML](X8.html) · [Proof index](proofs.md)

English research study draft with 11 chapters, 16 checked declarations and 13 PDF pages. The study constructs right translations of a coset space, proves a return criterion for their iterates and establishes closure under products and inverses. Invariant measures remain open. The catalogue target is 400 pages. Independent review remains open.

## Rebuild

With the pinned Lean toolchain, Python 3, Pandoc, WeasyPrint and Poppler installed, run `lake update`, `lake exe cache get`, then `lake env python3 curriculum/06-research/X8/publish.py` from the repository root. The script checks the source and its axiom dependencies and regenerates the reading formats and checksums. The canonical manuscript is `MathBooks/Research/X8.lean`.
