# T12 · Galois Representations

[PDF](T12.pdf) · [EPUB](T12.epub) · [Verso source](T12.lean) · [HTML](T12.html) · [Proof index](proofs.md)

English research study draft with 10 chapters, 11 checked declarations and 12 PDF pages. The catalogue target is 450 pages. Equality of representation operators is characterized by kernel cosets. Arithmetic continuity and ramification remain pending.

## Rebuild

With the pinned Lean toolchain, Python 3, Pandoc, WeasyPrint and Poppler installed, run `lake update`, `lake exe cache get`, then `lake env python3 curriculum/06-research/T12/publish.py` from the repository root. The script checks the source and its axiom dependencies and regenerates the reading formats and checksums. The canonical manuscript is `MathBooks/Research/T12.lean`.
