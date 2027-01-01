# G30 · Lattices and Rigidity

[PDF](G30.pdf) · [EPUB](G30.epub) · [Verso source](G30.lean) · [HTML](G30.html) · [Proof index](proofs.md)

English research study draft with 14 chapters, 14 checked declarations and 16 PDF pages. The catalogue target is 450 pages. The new chapters prove covolume ratio composition, multiplicativity of relative index, and equality and strict inequality consequences. Group rigidity remains pending.

## Rebuild

With the pinned Lean toolchain, Python 3, Pandoc, WeasyPrint and Poppler installed, run `lake update`, `lake exe cache get`, then `lake env python3 curriculum/06-research/G30/publish.py` from the repository root. The script checks the source and its axiom dependencies and regenerates the reading formats and checksums. The canonical manuscript is `MathBooks/Research/G30.lean`.
