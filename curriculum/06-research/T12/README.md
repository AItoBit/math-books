# T12 · Galois Representations

[PDF](T12.pdf) · [EPUB](T12.epub) · [Verso source](T12.lean) · [HTML](T12.html) · [Proof index](proofs.md)

English research study draft with 10 chapters, 11 checked declarations and 6 PDF pages. The catalogue target is 450 pages. The draft covers the natural action, quotient descent and equality of operators modulo the kernel. Arithmetic continuity and ramification remain open.

## Rebuild

With the pinned Lean toolchain, Python 3, Pandoc, WeasyPrint and Poppler installed, run `lake exe cache get`, then `lake env python3 curriculum/06-research/T12/publish.py` from the repository root. The script checks the source and its axiom dependencies and regenerates the reading formats and checksums. The canonical manuscript is `MathBooks/Research/T12.lean`.

## Checkpoint scope

The new sections identify equality of linear operators with membership in a kernel coset. Continuity and ramification remain pending.
