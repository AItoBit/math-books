# N38 · Painlevé Equations and Riemann-Hilbert Problems

[PDF](N38.pdf) · [EPUB](N38.epub) · [Verso source](N38.lean) · [HTML](N38.html) · [Proof index](proofs.md)

English research study draft with 22 chapters, 27 checked declarations and 24 PDF pages. The catalogue target is 400 pages. Reflection now covers both derivatives of the rational solution. The boundary calculations include subtraction of scalar jumps. General isomonodromy remains open.

## Rebuild

With the pinned Lean toolchain, Python 3, Pandoc, WeasyPrint and Poppler installed, run `lake exe cache get`, then `lake env python3 curriculum/06-research/N38/publish.py` from the repository root. The script checks the source and its axiom dependencies and regenerates the reading formats and checksums. The canonical manuscript is `MathBooks/Research/N38.lean`.
