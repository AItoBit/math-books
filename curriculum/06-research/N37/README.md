# N37 · Pointwise Convergence and Time-Frequency Analysis

[PDF](N37.pdf) · [EPUB](N37.epub) · [Verso source](N37.lean) · [HTML](N37.html) · [Proof index](proofs.md)

English research study draft with 25 chapters, 32 checked declarations and 28 PDF pages. The catalogue target is 400 pages. The new chapters develop the finite short-time Fourier transform and its linearity and modulation laws. Broader theory and exercises remain pending.

## Rebuild

With the pinned Lean toolchain, Python 3, Pandoc, WeasyPrint and Poppler installed, run `lake update`, `lake exe cache get`, then `lake env python3 curriculum/06-research/N37/publish.py` from the repository root. The script checks the source and its axiom dependencies and regenerates the reading formats and checksums. The canonical manuscript is `MathBooks/Research/N37.lean`.
