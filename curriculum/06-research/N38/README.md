# N38 · Painlevé Equations and Riemann-Hilbert Problems

[PDF](N38.pdf) · [EPUB](N38.epub) · [Verso source](N38.lean) · [HTML](N38.html) · [Proof index](proofs.md)

English research study draft with 19 chapters, 24 checked declarations and 21 PDF pages. The catalogue target is 400 pages. The draft includes jump superposition, uniqueness with fixed outside values and vector-field symmetry and reflected acceleration. General analytic Riemann–Hilbert theory remains pending.

## Rebuild

With the pinned Lean toolchain, Python 3, Pandoc, WeasyPrint and Poppler installed, run `lake update`, `lake exe cache get`, then `lake env python3 curriculum/06-research/N38/publish.py` from the repository root. The script checks the source and its axiom dependencies and regenerates the reading formats and checksums. The canonical manuscript is `MathBooks/Research/N38.lean`.

## Checkpoint scope

Chapter 18 verifies the odd symmetry of the acceleration polynomial. Chapter 19 applies it to the rational candidate at parameter minus one. The analytic solution theory remains open.
