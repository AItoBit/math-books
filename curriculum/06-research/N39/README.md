# N39 · Rational Approximation

[PDF](N39.pdf) · [EPUB](N39.epub) · [Verso source](N39.lean) · [HTML](N39.html) · [Proof index](proofs.md)

English research study draft with 17 chapters, 25 checked declarations and 19 PDF pages. The manuscript develops continued-fraction determinants, spacing and mediants, and applies Mathlib's quantitative Dirichlet and irrationality results. The catalogue target is 350 pages. New sections prove concatenation, mediant weighting and denominator spacing bounds. Infinite continued-fraction convergence and independent review remain open.

## Rebuild

With the pinned Lean toolchain, Python 3, Pandoc, WeasyPrint and Poppler installed, run `lake update`, `lake exe cache get`, then `lake env python3 curriculum/06-research/N39/publish.py` from the repository root. The script checks the source and its axiom dependencies and regenerates the reading formats and checksums. The canonical manuscript is `MathBooks/Research/N39.lean`.
