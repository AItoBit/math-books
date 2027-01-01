# N38 · Painlevé Equations and Riemann-Hilbert Problems

[PDF](N38.pdf) · [EPUB](N38.epub) · [Verso source](N38.lean) · [HTML](N38.html) · [Proof index](proofs.md)

English research study draft with 17 chapters, 22 checked declarations and 19 PDF pages. The study verifies a rational Painlevé II solution and an explicit scalar Laurent jump. New sections establish reflection of Painlevé II solutions and subtraction of jump data. General isomonodromy remains open. The catalogue target is 400 pages. Independent review remains open.

## Rebuild

With the pinned Lean toolchain, Python 3, Pandoc, WeasyPrint and Poppler installed, run `lake update`, `lake exe cache get`, then `lake env python3 curriculum/06-research/N38/publish.py` from the repository root. The script checks the source and its axiom dependencies and regenerates the reading formats and checksums. The canonical manuscript is `MathBooks/Research/N38.lean`.

## Next checkpoint

Extend the scalar jump model to a specified contour and prove the analytic conditions needed for uniqueness. The 22 checked declarations include the original zero-data exercise.
