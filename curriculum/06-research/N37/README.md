# N37 · Pointwise Convergence and Time-Frequency Analysis

[PDF](N37.pdf) · [EPUB](N37.epub) · [Verso source](N37.lean) · [HTML](N37.html) · [Proof index](proofs.md)

English research study draft with 24 chapters, 31 checked declarations and 26 PDF pages. Cyclic short-time Fourier transforms, modulation and convergence are developed. The catalogue target is 400 pages. Euclidean windowed estimates remain pending.

## Rebuild

With the pinned Lean toolchain, Python 3, Pandoc, WeasyPrint and Poppler installed, run `lake update`, `lake exe cache get`, then `lake env python3 curriculum/06-research/N37/publish.py` from the repository root. The script checks the source and its axiom dependencies and regenerates the reading formats and checksums. The canonical manuscript is `MathBooks/Research/N37.lean`.

## Windowed transform checkpoint

Chapters 22–23 define the cyclic short-time Fourier transform and prove modulation covariance, signal linearity and convergence for a fixed window. The general Euclidean theory remains pending.
