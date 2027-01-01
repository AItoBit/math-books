# X8 · Homogeneous Dynamics

[PDF](X8.pdf) · [EPUB](X8.epub) · [Verso source](X8.lean) · [HTML](X8.html) · [Proof index](proofs.md)

English research study draft with 17 chapters, 26 checked declarations and 9 PDF pages. The catalogue target is 400 pages. The study covers right cosets, return times, stabilizers, descent and pullback of observables. Invariant measures and ergodic theory remain open.

## Rebuild

With the pinned Lean toolchain, Python 3, Pandoc, WeasyPrint and Poppler installed, run `lake exe cache get`, then `lake env python3 curriculum/06-research/X8/publish.py` from the repository root. The script checks the source and its axiom dependencies and regenerates the reading formats and checksums. The canonical manuscript is `MathBooks/Research/X8.lean`.
