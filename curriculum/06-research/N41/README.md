# N41 · Holomorphic Dynamics

[PDF](N41.pdf) · [EPUB](N41.epub) · [Verso source](N41.lean) · [HTML](N41.html) · [Proof index](proofs.md)

English research study draft with 21 chapters, 29 checked declarations and 23 PDF pages. The catalogue target is 400 pages. The draft proves divergence of the critical orbit for parameters of modulus above three, along with periodic reductions. Global Julia set theory remains open.

## Rebuild

With the pinned Lean toolchain, Python 3, Pandoc, WeasyPrint and Poppler installed, run `lake exe cache get`, then `lake env python3 curriculum/06-research/N41/publish.py` from the repository root. The script checks the source and its axiom dependencies and regenerates the reading formats and checksums. The canonical manuscript is `MathBooks/Research/N41.lean`.
