# N42 · Smooth Ergodic Theory and Rigidity

[PDF](N42.pdf) · [EPUB](N42.epub) · [Verso source](N42.lean) · [HTML](N42.html) · [Proof index](proofs.md)

English research study draft with 20 chapters, 27 checked declarations and 22 PDF pages. The catalogue target is 400 pages. Bounded coboundary stability, periodic block averages, and changes of starting point are developed. Smooth rigidity remains pending.

## Rebuild

With the pinned Lean toolchain, Python 3, Pandoc, WeasyPrint and Poppler installed, run `lake update`, `lake exe cache get`, then `lake env python3 curriculum/06-research/N42/publish.py` from the repository root. The script checks the source and its axiom dependencies and regenerates the reading formats and checksums. The canonical manuscript is `MathBooks/Research/N42.lean`.
