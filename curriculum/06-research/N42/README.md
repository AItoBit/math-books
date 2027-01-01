# N42 · Smooth Ergodic Theory and Rigidity

[PDF](N42.pdf) · [EPUB](N42.epub) · [Verso source](N42.lean) · [HTML](N42.html) · [Proof index](proofs.md)

English research study draft with 10 chapters, 14 checked declarations and 12 PDF pages. The study establishes orbit-sum identities, telescoping coboundaries and a uniform bound. Measure-theoretic convergence and rigidity remain open. The catalogue target is 400 pages. Independent review remains open.

## Rebuild

With the pinned Lean toolchain, Python 3, Pandoc, WeasyPrint and Poppler installed, run `lake update`, `lake exe cache get`, then `lake env python3 curriculum/06-research/N42/publish.py` from the repository root. The script checks the source and its axiom dependencies and regenerates the reading formats and checksums. The canonical manuscript is `MathBooks/Research/N42.lean`.
