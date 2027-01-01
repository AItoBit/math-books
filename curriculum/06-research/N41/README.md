# N41 · Holomorphic Dynamics

[PDF](N41.pdf) · [EPUB](N41.epub) · [Verso source](N41.lean) · [HTML](N41.html) · [Proof index](proofs.md)

English research study draft with 19 chapters, 27 checked declarations and 21 PDF pages. The catalogue target is 400 pages. Orbit composition, delayed escape and periodic returns are developed. Global holomorphic dynamics remains pending. The checkpoint includes the periodic remainder identity.

## Rebuild

With the pinned Lean toolchain, Python 3, Pandoc, WeasyPrint and Poppler installed, run `lake update`, `lake exe cache get`, then `lake env python3 curriculum/06-research/N41/publish.py` from the repository root. The script checks the source and its axiom dependencies and regenerates the reading formats and checksums. The canonical manuscript is `MathBooks/Research/N41.lean`.

## Checkpoint scope

Chapters 18–19 establish periodic offsets and reduction of orbit times to remainders. Global holomorphic dynamics remains open.
