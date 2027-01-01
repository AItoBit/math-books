# N42 · Smooth Ergodic Theory and Rigidity

[PDF](N42.pdf) · [EPUB](N42.epub) · [Verso source](N42.lean) · [HTML](N42.html) · [Proof index](proofs.md)

English research study draft with 17 chapters, 22 checked declarations and 19 PDF pages. The catalogue target is 400 pages. Bounded coboundary stability and periodic averages are developed. Smooth rigidity remains pending.

## Rebuild

With the pinned Lean toolchain, Python 3, Pandoc, WeasyPrint and Poppler installed, run the following from the repository root.

```sh
lake update
lake exe cache get
cp MathBooks/Research/N42.lean curriculum/06-research/N42/N42.lean
lake env python3 curriculum/06-research/N42/publish.py
``` The script checks the source and its axiom dependencies and regenerates the reading formats and checksums. The canonical manuscript is `MathBooks/Research/N42.lean`.

## Checkpoint scope

Chapter 17 proves that bounded coboundary corrections have vanishing average differences. Smooth rigidity remains open.
