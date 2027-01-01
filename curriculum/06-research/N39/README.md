# N39 · Rational Approximation

[PDF](N39.pdf) · [EPUB](N39.epub) · [Verso source](N39.lean) · [HTML](N39.html) · [Proof index](proofs.md)

English research study draft with 20 chapters, 28 checked declarations and 22 PDF pages. The manuscript develops continued-fraction determinants, spacing and mediants, and applies Mathlib's quantitative Dirichlet and irrationality results. The catalogue target is 350 pages. Independent review remains open.

## Rebuild

With the pinned Lean toolchain, Python 3, Pandoc, WeasyPrint and Poppler installed, run the following from the repository root.

```sh
lake update
lake exe cache get
cp MathBooks/Research/N39.lean curriculum/06-research/N39/N39.lean
lake env python3 curriculum/06-research/N39/publish.py
``` The script checks the source and its axiom dependencies and regenerates the reading formats and checksums. The canonical manuscript is `MathBooks/Research/N39.lean`.

## Checkpoint scope

Chapters 17–18 derive the determinant identities at the mediant and the distance to the left endpoint. Continued-fraction convergence remains pending.
