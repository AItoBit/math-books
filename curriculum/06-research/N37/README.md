# N37 · Pointwise Convergence and Time-Frequency Analysis

[PDF](N37.pdf) · [EPUB](N37.epub) · [Verso source](N37.lean) · [HTML](N37.html) · [Proof index](proofs.md)

English research study draft with 20 chapters, 26 checked declarations and 22 PDF pages. The catalogue target is 400 pages. The draft covers finite cyclic Fourier limits, linearity and the translation formula. Euclidean time-frequency analysis and a broader exercise set remain pending.

## Rebuild

With the pinned Lean toolchain, Python 3, Pandoc, WeasyPrint and Poppler installed, run the following from the repository root.

```sh
lake update
lake exe cache get
cp MathBooks/Research/N37.lean curriculum/06-research/N37/N37.lean
lake env python3 curriculum/06-research/N37/publish.py
``` The script checks the source and its axiom dependencies and regenerates the reading formats and checksums. The canonical manuscript is `MathBooks/Research/N37.lean`.

## Checkpoint scope

Chapter 18 proves the Fourier transform of a translation using the negative character convention. Chapter 19 applies the product limit law to the resulting phase. These statements concern a fixed finite cyclic group. Euclidean windowed transforms and general pointwise convergence remain to be developed.
