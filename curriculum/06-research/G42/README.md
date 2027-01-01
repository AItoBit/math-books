# G42 · Asymptotic Convex Geometry

[PDF](G42.pdf) · [EPUB](G42.epub) · [Verso source](G42.lean) · [HTML](G42.html) · [Proof index](proofs.md)

English research study draft with 20 chapters, 38 checked declarations and 22 PDF pages. A study draft on ellipsoids, isotropic moments and dimension bounds. The catalogue target is 400 pages. Independent review remains open.

## Rebuild

Use the repository's pinned Lean toolchain and install Python 3, Pandoc, WeasyPrint and Poppler. From the repository root, prepare the dependencies and run the publisher.

```sh
lake update
lake exe cache get
lake env python3 curriculum/06-research/G42/publish.py
```

The publisher checks the manuscript and its axiom dependencies, then regenerates the reading formats and checksums. The canonical manuscript is `MathBooks/Research/G42.lean`.
