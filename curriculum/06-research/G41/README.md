# G41 · Comparison Geometry

[PDF](G41.pdf) · [EPUB](G41.epub) · [Verso source](G41.lean) · [HTML](G41.html) · [Proof index](proofs.md)

English research study draft with 16 chapters, 30 checked declarations and 18 PDF pages. A study draft on scalar Jacobi equations, Wronskians and interval comparison. The catalogue target is 450 pages. Independent review remains open.

## Rebuild

Use the repository's pinned Lean toolchain and install Python 3, Pandoc, WeasyPrint and Poppler. From the repository root, prepare the dependencies and run the publisher.

```sh
lake update
lake exe cache get
lake env python3 curriculum/06-research/G41/publish.py
```

The publisher checks the manuscript and its axiom dependencies, then regenerates the reading formats and checksums. The canonical manuscript is `MathBooks/Research/G41.lean`.
