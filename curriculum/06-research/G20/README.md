# G20 · Geometric Flows

[PDF](G20.pdf) · [EPUB](G20.epub) · [Verso source](G20.lean) · [HTML](G20.html) · [Proof index](proofs.md)

English research study draft with 22 chapters, 44 checked declarations and 25 PDF pages. A study draft on round scale evolution and an exact two-point heat solution. The catalogue target is 450 pages. Independent review remains open.

## Rebuild

Use the repository's pinned Lean toolchain and install Python 3, Pandoc, WeasyPrint and Poppler. From the repository root, prepare the dependencies and run the publisher.

```sh
lake update
lake exe cache get
lake env python3 curriculum/06-research/G20/publish.py
```

The publisher checks the manuscript and its axiom dependencies, then regenerates the reading formats and checksums. The canonical manuscript is `MathBooks/Research/G20.lean`.
