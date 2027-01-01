# N39 · Rational Approximation

[PDF](N39.pdf) · [EPUB](N39.epub) · [Verso source](N39.lean) · [HTML](N39.html) · [Proof index](proofs.md)

English research study draft with 27 chapters, 40 checked declarations and 30 PDF pages. The catalogue target is 350 pages. The chapters now cover recurrence blocks, mediant subdivision, weighted combinations, weighted averages, certified error transfer and checkpointed continued-fraction blocks. Infinite continued fractions and metric theory remain open.

## Rebuild

With the pinned Lean toolchain, Python 3, Pandoc, WeasyPrint and Poppler installed, run `lake exe cache get`, then `lake env python3 curriculum/06-research/N39/publish.py` from the repository root. The script checks the source and its axiom dependencies and regenerates the reading formats and checksums. The canonical manuscript is `MathBooks/Research/N39.lean`.
