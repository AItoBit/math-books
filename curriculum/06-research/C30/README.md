# C30 · Topological Data Analysis

**Filtrations, connectivity and stability**

[PDF](C30.pdf) · [EPUB](C30.epub) · [Standalone HTML](C30.html) · [Verso source](C30.lean) · [Proof index](proofs.md) · [Axiom audit](axioms.txt) · [Checksums](edition.json)

English research draft with 9 chapters, 39 PDF pages against a target of 400, and 57 checked theorems and lemmas. Prerequisites in the curriculum are G5, C5, P3.

When distances move a little, an edge may enter a graph earlier or later. A single changed edge can merge two large clusters. We follow features through the scale parameter to ask what a perturbation actually preserves.

The Lean declarations specify the scope of verification. The surrounding interpretations and reading questions have no separate machine verification. The manuscript is shorter than the planned full course and awaits independent review.

## Contents

- [00 · Opening problem](C30.pdf#page=3)
- [01 · From distances to a filtration](C30.pdf#page=3)
- [02 · Maps between observations](C30.pdf#page=7)
- [03 · Single linkage as a path relation](C30.pdf#page=9)
- [04 · The persistence object in degree zero](C30.pdf#page=13)
- [05 · Comparing two persistence diagrams of sets](C30.pdf#page=16)
- [06 · Correspondences and interleaving](C30.pdf#page=19)
- [07 · A calculus of matched intervals](C30.pdf#page=22)
- [08 · Landscapes and sampling error](C30.pdf#page=26)
- [09 · Comparing observations without fixing representatives](C30.pdf#page=32)

## Verification

Run `lake env lean curriculum/06-research/C30/C30.lean` at the repository root. To render all formats and regenerate the dependency report, see the [build script](../../../tools/research_finite.py) and run `python tools/research_finite.py C30`.
