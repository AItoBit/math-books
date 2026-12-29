# P18 · Distribution-Free Inference

**Ranks, randomization and conformal risk**

[PDF](P18.pdf) · [EPUB](P18.epub) · [Standalone HTML](P18.html) · [Verso source](P18.lean) · [Proof index](proofs.md) · [Axiom audit](axioms.txt) · [Checksums](edition.json)

English research draft with 9 chapters, 38 PDF pages against a target of 350, and 43 checked theorems and lemmas. Prerequisites in the curriculum are P7.

The order of a row among its peers can be more useful than its measured value. Start with a counting argument that survives ties. Track exactly which transformations of a finite experiment turn that count into a probability guarantee.

The Lean declarations specify the scope of verification. The surrounding interpretations and reading questions have no separate machine verification. The manuscript is shorter than the planned full course and awaits independent review.

## Contents

- [00 · Opening problem](P18.pdf#page=3)
- [01 · Counting before sampling](P18.pdf#page=3)
- [02 · Relabeling and the cost of ties](P18.pdf#page=7)
- [03 · From arrays to probability laws](P18.pdf#page=10)
- [04 · Inverting a test into a prediction set](P18.pdf#page=14)
- [05 · Randomization over a finite group](P18.pdf#page=18)
- [06 · Measuring the failure of symmetry](P18.pdf#page=21)
- [07 · Weighted tails and a random anchor](P18.pdf#page=24)
- [08 · Controlling a loss beyond miscoverage](P18.pdf#page=28)
- [09 · From a probability guarantee to a deployment audit](P18.pdf#page=32)

## Verification

Run `lake env lean curriculum/06-research/P18/P18.lean` at the repository root. To render all formats and regenerate the dependency report, see the [build script](../../../tools/research_finite.py) and run `python tools/research_finite.py P18`.
