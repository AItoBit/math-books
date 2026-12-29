# C27 · Uncertainty Quantification

**Propagation, sensitivity and posterior error**

[PDF](C27.pdf) · [EPUB](C27.epub) · [Standalone HTML](C27.html) · [Verso source](C27.lean) · [Proof index](proofs.md) · [Axiom audit](axioms.txt) · [Checksums](edition.json)

English research draft with 11 chapters, 35 PDF pages against a target of 400, and 54 checked theorems and lemmas. Prerequisites in the curriculum are C10, C13.

A surrogate solver may be accurate on average and unreliable for the particular quantity driving a decision. This volume tracks where an error enters a calculation and which numerical summaries survive its propagation.

The Lean declarations specify the scope of verification. The surrounding interpretations and reading questions have no separate machine verification. The manuscript is shorter than the planned full course and awaits independent review.

## Contents

- [00 · Opening problem](C27.pdf#page=3)
- [01 · An uncertain input and a deterministic calculation](C27.pdf#page=3)
- [02 · Variance, prediction and the range of a response](C27.pdf#page=7)
- [03 · Thresholds turn small errors into large changes](C27.pdf#page=10)
- [04 · Certifying a forward solver](C27.pdf#page=12)
- [05 · Dual correction and a quantity of interest](C27.pdf#page=15)
- [06 · Sensitivity through conditional variance](C27.pdf#page=18)
- [07 · Designing dependence to lower variance](C27.pdf#page=20)
- [08 · What Monte Carlo averaging proves](C27.pdf#page=23)
- [09 · A hierarchy of meshes and its work budget](C27.pdf#page=26)
- [10 · Conditioning a finite model on observations](C27.pdf#page=29)
- [11 · Stable and unstable Bayesian updates](C27.pdf#page=32)

## Verification

Run `lake env lean curriculum/06-research/C27/C27.lean` at the repository root. To render all formats and regenerate the dependency report, see the [build script](../../../tools/research_finite.py) and run `python tools/research_finite.py C27`.
