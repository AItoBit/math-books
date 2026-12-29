# P17 · Bayesian Nonparametrics

**Predictive laws, partitions and discovery**

[PDF](P17.pdf) · [EPUB](P17.epub) · [Standalone HTML](P17.html) · [Verso source](P17.lean) · [Proof index](proofs.md) · [Axiom audit](axioms.txt) · [Checksums](edition.json)

English research draft with 11 chapters, 35 PDF pages against a target of 400, and 53 checked theorems and lemmas. Prerequisites in the curriculum are P4, P7.

A naturalist can predict a whole region without predicting every species in it. We ask how that forecast should change under a finer classification, what exchangeability buys, and when a discount changes a prediction many draws ahead.

The Lean declarations specify the scope of verification. The surrounding interpretations and reading questions have no separate machine verification. The manuscript is shorter than the planned full course and awaits independent review.

## Contents

- [00 · Opening problem](P17.pdf#page=3)
- [01 · Counts before densities](P17.pdf#page=3)
- [02 · A sequence of arbitrary length](P17.pdf#page=5)
- [03 · Learning a single event](P17.pdf#page=10)
- [04 · Discovery under a discount](P17.pdf#page=11)
- [05 · Forecasting beyond the next sample](P17.pdf#page=13)
- [06 · A finite view of missing mass](P17.pdf#page=15)
- [07 · Counting the mass hidden by truncation](P17.pdf#page=17)
- [08 · What a finite mixture can certify](P17.pdf#page=20)
- [09 · Posterior uncertainty about the residual](P17.pdf#page=23)
- [10 · The cost of a truncated Bayes action](P17.pdf#page=26)
- [11 · An infinite target with a finite error certificate](P17.pdf#page=31)

## Verification

Run `lake env lean curriculum/06-research/P17/P17.lean` at the repository root. To render all formats and regenerate the dependency report, see the [build script](../../../tools/research_finite.py) and run `python tools/research_finite.py P17`.
