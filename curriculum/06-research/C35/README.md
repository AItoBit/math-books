# C35 · Model Uncertainty and Rough Volatility

**Memory kernels and robust price bounds**

[PDF](C35.pdf) · [EPUB](C35.epub) · [Standalone HTML](C35.html) · [Verso source](C35.lean) · [Proof index](proofs.md) · [Axiom audit](axioms.txt) · [Checksums](edition.json)

English research draft with 10 chapters, 30 PDF pages against a target of 400, and 53 checked theorems and lemmas. Prerequisites in the curriculum are C22, N21.

Which part of an observed discrepancy comes from the law of the shocks and which part comes from memory? We analyze this question on a grid, starting with deterministic records. A model can match a short history and miss a longer lag. The closing problem asks how much a market constraint can tell us on its own.

The Lean declarations specify the scope of verification. The surrounding interpretations and reading questions have no separate machine verification. The manuscript is shorter than the planned full course and awaits independent review.

## Contents

- [00 · Opening problem](C35.pdf#page=3)
- [01 · A path with memory](C35.pdf#page=3)
- [02 · Compressing the past](C35.pdf#page=5)
- [03 · What the first three lags reveal](C35.pdf#page=8)
- [04 · Mean square on a finite scenario space](C35.pdf#page=9)
- [05 · Reading roughness across scales](C35.pdf#page=12)
- [06 · Prices with a model set](C35.pdf#page=14)
- [07 · Coupling two calibrated price laws](C35.pdf#page=16)
- [08 · Semi-static hedging and the cost of model error](C35.pdf#page=18)
- [09 · A squared increment that the marginals determine](C35.pdf#page=24)
- [10 · A sharp price interval with fixed marginals](C35.pdf#page=28)

## Verification

Run `lake env lean curriculum/06-research/C35/C35.lean` at the repository root. To render all formats and regenerate the dependency report, see the [build script](../../../tools/research_finite.py) and run `python tools/research_finite.py C35`.
