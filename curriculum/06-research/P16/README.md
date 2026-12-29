# P16 · Causal Inference

**Interventions, identification and robust decisions**

[PDF](P16.pdf) · [EPUB](P16.epub) · [Standalone HTML](P16.html) · [Verso source](P16.lean) · [Proof index](proofs.md) · [Axiom audit](axioms.txt) · [Checksums](edition.json)

English research draft with 12 chapters, 40 PDF pages against a target of 400, and 61 checked theorems and lemmas. Prerequisites in the curriculum are P7.

Two groups differ. Can a decision maker recover what would happen if everyone changed treatment? Work from the cells that were observed to the range of compatible worlds. Then compare actions that remain defensible across those worlds.

The Lean declarations specify the scope of verification. The surrounding interpretations and reading questions have no separate machine verification. The manuscript is shorter than the planned full course and awaits independent review.

## Contents

- [00 · Opening problem](P16.pdf#page=3)
- [01 · A comparison and its missing cells](P16.pdf#page=3)
- [02 · Standardization and a reversal of sign](P16.pdf#page=6)
- [03 · Sharp bounds by constructive completion](P16.pdf#page=10)
- [04 · Sensitivity and decisions that survive bias](P16.pdf#page=14)
- [05 · Inverse weights and the price of clipping](P16.pdf#page=16)
- [06 · Augmentation and the product of errors](P16.pdf#page=19)
- [07 · Dynamic regimes as trees of histories](P16.pdf#page=22)
- [08 · Encouragement and the population that moves](P16.pdf#page=26)
- [09 · Choosing actions from uncertain contrasts](P16.pdf#page=28)
- [10 · Minimax regret under partial identification](P16.pdf#page=31)
- [11 · Who would benefit? A coupling problem](P16.pdf#page=34)
- [12 · Moving a causal answer between populations](P16.pdf#page=37)

## Verification

Run `lake env lean curriculum/06-research/P16/P16.lean` at the repository root. To render all formats and regenerate the dependency report, see the [build script](../../../tools/research_finite.py) and run `python tools/research_finite.py P16`.
