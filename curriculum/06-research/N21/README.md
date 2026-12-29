# N21 · Optimal Transport

**From couplings to certified distances**

[PDF](N21.pdf) · [EPUB](N21.epub) · [Standalone HTML](N21.html) · [Verso source](N21.lean) · [Proof index](proofs.md) · [Axiom audit](axioms.txt) · [Checksums](edition.json)

English research draft with 11 chapters, 48 PDF pages against a target of 400, and 67 checked theorems and lemmas. Prerequisites in the curriculum are N17, P3, G8.

What would convince a skeptical reader that a proposed shipment really is optimal? We start with its margins, construct a competitor and then search for prices that certify the answer. The same tools let us assess an approximate solution and assemble two shipments into a journey.

The Lean declarations specify the scope of verification. The surrounding interpretations and reading questions have no separate machine verification. The manuscript is shorter than the planned full course and awaits independent review.

## Contents

- [00 · Opening problem](N21.pdf#page=3)
- [01 · Margins before motion](N21.pdf#page=3)
- [02 · The least bill exists](N21.pdf#page=7)
- [03 · Prices that certify optimality](N21.pdf#page=11)
- [04 · Reading a numerical certificate](N21.pdf#page=16)
- [05 · Price error and decision error](N21.pdf#page=17)
- [06 · Gluing along a common margin](N21.pdf#page=22)
- [07 · A distance between laws](N21.pdf#page=26)
- [08 · A complete two-site model](N21.pdf#page=30)
- [09 · The missing direction of duality](N21.pdf#page=34)
- [10 · Eliminating the balance constraints](N21.pdf#page=38)
- [11 · A single potential on a metric space](N21.pdf#page=45)

## Verification

Run `lake env lean curriculum/06-research/N21/N21.lean` at the repository root. To render all formats and regenerate the dependency report, see the [build script](../../../tools/research_finite.py) and run `python tools/research_finite.py N21`.
