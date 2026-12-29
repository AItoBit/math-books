# N35 · Mean Field Games

**Population flows and equilibrium certificates**

[PDF](N35.pdf) · [EPUB](N35.epub) · [Standalone HTML](N35.html) · [Verso source](N35.lean) · [Proof index](proofs.md) · [Axiom audit](axioms.txt) · [Checksums](edition.json)

English research draft with 13 chapters, 50 PDF pages against a target of 400, and 88 checked theorems and lemmas. Prerequisites in the curriculum are N21, P6.

One player sees a fixed environment. A whole population changes that environment. We look for conditions that make the resulting fixed point predictable and for inequalities that can be checked on an approximate equilibrium.

The Lean declarations specify the scope of verification. The surrounding interpretations and reading questions have no separate machine verification. The manuscript is shorter than the planned full course and awaits independent review.

## Contents

- [00 · Opening problem](N35.pdf#page=3)
- [01 · One player and a population](N35.pdf#page=3)
- [02 · Exploitability and support](N35.pdf#page=7)
- [03 · When two crowds disagree](N35.pdf#page=12)
- [04 · A policy may have many consequences](N35.pdf#page=16)
- [05 · A potential for affine congestion](N35.pdf#page=20)
- [06 · Existence without an iteration](N35.pdf#page=23)
- [07 · Dynamic games on a finite state space](N35.pdf#page=28)
- [08 · Bellman inequalities as certificates](N35.pdf#page=31)
- [09 · Identifying the terminal distribution](N35.pdf#page=34)
- [10 · Two policies and a toll](N35.pdf#page=36)
- [11 · A dynamic example at every horizon](N35.pdf#page=42)
- [12 · Which part of a trajectory is identified?](N35.pdf#page=45)
- [13 · Observationally identical policies](N35.pdf#page=48)

## Verification

Run `lake env lean curriculum/06-research/N35/N35.lean` at the repository root. To render all formats and regenerate the dependency report, see the [build script](../../../tools/research_finite.py) and run `python tools/research_finite.py N35`.
