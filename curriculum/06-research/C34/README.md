# C34 · Mechanism Design

**Incentives, payments and certification**

[PDF](C34.pdf) · [EPUB](C34.epub) · [Standalone HTML](C34.html) · [Verso source](C34.lean) · [Proof index](proofs.md) · [Axiom audit](axioms.txt) · [Checksums](edition.json)

English research draft with 13 chapters, 36 PDF pages against a target of 400, and 73 checked theorems and lemmas. Prerequisites in the curriculum are C21, C7.

What does it cost to induce an honest report? We move from a two-row menu to an ordered market, and then to a multidimensional example where checking pairs misses a profitable cycle. We recover prices from closed walks, compute the smallest possible tolerance and ask what a numerical audit certifies away from its test points.

The Lean declarations specify the scope of verification. The surrounding interpretations and reading questions have no separate machine verification. The manuscript is shorter than the planned full course and awaits independent review.

## Contents

- [00 · Opening problem](C34.pdf#page=3)
- [01 · A menu of outcomes](C34.pdf#page=3)
- [02 · Certifying an ordered market](C34.pdf#page=5)
- [03 · Designing the revenue frontier](C34.pdf#page=7)
- [04 · Thresholds and strategic ties](C34.pdf#page=9)
- [05 · Menus with many goods](C34.pdf#page=10)
- [06 · From numerical tests to a guarantee](C34.pdf#page=12)
- [07 · Welfare as a truthful objective](C34.pdf#page=13)
- [08 · Approximate welfare and restricted ranges](C34.pdf#page=15)
- [09 · Revenue as a weighted allocation problem](C34.pdf#page=17)
- [10 · Payments from closed walks](C34.pdf#page=19)
- [11 · An interval of permissible prices](C34.pdf#page=23)
- [12 · The smallest tolerable deviation](C34.pdf#page=28)
- [13 · What a finite test can miss](C34.pdf#page=32)

## Verification

Run `lake env lean curriculum/06-research/C34/C34.lean` at the repository root. To render all formats and regenerate the dependency report, see the [build script](../../../tools/research_finite.py) and run `python tools/research_finite.py C34`.
