# F15 · History of Modern Mathematics

[PDF](F15.pdf) · [EPUB](F15.epub) · [Lean 4 with Verso](F15.lean) · [Proof index](proofs.md) · [Axiom report](axioms.txt) · [Research library](../)

**Working edition** · 400 PDF pages · 400 planned pages · 34 checked declarations

The historical sourcebook has 33 paired readings and laboratories. The Verso text covers the mathematical laboratories. Historical attributions are outside the scope of the Lean checks. [Editorial and source notes](../../../library/06-research/foundations/F15/draft/README.md).

## Read the edition

- **PDF.** Start on [page 2](F15.pdf#page=2). The linked contents on [pages 3–4](F15.pdf#page=3) pair each historical reading with its laboratory. The printed proof listings start on [page 350](F15.pdf#page=350).
- **EPUB.** Use the reading app’s contents. Each worked laboratory follows its historical reading.
- **Verso.** Open [the literate Lean source](F15.lean) for the 33 laboratories. Use the [proof index](proofs.md) to find each declaration and its location in the two reading editions.

## Prerequisites

| Code | Curriculum title | Where it helps |
| --- | --- | --- |
| F12 | [History of Mathematics](../../05-graduate/volumes.csv) | Compare historical sources, mathematical notation and modern reconstructions. |
| F5 | [Computability](../../04-undergraduate/volumes.csv) | Put the finite-evidence and diagonal arguments in context. |
| F6 | [Category Theory](../../04-undergraduate/volumes.csv) | Read the laboratories on inverse uniqueness and commuting maps. |

For a first pass, pair the opening reading with [the equidistance laboratory](F15.lean#L20). Identify the geometric condition, write the polynomial equation and check why the converse is required. Then read [the increment laboratory](F15.lean#L38), where the exact cubic identity isolates the step a calculus argument must justify. For a foundations-focused pass, use the proof index to find `History.finiteEvidence` and `History.diagonal`.

## Check the source

Use Lean 4.36.0 from this directory. The source imports the standard library. The compiler checks the documentation in Verso mode and the proofs in the same file.

```sh
lean -Ddoc.verso=true -DwarningAsError=true F15.lean
```

The adjacent report records the source digest and the axiom dependencies of every named theorem and lemma. Results apply under the hypotheses in the formal statements.

