# F17 · Descriptive Set Theory and Borel Combinatorics

[PDF](F17.pdf) · [EPUB](F17.epub) · [Lean 4 with Verso](F17.lean) · [Proof index](proofs.md) · [Axiom report](axioms.txt) · [Research library](../)

**Working edition** · 25 PDF pages · 400 planned pages · 50 checked declarations

How changing one coordinate separates ordinary coloring from coloring by Borel sets.

[Authoring source](../../../MathBooks/Research/F17.lean). The PDF and EPUB interleave the explanation and the full Lean listings in source order.

## Inside this edition

- Opening question
- 1. What a finite observation can tell us
- 2. Two colors by a choice of origins
- 3. Escaping countably many traps
- 4. Building the Borel sets
- 5. Where the colors must collide

## Check the source

Use Lean 4.36.0 from this directory. The source imports the standard library. The compiler checks the documentation in Verso mode and the proofs in the same file.

```sh
lean -Ddoc.verso=true -DwarningAsError=true F17.lean
```

The adjacent report records the source digest and the axiom dependencies of every named theorem and lemma. Results apply under the hypotheses in the formal statements.
