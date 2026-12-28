# F21 · Algorithmic Randomness

[PDF](F21.pdf) · [EPUB](F21.epub) · [Lean 4 with Verso](F21.lean) · [Proof index](proofs.md) · [Axiom report](axioms.txt) · [Research library](../)

**Working edition** · 18 PDF pages · 350 planned pages · 24 checked declarations

How to count first alarms, control a gambler’s maximum and price a finite event exactly.

[Authoring source](../../../MathBooks/Research/F21.lean). The PDF and EPUB interleave the explanation and the full Lean listings in source order.

## Inside this edition

- Opening question
- 1. Paying for an alarm
- 2. Predictions chosen in advance
- 3. A gambler who can stop
- 4. Two descriptions of the same rare event

## Check the source

Use Lean 4.36.0 from this directory. The source imports the standard library. The compiler checks the documentation in Verso mode and the proofs in the same file.

```sh
lean -Ddoc.verso=true -DwarningAsError=true F21.lean
```

The adjacent report records the source digest and the axiom dependencies of every named theorem and lemma. Results apply under the hypotheses in the formal statements.
