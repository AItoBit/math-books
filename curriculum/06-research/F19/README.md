# F19 · Stability and Neostability

[PDF](F19.pdf) · [EPUB](F19.epub) · [Lean 4 with Verso](F19.lean) · [Proof index](proofs.md) · [Axiom report](axioms.txt) · [Research library](../)

**Working edition** · 14 PDF pages · 400 planned pages · 22 checked declarations

How a relation records order, which samples it can shatter and what changes under transposition.

[Authoring source](../../../MathBooks/Research/F19.lean). The PDF and EPUB interleave the explanation and the full Lean listings in source order.

## Inside this edition

- Opening question
- 1. Reading a staircase
- 2. Every possible answer
- 3. A threshold remembers order
- 4. Turning the table on its side

## Check the source

Use Lean 4.36.0 from this directory. The source imports the standard library. The compiler checks the documentation in Verso mode and the proofs in the same file.

```sh
lean -Ddoc.verso=true -DwarningAsError=true F19.lean
```

The adjacent report records the source digest and the axiom dependencies of every named theorem and lemma. Results apply under the hypotheses in the formal statements.
