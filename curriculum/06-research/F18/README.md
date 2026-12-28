# F18 · O-Minimality and Diophantine Geometry

[PDF](F18.pdf) · [EPUB](F18.epub) · [Lean 4 with Verso](F18.lean) · [Proof index](proofs.md) · [Axiom report](axioms.txt) · [Research library](../)

**Working edition** · 18 PDF pages · 400 planned pages · 26 checked declarations

How convex pieces constrain observations and how rational points accumulate on a parabola.

[Authoring source](../../../MathBooks/Research/F18.lean). The PDF and EPUB interleave the explanation and the full Lean listings in source order.

## Inside this edition

- Opening question
- 1. What can happen near the end of a line?
- 2. A height for the parabola
- 3. A list with a proof of completeness
- 4. When an arc defeats a counting bound

## Check the source

Use Lean 4.36.0 from this directory. The source imports the standard library. The compiler checks the documentation in Verso mode and the proofs in the same file.

```sh
lean -Ddoc.verso=true -DwarningAsError=true F18.lean
```

The adjacent report records the source digest and the axiom dependencies of every named theorem and lemma. Results apply under the hypotheses in the formal statements.
