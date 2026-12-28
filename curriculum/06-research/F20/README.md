# F20 · Reverse Mathematics

[PDF](F20.pdf) · [EPUB](F20.epub) · [Lean 4 with Verso](F20.lean) · [Proof index](proofs.md) · [Axiom report](axioms.txt) · [Research library](../)

**Working edition** · 25 PDF pages · 400 planned pages · 46 checked declarations

How to pass between binary trees, finite tests and uniform bounds while keeping track of the assumptions.

[Authoring source](../../../MathBooks/Research/F20.lean). The PDF and EPUB interleave the explanation and the full Lean listings in source order.

## Inside this edition

- Opening question
- 1. Information at a finite stage
- 2. From a deadline to a path
- 3. How much input may a test inspect?
- 4. Building a path one bit at a time
- 5. Reversing a boundedness theorem
- 6. Finite consistency and the choice of a base theory

## Check the source

Use Lean 4.36.0 from this directory. The source imports the standard library. The compiler checks the documentation in Verso mode and the proofs in the same file.

```sh
lean -Ddoc.verso=true -DwarningAsError=true F20.lean
```

The adjacent report records the source digest and the axiom dependencies of every named theorem and lemma. Results apply under the hypotheses in the formal statements.
