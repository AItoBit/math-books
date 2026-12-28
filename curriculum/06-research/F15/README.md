# F15 · History of Modern Mathematics

[PDF](F15.pdf) · [EPUB](F15.epub) · [Lean 4 with Verso](F15.lean) · [Proof index](proofs.md) · [Axiom report](axioms.txt) · [Research library](../)

**Working edition** · 400 PDF pages · 400 planned pages · 34 checked declarations

The historical sourcebook has 33 paired readings and laboratories. The Verso text covers the mathematical laboratories. Historical attributions are outside the scope of the Lean checks. [Editorial and source notes](../../../library/06-research/foundations/F15/draft/README.md).

## Check the source

Use Lean 4.36.0 from this directory. The source imports the standard library. The compiler checks the documentation in Verso mode and the proofs in the same file.

```sh
lean -Ddoc.verso=true -DwarningAsError=true F15.lean
```

The adjacent report records the source digest and the axiom dependencies of every named theorem and lemma. Results apply under the hypotheses in the formal statements.
