# Model Theory

## Course and proof companion

[450-page study edition](edition/ModelTheory.pdf) · [EPUB](edition/ModelTheory.epub) · [Standalone Lean](edition/ModelTheory.lean) · [Verso continuation](../../../MathBooks/ModelTheoryCourse.lean) · [Scope and verification](edition/)

This edition adds a mathematical guide to 34 Mathlib modules, a self-contained Lean proof of graph compactness, and a formal finite-bound elimination theorem for dense orders, with worked exercises. The accompanying sources and their original licenses are identified separately.

## Opening manuscript in development

F8 in the graduate curriculum has a target of 450 print pages. This
ten-chapter draft starts with relational embeddings and satisfaction
for graphs. It develops the Tarski–Vaught test, finite elementary
extensions and bounded back-and-forth. Three further chapters
introduce arbitrary one-sorted signatures, establish atomic invariance,
prove that isomorphisms preserve and reflect quantified truth, and
define satisfaction and consequence for closed graph sentences. Chapter 9
proves existential preservation and universal reflection under graph
embeddings, with a counterexample for each converse. It also proves that
negating an existential or universal prefix yields an equivalent formula in
the opposite fragment. Two worked counterexamples then show what can
fail when the quantifiers alternate. Chapter 10 explains which conjunctive
existential formulas survive graph homomorphisms and works through two
applications. The current PDF preview has 43 pages.

- [Lean 4 source](../../../MathBooks/ModelTheory.lean)
- [PDF draft](ModelTheory.pdf)
- [EPUB draft](ModelTheory.epub)
- [Proof correspondence inventory](ProofInventory.md)
- [Editorial standards](../../EDITORIAL.md)

The remaining development includes theories over arbitrary signatures, compactness,
the Löwenheim–Skolem theorems, types and saturation, and quantifier elimination.
