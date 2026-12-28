# F24 · Large-Scale Formalization

**English research working edition** · 400 pages · 96 chapters · 407 checked results including 102 solved exercises

[PDF](F24.pdf) · [EPUB](F24.epub) · [Standalone HTML](F24.html) · [Verso source](F24.lean) · [Authoring file](../../../MathBooks/Research/F24.lean)

Which proofs survive a change of definition? Start with an edit and a dependency graph. Build a verified scanner, design a reusable library, check normalization certificates and reason about concurrent changes. Use these ideas to remove a contractible pair of coordinates from a complex and identify exactly which clients survive. Then reproduce a broken proof in a real four-module Lean project.

The prerequisites are **F7 · Type Theory** and **A10 · Homological Algebra**. Each numbered result is accompanied by its mathematical argument and checked Lean declaration. The course includes 16 illustrated figures in print, HTML and EPUB. The final guide includes three open-ended seminar projects.

| Chapters | PDF pages | Topic |
| --- | --- | --- |
| 1–18 | 12–77 | Dependencies, evidence and incremental checking |
| 19–34 | 78–143 | Designing a mathematical interface |
| 35–50 | 144–211 | Reflection and checked automation |
| 51–66 | 212–278 | Contributions, schedules and review |
| 67–81 | 279–344 | Instances, simplification and changing conventions |
| 82–89 | 345–371 | A homology migration in characteristic two |
| 90–92 | 372–383 | A reproducible Lake experiment |
| 93–96 | 384–400 | Case studies, contract review and subject index |

## Explore the evidence

- [Proof index](proofs.md) maps statements to declarations, code pages, EPUB chapters and source lines.
- [Axiom audit](axioms.txt) and [machine-readable dependencies](audit.json) report what the 407 named theorems use. The file imports Std on Lean 4.36.0. The repository's Mathlib dependency is unnecessary for the standalone proof check.
- [Direct references](references.tsv) were collected by [the Chapter 18 experiment](trace.py) from the types and bodies of the selected theorems in an instrumented run. This graph omits intermediate definitions, elaborator search and file reads.
- [The Lake lab](Lab/README.md) includes a working project, a deliberate change, its expected failure and a verified repair.
- [Edition manifest](edition.json) records hashes, counts and chapter starts. [Rebuild instructions](../../../tools/research_inline/README.md) cover the PDF, EPUB, HTML, Lean and native Verso builds.

## Scope of verification

The numbered inventory comprises 96 theorems, 89 lemmas, 53 propositions, 24 corollaries, 32 examples, 11 counterexamples and 102 solved exercises. Lean checks the formal statements in their stated models. For example, reuse assumes the recorded inputs suffice for a local rule. The treatment of perfectoid spaces and the Liquid Tensor Experiment studies the structure of their specifications. It does not reproduce those formalizations. Independent review of the text and its correspondence with the formal statements remains open.

[Research catalogue](../README.md) · [Batch status](../F22-A12-progress.md)
