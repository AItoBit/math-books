# F9 · Closure under reindexing and the small membership collapse

Sections 16.160–16.161 show that any reindexing of the reflected roster with the same range still fails a specific coded closure test at an accepted collector. Sections 16.162–16.166 construct a small well-founded collapse, test it on two finite relations, and transport arbitrary formulas and theory truth to its transitive range.

The [canonical module](../../../../../../MathBooks/Forcing.lean) and [inventory](../obligations.tsv) contain this block. Sections 16.160–16.166 occupy pages 499–505. The [pinned Lean replay](https://github.com/AItoBit/math-books/actions/runs/53292013104) audited 16 declarations linked to 35 obligations. The [510-page print check](https://github.com/AItoBit/math-books/actions/runs/53294740660) checked 646 section/listing pairs and 186 solution targets. The [format check](https://github.com/AItoBit/math-books/actions/runs/53294881541) validated PDF, HTML, EPUB and native Verso. The [author inspected 28 sampled pages](https://github.com/AItoBit/math-books/actions/runs/53294881572).

Build the canonical module with `lake build MathBooks.Forcing`. Replay the inventory dependencies with `lake env lean library/05-graduate/foundations/F9/draft/proofs/Audit.lean`.

## Author review of Sections 16.160–16.166

| Pass | Evidence and limits |
| --- | --- |
| Mathematical correctness | The collector label and the outer guard are separately accepted. The nonempty source for a reading is supplied explicitly. |
| Logical architecture | The failed literal closure test precedes the independent collapse of a source relation. The formula induction uses the verified membership and equality equivalences. |
| Pedagogy | The Boolean chain and the empty relation isolate the purpose of source extensionality. |
| Proof quality | Both injectivity directions use induction at a predecessor of the first point. Existential transport uses the range rule in each direction and checks the updated register. |
| Exercises | The closure problem has four stars. The collapse calculation has three. Both have a conceptual hint and a separate strategy. |
| Solutions | The solution for the coded row identifies its unused fields. The finite collapse calculation computes both images and discharges well-foundedness. Independent solve-through is pending. |
| Lean | The pinned replay checked all sixteen mapped declarations. Three reports have no axiom dependencies. The others use only the repository-approved foundational dependencies. |
| Boundary cases | An empty predecessor set gives the empty image. A noninjective collapse can still have transitive range. |
| Editorial | The seven new section numbers follow the existing closing exercise. The prose separates syntax, source relation, transitive range and literal tree closure. |
| Visual | The closest tight layout trial produced 514 pages and displaced a section anchor. The later 510-page layout passed the print and exact-format checks. The author inspected the recomposed guide and index pages. |
| Bibliography | Sections 16.162–16.163 prove the small-type instance of the Mostowski collapse independently in Lean. An Isabelle/ZF development also treats the collapse and uniqueness. [Archive of Formal Proofs](https://isa-afp.org/entries/Mostowski_Collapse.html) |
| Publication | The earlier integrated edition passed the repository checks. The exact-format checks passed. The integrated repository checks for the updated source and independent review remain separate. |

The author review is limited to this block. The [volume-wide review](../../../../../../curriculum/05-graduate/F9-forcing/REVIEW.md) records the current provisional assessment. An independent reviewer has not evaluated this block.


## Next obligation

The next block constructs a small extensional membership source using a witness hull over an ambient transitive reading. Section 16.27 still requires a source from the stated consistency hypothesis and a comparison with the literal name constructors. See the [source construction draft](countable-source-reading.md).
