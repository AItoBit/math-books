# F9 · Closure under reindexing and the small membership collapse

Sections 16.160–16.166 investigate the two outstanding hypotheses in Section 16.27. The negative result shows that no renumbering of the reflected roster can supply the literal power tree at an accepted indexed collector. The positive result embeds a small well-founded extensional relation into sets, proves preservation of every formula at corresponding assignments, and obtains a transitive reading of any theory already satisfied by that relation. The Boolean chain and the empty relation on two points test the construction and its extensionality hypothesis.

| Sections | Learning goal | Earlier results |
| --- | --- | --- |
| 16.160–16.161 | Exhibit a missing literal tree and the explicit code of a failed closure row | 10.39–10.42, 16.26d–f, 16.100, 16.149–16.150 |
| 16.162–16.164 | Use well-founded recursion, characterize membership, recover injectivity and compare two finite examples | 6.4, 6.22 |
| 16.165–16.166 | Transport arbitrary formulas and the entire theory into a transitive domain | 9.1–9.5, 16.1 |

```mermaid
flowchart TD
  A["Reindexed roster"] --> B["Missing power tree"] --> C["Failed closure row"]
  D["Small well-founded extensional relation"] --> E["Collapse with transitive range"] --> F["Preserved theory truth"]
```

The [proposed chapter](ClosureAndCollapse.lean) contains sixteen declarations and two exercises with difficulty ratings, two hints and worked solutions. The [supplemental inventory](closure-and-collapse.tsv) records 35 obligations, including the assignment identity and the two directions of the existential argument. It is separate from the current integrated inventory.

Build the current volume with `lake build MathBooks.Forcing`, then use `lake env lean library/05-graduate/foundations/F9/draft/chapters/ClosureAndCollapse.lean`. The branch's proof workflow checks each inventory row against its section and queries all sixteen declaration dependencies. The first replay identified explicit versus implicit arguments in the induction and equality cases. The revised proofs make those applications explicit where needed. The [replay](https://github.com/AItoBit/math-books/actions/runs/53292013104) then checked all sixteen declarations and audited their dependencies. The integrated print edition still has 510 pages and ends at Section 16.159.

The next construction starts with a countable elementary hull in the ambient membership structure. Verify well-foundedness and extensionality on that hull, then use an encoding of its members to obtain the small index type required in Section 16.162. Such a construction supplies a reading for an explicit source. It leaves the consistency-to-source implication and the comparison with the literal name constructors as separate obligations.

## Reflow and release checkpoint

The integrated commit through Section 16.159 passed the [repository build and curriculum checks](https://github.com/AItoBit/math-books/actions/runs/53287365020). The first packing trial produced 514 pages and displaced the Section 16.165 anchor in its closest candidate. That trial remains recorded in [the print log](https://github.com/AItoBit/math-books/actions/runs/53292980887). Its layout adapter is preserved at [the trial commit](https://github.com/AItoBit/math-books/blob/66ed7af6b8166cc57a193c0c64ce3b146c79332b/library/05-graduate/foundations/F9/draft/chapters/preview_closure_collapse.py).

The [proofing-copy workflow](https://github.com/AItoBit/math-books/actions/runs/53293321351) uses a clean checkout, preserves the existing print pagination, and gives Sections 16.164 and 16.165 dedicated listing pages. The 519-page proofing copy passed its PDF listing and anchor checks, reader and EPUB listing parity, and strict EPUBCheck. The [working proofing artifacts](https://github.com/AItoBit/math-books/actions/runs/53293321351/artifacts/18464241279) include the checked source and the 1625-entry inventory. The same workflow is running the native Verso comparison.

The next layout trial should measure individual shared guide pages. Divide the 186 solution entries between two balanced physical pages while retaining the three existing guide anchors. Keep the exercise prose and full Lean listing of Section 16.164 on one page by testing a two-column prose block, then rerun the measured section pairing. The print renderer and its stored-edition checker must compute guide destinations from the same layout map before comparing all formats. Keep the 510-page publication requirement and recheck the final rendered index, every listing and every solution destination.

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
| Visual | The closest tight layout trial produced 514 pages and displaced a section anchor. Further layout, rendering and visual review are required for the release-sized edition. |
| Bibliography | Sections 16.162–16.163 prove the small-type instance of the Mostowski collapse independently in Lean. An Isabelle/ZF development also treats the collapse and uniqueness. [Archive of Formal Proofs](https://isa-afp.org/entries/Mostowski_Collapse.html) |
| Publication | The earlier integrated edition passed the repository checks. The new block remains in the same draft awaiting a 510-page layout and complete verification of that exact edition. |

The author review is limited to this block. The [volume-wide review](../../../../../../curriculum/05-graduate/F9-forcing/REVIEW.md) records the current provisional assessment. An independent reviewer has not evaluated this block.

The [balanced-index trial](https://github.com/AItoBit/math-books/actions/runs/53293751456) reduced the closest print result to 513 pages. Its first displaced section was 16.165. The next trial applies local changes to the prose and listings of Sections 16.164–16.165 and reports the expected and observed destinations across the new block and the guides. The 519-page proofing copy and the integrated 510-page checkpoint remain available while this is measured.
