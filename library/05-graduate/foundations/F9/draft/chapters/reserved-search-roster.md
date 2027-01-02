# F9 · Reserve first occurrences and compare output witnesses

Sections 16.214–16.216 put the basis names at even positions and proposals at odd positions. The pairing inequality means every odd position repeats an earlier even value. Keeping the basis fixed at all first occurrences makes the literal search request independent of proposals at later positions.

Sections 16.217–16.219 identify its semantic value and prove source-domain admission for finite input families. For arbitrary families they state the exact first-range admission condition and show that literal search closure implies this condition. The finite-family argument uses no finiteness hypothesis on the individual blocks.

Sections 16.220–16.225 add the literal search request to the same roster under first-range admission and keep child, Pair, Union, Power and Cut closure. A first hit at source index n becomes a first hit at position 2n. Thus reserving the occurrences changes neither the first-hit values nor the admission hypothesis.

Sections 16.226–16.229 distinguish exact output values and the actual names chosen for the output. For a single-valued relation, Replacement supplies the output value and arbitrary valid assignments of witnesses give the same value. Two concrete valid witness assignments for identity nevertheless have distinct literal output trees. This distinction matters for the precise `OutputClosed` hypothesis.

```mermaid
flowchart TD
  A["Even positions retain coded basis names"] --> B["First hits keep their literal children"]
  C["First-range admission in the source domain"] --> D["Add the semantic search request"]
  B --> D
  D --> E["Literal search on the same roster"]
```

The [canonical literate module](../../../../../../MathBooks/Forcing.lean) contains these arguments. The [master ledger](../obligations.tsv) maps 81 obligations to 47 declarations. The exercises in Sections 16.224 and 16.229 each have a starred problem, two hints and a worked solution. See the [authoring record](../README.md) for proof replay and the [edition review](../../../../../../curriculum/05-graduate/F9-forcing/REVIEW.md) for pagination and format checks.

| Author review | Evidence or open check |
| --- | --- |
| Mathematical correctness | An odd proposal repeats the exact value of an earlier even position. First-range membership is shown in both directions. The output comparison uses the single-valuedness hypothesis only after obtaining two admitted related values. |
| Logical architecture | Positions and literal invariance precede admission. Admission and countable branching precede the stage request. Replacement is used only for the value of the partial-function output. |
| Pedagogy | The doubling and halving proof connects the construction to the original profile. The identity example distinguishes value exactness from choice of a literal witness. |
| Proof quality | Both search directions specify a witness. The output counterexample exhibits an actual eligible slot at condition zero with different literal children. |
| Exercises | Sections 16.224 and 16.229 have conceptual and strategic hints. |
| Solutions | The first solution reuses Separation on the exact value domain. The second explicitly checks witness eligibility and distinctness. Independent solve-through is pending. |
| Lean | The pinned replay and dependency audit cover every declaration in the inventory. No unrestricted admission of an externally selected first range is invoked. |
| Boundary cases | Blocks with no hit contribute no slot. The proof for a finite input family does not restrict its individual blocks. The two identity outputs are distinct even though the relation is single valued on values. |
| Editorial | The note specifies which claims are literal tree identities and which are equalities of quotient values. |
| Visual | The diagram gives the order of the search construction. The author inspected print samples including the reserved profile, finite admission, and the final output exercise. |
| Bibliography | Sections 10.59–10.67, 10.94–10.100, 16.108 and 16.202–16.213 supply the set and forcing arguments. The pinned Mathlib pairing lemma `Nat.unpair_left_le` bounds the original index. |
| Publication | This is an author checkpoint. Independent review and integrated CI remain open. |

The [following block](ordinal-seed-roster.md) produces a countable reading retaining the actual ordinal collector value and admits literal collectors under an explicit presentation hypothesis. It leaves arbitrary first-range admission, the exact chosen output trees, and the source-calculus premise open.
