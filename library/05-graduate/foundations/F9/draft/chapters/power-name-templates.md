# F9 · Literal power and cut closure on one roster

Sections 16.188–16.191 show that at a natural-number condition the trim and power names are determined literally by the corresponding sequence of values. Different root labels can therefore give different source names and the same power tree.

Sections 16.192–16.198 turn this invariance into a construction. For each original value reserve infinitely many places in a fixed sequence. Form stage entries using that sequence for every power request, then place each entry in a place already reserved for its value. This gives a roster over the ordinary natural-number order whose evaluated domain is exactly the source. It is literally closed under children, trims and Power. The countable reading in Section 16.175 supplies an application to all the book's displayed fixed sentences and schemes.

```mermaid
flowchart TD
  A["Countable transitive reading"] --> B["Fixed sequence of values"]
  B --> C["Stage requests for trim and power names"]
  C --> D["Name placed at a slot for its value"]
  D --> E["Exact value domain and literal Power closure"]
```

Sections 16.199–16.201 use Separation to obtain every literal cut on the same roster. A separation witness has exactly the desired membership test on each of the input's children. The natural-number forcing theorem identifies that truth test with the forced test at each guard. Consequently the requested cut is literally a trim at a name for the witness.

The [canonical literate module](../../../../../../MathBooks/Forcing.lean) contains these arguments. The [master ledger](../obligations.tsv) maps 52 obligations to 28 declarations. The three exercises have two hints and a worked solution. Section 16.197a isolates the trim theorem. Refer to the [authoring record](../README.md) for proof replay and the [edition review](../../../../../../curriculum/05-graduate/F9-forcing/REVIEW.md) for the pagination and format checks.

| Author review | Evidence or open check |
| --- | --- |
| Mathematical correctness | The fixed indexed sequence is established before stages and preserved by the admission test. The internal power witness is evaluated only after ambient intersection closure and transitivity have been used. |
| Logical architecture | Atomic truth, persistence and density closure supply the trim calculation. Section 16.175 supplies the final example. |
| Pedagogy | The changed-guard example isolates literal presentations from values before the roster construction. |
| Proof quality | Both directions of membership in the template value are checked at arbitrary ambient elements. |
| Exercises | The three tasks test invariance, power closure, and adding all literal cuts on the same roster. |
| Solutions | The second solution explicitly identifies the input stage and the code for the output. An independent solve-through is pending. |
| Lean | The pinned replay and dependency audit cover every declaration named in the inventory. |
| Counterexamples | The guard comparison shows that pointwise equality of values is compatible with distinct literal names. |
| Editorial | The proof distinguishes the final roster from the sequence that drives each stage's power calculations. |
| Visual | The diagram gives the order of the construction. The split at Section 16.197a gives the two closure arguments separate headings and complete listings. |
| Bibliography | The argument uses the book's atomic truth, Separation and internal power calculations, and Mathlib's pinned well-founded membership and set-intersection lemmas. |
| Publication | This is an author checkpoint. Independent review and integrated CI remain open. |

The [following block](pair-union-roster.md) admits literal pairs and unions without losing child, Power or cut closure. The literal collecting, search and output constructions and the source premise of Section 16.27 still require separate arguments.
