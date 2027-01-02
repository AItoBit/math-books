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

The [literate draft](PowerNameTemplates.lean) contains 28 declarations for [52 mathematical obligations](power-name-templates.tsv). The three exercises have two hints and a worked solution. The draft compiled against the integrated Forcing source through Section 16.187 with Lean 4.36.0 and the pinned Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Its complete axiom report uses only `propext`, `Quot.sound` and `Classical.choice`. The fourteen new sections have yet to be paginated.

```sh
lake build MathBooks.Forcing
lake env lean library/05-graduate/foundations/F9/draft/chapters/PowerNameTemplates.lean
```

For the dependency check, append one `#print axioms MathBooks.Forcing.<name>` per unique declaration in the inventory to a temporary copy and run Lean on that copy. For integration, append the numbered sections and inventory once, preserving the existing solution links, then rebuild the four formats.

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
| Visual | The diagram gives the order of the construction. Page, listing and format comparisons for this block are pending. |
| Bibliography | The argument uses the book's atomic truth, Separation and internal power calculations, and Mathlib's pinned well-founded membership and set-intersection lemmas. |
| Publication | This is an author checkpoint. Independent review, pagination, format parity and integrated CI remain open. |

The next obligation is to keep the value sequence fixed while adding the other literal constructors. In particular, search requests inspect the position of a first representative and output requests use a witness chosen from the final range. The construction above supplies literal child, trim, Power and cut closure on the same roster. The full source and closure premises of Section 16.27 still require separate arguments.
