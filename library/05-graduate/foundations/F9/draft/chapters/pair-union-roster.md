# F9 · Local and semantic requests on a single roster

Sections 16.202–16.203 extract actual unordered pairs and ambient unions from their internal tests in a transitive domain. The test for an empty union checks the need for an intermediate member, and diagonal pairing yields a singleton.

Sections 16.204–16.207 present the coded seeds, extend the request language to ordinary child, pair and union requests, and prove that every generated name still reads a set from the source enumeration. Admission at a repeated-value position preserves the entire value sequence.

Sections 16.208–16.210 prove simultaneous literal child, Pair, Union, Power and Cut closure on a roster for an exact countable transitive realization. The closure under trims is also proved and used to obtain cuts. **Pair inputs can start at different stages.** Retention moves them to a common stage before their pair is formed. This is the new step needed to preserve literal pairing.

```mermaid
flowchart TD
  A["Coded seeds"] --> B["Retain entries and answer requests"]
  B --> C["Assign names to reserved value positions"]
  C --> D["Literal child, pair, union and Power closure"]
  D --> E["Use Separation to obtain literal cut closure"]
```

Sections 16.211–16.213 identify which literal name presentations a search can see. A first hit must be at the first occurrence of its value. At a singleton the converse holds. The search slot test consequently depends only on the indexed values, while literal equality of the children requires agreement at first occurrences. Chapter 16 now has a precise condition under which additional names at later positions leave a literal search unchanged.

The [canonical literate module](../../../../../../MathBooks/Forcing.lean) contains these arguments. The [master ledger](../obligations.tsv) maps 54 obligations to 30 declarations. The exercises in Sections 16.210 and 16.213 each have two hints and a worked solution. See the [authoring record](../README.md) for proof replay and the [edition review](../../../../../../curriculum/05-graduate/F9-forcing/REVIEW.md) for the pagination and format checks.

| Author review | Evidence or open check |
| --- | --- |
| Mathematical correctness | Pairing and Union use transitivity before invoking an internal membership test. The final theorem obtains the five closures on the same roster. |
| Logical architecture | Coded seeds and countability precede stage evaluation. Exact value-domain equality precedes the cut argument. |
| Pedagogy | The empty union and diagonal pair illustrate the two ambient conversions. The common-stage proof isolates the additional work in a binary request. |
| Proof quality | Stage induction covers failed decoding, retention, child selection, local constructors, trims and powers. The Power step keeps its exact indexed value sequence. |
| Exercises | Sections 16.210 and 16.213 have conceptual and strategy hints. |
| Solutions | The solution extracts the internal properties from their exact formulas and applies Separation last. Independent solve-through is pending. |
| Lean | The pinned replay and dependency audit cover all 30 named declarations. The code counts presented slots, including the subtype used by a trim. |
| Boundary cases | The empty union has no intermediate witness, the diagonal pair is a singleton, and a failed request retains its designated entry. |
| Editorial | The note distinguishes the set represented by a name from the literal tree that is admitted. |
| Visual | The diagram gives the order of the construction. The author inspected the shared print pages and the solution index. The edition compares all four listings to the canonical source. |
| Bibliography | Sections 10.15–10.20, 16.54, 16.175 and 16.188–16.201 supply the earlier arguments. The Lean proof uses the pinned Mathlib membership, extensionality, dependent countability and encoding lemmas. |
| Publication | This is an author checkpoint. Independent review and integrated CI remain open. |

The [following block](reserved-search-roster.md) reserves the first occurrences, proves finite-family search admission and adds exact literal search under an explicit first-range admission hypothesis. The general value-admission condition, collecting and exact output trees, and the source premise in Section 16.27 still require separate arguments.
