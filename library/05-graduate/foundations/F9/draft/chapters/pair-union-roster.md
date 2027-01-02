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

The [literate draft](PairUnionRoster.lean) contains 30 compiled declarations for [54 identified obligations](pair-union-roster.tsv). The exercises in Sections 16.210 and 16.213 each have two hints, a complete solution and a Lean theorem. The replay uses the repository's Lean 4.36.0 and pinned Mathlib. The dependency audit permits only `propext`, `Quot.sound` and `Classical.choice`. The twelve sections have yet to be paginated.

```sh
lake build MathBooks.Forcing
lake env lean library/05-graduate/foundations/F9/draft/chapters/PairUnionRoster.lean
```

To repeat the dependency audit, append one `#print axioms MathBooks.Forcing.<name>` per distinct declaration in the inventory to a temporary copy. Check that the reports match the inventory and the compiler reports no other dependencies.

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
| Visual | The diagram gives the order of the construction. Page inspection and four-format listing parity for these sections are pending. |
| Bibliography | Sections 10.15–10.20, 16.54, 16.175 and 16.188–16.201 supply the earlier arguments. The Lean proof uses the pinned Mathlib membership, extensionality, dependent countability and encoding lemmas. |
| Publication | This is an author checkpoint. Independent review, pagination, format parity and integrated CI remain open. |

The next step is to reserve each first occurrence for its original coded presentation and add the search request. This requires showing that the evaluated search value stays in the source domain and that there are enough later positions to keep all generated entries. Sections 16.211–16.213 verify literal invariance under the required reservation. The exact ordinal collector and the witness choices for the literal output operation still need separate arguments. The source-from-consistency premise must be tied to a specified source calculus.
