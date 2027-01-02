# F9 · Closure under countable supports

Sections 16.243–16.248 move from a countable list of slots to a countable family of distinct names. Restrict a support to names whose evaluated values lie in a transitive domain, using the all-accepting predicate. Then assemble supports by taking a countable union and adjoining a root whose children are covered. Pair, union, trim, Power, and search all use this argument on their actual children. The original output construction uses the same witness family stipulated by the definition.

Sections 16.249–16.253 give a typed sequence of child requests, implement all the local operations on supported names, and prove that every stage value lies in the source. Sections 16.254–16.256 build one reserved roster with the exact source domain, literal child closure and every fixed closure clause. The final exercise adds literal cuts by Separation. It requires the support of the exact check-name children and first-range admission. The support of the chosen representatives is still open.

```mermaid
flowchart TD
  A[Countable child supports] --> B[Common support]
  B --> C[Support of the literal collector]
  D[Transitivity and admitted root value] --> E[Restrict to admitted values]
  C --> E
  E --> F[Union over guards]
  F --> G[Supported stage requests]
  G --> H[Fixed roster and literal cuts]
```

The [literate draft](SupportedNameClosure.lean) contains 31 compiled declarations for all 63 [inventoried obligations](supported-name-closure.tsv). Sections 16.248, 16.254 and 16.256 each have a starred exercise, two hints and a worked solution. Compile against the current canonical F9 module with the versions in [the authoring record](../README.md).

```sh
lake build MathBooks.Forcing
lake env lean library/05-graduate/foundations/F9/draft/chapters/SupportedNameClosure.lean
```

For the dependency check, append one `#print axioms MathBooks.Forcing.<name>` per distinct ledger declaration to a temporary copy and replay it. The recorded reports use only `propext`, `Quot.sound` and `Classical.choice`.

| Author review | Evidence or open check |
| --- | --- |
| Mathematical correctness | The restriction uses transitivity and acceptance of all labels. The collector equivalence uses the actual check-name children. The final roster keeps those literal collectors as extra seeds. |
| Logical architecture | Admission and countable union precede the constructor rules. The requests, stages and admission theorem come before the roster application. |
| Pedagogy | The repeated-child exercise in Section 16.242 explains the weaker support hypothesis used throughout. |
| Proof quality | Each constructor identifies its literal children and places them in the family before the root is adjoined. |
| Exercises | The three exercises progress from constructing a common support, to finding a closed roster, to checking every clause of FixedClosure and literal cuts. |
| Solutions | The solutions verify the entire collector family, the exact source domain and the transfer of Separation using the very same roster. Independent solve-through is pending. |
| Lean | The principal theorem uses the same family for admission and literal closure. The ledger replay audits all 31 declarations. |
| Boundary cases | Empty slot types satisfy the covering hypothesis vacuously. Repeated children can use a single list entry. Failed request decodings retain an earlier entry. A binary operation retains its two inputs to the maximum stage. |
| Editorial | The argument distinguishes the fixed witness family from a larger roster and the literal collector from a representative with equal value. |
| Visual | The construction diagram shows where transitivity enters. Test the final layout after the block is incorporated. |
| Bibliography | Sections 10.49, 10.62, 16.195–16.200, 16.215–16.221, 16.233 and 16.240–16.242 supply the definitions and earlier arguments. The indexed-union step uses the pinned Mathlib `Set.countable_iUnion`. |
| Publication | Formal replay and the author checks are complete for this separate block. Its print allocation, four-format parity, integrated CI and independent review are open. |

Next, incorporate Sections 16.243–16.256 into the canonical manuscript and regenerate its four formats. Determine whether the exact finite-ordinal check-name representatives meet the support condition. The remaining closure arguments require first-range admission for the specified source and control of the literal output witnesses as the family of available names changes. The relative-consistency transfer still needs the premise connecting the source calculus with a suitable reading.
