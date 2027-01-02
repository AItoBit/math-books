# F9 · First ranges depend on the enumeration

Sections 16.265–16.268 fix an injective table of two-element blocks. Reordering the same domain allows each binary branch to prescribe which entry of each block appears first. The reordering reserves consecutive positions for each pair and fills the third positions from the original enumeration, except for entries already in the table. The first ranges are distinct for distinct branches.

Sections 16.269–16.272 use this injection to find an external first range omitted by a countable reading. The seed contains the actual finite ordinal collector, all the adjacent pairs and the set of those pairs. The countable reading obtained from the seed satisfies the displayed fixed sentences and both schemes. Reordering preserves that reading and defeats first-range admission for the prescribed reserved profile. The result concerns that profile. Existence of a suitable enumeration of a reading remains a separate question.

```mermaid
flowchart TD
  A["Adjacent ordinal pairs"] --> B["Countable transitive reading"]
  B --> C["Prescribe first hits by a branch"]
  C --> D["First range outside the domain"]
  D --> E["Failure at the reserved sequence"]
```

The [literate draft](FirstRangeOrder.lean) proposes 19 declarations for 33 [inventoried obligations](first-range-order.tsv). The pinned Lean replay and axiom audit of this new block are pending. Section 16.271 has a starred exercise with two hints and a complete proposed Lean solution. Reproduce the checks using the pinned [authoring record](../README.md).

```sh
lake build MathBooks.Forcing
lake env lean library/05-graduate/foundations/F9/draft/chapters/FirstRangeOrder.lean
```

For the dependency audit, append one `#print axioms MathBooks.Forcing.<name>` per distinct ledger declaration to a temporary copy. Check every report against the standard dependencies `propext`, `Quot.sound` and `Classical.choice`.

| Author review | Evidence or open check |
| --- | --- |
| Mathematical correctness | Reordering preserves the range by retaining every table entry separately and recovering each outside entry at its original third position. |
| Logical architecture | Pair membership precedes the ordering calculation. Distinct output ranges precede the diagonal argument and the application to a reading. |
| Pedagogy | The schedule separates value enumeration from the first positions at which those values are read. |
| Proof quality | At each earlier position check the remainder, and require injectivity before recovering the block index. Use uniqueness when identifying a given first range. |
| Exercises | The exercise uses the seed theorem and preserves the actual collector. It offers both a conceptual hint and a separate strategy. |
| Solutions | The solution uses the equality of ranges to preserve transitivity and theory truth. Independent solve-through is pending. |
| Lean | The construction distinguishes `ZFSet.range` of the selected entries from `Set.range` of the enumeration of the domain. |
| Boundary cases | The fallback appears in block zero alone. That block starts at position zero, so the fallback cannot preempt its first hit. |
| Editorial | The obstruction requires the specified reserved sequence. It does not assert failure for every enumeration of the domain. |
| Visual | The diagram tracks the seed, the reading and the choice of order. Inspect the printed code and exercise when the block is incorporated. |
| Bibliography | Sections 10.94–10.95, 12.19, 16.219, 16.225 and 16.231 give the prior results. The only new set constructor used here is the pinned Mathlib `ZFSet.range`. |
| Publication | This checkpoint leaves integrated pagination, exported-format parity and independent review of the new block open. |

Next, incorporate Sections 16.265–16.272. Any positive first-range construction needs control over which enumeration is chosen. For the other part of the transfer, compare the actual witnesses selected by the original output tree before and after extending a roster. The source-calculus premise in Section 16.27 remains explicit.
