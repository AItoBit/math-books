# F9 · A closing independence argument for Power

Sections 16.156–16.159 use the original natural-number roster to read the denial of Power. The positive reading uses the ambient domain. The two readings have the same base: the fixed roster fragment plus the separation and replacement schemes with the previously specified index conventions.

| Sections | Learning goal | Earlier results |
| --- | --- | --- |
| 16.156 | Turn the obstruction at one admissible input into forcing the sentence's denial | 9.14, 10.43, 16.149, 16.150 |
| 16.157 | Assemble two readings of one precisely stated fragment | 16.11, 16.25, 16.32, 16.102 |
| 16.158–16.159 | Use opposite readings for independence and restrict them to a subtheory | 16.3, 16.8, 16.20, 16.21 |

```mermaid
flowchart TD
  A["Ambient reading with Power"] --> C["Base fails to entail the denial"]
  B["Natural-number roster with the denial"] --> D["Base fails to entail Power"]
  A --> E["Positive extension is consistent"]
  B --> F["Negative extension is consistent"]
```

The exercise has two hints, a four-star rating and a complete solution. The two different value domains interpret the same language. The positive and negative readings are used only for the stated base and its subtheories.

The argument is included in the [canonical source](../../../../../../MathBooks/Forcing.lean). The [ledger](../obligations.tsv) records its 17 obligations. The [pinned Lean replay](https://github.com/AItoBit/math-books/actions/runs/53285344083) audited seven declarations. Build the canonical source with `lake build MathBooks.Forcing` and replay its dependency inventory with `lake env lean library/05-graduate/foundations/F9/draft/proofs/Audit.lean`. The [format and native Verso check](https://github.com/AItoBit/math-books/actions/runs/53286191709) covers the inspected 510-page layout and all four listing renderings. The author inspected 21 sampled pages from the [print review](https://github.com/AItoBit/math-books/actions/runs/53286191645), including the contents, the four concluding sections and the solution directory. Independent editorial review remains open.

## Remaining work on the conditional transfer

Section 16.27 requires one enumeration satisfying three closure predicates on the same range. The closing independence proof supplies two readings of the roster fragment. Its negative reading rules out a full Power witness on the original natural-number roster.

The next proof should apply the forcing implication of Section 16.24 to any reindexing with that same range. A proof of fixed closure would force Power. The common filter accepts the starting condition, so uniform truth would give an internal witness for the admitted collector, contradicting Section 16.156. This would exclude that roster as a candidate for the conditional construction. A source-model construction for Section 16.27 remains a separate mathematical obligation.
A positive route is to take an elementary hull, then collapse its membership relation. One concrete first check is extensionality of the hull. For distinct members, extensionality in the ambient domain gives an element belonging to exactly one. This existential has the two members as parameters, so elementarity gives a separating witness in the hull. Well-foundedness is inherited from ambient membership. The collapse in Lean needs a small index type for the predecessor values because a subtype of `ZFSet.{0}` is too large to index `ZFSet.range` directly. A natural-number code for each hull member supplies that index. The pinned [Skolem development](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/Skolem.lean) and [ZFSet membership and range lemmas](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/ZFC/Basic.lean) give the interfaces to check. A collapsed reading would still need a separate comparison with the literal name constructors of Sections 16.24–16.27.
