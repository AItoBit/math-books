# F9 · A diagonal extension without the power witness

Sections 16.140–16.144 construct a new roster for a fixed accepted filter, using the existing local name operations. It contains each round's diagonal in the next round. Its countable transitive value domain has internal Pairing and Union and an inductive object, but that object has no internal power witness. This construction is distinct from the output-and-reflection roster. The [next block](reflected-power-obstruction.md) proves the obstruction for the original roster under full genericity.

The [canonical Lean module](../../../../../../MathBooks/Forcing.lean) contains this block's 14 declarations. The [ledger](../obligations.tsv) records 22 mathematical obligations. Pinned compilation and axiom replay passed. The [format preview](https://github.com/AItoBit/math-books/actions/runs/53273450236) passed typesetting and listing comparisons. Independent review remains pending.

| Sections | Learning goal | Earlier results |
| --- | --- | --- |
| 16.140–16.141 | Name the external diagonal and insert it into a successor round | 10.50, 16.55a, 16.118 |
| 16.142 | Verify countability and retain the local name closures | 16.55a, 16.100, 16.116 |
| 16.143–16.144 | Use the newly admitted diagonal against a witness, then construct the local countermodel | 10.37, 16.118–16.119 |

```mermaid
flowchart LR
  R["Round with the proposed witness"] --> S["Child-closed successor round"]
  S --> D["Diagonal inserted at the next round"]
  D --> C["Admitted subset would have to be a child in the previous round"]
```

The exercise has two hints, a four-star rating, a worked solution and formal declarations. It uses the whole natural-number order as a filter, with 0 as a common refinement. The model construction establishes only the stated local operations. The combined roster's stronger Separation, Replacement and Choice package is a separate issue.

In the pinned environment run `lake build MathBooks.Forcing` and `lake env lean library/05-graduate/foundations/F9/draft/proofs/Audit.lean` to rebuild and replay the integrated edition.

The [pinned proof replay](https://github.com/AItoBit/math-books/actions/runs/53268167350) compiled all 14 declarations for 22 inventoried obligations in this block against the reviewed manuscript through Section 16.110 and the staged prerequisite blocks. The [audited revision](https://github.com/AItoBit/math-books/commit/9fff3b6a74b8de37f3acea1e06289d6776e0e43f) records the exact source and ledger hashes. The axiom allowlist remained unchanged.
