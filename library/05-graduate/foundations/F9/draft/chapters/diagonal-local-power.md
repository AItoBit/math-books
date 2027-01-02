# F9 · A diagonal extension without the power witness

Sections 16.140–16.144 construct a new roster for a fixed accepted filter, using the existing local name operations. It contains each round's diagonal in the next round. Its countable transitive value domain has internal Pairing and Union and an inductive object, but that object has no internal power witness. This construction is distinct from the output-and-reflection roster for which the uniform round bound is still open.

The [Lean draft](DiagonalLocalPower.lean) contains 14 declarations. The [ledger](diagonal-local-power.tsv) records 22 mathematical obligations. Pinned compilation and axiom replay passed. Typesetting and independent review remain pending for this block.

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

After integrating the prerequisite proofs through Section 16.135 into the canonical module, reproduce this block in the pinned environment by running `lake build MathBooks.Forcing` and `lake env lean library/05-graduate/foundations/F9/draft/chapters/DiagonalLocalPower.lean`. Replay the axiom query for each fully qualified declaration in the ledger.

The [pinned proof replay](https://github.com/AItoBit/math-books/actions/runs/53268167350) compiled all 14 declarations for 22 inventoried obligations in this block against the reviewed manuscript through Section 16.110 and the staged prerequisite blocks. The [audited revision](https://github.com/AItoBit/math-books/commit/9fff3b6a74b8de37f3acea1e06289d6776e0e43f) records the exact source and ledger hashes. The axiom allowlist remained unchanged.
