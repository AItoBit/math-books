# F9 · Ordinal successor domains and internal Power

Sections 16.120–16.127 compare two countable transitive domains containing the same inductive collector. The domain stopped at the collector fails Power. The domain closed under finite ordinal successors satisfies both Power and Infinity, but fails Pairing. The final section returns to the combined forcing roster and shows why the latter construction's witness does not work there.

The [Lean draft](OrdinalPower.lean) contains 19 declarations. The [ledger](ordinal-power.tsv) inventories 39 mathematical obligations. These counts describe the source. Lean replay and axiom checks passed. Semantic review and edition parity for this block remain pending.

| Sections | Learning goal | Earlier results |
| --- | --- | --- |
| 16.120–16.121 | Recognize the obstruction at a greatest object and identify the witness at a comparable transitive object | 10.37–10.43, 16.111–16.112 |
| 16.122–16.124 | Construct a countable successor domain and verify the readings of Power and Infinity | 10.46–10.50, 10.57 |
| 16.125–16.126 | Compare two domains at the same inductive input and locate the failure of Pairing | 10.15–10.16, 16.120–16.124 |
| 16.127 | Exhibit an admitted subset of the collector missed by its successor in the forcing roster | 16.100, 16.104–16.106, 16.116 |

```mermaid
flowchart TD
  C["Inductive collector"] --> S["Stop at the collector"]
  C --> U["Add every finite successor"]
  S --> N["No internal power at the collector"]
  U --> Y["Internal power at every admitted input"]
  U --> F["Pairing fails"]
```

The exercise has two hints, a four-star rating, and a complete solution. The two ordinal domains separate external countability from existence of internal power witnesses. The combined roster admits the singleton of the finite ordinal 1. This subset of the collector is outside its successor, so testing that successor cannot settle whether the roster admits the actual relative powerset.

## Reproduction

The source uses the existing canonical Forcing module through Section 16.110, with the same pinned Mathlib countability file as the inductive draft. From a clean checkout run:

```sh
lake exe cache get Mathlib.Basic.Countable.Basic Mathlib.Order.Ideal Mathlib.Data.W.Basic Mathlib.SetTheory.ZFC.Basic Mathlib.Data.Set.Countable
lake build MathBooks.Forcing
lake env lean library/05-graduate/foundations/F9/draft/chapters/OrdinalPower.lean
```

Append one fully qualified Lean axiom query per ledger declaration when replaying the check. The current review run covers Sections 16.104–16.119. Check that run before starting a separate replay for Sections 16.120–16.127. The general outstanding obligation is admission of the relative powerset at the indexed inductive value in the combined roster, or a proof that such admission fails under verified hypotheses.

The [pinned combined proof replay](https://github.com/AItoBit/math-books/actions/runs/53261717440) compiled all 19 declarations for 39 inventoried obligations in this block against the reviewed manuscript through Section 16.110. Its [workflow at the audited revision](https://github.com/AItoBit/math-books/blob/30ae271fe3fba2350db595407403a24720c42ece/.github/workflows/f9-followup-check.yml) records the source digest and axiom allowlist. Typesetting and rendered listing parity for this block remain pending.

The [pinned proof replay](https://github.com/AItoBit/math-books/actions/runs/53268167350) compiled all 19 declarations for 39 inventoried obligations in this block against the reviewed manuscript through Section 16.110 and the staged prerequisite blocks. The [audited revision](https://github.com/AItoBit/math-books/commit/9fff3b6a74b8de37f3acea1e06289d6776e0e43f) records the exact source and ledger hashes. The axiom allowlist remained unchanged.
