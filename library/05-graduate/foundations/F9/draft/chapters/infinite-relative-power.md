# F9 · Relative subsets at an inductive input

This continuation contains Sections 16.111–16.119, including two graded exercises with two hints apiece and worked solutions. The [Lean source](../../../../../../MathBooks/Forcing.lean) lists 21 declarations. The [ledger](../obligations.tsv) records 37 mathematical obligations. These counts describe the draft. The pinned compile and axiom replay passed. Edition checks passed for the integrated block.

| Sections | Learning goal | Prerequisites |
| --- | --- | --- |
| 16.111–16.113 | Characterize internal power witnesses by admission of the relative powerset, and test stability when the domain grows | 10.37–10.43 |
| 16.114 | Build a transitive domain that contains all subsets of an input but misses their collection | 10.37, 16.112 |
| 16.115–16.116 | Encode Boolean branches in an inductive set and exclude its ambient powerset from a countable transitive domain | 10.46–10.48, 12.19, 16.100–16.101 |
| 16.117–16.119 | Derive one stage bound from a power witness, then refute it under the diagonal admission hypothesis | 16.79, 16.87, 16.112 |

```mermaid
flowchart TD
  T["Transitivity"] --> W["Unique relative power witness"]
  W --> B["One successor round for all admitted subsets"]
  E["An admitted diagonal for that round"] --> F["A subset missing from that round"]
  B --> C["Contradiction"]
  F --> C
```

The general admission question remains open for the combined roster. The obstruction in Section 16.119 assumes admission of each round's external diagonal. The available separation scheme only uses internal parameters. Section 16.116 rules out the ambient powerset at the indexed inductive object, while leaving its relative powerset undecided.

## Reproduction

Run in a clean checkout with the repository toolchain and pinned Mathlib. The block uses the canonical Forcing module through Section 16.110 and Mathlib's countability lemmas.

```sh
lake exe cache get Mathlib.Basic.Countable.Basic Mathlib.Order.Ideal Mathlib.Data.W.Basic Mathlib.SetTheory.ZFC.Basic Mathlib.Data.Set.Countable
lake build MathBooks.Forcing
lake env lean library/05-graduate/foundations/F9/draft/proofs/Audit.lean
```

The next obligation is to compile the entire block and replay the axiom query for each ledger declaration. Integration will then require the rendered parity checks, semantic review, and a measured print layout.

The [pinned combined proof replay](https://github.com/AItoBit/math-books/actions/runs/53261717440) compiled all 21 declarations for 37 inventoried obligations in this block against the reviewed manuscript through Section 16.110. Its [workflow at the audited revision](https://github.com/AItoBit/math-books/blob/30ae271fe3fba2350db595407403a24720c42ece/.github/workflows/f9-followup-check.yml) records the source digest and axiom allowlist. The [format preview](https://github.com/AItoBit/math-books/actions/runs/53268211941) passed typesetting and rendered listing parity for this block.
