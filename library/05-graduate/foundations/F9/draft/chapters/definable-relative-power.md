# F9 · Collecting uniformly defined approximations

Sections 16.136–16.139 identify a concrete way to turn an external sequence of power approximations into an admitted set. If one internal formula with admitted parameters defines the sequence on the finite ordinals, Replacement collects its range and Union gives the witness. The converse uses the constant sequence at a known witness. This makes precise which internal definability claim would suffice and which uses the witness already.

The [canonical Lean module](../../../../../../MathBooks/Forcing.lean) contains this block's five declarations. The [ledger](../obligations.tsv) records eleven obligations. Pinned compilation and axiom replay passed. The [format preview](https://github.com/AItoBit/math-books/actions/runs/53273450236) passed typesetting and listing comparisons. Independent review remains pending.

| Sections | Learning goal | Earlier results |
| --- | --- | --- |
| 16.136–16.137 | Use the formula's single-valued image to collect all approximants | 10.44, 16.85, 16.134 |
| 16.138 | Define the constant sequence using an equality atom with an admitted parameter | 9.1, 16.112, 16.137 |
| 16.139 | Compare the formula criterion with the covering successor round | 16.100, 16.130, 16.138 |

```mermaid
flowchart TD
  F["One internal formula defines the sequence"] --> R["Replacement admits its range"]
  R --> U["Union supplies the power witness"]
  B["A successor round covers admitted subsets"] --> U
  U --> C["A definable constant covering sequence"]
```

The exercise has two hints, a four-star rating, a worked solution and a Lean formalization. The [next block](reflected-power-obstruction.md) proves that the original roster has a round gap for the specified fully generic reading. The formula formulation does not assert that the previously constructed external round sequence has an internal definition.

In the pinned environment run `lake build MathBooks.Forcing` and `lake env lean library/05-graduate/foundations/F9/draft/proofs/Audit.lean` to rebuild and replay the integrated edition.

The [pinned proof replay](https://github.com/AItoBit/math-books/actions/runs/53268167350) compiled all 5 declarations for 11 inventoried obligations in this block against the reviewed manuscript through Section 16.110 and the staged prerequisite blocks. The [audited revision](https://github.com/AItoBit/math-books/commit/9fff3b6a74b8de37f3acea1e06289d6776e0e43f) records the exact source and ledger hashes. The axiom allowlist remained unchanged.
