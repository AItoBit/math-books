# F9 · Collecting the earlier power approximations

Sections 16.132–16.135 assemble admitted approximations at arbitrarily late indices and identify their ambient union. They separate the availability of the approximation sequence member by member from admission of its range as one object. The [Lean draft](../../../../../../MathBooks/Forcing.lean) contains six declarations. The [ledger](../obligations.tsv) records fourteen obligations. The pinned standalone compilation and axiom replay passed. The integrated edition passed the listing comparison.

| Sections | Learning goal | Earlier results |
| --- | --- | --- |
| 16.132 | Build admitted approximations and prove arbitrarily late coverage | 16.104, 16.128–16.130 |
| 16.133–16.134 | Identify the ambient union and turn an admitted range into an internal witness | 10.19, 16.111–16.112 |
| 16.135 | Derive the missing collection and arbitrarily late omissions under failure of Power | 16.132–16.134 |

```mermaid
flowchart TD
  A["Earlier admitted approximations"] --> C["Every admitted subset occurs"]
  C --> U["Ambient union equals relative powerset"]
  R["Range admitted as one object"] --> W["Internal union witness"]
  U --> P["Internal power witness"]
  W --> P
```

The exercise has two hints, a five-star rating, and a worked solution. The argument does not infer a set of approximations from an external sequence. The unresolved obligation is to show a uniform round bound, or an equivalent collection principle, for the indexed inductive input, or to show that the bound fails for a specified verified roster and filter.

When the canonical module contains the prerequisite declarations through Section 16.131, run `lake build MathBooks.Forcing` and `lake env lean library/05-graduate/foundations/F9/draft/proofs/Audit.lean` in the same pinned checkout. Replay one fully qualified Lean axiom query per ledger declaration. The native layout, PDF pages, and independent mathematical review for this new block have not been measured.

The [pinned combined proof replay](https://github.com/AItoBit/math-books/actions/runs/53261717440) compiled all 6 declarations for 14 inventoried obligations in this block against the reviewed manuscript through Section 16.110. Its [workflow at the audited revision](https://github.com/AItoBit/math-books/blob/30ae271fe3fba2350db595407403a24720c42ece/.github/workflows/f9-followup-check.yml) records the source digest and axiom allowlist. The [format preview](https://github.com/AItoBit/math-books/actions/runs/53268211941) passed typesetting and rendered listing parity for this block.
