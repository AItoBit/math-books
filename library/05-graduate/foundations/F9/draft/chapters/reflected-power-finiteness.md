# F9 · Classify witnesses by the size of the input

Sections 16.151–16.155 extend the argument for the indexed ordinal collector to arbitrary named inputs. The filter must meet every dense set when truth is transported to the branching ambient domain. The finite direction has the weaker filter hypothesis already used in Section 16.110.

| Sections | Learning goal | Earlier results |
| --- | --- | --- |
| 16.151 | Preserve distinct values when choosing their original name slots | 6.22 |
| 16.152 | Reuse the slot labels and recover the bits from membership | 6.22, 16.51 |
| 16.153 | Compare the number of admitted subsets and the size of one proposed witness | 12.19, 16.145 |
| 16.154–16.155 | Read finiteness from the power specification and from successor-round coverage | 10.42, 16.110, 16.130, 16.148 |

```mermaid
flowchart TD
  A["Infinite value and distinct live slots"] --> B["An injection of branches into admitted subsets"]
  B --> C["No ambient power witness"]
  C --> D["Reflect the restriction to the original roster"]
  E["Finite input and its admitted powerset"] --> F["Characterize successor-round coverage"]
  D --> F
```

The exercise has two hints, a five-star rating and a complete solution. The all-false branch gives the empty subset. The argument compares ambient values under the same filter. Its theorem only concerns the roster and filter stated in the hypotheses.

The argument is included in the [canonical source](../../../../../../MathBooks/Forcing.lean). The [ledger](../obligations.tsv) records its 21 obligations. The [pinned Lean replay](https://github.com/AItoBit/math-books/actions/runs/53280680220) audited ten declarations. Build the canonical source with `lake build MathBooks.Forcing` and replay its dependency inventory with `lake env lean library/05-graduate/foundations/F9/draft/proofs/Audit.lean`. The [format preview](https://github.com/AItoBit/math-books/actions/runs/53281036082) passed PDF, HTML and EPUB checks with strict EPUBCheck. The [native Verso check](https://github.com/AItoBit/math-books/actions/runs/53284899253) compared the listings from the same immutable source. The [author print review](https://github.com/AItoBit/math-books/actions/runs/53281036174) inspected 24 selected pages. The [integrated independence conclusion](roster-power-independence.md) contrasts the original roster with the ambient reading of the same base.
