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

The [Lean draft](ReflectedPowerFiniteness.lean) contains ten declarations linked to [21 inventoried obligations](reflected-power-finiteness.tsv). Use the audited canonical source through Section 16.150, run `lake build MathBooks.Forcing`, then run `lake env lean library/05-graduate/foundations/F9/draft/chapters/ReflectedPowerFiniteness.lean`. Replay the fully qualified declarations in the ledger with `#print axioms`. Lean replay, layout, format parity and independent review are pending for this block.
