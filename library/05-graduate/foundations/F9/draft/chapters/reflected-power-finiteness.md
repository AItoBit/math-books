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

The [Lean draft](ReflectedPowerFiniteness.lean) contains ten declarations linked to [21 inventoried obligations](reflected-power-finiteness.tsv). Use the audited canonical source through Section 16.150, run `lake build MathBooks.Forcing`, then run `lake env lean library/05-graduate/foundations/F9/draft/chapters/ReflectedPowerFiniteness.lean`. Replay the fully qualified declarations in the ledger with `#print axioms`. The [pinned Lean replay](https://github.com/AItoBit/math-books/actions/runs/53280680220) compiled the ten declarations and checked their dependencies against the existing allowlist. The [print trial](https://github.com/AItoBit/math-books/actions/runs/53280753596) verified 510 pages, 635 section anchors and listings and 183 worked-solution targets. The contents occupies eight pages with the same 9-point type and 9.6-point leading. The body retains the previous type sizes and US Legal dimensions. Section 16.152 has a dedicated listing page. The author inspected all 24 pages of [the visual sample](https://github.com/AItoBit/math-books/actions/runs/53281036174), including every page of the new sections. The exact visual PDF SHA-256 is `ff230448e4d1f87acd41a3fcaa4d04c1d8a0d1c1d0ee4ad1e007401e803073b4`.


The [assembled edition preview](https://github.com/AItoBit/math-books/actions/runs/53281036082) verifies the next source bound to this PDF and the EPUB and HTML exports. Native Verso and independent editorial review for Sections 16.151–16.155 remain separate. The native Verso build for the canonical source through Section 16.150 is recorded in [the checkpoint](https://github.com/AItoBit/math-books/actions/runs/53279461564/job/164998680039).
