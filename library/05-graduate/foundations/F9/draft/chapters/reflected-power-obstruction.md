# F9 · The power obstruction in the original roster

Sections 16.145–16.150 compare the original output-and-reflection roster with the ambient collection of countably branching names. Every ambient value has countably many members. Nonetheless the ambient domain admits a distinct subset of the ordinal collector for each branch. The power specification at a proposed witness transfers to the ambient domain when the filter meets every dense test. This gives a counterexample at the original roster over the natural numbers in their usual order, for every seed list, and specifies a missing subset at every successor round.

| Sections | Learning goal | Earlier results |
| --- | --- | --- |
| 16.145–16.146 | Separate countable members from the supply of different ambient subsets | 6.22, 12.19, 16.53, 16.115 |
| 16.147 | Refute an internal power witness by an injection from branches | 12.19, 16.115 |
| 16.148–16.149 | Transport the power specification of a proposed original-roster witness | 10.42, 16.28, 16.73, 16.89 |
| 16.150 | Realize the verified fragment and obtain missing subsets in the actual successor rounds | 16.102, 16.130 |

```mermaid
flowchart TD
  A["Every ambient value has countably many members"] --> C["No ambient power witness at the collector"]
  B["Every branch has a distinct ambient subset"] --> C
  D["Dense reflection and truth in the same filter"] --> E["No power witness in the original roster"]
  C --> E
  E --> F["A missing subset in each successor round"]
```

The exercise has two hints, a five-star rating and a complete solution. The scope of the general theorem is explicit: the common filter must meet every dense set. Uniform truth for the small roster alone is insufficient for the transfer. The verified fragment is the theory stated in Section 16.102.

Replay the [Lean draft](ReflectedPowerObstruction.lean) with `lake env lean library/05-graduate/foundations/F9/draft/chapters/ReflectedPowerObstruction.lean` after building the repository's `MathBooks.Forcing` module, then audit the fully qualified declarations in the [ledger](reflected-power-obstruction.tsv). The [pinned Lean replay](https://github.com/AItoBit/math-books/actions/runs/53274729451) audited 11 declarations against 20 inventoried obligations, without dependencies beyond `propext`, `Classical.choice` and `Quot.sound`. The [validated print trial](https://github.com/AItoBit/math-books/actions/runs/53274729471) contains 510 pages, 630 section anchors and listings and 182 solution targets. The [author visual review](https://github.com/AItoBit/math-books/actions/runs/53274911118) inspected 20 selected pages, including pages 494–500. One proof has a dedicated listing page. Native Verso and independent editorial review for this continuation still need to be verified.

The [assembled edition preview](https://github.com/AItoBit/math-books/actions/runs/53275022033) compiled the canonical source through Section 16.150, confirmed 1,337 declarations for 1,552 inventoried obligations, matched all 630 listings in PDF, HTML and EPUB, and passed strict EPUBCheck. The candidate PDF is byte-identical to the visual review. The candidate source SHA-256 is `e41cb321806cb8185f534bcaa09245cb132f822eeb923bd532cdfd65ed906dba`. After the integrated edition check finishes, use the immutable review archive from that run to check `lake build :literateHtml` and compare the native Verso listings with the already verified editions before promoting the candidate.
