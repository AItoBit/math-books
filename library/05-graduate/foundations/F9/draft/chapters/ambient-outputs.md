# F9 · Ambient output names and Replacement

Sections 16.81–16.85 draft seven Lean declarations against fifteen inventoried obligations, with a five-star exercise, two hints and a complete solution. They use the reflection criterion from Section 16.73. The statements distinguish a position in an output tree, the particular child chosen at that position, and the set obtained by evaluation.

| Sections | Main mathematical dependency | Intended result |
| --- | --- | --- |
| 16.81–16.82 | Forcing agreement under dense reflection and closure under children | Transport an eligible position to the ambient domain and recover admission of its chosen child from the output tree. |
| 16.83–16.84 | The filter laws, uniform truth and single-valuedness inside the smaller domain | Verify the image in both directions and compare evaluated outputs. |
| 16.85 | Parameter lifting and exactness of that image | Derive the Replacement scheme from admission of precomputed ambient outputs. |

The argument uses closure under children twice, once for the input child and once for the child chosen in the ambient output. In the reverse image direction, single-valuedness is applied after both values have been shown to belong to the smaller value domain. No equality of the two output trees is asserted. The theorem about Replacement takes ambient output membership as a hypothesis. The next construction must put those outputs in the reflected roster before using that theorem there.

## Checkpoint

The [Lean draft](AmbientOutputs.lean) and [obligation ledger](ambient-outputs.tsv) are staged for review. The dependency is the canonical manuscript through Section 16.80 or its clean preview checkout. Replay with `lake build MathBooks.Forcing` followed by `lake env lean library/05-graduate/foundations/F9/draft/chapters/AmbientOutputs.lean`. The [pinned Lean audit](https://github.com/AItoBit/math-books/actions/runs/53236309931) compiled and audited all seven declarations against 15 obligations using the digest-verified manuscript. The [outer roster construction](output-roster.md) continues from this block. The render and publication checks for these sections are pending.
