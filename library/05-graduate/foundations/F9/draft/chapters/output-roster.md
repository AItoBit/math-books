# F9 · A roster containing its ambient outputs

Sections 16.86–16.93 develop the construction needed by the ambient output criterion. They contain 17 Lean declarations for 25 inventoried obligations, with a five-star exercise, two hints and a worked solution. The range is countable by its explicit enumeration.

| Sections | Mathematical step | Dependency |
| --- | --- | --- |
| 16.86–16.87 | Add the ambient output requests and reconsider the resulting list with inner witness reflection | Sections 16.58 and 16.75–16.76 |
| 16.88–16.89 | Bound the free registers by one outer round and reflect an ambient witness in the successor | Sections 9.31 and 16.78 |
| 16.90–16.91 | Establish child closure, ambient output membership and semantic Replacement | Sections 16.26c, 16.79 and 16.85 |
| 16.92–16.93 | Keep exact quantified cuts and force the Separation and Replacement instances in the same roster | Sections 10.35, 10.87 and 16.74–16.80 |

```mermaid
flowchart LR
  A["Round k"] --> B["Retain entries and add ambient outputs"]
  B --> C["Apply witness reflection"]
  C --> D["Round k + 1"]
  D --> E["Enumerate the union"]
```

The two levels of iteration are used separately. Inner reflection handles witnesses within a successor, while the outer enumeration schedules the dependencies of fresh output requests. The comparison for quantified cuts uses exact tree equality. Replacement instead follows from the ambient tree and the equality of image values. Power and first-hit search computed from the final enumeration remain open, as does exact closure under the output tree computed using the final roster.

## Checkpoint

The [Lean draft](OutputRoster.lean) and [obligation ledger](output-roster.tsv) are staged with [the first output block](ambient-outputs.md). The standalone audit concatenates the two continuations after importing the digest-verified canonical edition through Section 16.80. This preserves declaration order and avoids duplicating proof bodies. Render the new sections only after this check passes.

The [pinned combined audit](https://github.com/AItoBit/math-books/actions/runs/53236799938) checked Sections 16.81–16.93 at `c61d210c1acf964a3dd29fb08a3e3c2718dba9e4` against the digest-verified Section 16.80 source. It compiled and audited 24 declarations against 40 obligations. The only reported axioms are the permitted standard axioms `propext`, `Quot.sound` and `Classical.choice`. These two continuations remain outside the rendered editions. The next layout must reserve space for all thirteen sections and the two worked solutions, rerender the four formats and replay the proof inventory.
