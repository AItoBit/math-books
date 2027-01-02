# F9 · A closing independence argument for Power

Sections 16.156–16.159 use the original natural-number roster to read the denial of Power. The positive reading uses the ambient domain. The two readings have the same base: the fixed roster fragment plus the separation and replacement schemes with the previously specified index conventions.

| Sections | Learning goal | Earlier results |
| --- | --- | --- |
| 16.156 | Turn the obstruction at one admissible input into forcing the sentence's denial | 9.14, 10.43, 16.149, 16.150 |
| 16.157 | Assemble two readings of one precisely stated fragment | 16.11, 16.25, 16.32, 16.102 |
| 16.158–16.159 | Use opposite readings for independence and restrict them to a subtheory | 16.3, 16.8, 16.20, 16.21 |

```mermaid
flowchart TD
  A["Ambient reading with Power"] --> C["Base fails to entail the denial"]
  B["Natural-number roster with the denial"] --> D["Base fails to entail Power"]
  A --> E["Positive extension is consistent"]
  B --> F["Negative extension is consistent"]
```

The exercise has two hints, a four-star rating and a complete solution. The two different value domains interpret the same language. The positive and negative readings are used only for the stated base and its subtheories.

The [Lean draft](RosterPowerIndependence.lean) contains seven declarations linked to [17 inventoried obligations](roster-power-independence.tsv). Build the reviewed canonical source through Section 16.155 with `lake build MathBooks.Forcing`, then run `lake env lean library/05-graduate/foundations/F9/draft/chapters/RosterPowerIndependence.lean`. Replay the declarations with `#print axioms`. Lean replay, final layout, listing parity and independent review remain to be verified for this block.
