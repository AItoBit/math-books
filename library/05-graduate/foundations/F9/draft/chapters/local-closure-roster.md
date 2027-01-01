# F9 · Local closure candidate through Section 16.56

This block returns to the simultaneous closure question in Section 16.27. It constructs one explicit countable roster with exact syntactic closure under children, pairing and union. It also contains an indexed ordinal collector at each guard. A separate comparison proves equality of values with the ordinary collector when the guard is accepted, and transfers the infinity sentence. The candidate tracks 26 textual obligations and 25 Lean declarations in six sections, including one five-star exercise with a constant-leaf example.

| Sections | Dependencies | Outcome |
| --- | --- | --- |
| 16.51–16.52 | Name trees and paths in Chapters 6 and 10 | Control slot countability for leaves, pairs and unions. |
| 16.53 | Finite ordinals and the collector in Sections 10.44–10.50 | Replace an unspecified representative by explicit finite slot types for each stage. |
| 16.54–16.55 | Encodings from Chapter 4 and slot inheritance | Schedule local requests, retain every previous output and put all stages on one roster. |
| 16.56 | Uniform supply in Section 9.37 and sentence transfers in Chapter 10 | Force pairing, union and infinity over the constructed roster. |

The schedule uses the same name tree for an input retained at a later stage, even when its index changes. The proof of pairing depends on that distinction. The existence of a slot code uses optional slots, so a leaf can participate in the schedule. The collector proof compares values, and does not identify the two syntactic names.

```sh
D=library/05-graduate/foundations/F9/draft
lake exe cache get Mathlib.Basic.Countable.Basic Mathlib.Order.Ideal Mathlib.Data.W.Basic Mathlib.SetTheory.ZFC.Basic
lake build MathBooks.Forcing
lake env lean "$D/chapters/LocalClosureRoster.lean"
```

The [first Lean check](https://github.com/AItoBit/math-books/actions/runs/53204835734) identified the required dependent elimination at the leaf and the missing countability instances for options and dependent sums. The retry uses the pinned countability module without weakening the verification options.

The [retry](https://github.com/AItoBit/math-books/actions/runs/53205234901) compiled the 25 declarations and checked their type and dependency inventories against the 26 ledger rows on `a1de8e3`. This author check covers the local closure block. Then review each statement against the inventory, including the empty-slot case and the case where the two pair inputs enter at different stages. For the next mathematical step, test whether the same-roster power and search names can be approximated by a compatible sequence of exact output names. The current schedule only applies to operations on named inputs whose results do not depend on the complete roster. Cut and output closure over the complete range are separate obligations.

## Next print and semantic review

| Sections | Provisional pages | Material |
| --- | ---: | --- |
| 16.51–16.52 | 2 | Recursive branching property, leaf and pair cases, and union-slot proof |
| 16.53 | 2 | Indexed ordinal and collector, with their value proofs |
| 16.54 | 2 | Encoding and decoding of local requests, including absent slots |
| 16.55 | 3 | Retention, pairing at a common stage and the exact closure theorem |
| 16.56 | 2 | Worked exercise and the constant-leaf test |

This is an allocation for the next layout pass. The candidate has no rendered page count. To keep the 510-page budget, compare new openings with nearby arguments and reflow selected pages only after measuring the current PDF. Keep the token sequence and the proof steps complete. If the roster proof needs more than one listing page, give its stage and closure arguments distinct labeled positions and check every extracted listing against Lean.

```mermaid
flowchart LR
  S["Name s at stage k"] --> M["Retain both at stage max(k,m)"]
  T["Name t at stage m"] --> M
  M --> R["Pair request at the next stage"]
  R --> L["Stage-entry code in the final roster"]
```

The two inputs need not occur at the same stage. Retention brings them to a common stage before pairing. The same argument for one input needs only its first known occurrence.
