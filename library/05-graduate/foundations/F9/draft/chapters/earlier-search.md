# F9 · A transversal from an earlier search list

Sections 16.94–16.103 develop the disjoint-block choice argument for the roster that already forces Separation and Replacement. The draft has 14 Lean declarations and 28 inventoried obligations, including two graded exercises with two hints each and worked solutions.

| Sections | Role | Earlier results |
| --- | --- | --- |
| 16.94–16.95 | Transfer truth of the finite first-hit test from the final roster to an earlier list | Sections 10.98 and 16.65 |
| 16.96 | Read both directions of membership in the earlier search value | Sections 10.99–10.101 |
| 16.97 | Locate the earlier closed range, the search list and its tree inside the final roster | Sections 16.60, 16.76 and 16.87 |
| 16.98–16.99 | Verify value-domain Choice and force its displayed sentence on the common roster | Sections 10.95, 10.108 and 16.93 |
| 16.100–16.103 | Keep local closure, assemble the forced fragment and obtain one transitive reading | Sections 16.11, 16.24, 16.56 and 16.93 |

The earlier range S is closed under children, so its value domain is transitive. This places blocks and their members in one search list J even when later rounds add further names. The first-hit formula is quantifier-free. Its truth can therefore be borrowed from uniform truth on the final roster. A related but different requirement would be to contain the exact search tree computed with the final enumeration. The present argument uses the earlier enumeration and still establishes the same Choice sentence.

```mermaid
flowchart LR
  S["Child-closed earlier range"] --> J["Search list containing earlier names"]
  J --> O["Stored search tree"]
  J --> F["Quantifier-free first-hit tests"]
  T["Uniform truth on the final roster"] --> F
  F --> V["Transversal in the value domain"]
  O --> V
```

## Checkpoint

These sections and their inventory now occur in the canonical manuscript and book ledger. The standalone audit used the earlier canonical manuscript through Section 16.93. The standalone replay uses the repository toolchain and the following commands. The validation workflow also audits each declaration against the ledger.

```sh
lake exe cache get Mathlib.Basic.Countable.Basic Mathlib.Order.Ideal Mathlib.Data.W.Basic Mathlib.SetTheory.ZFC.Basic
lake build MathBooks.Forcing
lake env lean library/05-graduate/foundations/F9/draft/proofs/Audit.lean
``` The layout, full repository check, and independent review remain pending. A separate construction is still needed for the relative power set.


The [pinned per-declaration audit](https://github.com/AItoBit/math-books/actions/runs/53244085076) compiled all 14 declarations against 28 inventoried obligations at 4c51969d5fd1a1cc63631b50f0028bde21763490. The SHA-256 check tied the audit to the reviewed edition through Section 16.93. Only the permitted standard axioms were reported. The cast in the block-coverage proof was made explicit after the first Lean attempt, without changing its statement. The [edition job](https://github.com/AItoBit/math-books/actions/runs/53248931795) rendered and audited the sections in all four formats. The author checked the 32 rendered review pages, including all ten new pages, both contents pages, the updated solution index, and the recomposed spreads. The displayed listings and continuation headers stayed within the page margins. The [next block](relative-power.md) treats the power-set coverage criterion and the finite-input case.
