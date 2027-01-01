# F9 · The effect of enlarging the domain of a test

Sections 16.63–16.71 contain 19 Lean declarations and 25 inventoried obligations, with a five-star exercise and a four-star exercise. This block builds on the quantified cut example in Section 16.62. Its signed syntactic fragment gives a direction of transfer under domain inclusion. Quantifier-free cuts agree even as exact trees over unrelated domains. Outputs can still change with an atomic test because supplying a witness is a separate use of the domain. The final sections iterate the roster extension and prove closure of the final range under its own quantifier-free cuts as exact trees.

| Sections | Dependencies | Outcome |
| --- | --- | --- |
| 16.63–16.64 | Formula syntax, existential density and refutation | Distinguish the two directions of domain inclusion, including sign reversal. |
| 16.65–16.66 | Signed forcing, slot tables and value membership | Prove equality of the exact quantifier-free cut trees and directed inclusion of signed cut values. |
| 16.67 | Single-slot membership, forced equality to the leaf and the selected output witness | Compare two domains with the same assignment, yielding equal cuts and different output values. |
| 16.68–16.69 | Retention and the representation of staged requests | Encode a chain as one list and place each finite parameter list in a common round. |
| 16.70–16.71 | Free-register agreement, exact quantifier-free invariance and successor closure | Close the final roster under its own quantifier-free cuts and the local operations. |

```sh
D=library/05-graduate/foundations/F9/draft
lake exe cache get Mathlib.Basic.Countable.Basic Mathlib.Order.Ideal Mathlib.Data.W.Basic Mathlib.SetTheory.ZFC.Basic
lake build MathBooks.Forcing
lake env lean "$D/chapters/DomainDependence.lean"
```

The [first block check](https://github.com/AItoBit/math-books/actions/runs/53217966490) stopped at the pinned toolchain's deprecated conditional rewrite names. The retry uses the current rewrite names with the same statements and verification options.

The [retry](https://github.com/AItoBit/math-books/actions/runs/53218219338) compiled and audited all 19 declarations against the 25 ledger rows on `875df8c`. The check used the digest-verified manuscript through Section 16.62. Review the English proof steps against their declarations before rendering the block. When allocating its pages within the 510-page budget, keep the full induction and the output exercise adjacent to their explanations. The next mathematical step is to isolate the extra hypotheses that let a quantified cut remain the same tree after a domain enlargement. In particular, keep the full-round argument separate from the choice of a witness in the output tree. Neither direction of forcing monotonicity alone gives syntactic closure for the rest of the requests in Section 16.27.


## Next print and semantic review

| Sections | Provisional pages | Material |
| --- | ---: | --- |
| 16.63–16.64 | 3 | Sign rules and simultaneous forcing induction |
| 16.65–16.66 | 2 | Equality of quantifier-free cuts and transport of value membership |
| 16.67 | 2 | Worked output exercise with the two domains fixed in the displayed calculation |
| 16.68–16.69 | 3 | Increasing stages, their address code, and the finite parameter bound |
| 16.70–16.71 | 3 | Exact quantifier-free closure and the local closure exercise |

These are allocations for the next layout pass. The candidate itself has no rendered page count. For the stage proof, place the finite support argument beside the transition to the common round, then put the exact-cut comparison next to the proof that the tree survives in the limit. Use the same names at the corresponding places in the diagram and proof.

```mermaid
flowchart LR
  A["Input at round k"] --> M["Input and free parameters at round max(k,m)"]
  B["Free parameters at round m"] --> M
  M --> C["Exact cut at the successor"]
  C --> D["Same tree in the limit roster"]
```

The padded assignment changes only the unused registers. Quantifier-free invariance changes the test domain. These two equalities justify the last arrow independently.

