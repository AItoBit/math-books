# F9 · The effect of enlarging the domain of a test

Sections 16.63–16.67 contain nine Lean declarations and 15 inventoried obligations, with a five-star exercise. This block builds on the quantified cut example in Section 16.62. Its signed syntactic fragment gives a direction of transfer under domain inclusion. Quantifier-free cuts agree even as exact trees over unrelated domains. Outputs can still change with an atomic test because supplying a witness is a separate use of the domain.

| Sections | Dependencies | Outcome |
| --- | --- | --- |
| 16.63–16.64 | Formula syntax, existential density and refutation | Distinguish the two directions of domain inclusion, including sign reversal. |
| 16.65–16.66 | Signed forcing, slot tables and value membership | Prove equality of the exact quantifier-free cut trees and directed inclusion of signed cut values. |
| 16.67 | Single-slot membership, forced equality to the leaf and the selected output witness | Compare two domains with the same assignment, yielding equal cuts and different output values. |

```sh
D=library/05-graduate/foundations/F9/draft
lake exe cache get Mathlib.Basic.Countable.Basic Mathlib.Order.Ideal Mathlib.Data.W.Basic Mathlib.SetTheory.ZFC.Basic
lake build MathBooks.Forcing
lake env lean "$D/chapters/DomainDependence.lean"
```

Audit the declarations and compare the English proof steps with the Lean proofs before rendering the block. When allocating its pages within the 510-page budget, keep the full induction and the output exercise adjacent to their explanations. The next step is to use the exact quantifier-free invariance in an increasing roster that is closed under those cuts at its final range. Neither direction of forcing monotonicity alone gives syntactic closure for the rest of the requests in Section 16.27.
