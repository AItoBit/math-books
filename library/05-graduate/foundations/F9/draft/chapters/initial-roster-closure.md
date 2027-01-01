# F9 · The initial roster and the enlarged roster

This continuation tests the four requirements left open by local closure. It gives exact proofs that the cut, power, search and output constructions preserve the countably branching presentations under the stated assumptions. It then constructs a roster containing every such request on the original list or its range and proves local closure of the enlargement. The distinction between the original and enlarged roster is part of the statement. In particular, this proof does not discharge the same-roster premise of Section 16.27.

| Sections | Mathematical inputs | Outcome |
| --- | --- | --- |
| 16.57–16.58 | Countable slot fibres, preservation along children, and the witness specification | Prove closure of the presentation property for four new operations. |
| 16.59–16.60 | Encoded requests, representation on free variables, and local roster closure | Produce the same exact trees as the named requests and include them in one extension. |
| 16.61 | Uncountability of binary branches and the value membership equivalence | Distinguish root countability, hereditary countability and equality of values with a worked example. |
| 16.62 | Single-slot membership, forced equality and existential density | Exhibit a quantified cut that changes when the domain gains one witness, with the input and parameters fixed. |

The six sections contain one four-star exercise and one five-star exercise, 21 inventory entries and 13 Lean declarations. The [candidate check](https://github.com/AItoBit/math-books/actions/runs/53211710231) compiled all 13 declarations and matched them to 21 ledger rows. The checkout first checked the digest of the local closure manuscript from the review artifact. Its proof source is unchanged by the subsequent copyedit. Render the new sections only after their Lean check and semantic review.

```sh
D=library/05-graduate/foundations/F9/draft
lake exe cache get Mathlib.Basic.Countable.Basic Mathlib.Order.Ideal Mathlib.Data.W.Basic Mathlib.SetTheory.ZFC.Basic
lake build MathBooks.Forcing
lake env lean "$D/chapters/InitialRosterClosure.lean"
```

The next mathematical question is whether exact trees for the old list can control the constructions over the expanded list. Compare the dependence on list positions in the power and search names with the use of the quantifier domain in cuts and outputs. A stage-by-stage union alone does not establish exact closure under a construction that reads the final list. The four fixed-input proofs above make the remaining diagonal step explicit.

The next step is to check the prose and Lean correspondence and allocate pages for these six sections within the 510-page budget. Test exact invariance of cut trees for quantifier-free tests by induction on the formula. The quantified example rules out that invariance for unrestricted tests. For output trees, account separately for the possible change of the domain from which the witness is selected. These are parts of, rather than a solution of, same-roster closure.
