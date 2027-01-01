# F9 · Draft continuation through Section 16.50

This candidate extends the discussion of stability for overlapping families. It is not part of the rendered edition. The [Lean candidate](OverlappingPairs.lean) and [obligation ledger](overlapping-pairs.tsv) contain three sections, including one five-star exercise, and five declarations for ten identified obligations.

| Section | Prerequisites | Outcome |
| --- | --- | --- |
| 16.48 | Omission certificates in Section 16.38 and infinitely many companions in Section 16.41 | Transfer unavoidable appearance to a larger family. |
| 16.49 | The inheritance lemma and the explicit sequence of later companions | Recover the whole list of values from first hits of all distinct pairs. |
| 16.50 | The pair-family theorem and the name-to-value comparison in Section 10.100 | Prove stability at every prefix with infinitely many branching blocks. Exhibit the failure of separation. |

The example tests the need for the separation hypothesis in Section 16.26w. The separate-block result cannot be applied after separation is dropped, even if each block has exactly two elements. Before typography, compare each quantifier in the exercise with the proof. In particular the list must include every value represented by the injective sequence, and the same range of names is used throughout. The exercise shows why pointwise unavoidability does not require either a singleton block or finite control of the blocks.

Reproduce the candidate's type and axiom check from the repository root with the pinned toolchain.

```sh
D=library/05-graduate/foundations/F9/draft
lake exe cache get Mathlib.Order.Ideal Mathlib.Data.W.Basic Mathlib.SetTheory.ZFC.Basic
lake build MathBooks.Forcing
lake env lean "$D/chapters/OverlappingPairs.lean"
```

Check the exact run on the pull request before counting these declarations as verified. If it passes, budget the new example within 510 pages and repeat the format checks. The review should then revisit the simultaneous closure assumption of Section 16.27, the whole-book inventory and the unresolved curriculum checks.
