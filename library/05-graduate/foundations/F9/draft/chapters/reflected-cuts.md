# F9 · Reflection and closure under quantified cuts

Sections 16.72–16.80 contain 23 Lean declarations and 28 inventoried obligations, with a worked exercise and the quantified cut counterexample as a test of the reflection hypothesis. They characterize agreement of forcing by a dense witness criterion. The construction then gives a countable roster whose exact cut names belong to the same roster for arbitrary formulas, by reflecting witnesses from a fixed ambient domain of countably branching names.

| Sections | Mathematical inputs | Outcome |
| --- | --- | --- |
| 16.72–16.74 | Local density, assignment updates, forcing recursion and cut tables | Prove the exact reflection criterion and compare cut trees. Verify failure of reflection in the gated-domain example. |
| 16.75–16.77 | Countably branching cuts, encoded requests, finite parameter support and retention | Use the same ambient test domain at each round and bring every finite request into one later round. |
| 16.78 | Witness selection at a given condition and free-register agreement | Reflect individual witnesses from the ambient domain into the final range. |
| 16.79–16.80 | Local closure of successors, reflection and cut table equality | Prove local closure and exact closure under all quantified cuts over the final range. |

```sh
D=library/05-graduate/foundations/F9/draft
lake exe cache get Mathlib.Basic.Countable.Basic Mathlib.Order.Ideal Mathlib.Data.W.Basic Mathlib.SetTheory.ZFC.Basic
lake build MathBooks.Forcing
lake env lean "$D/chapters/ReflectedCuts.lean"
```

Audit the statements and dependencies before integrating this block. In particular, check the use of the assigned witness in the formula induction, the successor-round occurrence of the chosen name, and the difference between ambient table equality and equality of a chosen output presentation. The construction establishes the cut-closure clause and the indicated local properties. The power, search and output constructions on the final roster remain separate obligations in Section 16.27.
