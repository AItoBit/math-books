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
lake env lean "$D/proofs/Audit.lean"
python3 "$D/print/build.py" --check
```

The canonical manuscript integrates this block. In particular, check the use of the assigned witness in the formula induction, the successor-round occurrence of the chosen name, and the difference between ambient table equality and equality of a chosen output presentation. The construction establishes the cut-closure clause and the indicated local properties. The power, search and output constructions on the final roster remain separate obligations in Section 16.27.

## Standalone Lean verification

The [pinned Lean run](https://github.com/AItoBit/math-books/actions/runs/53226076010) checked this source at `1fdb5c662880e20bf76c0059fd114779778dacd3` after a successful digest check of the reviewed manuscript through Section 16.71. It compiled and audited 23 declarations against 28 recorded obligations. The audit reported only the permitted standard axioms `propext`, `Quot.sound` and `Classical.choice`. The first run exposed local-definition elaboration errors, corrected without changing the statements. The [edition job](https://github.com/AItoBit/math-books/actions/runs/53231822648) replayed the integrated proof source in all four formats and passed EPUBCheck. The 39 review pages were inspected before retaining the immutable edition files.


## Layout planning record

| Sections | Provisional pages | Material |
| --- | ---: | --- |
| 16.72–16.74 | 4 | Direct and dense reflection, the equivalence proof, and its boundary example |
| 16.75–16.76 | 4 | Ambient requests, round retention, and the limit roster |
| 16.77–16.78 | 3 | Finite support and the witness picked at the encoded condition |
| 16.79–16.80 | 4 | Worked local closure exercise and exact quantified cut closure |

The provisional allocations guided the layout review. The verified PDF locates these sections on pages 489–500, with the longer code listings continued on their own pages. The inclusion, encodability, and noncomputable choice are explicit.

```mermaid
flowchart LR
  A["Parameters in the final roster"] --> B["Their free entries in one round"]
  B --> C["Ambient witness request"]
  C --> D["Chosen witness retained at the successor"]
  D --> E["Reflection over the final roster"]
```

A further useful test is to close the construction under the precomputed ambient output names and check whether this suffices for the Replacement sentence using forcing agreement and child closure. Even if that argument transfers the sentence, exact closure under the output construction computed with the final roster would be a separate statement. Agreement alone transfers only sentences the fixed ambient domain forces, so the power set hypothesis must be checked there or supplied by another argument.

