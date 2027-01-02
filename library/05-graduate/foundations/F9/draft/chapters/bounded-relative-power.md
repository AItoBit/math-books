# F9 · The uniform round bound for Power

Sections 16.128–16.131 give a necessary and sufficient condition for the internal power witness at a fixed admitted input. They then transfer it to forcing of the power sentence. The [Lean draft](BoundedRelativePower.lean) contains five declarations, including the two parts of a five-star exercise with separate hints and a worked solution. The [inventory](bounded-relative-power.tsv) records 13 obligations. This is source pending compilation.

| Sections | Learning goal | Earlier results |
| --- | --- | --- |
| 16.128 | Locate a retained earlier-list power name around any selected round | 16.60, 16.87, 16.97 |
| 16.129 | Turn coverage of all admitted subsets in a single round into an internal witness | 16.104–16.105, 16.128 |
| 16.130 | Express witness failure as a missing subset at each round | 16.117, 16.129 |
| 16.131 | Read the condition's forced sentence in each eligible filter | 9.38, 10.43, 16.130 |

```mermaid
flowchart LR
  W["Internal power witness"] --> B["One round covers all admitted subsets"]
  B --> J["Stored earlier-list power name"]
  J --> W
```

The previous direction obtained a round bound by reading the witness's children. The new direction uses the power construction already in the roster. Thus name admission is available once the bound is proved. The remaining substantive question is whether such a bound exists at the indexed inductive input of the combined roster. The conditional diagonal obstruction in Section 16.119 gives a way to refute the bound if the needed diagonals can be shown to be admitted.

## Reproduction

The first two declarations reuse the exact reviewed membership criterion from Section 16.105. The equivalence also imports the child-reading theorem from Section 16.117. Compile this block once both prerequisites are in the canonical module, or run the staged Lean sources together in their numbered order during proof review.

```sh
lake exe cache get Mathlib.Basic.Countable.Basic Mathlib.Order.Ideal Mathlib.Data.W.Basic Mathlib.SetTheory.ZFC.Basic Mathlib.Data.Set.Finite.Lemmas Mathlib.Data.Set.Countable
lake build MathBooks.Forcing
lake env lean library/05-graduate/foundations/F9/draft/chapters/BoundedRelativePower.lean
```

Replay one fully qualified Lean axiom query per declaration. Before starting that check, collect the existing format review and inductive-audit results. Independent review, print pages for this draft block, and parity of its listings remain pending.