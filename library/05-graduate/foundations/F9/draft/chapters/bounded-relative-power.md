# F9 · The uniform round bound for Power

Sections 16.128–16.131 give a necessary and sufficient condition for the internal power witness at a fixed admitted input. They then transfer it to forcing of the power sentence. The [Lean draft](../../../../../../MathBooks/Forcing.lean) contains five declarations, including the two parts of a five-star exercise with separate hints and a worked solution. The [inventory](../obligations.tsv) records 13 obligations. The pinned standalone compilation and axiom replay passed.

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
lake env lean library/05-graduate/foundations/F9/draft/proofs/Audit.lean
```

Replay one fully qualified Lean axiom query per declaration. Before starting that check, collect the existing format review and inductive-audit results. The [format preview](https://github.com/AItoBit/math-books/actions/runs/53268211941) verified print pages and listing parity. Independent review remains pending.

## Author review of Sections 16.120–16.131

These are author checks on the manuscript source. The validation run and independent mathematical review remain separate.

| Review | Evidence and limits |
| --- | --- |
| Mathematical correctness | Checked the two inclusions for the successor test. Reverse membership is ruled out by irreflexivity. The round equivalence uses transitivity and uniform truth only in the directions that require them. |
| Logical architecture | The stage membership formula precedes transitivity and comparability. The forcing criterion depends on a stored name and the earlier exact membership test. No bound is assumed in the necessary direction. |
| Pedagogical quality | The stopped domain and the unbounded successor domain use the same inductive input. The forcing example then exposes the limit of reusing the ordinal witness. |
| Proof quality | Both directions of the stage criterion are explicit. The forward proof follows children of the witness. The reverse proof identifies each named subset as an intersection. |
| Exercises | Sections 16.125 and 16.130 ask the reader to vary the domain or proposed round. Each supplies a conceptual hint and a separate strategy. |
| Solutions | Rechecked the obstruction by testing the input at its own witness. Rechecked the negative stage criterion by taking the proposed bound itself as the index of the missing subset. |
| Lean 4 | Source and ledger names were compared mechanically. Pinned elaboration and the dependency audit passed in the replay linked below. |
| Counterexamples and boundary cases | The stopped domain retains Infinity. The successor domain fails Pairing. The singleton of the ordinal 1 supplies an admitted subset outside the ordinal successor in the actual combined roster. |
| Editorial quality | The text distinguishes an ambient powerset, a relative witness, and the ordinal successor, and states separately which object each example excludes. |
| Visual quality | Source diagrams show the two domains and the directions of the round criterion. The author reviewed the rendered print pages and the edition check compared their listings. Independent visual review remains open. |
| Bibliography | The arguments use the book's previously established set and roster results. The cross-references were checked against the source section numbers. The final bibliography audit remains pending. |
| Final publication audit | The draft is still missing verification and layout for these sections. The exact unresolved mathematical obligation is the existence or failure of the uniform round bound at the inductive collector. No release score has been assigned to the unfinished blocks. |

The [pinned combined proof replay](https://github.com/AItoBit/math-books/actions/runs/53261717440) compiled all 5 declarations for 13 inventoried obligations in this block against the reviewed manuscript through Section 16.110. Its [workflow at the audited revision](https://github.com/AItoBit/math-books/blob/30ae271fe3fba2350db595407403a24720c42ece/.github/workflows/f9-followup-check.yml) records the source digest and axiom allowlist. The [format preview](https://github.com/AItoBit/math-books/actions/runs/53268211941) passed typesetting and rendered listing parity for this block.
