# F9 · Relative power coverage and finite input witnesses

Sections 16.104–16.110 contain 10 Lean declarations for 20 inventoried obligations, with a four-star exercise, two hints and a worked counterexample.

| Sections | Role | Earlier results |
| --- | --- | --- |
| 16.104–16.105 | Transport a trim from an earlier list and characterize exactly what its power value enumerates | Sections 10.37–10.41 and 16.65 |
| 16.106 | Show that naming every element of the input does not guarantee coverage of its subsets | Section 10.46 |
| 16.107–16.108 | Construct insertion names and prove closure under finite collections of admitted objects | Sections 10.15, 10.19 and 16.100 |
| 16.109–16.110 | Admit the ambient powerset of a finite input and prove that it satisfies the internal test | Sections 10.37 and 16.100 |

The finite-input proof uses transitivity and closure twice. First it admits each subset of the input, then it admits the whole finite collection of those subsets. The example shows why the earlier-list argument for Choice cannot be reused without a separate subset coverage condition. The general relative power set, including the case of the inductive witness from Section 16.101, remains open in this roster.

## Checkpoint

The [Lean draft](RelativePower.lean) and [obligation ledger](relative-power.tsv) depend on the manuscript through Section 16.103. Replay them in the pinned environment before integrating the block into the editions. The direct dependency on Mathlib’s finite-set lemmas will need to be retained at integration.
