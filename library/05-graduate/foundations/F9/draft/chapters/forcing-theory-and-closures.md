# F9 · The limits of the two source hypotheses

Sections 16.184–16.185 extend the root-guard argument to the Boolean slots of a pair name. They use the integrated witness hull and coded roster to obtain a countable transitive value domain that forces the displayed theory while failing both literal pair closure and literal power closure.

Sections 16.186–16.187 address the separate source-from-consistency hypothesis. The assumption rules are sound and derive the sole premise in the singleton self-membership theory. They cannot derive the designated contradiction, but the premise has no reading in the book's ambient sets. The counterexample isolates why soundness alone is insufficient.

The [literate draft](ForcingTheoryAndClosures.lean) contains eight declarations linked to [18 obligations](forcing-theory-and-closures.tsv). Both exercises have two hints and a worked solution. All eight compiled against the integrated module with Lean 4.36.0 and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Their dependencies use only `propext`, `Quot.sound` and `Classical.choice`. The author compared the formal statements with their prose. Independent review, pagination and the four edition comparisons for these sections remain open.

```sh
lake build MathBooks.Forcing
lake env lean library/05-graduate/foundations/F9/draft/chapters/ForcingTheoryAndClosures.lean
```

For the dependency check, append one `#print axioms MathBooks.Forcing.<name>` per unique declaration in the inventory to a temporary copy and run Lean on that copy.

The next construction would need a roster that satisfies the literal closures of Section 16.27. The failure established here is specific to the constant-guard roster. For the other source hypothesis, a proposed application must name a proof system and justify a suitable completeness or model-existence claim for that system.
