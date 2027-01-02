# F9 · Pair and power constructors after theory forcing

Sections 16.184–16.185 extend the guard comparison to the two Boolean slots of a pair name. Applying Sections 16.175 and 16.180 produces a countable transitive value domain whose roster forces the displayed theory at every natural-number condition while both literal pair closure and literal power closure fail. The exercise supplies two hints and a complete solution.

The [literate draft](ForcingTheoryAndClosures.lean) contains three declarations linked to [eight inventoried obligations](forcing-theory-and-closures.tsv). All three compiled against the integrated module with Lean 4.36.0 and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Their dependencies use only `propext`, `Quot.sound` and `Classical.choice`. The two sections have no measured print pages yet.

```sh
lake build MathBooks.Forcing
lake env lean library/05-graduate/foundations/F9/draft/chapters/ForcingTheoryAndClosures.lean
```

For the dependency check, append one `#print axioms MathBooks.Forcing.<name>` per unique declaration in the inventory to a temporary copy and run Lean on that copy. The author checked each statement against the prose. An independent solve-through and comparison of the listings in all four formats remain open.

The next construction would need a roster that satisfies the literal closures of Section 16.27. The failure established here is specific to the constant-guard roster. The separate obligation of obtaining a suitable source from a general syntactic consistency premise remains open.
