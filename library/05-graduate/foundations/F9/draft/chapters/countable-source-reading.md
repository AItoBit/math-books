# F9 · From a transitive ambient reading to a small source

Sections 16.167–16.175 build a countable witness hull, use a representative of each value before pulling back membership, and collapse the resulting small well-founded extensional relation. The exercise on finite prefixes explains why one stage suffices for the parameters. The formula-transport exercise checks the register update and explains the role of injectivity for equality.

| Sections | Learning goal | Earlier tools |
| --- | --- | --- |
| 16.167–16.170 | Choose witnesses for coded requests, keep old entries and reflect every test with finitely many parameters | 9.31–9.33, 16.26a |
| 16.171 | Transfer truth and internal extensionality to the hull | 10.1, 16.1 |
| 16.172–16.173 | Use least positions to form the small relation and compare the two assignments in the formula recursion | 9.1–9.5, 16.165 |
| 16.174–16.175 | Collapse the small source and apply the construction to the ambient reading of the book's fixed theory | 16.32, 16.166 |

```mermaid
flowchart TD
  A["Transitive ambient reading"] --> B["Witness hull with internal extensionality"]
  B --> C["Small relation on first-position codes"]
  C --> D["Countable transitive reading"]
```

The [draft Lean chapter](CountableSourceReading.lean) contains 25 declarations linked to [47 inventoried obligations](countable-source-reading.tsv). Both exercises have difficulty ratings, two hints and a worked solution. The branch replay uses the checked source through Section 16.166 and audits each new declaration. From a checkout that has integrated Section 16.166, run `lake build MathBooks.Forcing` and `lake env lean library/05-graduate/foundations/F9/draft/chapters/CountableSourceReading.lean`. The branch workflow can reproduce the prerequisite from the review artifact if the integrated source is still being promoted.

This block addresses the construction of a small source starting from a specified transitive reading. Section 16.27 still needs a source from its consistency hypothesis and a construction satisfying the literal closures on forcing names. The examples concern the displayed theory in the book's ambient set universe. They make no claim of an arbitrary relative consistency or independence result for ZFC.

The 510-page edition through Section 16.166 now contains the verified closure and collapse proofs in all four formats. The [first witness-hull replay](https://github.com/AItoBit/math-books/actions/runs/53295608820) found two deprecated dependent-conditional lemmas and an untyped existential binder before a typed binder. The draft uses Lean 4.36's current lemma names and explicitly types both binders. Replay all 25 declarations and audit every dependency on the corrected source. The initial result does not verify the block. The new block also needs its own layout measurement and semantic review.
