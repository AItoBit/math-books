# F16 · Large Cardinals and Inner Models

[PDF](F16.pdf) · [EPUB](F16.epub) · [Lean 4 with Verso](F16.lean) · [Axiom report](axioms.txt) · [Research library](../)

**Working edition** · 140 PDF pages · 450 planned pages · 188 checked declarations

From intersections and diagonal closure to ultrapowers, constructibility and the argument for Scott’s theorem. The later chapters cover normalization, comparison maps, stationary reflection, closure under sequences and the Mitchell relation.

This draft continues [#52](https://github.com/AItoBit/math-books/pull/52) in [#58](https://github.com/AItoBit/math-books/pull/58). The formal results state their hypotheses explicitly. The proper-class constructions are proved in the English text.

[Authoring source and build](../../../library/06-research/foundations/F16/draft/) · [Solved exercises](../../../library/06-research/foundations/F16/draft/practice.md) · [Page map and digests](../../../library/06-research/foundations/F16/draft/edition.json)

## Inside this edition

- Opening question
- 1. Deciding which sets are large
- 2. How many decisions can coexist?
- 3. The two obstructions to measurability
- 4. One constraint for each earlier stage
- 5. Building an ultrapower
- 6. What normality means inside the quotient
- 7. Detecting a descending staircase
- 8. Passing a formula through a quotient
- 9. The boundary of a transitive world
- 10. Giving each point its set of predecessors
- 11. Subsets made by definitions
- 12. From a single definition to L
- 13. The ultrapower of the universe
- 14. The least measurable cardinal
- 15. Finding a normal measure
- 16. Two ultrapowers and one comparison
- 17. Taking two votes in succession
- 18. Reading a product as an iteration
- 19. What a normal measure must see
- 20. A measurable cardinal looks below itself
- 21. Reflecting stationarity
- 22. How much of a sequence survives?
- 23. The first ranks of the inner model
- 24. A measure outside its own ultrapower
- Reading notes and conventions

## Check the source

Use Lean 4.36.0 from this directory. The source imports the standard library. The compiler checks the documentation in Verso mode and the proofs in the same file.

```sh
lean -Ddoc.verso=true -DwarningAsError=true F16.lean
```

The adjacent report records the source digest and the axiom dependencies of every named theorem and lemma. Results apply under the hypotheses in the formal statements.
