# F16 · Large Cardinals and Inner Models

[PDF](F16.pdf) · [EPUB](F16.epub) · [Lean 4 with Verso](F16.lean) · [Proof index](proofs.md) · [Axiom report](axioms.txt) · [Research library](../)

**Working edition** · 450 PDF pages · 450 planned pages · 639 checked declarations

From intersections and diagonal closure to ultrapowers, constructibility and the argument for Scott’s theorem. The remaining parts develop fine measures, direct limits, generic ultrapowers, finite partitions, extenders, elementary hulls and ideal games.

The expanded working edition in [#58](https://github.com/AItoBit/math-books/pull/58) has reached its PDF target. Some arguments about classes, forcing and ordinal arithmetic still have partial formalizations.

[Authoring source and build](../../../library/06-research/foundations/F16/draft/) · [Solved exercises](../../../library/06-research/foundations/F16/draft/practice.md) · [Argument coverage](../../../library/06-research/foundations/F16/draft/proof-index.md) · [Page map and digests](../../../library/06-research/foundations/F16/draft/edition.json)

## Choose a reading path

**Prerequisite.** [F9 · Forcing](../../05-graduate/volumes.csv) is the catalogued prerequisite. Before the generic-ultrapower chapters, review forcing conditions, dense sets, names and the distinction between a ground model and its generic extension. The first route develops the measure and ultrapower tools used in the second.

| Route | Read in order | Question to keep in view |
| --- | --- | --- |
| Measurability and constructibility | [Complete ultrafilters](F16.pdf#page=13) → [ultrapowers and Łoś’s theorem](F16.pdf#page=34) → [collapse and constructibility](F16.pdf#page=53) → [Scott’s theorem](F16.pdf#page=75) | Where does the argument pass from the type-level ultrapower to an assertion about the universe? |
| From forcing to ideal games | [Direct limits and comparison](F16.pdf#page=219) → [ideals and generic ultrapowers](F16.pdf#page=277) → [ideal games](F16.pdf#page=428) | Which steps require the generic extension, and which are consequences of the stated hypotheses on the quotient? |

The [public reader](https://aitobit.github.io/math-books/read/research/f16/) provides chapter navigation and downloads. The [rendered Verso edition](https://aitobit.github.io/math-books/MathBooks/Research/F16/) lets you read the literate module online. To verify a particular argument, start with the argument coverage index above, follow the named declaration to the proof index and compare the informal hypotheses with the Lean statement. For example, the Lean development proves Łoś’s theorem for the language with equality and one binary relation. The proper-class collapse used in the discussion of Scott’s theorem is presented in prose.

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
- 25. A small set with room for every name
- 26. A measurable cardinal in the margins
- 27. Changing the set of names
- 28. Strong compactness as an extension principle
- 29. Local truth and a global assignment
- 30. A model assembled from local models
- 31. Choosing a branch through small levels
- 32. Normality on small subsets
- 33. The seed and its extra elements
- 34. Deriving a measure from an embedding
- 35. A sequence with exactly the right domain
- 36. Combining two degrees of supercompactness
- 37. Keeping track of an iteration
- 38. The direct limit as a quotient
- 39. Giving the limit a relation
- 40. Comparing proposed limits
- 41. Elementary direct limits
- 42. A limit with infinitely many predecessors
- 43. Putting a descent in one stage
- 44. Two ways of controlling predecessors
- 45. Following a critical sequence
- 46. Assembling successor maps
- 47. Reusing one external ultrafilter
- 48. A failure of iterability at the first limit
- 49. The sets we may discard
- 50. Inclusion up to an exception
- 51. Boolean arithmetic and its limits
- 52. Conditions, compatibility and density
- 53. From a generic filter to an ultrafilter
- 54. Maximal antichains as simultaneous choices
- 55. Completeness for old sequences
- 56. Taking an ultrapower with old functions
- 57. Precipitousness and a tree of decisions
- 58. Saturation bounds the width of the tree
- 59. Pressing down before and after forcing
- 60. Reading an embedding from a generic choice
- 61. What a sequence of guesses can remember
- 62. Coherence and the shape of a branch
- 63. Why the order of a tuple matters
- 64. The normal measure partition theorem
- 65. All finite lengths at once
- 66. A language that cannot distinguish its tuples
- 67. Making a sequence of indiscernibles
- 68. Passing from windows to names
- 69. When a substitution descends to values
- 70. Why a shift need not be elementary
- 71. The elementary shift criterion
- 72. A complete example and a boundary
- 73. One measure for each finite support
- 74. The direction of the factor maps
- 75. Comparing points on a union of supports
- 76. Why the direct limit is elementary
- 77. Finding a smaller elementary world
- 78. Counting finite descriptions
- 79. The countable Skolem hull
- 80. Comparison after transitive collapse
- 81. A game about a single surviving point
- 82. How a partition tells Empty what to play
- 83. Recovering partitions from a strategy
- 84. When Nonempty can choose a reply without memory
- Reading notes and conventions

## Check the source

Use Lean 4.36.0 from this directory. The source imports the standard library. The compiler checks the documentation in Verso mode and the proofs in the same file.

```sh
lean -Ddoc.verso=true -DwarningAsError=true F16.lean
```

The adjacent report records the source digest and the axiom dependencies of every named theorem and lemma. Results apply under the hypotheses in the formal statements.

