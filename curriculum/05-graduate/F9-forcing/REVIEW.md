# Forcing · Review through Section 16.264

This is an author’s review of the working text. Independent mathematical, pedagogical and copy reviews are still open. The PDF has 510 rendered pages against the 510-page target. Its 745 numbered sections run from pages 8 to 505. Pages 506–509 hold the guides and indexes. Page 510 records conventions, reading routes and references.

## What the counts mean

The [ledger](../../../library/05-graduate/foundations/F9/draft/obligations.tsv) groups related declarations by mathematical task, including examples in running prose. The ledger, the [Lean source](../../../MathBooks/Forcing.lean) and [the generated audit](audit.json) can be checked against one another. Each entry has a section number, a kind, a statement and one or more declaration names. One exercise can entail several tasks. A declaration can be a definition, and one Lean theorem can prove several clauses.

| Chapter | Inventoried tasks | Linked to Lean | Lean declarations | Exercises |
| --- | ---: | ---: | ---: | ---: |
| 1. Finite information | 23 | 23 | 29 | 2 |
| 2. Meeting countably many requests | 23 | 23 | 30 | 3 |
| 3. Recovering a branch from a filter | 20 | 20 | 26 | 2 |
| 4. External enumerations | 26 | 26 | 39 | 3 |
| 5. Local density and dense embeddings | 49 | 49 | 62 | 6 |
| 6. Names and well-founded recursion | 51 | 51 | 54 | 5 |
| 7. Check names and the generic object | 42 | 42 | 37 | 4 |
| 8. Atomic forcing | 86 | 86 | 76 | 13 |
| 9. Formulas and the forcing theorem | 104 | 104 | 91 | 14 |
| 10. Preservation of axioms | 268 | 268 | 248 | 38 |
| 11. Cohen forcing | 74 | 74 | 66 | 8 |
| 12. Chain conditions | 67 | 67 | 54 | 12 |
| 13. Closed forcing | 63 | 63 | 50 | 9 |
| 14. Products and iterations | 76 | 76 | 63 | 11 |
| 15. Boolean completions | 69 | 69 | 58 | 9 |
| 16. Relative consistency | 1027 | 1027 | 619 | 66 |
| Total | 2068 | 2068 | 1602 | 205 |

The mapping covers 2068/2068 (100%) of the tasks currently identified. This measures traceability only. For example, 10.93 has three ledger rows for one declaration, while the combined search assignment and test in 10.98 refer to several declarations. The draft has 1128 theorem declarations and 474 definitions, abbreviations or inductive types. The ledger may still omit implicit claims. The full-volume denominator and the fraction independently reviewed remain undetermined. In particular there is no assertion here about the existence of a small transitive ground model, internal definability of the forcing relation or the preservation of all axioms by a generic extension.

## Inventory by obligation type

These are entries in the ledger. The solutions, exercises and mathematical statements can use more than one entry.

| Obligation type | Entries |
| --- | ---: |
| alternative | 6 |
| alternative proof | 1 |
| application | 1 |
| bound | 3 |
| boundary | 19 |
| calculation | 46 |
| construction | 58 |
| converse | 9 |
| corollary | 80 |
| counterexample | 46 |
| definition | 320 |
| edge-case | 2 |
| equation | 1 |
| equivalence | 1 |
| example | 41 |
| exercise | 211 |
| existence | 4 |
| inclusion | 4 |
| lemma | 334 |
| proof | 314 |
| proposition | 77 |
| quantifiers | 1 |
| solution | 261 |
| specialization | 1 |
| substitution | 2 |
| theorem | 225 |
| Total | 2068 |

The dependency report has 470 declarations with no axioms. The remaining reports use only `Classical.choice` (734), `propext` (1059), and `Quot.sound` (1017). The counts per axiom overlap. The corpus-wide correspondence between English proof methods and Lean is still under review.

## Twelve review passes

| Pass | Evidence and limits |
| --- | --- |
| Mathematical correctness | Checked the directions of extension and weakening. In 2.6 the unique object is a branch through a fixed play. In 4.4 the existential quantifier for the filter precedes the universal quantifier for the requests. |
| Logical architecture | The proof of the coordinate test uses a completion on either tail, before splitting is introduced. Genericity in 2.10 uses 2.6. Reconstruction uses the length hypotheses only from 3.2 onward. The [dependency plan](STATUS.md) identifies later prerequisites. |
| Pedagogy | The opening two-bit window recurs in 1.4 and 2.2. The diagonal example in 4.12 separates allowed sequences from outside sequences. Further exercises on this distinction are needed before the treatment of models. |
| Proof quality | Section 2.5 checks both possible temporal orders. Section 3.10 transfers an imported ideal theorem. Section 4.8 also gives a direct indexed transfer under the stronger all-dense hypothesis. The two routes have different hypotheses. |
| Exercises | All 205 questions have difficulty ratings, a conceptual hint and a strategy. Questions range from two to five stars. The sixth level remains open. |
| Solutions | The comparability problem can be solved by comparing lengths. In 2.2 distinct prefixes give the two hits. In 4.9 use the reversed order, where a successor is stronger. Section 4.10 supplies the final obstruction. Solutions are inline, with explicit links from each problem in the reader, PDF and EPUB. An independent solve-through is outstanding. |
| Lean | The driver queries dependencies for every recorded declaration. An unused preorder assumption in the roster proof was removed by giving the interpretation its own unconstrained type. Verify the pinned imports and each dependency list with the commands below. The source follows the repository’s literate file convention, which can produce a module-system advisory for the Mathlib import. |
| Counterexamples | Section 2.3 exhibits loss of a hit after padding. Section 3.4 deletes the empty list but retains both unboundedness and directedness. Section 3.5 retains weakening but loses unboundedness. Sections 4.9–4.10 show why coverage alone fails for the reverse implication. |
| Editorial | Corrected the description of appending a bit. Its value need not differ from the previous last bit. Standardized the direction of the phrase “a branch fits a condition” in 3.3. |
| Visual | Inspected rendered examples, contents, proof pages, a long exercise and the conventions page. Fixed run-in appendix headings. The print generator compares each extracted listing after removing whitespace and rejects overfull boxes and missing glyphs. Device-specific EPUB layout and keyboard navigation still require review. |
| Bibliography | The [source notes](STATUS.md) separate the imported Mathlib result from the background notes. Historical and metatheoretic chapters still need their own references. |
| Publication | The site build checks edition hashes, proof dependencies, registry totals and the visible code in the three digital formats. The catalogue checks cover the F9 links. Ten missing solution anchors were fixed by wrapping the solutions in identified blocks. Final approval requires the complete manuscript, clean CI for its last revision, deployment and a live-link check. |

## Transfer between orders

In 5.1–5.4 an incompatible condition discharges the global test, while a filter through the original condition must take the other alternative. In 5.8 predensity supplies a common refinement and the proof uses weakening to get an element of the original set. In 5.9–5.13 the test pulled back to the source asks for an image below a witness. Direct inverse image can fail even for dense subsets, as doubling and the odd numbers show. In 5.14–5.18 the converse requires an image in the filter below each of its members. An externally encoded target gives enough requests to arrange that property. This restricts the collection of conditions, without claiming countability of their power set.

## Density, evaluation and the scope of the examples

In 5.19–5.24 exactness controls both directions of membership for a represented point. Density of the image alone lets a code be found below a point, but its membership in the request can be lost. Section 5.21 supplies the missing refinement condition. Section 5.23 uses the empty request to test the direction of exactness that excludes spurious witnesses.

In 5.25–5.29 the relation for the order is a parameter. Transitivity supplies every starting point for the bounded search. Both domains of quantification matter. In 5.28 removing a starting point loses an obligation even though the remaining test has a witness. The external encoding in 5.29 is a separate hypothesis. No proof constructs a model of set theory.

Sections 6.1–6.10 concern small trees and pre-sets. The two edges of the example in 6.2 have equal values. Equivalence of presentations forgets repetitions, whereas equality of their indexing types would keep them. The recursive call in 6.4 is on a child of the given tree. At a selected edge the witness needed in 6.5 is equivalence with the resulting value. In 6.8 the reverse implication uses the same predicate on both sides. In 6.9 equal guards still work. No assumption of filterhood is needed for either exercise.

Sections 6.11–6.17 distinguish a sufficient locality condition from a necessary one. Descending through a rejected edge can expose a difference that has no effect at the root. Translating an edge label keeps its index, so the proof of 6.15 needs no injectivity. The equality in 6.16 is about trees. In 6.17 the compared outputs need only be equivalent as presentations.

Sections 6.18–6.20 isolate the extra premise needed for membership to persist along a selected edge. Keeping that edge may change the subtree behind it. The two selectors in Section 6.20 are arbitrary predicates and no claim about filters on a fixed order is made.

## Semantic checks on the continuation

- Section 6.22 takes the class of the existing display, so there is only one recursive evaluator. The witness is oriented by symmetry before passage to quotient equality. Section 6.26 applies the earlier selector transport to a lifted filter. The exercise at 6.28 strengthens the example in 6.20 by requiring genuine filters.
- Sections 7.1–7.9 distinguish activation of the guard from injectivity of tags. The alternative in 7.5 uses nonemptiness alone. In 7.10–7.15 nested singletons serve as distinct codes. The observation includes position n. The decoder only needs to be a left inverse, even for an arbitrary list of sets.
- Sections 8.1–8.6 require a child replacement before any exchange. Exchange alone gives a cycle at two leaves. The two projections unfold to different equations, with a universal quantifier over stronger conditions before the existential slot in the membership clause.
- In 8.10–8.15 density closure precedes gate cancellation. The proof of reflexivity uses structural induction and persistence. In 8.17 the chosen filter is directed and contains the forcing condition, yet fails a membership assertion on evaluation. Section 8.19 recovers a forced equality inside the filter. Section 8.31 supplies the simultaneous induction needed for equality after evaluation.
- In 8.20–8.24 the counterexample slot includes refusal at every strengthening. A single failure at the base would leave the argument at 8.28 without the needed contradiction. The test for equality is always dense. The localized match test only has to be met when it is dense.
- In 8.25–8.31 membership soundness and the equality converse use genericity. Membership recovery and equality soundness only use the filter laws and smaller equivalences. The three recursive applications use a right step, a left step and an exchanged right step, respectively.
- In 8.32–8.39 the extra supply of generic filters is used through each stronger condition. The proofs of substitution and transitivity use one common collection. The final example in 8.42 gives an explicit failure of the relative genericity assumption in 8.17.

- In 9.1–9.5 the two occurrences of the bound variable use one witness. A repeated assignment shadows the old one. Quantification over set values permits multiple names for one object. No representative is required to be unique.
- In 9.6–9.14 refusal is universal over refinements. Preparation supplies the choice between forcing an assertion and persistently refusing it. The existential argument uses a dense escape test for soundness and a single name for the converse.
- In 9.15–9.22 the assignment is held fixed when constructing a schedule. The body schedule at a binder is required for every inserted name. The semantic criterion uses a filter through each stronger condition. It leaves the construction of an internal forcing relation open.
- Sections 9.23–9.31 transfer truth to an assignment that agrees on free indices. The proof never infers equality of two schedules or applies a countable enumeration to an entire function space. The old value at a bound entry has no effect, while the free target in 9.28 changes the answer.
- In 9.32–9.38 the stack invariant allows an arbitrary suffix. The converse to the decoder identity fails in 9.34. The filter of 9.37 works simultaneously for every formula and assignment in the indexed range. The default index is an explicit assumption. Uniform supply in 9.38 is obtained by the construction of 9.37 under its stated hypotheses.
- Sections 9.39–9.46 separate classical evaluation from forcing an alternative. Double negation uses density closure and implication is tested on all refinements. The example uses nonempty Boolean subsets, so a purported common strengthening of the singletons would supply an actual contradictory answer.
- In 10.1–10.12 transitivity is used separately for each direction of membership comparison. The starting object for the empty set calculation comes from admissibility. Foundation calls ambient regularity on the object, then restricts the witness to the domain.
- In 10.13–10.23 the family containing only the leaf tests the pairing hypothesis. Pairing needs an active guard and pair closure. The forward union inclusion needs weakening. The reverse needs directedness. The intermediate set in the interpreted formula can depend on the tested member.
- In 10.24–10.28 the witness order in the cut proof is essential. After choosing a slot for a passing element, combine its selected label with the forcing witness. The assumption of closure under this cut is not derived from transitivity. Internal definability remains open.
- Sections 10.29–10.36 use external choice for the lifted sequence. The two fresh indices avoid all free indices of the test as well as each other and the candidate position. Overwriting a free parameter reverses the equality example in 10.36.
- For 10.37–10.43 the forward implication is ambient inclusion. In the converse the candidate must be in the value domain before one may choose its index. The resulting formula therefore describes a relative power set.
- In 10.44–10.51 the external range of the finite ordinals and the set with those members play different roles. Requiring all finite ordinals individually cannot give the latter as an object in the domain. The common guard is necessary and sufficient for inductiveness of the collector's value.
- In 10.52–10.58 the successor test is internal. The two uses of transitivity are visible in 10.52. The existential over a successor lies inside the universal over inputs in 10.56. The second proof at 10.58 weakens a selected condition to a greatest condition, which requires an extra hypothesis on the order.
- In 10.59–10.69 the multi-valued case still has a unique image if an image exists. Single-valuedness is used only to compare an output with the value at a selected position. Section 10.69 tests the calculation without the additional output closure of 10.68. The construction uses external choice and does not establish a bound in a ground model.
- Sections 10.23a–f use two different statements. Testing a pair of labels recovers directedness and weakening. The empty selector satisfies every gate test, which explains the separate nonemptiness assumption. The two coordinate vectors have a common lower bound outside the chosen selector.
- In 10.70–10.75 collection includes the requirement that every retained output comes from an eligible input. Functionality then recovers the full image. The counterexample asks for an image inside the domain of finite ordinals. Taking the proposed image itself as an output leads to self-membership.
- Sections 10.76–10.89 track binding in the comparison formula and both directions of the image specification. The right to test every element of the proposed image follows from transitivity. The result requires closure under the output construction. It supplies no proof of internal definability.
- In 10.90–10.96 uniqueness is local to a block. The test allows extraneous elements outside the union. The range of first hits has none. The two singleton blocks in 10.93 force the conflicting marks, and the constant sequence in 10.96 checks repeated indices.
- In 10.97–10.103 the name is specified before a filter is chosen. Each query inspects a finite prefix. In 10.100 child closure supplies an index for each block, and in 10.101 a second use of transitivity supplies the index of a hit. Identifying the value does not yet place it in the domain.
- In 10.104–10.110 the binding of register three in the disjointness premise ends before the transversal is selected. The existential for that transversal precedes the universal on the blocks. No equivalence to the well-ordering principle in a weak domain is assumed. The argument for the leaf uses the constant enumeration directly.
- In 11.1–11.14 the optional Boolean map is an ambient type. The support bound belongs in the definition of a condition and the witnesses to compatibility and hits. The branch-preserving direction of 11.7 matters for 11.13. Direct restriction in 11.14 fails for a requirement with a negative lookup.
- In 11.15–11.21 totality and directedness play different roles. Assembling finitely many answers uses an induction with a genuine base member. The bound needed to recover an arbitrary record in 11.20 belongs to the record being recovered.
- In 11.22–11.26 the names have different label types. Their values agree on arbitrary membership tests, including non-numerals. The avoidance argument compares decoded sets only in the direction required by equality. Neither external list is assumed to belong to a model.
- Sections 12.1–12.12 distinguish a maximal antichain from a dense set. The catalogue request in 12.4 is the set of refinements. Section 12.5 exhibits a filter that misses the antichain. The local argument in 12.12 additionally needs acceptance of the base.
- In 12.13–12.20 the ccc comparison uses only reflexivity, transitivity, order preservation and reflection, and a dense range. The singleton embedding on branches in 12.20 establishes a genuine lower bound on cardinality. Rechecked the reference to the diagonal theorem in 2.8.
- In 12.21–12.30 the label family may be empty. The direct injection needs no default label. The check names used in 12.23 must be admitted and their guard must be active. A single filter through the common strengthening witnesses consistency. The final obstruction assumes an external list of names, so the chapter does not assert preservation of all internal cofinalities.
- Sections 13.1–13.8 check the reversed comparisons, the descent index and the open-set hypothesis. Section 13.4 uses a genuine preorder with two distinct mutually comparable points. Section 13.7 only requires hits by possibly different members.
- In Sections 13.9–13.14 the negative case invokes atomic truth in reverse before using directedness. The uniform reading below a base is conditional on acceptance of the selected refinement. Section 13.14 adds a dense request for the filter already at hand.
- Sections 13.15–13.24 distinguish lower bounds from greatest lower bounds. The choice of a splitting rule is fixed before inputs vary. Recovering a path uses no uniqueness of bounds. The chain condition applies to the range, so injectivity is proved separately. The table covers digit readings in the ambient universe. This gives no internal closure result for a ground model.
- Sections 14.1–14.10 reassemble a product order filter using directedness before weakening. The two companions in 14.4 may differ. The counterexample in 14.10 even has an empty section. Rechecked the membership witness of the principal filter at one against the request for zero.
- Sections 14.11–14.17 use both directions with the correct catalogues. The first schedule in 14.14 requires an encoding of the right conditions. The second schedule uses the original indices. The diagonal counterexample tests joint genericity with one dense set, independently of the size of the original dense schedule.
- Sections 14.18–14.20 distinguish equivalence of displays from equality of sets. Sections 14.21–14.30 check availability explicitly when forming each legal pair, including the final joint refinement in 14.23. The second comparison relation is fixed and only the permitted points vary. The construction in 14.28 uses encodable indices and encodable legal pairs. Its claim is external.
- Sections 15.1–15.12 use downward closure exactly when propagating membership. Regularization alone need not contain an arbitrary input. The singleton of one shows the two separate failures concerning extensivity and regularity of avoidance. Empty families are included in both bound calculations.
- Sections 15.13–15.19 recover compatibility for all preorders. Reflection needs separativity. The ordinary natural order and the three Boolean cells test the two potential errors of assuming order reflection and treating a Boolean join as ordinary union.
- Sections 15.20–15.26 derive the operations for the forcing sets. Witness names in 15.22 can depend on the challenge. The empty-family calculation concerns the recursion before any admissibility assumption. The filter statement for a join in 15.25 needs specific local escape tests. Uniform supply and the assignment hypothesis return in 15.26.
- Sections 16.1–16.9 distinguish a domain realizing a theory from an assignment satisfying a local context. Check the two freshness requirements in witness elimination separately. One restores the hypotheses, the other restores the target. Soundness is proved by induction for the displayed rules.
- Sections 16.10–16.14 use nonemptiness when passing from names to a domain. A single filter and its truth equivalence work for all assignments. Sections 16.15–16.23 use two actual readings, then test the limits of the example by adding pairing. The finite completeness argument takes its witnesses from these two readings and does not provide a general model existence theorem.
- Section 16.26f reduces the tests to countably many obligations by restricting assignments to finitely many relevant entries. The enumeration remains fixed throughout that argument.
- Sections 16.26k and 16.26l rule out a single prefix length that would work for every input of the examples. The power calculation distinguishes a changed name from a changed value. The search example in 16.26q actually distinguishes two selections.
- For 16.26u keep the acceptance predicate fixed, preserve the range of names and assume closure under children, uniform truth and admission of the family name. Separation of the evaluated blocks identifies the source of a hit. A stable prefix must meet every block containing two distinct elements. Empty blocks add no choices. In 16.26x either element of the pair already occurs as the unique member of another block, so the origin argument fails.
- Sections 16.24–16.27 require one enumeration for both halves of the target theory. In particular, closing a collection under the operations for one enumeration and then enlarging it would change the inputs to those operations. The chapter assumes a construction and explicitly leaves its existence open. The example of independence over the three base axioms does not have this dependency.
- In the print proof, the last footer on the second solution index initially spilled onto a separate page. Reduced line spacing within the three index tables and checked that all problem labels remain present. Reflowed the proof in 16.8 so its prose cannot be mistaken for an inductive declaration by the catalogue scanner.
- Section 16.28 uses the atom filter of Section 13.23 for all dense sets. The body of a quantified formula must be prepared at every updated assignment. In 16.29 one accepted label suffices to realize each check name. The proof makes no countability assumption.
- In Section 16.30 the chosen elements form a set by separation from the union. The proof explicitly recovers the originating block to use disjointness. It does use classical choice outside the interpreted language. Sections 16.31 and 16.32 use this ambient construction, and closure under child, pair, union, ordinal, cut and output trees is automatic for the collection of all names.
- In Sections 16.33 and 16.34, test the two cardinality issues separately. Singleton branch conditions give atoms despite the absence of a countable dense sequence. The set of values of a small family cannot itself be a listed value. The latter argument uses no genericity. The reading in Section 16.32 is in the ambient universe of Lean. It neither discharges the construction assumption of Section 16.27 nor formalizes a generic extension of a small model.
- The contents now occupy eleven pages with the same type size. Seven pages formerly used for contents now contain the application and its three exercises. The print budget and both reading indexes are unchanged in extent.

## Author review of Sections 16.35–16.42

- **Types and quantifiers.** Section 16.38 requires that the designated value occur in the range. The finite prefix ending just before its first occurrence is the certificate. For the name-level theorem in 16.39, both lists have the same range of names and are read using the same acceptance predicate. Closure and uniform truth justify the transfer to values.
- **Proof and example check.** Section 16.41 uses injectivity to rule out any finite probe list. Distinctness from the shared value separately ensures that each block has two different members. The earlier closing remark about an individual pair was qualified. The revised text specifies the empty prefix and requires an available companion that differs from the shared value. Section 16.45 gives the finite-family condition. The infinite obstruction and the conclusion of 16.42 retain their stated hypotheses.
- **Pedagogy and solutions.** The new exercises have four and five stars, respectively. Their conceptual and strategic hints lead from a single missing value to a finite certificate, then from an injection of companions to the failure of every such certificate. Checked the proof steps against their Lean declarations. A second reader and an exercise solve-through remain open.
- **Print and digital review.** Inspected the rendered sheets for pp. 382–383, 406–407, 410–411, 414–415, 420–421, 440–441, 456–457, 462–463 and 493–500. Checked visible page margins, facing-page labels for split listings and the new exercise treatments. The generator and native Verso comparison checked listing parity. Additional device and accessibility review remains open.
- **Verification scope.** The reviewed artifact had 510 pages and 520 listings. Its Lean audit, EPUBCheck and format comparisons passed in the [review build](https://github.com/AItoBit/math-books/actions/runs/53183085250). The repository index failures reproduced on the clean main baseline. They remain open, and the full repository build must be replayed for the integrated edition.

## Author review of Sections 16.43–16.47

| Pass | Evidence and limits |
| --- | --- |
| Mathematical correctness | Checked the two implications in the possible-appearance claim and both membership comparisons in the stability claim. The proof transfers equality of ranges of names to equality of their evaluated ranges for a fixed acceptance predicate. |
| Logical architecture | Section 16.43 uses the reveal lemma in Section 16.26t. Section 16.44 then combines the appearance test with Sections 16.39 and 16.40. The finite-family exercise uses Section 16.45. |
| Pedagogy | The missing-companion exercise compares arbitrary value lists with searches satisfying closure under children. The distinction limits application of the counterexample. |
| Proof quality | A first hit in the prefix transfers its witness directly. Beyond that prefix an earlier hit would contradict minimality. The finite-family proof constructs exactly one probe per companion index. |
| Exercises | Sections 16.46 and 16.47 have four and three stars, respectively. Their hints separate possible appearance, omission and recovery of a first hit. |
| Solutions | The Lean result for Section 16.46 supplies both continuations as well as instability. The proof of Section 16.47 chooses the first index meeting the designated pair and tests its two possible values. |
| Lean | The [candidate run](https://github.com/AItoBit/math-books/actions/runs/53189321661) audited eight declarations against twelve ledger entries. The [edition run](https://github.com/AItoBit/math-books/actions/runs/53196306410) checked the combined manuscript and all format listings. |
| Boundary cases | The empty prefix has no existing contribution. An empty index type yields a certificate with zero probes. A missing companion can force the shared value into the output for an arbitrary value list containing it. |
| Editorial | Qualified the individual-pair remark in Section 16.41. Rebalanced the 162 solution entries across the same three index pages and moved a contents break. |
| Visual | Inspected the new facing spreads, the added arguments and the contents and solution-index pages selected by the [edition run](https://github.com/AItoBit/math-books/actions/runs/53196306410). The first inspection identified two lines outside the right margin on page 497. The [print recheck](https://github.com/AItoBit/math-books/actions/runs/53198089595) verified the corrected layout against the unchanged Lean, HTML and EPUB hashes. Device and accessibility review remains open. |
| Bibliography | Verified the journal, year, page ranges and identifiers for both original Cohen papers in the annotated sources. The historical comparison is separate from the formal scope of Section 16.27. |
| Publication | The edition has 510 pages, with matching Lean listings in PDF, EPUB, HTML and native Verso. The integrated site and index checks must be replayed on the current draft. Final editorial review and the public deployment remain open. |

## Author review of Sections 16.48–16.50

| Pass | Evidence and limits |
| --- | --- |
| Mathematical correctness | Checked that an omission certificate restricts along inclusion of the family of blocks while keeping the sequence, prefix and probes fixed. Both directions of the full-pair characterization are proved. |
| Logical architecture | Section 16.48 uses the omission test and the infinite-companion obstruction. Section 16.49 uses that result for the companions with indices strictly beyond a chosen index. Section 16.50 applies the resulting equality twice, to the original and the alternative list. |
| Pedagogy | The example contrasts the need for separation in Section 16.26w with a family whose overlapping blocks can still give a stable set of hits. The proof tests the empty prefix and every finite prefix by the same argument. |
| Proof quality | The proof of membership uses extensionality, the distinct-pair membership test and the exact recovery of the sequence range, without counting blocks by their values alone. |
| Exercises | Section 16.50 has five stars, a conceptual hint on range invariance and a strategy using the pairs with first index zero. |
| Solutions | The index-zero subfamily is injective because injectivity of the sequence rules out one branch of pair membership and identifies the indices in the other branch. |
| Lean | The [candidate validation](https://github.com/AItoBit/math-books/actions/runs/53198595540) compiled and audited five declarations. The [edition run](https://github.com/AItoBit/math-books/actions/runs/53203453031) rechecked them in the compiled book and matched the four sets of listings. |
| Boundary cases | Entries outside the represented sequence cannot hit a pair. The hypotheses keep every represented value available. Two different pairs through index zero give the required failure of separation. |
| Editorial | Corrected the solutions index to keep the 163rd entry across three pages. The PDF wraps long lines of the new listings at spaces and compares the extracted text with the canonical source. |
| Visual | Inspected the 15 selected pages, including all three new arguments, four reflowed spreads, the contents and the solution index. The selected code listings lie within the checked print margin. |
| Bibliography | This block uses the internal arguments cited in its text and introduces no new bibliographic claim. The earlier annotated sources are retained. |
| Publication | All four format checks passed for the reviewed edition. The full site build and catalogue gates must be replayed against the current commit. Independent review and the public deployment remain open. |

## Author review of Sections 16.51–16.56

| Pass | Evidence and limits |
| --- | --- |
| Mathematical correctness | Checked that the property is hereditary over immediate children, that union slots include a condition below both labels, and that pairing brings the two inputs to a common stage. |
| Logical architecture | Slot inheritance precedes the request encoding. The code at a later stage retains the earlier tree. The final roster uses a code for a stage-entry pair. |
| Pedagogy | The ordinal construction uses explicit finite slot types before comparing values with the ordinary collector. The leaf-seed example names the admitted parameter assignment. |
| Proof quality | The two directions of membership in the final roster distinguish an invalid code, a decoded pair and an encoded pair. The exact local closure theorem is separate from the consequences after evaluation. |
| Exercises | Section 16.56 uses five stars, a conceptual hint about uniform supply and a strategy using an accepted guard. |
| Solutions | The proof derives a prepared supply from child closure and uses an indexed collector from the same roster to get an inductive internal object. |
| Lean | The [standalone proof check](https://github.com/AItoBit/math-books/actions/runs/53205234901) audited the local closure block. The [copyedit edition review](https://github.com/AItoBit/math-books/actions/runs/53212033857) replayed it together with the other declarations in the manuscript. The prose correction preserved every Lean declaration. |
| Boundary cases | The optional slot type preserves a construction even when the input has no child. The leaf case and the constant-leaf seed are proved. |
| Editorial | Split the ordinal value proof and the closure theorem into explicit headings adjacent to their code. Retained all 164 solution references across the three index pages. |
| Visual | Inspected the 33 selected pages of the full layout review, including ten reflowed spreads, the contents and solution index. Rechecked the corrected ordinal and roster pages after copyediting. |
| Bibliography | The argument uses the earlier finite ordinal and generic supply material, alongside the pinned Mathlib countability instances. The annotated external sources in the manuscript are unchanged. |
| Publication | The corrected PDF, EPUB and HTML passed parity and EPUBCheck. The earlier native Verso comparison passed with the same Lean declarations, and the full site job must rebuild Verso from the corrected prose. Public deployment and independent review remain open. |

## Author review of Sections 16.57–16.62

| Pass | Evidence and limits |
| --- | --- |
| Mathematical correctness | Checked the dependent countability of eligibility fibres and the different provenance of children in cut, power, search and output. The inclusion statement distinguishes the old and enlarged ranges. |
| Logical architecture | Preservation of the presentation predicate precedes the request encoding. Finite support of assignments is used only with the forcing domain held fixed. |
| Pedagogy | The two exercises separate slot countability from value equality and then show that domain enlargement can affect an exact cut. |
| Proof quality | The cut counterexample rules out old witnesses at every stronger condition, constructs a new density witness, and concludes membership through the accepted slot. |
| Exercises | Sections 16.61 and 16.62 have four and five stars, with two hints each and links from the solution index. |
| Solutions | The uncountable-slot exercise changes only the slot witness when comparing values. The quantified exercise verifies admission of parameters and child closure of both domains. |
| Lean | The [standalone proof check](https://github.com/AItoBit/math-books/actions/runs/53211710231) audited 13 declarations for 21 inventoried obligations. The [edition review](https://github.com/AItoBit/math-books/actions/runs/53216379656) replayed the declarations with the entire Lean manuscript. |
| Boundary cases | Invalid codes retain a seed. A singleton root can have an uncountable node below it. An existential test can distinguish two ranges even when its parameters occur in both. |
| Editorial | Added the two new solution entries to the existing index and carried the exact proofs adjacent to their arguments. |
| Visual | Inspected the 27 selected pages, including eight reflowed spreads, the two complete worked exercises, the contents and the solution index. Checked the affected margins and the connection between each explanation and its Lean listing. |
| Bibliography | This block uses the internal results on forcing, binary branches and name evaluation and makes no new bibliographic claim. The annotated sources are retained. |
| Publication | The edition review matched the four sets of Lean listings and passed EPUBCheck. The full site and catalogue gates must be replayed against the integrated commit. Independent review and public deployment remain open. |

## Author review of Sections 16.63–16.71

| Pass | Evidence and limits |
| --- | --- |
| Mathematical correctness | Checked both implication directions at negation, inclusion of the quantifier witness, and equality of cut tables before evaluation. |
| Logical architecture | The sign induction precedes exact cut invariance, which in turn supplies the domain change at the limit. The output exercise isolates a different use of the domain. |
| Pedagogy | The two counterexamples use the familiar single-slot names. The roster argument separates a common finite round, the padded assignment and the final domain. |
| Proof quality | The exact cut inclusion in the limit uses two equalities, first from free-register agreement and then from quantifier-free invariance. Neither is replaced by equality of values. |
| Exercises | Sections 16.67 and 16.71 give two hints and a connected solution, with difficulty ratings of five and four stars. |
| Solutions | The atomic example computes the empty and singleton outputs. The local closure exercise invokes the common round for both pair inputs. |
| Lean | The [standalone proof check](https://github.com/AItoBit/math-books/actions/runs/53218219338) audited 19 declarations for 25 obligations. The [edition review](https://github.com/AItoBit/math-books/actions/runs/53224562631) replayed the declarations with the complete Lean manuscript. |
| Boundary cases | The flexible domain comparison allows unrelated domains. Invalid stage addresses select the first seed, and a finite parameter segment may be empty. |
| Editorial | Kept the signed induction and the output exercise adjacent to their code and retained 168 solution entries over the three index pages. |
| Visual | The author inspected 33 rendered pages, covering the contents and solution index, all ten new content pages (491–500), and all ten earlier two-page spreads whose parity changed. The reviewed sample retained the listings, running heads and footers within the page. Automated page-count and text-placement checks covered the entire PDF. |
| Bibliography | This block uses the internal forcing clauses, slot tables and staged roster construction. The annotated external references are retained. |
| Publication | The edition review matched the four sets of Lean listings and passed EPUBCheck. The full site and curriculum gates must be replayed against the integrated commit. Independent review and public deployment remain open. |

## Author review of Sections 16.72–16.80

| Pass | Evidence and limits |
| --- | --- |
| Mathematical correctness | The forward equivalence uses dense reflection at an existential clause. The reverse equivalence applies agreement to the existential formula and then to its body after updating the witness register. |
| Logical architecture | Direct reflection implies dense reflection. Agreement identifies the cut table before evaluation. The roster proof factors through finite support and the successor request. |
| Pedagogy | The one-slot counterexample precedes the round construction. The finite-support lemma separates finding a common round from coding a finite assignment. |
| Proof quality | Both directions of forcing transfer preserve the exact quantifier test. The cut proof changes both the domain and the assignment. |
| Exercises | Section 16.79 has four stars, a conceptual hint and a strategy, with a link from the question to the solution. |
| Solutions | The solution uses a common round for both inputs of a pair and treats the indexed collectors separately. |
| Lean | The [standalone audit](https://github.com/AItoBit/math-books/actions/runs/53226076010) checks 23 declarations against 28 rows. The [edition job](https://github.com/AItoBit/math-books/actions/runs/53231822648) audits the same statements against the whole manuscript and its pinned dependencies. |
| Boundary cases | Invalid codes retain the first seed, empty parameter lists have a common round, and the gated-domain example refutes reflection under bare inclusion. |
| Editorial | The quantified-cut corollary states inclusion explicitly. The index leads to Section 16.79 and includes all 169 solutions. |
| Visual | Inspected the 39 rendered pages supplied by the review job, covering the final contents spreads, reflowed spreads, the new chapter pages and the last solutions page. |
| Bibliography | The argument uses the earlier clauses on forcing, assignment locality and staged rosters. The annotated external references remain available for further reading. |
| Publication | All four editions matched the compiled listings, and EPUBCheck passed. Full repository checks on the integrated revision and independent editorial review remain pending. |

## Author review of Sections 16.81–16.93

| Pass | Evidence and limits |
| --- | --- |
| Mathematical correctness | Output eligibility preserves the source slot and condition. Child closure admits the chosen name, and uniqueness compares values in the smaller domain. |
| Logical architecture | Ambient image exactness precedes Replacement. The outer roster supplies that criterion while preserving exact quantified cuts. |
| Pedagogy | The two levels of round iteration have separate roles. The common-round lemma locates the free registers before coding the request. |
| Proof quality | Both directions of the image theorem are explicit. The cut proof changes both the domain and the assignment. |
| Exercises | Sections 16.83 and 16.90 have five stars, a conceptual hint and a strategy, with links to the worked solutions. |
| Solutions | The image solution separates eligibility, admission and equality of values. The roster solution separates the ambient output request from closure under children. |
| Lean | The [standalone audit](https://github.com/AItoBit/math-books/actions/runs/53236799938) checks 24 declarations against 40 obligations. The [edition job](https://github.com/AItoBit/math-books/actions/runs/53242502193) replays them in the compiled manuscript. |
| Boundary cases | Invalid codes retain the first seed, and finite assignment codes may be empty. Equality of evaluated output values does not imply equality of chosen tree presentations. |
| Editorial | The argument distinguishes membership of the precomputed ambient output from closure under the output computed with the final roster. Both exercises appear in the solution index. |
| Visual | The author inspected all 48 pages in the review sample, including the final contents spreads, reflowed spreads, the 15 new chapter pages, and the final solutions page. |
| Bibliography | The argument reuses the established forcing, image and finite-support lemmas. Annotated external references remain available for further reading. |
| Publication | The edition job compared the native Verso listings with the reader, PDF and EPUB, and passed EPUBCheck. Full repository checks on the integrated revision and independent editorial review remain pending. |

## Author review of Sections 16.94–16.103

| Pass | Evidence and limits |
| --- | --- |
| Mathematical correctness | The narrower list borrows only quantifier-free truth. The earlier closed range supplies both names of blocks and names of their members. |
| Logical architecture | Truth transport precedes the search reading. Admission comes from the two-stage roster, and the final argument uses one domain and one condition for the fragment. |
| Pedagogy | The reader first verifies the exact search value, then checks where the witness is stored and how the logical result follows. |
| Proof quality | Both directions of the search reading are explicit, and the forcing proof applies the uniform truth criterion to every eligible filter. |
| Exercises | Sections 16.96 and 16.103 have two hints apiece, a worked solution, and a Lean listing. |
| Solutions | The first solution distinguishes block naming from truth transfer. The last solution uses one prepared filter for the whole fragment. |
| Lean | The [standalone audit](https://github.com/AItoBit/math-books/actions/runs/53244085076) checks 14 declarations against 28 obligations. The [edition job](https://github.com/AItoBit/math-books/actions/runs/53248931795) replays them in the compiled manuscript. |
| Boundary cases | The first-hit formula starts from the equality at an empty prefix. The realized fragment leaves the relative power sentence open. |
| Editorial | The text distinguishes the search using an earlier list from a search computed using the final enumeration. Both exercises appear in the solution index. |
| Visual | The author checked the 32 rendered review pages, including all ten new pages, both contents pages, the updated solution index, and the recomposed spreads. The displayed listings and continuation headers stayed within the page margins. |
| Bibliography | The argument builds on the annotated references for orders and set operations and on the earlier proofs inside this volume. |
| Publication | The edition job compared the native Verso listings with the reader, PDF and EPUB, and passed EPUBCheck. Full repository checks on the integrated revision and independent editorial review remain pending. |

## Author review of Sections 16.104–16.110

| Pass | Evidence and limits |
| --- | --- |
| Mathematical correctness | The earlier power value consists of the retained intersections. The combined roster admits both each subset of a finite input and their finite collection. |
| Logical architecture | Truth transport precedes the intersection criterion. Insertion and finite collections precede the finite ambient powerset. |
| Pedagogy | The three-ordinal counterexample explains why a list of element names can miss a subset before the finite construction is given. |
| Proof quality | Both directions of the membership tests are stated. The finite powerset proof uses finiteness of the input and then finiteness of its subsets as a family. |
| Exercises | Section 16.106 has two hints, a four-star rating, a worked solution, and a Lean listing. |
| Solutions | The subset containing 1 without 0 cannot equal an intersection of the finite ordinals in the earlier list. |
| Lean | The [standalone audit](https://github.com/AItoBit/math-books/actions/runs/53250609437) checked 10 declarations against 20 obligations. The [edition job](https://github.com/AItoBit/math-books/actions/runs/53254702671/job/164926630625) replayed them with the compiled manuscript. |
| Boundary cases | The finite-collection proof treats the empty case. The construction does not settle the inductive input. |
| Editorial | The prose distinguishes membership, subset coverage, and admission of the power witness. The new exercise appears in the solution index. |
| Visual | The author checked all 27 rendered review pages, including the eight pages of the new sections, the two contents pages, the solution index, and the recomposed spreads. The new listings and continuation headers stayed within the page margins. |
| Bibliography | This block uses the annotated references for set operations and the earlier proofs inside this volume. |
| Publication | The edition job compared the native Verso listings with the reader, PDF and EPUB, and passed EPUBCheck. The full integrated build and independent review remain pending. |

## Author review of Sections 16.111–16.135

| Pass | Evidence and limits |
| --- | --- |
| Mathematical correctness | The proof distinguishes the ambient powerset, the relative powerset, and admission of each approximation. The ordinal and roster examples retain their domain hypotheses. |
| Logical architecture | The unique-witness criterion precedes the comparison of models. The child-reading direction disciplines the stage argument. |
| Pedagogy | The learner first tests the same inductive input in several domains and then identifies the specific step where the combined roster needs more information. |
| Proof quality | Both directions of the membership tests and the input-dependent quantifiers appear in the prose and Lean. The arguments avoid inferring admission of a collection from admission of its members. |
| Exercises | The new exercises have difficulty ratings, two hints, worked solutions, and associated Lean declarations. |
| Solutions | The counterexamples show a missing witness or subset using explicit finite ordinals and identify the round selected by any proposed witness. |
| Lean | The [standalone audit](https://github.com/AItoBit/math-books/actions/runs/53261717440) checked 51 declarations for 103 obligations. The [edition check](https://github.com/AItoBit/math-books/actions/runs/53268211941) replayed the integrated declarations in the pinned environment. |
| Boundary cases | The text handles the empty root, finite inputs, and the difference between ambient and relative power at the first inductive input. |
| Editorial | Reader terms and indices agree with the canonical proof source. The chosen US Legal print stock retains the existing text and listing sizes. |
| Visual | The author inspected all 80 rendered pages, including every page of the new sections. The programmatic margin checks covered the new listings. Some whole-section page breaks leave wide lower margins. |
| Bibliography | This block applies the set and roster results already introduced in the volume. The final bibliography audit remains pending. |
| Publication | Native Verso, HTML, EPUB and PDF listing checks passed, as did EPUBCheck. The full integrated build and independent review remain separate. |

## Author review of Sections 16.136–16.144

| Pass | Evidence and limits |
| --- | --- |
| Mathematical correctness | Replacement is used on a single-valued formula over the admitted ordinal index. The diagonal extension is constructed for a fixed accepted filter. |
| Logical architecture | The proof distinguishes external enumeration, admission of its range, and internal definability of its graph. The diagonal extension then changes the roster explicitly. |
| Pedagogy | The constant-sequence exercise tests the reverse implication of the definition criterion. The separate extension illustrates how to supply the missing diagonals. |
| Proof quality | Both directions of the power criterion use the required union and uniqueness steps. The diagonal is attached only at the next round. |
| Exercises | The new exercises have difficulty ratings, two hints, worked solutions and Lean declarations. |
| Solutions | The first explicitly chooses the parameter of an equality formula. The second uses the least natural-number condition as a common refinement. |
| Lean | The [replay](https://github.com/AItoBit/math-books/actions/runs/53268167350) audited 19 declarations against 33 obligations. The [edition check](https://github.com/AItoBit/math-books/actions/runs/53273450236) replayed them inside the canonical manuscript. |
| Boundary cases | The countable local construction includes a constant leaf seed list. Its verified closure supplies Pairing, Union and Infinity at the relevant object. |
| Editorial | The contents and solution index point to the revised anchors. Reflow of earlier lessons preserves the US Legal dimensions and type sizes. |
| Visual | The [print review](https://github.com/AItoBit/math-books/actions/runs/53273525163) rendered 28 selected pages. The author inspected all 28, including pages 492–500. |
| Bibliography | The block applies earlier results within the book. Final annotated bibliography review remains open. |
| Publication | PDF, HTML, EPUB and native Verso listings agree. EPUBCheck passed. Full repository checks on this integrated revision and independent editorial review remain pending. |

## Author review of Sections 16.145–16.150

| Pass | Evidence and limits |
| --- | --- |
| Mathematical correctness | Countability bounds the members of each individual value. It leaves the ambient collection large enough to contain distinct subsets indexed by branches. The witness test uses a common fully generic filter. |
| Logical architecture | Count acceptable slots, name branch subsets, exclude the ambient witness, transfer the power specification, then apply the round-gap criterion. Sections 6.22, 10.42, 12.19 and 16.130 supply these links. |
| Pedagogy | The distinction between one countable set and a large collection of countable sets is introduced before the injection. The final exercise reuses this distinction on the original roster. |
| Proof quality | Both directions of membership in a branch subset are given. The reflected assignment keeps the input at register zero and the witness at register one. |
| Exercises | The five-star natural-order exercise has two hints, a complete solution and a link to the Lean declarations. |
| Solutions | Zero supplies a common refinement and the density test. Uniform truth then reads the exact fragment and the gap argument chooses a subset separately for each successor round. |
| Lean | The [replay](https://github.com/AItoBit/math-books/actions/runs/53274729451) checked 11 declarations against 20 obligations and the [edition check](https://github.com/AItoBit/math-books/actions/runs/53275022033) replayed them inside the canonical manuscript. The audit permits only propext, Classical.choice and Quot.sound. |
| Boundary cases | The countability lemma includes the empty accepted slot type. The natural-order exercise uses every seed list and one specific fully generic filter. |
| Editorial | The statement of the fragment remains Section 16.102. The manuscript distinguishes the original roster from the separate enlarged diagonal construction in Section 16.141. The structural cross-check found all 182 problem, difficulty, hint, strategy and solution records and all referenced numbered sections. Semantic review of the exercise arguments remains a separate pass. |
| Visual | The [author print review](https://github.com/AItoBit/math-books/actions/runs/53274911118) inspected 20 selected pages, including pages 494–500. Section 16.149 has a continuation page for its listing. |
| Bibliography | The [annotated references](BIBLIOGRAPHY.md) locate the forcing background and the pinned Mathlib definitions. The discussion of theories without Power identifies Replacement and Collection separately. |
| Publication | The reviewed PDF, HTML and EPUB agree with the canonical source, as do the [native Verso listings](https://github.com/AItoBit/math-books/actions/runs/53279461564). EPUBCheck passed. Full checks on the final integrated commit and external review are separate. |

## Author review of Sections 16.151–16.155

| Pass | Evidence and limits |
| --- | --- |
| Mathematical correctness | Select the members before choosing their slots so that duplicate presentations cannot invalidate injectivity. The infinite direction uses the same filter on both domains. |
| Logical architecture | A sequence of distinct values gives a branch-to-subset injection. The ambient obstruction transports to the original roster. The finite direction invokes the established finite powerset construction. |
| Pedagogy | The arbitrary input extends the earlier ordinal-collector example. The last exercise turns the input-level classification into a test using the stages where names are admitted. |
| Proof quality | Both directions of the membership rule and all required liveness hypotheses are explicit. The set witnessing a gap may depend on the round. |
| Exercises | The five-star problem has two hints, a complete solution and exact names for the two Lean conclusions. |
| Solutions | The argument composes the power criterion and the finite-member test. It then uses the gap direction for each infinite input. |
| Lean | The [separate replay](https://github.com/AItoBit/math-books/actions/runs/53280680220) checked ten declarations against 21 obligations and the [assembled edition](https://github.com/AItoBit/math-books/actions/runs/53281036082) replayed them after integration. The audit uses the standard axiom allowlist. |
| Boundary cases | The all-false branch gives the empty subset. The finite implication applies when the empty input is admitted. |
| Editorial | The structural check found 183 problem, difficulty, hint, strategy and solution records and all referenced numbered sections. The author checked the new solution against both directions of the entailment argument. Independent review of the exercise arguments remains open. |
| Visual | The [author print review](https://github.com/AItoBit/math-books/actions/runs/53281036174) inspected 24 pages, including pages 495–500. Section 16.152 has an adjacent continuation page for its listing. The contents occupies eight pages with the existing 9-point type and 9.6-point leading. |
| Bibliography | The [annotated references](BIBLIOGRAPHY.md) locate related forcing arguments and the pinned Mathlib representation. This block builds on the earlier branch-code argument within the book. |
| Publication | PDF, HTML and EPUB parity and strict EPUBCheck passed. The [native Verso check](https://github.com/AItoBit/math-books/actions/runs/53284899253) compared the same reviewed source. The integrated site checks and independent editorial review remain pending. |

## Author review of Sections 16.156–16.159

| Pass | Evidence and limits |
| --- | --- |
| Mathematical correctness | The failure of Power is witnessed at the indexed collector. The negative reading uses the natural-number roster and the accepted-condition filter. The positive reading uses the ambient domain. |
| Logical architecture | Derive the denial of Power in the roster, realize both extensions of the same fragment, and then apply soundness. The conclusion uses the exact base defined in Section 16.157. |
| Pedagogy | The two readings reuse the pattern of the edge example from Section 16.21 and show which part of the proof survives deleting assumptions. |
| Proof quality | Both nondeducibility claims name the opposite reading. The consistency conclusions cite the separate readings for the two extensions. |
| Exercises | The four-star problem asks for both syntactic obstructions and consistency of both extensions. It includes two hints and a worked solution. |
| Solutions | The proof preserves the distinguished extra sentence and checks inclusion on every old member before restricting either reading. |
| Lean | The [closing replay](https://github.com/AItoBit/math-books/actions/runs/53285344083) checked seven declarations against 17 obligations. The integrated manuscript uses the same pinned dependencies. |
| Boundary cases | The results apply to the empty subtheory and to the entire stated fragment. The positive reading and negative reading have different domains. |
| Editorial | The title, index, solution directory, chapter map and catalogue use the same section identifiers and page count. The conditional general transfer in Section 16.27 remains explicitly conditional. |
| Visual | The author inspected 21 sampled pages from the [print review](https://github.com/AItoBit/math-books/actions/runs/53286191645), including the contents, the four concluding sections and the solution directory. |
| Bibliography | The [annotated references](BIBLIOGRAPHY.md) locate the forcing background and the pinned Mathlib representations. The chapter conclusion refers to the earlier internal proof machinery. |
| Publication | The [format and native Verso checks](https://github.com/AItoBit/math-books/actions/runs/53286191709) compared the reviewed listings. EPUBCheck passed. Full checks on the final integrated commit and external review are separate. |

## Author review of Sections 16.160–16.166

Sections 16.160–16.161 show that any reindexing of the reflected roster with the same range still fails a specific coded closure test at an accepted collector. Sections 16.162–16.166 construct a small well-founded collapse, test it on two finite relations, and transport arbitrary formulas and theory truth to its transitive range.

The [block review](../../../library/05-graduate/foundations/F9/draft/chapters/closure-and-collapse.md) records twelve author checks. The [Lean replay](https://github.com/AItoBit/math-books/actions/runs/53292013104) audited the 16 declarations for 35 identified obligations. The [edition check](https://github.com/AItoBit/math-books/actions/runs/53294881541) compared all four rendered listings and passed strict EPUBCheck. The author inspected 28 sampled pages from the [print review](https://github.com/AItoBit/math-books/actions/runs/53294881572), including the new arguments, contents and worked-solution index. The final integrated branch build and outside review are separate.

## Author review of Sections 16.167–16.183

| Pass | Evidence or open check |
| --- | --- |
| Mathematical correctness | The hull retains old entries and supplies witnesses for all finite parameter prefixes. In the roster construction, ambient transitivity supplies an index for each member. |
| Logical architecture | The collapse supplies the transitive source. The root-slot argument uses the defining equation of the roster, independently of filter genericity. |
| Pedagogy | A constant singleton enumeration isolates the missing transitivity hypothesis before the theory argument. |
| Proof quality | A forcing witness is first moved to condition zero. Density closure then gives the prescribed condition. The converse theory argument uses the evaluated domain of the same roster. |
| Exercises | The four additions have two hints and a worked solution. Their roles are finite parameter coding, assignment transport, a missing child, and an infinite internal Power example. |
| Solutions | The references and destinations appear in the joint index. A separate reader solve-through remains open. |
| Lean | The integrated audit covers 40 new declarations for 88 inventoried obligations. The three deprecated conditional lemmas were replaced with the pinned toolchain's current equivalents. |
| Counterexamples | The absence of a particular constructed power name is deduced from a root guard. The infinite example still satisfies the internal formula at every condition. |
| Editorial | The argument preserves the meaning and scope of the conditional statement in Section 16.27. Its two general source and closure obligations are still open. |
| Visual | The 510-page layout preserves the type size of the Lean listings. It uses measured single-page treatments and two tighter prose blocks. All print listings and destinations were checked against the source. |
| Bibliography | The annotated bibliography points to Mathlib's countable sets and well-founded membership at the pinned revision. These provide the abstract enumeration and recursion, respectively. |
| Publication | The earlier 510-page snapshot retains its completed CI evidence. The current 510-page snapshot requires complete site and public checks at its own commit. |

## Author review of Sections 16.184–16.187

| Pass | Evidence or open check |
| --- | --- |
| Mathematical correctness | The pair counterexample uses a nonempty Boolean slot type. The absence of a reading uses membership irreflexivity at a quantified witness. |
| Logical architecture | The roster example uses the witness hull and the evaluation bridge. The second example uses the exact definitions of a proof system and a reading from the opening of Chapter 16. |
| Pedagogy | The first exercise distinguishes a name presentation from its value. The second separates lack of a derivation from satisfiability in a given semantics. |
| Proof quality | Both exercises track the quantifiers on conditions and admissible assignments. The assumption rules derive the stipulated premise. |
| Exercises | Each new problem has a difficulty rating, a conceptual hint and a strategy hint. |
| Solutions | Both solutions are indexed and contain the compiled listing. An independent solve-through is pending. |
| Lean | The integrated audit covers eight added declarations for 18 obligations under the pinned compiler and Mathlib. |
| Counterexamples | The first fails the two specified literal operations for the constant-guard roster. The second tests a specified weak proof system. |
| Editorial | The counterexamples preserve the exact scope of the conditional statement in Section 16.27. |
| Visual | Checked each listing and destination in the XeLaTeX print run and inspected pages 377, 382, 503 and 505. |
| Bibliography | The arguments use the book's definitions, earlier semantic results, and the pinned Mathlib theorem on irreflexivity of ambient membership. |
| Publication | The edition stays in draft while the exact-head full build, independent review and remaining general mathematical obligations are open. |

## Author review of Sections 16.188–16.201

The [block review](../../../library/05-graduate/foundations/F9/draft/chapters/power-name-templates.md) records the twelve author checks. The integrated ledger identifies 52 obligations linked to 28 compiled declarations. The two directions of the power-value proof use different hypotheses. Intersection closure supplies each template member, while transitivity makes every member of an internal witness eligible for the enumeration. The cut proof uses the Separation witness only after identifying truth and forcing at each guard. The separate Section 16.197a isolates trim closure before the application to quantified cuts. The author inspected rendered pages 7, 464, 487, 490, 501, 504, 505 and 509, including the contents, single and shared listings, and the solution index. Independent review remains open.

## Author review of Sections 16.202–16.213

The [block review](../../../library/05-graduate/foundations/F9/draft/chapters/pair-union-roster.md) records twelve author checks. The integrated ledger identifies 54 obligations linked to 30 declarations. The proofs use transitivity before applying internal membership tests, retain either pair input to a common stage, and distinguish equality of the search slot tests from equality of the literal search children. The author inspected rendered pages 7, 461, 496–499, 504 and 509. The linked running footer is attached to each print page, so it leaves the proof blocks together. Independent review remains open.

## Author review of Sections 16.214–16.229

The [block review](../../../library/05-graduate/foundations/F9/draft/chapters/reserved-search-roster.md) records twelve author checks. The integrated ledger identifies 81 obligations linked to 47 declarations. The proofs reserve an earlier even occurrence for each odd proposal, use finite-image containment only for finite inputs, and keep the first-range admission hypothesis visible in the general literal closure theorem. The output example checks two admissible witness assignments and distinguishes the actual subnames before comparing set values. The author inspected rendered pages 7, 495–497, 500, 502, 505 and 509. Dense listings flow from the left column to the right column in print and use the same source as the digital listings. Independent review remains open.

## Author review of Sections 16.230–16.242

The [block review](../../../library/05-graduate/foundations/F9/draft/chapters/ordinal-seed-roster.md) records twelve author checks. The integrated ledger identifies 53 obligations linked to 30 declarations. The collapse proof needs the transitive seed to identify the predecessor set of each seeded point. The ordinal application separates the evaluated collector from its exact presentations. The repeated-slot example tests that distinction directly. PDF, EPUB, the web reader and native Verso were compared against the compiled source. The author inspected the rendered contents, the new proof and exercise pages 497–505 and the solution index. Four proof continuations begin on odd-numbered pages after repagination. Independent review remains open.

## Author review of Sections 16.243–16.256

The [block review](../../../library/05-graduate/foundations/F9/draft/chapters/supported-name-closure.md) records twelve author checks. The integrated ledger identifies 63 obligations linked to 31 declarations. The child-request argument uses the cardinality of distinct subtrees. Source admission is proved at every stage, including failed decoding, and the reservation uses the same fixed first occurrences. The final exercise keeps the exact collectors with their separately stated support and first-range hypotheses. PDF, EPUB, the web reader and native Verso were compared against the compiled source. The author inspected contents pages 6–7, the new proof and exercise pages 496–505 and the solution index on page 509. The longer listings are read from the left column to the right column. Independent review remains open.

## Author review of Sections 16.257–16.264

The [block review](../../../library/05-graduate/foundations/F9/draft/chapters/representative-support.md) records twelve author checks. The integrated ledger identifies 34 obligations linked to 18 declarations. The ordinal three example distinguishes quotient membership from the number of literal children. The final roster criterion uses exactly the prescribed evaluation sequence. The author inspected contents pages 6–7, the new proof and exercise pages 500–505 and the solution index on page 509. Independent review remains open.

## Finding an argument

Open **Results, examples and worked solutions** in the [reader](index.html#results). Search a phrase or a Lean identifier and select a category. Each record links to the corresponding argument. Its axiom list is the union of the dependencies of its declarations. The exercise filter returns 211 ledger entries, which include unnumbered prompts. The solution category indexes individual steps, including the continuation of 4.9 in 4.10. Several exercises have more than one such step. Some worked counterexamples are indexed as counterexamples.

Tested the local reader in Chromium at 390 and 1270 CSS pixels. Checked the identifier, kind, anchor, statement, declarations and dependencies of every entry. Verified the exercise and counterexample filters, a query with no results and a jump from the theorem search for `supply_of_atoms` to Section 16.28. This is a local browser test. The public reader still needs testing after deployment.

## Provisional editorial assessment for Chapters 1–16

These provisional author scores cover the working manuscript. Independent review is pending. The editorial target is 98 points.

| Criterion | Points | Main reason for the deduction |
| --- | ---: | --- |
| Correctness | 17/20 | The quantifier checks above cover the main results. The semantic inventory still needs a second reader. |
| Proof rigor | 13/15 | Direct and imported arguments are distinguished. The final transfer still needs a construction discharging its model hypotheses. |
| Pedagogy | 9/12 | The repeated window example gives continuity. The jump to arbitrary preorders needs more practice. |
| Progression | 9/10 | Prerequisites and the dependency map are present. Chapter-level entry diagnostics are still sparse. |
| Lean | 8/10 | The ledger tracks visible declarations and dependencies. A separate review of incidental claims is outstanding. |
| Intuition | 6/8 | Switches and external catalogues motivate the proofs. Further geometric illustrations would help. |
| Examples | 7/8 | Counterexamples separate the hypotheses. A broader range of partial orders is still needed. |
| Exercises | 6/8 | Two hints and full solutions are present. The highest difficulty levels remain open. |
| Typography | 3/4 | Listings fit the print layout. More device testing is needed. |
| Bibliography | 2/3 | The annotated sources now cover W types, pre-sets and ZFSet. Broader reading remains to be added. |
| Originality and coherence | 2/2 | The same observation problem drives the argument from coordinate tests through reconstruction. |
| Total | **82/100** | The draft remains below the editorial target. |

## Reproduction and next step

From the repository root, install the versions in [the authoring record](../../../library/05-graduate/foundations/F9/draft/README.md) and make the pinned Mathlib cache available. Set EPUBCHECK_JAR to the validator jar. This checkpoint used EPUBCheck 5.3.0.

```sh
lake exe cache get Mathlib.Order.Ideal Mathlib.Data.W.Basic Mathlib.SetTheory.ZFC.Basic
lake build MathBooks.Forcing
lake env lean library/05-graduate/foundations/F9/draft/proofs/Audit.lean
python3 library/05-graduate/foundations/F9/draft/print/build.py --tex-engine xelatex
python3 library/05-graduate/foundations/F9/draft/print/build.py --check
java -jar "$EPUBCHECK_JAR" --failonwarnings curriculum/05-graduate/F9-forcing/Forcing.epub
python3 tools/book_folders.py --check
python3 tools/test_curriculum.py
python3 tools/test_school_editions.py
python3 tools/test_research_reader.py
python3 tools/build.py
```

Check whether any proposed common closure construction preserves previously tested parameter rows when the enumeration changes. Repeat the argument in 16.26u with empty blocks, then explain the obstruction in 16.26x. Check the completeness of the prose inventory and the entire exercise set independently. The 510-page print allocation is filled. Preserve the 510-page budget when incorporating the separately checked first-range block. The independent LaTeX replay matched the stored PDF except for the PDF trailer identifier.
