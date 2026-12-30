# F21 · Edition and verification record

**DRAFT · Formalization in progress**  
Algorithmic Randomness · English research volume · 28 December 2026

The rendered PDF has **350 pages** against the curriculum target of 350. This edition extends a four-chapter, 18-page draft with 24 Lean proofs. It assumes F5, Computability, and P3, Probability Theory. The [original plan](PLAN.md) allocated space by topic. The [reading routes](README.md) give the measured chapter ranges.

## Mathematical inventory

| Item | Evidence |
|---|---|
| 26 chapters, 260 chapter subsections | Count the numbered level-two headings and the level-three headings inside them, including study subheadings. The introductory material is separate. |
| 70 numbered mathematical entries | 18 definitions, 15 lemmas, 11 propositions, 24 theorems and 2 corollaries. See [guide.tsv](guide.tsv). Other elementary concepts are defined in running text. |
| 52 named mathematical assertions | Each has a written argument or derivation. Their decomposition into all necessary Lean propositions remains incomplete. |
| 26 worked case studies | One in every chapter. Chapter 10 includes an alternative proof by interpolation at square times. |
| 26 notes on reading proofs | These discuss quantifiers, endpoints, proof dependencies and the limits of the abstractions in Lean. |
| 52 graded problems and 52 solutions | 51 exercises and one workshop. There are 23 at level 2, 24 at level 3 and 5 at level 4. Each has a hint and at least one related declaration. See [the solution register](EXERCISES.md). |
| 19 numbered figures | Vector illustrations in print with captions and image descriptions in the digital editions. The cover drawing is separate. |
| Back matter | [Eight seminar meetings](seminar.md), case and illustration index, method guide, [71 glossary entries](glossary.tsv), problem and proof indexes. |
| 7 annotated references | Chapter 26 and [stable source links](README.md#reading-beyond-this-volume). |
| Open research claims | None. The exposition of lowness in Section 26.3 explicitly cites a deep equivalence. Its proof is outside this edition. |

Examples of counterarguments include early pricing before a fork has time to read a bit, two forecasts selected under different information rules, a sharp maximal bound, incompatible clocks for numerical tails, an inclusive halting endpoint, nonrandom interleavings with random marginals and a stream of dimension one with a computable pattern. Applications include fair replication of a pattern claim, code allocation, oracle queries, likelihood ratios and changing a reference law. Examples and applications also occur within proofs, so these are selected witnesses rather than a census of unnumbered passages.

## Lean record

The [module](F21.lean) and [canonical copy](../../../MathBooks/Research/F21.lean) must agree byte for byte. The build uses Lean 4.36.0 in Verso mode with warnings treated as errors. The repository pins Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. This module imports Std and does not import Mathlib.

- The [compiler report](axioms.txt) records the source SHA-256 and all 149 named theorem declarations in order. The formal development also includes 58 definitions, four abbreviations and two inductive types.
- The source scan excludes documentation. There are zero proof placeholders, zero new axiom declarations and zero uses of unsafe proof escapes. The English verb in “Two machines admit simulations” in Exercise 14.6 occurs in documentation.
- The compiler reports only the standard dependencies `propext`, `Classical.choice` and `Quot.sound` across the development. The checker rejects any other dependency, compilation error or warning in the module.
- [Proof concordance](proofs.md) maps every formal result to its source line, PDF page and EPUB chapter. [registry.json](registry.json) adds local syntactic references, problem locations and formal scope. The local references are textual matches, not a kernel dependency graph.
- [The first full proof check](https://github.com/AItoBit/math-books/actions/runs/52318531982/job/161806981840) checked the 149 proofs. [The full manuscript check](https://github.com/AItoBit/math-books/actions/runs/52320606726/job/161814117684) includes the additional prose. These were manuscript checks. For the integrated reader and native Verso build use the [latest revision of PR 78](https://github.com/AItoBit/math-books/pull/78/checks).

The result count is for the submitted Lean statements. There is no established denominator for all formal obligations of the prose. The fraction of the mathematics fully formalized, the fraction using exactly the written proof method, and the fraction of complete exercise solutions formalized are **undetermined**. Linking 52 problems to 52 related results measures traceability. It does not certify whole-solution correspondence.

## Where the main proof obligations remain

| Chapters | Checked component | Additional mathematical work required in Lean |
|---|---|---|
| 1–5 | Finite trees, prediction, stopping, payment, union, complement and intersection | Identify these counts with the intended measure on infinite streams and formalize the effective version of a forecast. |
| 6–9 | Finite witnesses, refinement, accepted budgets, routing and threshold counts | Construct computable open enumerations, prove compactness and continuity of measure in that model, and formalize the full universal and Solovay test constructions. |
| 10–12 | Polynomial cancellations, a moment recurrence, selectors and synchronization of gains | Derive the recurrence from the product expectation, formalize almost-sure limits and effective exceptional events, and build the infinite sum of accounts. |
| 13–16 | Free-space bounds, profile comparisons, the conditional coding criterion and geometric charges | Build the online machine, its domain and an optimal simulator. Verify the hypotheses of the coding criterion for actual K and actual Martin-Löf tests. |
| 17–19 | Tail exclusions, synchronized comparisons, price windows | Formalize Ω as a real, partial decoding of its true prefixes, the noncomputability input and computable approximation of the martingale. |
| 20–23 | Simulation, joins, the diagonal, parsing, fiber logic and inverse coding | Supply an oracle computation model, the product measure argument, uniform clipping, effective compact images and recurrence estimates. |
| 24–26 | Retained length inequalities, rational weights, overheads and logical incompatibility | Prove the limiting-rate formulas, Bernoulli estimates and machine-level recodings. The equivalence cited in Section 26.3 is a separate research-scale formalization. |

## Reading edition checks

The [renderer](publish.py) measures pages, rasterizes every PDF page, checks the text bounds and validates all internal PDF targets. It rejects duplicate page text, missing references, overfull boxes, missing glyphs, duplicate substantial paragraphs and any print count other than 350. It compares all 219 code blocks in source order, ignoring whitespace for print wrapping. The PDF contains 764 internal links. The offline HTML contains 1,030 local links, including per-chapter section navigation, search and exercise return links.

The EPUB is a reflowable EPUB 3 archive with 35 spine documents. Checks cover the uncompressed first mimetype entry, archive integrity, XML parsing, manifest references, navigation, fragment targets, images, and agreement of code and chapter text. Reflow was inspected at widths 390 and 720. An external EPUBCheck certification and broad device testing are outstanding.

The [independent examples](examples.py) use exact fractions or integer enumeration. They include all games in the three-dollar example through fourteen tosses, fourth moments through twelve steps, requests and their free inventory, every difference-map input through length ten and rational-law expectations through eight bits. Finite enumeration cannot establish convergence or effective uniformity.

The [edition manifest](edition.json) binds the source, reading formats, editorial maps, audit, program files and example checks. The publication workflow stages the native Verso module, a chapter reader, the illustrated HTML and the downloadable files. The branch is a draft. A pull request build supplies a site archive. The public site changes on deployment from main.

## Editorial assessment

No independent editorial score or semantic sign-off has been obtained. The following evidence is organized by the requested rubric. The weights are possible points, with no invented grade.

| Criterion | Weight | Evidence and remaining review |
|---|---:|---|
| Mathematical correctness | 20 | Exact finite checks, counterexamples and Lean statements. The infinite arguments still require a specialist reading. |
| Rigor and completeness | 15 | Explicit hypotheses and methods for 70 entries. Outstanding formal obligations are listed above. |
| Pedagogy | 12 | Progressive proofs, 26 reading notes and 52 hints. No learner trial has been conducted. |
| Logical progression | 10 | The finite stopping argument precedes effective tests and the code allocator precedes Levin–Schnorr. Named cross-references are checked against the outline. |
| Lean 4 | 10 | 149 proofs with axiom records. No claim of complete semantic correspondence. |
| Intuition | 8 | One initial forecast question returns in the explanation of oracle access. |
| Examples | 8 | 26 distinct cases and independent finite checks. |
| Exercises | 8 | Every listed problem has an answer, a hint, and a formal scope note. |
| Typography and visualization | 4 | 350 rendered pages, vector illustrations and automated layout checks. Representative pages inspected visually. |
| Bibliography | 3 | Seven linked sources and annotated entry points. Full citation-by-claim review remains outstanding. |
| Originality and coherence | 2 | The cases connect the same fair prices across probability, coding and computability. No external editorial review has been claimed. |

An independent mathematical and editorial review, a complete formal obligation inventory and the missing machine-level proofs are required before treating this as a fully verified edition.
