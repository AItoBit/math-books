# Forcing · Review of Chapters 1–5

This is an author’s review of the working text. Independent mathematical, pedagogical and copy reviews are still open. The PDF has 64 pages against a 510-page target. Its 60 sections run from pages 4 to 63. Page 1 introduces the problem and its diagram, pages 2 and 3 give the contents and page 64 supplies conventions, reading routes and references.

## What the counts mean

The [ledger](../../../library/05-graduate/foundations/F9/draft/obligations.tsv) groups related declarations by mathematical task, including examples in running prose. The ledger, the [Lean source](../../../MathBooks/Forcing.lean) and [the generated audit](audit.json) can be checked against one another. Each entry has a section number, a kind, a statement and one or more declaration names. One exercise can entail several tasks. A declaration can be a definition, and one Lean theorem can prove several clauses.

| Chapter | Inventoried tasks | Linked to Lean | Lean declarations | Exercises |
| --- | ---: | ---: | ---: | ---: |
| 1. Finite information | 23 | 23 | 29 | 2 |
| 2. Meeting countably many requests | 23 | 23 | 30 | 3 |
| 3. Recovering a branch from a filter | 20 | 20 | 26 | 2 |
| 4. External enumerations | 26 | 26 | 39 | 3 |
| 5. Local density and dense embeddings | 31 | 31 | 41 | 4 |
| Total | 123 | 123 | 165 | 14 |

The mapping covers 123/123 (100%) of the tasks currently identified. This measures traceability only. The draft has 107 theorem declarations and 58 definitions or abbreviations. The ledger may still omit implicit claims. The full-volume denominator and the fraction independently reviewed remain undetermined. In particular there is no assertion here about the existence of a transitive model, the forcing theorem or the preservation of any set-theoretic axiom.

## Twelve review passes

| Pass | Evidence and limits |
| --- | --- |
| Mathematical correctness | Checked the directions of extension and weakening. In 2.6 the unique object is a branch through a fixed play. In 4.4 the existential quantifier for the filter precedes the universal quantifier for the requests. |
| Logical architecture | The proof of the coordinate test uses a completion on either tail, before splitting is introduced. Genericity in 2.10 uses 2.6. Reconstruction uses the length hypotheses only from 3.2 onward. The [dependency plan](STATUS.md) identifies later prerequisites. |
| Pedagogy | The opening two-bit window recurs in 1.4 and 2.2. The diagonal example in 4.12 separates allowed sequences from outside sequences. Further exercises on this distinction are needed before the treatment of models. |
| Proof quality | Section 2.5 checks both possible temporal orders. Section 3.10 transfers an imported ideal theorem. Section 4.8 also gives a direct indexed transfer under the stronger all-dense hypothesis. The two routes have different hypotheses. |
| Exercises | Fourteen questions have difficulty ratings, a conceptual hint and a strategy. Questions range from two to four stars. The high-difficulty end of the planned scale remains open. |
| Solutions | The comparability problem can be solved by comparing lengths. In 2.2 distinct prefixes give the two hits. In 4.9 use the reversed order, where a successor is stronger. Section 4.10 supplies the final obstruction. Solutions are inline, with explicit links from each problem in the reader, PDF and EPUB. An independent solve-through is outstanding. |
| Lean | The driver queries dependencies for every recorded declaration. An unused preorder assumption in the roster proof was removed by giving the interpretation its own unconstrained type. Verify the pinned imports and each dependency list with the commands below. The source follows the repository’s literate file convention, which can produce a module-system advisory for the Mathlib import. |
| Counterexamples | Section 2.3 exhibits loss of a hit after padding. Section 3.4 deletes the empty list but retains both unboundedness and directedness. Section 3.5 retains weakening but loses unboundedness. Sections 4.9–4.10 show why coverage alone fails for the reverse implication. |
| Editorial | Corrected the description of appending a bit. Its value need not differ from the previous last bit. Standardized the direction of the phrase “a branch fits a condition” in 3.3. |
| Visual | Inspected rendered examples, contents, proof pages, a long exercise and the conventions page. Fixed run-in appendix headings. The print generator compares each extracted listing after removing whitespace and rejects overfull boxes and missing glyphs. Device-specific EPUB layout and keyboard navigation still require review. |
| Bibliography | The [source notes](STATUS.md) separate the imported Mathlib result from the background notes. Historical and metatheoretic chapters still need their own references. |
| Publication | The site build checks edition hashes, proof dependencies, registry totals and the visible code in the three digital formats. The catalogue checks cover the F9 links. Ten missing solution anchors were fixed by wrapping the solutions in identified blocks. Final approval requires the complete manuscript, clean CI for its last revision, deployment and a live-link check. |

## Transfer between orders

In 5.1–5.4 an incompatible condition discharges the global test, while a filter through the original condition must take the other alternative. In 5.8 predensity supplies a common refinement and the proof uses weakening to get an element of the original set. In 5.9–5.13 the test pulled back to the source asks for an image below a witness. Direct inverse image can fail even for dense subsets, as doubling and the odd numbers show. In 5.14–5.18 the converse requires an image in the filter below each of its members. An externally encoded target gives enough requests to arrange that property. This restricts the collection of conditions, without claiming countability of their power set.

## Provisional editorial assessment for Chapters 1–4

These scores apply only to the opening chapters. They document editorial judgment, not a release grade.

| Criterion | Points | Main reason for the deduction |
| --- | ---: | --- |
| Correctness | 17/20 | The quantifier checks above cover the main results. The semantic inventory still needs a second reader. |
| Proof rigor | 13/15 | Direct and imported arguments are distinguished. The transfer to models remains to be established. |
| Pedagogy | 9/12 | The repeated window example gives continuity. The jump to arbitrary preorders needs more practice. |
| Progression | 9/10 | Prerequisites and the dependency map are present. Chapter-level entry diagnostics are still sparse. |
| Lean | 8/10 | The ledger tracks visible declarations and dependencies. A separate review of incidental claims is outstanding. |
| Intuition | 6/8 | Switches and external catalogues motivate the proofs. Further geometric illustrations would help. |
| Examples | 7/8 | Counterexamples separate the hypotheses. A broader range of partial orders is still needed. |
| Exercises | 6/8 | Two hints and full solutions are present. The highest difficulty levels remain open. |
| Typography | 3/4 | Listings fit the print layout. More device testing is needed. |
| Bibliography | 2/3 | Two annotated sources suffice for the opening proofs. Broader reading remains to be added. |
| Originality and coherence | 2/2 | The same observation problem drives the argument from coordinate tests through reconstruction. |
| Total | **82/100** | The opening chapters remain below the editorial target. |

## Reproduction and next step

From the repository root, install the versions in [the authoring record](../../../library/05-graduate/foundations/F9/draft/README.md) and make the pinned Mathlib cache available. Set EPUBCHECK_JAR to the path of EPUBCheck 5.4.0.

```sh
lake exe cache get Mathlib.Order.Ideal
python3 library/05-graduate/foundations/F9/draft/print/build.py
java -jar "$EPUBCHECK_JAR" curriculum/05-graduate/F9-forcing/Forcing.epub
python3 tools/book_folders.py --check
python3 tools/test_curriculum.py
python3 tools/test_school_editions.py
python3 tools/build.py
```

Continue by interpreting ground-model codes. Separate the external enumeration from the absoluteness of the order and membership tests before introducing names.
