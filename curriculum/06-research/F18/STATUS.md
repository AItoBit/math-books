# F18 · Verification and editorial record

**DRAFT · Formalization in progress**. English research course. The measured length is 94 pages of the requested 400. The gap is 306 pages. See the [plan](PLAN.md) for the intended material. A successful build only establishes the checks it runs.

## Edition history

| Revision | Scope | Evidence |
|---|---|---|
| d9906d4 on main | 18 pages, 26 named proofs | Initial catalog and proof inventory |
| 0f99156 on this branch | 27 pages, 10 chapters, 41 proofs | [Baseline build](https://github.com/AItoBit/math-books/actions/runs/52295573300) |
| 98fab2f | 17-chapter manuscript checkpoint, 76 proofs | [Lean preflight](https://github.com/AItoBit/math-books/actions/runs/52299950338) |
| 7224a1f | 26-chapter manuscript checkpoint, 106 proofs | [Lean preflight and axiom log](https://github.com/AItoBit/math-books/actions/runs/52301441386/job/161749066357) |
| Current reading edition | 26 chapters, 94 pages and 106 proofs | [File digests](edition.json) and [PR build history](https://github.com/AItoBit/math-books/pull/76/checks) |

The intermediate 26-chapter check rejected Verso syntax and two incomplete applications of a reflexivity proof. The corrected preflight used the same manuscript bytes as the present reading copy. Earlier runs built the then-current reader separately. Use the check at the current PR head for the integrated reader.

## Inventory and methods

The [registry](registry.json) lists 46 numbered mathematical items, 27 tasks with hints and solutions, chapter headings, diagrams, and a record for each Lean proof. Its local references are name matches in source order. They serve as navigation aids. A kernel dependency graph and an exhaustive list of all claims in prose remain to be produced.

| Item | How it was counted |
|---|---|
| 26 chapters and 109 subheadings | Numbered chapter headings and all third-level headings in the module. The illustrated editions add 26 reading notes. |
| 9 definitions, 11 lemmas, 7 propositions, 13 theorems, 2 corollaries | Numbered headings only. The Lean source also has 23 definitions, one abbreviation and one inductive type. |
| 3 examples and 1 application | Explicitly numbered items. Further calculations, counterexamples and applications occur in the exposition and problems. |
| 26 exercises and 1 workshop | All 27 have a difficulty level, a hint, a solution and a related code reference. A related reference can cover just part of a solution. |
| 106 named theorem proofs | Extracted from the module with documentation masked, compared with compiler output, and located in the illustrated editions. |
| 8 diagrams, 40 glossary entries and 6 annotated references | See the figure source, glossary and end of Chapter 26. |

The number of alternative arguments, implicit examples, counterexamples and open questions has not been audited separately. No research conjecture is claimed as solved.

## Formal boundary

The [Lean report](axioms.txt) is the compiler output for the source digest in the manifest. The check used Lean 4.36.0 with Verso mode and warnings as errors. This module imports Std. The repository pins Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The audit reports 26 declarations with no axiom dependencies, 3 using propext alone, 23 using propext and Quot.sound, and 54 also using Classical.choice. No new axioms, placeholder proofs or disallowed dependencies were detected. The successful preflight had zero Lean errors or warnings for this module.

| Chapters | Checked examples | Work left for a complete treatment |
|---|---|---|
| 1–4 | Finite convex presentations, sampling, reduced fractions, exact duplicate-free search, failure of a fourth-root estimate | Relate the abstract predicates to definability in real structures and the pairs to rational coordinates in an ordered field. Complete the transfer to general height notation. |
| 5–10 | Power searches, monotonicity, simultaneous thresholds, intersection and a determinant factorization | Formalize the geometric interpretation of signed area and quantitative refinements of the counting examples. |
| 11–14 | Complement on natural observation times, projection identities, graph lists, eventual direction | Develop the real field semantics, cell decomposition, dimension and monotonicity theorems. A supplied graph presentation is a hypothesis. |
| 15–17 | Neighbor inequalities, certified cutoffs, integral lifts and a determinant of one | Connect signed integral and real determinants and prove the field-valued height transfer. |
| 18–20 | Integer squeeze, sharpness, degree arithmetic and concatenation bound | Supply Rolle interpolation, matrix rank, smooth parameterization, uniform isolation, algebraic part and plane counting in Lean. |
| 21–22 | Residue order, boundary duplication, reduction inequalities and discriminant examples | Construct analytic lifts and Galois orbits. Justify definability, descent and the orbit estimates used in applications. |
| 23–26 | A logical implication for witnesses, linear rescaling, orientation and growth comparisons | Prove the uniform hypersurface input, parameterized induction, algebraic-height and block theorems, functional transcendence and arithmetic applications. |

Theorem 23.1 is a mathematical reduction using cited structural inputs. The proof of `descend_absence` captures only a logical implication in that reduction. Likewise `tenth_budget` checks integer inequalities without proving the chart theorem. Counting compiled declarations would give a misleading denominator for the formal coverage of these results. Overall coverage, proof-method correspondence, exercise formalization percentages and the total remaining obligation count are undetermined.

## Review evidence

- [Exact arithmetic checks](examples.py) independently recomputed 205 complete height searches, 115 neighbor intervals, 32,509 determinants and 5,425 reduced-form inequalities. Tests include height zero, a plateau, a jump and the first strict degree cutoff. Finite experiments complement the general proofs.
- [Publication checks](publish.py) rendered each PDF page, checked the text margins and 311 PDF destinations, inspected 366 HTML links, verified EPUB spine and XML references, and recovered the code blocks in source order. The [proof index](proofs.md) gives the page and EPUB chapter for each named proof. EPUBCheck certification and device testing remain open.
- The illustrated files include the same module and additional reading aids. The site stages the chapter reader, native Verso and downloadable files. Merging and production deployment are separate steps.
- The remaining editorial review includes independent mathematical review, solution-by-solution comparison of methods, full result and symbol indexes and an accessibility pass. No external peer review or numerical quality score is claimed. The length and formalization requirements are still open.

## Sources for checking the main inputs

- [van den Dries, Tame Topology and O-minimal Structures](https://doi.org/10.1017/CBO9780511525919) for cells and dimension.
- [Pila and Wilkie, The rational points of a definable set](https://doi.org/10.1215/S0012-7094-06-13336-7) for the rational counting statement.
- [Bhardwaj and van den Dries, On the Pila-Wilkie theorem](https://arxiv.org/abs/2010.14046) for uniformity, parameterization and blocks.
- [Pila and Zannier, Rational points in periodic analytic sets and the Manin-Mumford conjecture](https://arxiv.org/abs/0802.4016) for the orbit method.
- [Pila, On the algebraic points of a definable set](https://ora.ox.ac.uk/objects/uuid%3A3d2a4297-1857-4fef-ab65-a9c3ab3065ad) for bounded degrees.
- [Pila, O-minimality and the André-Oort conjecture for Cⁿ](https://doi.org/10.4007/annals.2011.173.3.11) for modular applications.
