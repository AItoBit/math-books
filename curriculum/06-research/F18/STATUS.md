# F18 · Verification and editorial record

**DRAFT · Formalization in progress**. English research course. The measured length is 153 pages of the requested 400. The gap is 247 pages. See the [plan](PLAN.md) for the intended material. A successful build only establishes the checks it runs.

## Edition history

| Revision | Scope | Evidence |
|---|---|---|
| d9906d4 on main | 18 pages, 26 named proofs | Initial catalog and proof inventory |
| 0f99156 on this branch | 27 pages, 10 chapters, 41 proofs | [Baseline build](https://github.com/AItoBit/math-books/actions/runs/52295573300) |
| 98fab2f | 17-chapter manuscript checkpoint, 76 proofs | [Lean preflight](https://github.com/AItoBit/math-books/actions/runs/52299950338) |
| 7224a1f | 26-chapter manuscript checkpoint, 106 proofs | [Lean preflight and axiom log](https://github.com/AItoBit/math-books/actions/runs/52301441386/job/161749066357) |
| 8c42a6e | Integrated 94-page edition | [Verso and site build](https://github.com/AItoBit/math-books/actions/runs/52304249533) |
| 3026148 | Cover induction and conditional arithmetic criterion, 119 proofs | [Lean preflight and axiom log](https://github.com/AItoBit/math-books/actions/runs/52305733847/job/161763489582) |
| Current reading edition | 26 chapters, 153 pages and 119 proofs | [File digests](edition.json) and [PR build history](https://github.com/AItoBit/math-books/pull/76/checks) |

The intermediate 26-chapter check rejected Verso syntax and two incomplete applications of a reflexivity proof. The first cover check also caught a mismatch between positivity and nonzero in Nat.zero_pow. After supplying the positive exponent, the corrected preflight used the same manuscript bytes as the present reading copy. Earlier runs built the then-current reader separately. Use the check at the current PR head for the integrated reader.

## Inventory and methods

The [registry](registry.json) lists 51 numbered mathematical items, 29 tasks with hints and solutions, chapter headings, diagrams, and a record for each Lean proof. Its local references are name matches in source order. They serve as navigation aids. A kernel dependency graph and an exhaustive list of all claims in prose remain to be produced.

| Item | How it was counted |
|---|---|
| 26 chapters and 119 subheadings | Numbered chapter headings and all third-level headings in the module. The illustrated editions add 26 reading notes and 26 case studies. |
| 10 definitions, 12 lemmas, 7 propositions, 15 theorems, 3 corollaries | Numbered headings only. The Lean source also has 29 definitions, one abbreviation and one inductive type. |
| 3 examples and 1 application | Explicitly numbered items. Further calculations, counterexamples and applications occur in the exposition and problems. |
| 28 exercises and 1 workshop | All 29 have a difficulty level, a hint, a solution and a related code reference. A related reference can cover just part of a solution. |
| 119 named theorem proofs | Extracted from the module with documentation masked, compared with compiler output, and located in the illustrated editions. |
| 12 diagrams, 46 glossary entries and 6 annotated references | See the figure source, glossary and end of Chapter 26. |

The number of alternative arguments, implicit examples, counterexamples and open questions has not been audited separately. No research conjecture is claimed as solved.

## Formal boundary

The [Lean report](axioms.txt) is the compiler output for the source digest in the manifest. The check used Lean 4.36.0 with Verso mode and warnings as errors. This module imports Std. The repository pins Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The audit reports 27 declarations with no axiom dependencies, 6 using propext alone, 30 using propext and Quot.sound, and 56 also using Classical.choice. No new axioms, placeholder proofs or disallowed dependencies were detected. The successful preflight had zero Lean errors or warnings for this module.

| Chapters | Checked examples | Work left for a complete treatment |
|---|---|---|
| 1–4 | Finite convex presentations, sampling, reduced fractions, exact duplicate-free search, failure of a fourth-root estimate | Relate the abstract predicates to definability in real structures and the pairs to rational coordinates in an ordered field. Complete the transfer to general height notation. |
| 5–10 | Power searches, monotonicity, simultaneous thresholds, intersection and a determinant factorization | Formalize the geometric interpretation of signed area and quantitative refinements of the counting examples. |
| 11–14 | Complement on natural observation times, projection identities, graph lists, eventual direction | Develop the real field semantics, cell decomposition, dimension and monotonicity theorems. A supplied graph presentation is a hypothesis. |
| 15–17 | Neighbor inequalities, certified cutoffs, integral lifts and a determinant of one | Connect signed integral and real determinants and prove the field-valued height transfer. |
| 18–20 | Integer squeeze, sharpness, degree arithmetic and concatenation bound | Supply Rolle interpolation, matrix rank, smooth parameterization, uniform isolation, algebraic part and plane counting in Lean. |
| 21–22 | Residue order, boundary duplication, reduction inequalities and discriminant examples | Construct analytic lifts and Galois orbits. Justify definability, descent and the orbit estimates used in applications. |
| 23–26 | Witness transport, subpower growth by induction on cover depth, rescaling, orientation, bounded complexity and finite lists | Prove the uniform hypersurface input and the geometric construction of the decreasing cover families, algebraic-height and block theorems, functional transcendence and arithmetic applications. |

The [proof guide](guide.tsv) connects each numbered text item to the relevant definitions and proofs, where present. Theorem 23.5 checks the numerical induction on abstract covers, and Theorem 26.4 checks the deduction of a uniform bound from a power estimate. Theorem 23.1 is a mathematical reduction using cited structural inputs. The proof of `descend_absence` captures only a logical implication in that reduction. Likewise `tenth_budget` checks integer inequalities without proving the chart theorem. Counting compiled declarations would give a misleading denominator for the formal coverage of these results. Overall coverage, proof-method correspondence, exercise formalization percentages and the total remaining obligation count are undetermined.

## Review evidence

- [Exact arithmetic checks](examples.py) independently recomputed 205 complete height searches, 115 neighbor intervals, 32,509 determinants and 5,425 reduced-form inequalities. Tests include height zero, a plateau, a jump and the first strict degree cutoff. The new checks also cover the 47-point census, the complete open window, four reduced quadratic forms of discriminant −23 and the numerical complexity bound of 867. Finite experiments complement the general proofs.
- [Publication checks](publish.py) rendered each PDF page, checked the text margins and 514 PDF destinations, inspected 569 HTML links, verified EPUB spine and XML references, and recovered the code blocks in source order. The [proof index](proofs.md) gives the page and EPUB chapter for each named proof. The EPUB was opened with MuPDF at two screen widths and includes EPUB 3 navigation plus a backward-compatible NCX. EPUBCheck validation and tests on physical readers remain open.
- The illustrated files include the same module, additional reading aids and [26 case studies](studies.md). These include further arguments on paper, such as the coprime-pair estimate, an explicit decomposition and the sharp bound in the numerical finiteness problem. These are outside the 119-proof count. The site stages the chapter reader, native Verso and downloadable files. Merging and production deployment are separate steps.
- The remaining editorial review includes independent mathematical review, solution-by-solution comparison of methods, full result and symbol indexes and an accessibility pass. No external peer review or numerical quality score is claimed. The length and formalization requirements are still open.

## Sources for checking the main inputs

- [van den Dries, Tame Topology and O-minimal Structures](https://doi.org/10.1017/CBO9780511525919) for cells and dimension.
- [Pila and Wilkie, The rational points of a definable set](https://doi.org/10.1215/S0012-7094-06-13336-7) for the rational counting statement.
- [Bhardwaj and van den Dries, On the Pila-Wilkie theorem](https://arxiv.org/abs/2010.14046) for uniformity, parameterization and blocks.
- [Pila and Zannier, Rational points in periodic analytic sets and the Manin-Mumford conjecture](https://arxiv.org/abs/0802.4016) for the orbit method.
- [Pila, On the algebraic points of a definable set](https://ora.ox.ac.uk/objects/uuid%3A3d2a4297-1857-4fef-ab65-a9c3ab3065ad) for bounded degrees.
- [Pila, O-minimality and the André-Oort conjecture for Cⁿ](https://doi.org/10.4007/annals.2011.173.3.11) for modular applications.
