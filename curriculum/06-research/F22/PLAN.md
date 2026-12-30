# F22 · Editorial plan and initial audit

At f08a2dd0711e6e9438738aa393b8a5f29613f442 the merged F22 working copy from PR 62 has 15 printed pages, five chapters, five worked exercises and thirteen checked declarations. The two Lean files agree with digest ab134d554849d503a0f656be59547ddcca2e6676bf11d07456abe59e73769ffd and the PDF, EPUB and HTML match the edition manifest. The F22 branch search found the two earlier batch branches. The catalogue requires 350 pages at research level after F13 (Proof Theory) and N7 (Functional Analysis). The project pins Lean, Mathlib and Verso at 4.36.0. The checked core can use Std, including arithmetic and lists.

## Questions and page allocation

| Planned pages | Dependency and aim |
| ---: | --- |
| 10 | Reading routes, notation, proof obligations and tools |
| 50 | The last change, finite windows, search, coarse instruments and synchronization. Retain the original proofs and add tests for boundaries and cost. |
| 62 | Quantifier order, counterexamples, witness and challenge operations, negative reasoning, majorants. Derive an effective bound from the recorder contracts. |
| 56 | Sharp bounds, fluctuations, errors, charging and finite observations. Distinguish progress, grades and the amount of data used. |
| 58 | Metric precision, Cauchy information, stability under operations, contraction and residual estimates. Track every loss of accuracy. |
| 60 | Covering, approximate points, Fejér estimates and simultaneous search. Locate a good block using the finite collision lemma. |
| 32 | Case studies and seminar problems testing translation, composition and limits on the extracted information. |
| 22 | Bibliography, notation, exercise routes, declaration and dependency indexes |
| 350 | Editorial target, subject to rendering and content checks |

Each topic starts from a challenge, gives the hypotheses, derives a witness or majorant and tests what survives a change of input. Proof code follows each argument. Exercises have hints and solutions. The original theorem names stay fixed. The manuscript is the source of the edition, result and exercise registers. Diagrams will show concrete runs and dependencies. In particular the site should distinguish the native Lean output from the offline illustrated reading copy.

## Literature and formal boundaries

Use Kohlenbach for functional interpretations, Gerhardy and Kohlenbach for general metatheorems, Avigad, Gerhardy and Towsner for local stability, and Kohlenbach, Leuştean and Nicolae for quantitative Fejér arguments. Distinguish the worked extractions from general soundness theorems and separately cited applications. Compare Mathlib/Topology/MetricSpace/Cauchy.lean at the pinned revision with the precision formulation. Avoid counting a proof of one implication as formalizing the entire surrounding theory.
