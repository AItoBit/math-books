# C31 · First-Order Methods

400 PDF pages · 69 chapters · 136 solved exercises · 22 figures

[PDF](C31.pdf) · [EPUB](C31.epub) · [Verso source](C31.lean) · [Offline HTML](C31.html)

This research working edition assumes C17, Convex Analysis, and P3, Probability Theory. Chapters 1–17 develop deterministic and stochastic oracle models. Chapters 18–34 study proximal maps, mirror geometry and primal–dual splitting. Chapters 35–51 analyze acceleration, error and lower bounds. The final part covers finite sums, variance reduction, stationarity and the design of nonconstant step schedules.

The numerical seminar compares stability on a quadratic with a worst-case construction on a function that changes curvature. The experiments use exact arithmetic so that cancellations can be checked independently.

[Experiment source](Experiment/reproduce.py) · [Exact results](Experiment/results.json)

Run `python Experiment/reproduce.py` in this directory using Python 3.10 or newer. The output reproduces the included JSON with no third-party packages or random seed.

## Proof coverage

Lean 4.36.0 checks 272 named declarations. Each numbered result includes an English argument and a Lean statement specifying the checked claim. Some statements cover a finite model, a numerical implication or an intermediate step. The general theory also relies on mathematical arguments and cited results outside Lean. This working edition awaits independent review.

[Proof index](proofs.md) · [Lean dependencies](axioms.txt) · [Audit](audit.json) · [Hashes and page numbers](edition.json)

## Additional Lean 4 formalization

[Compile the book and supplement](Lean/README.md) · [Proofs](Lean/C31Lab/Formalization.lean) · [Example](Lean/C31Lab.lean) · [Axiom report](Lean/axioms.txt)

The supplement adds 30 public theorems beyond the 272 declarations in the Verso source. Run `lake build` in the Lean directory. The project uses only Lean 4.36.0 and its standard library.

[Finite-horizon proofs](Lean/C31Lab/Formalization.lean) cover signed integer potentials, projection and mirror comparisons, variable weights, error budgets and consequences for the best, mean and last gaps under their respective assumptions. The four-step example runs the comparison through to an explicit bound.

[The one-step certificate](Lean/C31Lab/Certificate.lean) checks the Gram identity of Chapter 62 and derives the bound from three scaled interpolation inequalities and a list of coordinate rows. It covers a rational step between zero and three halves, including the endpoint and equality data for the clipped and quadratic examples. The analytic reduction to these finite hypotheses and the interpretation of the integer scaling are given in the text.

## Rebuild

To build just this volume in native Verso, copy the [Verso project](Verso/) to an empty directory, then copy [C31.lean](C31.lean) into its new MathBooks/Research/ subdirectory. Run `lake build :literateHtml` from that project root. Open `.lake/build/literate-html/index.html`. The native site presents the textual descriptions of the figures.

For the illustrated editions, follow the [renderer guide](../../../tools/research_inline/README.md) and run `python tools/research_inline/build.py C31` in the repository root. The canonical [module](../../../MathBooks/Research/C31.lean) and the copy here are byte-identical.

## Contents

| Chapter | PDF page |
| --- | ---: |
| [Introduction](C31.pdf#page=6) | 6 |
| [1. What an oracle knows](C31.pdf#page=11) | 11 |
| [2. One supporting plane controls all points](C31.pdf#page=17) | 17 |
| [3. A quadratic allowance for a linear model](C31.pdf#page=23) | 23 |
| [4. Curvature below as well as above](C31.pdf#page=28) | 28 |
| [5. Descent before convexity](C31.pdf#page=33) | 33 |
| [6. A distance that pays for suboptimality](C31.pdf#page=38) | 38 |
| [7. A price for changing gradients](C31.pdf#page=44) | 44 |
| [8. An exact worst-case constant](C31.pdf#page=49) | 49 |
| [9. A contraction from two curvature bounds](C31.pdf#page=56) | 56 |
| [10. Exact line search can keep turning](C31.pdf#page=61) | 61 |
| [11. A projection remembers the normal direction](C31.pdf#page=67) | 67 |
| [12. A subgradient can point uphill](C31.pdf#page=73) | 73 |
| [13. Choose the step without a horizon](C31.pdf#page=78) | 78 |
| [14. A stochastic oracle is a conditional promise](C31.pdf#page=83) | 83 |
| [15. Which stochastic iterate should we return?](C31.pdf#page=89) | 89 |
| [16. Smooth stochastic descent and a noise floor](C31.pdf#page=96) | 96 |
| [17. Measure the step that remains feasible](C31.pdf#page=102) | 102 |
| [18. A gradient step with a nonsmooth destination](C31.pdf#page=108) | 108 |
| [19. A differentiable price for moving](C31.pdf#page=113) | 113 |
| [20. Forward on the smooth term and backward on the rest](C31.pdf#page=118) | 118 |
| [21. What vanishes at a constrained solution?](C31.pdf#page=124) | 124 |
| [22. Paying for one coordinate at a time](C31.pdf#page=130) | 130 |
| [23. Probabilities and separable penalties](C31.pdf#page=136) | 136 |
| [24. Replace the squared distance](C31.pdf#page=142) | 142 |
| [25. Mirror descent as a comparison argument](C31.pdf#page=147) | 147 |
| [26. Entropy and the price of many choices](C31.pdf#page=153) | 153 |
| [27. Smoothness measured by another function](C31.pdf#page=159) | 159 |
| [28. An operator with no objective function](C31.pdf#page=165) | 165 |
| [29. Resolvents and implicit iterations](C31.pdf#page=171) | 171 |
| [30. Two reflections and a hidden solution](C31.pdf#page=176) | 176 |
| [31. Two copies and a multiplier](C31.pdf#page=182) | 182 |
| [32. A gap with two opponents](C31.pdf#page=187) | 187 |
| [33. Two evaluations and a stable rotation](C31.pdf#page=192) | 192 |
| [34. A coupled primal and dual step](C31.pdf#page=198) | 198 |
| [35. A method is a polynomial on a quadratic](C31.pdf#page=205) | 205 |
| [36. The minimax polynomial](C31.pdf#page=210) | 210 |
| [37. The heavy ball on a quadratic](C31.pdf#page=216) | 216 |
| [38. A cycle hidden between quadratic regions](C31.pdf#page=221) | 221 |
| [39. Store the lower models](C31.pdf#page=227) | 227 |
| [40. Derive the accelerated step](C31.pdf#page=232) | 232 |
| [41. A contracting model under strong convexity](C31.pdf#page=237) | 237 |
| [42. Where to evaluate the gradient](C31.pdf#page=242) | 242 |
| [43. A lower model from a proximal step](C31.pdf#page=247) | 247 |
| [44. FISTA and a telescoping distance](C31.pdf#page=252) | 252 |
| [45. Restart with a reason](C31.pdf#page=257) | 257 |
| [46. One new coordinate per call](C31.pdf#page=262) | 262 |
| [47. Hiding a chain from unrestricted queries](C31.pdf#page=269) | 269 |
| [48. A geometric tail under strong convexity](C31.pdf#page=275) | 275 |
| [49. When the gradient arrives with an error](C31.pdf#page=281) | 281 |
| [50. An inner solve has several notions of accuracy](C31.pdf#page=287) | 287 |
| [51. What an exact complexity result must match](C31.pdf#page=293) | 293 |
| [52. A finite sum is an oracle specification](C31.pdf#page=301) | 301 |
| [53. Subtract a remembered gradient](C31.pdf#page=306) | 306 |
| [54. A complete epoch of SVRG](C31.pdf#page=311) | 311 |
| [55. A table of gradients](C31.pdf#page=316) | 316 |
| [56. Recursive gradient differences](C31.pdf#page=321) | 321 |
| [57. A descent inequality with a useful negative term](C31.pdf#page=326) | 326 |
| [58. A finite-sum stationarity theorem](C31.pdf#page=330) | 330 |
| [59. What does a stochastic lower bound measure?](C31.pdf#page=335) | 335 |
| [60. Interpolating an oracle transcript](C31.pdf#page=341) | 341 |
| [61. A worst case as a semidefinite program](C31.pdf#page=346) | 346 |
| [62. A sharp certificate for a long step](C31.pdf#page=352) | 352 |
| [63. Two adversaries for a whole schedule](C31.pdf#page=357) | 357 |
| [64. Order changes the worst case](C31.pdf#page=362) | 362 |
| [65. The silver schedule](C31.pdf#page=367) | 367 |
| [66. A schedule that can be interrupted](C31.pdf#page=373) | 373 |
| [67. Exact experiments with two changes of curvature](C31.pdf#page=378) | 378 |
| [68. Turning a numerical bound into a proof](C31.pdf#page=384) | 384 |
| [69. Reading guide and subject index](C31.pdf#page=392) | 392 |

[Research catalogue](../README.md)
