# C37 · Reinforcement Learning

400 PDF pages · 66 chapters · 130 solved exercises · 25 figures

[PDF](C37.pdf) · [EPUB](C37.epub) · [Verso source](C37.lean) · [Offline HTML](C37.html)

This English research volume assumes C24, Control Theory, and C12, Mathematics of Machine Learning. A dispatch team wants to change a policy using data collected under its predecessor. The four parts ask what can be guaranteed at different stages of that decision.

* Chapters 1–15 construct an optimal finite-horizon controller, compare it to randomized controllers with memory, and derive a sharp value bound for coupled transition models.
* Chapters 16–30 use discounted policy equations, occupancy measures and a two-state example where the old occupancy can give an arbitrarily optimistic estimate in the absence of a uniform charge cap.
* Chapters 31–45 study temporal differences, eligibility traces, gain schedules, selection bias and pathwise Q-learning bounds under explicit replay assumptions.
* Chapters 46–65 derive support and bias identities, an exact interval of policy gains, a minimax deployment probability and a sharp decision about which of two rewards to measure.
* Chapter 66 provides an experiment guide, research questions, primary readings and a subject index.

The experiments reproduce the machine and trap examples, compare forward and backward calculations and test 2,601 interval and coin pairs over 16,473 combinations of gains and decisions. The optimal budget in the final dispatch model is three eighths without a test and one eighth with a well-chosen exact measurement.

[Experiment source](Experiment/reproduce.py) · [Exact results](Experiment/results.json)

Run `python Experiment/reproduce.py` in this directory using Python 3.10 or newer. The output reproduces the included JSON with no third-party packages or random seed.

## Proof coverage

All 260 numbered statements have an English argument and an inline Lean 4.36.0 proof of the stated claim. This includes all 130 exercise solutions. The four parts contain 60, 60, 60 and 80 proofs. The book imports only Std. Its claims concern the specified rational models and observation protocols. External papers are reading material, and the experiments use a separate Python implementation. This working edition is ready for further mathematical and editorial review.

[Verify the proofs](Lean/README.md) · [Machine-readable proof map](Lean/coverage.json) · [Axiom checks](Lean/Audit.lean)

Run `python Lean/verify.py` from this volume with Python 3.10 or later and the pinned Lean toolchain available. It builds the complete book, rechecks the dependencies of every declaration and compares them with the coverage map.

[Proof index](proofs.md) · [Lean dependencies](axioms.txt) · [Audit](audit.json) · [Hashes and page numbers](edition.json)

## Rebuild

To build just this volume in native Verso, copy the [Verso project](Verso/) to an empty directory, then copy [C37.lean](C37.lean) into its new MathBooks/Research/ subdirectory. Run `lake build :literateHtml` from that project root. Open `.lake/build/literate-html/index.html`. The native site presents the textual descriptions of the figures.

For the illustrated editions, follow the [renderer guide](../../../tools/research_inline/README.md) and run `python tools/research_inline/build.py C37` in the repository root. The canonical [module](../../../MathBooks/Research/C37.lean) and the copy here are byte-identical.

## Contents

| Chapter | PDF page |
| --- | ---: |
| [Introduction](C37.pdf#page=6) | 6 |
| [1. A lottery behind a transition](C37.pdf#page=13) | 13 |
| [2. What averaging preserves](C37.pdf#page=19) | 19 |
| [3. Choosing from a finite menu](C37.pdf#page=24) | 24 |
| [4. The action value of waiting](C37.pdf#page=29) | 29 |
| [5. Evaluating a policy by its clock](C37.pdf#page=35) | 35 |
| [6. Constructing an optimal policy](C37.pdf#page=41) | 41 |
| [7. Can extra memory improve a decision?](C37.pdf#page=47) | 47 |
| [8. A machine worth repairing](C37.pdf#page=54) | 54 |
| [9. Performance gaps along a trajectory](C37.pdf#page=61) | 61 |
| [10. Potential shaping and the terminal bill](C37.pdf#page=67) | 67 |
| [11. Envelopes for the Bellman operator](C37.pdf#page=74) | 74 |
| [12. Certifying a table of guesses](C37.pdf#page=80) | 80 |
| [13. Choosing with approximate scores](C37.pdf#page=87) | 87 |
| [14. Moving between two models](C37.pdf#page=94) | 94 |
| [15. The price of an incorrect transition](C37.pdf#page=102) | 102 |
| [16. Discounting a transition](C37.pdf#page=111) | 111 |
| [17. The largest discrepancy](C37.pdf#page=117) | 117 |
| [18. A value as an equation](C37.pdf#page=122) | 122 |
| [19. Which action should change?](C37.pdf#page=128) | 128 |
| [20. A certificate for every policy](C37.pdf#page=134) | 134 |
| [21. Exact policy iteration](C37.pdf#page=140) | 140 |
| [22. A residual and its price](C37.pdf#page=146) | 146 |
| [23. An approximate greedy step](C37.pdf#page=153) | 153 |
| [24. Error across several improvements](C37.pdf#page=159) | 159 |
| [25. When the action is stable](C37.pdf#page=165) | 165 |
| [26. Discounted occupancy](C37.pdf#page=172) | 172 |
| [27. The performance difference](C37.pdf#page=179) | 179 |
| [28. Moving the sampling law](C37.pdf#page=185) | 185 |
| [29. A two-state deployment test](C37.pdf#page=191) | 191 |
| [30. The price of a rare move](C37.pdf#page=199) | 199 |
| [31. Returns with an unfinished tail](C37.pdf#page=207) | 207 |
| [32. Telescoping the prediction errors](C37.pdf#page=214) | 214 |
| [33. A mixture of stopping horizons](C37.pdf#page=219) | 219 |
| [34. Eligibility and the backward view](C37.pdf#page=225) | 225 |
| [35. When the table moves](C37.pdf#page=231) | 231 |
| [36. The memory of a step size](C37.pdf#page=237) | 237 |
| [37. Monte Carlo targets and noise](C37.pdf#page=243) | 243 |
| [38. The price of taking a maximum](C37.pdf#page=249) | 249 |
| [39. Sampled control targets](C37.pdf#page=255) | 255 |
| [40. A box for the table](C37.pdf#page=261) | 261 |
| [41. What a sweep has to cover](C37.pdf#page=267) | 267 |
| [42. Step sizes inside a sweep](C37.pdf#page=273) | 273 |
| [43. Many sweeps and a noise floor](C37.pdf#page=280) | 280 |
| [44. A sharp deterministic example](C37.pdf#page=286) | 286 |
| [45. When does the greedy action settle?](C37.pdf#page=293) | 293 |
| [46. What a log can identify](C37.pdf#page=300) | 300 |
| [47. Importance weights at zero mass](C37.pdf#page=304) | 304 |
| [48. A trajectory ratio from local decisions](C37.pdf#page=308) | 308 |
| [49. The mass left behind](C37.pdf#page=313) | 313 |
| [50. Capping a weight](C37.pdf#page=317) | 317 |
| [51. One rare success](C37.pdf#page=321) | 321 |
| [52. Two chances to get a value right](C37.pdf#page=325) | 325 |
| [53. Two errors measured together](C37.pdf#page=329) | 329 |
| [54. A sharp product budget](C37.pdf#page=333) | 333 |
| [55. A box of possible returns](C37.pdf#page=337) | 337 |
| [56. The least favorable completion](C37.pdf#page=341) | 341 |
| [57. Identification without individual values](C37.pdf#page=345) | 345 |
| [58. A shared source of uncertainty](C37.pdf#page=350) | 350 |
| [59. Randomize before the episode](C37.pdf#page=354) | 354 |
| [60. Balancing the worst losses](C37.pdf#page=358) | 358 |
| [61. A minimax theorem for switching](C37.pdf#page=362) | 362 |
| [62. The best deployment against an entire box](C37.pdf#page=367) | 367 |
| [63. How much can one measurement buy?](C37.pdf#page=372) | 372 |
| [64. Inspect a route and then choose](C37.pdf#page=377) | 377 |
| [65. Which uncertainty deserves a measurement?](C37.pdf#page=382) | 382 |
| [66. Research seminar, reading guide and index](C37.pdf#page=389) | 389 |

[Research catalogue](../README.md)
