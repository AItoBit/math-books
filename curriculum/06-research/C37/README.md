# C37 · Reinforcement Learning

400 PDF pages · 66 chapters · 130 solved exercises · 25 figures

[PDF](C37.pdf) · [EPUB](C37.epub) · [Verso source](C37.lean) · [Offline HTML](C37.html)

This English research volume assumes C24, Control Theory, and C12, Mathematics of Machine Learning. A dispatch team wants to change a policy using data collected under its predecessor. The four parts ask what can be guaranteed at different stages of that decision.

* Chapters 1–15 construct an optimal finite-horizon controller, compare it to randomized controllers with memory, and derive a sharp value bound for coupled transition models.
* Chapters 16–30 use discounted policy equations, occupancy measures and a two-state example where the old occupancy can give an arbitrarily optimistic estimate in the absence of a uniform charge cap.
* Chapters 31–45 study temporal differences, eligibility traces, gain schedules, selection bias and pathwise Q-learning bounds under explicit replay assumptions.
* Chapters 46–65 derive support and bias identities, an exact interval of policy gains, a minimax deployment probability and a sharp decision about which of two rewards to measure.
* Chapter 66 solves the deployment problem for a finite menu of probabilities, gives an exact census of possible intervals and proposes research projects.

The experiments reproduce the machine and trap examples, compare forward and backward calculations and test 2,601 interval and coin pairs over 16,473 combinations of gains and decisions. The optimal budget in the final dispatch model is three eighths without a test and one eighth with a well-chosen exact measurement.

[Experiment source](Experiment/reproduce.py) · [Exact results](Experiment/results.json)

Run `python Experiment/reproduce.py` in this directory using Python 3.10 or newer. The output reproduces the included JSON with no third-party packages or random seed.

## Compare the proofs

Open the [offline proof guide](Lean/Guide.html) in a browser. Search for a theorem, a topic or a numbered exercise. Each entry pairs the statement with its English argument, a note about the hypotheses, the Lean code and a link to the PDF page. For example, [Exercise 8.2](Lean/Guide.html#item-8.2) checks the switch from production to repair as well as the four machine values.

The companion modules add 68 checked results to the 260 numbered arguments. They give a finite representation of a transition law, trajectory calculations and the two-world test for a restricted deployment probability. For the interval from −1 to 7/8, allowing only sixteenths raises the optimal regret from 7/15 to 63/128. The companion proves the unique choice 7/16 and checks the largest gap across the grid.

[Finite laws](Lean/Seminar/Readings.md) · [Replay calculations](Lean/Seminar/Paths.md) · [Deployment menu](Lean/Seminar/Coins.md) · [Grid census](Lean/Seminar/Census.md) · [Companion axiom report](Lean/seminar-axioms.txt)

## Proof coverage

All 260 numbered statements have an English argument and an inline Lean 4.36.0 proof of the stated claim. This includes all 130 exercise solutions. The four parts contain 60, 60, 60 and 80 proofs. The book imports only Std. Its claims concern the specified rational models and observation protocols. External papers are reading material, and the experiments use a separate Python implementation. This working edition is ready for further mathematical and editorial review.

[Verify the proofs](Lean/README.md) · [Machine-readable proof map](Lean/coverage.json) · [Axiom checks](Lean/Audit.lean)

Run `python Lean/verify.py` from this volume with Python 3.10 or later and the pinned Lean toolchain available. It builds the complete book, rechecks the dependencies of every declaration and compares them with the coverage map.

[Proof index](proofs.md) · [Lean dependencies](axioms.txt) · [Audit](audit.json) · [Hashes and page numbers](edition.json)

## Rebuild

To build just this volume in native Verso, copy the [Verso project](Verso/) to an empty directory, then copy [C37.lean](C37.lean) into its new MathBooks/Research/ subdirectory. Run `lake build :literateHtml` from that project root. Open `.lake/build/literate-html/index.html`. The native site presents the textual descriptions of the figures. Keep the supplied MathBooks/Research.lean module when copying the project. It builds the Research link in the navigation trail.

For the illustrated editions, follow the [renderer guide](../../../tools/research_inline/README.md) and run `python tools/research_inline/build.py C37` in the repository root. The canonical [module](../../../MathBooks/Research/C37.lean) and the copy here are byte-identical.

A [XeLaTeX exporter](Latex/README.md) is also provided. It preserves the illustrated edition's page numbering, selectable text, figures, table of contents and source links. It uses the same Verso manuscript and the same pinned fonts.

## Contents

| Chapter | PDF page |
| --- | ---: |
| [Introduction](C37.pdf#page=6) | 6 |
| [1. A lottery behind a transition](C37.pdf#page=13) | 13 |
| [2. What averaging preserves](C37.pdf#page=20) | 20 |
| [3. Choosing from a finite menu](C37.pdf#page=25) | 25 |
| [4. The action value of waiting](C37.pdf#page=30) | 30 |
| [5. Evaluating a policy by its clock](C37.pdf#page=36) | 36 |
| [6. Constructing an optimal policy](C37.pdf#page=42) | 42 |
| [7. Can extra memory improve a decision?](C37.pdf#page=48) | 48 |
| [8. A machine worth repairing](C37.pdf#page=55) | 55 |
| [9. Performance gaps along a trajectory](C37.pdf#page=63) | 63 |
| [10. Potential shaping and the terminal bill](C37.pdf#page=69) | 69 |
| [11. Envelopes for the Bellman operator](C37.pdf#page=76) | 76 |
| [12. Certifying a table of guesses](C37.pdf#page=82) | 82 |
| [13. Choosing with approximate scores](C37.pdf#page=89) | 89 |
| [14. Moving between two models](C37.pdf#page=96) | 96 |
| [15. The price of an incorrect transition](C37.pdf#page=104) | 104 |
| [16. Discounting a transition](C37.pdf#page=113) | 113 |
| [17. The largest discrepancy](C37.pdf#page=120) | 120 |
| [18. A value as an equation](C37.pdf#page=125) | 125 |
| [19. Which action should change?](C37.pdf#page=131) | 131 |
| [20. A certificate for every policy](C37.pdf#page=136) | 136 |
| [21. Exact policy iteration](C37.pdf#page=141) | 141 |
| [22. A residual and its price](C37.pdf#page=147) | 147 |
| [23. An approximate greedy step](C37.pdf#page=153) | 153 |
| [24. Error across several improvements](C37.pdf#page=159) | 159 |
| [25. When the action is stable](C37.pdf#page=165) | 165 |
| [26. Discounted occupancy](C37.pdf#page=172) | 172 |
| [27. The performance difference](C37.pdf#page=178) | 178 |
| [28. Moving the sampling law](C37.pdf#page=184) | 184 |
| [29. A two-state deployment test](C37.pdf#page=190) | 190 |
| [30. The price of a rare move](C37.pdf#page=197) | 197 |
| [31. Returns with an unfinished tail](C37.pdf#page=204) | 204 |
| [32. Telescoping the prediction errors](C37.pdf#page=211) | 211 |
| [33. A mixture of stopping horizons](C37.pdf#page=217) | 217 |
| [34. Eligibility and the backward view](C37.pdf#page=223) | 223 |
| [35. When the table moves](C37.pdf#page=229) | 229 |
| [36. The memory of a step size](C37.pdf#page=235) | 235 |
| [37. Monte Carlo targets and noise](C37.pdf#page=241) | 241 |
| [38. The price of taking a maximum](C37.pdf#page=247) | 247 |
| [39. Sampled control targets](C37.pdf#page=253) | 253 |
| [40. A box for the table](C37.pdf#page=259) | 259 |
| [41. What a sweep has to cover](C37.pdf#page=265) | 265 |
| [42. Step sizes inside a sweep](C37.pdf#page=271) | 271 |
| [43. Many sweeps and a noise floor](C37.pdf#page=278) | 278 |
| [44. A sharp deterministic example](C37.pdf#page=284) | 284 |
| [45. When does the greedy action settle?](C37.pdf#page=291) | 291 |
| [46. What a log can identify](C37.pdf#page=298) | 298 |
| [47. Importance weights at zero mass](C37.pdf#page=302) | 302 |
| [48. A trajectory ratio from local decisions](C37.pdf#page=306) | 306 |
| [49. The mass left behind](C37.pdf#page=311) | 311 |
| [50. Capping a weight](C37.pdf#page=315) | 315 |
| [51. One rare success](C37.pdf#page=319) | 319 |
| [52. Two chances to get a value right](C37.pdf#page=323) | 323 |
| [53. Two errors measured together](C37.pdf#page=327) | 327 |
| [54. A sharp product budget](C37.pdf#page=331) | 331 |
| [55. A box of possible returns](C37.pdf#page=335) | 335 |
| [56. The least favorable completion](C37.pdf#page=339) | 339 |
| [57. Identification without individual values](C37.pdf#page=343) | 343 |
| [58. A shared source of uncertainty](C37.pdf#page=347) | 347 |
| [59. Randomize before the episode](C37.pdf#page=351) | 351 |
| [60. Balancing the worst losses](C37.pdf#page=355) | 355 |
| [61. A minimax theorem for switching](C37.pdf#page=360) | 360 |
| [62. The best deployment against an entire box](C37.pdf#page=365) | 365 |
| [63. How much can one measurement buy?](C37.pdf#page=370) | 370 |
| [64. Inspect a route and then choose](C37.pdf#page=374) | 374 |
| [65. Which uncertainty deserves a measurement?](C37.pdf#page=379) | 379 |
| [66. Research seminar, reading guide and index](C37.pdf#page=386) | 386 |

[Research catalogue](../README.md)
