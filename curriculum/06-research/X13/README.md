# X13 · Mathematics and Machine Learning

400 PDF pages · 66 chapters · 130 solved exercises · 25 figures

[PDF](X13.pdf) · [EPUB](X13.epub) · [Verso source](X13.lean) · [Offline HTML](X13.html)

This English research volume assumes F24, Large-Scale Formalization, C12, Mathematics of Machine Learning, and D7, Extremal Combinatorics. Each part specifies a prediction protocol and proves a performance guarantee inside its stated model.

* Chapters 1–15 cover decision rules, a finite message protocol, second moments and empirical risk minimization on an enumerated product space.
* Chapters 16–30 study adaptive sequences, mistake trees, expert advice, online linear losses and margin-sensitive perceptron bounds.
* Chapters 31–45 cover integer rectifier networks, robustness, invariant representations and exact streaming evaluation for factored attention.
* Chapters 46–65 develop weighted rank prediction sets, groupwise coverage, transfer between populations, risk control with a defect allowance and pathwise feedback. The final two-row example attains the full defect charge.
* Chapter 66 contains the research reading guide and subject index.

The experiments recompute the rank law on 32,805 small table and budget combinations, maximize the transfer correction over all events in 2,916 cases, replay feedback and trace the two reserve searches in Chapter 65. The experiments complement the general proofs.

[Experiment source](Experiment/reproduce.py) · [Exact results](Experiment/results.json)

Run `python Experiment/reproduce.py` in this directory using Python 3.10 or newer. The output reproduces the included JSON with no third-party packages or random seed.

## Proof coverage

All 260 numbered statements have an English argument and an inline Lean 4.36.0 proof of the stated claim. This includes all 130 exercise solutions. The four parts contain 60, 60, 60 and 80 proofs. The book imports only Std. Its claims concern the specified finite, exact models. External papers are reading material, and the experiments use a separate Python implementation. This working edition is ready for further mathematical and editorial review.

[Verify the proofs](Lean/README.md) · [Machine-readable proof map](Lean/coverage.json) · [Axiom checks](Lean/Audit.lean)

Run `python Lean/verify.py` from this volume with Python 3.10 or later and the pinned Lean toolchain available. It builds the complete book, rechecks the dependencies of every declaration and compares them with the coverage map.

[Proof index](proofs.md) · [Lean dependencies](axioms.txt) · [Audit](audit.json) · [Hashes and page numbers](edition.json)

## Rebuild

To build just this volume in native Verso, copy the [Verso project](Verso/) to an empty directory, then copy [X13.lean](X13.lean) into its new MathBooks/Research/ subdirectory. Run `lake build :literateHtml` from that project root. Open `.lake/build/literate-html/index.html`. The native site presents the textual descriptions of the figures.

For the illustrated editions, follow the [renderer guide](../../../tools/research_inline/README.md) and run `python tools/research_inline/build.py X13` in the repository root. The canonical [module](../../../MathBooks/Research/X13.lean) and the copy here are byte-identical.

## Contents

| Chapter | PDF page |
| --- | ---: |
| [Introduction](X13.pdf#page=6) | 6 |
| [1. What is being averaged?](X13.pdf#page=12) | 12 |
| [2. The Bayes decision on a ticket table](X13.pdf#page=18) | 18 |
| [3. The price of hiding a feature](X13.pdf#page=24) | 24 |
| [4. Forecasts before decisions](X13.pdf#page=30) | 30 |
| [5. Choosing from a catalogue](X13.pdf#page=36) | 36 |
| [6. When is a training winner trustworthy?](X13.pdf#page=42) | 42 |
| [7. Charging the first bad model](X13.pdf#page=48) | 48 |
| [8. Enumerating a training experiment](X13.pdf#page=54) | 54 |
| [9. How often can an error hide?](X13.pdf#page=60) | 60 |
| [10. The freedom to search](X13.pdf#page=65) | 65 |
| [11. A message and a validation sample](X13.pdf#page=71) | 71 |
| [12. Centering a noisy score](X13.pdf#page=78) | 78 |
| [13. Repeating a centered experiment](X13.pdf#page=84) | 84 |
| [14. From squared deviations to exception counts](X13.pdf#page=90) | 90 |
| [15. A guarantee for the trained predictor](X13.pdf#page=97) | 97 |
| [16. A prediction before the label](X13.pdf#page=106) | 106 |
| [17. An opponent who sees the prediction](X13.pdf#page=112) | 112 |
| [18. A list of surviving explanations](X13.pdf#page=118) | 118 |
| [19. Which branch can an error enter?](X13.pdf#page=124) | 124 |
| [20. A bound for the entire life of a panel](X13.pdf#page=130) | 130 |
| [21. Mistake trees that preserve an explanation](X13.pdf#page=136) | 136 |
| [22. A strategy with a remaining mistake budget](X13.pdf#page=143) | 143 |
| [23. Rewarding correct advice](X13.pdf#page=150) | 150 |
| [24. How much can a fallible expert cost?](X13.pdf#page=157) | 157 |
| [25. Choosing a signed position before a price arrives](X13.pdf#page=163) | 163 |
| [26. A cumulative guarantee for online linear losses](X13.pdf#page=169) | 169 |
| [27. Geometry for an integer scoring rule](X13.pdf#page=175) | 175 |
| [28. An integer proof of the score bound](X13.pdf#page=181) | 181 |
| [29. The perceptron on signed examples](X13.pdf#page=186) | 186 |
| [30. Margin guarantees with and without exceptions](X13.pdf#page=193) | 193 |
| [31. A rectifier with an exact specification](X13.pdf#page=200) | 200 |
| [32. A tent at every observed count](X13.pdf#page=206) | 206 |
| [33. A binary pattern requiring a hidden response](X13.pdf#page=212) | 212 |
| [34. A language for networks](X13.pdf#page=218) | 218 |
| [35. Propagating a perturbation through the tree](X13.pdf#page=225) | 225 |
| [36. A certificate through arbitrary depth](X13.pdf#page=231) | 231 |
| [37. Which margins certify a decision?](X13.pdf#page=237) | 237 |
| [38. An interval evaluator that sees inactive units](X13.pdf#page=243) | 243 |
| [39. Pooling over a bag of tokens](X13.pdf#page=249) | 249 |
| [40. When is a pooled representation complete?](X13.pdf#page=255) | 255 |
| [41. Equivariance with token identities](X13.pdf#page=262) | 262 |
| [42. Exact attention with an explicit mass](X13.pdf#page=267) | 267 |
| [43. Reindexing, replication and attention](X13.pdf#page=273) | 273 |
| [44. Factoring a kernel through a feature bank](X13.pdf#page=280) | 280 |
| [45. Causal attention from streaming moments](X13.pdf#page=285) | 285 |
| [46. An experiment with a hidden index](X13.pdf#page=293) | 293 |
| [47. The weakest rejected score](X13.pdf#page=298) | 298 |
| [48. A finite conformal guarantee](X13.pdf#page=303) | 303 |
| [49. Choosing the level before the experiment](X13.pdf#page=308) | 308 |
| [50. Mixing finite experiments](X13.pdf#page=312) | 312 |
| [51. Turning a list inside out](X13.pdf#page=317) | 317 |
| [52. A prediction set with an actual interface](X13.pdf#page=322) | 322 |
| [53. Which group received the guarantee?](X13.pdf#page=327) | 327 |
| [54. One rule for many populations](X13.pdf#page=332) | 332 |
| [55. Transporting an error guarantee](X13.pdf#page=336) | 336 |
| [56. The best event-independent correction](X13.pdf#page=341) | 341 |
| [57. When the score can be selected](X13.pdf#page=346) | 346 |
| [58. From error flags to graded losses](X13.pdf#page=351) | 351 |
| [59. Risk control by reserving a missing loss](X13.pdf#page=356) | 356 |
| [60. A search that reports failure](X13.pdf#page=361) | 361 |
| [61. An allowance for broken nesting](X13.pdf#page=366) | 366 |
| [62. Feedback when the world changes](X13.pdf#page=371) | 371 |
| [63. Accounting on every time window](X13.pdf#page=376) | 376 |
| [64. A controller that enforces its own assumptions](X13.pdf#page=381) | 381 |
| [65. A sharp defect experiment](X13.pdf#page=386) | 386 |
| [66. Reading guide and subject index](X13.pdf#page=392) | 392 |

[Research catalogue](../README.md)
