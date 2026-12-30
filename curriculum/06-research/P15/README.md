# P15 · High-Dimensional Statistics

**Estimation, selection and uncertainty**

[PDF](P15.pdf) · [EPUB](P15.epub) · [Offline HTML](P15.html) · [Lean 4 + Verso](P15.lean) · [Proof index](proofs.md) · [Axiom report](axioms.txt) · [Edition metadata](edition.json)

English research working edition. 450 pages, 32 statistical chapters, 7 Lean chapters, 19 figures, 136 exercises with hints and worked solutions, and three research projects.

The largest of fifty independent absolute normal scores gives a useful warning. Under the global null the nominal 95 percent interval for the selected mean covers less than eight percent of the time. How should estimation, uncertainty and reporting change when a procedure has many opportunities to select a large fluctuation?

The catalogue prerequisite is [P7 · Mathematical Statistics](../../../library/05-graduate/probability-and-statistics/P7/).

## Reading routes

- Chapters 1–8 derive normal means risk, minimax lower bounds, sparse mixture detection, empirical process bounds and limits on adaptation.
- Chapters 9–16 develop sparse regression, support recovery, sorted penalties, logistic curvature and debiasing.
- Chapters 17–24 examine covariance structure, principal components, matrix completion and robust estimation.
- Chapters 25–32 study simultaneous inference, selected intervals, multiple testing, knockoffs, orthogonal scores, conformal prediction and estimation with auxiliary labels.
- The research projects investigate common factors in sparse detection, the tail of a selective interval length and evidence aggregation across repeated selections.

## Formal scope

The 95 declarations use Lean 4.36.0 and its standard library. The [proof index](proofs.md) links each result to its source line and PDF page.

| Chapter | Machine-checked argument |
| --- | --- |
| 33 | Optimal binary testing and a two-point risk bound for finite experiments |
| 34 | Lasso objective comparison and the sparse cone under coordinate conditions |
| 35 | Covariance recentering and a quadratic form in every finite dimension |
| 36 | An executable e-value step-up rule and false discovery control under an expectation budget |
| 37 | Weighted rank validity with ties, mixtures of bags and test mass |
| 38 | Orthogonal score expansion, quadratic remainder and a slope equation |
| 39 | Mean correction, excess variance and optimal auxiliary weight |

The formal arguments use finite integer and rational models. Continuous laws, population sampling assumptions, asymptotic theory, cited research results and numerical implementations remain outside these checks. The book is a working manuscript for review. References include preprints.

## Reproduction

[Program](experiments.py) · [Reference results](results.json)

Chapter 32 reports five studies with 2,000 replications each. They compare selection corrections, dependence effects on false discoveries, nuisance bias at a rate boundary, group coverage and auxiliary prediction weights. The seeds and model definitions are in the program.

Run in a clean copy with Python 3.12, NumPy 2.6.0 for the studies, ReportLab and PyMuPDF for the editions, Lean 4.36.0, Pandoc 3.9 and Tectonic 0.15.0. The first Tectonic run may need its TeX support bundle. The plot renderer reads results.json. Rebuilding writes auxiliary files locally and may change file metadata.

~~~sh
python experiments.py --check
python audit.py lean
python publish.py cover print web
python audit.py formats
epubcheck P15.epub
~~~

The canonical manuscript is P15.lean. The repository stages it as MathBooks.Research.P15 for the native Verso site. The chapter reader uses the single-file MathML edition to preserve equations, proof listings and figures.

The audit checks proof dependencies, the manuscript digest, page count, exercise and solution labels, proof locations, chapter anchors, XML, internal links and the number of MathML expressions. The supplied EPUB also passed EPUBCheck 5.4.0.

## Contents

| Chapter | Title | PDF |
| ---: | --- | ---: |
| 1 | [A thousand means and one decision](P15.html#r1) | [19](P15.pdf#page=19) |
| 2 | [How large is the largest noise coordinate?](P15.html#r2) | [30](P15.pdf#page=30) |
| 3 | [Recovering a sparse vector](P15.html#r3) | [43](P15.pdf#page=43) |
| 4 | [Turning estimation into a test](P15.html#r4) | [55](P15.pdf#page=55) |
| 5 | [The information cost of finding the support](P15.html#r5) | [67](P15.pdf#page=67) |
| 6 | [Detecting a sparse mixture](P15.html#r6) | [78](P15.pdf#page=78) |
| 7 | [Controlling an entire class of averages](P15.html#r7) | [90](P15.pdf#page=90) |
| 8 | [Learning the sparsity and reporting uncertainty](P15.html#r8) | [103](P15.pdf#page=103) |
| 9 | [The geometry of the Lasso](P15.html#r9) | [116](P15.pdf#page=116) |
| 10 | [Cones and fast prediction bounds](P15.html#r10) | [128](P15.pdf#page=128) |
| 11 | [Random designs and the number of observations](P15.html#r11) | [141](P15.pdf#page=141) |
| 12 | [Recovering a support and its signs](P15.html#r12) | [152](P15.pdf#page=152) |
| 13 | [Adapting to scale and sparsity](P15.html#r13) | [163](P15.pdf#page=163) |
| 14 | [Selecting groups and decomposing a penalty](P15.html#r14) | [176](P15.pdf#page=176) |
| 15 | [Sparse logistic regression and local curvature](P15.html#r15) | [188](P15.pdf#page=188) |
| 16 | [Correcting shrinkage for inference](P15.html#r16) | [201](P15.pdf#page=201) |
| 17 | [Covariance as an operator](P15.html#r17) | [214](P15.pdf#page=214) |
| 18 | [Deleting small covariances](P15.html#r18) | [226](P15.pdf#page=226) |
| 19 | [Conditional structure and sparse precision](P15.html#r19) | [237](P15.pdf#page=237) |
| 20 | [Which principal directions can be estimated?](P15.html#r20) | [249](P15.pdf#page=249) |
| 21 | [A spike in many dimensions](P15.html#r21) | [261](P15.pdf#page=261) |
| 22 | [Denoising a low-rank matrix](P15.html#r22) | [273](P15.pdf#page=273) |
| 23 | [Noisy observations of selected entries](P15.html#r23) | [284](P15.pdf#page=284) |
| 24 | [Robust inference across many directions](P15.html#r24) | [296](P15.pdf#page=296) |
| 25 | [One critical value for many coordinates](P15.html#r25) | [308](P15.pdf#page=308) |
| 26 | [Inference after choosing a model](P15.html#r26) | [319](P15.pdf#page=319) |
| 27 | [False discoveries and evidence budgets](P15.html#r27) | [328](P15.pdf#page=328) |
| 28 | [Negative controls made from the design](P15.html#r28) | [337](P15.pdf#page=337) |
| 29 | [Learning a nuisance without losing a standard error](P15.html#r29) | [346](P15.pdf#page=346) |
| 30 | [Predicting a new response](P15.html#r30) | [356](P15.pdf#page=356) |
| 31 | [Using predictions as auxiliary data](P15.html#r31) | [366](P15.pdf#page=366) |
| 32 | [Five attempts to break a guarantee](P15.html#r32) | [375](P15.pdf#page=375) |
| 33 | [Finite experiments and two competing decisions](P15.html#r33) | [391](P15.pdf#page=391) |
| 34 | [A checked Lasso comparison in arbitrary dimensions](P15.html#r34) | [397](P15.pdf#page=397) |
| 35 | [Why centering minimizes every contrast](P15.html#r35) | [404](P15.pdf#page=404) |
| 36 | [The finite false discovery guarantee](P15.html#r36) | [411](P15.pdf#page=411) |
| 37 | [Conformal ranks with ties and weights](P15.html#r37) | [420](P15.pdf#page=420) |
| 38 | [Orthogonal scores on a finite design](P15.html#r38) | [426](P15.pdf#page=426) |
| 39 | [A variance calculation for auxiliary data](P15.html#r39) | [432](P15.pdf#page=432) |
