# X13 · Mathematics and Machine Learning

**What can a learning rule guarantee?**

[PDF](X13.pdf) · [EPUB](X13.epub) · [Offline HTML](X13.html) · [Lean 4 with Verso](X13.lean) · [Proof coverage](coverage.md) · [Declaration index](proofs.md) · [Axiom report](axioms.txt) · [Edition metadata](edition.json)

English research working edition. 400 pages, 38 chapters, 25 figures and 90 exercises with hints and worked solutions.

How can a network tell a six-cycle from two triangles? Which evidence would justify removing tokens from memory? When can a learned system be trusted to produce a proof? These questions run through a course on finite models of learning, with the mathematical arguments and their Lean declarations on facing or adjacent pages.

The catalogue prerequisites are [F24 · Large-Scale Formalization](../F24/), [C12 · Mathematics of Machine Learning](../../../library/05-graduate/computation-and-applications/C12/) and [D7 · Extremal Combinatorics](../../../library/05-graduate/discrete-mathematics/D7/).

## Reading routes

- Chapters 1–8 derive the finite Sauer–Shelah bound, compression, online mistake bounds and a matching strategy from forbidden splitting trees.
- Chapters 9–16 examine the perceptron, regret, normal equations, gradient descent, ridge stability, kernels and implicit bias.
- Chapters 17–24 characterize the information available to a message passing network, exhibit a pair of indistinguishable graphs and separate them using pair features.
- Chapters 25–28 analyze the normalization, truncation and retrieval behavior of attention and derive a gradient step inside a prompt.
- Chapters 29–32 study proof checking, bounded retrieval, counterexample-guided synthesis and evaluation from stored samples.
- Chapters 33–38 apply the theory to sample selection, transport under distribution shift and sparse regression ensembles.
- Four seminar proposals connect the models to ongoing research in online learning, graph representations, attention and machine-assisted formalization.

## Formal scope

The single Lean 4.36.0 source imports Std and enables Verso. All 121 numbered proofs and 90 worked solutions are mapped to 481 checked theorem declarations. Each theorem appears exactly once in the [coverage table](coverage.md), including supporting lemmas. The [declaration index](proofs.md) links to the source and the print pages. The audit rejects unmatched items, proof placeholders and dependencies beyond Lean’s standard propositional extensionality, classical choice and quotient soundness.

The results use the explicit hypotheses of the individual declarations. Quantitative examples use exact natural and rational arithmetic. The book does not certify external papers, hardware arithmetic or the behavior of trained systems outside those models. The correspondence between a formal statement and its prose remains open to human review.

## Reproduction

Run in a clean copy with Python 3.12, ReportLab, PyMuPDF, Lean 4.36.0, Pandoc 3.9 and Tectonic 0.15. The first Tectonic run may need its TeX support bundle. Rebuilding writes auxiliary files locally and may change binary metadata.

~~~sh
lean -Ddoc.verso=true -DwarningAsError=true X13.lean
python audit.py lean
python publish.py cover print web
python audit.py formats
epubcheck X13.epub
~~~

The repository stages this source as MathBooks.Research.X13 for the native Verso site. The chapter reader uses the standalone MathML edition to preserve equations, listings and figures. The audit checks proof dependencies, the manuscript digest, page count, exercise and solution labels, proof locations, chapter anchors, XML, internal links and equation counts. The supplied EPUB also passed EPUBCheck 5.4.0.

## Contents

| Chapter | Title | PDF |
| ---: | --- | ---: |
| 1 | [Counting what the learner can distinguish](X13.html#r1) | [14](X13.pdf#page=14) |
| 2 | [A test for all labelings](X13.html#r2) | [24](X13.pdf#page=24) |
| 3 | [A finite Sauer-Shelah bound](X13.html#r3) | [34](X13.pdf#page=34) |
| 4 | [Compression and the extremal examples](X13.html#r4) | [42](X13.pdf#page=42) |
| 5 | [The version space after a stream of examples](X13.html#r5) | [52](X13.pdf#page=52) |
| 6 | [Paying for mistakes with surviving votes](X13.html#r6) | [61](X13.pdf#page=61) |
| 7 | [Questions chosen after the answers](X13.html#r7) | [71](X13.pdf#page=71) |
| 8 | [A prediction strategy from a forbidden tree](X13.html#r8) | [81](X13.pdf#page=81) |
| 9 | [The geometry of a learning update](X13.html#r9) | [90](X13.pdf#page=90) |
| 10 | [Counting mistakes without counting rounds](X13.html#r10) | [100](X13.pdf#page=100) |
| 11 | [Paying for online hinge loss](X13.html#r11) | [111](X13.pdf#page=111) |
| 12 | [Normal equations as exact certificates](X13.html#r12) | [122](X13.pdf#page=122) |
| 13 | [Last-iterate bounds from a step certificate](X13.html#r13) | [133](X13.pdf#page=133) |
| 14 | [Ridge regression under response perturbations](X13.html#r14) | [144](X13.pdf#page=144) |
| 15 | [Kernel computation and ridge certificates](X13.html#r15) | [156](X13.pdf#page=156) |
| 16 | [What initialization selects](X13.html#r16) | [166](X13.pdf#page=166) |
| 17 | [What arrives at a vertex?](X13.html#r17) | [176](X13.pdf#page=176) |
| 18 | [Changing names without changing predictions](X13.html#r18) | [185](X13.pdf#page=185) |
| 19 | [The exact color refinement criterion](X13.html#r19) | [195](X13.pdf#page=195) |
| 20 | [Readouts and collisions](X13.html#r20) | [204](X13.pdf#page=204) |
| 21 | [Two regular graphs through the same network](X13.html#r21) | [212](X13.pdf#page=212) |
| 22 | [Remembering a second vertex](X13.html#r22) | [221](X13.pdf#page=221) |
| 23 | [A perturbation can arrive many times](X13.html#r23) | [230](X13.pdf#page=230) |
| 24 | [When the states become too similar](X13.html#r24) | [241](X13.pdf#page=241) |
| 25 | [Attention as a weighted read](X13.html#r25) | [252](X13.pdf#page=252) |
| 26 | [Streaming and discarding context](X13.html#r26) | [260](X13.pdf#page=260) |
| 27 | [What a memory can retrieve](X13.html#r27) | [268](X13.pdf#page=268) |
| 28 | [A gradient step inside a prompt](X13.html#r28) | [275](X13.pdf#page=275) |
| 29 | [Can an untrusted model prove a theorem?](X13.html#r29) | [283](X13.pdf#page=283) |
| 30 | [Search depth and lost premises](X13.html#r30) | [290](X13.pdf#page=290) |
| 31 | [Learning from rejection](X13.html#r31) | [297](X13.pdf#page=297) |
| 32 | [Counting the chances to succeed](X13.html#r32) | [305](X13.pdf#page=305) |
| 33 | [Counting the samples that can fool a learner](X13.html#r33) | [313](X13.pdf#page=313) |
| 34 | [Selection with and without a holdout](X13.html#r34) | [325](X13.pdf#page=325) |
| 35 | [Certifying a transport plan](X13.html#r35) | [337](X13.pdf#page=337) |
| 36 | [Distribution shift through an intermediate population](X13.html#r36) | [349](X13.pdf#page=349) |
| 37 | [Diversity in a regression ensemble](X13.html#r37) | [361](X13.pdf#page=361) |
| 38 | [A small committee by conditional gradients](X13.html#r38) | [371](X13.pdf#page=371) |
