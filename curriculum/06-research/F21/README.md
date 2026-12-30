# F21 · Algorithmic Randomness

**DRAFT · Research mathematics · English**  
350 PDF pages · 26 chapters · 52 solved problems · 19 illustrations

[PDF](F21.pdf) · [EPUB](F21.epub) · [Verso and Lean 4](F21.lean) · [Illustrated HTML](F21.html) · [Proof index](proofs.md) · [Exercises](EXERCISES.md) · [Verification record](STATUS.md) · [Research catalog](../)

Twenty heads in a row and any other specified string of twenty fair tosses have the same probability. Why does one look like better evidence against the coin? The opening chapters distinguish a prediction made in advance from an explanation discovered after the fact. The same distinction returns when an oracle can reveal the sequence under examination.

The prerequisites are **F5, Computability**, and **P3, Probability Theory**. Familiarity with effective enumeration, partial computations, independence, elementary expectation and countable additivity will be useful. The first four chapters work with finite trees and integer counts.

## Reading routes

| Starting question | Chapters | Where to look |
|---|---|---|
| How much should a first crossing cost? | 1–5 | Pages 9–66. Draw the finite game and compare it with its stopping alarm. |
| Can a single observer detect every effective failure? | 6–9 | Pages 67–110. Follow an enumeration, its price filter and the shift of levels. |
| What does a single random path have to do? | 10–12 | Pages 111–142. Compare fourth moments with interpolation between square times. |
| Why is compression evidence? | 13–16 | Pages 143–186. Build a code online, then trade tests for short descriptions. |
| How can halting information look random? | 17–19 | Pages 187–218. Separate exact digits, convergence rates and computable prices. |
| What does an oracle change? | 20–23 | Pages 219–260. Study random pairs, recurrence and inverse images. |
| How much information can be lost? | 24–26 | Pages 261–296. Compare dimension, a biased reference law and K-triviality. |

Every chapter includes a proof-reading note, a case study and two worked problems. The [seminar](seminar.md) begins on page 297. The back matter includes a study and figure map, a guide to 70 numbered results and definitions, a glossary, a problem index with separate question and answer links, and a searchable declaration list in the digital editions.

Download the standalone HTML file and open it locally for chapter and section navigation, text search and copyable Lean listings. The reflowable EPUB adjusts to the reader's font and screen size. In the repository the complete literate source is [MathBooks/Research/F21.lean](../../../MathBooks/Research/F21.lean). Its copy here is byte-identical. The integrated Verso site is built as a pull request artifact. Deployment uses the repository's main-branch workflow.

## What is verified

The Lean module uses Std with Verso documentation. Its 149 named proofs cover finite results and selected implications. For example, the proof of the abstract coding criterion assumes the existence of the short-description test and a savings implication. The text constructs the corresponding objects for programs and open sets. A successful elaboration of the conditional theorem alone cannot certify those constructions. See [the method guide](guide.tsv), [the problem-by-problem account](EXERCISES.md), [the axiom audit](axioms.txt) and [the declaration registry](registry.json).

## Reproduction

Run the commands from the repository root using the pinned Lean toolchain. The independent finite checks require Python 3.11 or later. The print build also uses XeLaTeX, DejaVu Serif, DejaVu Sans, DejaVu Sans Mono, Python bindings for MuPDF, Matplotlib and NumPy. The measured print run used Python 3.12.16, PyMuPDF 1.26.6, Matplotlib 3.10.8, NumPy 2.3.5 and XeTeX 0.999996. The volume checks the measured page count and reports a mismatch if a different font stack changes pagination.

```sh
python3 curriculum/06-research/F21/examples.py
python3 curriculum/06-research/F21/check.py
python3 tools/research_editions.py F21
python3 tools/research_proofs.py
python3 tools/build.py
```

The first two commands check an existing edition. To change mathematics, edit the canonical module first and keep the method and exercise maps in this directory consistent. The third command copies the canonical source, regenerates the compiler audit, runs the renderer and updates the research index. The fourth checks the reading copies. The last builds the whole repository, including the native Verso pages and research reader. Review the complete change set before committing a rebuild.

## Reading beyond this volume

The annotated reading at the end of Chapter 26 explains how these sources relate to the proofs.

- Per Martin-Löf, [The definition of random sequences](https://doi.org/10.1016/S0019-9958%2866%2980018-9), Information and Control 9 (1966), 602–619.
- André Nies, [Computability and Randomness](https://doi.org/10.1093/acprof:oso/9780199230761.001.0001), Oxford University Press, 2009.
- Alexander Shen, [Around Kolmogorov complexity: basic notions and results](https://arxiv.org/abs/1504.04955).
- Laurent Bienvenu, Peter Gács, Mathieu Hoyrup, Cristóbal Rojas and Alexander Shen, [Algorithmic tests and randomness with respect to a class of measures](https://arxiv.org/abs/1103.1529).
- Jack H. Lutz, [The dimensions of individual strings and sequences](https://arxiv.org/abs/cs/0203017).
- Krishna B. Athreya, John M. Hitchcock, Jack H. Lutz and Elvira Mayordomo, [Effective Strong Dimension, Algorithmic Information, and Computational Complexity](https://arxiv.org/abs/cs/0211025).
- André Nies, [Lowness properties and randomness](https://doi.org/10.1016/j.aim.2004.10.006), Advances in Mathematics 197 (2005), 274–305.
