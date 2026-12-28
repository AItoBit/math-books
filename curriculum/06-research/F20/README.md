# F20 · Reverse Mathematics

*Paths, bounds and the sets they require*

[PDF](F20.pdf) · [EPUB](F20.epub) · [Offline HTML](F20.html) · [Verso source](F20.lean) · [Proof index](proofs.md) · [Axiom report](axioms.txt) · [Scope and audit](STATUS.md) · [Research catalogue](../)

**Working edition 2** · 107 of 400 planned PDF pages · 17 chapters · 33 exercises with hints and solutions · 161 named Lean proofs

A machine reads a stream of bits and eventually flashes on every input. Can we set one deadline for every stream? The question opens a route from finite observations to compactness, separation and comprehension. The hardest part of a reversal is often building the instance without using the set we hope to recover.

## Reading paths

| Chapters | Question | Start |
| --- | --- | --- |
| 1–3 | How does a tree of unfinished tests turn a path into a counterexample? | [p. 6](F20.pdf#page=6) |
| 4–6 | Which choices construct a branch, and which bounds record the first hit? | [p. 16](F20.pdf#page=16) |
| 7–8 | Which sets can the base theory form? How can a number represent a word? | [p. 29](F20.pdf#page=29) |
| 9–10 | Can a separator choose a path? Can two colors recover a separator? | [p. 38](F20.pdf#page=38) |
| 11–12 | When do the limits of rows give the range of an injection? | [p. 51](F20.pdf#page=51) |
| 13–14 | How do a rational gap and a homogeneous set each certify silence? | [p. 69](F20.pdf#page=69) |
| 15–16 | What can a computable universe miss? When is a recursion unique? | [p. 78](F20.pdf#page=78) |
| 17 | Which weakened hypotheses survive a counterexample? | [p. 92](F20.pdf#page=92) |

The curriculum recommends F13 (Proof Theory) and G1 (Topology). The preface gives shorter routes for readers interested in analysis or computability. The offline HTML offers text search and a choice of whether to display the Lean listings. The EPUB has a linked table of contents, return links from solutions and a study index.

## Check and rebuild

The [authoring module](../../../MathBooks/Research/F20.lean) and [reading copy](F20.lean) are identical. The module uses Lean 4.36.0 and imports Std. The repository pins Verso and Mathlib. The single-module proof check does not need a Mathlib build.

From the repository root, with the pinned toolchain active, run

```sh
python3 curriculum/06-research/F20/check.py
python3 tools/research_editions.py F20
python3 curriculum/06-research/F20/review.py
python3 tools/build.py
```

The first command elaborates the documentation and checks the axiom list of every theorem and lemma. The second rebuilds the reading copies and indexes. It requires Python 3.11, PyMuPDF, ReportLab, DejaVu fonts and XeLaTeX with the packages in the [renderer](publish.py). The third checks links, source identity, complete proof listings and finite examples. The last command builds the series and its Verso site. To regenerate only this volume after synchronizing the two source copies, run `check.py --write` and then `publish.py` in this directory. The latter keeps the intermediate LaTeX and vector figures under `print/`.

The [result register](results.json) associates numbered items with source lines, print pages and related definitions or proofs. The [manifest](edition.json) records file digests. The closing guide in Chapter 17 identifies mathematical arguments outside the Lean formalization.
