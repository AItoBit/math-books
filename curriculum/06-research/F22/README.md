# F22 · Proof Mining

**From existence to computable bounds**  
Research mathematics · English · Working edition 2 · December 2026

[Illustrated reader](F22.html) · [Print PDF](F22.pdf) · [EPUB](F22.epub) · [Literate Lean](F22.lean) · [Canonical source](../../../MathBooks/Research/F22.lean)

When can an observer switch off a recorder? A delayed drop separates the existence of a last change from the cost of certifying it. The book develops numerical answers to finite challenges and concludes with an algorithm for the least uniform start bound for the original one-drop family.

The 36 chapters contain 72 exercises with hints, worked solutions and Lean proofs, 18 diagrams in the illustrated editions and eight annotated readings. F13 and N7 are the recommended background. The PDF includes the complete Lean arguments, a glossary and linked indexes. See [scope and review](STATUS.md), the [proof index](proofs.md), [item register](results.json), [declaration dependencies](axioms.txt) and [edition hashes](edition.json).

| Chapters | Main question |
| --- | --- |
| 1–5 | Which finite measurements certify a quiet interval? |
| 6–10 | How do witnesses, counterexamples and majorants compose? |
| 11–15 | What is sharp, what was read, and how do we price errors? |
| 16–20 | Which metric estimates give a tail and which give a window? |
| 21–25 | How do descent, covering and approximate solutions give a quantitative Fejér argument? |
| 26–30 | Can a direct estimate or balanced chain improve the general bound? |
| 31–32 | When can a common date allow a small exceptional set? |
| 33–36 | What can a finite dialogue certify, and what is the optimal cost of a response? |

## Rebuild

From the repository root use Lean 4.36.0 from `lean-toolchain`, Python 3.11 or later with PyMuPDF, XeLaTeX and DejaVu Serif, Sans and Sans Mono. The TeX source uses fontspec, graphicx, xcolor, fancyhdr, fancyvrb, needspace, titlesec, multicol and hyperref. Run the following commands on a clean checkout.

```sh
python curriculum/06-research/F22/check.py
python curriculum/06-research/F22/review.py
```

To regenerate all reading editions after editing the canonical Lean module, run the following command. It refreshes the matching curriculum copy and dependency record, renders the book and runs checks. Review any new counts and digests before committing. Font and TeX versions affect pagination.

```sh
python tools/research_inline/build.py F22
```

The equivalent individual steps, with both source copies already synchronized, are

```sh
python curriculum/06-research/F22/check.py --write
python curriculum/06-research/F22/publish.py
python curriculum/06-research/F22/review.py
```

The renderer writes XeLaTeX and vector figures into a local `print/` directory. The normal series build generates the native Verso page and the research shelf. This pull request updates their inputs. The branch is a review copy. The five original chapters and the thirteen original named proofs have been retained and extended.

[Research catalogue](../README.md) · [PR 79](https://github.com/AItoBit/math-books/pull/79) · [Previous batch](https://github.com/AItoBit/math-books/pull/62)
