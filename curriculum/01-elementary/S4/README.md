# S4 · Big Numbers

[Illustrated PDF](S4.pdf) · [Offline web reader](S4.html) · [Reflowable EPUB](S4.epub) · [Lean 4 and Verso source](S4.lean)

The newspaper says the museum has reached one million visitors. The keeper is still holding the ribbon for visitor number one million. Could both be right?

*A visit to the number museum* is a 200-page elementary book in English. It follows [S3 · Multiplying and Dividing](../../../library/01-elementary/school/S3/). Bring paper, a pencil and a handful of buttons. In the web reader, try the digit cards in Chapter 5. Can you lower the count by ten thousand by changing just one card?

| Chapters | Questions to try |
| --- | --- |
| 1–5 | Which mat stands for a hundred? Can two different strips of digits show the same count? |
| 6–10 | Where does a number belong on a trail? How many counts could a rounded display be hiding? |
| 11–15 | What travels to the next column when you carry? Can you recover the missing digits on a torn page? |
| 16–20 | How long does the museum clock run? How much ink does a printer need? Where in line is the millionth visitor? |

Each lesson includes an illustration, four examples or rules and four exercises with hints and worked solutions. In print, the solutions follow each exercise set. In the offline web edition a reader can reveal a hint and keep the answer hidden. The notebook at the back is for reading partners and anyone curious about the proofs.

## From a story to a theorem

In Chapter 17 the first label on a strip has a printed number. The first step along the strip brings you to the *second* label. Follow the checks named `labelCount` and `offsetTest` to see where that difference enters the calculation. In Chapter 20, try the same distinction between a passenger’s position in line and the number of people ahead.

The [proof map](coverage.md) pairs 80 mathematical arguments and 80 solutions with 185 Lean theorem declarations. The [declaration index](proofs.md) gives source lines and PDF pages. The [axiom report](axioms.txt) records the source digest and the dependencies reported by Lean for each theorem. Lean checks the stated mathematical models. The interpretation of the stories, illustrations and interactive controls requires separate review.

## Rebuilding the illustrated editions

This directory contains the single source manuscript, the artwork programs and the [edition manifest](edition.json). Use Lean 4.36.0 with Std, Python with PyMuPDF and ReportLab, Pandoc 3.9 and Tectonic. Run these commands here to check the supplied files, rebuild the reading copies and refresh their proof maps and hashes.

~~~sh
python audit.py lean formats
python publish.py cover web print
python audit.py lean formats
~~~

The audit checks the mapping in both directions, treats Lean warnings as errors, checks axiom dependencies and compares theorem listings in the reading editions. It also checks local links and print pagination. Validate the rebuilt EPUB separately with EPUBCheck.

## Native Verso

The school catalogue support in [PR #100](https://github.com/AItoBit/math-books/pull/100) discovers the school-v1 manifest and stages the illustrated web book under `read/school/s4/` and the native Verso page under `MathBooks/S4/`. All four files linked above can be used independently of that deployment.

For a standalone native rendering, use a Lake project with the repository’s pinned Verso dependencies. Place S4.lean in MathBooks, import MathBooks.S4 from MathBooks.lean, include MathBooks.S4 in literate.toml and run the build below.

~~~sh
lake build :literateHtml
~~~
