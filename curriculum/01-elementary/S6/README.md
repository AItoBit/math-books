# S6 · Decimals and Percent

[Illustrated PDF](S6.pdf) · [Reflowable EPUB](S6.epub) · [Offline web reader](S6.html) · [Lean 4 and Verso source](S6.lean)

A watering can has washed the numbers off two garden labels. The club still knows how many seeds it planted, how many sprouted and the two sprouting rates. Can the gardeners recover the labels? How much does it matter whether the rates were rounded?

*A season at the garden club* follows [S5 · Fractions](../../../library/01-elementary/school/S5/). This English elementary book takes a reader from counting tenths in a seed tray to solving the mystery at the garden show. Bring squared paper, counters and a ruler. There are twenty illustrated lessons. Each includes four exercises with separate hints and worked solutions.

| Lessons | What to investigate |
| --- | --- |
| 1–5 | Give decimal names to marks on a ruler. Place and order labels, then recover the readings that could have produced a rounded sign. |
| 6–10 | Measure two pours, make equal scoops and test a division by multiplying back. Find out why a decimal with a last digit cannot name one third exactly. |
| 11–15 | Translate between a fraction, decimal and percent. Find a missing amount, rate or whole. |
| 16–20 | Round a discount, change the amount in a water tank, combine unequal trays and restore the missing labels. |

In Chapter 18 the offline reader includes a tank with two taps. Set both to 7 percent, then try different settings that return the water to the starting line. The paper editions give the same investigation in words and pictures. In print the solutions follow each exercise set.

## Checking a mathematical claim

The [proof map](coverage.md) associates 84 worked examples and general results and 80 solutions with 179 theorem declarations. The [declaration index](proofs.md) points to the exact source lines and PDF pages. The [axiom report](axioms.txt) records the source digest and dependencies for each theorem.

For a first check, follow `firstPour` in Chapter 6 and compare the decimal with the count of hundredths. The formal calculation uses rational numbers. For a general proof try `squareLoss` in Chapter 18. The theorem covers every whole-number setting from zero through a hundred on the paired taps. The final chapter contrasts the unique solution with exact rates and two different solutions when only rounded labels survive.

The formal proofs check the mathematical models. The physical descriptions, drawing conventions and implementation of the web controls require separate review. The rates on a tray describe a particular observation.

## Reproducing the editions

Use Lean 4.36.0 with Std, Python with PyMuPDF and ReportLab, Pandoc 3.9 and Tectonic. Run these commands in this directory to check the supplied edition, rebuild the reading copies and refresh the [manifest](edition.json) and proof maps.

~~~sh
python audit.py lean formats
python publish.py cover web print
python audit.py lean formats
~~~

The audit checks Lean with warnings as errors, inspects axiom dependencies, checks the proof mapping in both directions and compares the theorem listings across reading copies. It checks print pagination and proof references, internal links and MathML counts. Run EPUBCheck separately on the resulting EPUB.

## Verso and the catalogue

The Lean source interleaves the narrative, figure prompts and formal results. For a standalone native rendering, use a Lake project with the pinned repository dependencies. Place S6.lean in MathBooks, import MathBooks.S6 in MathBooks.lean, include MathBooks.S6 in literate.toml and run the following build.

~~~sh
lake build :literateHtml
~~~

The school publisher introduced in [PR #100](https://github.com/AItoBit/math-books/pull/100) discovers the school-v1 manifest and stages the illustrated reader under `read/school/s6/` and the native page under `MathBooks/S6/`. The downloadable editions above work independently of the website deployment.
