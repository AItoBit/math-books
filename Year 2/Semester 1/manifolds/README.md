# Analysis on Manifolds

[Read by lesson](https://aitobit.github.io/math-books/read/manifolds/) · [Verso](https://aitobit.github.io/math-books/MathBooks/Manifolds/) · [PDF](../Manifolds.pdf) · [Lean manuscript](../../../MathBooks/Manifolds.lean) · [Proof index](https://aitobit.github.io/math-books/verification/Manifolds/)

## Choose a route

The first fourteen lessons develop explicit models. Lessons 15–23 build the analysis course with Units 1–41 and nine workshops. Lessons 24–26 explore increasingly geometric applications. The models use rational numbers and finite sums. The later chapters use Mathlib over real and complex spaces.

- Start with Model 4 and compare its tangent criterion with the implicit graph in Unit 9.
- Compare the signed area of Model 10 with the half-determinant in Unit 36. Then follow cancellation from Model 9 to directed circulation in Units 37, 38 and 44.
- For curves and surfaces, use Units 21–25 and 28–32 before the metric and patch studies.
- For potentials, compare Model 10 and Unit 39. In Units 40 and 42 the missing point changes which loops bound surfaces in the domain.

The patch theorem assumes a globally twice continuously differentiable parametrization from the real plane and a continuously differentiable one-form on the ambient space. It counts multiplicity. A global Stokes theorem on arbitrary manifolds would require additional arguments. The quotient study produces a split complex line without classifying the whole quotient.

## Rebuild

Use Python 3.11 or newer, ReportLab, XeLaTeX with TikZ and the fonts and vector diagrams in this directory. From this directory run

~~~sh
python3 book.py
(cd assets && xelatex -no-shell-escape -halt-on-error Calculus.tex && xelatex -no-shell-escape -halt-on-error Calculus.tex)
python3 sync.py
cp assets/Calculus.pdf ../Manifolds.pdf
cd ../../..
python3 tools/catalog.py
python3 tools/year2.py --update
python3 tools/build.py
~~~

The typesetter reads the proofs from the Verso source. The sync step compares the typeset labels with the print map, then writes the page links and semester guide. The Year 2 check compares each theorem with its expected axiom dependencies. Review changes in the proof index and confirm that the mathematical hypotheses still match the English text. The project pins Lean and Mathlib 4.36.0. The HTML, EPUB and source download are generated during the site build.
