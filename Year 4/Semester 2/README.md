# Year 4 · Semester 2

Choose a title to follow the interactive proofs in Verso. Use the printable edition offline. The PDF contents page links to each chapter and the declaration index takes you to the source block for a result. The [full catalog](../../CHAPTERS.md) also contains the earlier semesters.

| Course | Print | Lean source |
| --- | --- | --- |
| [Algebraic Topology](https://aitobit.github.io/math-books/MathBooks/AlgebraicTopology/) | [PDF](AlgebraicTopology.pdf) | [Lean](../../MathBooks/AlgebraicTopology.lean) |
| [Complex Analysis](https://aitobit.github.io/math-books/MathBooks/ComplexAnalysis/) | [PDF](ComplexAnalysis.pdf) | [Lean](../../MathBooks/ComplexAnalysis.lean) |
| [Measure and Integration](https://aitobit.github.io/math-books/MathBooks/MeasureIntegration/) | [PDF](MeasureIntegration.pdf) | [Lean](../../MathBooks/MeasureIntegration.lean) |
| [Smooth Manifolds](https://aitobit.github.io/math-books/MathBooks/SmoothManifolds/) | [PDF](SmoothManifolds.pdf) | [Lean](../../MathBooks/SmoothManifolds.lean) |
| [Stochastic Processes](https://aitobit.github.io/math-books/MathBooks/StochasticProcesses/) | [PDF](StochasticProcesses.pdf) | [Lean](../../MathBooks/StochasticProcesses.lean) |

## Study routes

- **From mass to random paths.** Read Measure and Integration 2–5 and 12, then Stochastic Processes 1–4 and 6. Distinguish the distribution of a random variable from the probability measure on sample paths.
- **From coordinates to invariants.** Start with Smooth Manifolds 1–3. Study maps and retracts in Algebraic Topology 1–2, then compare the cochain arguments in chapter 4 with Smooth Manifolds 14–18.
- **From local to global.** Read Complex Analysis 1–4, then 5 and 8. Track where each argument uses an open set, a connected domain, control on a boundary or a convergence hypothesis.

## What is checked

Each chapter identifies the precise result, model or reduction being proved. These courses cover selected results across 57 chapters. The scope notes distinguish special cases, hypotheses imported from Mathlib and arguments that require additional theory. Diagrams and informal explanations support the proofs.

From the repository root, run `python tools/build.py` to build the reader. Run `python tools/year4.py` for the fourth-year proof audit alone. The audit imports the compiled modules, checks declaration names and inspects the transitive axiom dependencies of each theorem, lemma and construction. Its machine-readable output is `.lake/build/year4-axioms.json`.

## Maintaining both editions

Edit the Lean modules first. To regenerate the print files, use Python 3.10 or later, ReportLab 4.4.9 and a directory containing [Source Serif 4 Regular](https://github.com/adobe-fonts/source-serif/tree/release/TTF), [Source Sans 3 Regular and Semibold](https://github.com/adobe-fonts/source-sans/tree/release/TTF) and [JuliaMono Regular](https://github.com/cormullion/juliamono) in TrueType format. The fonts use the SIL Open Font License.

```sh
python tools/print_year4.py /path/to/fonts
python tools/catalog.py
python tools/build.py
```

The print tool rewrites the PDF links in each Lean file and records page destinations and file digests in [edition.json](edition.json). The build fails if the recorded files change. The chapter catalog comes from the numbered headings in all the books.

## Code provenance

The five modules adapt selected proofs from [AItoBit/mathematics at 1886428](https://github.com/AItoBit/mathematics/tree/18864285e68a6fa27bd9a294659cf79518f14324/4th%20year), distributed under the [Apache License 2.0](Apache-2.0.txt). This edition changes namespaces and APIs, adds proofs, and integrates English exposition, illustrations and exercises.
