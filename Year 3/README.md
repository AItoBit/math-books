# Third-year mathematics

These eight English volumes span seven courses. Topology continues from general spaces to loops, surfaces and coverings. Across both semesters there are 61 chapters, 319 named Lean results, 54 exercises and 47 workshops. Each exercise and workshop has a hint and a worked solution.

Choose [Semester 1](Semester%201) or [Semester 2](Semester%202) for chapter links. On each chapter page the footer takes you to the scope note, the declaration index and the verification instructions. The online [proof index](https://aitobit.github.io/math-books/verification/) lists the axioms reported by Lean for each result.

| Volume | Chapters | Results | PDF | Lean | Practice |
| --- | ---: | ---: | --- | --- | --- |
| [Probability and Measure](https://aitobit.github.io/math-books/MathBooks/Probability/) | 7 | 53 | [32 pages](Semester%201/Probability.pdf) | [Source](../MathBooks/Probability.lean) | [Study](https://aitobit.github.io/math-books/study/Year3/#Probability/0) |
| [General Topology](https://aitobit.github.io/math-books/MathBooks/Topology/) | 8 | 50 | [30 pages](Semester%201/Topology.pdf) | [Source](../MathBooks/Topology.lean) | [Study](https://aitobit.github.io/math-books/study/Year3/#Topology/0) |
| [Loops, Surfaces and Coverings](https://aitobit.github.io/math-books/MathBooks/Loops/) | 6 | 33 | [23 pages](Semester%201/Loops.pdf) | [Source](../MathBooks/Loops.lean) | [Study](https://aitobit.github.io/math-books/study/Year3/#Loops/0) |
| [Differential Equations and Boundary Data](https://aitobit.github.io/math-books/MathBooks/Equations/) | 11 | 45 | [30 pages](Semester%201/Equations.pdf) | [Source](../MathBooks/Equations.lean) | [Study](https://aitobit.github.io/math-books/study/Year3/#Equations/0) |
| [Differential Geometry of Curves and Surfaces](https://aitobit.github.io/math-books/MathBooks/Curves/) | 5 | 26 | [19 pages](Semester%202/Curves.pdf) | [Source](../MathBooks/Curves.lean) | [Study](https://aitobit.github.io/math-books/study/Year3/#Curves/0) |
| [Fourier Analysis](https://aitobit.github.io/math-books/MathBooks/Fourier/) | 8 | 40 | [25 pages](Semester%202/Fourier.pdf) | [Source](../MathBooks/Fourier.lean) | [Study](https://aitobit.github.io/math-books/study/Year3/#Fourier/0) |
| [Numerical Analysis](https://aitobit.github.io/math-books/MathBooks/Numerical/) | 6 | 39 | [27 pages](Semester%202/Numerical.pdf) | [Source](../MathBooks/Numerical.lean) | [Study](https://aitobit.github.io/math-books/study/Year3/#Numerical/0) |
| [Operations Research](https://aitobit.github.io/math-books/MathBooks/Operations/) | 10 | 33 | [24 pages](Semester%202/Operations.pdf) | [Source](../MathBooks/Operations.lean) | [Study](https://aitobit.github.io/math-books/study/Year3/#Operations/0) |

## Reading routes

- **From open sets to coverings**. Start with General Topology 1–5. Then use Loops 1, 2 and 5 to compare local neighborhoods with global path lifting.
- **From a wire to a Fourier series**. Use Differential Equations 3, 5 and 10–11, then Fourier Analysis 1–3. Return to Numerical Analysis 6 for the finite grid.
- **From measurements to decisions**. Read Probability 1–4 and 6, Numerical Analysis 1 and 4, then Operations Research 1, 7 and 8. Track which error estimates are uniform.

## Offline study

[Download the study project](../Year%204/Semester%202/Year3_Study_Project.zip). Extract the archive and open **Year3_Study.html**. Search by topic or declaration name, choose a chapter and reveal hints, solutions or Lean proofs independently. Compiling the project requires the pinned Lean and Mathlib dependencies.

## What is checked

The counts cover the named declarations in these eight volumes. Definitions and figures do not increase the count. The project reuses standard Mathlib results where indicated. Formal checking establishes the Lean statements. Read each chapter's scope note for domain restrictions and the distinction between a general proof and a worked case.

Run the commands in the [build guide](../README.md#build-the-web-edition) from the root. The [audit](../tools/third_year.py) requests axiom dependencies for each named result. To regenerate a print edition, install ReportLab and run the following command with the Source Serif 4, Source Sans 3 and JuliaMono static TTF files named in the script.

~~~sh
python tools/print_courses.py FONT_DIRECTORY Probability
~~~

Omit the volume name to regenerate all eight PDFs and their page maps. The build compares source and PDF digests before linking them.

The third-year modules adapt and extend formalizations from AItoBit/mathematics at commit 18864285e68a6fa27bd9a294659cf79518f14324. See the [Apache 2.0 license](../LICENSE-third-year).
