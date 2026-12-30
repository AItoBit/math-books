# Third-year mathematics

[Year 3 study plan](../curriculum/04-undergraduate/year-3/) · [All undergraduate semesters](../curriculum/04-undergraduate/) · [Graduate specialties](../curriculum/05-graduate/)

These nine English volumes span eight courses. Topology continues from general spaces to loops, surfaces and coverings. Across both semesters there are 168 chapters, 1410 named Lean results, 293 exercises and 164 workshops. Each exercise and workshop has a hint and a worked solution.

Choose [Semester 1](Semester%201) or [Semester 2](Semester%202) for chapter links. On each chapter page the footer takes you to the scope note, the declaration index and the verification instructions. The online [proof index](https://aitobit.github.io/math-books/verification/) lists the axioms reported by Lean for each result.

| Volume | Chapters | Results | PDF | Lean | Practice |
| --- | ---: | ---: | --- | --- | --- |
| [Probability and Measure](https://aitobit.github.io/math-books/MathBooks/Probability/) | 46 | 380 | [286 pages](Semester%201/Probability.pdf) | [Source](../MathBooks/Probability.lean) | [Study](https://aitobit.github.io/math-books/study/Year3/#Probability/0) |
| [General Topology](https://aitobit.github.io/math-books/MathBooks/Topology/) | 17 | 175 | [87 pages](Semester%201/Topology.pdf) | [Source](../MathBooks/Topology.lean) | [Study](https://aitobit.github.io/math-books/study/Year3/#Topology/0) |
| [Loops, Surfaces and Coverings](https://aitobit.github.io/math-books/MathBooks/Loops/) | 12 | 112 | [80 pages](Semester%201/Loops.pdf) | [Source](../MathBooks/Loops.lean) | [Study](https://aitobit.github.io/math-books/study/Year3/#Loops/0) |
| [Differential Equations and Boundary Data](https://aitobit.github.io/math-books/MathBooks/Equations/) | 19 | 124 | [61 pages](Semester%201/Equations.pdf) | [Source](../MathBooks/Equations.lean) | [Study](https://aitobit.github.io/math-books/study/Year3/#Equations/0) |
| [Differential Geometry of Curves and Surfaces](https://aitobit.github.io/math-books/MathBooks/Curves/) | 17 | 144 | [75 pages](Semester%202/Curves.pdf) | [Source](../MathBooks/Curves.lean) | [Study](https://aitobit.github.io/math-books/study/Year3/#Curves/0) |
| [Fourier Analysis](https://aitobit.github.io/math-books/MathBooks/Fourier/) | 20 | 129 | [73 pages](Semester%202/Fourier.pdf) | [Source](../MathBooks/Fourier.lean) | [Study](https://aitobit.github.io/math-books/study/Year3/#Fourier/0) |
| [Numerical Analysis](https://aitobit.github.io/math-books/MathBooks/Numerical/) | 11 | 142 | [70 pages](Semester%202/Numerical.pdf) | [Source](../MathBooks/Numerical.lean) | [Study](https://aitobit.github.io/math-books/study/Year3/#Numerical/0) |
| [Operations Research](https://aitobit.github.io/math-books/MathBooks/Operations/) | 14 | 115 | [55 pages](Semester%202/Operations.pdf) | [Source](../MathBooks/Operations.lean) | [Study](https://aitobit.github.io/math-books/study/Year3/#Operations/0) |
| [Statistical Inference](https://aitobit.github.io/math-books/MathBooks/Inference/) | 12 | 89 | [62 pages](Semester%202/Inference.pdf) | [Source](../MathBooks/Inference.lean) | [Study](https://aitobit.github.io/math-books/study/Year3/#Inference/0) |

## Loops, Surfaces and Coverings

[Read the second edition](https://aitobit.github.io/math-books/read/loops/) · [Open the PDF](Semester%201/Loops.pdf) · [Review of the original 47 pages](../reviews/Loops.md)

The twelve chapters include 12 examples, 35 exercises and 13 workshops. Each activity has a hint, a worked solution and a named Lean proof. Chapter 4 constructs a homeomorphism from the sewn square to the product of two circles. Chapter 11 carries loop classes through this homeomorphism and calculates the group at any chosen point. The proof index separates 112 theorems from 11 definitions and constructions.

## Reading routes

- **Probability from scratch**. Begin with [finite outcomes](https://aitobit.github.io/math-books/read/probability/20/), then read Chapters 21–46. Start [measure theory](https://aitobit.github.io/math-books/read/probability/1/) after the finite models.
- **Probability limits**. Use Chapters 1–5, then compare the [laws of large numbers](https://aitobit.github.io/math-books/read/probability/16/) with the [central limit theorem](https://aitobit.github.io/math-books/read/probability/17/). Return to Chapter 19 for the detector problem.
- **Descent and uniform estimates**. Read General Topology 1–5, 7, 11 and 13, then [quotient maps](https://aitobit.github.io/math-books/read/topology/16/) and [compact metric sets](https://aitobit.github.io/math-books/read/topology/17/). Test which conclusions survive without compactness.
- **From a moving point to a torus**. Use [the geometry guide](Semester%202/Curves-guide.md) for routes through arc length, plane frames, geodesics and signed curvature integrals.

- **From samples to a reconstructed signal**. Read Fourier Analysis 7 and 12, then 18–20. Compare the [four-sample collision](https://aitobit.github.io/math-books/read/fourier/19/) with the [noise bound](https://aitobit.github.io/math-books/read/fourier/20/).
- **From open sets to coverings**. Start with General Topology 1–5. Read Loops 1 and 7–9 before comparing coverings in 5 and 10. Follow the sewn square from 4 to the two winding coordinates in 11.
- **From a wire to a Fourier series**. Use Differential Equations 3, 5 and 10–11, then Fourier Analysis 1–3. Return to Numerical Analysis 6 for the finite grid.
- **From a test result to a decision**. Follow Probability 1–3, then Statistical Inference 1, 5–9. Compare conditioning on an observation with controlling errors over repetitions.
- **From measurements to decisions**. Read Probability 1–4 and 6, Numerical Analysis 1 and 4, then Operations Research 1, 7 and 8. Track which error estimates are uniform.
- **What do the data determine?** Start with Differential Equations 1–3. Follow the Gaussian workshop in 14 into 17, then compare the two endpoint readings in 18 with the finite lifetime in 19.

## Offline study

[Download the study project](Year3_Study_Project.zip). Extract the archive and open **Year3_Study.html**. Search by topic or declaration name, choose a chapter and reveal hints, solutions or Lean proofs independently. Compiling the project requires the pinned Lean and Mathlib dependencies.

## What is checked

The counts cover the named declarations in these nine volumes. Definitions and figures do not increase the count. The project reuses standard Mathlib results where indicated. Formal checking establishes the Lean statements. Read each chapter's scope note for domain restrictions and the distinction between a general proof and a worked case.

Run the commands in the [build guide](../README.md#build-the-web-edition) from the root. The [audit](../tools/third_year.py) requests axiom dependencies for each named result. To regenerate a print edition, install ReportLab and run the following command with the Source Serif 4, Source Sans 3 and JuliaMono static TTF files named in the script.

~~~sh
python tools/print_courses.py FONT_DIRECTORY Probability
~~~

The Probability edition also needs PyMuPDF. After regenerating the PDF, run `python tools/refresh_probability.py` to update the chapter links, counts and offline study project. Run `python tools/catalog.py` to update the repository index.

For the two applied courses, edit the corresponding manuscripts and keep the short print notes in [applied_notes.py](../tools/applied_notes.py) aligned with the first result on each page. The two maps contain the page of each proof, question and solution. The source archive includes a line index. The [published archive](https://aitobit.github.io/math-books/study/Year3/Year3_Study_Project.zip) adds the axiom report from the same build that generated the site.

~~~sh
python tools/print_courses.py FONT_DIRECTORY Numerical Operations
python tools/catalog.py
python tools/year3_download.py
python tools/build.py
~~~

For General Topology, generate the print edition with the argument `Topology` and run the same three scripts for the catalogue, study project and website. The website build checks Lean before publishing the proofs.

Omit the volume name to regenerate all nine PDFs and their page maps. The build compares source and PDF digests before linking them.

The third-year modules adapt and extend formalizations from AItoBit/mathematics at commit 18864285e68a6fa27bd9a294659cf79518f14324. See the [Apache 2.0 license](../LICENSE-third-year).

## Rebuilding Differential Equations

Edit [the Verso manuscript](../MathBooks/Equations.lean). From the repository root, typeset the book using the fonts above. Rebuild the modules before refreshing the offline study project. The source archive contains a line index. The final site build checks the manuscripts and adds the actual Lean dependencies to the downloadable archive.

~~~sh
python tools/print_courses.py FONT_DIRECTORY Equations
python tools/catalog.py
lake build
python tools/year3_download.py
python tools/build.py
~~~

Compare the page map with the semester guide and update its chapter links if pagination changes. Check the year totals when adding statements or activities.

## Rebuilding the Loops edition

From the repository root, use the pinned toolchain and the fonts listed above. The web build uses the committed PDF. Only regeneration of the print file needs ReportLab.

~~~sh
lake exe cache get
lake build
python tools/third_year.py
python tools/print_courses.py FONT_DIRECTORY Loops
python tools/year3_download.py
python tools/catalog.py
python tools/build.py
~~~

Compare the page links and counts with the semester guide after changing pagination. The source archive contains the full lessons and source links. The Pages build adds the freshly checked axiom report for each named result and construction to the online download.
