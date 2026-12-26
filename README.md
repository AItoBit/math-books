# Math Books

**[Read all ten books in Verso](https://aitobit.github.io/math-books/)**

Choose *Verso page* to read a book online, *PDF* for the original pages, or *Lean source* for the proofs. In Verso, hover over a tactic to see the proof state. Select a semester below for links to individual chapters.

## [Year 1](Year%201)

### [Semester 1](Year%201/Semester%201)

- **Discrete Mathematics with Lean 4** ([Verso page](https://aitobit.github.io/math-books/MathBooks/Discrete/)) ([PDF](Year%201/Semester%201/Discrete_Mathematics_with_Lean_4.pdf)) ([Lean source](MathBooks/Discrete.lean))
- **Linear Algebra** ([Verso page](https://aitobit.github.io/math-books/MathBooks/LinearAlgebra/)) ([PDF](Year%201/Semester%201/Linear_Algebra%281%29.pdf)) ([Lean source](MathBooks/LinearAlgebra.lean))
- **Real Analysis — Functions of One Real Variable** ([Verso page](https://aitobit.github.io/math-books/MathBooks/RealAnalysis/)) ([PDF](Year%201/Semester%201/One_Variable_Real_Analysis.pdf)) ([Lean source](MathBooks/RealAnalysis.lean))
- **Statistics with Lean 4** ([Verso page](https://aitobit.github.io/math-books/MathBooks/Statistics/)) ([PDF](Year%201/Semester%201/Statistics_with_Lean_4.pdf)) ([Lean source](MathBooks/Statistics.lean))
- **Statistics practice booklet** ([Verso page](https://aitobit.github.io/math-books/MathBooks/StatisticsPractice/)) ([PDF](Year%201/Semester%201/Statistics_Practice.pdf)) ([Lean source](MathBooks/StatisticsPractice.lean))

### [Semester 2](Year%201/Semester%202)

- **Calculus II — Linear Algebra and Multivariable Calculus** ([Verso page](https://aitobit.github.io/math-books/MathBooks/Calculus/)) ([PDF](Year%201/Semester%202/Calculus_II_Lean4.pdf)) ([Lean source](MathBooks/Calculus.lean))
- **Calculus II practice booklet** ([Verso page](https://aitobit.github.io/math-books/MathBooks/CalculusPractice/)) ([PDF](Year%201/Semester%202/Calculus_II_Practice.pdf)) ([Lean source](MathBooks/CalculusPractice.lean))
- **Geometry in Lean 4** ([Verso page](https://aitobit.github.io/math-books/MathBooks/Geometry/)) ([PDF](Year%201/Semester%202/Geometry_in_Lean_4.pdf)) ([Lean source](MathBooks/Geometry.lean))
- **Linear Algebra — From Vector Spaces to Tensors** ([Verso page](https://aitobit.github.io/math-books/MathBooks/Operators/)) ([PDF](Year%201/Semester%202/Linear_Algebra_with_Lean4.pdf)) ([Lean source](MathBooks/Operators.lean))
- **Physics in Lean 4** ([Verso page](https://aitobit.github.io/math-books/MathBooks/Physics/)) ([PDF](Year%201/Semester%202/Physics_in_Lean.pdf)) ([Lean source](MathBooks/Physics.lean))

## Years 2–4

These semesters have no books yet.

- **Year 2** · [Semester 1](Year%202/Semester%201) · [Semester 2](Year%202/Semester%202)
- **Year 3** · [Semester 1](Year%203/Semester%201) · [Semester 2](Year%203/Semester%202)
- **Year 4** · [Semester 1](Year%204/Semester%201) · [Semester 2](Year%204/Semester%202)

## About the edition

The [Lean 4 edition](MathBooks.lean) uses [Verso](https://verso.lean-lang.org/) to present worked proofs across 130 chapters and parts. The ten companions contain 159 checked theorems. Some prove a special case or isolate one step using rational numbers. The reader also includes all 1,585 original pages, with diagrams and printed proofs beyond the scope of these formalizations.

## Build the web edition

Install [Lean and Lake](https://lean-lang.org/install/) and Python 3.10 or newer. From the repository root, run

```sh
python tools/build.py
python -m http.server 8000 --bind 127.0.0.1 --directory .lake/build/literate-html
```

Open [the local edition](http://127.0.0.1:8000/). The first build fetches the pinned Lean and Verso dependencies and a checksum-verified copy of Mozilla PDF.js. After that, the site can be served offline. For static hosting, copy the contents of `.lake/build/literate-html/` together.

Run `lake build` to check the Lean proofs alone. The book sources use Lean's standard library. The [build script](tools/build.py) invokes `lake build :literateHtml`, adds the PDFs and reader assets, and checks the links. The structure follows [Terence Tao’s Analysis project](https://github.com/teorth/analysis) and uses [Verso literate programming](https://github.com/leanprover/verso/blob/v4.36.0/doc/UsersGuide/Literate.lean).
