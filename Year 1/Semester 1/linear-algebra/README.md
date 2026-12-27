# Linear Algebra · Reading and checking a proof

[Book](../Linear_Algebra.pdf) · [Chapter reader](https://aitobit.github.io/math-books/read/linear-algebra/) · [Verso](https://aitobit.github.io/math-books/MathBooks/LinearAlgebra/) · [Proof index](https://aitobit.github.io/math-books/verification/LinearAlgebra/)

Chapters 1–40 form a first course. Each of Chapters 41–120 introduces a more specialized subject. Read the prerequisites first, try an exercise, then follow the link to its hint and solution. The return link leads back to the question. The scope notes identify the assumptions and limits of each chapter.

## How many solutions can five equations have?

A real system of five equations in eight unknowns can be inconsistent. If it has a solution, its kernel has dimension at least three, and translating the kernel by that solution gives all the others. Over the binary field, a consistent system of rank four has exactly sixteen solutions. Count the four free binary coordinates. Then ask how many of the thirty-two possible right-hand sides can actually occur.

The [extra workshop](https://aitobit.github.io/math-books/verification/LinearAlgebra/workshop.html) develops this comparison and six related questions. It includes three diagrams, English arguments and [downloadable Lean code](../../workshops/LinearMaps.lean). Each link below opens the relevant argument. Page numbers locate the start of the corresponding chapter in the 673-page book.

| Chapter | Page | Question |
| --- | ---: | --- |
| [13](https://aitobit.github.io/math-books/read/linear-algebra/13/) | 62 | [Does changing the first coordinate affect independence?](https://aitobit.github.io/math-books/verification/LinearAlgebra/workshop.html#part-1) |
| [17](https://aitobit.github.io/math-books/read/linear-algebra/17/) | 87 | [How do we count solutions over a finite field?](https://aitobit.github.io/math-books/verification/LinearAlgebra/workshop.html#part-2) |
| [18](https://aitobit.github.io/math-books/read/linear-algebra/18/) | 93 | [Which directions disappear under composition?](https://aitobit.github.io/math-books/verification/LinearAlgebra/workshop.html#part-7) |
| [84](https://aitobit.github.io/math-books/read/linear-algebra/84/) | 337 | [How do two consecutive maps determine homology dimension?](https://aitobit.github.io/math-books/verification/LinearAlgebra/workshop.html#part-10) |
| [92](https://aitobit.github.io/math-books/read/linear-algebra/92/) | 355 | [Why does separation of eigenvalues give a unique solution?](https://aitobit.github.io/math-books/verification/LinearAlgebra/workshop.html#part-11) |
| [93](https://aitobit.github.io/math-books/read/linear-algebra/93/) | 358 | [Why is the Toeplitz displacement rank at most two?](https://aitobit.github.io/math-books/verification/LinearAlgebra/workshop.html#part-12) |
| [116](https://aitobit.github.io/math-books/read/linear-algebra/116/) | 409 | [How can a matrix have three different measures of rank?](https://aitobit.github.io/math-books/verification/LinearAlgebra/workshop.html#part-13) |

## What has been checked?

The [page map](edition.json) records the chapter starts, problems, solutions, statements and displayed proofs. The [verification report](verification.json) identifies the source line, statement number, printed listing, axiom dependencies and file checksums. The 1,205 numbered items have 1,214 named declarations, including nine supporting proofs. The workshop has its own [record of 17 declarations](https://aitobit.github.io/math-books/verification/LinearAlgebra/workshop.json). Two supporting lemmas also occur in the main course.

## Reproduce the checks

Run these commands from the repository root with the pinned Lean and Mathlib versions. The PDF inspection requires PyMuPDF.

~~~sh
lake build MathBooks.LinearAlgebra
python3 tools/check_linear.py --pdf
lake env lean "Year 1/workshops/LinearMaps.lean"
~~~
