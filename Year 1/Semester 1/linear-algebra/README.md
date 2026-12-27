# Linear Algebra · Reading and checking a proof

[Book](../Linear_Algebra.pdf) · [Chapter reader](https://aitobit.github.io/math-books/read/linear-algebra/) · [Verso](https://aitobit.github.io/math-books/MathBooks/LinearAlgebra/) · [Proof index](https://aitobit.github.io/math-books/verification/LinearAlgebra/)

Chapters 1–40 form a first course. Each of Chapters 41–120 introduces a more specialized subject. Read the prerequisites first, try an exercise, then follow the link to its hint and solution. The return link leads back to the question. The scope notes identify the assumptions and limits of each chapter.

## Where to start

For each chapter from 41 to 120, begin with the diagnostic and finish with the transfer exercise. These two questions also frame Chapters 3, 4, 5, 10, 23, 32 and 40. There are 804 solved exercises in all. A wrong answer at the start is a reason to revisit the linked prerequisites. At the end, explain which hypothesis the transfer solution uses.

Three useful tests are [rounding in Gram–Schmidt](https://aitobit.github.io/math-books/read/linear-algebra/34/#exercise-34.11), [an area test that fails in four dimensions](https://aitobit.github.io/math-books/read/linear-algebra/45/#exercise-45.6) and [changing the middle basis of a chain](https://aitobit.github.io/math-books/read/linear-algebra/86/#exercise-86.6). The rounding exercise uses an explicitly specified intermediate value. The three-space example constructs one decomposition. Neither exercise asserts a general implementation guarantee.

## How many solutions can five equations have?

A real system of five equations in eight unknowns can be inconsistent. If it has a solution, its kernel has dimension at least three, and translating the kernel by that solution gives all the others. Over the binary field, a consistent system of rank four has exactly sixteen solutions. Count the four free binary coordinates. Then ask how many of the thirty-two possible right-hand sides can actually occur.

The [extra workshop](https://aitobit.github.io/math-books/verification/LinearAlgebra/workshop.html) develops this comparison and six related questions. It includes three diagrams, English arguments and [downloadable Lean code](../../workshops/LinearMaps.lean). Each link below opens the relevant argument. Page numbers locate the start of the corresponding chapter in the 749-page book.

| Chapter | Page | Question |
| --- | ---: | --- |
| [13](https://aitobit.github.io/math-books/read/linear-algebra/13/) | 63 | [Does changing the first coordinate affect independence?](https://aitobit.github.io/math-books/verification/LinearAlgebra/workshop.html#part-1) |
| [17](https://aitobit.github.io/math-books/read/linear-algebra/17/) | 88 | [How do we count solutions over a finite field?](https://aitobit.github.io/math-books/verification/LinearAlgebra/workshop.html#part-2) |
| [18](https://aitobit.github.io/math-books/read/linear-algebra/18/) | 94 | [Which directions disappear under composition?](https://aitobit.github.io/math-books/verification/LinearAlgebra/workshop.html#part-7) |
| [84](https://aitobit.github.io/math-books/read/linear-algebra/84/) | 361 | [How do two consecutive maps determine homology dimension?](https://aitobit.github.io/math-books/verification/LinearAlgebra/workshop.html#part-10) |
| [92](https://aitobit.github.io/math-books/read/linear-algebra/92/) | 381 | [Why does separation of eigenvalues give a unique solution?](https://aitobit.github.io/math-books/verification/LinearAlgebra/workshop.html#part-11) |
| [93](https://aitobit.github.io/math-books/read/linear-algebra/93/) | 384 | [Why is the Toeplitz displacement rank at most two?](https://aitobit.github.io/math-books/verification/LinearAlgebra/workshop.html#part-12) |
| [116](https://aitobit.github.io/math-books/read/linear-algebra/116/) | 441 | [How can a matrix have three different measures of rank?](https://aitobit.github.io/math-books/verification/LinearAlgebra/workshop.html#part-13) |

## What has been checked?

The [page map](edition.json) records the chapter starts, problems, solutions, statements and displayed proofs. The [verification report](verification.json) identifies the source line, statement number, printed listing, axiom dependencies and file checksums. The 1,383 numbered items have 1,394 named declarations, including eleven supporting proofs. The workshop has its own [record of 17 declarations](https://aitobit.github.io/math-books/verification/LinearAlgebra/workshop.json). Two supporting lemmas also occur in the main course.

## Reproduce the checks

Run these commands from the repository root with the pinned Lean and Mathlib versions. The PDF inspection requires PyMuPDF.

~~~sh
lake build MathBooks.LinearAlgebra
python3 tools/check_linear.py --pdf
lake env lean "Year 1/workshops/LinearMaps.lean"
~~~
