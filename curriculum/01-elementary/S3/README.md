# S3 · Multiplying and Dividing

[Illustrated PDF](S3.pdf) · [Reflowable EPUB](S3.epub) · [Offline web reader](S3.html) · [Lean 4 and Verso source](S3.lean)

**From equal groups to the lantern show** is an English elementary book for children who can add and subtract to 100. It follows [S2 · Adding and Subtracting](../../../library/01-elementary/school/S2/). All twenty chapters start with a practical question. A reader can use paper squares, a pencil and an adult partner to explore the pictures.

| Chapters | What the reader tries |
| --- | --- |
| 1–5 | Count equal groups of berries, follow jumps, turn a window and describe what zero counts. |
| 6–10 | Split a sheet of stamps, double a strip of fish, uncover a table entry and regroup cubes. |
| 11–15 | Share muffins, bundle flags and decide what to do with a remainder when planning trips. |
| 16–20 | Share strips for lanterns, compare lengths, count badge designs, light a stage and reconstruct a ticket log. |

Each chapter includes four worked examples or rules and four exercises. The final problem invites a longer explanation. Open the web reader in a browser to reveal hints and solutions separately. In print, the solutions follow each chapter’s exercise set. The adult notebook follows the child’s reading path in all three editions.

## Checking a claim

The [argument map](coverage.md) connects 80 mathematical examples and rules and 80 worked solutions to 203 Lean declarations. The [declaration index](proofs.md) points to source lines and PDF pages. The [axiom report](axioms.txt) records the source hash and the dependencies of every checked theorem. The book uses Lean 4.36.0 and Std, with Verso documentation enabled.

Try the stage puzzle in Exercise 19.4. The formal proof first establishes every rectangle that can be made from the given tiles, identifying shapes up to a turn. The budget then selects one of those rectangles. The question assumes identical square tiles and a rectangular stage. As with the other stories, those modeling choices are part of the mathematical review.

## Reproducing the reading editions

From this directory, use Python with PyMuPDF and ReportLab, Lean 4.36.0, Pandoc 3.9 and Tectonic. The first command verifies the supplied edition. The next two rebuild the illustrated files and refresh the manifest. Validate the resulting EPUB using EPUBCheck.

~~~sh
python audit.py lean formats
python publish.py cover web print
python audit.py lean formats
~~~

The [edition manifest](edition.json) records dimensions of the book and file hashes. The audit checks the proof map in both directions, runs Lean with warnings as errors, checks dependencies, compares theorem names across the reading copies, and tests links and print pages. It does not certify that every English sentence or illustration is a correct model of the corresponding formal statement.

## Native Verso and the school catalogue

The school publisher introduced in [PR #100](https://github.com/AItoBit/math-books/pull/100) discovers the school-v1 manifest. With that integration installed, the repository build stages this source as MathBooks.S3 for the native Verso page and copies the illustrated web edition to read/school/s3/. The source and all reading files above are also usable directly. The standalone native rendering can be built in a separate Lake project with the pinned repository dependencies by placing S3.lean in MathBooks, importing MathBooks.S3 from MathBooks.lean, listing that module in literate.toml and running the following command.

~~~sh
lake build :literateHtml
~~~
