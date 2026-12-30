# S2 · Adding and Subtracting

[Read the PDF](S2.pdf) · [Download the EPUB](S2.epub) · [Offline web edition](S2.html) · [Lean 4 and Verso source](S2.lean)

**Number stories to 100** is a 170-page elementary book for a child and a reading partner. It assumes [S1 · Numbers to 100](../../../library/01-elementary/school/S1/). A frog jumps across a number line, two children rearrange cubes, and a ferry captain tries to recover a missing passenger count. Each of the sixteen chapters includes a picture and four problems with hints and solutions.

The illustrated reading copies keep the proofs for adults in a separate notebook. The source places the live checks beside the corresponding text. Use the [argument map](coverage.md) for all 64 examples and results and all 64 worked solutions. The [declaration index](proofs.md) lists the 190 formal checks individually, with print pages and source lines.

## Reading paths

| Chapters | Activity | What to listen for |
| --- | --- | --- |
| 1–4 | Join groups, count on, fill a ten-frame and pair cubes | Does the child count every object once? |
| 5–8 | Remove objects, hide a part, compare rows and jump back | Can the child say what the missing amount represents? |
| 9–12 | Bundle, exchange, regroup and compensate | Can the child describe what the exchange preserves? |
| 13–16 | Follow stories, balance two sides, shop and keep a ferry log | Is each step possible with the objects available? |

## Check the mathematics

Run the following from this directory with Lean 4.36.0 on PATH. The source imports Std and enables Verso documentation. Python checks require PyMuPDF and ReportLab.

~~~sh
lean -Ddoc.verso=true -DwarningAsError=true S2.lean
python audit.py lean formats
~~~

The [dependency report](axioms.txt) records the source hash and the output of Lean for every theorem. Only the usual propext, Classical.choice and Quot.sound occur. The audit checks that each named theorem appears exactly once in the proof map, each exercise has its own hint and solution, and the book has no proof holes. Inspect the written statements against the formal types when reviewing the book. Lean verifies what the types say. A diagram, a choice of model and an English explanation still require human judgment.

## Build the editions

Use Pandoc 3.9, Tectonic, PyMuPDF and ReportLab. Run the second command after republishing to refresh the manifest. Validate the resulting EPUB with EPUBCheck. The included edition passed EPUBCheck 5.4.0 without errors or warnings.

~~~sh
python publish.py cover web print
python audit.py lean formats
~~~

The [edition manifest](edition.json) records the hashes of the reading copies and their sources. The site builder registers the canonical file as MathBooks.S2 during the Verso build and restores its inputs afterward. From the repository root, run the following for the curriculum tests and the complete website.

~~~sh
python tools/test_school_editions.py
python tools/test_curriculum.py
python tools/build.py
~~~

The generated web reader is at read/school/s2/ and the native Verso page at MathBooks/S2/. The elementary curriculum links to both. Deployment follows the repository’s publication workflow after merge.
