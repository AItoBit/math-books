# Model Theory · Study edition

Read [the print book](ModelTheory.pdf) or the [reflowable EPUB](ModelTheory.epub). The web reader works offline if you keep index.html and its four adjacent downloads together. Search accepts symbols, terms, theorem names and text inside a proof. Use **Show Lean proofs** to unfold the code. The **Print page** link opens the same chapter in the PDF.

The opening seven chapters come from the F8 manuscript at a0576ffe3599dc462ccd48bb731c7102ef40b28f. This edition revises the preface and exposes the environment agreement lemma for inspection. It then adds 34 mathematical readings, two chapters that construct and prove graph compactness, and a final workshop. The live Verso continuation imports the evolving opening chapters. The standalone [teaching file](ModelTheory.lean) freezes the exact material used here.

## Scope

Pages 1–5 contain front matter, 6–133 the course, 134–445 the credited Mathlib proof companion, and 446–450 the Apache 2.0 license for the companion. The original authors and copyright notices appear in the individual files. The [manifest](modules.json) records Git blob IDs from leanprover-community/mathlib4 at v4.36.0, under Mathlib/ModelTheory. Replace dots in module names with slashes to find nested paths. The 34 files are readings from the library, not original proofs by the course author. They retain their imports and require Mathlib to build.

The [audit](audit.json) covers all 64 named teaching theorems. In particular, graphCompactness proves both directions for indexed families of directed graph formulas with a common assignment, including the construction of a fine ultrafilter. The dense-order workshop also formalizes witness elimination for finite disjunctions of clauses with strict bounds and equalities. The dependency inventory in graph.json records textual references. The compiler supplies the actual axiom information. A short mathematical reading can specialize a library result or give a further example in words. The audit does not certify every exercise, historical attribution or explanatory paragraph.

## Proof coverage in the dense-order workshop

| Written argument | Lean declaration |
| --- | --- |
| Two lower bounds and one upper bound | `ModelTheoryWorkshop.eliminateInterval` |
| A dominating entry of a nonempty list | `ModelTheoryWorkshop.listDominatingEntry` |
| Elimination between two nonempty lists | `ModelTheoryWorkshop.eliminateFiniteInterval` |
| A point above every entry in a list | `ModelTheoryWorkshop.existsBeyondBounds` |
| Elimination for two lists, allowing either or both to be empty | `ModelTheoryWorkshop.eliminateBounds` |
| Exercise on a shared lower and upper bound | `ModelTheoryWorkshop.noWitnessAtSharedBound` |
| Elimination by substitution when a clause has an equality | `ModelTheoryWorkshop.OrderClause.exists_iff_checks` |
| Elimination in a finite disjunction of normalized clauses | `ModelTheoryWorkshop.exists_disjunction_iff_checks` |
| Exercise on distinct prescribed values | `ModelTheoryWorkshop.OrderClause.noWitnessOfDistinctPins` |

Full quantifier elimination still needs a formal conversion from arbitrary
quantifier-free syntax to the lists of normalized clauses used here. The final type-counting exercise also needs
a proof for its exact statement about complete types.

## Reproduction

Use Lean 4.36.0. From this directory run the following commands.

~~~sh
python verify.py --print --extract
python assemble.py
python typeset.py
python digital.py
python verify.py --print
~~~

The first step checks the archived source against its Git IDs before extracting it to mathlib/. For the optional print check install PyMuPDF. Typesetting requires ReportLab, fontTools, Lora regular and bold, IBM Plex Sans regular and bold, DejaVu Sans, DejaVu Sans Mono, DejaVu Math TeX Gyre and Noto Sans Symbols 2. The font paths are at the beginning of typeset.py. The digital build uses lxml. Rerun the Lean audit and update its source digest if changing any mathematics. Run the repository's normal Lake build to check the live Verso imports.
