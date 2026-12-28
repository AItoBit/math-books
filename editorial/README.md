# Mathematical editions

[Linear Algebra study PDF](linear/A1-Linear-Algebra.pdf) · [Guía en español](linear/Guia.pdf) · [Georg Cantor](historical/cantor1891/formats/Cantor.pdf) · [EPUB](historical/cantor1891/formats/Cantor.epub) · [TeX package](historical/cantor1891/formats/Cantor-pdfLaTeX.zip)

| Edition | What readers get | Review boundary |
| --- | --- | --- |
| A1 | The complete English Lean manuscript in 560 study pages, with 51 figures, 120 chapters and 804 solved exercises. A six-page Spanish companion studies one system with five equations and eight unknowns. | [Independent comparison](reviews/linear.md) of chapters 4 and 17. The new print layout incorporates four scope clarifications. The original 749-page edition, its proof index and its EPUB retain their own pagination. |
| H-CANTOR | Four printed folios from the 1891 meeting, published in 1892. German, Spanish and English text, commentary, glossary, proof companion and interactive diagonal. | [Second reading](reviews/cantor.md) by an independent AI reader. No human signoff. The Lean companion treats the diagonal construction and strict growth. The closing historical claims remain outside its scope. |

Both pilots are working editions. The other nine [historical records](historical/intake.csv) are acquisition leads. Confirm the particular printing, rights and witnesses for each before preparing a transcription.

## Run locally

From the repository root with Python 3.11 or later, use the tracked downloads to check and render the new section without a network connection.

~~~sh
python3 editorial/test_editorial.py
python3 editorial/pipeline.py
python3 -m http.server 8000 --directory .lake/build/editorial/preview
~~~

Open the root page or follow fragment links such as `#item-A1.rankNullity` and `#item-C.strictGrowth`. The site embeds the same records as the JSON download and also exports SQLite. For instance, this query lists the parents of one statement.

~~~sql
select target from edge where source = 'C.strictGrowth';
~~~

The six existing curriculum CSVs supply the ordered volumes and their prerequisites. The registry also indexes the A1 statements, proofs, solutions, historical passages and their sources. An edge points from a record to its prerequisite or the statement it explains. This is an editorial graph. Lean's axiom dependencies are recorded separately. The registry detects repeated identifiers, normalized duplicate statements within an edition, missing dependencies, cycles and stale source maps. The link checker follows local files and HTML anchors. Remote sources require separate reading.

Keep the curriculum code, declaration key or folio identifier stable. Moving text does not require a page-based identifier. Renaming a declaration requires an explicit migration of old links. The current release has no automatic alias registry.

## Resume editorial work

~~~sh
python3 editorial/work.py
python3 editorial/work.py --pending
python3 editorial/work.py A1
~~~

To persist a checkpoint, use `python3 editorial/work.py A1 --state "Mathematical review" --next "Compare the remaining claims with their Lean types"` and commit the resulting [ledger](queue.json). Only active jobs need entries. Pending means awaiting work in this pipeline, even when another edition exists. Writing, Mathematical review and Formalizing can be resumed or returned for correction. Before adding any signoff, read the full source and compare the formal hypotheses and conclusions. Verified requires a site build with Lean evidence plus a separate approved review of the same fingerprint. Published also requires a Pages URL and deployment record. See the schema in `release_check` in [pipeline.py](pipeline.py) and the negative tests. The ledger cannot set either status directly. No signoff is supplied for these drafts.

Index builds append measured elapsed time, CPU time and output bytes to the local resources log. Optional `EDITORIAL_COST_EUR` records a supplied cost. Missing cost is unknown. Usage and billing for external services are not inferred.

## Regenerate the books

- The A1 print generator reads [the existing manuscript](../MathBooks/LinearAlgebra.lean), the original edition and verification records, and the existing illustration functions. Use XeLaTeX, ReportLab 4.4.10, PyMuPDF 1.26.6, fontconfig, DejaVu Serif, Sans and Sans Mono, Noto Sans Math, Symbols2 and Canadian Aboriginal. The page count comes from the CSV. Reflow on different font installations can fail the page check. Review the output before replacing the study PDF and audit together.
- The historical renderer reads [the parallel source](historical/cantor1891/edition.json), [statement map](historical/cantor1891/results.json) and [Lean source](historical/cantor1891/Diagonal.lean). Use Pandoc 3.1.11.1 and pdfLaTeX with Latin Modern, AMS fonts, geometry, booktabs, xcolor, fancyhdr, hyperref and bookmark. The Spanish guide uses the same tools. These formats were built with TeX Live 2025. The site verifies fingerprints of the historical sources and generated files. Regeneration can change PDF and EPUB byte hashes.

~~~sh
python3 editorial/linear/study.py
python3 editorial/linear/guide.py
python3 editorial/historical.py
python3 editorial/check_proofs.py
python3 tools/build.py
~~~

The first command writes the PDF and audit to `.lake/build/a1-study/`. The next two commands refresh their tracked formats. The final two need the repository's pinned Lean and Mathlib environment. The existing [GitHub Actions job](../.github/workflows/books.yml) runs the tests and Lean checks, builds the temporary Verso module from the historical source, checks A1 and stages the editions in `read/editions/`. The main-branch deployment publishes previews with review labels. PR builds only upload an artifact.

## Editorial method

[Open Maths](https://openmaths.org/historical/) and [Floris Alderliefste’s deposits](https://hexagonmath.org/users/user_04f21518-ede2-429c-b5cd-a53ecc31fca4) show how to distinguish source, translation and commentary. The [transcription method](https://github.com/KokunoYumeto/modern-latex-manuscripts/blob/main/editions/METHOD.md), [translation instructions](https://github.com/KokunoYumeto/modern-latex-manuscripts/blob/main/editions/method/prompts.md) and [OCR comparison tool](https://github.com/KokunoYumeto/modern-latex-manuscripts/blob/main/editions/method/tools/tworead.py) informed the following process.

1. Identify the printing, provenance and terms for reuse. Keep the source language and original folios. Record omissions and changes to typography.
2. Read each scan alongside a second witness. Recheck endpoints, signs, subscripts and order of arguments against the image. Store any unresolved reading in the notes.
3. Translate the prose with one glossary, preserving the formula sequence. Compare every segment across languages. A separate reader checks meaning against the scan.
4. State the contemporary result and record where it goes beyond the original. Keep complete proofs in Lean. Test boundary examples and audit each declaration in the pinned environment. A successful build alone cannot establish agreement between prose and code.
5. Build the formats from the aligned sources, inspect all pages and compare the links. Record open issues before release.

The [Hexagon deposit draft](historical/cantor1891/formats/deposit.json) has no contributor or license selection. Its ZIP contains a self-contained pdfLaTeX source and ancillary Lean file. It makes no submission. A responsible contributor must review the record, choose terms and submit via their own ORCID under the [repository guidance](https://hexagonmath.org/about).
