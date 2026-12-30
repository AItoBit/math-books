# Forcing · Authoring record

[Working edition](../../../../../curriculum/05-graduate/F9-forcing/) · [Literate manuscript](../../../../../MathBooks/Forcing.lean) · [Axiom checks](proofs/Audit.lean)

The authoritative English chapters and Lean proofs are together in the literate module. Edit that file once. The declaration map in the edition records the exact section, page and axiom dependencies for each entry. The current eight chapters include thirty-one problems with hints and complete solutions.

## Reproduce the draft

Run from the root with the pinned Lean toolchain. The generator needs Python 3, pypdf, DejaVu fonts, Tectonic 0.17 and Pandoc 3.

```sh
lake exe cache get Mathlib.Order.Ideal Mathlib.Data.W.Basic Mathlib.SetTheory.ZFC.Basic
python3 library/05-graduate/foundations/F9/draft/print/build.py
python3 tools/book_folders.py --check
python3 tools/test_curriculum.py
python3 tools/build.py
```

Keep [the obligation ledger](obligations.tsv) in sync with each section, including unnumbered examples. The first command compiles the module, audits axioms, typesets the chapters and compares the EPUB listings to the source. Check the print proofs visually and run EPUBCheck before committing. Keep the edition status and page count in sync in the graduate registry. The site build stages the reader, PDFs, EPUBs, Lean source and the actual Verso output.

## Continue here

Chapters 1–8 span 139 pages with 278 inventoried tasks, 207 theorems and 110 other declarations. The last result is the slot witness in 8.19. Use the induction of 8.3 to prove atomic soundness for names in a collection closed under children. Specify the dense tests the filter must meet. Prove the reverse truth implication separately. Chapter 5 works under explicit hypotheses and does not establish that a transitive model exists.

See the [dependency map](../../../../../curriculum/05-graduate/F9-forcing/STATUS.md) and [author review](../../../../../curriculum/05-graduate/F9-forcing/REVIEW.md). Keep the edition in draft until its full mathematics, external review, formats and site are ready.
