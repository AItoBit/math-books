# Forcing · Authoring record

[Working edition](../../../../../curriculum/05-graduate/F9-forcing/) · [Literate manuscript](../../../../../MathBooks/Forcing.lean) · [Axiom checks](proofs/Audit.lean)

The authoritative English chapters and Lean proofs are together in the literate module. Edit that file once. The declaration map in the edition records the exact section, page and axiom dependencies for each entry. The current four chapters include ten problems with hints and complete solutions.

## Reproduce the draft

Run from the root with the pinned Lean toolchain. The generator needs Python 3, pypdf, DejaVu fonts, Tectonic 0.17 and Pandoc 3.

```sh
python3 library/05-graduate/foundations/F9/draft/print/build.py
python3 tools/book_folders.py --check
python3 tools/test_curriculum.py
python3 tools/build.py
```

Keep [the obligation ledger](obligations.tsv) in sync with each section, including unnumbered examples. The first command compiles the module, audits axioms, typesets the chapters and compares the EPUB listings to the source. Check the print proofs visually and run EPUBCheck before committing. Keep the edition status and page count in sync in the graduate registry. The site build stages the reader, PDFs, EPUBs, Lean source and the actual Verso output.

## Continue here

Chapters 1–4 have 81 theorem declarations and 43 definitions or abbreviations. This counts declarations in the opening text only. The proof of the countable dense set lemma selects extensions by classical choice. The chapter makes no model-existence assumption.

For Chapter 5, use a map reflecting and preserving the order, with dense image. First push a filter forward by taking the upward closure of its image. Prove the filter laws and compute the pullback. To go in the other direction, identify exactly which refinements must occur inside the given filter. Mere density in the ambient order cannot supply a witness inside a particular filter. Include a counterexample and state the extra genericity hypotheses before using them.

The family in Chapter 4 lives in the ambient universe. Before Chapter 6 give the precise bridge from interpreted model codes to external sets. Separate the absoluteness of the order and membership tests from the availability of an enumeration outside the model. The pair of constant branches in Section 4.12 is a small example of closure and does not construct a model of set theory.

Review the [edition record](../../../../../curriculum/05-graduate/F9-forcing/STATUS.md) before extending the manuscript. Update the contents, title page, chapter boundaries, digital navigation and proposed page budget when adding a chapter.
