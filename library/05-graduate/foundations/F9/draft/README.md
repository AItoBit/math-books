# Forcing · Authoring record

[Working edition](../../../../../curriculum/05-graduate/F9-forcing/) · [Literate manuscript](../../../../../MathBooks/Forcing.lean) · [Axiom checks](proofs/Audit.lean)

The integrated English chapters and Lean proofs are together in the literate module. Edit that file once. The declaration map in the edition records the exact section, page and axiom dependencies for each entry. The current ten chapters include seventy-three problems with hints and complete solutions.

## Reproduce the draft

Run from the root with the pinned Lean toolchain. The generator needs Python 3, pypdf, DejaVu fonts, Tectonic 0.17 and Pandoc 3.

```sh
lake exe cache get Mathlib.Order.Ideal Mathlib.Data.W.Basic Mathlib.SetTheory.ZFC.Basic
python3 library/05-graduate/foundations/F9/draft/print/build.py
python3 tools/book_folders.py --check
python3 tools/test_curriculum.py
python3 tools/build.py
```

Keep [the obligation ledger](obligations.tsv) in sync with each section, including unnumbered examples. Without the preview flag the Python draft generator compiles the module, audits axioms, typesets the chapters and compares the EPUB listings to the source. Check the print proofs visually and run EPUBCheck before committing. Keep the edition status and page count in sync in the graduate registry. The site build stages the reader, PDFs, EPUBs, Lean source and the actual Verso output.

## Integrated draft

Chapters 1–10 span 283 pages with 585 inventoried tasks, 386 theorem declarations and 217 other declarations. Section 8.31 establishes atomic truth. Section 9.14 gives truth for a prepared filter. Section 9.19 constructs the required supply for an externally indexed range with encodable indices and conditions. Section 9.22 applies density closure to obtain the fixed-condition criterion.

Sections 9.23–9.38 prove locality at free indices, give a finite encoding and obtain a simultaneous supply of filters for all formulas and admissible assignments over an externally indexed closed collection with encodable index and condition types and a default index. Sections 9.39–9.46 prove the forcing laws for derived connectives and exhibit a forced disjunction with neither disjunct forced.

Sections 10.1–10.28 transfer extensionality, the empty set, foundation, pairing and union with separate hypotheses. They also calculate a separation instance with a fixed variable and parameters. Sections 10.29–10.58 transfer separation with parameters, relative power sets and infinity under explicit closure hypotheses. Sections 10.59–10.69 construct the image of a partial function by choosing one name at each eligible position and derive the Replacement scheme under output closure. The internal hierarchy, preservation of all axioms and relative consistency are outstanding.

See the [dependency map](../../../../../curriculum/05-graduate/F9-forcing/STATUS.md) and [author review](../../../../../curriculum/05-graduate/F9-forcing/REVIEW.md). Keep the edition in draft until its full mathematics, external review, formats and site are ready.

## Continuation through 11.26

The [new text and proofs](proofs/Continuation.lean) cover 10.70–10.110 and 11.1–11.26. The [ledger](pending.tsv) has 171 corresponding mathematical obligations. The [union criterion](proofs/UnionCriterion.lean) contributes six earlier sections, 10.23a–f, with ten further rows in its header. The preview places the insertion and its ledger rows at the original point in the chapter. The registered site draft stays at 283 pages. Do not copy the staging files into a second edition.

| Scope | Sections | Exercises | Obligations | Declaration names | Theorem statements |
| --- | ---: | ---: | ---: | ---: | ---: |
| Integrated through 10.69, before the insertion | 271 | 73 | 585 | 603 | 386 |
| Union criterion | 6 | 2 | 10 | 8 | 7 |
| Collection and Replacement formula | 20 | 7 | 43 | 36 | 25 |
| Choice for disjoint families | 21 | 8 | 54 | 45 | 27 |
| Cohen forcing | 26 | 8 | 74 | 66 | 45 |
| Combined proof copy | 344 | 98 | 766 | 758 | 490 |

Only the 585 earlier tasks have integrated Lean evidence, or 76.4% of this provisional ledger. The other 181 tasks await joint replay. This denominator excludes all future chapters. No independent review has been recorded.

### Reading route and author checks

- Sections 10.23a–f recover the filter laws from a test of the union construction on two nested gates. The empty selector passes the tests. Nonemptiness remains necessary.
- Sections 10.70–10.75 factor the image proof through collection. An unrestricted relation on the finite ordinals has a collection on a singleton but no image in that domain. Sections 10.76–10.89 isolate capture under a second output binder, save the first value in a spare register and derive the forcing criterion for Replacement under output closure.
- Sections 10.90–10.110 use a finite test for the first hit in a block. Separate blocks convert the range of first hits into a transversal. A name for the range is built before choosing the filter. Its admission requires search closure. The separate leaf example gives Choice even in a domain where pairing fails.
- Sections 11.1–11.14 compare two presentations of Cohen forcing. A requirement specifying a blank at zero detects the failure of direct inverse image to preserve a hit. Sections 11.15–11.26 recover a branch from a total filter and prove equality of the two evaluated real names by testing arbitrary elements. The final theorem retains earlier hits while excluding a given sequence of sets. Both lists are external.

The 359-page proof copy has opening material on pages 1–14, Chapters 1–8 on 15–170, Chapter 9 on 171–216, Chapter 10 on 217–332, Chapter 11 on 333–358 and reading notes on 359. The provisional budget is 14 opening pages, then 9, 10, 10, 13, 29, 28, 15, 42, 46, 116 and 26 pages for Chapters 1–11. Reserve 30, 24, 30, 26 and 27 for Chapters 12–16, with 15 for appendices, reading notes and indexes. Total 510.

### Reproduce the preview

Run from the root after installing the tools above. The combined document is generated under the build directory, including a complete source file with all dependency queries. The preview does not write evidence or alter any registered artifact.

```sh
D=library/05-graduate/foundations/F9/draft
OUT=.lake/build/Forcing-preview
python3 "$D/print/build.py" --preview
java -jar "$EPUBCHECK_JAR" "$OUT/Forcing.epub"
lake build MathBooks.Forcing
lake env lean -Ddoc.verso=true "$D/proofs/UnionCriterion.lean"
lake env lean -Ddoc.verso=true "$D/proofs/Continuation.lean"
lake env lean -Ddoc.verso=true "$OUT/Check.lean"
```

Reproduced the 359-page preview, compared the generated combined Lean and audit driver with the assembled manuscript and checked 344 listings in HTML, PDF and EPUB. Checked 2,095 reader anchors, 1,394 PDF links and 1,025 EPUB references. EPUBCheck 5.4.0 gave zero errors and warnings. Inspected the rendered contents, new sections and a selection of exercise and proof pages. Only the integrated source is used by the normal site workflow.

### Next obligation

Complete combined Lean verification. Correct any errors before merging the staging files into the single literate module. Rebuild the declaration map and native Verso, compare the listings, and run all checks. Next develop antichains and countability in Chapter 12. Internal definability, the model construction, final reviews and deployment are outstanding.
