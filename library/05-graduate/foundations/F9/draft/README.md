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

## Continuation through 10.89

The [pending text and code](proofs/Continuation.lean) continue from the last integrated proof. The material appears exactly once. The [pending tasks](pending.tsv) are outside the registered audit. The preview has 304 real pages, with its own status on every print page. It does not update the shelf. The draft already registered in this branch still has 283 pages. The [public checkpoint](https://aitobit.github.io/math-books/books/Forcing/) was at 8.42 when this continuation was prepared.

| Preview scope | Pages | Sections | Exercises | Inventoried obligations | Declaration names | Theorem statements |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1–8 | 13–168 | 156 | 38 | 320 | 353 | 233 |
| 9 | 169–214 | 46 | 14 | 104 | 91 | 54 |
| 10.1–10.69 | 215–283 | 69 | 21 | 161 | 159 | 99 |
| 10.70–10.89 | 284–303 | 20 | 7 | 43 | 36 | 25 |
| Total including opening pages and references | 304 | 291 | 80 | 628 | 639 | 411 |

The current dependency reports cover 585 of the 628 identified tasks (93.2%). The other 43 are mapped to source, pending verification. The denominator does not measure work still to be written. The full-volume percentage remains unknown.

### Reading route and author checks

- In 10.70–10.75 a collection supplies at least one valid output per successful input and contains no unrelated objects. Single-valuedness converts it to the exact image by a different proof. For the input reflexivity formula on the finite ordinals an exact image of the first successor would have to contain itself. A collection still exists.
- In 10.76–10.82 reserve two positions distinct from the argument registers. The first output must belong to the domain for the saving binder to specialize at that object. The stored source must be invisible to the parameter test. Transitivity supplies every source member as a legal input.
- In 10.83–10.89 the input and output updates occur in reverse order. Transitivity on the source makes preimages visible, while transitivity on the proposed image makes every actual member visible. The final calculation uses the external scheduling hypotheses from Section 9.37. Output closure remains an additional premise.
- Problems 10.72, 10.74, 10.77, 10.79, 10.84, 10.86 and 10.89 have two hints and inline solutions. The new material needs a separate semantic review. These notes are an author assessment.
- For the extended budget allow twelve opening pages and 89 pages for Chapter 10. Reserve 14 pages for Chapter 4, 28 for Chapter 6, 16 for Chapter 7, 26 for Chapter 11, 33 for Chapter 14, 29 for Chapter 15 and 25 for the appendices. The other allocations stay as in the integrated plan. Total target remains 510.

### Reproduce the preview

From the repository root with the pinned toolchain and the print dependencies above, run

```sh
D=library/05-graduate/foundations/F9/draft
OUT=.lake/build/Forcing-preview
python3 "$D/print/build.py" --preview
java -jar "$EPUBCHECK_JAR" "$OUT/Forcing.epub"
lake build MathBooks.Forcing
lake env lean -Ddoc.verso=true "$D/proofs/Continuation.lean"
lake env lean -Ddoc.verso=true "$OUT/Check.lean"
```

The preview verified 1,747 reader anchors, 1,155 PDF links, 847 EPUB references and 291 listings in each of the reader, PDF and EPUB. EPUBCheck 5.4.0 gave zero warnings and errors. The last three commands are for checking the proofs. The preview alone cannot do this. The ordinary site workflow builds only the integrated material.

### Next obligation

Replay the continuation with the pinned toolchain, address every diagnostic and compare the combined dependency queries. Integrate the checked sections once, remove the interim source boundary, regenerate the book and run the complete workflow including the native Verso comparison. Next address the assumptions for transferring Choice. Distinguish external choices of names from a choice function in the domain, and state which order or name construction must belong to the ground model. The remaining chapters, final reviews and deployment are outstanding.

### Concurrent insertion

Keep [the union criterion](proofs/UnionCriterion.lean) with this branch.
It supplies a second direction to the union law and two solved problems
in Sections 10.23a–f. The 304-page run excludes that separate insertion.
Preserve the letter suffixes in the print parser and references, integrate
its ten ledger rows in order and replay all eight declarations with the
full chapter before counting them.
