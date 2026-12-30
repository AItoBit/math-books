# Forcing · Authoring record

[Working edition](../../../../../curriculum/05-graduate/F9-forcing/) · [Literate manuscript](../../../../../MathBooks/Forcing.lean) · [Axiom checks](proofs/Audit.lean)

The authoritative English chapters and Lean proofs are together in the literate module. Edit that file once. The declaration map in the edition records the exact section, page and axiom dependencies for each entry. The eight integrated chapters include thirty-eight problems with hints and complete solutions.

## Reproduce the draft

Run from the root with the pinned Lean toolchain. The generator needs Python 3, pypdf, DejaVu fonts, Tectonic 0.17 and Pandoc 3.

```sh
lake exe cache get Mathlib.Order.Ideal Mathlib.Data.W.Basic Mathlib.SetTheory.ZFC.Basic
python3 library/05-graduate/foundations/F9/draft/print/build.py
python3 tools/book_folders.py --check
python3 tools/test_curriculum.py
python3 tools/build.py
```

Keep [the obligation ledger](obligations.tsv) in sync with each section, including unnumbered examples. The draft generator without flags compiles the module, audits axioms, typesets the chapters and compares the EPUB listings to the source. Check the print proofs visually and run EPUBCheck before committing. Keep the edition status and page count in sync in the graduate registry. The site build stages the reader, PDFs, EPUBs, Lean source and the actual Verso output.

## Working manuscript through Section 10.43

The registered chapter draft ends at 8.42. Its 163 pages are the baseline from [PR #111](https://github.com/AItoBit/math-books/pull/111). The [workflow on f502e23](https://github.com/AItoBit/math-books/actions/runs/52740125336) checked the existing edition. Do not count it as a finished book. The target is 510 pages.

The [continuation](proofs/Continuation.lean) is the authoritative text and Lean source for the next 89 sections. It imports the earlier chapters and is outside the release build until checked. The [pending ledger](pending.tsv) records its mathematical obligations separately. These files contain no second copy of Chapters 1–8.

| Scope | Printed pages in the combined preview | Sections | Exercises | Inventoried tasks | Declaration names | Theorem statements |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1–8 | 11–166 | 156 | 38 | 320 | 353 | 233 |
| 9 | 167–212 | 46 | 14 | 104 | 91 | 54 |
| 10.1–10.43 | 213–255 | 43 | 12 | 98 | 103 | 62 |
| Total | 256 including opening matter and references | 245 | 64 | 522 | 547 | 349 |

The opening matter now occupies pages 1–10 and the references page is 256. The printed length includes the unverified continuation. For the integrated baseline, 320/320 inventoried obligations are linked to compiled declarations. For the continuation, 202/202 have source links and their verification is pending. Across the two ledgers, 320/522 (61.3%) have evidence from the existing build. This measures the recorded work, not the fraction of the full book proved. There is no independent review of the extension yet.

### Read and check the new chapters

Run these commands at the project root. Preview mode writes only to the local build directory. It does not update the graduate registry or the edition audit. It checks inventory links, reader destinations, print pagination, extracted PDF listings and the EPUB code blocks. The combined check file is built from the two source segments and ends with a dependency query for every declaration.

```sh
D=library/05-graduate/foundations/F9/draft
OUT=.lake/build/Forcing-preview
python3 "$D/print/build.py" --preview
java -jar "$EPUBCHECK_JAR" "$OUT/Forcing.epub"
lake build MathBooks.Forcing
lake env lean -Ddoc.verso=true "$D/proofs/Continuation.lean"
lake env lean -Ddoc.verso=true "$OUT/Check.lean"
```

The preview produced 256 pages and checked 1,456 reader anchors and 946 PDF links. The EPUB contains 694 checked local references. EPUBCheck 5.4.0 gave zero warnings and zero errors. Its 194 new declaration names are a static count. An initial Lean run found that reassignment had been restricted to small types. The continuation now quantifies over the universe of the entries and spells out transitivity for the value domain. A clean Lean run, dependency replay, review and Verso comparison of all 89 new sections remain necessary. The default CI checks the registered text and cannot certify the continuation.

### Dependency map and author review

- Sections 9.1–9.14 build assignments and an external forcing relation over T. Directedness combines witnesses for conjunction. Negation consumes a decision hit. An existential needs a hit on a localized witness set, while the converse uses one named witness.
- Sections 9.15–9.22 keep the formula and assignment fixed. Check that the schedule at a binder ranges over every inserted name. A global equivalence at a condition uses supply through each stronger condition.
- Sections 9.23–9.38 establish the intended simultaneous result by finite representatives. The decoder uses an arbitrary initial stack. The coverage argument uses a default index and encodings of the index and condition types. It never enumerates the whole assignment space.
- Sections 9.39–9.46 separate evaluation from forcing an alternative. Nonempty Boolean subsets exclude a spurious common lower bound. Keep the two singleton refinements and the parent distinct.
- Sections 10.1–10.13 test the transfer from ambient to restricted membership. Closure under children gives transitivity. A missing singleton defeats extensionality, the empty domain has no existential witness, and the family containing only the leaf fails pairing.
- Sections 10.14–10.23 require explicit construction closure. Pairing uses one selected label. The flattened union uses weakening in one direction and directedness in the other.
- Sections 10.24–10.28 use uniform truth to construct a subset for a fixed formula and assignment. The evaluated subset is available internally only under a separate closure hypothesis. No existence of a transitive model, preservation of all axioms or relative consistency follows at this stage.
- Sections 10.29–10.36 distinguish an external sequence of chosen names from a choice function inside the value domain. Fresh source and result indices avoid capturing free variables of the predicate. The counterexample changes the equality test by overwriting its free parameter.
- Sections 10.37–10.43 construct a relative power witness from trimmed names. The reverse implication uses the tested subset’s membership in the value domain. This is an external construction under an explicit closure assumption. No assertion identifies the result with the ambient power set.

Chapter 9 currently needs 46 pages, four beyond the [original budget](../../../../../curriculum/05-graduate/F9-forcing/STATUS.md). Allocate two fewer pages each to Chapters 1 and 2, which currently use nine and ten. Chapter 10 has used 43 pages. Allocate one additional page to it from Chapter 3, which currently uses ten of nineteen. The overall target remains 510. The [twelve review passes](../../../../../curriculum/05-graduate/F9-forcing/REVIEW.md) apply to the registered text. Repeat them for these additions before integration.

### Next obligation

Resolve all diagnostics in the continuation. Move its sections into the existing literate module once, move the pending ledger rows into the main ledger, include inductive types in the graduate declaration extractor and remove the temporary source boundary. Regenerate all formats, proof records, page allocations, registry and shelf entries. Verify the compiled Verso output and run the complete workflow on the final revision. Then continue with the remaining axiom obligations, starting at 10.44 with infinity and the distinction between representing each finite ordinal and collecting them into a single name. Rebalance the budget as the internal hierarchy develops. Keep the pull request in draft.
