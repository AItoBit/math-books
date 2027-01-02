# Forcing · Authoring record

[Working edition](../../../../../curriculum/05-graduate/F9-forcing/) · [Literate manuscript](../../../../../MathBooks/Forcing.lean) · [Axiom checks](proofs/Audit.lean)

The authoritative English chapters and Lean proofs are together in the literate module. Edit that file once. The declaration map in the edition records the exact section, page and axiom dependencies for each entry. The current sixteen chapters include 205 problems with hints and complete solutions.

## Reproduce the draft

Run from the root with Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and Verso `6674cf83c82a2c260bf5827d44e58f26568f7cbe` from `lake-manifest.json`. The 16.264 continuation was rendered offline with XeTeX 0.999996 from TeX Live 2025, DejaVu fonts, Pandoc 3.1.11.1 and validated with EPUBCheck 5.3.0. The edition workflow uses pypdf 6.5.0. Set `EPUBCHECK_JAR` to the validator jar.

```sh
lake exe cache get Mathlib.Basic.Countable.Basic Mathlib.Order.Ideal Mathlib.Data.W.Basic Mathlib.SetTheory.ZFC.Basic
lake build MathBooks.Forcing
lake env lean library/05-graduate/foundations/F9/draft/proofs/Audit.lean
python3 library/05-graduate/foundations/F9/draft/print/build.py --tex-engine xelatex
python3 library/05-graduate/foundations/F9/draft/print/build.py --check
java -jar "$EPUBCHECK_JAR" --failonwarnings curriculum/05-graduate/F9-forcing/Forcing.epub
lake build :literateHtml
python3 tools/book_folders.py --check
python3 tools/test_curriculum.py
python3 tools/build.py
```

The `--check` command reads the committed files without rebuilding them. It compares all three sets of listings and the search index against the source, checks file hashes and follows the print and reader targets. The normal build replays Lean. The site build independently checks native Verso.

Keep [the obligation ledger](obligations.tsv) in sync with each section, including unnumbered examples. The Python draft generator compiles the module, audits axioms, typesets the chapters and compares the EPUB listings to the source. Check the print proofs visually and run EPUBCheck before committing. Keep the edition status and page count in sync in the graduate registry. The site build stages the reader, PDFs, EPUBs, Lean source and the actual Verso output.

## Continue here

Chapters 1–16 and the accompanying guides span 510 pages with 2068 inventoried tasks, 1128 theorem declarations and 474 other declarations. Section 8.31 establishes atomic truth. Section 9.14 gives truth for a prepared filter. Section 9.19 constructs the required supply for an externally indexed range with encodable indices and conditions. Section 9.22 applies density closure to obtain the fixed-condition criterion.

Sections 9.23–9.38 prove locality at free indices, give a finite encoding and obtain a simultaneous supply of filters for all formulas and admissible assignments over an externally indexed closed collection with encodable index and condition types and a default index. Sections 9.39–9.46 prove the forcing laws for derived connectives and exhibit a forced disjunction with neither disjunct forced.

Sections 10.1–10.28 transfer extensionality, the empty set, foundation, pairing and union with separate hypotheses. They also calculate a separation instance with a fixed variable and parameters. Sections 10.29–10.58 transfer separation with parameters, relative power sets and infinity under explicit closure hypotheses. Sections 10.59–10.69 construct the image of a partial function by choosing one name at each eligible position and derive the Replacement scheme under output closure. Sections 10.23a–f characterize filters by testing the union law. Sections 10.70–10.89 cover collection, an example with multiple outputs and the forcing criterion for Replacement. Sections 10.90–10.110 construct the search name for a transversal and transfer the disjoint-family form of Choice under explicit closure conditions. Chapter 11 transfers the dense-set construction from lists to finite partial functions and compares the two evaluated real names. Chapter 12 develops the countable chain condition and obtains a uniform cover for admitted check values of a sequence of names. Chapter 13 obtains simultaneous decisions and derives a countable table of digit readings from closure and the chain condition. Chapter 14 factors product filters and names and proves existence for a restricted iteration with increasing availability. Chapter 15 constructs the regular open algebra and interprets the forcing clauses as Boolean operations. Chapter 16 proves soundness, gives two incompatible readings over a small theory, and derives a conditional consistency transfer. One application uses all names over orders with dense atoms, obtains a reading of the combined theory in the ambient universe and rules out any small enumeration of all names. The study guide and both indexes follow the last declaration in the literate module. Sections 16.26a–16.26x test the dependence on the enumeration. Compare the cut and output constructions with the power and search constructions. In the first-hit argument, finite control of a fixed search is equivalent to finiteness of the set of branching blocks under the stated separation, truth and closure assumptions. Sections 16.35–16.42 characterize single-value omission in overlapping families using finite probe lists. Sections 16.43–16.47 give an exact stability criterion for overlapping families and qualify individual-pair avoidance by the availability of the companion. Sections 16.48–16.50 identify every output of the search over all distinct pairs of an injective sequence and verify stability at every prefix. Sections 16.51–16.56 construct the roster for local closure and transfer the three sentences. Sections 16.57–16.62 construct the enlargement for the initial requests and verify the quantified cut example. Sections 16.63–16.71 prove signed forcing transfer and a single roster with exact closure under quantifier-free cuts. Sections 16.72–16.80 characterize witness reflection and prove exact quantified cut closure for one roster. Sections 16.81–16.93 obtain Separation and Replacement on a single reflected roster. Sections 16.94–16.103 derive Choice via an earlier search list, keep Pairing, Union, and Infinity on the same roster, and obtain a transitive reading of the resulting fragment. The integrated [relative power block](chapters/relative-power.md) studies subset coverage and finite input witnesses. The integrated [inductive block](chapters/infinite-relative-power.md) treats the corresponding countable-domain obstruction and the remaining conditions.

See the [dependency map](../../../../../curriculum/05-graduate/F9-forcing/STATUS.md) and [author review](../../../../../curriculum/05-graduate/F9-forcing/REVIEW.md). Keep the edition in draft until its full mathematics, external review, formats and site are ready.

The [integrated obstruction](chapters/reflected-power-obstruction.md) studies the original roster at a filter meeting every dense set. The [integrated finite-input classification](chapters/reflected-power-finiteness.md) extends the test to arbitrary inputs in the original roster. The [integrated independence conclusion](chapters/roster-power-independence.md) compares the positive and negative readings of one base fragment.

## Catalogue scope

The graduate registry has one F9 entry, and the 510-page working edition uses the existing `books/Forcing/` and `MathBooks/Forcing/` paths. The attributed 2026 study text is preserved at `editions/2026/F9/`. Its archive, licensing and scope are independent of this edition’s ledger. Check any previously served study links against the release deployment.

Sections 16.160–16.161 show that any reindexing of the reflected roster with the same range still fails a specific coded closure test at an accepted collector. Sections 16.162–16.166 construct a small well-founded collapse, test it on two finite relations, and transport arbitrary formulas and theory truth to its transitive range. See the [block record](chapters/closure-and-collapse.md) and [next source construction](chapters/countable-source-reading.md).

Sections 16.167–16.175 build a witness hull, recover a countable transitive reading by collapse, and apply it to the displayed theory. Sections 16.176–16.183 construct a child-closed name roster and describe its exact value domain. Over the ordinary natural-number order, every condition forces exactly what that domain satisfies. The examples distinguish this semantic result from literal closure under the power-name constructor.

The [pair and source obstruction](chapters/forcing-theory-and-closures.md) is integrated. The [literal Power and Cut block](chapters/power-name-templates.md) is integrated. The [simultaneous pair and union block](chapters/pair-union-roster.md) is integrated. The [reserved search and output witness block](chapters/reserved-search-roster.md) is integrated. The [ordinal seed construction](chapters/ordinal-seed-roster.md) is integrated. The [countable support closure block](chapters/supported-name-closure.md) is integrated. The [representative support block](chapters/representative-support.md) is integrated. Continue with the [first-range order block](chapters/first-range-order.md). The final edition still needs the two general obligations in Section 16.27, independent review, and the full publication checks.
