# Rebuild the inline research drafts

The sources are Lean 4 modules with native Verso module documentation. Read each English proof or worked solution immediately above the complete Lean declaration. The renderer handles the subset of module markup used by these five books. It makes an additional HTML reading copy locally. This is separate from the public site build.

From the repository root, select the Lean version in `lean-toolchain` and install the three pinned Python packages. The print layout uses Lora, IBM Plex Sans and DejaVu TrueType fonts. Arrange their regular and bold files at the relative paths in [fonts.sha256](fonts.sha256). Set RESEARCH_FONTS to the containing directory if it differs from the default. The hashes identify the precise font versions used for this printing.

```sh
python -m pip install -r tools/research_inline/requirements.txt
manifest="$PWD/tools/research_inline/fonts.sha256"
(cd "${RESEARCH_FONTS:-/usr/share/fonts/truetype}" && sha256sum -c "$manifest")
for book in F22 F23 F24 F25 A12
do
  python tools/research_inline/build.py "$book" || exit 1
done
```

Run in a clean checkout. Edit only the corresponding manuscript under `MathBooks/Research/` before rebuilding. The build writes its matching curriculum copy, checks the actual module with warnings as errors, queries the dependencies of each named proof, and regenerates the three reading formats, proof ledger and edition manifest. Review any resulting changes to page and proof counts in the research index and the [batch register](../../curriculum/06-research/F22-A12-progress.md) before committing. No public catalog is deployed.

For **F22, Proof Mining**, the same command now delegates to the [edition-specific renderer and checks](../../curriculum/06-research/F22/README.md). Install XeLaTeX, its standard packages and DejaVu fonts for that volume. The remaining setup and audit notes describe the original inline editions.

## What is checked

Each marked claim must have an English argument followed by one named theorem in order. Local proof steps are listed under their parent declaration. The auditor accepts only the standard dependencies propext, Classical.choice and Quot.sound. The PDF check compares body text and code in chapter order after whitespace normalization, verifies page bounds, destinations and bookmarks, and measures actual length. The EPUB check parses XML, resolves file references, checks the spine and compares every paragraph and complete code block against the source. HTML blocks are checked in the same pass.

These checks are designed for this collection's markup. They cannot certify the interpretation of prose or find every unmarked mathematical claim. Those require editorial review. The five working editions meet their page goals. All five volumes remain working drafts. Review status is recorded per volume.

## F24 · Large-Scale Formalization

From the root of an LF checkout with Lean 4.36.0 on PATH and the fonts and Python packages above, run the following. Use Python 3.10 or later and set PYTHONUTF8=1 on Windows.

```sh
python tools/research_inline/build.py F24
cd curriculum/06-research/F24
epubcheck F24.epub
python trace.py > regenerated.tsv
diff -u references.tsv regenerated.tsv
```

EPUBCheck is a separate validation step. The renderer uses ReportLab and the book's own Verso paragraphs, Lean declarations and figure captions. Each figure is keyed by chapter in [f24_figures.json](f24_figures.json). The geometry in [diagrams.py](diagrams.py) is shared between print and SVG. Native Verso contains the textual descriptions. The Python build also compares the ordered text and code blocks across reading formats. The optional trace uses an additional inspection import in memory. The original proof audit runs without it.

The repository site is built with `python tools/build.py` from a full checkout. It adds the research sources temporarily via `tools/research_reader.py` for the native Verso build. For a separate small project, follow the [Lake lab](../../curriculum/06-research/F24/Lab/README.md).

## F25 · Tensor Categories

Use Python 3.10 or later, an LF checkout, and the Lean and font versions specified above. Set PYTHONUTF8=1 on Windows. The F25 build alone can be run from the repository root.

```sh
python tools/research_inline/build.py F25
epubcheck curriculum/06-research/F25/F25.epub
```

The second command is an independent EPUBCheck installation. The PDF uses a compact page size, four linked contents pages and running links back to the corresponding contents page. The EPUB embeds the print cover. [The figure definitions](tensor_figures.py) use the chapter number in the bold Figure label to draw the same geometry in PDF, HTML and EPUB. Native Verso displays the textual description in the module. Review captions together with diagrams when moving or renumbering chapters. The [site builder](../research_reader.py) reads the matching curriculum source and the research index.

## Research volumes with print profiles

For a volume with a file under `profiles/`, run `python tools/research_inline/build.py CODE` from the root with the dependencies described above. Replace CODE with the exact profile name without its extension. Use an LF checkout and Python 3.10 or newer. On Windows enable UTF-8 mode. Validate the resulting ebook separately with EPUBCheck.

Each profile records the print type sizes, cover geometry and labelled figures. The renderer checks the captions against the Verso source and paints the same lines in the PDF and digital editions. A companion outside the numbered curriculum supplies its title in the profile and has no assigned page target. The catalogue remains authoritative for numbered volumes.

## F23 · Univalent Foundations

To build this book alone, use Python 3.10 or later and the prerequisites above, with the repository's pinned Lean on PATH. In Windows PowerShell set `$env:PYTHONUTF8='1'` and use an LF checkout for consistent hashes.

```sh
python tools/research_inline/build.py F23
epubcheck curriculum/06-research/F23/F23.epub
```

EPUBCheck is a separate validation step. The book uses the shared renderer with several contents pages, a cover image taken from the print cover and seven diagrams. Each caption beginning with a bold Figure label identifies the chapter key in [f23_figures.py](f23_figures.py). Review the diagrams when changing a caption. The SVG and PDF drawings use the same nodes and arrows. The native Verso module carries the textual descriptions. The public site builds from the matching curriculum source through [research_reader.py](../research_reader.py).
