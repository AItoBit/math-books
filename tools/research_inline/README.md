# Rebuild the inline research drafts

The sources are Lean 4 modules with native Verso module documentation. Read each English proof or worked solution immediately above the complete Lean declaration. The renderer handles the subset of module markup used by these books. It makes an additional HTML reading copy locally. This is separate from the public site build.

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

## What is checked

Each marked claim must have an English argument followed by one named theorem in order. Local proof steps are listed under their parent declaration. The auditor accepts only the standard dependencies propext, Classical.choice and Quot.sound. The PDF check compares body text and code in chapter order after whitespace normalization, verifies page bounds, destinations and bookmarks, and measures actual length. The EPUB check parses XML, resolves file references, checks the spine and compares every paragraph and complete code block against the source. HTML blocks are checked in the same pass.

These checks are designed for this collection's markup. They cannot certify the interpretation of prose or find every unmarked mathematical claim. Those require editorial review. F23 reaches its 400-page target. All five remain working editions. Do not release them from this build.

## F23 · Univalent Foundations

To build this book alone, use Python 3.10 or later and the prerequisites above, with the repository's pinned Lean on PATH. In Windows PowerShell set `$env:PYTHONUTF8='1'` and use an LF checkout for consistent hashes.

```sh
python tools/research_inline/build.py F23
epubcheck curriculum/06-research/F23/F23.epub
```

EPUBCheck is a separate validation step. The book uses the shared renderer with several contents pages, a cover image taken from the print cover and seven diagrams. Each caption beginning with a bold Figure label identifies the chapter key in [diagrams.py](diagrams.py). Review the diagrams when changing a caption. The SVG and PDF drawings use the same nodes and arrows. The native Verso module carries the textual descriptions. The public site builds from the matching curriculum source through [research_reader.py](../research_reader.py).
