# Rebuild the inline research drafts

For **F22, Proof Mining**, the same command now delegates to the [edition-specific renderer and checks](../../curriculum/06-research/F22/README.md). Install XeLaTeX, its standard packages and DejaVu fonts for that volume. The remaining setup and audit notes describe the original inline editions.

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

## What is checked

Each marked claim must have an English argument followed by one named theorem in order. Local proof steps are listed under their parent declaration. The auditor accepts only the standard dependencies propext, Classical.choice and Quot.sound. The PDF check compares body text and code in chapter order after whitespace normalization, verifies page bounds, destinations and bookmarks, and measures actual length. The EPUB check parses XML, resolves file references, checks the spine and compares every paragraph and complete code block against the source. HTML blocks are checked in the same pass.

These checks are designed for this collection's markup. They cannot certify the interpretation of prose or find every unmarked mathematical claim. Those require editorial review. The four original short drafts remain below their target lengths. Do not release them from this build.
