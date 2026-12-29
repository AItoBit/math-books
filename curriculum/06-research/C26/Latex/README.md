# C26 · Rebuilding the XeLaTeX manuscript

The checked-in [C26.tex](C26.tex) is the generated manuscript. The export turns the canonical Verso manuscript into selectable XeLaTeX text, Lean code, vector drawings, links and bookmarks. It uses the measured line breaks of the illustrated edition so proof references retain their page numbers. The figures use picture commands. The export does not insert existing PDF pages.

Use Python 3.10 or newer and the pinned renderer dependencies and font hashes from tools/research_inline. Set RESEARCH_FONTS to the complete font directory. The export verifies these files and copies only the seven required fonts into the chosen build directory. Tectonic 0.17.0 was used for validation. Its first run may need to download TeX packages.

From the repository root, with the illustrated C26 edition already built, run these commands.

```sh
python curriculum/06-research/C26/Latex/export.py build/c26-tex
tectonic build/c26-tex/C26.tex
python curriculum/06-research/C26/Latex/compare.py curriculum/06-research/C26/C26.pdf build/c26-tex/C26.pdf
```

In the standalone release, run the following from the extracted book directory. The supplied C26.tex is the generated manuscript. Regenerating it in a fresh folder also stages the fonts locally.

```sh
python Latex/export.py build/c26-tex --tools Source/tools/research_inline
tectonic build/c26-tex/C26.tex
python Latex/compare.py C26.pdf build/c26-tex/C26.pdf
```

The comparison checks every page after Unicode NFC and whitespace normalization. It verifies the complete outline, internal destinations, external URLs and the bounds of link rectangles. A clean comparison still allows small glyph-shaping differences between engines. To change prose, theorems or figures, edit the canonical sources and regenerate the print and XeLaTeX editions together.
