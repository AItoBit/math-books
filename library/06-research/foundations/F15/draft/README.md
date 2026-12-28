# F15 · History of Modern Mathematics

[English EPUB](F15.epub) · [Verso laboratories](../../../../../MathBooks/Research/F15.lean) · [English PDF](print/F15.pdf) · [Lean 4](proofs/History.lean) · [Axiom report](proofs/axioms.txt) · [Research plan](../../../../../curriculum/06-research/volumes.csv)

This 400-page historical sourcebook includes 33 paired readings and laboratories, 34 proved declarations, eight closing essays and a linked index. This is a working edition. Its scope is the history of ideas in the selected texts. It does not claim global coverage or formal verification of historical attributions.

Begin on page 2. Pages 3 and 4 link each reading and its laboratory. The green questions, exercises and closing essays are editorial. Pages 5 and 391–392 identify authors, translators, editions, omissions and references.

## Reproduce

Run from this draft with Lean 4.36.0, Python 3 with PyMuPDF, XeLaTeX and the Latin Modern and DejaVu Sans Mono fonts. This edition used XeTeX from TeX Live 2025 on Debian. Different fonts and TeX versions can change the page breaks.

~~~sh
lean -DwarningAsError=true proofs/History.lean
python print/build.py
~~~

The build derives the listings directly from the Lean source. Run cover.py with ReportLab to redraw the cover. The index is a selective concordance of the first 390 pages. Run make_index.py on a new content.pdf and check the page map after reflow.

## Digital edition

Run `python digital.py` from this directory with Pandoc 3, pdftoppm, Python 3 with lxml and Lean 4.36.0. The script prepares F15.epub and HistoryVerso.lean. The latter is the source checked into MathBooks/Research/F15.lean. These laboratories contain the same declarations as proofs/History.lean. Compile them as alternative presentations, since both define the same names.

The EPUB places each worked laboratory immediately after its reading, includes the eight essays, references and editorial notes, and uses reflowable MathML. Its contents replace the printed page index. The family diagram is transcribed in words. The digital build checks chapter links, compiles all 34 declarations with Verso enabled, and compares every displayed code block with the actual Lean proof.

## Historical sources

The selections below reproduce public-domain works. Historical opinions and terminology remain in the text. Typesetting, section divisions and some transcription errors have been edited. The Git blob IDs identify the digital transcriptions.

- [Florian Cajori, A History of Mathematics](https://github.com/GITenberg/A-History-of-Mathematics_31061/blob/master/31061-t/31061-t.tex), a837d6c21387ea8ce2112007eaf5aead81f5beeb. Figures 212a and 224a come from the accompanying images folder.
- [David Eugene Smith, History of Modern Mathematics](https://github.com/GITenberg/History-of-Modern-Mathematics-Mathematical-Monographs-No-1_8746/blob/master/8746-t.tex), 078450660fa860368223c7ff581046742e76a910.
- [Henri Poincaré, The Foundations of Science](https://github.com/GITenberg/The-Foundations-of-Science--Science-and-Hypothesis-The-Value-of-Science-Science-and-Method_39713/blob/master/39713-8.txt), translated by George Bruce Halsted, 8fa8f29726394a34281d1b1f2789c381a6bdd890.
- [David Hilbert, Mathematical Problems](https://github.com/GITenberg/Mathematical-Problems-b-Lecture-delivered-before-the-International-Congress-of-Mathematicians__71655/blob/master/71655-h/71655-h.htm), translated by Mary Winston Newson, 175d133ef6162603196cdfd37e5cfe4a79a69e3c.

The topic code, title and budget follow the [curriculum attribution](../../../../ATTRIBUTION.md).
