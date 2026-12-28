# F16 · Large Cardinals and Inner Models

**English working draft · 450 of 450 PDF pages · 84 chapters · 166 solved exercises · 639 Lean theorems**

[PDF](print/F16.pdf) · [EPUB 3](F16.epub) · [Offline HTML](F16.html) · [Lean 4 with Verso](proofs/F16.lean) · [Proof index](proof-index.md) · [Practice index](practice.md) · [Axiom audit](proofs/audit.json) · [Build record](edition.json) · [Series status](progress.md)

Why would a rule about intersections prevent every set from being constructible? The opening chapters follow the identity function from a color test to the first ordinal moved by an elementary embedding. Chapter 14 answers the question with Scott's theorem. Chapters 15–21 investigate what can be recovered by changing the index set, combining two measures and reflecting stationary sets. Chapters 22–24 return to the inner model and explain how it can contain every subset of κ while omitting the normal measure used to construct it.

The next four parts follow fine measures, iteration maps, ideal quotients and partition relations. The closing chapters build a directed system from finite supports, compare the collapses of elementary hulls and use a game to study precipitousness.

## Reading the draft

The seven parts in the PDF contents link directly to one another. Each chapter can be opened from its part. The EPUB presents all proofs inline, and the HTML version lets you expand the code for each argument.

| Pages | Mathematical thread |
| --- | --- |
| 9–12 | The question, notation and reading paths |
| 13–33 | Complete ultrafilters, strong limits and pair colorings |
| 34–52 | Ultrapowers, descending sequences and Łoś's theorem |
| 53–74 | Bounded absoluteness, collapse and constructibility |
| 75–89 | Class ultrapowers, the critical point and Scott's theorem |
| 90–102 | Normalization, pushforwards and comparison maps |
| 103–114 | Ordered products, transposition and iteration |
| 115–132 | Stationary sets and reflection |
| 133–150 | Agreement through the next rank and the Mitchell relation |
| 151–218 | Fine measures, compactness and supercompactness |
| 219–276 | Direct limits, elementary maps and a counterexample to external iteration |
| 277–343 | Ideals, forcing and generic ultrapowers |
| 344–385 | Ineffability, partition relations, indiscernibility and elementary shifts |
| 386–405 | Coherent measures on finite supports and comparison maps |
| 406–427 | Countable elementary hulls and their transitive collapses |
| 428–446 | Ideal games, strategy trees and tactics |
| 447–450 | Reading notes, further references and scope of verification |

## Proof coverage

The [argument index](proof-index.md) links 352 numbered items, including 166 exercises, to the corresponding English statements and Lean declarations. It flags at least 39 partial formalizations. Each [compiled declaration](../../../../../curriculum/06-research/F16/proofs.md) has a source location, a PDF page and an EPUB chapter. A declaration can prove one step in a larger argument. The proof count therefore does not measure coverage of the prose.

## Scope of verification

The authoritative text and code are in [one module](proofs/F16.lean). Lean checks the type-level proofs, including formula semantics for equality and one binary relation, the full induction for Łoś's theorem in that language, normalization of countably complete free ultrafilters, the product isomorphism and the stationary reflection argument with explicit hypotheses. The English proofs explain how to specialize these results.

The existence of the proper-class collapse, construction of L in ZFC, and application of the least-measurable formula to the universe are set-theoretic arguments in prose. The conditional theorems in the Scott namespace isolate specific logical steps. In Chapter 24 the recursion and the impossibility of representing every decision by initial segments are checked in Lean. The identification of traces with subsets of κ after the collapse is proved in English. No existence of large cardinals is postulated by the Lean source. The later parts verify type-level constructions with explicit hypotheses. In particular the existence of generic extensions, some ordinal arguments about clubs, and the interpretation of an elementary map of the universe still need formal justification. The PDF has reached the requested length. This edition remains under mathematical review.

## Rebuild from this directory

Use Lean 4.36.0 as pinned in [lean-toolchain](lean-toolchain), Python 3.12 and the dependencies in [requirements.txt](requirements.txt). The Lean development imports Std only. Place the static Lora and IBM Plex Sans fonts in the indicated subdirectories alongside DejaVu Sans, DejaVu Sans Mono and DejaVu Math TeX Gyre. The [font manifest](fonts.sha256) gives exact relative filenames and checksums. The default root is /usr/share/fonts/truetype. Set F16_FONTS to use another root.

~~~sh
python -m pip install -r requirements.txt
manifest="$PWD/fonts.sha256"
(cd "${F16_FONTS:-/usr/share/fonts/truetype}" && sha256sum -c "$manifest")
python build.py
~~~

For a proof-only check, run `python audit.py`. The build compiles the module with Verso enabled and warnings treated as errors. It queries the axioms of every theorem and checks that all dependencies are among propext, Classical.choice and Quot.sound. It derives the PDF, EPUB and offline HTML from the module. The print check compares the extracted chapter text and listings after removing whitespace, checks bounding boxes and validates the outline and internal destinations. The digital checks cover the ZIP structure, XML, spine, navigation and exact prose and code blocks. These structural checks do not substitute for device testing or EPUBCheck.

The [practice index](practice.md) maps every exercise to its page, solution and related checked declarations. [edition.json](edition.json) stores the page map and file hashes. To refresh the [catalog copy](../../../../../curriculum/06-research/F16/), run `python tools/research_editions.py F16` from the repository root after regenerating the draft. The copy step checks the source and artifact hashes. The repository-wide workflow and the local draft checks are separate. This draft has no entry in the published module list.

The topic code, title, prerequisite and target follow the [curriculum attribution](../../../../ATTRIBUTION.md).
