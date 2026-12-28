# F16 · Large Cardinals and Inner Models

**English working draft · 118 of 450 PDF pages · 21 chapters · 40 solved exercises · 154 Lean theorems**

[PDF](print/F16.pdf) · [EPUB 3](F16.epub) · [Offline HTML](F16.html) · [Lean 4 with Verso](proofs/F16.lean) · [Practice index](practice.md) · [Axiom audit](proofs/audit.json) · [Build record](edition.json) · [Series status](progress.md)

Why would a rule about intersections prevent every set from being constructible? The opening chapters follow the identity function from a color test to the first ordinal moved by an elementary embedding. Chapter 14 answers the question with Scott's theorem. The next seven chapters investigate what can be recovered by changing the index set, combining two measures and reflecting stationary sets.

## Reading the draft

| PDF | Mathematical thread |
| --- | --- |
| 3–5 | The question, prerequisites and Lean notation |
| 6–25 | Complete ultrafilters, small covers, strong limits, diagonal intersections and pair colorings |
| 26–43 | Ultrapowers, the first new point, descending sequences and Łoś's theorem |
| 44–65 | Bounded absoluteness, collapse, definitions with parameters and the hierarchy L |
| 66–77 | Set-like class ultrapowers, the critical point and Scott's theorem |
| 78–89 | Normalization, pushforwards and elementary comparison maps |
| 90–100 | Ordered products, noncommuting votes and external iteration |
| 101–116 | Clubs, regularity of initial segments, inaccessibles and stationary reflection |
| 117–118 | Further reading and the extent of the formalization |

The curriculum lists F9 (Forcing) as the prerequisite. These chapters introduce the tools they use from classical set theory. They require familiarity with mathematical proofs and elementary logic. The HTML edition lets readers unfold each Lean block independently.

## Scope of verification

The authoritative text and code are in [one module](proofs/F16.lean). Lean checks the type-level proofs, including formula semantics for equality and one binary relation, the full induction for Łoś's theorem in that language, normalization of countably complete free ultrafilters, the product isomorphism and the stationary reflection argument with explicit hypotheses. The English proofs explain how to specialize these results.

The existence of the proper-class collapse, construction of L in ZFC, and application of the least-measurable formula to the universe are set-theoretic arguments in prose. The conditional theorems in the Scott namespace isolate specific logical steps. No existence of large cardinals is postulated by the Lean source. This is a developing first part. Further work on the hierarchy of large cardinals, inner models with measures, internal iterations, comparison and fine structure remains before release.

## Rebuild from this directory

Use Lean 4.36.0 as pinned in [lean-toolchain](lean-toolchain), Python 3.12 and the dependencies in [requirements.txt](requirements.txt). The Lean development imports Std only. Place the static Lora and IBM Plex Sans fonts in the indicated subdirectories alongside DejaVu Sans, DejaVu Sans Mono and DejaVu Math TeX Gyre. The [font manifest](fonts.sha256) gives exact relative filenames and checksums. The default root is /usr/share/fonts/truetype. Set F16_FONTS to use another root.

~~~sh
python -m pip install -r requirements.txt
manifest="$PWD/fonts.sha256"
(cd "${F16_FONTS:-/usr/share/fonts/truetype}" && sha256sum -c "$manifest")
python build.py
~~~

For a proof-only check, run `python audit.py`. The build compiles the module with Verso enabled and warnings treated as errors. It queries the axioms of every theorem and checks that all dependencies are among propext, Classical.choice and Quot.sound. It derives the PDF, EPUB and offline HTML from the module. The print check compares the extracted chapter text and listings after removing whitespace, checks bounding boxes and validates the outline and internal destinations. The digital checks cover the ZIP structure, XML, spine, navigation and exact prose and code blocks. These structural checks do not substitute for device testing or EPUBCheck.

The [practice index](practice.md) maps every exercise to its page, solution and related checked declarations. [edition.json](edition.json) stores the page map and file hashes. The repository-wide workflow and the local draft checks are separate. This draft has no entry in the published module list.

The topic code, title, prerequisite and target follow the [curriculum attribution](../../../../ATTRIBUTION.md).
