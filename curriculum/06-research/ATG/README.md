# ATG · Arithmetic Tensor Geometry

216 PDF pages · 37 chapters · 71 solved exercises · 19 figures

[PDF](ATG.pdf) · [EPUB](ATG.epub) · [Verso source](ATG.lean) · [Offline HTML](ATG.html)

An independent English companion to OpenAI’s [Arithmetic tensor geometry](https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026). ATG is a local identifier for this companion outside the numbered catalogue. The reader should know tensor products, determinants, singular values and basic field extensions.

Chapters 1–9 compute the cost of a shared index and explain why one cut need not serve every network. Chapters 10–17 derive the rank bound for two simultaneous errors. Chapters 18–26 use the preprint’s planar spectral estimate as an external theorem. Chapters 27–34 introduce field traces, places and interpolation. The concluding problems give an elementary sufficient condition for a sum of networks and test its limitations.

## Proof coverage

Lean 4.36.0 checks 144 named declarations. Each numbered result includes an English argument and a Lean statement specifying the checked claim. Some statements cover a finite model, a numerical implication or an intermediate step. The general theory also relies on mathematical arguments and cited results outside Lean. This working edition awaits independent review.

[Proof index](proofs.md) · [Lean dependencies](axioms.txt) · [Audit](audit.json) · [Hashes and page numbers](edition.json)

## Additional Lean 4 formalization

[Compile the book and supplement](Lean/README.md) · [Proofs](Lean/ATGLab/Formalization.lean) · [Example](Lean/ATGLab.lean) · [Axiom report](Lean/axioms.txt)

The supplement adds 20 public theorems beyond the 144 declarations in the Verso source. Run `lake build` in the Lean directory. The project uses only Lean 4.36.0 and its standard library.

Chapters 17 and 35–36 motivate a weighted comparison for arbitrary finite lists of cuts and summands. The proof derives an envelope from the actual list, bounds a nonuniform integrated gap, minimizes that gap and gives a finite cutoff and an eventual impossibility result for a fixed saving. The rank stability and presentation bounds are explicit hypotheses. The three-cut example passes the uniform inequality but fails the exact comparison.

## Rebuild

To build just this volume in native Verso, copy the [Verso project](Verso/) to an empty directory, then copy [ATG.lean](ATG.lean) into its new MathBooks/Research/ subdirectory. Run `lake build :literateHtml` from that project root. Open `.lake/build/literate-html/index.html`. The native site presents the textual descriptions of the figures.

For the illustrated editions, follow the [renderer guide](../../../tools/research_inline/README.md) and run `python tools/research_inline/build.py ATG` in the repository root. The canonical [module](../../../MathBooks/Research/ATG.lean) and the copy here are byte-identical.

## Contents

| Chapter | PDF page |
| --- | ---: |
| [Introduction](ATG.pdf#page=4) | 4 |
| [1. What is being shared?](ATG.pdf#page=9) | 9 |
| [2. What a local map is allowed to do](ATG.pdf#page=15) | 15 |
| [3. An identity matrix inside a tensor](ATG.pdf#page=21) | 21 |
| [4. The price of crossing a cut](ATG.pdf#page=27) | 27 |
| [5. Reading the geometry of a line](ATG.pdf#page=32) | 32 |
| [6. From a projection to half a perimeter](ATG.pdf#page=37) | 37 |
| [7. A planar lower bound from ranks](ATG.pdf#page=43) | 43 |
| [8. A sum of networks can change the best cut](ATG.pdf#page=49) | 49 |
| [9. Keeping the two errors separate](ATG.pdf#page=55) | 55 |
| [10. What each error can do alone](ATG.pdf#page=61) | 61 |
| [11. Find one accurate block](ATG.pdf#page=66) | 66 |
| [12. The kernel must be paid for](ATG.pdf#page=72) | 72 |
| [13. How much of a minor comes from divisible rows?](ATG.pdf#page=77) | 77 |
| [14. How large can the same minor be?](ATG.pdf#page=82) | 82 |
| [15. The cut estimate with two errors](ATG.pdf#page=88) | 88 |
| [16. Numerical certificates and a family near equality](ATG.pdf#page=94) | 94 |
| [17. Many copies and a uniform loss in bits](ATG.pdf#page=99) | 99 |
| [18. A price before taking logarithms](ATG.pdf#page=105) | 105 |
| [19. How the station set sets the scale](ATG.pdf#page=111) | 111 |
| [20. Moving a factor across the plane](ATG.pdf#page=116) | 116 |
| [21. Merging separate blocks](ATG.pdf#page=121) | 121 |
| [22. A supremum over compatible systems](ATG.pdf#page=126) | 126 |
| [23. Three full ranks and a cheap presentation](ATG.pdf#page=131) | 131 |
| [24. The planar theorem with two errors](ATG.pdf#page=136) | 136 |
| [25. The lower bound per copy](ATG.pdf#page=141) | 141 |
| [26. When precision stops improving](ATG.pdf#page=146) | 146 |
| [27. What the field trace does to a tensor](ATG.pdf#page=151) | 151 |
| [28. Places and one denominator for an array](ATG.pdf#page=157) | 157 |
| [29. A quadratic trace computed in both coordinates](ATG.pdf#page=163) | 163 |
| [30. A multiplier changes two error estimates](ATG.pdf#page=168) | 168 |
| [31. A uniform bound on a polynomial family](ATG.pdf#page=173) | 173 |
| [32. Changing the radix and keeping the denominator](ATG.pdf#page=178) | 178 |
| [33. A conditional obstruction from one trace per power](ATG.pdf#page=185) | 185 |
| [34. Reading the adelic transfer argument](ATG.pdf#page=190) | 190 |
| [35. One network that almost wins everywhere](ATG.pdf#page=198) | 198 |
| [36. A triangle as a research seminar](ATG.pdf#page=205) | 205 |
| [37. Reading guide and subject index](ATG.pdf#page=212) | 212 |

[Research catalogue](../README.md)
