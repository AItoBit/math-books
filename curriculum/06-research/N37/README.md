# N37 · Pointwise Convergence and Time-Frequency Analysis

[PDF](N37.pdf) · [EPUB](N37.epub) · [Verso source](N37.lean) · [HTML](N37.html) · [Proof index](proofs.md)

This English study draft contains 41 chapters, [55 checked declarations](axioms.txt) and 21 of the 400 planned PDF pages. It covers finite cyclic signals, translation and modulation, Fourier coefficients, pointwise limits and the short-time Fourier transform (STFT). Infinite Fourier series and estimates uniform in scale remain open.

[Chapter 37](N37.lean#L913) shows that multiplying the signal by a complex gain multiplies the magnitude of each STFT coefficient by the gain's absolute value. [Chapter 38](N37.lean#L933) applies the finite-cycle bound from Chapter 31 to the original coefficient. Multiplication by the nonnegative gain magnitude preserves the inequality, including when the gain is zero.

[Chapter 41](N37.lean#L1000) extends the finite-cycle estimate to a sum of three signals, using the existing two-signal bound and the triangle inequality. This is a checked finite-superposition increment; scale-uniform and infinite-series results remain open.

## Rebuild and publication audit

With the pinned Lean toolchain, Python 3, Pandoc, WeasyPrint and Poppler installed, run `lake exe cache get`, then `lake env python3 curriculum/06-research/N37/publish.py` from the repository root. The script checks the source and its axiom dependencies and regenerates the reading formats and checksums. The canonical manuscript is `MathBooks/Research/N37.lean`.
