# N37 · Pointwise Convergence and Time-Frequency Analysis

[PDF](N37.pdf) · [EPUB](N37.epub) · [Verso source](N37.lean) · [HTML](N37.html) · [Proof index](proofs.md)

English research study draft with 36 chapters and 50 checked declarations in the source; the existing PDF remains 19 pages until the publisher regenerates it. The catalogue target is 400 pages, so this remains an incomplete draft rather than a complete book. The new Chapter 36 adds a window-superposition norm bound. The study covers translations of both signal and window, modulation, limits, a two-point example of alternating frequencies, uniform finite-cycle STFT bounds for individual and superposed signals, and the zero-signal and zero-window boundary identities. Infinite Fourier series and estimates uniform in scale remain open.

## Rebuild

With the pinned Lean toolchain, Python 3, Pandoc, WeasyPrint and Poppler installed, run `lake exe cache get`, then `lake env python3 curriculum/06-research/N37/publish.py` from the repository root. The script checks the source and its axiom dependencies and regenerates the reading formats and checksums. The canonical manuscript is `MathBooks/Research/N37.lean`.
