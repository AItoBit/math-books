# C28 · Scientific Machine Learning

**From physical residuals to learned operators**

Research mathematics · English working edition · 400 PDF pages · 20 chapters · 180 Lean proofs

[PDF](C28.pdf) · [EPUB 3](C28.epub) · [Offline HTML](C28.html) · [Verso and Lean 4](C28.lean) · [Proof index](proofs.md)

A small equation residual is useful only if the measurements capture the quantity of interest. A model can fit every sensor and miss an entire mode. What can a learned correction guarantee about a particular scientific prediction?

Chapters 1–5 derive a residual certificate for a discrete elliptic equation. Chapters 6–10 study learned updates and inverse problems. Chapters 11–15 follow a field through a sampled operator. Chapters 16–20 track dynamical and output errors. For a seminar on identifiability start with Chapters 1, 9, 11, 15 and 20. The proof finder starts on page 391.

Prerequisite reading is [C10 · Numerical PDE](../../../library/05-graduate/computation-and-applications/C10/) and [C12 · Mathematics of Machine Learning](../../../library/05-graduate/computation-and-applications/C12/). The four contents pages start on page 5. Each chapter has a research introduction with links to primary literature. Each numbered result puts the mathematical argument immediately before its Lean proof. Try the last problem of each chapter before reading its solution. The HTML and reflowable EPUB editions use native MathML.

## What the checks establish

All 160 numbered theorem proofs and 20 worked exercise solutions have named Lean declarations. The [index](proofs.md) links the print pages and source locations. The [machine-readable registry](proofs.json) also gives the earlier theorem names referenced in each block. Compare the [elaborated statements](checks.txt) with the assumptions in the accompanying mathematical text. The [axiom report](axioms.txt) records the transitive dependencies of every result.

The book studies finite models and conditional estimates. Research context, suggested investigations and results attributed to external papers are outside this proof inventory. Lean checks the formal propositions. Agreement between prose and formal propositions requires mathematical review.

[Module](../../../MathBooks/Research/C28.lean) · [Lean queries](Audit.lean) · [Edition hashes](edition.json) · [EPUBCheck report](epubcheck.txt)

## Rebuild

Use the project pins in `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`. The master text is `MathBooks/Research/C28.lean`. It uses Lean’s Verso documentation mode. Edit the prose and the proofs there, then copy the file byte for byte into this directory as `C28.lean`. When adding a result, also add the corresponding `#check` and `#print axioms` commands to `Audit.lean` in book order.

Run these commands from the repository or extracted project root with the pinned dependencies available.

```sh
lake exe cache get Mathlib.LinearAlgebra.Matrix.Trace Mathlib.Tactic.Ring Mathlib.Tactic.Linarith Mathlib.Basic.Real.Basic Mathlib.Tactic.FieldSimp Mathlib.Tactic.NormNum Mathlib.Tactic.FinCases Mathlib.Tactic.GCongr Mathlib.Algebra.BigOperators.Field
python -m pip install playwright pymupdf
npm install --no-save katex@0.16.22
python curriculum/06-research/C28/book.py
python curriculum/06-research/C28/audit.py
```

The renderer uses Python 3.12, Node, KaTeX and Chrome. Print layout was checked on Windows with Georgia, Cambria Math, Segoe UI and Consolas. Different fonts may change the layout. For HTML and EPUB alone use `book.py --web-only`. Set `KATEX_JS` to the absolute path of a local CommonJS file to select a separate KaTeX installation.

The audit compiles just this book, imports its compiled module and runs every query. It then checks the editions, counts proofs and generates the reports. The `--reports-only` option reuses existing Lean output and skips compilation. Run EPUBCheck separately after rebuilding the EPUB. The distributed validation report uses EPUBCheck 5.2.1.

## Chapters

| Chapter | Opening page | Solved exercise |
| --- | ---: | ---: |
| 1. What a residual can identify | [11](C28.pdf#page=11) | [28](C28.pdf#page=28) |
| 2. Building the boundary into the trial field | [30](C28.pdf#page=30) | [47](C28.pdf#page=47) |
| 3. Learning a stencil under moment constraints | [49](C28.pdf#page=49) | [66](C28.pdf#page=66) |
| 4. Moving derivatives between trial and test fields | [68](C28.pdf#page=68) | [85](C28.pdf#page=85) |
| 5. A certificate for a discrete elliptic equation | [87](C28.pdf#page=87) | [104](C28.pdf#page=104) |
| 6. Learning fluxes that conserve mass | [106](C28.pdf#page=106) | [123](C28.pdf#page=123) |
| 7. A learned update with controlled dissipation | [125](C28.pdf#page=125) | [142](C28.pdf#page=142) |
| 8. Guarding a learned correction | [144](C28.pdf#page=144) | [161](C28.pdf#page=161) |
| 9. Identifying a spatial conductivity | [163](C28.pdf#page=163) | [180](C28.pdf#page=180) |
| 10. Regularizing the learned inverse | [182](C28.pdf#page=182) | [199](C28.pdf#page=199) |
| 11. Information before approximation | [201](C28.pdf#page=201) | [218](C28.pdf#page=218) |
| 12. Separating inputs from queries | [220](C28.pdf#page=220) | [237](C28.pdf#page=237) |
| 13. When quadrature is part of the network | [239](C28.pdf#page=239) | [256](C28.pdf#page=256) |
| 14. Latent spaces with a physical metric | [258](C28.pdf#page=258) | [275](C28.pdf#page=275) |
| 15. Spectral filters and unresolved modes | [277](C28.pdf#page=277) | [294](C28.pdf#page=294) |
| 16. Learning a geometric time step | [296](C28.pdf#page=296) | [313](C28.pdf#page=313) |
| 17. How local errors travel | [315](C28.pdf#page=315) | [332](C28.pdf#page=332) |
| 18. Learning an entire time family | [334](C28.pdf#page=334) | [351](C28.pdf#page=351) |
| 19. Combining simulators of different fidelities | [353](C28.pdf#page=353) | [370](C28.pdf#page=370) |
| 20. Which residuals matter to a scientific output? | [372](C28.pdf#page=372) | [389](C28.pdf#page=389) |
