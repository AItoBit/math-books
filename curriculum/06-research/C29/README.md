# C29 · Theory of Deep Learning

**Representation, training and generalization**

Research mathematics · English working edition · 450 PDF pages · 40 chapters · 200 Lean proofs

[PDF](C29.pdf) · [EPUB 3](C29.epub) · [Offline HTML](C29.html) · [Verso and Lean 4](C29.lean) · [Proof index](proofs.md)

How many hidden units does a shallow network need to reproduce repeated folds? Which interpolant does a gradient update select? Can a compressed predictor retain a guarantee when its deployment distribution shifts? Finally, what can a sequence model learn using only its context?

Read Chapters 1–10 for constructive representation and depth separation, 11–20 for training dynamics, 21–30 for finite-sample learning theory and 31–40 for attention and recurrent memory. For a shorter route, trace one question about fitting data through Chapters 3, 15, 26, 30 and 40.

Prerequisite reading is [C12 · Mathematics of Machine Learning](../../../library/05-graduate/computation-and-applications/C12/). The four contents pages start on page 5. Each chapter has a research introduction with links to primary literature. Each numbered result puts the mathematical argument immediately before its Lean proof. Try the last problem of each chapter before reading its solution. The HTML and reflowable EPUB editions use native MathML.

## What the checks establish

All 160 numbered theorem proofs and 40 worked exercise solutions have named Lean declarations. The [index](proofs.md) links the print pages and source locations. The [machine-readable registry](proofs.json) also gives the earlier theorem names referenced in each block. Compare the [elaborated statements](checks.txt) with the assumptions in the accompanying mathematical text. The [axiom report](axioms.txt) records the transitive dependencies of every result.

The book studies finite models and conditional estimates. Research context, suggested investigations and results attributed to external papers are outside this proof inventory. Lean checks the formal propositions. Agreement between prose and formal propositions requires mathematical review.

[Module](../../../MathBooks/Research/C29.lean) · [Lean queries](Audit.lean) · [Edition hashes](edition.json) · [EPUBCheck report](epubcheck.txt)

## Rebuild

Use the project pins in `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`. The master text is `MathBooks/Research/C29.lean`. It uses Lean’s Verso documentation mode. Edit the prose and the proofs there, then copy the file byte for byte into this directory as `C29.lean`. When adding a result, also add the corresponding `#check` and `#print axioms` commands to `Audit.lean` in book order.

Run these commands from the repository or extracted project root with the pinned dependencies available.

```sh
lake exe cache get Mathlib.LinearAlgebra.Matrix.Trace Mathlib.Tactic.Ring Mathlib.Tactic.Linarith Mathlib.Basic.Real.Basic Mathlib.Tactic.FieldSimp Mathlib.Tactic.NormNum Mathlib.Tactic.FinCases Mathlib.Tactic.GCongr Mathlib.Algebra.BigOperators.Field
python -m pip install playwright pymupdf
npm install --no-save katex@0.16.22
python curriculum/06-research/C29/book.py
python curriculum/06-research/C29/audit.py
```

The renderer uses Python 3.12, Node, KaTeX and Chrome. Print layout was checked on Windows with Georgia, Cambria Math, Segoe UI and Consolas. Different fonts may change the layout. For HTML and EPUB alone use `book.py --web-only`. Set `KATEX_JS` to the absolute path of a local CommonJS file to select a separate KaTeX installation.

The audit compiles just this book, imports its compiled module and runs every query. It then checks the editions, counts proofs and generates the reports. The `--reports-only` option reuses existing Lean output and skips compilation. Run EPUBCheck separately after rebuilding the EPUB. The distributed validation report uses EPUBCheck 5.2.1.

## Chapters

| Chapter | Opening page | Solved exercise |
| --- | ---: | ---: |
| 1. The algebra of a rectifier | [11](C29.pdf#page=11) | [20](C29.pdf#page=20) |
| 2. A calculus of shallow splines | [22](C29.pdf#page=22) | [31](C29.pdf#page=31) |
| 3. Interpolating a finite sample | [33](C29.pdf#page=33) | [42](C29.pdf#page=42) |
| 4. What one hidden layer must spend | [44](C29.pdf#page=44) | [53](C29.pdf#page=53) |
| 5. A network that folds a line | [55](C29.pdf#page=55) | [64](C29.pdf#page=64) |
| 6. Exponential width from repeated folds | [66](C29.pdf#page=66) | [75](C29.pdf#page=75) |
| 7. Representations and their cost | [77](C29.pdf#page=77) | [86](C29.pdf#page=86) |
| 8. Approximating a square | [88](C29.pdf#page=88) | [97](C29.pdf#page=97) |
| 9. A multiplier built from two squares | [99](C29.pdf#page=99) | [108](C29.pdf#page=108) |
| 10. Composing approximate arithmetic | [110](C29.pdf#page=110) | [119](C29.pdf#page=119) |
| 11. Backpropagation as a pairing | [121](C29.pdf#page=121) | [130](C29.pdf#page=130) |
| 12. The terms that backpropagation omits | [132](C29.pdf#page=132) | [141](C29.pdf#page=141) |
| 13. Least squares in parameter coordinates | [143](C29.pdf#page=143) | [152](C29.pdf#page=152) |
| 14. Rates from a finite training record | [154](C29.pdf#page=154) | [163](C29.pdf#page=163) |
| 15. Which interpolant survives training? | [165](C29.pdf#page=165) | [174](C29.pdf#page=174) |
| 16. A kernel seen from the training set | [176](C29.pdf#page=176) | [185](C29.pdf#page=185) |
| 17. Two moving layers | [187](C29.pdf#page=187) | [196](C29.pdf#page=196) |
| 18. A basin with a certified rate | [198](C29.pdf#page=198) | [207](C29.pdf#page=207) |
| 19. Depth as a product of trainable weights | [209](C29.pdf#page=209) | [218](C29.pdf#page=218) |
| 20. A margin controls the number of mistakes | [220](C29.pdf#page=220) | [229](C29.pdf#page=229) |
| 21. Risk on a finite probability space | [231](C29.pdf#page=231) | [240](C29.pdf#page=240) |
| 22. The price of estimating one risk | [242](C29.pdf#page=242) | [251](C29.pdf#page=251) |
| 23. Selection after seeing the data | [253](C29.pdf#page=253) | [262](C29.pdf#page=262) |
| 24. Margins that survive compression | [264](C29.pdf#page=264) | [273](C29.pdf#page=273) |
| 25. Independent trials as a recursive experiment | [275](C29.pdf#page=275) | [284](C29.pdf#page=284) |
| 26. Generalization from a finite description | [286](C29.pdf#page=286) | [295](C29.pdf#page=295) |
| 27. Generalization by replacing an example | [297](C29.pdf#page=297) | [306](C29.pdf#page=306) |
| 28. Stability of a sequential readout | [308](C29.pdf#page=308) | [317](C29.pdf#page=317) |
| 29. Voting and diversity | [319](C29.pdf#page=319) | [328](C29.pdf#page=328) |
| 30. A change in deployment law | [330](C29.pdf#page=330) | [339](C29.pdf#page=339) |
| 31. Reading an attention row | [341](C29.pdf#page=341) | [350](C29.pdf#page=350) |
| 32. Composing attention paths | [352](C29.pdf#page=352) | [361](C29.pdf#page=361) |
| 33. Mixing and the loss of token differences | [363](C29.pdf#page=363) | [372](C29.pdf#page=372) |
| 34. Stability of residual channels | [374](C29.pdf#page=374) | [383](C29.pdf#page=383) |
| 35. Centering inside a token | [385](C29.pdf#page=385) | [394](C29.pdf#page=394) |
| 36. How normalization limits sensitivity | [396](C29.pdf#page=396) | [405](C29.pdf#page=405) |
| 37. Attention in blocks | [407](C29.pdf#page=407) | [416](C29.pdf#page=416) |
| 38. A state for linear attention | [418](C29.pdf#page=418) | [427](C29.pdf#page=427) |
| 39. Selective memory in a sequence | [429](C29.pdf#page=429) | [438](C29.pdf#page=438) |
| 40. A learning rule carried by the context | [440](C29.pdf#page=440) | [449](C29.pdf#page=449) |
