# C33 · Integer Programming

**Formulations, integrality and certificates**

Research mathematics · English working edition · 400 PDF pages · 24 chapters · 168 Lean proofs

[PDF](C33.pdf) · [EPUB 3](C33.epub) · [Offline HTML](C33.html) · [Verso and Lean 4](C33.lean) · [Proof index](proofs.md)

How do you know a production plan is optimal? A candidate answers a question about one feasible point. To prove nobody can improve on it, you need to account for every alternative.

Start with a binary switch, then compare formulations of fixed charges, inventory and depot decisions. Study rounded inequalities, covers, lifting and conflict graphs. Use cuts to prove integrality for network supports and transportation vertices. Follow the argument from prices and reduced costs to safe error allowances and a tree of local bounds.

For a short seminar on optimality certificates, read Chapters 4, 7, 14, 18, 19, 23 and 24. For a polyhedral seminar, read Chapters 1–3, 6–12 and 15–16. The illustrated edition has one diagram per chapter. The proof finder on pages 395–400 links all 168 declarations.

Prerequisite reading is [C7 · Combinatorial Optimization](../../../library/05-graduate/computation-and-applications/C7/). The four contents pages start on page 5. Each chapter has a research introduction with links to primary literature. Each numbered result puts the mathematical argument immediately before its Lean proof. Try the last problem of each chapter before reading its solution. The HTML and reflowable EPUB editions use native MathML.

## What the checks establish

All 144 numbered theorem proofs and 24 worked exercise solutions have named Lean declarations. The [index](proofs.md) links the print pages and source locations. The [machine-readable registry](proofs.json) also gives the earlier theorem names referenced in each block. Compare the [elaborated statements](checks.txt) with the assumptions in the accompanying mathematical text. The [axiom report](axioms.txt) records the transitive dependencies of every result.

The book develops established theory through finite models and worked certificates. It makes no claim to new research results. Research context, suggested investigations and results attributed to external papers are outside this proof inventory. Lean checks the formal propositions. Agreement between prose and formal propositions requires mathematical review.

[Module](../../../MathBooks/Research/C33.lean) · [Lean queries](Audit.lean) · [Edition hashes](edition.json) · [EPUBCheck report](epubcheck.txt)

## Rebuild

Use the project pins in `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`. The master text is `MathBooks/Research/C33.lean`. It uses Lean’s Verso documentation mode. Edit the prose and the proofs there, then copy the file byte for byte into this directory as `C33.lean`. When adding a result, also add the corresponding `#check` and `#print axioms` commands to `Audit.lean` in book order.

Run these commands from the repository or extracted project root with the pinned dependencies available.

```sh
lake exe cache get Mathlib.LinearAlgebra.Matrix.Trace Mathlib.Tactic.Ring Mathlib.Tactic.Linarith Mathlib.Basic.Real.Basic Mathlib.Tactic.FieldSimp Mathlib.Tactic.NormNum Mathlib.Tactic.FinCases Mathlib.Tactic.GCongr Mathlib.Algebra.BigOperators.Field
python -m pip install playwright pymupdf
npm install --no-save katex@0.16.22
python curriculum/06-research/C33/book.py
python curriculum/06-research/C33/audit.py
```

The 24 chapter diagrams use the drawing routines in `book.py`. The renderer uses Python 3.12, Node, KaTeX and Chrome. Print layout was checked on Windows with Georgia, Cambria Math, Segoe UI and Consolas. Different fonts may change the layout. For HTML and EPUB alone use `book.py --web-only`. Set `KATEX_JS` to the absolute path of a local CommonJS file to select a separate KaTeX installation.

The audit compiles just this book, imports its compiled module and runs every query. It then checks the editions, counts proofs and generates the reports. The `--reports-only` option reuses existing Lean output and skips compilation. Run EPUBCheck separately after rebuilding the EPUB. The distributed validation report uses EPUBCheck 5.2.1.

## Chapters

| Chapter | Opening page | Solved exercise |
| --- | ---: | ---: |
| 1. Decisions that must agree | [11](C33.pdf#page=11) | [25](C33.pdf#page=25) |
| 2. On/off production and energy | [27](C33.pdf#page=27) | [41](C33.pdf#page=41) |
| 3. Two operating modes | [43](C33.pdf#page=43) | [57](C33.pdf#page=57) |
| 4. Paying for capacity across sites | [59](C33.pdf#page=59) | [73](C33.pdf#page=73) |
| 5. Production, setups and inventory | [75](C33.pdf#page=75) | [89](C33.pdf#page=89) |
| 6. Where should the depots open? | [91](C33.pdf#page=91) | [105](C33.pdf#page=105) |
| 7. Rounding an aggregate halfspace | [107](C33.pdf#page=107) | [121](C33.pdf#page=121) |
| 8. Parity and forbidden corners | [123](C33.pdf#page=123) | [137](C33.pdf#page=137) |
| 9. Covers and the geometry of minimality | [139](C33.pdf#page=139) | [153](C33.pdf#page=153) |
| 10. Lifting a cover to an outside item | [155](C33.pdf#page=155) | [169](C33.pdf#page=169) |
| 11. Conflict graphs and clique inequalities | [171](C33.pdf#page=171) | [185](C33.pdf#page=185) |
| 12. Odd cycles and a central conflict | [187](C33.pdf#page=187) | [201](C33.pdf#page=201) |
| 13. Directed incidence and cut balance | [203](C33.pdf#page=203) | [217](C33.pdf#page=217) |
| 14. When a cut certifies optimal flow | [219](C33.pdf#page=219) | [233](C33.pdf#page=233) |
| 15. Integer network bases | [235](C33.pdf#page=235) | [249](C33.pdf#page=249) |
| 16. Transportation and the geometry of a vertex | [251](C33.pdf#page=251) | [265](C33.pdf#page=265) |
| 17. Bipartite matching and vertex covers | [267](C33.pdf#page=267) | [281](C33.pdf#page=281) |
| 18. Assignment prices and integral optima | [283](C33.pdf#page=283) | [297](C33.pdf#page=297) |
| 19. Paying for an objective | [299](C33.pdf#page=299) | [313](C33.pdf#page=313) |
| 20. What a reduced cost rules out | [315](C33.pdf#page=315) | [329](C33.pdf#page=329) |
| 21. Making an approximate price safe | [331](C33.pdf#page=331) | [345](C33.pdf#page=345) |
| 22. What survives a change of variables? | [347](C33.pdf#page=347) | [361](C33.pdf#page=361) |
| 23. A proof tree and its local assumptions | [363](C33.pdf#page=363) | [377](C33.pdf#page=377) |
| 24. An optimal factory plan, fully checked | [379](C33.pdf#page=379) | [393](C33.pdf#page=393) |
