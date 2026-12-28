# F20 · Editorial and verification record

This is a research draft. The curriculum specifies 400 pages. The measured length is 92 pages, including front matter and indexes. The planned scope and complete formalization remain open.

## Starting point

The F20 files in the research catalogue at commit `d9906d4b31b573e9dd0758dc401d29c652e9e404` already contained six chapters, seven exercises, a 25-page PDF and 46 named Lean proofs. Their proof sequence is retained here. The new edition adds the preface, Chapters 7–17, five explanatory diagrams, reading indexes and 87 further named proofs. The two source paths remain synchronized.

## Limits of the evidence

- The [axiom audit](axioms.txt) records the toolchain, source digest and every named proof. The permitted dependencies are propext, Classical.choice and Quot.sound. Individual results often use fewer. No additional axioms or proof placeholders are authorized by the check.
- The [proof index](proofs.md) matches the complete named proof bodies in source order after normalizing whitespace in the PDF text layer and EPUB spine. This is a test of transcription. It does not validate the interpretation of a formula.
- The [register](results.json) identifies 75 numbered items, including all 30 exercises, and 90 definitions, abbreviations or structures. Every exercise has a hint and a worked solution. Related Lean declarations can cover only a step in a solution. The links between names are derived from textual references to earlier declarations, not a kernel dependency dump.
- No independent referee report or full formalization percentage is claimed.

## What remains to prove

| Chapters | In Lean | Further work |
| --- | --- | --- |
| 1–6 | Reductions between stream principles and a classical construction of a branch | Internalize the codes and choice restrictions in the intended weak theory. |
| 7–10 | Race criterion, arithmetic of words, separation in both directions for streams, graph coloring and parity constraints | Formalize comprehension syntax, finite vertex encodings and the construction of the entire graph. |
| 11–12 | Ticket injection under schedule hypotheses, projections, increasing tables and moduli | Construct the enumeration in the base system and carry out induction on arithmetical formulas. |
| 13–14 | Scaled inequalities, conditional tail decoding, stabilization and extraction from homogeneous triples | Build the rational grids and weighted sums in full, including restricted induction. |
| 15–16 | Conditional diagonalization, relative covers, uniqueness of histories and finite height bounds | Formalize the computable model, universal simulation, transfinite existence and stronger comprehension schemes. |
| 17 | Proof repair problems with supporting declarations | Check all translations from the mathematical solutions to the encoded setting. |

The next editorial stage should develop the theory of coded models, distinguish conservation from model separation, extend the transfinite chapters and commission independent mathematical and accessibility reviews. The bibliography and external attributions appear at the end of Chapter 17.
