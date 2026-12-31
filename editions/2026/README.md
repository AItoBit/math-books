# 2026 formal study editions

The English working editions cover selected results from the attached Math 3.0
volumes by Duc-Tam Nguyen. Each source identifies the reference edition and
states its scope. The text is licensed CC BY-NC-SA 4.0. Repository code retains
the repository's GPL-3.0 license, and imported libraries retain their licenses.

| Volume | Study edition | Checked scope |
| --- | --- | --- |
| F1 | Proofs by Construction | Implication, witnesses, induction and elementary arithmetic |
| F2 | Truth and Derivation | Soundness and weakening for an implication fragment |
| F3 | Sets as Predicates | Images, preimages and Cantor's diagonal argument |
| F4 | From Statements to Checked Programs | Equality, lists and proof certificates |
| F5 | Programs, Bounds and Diagonal Arguments | Iteration, bounded halting and Boolean diagonalization |
| F6 | Arrows and Natural Maps | Functors, naturality, cancellation and Yoneda |
| F7 | Typed Terms and Substitution | Simply typed terms, renaming and substitution semantics |
| F8 | Models Through Finite Observations | Elementary embeddings and bounded back-and-forth |
| F9 | Forcing with Finite Conditions | Countable dense requirements and avoidance |
| F13 | Proof Systems and Their Interpretations | Soundness, weakening and derived cut |
| F14 | Tensor Products and Coherence | Monoidal laws and associator naturality |

These are working study editions. They do not formalize every chapter or
exercise of the reference volumes. The F1, F2, F8 and F9 PDF and EPUB editions
also include existing repository material in appendices.

The Lean manuscripts live in `MathBooks/Editions2026/`. From the repository
root, build and audit with

~~~sh
lake build
python3 tools/check_editions_2026.py
~~~

To regenerate the PDF, EPUB and HTML files, install Pandoc 3, ReportLab,
fontTools, DejaVu Sans and Noto Sans Math at the paths used by the exporter,
then run

~~~sh
python3 tools/editions_2026.py --export
~~~

The Pages build stages the committed files under `read/editions-2026/`.
