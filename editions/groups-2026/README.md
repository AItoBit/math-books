# Groups: a study edition in Lean 4

**Status: selective study draft.** This edition contains 38 checked
theorems and exercise solutions across 13 short chapters. It does not
formalize every statement or exercise in the 419-page source volume.

- [Online reading copy](index.html)
- [PDF](GroupsStudy2026.pdf)
- [EPUB](GroupsStudy2026.epub)
- [Literate Lean source for Verso](../../MathBooks/GroupsStudy2026.lean)
- [Axiom audit](Audit.lean)

The source is written for Lean 4.36.0 and Mathlib v4.36.0, matching the
repository toolchain. From the repository root run

    lake build MathBooks.GroupsStudy2026
    lake env lean editions/groups-2026/Audit.lean
    python3 editions/groups-2026/render.py

Rendering requires Pandoc and WeasyPrint. The rendered PDF, EPUB and
HTML are generated from the same literate source. The repository's
Verso build reads that source through MathBooks.lean.

## Scope and next work

The draft includes cancellation, subgroup counting, kernels, actions,
prime-power subgroups, signs, products, abelian powers, derived series,
solvability and free-group evaluation. Several results reuse named
Mathlib theorems directly. The full source volume also develops the
Sylow conjugacy and counting results, alternating-group simplicity,
semidirect products, classification of finitely generated abelian
groups, Jordan–Hölder, nilpotence and presentations in greater depth.
Those developments and the source exercises remain to be formalized
and matched statement by statement.

## Attribution

Adapted in subject and scope from Duc-Tam Nguyen, *Math 3.0, Volume A3:
Groups*, version 0.1.93 (2026-12-30), supplied as A3-groups.pdf.
The original is licensed CC BY-NC-SA 4.0. This newly written study
edition is also offered under
[CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/).
Its text, organization and exercises have been revised. No independent
peer review is claimed.
