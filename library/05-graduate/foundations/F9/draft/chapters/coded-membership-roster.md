# F9 · From a transitive enumeration to a roster of names

Sections 16.176–16.182 extend the countable-reading
argument with a construction of names. The recursion
uses membership among the enumerated values. This makes
children literal members of the roster, and the
evaluation theorem identifies exactly what transitivity
and acceptance of the guard supply.

| Sections | Learning goal | Earlier tools |
| --- | --- | --- |
| 16.176–16.178 | Build the roster, compare its evaluations with the original sets, and see what happens when the source omits a member | 6.22, 10.1, 16.162 |
| 16.179–16.180 | Transfer a realized theory to forcing over the ordinary order on the natural numbers | 10.29, 16.1, 16.148, 16.150 |
| 16.181–16.182 | Detect failure of literal power closure even when the internal Power formula is forced at every condition | 10.43, 16.123–16.124 |

```mermaid
flowchart TD
  E["Transitive enumeration"] --> R["Child-closed roster"]
  R --> V["Original value domain"]
  V --> T["Forcing over the natural numbers"]
  R --> G["Obstruction to literal power closure"]
```

The [Lean manuscript](CodedMembershipRoster.lean)
contains 13 declarations mapped to
[36 mathematical obligations](coded-membership-roster.tsv).
Both exercises have a conceptual hint, a strategy hint and a
worked solution. The two counts measure different things.
The inventory was checked for coverage of declaration names and
for section placement. The prose and proof steps received an
author review. Compilation, an axiom audit, format checks and
external review are pending.

The most recent proofed edition for this checkpoint is the
510-page candidate through Section 16.166
([proofing report](https://github.com/AItoBit/math-books/actions/runs/53294881541)).
This standalone chapter imports that candidate's Lean module.
Its new sections have no measured print page count. The witness
hull of Sections 16.167–16.175 is the intended preceding reading,
but this module does not import it. Its
[corrected replay](https://github.com/AItoBit/math-books/actions/runs/53296794971)
is already queued behind the
[full site build](https://github.com/AItoBit/math-books/actions/runs/53296504137).
Keep both results before scheduling another compilation.

## Reproduce the next checks

After the queued checks finish, use the repository's pinned
toolchain and Mathlib revision in a clean checkout.

```sh
lake build MathBooks.Forcing
chapter=library/05-graduate/foundations/F9/draft/chapters
lake env lean "$chapter/CodedMembershipRoster.lean"
```

For the axiom audit, append one `#print axioms MathBooks.Forcing.<name>`
command per unique declaration in the inventory to a temporary copy
of the manuscript. Run Lean on that copy and inspect every report.
The established F9 audit permits only `propext`, `Classical.choice`
and `Quot.sound`. Reproduce the same paragraph-to-declaration mapping
and exact listings in the reader, Verso, PDF and EPUB after the code
and the prose have passed their checks.

The smaller reading in Section 16.175 supplies an input to
Section 16.180 once its replay has passed. Section 16.181
identifies a specific obstruction for this roster. The
literal constructor requirements of Section 16.27 still
need a construction, and producing the source from the
consistency premise is a separate open obligation in this
manuscript. A next mathematical check is whether adding
names at more than one guard preserves the intended value
domain under the operations actually used by the forcing
interface.
