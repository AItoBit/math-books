# F9 · From a transitive enumeration to a roster of names

Sections 16.176–16.183 extend the countable-reading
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
| 16.183 | Extend the comparison to all fixed sentences and schemes given a countable transitive realization | 16.24, 16.26 |

```mermaid
flowchart TD
  E["Transitive enumeration"] --> R["Child-closed roster"]
  R --> V["Original value domain"]
  V --> T["Forcing over the natural numbers"]
  R --> G["Obstruction to literal power closure"]
```

The comparison used in Section 16.181 can be drawn as
follows. An equality between the two roots identifies the
first slot and hence its two guards.

```mermaid
flowchart TD
  P["Power root at p"] -->|Slot zero, guard p| W["Trimmed candidate"]
  B["Admitted root"] -->|The same slot, guard b| C["Coded child"]
```

The [Lean manuscript](CodedMembershipRoster.lean)
contains 15 declarations mapped to
[41 mathematical obligations](coded-membership-roster.tsv).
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

## Author review

| Pass | Evidence or open check |
| --- | --- |
| Mathematical correctness | Checked the two inclusions in the value computation. Transitivity supplies the index in the reverse inclusion. |
| Logical architecture | All Lean dependencies precede Section 16.167. Section 16.175 supplies a countable source to which Section 16.180 applies. |
| Pedagogy | The constant-singleton example isolates the effect of an omitted member before the forcing application. |
| Proof quality | Section 16.179 first obtains a forcing witness, moves to zero by persistence, and only then uses density closure at the prescribed condition. |
| Exercises | Section 16.178 tests a missing hypothesis. Section 16.182 combines two sections and requires an infinite example. Both have two hints. |
| Solutions | The prose solves both exercises including their edge conditions. A separate solve-through and comparison with elaborated statements remain open. |
| Lean | Checked the signatures of the imported enumeration and set-membership lemmas against the pinned Mathlib source. An elaboration run and axiom report remain open. |
| Counterexamples | Section 16.178 quantifies over selectors. Section 16.181 uses a specific root slot, and Section 16.182 requires Power at all conditions and assignments. |
| Editorial | Checked the section targets and the placement of the four future solution-index entries in a temporary composition with the hull. |
| Visual | The guard comparison above has a text equivalent in the proof. Artwork, placement and visual inspection in the editions remain open. |
| Bibliography | The proofs use the book's earlier results and pinned Mathlib's `Data.Set.Countable` and `SetTheory.ZFC.Basic`. The latter supplies the ambient well-foundedness and extensionality, while the former gives the enumeration of a nonempty countable set. |
| Publication | The temporary composition has 663 sections, 190 exercise destinations and 1,713 inventory entries linked to 1,410 declaration names. It is a static check of structure. No updated edition was rendered or deployed. |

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
Section 16.183 once its replay has passed. Section 16.181
identifies a specific obstruction for this roster. The
literal constructor requirements of Section 16.27 still
need a construction, and producing the source from the
consistency premise is a separate open obligation in this
manuscript. A next mathematical check is whether adding
names at more than one guard preserves the intended value
domain under the operations actually used by the forcing
interface.
