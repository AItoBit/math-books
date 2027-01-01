# F9 · Draft continuation through Section 16.47

The [integrated edition](../../../../../../curriculum/05-graduate/F9-forcing/) has 510 rendered pages. This continuation contains five additional sections, twelve identified obligations and eight candidate declarations. It remains separate from the rendered edition until its Lean check, semantic review, and layout revision are complete. The [candidate](FirstHitStability.lean) and [ledger](first-hit-stability.tsv) are the only sources for its new proofs.

| Sections | Prerequisites | Outcome |
| --- | --- | --- |
| 16.43 | First hits under prefix agreement from Section 16.35 and the reveal lemma from Section 16.26t | Characterize possible appearance in some continuation. |
| 16.44 | The appearance test and the omission and unavoidability results from Sections 16.39–16.40 | Characterize stability using unhit members and finite avoidance certificates. |
| 16.45 | The certificate definition and the comparison with infinitely many companions in Section 16.41 | Determine exactly when a finite family of companion pairs admits avoidance. |
| 16.46–16.47 | The two tests and the finite-family criterion | Give a finite family with two different continuation results, then test the missing-companion hypothesis on lists without closure assumptions. |

The author checked the candidate ledger and compared the appearance and stability criteria with direct search in finite examples. The enumeration used all families on universes of one, two or three elements and all prefixes of length at most two, allowing repetitions. For a fixed prefix it replayed every permutation of the universe. Repeated entries after the prefix cannot change which value is hit first. There were 10,220 appearance comparisons and 3,452 stability comparisons, including 2,980 with intersecting distinct blocks. These calculations are supplementary author checks.

The Lean and axiom checks for this exact source are pending. To reproduce them with the repository toolchain:

```sh
D=library/05-graduate/foundations/F9/draft
lake exe cache get Mathlib.Order.Ideal Mathlib.Data.W.Basic Mathlib.SetTheory.ZFC.Basic
lake build MathBooks.Forcing
lake env lean "$D/chapters/FirstHitStability.lean"
```

The continuation check is serialized with the [integrated site's build](https://github.com/AItoBit/math-books/actions/runs/53188669059); it leaves the latter's canonical inputs unchanged. After the candidate passes, qualify the remark about individual pairs in Section 16.41, incorporate the sections from this single source, and fit the new material into the existing 510-page budget. Review the external status of the enumeration and the unresolved simultaneous closure premise separately.
