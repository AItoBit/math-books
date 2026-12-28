# F18 · Editorial and proof plan

At main d9906d4 the research directory contained 18 pages and 26 named proofs.
The starting point for this revision is PR 76 at 0f99156. Its 27 pages, ten
chapters and 41 declarations passed the repository proof-index check. Run
52295573300 built the Lean and literate targets. The PDF and EPUB agree with
the Lean proofs. The last six chapters need more exercise coverage. No
general parameterization or counting theorem has been formalized here.

F8 supplies formulas and projections. G7 supplies polynomial zero sets,
dimension and algebraic dependence. T7 is used at the end for the upper
half-plane, the modular group and the invariant j.

| Chapters and central questions | Budget including code and solutions | Inputs and expected proof work |
|---|---:|---|
| Front matter, paths and notation | 8 | Orient the three audiences and explain scope |
| 1–4. Why does monotone sampling settle while heights keep growing? | 46 | Convexity, coprimality, induction on lists, fourth powers |
| 5–10. How can searches be compared? | 34 | 1–4, simultaneous thresholds, intersections, determinant |
| 11–12. What survives complement and projection? | 32 | 1, 8–9, order cuts and eliminating witnesses |
| 13–14. Can a cell give a uniform fiber bound? | 34 | 11–12, graph stacks, dimension and monotonicity |
| 15–16. Which rational gaps survive a height cut? | 38 | 2–7, Farey wedges, fractions, optimized enumeration |
| 17–18. How do arithmetic and analytic determinant estimates meet? | 40 | 10, 15, integral lifts and interpolation |
| 19–20. When does a polynomial cover give a counting theorem? | 42 | 13–18, uniform finiteness, parameterization, algebraic part |
| 21–22. What turns a point count into an arithmetic consequence? | 42 | 19–20, torsion coordinates, modular lifts, orbit growth |
| 23–26. General dimension, blocks, special loci and further problems | 66 | Dimension induction, algebraic numbers and functional transcendence |
| Reference material and indexes | 18 | Results, exercises, code, literature and errata |

These are editorial budgets, not measured lengths. The result registry must
retain missing proof obligations. Drawings should explain the height staircase,
a disappearing fiber, Farey gaps and the determinant test. Read Pila–Wilkie
for the theorem, Pila–Zannier for torsion and Pila for modular applications.
A chapter becomes eligible for completion after its mathematical argument,
exercise solutions, Lean proofs and semantic correspondence have been checked.
