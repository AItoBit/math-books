# F17 · Descriptive Set Theory and Borel Combinatorics

[PDF](F17.pdf) · [EPUB](F17.epub) · [Lean 4 with Verso](F17.lean) · [Proof index](proofs.md) · [Axiom report](axioms.txt) · [Research library](../)

**Working edition** · 29 PDF pages · 400 planned pages · 58 checked declarations

How changing one coordinate separates ordinary coloring from coloring by Borel sets.

[Authoring source](../../../MathBooks/Research/F17.lean). The PDF and EPUB interleave the explanation and the full Lean listings in source order.

## Inside this edition

- Opening question
- 1. What a finite observation can tell us
- 2. Two colors by a choice of origins
- 3. Escaping countably many traps
- 4. Building the Borel sets
- 5. Where the colors must collide
- 6. Moving a coloring along a map
- 7. Testing regularity on open sets
- 8. Deleting the first move

## Check the source

Use Lean 4.36.0 from this directory. The source imports the standard library. The compiler checks the documentation in Verso mode and the proofs in the same file.

```sh
lean -Ddoc.verso=true -DwarningAsError=true F17.lean
```

The adjacent report records the source digest and the axiom dependencies of every named theorem and lemma. Results apply under the hypotheses in the formal statements.

## Prerequisites and plan for the 400-page edition

The catalog lists F9 Forcing, D3 Graph Theory and N16 Ergodic Theory.
Start with graph homomorphisms and proper colorings from D3. F9
provides context for the regularity and definability discussions in
the planned later parts. N16 provides the background for the planned
chapters on orbit equivalence, invariant measures and measurable
coloring.

| Part | Target pages | Contents |
| --- | ---: | --- |
| I | 55 | Polish spaces, the Cantor and Baire spaces, countable bases, closure and completeness |
| II | 65 | Borel hierarchies, analytic sets, separation and regularity |
| III | 70 | Baire category, fusion, continuous reductions and equivalence relations |
| IV | 75 | Borel graphs, homomorphisms, coloring and the flip graph |
| V | 65 | Countable Borel equivalence relations, actions, matchings and orbit graphs |
| VI | 50 | Invariant measure, measurable combinatorics and comparison with category |
| Front and back matter | 20 | Notation, references, proof coverage and index |
| Total | 400 | Planned length |

The working edition develops the Cantor-space material and the flip-graph
case study for Parts I, III and IV. Chapter 8 checks the transfer to
positive-coordinate moves. The remaining parts are planned.
