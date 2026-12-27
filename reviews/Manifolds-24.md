# Analysis on Manifolds · editorial review and reading map

The first column follows the [24-page edition](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%202/Semester%201/Manifolds.pdf). The second column locates the corresponding material in the [expanded edition](../Year%202/Semester%201/Manifolds.pdf). These are editorial recommendations. A page reference identifies where to inspect a topic, even when a suggestion remains open.

| Original | Now | Add or develop | Cut or move | Revise or check |
| ---: | ---: | --- | --- | --- |
| 1 | 1, 26–27 | Introduce the surface whose boundary will be integrated in the final unit. | Move the fan argument to the lesson that defines edge sums. | Show a parametrization and identify the boundary of its parameter square. |
| 2 | 2–7, 38–40 | Offer a route through analysis and one through finite examples. | Split the long contents list into models and units. | State the assumed background before the first formal proof. |
| 3 | 8–9 | Explain how a chart recovers both points and coordinates. | Separate the inverse exercise from the definition. | Specify the common patch. A general transition exists only on an overlap. |
| 4 | 10–11 | Trace an open set backwards through both maps. | Defer smoothness to the calculus in charts. | Check that the open family on each intermediate space has the right type. |
| 5 | 12–14 | Prove uniqueness of the slope value by comparing the two slopes at a small nonzero increment. | Remove any appeal to a real completeness argument here. | Distinguish the value of the slope at zero from the increment equation at zero. |
| 6 | 12–13 | Isolate the linear and quadratic terms of the square increment. | Move the error estimate to a separate worked argument. | Make the positivity used in multiplication of bounds explicit. |
| 7 | 15–17 | Deduce the tangent criterion for a line of direction (1, m) from the actual directional derivative. | Avoid asking readers to infer uniqueness from an identity for the normal alone. | Distinguish the point of tangency from the direction vector. |
| 8 | 18–19 | Verify both inverse identities and the uniqueness of the graph parameter. | Defer the implicit function theorem to Unit 9. | Identify which coordinate stays fixed when the graph is flattened. |
| 9 | 20–21 | Include a shear test with determinant one. | Move the measure substitution argument to the later chapter. | Separate the oriented determinant from its absolute value. |
| 10 | 22–23 | Show how evaluation characterizes a pullback. | Move the double expansion after the evaluation lemma. | Check the row and column conventions before identifying the wedge with a determinant. |
| 11 | 24–25 | Give the constant-one edge assignment as a counterexample to automatic antisymmetry. | Remove the implication that all ordered edge data change sign on reversal. | Explain the subtraction of the direct edge in the exterior difference. |
| 12 | 26 | Work through the empty path before the induction step. | Keep the general fan sum for the next argument. | Specify the endpoint of a path with no edges. |
| 13 | 27 | Show the two uncancelled spokes in the open formula. | Delay the closed-path simplification until after the induction. | Account for a repeated vertex using coefficients with opposite signs. |
| 14 | 28 | Construct the potential by fixing one base vertex. | Remove any suggestion that every pair of vertices in a general graph is adjacent. | State why the ambiguity is one additive constant on this domain. |
| 15 | 29 | Evaluate the obstruction on the coordinate triangle. | Put the displacement calculation with the example. | Separate the doubled triangle area from ordinary unsigned area. |
| 16 | 30 | Interpret the natural-number budget as a bound on the number of cells. | Move the unbounded existence statement after the recursion. | Include a zero-length interval in the base case. |
| 17 | 31 | Explain how a larger mesh bound preserves admissibility. | Reserve application to two simultaneous limits for Model 14. | Check which bound is smaller before invoking monotonicity. |
| 18 | 32 | Display the order of the tolerance, mesh and partition quantifiers. | Keep the constant-sum calculation separate from existence of a limit. | Include endpoint tags in the explanation of admissibility. |
| 19 | 33 | Derive the integral of a constant from an exact telescoping identity. | Leave the limit version of additivity for the last exercise. | Check both functions use the same tags in the finite-sum identity. |
| 20 | 34 | Factor the local error as a cell width times a controlled residual. | Remove any need for a specific tag choice. | Prove bounds in both directions before summing. |
| 21 | 34–35 | Extend the calculation to arbitrary ordered rational endpoints. | Keep the unit interval as a first test. | Choose a scale that controls the accumulated error over the full length. |
| 22 | 36 | Exhibit one common fine partition, using existence from Model 11. | Avoid a second construction of partitions. | Distinguish uniqueness of an integral value from existence. |
| 23 | 37 | Allocate half the tolerance to each error and combine the inequalities. | Refer back to the finite-sum identity. | Preserve the hypotheses that the two individual integral values exist. |
| 24 | 166 | Provide a searchable list of proof names with source lines, pages and axiom dependencies. | Move the long list to the [online proof index](https://aitobit.github.io/math-books/verification/Manifolds/). | Distinguish a finite fan, a box and a parametrized patch from the general manifold theorem. |

All 43 original theorem names remain available. The four additional model results are `derivativeUnique`, `tangentCriterion`, `reversalExample` and `twiceOnInterval`. The 44 units and their workshops contribute a further 185 results. See the [print map](../tools/print-map/Manifolds.json) for the page of each declaration.
