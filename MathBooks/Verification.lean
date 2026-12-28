/-!
# Checking the second-year proofs

Read the statement first. Identify its domain and the hypotheses before comparing
the written proof with the Lean declaration. Hover over a tactic to inspect the
goal at that step. A proof about rational inputs applies to those inputs. Extending
it to real or complex inputs is a separate mathematical question.

## Reproduce the checks

From the project directory run {lit}`lake build` and {lit}`python tools/year2.py`.
The second command checks the proof index against the source files and runs
{lit}`#print axioms` for every named result. The accepted foundational dependencies
are {lit}`propext`, {lit}`Classical.choice` and {lit}`Quot.sound`.
The English explanations and figures require human review.

## Course index

 * [Analysis on Manifolds](MathBooks/Manifolds/) — 26 lessons and [232 proofs](verification/Manifolds/)
 * [Abstract Algebra](MathBooks/AbstractAlgebra/) — 18 lessons and [109 proofs](verification/AbstractAlgebra/)
 * [Finite Probability](MathBooks/FiniteProbability/) — 22 lessons and 114 proofs
 * [The Complex Plane](MathBooks/ComplexPlane/) — 24 lessons and 77 proofs ([index](verification/ComplexPlane/))
 * [Numerical Linear Algebra](MathBooks/NumericalLinearAlgebra/) — 15 lessons and 47 proofs
 * [Linear Optimization](MathBooks/LinearOptimization/) — 25 lessons and 74 proofs · [Proof index](verification/LinearOptimization/)

The project file {lit}`Verification.md` links each declaration to its source line
and lists the dependencies Lean reports for that proof. These counts apply to the
six modules above. They exclude the first-year companions and earlier chapter files.
-/
