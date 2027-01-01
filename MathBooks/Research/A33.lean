import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

namespace A33

/-!
# Trace Methods

A study edition on matrix traces, 2026

Trace methods relate invariants to cyclic constructions.
For finite matrices the trace is the sum of diagonal entries.
This edition proves the basic cyclic and additive identities.
Topological Hochschild homology and trace comparisons require
spectral constructions beyond this finite model.
-/

variable {I J R : Type*} [Fintype I] [Fintype J] [CommRing R]

/-!
# 1. Rectangular products

The products of two rectangular matrices may have different
sizes. Their traces agree when the coefficients commute.

Exercise 1. Apply cyclicity of the trace.
-/
theorem rectangular_cyclic (A : Matrix I J R) (B : Matrix J I R) :
    Matrix.trace (A*B) = Matrix.trace (B*A) :=
  Matrix.trace_mul_comm A B

theorem square_cyclic (A B : Matrix I I R) :
    Matrix.trace (A*B) = Matrix.trace (B*A) :=
  Matrix.trace_mul_comm A B

/-!
# 2. Three factors

Associativity and cyclicity permit rotation of three factors.
The order within the remaining product stays fixed.

Exercise 2. Rotate the first factor to the end.
-/
theorem rotate_three [DecidableEq I] [DecidableEq J]
    (A : Matrix I J R) (B : Matrix J I R) (C : Matrix I I R) :
    Matrix.trace ((A*B)*C) = Matrix.trace ((B*C)*A) := by
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm A, Matrix.mul_assoc]

theorem trace_sum (A B : Matrix I I R) :
    Matrix.trace (A+B) = Matrix.trace A + Matrix.trace B :=
  Matrix.trace_add A B

/-!
# 3. Commutators

The trace of a commutator vanishes. This follows by
subtracting the two cyclically equivalent traces.

Exercise 3. Prove the vanishing statement.
-/
theorem trace_commutator [DecidableEq I] (A B : Matrix I I R) :
    Matrix.trace (A*B-B*A) = 0 := by
  rw [Matrix.trace_sub, Matrix.trace_mul_comm A B, sub_self]

/-!
# 4. Scope

These formulas work over a commutative coefficient ring.
They provide a finite-dimensional model of the cyclic
identifications used in more general trace constructions.
-/

end A33
