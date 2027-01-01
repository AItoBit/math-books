/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Math3.Core

section


namespace Math3.Exercises.A2

 

@[book "exr:minp-lean"]
def MinpLean : Prop :=
  ∀ A : Matrix (Fin 2) (Fin 2) ℚ,
    A ^ 2 - A.trace • A + A.det • (1 : Matrix (Fin 2) (Fin 2) ℚ) = 0

 


end Math3.Exercises.A2

end

section
namespace Math3.Solutions.A2

open Math3.Exercises.A2 Polynomial

 

@[book "exr:minp-lean"]
theorem minpLean : MinpLean := by
  intro A
  have h := A.aeval_self_charpoly
  rw [Matrix.charpoly_fin_two] at h
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at h
  exact h

end Math3.Solutions.A2

end
