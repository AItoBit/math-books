/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Notation
import Math3.Core

section


namespace Math3.Exercises.A2

open Polynomial

 

@[book "exr:rcf-lean"]
def RcfLean : Prop :=
  ∀ a₀ a₁ : ℚ, (!![0, -a₀; 1, -a₁] : Matrix (Fin 2) (Fin 2) ℚ).charpoly = X ^ 2 + C a₁ * X + C a₀

 


end Math3.Exercises.A2

end

section
namespace Math3.Solutions.A2

open Polynomial Math3.Exercises.A2

 

@[book "exr:rcf-lean"]
theorem rcfLean : RcfLean := by
  intro a₀ a₁
  rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp

end Math3.Solutions.A2

end
