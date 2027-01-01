/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Matrix.Notation
import Math3.Core

section


namespace Math3.Exercises.A2

 
def jorN3 : Matrix (Fin 3) (Fin 3) ℚ :=
  !![0, 1, 0; 0, 0, 1; 0, 0, 0]

 

@[book "exr:jor-lean"]
def JorLean : Prop :=
  jorN3 ^ 3 = 0 ∧ jorN3 ^ 2 ≠ 0

 


end Math3.Exercises.A2

end

section
namespace Math3.Solutions.A2

open Math3.Exercises.A2

 

@[book "exr:jor-lean"]
theorem jorLean : JorLean := by
  have h2 : jorN3 ^ 2 = !![0, 0, 1; 0, 0, 0; 0, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [jorN3, sq, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨?_, ?_⟩
  · rw [pow_succ, h2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [jorN3, Matrix.mul_apply, Fin.sum_univ_three]
  · rw [h2]
    intro h
    have := congrFun (congrFun h 0) 2
    simp at this

end Math3.Solutions.A2

end
