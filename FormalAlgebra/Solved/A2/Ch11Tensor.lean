/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Math3.Core

section


namespace Math3.Exercises.A2

open scoped TensorProduct Kronecker

 

@[book "exr:tp-lean-finrank"]
def TpLeanFinrank : Prop :=
  Module.finrank ℚ ((Fin 2 → ℚ) ⊗[ℚ] (Fin 3 → ℚ)) = 6

 


 

@[book "exr:tp-lean-trace"]
def TpLeanTrace : Prop :=
  ∀ (R m n : Type) [CommRing R] [Fintype m] [Fintype n] (A : Matrix m m R) (B : Matrix n n R),
    Matrix.trace (A ⊗ₖ B) = Matrix.trace A * Matrix.trace B

 


end Math3.Exercises.A2

end

section
namespace Math3.Solutions.A2

open scoped TensorProduct Kronecker
open Math3.Exercises.A2

 

@[book "exr:tp-lean-finrank"]
theorem tpLeanFinrank : TpLeanFinrank := by
  rw [TpLeanFinrank, Module.finrank_tensorProduct, Module.finrank_fin_fun,
    Module.finrank_fin_fun]

 

@[book "exr:tp-lean-trace"]
theorem tpLeanTrace : TpLeanTrace := by
  intro R m n _ _ _ A B
  simp only [Matrix.trace, Matrix.diag, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Finset.sum_mul_sum]

end Math3.Solutions.A2

end
