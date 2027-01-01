/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Math3.Core

section


namespace Math3.Exercises.A2

 

def SpecNormalPoly : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (T : V →ₗ[ℂ] V), LinearMap.adjoint T * T = T * LinearMap.adjoint T →
    ∀ c : ℂ, LinearMap.adjoint (T - c • 1) * (T - c • 1) =
      (T - c • 1) * LinearMap.adjoint (T - c • 1)

 


end Math3.Exercises.A2

end

section
namespace Math3.Solutions.A2

open scoped ComplexConjugate
open Math3.Exercises.A2

 

theorem specNormalPoly : SpecNormalPoly := by
  intro V _ _ _ T hT c
  have hadj : LinearMap.adjoint (T - c • 1) = LinearMap.adjoint T - conj c • 1 := by
    rw [map_sub, LinearMap.adjoint.map_smulₛₗ]
    congr 2
    exact LinearMap.adjoint_id
  rw [hadj]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hT]
  module

end Math3.Solutions.A2

end
