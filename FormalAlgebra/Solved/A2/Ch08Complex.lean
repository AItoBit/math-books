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

open scoped InnerProductSpace

 

@[book "exr:cip-polarization-real"]
def CipPolarizationReal : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E),
    ⟪u, v⟫_ℝ = (‖u + v‖ ^ 2 - ‖u - v‖ ^ 2) / 4

 


 

def CipKernelRange : Prop :=
  ∀ (V W : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] (T : V →ₗ[ℂ] W),
    LinearMap.ker (LinearMap.adjoint T ∘ₗ T) = LinearMap.ker T

 


end Math3.Exercises.A2

end

section
namespace Math3.Solutions.A2

open scoped InnerProductSpace
open Math3.Exercises.A2

 

@[book "exr:cip-polarization-real"]
theorem cipPolarizationReal : CipPolarizationReal := by
  intro E _ _ u v
  rw [norm_add_sq_real, norm_sub_sq_real]
  ring

 

theorem cipKernelRange : CipKernelRange := by
  intro V W _ _ _ _ _ _ T
  ext v
  simp only [LinearMap.mem_ker, LinearMap.comp_apply]
  constructor
  · intro h
    have h' : ⟪T v, T v⟫_ℂ = 0 := by
      rw [← LinearMap.adjoint_inner_right, h, inner_zero_right]
    exact inner_self_eq_zero.mp h'
  · intro h
    rw [h, map_zero]

end Math3.Solutions.A2

end
