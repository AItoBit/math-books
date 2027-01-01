/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Mathlib.Algebra.Lie.Abelian
import Math3.Core

section


namespace Math3.Exercises.A10

 

@[book "exr:lieh-lean"]
def LiehLean : Prop :=
  ∀ (R L M N : Type) [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M]
    [LieRingModule L M] [LieModule R L M] [AddCommGroup N] [Module R N] [LieRingModule L N]
    [LieModule R L N] (f : M →ₗ⁅R,L⁆ N) (m : M),
    m ∈ LieModule.maxTrivSubmodule R L M → f m ∈ LieModule.maxTrivSubmodule R L N

 


end Math3.Exercises.A10

end

section
namespace Math3.Solutions.A10

open Math3.Exercises.A10

 

@[book "exr:lieh-lean"]
theorem liehLean : LiehLean := by
  delta LiehLean
  intro R L M N _ _ _ _ _ _ _ _ _ _ _ f m hm
  rw [LieModule.mem_maxTrivSubmodule] at hm ⊢
  intro x
  rw [← LieModuleHom.map_lie, hm x, map_zero]

end Math3.Solutions.A10

end
