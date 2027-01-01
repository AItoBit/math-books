/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Math3.Core

section


namespace Math3.Exercises.A2

 

@[book "exr:wedge-lean-finrank"]
def WedgeLeanFinrank : Prop :=
  Module.finrank ℚ (⋀[ℚ]^2 (Fin 4 → ℚ)) = 6

 


 

@[book "exr:wedge-lean-dependent"]
def WedgeLeanDependent : Prop :=
  ∀ (M N : Type) [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
    (f : M [⋀^Fin 3]→ₗ[ℚ] N) (v : Fin 3 → M), ¬LinearIndependent ℚ v → f v = 0

 


end Math3.Exercises.A2

end

section
namespace Math3.Solutions.A2

open Math3.Exercises.A2

 

@[book "exr:wedge-lean-finrank"]
theorem wedgeLeanFinrank : WedgeLeanFinrank := by
  rw [WedgeLeanFinrank, exteriorPower.finrank_eq, Module.finrank_fin_fun]
  rfl

 

@[book "exr:wedge-lean-dependent"]
theorem wedgeLeanDependent : WedgeLeanDependent := by
  intro M N _ _ _ _ f v h
  exact f.map_linearDependent v h

end Math3.Solutions.A2

end
