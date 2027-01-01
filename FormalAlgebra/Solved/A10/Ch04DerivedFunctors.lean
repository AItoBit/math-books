/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Mathlib.CategoryTheory.Abelian.RightDerived
import Math3.Core

section


universe u v

open CategoryTheory

namespace Math3.Exercises.A10

 

@[book "exr:drvf-lean-zero"]
def DrvfLeanZero : Prop :=
  ∀ (C D : Type u) [Category.{v} C] [Category.{v} D] [Abelian C] [Abelian D]
    [EnoughInjectives C] (F : C ⥤ D) [F.Additive] [Limits.PreservesFiniteLimits F],
    Nonempty (F.rightDerived 0 ≅ F)

 


end Math3.Exercises.A10

end

section
universe u v

open CategoryTheory

namespace Math3.Solutions.A10

open Math3.Exercises.A10

 

@[book "exr:drvf-lean-zero"]
theorem drvfLeanZero : DrvfLeanZero.{u, v} := by
  delta DrvfLeanZero
  intro C D _ _ _ _ _ F _ _
  exact ⟨F.rightDerivedZeroIsoSelf⟩

end Math3.Solutions.A10

end
