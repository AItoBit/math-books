/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Mathlib.CategoryTheory.Functor.Derived.RightDerived
import Math3.Core

section


universe u v

open CategoryTheory

namespace Math3.Exercises.A10

 

@[book "exr:tdrf-lean"]
def TdrfLean : Prop :=
  ∀ (C D H : Type u) [Category.{v} C] [Category.{v} D] [Category.{v} H] (F : C ⥤ H)
    (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W] (RF RF' : D ⥤ H)
    (α : F ⟶ L ⋙ RF) (β : F ⟶ L ⋙ RF') [RF.IsRightDerivedFunctor α W]
    [RF'.IsRightDerivedFunctor β W], Nonempty (RF ≅ RF')

 


end Math3.Exercises.A10

end

section
universe u v

open CategoryTheory

namespace Math3.Solutions.A10

open Math3.Exercises.A10

 

@[book "exr:tdrf-lean"]
theorem tdrfLean : TdrfLean.{u, v} := by
  delta TdrfLean
  intro C D H _ _ _ F L W _ RF RF' α β _ _
  exact ⟨Functor.rightDerivedUnique RF RF' α β W⟩

end Math3.Solutions.A10

end
