/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import Math3.Core

section


universe u v

open CategoryTheory

namespace Math3.Exercises.A10

 

@[book "exr:resl-lean"]
def ReslLean : Prop :=
  ∀ (C : Type u) [Category.{v} C] [Abelian C] (X : C) (P Q : ProjectiveResolution X),
    Nonempty (HomotopyEquiv P.complex Q.complex)

 


end Math3.Exercises.A10

end

section
universe u v

open CategoryTheory

namespace Math3.Solutions.A10

open Math3.Exercises.A10

 

@[book "exr:resl-lean"]
theorem reslLean : ReslLean.{u, v} := by
  delta ReslLean
  intro C _ _ X P Q
  exact ⟨ProjectiveResolution.homotopyEquiv P Q⟩

end Math3.Solutions.A10

end
