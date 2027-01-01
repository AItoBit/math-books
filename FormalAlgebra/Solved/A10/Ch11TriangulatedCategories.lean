/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Math3.Core

section


universe u v

open CategoryTheory Limits Pretriangulated

namespace Math3.Exercises.A10

 

@[book "exr:tria-lean"]
def TriaLean : Prop :=
  ∀ (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (T : Triangle C),
    T ∈ (distinguishedTriangles : Set (Triangle C)) → T.mor₁ ≫ T.mor₂ = 0

 


end Math3.Exercises.A10

end

section
universe u v

open CategoryTheory Limits Pretriangulated

namespace Math3.Solutions.A10

open Math3.Exercises.A10

 

@[book "exr:tria-lean"]
theorem triaLean : TriaLean.{u, v} := by
  delta TriaLean
  intro C _ _ _ _ _ _ T hT
  have h := contractible_distinguished T.obj₁
  obtain ⟨c, hc, _⟩ :=
    complete_distinguished_triangle_morphism _ _ h hT (𝟙 _) T.mor₁ rfl
  exact hc.symm.trans zero_comp

end Math3.Solutions.A10

end
