/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Math3.Core

section


universe u v

open CategoryTheory

namespace Math3.Exercises.A10

 

@[book "exr:chcx-lean-homotopy"]
def ChcxLeanHomotopy : Prop :=
  ∀ (V : Type u) [Category.{v} V] [Abelian V] (A B : CochainComplex V ℤ) (f g : A ⟶ B),
    Homotopy f g → ∀ i : ℤ, HomologicalComplex.homologyMap f i = HomologicalComplex.homologyMap g i

 


end Math3.Exercises.A10

end

section
universe u v

open CategoryTheory

namespace Math3.Solutions.A10

open Math3.Exercises.A10

 

@[book "exr:chcx-lean-homotopy"]
theorem chcxLeanHomotopy : ChcxLeanHomotopy.{u, v} := by
  delta ChcxLeanHomotopy
  intro V _ _ A B f g h i
  exact h.homologyMap_eq i

end Math3.Solutions.A10

end
