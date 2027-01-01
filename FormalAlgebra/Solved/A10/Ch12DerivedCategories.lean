/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Math3.Core

section


universe u v w

open CategoryTheory

namespace Math3.Exercises.A10

 

@[book "exr:dcat-lean-localization"]
def DcatLeanLocalization : Prop :=
  ∀ (C : Type u) [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
    (K L : CochainComplex C ℤ) (f : K ⟶ L) [QuasiIso f], IsIso (DerivedCategory.Q.map f)

 


end Math3.Exercises.A10

end

section
universe u v w

open CategoryTheory

namespace Math3.Solutions.A10

open Math3.Exercises.A10

 

@[book "exr:dcat-lean-localization"]
theorem dcatLeanLocalization : DcatLeanLocalization.{u, v, w} := by
  delta DcatLeanLocalization
  intro C _ _ _ K L f _
  rw [DerivedCategory.isIso_Q_map_iff_quasiIso]
  infer_instance

end Math3.Solutions.A10

end
