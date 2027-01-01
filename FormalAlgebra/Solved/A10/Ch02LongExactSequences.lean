/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
import Math3.Core

section


universe u v

open CategoryTheory

namespace Math3.Exercises.A10

 

@[book "exr:lexh-lean-cone"]
def LexhLeanCone : Prop :=
  ∀ (V : Type u) [Category.{v} V] [Abelian V] (A B : CochainComplex V ℤ) (f : A ⟶ B),
    (CochainComplex.mappingCone f).Acyclic → QuasiIso f

 


end Math3.Exercises.A10

end

section
universe u v

open CategoryTheory

namespace Math3.Solutions.A10

open Math3.Exercises.A10

 

@[book "exr:lexh-lean-cone"]
theorem lexhLeanCone : LexhLeanCone.{u, v} := by
  delta LexhLeanCone
  intro V _ _ A B f h
  rw [← HomologicalComplex.mem_quasiIso_iff,
    ← HomotopyCategory.quotient_map_mem_quasiIso_iff,
    HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic]
  exact ObjectProperty.trW.mk _
    (HomotopyCategory.mappingCone_triangleh_distinguished f)
    ((HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic _).2 h)

end Math3.Solutions.A10

end
