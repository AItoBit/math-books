/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Mathlib.FieldTheory.Galois.Infinite
import Math3.Core

section


universe u v

namespace Math3.Exercises.A5

 

@[book "exr:igal-lean"]
def IgalLean : Prop :=
  ∀ (k : Type u) (K : Type v) [Field k] [Field K] [Algebra k K] [IsGalois k K]
    (L M : IntermediateField k K), L.fixingSubgroup = M.fixingSubgroup → L = M

 


end Math3.Exercises.A5

end

section
universe u v

namespace Math3.Solutions.A5

open Math3.Exercises.A5

 

@[book "exr:igal-lean"]
theorem igalLean : IgalLean.{u, v} := by
  delta IgalLean
  intro k K _ _ _ _ L M h
  rw [← InfiniteGalois.fixedField_fixingSubgroup L, h, InfiniteGalois.fixedField_fixingSubgroup M]

end Math3.Solutions.A5

end
