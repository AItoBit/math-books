/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Mathlib.RepresentationTheory.Maschke
import Math3.Core

section


universe u

namespace Math3.Exercises.A8

 

@[book "exr:msk-lean"]
def MskLean : Prop :=
  ∀ (k G V : Type u) [Field k] [Group G] [Finite G] [NeZero (Nat.card G : k)]
    [AddCommGroup V] [Module (MonoidAlgebra k G) V] (p : Submodule (MonoidAlgebra k G) V),
      ∃ q : Submodule (MonoidAlgebra k G) V, IsCompl p q

 


end Math3.Exercises.A8

end

section
universe u

namespace Math3.Solutions.A8

open Math3.Exercises.A8

 

@[book "exr:msk-lean"]
theorem mskLean : MskLean.{u} := by
  delta MskLean
  intro k G V _ _ _ _ _ _ p
  exact MonoidAlgebra.Submodule.exists_isCompl p

end Math3.Solutions.A8

end
