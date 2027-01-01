/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Mathlib.GroupTheory.DoubleCoset
import Math3.Core

section


universe u

namespace Math3.Exercises.A8

 

@[book "exr:mck-lean-double-coset"]
def MckLeanDoubleCoset : Prop :=
  ∀ (G : Type u) [Group G] (H K : Subgroup G) (a : G),
    a ∈ DoubleCoset.doubleCoset a (H : Set G) K

 


end Math3.Exercises.A8

end

section
universe u

namespace Math3.Solutions.A8

open Math3.Exercises.A8

 

@[book "exr:mck-lean-double-coset"]
theorem mckLeanDoubleCoset : MckLeanDoubleCoset.{u} := by
  delta MckLeanDoubleCoset
  intro G _ H K a
  exact DoubleCoset.mem_doubleCoset_self H K a

end Math3.Solutions.A8

end
