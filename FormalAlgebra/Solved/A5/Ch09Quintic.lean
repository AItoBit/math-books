/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Mathlib.GroupTheory.Solvable
import Mathlib.SetTheory.Cardinal.Basic
import Math3.Core

section


namespace Math3.Exercises.A5

 

@[book "exr:quin-lean-s5"]
def QuinLeanS5 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ¬Group.IsSolvable (Equiv.Perm (Fin n))

 


end Math3.Exercises.A5

end

section
namespace Math3.Solutions.A5

open Math3.Exercises.A5

 

@[book "exr:quin-lean-s5"]
theorem quinLeanS5 : QuinLeanS5 := by
  delta QuinLeanS5
  intro n hn
  refine Equiv.Perm.not_isSolvable (Fin n) ?_
  rw [Cardinal.mk_fin]
  exact_mod_cast hn

end Math3.Solutions.A5

end
