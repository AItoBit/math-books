/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Mathlib.GroupTheory.Perm.Cycle.Type
import Math3.Core

section


namespace Math3.Exercises.A8

 

@[book "exr:symr-lean-inverse"]
def SymrLeanInverse : Prop :=
  ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)), IsConj σ σ⁻¹

 


end Math3.Exercises.A8

end

section
namespace Math3.Solutions.A8

open Math3.Exercises.A8

 

@[book "exr:symr-lean-inverse"]
theorem symrLeanInverse : SymrLeanInverse := by
  delta SymrLeanInverse
  intro n σ
  exact Equiv.Perm.isConj_iff_cycleType_eq.mpr (Equiv.Perm.cycleType_inv σ).symm

end Math3.Solutions.A8

end
