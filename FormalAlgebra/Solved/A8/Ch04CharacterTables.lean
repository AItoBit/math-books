/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Mathlib.GroupTheory.GroupAction.CardCommute
import Math3.Core

section


universe u

namespace Math3.Exercises.A8

 

@[book "exr:ctab-lean-commuting"]
def CtabLeanCommuting : Prop :=
  ∀ (G : Type u) [Group G] [Finite G],
    Nat.card {p : G × G // Commute p.1 p.2} = Nat.card (ConjClasses G) * Nat.card G

 


end Math3.Exercises.A8

end

section
universe u

namespace Math3.Solutions.A8

open Math3.Exercises.A8

 

@[book "exr:ctab-lean-commuting"]
theorem ctabLeanCommuting : CtabLeanCommuting.{u} := by
  delta CtabLeanCommuting
  intro G _ _
  exact card_comm_eq_card_conjClasses_mul_card G

end Math3.Solutions.A8

end
