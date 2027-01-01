/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.ZMod.Basic
import Math3.Core

section


namespace Math3.Exercises.A10

 

@[book "exr:exto-lean"]
def ExtoLean : Prop :=
  ∀ (m n : ℕ) [NeZero n], Nat.card {x : ZMod n // m • x = 0} = Nat.gcd m n

 


end Math3.Exercises.A10

end

section
namespace Math3.Solutions.A10

open Math3.Exercises.A10

 

@[book "exr:exto-lean"]
theorem extoLean : ExtoLean := by
  delta ExtoLean
  intro m n _
  have h := IsAddCyclic.card_nsmulAddMonoidHom_ker (G := ZMod n) m
  rw [Nat.card_zmod] at h
  rw [Nat.gcd_comm, ← h]
  rfl

end Math3.Solutions.A10

end
