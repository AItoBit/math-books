/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Mathlib.RepresentationTheory.Character
import Math3.Core

section


universe u

namespace Math3.Exercises.A8

 

@[book "exr:bpq-lean"]
def BpqLean : Prop :=
  ∀ (k G V : Type u) [Field k] [Group G] [Finite G] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ρ : Representation k G V) (g h : G),
      IsIntegral ℤ (ρ.character g * ρ.character h + ρ.character (g * h))

 


end Math3.Exercises.A8

end

section
universe u

namespace Math3.Solutions.A8

open Math3.Exercises.A8

 

@[book "exr:bpq-lean"]
theorem bpqLean : BpqLean.{u} := by
  delta BpqLean
  intro k G V _ _ _ _ _ _ ρ g h
  exact ((ρ.isIntegral_character g).mul (ρ.isIntegral_character h)).add
    (ρ.isIntegral_character (g * h))

end Math3.Solutions.A8

end
