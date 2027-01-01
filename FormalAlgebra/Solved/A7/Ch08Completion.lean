/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Mathlib.RingTheory.Filtration
import Math3.Core

section


namespace Math3.Exercises.A7

 

@[book "exr:acmp-lean"]
def AcmpLean : Prop :=
  ∀ (R : Type*) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (I : Ideal R),
    I ≠ ⊤ → ⨅ n : ℕ, I ^ n = ⊥

 


end Math3.Exercises.A7

end

section
namespace Math3.Solutions.A7

open Math3.Exercises.A7

 

@[book "exr:acmp-lean"]
theorem acmpLean : AcmpLean := by
  delta AcmpLean
  intro R _ _ _ I h
  exact I.iInf_pow_eq_bot_of_isLocalRing h

end Math3.Solutions.A7

end
