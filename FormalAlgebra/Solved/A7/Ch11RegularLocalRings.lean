/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Mathlib.RingTheory.Ideal.Cotangent
import Math3.Core

section


namespace Math3.Exercises.A7

open IsLocalRing

 

@[book "exr:rlr-lean"]
def RlrLean : Prop :=
  ∀ (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R],
    Module.finrank (ResidueField R) (CotangentSpace R) = 0 ↔ IsField R

 


end Math3.Exercises.A7

end

section
namespace Math3.Solutions.A7

open Math3.Exercises.A7

open IsLocalRing

 

@[book "exr:rlr-lean"]
theorem rlrLean : RlrLean := by
  delta RlrLean
  intro R _ _ _
  exact finrank_cotangentSpace_eq_zero_iff

end Math3.Solutions.A7

end
