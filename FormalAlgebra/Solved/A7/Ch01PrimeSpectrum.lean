/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Mathlib.RingTheory.Nilpotent.Lemmas
import Math3.Core

section


namespace Math3.Exercises.A7

 

@[book "exr:prsp-lean"]
def PrspLean : Prop :=
  ∀ (R : Type*) [CommRing R], nilradical R = sInf {J : Ideal R | J.IsPrime}

 


end Math3.Exercises.A7

end

section
namespace Math3.Solutions.A7

open Math3.Exercises.A7

 

@[book "exr:prsp-lean"]
theorem prspLean : PrspLean := by
  delta PrspLean
  intro R _
  exact nilradical_eq_sInf R

end Math3.Solutions.A7

end
