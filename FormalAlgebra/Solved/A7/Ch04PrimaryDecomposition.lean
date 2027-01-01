/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Mathlib.RingTheory.Ideal.IsPrimary
import Math3.Core

section


namespace Math3.Exercises.A7

 

@[book "exr:pdec-lean"]
def PdecLean : Prop :=
  ∀ (R : Type*) [CommRing R] {I : Ideal R}, I.IsPrimary → I.radical.IsPrime

 


end Math3.Exercises.A7

end

section
namespace Math3.Solutions.A7

open Math3.Exercises.A7

 

@[book "exr:pdec-lean"]
theorem pdecLean : PdecLean := by
  delta PdecLean
  intro R _ I hI
  exact Ideal.isPrime_radical hI

end Math3.Solutions.A7

end
