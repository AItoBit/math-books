/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Mathlib.RingTheory.Polynomial.HilbertPoly
import Math3.Core

section


namespace Math3.Exercises.A7

 

@[book "exr:hsam-lean"]
def HsamLean : Prop :=
  ∀ (F : Type*) [Field F] [CharZero F] (p : Polynomial F) (d : ℕ),
    ∃! h : Polynomial F, ∃ N : ℕ, ∀ n > N,
      PowerSeries.coeff n (p * PowerSeries.invOneSubPow F d : PowerSeries F) = h.eval (n : F)

 


end Math3.Exercises.A7

end

section
namespace Math3.Solutions.A7

open Math3.Exercises.A7

 

@[book "exr:hsam-lean"]
theorem hsamLean : HsamLean := by
  delta HsamLean
  intro F _ _ p d
  exact Polynomial.existsUnique_hilbertPoly p d

end Math3.Solutions.A7

end
