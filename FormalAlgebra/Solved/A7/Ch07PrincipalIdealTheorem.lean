/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Math3.Core

section


namespace Math3.Exercises.A7

 

@[book "exr:kpit-lean"]
def KpitLean : Prop :=
  ∀ (R : Type*) [CommRing R] [IsNoetherianRing R] (x : R) (p : Ideal R),
    p ∈ (Ideal.span {x}).minimalPrimes → p.height ≤ 1

 


end Math3.Exercises.A7

end

section
namespace Math3.Solutions.A7

open Math3.Exercises.A7

 

@[book "exr:kpit-lean"]
theorem kpitLean : KpitLean := by
  delta KpitLean
  intro R _ _ x p hp
  exact Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ p hp

end Math3.Solutions.A7

end
