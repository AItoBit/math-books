/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Mathlib.RingTheory.HopkinsLevitzki
import Math3.Core

section


namespace Math3.Exercises.A7

 

@[book "exr:nart-lean"]
def NartLean : Prop :=
  ∀ (R : Type*) [CommRing R], IsArtinianRing R ↔ IsNoetherianRing R ∧ Ring.KrullDimLE 0 R

 


end Math3.Exercises.A7

end

section
namespace Math3.Solutions.A7

open Math3.Exercises.A7

 

@[book "exr:nart-lean"]
theorem nartLean : NartLean := by
  delta NartLean
  intro R _
  exact isArtinianRing_iff_isNoetherianRing_krullDimLE_zero

end Math3.Solutions.A7

end
