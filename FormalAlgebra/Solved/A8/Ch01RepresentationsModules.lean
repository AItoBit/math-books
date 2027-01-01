/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Mathlib.RepresentationTheory.Basic
import Math3.Core

section


universe u

namespace Math3.Exercises.A8

 

@[book "exr:rgal-lean-inverse"]
def RgalLeanInverse : Prop :=
  ∀ (k G V : Type u) [CommRing k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (g : G), ρ g⁻¹ * ρ g = 1

 


end Math3.Exercises.A8

end

section
universe u

namespace Math3.Solutions.A8

open Math3.Exercises.A8

 

@[book "exr:rgal-lean-inverse"]
theorem rgalLeanInverse : RgalLeanInverse.{u} := by
  delta RgalLeanInverse
  intro k G V _ _ _ _ ρ g
  rw [← map_mul, inv_mul_cancel, map_one]

end Math3.Solutions.A8

end
