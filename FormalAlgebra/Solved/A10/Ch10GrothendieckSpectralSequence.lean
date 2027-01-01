/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Math3.Core

section


universe u

open CategoryTheory Limits groupCohomology

namespace Math3.Exercises.A10

 

@[book "exr:grss-lean-restriction"]
def GrssLeanRestriction : Prop :=
  ∀ (k G : Type u) [CommRing k] [Group G] (A : Rep k G) (S : Subgroup G) [S.Normal],
    IsZero (H1InfRes A S).X₁ → Mono (H1InfRes A S).g

 


end Math3.Exercises.A10

end

section
universe u

open CategoryTheory Limits groupCohomology

namespace Math3.Solutions.A10

open Math3.Exercises.A10

 

@[book "exr:grss-lean-restriction"]
theorem grssLeanRestriction : GrssLeanRestriction.{u} := by
  delta GrssLeanRestriction
  intro k G _ _ A S _ h
  exact (H1InfRes_exact A S).mono_g (h.eq_of_src _ _)

end Math3.Solutions.A10

end
