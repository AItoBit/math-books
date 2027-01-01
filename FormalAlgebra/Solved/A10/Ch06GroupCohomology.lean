/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Mathlib.FieldTheory.Galois.Notation
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Math3.Core

section


namespace Math3.Exercises.A10

 

@[book "exr:grco-lean-hilbert"]
def GrcoLeanHilbert : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] (f : Gal(L/K) → Lˣ),
    (∀ g h, f (g * h) = g • f h * f g) → ∃ b : Lˣ, ∀ g, g • b / b = f g

 


end Math3.Exercises.A10

end

section
namespace Math3.Solutions.A10

open Math3.Exercises.A10

 

@[book "exr:grco-lean-hilbert"]
theorem grcoLeanHilbert : GrcoLeanHilbert := by
  delta GrcoLeanHilbert
  intro K L _ _ _ _ f hf
  exact groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units f hf

end Math3.Solutions.A10

end
