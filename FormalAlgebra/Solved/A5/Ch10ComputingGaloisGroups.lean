/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Mathlib.Algebra.CubicDiscriminant
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.NormNum
import Math3.Core

section


namespace Math3.Exercises.A5

 

@[book "exr:cgal-lean-cubic-disc"]
def CgalLeanCubicDisc : Prop :=
  (⟨1, 0, -3, 1⟩ : Cubic ℚ).discr = 81

 


end Math3.Exercises.A5

end

section
namespace Math3.Solutions.A5

open Math3.Exercises.A5

 

@[book "exr:cgal-lean-cubic-disc"]
theorem cgalLeanCubicDisc : CgalLeanCubicDisc := by
  delta CgalLeanCubicDisc
  norm_num [Cubic.discr]

end Math3.Solutions.A5

end
