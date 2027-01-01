/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Math3.Core

section


namespace Math3.Exercises.A5

 

@[book "exr:cycl-lean-phi12"]
def CyclLeanPhi12 : Prop :=
  (Polynomial.cyclotomic 12 ℚ).natDegree = 4

 


end Math3.Exercises.A5

end

section
namespace Math3.Solutions.A5

open Math3.Exercises.A5

 

@[book "exr:cycl-lean-phi12"]
theorem cyclLeanPhi12 : CyclLeanPhi12 := by
  delta CyclLeanPhi12
  rw [Polynomial.natDegree_cyclotomic]
  decide

end Math3.Solutions.A5

end
