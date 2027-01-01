/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Mathlib.FieldTheory.AbelRuffini
import Math3.Core

section


open Polynomial

namespace Math3.Exercises.A5

 

@[book "exr:kumm-lean-x5-minus-2"]
def KummLeanX5Minus2 : Prop :=
  Group.IsSolvable ((X ^ 5 - C (2 : ℚ)).Gal)

 


end Math3.Exercises.A5

end

section
open Polynomial

namespace Math3.Solutions.A5

open Math3.Exercises.A5

 

@[book "exr:kumm-lean-x5-minus-2"]
theorem kummLeanX5Minus2 : KummLeanX5Minus2 := by
  delta KummLeanX5Minus2
  exact gal_X_pow_sub_C_isSolvable 5 2

end Math3.Solutions.A5

end
