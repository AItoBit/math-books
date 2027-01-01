/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Mathlib.Algebra.Field.Rat
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.NormNum
import Math3.Core

section


open Polynomial

namespace Math3.Exercises.A5

 

@[book "exr:sepn-lean-separable"]
def SepnLeanSeparable : Prop :=
  (X ^ 3 - C (2 : ℚ)).Separable

 


end Math3.Exercises.A5

end

section
open Polynomial

namespace Math3.Solutions.A5

open Math3.Exercises.A5

 

@[book "exr:sepn-lean-separable"]
theorem sepnLeanSeparable : SepnLeanSeparable := by
  delta SepnLeanSeparable
  exact separable_X_pow_sub_C (2 : ℚ) (by norm_num) (by norm_num)

end Math3.Solutions.A5

end
