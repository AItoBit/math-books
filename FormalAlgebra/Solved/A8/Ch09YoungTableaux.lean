/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Mathlib.Combinatorics.Young.YoungDiagram
import Math3.Core

section


namespace Math3.Exercises.A8

 

@[book "exr:ytab-lean-transpose"]
def YtabLeanTranspose : Prop :=
  ∀ μ ν : YoungDiagram, μ.transpose = ν.transpose → μ = ν

 


end Math3.Exercises.A8

end

section
namespace Math3.Solutions.A8

open Math3.Exercises.A8

 

@[book "exr:ytab-lean-transpose"]
theorem ytabLeanTranspose : YtabLeanTranspose := by
  delta YtabLeanTranspose
  intro μ ν h
  rw [← YoungDiagram.transpose_transpose μ, h, YoungDiagram.transpose_transpose]

end Math3.Solutions.A8

end
