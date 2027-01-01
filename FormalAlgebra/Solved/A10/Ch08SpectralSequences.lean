/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Mathlib.Algebra.Homology.SpectralSequence.Basic
import Math3.Core

section


universe u v

open CategoryTheory Limits

namespace Math3.Exercises.A10

 

@[book "exr:spsq-lean-row"]
def SpsqLeanRow : Prop :=
  ∀ (C : Type u) [Category.{v} C] [Abelian C] (E : E₂CohomologicalSpectralSequence C),
    (∀ pq : ℤ × ℤ, pq.2 ≠ 0 → IsZero ((E.page 2).X pq)) →
      ∀ pq pq' : ℤ × ℤ, (E.page 2).d pq pq' = 0

 


end Math3.Exercises.A10

end

section
universe u v

open CategoryTheory Limits

namespace Math3.Solutions.A10

open Math3.Exercises.A10

 

@[book "exr:spsq-lean-row"]
theorem spsqLeanRow : SpsqLeanRow.{u, v} := by
  delta SpsqLeanRow
  intro C _ _ E h pq pq'
  by_cases h1 : pq.2 = 0
  · by_cases h2 : pq'.2 = 0
    · refine (E.page 2).shape _ _ fun hr => ?_
      have h3 := congrArg Prod.snd (show pq + (2, 1 - 2) = pq' from hr)
      simp [h1, h2] at h3
    · exact (h _ h2).eq_of_tgt _ _
  · exact (h _ h1).eq_of_src _ _

end Math3.Solutions.A10

end
