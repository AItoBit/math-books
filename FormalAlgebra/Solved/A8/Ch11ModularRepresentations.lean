/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.ZMod.Basic
import Math3.Core

section


universe u

namespace Math3.Exercises.A8

 

@[book "exr:modr-frobenius-lean"]
def ModrFrobeniusLean : Prop :=
  (∀ (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (x y : R),
    (x + y) ^ p = x ^ p + y ^ p) ∧
    (∀ (p : ℕ) [Fact p.Prime] (x y : ZMod p), (x + y) ^ p = x ^ p + y ^ p) ∧
      ∀ p : ℕ, (p : ZMod p) = 0

 


end Math3.Exercises.A8

end

section
universe u

namespace Math3.Solutions.A8

open Math3.Exercises.A8

 

@[book "exr:modr-frobenius-lean"]
theorem modrFrobeniusLean : ModrFrobeniusLean.{u} := by
  delta ModrFrobeniusLean
  refine ⟨fun R _ p _ _ x y => ?_, fun p _ x y => ?_, fun p => ZMod.natCast_self p⟩
  · rw [add_pow_char]
  · rw [add_pow_char]

end Math3.Solutions.A8

end
