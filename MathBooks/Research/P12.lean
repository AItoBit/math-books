import Std
import Lean

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option doc.verso true
set_option doc.verso.suggestions false
set_option maxHeartbeats 3000000

namespace P12

/-!
# Schramm-Loewner Evolution and Liouville Quantum Gravity

Research study draft · 2026

Real Möbius transformations preserve the upper half-plane when
their determinant is positive. This draft proves the algebraic
identities behind that fact using integer coordinates and
denominator-cleared expressions. Stochastic Loewner evolution
and Liouville quantum gravity require substantial further theory.
-/

/-!
# 1. Complex coordinates

Write a complex number as a pair of integers. This ring
captures the polynomial identities used below.

Exercise 1. Compute the squared modulus of 3+4i.
-/
abbrev Z := Int × Int
def normSq (z : Z) : Int := z.1*z.1 + z.2*z.2
def mul (z w : Z) : Z := (z.1*w.1-z.2*w.2, z.1*w.2+z.2*w.1)
def conj (z : Z) : Z := (z.1,-z.2)
theorem exercise_norm : normSq (3,4) = 25 := by decide

/-!
# 2. Modulus

The squared modulus is multiplicative. The cross terms cancel
when the real and imaginary components are squared.

Exercise 2. Verify multiplicativity for two sample numbers.
-/
theorem norm_mul (z w : Z) : normSq (mul z w) = normSq z * normSq w := by
  simp [normSq, mul] <;> grind
theorem exercise_norm_mul : normSq (mul (1,2) (3,4)) = 125 := by decide

/-!
# 3. Conjugation

Multiplying a number by its conjugate gives a real number
whose real component is the squared modulus.

Exercise 3. Check conjugation twice.
-/
theorem conjugate_twice (z : Z) : conj (conj z) = z := by
  cases z
  simp [conj]
theorem conjugate_product (z : Z) : mul z (conj z) = (normSq z,0) := by
  simp [mul, conj, normSq] <;> grind
theorem exercise_conjugate : conj (2,3) = (2,-3) := rfl

/-!
# 4. Möbius coefficients

A real fractional linear map has four coefficients. Its
determinant distinguishes orientation-preserving transformations.
We work with numerator and denominator before division.

Exercise 4. The identity map has determinant one.
-/
structure Mob where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr
def det (m : Mob) : Int := m.a*m.d - m.b*m.c
def ident : Mob := ⟨1,0,0,1⟩
theorem exercise_det : det ident = 1 := by decide

/-!
# 5. Numerators and denominators

For a point z, the fractional linear expression is
(a z+b)/(c z+d). Multiplying by the conjugate of the
denominator makes the imaginary component explicit.

Exercise 5. Compute the numerator and denominator at a point.
-/
def numerator (m : Mob) (z : Z) : Z := (m.a*z.1 + m.b, m.a*z.2)
def denominator (m : Mob) (z : Z) : Z := (m.c*z.1 + m.d, m.c*z.2)
def cleared (m : Mob) (z : Z) : Z :=
  mul (numerator m z) (conj (denominator m z))
theorem exercise_den : denominator ⟨1,0,2,1⟩ (3,4) = (7,8) := by decide

/-!
# 6. The imaginary component

The imaginary component of the cleared numerator is the
original imaginary component times the determinant.
This identity is central to the upper-half-plane property.

Exercise 6. Check a determinant-one example.
-/
theorem imaginary_cleared (m : Mob) (z : Z) :
    (cleared m z).2 = det m * z.2 := by
  simp [cleared, mul, numerator, denominator, conj, det] <;> grind
theorem exercise_imaginary : (cleared ⟨1,1,0,1⟩ (2,3)).2 = 3 := by decide

/-!
# 7. Positive imaginary part

When the determinant and imaginary coordinate are positive,
the cleared imaginary coordinate is positive. Division by
the positive squared denominator preserves its sign.

Exercise 7. Establish positivity of the numerator.
-/
theorem upper_preserved (m : Mob) (z : Z) (hm : 0 < det m) (hz : 0 < z.2) :
    0 < (cleared m z).2 := by
  rw [imaginary_cleared]
  exact Int.mul_pos hm hz

theorem exercise_upper (m : Mob) (z : Z) (hm : det m = 1) (hz : 0 < z.2) :
    0 < (cleared m z).2 := upper_preserved m z (by omega) hz

/-!
# 8. Composition

Composition of fractional linear maps corresponds to
multiplication of their coefficient matrices.

Exercise 8. Compose two translations.
-/
def compose (m n : Mob) : Mob :=
  ⟨m.a*n.a + m.b*n.c, m.a*n.b + m.b*n.d,
   m.c*n.a + m.d*n.c, m.c*n.b + m.d*n.d⟩
theorem det_compose (m n : Mob) : det (compose m n) = det m * det n := by
  simp [det, compose] <;> grind
theorem exercise_translation : compose ⟨1,2,0,1⟩ ⟨1,3,0,1⟩ = ⟨1,5,0,1⟩ := by decide

/-!
# 9. Composition preserves orientation

A product of positive determinants is positive.
Thus successive orientation-preserving maps have the same property.

Exercise 9. Compose two positive-determinant maps.
-/
theorem compose_positive (m n : Mob) (hm : 0 < det m) (hn : 0 < det n) :
    0 < det (compose m n) := by
  rw [det_compose]
  exact Int.mul_pos hm hn
theorem exercise_compose (m n : Mob) (hm : det m = 1) (hn : det n = 1) :
    det (compose m n) = 1 := by rw [det_compose, hm, hn]; decide

/-!
# 10. Scope

These identities describe deterministic transformations of
the half-plane. SLE adds a random driving process and a
Loewner differential equation. LQG introduces a random
geometry requiring a separate construction.

Exercise 10. Positive determinants remain positive after composition.
-/
theorem exercise_positive (m n : Mob) (hm : 0 < det m) (hn : 0 < det n) :
    0 < det (compose m n) := compose_positive _ _ hm hn

end P12
