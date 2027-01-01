import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Rings and quotients

A selective study edition for Duc-Tam Nguyen, *Math 3.0*, A4,
*Rings*, version 0.1.89 (2026). Source and adaptation are licensed
CC BY-NC-SA 4.0. The explanations and exercises are newly written.
-/
namespace AItoBit.RingsStudy2026

/-!
## 1. Calculating without commuting

In a ring of matrices the order of factors matters. Distributing first
reveals the two mixed products in a square. Compare this with the
commutative formula in the next section.
-/
variable {R : Type*} [Ring R]

theorem squareExpansion (x y : R) :
    (x+y)^2 = x^2+x*y+y*x+y^2 := by noncomm_ring

theorem differenceOfSquares (x y : R) :
    (x-y)*(x+y) = x^2-y^2 + (x*y-y*x) := by noncomm_ring

theorem commutatorProduct (x y z : R) :
    x*(y*z) - (y*z)*x = (x*y-y*x)*z+y*(x*z-z*x) := by noncomm_ring

theorem commutingSquare (x y : R) (h : x*y = y*x) :
    (x+y)^2 = x^2+2*x*y+y^2 := by
  calc
    (x+y)^2 = x^2+x*y+y*x+y^2 := squareExpansion x y
    _ = x^2+2*x*y+y^2 := by rw [← h]; noncomm_ring

/-! Exercise. The factors x and 1-x commute even in a noncommutative ring.
Expand both products and collect the terms. -/
theorem exerciseComplement (x : R) : x*(1-x) = (1-x)*x := by noncomm_ring

/-!
## 2. Ring maps and their fibres

A homomorphism sends a difference to a difference. Thus two elements
have the same image precisely when their difference belongs to the kernel.
This is the additive version of the coset test for groups.
-/
variable {S : Type*} [Ring S]

theorem equalImages (f : R →+* S) (x y : R) :
    f x = f y ↔ f (x-y) = 0 := by rw [map_sub, sub_eq_zero]

theorem kernelLeft (f : R →+* S) {x : R} (h : f x = 0) (y : R) :
    f (y*x) = 0 := by simp [h]

theorem kernelRight (f : R →+* S) {x : R} (h : f x = 0) (y : R) :
    f (x*y) = 0 := by simp [h]

theorem kernelSum (f : R →+* S) {x y : R} (hx : f x = 0) (hy : f y = 0) :
    f (x+y) = 0 := by simp [hx, hy]

theorem kernelNeg (f : R →+* S) {x : R} (hx : f x = 0) :
    f (-x) = 0 := by simp [hx]

theorem injectiveFromKernel (f : R →+* S)
    (h : ∀ x, f x = 0 → x = 0) : Function.Injective f := by
  intro x y he
  exact sub_eq_zero.mp (h _ ((equalImages f x y).mp he))

/-! Exercise. If a ring map kills only zero, an equality in its image
can be pulled back. The proof uses the kernel criterion. -/
theorem exercisePullback (f : R →+* S) (h : ∀ x, f x = 0 → x = 0)
    {x y : R} (he : f x = f y) : x = y := injectiveFromKernel f h he

/-!
## 3. Ideals in a commutative ring

In the commutative setting an ideal is closed under multiplication by
an arbitrary ring element. Differences are particularly useful when
working with quotient classes.
-/
variable {A : Type*} [CommRing A]

theorem idealDifference (I : Ideal A) {x y : A} (hx : x ∈ I) (hy : y ∈ I) :
    x-y ∈ I := I.sub_mem hx hy

theorem idealAbsorbsPolynomial (I : Ideal A) {x : A} (hx : x ∈ I) (a b : A) :
    a*x+b*x ∈ I := I.add_mem (I.mul_mem_left a hx) (I.mul_mem_left b hx)

theorem idealPower (I : Ideal A) {x : A} (hx : x ∈ I) (n : ℕ) :
    x^(n+1) ∈ I := by
  rw [pow_succ]
  exact I.mul_mem_left _ hx

theorem idealCongruenceAdd (I : Ideal A) {a b c d : A}
    (h : a-b ∈ I) (k : c-d ∈ I) : (a+c)-(b+d) ∈ I := by
  have hh : (a+c)-(b+d) = (a-b)+(c-d) := by ring
  rw [hh]
  exact I.add_mem h k

theorem idealCongruenceMul (I : Ideal A) {a b c d : A}
    (h : a-b ∈ I) (k : c-d ∈ I) : a*c-b*d ∈ I := by
  have hh : a*c-b*d = c*(a-b)+b*(c-d) := by ring
  rw [hh]
  exact I.add_mem (I.mul_mem_left c h) (I.mul_mem_left b k)

/-! Exercise. Multiplication respects congruence modulo any ideal,
including the zero ideal. -/
theorem exerciseSquare (I : Ideal A) {x y : A} (h : x-y ∈ I) :
    x^2-y^2 ∈ I := by
  have hh : x^2-y^2 = (x+y)*(x-y) := by ring
  rw [hh]
  exact I.mul_mem_left _ h

end AItoBit.RingsStudy2026
