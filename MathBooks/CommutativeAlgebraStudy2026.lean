import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Ring

/-!
# Ideals and radical membership

A selective study edition for Duc-Tam Nguyen, *Math 3.0*, A7,
*Commutative Algebra*, version 0.1.93 (2026). Source and adaptation are
licensed CC BY-NC-SA 4.0. The prose and exercises are newly written.
-/
namespace AItoBit.CommutativeAlgebraStudy2026

variable {R : Type*} [CommRing R]

/-!
## 1. Comparing ideals

To prove an inclusion of ideals, take an arbitrary member of the
smaller ideal and establish membership in the larger one. Products
of ideals encode sums of products, while intersections require both
membership conditions.
-/
theorem intersectionTest (I J K : Ideal R) :
    I ≤ J ⊓ K ↔ I ≤ J ∧ I ≤ K := le_inf_iff

theorem absorbDifference (I : Ideal R) {x y : R}
    (hx : x ∈ I) (hy : y ∈ I) (a b : R) :
    a*x-b*y ∈ I := I.sub_mem (I.mul_mem_left a hx) (I.mul_mem_left b hy)

theorem congruentProduct (I : Ideal R) {a b c d : R}
    (h : a-b ∈ I) (k : c-d ∈ I) : a*c-b*d ∈ I := by
  have he : a*c-b*d = c*(a-b)+b*(c-d) := by ring
  rw [he]
  exact I.add_mem (I.mul_mem_left c h) (I.mul_mem_left b k)

/-! Exercise. Congruent elements have congruent cubes modulo an ideal. -/
theorem exerciseCube (I : Ideal R) {x y : R} (h : x-y ∈ I) :
    x^3-y^3 ∈ I := by
  have he : x^3-y^3 = (x^2+x*y+y^2)*(x-y) := by ring
  rw [he]
  exact I.mul_mem_left _ h

/-!
## 2. Radicals

An element belongs to the radical of an ideal when some natural power
belongs to the ideal. Larger powers remain in the ideal, so witnesses
can be enlarged when two membership arguments need a common exponent.
-/
theorem powerStillIn (I : Ideal R) {x : R} {n : ℕ}
    (h : x^n ∈ I) (m : ℕ) : x^(n+m) ∈ I := by
  rw [pow_add]
  exact I.mul_mem_right _ h

theorem radicalWitness (I : Ideal R) {x : R} {n : ℕ}
    (h : x^n ∈ I) : x ∈ I.radical := ⟨n, h⟩

theorem radicalPower (I : Ideal R) {x : R} (h : x ∈ I.radical) (m : ℕ) :
    x^(m+1) ∈ I.radical := by
  rw [pow_succ]
  exact I.radical.mul_mem_left _ h

theorem radicalFromPower (I : Ideal R) {x : R} {n : ℕ}
    (h : x^n ∈ I.radical) : x ∈ I.radical := by
  obtain ⟨m, hm⟩ := h
  exact ⟨n*m, by simpa only [pow_mul] using hm⟩

theorem radicalMonotonicity {I J : Ideal R} (h : I ≤ J) :
    I.radical ≤ J.radical := Ideal.radical_mono h

theorem radicalTwice (I : Ideal R) : I.radical.radical = I.radical :=
  Ideal.radical_idem I

/-! Exercise. Two square-zero elements have sum with cube zero. -/
theorem exerciseNilpotentSum {x y : R} (hx : x^2 = 0) (hy : y^2 = 0) :
    (x+y)^3 = 0 := by
  have he : (x+y)^3 = x^2*(x+3*y)+y^2*(3*x+y) := by ring
  rw [he, hx, hy]
  simp

/-!
## 3. Prime ideals

Primality makes membership of a product a disjunction. This is the
ideal-theoretic analogue of the absence of zero divisors in a quotient.
-/
theorem primeProduct (I : Ideal R) [I.IsPrime] {x y : R}
    (h : x*y ∈ I) : x ∈ I ∨ y ∈ I := (inferInstance : I.IsPrime).mem_or_mem h

theorem primePower (I : Ideal R) [I.IsPrime] {x : R} (n : ℕ)
    (h : x^n ∈ I) : x ∈ I := by
  exact (inferInstance : I.IsPrime).mem_of_pow_mem n h

theorem primeRadical (I : Ideal R) [I.IsPrime] : I.radical ≤ I := by
  intro x hx
  obtain ⟨n, hn⟩ := hx
  exact primePower I n hn

end AItoBit.CommutativeAlgebraStudy2026
