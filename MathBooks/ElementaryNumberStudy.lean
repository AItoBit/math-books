import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option warningAsError true
namespace ElementaryNumberStudy

/-!
# Elementary Number Theory

**## 1. Divisibility as a certificate**

To show that one integer divides another, exhibit a multiplier. Such
certificates can be combined by addition and multiplication. This
viewpoint works even when the integers are negative and helps explain
why congruences are compatible with arithmetic.

This 2026 study draft develops selected elementary results. Full
coverage of the source remains pending.-/

theorem divides_sum (d a b : ℤ) (ha : d ∣ a) (hb : d ∣ b) : d ∣ a+b := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  exact ⟨u+v, by ring⟩

theorem divides_difference (d a b : ℤ) (ha : d ∣ a) (hb : d ∣ b) : d ∣ a-b := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  exact ⟨u-v, by ring⟩

theorem divides_linear (d a b u v : ℤ) (ha : d ∣ a) (hb : d ∣ b) :
    d ∣ u*a+v*b := by
  obtain ⟨s, rfl⟩ := ha
  obtain ⟨t, rfl⟩ := hb
  exact ⟨u*s+v*t, by ring⟩

/-!
**## 2. Congruences and powers**

Write a ≡ b modulo d when d divides a-b. If a and b are congruent,
then their powers are congruent. The difference of powers has a
factor a-b, which supplies the divisibility certificate.-/

theorem congruent_product (d a b c e : ℤ) (h : d ∣ a-b) (g : d ∣ c-e) :
    d ∣ a*c-b*e := by
  have h₁ : d ∣ (a-b)*c := dvd_mul_of_dvd_left h _
  have h₂ : d ∣ b*(c-e) := dvd_mul_of_dvd_right g _
  have he : a*c-b*e = (a-b)*c + b*(c-e) := by ring
  rw [he]
  exact dvd_add h₁ h₂

theorem congruent_power (d a b : ℤ) (h : d ∣ a-b) (n : ℕ) :
    d ∣ a^n-b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact congruent_product d (a^n) (b^n) a b ih h

theorem square_difference (a b : ℤ) : a^2-b^2 = (a-b)*(a+b) := by ring

/-!
**## 3. Pell-type equations**

For Q(x,y)=x²-Dy², multiplying expressions of the form x+y√D
suggests a way to compose solutions. The identity below is valid over
the integers without constructing a square root.-/

def norm (D x y : ℤ) : ℤ := x^2-D*y^2

theorem norm_compose (D x y u v : ℤ) :
    norm D (x*u+D*y*v) (x*v+y*u) = norm D x y * norm D u v := by
  unfold norm
  ring

theorem pell_step (x y : ℤ) (h : norm 2 x y = 1) :
    norm 2 (3*x+4*y) (2*x+3*y) = 1 := by
  have he : norm 2 (3*x+4*y) (2*x+3*y) = norm 2 x y := by
    unfold norm
    ring
  rw [he, h]

theorem pell_start : norm 2 3 2 = 1 := by norm_num [norm]

/-!
**### Worked problems**

For D=2, the pair (3,2) has norm 1. Applying pell\_step gives
(17,12), whose norm is 289-288=1. Iteration generates solutions.
The identity alone does not classify all positive solutions.

For the congruence 7 ≡ 2 mod 5, use the certificate 7-2=5.
The square difference is 49-4=45, divisible by 5. The general
power theorem supplies the same conclusion for every exponent.

**### Coverage**

The source is Duc-Tam Nguyen, *Math 3.0, T1: Elementary Number
Theory*, version 0.1.89 (2026), CC BY-NC-SA 4.0. Primitive roots,
quadratic reciprocity, sums of squares, prime bounds and factoring
require further development. This independent prose and code are
distributed under CC BY-NC-SA 4.0.-/
end ElementaryNumberStudy

/-!

**## 4. Units and modular cancellation**

For a positive modulus m, a residue class represented by a is a unit
exactly when gcd(a,m)=1. Bézout's identity supplies integers u,v with
ua+vm=1, so u is an inverse modulo m. Conversely, if au≡1 mod m,
every common divisor of a and m divides 1. This gives a practical
criterion for cancellation: multiply both sides by the inverse.

For example, 3·4=12≡1 mod 11, so multiplication by 4 cancels
multiplication by 3. Modulo 12, 3·0 and 3·4 are both zero, so
cancellation fails. The obstruction is the common divisor 3.

**### Problems with solutions**

1. Find the inverse of 7 modulo 20. Since 3·7=21, the inverse is 3.
2. Solve 6x≡3 mod 12. There is no solution, because 6 divides
   every value of 6x and does not divide 3.
3. Solve 6x≡6 mod 12. Dividing the integer relation by 6 gives
   x≡1 mod 2. Thus the residues 1, 3, 5, 7, 9 and 11 work.

These arguments are explanatory prose. The displayed Lean declarations
cover the divisibility certificates and power identities in Sections 1–3.
-/
