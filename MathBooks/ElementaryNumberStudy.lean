import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

import Mathlib.Tactic.LinearCombination

import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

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

/-!
# Congruences with explicit certificates

This supplement develops the Chinese remainder construction for two
coprime moduli supplied with a Bezout certificate. It also gives a
linear congruence witness and a simple square-root lifting identity.
The certificates make the hypotheses and the resulting witnesses
available to the kernel.
-/

namespace ElementaryNumberStudy

def CertCong (m a b : ℤ) : Prop := m ∣ a-b

theorem certCong_refl (m a : ℤ) : CertCong m a a := by
  simp [CertCong]

theorem certCong_symm {m a b : ℤ} (h : CertCong m a b) :
    CertCong m b a := by
  rcases h with ⟨k, hk⟩
  exact ⟨-k, by linear_combination -hk⟩

theorem certCong_trans {m a b c : ℤ} (h : CertCong m a b)
    (g : CertCong m b c) : CertCong m a c := by
  rcases h with ⟨k, hk⟩
  rcases g with ⟨l, hl⟩
  exact ⟨k+l, by linear_combination hk+hl⟩

theorem certCong_add {m a b c d : ℤ} (h : CertCong m a b)
    (g : CertCong m c d) : CertCong m (a+c) (b+d) := by
  rcases h with ⟨k, hk⟩
  rcases g with ⟨l, hl⟩
  exact ⟨k+l, by linear_combination hk+hl⟩

theorem certCong_mul {m a b c d : ℤ} (h : CertCong m a b)
    (g : CertCong m c d) : CertCong m (a*c) (b*d) := by
  rcases h with ⟨k, hk⟩
  rcases g with ⟨l, hl⟩
  exact ⟨k*c+b*l, by linear_combination c*hk+b*hl⟩

/-!
**Existence and uniqueness**

Given integers u and v with m u + n v = 1, the value
a + m u (b-a) has the prescribed residues modulo m and n.
Any two solutions differ by a multiple of the product.
-/

theorem certCRT_exists (m n u v a b : ℤ) (h : m*u+n*v=1) :
    ∃ x : ℤ, CertCong m x a ∧ CertCong n x b := by
  refine ⟨a+m*u*(b-a), ?_, ?_⟩
  · exact ⟨u*(b-a), by ring⟩
  · refine ⟨(a-b)*v, ?_⟩
    linear_combination (b-a)*h

theorem certCRT_unique (m n u v x y : ℤ) (h : m*u+n*v=1)
    (hm : CertCong m x y) (hn : CertCong n x y) :
    CertCong (m*n) x y := by
  rcases hm with ⟨k, hk⟩
  rcases hn with ⟨l, hl⟩
  refine ⟨u*l+v*k, ?_⟩
  linear_combination (m*u)*hl + (n*v)*hk - (x-y)*h

theorem certLinear_solve (a m d u v b : ℤ) (h : a*u+m*v=d)
    (hb : d ∣ b) : ∃ x : ℤ, CertCong m (a*x) b := by
  rcases hb with ⟨k, hk⟩
  refine ⟨u*k, -v*k, ?_⟩
  rw [hk, ← h]
  ring

/-!
**Lifting a square root**

If x²-D = m c and 2 x u + m v = 1, the corrected value
x-m c u is a root modulo m². This identity supplies one step
of lifting. Iteration and convergence require further arguments.
-/

theorem certSquare_lift (D x m c u v : ℤ) (hc : x^2-D=m*c)
    (hu : 2*x*u+m*v=1) : (m^2) ∣ ((x-m*c*u)^2-D) := by
  refine ⟨c*v+c^2*u^2, ?_⟩
  have he : 1-2*x*u=m*v := by linarith
  calc
    (x-m*c*u)^2-D = (x^2-D)-2*x*m*c*u+m^2*c^2*u^2 := by ring
    _ = m*c*(1-2*x*u)+m^2*c^2*u^2 := by rw [hc]; ring
    _ = m^2*(c*v+c^2*u^2) := by rw [he]; ring

theorem certSquare_example : (25 : ℤ) ∣ ((2-5*1*(-1))^2+1) := by
  norm_num

end ElementaryNumberStudy

/-!
# Orders, reciprocity and prime bounds

Euler's totient counts the residue classes coprime to a modulus.
For coprime moduli the Chinese remainder theorem makes the count
multiplicative. For a prime power, the excluded residues are exactly
the multiples of the prime.

The following statements reuse the corresponding Mathlib proofs.
They provide the standard results needed for the source chapters on
primitive roots, quadratic reciprocity and Chebyshev's bounds.
They do not supply a new proof of those Mathlib results.
-/

namespace ElementaryNumberStudy

theorem nt_totient_coprime (m n : ℕ) (h : m.Coprime n) :
    (m*n).totient = m.totient*n.totient :=
  Nat.totient_mul h

theorem nt_totient_prime (p : ℕ) (hp : p.Prime) :
    p.totient = p-1 := Nat.totient_prime hp

theorem nt_totient_prime_power (p : ℕ) (hp : p.Prime) (n : ℕ) :
    (p^(n+1)).totient = p^n*(p-1) :=
  Nat.totient_prime_pow_succ hp n

theorem nt_totient_even (n : ℕ) (hn : 2 < n) :
    Even n.totient := Nat.totient_even hn

theorem nt_fermat_little (p a : ℕ) (hp : p.Prime)
    (ha : a.Coprime p) : a^(p-1) ≡ 1 [MOD p] :=
  Nat.ModEq.pow_card_sub_one_eq_one hp ha

theorem nt_bertrand (n : ℕ) (hn : n ≠ 0) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ 2*n :=
  Nat.exists_prime_lt_and_le_two_mul n hn

theorem nt_quadratic_reciprocity (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp : p ≠ 2) (hq : q ≠ 2) :
    legendreSym q p = (-1)^(p/2*(q/2)) * legendreSym p q :=
  legendreSym.quadratic_reciprocity' hp hq

theorem nt_reciprocity_one_mod_four (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp : p % 4 = 1) (hq : q ≠ 2) :
    legendreSym q p = legendreSym p q :=
  legendreSym.quadratic_reciprocity_one_mod_four hp hq

end ElementaryNumberStudy
