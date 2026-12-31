import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

set_option warningAsError true

namespace RationalApproximation

/-!
# Rational Approximation

**## 1. Distances between fractions**

A rational approximation has two costs. Its error measures proximity to the
target, while its denominator measures the size of the representation. Two
fractions with distinct values cannot be arbitrarily close once their
positive denominators are fixed. The integer cross difference is the reason.

This study edition develops a selection of foundational results in Lean 4.
The advanced results of the wider subject are described in the companion
volumes. The source and its verification status accompany the edition.-/

/-- The value of an integer fraction, interpreted in the reals. -/
noncomputable def fraction (a b : ℤ) : ℝ := (a : ℝ) / (b : ℝ)

theorem cross_difference (a b c d : ℤ) (hb : b ≠ 0) (hd : d ≠ 0) :
    fraction a b - fraction c d =
      ((a : ℝ) * d - (c : ℝ) * b) / ((b : ℝ) * d) := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  unfold fraction
  field_simp

/-!
The common denominator in the preceding identity need not be reduced.
For positive denominators the absolute value of the numerator is at least
one whenever it is nonzero. This gives a useful separation estimate.-/

theorem integer_gap (z : ℤ) (hz : z ≠ 0) : (1 : ℝ) ≤ |(z : ℝ)| := by
  have h : (1 : ℤ) ≤ |z| := by
    have hp : 0 < |z| := abs_pos.mpr hz
    omega
  exact_mod_cast h

theorem fraction_gap (a b c d : ℤ) (hb : 0 < b) (hd : 0 < d)
    (hne : a * d - c * b ≠ 0) :
    1 / ((b : ℝ) * d) ≤ |fraction a b - fraction c d| := by
  rw [cross_difference a b c d (ne_of_gt hb) (ne_of_gt hd), abs_div]
  have hp : 0 < (b : ℝ) * d := mul_pos (by exact_mod_cast hb) (by exact_mod_cast hd)
  rw [abs_of_pos hp]
  apply (div_le_div_iff_of_pos_right hp).2
  exact_mod_cast integer_gap (a * d - c * b) hne

/-!
For example, the fractions 5/7 and 3/4 differ by 1/28. Their cross
difference has absolute value one, so the estimate is attained. The
hypothesis about the cross difference is essential because equal fractions
can be written with different numerators and denominators.

**## 2. Error under rescaling**

Multiplication by a common denominator converts a rational error into a
distance from an integer. This change of scale is the starting point of
many pigeonhole arguments.-/

theorem scaled_error (x : ℝ) (a b : ℤ) (hb : (b : ℝ) ≠ 0) :
    |x - fraction a b| * |(b : ℝ)| = |x * b - a| := by
  rw [← abs_mul]
  congr 1
  unfold fraction
  field_simp

theorem error_translation (x y : ℝ) (a b : ℤ) (h : x = y) :
    |x - fraction a b| = |y - fraction a b| := by rw [h]

theorem approximation_shift (x : ℝ) (a b k : ℤ) (hb : (b : ℝ) ≠ 0) :
    (x + k) - fraction (a + k * b) b = x - fraction a b := by
  unfold fraction
  push_cast
  field_simp
  ring

/-!
A shift by an integer changes the numerator by a multiple of the
denominator. Hence any approximation to x gives one of the same error to
x+k. This reduces many questions to the unit interval.

**## 3. Pigeonholes and precision**

Dirichlet's principle gives a denominator bounded by N with distance to
an integer at most 1/(N+1). The theorem below uses Mathlib's verified
implementation of the pigeonhole proof. The next statement translates
that conclusion into a bound for a fraction. The import is recorded in
the source, so the dependence on Mathlib is visible.-/

theorem dirichlet_scale (x : ℝ) {a b : ℤ} (hb : 0 < b)
    {e : ℝ} (h : |x * b - a| ≤ e) :
    |x - fraction a b| ≤ e / (b : ℝ) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  apply (le_div_iff₀ hb').2
  rw [← abs_of_pos hb', scaled_error x a b (ne_of_gt hb')]
  exact h

theorem dirichlet_integer (x : ℝ) {n : ℕ} (hn : 0 < n) :
    ∃ j k : ℤ, 0 < k ∧ k ≤ n ∧ |(k : ℝ) * x - j| ≤ 1 / (n + 1) :=
  Real.exists_int_int_abs_mul_sub_le x hn

theorem dirichlet_rational (x : ℝ) {n : ℕ} (hn : 0 < n) :
    ∃ q : ℚ, |x - q| ≤ 1 / ((n + 1) * q.den) ∧ q.den ≤ n :=
  Real.exists_rat_abs_sub_le_and_den_le x hn

/-!
For irrational x the approximants with error below the reciprocal
square of their reduced denominator form an infinite set. The next
statement uses the verified Mathlib theorem. Legendre's criterion
recognizes sufficiently good approximants as convergents.-/

theorem infinite_approximants {x : ℝ} (hx : Irrational x) :
    {q : ℚ | |x - q| < 1 / (q.den : ℝ)^2}.Infinite :=
  Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hx

theorem legendre_criterion {x : ℝ} {q : ℚ}
    (h : |x - q| < 1 / (2 * (q.den : ℝ)^2)) :
    ∃ n, q = Real.convergent x n :=
  Real.exists_rat_eq_convergent h

theorem example_gap : |fraction 5 7 - fraction 3 4| = (1 : ℝ) / 28 := by
  norm_num [fraction]

/-!
**### Exercises and solutions**

1. Show that the error is invariant under integral translation.
   The proof is the identity approximation\_shift, followed by
   applying absolute value.
2. Show that the fractions 8/11 and 3/4 are separated by 1/44.
   Their cross difference is -1. Direct evaluation gives the bound.
3. Explain why the gap estimate cannot hold for 2/4 and 1/2.
   Their cross difference vanishes and their values agree.-/

theorem exercise_gap : |fraction 8 11 - fraction 3 4| = (1 : ℝ) / 44 := by
  norm_num [fraction]

theorem exercise_equal : fraction 2 4 = fraction 1 2 := by
  norm_num [fraction]

/-!
**## 4. Recurrence identities**

A continued fraction step replaces a pair of fractions by a new pair.
The determinant of their numerator and denominator columns changes sign.
This algebraic invariant explains why neighboring convergents are close
and why their numerator and denominator cannot share a factor larger
than one. Here we verify the determinant recurrence for integer data.-/

def step (a p q r s : ℤ) : ℤ × ℤ := (a * p + r, a * q + s)

theorem determinant_step (a p q r s : ℤ) :
    (step a p q r s).1 * q - p * (step a p q r s).2 = r * q - p * s := by
  unfold step
  ring

theorem determinant_neighbor (a p q r s : ℤ) :
    p * (step a p q r s).2 - (step a p q r s).1 * q = p * s - r * q := by
  unfold step
  ring

theorem neighbor_error (p q r s : ℝ) (hq : q ≠ 0) (hs : s ≠ 0) :
    p / q - r / s = (p * s - r * q) / (q * s) := by
  field_simp

/-!
If the determinant is one in absolute value, the last identity gives
an exact distance. This does not by itself prove that the fractions
are convergents of a particular real number. That conclusion requires
the continued fraction construction and its ordering properties.

**### Further reading**

Mathlib's Mathlib.NumberTheory.DiophantineApproximation.Basic contains
the full Dirichlet and Legendre statements. The source volume used for
the subject selection is Duc-Tam Nguyen, *Math 3.0, Volume T8:
Diophantine Approximation*, version 0.1.93 (2026), licensed
CC BY-NC-SA 4.0. This independent study edition uses newly written
exposition and proofs. See the accompanying license and coverage report.-/
end RationalApproximation

/-!
**## 5. The pigeonhole argument in detail**

Let x be real and let N be a positive integer. Place the N+1 fractional
parts of 0, x, 2x, ..., Nx around a circle of circumference one. Divide
the circle into N+1 arcs of equal length. Two points need not occupy
the same arc, so this observation alone does not give the desired
bound. A more direct argument uses N+1 points on the circle and sorts
them in cyclic order. The N+1 gaps, including the wraparound gap,
sum to one. At least one gap is at most 1/(N+1).

Choose the two indices at the ends of that gap. Their difference has
absolute value between 1 and N. Taking the positive difference k,
the displacement between the corresponding multiples of x is an
integer plus or minus the gap. Thus there is an integer j with
|kx-j| ≤ 1/(N+1). If two points coincide, the gap is zero and the
same conclusion follows immediately. Sorting the fractional parts
on the unit interval instead leads to the same argument with the
last gap split at the endpoints.

Divide by k to obtain an error at most 1/((N+1)k) for j/k.
If j/k reduces to a/b, then b divides k. Since b ≤ k, replacing k
by b weakens the bound and preserves it. This gives the rational
form of Dirichlet's theorem. The Lean declaration dirichlet\_rational
uses Mathlib's verified proof of this theorem.

**### Worked example**

For x = √2 and N = 5, take k = 5 and j = 7. The distance
|5√2-7| is about 0.0711, below 1/6. Dividing by 5 gives an error
about 0.0142. The exact error follows by multiplying √2-7/5
by √2+7/5, which yields 1/25.

**### Problems with solutions**

1. Why is k positive? The selected indices are distinct, and their
   positive difference is at most N. Taking the absolute difference
   changes the sign of the integer displacement if necessary.
2. What happens when x is an integer? All fractional parts are zero.
   Choosing k=1 and j=x gives error zero.
3. Why is the reduced denominator no larger than k? Reduction divides
   both numerator and denominator by their positive greatest common
   divisor. The resulting denominator is a positive divisor of k.

**## 6. Continued fractions as a sequence of transformations**

For a noninteger x, write x=a₀+u with a₀=floor(x) and 0<u<1.
Replace u by the reciprocal of a number greater than one. Iterating
this procedure gives x=\[a₀;a₁,a₂,...\]. For a rational number the
Euclidean algorithm terminates. For an irrational number no iterate
can be an integer, since reversing the transformations would express
the original value as a rational number.

For a finite list of partial quotients define p₋₁=1, q₋₁=0,
p₀=a₀ and q₀=1. For n≥1 set pₙ=aₙpₙ₋₁+pₙ₋₂ and similarly for q.
The determinant pₙqₙ₋₁-pₙ₋₁qₙ alternates between -1 and 1.
Indeed substituting the recurrence gives the negative of the previous
determinant. The initial determinant p₀q₋₁-p₋₁q₀ is -1.
This also proves that pₙ and qₙ are coprime. A common divisor would
divide both terms of the determinant and hence divide one.

For example, \[1;2,2,2\] produces the fractions 1, 3/2, 7/5 and 17/12.
The last two differ by 1/60. In general the distance between adjacent
convergents equals 1/(qₙqₙ₋₁) when both denominators are positive.
The theorem determinant\_step checks the algebraic recurrence.

A stronger recognition result is Legendre's criterion. If a reduced
rational q satisfies |x-q|<1/(2 den(q)²), then q occurs among the
convergents of x. The Lean declaration legendre\_criterion invokes
the corresponding Mathlib theorem. This criterion is sufficient.
Its converse with the same constant need not hold for every convergent.

**### Problem with solution**

Compute \[2;3,4\]. First \[2;3\]=7/3. Appending 4 gives
(4·7+2)/(4·3+1)=30/13. The determinant 30·3-7·13=-1
shows that the last two values differ by 1/39.
-/
