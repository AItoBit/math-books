import MathBooks.RationalApproximation

set_option warningAsError true

namespace ArithmeticTranscendence

open RationalApproximation

/-!
# Arithmetic of Transcendence

**## 1. Polynomial values as certificates**

A real number is algebraic over the rationals when a nonzero rational
polynomial vanishes there. An integer polynomial can be used after clearing
denominators. The elementary obstruction behind the Liouville method is that
a nonzero integer cannot have absolute value strictly between zero and one.

For a quadratic polynomial, homogenization makes this obstruction explicit.
If x = a/b, multiplying the polynomial value by b squared produces an integer.
This chapter develops that calculation and a resulting lower bound.-/

/-- Homogenization of a quadratic with integer coefficients. -/
def quadratic (u v w a b : ℤ) : ℤ := u * a^2 + v * a * b + w * b^2

theorem quadratic_scale (u v w a b : ℤ) (hb : (b : ℝ) ≠ 0) :
    (b : ℝ)^2 * ((u : ℝ) * ((a : ℝ) / b)^2 +
      (v : ℝ) * ((a : ℝ) / b) + w) = (quadratic u v w a b : ℤ) := by
  unfold quadratic
  push_cast
  field_simp

theorem quadratic_value_gap (u v w a b : ℤ) (hb : 0 < b)
    (hn : quadratic u v w a b ≠ 0) :
    1 / (b : ℝ)^2 ≤ |(u : ℝ) * ((a : ℝ) / b)^2 +
      (v : ℝ) * ((a : ℝ) / b) + w| := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hp : (0 : ℝ) < (b : ℝ)^2 := pow_pos hb' _
  apply (div_le_iff₀ hp).2
  rw [← abs_of_pos hp, ← abs_mul, mul_comm _ ((b : ℝ)^2),
      quadratic_scale u v w a b (ne_of_gt hb')]
  exact integer_gap _ hn

/-!
The hypothesis that the homogeneous value is nonzero matters. For example,
the polynomial X² - 1 vanishes at 1/1. No positive lower bound can hold at
that point. The estimate also does not yet bound the distance to a root.
For that we factor the difference of two polynomial values.

**## 2. From values to distances**

Suppose x² = D. The identity (a/b)² - D =
((a/b) - x)((a/b) + x) turns the preceding arithmetic obstruction into
a distance estimate once the second factor has an upper bound.-/

theorem root_factor (x y D : ℝ) (hx : x^2 = D) :
    y^2 - D = (y - x) * (y + x) := by rw [← hx]; ring

theorem root_distance (x y D : ℝ) (hx : x^2 = D) :
    |y^2 - D| = |y - x| * |y + x| := by rw [root_factor x y D hx, abs_mul]

theorem quadratic_root_bound (x : ℝ) (D a b : ℤ) (hx : x^2 = D)
    (hb : 0 < b) (hn : a^2 - D * b^2 ≠ 0) :
    1 / (b : ℝ)^2 ≤ |((a : ℝ) / b) - x| * |((a : ℝ) / b) + x| := by
  have h := quadratic_value_gap 1 0 (-D) a b hb
  have hn' : quadratic 1 0 (-D) a b ≠ 0 := by
    simpa [quadratic, sub_eq_add_neg] using hn
  have hh := h hn'
  simp only [Int.cast_one, Int.cast_zero, Int.cast_neg, one_mul, zero_mul,
    add_zero] at hh
  rw [← root_distance x _ _ hx]
  simpa [sub_eq_add_neg] using hh

/-!
A numerical illustration is the approximation 7/5 to the positive root
of 2. Its squared error is 1/25 in absolute value after applying the
quadratic polynomial. The arithmetic bound is exact for this example.

**## 3. Auxiliary expressions**

Transcendence arguments often build an auxiliary polynomial or function
whose value is constrained in two ways. The following identities isolate
some elementary algebra used in such constructions. They do not prove
the transcendence of e or pi.-/

theorem difference_of_powers (x y : ℝ) (n : ℕ) :
    x^(n+1) - y^(n+1) = (x-y) * ∑ i ∈ Finset.range (n+1), x^i * y^(n-i) := by
  simpa using ((Commute.all x y).mul_geom_sum₂ n.succ).symm

theorem auxiliary_cancellation (x y a b : ℝ) :
    a * (x+y)^2 + b * (x-y)^2 =
      (a+b)*x^2 + 2*(a-b)*x*y + (a+b)*y^2 := by ring

theorem vanishing_order_step (x a b : ℝ) (n : ℕ) :
    x^n * (a + x*b) = x^n*a + x^(n+1)*b := by rw [pow_succ]; ring

theorem factorial_denominator (n : ℕ) :
    ((n+1 : ℕ) : ℝ) * (n.factorial : ℝ) = ((n+1).factorial : ℝ) := by
  rw [Nat.factorial_succ]
  push_cast
  ring

/-!
**### Exercises and solutions**

1. Compute the homogenized value of X² - 2 at 7/5.
   The integer is 49 - 50 = -1.
2. Check the same value at 3/2. It is 9 - 8 = 1.
3. Explain why the factorization in Section 2 alone does not give a
   uniform lower bound for distance. The second factor needs control.-/

theorem example_quadratic : quadratic 1 0 (-2) 7 5 = -1 := by
  norm_num [quadratic]

theorem example_quadratic_above : quadratic 1 0 (-2) 3 2 = 1 := by
  norm_num [quadratic]

/-!
**### Scope and references**

For the full Liouville transcendence argument consult
Mathlib.NumberTheory.Transcendental.Liouville.Basic and
Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart.
This volume proves the displayed elementary identities and quadratic
estimate. The Lindemann–Weierstrass, Gelfond–Schneider and Baker
theorems remain outside its formal coverage.

The subject selection draws on Duc-Tam Nguyen, *Math 3.0, Volume T8:
Diophantine Approximation*, version 0.1.93 (2026), CC BY-NC-SA 4.0.
The exposition and proofs here were newly written.-/
end ArithmeticTranscendence

/-!
**## 4. A distance bound for quadratic irrationalities**

Suppose D is an integer and x is a real root of X²-D. Let a and b
be integers with b positive. The quantity a²-Db² is an integer.
If it is nonzero, its absolute value is at least one. Dividing by
b² and factoring gives

    1/b² ≤ |(a/b)²-D| = |a/b-x| |a/b+x|.

Suppose in addition |a/b-x|≤1. Then |a/b+x|≤1+2|x| by the
triangle inequality. The right side is bounded above by
(1+2|x|)|a/b-x|, so the distance is at least
1/(b²(1+2|x|)). The extra assumption ensures that the second factor
is controlled. If |a/b-x|>1, a lower bound can instead be obtained
directly by comparing 1 with the proposed bound.

The theorem quadratic\_root\_bound checks the factored inequality.
It deliberately requires the integer numerator to be nonzero.
For D=2, no rational number has square two, so this hypothesis holds
for every integer pair with b nonzero. A proof of irrationality
removes the need to check the hypothesis separately.

**### Worked example**

For a=7, b=5 and D=2, the integer is -1. Thus
|(7/5)²-2|=1/25 exactly. Since 7/5+√2 is between 2 and 3,
the actual distance is between 1/75 and 1/50. Numerically it is
about 0.0142. The arithmetic certificate is the integer -1.

**### Problems with solutions**

1. For a=3, b=2 and D=2, calculate the certificate.
   It is 9-8=1, so the squared-value error is 1/4.
2. Explain why a=2, b=2 and D=1 do not satisfy the nonzero
   hypothesis. The numerator is zero because the fraction is a root.
3. Replace a and b by 3a and 3b. The homogeneous value is multiplied
   by nine, and the denominator squared also gains a factor of nine.
   The rational value and its polynomial error remain unchanged.

**## 5. How auxiliary functions enter transcendence arguments**

The elementary gap estimate uses one polynomial. Classical
transcendence arguments construct auxiliary expressions with many
coefficients. The aim is to make the expression vanish to high order
at selected points while controlling its coefficients. Linear algebra
provides nonzero solutions to homogeneous systems when there are more
unknowns than independent constraints.

The dimension count is only one part of such an argument. An auxiliary
expression can vanish identically, or its value at a point of interest
can be zero. A useful proof must exclude the relevant degeneracy and
bound the analytic error. It must also track the arithmetic size of
the quantities introduced when denominators are cleared.

For instance, take P(X)=a(X+Y)²+b(X-Y)². Expanding gives
(a+b)X²+2(a-b)XY+(a+b)Y². Choosing a=-b cancels the square terms.
The theorem auxiliary\_cancellation verifies this calculation.
The example illustrates coefficient cancellation without establishing
a transcendence theorem.

**### Problems with solutions**

1. If a=b, the mixed term disappears. The result is 2a(X²+Y²).
2. If a=-b, the pure squares disappear. The result is 4aXY.
3. Explain why an identity between real values is not enough for
   transcendence. One also needs a nonzero integer quantity whose
   absolute value is forced below one.

**## 6. Reading the major results**

The Hermite–Lindemann and Lindemann–Weierstrass results concern
algebraic arguments of the exponential function. Gelfond–Schneider
concerns values of complex powers of algebraic numbers. Baker's
theory gives lower bounds for nonzero linear forms in logarithms
of algebraic numbers. Each requires careful hypotheses about the
numbers and, for complex logarithms, choices of branches.

These statements describe directions for later development.
Their full proofs are outside the verified scope of this draft.
-/
