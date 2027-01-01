import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace MathBooks.StochasticCalculus

/-!
# Stochastic Calculus

Undergraduate draft, 2026. The first chapter uses real algebra and finite sums.
Basic probability will be needed when the increments are random.

## 1. What a squared-increment sum measures

A recorder takes readings 2, 5 and 4. In a single step from the first reading
to the last, the squared displacement is 4. With the middle reading included,
the squared increments are 9 and 1, which sum to 10. Refining a partition can
change a squared-increment sum in either direction. A split into increments
of the same sign decreases the sum, while opposite signs increase it.

**Proposition 1.1.** If the endpoints are a and c and the middle value is b,
the old sum minus the refined sum is twice the product of the increments.
Write c − a as (b − a) + (c − b), expand the square, and cancel the two
squared terms.
-/

theorem split_variation (a b c : ℝ) :
    (c - a)^2 - ((b - a)^2 + (c - b)^2) = 2 * (b - a) * (c - b) := by
  ring

/-!
The next identity explains why squared increments occur in calculus with rough
paths. On each step the change in the square splits into a linear term and a
quadratic correction. The linear term uses the value at the left endpoint.

**Proposition 1.2.** For a starting value a and an increment h, the change in
the square is 2ah + h². Expand (a + h)² and subtract a².

**Theorem 1.3.** Over n successive steps, the same correction is the sum of the
squared increments. For zero steps both sides vanish. In the induction step,
subtract and add the square at the previous endpoint, apply the induction
hypothesis to the old steps, and use Proposition 1.2 on the last step. The two
finite sums each acquire one new term.
-/

theorem square_increment (a h : ℝ) :
    (a + h)^2 - a^2 = 2 * a * h + h^2 := by
  ring

theorem discrete_square_formula (x : ℕ → ℝ) (n : ℕ) :
    (x n)^2 - (x 0)^2 =
      (∑ i ∈ Finset.range n, 2 * x i * (x (i + 1) - x i)) +
      ∑ i ∈ Finset.range n, (x (i + 1) - x i)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h : (x (n + 1))^2 - (x n)^2 =
        2 * x n * (x (n + 1) - x n) + (x (n + 1) - x n)^2 := by
      ring
    calc
      _ = ((x n)^2 - (x 0)^2) + ((x (n + 1))^2 - (x n)^2) := by ring
      _ = _ := by rw [ih, h]; ring

/-!
**Exercise 1.4.** For equally spaced increments of size h, compute the total
squared increment over n steps.

**Hint.** Every term of the finite sum has the same value.

**Solution.** Rewriting all increments as h leaves n copies of h².
The natural number n is regarded as a real scalar on the right.
-/

theorem variation_eq_of_constant_increment (x : ℕ → ℝ) (n : ℕ) (h : ℝ)
    (hx : ∀ i, x (i + 1) - x i = h) :
    (∑ i ∈ Finset.range n, (x (i + 1) - x i)^2) = (n : ℝ) * h^2 := by
  simp [hx, nsmul_eq_mul]

/-!
## 2. Two paths and the mixed correction

Suppose two recorders track the same underlying signal. Their increments can
have the same sign repeatedly, making the sum of their products positive.
This sum is the mixed analogue of the squared-increment correction. At the
level of individual steps it is the portion of the product change that is
quadratic in the increments.

**Theorem 2.1.** The product change along two paths is the sum of a left-point
term for each path and the mixed correction. To see the single-step identity,
write both right endpoints as their left endpoints plus their increments and
expand the product. For the finite sum, cancel all intermediate endpoint
products. Lean performs the cancellation by induction, separating the final
step at each stage.
-/

theorem discrete_product_formula (x y : ℕ → ℝ) (n : ℕ) :
    x n * y n - x 0 * y 0 = ∑ i ∈ Finset.range n,
      (x i * (y (i + 1) - y i) + y i * (x (i + 1) - x i) +
        (x (i + 1) - x i) * (y (i + 1) - y i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    ring

end MathBooks.StochasticCalculus
