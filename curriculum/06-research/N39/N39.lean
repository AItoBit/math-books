import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

open scoped BigOperators
noncomputable section
namespace N39

/-!
# Rational Approximation

A study edition on continued-fraction determinants · 2026

Continued fractions produce neighboring rational approximants
whose cross-determinant has absolute value one. This edition
proves the recurrence behind that property and derives the
spacing and mediant identities. The analytic approximation
theorems and metric theory remain to be formalized.
-/

/-!
# 1. Numerators and denominators

Write a candidate fraction as a pair of real coordinates. For
continued-fraction convergents these coordinates are integers,
but the determinant identities hold over the reals as well.

Exercise 1. Expand the cross-determinant.
-/
abbrev Vec := ℝ × ℝ
def det (u v : Vec) : ℝ := u.1*v.2 - v.1*u.2

theorem det_self (u : Vec) : det u u = 0 := by
  simp [det]

theorem det_swap (u v : Vec) : det v u = -det u v := by
  unfold det
  ring

/-!
# 2. One continued-fraction step

A new numerator and denominator are obtained by multiplying
the current pair by the next partial quotient and adding the
previous pair. The old current pair becomes the previous pair.

Exercise 2. Compute the new determinant.
-/
abbrev State := Vec × Vec
def advance (a : ℝ) (s : State) : State :=
  ((a*s.1.1+s.2.1, a*s.1.2+s.2.2), s.1)

theorem advance_det (a : ℝ) (s : State) :
    det (advance a s).1 (advance a s).2 = -det s.1 s.2 := by
  unfold advance det
  ring

/-!
# 3. Iterating the recurrence

Each step changes the sign of the determinant. After a list
of partial quotients, the sign depends on the parity of the
list length.

Exercise 3. Prove the determinant recurrence by induction.
-/
def run : List ℝ → State → State
  | [], s => s
  | a :: as, s => run as (advance a s)

theorem run_det (as : List ℝ) (s : State) :
    det (run as s).1 (run as s).2 = (-1 : ℝ)^as.length * det s.1 s.2 := by
  induction as generalizing s with
  | nil => simp [run]
  | cons a as ih =>
    rw [run, ih, advance_det, List.length_cons, pow_succ]
    ring

theorem run_unit_det (as : List ℝ) (s : State) (hs : det s.1 s.2 = 1) :
    det (run as s).1 (run as s).2 = (-1 : ℝ)^as.length := by
  rw [run_det, hs, mul_one]

/-!
# 4. Alternating orientation

The sign of the determinant alternates. Squaring removes
the sign and expresses the unit determinant condition without
a parity case split.

Exercise 4. Prove the squared identity.
-/
theorem run_det_square (as : List ℝ) (s : State) (hs : det s.1 s.2 = 1) :
    (det (run as s).1 (run as s).2)^2 = 1 := by
  rw [run_unit_det as s hs, ← pow_mul, Nat.mul_comm as.length 2, pow_mul]
  norm_num

theorem det_abs_of_square (d : ℝ) (h : d^2 = 1) : |d| = 1 := by
  have ha := sq_abs d
  have hn := abs_nonneg d
  nlinarith

theorem run_det_abs (as : List ℝ) (s : State) (hs : det s.1 s.2 = 1) :
    |det (run as s).1 (run as s).2| = 1 :=
  det_abs_of_square _ (run_det_square as s hs)

/-!
# 5. Spacing of adjacent fractions

For nonzero denominators, the difference of the fractions
is their cross-determinant divided by the product of their
denominators.

Exercise 5. Clear the denominators.
-/
def value (u : Vec) : ℝ := u.1 / u.2

theorem difference (u v : Vec) (hu : u.2 ≠ 0) (hv : v.2 ≠ 0) :
    value u - value v = det u v / (u.2*v.2) := by
  unfold value det
  field_simp [hu, hv]

theorem unit_spacing (u v : Vec) (hu : u.2 ≠ 0) (hv : v.2 ≠ 0)
    (hd : |det u v| = 1) :
    |value u - value v| = 1 / |u.2*v.2| := by
  rw [difference u v hu hv, abs_div, hd]

/-!
# 6. Positive denominators

If the denominators are positive, their product is positive.
The absolute value in the spacing formula can then be removed.

Exercise 6. Simplify the spacing.
-/
theorem positive_spacing (u v : Vec) (hu : 0 < u.2) (hv : 0 < v.2)
    (hd : |det u v| = 1) :
    |value u - value v| = 1 / (u.2*v.2) := by
  rw [unit_spacing u v (ne_of_gt hu) (ne_of_gt hv) hd,
      abs_of_pos (mul_pos hu hv)]

/-!
# 7. The mediant

The mediant adds the two numerators and the two denominators.
With positive denominators its value lies between the original
fractions whenever those fractions are ordered.

Exercise 7. Prove the two strict inequalities.
-/
def mediant (u v : Vec) : Vec := (u.1+v.1, u.2+v.2)

theorem mediant_between (u v : Vec) (hu : 0 < u.2) (hv : 0 < v.2)
    (h : value u < value v) :
    value u < value (mediant u v) ∧ value (mediant u v) < value v := by
  have hd : u.1*v.2 < v.1*u.2 :=
    (div_lt_div_iff₀ hu hv).mp h
  constructor
  · apply (div_lt_div_iff₀ hu (add_pos hu hv)).2
    dsimp [mediant] at *
    nlinarith
  · apply (div_lt_div_iff₀ (add_pos hu hv) hv).2
    dsimp [mediant] at *
    nlinarith

/-!
# 8. Denominator growth

Positive partial quotients preserve positivity of the current
denominator when the previous denominator is nonnegative.
The recurrence also gives a direct lower bound.

Exercise 8. Bound the new denominator.
-/
theorem advance_den_positive (a : ℝ) (s : State)
    (ha : 0 < a) (hc : 0 < s.1.2) (hp : 0 ≤ s.2.2) :
    0 < (advance a s).1.2 := by
  exact add_pos_of_pos_of_nonneg (mul_pos ha hc) hp

theorem advance_den_bound (a : ℝ) (s : State) (ha : 1 ≤ a)
    (hc : 0 ≤ s.1.2) :
    s.1.2 + s.2.2 ≤ (advance a s).1.2 := by
  have h := mul_le_mul_of_nonneg_right ha hc
  change s.1.2 + s.2.2 ≤ a*s.1.2+s.2.2
  linarith

/-!
# 9. A numerical example

Starting from adjacent pairs with unit determinant, a short
sequence of partial quotients illustrates the sign change.
The example can be checked by direct normalization.

Exercise 9. Evaluate two steps.
-/
def initial : State := ((1,1), (0,1))

theorem initial_det : det initial.1 initial.2 = 1 := by
  norm_num [initial, det]

theorem example_two : run [2,3] initial = ((7,10),(2,3)) := by
  norm_num [run, advance, initial]

theorem example_spacing :
    |value (7,10) - value (2,3)| = (1:ℝ)/30 := by
  norm_num [value]

/-!
# 10. Dirichlet approximation

The pigeonhole principle gives a rational approximation with a
controlled denominator. Mathlib supplies the pigeonhole argument.
Here we derive the familiar strict inverse-square estimate from
its quantitative form. The denominator of a rational is positive
and the fraction is in lowest terms.

Exercise 10. Establish the strict estimate.
-/
theorem dirichlet_square (x : ℝ) (n : ℕ) (hn : 0 < n) :
    ∃ q : ℚ, q.den ≤ n ∧ |x - (q : ℝ)| < 1 / (q.den : ℝ)^2 := by
  obtain ⟨q, hq, hqn⟩ := Real.exists_rat_abs_sub_le_and_den_le x hn
  refine ⟨q, hqn, lt_of_le_of_lt hq ?_⟩
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hdn : (q.den : ℝ) ≤ n := by exact_mod_cast hqn
  apply one_div_lt_one_div_of_lt (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hdn (le_of_lt hd)]

/-!
# 11. Simultaneous approximation

For several real numbers a single denominator can approximate
all coordinates at once. The price is a denominator bound that
grows with the dimension. The following statement uses the
simultaneous pigeonhole theorem from Mathlib.

Exercise 11. Specialize the bound to two coordinates.
-/
theorem simultaneous_pair (x : Fin 2 → ℝ) (n : ℕ) (hn : 0 < n) :
    ∃ (j : Fin 2 → ℤ) (k : ℕ), 0 < k ∧ k ≤ n^2 ∧
      ∀ i, |(k : ℝ) * x i - (j i : ℝ)| < 1 / (n : ℝ) := by
  exact Real.exists_pi_nat_abs_mul_sub_lt x hn

/-!
# 12. Irrationality and infinitely many approximants

The inverse-square condition distinguishes irrational numbers
from rational numbers when it holds for infinitely many reduced
fractions. For a rational number only finitely many reduced
fractions satisfy the strict inequality. Mathlib establishes both
directions of this characterization.

Exercise 12. Obtain infinitude from irrationality and recover
irrationality from infinitude.
-/
theorem good_approximants_infinite (x : ℝ) (hx : Irrational x) :
    {q : ℚ | |x - (q : ℝ)| < 1 / (q.den : ℝ)^2}.Infinite := by
  exact Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hx

theorem irrational_of_good_approximants (x : ℝ)
    (h : {q : ℚ | |x - (q : ℝ)| < 1 / (q.den : ℝ)^2}.Infinite) :
    Irrational x := by
  exact (Real.infinite_rat_abs_sub_lt_one_div_den_sq_iff_irrational x).mp h

/-!
# 13. Concatenating continued-fraction steps

A list of partial quotients can be split into two blocks. Running
the first block and then the second gives the same state as running
the concatenation. This permits checkpoints in a computation.

Exercise 13. Prove the concatenation law by induction on the first block.
-/
theorem run_append (as bs : List ℝ) (s : State) :
    run (as ++ bs) s = run bs (run as s) := by
  induction as generalizing s with
  | nil => simp [run]
  | cons a as ih => simpa [run] using ih (advance a s)

/-!
# 14. Determinants of sums

The cross-determinant is linear in its first argument. In
particular, adding the two vectors to form a mediant preserves
the determinant against either endpoint.

Exercise 14. Compute the determinant of a mediant against its right endpoint.
-/
theorem mediant_det_right (u v : Vec) :
    det (mediant u v) v = det u v := by
  unfold det mediant
  ring

/-!
# 15. Weighted averages and mediants

The value of a mediant is the weighted mean of the two values,
with weights given by their denominators. Positive denominators
make these weights positive and their normalized sum equal to one.

Exercise 15. Derive the weighted-average formula by clearing denominators.
-/
theorem mediant_weighted (u v : Vec) (hu : 0 < u.2) (hv : 0 < v.2) :
    value (mediant u v) =
      (u.2 * value u + v.2 * value v) / (u.2 + v.2) := by
  unfold value mediant
  field_simp [ne_of_gt hu, ne_of_gt hv, ne_of_gt (add_pos hu hv)]

/-!
# 16. Bounds from denominator information

When the determinant has absolute value one, lower bounds on
positive denominators give an upper bound on the spacing.
For instance denominators three and ten give spacing one thirtieth.

Exercise 16. Prove the bound from separate denominator estimates.
-/
theorem spacing_bound (u v : Vec) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hu : a ≤ u.2) (hv : b ≤ v.2)
    (hd : |det u v| = 1) :
    |value u - value v| ≤ 1 / (a*b) := by
  rw [positive_spacing u v (lt_of_lt_of_le ha hu) (lt_of_lt_of_le hb hv) hd]
  exact one_div_le_one_div_of_le (mul_pos ha hb)
    (mul_le_mul hu hv (le_of_lt hb) (le_of_lt (lt_of_lt_of_le ha hu)))

/-!
# 17. Scope

These estimates apply to arbitrary real coordinate pairs with
positive denominators. The integer structure of genuine
continued fractions and the convergence of their infinite
expansions require additional development.
-/

end N39
