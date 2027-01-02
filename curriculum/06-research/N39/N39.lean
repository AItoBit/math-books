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
# 13. Error bounds through an intermediate fraction

A rational approximation can be compared with a neighboring fraction
using the triangle inequality. If the neighbor is closer to the target
than a known error, the spacing formula bounds the error of the first
fraction as well.

Exercise 13. Transfer an error bound across a unit determinant edge.

Solution. Insert the neighboring value between the target and the first
value. Apply the triangle inequality and then the unit spacing formula.
-/
theorem error_transfer (x : ℝ) (u v : Vec) (hu : u.2 ≠ 0)
    (hv : v.2 ≠ 0) (hd : |det u v| = 1) :
    |x - value u| ≤ |x - value v| + 1 / |u.2 * v.2| := by
  calc
    |x - value u| ≤ |x - value v| + |value v - value u| :=
      abs_sub_le x (value v) (value u)
    _ = _ := by
      rw [abs_sub_comm (value v) (value u), unit_spacing u v hu hv hd]

/-!
# 14. A denominator bound for adjacent approximants

For positive denominators the product controls the spacing. If the
second denominator is at least the first, the spacing is at most the
inverse square of the first denominator.

Exercise 14. Prove the inverse-square spacing bound.

Solution. The product is at least the square of the smaller positive
denominator. Taking reciprocals reverses the inequality.
-/
theorem spacing_le_inverse_square (u v : Vec) (hu : 0 < u.2)
    (huv : u.2 ≤ v.2) (hd : |det u v| = 1) :
    |value u - value v| ≤ 1 / u.2^2 := by
  have hv : 0 < v.2 := lt_of_lt_of_le hu huv
  rw [positive_spacing u v hu hv hd]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left huv (le_of_lt hu)]

/-!
# 15. Bounds propagated along the recurrence

When the next partial quotient is at least one, the new denominator
is at least the sum of the preceding two. This yields a simple
monotonicity criterion when the previous denominator is nonnegative.

Exercise 15. Show that the current denominator cannot decrease.

Solution. Apply the sum bound and discard the nonnegative previous
denominator.
-/
theorem advance_den_nondecreasing (a : ℝ) (s : State)
    (ha : 1 ≤ a) (hc : 0 ≤ s.1.2) (hp : 0 ≤ s.2.2) :
    s.1.2 ≤ (advance a s).1.2 := by
  exact le_trans (le_add_of_nonneg_right hp) (advance_den_bound a s ha hc)

/-!
# 16. Quantitative simultaneous approximation

The two-coordinate pigeonhole theorem bounds both errors with one
denominator. Squaring the bound on the positive integer parameter
also gives a direct dimension-two denominator estimate.

Exercise 16. Recover a common denominator and its two error bounds.

Solution. Apply the simultaneous approximation theorem to the vector
whose entries are the two given real numbers.
-/
theorem simultaneous_two (x y : ℝ) (n : ℕ) (hn : 0 < n) :
    ∃ (j k : ℤ) (q : ℕ), 0 < q ∧ q ≤ n^2 ∧
      |(q : ℝ)*x - (j : ℝ)| < 1 / (n : ℝ) ∧
      |(q : ℝ)*y - (k : ℝ)| < 1 / (n : ℝ) := by
  obtain ⟨j, q, hq, hqn, hj⟩ := simultaneous_pair ![x, y] n hn
  exact ⟨j 0, j 1, q, hq, hqn, hj 0, hj 1⟩

/-!
# 17. Determinants at the mediant

Inserting the mediant preserves the cross-determinant on either
side. For positive denominators the two new intervals therefore
have lengths equal to the reciprocal products of their denominators
when the original determinant has absolute value one.

Exercise 17. Compute both cross-determinants.

Solution. Expand the numerator and denominator sums. The terms
involving the same endpoint cancel, leaving the original determinant.
-/
theorem det_left_mediant (u v : Vec) : det u (mediant u v) = det u v := by
  unfold det mediant
  ring

theorem det_mediant_right (u v : Vec) : det (mediant u v) v = det u v := by
  unfold det mediant
  ring

/-!
# 18. Spacing after subdivision

For a unit determinant the mediant splits the interval into two
pieces. Their lengths are obtained by applying the positive
spacing formula to each new pair.

Exercise 18. Find the distance from the left endpoint to the mediant.

Solution. The new denominator is positive and the determinant is
unchanged. Apply the unit spacing identity.
-/
theorem left_mediant_spacing (u v : Vec) (hu : 0 < u.2) (hv : 0 < v.2)
    (hd : |det u v| = 1) :
    |value u - value (mediant u v)| = 1 / (u.2 * (u.2 + v.2)) := by
  exact positive_spacing u (mediant u v) hu (add_pos hu hv)
    (by rw [det_left_mediant]; exact hd)

/-!
# 19. Concatenating continued-fraction steps

A list of partial quotients can be split into two blocks. Running
the first block and then the second gives the same state as running
the concatenation. This permits checkpoints in a computation.

Exercise 19. Prove the concatenation law by induction on the first block.

Solution. The empty first block leaves the state unchanged.
For a nonempty first block, both sides first advance by its head.
Apply the induction hypothesis to the remaining list at this new
state. This is why the starting state must vary in the induction.
-/
theorem run_append (as bs : List ℝ) (s : State) :
    run (as ++ bs) s = run bs (run as s) := by
  induction as generalizing s with
  | nil => simp [run]
  | cons a as ih => simpa [run] using ih (advance a s)

/-!
# 20. Weighted averages and mediants

The value of a mediant is the weighted mean of the two values,
with weights given by their denominators. Positive denominators
make these weights positive and their normalized sum equal to one.

Exercise 20. Derive the weighted-average formula by clearing denominators.

Solution. Multiplying each value by its positive denominator
recovers its numerator. Adding them and dividing by the sum of
the denominators gives the mediant. Thus the mediant of 1/2 and
2/5 is 3/7, closer to 2/5 because that endpoint has weight 5/7.
-/
theorem mediant_weighted (u v : Vec) (hu : 0 < u.2) (hv : 0 < v.2) :
    value (mediant u v) =
      (u.2 * value u + v.2 * value v) / (u.2 + v.2) := by
  unfold value mediant
  field_simp [ne_of_gt hu, ne_of_gt hv, ne_of_gt (add_pos hu hv)]

/-!
# 21. Bounds from denominator information

When the determinant has absolute value one, lower bounds on
positive denominators give an upper bound on the spacing.
For instance denominators three and ten give spacing one thirtieth.

Exercise 21. Prove the bound from separate denominator estimates.

Solution. The spacing formula gives the reciprocal of the
product of the two actual denominators. Their product is at least
a times b by positivity. Taking reciprocals reverses the order.
The pair 7/10 and 2/3 from Section 9 attains the bound for a = 10
and b = 3, since its determinant is 21 minus 20.
-/
theorem spacing_bound (u v : Vec) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hu : a ≤ u.2) (hv : b ≤ v.2)
    (hd : |det u v| = 1) :
    |value u - value v| ≤ 1 / (a*b) := by
  rw [positive_spacing u v (lt_of_lt_of_le ha hu) (lt_of_lt_of_le hb hv) hd]
  exact one_div_le_one_div_of_le (mul_pos ha hb)
    (mul_le_mul hu hv (le_of_lt hb) (le_of_lt (lt_of_lt_of_le ha hu)))

/-!
# 22. Linear combinations and determinants

The recurrence is a special case of taking a linear combination of
two neighboring vectors. Tracking the determinant of that combination
is the algebraic core of unimodularity and makes later error estimates
independent of a particular list of partial quotients.

Exercise 22. Compute the determinant after combining one endpoint
with its neighbor, and prove positivity of the resulting denominator.
-/
def combine (a b : ℝ) (u v : Vec) : Vec :=
  (a*u.1 + b*v.1, a*u.2 + b*v.2)

theorem det_combine_left (a b : ℝ) (u v : Vec) :
    det (combine a b u v) v = a * det u v := by
  unfold combine det
  ring

theorem det_left_combine (a b : ℝ) (u v : Vec) :
    det u (combine a b u v) = b * det u v := by
  unfold combine det
  ring

theorem combine_den_positive (a b : ℝ) (u v : Vec)
    (ha : 0 < a) (hb : 0 < b) (hu : 0 < u.2) (hv : 0 < v.2) :
    0 < (combine a b u v).2 := by
  exact add_pos (mul_pos ha hu) (mul_pos hb hv)

/-!
# 23. Weighted values of combinations

The value of a positive linear combination is a weighted average,
where the weights are the contributions of the denominators. The
mediant is recovered by setting both coefficients to one. This
formula is useful when comparing an approximant with an intermediate
fraction without expanding every numerator separately.

Exercise 23. Derive the weighted-value formula by clearing
denominators.
-/
theorem combine_value (a b : ℝ) (u v : Vec)
    (hu : 0 < u.2) (hv : 0 < v.2)
    (ha : 0 < a) (hb : 0 < b) :
    value (combine a b u v) =
      (a*u.2*value u + b*v.2*value v) / (a*u.2 + b*v.2) := by
  unfold value combine
  field_simp [ne_of_gt hu, ne_of_gt hv,
    ne_of_gt (mul_pos ha hu), ne_of_gt (mul_pos hb hv),
    ne_of_gt (add_pos (mul_pos ha hu) (mul_pos hb hv))]

theorem mediant_is_combine (u v : Vec) : combine 1 1 u v = mediant u v := by
  ext <;> simp [combine, mediant]

/-!
# 24. Error certificates from neighboring fractions

The determinant is an exact certificate for the distance between
two fractions. Combining it with a known error at one endpoint gives
a certified error bound at the other endpoint. This packages the
triangle-inequality argument in a form that can be reused by an
approximation algorithm.

Exercise 24. State the certificate using an explicit tolerance and
specialize it to a unit-determinant pair.
-/
theorem error_certificate (x : ℝ) (u v : Vec) (hu : u.2 ≠ 0)
    (hv : v.2 ≠ 0) (hd : |det u v| = 1) (ε : ℝ)
    (he : |x - value v| ≤ ε) :
    |x - value u| ≤ ε + 1 / |u.2 * v.2| := by
  calc
    |x - value u| ≤ |x - value v| + 1 / |u.2 * v.2| :=
      error_transfer x u v hu hv hd
    _ ≤ ε + 1 / |u.2 * v.2| := by gcongr

theorem error_certificate_nonnegative (x : ℝ) (u v : Vec)
    (hu : 0 < u.2) (hv : 0 < v.2) (_hd : |det u v| = 1) (ε : ℝ)
    (he : |x - value v| ≤ ε) :
    0 ≤ ε + 1 / (u.2 * v.2) := by
  have hε : 0 ≤ ε := le_trans (by positivity) he
  positivity

/-!
# 25. Checkpoints for finite continued fractions

Long continued-fraction computations can be split into blocks. A
checkpoint records the state after the first block; the concatenation
law then reconstructs the final state exactly. The determinant
certificate is preserved at every checkpoint when the initial state
has unit determinant.

Exercise 25. Define the checkpoint and prove both reconstruction and
determinant identities.
-/
def checkpoint (as : List ℝ) (s : State) : State := run as s

theorem checkpoint_reconstruct (as bs : List ℝ) (s : State) :
    run bs (checkpoint as s) = run (as ++ bs) s := by
  symm
  exact run_append as bs s

theorem checkpoint_unit_det (as : List ℝ) (s : State)
    (hs : det s.1 s.2 = 1) :
    |det (checkpoint as s).1 (checkpoint as s).2| = 1 := by
  exact run_det_abs as s hs

/-!
# 26. Further reading

The determinant and mediant arguments explain local relationships
between approximants. Dirichlet's theorem gives existence with a
denominator bound. The imported results in Sections 10–12 are from
Mathlib's Diophantine approximation development. The relation
between a sufficiently good approximant and a continued-fraction
convergent is Legendre's theorem.

# 27. Scope

The determinant calculation controls the spacing of adjacent
approximants once their denominators are known. Connecting the
recurrence to the continued fraction of an irrational number
requires floor functions and a convergence argument. The
classical approximation bounds require additional hypotheses
and are outside this draft.
-/


/-!
# 28. Spacing at a continued-fraction checkpoint

The determinant certificate and positive-denominator spacing law
combine at any finite checkpoint. This packages the local spacing
estimate for a block of continued-fraction steps.

Exercise 28. Prove the checkpoint spacing certificate.

Solution. The checkpoint has absolute determinant one by
\`checkpoint_unit_det\`. Its denominators are positive by hypothesis,
so \`positive_spacing\` gives the claimed reciprocal-product formula.
-/
theorem checkpoint_spacing (as : List ℝ) (s : State)
    (hs : det s.1 s.2 = 1)
    (hu : 0 < (checkpoint as s).1.2)
    (hv : 0 < (checkpoint as s).2.2) :
    |value (checkpoint as s).1 - value (checkpoint as s).2| =
      1 / ((checkpoint as s).1.2 * (checkpoint as s).2.2) := by
  apply positive_spacing _ _ hu hv
  exact checkpoint_unit_det as s hs

end N39
