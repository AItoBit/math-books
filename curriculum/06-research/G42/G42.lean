import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

open scoped BigOperators

namespace G42

/-!
# Asymptotic Convex Geometry

A study edition on ellipsoids and quadratic forms · 2026

High-dimensional convex geometry studies how geometric quantities
behave as dimension grows. Ellipsoids provide a family in which
many comparisons can be computed exactly. This draft develops
coordinate bounds, support functions and basic dimension estimates.
General convex bodies and concentration require further development.
-/

/-!
# 1. Coordinate boxes

A vector in a box of radius r has every coordinate bounded
by r in absolute value. The squared Euclidean norm is at most
the dimension times r squared. We begin with two coordinates.

Exercise 1. Bound the square of a coordinate.
-/
theorem square_bound (x r : ℝ) (hx : |x| ≤ r) : x^2 ≤ r^2 := by
  have ha := abs_nonneg x
  have hb : |x|^2 = x^2 := sq_abs x
  nlinarith

theorem box_bound (x y r : ℝ) (hx : |x| ≤ r) (hy : |y| ≤ r) :
    x^2 + y^2 ≤ 2*r^2 := by
  have := square_bound x r hx
  have := square_bound y r hy
  linarith

/-!
# 2. Euclidean balls

A point in a Euclidean ball has each coordinate bounded by
the radius. The converse incurs a square-root dimension factor.
Here the squared formulation avoids a square root.

Exercise 2. Recover each coordinate bound.
-/
theorem ball_coordinate (x y r : ℝ) (hr : 0 ≤ r)
    (h : x^2+y^2 ≤ r^2) : |x| ≤ r := by
  have hy := sq_nonneg y
  have hx := abs_nonneg x
  have he := sq_abs x
  nlinarith

theorem ball_coordinate_right (x y r : ℝ) (hr : 0 ≤ r)
    (h : x^2+y^2 ≤ r^2) : |y| ≤ r := by
  apply ball_coordinate y x r hr
  linarith

/-!
# 3. Weighted ellipses

A diagonal change of coordinates turns a disk into an ellipse.
The coefficients in its quadratic form are positive. Their
minimum and maximum control the comparison with a disk.

Exercise 3. Establish both comparisons.
-/
def quadratic (a b x y : ℝ) : ℝ := a*x^2+b*y^2

theorem quadratic_lower (a b m x y : ℝ) (ha : m ≤ a) (hb : m ≤ b) :
    m*(x^2+y^2) ≤ quadratic a b x y := by
  have h₁ := mul_le_mul_of_nonneg_right ha (sq_nonneg x)
  have h₂ := mul_le_mul_of_nonneg_right hb (sq_nonneg y)
  unfold quadratic
  linarith

theorem quadratic_upper (a b m x y : ℝ) (ha : a ≤ m) (hb : b ≤ m) :
    quadratic a b x y ≤ m*(x^2+y^2) := by
  have h₁ := mul_le_mul_of_nonneg_right ha (sq_nonneg x)
  have h₂ := mul_le_mul_of_nonneg_right hb (sq_nonneg y)
  unfold quadratic
  linarith

/-!
# 4. Inclusions between balls

For a positive quadratic form, a lower bound controls
how far its unit sublevel set can extend. An upper bound
identifies a disk contained in that sublevel set.

Exercise 4. Apply the two comparisons.
-/
theorem ellipse_outer (a b m x y : ℝ) (ha : m ≤ a) (hb : m ≤ b)
    (h : quadratic a b x y ≤ 1) : m*(x^2+y^2) ≤ 1 := by
  exact le_trans (quadratic_lower a b m x y ha hb) h

theorem ellipse_inner (a b m x y : ℝ) (ha : a ≤ m) (hb : b ≤ m)
    (h : m*(x^2+y^2) ≤ 1) : quadratic a b x y ≤ 1 := by
  exact le_trans (quadratic_upper a b m x y ha hb) h

/-!
# 5. The midpoint identity

Convexity of an ellipse follows from convexity of its
quadratic form. The loss at the midpoint is the quadratic
form of the difference divided by four.

Exercise 5. Expand the midpoint identity.
-/
theorem midpoint_identity (a b x y u v : ℝ) :
    quadratic a b ((x+u)/2) ((y+v)/2) +
      quadratic a b ((x-u)/2) ((y-v)/2) =
      (quadratic a b x y + quadratic a b u v)/2 := by
  unfold quadratic
  ring

theorem quadratic_nonnegative (a b x y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ quadratic a b x y := by
  exact add_nonneg (mul_nonneg ha (sq_nonneg x))
    (mul_nonneg hb (sq_nonneg y))

theorem ellipse_midpoint (a b x y u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : quadratic a b x y ≤ 1) (h₂ : quadratic a b u v ≤ 1) :
    quadratic a b ((x+u)/2) ((y+v)/2) ≤ 1 := by
  have h := midpoint_identity a b x y u v
  have h' := quadratic_nonnegative a b ((x-u)/2) ((y-v)/2) ha hb
  linarith

/-!
# 6. General convex combinations

A point on the segment between two points is described by
a parameter between zero and one. The quadratic deficit
is a nonnegative multiple of the squared displacement.

Exercise 6. Establish the weighted identity.
-/
def mix (t x y : ℝ) : ℝ := (1-t)*x+t*y

theorem mix_identity (a b t x y u v : ℝ) :
    quadratic a b (mix t x u) (mix t y v) +
      t*(1-t)*quadratic a b (x-u) (y-v) =
      (1-t)*quadratic a b x y + t*quadratic a b u v := by
  unfold quadratic mix
  ring

theorem ellipse_convex (a b t x y u v : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h₁ : quadratic a b x y ≤ 1) (h₂ : quadratic a b u v ≤ 1) :
    quadratic a b (mix t x u) (mix t y v) ≤ 1 := by
  have h := mix_identity a b t x y u v
  have h' := quadratic_nonnegative a b (x-u) (y-v) ha hb
  have hp := mul_nonneg ht (sub_nonneg.mpr ht')
  have hp' := mul_nonneg hp h'
  have h₁' := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht')
  have h₂' := mul_le_mul_of_nonneg_left h₂ ht
  linarith

/-!
# 7. A support functional

A linear functional assigns a signed projection to each
point. For a disk, Cauchy Schwarz bounds the projection by
the product of the two vector lengths. The squared version
is polynomial and follows from a square.

Exercise 7. Prove the two-dimensional inequality.
-/
def dot (x y u v : ℝ) : ℝ := x*u+y*v

theorem cauchy_schwarz (x y u v : ℝ) :
    (dot x y u v)^2 ≤ (x^2+y^2)*(u^2+v^2) := by
  have h := sq_nonneg (x*v-y*u)
  unfold dot
  nlinarith

theorem cauchy_deficit (x y u v : ℝ) :
    (x^2+y^2)*(u^2+v^2) - (dot x y u v)^2 = (x*v-y*u)^2 := by
  unfold dot
  ring

/-!
# 8. Orthogonality and equality

The deficit vanishes for parallel vectors. Conversely,
if the determinant of their coordinates is nonzero, the
inequality is strict.

Exercise 8. Identify a sufficient condition for strictness.
-/
theorem cauchy_strict (x y u v : ℝ) (h : x*v-y*u ≠ 0) :
    (dot x y u v)^2 < (x^2+y^2)*(u^2+v^2) := by
  have hp : 0 < (x*v-y*u)^2 := sq_pos_of_ne_zero h
  have he := cauchy_deficit x y u v
  linarith

theorem cauchy_parallel (x y u v : ℝ) (h : x*v-y*u = 0) :
    (dot x y u v)^2 = (x^2+y^2)*(u^2+v^2) := by
  have he := cauchy_deficit x y u v
  rw [h] at he
  linarith

/-!
# 9. Diagonal support bounds

For an ellipse with coefficients a and b, the dual
quadratic expression uses their reciprocals. Multiplying
by the coefficients reduces its bound to a square.

Exercise 9. Establish the weighted inequality.
-/
theorem weighted_cauchy (a b x y u v : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (dot x y u v)^2 ≤ quadratic a b x y * (u^2/a+v^2/b) := by
  have hp : 0 ≤ (a*x*v-b*y*u)^2 := sq_nonneg _
  have hab : 0 < a*b := mul_pos ha hb
  unfold dot quadratic
  apply (le_of_sub_nonneg ?_)
  have he : (a*x^2+b*y^2)*(u^2/a+v^2/b) - (x*u+y*v)^2 =
      (a*x*v-b*y*u)^2/(a*b) := by
    field_simp [ne_of_gt ha, ne_of_gt hb] <;> ring
  rw [he]
  exact div_nonneg hp (le_of_lt hab)

/-!
# 10. Dilation

The quadratic form is homogeneous of degree two.
A dilation of the body by a positive scale multiplies
squared radii by the square of the scale.

Exercise 10. Verify the dilation identity.
-/
theorem quadratic_dilate (a b c x y : ℝ) :
    quadratic a b (c*x) (c*y) = c^2 * quadratic a b x y := by
  unfold quadratic
  ring

theorem quadratic_dilate_bound (a b c x y : ℝ)
    (h : quadratic a b x y ≤ 1) :
    quadratic a b (c*x) (c*y) ≤ c^2 := by
  rw [quadratic_dilate]
  simpa using mul_le_mul_of_nonneg_left h (sq_nonneg c)

/-!
# 11. Dimension-dependent bounds

For a finite family of real coordinates, a uniform bound
controls its squared norm by the number of coordinates.
The result below uses a list so that the dimension is visible
in the statement.

Exercise 11. Bound the sum of squares.
-/
def squares : List ℝ → ℝ
  | [] => 0
  | x :: xs => x^2 + squares xs

theorem squares_bound (xs : List ℝ) (r : ℝ)
    (h : ∀ x ∈ xs, x^2 ≤ r^2) :
    squares xs ≤ (xs.length : ℝ)*r^2 := by
  induction xs with
  | nil => simp [squares]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ y ∈ xs, y^2 ≤ r^2 := by
      intro y hy
      exact h y (by simp [hy])
    have hi := ih ht
    simp only [squares, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-!
# 12. Positive quadratic sums

The squared norm is nonnegative in every dimension.
This provides the basic estimate needed for comparing
coordinate bounds with Euclidean bounds.

Exercise 12. Prove nonnegativity by induction.
-/
theorem squares_nonnegative (xs : List ℝ) : 0 ≤ squares xs := by
  induction xs with
  | nil => simp [squares]
  | cons x xs ih =>
    exact add_nonneg (sq_nonneg x) ih

theorem squares_append (xs ys : List ℝ) :
    squares (xs ++ ys) = squares xs + squares ys := by
  induction xs with
  | nil => simp [squares]
  | cons x xs ih =>
    simp only [List.cons_append, squares, ih]
    ring

/-!
# 13. Products of intervals

A cube in dimension n has volume equal to the n-th
power of its side length. Ratios of volumes can change
rapidly with dimension even when a scale factor is close
to one. The following algebraic estimates illustrate this.

Exercise 13. Compare powers of two scales.
-/
theorem scale_power (a b : ℝ) (n : ℕ) :
    (a*b)^n = a^n*b^n := mul_pow a b n

theorem scale_power_mono (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    a^n ≤ b^n := pow_le_pow_left₀ ha hab n

theorem scale_power_decay (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (n : ℕ) :
    a^(n+1) ≤ a^n := by
  rw [pow_succ]
  simpa using mul_le_mul_of_nonneg_left ha' (pow_nonneg ha n)

/-!
# 14. Choosing a scale

A comparison at one dimension does not automatically
give a uniform comparison as dimension varies. The
sequence of powers is a simple example. A full treatment
of asymptotic volume ratios needs limits and integration.

Exercise 14. Combine coordinate and scale estimates.
-/
theorem scaled_box (x y r c : ℝ) (hx : |x| ≤ r) (hy : |y| ≤ r) :
    (c*x)^2+(c*y)^2 ≤ 2*(c*r)^2 := by
  have h := mul_le_mul_of_nonneg_left (box_bound x y r hx hy) (sq_nonneg c)
  nlinarith


/-!
# 15. Finite distributions in higher dimension

A finitely supported distribution is described by points indexed by
a finite set and nonnegative weights adding to one. The second-moment
matrix records the mean products of pairs of coordinates. Its trace
is the mean squared length. The identities below also hold for
unnormalized weights.

Exercise 15. Exchange the sums in the trace.
-/
def normSq {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i, (x i)^2
def moment {m n : ℕ} (w : Fin m → ℝ) (x : Fin m → Fin n → ℝ)
    (i j : Fin n) : ℝ := ∑ k, w k * x k i * x k j

theorem normSq_nonnegative {n : ℕ} (x : Fin n → ℝ) : 0 ≤ normSq x := by
  exact Finset.sum_nonneg fun i _ => sq_nonneg (x i)

theorem moment_symmetric {m n : ℕ} (w : Fin m → ℝ)
    (x : Fin m → Fin n → ℝ) (i j : Fin n) :
    moment w x i j = moment w x j i := by
  unfold moment
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem moment_trace {m n : ℕ} (w : Fin m → ℝ) (x : Fin m → Fin n → ℝ) :
    (∑ i, moment w x i i) = ∑ k, w k * normSq (x k) := by
  calc
    (∑ i, moment w x i i) = ∑ i, ∑ k, w k * (x k i)^2 := by
      simp only [moment, pow_two, mul_assoc]
    _ = ∑ k, ∑ i, w k * (x k i)^2 := Finset.sum_comm
    _ = ∑ k, w k * normSq (x k) := by
      simp only [normSq, Finset.mul_sum]

/-!
# 16. Isotropic second moments

A distribution with identity second moment has mean squared
Euclidean length equal to its dimension. This normalization
is common when comparing a convex body with its linear images.
The statement concerns second moments and does not require the
mean to vanish.

Exercise 16. Compute the trace of the identity matrix.
-/
def Isotropic {m n : ℕ} (w : Fin m → ℝ) (x : Fin m → Fin n → ℝ) : Prop :=
  ∀ i j, moment w x i j = if i = j then 1 else 0

theorem isotropic_radius {m n : ℕ} (w : Fin m → ℝ) (x : Fin m → Fin n → ℝ)
    (h : Isotropic w x) : (∑ k, w k * normSq (x k)) = (n : ℝ) := by
  rw [← moment_trace]
  have hi (i : Fin n) : moment w x i i = 1 := by
    simpa using h i i
  simp only [hi, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]

/-!
# 17. Radius constraints and dimension

If every point lies in a ball of squared radius r, a probability
distribution supported on those points has mean squared length at
most r. Combined with isotropy this forces r to be at least n.

Exercise 17. Derive the bound from nonnegative weights.
-/
theorem weighted_radius_bound {m n : ℕ} (w : Fin m → ℝ)
    (x : Fin m → Fin n → ℝ) (r : ℝ)
    (hw : ∀ k, 0 ≤ w k) (hw1 : (∑ k, w k) = 1)
    (hr : ∀ k, normSq (x k) ≤ r) :
    (∑ k, w k * normSq (x k)) ≤ r := by
  calc
    (∑ k, w k * normSq (x k)) ≤ ∑ k, w k * r := by
      exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hr k) (hw k)
    _ = r := by rw [← Finset.sum_mul, hw1, one_mul]

theorem isotropic_radius_lower {m n : ℕ} (w : Fin m → ℝ)
    (x : Fin m → Fin n → ℝ) (r : ℝ)
    (hw : ∀ k, 0 ≤ w k) (hw1 : (∑ k, w k) = 1)
    (hr : ∀ k, normSq (x k) ≤ r) (hi : Isotropic w x) :
    (n : ℝ) ≤ r := by
  rw [← isotropic_radius w x hi]
  exact weighted_radius_bound w x r hw hw1 hr

/-!
# 18. Linear projections

For a fixed direction, the second moment of the projection is
computed from the entries of the moment matrix. Expanding the
square in two dimensions gives a concrete test of the formula.

Exercise 18. Expand a projection onto a direction.
-/
theorem projection_square (a b x y : ℝ) :
    (a*x+b*y)^2 = a^2*x^2 + 2*a*b*x*y + b^2*y^2 := by ring

theorem projection_moment {m : ℕ} (w x y : Fin m → ℝ) (a b : ℝ) :
    (∑ k, w k * (a*x k+b*y k)^2) =
      a^2*(∑ k, w k*(x k)^2) + 2*a*b*(∑ k, w k*x k*y k) +
      b^2*(∑ k, w k*(y k)^2) := by
  calc
    (∑ k, w k * (a*x k+b*y k)^2) =
        ∑ k, (a^2*(w k*(x k)^2) + (2*a*b)*(w k*x k*y k) + b^2*(w k*(y k)^2)) := by
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum]

/-!
# 19. Axis distributions

The uniform distribution on the signed coordinate axes, scaled
to squared length n, has identity second moment. In dimension two
one can verify the same principle directly with four points.
The radius lower bound is attained by these examples.

Exercise 19. Compute the second moment of a signed axis pair.
-/
theorem signed_pair (a b : ℝ) : ((a+b)^2+(a-b)^2)/2 = a^2+b^2 := by
  ring

theorem four_point_projection (a b : ℝ) :
    ((2*a)^2 + (-(2*a))^2 + (2*b)^2 + (-(2*b))^2)/4 =
      2*(a^2+b^2) := by ring

/-!
# 20. Reading the dimension estimate

The trace argument provides an obstruction to putting an isotropic
distribution in a ball of too small a radius. It uses only finitely
many points. For a general convex body one also needs integration,
a normalization of volume, and a way to choose the linear
transformation giving isotropic position. Those results remain open
in this edition.

Exercise 20. Restate the obstruction for squared radius one.
-/
theorem isotropic_unit_ball {m n : ℕ} (w : Fin m → ℝ)
    (x : Fin m → Fin n → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hw1 : (∑ k, w k) = 1) (hr : ∀ k, normSq (x k) ≤ 1)
    (hi : Isotropic w x) : (n : ℝ) ≤ 1 :=
  isotropic_radius_lower w x 1 hw hw1 hr hi

end G42
