import Std
import Lean

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option doc.verso true
set_option doc.verso.suggestions false

namespace N32

/-!
# Nonlinear Elliptic and Parabolic Regularity

Research study draft · 2026

A discrete maximum principle is a basic tool for elliptic
equations. This draft proves convexity and boundary estimates
for a one-dimensional second-difference inequality over
integers. Nonlinear equations, continuum regularity and
parabolic estimates need further development.
-/

/-!
# 1. Discrete slopes

For a sequence on the nonnegative grid, the forward difference
is the increment across an edge.

Exercise 1. Compute the slope of a linear sequence.
-/
def slope (u : Nat → Int) (n : Nat) : Int := u (n+1) - u n
def Convex (u : Nat → Int) : Prop := ∀ n, 2*u (n+1) ≤ u n + u (n+2)
theorem exercise_slope : slope (fun n => (n : Int)) 3 = 1 := by decide

/-!
# 2. Convexity and slope

Nonnegative second differences are equivalent to nondecreasing
successive slopes.

Exercise 2. Derive slope monotonicity at neighboring sites.
-/
theorem slope_step (u : Nat → Int) (h : Convex u) (n : Nat) :
    slope u n ≤ slope u (n+1) := by
  have q := h n
  unfold slope
  change u (n+1) - u n ≤ u (n+2) - u (n+1)
  omega
theorem convex_of_slope (u : Nat → Int)
    (h : ∀ n, slope u n ≤ slope u (n+1)) : Convex u := by
  intro n
  have q := h n
  unfold slope at q
  change u (n+1) - u n ≤ u (n+2) - u (n+1) at q
  omega
theorem exercise_convex : Convex (fun n => (n : Int)) := by
  intro n
  change 2*((n+1 : Nat) : Int) ≤ (n : Int) + ((n+2 : Nat) : Int)
  omega

/-!
# 3. Slope comparison

Successive slope inequalities can be chained across any
number of grid steps.

Exercise 3. Compare slopes separated by k edges.
-/
theorem slope_later (u : Nat → Int) (h : Convex u) (i k : Nat) :
    slope u i ≤ slope u (i+k) := by
  induction k with
  | zero => exact Int.le_refl _
  | succ k ih =>
    change slope u i ≤ slope u ((i+k)+1)
    exact Int.le_trans ih (slope_step u h (i+k))
theorem exercise_later (u : Nat → Int) (h : Convex u) (k : Nat) :
    slope u 0 ≤ slope u k := by
  simpa using slope_later u h 0 k

/-!
# 4. A tangent bound

A convex sequence lies above the line determined by an
earlier forward slope, as long as we move to the right.

Exercise 4. Bound a sequence after k steps.
-/
theorem tangent (u : Nat → Int) (h : Convex u) (i k : Nat) :
    u i + (k : Int) * slope u i ≤ u (i+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have q := slope_later u h i k
    unfold slope at q
    change u (i+1) - u i ≤ u ((i+k)+1) - u (i+k) at q
    change u i + ((k+1 : Nat) : Int) * slope u i ≤ u ((i+k)+1)
    have cast : ((k+1 : Nat) : Int) = (k : Int)+1 := rfl
    rw [cast, Int.add_mul, Int.one_mul]
    unfold slope at *
    omega
theorem exercise_tangent (u : Nat → Int) (h : Convex u) (k : Nat) :
    u 0 + (k : Int) * slope u 0 ≤ u k := by
  simpa using tangent u h 0 k

/-!
# 5. Increasing sequences

Nonnegative initial slope and convexity imply that the
sequence never drops below its initial value.

Exercise 5. Establish the initial-value bound.
-/
theorem initial_lower (u : Nat → Int) (h : Convex u) (hs : 0 ≤ slope u 0)
    (n : Nat) : u 0 ≤ u n := by
  have q := exercise_tangent u h n
  have z : 0 ≤ (n : Int) * slope u 0 := Int.mul_nonneg (by omega) hs
  have h0 : slope u 0 = u 1 - u 0 := rfl
  rw [h0] at z
  have hq : u 0 + (n : Int) * (u 1 - u 0) ≤ u n := q
  omega
theorem exercise_initial (u : Nat → Int) (h : Convex u)
    (hs : u 0 ≤ u 1) (n : Nat) : u 0 ≤ u n := by
  apply initial_lower u h _ n
  change 0 ≤ u 1 - u 0
  omega

/-!
# 6. Constant shifts

Adding a constant does not change slopes or convexity.
This permits estimates to be recentered around a boundary value.

Exercise 6. Shift all values by a constant.
-/
theorem slope_shift (u : Nat → Int) (c : Int) (n : Nat) :
    slope (fun i => u i+c) n = slope u n := by
  simp [slope] <;> omega
theorem convex_shift (u : Nat → Int) (c : Int) (h : Convex u) :
    Convex (fun i => u i+c) := by
  intro n
  have q := h n
  change 2 * (u (n+1) + c) ≤ (u n + c) + (u (n+2) + c)
  omega
theorem exercise_shift (u : Nat → Int) (c : Int) (_h : Convex u) (n : Nat) :
    slope (fun i => u i+c) n = slope u n := slope_shift _ _ _

/-!
# 7. A local maximum

If a convex sequence reaches a maximum at an interior site,
both neighboring values equal that maximum.

Exercise 7. Check the three-point maximum principle.
-/
theorem local_max (a b c : Int) (h : 2*b ≤ a+c)
    (ha : a ≤ b) (hc : c ≤ b) : a = b ∧ c = b := by omega
theorem neighbor_max (u : Nat → Int) (h : Convex u) (n : Nat)
    (ha : u n ≤ u (n+1)) (hc : u (n+2) ≤ u (n+1)) :
    u n = u (n+1) ∧ u (n+2) = u (n+1) :=
  local_max _ _ _ (h n) ha hc

/-!
# 8. Propagating a maximum

If a convex sequence has a strict increase across one edge,
later edges have at least the same increase.

Exercise 8. A positive slope remains positive.
-/
theorem positive_later (u : Nat → Int) (h : Convex u) (i k : Nat)
    (hs : 0 < slope u i) : 0 < slope u (i+k) :=
  Int.lt_of_lt_of_le hs (slope_later u h i k)
theorem exercise_positive (u : Nat → Int) (h : Convex u)
    (hs : 0 < slope u 0) (k : Nat) : 0 < slope u k := by
  simpa using positive_later u h 0 k hs

/-!
# 9. Linear profiles

An affine sequence has zero second difference, so it is
both convex and concave in the discrete sense.

Exercise 9. Verify convexity of an affine profile.
-/
def affine (a b : Int) (n : Nat) : Int := a + (n : Int)*b
theorem affine_slope (a b : Int) (n : Nat) : slope (affine a b) n = b := by
  simp [slope, affine] <;> grind
theorem affine_convex (a b : Int) : Convex (affine a b) := by
  apply convex_of_slope
  intro n
  rw [affine_slope, affine_slope]
  exact Int.le_refl _
theorem exercise_affine : slope (affine 3 2) 5 = 2 := affine_slope _ _ _

/-!
# 10. Scope

These estimates illustrate discrete convexity. A full
regularity theory needs multidimensional operators, suitable
norms and estimates independent of grid spacing.

Exercise 10. Transfer convexity to a shifted sequence.
-/
theorem exercise_convex_shift (u : Nat → Int) (c : Int) (h : Convex u) :
    Convex (fun n => u n + c) := convex_shift _ _ h

end N32
