import Mathlib.Tactic
import Mathlib.Basic.Real.Basic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

noncomputable section
namespace N52

/-!
# Harmonic Measure and Rectifiability

A study edition on harmonic measure for a path · 2026

Harmonic measure assigns boundary values by solving a Dirichlet
problem. On a path with two boundary vertices, the solution is
linear in the vertex index. This edition proves the discrete
Dirichlet formula and uniqueness on the interval. Continuum
harmonic measure and rectifiability remain to be formalized.
-/

/-!
# 1. Harmonicity on a path

At an interior vertex the harmonic value is the average of its
two neighbors. Indexing the left boundary by zero gives a simple
second-difference equation.

Exercise 1. State the averaging condition.
-/
def Harmonic (u : Nat → ℝ) (N : Nat) : Prop :=
  ∀ n : Nat, n+2 ≤ N → 2*u (n+1) = u n + u (n+2)

theorem constant_harmonic (c : ℝ) (N : Nat) : Harmonic (fun _ => c) N := by
  intro n _
  ring

/-!
# 2. Linear functions

A linear function has constant forward differences and is harmonic
on every path. The intercept supplies the value at the left endpoint.

Exercise 2. Verify the linear example.
-/
def line (a b : ℝ) (n : Nat) : ℝ := a + (n : ℝ)*b

theorem line_harmonic (a b : ℝ) (N : Nat) : Harmonic (line a b) N := by
  intro n _
  unfold line
  push_cast
  ring

theorem line_initial (a b : ℝ) : line a b 0 = a := by
  simp [line]

/-!
# 3. Constant increments

For a harmonic sequence the increments along successive edges
are equal. We use induction to propagate the first increment
through the path.

Exercise 3. Prove the increment identity.
-/
theorem increment {u : Nat → ℝ} {N : Nat} (h : Harmonic u N)
    (n : Nat) (hn : n+1 ≤ N) : u (n+1)-u n = u 1-u 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hi := ih (by omega)
    have hh := h n (by omega)
    change u (n+2)-u (n+1) = u 1-u 0
    linarith

/-!
# 4. Recovering the values

Summing the increments recovers the value at every vertex.
The induction only requires the vertices up to the right boundary.

Exercise 4. Establish the affine representation.
-/
theorem affine_on {u : Nat → ℝ} {N : Nat} (h : Harmonic u N)
    (n : Nat) (hn : n ≤ N) : u n = u 0 + (n : ℝ)*(u 1-u 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hi := ih (by omega)
    have hd := increment h n (by omega)
    push_cast
    linarith

/-!
# 5. The Dirichlet problem

A boundary value at each endpoint determines the slope. The
condition that the path has positive length avoids division by zero.

Exercise 5. Solve the boundary equations.
-/
theorem dirichlet {u : Nat → ℝ} {N : Nat} (h : Harmonic u N)
    (hN : 0 < N) (n : Nat) (hn : n ≤ N) :
    u n = u 0 + (n : ℝ) / (N : ℝ) * (u N-u 0) := by
  have ha := affine_on h n hn
  have hb := affine_on h N le_rfl
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  rw [ha, hb]
  field_simp [hN'] <;> ring

/-!
# 6. Right-endpoint harmonic measure

The solution with boundary values zero and one assigns to each
vertex its right-endpoint harmonic weight. The formula is the
relative position along the path.

Exercise 6. Evaluate the normalized solution.
-/
theorem right_weight {u : Nat → ℝ} {N : Nat} (h : Harmonic u N)
    (hN : 0 < N) (h0 : u 0 = 0) (h1 : u N = 1)
    (n : Nat) (hn : n ≤ N) : u n = (n : ℝ)/(N : ℝ) := by
  rw [dirichlet h hN n hn, h0, h1]
  ring

theorem right_weight_bounds (n N : Nat) (hN : 0 < N) (hn : n ≤ N) :
    0 ≤ (n : ℝ)/(N : ℝ) ∧ (n : ℝ)/(N : ℝ) ≤ 1 := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  have hh : (n : ℝ) ≤ N := by exact_mod_cast hn
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hp)
  · exact (div_le_one hp).2 hh

/-!
# 7. Left-endpoint harmonic measure

The complementary weight is the distance from the right boundary
in units of the path length. The two weights add to one.

Exercise 7. Verify the partition of unity.
-/
theorem weights_sum (n N : Nat) (_hN : 0 < N) :
    (n : ℝ)/(N : ℝ) + (1-(n : ℝ)/(N : ℝ)) = 1 := by
  ring

theorem left_weight {u : Nat → ℝ} {N : Nat} (h : Harmonic u N)
    (hN : 0 < N) (h0 : u 0 = 1) (h1 : u N = 0)
    (n : Nat) (hn : n ≤ N) : u n = 1-(n : ℝ)/(N : ℝ) := by
  rw [dirichlet h hN n hn, h0, h1]
  ring

/-!
# 8. Uniqueness

Two harmonic functions with identical endpoint values agree
at every vertex of the path. This is the uniqueness part of
the discrete Dirichlet problem.

Exercise 8. Prove uniqueness on the path.
-/
theorem unique {u v : Nat → ℝ} {N : Nat} (hu : Harmonic u N)
    (hv : Harmonic v N) (hN : 0 < N) (h0 : u 0 = v 0)
    (h1 : u N = v N) (n : Nat) (hn : n ≤ N) : u n = v n := by
  rw [dirichlet hu hN n hn, dirichlet hv hN n hn, h0, h1]

/-!
# 9. The maximum principle

An affine interpolation stays between its endpoint values.
The coefficients are nonnegative and sum to one on the path.

Exercise 9. Bound the interpolation from above.
-/
theorem interpolation_upper (a b t M : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ha : a ≤ M) (hb : b ≤ M) :
    a + t*(b-a) ≤ M := by
  have h₁ := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht')
  have h₂ := mul_le_mul_of_nonneg_left hb ht
  linarith

theorem maximum_principle {u : Nat → ℝ} {N : Nat} (h : Harmonic u N)
    (hN : 0 < N) (M : ℝ) (h0 : u 0 ≤ M) (h1 : u N ≤ M)
    (n : Nat) (hn : n ≤ N) : u n ≤ M := by
  rw [dirichlet h hN n hn]
  have hh : (n : ℝ)/(N : ℝ) ≤ 1 := (right_weight_bounds n N hN hn).2
  exact interpolation_upper _ _ _ _ (right_weight_bounds n N hN hn).1 hh h0 h1

/-!
# 10. Lower bounds

The same interpolation principle gives a lower bound from
the endpoint minimum. Together the two bounds control the
entire solution by its boundary data.

Exercise 10. Prove the lower interpolation bound.
-/
theorem interpolation_lower (a b t m : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ha : m ≤ a) (hb : m ≤ b) :
    m ≤ a + t*(b-a) := by
  have h₁ := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht')
  have h₂ := mul_le_mul_of_nonneg_left hb ht
  linarith

theorem minimum_principle {u : Nat → ℝ} {N : Nat} (h : Harmonic u N)
    (hN : 0 < N) (m : ℝ) (h0 : m ≤ u 0) (h1 : m ≤ u N)
    (n : Nat) (hn : n ≤ N) : m ≤ u n := by
  rw [dirichlet h hN n hn]
  exact interpolation_lower _ _ _ _ (right_weight_bounds n N hN hn).1
    (right_weight_bounds n N hN hn).2 h0 h1

/-!
# 11. An explicit boundary solution

The affine interpolant provides existence as well as uniqueness.
For a path of positive length, dividing the index by the length
normalizes the boundary values to zero and one.

Exercise 11. Verify the normalized solution.
-/
def weight (N n : Nat) : ℝ := (n : ℝ)/(N : ℝ)

theorem weight_harmonic (N : Nat) : Harmonic (weight N) N := by
  intro n _
  unfold weight
  push_cast
  ring

theorem weight_zero (N : Nat) : weight N 0 = 0 := by simp [weight]
theorem weight_end (N : Nat) (hN : 0 < N) : weight N N = 1 := by
  have h : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  exact div_self h

/-!
# 12. Stability under boundary perturbations

An error in the boundary values cannot grow in the interior
of a path. Apply the maximum principle to the difference of two
harmonic functions to obtain one side of the estimate.

Exercise 12. Show that differences are harmonic.
-/
theorem harmonic_sub {u v : Nat → ℝ} {N : Nat}
    (hu : Harmonic u N) (hv : Harmonic v N) :
    Harmonic (fun n => u n-v n) N := by
  intro n hn
  have h₁ := hu n hn
  have h₂ := hv n hn
  linarith

theorem boundary_error {u v : Nat → ℝ} {N : Nat} (hu : Harmonic u N)
    (hv : Harmonic v N) (hN : 0 < N) (e : ℝ)
    (h0 : u 0-v 0 ≤ e) (h1 : u N-v N ≤ e) (n : Nat) (hn : n ≤ N) :
    u n-v n ≤ e := by
  exact maximum_principle (harmonic_sub hu hv) hN e h0 h1 n hn

/-!
# 13. Scope of the model

The path solution describes a discrete boundary problem. A
continuous domain requires a Laplacian and a suitable boundary
notion. Rectifiability asks additional questions about the
geometry of sets supporting harmonic measure. Those questions
require further development beyond this path calculation.
-/

end N52
