import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option doc.verso true
set_option doc.verso.suggestions false

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

noncomputable section

namespace G20

/-!
# Geometric Flows

A study edition on evolution equations · 2026

A geometric flow changes a metric or another geometric object with time.
The simplest examples already display smoothing, singularity formation and
the importance of choosing a scale. This edition develops exact scalar
models for heat evolution and round Ricci flow. The geometric reduction
is explained in prose. The general tensor equations and existence theory
remain outside the checked scope of this draft.

The exercises are accompanied by Lean declarations. The code checks the
scalar identities under the hypotheses stated in each theorem.
-/

/-!
# 1. Time-dependent scales

On a round sphere a metric can be written as a positive multiple of a
fixed round metric. The multiplier controls squared lengths. A linear
function of time is therefore a natural candidate for an explicit flow.
Here the dimension is represented by a real number so that the algebra
can be used with any dimension after casting.

Exercise 1. Evaluate the scale at the initial time.
-/
def scale (a b t : ℝ) : ℝ := a - b*t

theorem scale_initial (a b : ℝ) : scale a b 0 = a := by
  simp [scale]

theorem scale_at (a b : ℝ) : scale a b 1 = a-b := by
  simp [scale]

/-!
# 2. The evolution equation

For a round metric of sectional curvature one, the Ricci tensor is
(n - 1) times the metric at unit scale. Under a spatially constant
rescaling the Ricci tensor as a covariant tensor stays unchanged.
The Ricci flow equation then gives a constant derivative for the
scale. We prove that derivative identity for the scalar function.

Exercise 2. Differentiate the scale with respect to time.
-/
theorem scale_deriv (a b t : ℝ) : HasDerivAt (scale a b) (-b) t := by
  have hd := (hasDerivAt_const t a).sub
    ((hasDerivAt_const t b).mul (hasDerivAt_id t))
  convert hd using 1 <;> first | (funext x; rfl) | (simp <;> ring)

theorem ricci_scale_deriv (a n t : ℝ) :
    HasDerivAt (scale a (2*(n-1))) (-2*(n-1)) t := by
  convert scale_deriv a (2*(n-1)) t using 1 <;> ring

/-!
# 3. Positivity and the interval of existence

A positive multiplier preserves positive definiteness. When b is
positive, the scale vanishes at a/b. Before that time the numerator of
the scale is positive. At the endpoint the scalar expression still
exists, but it no longer defines a Riemannian metric.

Exercise 3. Show positivity before extinction.
-/
theorem scale_positive (a b t : ℝ) (hb : 0 < b) (ht : t < a/b) :
    0 < scale a b t := by
  have h := (lt_div_iff₀ hb).mp ht
  unfold scale
  linarith

theorem scale_extinction (a b : ℝ) (hb : b ≠ 0) : scale a b (a/b) = 0 := by
  unfold scale
  field_simp <;> ring

/-!
# 4. Ordering in time

A positive rate of decrease makes the scale strictly decreasing.
For b equal to zero it is stationary. A negative rate instead yields
an expanding solution. The sign of n - 1 distinguishes these cases
in the round model.

Exercise 4. Compare the scales at two ordered times.
-/
theorem scale_decreases (a b s t : ℝ) (hb : 0 < b) (hst : s < t) :
    scale a b t < scale a b s := by
  have h := mul_lt_mul_of_pos_left hst hb
  unfold scale
  linarith

theorem scale_stationary (a t : ℝ) : scale a 0 t = a := by
  simp [scale]

/-!
# 5. Curvature under scaling

For the round model the sectional curvature is the reciprocal of
the scale. Its scalar curvature is n(n - 1) divided by the scale.
As the scale approaches zero from above, the curvature increases
when n exceeds one. We establish the algebraic comparison.

Exercise 5. Compare reciprocal scales.
-/
def curvature (a : ℝ) : ℝ := a⁻¹

theorem curvature_increases (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    curvature b < curvature a := by
  unfold curvature
  simpa only [one_div] using one_div_lt_one_div_of_lt ha hab

theorem curvature_scale (a : ℝ) (ha : a ≠ 0) : curvature a * a = 1 := by
  unfold curvature
  field_simp

/-!
# 6. Scalar curvature evolution

In the round model the scalar curvature is c/a. Differentiating this
quantity along a linear scale gives c b/a². With c = n(n-1) and
b = 2(n-1), this agrees with the constant-curvature specialization
of the scalar curvature evolution equation.

Exercise 6. Differentiate the reciprocal scale.
-/
theorem curvature_deriv (a b t : ℝ) (h : scale a b t ≠ 0) :
    HasDerivAt (fun s => curvature (scale a b s))
      (b / (scale a b t)^2) t := by
  have hd := (scale_deriv a b t).inv h
  convert hd using 1 <;> first | (funext x; rfl) | (simp [curvature] <;> ring)

theorem scalar_comparison (c a b : ℝ) :
    c * b / a^2 = b * (c / a^2) := by
  ring

/-!
# 7. Restarting a solution

A flow can be restarted at an intermediate time. The new initial
scale is the old scale at that time, and the same rate applies.
The algebra expresses the semigroup law for translations in time.

Exercise 7. Prove the restart identity.
-/
theorem scale_restart (a b s t : ℝ) :
    scale (scale a b s) b t = scale a b (s+t) := by
  unfold scale
  ring

theorem restart_initial (a b s : ℝ) :
    scale (scale a b s) b 0 = scale a b s := scale_initial _ _

/-!
# 8. Changing units

Multiplying both the initial scale and the time variable by the same
positive constant gives the parabolic scaling of the round solution.
The identity itself holds for all real multipliers.

Exercise 8. Verify the scaling law.
-/
theorem parabolic_scaling (a b t k : ℝ) :
    scale (k*a) b (k*t) = k * scale a b t := by
  unfold scale
  ring

theorem scaling_preserves_positive (a k : ℝ) (ha : 0 < a) (hk : 0 < k) :
    0 < k*a := mul_pos hk ha

/-!
# 9. Normalized time

A normalized time coordinate can place extinction at one. If the
initial scale is positive, write the physical time as u a/b.
Substitution yields a(1-u). This separates the shape of the scale
curve from its units.

Exercise 9. Substitute normalized time.
-/
theorem normalized_scale (a b u : ℝ) (hb : b ≠ 0) :
    scale a b (u*a/b) = a*(1-u) := by
  unfold scale
  field_simp <;> ring

theorem normalized_positive (a u : ℝ) (ha : 0 < a) (hu : u < 1) :
    0 < a*(1-u) := mul_pos ha (by linarith)

/-!
# 10. A two-point heat equation

For a finite graph the heat equation is a system of ordinary
differential equations. On two vertices with one edge the derivative
at each vertex is the difference of the other value and its own.
The sum is conserved and the difference decays at rate two.

Exercise 10. Compute the derivative of the sum.
-/
theorem heat_sum (u v : ℝ → ℝ) (t : ℝ)
    (hu : HasDerivAt u (v t - u t) t)
    (hv : HasDerivAt v (u t - v t) t) :
    HasDerivAt (fun s => u s + v s) 0 t := by
  convert hu.add hv using 1 <;> first | (funext x; rfl) | ring

theorem heat_difference (u v : ℝ → ℝ) (t : ℝ)
    (hu : HasDerivAt u (v t - u t) t)
    (hv : HasDerivAt v (u t - v t) t) :
    HasDerivAt (fun s => u s - v s) (-2*(u t-v t)) t := by
  convert hu.sub hv using 1 <;> first | (funext x; rfl) | ring

/-!
# 11. Dissipation

The squared difference is a convenient energy for the two-point
system. Its derivative is nonpositive. This is the finite-dimensional
counterpart of energy dissipation in the heat equation.

Exercise 11. Compute the energy derivative.
-/
theorem heat_energy (u v : ℝ → ℝ) (t : ℝ)
    (hu : HasDerivAt u (v t - u t) t)
    (hv : HasDerivAt v (u t - v t) t) :
    HasDerivAt (fun s => (u s-v s)^2) (-4*(u t-v t)^2) t := by
  have hd := (heat_difference u v t hu hv).pow 2
  convert hd using 1 <;> first | (funext x; rfl) | ring

theorem energy_dissipates (d : ℝ) : -4*d^2 ≤ 0 := by
  have h := sq_nonneg d
  linarith

/-!
# 12. The mean and the fluctuation

The mean is half the conserved sum. Subtracting the mean from
each value gives opposite fluctuations. This decomposition separates
the stationary direction from the decaying direction.

Exercise 12. Recover the first value from the mean and difference.
-/
def mean (a b : ℝ) : ℝ := (a+b)/2

theorem mean_reconstruction (a b : ℝ) :
    mean a b + (a-b)/2 = a := by
  unfold mean
  ring

theorem mean_fluctuations (a b : ℝ) :
    (a-mean a b) + (b-mean a b) = 0 := by
  unfold mean
  ring

theorem mean_deriv (u v : ℝ → ℝ) (t : ℝ)
    (hu : HasDerivAt u (v t - u t) t)
    (hv : HasDerivAt v (u t - v t) t) :
    HasDerivAt (fun s => mean (u s) (v s)) 0 t := by
  convert (heat_sum u v t hu hv).div_const 2 using 1 <;>
    simp [mean]

/-!
# 13. Energy decomposition

For two values, the sum of their squares splits into a mean part
and a fluctuation part. The identity gives a direct check on the
normalization of the energy.

Exercise 13. Expand the two squares.
-/
theorem energy_decomposition (a b : ℝ) :
    a^2+b^2 = 2*(mean a b)^2 + (a-b)^2/2 := by
  unfold mean
  ring

theorem fluctuation_zero (a b : ℝ) (h : a = b) : (a-b)^2 = 0 := by
  simp [h]

/-!
# 14. Discrete time steps

An explicit heat step transfers a fraction of the difference from
one vertex to the other. The total is preserved. The difference is
multiplied by one minus twice the step size. This gives an elementary
stability criterion for the two-vertex system.

Exercise 14. Compute the difference after one step.
-/
def step (h a b : ℝ) : ℝ := a + h*(b-a)

theorem step_sum (h a b : ℝ) :
    step h a b + step h b a = a+b := by
  unfold step
  ring

theorem step_difference (h a b : ℝ) :
    step h a b - step h b a = (1-2*h)*(a-b) := by
  unfold step
  ring

/-!
# 15. Stability of the step

The energy after a step is multiplied by the square of the
amplification factor. For a step size between zero and one this
factor is at most one. At the endpoints the energy is unchanged.

Exercise 15. Establish the energy identity.
-/
theorem step_energy (h a b : ℝ) :
    (step h a b - step h b a)^2 = (1-2*h)^2*(a-b)^2 := by
  rw [step_difference]
  ring

theorem step_energy_bound (h a b : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    (step h a b - step h b a)^2 ≤ (a-b)^2 := by
  rw [step_energy]
  have hp : 0 ≤ h*(1-h) := mul_nonneg h0 (by linarith)
  have hc : (1-2*h)^2 ≤ 1 := by nlinarith
  have hh := mul_le_mul_of_nonneg_right hc (sq_nonneg (a-b))
  simpa using hh

/-!
# 16. The midpoint step

At half a step both values become the mean. This exceptional
case removes the fluctuation in one iteration. Smaller steps
retain its sign, while larger stable steps can reverse it.

Exercise 16. Compute the midpoint step.
-/
theorem midpoint_step (a b : ℝ) : step (1/2) a b = mean a b := by
  unfold step mean
  ring

theorem midpoint_equal (a b : ℝ) : step (1/2) a b = step (1/2) b a := by
  rw [midpoint_step, midpoint_step]
  unfold mean
  ring

/-!
# 17. Reading a certificate

The preceding identities establish claims about real scalar
functions and a two-vertex graph. The round Ricci flow discussion
uses the standard geometric reduction as a hypothesis. A full
formalization would construct the sphere metric and its Ricci tensor,
prove the scaling law, and connect the scalar solution to the tensor
equation. General short-time existence and singularity analysis
also remain to be developed.

Exercise 17. Combine positivity and curvature comparison.
-/
theorem curvature_before_extinction (a b s t : ℝ)
    (hb : 0 < b) (hs : s < t) (ht : t < a/b) :
    curvature (scale a b s) < curvature (scale a b t) := by
  exact curvature_increases _ _ (scale_positive a b t hb ht)
    (scale_decreases a b s t hb hs)

end G20
