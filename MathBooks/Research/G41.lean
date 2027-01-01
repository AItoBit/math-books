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

namespace G41

/-!
# Comparison Geometry

A study edition on scalar Jacobi equations · 2026

Comparison geometry asks how curvature bounds control the separation
of nearby geodesics. Along a radial geodesic in a space of constant
sectional curvature, the Jacobi equation reduces to a scalar equation.
This draft develops the algebra and differential identities used in
that reduction. Global comparison theorems and their geometric
hypotheses remain to be formalized.
-/

/-!
# 1. Radial separation

A scalar Jacobi field records the length factor of a perpendicular
variation along a geodesic. In flat space the radial solution with
initial derivative one is the distance parameter itself.

Exercise 1. Verify the flat initial conditions.
-/
def flat (r : ℝ) : ℝ := r

theorem flat_zero : flat 0 = 0 := rfl
theorem flat_deriv (r : ℝ) : HasDerivAt flat 1 r := by
  exact hasDerivAt_id r

/-!
# 2. Positive curvature

For unit positive curvature the normalized solution is sine.
The first positive zero occurs at pi, which is the conjugate
distance in the round model.

Exercise 2. Differentiate the spherical solution.
-/
def spherical (r : ℝ) : ℝ := Real.sin r

theorem spherical_zero : spherical 0 = 0 := Real.sin_zero
theorem spherical_deriv (r : ℝ) : HasDerivAt spherical (Real.cos r) r := by
  exact Real.hasDerivAt_sin r
theorem spherical_pi : spherical Real.pi = 0 := Real.sin_pi

/-!
# 3. Negative curvature

For unit negative curvature the normalized solution is hyperbolic
sine. Its derivative is hyperbolic cosine. These functions grow
along the radial direction in the hyperbolic model.

Exercise 3. Compute the derivative at the origin.
-/
def hyperbolic (r : ℝ) : ℝ := Real.sinh r

theorem hyperbolic_zero : hyperbolic 0 = 0 := Real.sinh_zero
theorem hyperbolic_deriv (r : ℝ) : HasDerivAt hyperbolic (Real.cosh r) r := by
  exact Real.hasDerivAt_sinh r
theorem hyperbolic_initial : HasDerivAt hyperbolic 1 0 := by
  simpa using hyperbolic_deriv 0

/-!
# 4. The spherical Jacobi equation

A second derivative determines the restoring acceleration of the
separation factor. The sine and cosine derivatives give the
oscillator equation directly.

Exercise 4. Verify the second derivative.
-/
theorem spherical_second (r : ℝ) :
    HasDerivAt (fun x => Real.cos x) (- spherical r) r := by
  exact Real.hasDerivAt_cos r

theorem spherical_energy (r : ℝ) :
    (spherical r)^2 + (Real.cos r)^2 = 1 := by
  unfold spherical
  nlinarith [Real.sin_sq_add_cos_sq r]

/-!
# 5. The hyperbolic Jacobi equation

The sign of the curvature term changes the oscillator into an
unstable equation. Its conserved quadratic expression is
hyperbolic rather than Euclidean.

Exercise 5. Verify the second derivative.
-/
theorem hyperbolic_second (r : ℝ) :
    HasDerivAt (fun x => Real.cosh x) (hyperbolic r) r := by
  exact Real.hasDerivAt_cosh r

theorem hyperbolic_energy (r : ℝ) :
    (Real.cosh r)^2 - (hyperbolic r)^2 = 1 := by
  unfold hyperbolic
  nlinarith [Real.cosh_sq_sub_sinh_sq r]

/-!
# 6. General scalar equations

Write j for the separation and v for its derivative. The first
order system j' = v, v' = -K j is the Jacobi equation at
constant curvature K. The energy v squared plus K times j
squared is conserved at the derivative level.

Exercise 6. Derive the energy identity.
-/
def energy (k j v : ℝ) : ℝ := v^2 + k*j^2

theorem energy_deriv (j v : ℝ → ℝ) (k r : ℝ)
    (hj : HasDerivAt j (v r) r)
    (hv : HasDerivAt v (-k*j r) r) :
    HasDerivAt (fun x => energy k (j x) (v x)) 0 r := by
  have hd := (hv.pow 2).add ((hj.pow 2).const_mul k)
  convert hd using 1 <;> first | (funext x; rfl) | (simp [energy] <;> ring)

/-!
# 7. Positive energy bounds

If curvature is positive, the energy controls both separation and
velocity. At a fixed time these inequalities follow from the
nonnegativity of each summand.

Exercise 7. Bound each contribution.
-/
theorem energy_velocity (k j v : ℝ) (hk : 0 ≤ k) :
    v^2 ≤ energy k j v := by
  unfold energy
  have h := mul_nonneg hk (sq_nonneg j)
  linarith

theorem energy_separation (k j v : ℝ) :
    k*j^2 ≤ energy k j v := by
  unfold energy
  have h := sq_nonneg v
  linarith

/-!
# 8. Curvature zero

When curvature vanishes the energy controls only velocity.
A nonzero velocity can accumulate an arbitrarily large separation.
The flat model realizes this behavior.

Exercise 8. Compute the flat energy.
-/
theorem zero_energy (j v : ℝ) : energy 0 j v = v^2 := by
  simp [energy]

theorem flat_energy (r : ℝ) : energy 0 (flat r) 1 = 1 := by
  simp [energy]

/-!
# 9. Two Jacobi fields

For two fields with the same curvature, the Wronskian measures
their linear independence. Its derivative vanishes. The formula
also supplies the starting point for comparison when the
curvatures differ.

Exercise 9. Define the Wronskian and differentiate it.
-/
def wronskian (j v p w : ℝ) : ℝ := j*w-v*p

theorem wronskian_deriv (j v p w : ℝ → ℝ) (k l r : ℝ)
    (hj : HasDerivAt j (v r) r)
    (hv : HasDerivAt v (-k*j r) r)
    (hp : HasDerivAt p (w r) r)
    (hw : HasDerivAt w (-l*p r) r) :
    HasDerivAt (fun x => wronskian (j x) (v x) (p x) (w x))
      ((k-l)*j r*p r) r := by
  have hd := (hj.mul hw).sub (hv.mul hp)
  convert hd using 1 <;> first | (funext x; rfl) | (simp [wronskian] <;> ring)

theorem equal_curvature_wronskian (j v p w : ℝ → ℝ) (k r : ℝ)
    (hj : HasDerivAt j (v r) r)
    (hv : HasDerivAt v (-k*j r) r)
    (hp : HasDerivAt p (w r) r)
    (hw : HasDerivAt w (-k*p r) r) :
    HasDerivAt (fun x => wronskian (j x) (v x) (p x) (w x)) 0 r := by
  simpa using wronskian_deriv j v p w k k r hj hv hp hw

/-!
# 10. Comparison sign

If both radial factors are nonnegative, the sign of the
Wronskian derivative follows from the curvature ordering.
A global comparison requires initial data and control of zeros.

Exercise 10. Establish the sign of the derivative.
-/
theorem wronskian_sign (k l j p : ℝ)
    (hkl : l ≤ k) (hj : 0 ≤ j) (hp : 0 ≤ p) :
    0 ≤ (k-l)*j*p := by
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hkl) hj) hp

/-!
# 11. Ratios of radial factors

The derivative of the ratio of two positive radial factors
can be expressed through the Wronskian. This identity is useful
on intervals where the denominator does not vanish.

Exercise 11. Differentiate a quotient.
-/
theorem ratio_deriv (j v p w : ℝ → ℝ) (r : ℝ)
    (hj : HasDerivAt j (v r) r)
    (hp : HasDerivAt p (w r) r) (hp0 : p r ≠ 0) :
    HasDerivAt (fun x => j x / p x)
      (-(wronskian (j r) (v r) (p r) (w r)) / (p r)^2) r := by
  convert hj.div hp hp0 using 1 <;> simp [wronskian] <;> ring

theorem ratio_sign (j v p w : ℝ)
    (h : 0 ≤ wronskian j v p w) :
    -(wronskian j v p w) / p^2 ≤ 0 := by
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) (sq_nonneg p)

/-!
# 12. Rescaling curvature

For positive curvature k, the normalized solution is
sin(sqrt(k) r) divided by sqrt(k). A change of units in
the radial parameter restores the unit curvature solution.

Exercise 12. Check the derivative after rescaling.
-/
def model (k r : ℝ) : ℝ := Real.sin (Real.sqrt k * r) / Real.sqrt k

theorem model_zero (k : ℝ) : model k 0 = 0 := by
  simp [model]

theorem model_deriv (k r : ℝ) (hk : 0 < k) :
    HasDerivAt (model k) (Real.cos (Real.sqrt k*r)) r := by
  have hs : Real.sqrt k ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hk)
  have hd := ((Real.hasDerivAt_sin (Real.sqrt k*r)).comp r
    ((hasDerivAt_id r).const_mul (Real.sqrt k))).div_const (Real.sqrt k)
  convert hd using 1 <;> first | (funext x; rfl) | (simp [model, hs])

theorem model_initial (k : ℝ) (hk : 0 < k) :
    HasDerivAt (model k) 1 0 := by
  simpa using model_deriv k 0 hk

/-!
# 13. The first spherical zero

The rescaled spherical solution vanishes at pi divided by
the square root of curvature. This gives the model distance
that appears in conjugate-radius comparison.

Exercise 13. Compute the model zero.
-/
theorem model_zero_at (k : ℝ) (hk : 0 < k) :
    model k (Real.pi / Real.sqrt k) = 0 := by
  have hs : Real.sqrt k ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hk)
  have he : Real.sqrt k * (Real.pi / Real.sqrt k) = Real.pi := by
    field_simp
  simp [model, he]

theorem model_positive (k r : ℝ) (hk : 0 < k)
    (hr : 0 < r) (hr' : r < Real.pi / Real.sqrt k) :
    0 < model k r := by
  have hs := Real.sqrt_pos.2 hk
  have hlt : Real.sqrt k * r < Real.pi := by
    have := (lt_div_iff₀ hs).mp hr'
    nlinarith
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos hs hr) hlt) hs

/-!
# 14. Scope of the comparison

The identities above concern scalar functions. A geometric proof
must construct the exponential map, the Jacobi field and the
curvature operator. Cut points and global topology require
additional arguments. The scalar identities provide local
certificates for those future developments.

Exercise 14. Compare the model distances for two curvatures.
-/
theorem radius_order (k l : ℝ) (hk : 0 < k) (hkl : k ≤ l) :
    Real.pi / Real.sqrt l ≤ Real.pi / Real.sqrt k := by
  have hs := Real.sqrt_pos.2 hk
  have ht := Real.sqrt_pos.2 (lt_of_lt_of_le hk hkl)
  exact div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) hs
    (Real.sqrt_le_sqrt hkl)

end G41
