import MathBooks.Studies.CalculusNewton
import MathBooks.Studies.CalculusQuadrature
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option doc.verso true
set_option warningAsError true
set_option doc.verso.suggestions false

open Filter Set
open scoped Topology
namespace MathBooks.CalculusProofCompanion







/-!
# Calculus
## A proof companion

This short study edition explores how derivative rules, algebraic estimates and interval integrals work together. It assumes familiarity with real numbers, functions and limits. It develops selected examples in full. It does not cover the entire calculus syllabus or formalize every result in the source volume.

The motivating source is Duc-Tam Nguyen, *Math 3.0, Volume N1: Calculus*, version 0.1.90 (2026), licensed CC BY-NC-SA 4.0. This independently written adaptation is distributed under the same license.
-/

-- Introductory proof declarations begin here.
noncomputable def incrementQuotient (f : ℝ → ℝ) (x h : ℝ) : ℝ :=
  (f (x + h) - f x) / h

theorem hasDerivAt_iff_increment_limit (f : ℝ → ℝ) (x m : ℝ) :
    HasDerivAt f m x ↔ Tendsto (incrementQuotient f x) (nhdsWithin 0 {0}ᶜ) (nhds m) := by
  unfold incrementQuotient
  simp only [hasDerivAt_iff_tendsto_slope_zero, smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem square_increment (x h : ℝ) (hh : h ≠ 0) :
    incrementQuotient (fun t => t ^ 2) x h = 2 * x + h := by
  unfold incrementQuotient
  apply (div_eq_iff hh).2
  ring

theorem square_derivative (x : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
  apply (hasDerivAt_iff_increment_limit _ _ _).2
  have continuousAffine : Continuous (fun h : ℝ => 2 * x + h) :=
    continuous_const.add continuous_id
  have affineLimit : Tendsto (fun h : ℝ => 2 * x + h) (nhdsWithin 0 {0}ᶜ) (nhds (2 * x)) := by
    simpa only [add_zero] using
      (continuousAffine.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  apply affineLimit.congr'
  exact Filter.mem_of_superset self_mem_nhdsWithin (fun h hh =>
    (square_increment x h (by simpa using hh)).symm)

theorem square_at_three : HasDerivAt (fun t : ℝ => t ^ 2) 6 3 := by
  convert square_derivative 3 using 1
  norm_num

theorem square_increment_at_three (h : ℝ) (hh : h ≠ 0) :
    |incrementQuotient (fun t => t ^ 2) 3 h - 6| = |h| := by
  rw [square_increment 3 h hh]
  congr 1
  ring

theorem square_increment_zero_fails :
    incrementQuotient (fun t => t ^ 2) 3 0 ≠ 2 * (3 : ℝ) + 0 := by
  norm_num [incrementQuotient]

theorem quadratic_derivative (a b c x : ℝ) :
    HasDerivAt (fun t : ℝ => a * t ^ 2 + b * t + c) (2 * a * x + b) x := by
  have squareTerm := (square_derivative x).const_mul a
  have linearTerm := (hasDerivAt_id x).const_mul b
  convert (squareTerm.add linearTerm).add_const c using 1
  · funext t
    rfl
  · ring

theorem quadratic_increment (a b c x h : ℝ) (hh : h ≠ 0) :
    incrementQuotient (fun t => a * t ^ 2 + b * t + c) x h =
      2 * a * x + b + a * h := by
  unfold incrementQuotient
  apply (div_eq_iff hh).2
  ring

theorem quadratic_at_two :
    HasDerivAt (fun t : ℝ => 3 * t ^ 2 - 4 * t + 7) 8 2 := by
  have slope := quadratic_derivative 3 (-4) 7 2
  convert slope using 1
  · funext t
    ring
  · norm_num

theorem quadratic_symmetric_sample (a b c x h : ℝ) (hh : h ≠ 0) :
    let f := fun t => a * t ^ 2 + b * t + c
    (incrementQuotient f x h + incrementQuotient f x (-h)) / 2 =
      2 * a * x + b := by
  dsimp only
  rw [quadratic_increment a b c x h hh, quadratic_increment a b c x (-h) (neg_ne_zero.mpr hh)]
  ring

theorem logistic_derivative (r x : ℝ) :
    HasDerivAt (fun t : ℝ => r * t * (1 - t)) (r * (1 - 2 * x)) x := by
  have rising := (hasDerivAt_id x).const_mul r
  have falling : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  convert rising.mul falling using 1
  · funext t
    rfl
  · dsimp [id]
    ring

theorem logistic_endpoints (r : ℝ) :
    r * 0 * (1 - 0) = 0 ∧ r * 1 * (1 - 1) = 0 := by
  constructor <;> ring

theorem logistic_slope_sign (r x : ℝ) (hr : 0 < r) :
    (0 < r * (1 - 2 * x) ↔ x < 1 / 2) ∧
    (r * (1 - 2 * x) < 0 ↔ 1 / 2 < x) := by
  constructor
  · rw [show (0 : ℝ) = r * 0 by ring, mul_lt_mul_iff_right₀ hr]
    constructor <;> intro hx <;> linarith
  · rw [show (0 : ℝ) = r * 0 by ring, mul_lt_mul_iff_right₀ hr]
    constructor <;> intro hx <;> linarith

theorem logistic_midpoint_derivative (r : ℝ) :
    HasDerivAt (fun t : ℝ => r * t * (1 - t)) 0 (1 / 2) := by
  convert logistic_derivative r (1 / 2) using 1
  ring

theorem logistic_midpoint_gap (r x : ℝ) :
    r / 4 - r * x * (1 - x) = r * (x - 1 / 2) ^ 2 := by
  ring

theorem logistic_unique_maximum (r : ℝ) (hr : 0 < r) :
    (∀ x : ℝ, r * x * (1 - x) ≤ r / 4) ∧
    (∀ x : ℝ, r * x * (1 - x) = r / 4 ↔ x = 1 / 2) := by
  constructor
  · intro x
    have nonnegative := mul_nonneg hr.le (sq_nonneg (x - 1 / 2))
    linarith [logistic_midpoint_gap r x]
  · intro x
    constructor
    · intro equal
      by_contra different
      have positive := mul_pos hr (sq_pos_of_ne_zero (sub_ne_zero.mpr different))
      linarith [logistic_midpoint_gap r x]
    · rintro rfl
      ring

theorem logistic_negative_minimum (r : ℝ) (hr : r < 0) :
    (∀ x : ℝ, r / 4 ≤ r * x * (1 - x)) ∧
    (∀ x : ℝ, r * x * (1 - x) = r / 4 ↔ x = 1 / 2) := by
  have positive := logistic_unique_maximum (-r) (neg_pos.mpr hr)
  constructor
  · intro x
    linarith [positive.1 x]
  · intro x
    constructor
    · intro equal
      apply (positive.2 x).1
      linarith
    · rintro rfl
      ring

theorem logistic_zero_flat (x : ℝ) :
    (0 : ℝ) * x * (1 - x) = 0 ∧
    ∀ y : ℝ, (0 : ℝ) * y * (1 - y) ≤ 0 * x * (1 - x) := by
  constructor
  · ring
  · intro y
    simp

theorem sine_square_period (x : ℝ) :
    Real.sin (x + Real.pi) ^ 2 = Real.sin x ^ 2 := by
  rw [Real.sin_add_pi]
  ring

theorem sine_derivative (x : ℝ) : HasDerivAt (fun t : ℝ => Real.sin t ^ 2)
    (2 * Real.sin x * Real.cos x) x := by
  convert (Real.hasDerivAt_sin x).pow 2 using 1
  norm_num

theorem sine_square_peak_gap (x : ℝ) : 1 - Real.sin x ^ 2 = Real.cos x ^ 2 := by
  linarith [Real.sin_sq_add_cos_sq x]

theorem sine_square_maximum (x : ℝ) :
    Real.sin x ^ 2 ≤ Real.sin (Real.pi / 2) ^ 2 := by
  rw [Real.sin_pi_div_two, one_pow]
  linarith [sine_square_peak_gap x, sq_nonneg (Real.cos x)]

theorem sine_square_at_zero : HasDerivAt (fun t : ℝ => Real.sin t ^ 2) 0 0 := by
  simpa only [Real.sin_zero, mul_zero, zero_mul] using sine_derivative 0

theorem sine_square_shifted_complement (x : ℝ) :
    Real.sin x ^ 2 + Real.sin (x + Real.pi / 2) ^ 2 = 1 := by
  rw [Real.sin_add_pi_div_two]
  exact Real.sin_sq_add_cos_sq x

theorem sine_square_shifted_slopes (x : ℝ) :
    deriv (fun t : ℝ => Real.sin t ^ 2) x +
      deriv (fun t : ℝ => Real.sin t ^ 2) (x + Real.pi / 2) = 0 := by
  rw [(sine_derivative x).deriv, (sine_derivative (x + Real.pi / 2)).deriv,
    Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]
  ring

theorem exponential_derivative (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp t + t) (Real.exp x + 1) x :=
  (Real.hasDerivAt_exp x).add (hasDerivAt_id x)

theorem exponential_linear_slope (b x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp t + b * t) (Real.exp x + b) x := by
  have trend := (hasDerivAt_id x).const_mul b
  convert (Real.hasDerivAt_exp x).add trend using 1
  · funext t
    rfl
  · rw [mul_one]

theorem exponential_minus_identity (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp t - t) (Real.exp x - 1) x :=
  (Real.hasDerivAt_exp x).sub (hasDerivAt_id x)

theorem exponential_minus_identity_sign (x : ℝ) :
    (deriv (fun t : ℝ => Real.exp t - t) x < 0 ↔ x < 0) ∧
    (0 < deriv (fun t : ℝ => Real.exp t - t) x ↔ 0 < x) := by
  rw [(exponential_minus_identity x).deriv]
  constructor
  · rw [sub_neg, ← Real.exp_zero, Real.exp_lt_exp]
  · rw [sub_pos, ← Real.exp_zero, Real.exp_lt_exp]

theorem exponential_cancel_rate (x b : ℝ) :
    deriv (fun t : ℝ => Real.exp t + b * t) x = 0 ↔ b = -Real.exp x := by
  rw [(exponential_linear_slope b x).deriv]
  constructor <;> intro h <;> linarith

theorem exponential_stationary_at_log (c : ℝ) (hc : 0 < c) :
    HasDerivAt (fun t : ℝ => Real.exp t + (-c) * t) 0 (Real.log c) := by
  convert exponential_linear_slope (-c) (Real.log c) using 1
  rw [Real.exp_log hc, add_neg_cancel]

theorem quadratic_remainder (x h : ℝ) :
    (x + h) ^ 2 - x ^ 2 - 2 * x * h = h ^ 2 := by ring

theorem quadratic_remainder_over_increment (x h : ℝ) (hh : h ≠ 0) :
    |(x + h) ^ 2 - x ^ 2 - 2 * x * h| / |h| = |h| := by
  rw [quadratic_remainder, abs_pow]
  apply (div_eq_iff (abs_ne_zero.mpr hh)).2
  ring

theorem quadratic_remainder_budget (x h δ : ℝ) (hh : |h| ≤ δ) :
    |(x + h) ^ 2 - x ^ 2 - 2 * x * h| ≤ δ ^ 2 := by
  rw [quadratic_remainder, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg h) hh 2

theorem quadratic_remainder_tenth :
    (3 : ℝ) ^ 2 + 2 * 3 * (1 / 10) = 48 / 5 ∧
    (3 + (1 : ℝ) / 10) ^ 2 = 961 / 100 ∧
    (3 + (1 : ℝ) / 10) ^ 2 - (3 ^ 2 + 2 * 3 * (1 / 10)) = 1 / 100 := by
  norm_num

theorem quadratic_remainder_negative_step :
    (3 : ℝ) ^ 2 + 2 * 3 * (-(1 / 5)) = 39 / 5 ∧
    (3 - (1 : ℝ) / 5) ^ 2 = 196 / 25 ∧
    (3 - (1 : ℝ) / 5) ^ 2 - (3 ^ 2 + 2 * 3 * (-(1 / 5))) = 1 / 25 := by
  norm_num

theorem quadratic_remainder_sharp_budget (x δ : ℝ) (hδ : 0 ≤ δ) :
    |δ| ≤ δ ∧ |(x + δ) ^ 2 - x ^ 2 - 2 * x * δ| = δ ^ 2 := by
  constructor
  · rw [abs_of_nonneg hδ]
  · rw [quadratic_remainder, abs_of_nonneg (sq_nonneg δ)]

#print axioms sine_square_period
#print axioms sine_derivative
#print axioms sine_square_peak_gap
#print axioms sine_square_maximum
#print axioms sine_square_at_zero
#print axioms sine_square_shifted_complement
#print axioms sine_square_shifted_slopes
#print axioms exponential_derivative
#print axioms exponential_linear_slope
#print axioms exponential_minus_identity
#print axioms exponential_minus_identity_sign
#print axioms exponential_cancel_rate
#print axioms exponential_stationary_at_log
#print axioms quadratic_remainder
#print axioms quadratic_remainder_over_increment
#print axioms quadratic_remainder_budget
#print axioms quadratic_remainder_tenth
#print axioms quadratic_remainder_negative_step
#print axioms quadratic_remainder_sharp_budget
#print axioms incrementQuotient
#print axioms hasDerivAt_iff_increment_limit
#print axioms square_increment
#print axioms square_derivative
#print axioms square_at_three
#print axioms square_increment_at_three
#print axioms square_increment_zero_fails
#print axioms quadratic_derivative
#print axioms quadratic_increment
#print axioms quadratic_at_two
#print axioms quadratic_symmetric_sample
#print axioms logistic_derivative
#print axioms logistic_endpoints
#print axioms logistic_slope_sign
#print axioms logistic_midpoint_derivative
#print axioms logistic_midpoint_gap
#print axioms logistic_unique_maximum
#print axioms logistic_negative_minimum
#print axioms logistic_zero_flat
/-- Two-point coordinates for the increment quotient. -/
noncomputable def secantSlope (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (f y - f x) / (y - x)

theorem secant_eq_increment (f : ℝ → ℝ) (x y : ℝ) :
    secantSlope f x y = incrementQuotient f x (y - x) := by
  unfold secantSlope incrementQuotient
  rw [add_sub_cancel]

theorem secant_quadratic (x y : ℝ) :
    y ^ 2 - x ^ 2 = (y - x) * (y + x) := by
  ring

theorem square_secant (x y : ℝ) (hxy : x ≠ y) :
    secantSlope (fun t => t ^ 2) x y = y + x := by
  unfold secantSlope
  apply (div_eq_iff (sub_ne_zero.mpr hxy.symm)).2
  rw [secant_quadratic, mul_comm]

theorem secant_swap (f : ℝ → ℝ) (x y : ℝ) :
    secantSlope f y x = secantSlope f x y := by
  unfold secantSlope
  rw [← neg_sub (f y), ← neg_sub y, neg_div_neg_eq]

theorem square_secant_midpoint (x y : ℝ) (hxy : x < y) :
    let m := (x + y) / 2
    m ∈ Ioo x y ∧
      HasDerivAt (fun t => t ^ 2) (secantSlope (fun t => t ^ 2) x y) m := by
  dsimp
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  rw [square_secant x y hxy.ne, show y + x = 2 * ((x + y) / 2) by ring]
  exact square_derivative _

theorem square_secant_two_five :
    (5 : ℝ) - 2 = 3 ∧ (5 : ℝ) ^ 2 - 2 ^ 2 = 21 ∧
      secantSlope (fun t : ℝ => t ^ 2) 2 5 = 7 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [square_secant 2 5 (by norm_num)]
  norm_num

theorem square_secant_symmetric (a : ℝ) (ha : 0 < a) :
    secantSlope (fun t => t ^ 2) (-a) a = 0 := by
  rw [square_secant (-a) a (by linarith)]
  ring

theorem cube_derivative (x : ℝ) : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by
  convert (square_derivative x).mul (hasDerivAt_id x) using 1
  · funext t
    change t ^ 3 = t ^ 2 * t
    ring
  · change 3 * x ^ 2 = (2 * x) * x + x ^ 2 * 1
    ring

theorem cube_secant_not_midpoint :
    secantSlope (fun t : ℝ => t ^ 3) 0 2 = 4 ∧
      HasDerivAt (fun t : ℝ => t ^ 3) 3 1 ∧
      deriv (fun t : ℝ => t ^ 3) 1 ≠ secantSlope (fun t : ℝ => t ^ 3) 0 2 := by
  have chord : secantSlope (fun t : ℝ => t ^ 3) 0 2 = 4 := by norm_num [secantSlope]
  have tangent : HasDerivAt (fun t : ℝ => t ^ 3) 3 1 := by
    simpa using cube_derivative 1
  exact ⟨chord, tangent, by rw [tangent.deriv, chord]; norm_num⟩

theorem slope_bound (x y M : ℝ) (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |y ^ 2 - x ^ 2| ≤ 2 * M * |y - x| := by
  rw [secant_quadratic, abs_mul]
  have sumBound : |y + x| ≤ 2 * M := (abs_add_le y x).trans (by linarith)
  calc
    |y - x| * |y + x| ≤ |y - x| * (2 * M) :=
      mul_le_mul_of_nonneg_left sumBound (abs_nonneg _)
    _ = _ := by ring

/-- A positive gap from the right endpoint witnesses failure of any smaller rate. -/
theorem square_bound_sharp (M C : ℝ) (hM : 0 < M) (hC : C < 2 * M) :
    ∃ x ∈ Icc 0 M, x < M ∧ C * |M - x| < |M ^ 2 - x ^ 2| := by
  let δ := min M ((2 * M - C) / 2)
  have hδ : 0 < δ := lt_min hM (by linarith)
  have δleM : δ ≤ M := min_le_left _ _
  have gapBound : δ ≤ (2 * M - C) / 2 := min_le_right _ _
  have xNonneg : 0 ≤ M - δ := sub_nonneg.mpr δleM
  have xLtM : M - δ < M := by linarith
  have distancePos : 0 < M - (M - δ) := sub_pos.mpr xLtM
  have sumNonneg : 0 ≤ M + (M - δ) := add_nonneg hM.le xNonneg
  have rate : C < M + (M - δ) := by linarith
  refine ⟨M - δ, ⟨xNonneg, xLtM.le⟩, xLtM, ?_⟩
  rw [secant_quadratic, abs_mul, abs_of_pos distancePos, abs_of_nonneg sumNonneg]
  rw [mul_comm C]
  exact mul_lt_mul_of_pos_left rate distancePos

theorem square_no_global_bound (C : ℝ) :
    ∃ x y : ℝ, x < y ∧ C * |y - x| < |y ^ 2 - x ^ 2| := by
  let x := |C| + 1
  have step : (x + 1) - x = 1 := by ring
  have sumNonneg : 0 ≤ (x + 1) + x := by dsimp [x]; linarith [abs_nonneg C]
  refine ⟨x, x + 1, by linarith, ?_⟩
  rw [secant_quadratic, abs_mul, step, abs_one, mul_one, one_mul, abs_of_nonneg sumNonneg]
  dsimp [x]
  linarith [le_abs_self C, abs_nonneg C]

/-- Subtract the affine chord, then apply Rolle to the difference. -/
theorem secantSlope_attained {f D : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b))
    (hder : ∀ t ∈ Ioo a b, HasDerivAt f (D t) t) :
    ∃ c ∈ Ioo a b, D c = secantSlope f a b := by
  let m := secantSlope f a b
  let g : ℝ → ℝ := f - fun t => m * t
  have chord : m * (b - a) = f b - f a := by
    exact (eq_div_iff (sub_ne_zero.mpr hab.ne.symm)).mp (show m = _ from rfl)
  have sameEndpoints : g a = g b := by
    change f a - m * a = f b - m * b
    rw [mul_sub] at chord
    linarith
  have gCont : ContinuousOn g (Icc a b) :=
    hcont.sub (continuousOn_const.mul continuousOn_id)
  have gDeriv (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt g (D t - m) t := by
    simpa [g] using (hder t ht).sub ((hasDerivAt_id t).const_mul m)
  obtain ⟨c, hc, hzero⟩ := exists_hasDerivAt_eq_zero hab gCont sameEndpoints gDeriv
  exact ⟨c, hc, sub_eq_zero.mp hzero⟩

theorem change_le_of_derivative_bound {f D : ℝ → ℝ} {a b K : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b))
    (hder : ∀ t ∈ Ioo a b, HasDerivAt f (D t) t)
    (hbound : ∀ t ∈ Ioo a b, |D t| ≤ K) :
    |f b - f a| ≤ K * |b - a| := by
  rcases hab.eq_or_lt with rfl | hab'
  · simp
  obtain ⟨c, hc, hrate⟩ := secantSlope_attained hab' hcont hder
  have heq : D c * (b - a) = f b - f a :=
    (eq_div_iff (sub_ne_zero.mpr hab'.ne.symm)).mp hrate
  rw [← heq, abs_mul]
  exact mul_le_mul_of_nonneg_right (hbound c hc) (abs_nonneg _)

theorem square_bound_three (x y : ℝ) (hx : |x| ≤ 3) (hy : |y| ≤ 3) :
    |y ^ 2 - x ^ 2| ≤ 6 * |y - x| := by
  simpa only [show (2 : ℝ) * 3 = 6 by norm_num] using slope_bound x y 3 hx hy

theorem cube_bound_one (a b : ℝ) (ha : -1 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    |b ^ 3 - a ^ 3| ≤ 3 * |b - a| := by
  apply change_le_of_derivative_bound (D := fun t => 3 * t ^ 2) hab
  · exact (continuous_id.pow 3).continuousOn
  · intro t _
    exact cube_derivative t
  · intro t ht
    have nonneg : 0 ≤ 3 * t ^ 2 := mul_nonneg (by norm_num) (sq_nonneg t)
    have low : 0 ≤ 1 + t := by linarith [ht.1]
    have high : 0 ≤ 1 - t := by linarith [ht.2]
    rw [abs_of_nonneg nonneg]
    nlinarith [mul_nonneg low high]

theorem zero_derivative_equal_values {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b))
    (hder : ∀ t ∈ Ioo a b, HasDerivAt f 0 t) :
    f b = f a := by
  have bound := change_le_of_derivative_bound (D := fun _ => 0) hab hcont hder
    (K := 0) (by intro t _; simp)
  have hzero : |f b - f a| = 0 := by
    simp only [zero_mul] at bound
    exact le_antisymm bound (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp hzero)

#print axioms secantSlope
#print axioms secant_eq_increment
#print axioms secant_quadratic
#print axioms square_secant
#print axioms secant_swap
#print axioms square_secant_midpoint
#print axioms square_secant_two_five
#print axioms square_secant_symmetric
#print axioms cube_derivative
#print axioms cube_secant_not_midpoint
#print axioms slope_bound
#print axioms square_bound_sharp
#print axioms square_no_global_bound
#print axioms secantSlope_attained
#print axioms change_le_of_derivative_bound
#print axioms square_bound_three
#print axioms cube_bound_one
#print axioms zero_derivative_equal_values
theorem interval_integrable_on_both (f : ℝ → ℝ) (a b : ℝ) :
    IntervalIntegrable f MeasureTheory.volume a b ↔
      MeasureTheory.IntegrableOn f (Ioc a b) ∧
        MeasureTheory.IntegrableOn f (Ioc b a) :=
  Iff.rfl

theorem interval_integral_as_difference (f : ℝ → ℝ) (a b : ℝ) :
    (∫ x in a..b, f x) =
      (∫ x in Ioc a b, f x) - ∫ x in Ioc b a, f x :=
  rfl

theorem interval_integral_in_order (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∫ x in a..b, f x) = ∫ x in Ioc a b, f x := by
  rw [interval_integral_as_difference, Ioc_eq_empty (not_lt.mpr hab)]
  simp

theorem interval_integral_sum {a b : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f MeasureTheory.volume a b)
    (hg : IntervalIntegrable g MeasureTheory.volume a b) :
    (∫ x in a..b, f x + g x) = (∫ x in a..b, f x) + ∫ x in a..b, g x := by
  simp only [interval_integral_as_difference,
    MeasureTheory.integral_add hf.1 hg.1, MeasureTheory.integral_add hf.2 hg.2]
  ring

theorem interval_integral_readings {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f MeasureTheory.volume 0 1)
    (hg : IntervalIntegrable g MeasureTheory.volume 0 1)
    (hfirst : (∫ x in (0 : ℝ)..1, f x) = 2)
    (hsecond : (∫ x in (0 : ℝ)..1, g x) = 3) :
    (∫ x in (0 : ℝ)..1, f x + g x) = 5 := by
  rw [interval_integral_sum hf hg, hfirst, hsecond]
  norm_num

theorem interval_integral_measurement_difference {a b : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f MeasureTheory.volume a b)
    (hg : IntervalIntegrable g MeasureTheory.volume a b) :
    (∫ x in a..b, f x - g x) = (∫ x in a..b, f x) - ∫ x in a..b, g x := by
  calc
    (∫ x in a..b, f x - g x) =
        (∫ x in a..b, f x) + ∫ x in a..b, -g x := by
      simpa only [sub_eq_add_neg, Pi.neg_apply] using (interval_integral_sum hf hg.neg)
    _ = (∫ x in a..b, f x) - ∫ x in a..b, g x := by
      rw [intervalIntegral.integral_neg, ← sub_eq_add_neg]

theorem constant_on_ordered_slice (a b c : ℝ) (hab : a ≤ b) :
    (∫ _ in Ioc a b, c) = (b - a) * c := by
  rw [MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul]

theorem interval_integral_constant (a b c : ℝ) :
    (∫ _ in a..b, c) = (b - a) * c := by
  rcases le_total a b with hab | hba
  · rw [interval_integral_in_order _ hab, constant_on_ordered_slice a b c hab]
  · rw [interval_integral_as_difference, Ioc_eq_empty (not_lt.mpr hba),
      MeasureTheory.setIntegral_empty, constant_on_ordered_slice b a c hba]
    ring

theorem interval_integral_constant_calibration {a b A c : ℝ} (hab : a ≠ b) :
    (∫ _ in a..b, c) = A ↔ c = A / (b - a) := by
  have hwidth : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [interval_integral_constant, mul_comm, eq_div_iff hwidth]

theorem interval_integral_const_reverse_example :
    (∫ _ in (5 : ℝ)..2, (3 : ℝ)) = -9 ∧ (-9 : ℝ) / (2 - 5) = 3 := by
  constructor
  · rw [interval_integral_constant]
    norm_num
  · norm_num

theorem interval_integral_bias {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f MeasureTheory.volume a b) (c : ℝ) :
    (∫ x in a..b, f x + c) = (∫ x in a..b, f x) + (b - a) * c := by
  rw [interval_integral_sum hf (continuous_const.intervalIntegrable a b),
    interval_integral_constant]

theorem interval_integral_constant_same_data (a c d : ℝ) :
    (∫ _ in a..a, c) = (∫ _ in a..a, d) := by
  rw [interval_integral_constant, interval_integral_constant, sub_self, zero_mul, zero_mul]

theorem interval_integral_reverse (a b : ℝ) (f : ℝ → ℝ) :
    (∫ x in b..a, f x) = -(∫ x in a..b, f x) := by
  simp only [interval_integral_as_difference, neg_sub]

theorem interval_integral_closed_path (f : ℝ → ℝ) (a b : ℝ) :
    (∫ x in a..b, f x) + (∫ x in b..a, f x) = 0 := by
  rw [interval_integral_reverse a b f, add_neg_cancel]

theorem interval_integral_zero_width (a : ℝ) (f : ℝ → ℝ) :
    (∫ x in a..a, f x) = 0 := by
  rw [interval_integral_as_difference, sub_self]

theorem interval_integral_positive_rate_negative :
    IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume 2 0 ∧
      (∀ x : ℝ, 0 < (fun _ : ℝ => (1 : ℝ)) x) ∧
      (∫ _ in (2 : ℝ)..0, (1 : ℝ)) < 0 := by
  refine ⟨continuous_const.intervalIntegrable 2 0, ?_, ?_⟩
  · intro x
    exact zero_lt_one
  · rw [interval_integral_constant]
    norm_num

theorem interval_integral_split_ordered {f : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c)
    (hf : IntervalIntegrable f MeasureTheory.volume a c) :
    (∫ x in a..b, f x) + (∫ x in b..c, f x) = ∫ x in a..c, f x := by
  have hleft : MeasureTheory.IntegrableOn f (Ioc a b) :=
    hf.1.mono_set (Ioc_subset_Ioc_right hbc)
  have hright : MeasureTheory.IntegrableOn f (Ioc b c) :=
    hf.1.mono_set (Ioc_subset_Ioc_left hab)
  have hdisjoint : Disjoint (Ioc a b) (Ioc b c) := by
    refine disjoint_left.2 ?_
    intro x hleftMem hrightMem
    exact (not_lt_of_ge hleftMem.2) hrightMem.1
  rw [interval_integral_in_order f hab, interval_integral_in_order f hbc,
    interval_integral_in_order f (hab.trans hbc), ← Ioc_union_Ioc_eq_Ioc hab hbc]
  exact (MeasureTheory.setIntegral_union hdisjoint measurableSet_Ioc hleft hright).symm

theorem interval_integral_split_backtrack {f : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c)
    (hf : IntervalIntegrable f MeasureTheory.volume a c) :
    (∫ x in a..c, f x) + (∫ x in c..b, f x) = ∫ x in a..b, f x := by
  rw [interval_integral_reverse b c f, ← interval_integral_split_ordered hab hbc hf]
  ring

theorem interval_integral_reverse_four (f : ℝ → ℝ)
    (h : (∫ x in (0 : ℝ)..1, f x) = 4) :
    (∫ x in (1 : ℝ)..0, f x) = -4 := by
  rw [interval_integral_reverse, h]

theorem interval_integral_abs_reverse (f : ℝ → ℝ) (a b : ℝ) :
    |∫ x in b..a, f x| = |∫ x in a..b, f x| := by
  rw [interval_integral_reverse, abs_neg]

theorem interval_integral_detour_reading {f : ℝ → ℝ}
    (hf : IntervalIntegrable f MeasureTheory.volume 0 5)
    (htotal : (∫ x in (0 : ℝ)..5, f x) = 11)
    (hreturn : (∫ x in (5 : ℝ)..2, f x) = -7) :
    (∫ x in (0 : ℝ)..2, f x) = 4 := by
  have h := interval_integral_split_backtrack (by norm_num : (0 : ℝ) ≤ 2)
    (by norm_num : (2 : ℝ) ≤ 5) hf
  rw [htotal, hreturn] at h
  linarith

#print axioms interval_integrable_on_both
#print axioms interval_integral_as_difference
#print axioms interval_integral_in_order
#print axioms interval_integral_sum
#print axioms interval_integral_readings
#print axioms interval_integral_measurement_difference
#print axioms constant_on_ordered_slice
#print axioms interval_integral_constant
#print axioms interval_integral_constant_calibration
#print axioms interval_integral_const_reverse_example
#print axioms interval_integral_bias
#print axioms interval_integral_constant_same_data
#print axioms interval_integral_reverse
#print axioms interval_integral_closed_path
#print axioms interval_integral_zero_width
#print axioms interval_integral_positive_rate_negative
#print axioms interval_integral_split_ordered
#print axioms interval_integral_split_backtrack
#print axioms interval_integral_reverse_four
#print axioms interval_integral_abs_reverse
#print axioms interval_integral_detour_reading


noncomputable def accumulatedRate (f : ℝ → ℝ) (a x : ℝ) : ℝ :=
  ∫ t in a..x, f t

theorem accumulatedRate_change {f : ℝ → ℝ} {a x y : ℝ}
    (hax : IntervalIntegrable f MeasureTheory.volume a x)
    (hxy : IntervalIntegrable f MeasureTheory.volume x y) :
    accumulatedRate f a y - accumulatedRate f a x = ∫ t in x..y, f t := by
  unfold accumulatedRate
  have split := intervalIntegral.integral_add_adjacent_intervals hax hxy
  rw [← split]
  ring

theorem distance_le_of_between {x y t : ℝ} (ht : t ∈ uIcc x y) :
    dist t x ≤ dist y x := by
  rw [Real.dist_eq, Real.dist_eq]
  rcases mem_uIcc.mp ht with ⟨hxt, hty⟩ | ⟨hyt, htx⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hxt), abs_of_nonneg (sub_nonneg.mpr (hxt.trans hty))]
    exact sub_le_sub_right hty x
  · rw [abs_of_nonpos (sub_nonpos.mpr htx), abs_of_nonpos (sub_nonpos.mpr (hyt.trans htx))]
    linarith

theorem accumulatedRate_slope_bound {f : ℝ → ℝ} {a x y K : ℝ}
    (hax : IntervalIntegrable f MeasureTheory.volume a x)
    (hxy : IntervalIntegrable f MeasureTheory.volume x y) (hyx : y ≠ x)
    (hbound : ∀ t ∈ uIcc x y, |f t - f x| ≤ K) :
    |slope (accumulatedRate f a) x y - f x| ≤ K := by
  have hwidth : y - x ≠ 0 := sub_ne_zero.mpr hyx
  have hpositive : 0 < |y - x| := abs_pos.mpr hwidth
  have herr :
      (∫ t in x..y, f t - f x) = (∫ t in x..y, f t) - (y - x) * f x := by
    rw [interval_integral_measurement_difference hxy (continuous_const.intervalIntegrable x y),
      interval_integral_constant]
  rw [slope_def_field, accumulatedRate_change hax hxy, div_sub' hwidth,
    ← herr, abs_div]
  apply (div_le_iff₀ hpositive).2
  simpa only [Real.norm_eq_abs] using
    (intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t => f t - f x) (fun t ht => by
        rw [Real.norm_eq_abs]
        exact hbound t (uIoc_subset_uIcc ht)))

theorem accumulatedRate_derivative_on {f : ℝ → ℝ} {a b x : ℝ}
    (hx : x ∈ Icc a b) (hcont : ContinuousOn f (Icc a b)) :
    HasDerivWithinAt (accumulatedRate f a) (f x) (Icc a b) x := by
  apply hasDerivWithinAt_iff_tendsto_slope.2
  apply Metric.tendsto_nhdsWithin_nhds.2
  intro ε hε
  obtain ⟨δ, hδ, hosc⟩ := Metric.continuousWithinAt_iff.1 (hcont x hx)
    (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, ?_⟩
  intro y hy hydist
  have ha : a ∈ Icc a b := ⟨le_rfl, hx.1.trans hx.2⟩
  have hax : IntervalIntegrable f MeasureTheory.volume a x :=
    (hcont.mono (uIcc_subset_Icc ha hx)).intervalIntegrable
  have hsegment := uIcc_subset_Icc hx hy.1
  have hxy : IntervalIntegrable f MeasureTheory.volume x y :=
    (hcont.mono hsegment).intervalIntegrable
  have hyx : y ≠ x := fun heq => hy.2 (mem_singleton_iff.mpr heq)
  rw [Real.dist_eq]
  apply lt_of_le_of_lt (accumulatedRate_slope_bound hax hxy hyx ?_) (half_lt_self hε)
  intro t ht
  have htx := lt_of_le_of_lt (distance_le_of_between ht) hydist
  exact le_of_lt (by simpa only [Real.dist_eq] using hosc (hsegment ht) htx)

theorem closed_interval_endpoint_directions {a b : ℝ} :
    (∀ y ∈ Icc a b \ {a}, 0 < y - a) ∧ (∀ y ∈ Icc a b \ {b}, y - b < 0) := by
  constructor
  · intro y hy
    exact sub_pos.mpr (lt_of_le_of_ne hy.1.1 (fun h => hy.2 (mem_singleton_iff.mpr h.symm)))
  · intro y hy
    exact sub_neg.mpr (lt_of_le_of_ne hy.1.2 (fun h => hy.2 (mem_singleton_iff.mpr h)))

theorem closed_interval_punctured_singleton (a : ℝ) :
    Icc a a \ {a} = ∅ := by
  rw [Icc_self, sdiff_self]

theorem accumulatedRate_derivative_inside {f : ℝ → ℝ} {a b x : ℝ}
    (hx : x ∈ Ioo a b) (hcont : ContinuousOn f (Icc a b)) :
    HasDerivAt (accumulatedRate f a) (f x) x := by
  have hinterior : Icc a b ∈ nhds x :=
    mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Icc_self
  exact (accumulatedRate_derivative_on ⟨hx.1.le, hx.2.le⟩ hcont).hasDerivAt hinterior

theorem accumulatedRate_endpoint_values :
    HasDerivWithinAt (accumulatedRate (fun t => 2 * t + 1) 0) 1 (Icc 0 2) 0 ∧
    HasDerivWithinAt (accumulatedRate (fun t => 2 * t + 1) 0) 5 (Icc 0 2) 2 := by
  have hcont : Continuous (fun t : ℝ => 2 * t + 1) :=
    (continuous_const.mul continuous_id).add continuous_const
  constructor
  · have hx : (0 : ℝ) ∈ Icc 0 2 := ⟨le_rfl, by norm_num⟩
    simpa only [mul_zero, zero_add] using
      (accumulatedRate_derivative_on hx hcont.continuousOn)
  · have hx : (2 : ℝ) ∈ Icc 0 2 := ⟨by norm_num, le_rfl⟩
    simpa only [show (2 : ℝ) * 2 + 1 = 5 by norm_num] using
      (accumulatedRate_derivative_on hx hcont.continuousOn)

theorem accumulatedRate_reanchor {f : ℝ → ℝ} {a b x y : ℝ}
    (hax : IntervalIntegrable f MeasureTheory.volume a x)
    (hbx : IntervalIntegrable f MeasureTheory.volume b x)
    (hxy : IntervalIntegrable f MeasureTheory.volume x y) :
    accumulatedRate f a y - accumulatedRate f b y =
      accumulatedRate f a x - accumulatedRate f b x := by
  have ha := accumulatedRate_change hax hxy
  have hb := accumulatedRate_change hbx hxy
  linarith

theorem accumulatedRate_constant_slope (a c x y : ℝ) (hyx : y ≠ x) :
    slope (accumulatedRate (fun _ => c) a) x y = c := by
  have hc : Continuous (fun _ : ℝ => c) := continuous_const
  rw [slope_def_field,
    accumulatedRate_change (hc.intervalIntegrable a x) (hc.intervalIntegrable x y),
    interval_integral_constant]
  exact (div_eq_iff (sub_ne_zero.mpr hyx)).2 (mul_comm _ _)

theorem accumulatedRate_quadratic_rate_at_one :
    HasDerivAt (accumulatedRate (fun t => t ^ 2 - 3) 0) (-2) 1 := by
  have hc : Continuous (fun t : ℝ => t ^ 2 - 3) :=
    (continuous_id.pow 2).sub continuous_const
  have hx : (1 : ℝ) ∈ Ioo 0 2 := ⟨by norm_num, by norm_num⟩
  simpa only [show (1 : ℝ) ^ 2 - 3 = -2 by norm_num] using
    (accumulatedRate_derivative_inside hx hc.continuousOn)

#print axioms accumulatedRate
#print axioms accumulatedRate_change
#print axioms distance_le_of_between
#print axioms accumulatedRate_slope_bound
#print axioms accumulatedRate_derivative_on
#print axioms closed_interval_endpoint_directions
#print axioms closed_interval_punctured_singleton
#print axioms accumulatedRate_derivative_inside
#print axioms accumulatedRate_endpoint_values
#print axioms accumulatedRate_reanchor
#print axioms accumulatedRate_constant_slope
#print axioms accumulatedRate_quadratic_rate_at_one

-- Introductory proof declarations end here.

-- Introductory lessons begin here.

/-!
# The square function

A square tile has side length $`x`. What does its area change per unit of added side length as the addition gets smaller? Allowing real $`x` and signed increments gives the same question about secant slopes on the graph of $`t\mapsto t^2`. The algebra below applies even at $`x=0` and to negative $`x`. You should be able to compute the slope from either side and say exactly where division requires a hypothesis.

**N1-SQ-01 · Definition.** For $`f:\mathbb R\to\mathbb R`, base point $`x`, and nonzero increment $`h`, its increment quotient is
$$`Q_f(x,h)=\frac{f(x+h)-f(x)}{h}.`
This is the secant slope from $`x` to $`x+h`. Lean uses a total quotient of type $`\mathbb R\to\mathbb R` once $`f,x` are fixed. Every secant statement below restricts that function to $`h\ne0`.

**Lean 4 · N1-SQ-01**

```
noncomputable def incrementQuotient (f : ℝ → ℝ) (x h : ℝ) : ℝ :=
  (f (x + h) - f x) / h
```

![Figure SQ.1 — A secant through the two points on a square graph](../../library/04-undergraduate/analysis/N1/draft/figures/square-secant.svg)

The figure shows the sign convention for a positive increment.

**N1-SQ-02 · Derivative criterion.** The function has derivative $`m` at $`x` exactly when $`Q_f(x,h)\to m` as $`h\to0` through nonzero real numbers. Mathlib gives the equivalent punctured-neighborhood criterion with the inverse increment multiplying the change in function value. To pass to the quotient form, rewrite division by $`h` as multiplication by $`h^{-1}`, then commute the real factors. This preserves the source and target neighborhoods in both directions. In the formal statement, $`\mathcal N[\ne]0` denotes the punctured neighborhood filter. $`\square`

**Lean 4 · N1-SQ-02**

```
theorem hasDerivAt_iff_increment_limit (f : ℝ → ℝ) (x m : ℝ) :
    HasDerivAt f m x ↔ Tendsto (incrementQuotient f x) (nhdsWithin 0 {0}ᶜ) (nhds m) := by
  unfold incrementQuotient
  simp only [hasDerivAt_iff_tendsto_slope_zero, smul_eq_mul, div_eq_mul_inv, mul_comm]
```

**N1-SQ-03 · Exact secant slope.** For $`h\ne0`, the square has $`Q_f(x,h)=2x+h`. Expanding gives $`(x+h)^2-x^2=2xh+h^2=(2x+h)h`. Divide by the nonzero $`h`. Lean multiplies the proposed quotient by $`h` to reduce the proof to precisely this polynomial identity. $`\square`

**Lean 4 · N1-SQ-03**

```
theorem square_increment (x h : ℝ) (hh : h ≠ 0) :
    incrementQuotient (fun t => t ^ 2) x h = 2 * x + h := by
  unfold incrementQuotient
  apply (div_eq_iff hh).2
  ring
```

**N1-SQ-04 · Derivative of the square.** The derivative at any real $`x` is $`2x`.

*Proof.* By N1-SQ-03 the quotient agrees at every nonzero increment with the continuous affine function $`h\mapsto 2x+h`. Its value at zero is $`2x`, so its limit is $`2x` on all increments and hence also on the punctured neighborhood. Replacing the affine function by the quotient there preserves the limit. Apply N1-SQ-02. Lean uses continuity of a constant plus the identity, restricts the limit, and then checks agreement before transferring it. This argument establishes the derivative before the later uses of power and product rules. $`\square`

**Lean 4 · N1-SQ-04**

```
theorem square_derivative (x : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
  apply (hasDerivAt_iff_increment_limit _ _ _).2
  have continuousAffine : Continuous (fun h : ℝ => 2 * x + h) :=
    continuous_const.add continuous_id
  have affineLimit : Tendsto (fun h : ℝ => 2 * x + h) (nhdsWithin 0 {0}ᶜ) (nhds (2 * x)) := by
    simpa only [add_zero] using
      (continuousAffine.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  apply affineLimit.congr'
  exact Filter.mem_of_superset self_mem_nhdsWithin (fun h hh =>
    (square_increment x h (by simpa using hh)).symm)
```

**N1-SQ-05 · A failed extension.** At $`x=3` the quotient's total Lean definition gives $`Q_f(3,0)=0/0=0`, whereas the affine formula gives $`6`. The two values differ since $`6>0`. This is a counterexample to removing the nonzero-increment hypothesis from N1-SQ-03 for the Lean function. The derivative still uses a limit over the punctured domain. $`\square`

**Lean 4 · N1-SQ-05**

```
theorem square_increment_zero_fails :
    incrementQuotient (fun t => t ^ 2) 3 0 ≠ 2 * (3 : ℝ) + 0 := by
  norm_num [incrementQuotient]
```

## Problems

**N1-SQ-E1 · ★ A point derivative.** Find the derivative at $`x=3`. See [Solution E1](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-E1).

- Hint 1. Recall which variable in N1-SQ-04 is the base point.
- Hint 2. Substitute the base point for $`x` before simplifying.

**N1-SQ-E2 · ★★ Error in a measured slope.** At $`x=3`, prove that the absolute discrepancy between the secant slope at any nonzero $`h` and the derivative is exactly $`|h|`. See [Solution E2](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-E2).

- Hint 1. Use the same error expression for positive and negative increments.
- Hint 2. Substitute the exact quotient into $`|Q_f(3,h)-6|`.

## Solutions

### Solution E1

For [N1-SQ-E1](MathBooks/Studies/CalculusProofCompanion/index.html#Problems), N1-SQ-04 gives a derivative of $`2\cdot3`, which equals $`6`. Here $`h` is the increment tending to zero and $`3` is fixed. $`\square`

**Lean 4 · N1-SQ-E1**

```
theorem square_at_three : HasDerivAt (fun t : ℝ => t ^ 2) 6 3 := by
  convert square_derivative 3 using 1
  norm_num
```

### Solution E2

For [N1-SQ-E2](MathBooks/Studies/CalculusProofCompanion/index.html#Problems), N1-SQ-03 gives $`Q_f(3,h)=6+h`, so the discrepancy is $`|(6+h)-6|=|h|`. The same equality handles a secant from the left. For an error strictly below a positive tolerance $`\varepsilon`, one can therefore take any increment with $`0<|h|<\varepsilon`. $`\square`

**Lean 4 · N1-SQ-E2**

```
theorem square_increment_at_three (h : ℝ) (hh : h ≠ 0) :
    |incrementQuotient (fun t => t ^ 2) 3 h - 6| = |h| := by
  rw [square_increment 3 h hh]
  congr 1
  ring
```
-/

/-!
# Quadratic polynomials

Changing the constant coefficient lifts a parabola vertically. Changing the other coefficients changes its sampled slopes. We will compute the derivative and use two samples at opposite increments to recover it exactly. The rules needed here are differentiation of sums and constant multiples, the derivative of the identity, and N1-SQ-04.

**N1-QP-01 · Quadratic derivative.** For real coefficients $`a,b,c` and a real base point $`x`, the derivative of $`p(t)=at^2+bt+c` at $`x` is $`2ax+b`.

*Proof.* By N1-SQ-04 the square contributes $`a(2x)` after multiplication by the constant $`a`. The identity function has derivative one, so $`bt` contributes $`b`. The constant $`c` contributes zero. Addition gives $`2ax+b`. Each step takes place at the same $`x`. In Lean, `const_mul`, `add` and `add_const` build these derivatives, and ring normalization aligns the coefficient order. This calculation includes $`a=0`, where the predicted derivative is the slope $`b` of the affine function. $`\square`

**Lean 4 · N1-QP-01**

```
theorem quadratic_derivative (a b c x : ℝ) :
    HasDerivAt (fun t : ℝ => a * t ^ 2 + b * t + c) (2 * a * x + b) x := by
  have squareTerm := (square_derivative x).const_mul a
  have linearTerm := (hasDerivAt_id x).const_mul b
  convert (squareTerm.add linearTerm).add_const c using 1
  · funext t
    rfl
  · ring
```

**N1-QP-02 · One sampled slope.** For real $`h\ne0`, the increment quotient of $`p` is $`2ax+b+ah`.

*Proof.* In $`p(x+h)-p(x)`, the constants cancel. The square term contributes $`a(2xh+h^2)` and the linear term contributes $`bh`. Their sum is $`h(2ax+b+ah)`. Because $`h\ne0`, the quotient has the claimed value. The term $`ah` is the signed error relative to the derivative in N1-QP-01. It changes sign when the increment changes sign. $`\square`

**Lean 4 · N1-QP-02**

```
theorem quadratic_increment (a b c x h : ℝ) (hh : h ≠ 0) :
    incrementQuotient (fun t => a * t ^ 2 + b * t + c) x h =
      2 * a * x + b + a * h := by
  unfold incrementQuotient
  apply (div_eq_iff hh).2
  ring
```

## Problems

**N1-QP-E1 · ★ Evaluate a derivative.** Find the derivative of $`3t^2-4t+7` at $`t=2`. See [Solution E1](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-E1-1).

- Hint 1. Write down all three coefficients, keeping the sign of the linear one.
- Hint 2. Evaluate the slope formula in N1-QP-01.

**N1-QP-E2 · ★★★ Cancel sampling error.** Show that the arithmetic mean of the two quotients at increments $`h` and $`-h`, for $`h\ne0`, equals the derivative at $`x` for every quadratic polynomial. See [Solution E2](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-E2-1).

- Hint 1. Write both slopes using the same base point.
- Hint 2. Compare the signed error terms in N1-QP-02.

## Solutions

### Solution E1

For [N1-QP-E1](MathBooks/Studies/CalculusProofCompanion/index.html#Problems-1), the coefficients are $`3,-4,7`. The derivative as a function of the base point is $`6x-4`, and its value at $`2` is $`12-4=8`. Lean rewrites addition of $`(-4)t` as subtraction of $`4t` and verifies the value. $`\square`

**Lean 4 · N1-QP-E1**

```
theorem quadratic_at_two :
    HasDerivAt (fun t : ℝ => 3 * t ^ 2 - 4 * t + 7) 8 2 := by
  have slope := quadratic_derivative 3 (-4) 7 2
  convert slope using 1
  · funext t
    ring
  · norm_num
```

### Solution E2

For [N1-QP-E2](MathBooks/Studies/CalculusProofCompanion/index.html#Problems-1), both $`h` and $`-h` are nonzero. The two quotients are $`(2ax+b)+ah` and $`(2ax+b)-ah`. Adding cancels the last terms and leaves $`2(2ax+b)`. Dividing the sum by two gives $`2ax+b`, precisely the derivative in N1-QP-01. This exact cancellation depends on the quadratic expression for $`p`. $`\square`

**Lean 4 · N1-QP-E2**

```
theorem quadratic_symmetric_sample (a b c x h : ℝ) (hh : h ≠ 0) :
    let f := fun t => a * t ^ 2 + b * t + c
    (incrementQuotient f x h + incrementQuotient f x (-h)) / 2 =
      2 * a * x + b := by
  dsimp only
  rw [quadratic_increment a b c x h hh, quadratic_increment a b c x (-h) (neg_ne_zero.mpr hh)]
  ring
```
-/

/-!
# A changing population

Suppose $`t\in[0,1]` is the occupied fraction of a resource. In a simple growth model, $`rt(1-t)` multiplies the occupied fraction by the free fraction and a fixed rate $`r`. The polynomial is also defined for every real $`t`, which lets us prove a global bound. The derivative measures how the growth expression responds to a change in fraction. The maximum is a separate question about its values.

**N1-LG-01 · Endpoint values.** For every real $`r`, the model has value zero at both endpoints. At $`t=0`, the occupied factor is zero, and at $`t=1`, the free factor is zero. In either case the product vanishes. $`\square`

**Lean 4 · N1-LG-01**

```
theorem logistic_endpoints (r : ℝ) :
    r * 0 * (1 - 0) = 0 ∧ r * 1 * (1 - 1) = 0 := by
  constructor <;> ring
```

**N1-LG-02 · Derivative.** At any real $`x`, the derivative of $`g(t)=rt(1-t)` is $`r(1-2x)`.

*Proof.* The first factor $`rt` has derivative $`r`. The second factor $`1-t` has derivative $`-1`, since 1 is constant and the identity has derivative 1. By the product rule the derivative is $`r(1-x)+(rx)(-1)=r(1-2x)`. The formal proof builds the two factor derivatives separately and then multiplies, before aligning the algebra with the displayed formula. $`\square`

**Lean 4 · N1-LG-02**

```
theorem logistic_derivative (r x : ℝ) :
    HasDerivAt (fun t : ℝ => r * t * (1 - t)) (r * (1 - 2 * x)) x := by
  have rising := (hasDerivAt_id x).const_mul r
  have falling : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  convert rising.mul falling using 1
  · funext t
    rfl
  · dsimp [id]
    ring
```

**N1-LG-03 · How the slope changes.** If $`r>0`, the derivative is positive exactly when $`x<1/2` and negative exactly when $`x>1/2`. Divide each strict comparison by $`r>0`, preserving its direction. Then $`0<1-2x` is equivalent to $`x<1/2`, and $`1-2x<0` to $`1/2<x`. The strict signs are meaningful on both sides of the physical interval's midpoint. $`\square`

**Lean 4 · N1-LG-03**

```
theorem logistic_slope_sign (r x : ℝ) (hr : 0 < r) :
    (0 < r * (1 - 2 * x) ↔ x < 1 / 2) ∧
    (r * (1 - 2 * x) < 0 ↔ 1 / 2 < x) := by
  constructor
  · rw [show (0 : ℝ) = r * 0 by ring, mul_lt_mul_iff_right₀ hr]
    constructor <;> intro hx <;> linarith
  · rw [show (0 : ℝ) = r * 0 by ring, mul_lt_mul_iff_right₀ hr]
    constructor <;> intro hx <;> linarith
```

**N1-LG-04 · Distance from the midpoint value.** For every real $`r,x`,
$$`r/4-rt(1-t)\big|_{t=x}=r(x-1/2)^2.`
Expanding the square on the right gives $`r(x^2-x+1/4)`, which is the left side after distributing $`-rx` in the product. At $`x=1/2` the right side is zero, so $`r/4` is attained there. $`\square`

**Lean 4 · N1-LG-04**

```
theorem logistic_midpoint_gap (r x : ℝ) :
    r / 4 - r * x * (1 - x) = r * (x - 1 / 2) ^ 2 := by
  ring
```

**N1-LG-05 · A unique maximum for positive rate.** If $`r>0`, the largest value of $`g` over the real line is $`r/4`, attained exactly at $`x=1/2`. This point belongs to $`[0,1]`, so it also maximizes the model on the physical interval.

*Proof.* By N1-LG-04 the difference $`r/4-g(x)` is nonnegative, since it is a positive constant times a square. If $`x\ne1/2`, the square is positive, making the comparison strict. At $`x=1/2`, the difference is zero. Thus both the global inequality and its equality case follow directly from the same identity. Lean first proves the upper bound and then checks the equality condition in both directions. $`\square`

**Lean 4 · N1-LG-05**

```
theorem logistic_unique_maximum (r : ℝ) (hr : 0 < r) :
    (∀ x : ℝ, r * x * (1 - x) ≤ r / 4) ∧
    (∀ x : ℝ, r * x * (1 - x) = r / 4 ↔ x = 1 / 2) := by
  constructor
  · intro x
    have nonnegative := mul_nonneg hr.le (sq_nonneg (x - 1 / 2))
    linarith [logistic_midpoint_gap r x]
  · intro x
    constructor
    · intro equal
      by_contra different
      have positive := mul_pos hr (sq_pos_of_ne_zero (sub_ne_zero.mpr different))
      linarith [logistic_midpoint_gap r x]
    · rintro rfl
      ring
```

## Problems

**N1-LG-E1 · ★ A stationary point for every rate.** Compute the derivative at $`x=1/2` for arbitrary real $`r`. See [Solution E1](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-E1-2).

- Hint 1. Use the derivative in N1-LG-02.
- Hint 2. Evaluate the expression in parentheses before multiplying by $`r`.

**N1-LG-E2 · ★★★ Reverse the rate.** For $`r<0`, prove that $`r/4` is the minimum over the real line, attained only at $`x=1/2`. See [Solution E2](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-E2-2).

- Hint 1. Apply N1-LG-05 to the positive rate $`-r`.
- Hint 2. The new function is the negative of the old one. Negate the bound and trace equality separately.

**N1-LG-E3 · ★ Zero rate.** Find all values of the growth function for $`r=0` and describe the set of maximizing points on $`[0,1]`. See [Solution E3](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-E3).

- Hint 1. Inspect the constant factor of the polynomial.
- Hint 2. Check whether any value is strictly higher than another.

## Solutions

### Solution E1

For [N1-LG-E1](MathBooks/Studies/CalculusProofCompanion/index.html#Problems-2), substitute $`x=1/2` into $`r(1-2x)`. Twice the base point is 1, so the parenthesis and therefore the derivative are zero. The calculation does not use a sign hypothesis on $`r`. $`\square`

**Lean 4 · N1-LG-E1**

```
theorem logistic_midpoint_derivative (r : ℝ) :
    HasDerivAt (fun t : ℝ => r * t * (1 - t)) 0 (1 / 2) := by
  convert logistic_derivative r (1 / 2) using 1
  ring
```

### Solution E2

For [N1-LG-E2](MathBooks/Studies/CalculusProofCompanion/index.html#Problems-2), apply N1-LG-05 to $`-r>0` to obtain $`(-r)x(1-x)\le(-r)/4`. Negation reverses the inequality and gives $`r/4\le g(x)`. If equality holds, the negated equality forces $`x=1/2` by the positive-rate equality case. Substituting $`x=1/2` gives equality for the original rate. $`\square`

**Lean 4 · N1-LG-E2**

```
theorem logistic_negative_minimum (r : ℝ) (hr : r < 0) :
    (∀ x : ℝ, r / 4 ≤ r * x * (1 - x)) ∧
    (∀ x : ℝ, r * x * (1 - x) = r / 4 ↔ x = 1 / 2) := by
  have positive := logistic_unique_maximum (-r) (neg_pos.mpr hr)
  constructor
  · intro x
    linarith [positive.1 x]
  · intro x
    constructor
    · intro equal
      apply (positive.2 x).1
      linarith
    · rintro rfl
      ring
```

### Solution E3

For [N1-LG-E3](MathBooks/Studies/CalculusProofCompanion/index.html#Problems-2), $`g(x)=0\cdot x(1-x)=0` at every real $`x`, including all of $`[0,1]`. Thus each point in the physical interval attains the largest value, zero. The pointwise equality checked in Lean applies at every candidate and every comparison point. $`\square`

**Lean 4 · N1-LG-E3**

```
theorem logistic_zero_flat (x : ℝ) :
    (0 : ℝ) * x * (1 - x) = 0 ∧
    ∀ y : ℝ, (0 : ℝ) * y * (1 - y) ≤ 0 * x * (1 - x) := by
  constructor
  · ring
  · intro y
    simp
```
-/

/-!
# Squared oscillations

**Prerequisites.** Radian measure, the sine addition law, the identity
$`\sin^2 x+\cos^2 x=1`, and the derivative of sine. Here $`\sin^2 x` means
$`(\sin x)^2`. The rate has units of squared signal amplitude per radian.

One sensor records a signed displacement and another records its square. A half
turn reverses the displacement while leaving the second reading unchanged. We
will find a period of the squared signal, compute its instantaneous slope, and
use a second sensor displaced by a quarter turn to check the calculation.

## A half-turn period

**Half-turn invariance.** **(N1-SO-01)** For every real $`x`,
$`\sin^2(x+\pi)=\sin^2 x`. Indeed, the sine addition law with
$`\cos\pi=-1` and $`\sin\pi=0` gives $`\sin(x+\pi)=-\sin x`.
Squaring removes the minus sign. Thus $`\pi` is a period. Establishing
that it is the least positive period would require a separate argument.

**Lean 4 · N1-SO-01**

```
theorem sine_square_period (x : ℝ) :
    Real.sin (x + Real.pi) ^ 2 = Real.sin x ^ 2 := by
  rw [Real.sin_add_pi]
  ring
```

## Slopes and the peak

**Derivative.** **(N1-SO-02)** For every real $`x`, the derivative of
$`t\mapsto\sin^2 t` at $`x` is $`2\sin x\cos x`.
Use the power rule for the composition: the slope of the square at the
inner value $`\sin x` is $`2\sin x`, and the slope of the inner function
is $`\cos x`. Multiplying these two slopes gives the formula.

**Lean 4 · N1-SO-02**

```
theorem sine_derivative (x : ℝ) : HasDerivAt (fun t : ℝ => Real.sin t ^ 2)
    (2 * Real.sin x * Real.cos x) x := by
  convert (Real.hasDerivAt_sin x).pow 2 using 1
  norm_num
```

**Exact gap from one.** **(N1-SO-03)** The identity
$`1-\sin^2 x=\cos^2 x` follows by moving the sine square to the other side of
the Pythagorean identity.

**Lean 4 · N1-SO-03**

```
theorem sine_square_peak_gap (x : ℝ) : 1 - Real.sin x ^ 2 = Real.cos x ^ 2 := by
  linarith [Real.sin_sq_add_cos_sq x]
```

**Worked example.** **(N1-SO-04)** The largest reading is attained at
$`x=\pi/2`. The exact gap from one is a square, so the reading is at most
one everywhere. At $`\pi/2` the sine equals one, so equality is attained.
This proof establishes a global maximum directly from a value identity.

**Lean 4 · N1-SO-04**

```
theorem sine_square_maximum (x : ℝ) :
    Real.sin x ^ 2 ≤ Real.sin (Real.pi / 2) ^ 2 := by
  rw [Real.sin_pi_div_two, one_pow]
  linarith [sine_square_peak_gap x, sq_nonneg (Real.cos x)]
```

## Exercises

### E1 · ★ A zero reading and its slope

Compute the slope at zero. [Solution](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-E1-3)

**Hint 1.** Start with the derivative formula at an arbitrary point.

**Hint 2.** Substitute $`\sin 0=0` before multiplying.

### E2 · ★★ Two phase-shifted readings

Show that $`\sin^2 x+\sin^2(x+\pi/2)=1` for all real $`x`.
[Solution](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-E2-3)

**Hint 1.** Use the sine addition law with a shift of $`\pi/2`.

**Hint 2.** Replace the second sine by $`\cos x` before squaring.

### E3 · ★★★ Two phase-shifted slopes

Prove that the slopes of the squared signal at $`x` and $`x+\pi/2`
sum to zero. Use the individual slope formulas. [Solution](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-E3-1)

**Hint 1.** Evaluate the same derivative formula at both angles.

**Hint 2.** The shifted sine is $`\cos x` and the shifted cosine is
$`-\sin x`. Track the sign in the second product.

## Solutions

### Solution E1

The slope is $`2\sin 0\cos 0=2\cdot0\cdot\cos 0=0`. Only the sine
value is needed. [Exercise](MathBooks/Studies/CalculusProofCompanion/index.html#E1-___-___-A-zero-reading-and-its-slope)

**Lean 4 · N1-SO-E1**

```
theorem sine_square_at_zero : HasDerivAt (fun t : ℝ => Real.sin t ^ 2) 0 0 := by
  simpa only [Real.sin_zero, mul_zero, zero_mul] using sine_derivative 0
```

### Solution E2

The sine addition law, with sine of the shift equal to one and cosine
of the shift equal to zero, gives $`\sin(x+\pi/2)=\cos x`.
The sum of squared readings therefore equals $`\sin^2 x+\cos^2 x=1`.
[Exercise](MathBooks/Studies/CalculusProofCompanion/index.html#E2-___-______-Two-phase-shifted-readings)

**Lean 4 · N1-SO-E2**

```
theorem sine_square_shifted_complement (x : ℝ) :
    Real.sin x ^ 2 + Real.sin (x + Real.pi / 2) ^ 2 = 1 := by
  rw [Real.sin_add_pi_div_two]
  exact Real.sin_sq_add_cos_sq x
```

### Solution E3

At the original phase the slope is $`2\sin x\cos x`. At the shifted
phase it is $`2\cos x(-\sin x)`, by the sine and cosine addition laws.
Adding the two products cancels them by commutativity of multiplication.
The cancellation holds even when either factor vanishes.
[Exercise](MathBooks/Studies/CalculusProofCompanion/index.html#E3-___-_________-Two-phase-shifted-slopes)

**Lean 4 · N1-SO-E3**

```
theorem sine_square_shifted_slopes (x : ℝ) :
    deriv (fun t : ℝ => Real.sin t ^ 2) x +
      deriv (fun t : ℝ => Real.sin t ^ 2) (x + Real.pi / 2) = 0 := by
  rw [(sine_derivative x).deriv, (sine_derivative (x + Real.pi / 2)).deriv,
    Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]
  ring
```
-/

/-!
# Exponential and linear growth

**Prerequisites.** Addition, subtraction and scalar multiplication of
derivatives, strict monotonicity of the real exponential, and the identity
$`e^{\log c}=c` for $`c>0`. The natural logarithm is the inverse of
the exponential on positive inputs.

A recording circuit adds a linear correction $`bt` to a unit exponential
signal $`e^t`. How should we choose the rate $`b` to flatten the corrected
signal at a calibration time $`x`? We first determine the slope and then solve
the inverse problem. Throughout, a stationary point means one with derivative
zero.

## Adding a constant rate

**Unit trend.** **(N1-EG-01)** The function $`t\mapsto e^t+t` has slope
$`e^x+1` at $`x`. The exponential term has slope $`e^x` and the identity
term has slope one. Add these slopes using the sum rule.

**Lean 4 · N1-EG-01**

```
theorem exponential_derivative (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp t + t) (Real.exp x + 1) x :=
  (Real.hasDerivAt_exp x).add (hasDerivAt_id x)
```

**Variable trend coefficient.** **(N1-EG-02)** For any real $`b`,
$`t\mapsto e^t+bt` has slope $`e^x+b` at $`x`.
The constant-multiple rule changes the identity's slope to $`b\cdot1=b`.
Apply the sum rule to this term and the exponential. The formula includes
$`b=0` and negative values of $`b`.

**Lean 4 · N1-EG-02**

```
theorem exponential_linear_slope (b x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp t + b * t) (Real.exp x + b) x := by
  have trend := (hasDerivAt_id x).const_mul b
  convert (Real.hasDerivAt_exp x).add trend using 1
  · funext t
    rfl
  · rw [mul_one]
```

## Designing the correction

**Unique rate at a specified time.** **(N1-EG-03)** A correction of the form
$`bt` makes the slope at $`x` zero exactly when $`b=-e^x`.
If the slope $`e^x+b` vanishes, subtract $`e^x` from both sides to get
the required coefficient. Conversely, substituting that coefficient cancels
the two slope terms. This is a local design condition at the chosen time.
The two terms can have nonzero values even when their slopes cancel.

**Lean 4 · N1-EG-03**

```
theorem exponential_cancel_rate (x b : ℝ) :
    deriv (fun t : ℝ => Real.exp t + b * t) x = 0 ↔ b = -Real.exp x := by
  rw [(exponential_linear_slope b x).deriv]
  constructor <;> intro h <;> linarith
```

## Exercises

### E1 · ★ Subtract the time

Find the slope of $`t\mapsto e^t-t` at an arbitrary $`x`.
[Solution](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-E1-4)

**Hint 1.** Separate the exponential from the identity.

**Hint 2.** Apply the subtraction rule with the identity's slope equal to one.

### E2 · ★★ Sign of the residual slope

For the function in E1, prove that the slope is negative exactly when
$`x<0`, and positive exactly when $`x>0`. [Solution](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-E2-4)

**Hint 1.** Compare $`e^x` with one.

**Hint 2.** Express one as $`e^0` and use strict monotonicity in both directions.

### E3 · ★★ Find the calibration time

Let $`c>0`. For a specified correction $`-ct`, certify that the slope
of $`e^t-ct` is zero at $`\log c`. [Solution](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-E3-2)

**Hint 1.** Use the arbitrary-coefficient formula with $`b=-c`.

**Hint 2.** The positivity hypothesis permits cancellation through
$`\exp(\log c)=c`.

## Solutions

### Solution E1

The exponential and identity have slopes $`e^x` and one, respectively.
The difference rule yields $`e^x-1`. [Exercise](MathBooks/Studies/CalculusProofCompanion/index.html#E1-___-___-Subtract-the-time)

**Lean 4 · N1-EG-E1**

```
theorem exponential_minus_identity (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp t - t) (Real.exp x - 1) x :=
  (Real.hasDerivAt_exp x).sub (hasDerivAt_id x)
```

### Solution E2

By E1, the slope is negative exactly when $`e^x<1=e^0`, which by
strict monotonicity holds exactly when $`x<0`. It is positive exactly
when $`e^0<e^x`, which holds exactly when $`0<x`. The inequalities
are strict, so neither includes the equality case.
[Exercise](MathBooks/Studies/CalculusProofCompanion/index.html#E2-___-______-Sign-of-the-residual-slope)

**Lean 4 · N1-EG-E2**

```
theorem exponential_minus_identity_sign (x : ℝ) :
    (deriv (fun t : ℝ => Real.exp t - t) x < 0 ↔ x < 0) ∧
    (0 < deriv (fun t : ℝ => Real.exp t - t) x ↔ 0 < x) := by
  rw [(exponential_minus_identity x).deriv]
  constructor
  · rw [sub_neg, ← Real.exp_zero, Real.exp_lt_exp]
  · rw [sub_pos, ← Real.exp_zero, Real.exp_lt_exp]
```

### Solution E3

The function is written in the formula as $`e^t+(-c)t`. At
$`x=\log c`, its slope is $`e^{\log c}+(-c)=c-c=0`.
Positivity of $`c` enters precisely when replacing the exponential of
the logarithm by $`c`. [Exercise](MathBooks/Studies/CalculusProofCompanion/index.html#E3-___-______-Find-the-calibration-time)

**Lean 4 · N1-EG-E3**

```
theorem exponential_stationary_at_log (c : ℝ) (hc : 0 < c) :
    HasDerivAt (fun t : ℝ => Real.exp t + (-c) * t) 0 (Real.log c) := by
  convert exponential_linear_slope (-c) (Real.log c) using 1
  rw [Real.exp_log hc, add_neg_cancel]
```
-/

/-!
# Exact remainder

**Prerequisites.** The derivative of the square, expansion of a binomial,
and the order rules for absolute values and squares of nonnegative reals.

A tangent-line estimate saves an evaluation of the square. A certified
estimate also tells us how far the tangent value can lie from the true value.
We will calculate that distance exactly, then turn a bound on the input
increment into a bound on the output error. This gives a model for using a
first-order approximation with a stated tolerance.

## Isolating the tangent error

At base point $`x`, the first-order prediction for the value at $`x+h`
is the base value $`x^2` plus the slope $`2x` times the signed increment
$`h`. The remainder is the true value minus that prediction.

**Exact remainder.** **(N1-ER-01)** For all real $`x,h`,
$`(x+h)^2-x^2-2xh=h^2`. Expand the first square into
$`x^2+2xh+h^2` and cancel the base term and linear term. In particular,
on either side of the base point the prediction lies at or below the true
value, because the remainder is a square. At $`h=0` the two values coincide.

**Lean 4 · N1-ER-01**

```
theorem quadratic_remainder (x h : ℝ) :
    (x + h) ^ 2 - x ^ 2 - 2 * x * h = h ^ 2 := by ring
```

**Error per unit increment.** **(N1-ER-02)** For $`h\ne0`, the absolute
remainder divided by $`|h|` is exactly $`|h|`. By the remainder identity
the numerator is $`|h^2|=|h|^2`. Divide by the nonzero factor $`|h|`,
leaving one copy. This equality isolates the quantity to control when choosing a small increment.

**Lean 4 · N1-ER-02**

```
theorem quadratic_remainder_over_increment (x h : ℝ) (hh : h ≠ 0) :
    |(x + h) ^ 2 - x ^ 2 - 2 * x * h| / |h| = |h| := by
  rw [quadratic_remainder, abs_pow]
  apply (div_eq_iff (abs_ne_zero.mpr hh)).2
  ring
```

**Uniform absolute budget.** **(N1-ER-03)** If $`|h|\le\delta`, then the
absolute remainder is at most $`\delta^2`. Indeed, the assumption sandwiches
$`|h|` between zero and $`\delta`, so squaring preserves the inequality.
The absolute remainder is exactly $`|h|^2`, giving the bound independently
of the base point.

**Lean 4 · N1-ER-03**

```
theorem quadratic_remainder_budget (x h δ : ℝ) (hh : |h| ≤ δ) :
    |(x + h) ^ 2 - x ^ 2 - 2 * x * h| ≤ δ ^ 2 := by
  rw [quadratic_remainder, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg h) hh 2
```

## A numerical estimate

**Worked example.** **(N1-ER-04)** At $`x=3`, use the tangent to approximate
$`(3+1/10)^2`. The estimate is $`9+6/10=48/5=9.6`.
The remainder is $`(1/10)^2=1/100`. Adding it gives the exact
value $`961/100=9.61`. Subtraction gives the same error with positive
sign.

**Lean 4 · N1-ER-04**

```
theorem quadratic_remainder_tenth :
    (3 : ℝ) ^ 2 + 2 * 3 * (1 / 10) = 48 / 5 ∧
    (3 + (1 : ℝ) / 10) ^ 2 = 961 / 100 ∧
    (3 + (1 : ℝ) / 10) ^ 2 - (3 ^ 2 + 2 * 3 * (1 / 10)) = 1 / 100 := by
  norm_num
```

![Figure 1. The square and its tangent at three](../../library/04-undergraduate/analysis/N1/draft/figures/quadratic-remainder.svg)

The figure shows the vertical gap at a separate sample with increment one.

## Exercises

### E1 · ★ Reverse the increment

At the same base point $`x=3`, take $`h=-1/5`. Calculate the prediction,
the true value and the signed remainder. [Solution](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-E1-5)

**Hint 1.** Multiply the slope by the signed increment.

**Hint 2.** Add $`h^2` to the prediction to recover the true value.

### E2 · ★★ Can the budget be improved?

For an arbitrary base point and a radius $`\delta\ge 0`, exhibit an
increment with $`|h|\le\delta` whose absolute remainder equals $`\delta^2`.
[Solution](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-E2-5)

**Hint 1.** Look at the endpoints of the allowed increment interval.

**Hint 2.** Take $`h=\delta` and use nonnegativity before taking its absolute value.

## Solutions

### Solution E1

The tangent prediction is $`9+6(-1/5)=39/5=195/25`.
The exact remainder is $`(-1/5)^2=1/25`. Adding gives the true
value $`196/25`, also obtained by squaring $`14/5`.
The prediction moved down from the base value, and the true value
still lies above the prediction. [Exercise](MathBooks/Studies/CalculusProofCompanion/index.html#E1-___-___-Reverse-the-increment)

**Lean 4 · N1-ER-E1**

```
theorem quadratic_remainder_negative_step :
    (3 : ℝ) ^ 2 + 2 * 3 * (-(1 / 5)) = 39 / 5 ∧
    (3 - (1 : ℝ) / 5) ^ 2 = 196 / 25 ∧
    (3 - (1 : ℝ) / 5) ^ 2 - (3 ^ 2 + 2 * 3 * (-(1 / 5))) = 1 / 25 := by
  norm_num
```

### Solution E2

Choose $`h=\delta`. Since $`\delta\ge0`, we have $`|h|=\delta`,
so this increment is admissible, including when $`\delta=0`.
The remainder identity gives $`\delta^2`, already nonnegative, so its
absolute value is $`\delta^2`. Every smaller bound therefore fails
at this increment. [Exercise](MathBooks/Studies/CalculusProofCompanion/index.html#E2-___-______-Can-the-budget-be-improved___)

**Lean 4 · N1-ER-E2**

```
theorem quadratic_remainder_sharp_budget (x δ : ℝ) (hδ : 0 ≤ δ) :
    |δ| ≤ δ ∧ |(x + δ) ^ 2 - x ^ 2 - 2 * x * δ| = δ ^ 2 := by
  constructor
  · rw [abs_of_nonneg hδ]
  · rw [quadratic_remainder, abs_of_nonneg (sq_nonneg δ)]
```
-/

/-!
# Secants and local bounds

**Prerequisites.** The increment quotient and the derivative of the square
from [The square function](MathBooks/Studies/CalculusProofCompanion/index.html#The-square-function), plus the product rule.
In this lesson you will recover an exact slope from two samples, decide
whether their order matters, and test whether the same slope occurs at
the midpoint.

Two readings fix the rise and the run of a chord. For the square, the
slope of that chord identifies where to find a parallel tangent. A cubic
will show which part of this conclusion depends on the shape of the graph.

## A quotient in endpoint coordinates

**N1-SL-01 · Secant slope.** For a real function $`f` and distinct real
points $`x,y`, write
$$`S_f(x,y)=\frac{f(y)-f(x)}{y-x}.`
The numerator measures the signed rise in function value. The denominator
measures the signed horizontal displacement. Lean's real division is
total, so the definition can be evaluated at equal endpoints, though the
geometric notion requires distinct points.

**Lean 4 · N1-SL-01**

```
noncomputable def secantSlope (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (f y - f x) / (y - x)
```

**N1-SL-02 · Two coordinates for one secant.** For $`x\ne y`, the secant
slope is the increment quotient with base $`x` and increment $`y-x`:
$`S_f(x,y)=Q_f(x,y-x)`. Substitute $`h=y-x` in the earlier formula.
Then $`x+h=x+(y-x)=y`, so the two numerator terms and the denominator
are identical. Lean also verifies the algebraic equality for the total
quotients at $`x=y`. No geometric slope is assigned there. $`\square`

**Lean 4 · N1-SL-02**

```
theorem secant_eq_increment (f : ℝ → ℝ) (x y : ℝ) :
    secantSlope f x y = incrementQuotient f x (y - x) := by
  unfold secantSlope incrementQuotient
  rw [add_sub_cancel]
```

**N1-SL-03 · Factorization.** For all $`x,y`,
$`y^2-x^2=(y-x)(y+x)`. Expanding the product gives
$`y^2+yx-xy-x^2`. The middle terms cancel by commutativity. This
identity remains valid at equal points. $`\square`

**Lean 4 · N1-SL-03**

```
theorem secant_quadratic (x y : ℝ) :
    y ^ 2 - x ^ 2 = (y - x) * (y + x) := by
  ring
```

**N1-SL-04 · Secant of the square.** For $`x\ne y`, the function
$`q(t)=t^2` satisfies $`S_q(x,y)=y+x`. Insert the factorization
into the numerator and cancel the nonzero factor $`y-x`. In Lean,
`div_eq_iff` makes the nonzero hypothesis explicit and asks for the
identity after multiplication. $`\square`

**Lean 4 · N1-SL-04**

```
theorem square_secant (x y : ℝ) (hxy : x ≠ y) :
    secantSlope (fun t => t ^ 2) x y = y + x := by
  unfold secantSlope
  apply (div_eq_iff (sub_ne_zero.mpr hxy.symm)).2
  rw [secant_quadratic, mul_comm]
```

**N1-SL-05 · Reversing the readings.** For distinct endpoints,
$`S_f(y,x)=S_f(x,y)`. Reversing the endpoints negates both the numerator
and the denominator. The two negatives cancel. Consequently, a negative
run alone tells you nothing about the sign of a slope: inspect the rise
as well. The same algebraic identity also holds for Lean's total version
at equal endpoints. $`\square`

**Lean 4 · N1-SL-05**

```
theorem secant_swap (f : ℝ → ℝ) (x y : ℝ) :
    secantSlope f y x = secantSlope f x y := by
  unfold secantSlope
  rw [← neg_sub (f y), ← neg_sub y, neg_div_neg_eq]
```

## The square and the midpoint

**N1-SL-06 · A tangent parallel to the chord.** Suppose $`x<y`. Then
the midpoint $`m=(x+y)/2` lies strictly between the endpoints, and the
derivative of the square at $`m` equals $`S_q(x,y)`. Indeed, both
$`m-x` and $`y-m` equal $`(y-x)/2>0`. The square derivative
at $`m` is $`2m=x+y`, and the secant calculation gives the same
value. Lean builds the two strict inequalities before applying
`square_derivative`. $`\square`

**Lean 4 · N1-SL-06**

```
theorem square_secant_midpoint (x y : ℝ) (hxy : x < y) :
    let m := (x + y) / 2
    m ∈ Ioo x y ∧
      HasDerivAt (fun t => t ^ 2) (secantSlope (fun t => t ^ 2) x y) m := by
  dsimp
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  rw [square_secant x y hxy.ne, show y + x = 2 * ((x + y) / 2) by ring]
  exact square_derivative _
```

![Figure SL.1 — Parallel chord and midpoint tangent on the square](../../library/04-undergraduate/analysis/N1/draft/figures/secant-midpoint.svg)

The figure shows the chord from zero to two and the tangent at one.

A tempting rule is to sample the derivative at the midpoint of any
interval to recover the average rate. Try that rule on the cubic.

**N1-SL-07 · Derivative of the cubic.** For $`g(t)=t^3`, write
$`g(t)=t^2t`. The two product-rule contributions at $`t` are
$`(2t)t` and $`t^2\cdot1`. Their sum is $`3t^2`. The Lean
proof applies the product rule to the square and the identity function,
then verifies the algebraic simplification. $`\square`

**Lean 4 · N1-SL-07**

```
theorem cube_derivative (x : ℝ) : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by
  convert (square_derivative x).mul (hasDerivAt_id x) using 1
  · funext t
    change t ^ 3 = t ^ 2 * t
    ring
  · change 3 * x ^ 2 = (2 * x) * x + x ^ 2 * 1
    ring
```

**N1-SL-08 · Counterexample to a prescribed midpoint.** The cubic is
continuous and differentiable everywhere by the derivative just obtained.
On $`[0,2]` its secant slope is $`(8-0)/2=4`, and its derivative
at the midpoint $`1` is $`3`. Their inequality disproves the
midpoint rule even for a differentiable polynomial. The next lesson
proves an existence statement that allows the interior point to vary.
$`\square`

**Lean 4 · N1-SL-08**

```
theorem cube_secant_not_midpoint :
    secantSlope (fun t : ℝ => t ^ 3) 0 2 = 4 ∧
      HasDerivAt (fun t : ℝ => t ^ 3) 3 1 ∧
      deriv (fun t : ℝ => t ^ 3) 1 ≠ secantSlope (fun t : ℝ => t ^ 3) 0 2 := by
  have chord : secantSlope (fun t : ℝ => t ^ 3) 0 2 = 4 := by norm_num [secantSlope]
  have tangent : HasDerivAt (fun t : ℝ => t ^ 3) 3 1 := by
    simpa using cube_derivative 1
  exact ⟨chord, tangent, by rw [tangent.deriv, chord]; norm_num⟩
```

## Exercises

### E1 · ★ Read the square at two and five

Compute the secant slope of the square between $`2` and $`5`.
Give the displacement and the change in value. [Solution](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-E1-6)

**Hint 1.** Subtract the endpoints in the same order in both differences.

**Hint 2.** Check the division using the factorization.

### E2 · ★★ Symmetric readings

Let $`a>0`. Compute the slope of the chord from $`-a` to $`a`
on the square. Explain why the two distinct readings give a horizontal
chord. [Solution](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-E2-6)

**Hint 1.** The horizontal displacement is positive.

**Hint 2.** Apply the square's secant formula and add the two coordinates.

## Solutions

### Solution E1

The displacement is $`5-2=3` and the rise is $`25-4=21`.
By the factorization the rise is $`3(5+2)`, so the quotient is
$`7`. A rise of $`21` over a run of $`3` agrees with seven
units of rise per unit of run. [Exercise](MathBooks/Studies/CalculusProofCompanion/index.html#E1-___-___-Read-the-square-at-two-and-five)

**Lean 4 · N1-SL-E1**

```
theorem square_secant_two_five :
    (5 : ℝ) - 2 = 3 ∧ (5 : ℝ) ^ 2 - 2 ^ 2 = 21 ∧
      secantSlope (fun t : ℝ => t ^ 2) 2 5 = 7 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [square_secant 2 5 (by norm_num)]
  norm_num
```

### Solution E2

Since $`a>0`, the run $`a-(-a)=2a` is positive. The sum of the
endpoints is $`a+(-a)=0`, so the secant formula gives slope zero.
The factorization then also gives zero rise. This is a horizontal
chord even though the graph bends between its ends.
[Exercise](MathBooks/Studies/CalculusProofCompanion/index.html#E2-___-______-Symmetric-readings)

**Lean 4 · N1-SL-E2**

```
theorem square_secant_symmetric (a : ℝ) (ha : 0 < a) :
    secantSlope (fun t => t ^ 2) (-a) a = 0 := by
  rw [square_secant (-a) a (by linarith)]
  ring
```
-/

/-!
# Controlling a change

**Prerequisites.** [Secants and local bounds](MathBooks/Studies/CalculusProofCompanion/index.html#Secants-and-local-bounds),
the triangle inequality and Rolle's theorem. For Rolle's theorem, recall
that a function continuous on a closed interval with equal endpoint values
and differentiable on the open interval has an interior zero derivative.
The standard proof uses the extreme value theorem and Fermat's theorem:
if the function is constant every interior point works; otherwise a
maximum above the common endpoint value or a minimum below it is attained
inside, where Fermat's theorem gives zero derivative.

An input measured with error can be fed through a nonlinear function.
How large can the resulting error in output be? You will prove a sharp
bound for the square, exhibit what fails without an interval restriction,
and then obtain a general bound from derivative information in the interior.

## Exact factorization and uniform control

**N1-CC-01 · A bound for the square.** Let $`|x|,|y|\le M`. Then
$$`|y^2-x^2|\le 2M|y-x|.`
By factorization and multiplicativity of absolute value, the left side is
$`|y-x|\,|y+x|`. The triangle inequality gives
$`|y+x|\le|y|+|x|\le 2M`. Multiply by the nonnegative $`|y-x|`.
This proof covers $`x=y` and $`M=0`, where both sides vanish.
The coefficient controls every pair on $`[-M,M]`. A coefficient
of this kind is called a Lipschitz bound on that interval. $`\square`

**Lean 4 · N1-CC-01**

```
theorem slope_bound (x y M : ℝ) (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |y ^ 2 - x ^ 2| ≤ 2 * M * |y - x| := by
  rw [secant_quadratic, abs_mul]
  have sumBound : |y + x| ≤ 2 * M := (abs_add_le y x).trans (by linarith)
  calc
    |y - x| * |y + x| ≤ |y - x| * (2 * M) :=
      mul_le_mul_of_nonneg_left sumBound (abs_nonneg _)
    _ = _ := by ring
```

**N1-CC-02 · Sharpness on a bounded interval.** Assume $`M>0`.
For every real $`C<2M`, there is an $`x\in[0,M)` with
$$`C|M-x|<|M^2-x^2|.`
To see how a pair could defeat $`C`, notice that dividing the change
by the distance gives $`M+x` for $`0\le x<M`. Take
$`\delta=\min\{M,(2M-C)/2\}` and set $`x=M-\delta`.
Both entries in the minimum are positive, so $`\delta>0`, while
$`\delta\le M` gives $`x\ge0`. The bound on $`\delta` gives
$`M+x=2M-\delta\ge (2M+C)/2>C`.
Multiplying by $`M-x>0` and using the factorization proves the strict
inequality. Lean checks the witness and the sign of each absolute value
before the last multiplication. Together with N1-CC-01 this proves that
$`2M` is the smallest admissible bound for $`M>0`. On the singleton
$`M=0`, zero is the smallest nonnegative Lipschitz bound. $`\square`

**Lean 4 · N1-CC-02**

```
theorem square_bound_sharp (M C : ℝ) (hM : 0 < M) (hC : C < 2 * M) :
    ∃ x ∈ Icc 0 M, x < M ∧ C * |M - x| < |M ^ 2 - x ^ 2| := by
  let δ := min M ((2 * M - C) / 2)
  have hδ : 0 < δ := lt_min hM (by linarith)
  have δleM : δ ≤ M := min_le_left _ _
  have gapBound : δ ≤ (2 * M - C) / 2 := min_le_right _ _
  have xNonneg : 0 ≤ M - δ := sub_nonneg.mpr δleM
  have xLtM : M - δ < M := by linarith
  have distancePos : 0 < M - (M - δ) := sub_pos.mpr xLtM
  have sumNonneg : 0 ≤ M + (M - δ) := add_nonneg hM.le xNonneg
  have rate : C < M + (M - δ) := by linarith
  refine ⟨M - δ, ⟨xNonneg, xLtM.le⟩, xLtM, ?_⟩
  rw [secant_quadratic, abs_mul, abs_of_pos distancePos, abs_of_nonneg sumNonneg]
  rw [mul_comm C]
  exact mul_lt_mul_of_pos_left rate distancePos
```

**N1-CC-03 · Counterexample to a global bound.** For any proposed real
coefficient $`C`, set $`x=|C|+1` and $`y=x+1`. Their distance is
one. Both endpoints are positive, and factorization gives absolute
change $`y+x=2|C|+3>C`, since $`|C|\ge C` and $`|C|\ge0`.
This provides a pair defeating any proposed global coefficient,
even when the two readings are exactly one unit apart. $`\square`

**Lean 4 · N1-CC-03**

```
theorem square_no_global_bound (C : ℝ) :
    ∃ x y : ℝ, x < y ∧ C * |y - x| < |y ^ 2 - x ^ 2| := by
  let x := |C| + 1
  have step : (x + 1) - x = 1 := by ring
  have sumNonneg : 0 ≤ (x + 1) + x := by dsimp [x]; linarith [abs_nonneg C]
  refine ⟨x, x + 1, by linarith, ?_⟩
  rw [secant_quadratic, abs_mul, step, abs_one, mul_one, one_mul, abs_of_nonneg sumNonneg]
  dsimp [x]
  linarith [le_abs_self C, abs_nonneg C]
```

## From a derivative to an endpoint estimate

**N1-CC-04 · Mean value theorem.** Let $`a<b`. Suppose $`f` is
continuous on $`[a,b]` and has derivative $`D(t)` for every
$`t\in(a,b)`. Then some $`c\in(a,b)` satisfies $`D(c)=S_f(a,b)`.

The proof removes the chord's slope to create equal endpoint values.
Write $`m=S_f(a,b)`, so $`m(b-a)=f(b)-f(a)`. Define
$`g(t)=f(t)-mt`. Both terms of $`g` are continuous on $`[a,b]`,
and $`g(b)-g(a)=f(b)-f(a)-m(b-a)=0`. At each interior point,
subtracting the derivative of $`mt` gives $`g'(t)=D(t)-m`.
Rolle's theorem supplies an interior $`c` with $`g'(c)=0`, hence
$`D(c)=m`. Lean constructs $`g`, checks continuity and its endpoint
identity, and passes its derivative explicitly to Rolle's theorem.
No derivative at either endpoint is needed. $`\square`

**Lean 4 · N1-CC-04**

```
theorem secantSlope_attained {f D : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b))
    (hder : ∀ t ∈ Ioo a b, HasDerivAt f (D t) t) :
    ∃ c ∈ Ioo a b, D c = secantSlope f a b := by
  let m := secantSlope f a b
  let g : ℝ → ℝ := f - fun t => m * t
  have chord : m * (b - a) = f b - f a := by
    exact (eq_div_iff (sub_ne_zero.mpr hab.ne.symm)).mp (show m = _ from rfl)
  have sameEndpoints : g a = g b := by
    change f a - m * a = f b - m * b
    rw [mul_sub] at chord
    linarith
  have gCont : ContinuousOn g (Icc a b) :=
    hcont.sub (continuousOn_const.mul continuousOn_id)
  have gDeriv (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt g (D t - m) t := by
    simpa [g] using (hder t ht).sub ((hasDerivAt_id t).const_mul m)
  obtain ⟨c, hc, hzero⟩ := exists_hasDerivAt_eq_zero hab gCont sameEndpoints gDeriv
  exact ⟨c, hc, sub_eq_zero.mp hzero⟩
```

**N1-CC-05 · Bounded derivative controls the change.** Let $`a\le b`.
Under the continuity and interior derivative hypotheses above, if
$`|D(t)|\le K` for every $`t\in(a,b)`, then
$$`|f(b)-f(a)|\le K |b-a|.`
If $`a=b`, both sides are zero and the interior hypothesis is vacuous.
For $`a<b`, choose the point supplied by the mean value theorem.
Multiplication by the nonzero run gives
$`f(b)-f(a)=D(c)(b-a)`. Taking absolute values and multiplying
$`|D(c)|\le K` by the nonnegative distance proves the bound.
Lean makes the endpoint split before using the theorem and cancels no
factor in the equal-endpoint case. $`\square`

The factorization proof for the square guides the use of this general
result. Identify the factor that measures the distance, then bound the
remaining rate on the whole allowed interval. The bound controls the
output error even when the intermediate point cannot be located.

**Lean 4 · N1-CC-05**

```
theorem change_le_of_derivative_bound {f D : ℝ → ℝ} {a b K : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b))
    (hder : ∀ t ∈ Ioo a b, HasDerivAt f (D t) t)
    (hbound : ∀ t ∈ Ioo a b, |D t| ≤ K) :
    |f b - f a| ≤ K * |b - a| := by
  rcases hab.eq_or_lt with rfl | hab'
  · simp
  obtain ⟨c, hc, hrate⟩ := secantSlope_attained hab' hcont hder
  have heq : D c * (b - a) = f b - f a :=
    (eq_div_iff (sub_ne_zero.mpr hab'.ne.symm)).mp hrate
  rw [← heq, abs_mul]
  exact mul_le_mul_of_nonneg_right (hbound c hc) (abs_nonneg _)
```

## Exercises

### E1 · ★ Calibrate the square

On $`[-3,3]`, give a uniform Lipschitz bound for the square.
[Solution](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-E1-7)

**Hint 1.** Express the interval restriction using absolute values.

**Hint 2.** Substitute the resulting radius in N1-CC-01.

### E2 · ★★★ Meter a cubic

Let $`-1\le a\le b\le 1`. Prove that the change in the cubic from
$`a` to $`b` has magnitude at most $`3|b-a|`.
[Solution](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-E2-7)

**Hint 1.** The product $`(1+t)(1-t)` is nonnegative inside the interval.

**Hint 2.** Bound the magnitude of the cubic derivative before using N1-CC-05.

### E3 · ★★★ A zero rate

Suppose $`a\le b`, $`f` is continuous on $`[a,b]` and its
derivative is zero on $`(a,b)`. Prove that the endpoint values coincide,
including on an interval of length zero. [Solution](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-E3-3)

**Hint 1.** Treat a zero slope as a bound on the magnitude of the derivative.

**Hint 2.** Use the characterization of a real number whose absolute value is zero.

## Solutions

### Solution E1

Membership in $`[-3,3]` gives $`|x|,|y|\le3`. Substituting
$`M=3` gives $`|y^2-x^2|\le6|y-x|`. This one coefficient applies
even if the two readings are on opposite sides of zero.
[Exercise](MathBooks/Studies/CalculusProofCompanion/index.html#E1-___-___-Calibrate-the-square)

**Lean 4 · N1-CC-E1**

```
theorem square_bound_three (x y : ℝ) (hx : |x| ≤ 3) (hy : |y| ≤ 3) :
    |y ^ 2 - x ^ 2| ≤ 6 * |y - x| := by
  simpa only [show (2 : ℝ) * 3 = 6 by norm_num] using slope_bound x y 3 hx hy
```

### Solution E2

The cubic is a polynomial and is continuous on $`[a,b]`. Its derivative
at $`t` is $`3t^2`, as established in N1-SL-07. For $`a<t<b`,
both $`1+t` and $`1-t` are nonnegative by the endpoint bounds.
Their product equals $`1-t^2`, so $`t^2\le1`. Thus
$`|3t^2|=3t^2\le3`. Apply N1-CC-05 with $`K=3`. Its equal-endpoint
case applies when $`a=b`. [Exercise](MathBooks/Studies/CalculusProofCompanion/index.html#E2-___-_________-Meter-a-cubic)

**Lean 4 · N1-CC-E2**

```
theorem cube_bound_one (a b : ℝ) (ha : -1 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    |b ^ 3 - a ^ 3| ≤ 3 * |b - a| := by
  apply change_le_of_derivative_bound (D := fun t => 3 * t ^ 2) hab
  · exact (continuous_id.pow 3).continuousOn
  · intro t _
    exact cube_derivative t
  · intro t ht
    have nonneg : 0 ≤ 3 * t ^ 2 := mul_nonneg (by norm_num) (sq_nonneg t)
    have low : 0 ≤ 1 + t := by linarith [ht.1]
    have high : 0 ≤ 1 - t := by linarith [ht.2]
    rw [abs_of_nonneg nonneg]
    nlinarith [mul_nonneg low high]
```

### Solution E3

Set $`D(t)=0` and $`K=0` in the derivative bound.
Then $`|f(b)-f(a)|\le0`. Absolute values are nonnegative, so
$`|f(b)-f(a)|=0`, whence $`f(b)-f(a)=0`. The bound already treats
$`a=b`. [Exercise](MathBooks/Studies/CalculusProofCompanion/index.html#E3-___-_________-A-zero-rate)

**Lean 4 · N1-CC-E3**

```
theorem zero_derivative_equal_values {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b))
    (hder : ∀ t ∈ Ioo a b, HasDerivAt f 0 t) :
    f b = f a := by
  have bound := change_le_of_derivative_bound (D := fun _ => 0) hab hcont hder
    (K := 0) (by intro t _; simp)
  have hzero : |f b - f a| = 0 := by
    simp only [zero_mul] at bound
    exact le_antisymm bound (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp hzero)
```
-/

/-!
# Integrating a sum

**Prerequisites.** Real intervals and signed accumulation on a set. We
use two facts about the ordinary integral as background: the integral
over the empty set is zero, and integration on a fixed set is additive
for two functions integrable on that set. Here integrability means
measurability up to a set of length zero and finite integral of the
absolute value. All integrals use length measure.

Suppose two meters record rates at the same time. It is often easier to
integrate their readings separately. We will state precisely when this
is allowed and prove that the calculation still works when the readings
are accumulated along a reversed interval.

## The interval and its direction

**N1-IA-01 · Interval integrability.** For real endpoints $`a,b`, write
$`(a,b]=\{x:a<x\le b\}`. A real-valued function $`f` is *interval
integrable* from $`a` to $`b` when it is integrable on both $`(a,b]`
and $`(b,a]`. At least one of these sets is empty. The condition on
the empty slice is automatic, so only the slice with increasing
endpoints needs an integrability argument. Lean's
`IntervalIntegrable f MeasureTheory.volume a b` is this conjunction
by definition.

**Lean 4 · N1-IA-01**

```
theorem interval_integrable_on_both (f : ℝ → ℝ) (a b : ℝ) :
    IntervalIntegrable f MeasureTheory.volume a b ↔
      MeasureTheory.IntegrableOn f (Ioc a b) ∧
        MeasureTheory.IntegrableOn f (Ioc b a) :=
  Iff.rfl
```

**N1-IA-02 · The signed interval integral.** We write $`I_f(a,b)`
for $`\int_a^b f(x)\,dx`, where
$$`I_f(a,b)=\int_{(a,b]} f-\int_{(b,a]} f.`
The two ordinary integrals on the right involve sets. Their order in
the subtraction records the direction of travel. Lean's interval
integral notation unfolds to this exact difference. In applications,
we establish integrability before interpreting the value as accumulated
change.

**Lean 4 · N1-IA-02**

```
theorem interval_integral_as_difference (f : ℝ → ℝ) (a b : ℝ) :
    (∫ x in a..b, f x) =
      (∫ x in Ioc a b, f x) - ∫ x in Ioc b a, f x :=
  rfl
```

**N1-IA-03 · Increasing endpoints.** If $`a\le b`, then
$`I_f(a,b)=\int_{(a,b]}f`. Indeed, membership in $`(b,a]` would
require $`b<x\le a\le b`, which is impossible. The second ordinary
integral therefore vanishes. This includes $`a=b`, when both slices
are empty. $`\square`

**Lean 4 · N1-IA-03**

```
theorem interval_integral_in_order (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∫ x in a..b, f x) = ∫ x in Ioc a b, f x := by
  rw [interval_integral_as_difference, Ioc_eq_empty (not_lt.mpr hab)]
  simp
```

## Addition on each slice

**N1-IA-04 · Integrating a sum.** If $`f` and $`g` are interval
integrable from $`a` to $`b`, then
$$`I_{f+g}(a,b)=I_f(a,b)+I_g(a,b), \qquad (f+g)(x)=f(x)+g(x).`
On each of the two slices, apply ordinary additivity to the two
integrability hypotheses on that slice. Write $`F_+` and $`G_+` for
the resulting integrals of $`f` and $`g` over $`(a,b]`, and $`F_-`
and $`G_-` for those over $`(b,a]`. The signed integral of the sum is
$`(F_++G_+)-(F_-+G_-)`. Rearranging gives
$`(F_+-F_-)+(G_+-G_-)`, as required. The Lean proof applies the
two ordinary integral identities separately before running the final
algebraic rearrangement. $`\square`

The argument distinguishes a sum of rates on the *same* interval from a
sum of measurements on *different* intervals. For the latter, the
partition law in [Reversing endpoints](MathBooks/Studies/CalculusProofCompanion/index.html#Reversing-endpoints) supplies
different conditions.

**Lean 4 · N1-IA-04**

```
theorem interval_integral_sum {a b : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f MeasureTheory.volume a b)
    (hg : IntervalIntegrable g MeasureTheory.volume a b) :
    (∫ x in a..b, f x + g x) = (∫ x in a..b, f x) + ∫ x in a..b, g x := by
  simp only [interval_integral_as_difference,
    MeasureTheory.integral_add hf.1 hg.1, MeasureTheory.integral_add hf.2 hg.2]
  ring
```

## Exercises

### E1 · ★ Combine two readings

Two interval-integrable rates have integrals $`2` and $`3` from $`0`
to $`1`. Find the integral of their sum on that interval.
[Solution](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-E1-8)

**Hint 1.** Keep the same endpoints for both rates.

**Hint 2.** Apply N1-IA-04 before substituting the measured values.

### E2 · ★★★ Subtract a background rate

Under the hypotheses of N1-IA-04, prove
$`I_{f-g}(a,b)=I_f(a,b)-I_g(a,b)`. Use ordinary integrability and
integration under multiplication by the scalar $`-1` as background.
[Solution](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-E2-8)

**Hint 1.** Treat subtraction as a sum with a negated rate.

**Hint 2.** Multiplication by $`-1` preserves the absolute value on
both slices, and multiplication by that scalar also passes through the
ordinary integral.

## Solutions

### Solution E1

The two hypotheses permit addition on the same pair of endpoints.
Substitute the two integral values into N1-IA-04 to obtain $`2+3=5`.
[Exercise](MathBooks/Studies/CalculusProofCompanion/index.html#E1-___-___-Combine-two-readings)

**Lean 4 · N1-IA-E1**

```
theorem interval_integral_readings {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f MeasureTheory.volume 0 1)
    (hg : IntervalIntegrable g MeasureTheory.volume 0 1)
    (hfirst : (∫ x in (0 : ℝ)..1, f x) = 2)
    (hsecond : (∫ x in (0 : ℝ)..1, g x) = 3) :
    (∫ x in (0 : ℝ)..1, f x + g x) = 5 := by
  rw [interval_integral_sum hf hg, hfirst, hsecond]
  norm_num
```

### Solution E2

On each slice, $`-g` is integrable because scalar multiplication
preserves integrability. Ordinary scalar multiplication of the
integral gives $`I_{-g}(a,b)=-I_g(a,b)`: negate both ordinary integrals
and factor out the minus sign from their difference. Now write
$`f-g=f+(-g)` and apply N1-IA-04. The Lean proof uses Mathlib's
interval negation identity for the scalar step after applying the
proved sum rule. [Exercise](MathBooks/Studies/CalculusProofCompanion/index.html#E2-___-_________-Subtract-a-background-rate)

**Lean 4 · N1-IA-E2**

```
theorem interval_integral_measurement_difference {a b : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f MeasureTheory.volume a b)
    (hg : IntervalIntegrable g MeasureTheory.volume a b) :
    (∫ x in a..b, f x - g x) = (∫ x in a..b, f x) - ∫ x in a..b, g x := by
  calc
    (∫ x in a..b, f x - g x) =
        (∫ x in a..b, f x) + ∫ x in a..b, -g x := by
      simpa only [sub_eq_add_neg, Pi.neg_apply] using (interval_integral_sum hf hg.neg)
    _ = (∫ x in a..b, f x) - ∫ x in a..b, g x := by
      rw [intervalIntegral.integral_neg, ← sub_eq_add_neg]
```
-/

/-!
# Constant accumulation

**Prerequisites.** [Integrating a sum](MathBooks/Studies/CalculusProofCompanion/index.html#Integrating-a-sum), especially
the formula for increasing endpoints. We use the ordinary integral
of a constant over a set of finite length: the value is its length
times the constant. In Lean this is `MeasureTheory.setIntegral_const`
after converting the real scalar action to multiplication.

A meter has an offset that stays fixed throughout a measurement. We
want to quantify the accumulated error and determine whether a
measurement can recover that offset.

## A rectangle with a signed width

**N1-CA-01 · The ordinary rectangle.** Let $`a\le b`. For any real
constant $`c`, the ordinary integral of $`c` over $`(a,b]` is
$`(b-a)c`. Its length is $`b-a`, which is nonnegative by the
endpoint hypothesis. Multiply this length by the constant. Lean uses
the half-open interval length formula and discharges the nonnegativity
condition when converting the length to a real number. $`\square`

**Lean 4 · N1-CA-01**

```
theorem constant_on_ordered_slice (a b c : ℝ) (hab : a ≤ b) :
    (∫ _ in Ioc a b, c) = (b - a) * c := by
  rw [MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul]
```

**N1-CA-02 · The oriented rectangle.** Let $`a,b,c` be real. Then
$$`I_{x\mapsto c}(a,b)=(b-a)c.`
If $`a\le b`, N1-IA-03 reduces the integral to N1-CA-01. If
$`b\le a`, the forward slice $`(a,b]` is empty. N1-IA-02 therefore
gives $`0-(a-b)c=(b-a)c` by N1-CA-01 on $`(b,a]`.
These computations agree when $`a=b` and both give zero. This argument
is valid with a negative constant as well, because the ordinary
integral is signed. $`\square`

**Lean 4 · N1-CA-02**

```
theorem interval_integral_constant (a b c : ℝ) :
    (∫ _ in a..b, c) = (b - a) * c := by
  rcases le_total a b with hab | hba
  · rw [interval_integral_in_order _ hab, constant_on_ordered_slice a b c hab]
  · rw [interval_integral_as_difference, Ioc_eq_empty (not_lt.mpr hba),
      MeasureTheory.setIntegral_empty, constant_on_ordered_slice b a c hba]
    ring
```

**N1-CA-03 · Recovering a constant rate.** Suppose $`a\ne b` and
the accumulated reading is $`A`. A constant $`c` has this reading
if and only if
$$`c=\frac{A}{b-a}.`
N1-CA-02 turns the reading into the equation $`(b-a)c=A`.
The width is nonzero. Division proves necessity, and multiplying the
proposed rate by $`b-a` proves sufficiency. The sign of a reversed
width is carried through the same equation. $`\square`

**Lean 4 · N1-CA-03**

```
theorem interval_integral_constant_calibration {a b A c : ℝ} (hab : a ≠ b) :
    (∫ _ in a..b, c) = A ↔ c = A / (b - a) := by
  have hwidth : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [interval_integral_constant, mul_comm, eq_div_iff hwidth]
```

**N1-CA-04 · Worked example.** For a constant rate $`3` traversed
from $`5` to $`2`, the answer is $`(2-5)3=(-3)3=-9`.
If this value is used as the accumulated reading, division by the
signed width $`-3` recovers the positive rate $`3` by N1-CA-03.
A positive rate and a negative reading are compatible.

**Lean 4 · N1-CA-04**

```
theorem interval_integral_const_reverse_example :
    (∫ _ in (5 : ℝ)..2, (3 : ℝ)) = -9 ∧ (-9 : ℝ) / (2 - 5) = 3 := by
  constructor
  · rw [interval_integral_constant]
    norm_num
  · norm_num
```

## Exercises

### E1 · ★★ Correct a biased meter

An interval-integrable signal $`f` is reported as $`x\mapsto f(x)+c`,
where $`c` is constant. Prove that the recorded integral equals the
original plus the signed amount $`(b-a)c`. [Solution](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-E1-9)

**Hint 1.** A constant is continuous and hence integrable on each bounded
slice.

**Hint 2.** Combine N1-IA-04 with N1-CA-02.

### E2 · ★★ A zero-length calibration test

Show that when both endpoints coincide, any two constant rates give the
same reading. Explain how this defeats uniqueness in N1-CA-03 without
its endpoint restriction. [Solution](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-E2-9)

**Hint 1.** Identify the common signed width.

**Hint 2.** Apply N1-CA-02 to each rate separately.

## Solutions

### Solution E1

The hypotheses give interval integrability of $`f`, and continuity on
a compact interval gives it for the constant rate. By N1-IA-04 the
recorded integral is $`I_f(a,b)+I_{x\mapsto c}(a,b)`. The second
term is $`(b-a)c` by N1-CA-02. For $`a=b` the offset contributes
zero. For $`b<a` the correction still uses $`b-a`.
[Exercise](MathBooks/Studies/CalculusProofCompanion/index.html#E1-___-______-Correct-a-biased-meter)

**Lean 4 · N1-CA-E1**

```
theorem interval_integral_bias {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f MeasureTheory.volume a b) (c : ℝ) :
    (∫ x in a..b, f x + c) = (∫ x in a..b, f x) + (b - a) * c := by
  rw [interval_integral_sum hf (continuous_const.intervalIntegrable a b),
    interval_integral_constant]
```

### Solution E2

With both endpoints equal to $`a`, N1-CA-02 gives
$`I_{x\mapsto c}(a,a)=(a-a)c=0` for any constant $`c`.
Thus the two readings agree even if the constants differ. A reading
of zero on this interval cannot single out a rate.
[Exercise](MathBooks/Studies/CalculusProofCompanion/index.html#E2-___-______-A-zero-length-calibration-test)

**Lean 4 · N1-CA-E2**

```
theorem interval_integral_constant_same_data (a c d : ℝ) :
    (∫ _ in a..a, c) = (∫ _ in a..a, d) := by
  rw [interval_integral_constant, interval_integral_constant, sub_self, zero_mul, zero_mul]
```
-/

/-!
# Reversing endpoints

**Prerequisites.** [Integrating a sum](MathBooks/Studies/CalculusProofCompanion/index.html#Integrating-a-sum) and
[Constant accumulation](MathBooks/Studies/CalculusProofCompanion/index.html#Constant-accumulation). We also use the
ordinary integral over a disjoint union: if both parts are measurable
and the function is integrable on each, the integral over the union
is the sum. Restricting an integrable function to a measurable subset
preserves integrability.

If a procedure walks beyond its target before returning to it, which
measurements have to be subtracted? The signed interval integral answers
this without asking the integrand to be nonnegative.

## Reversal and cancellation

**N1-RE-01 · Reversal.** For any real endpoints and any interval-integrable
real rate $`f`,
$$`I_f(b,a)=-I_f(a,b).`
Reversing the endpoints switches the two ordinary integrals in N1-IA-02,
and $`V-U=-(U-V)` for any real $`U,V`. Lean rewrites both occurrences
by N1-IA-02 and applies this identity. The algebraic equality of the
formal expressions holds for every real function without an
integrability hypothesis. $`\square`

**Lean 4 · N1-RE-01**

```
theorem interval_integral_reverse (a b : ℝ) (f : ℝ → ℝ) :
    (∫ x in b..a, f x) = -(∫ x in a..b, f x) := by
  simp only [interval_integral_as_difference, neg_sub]
```

**N1-RE-02 · An out-and-back path.** For any real $`a,b`, the accumulated
value on $`a\to b\to a` is zero. Add $`I_f(a,b)` to its negative
using N1-RE-01. No sign hypothesis on the rate enters the cancellation.
$`\square`

**Lean 4 · N1-RE-02**

```
theorem interval_integral_closed_path (f : ℝ → ℝ) (a b : ℝ) :
    (∫ x in a..b, f x) + (∫ x in b..a, f x) = 0 := by
  rw [interval_integral_reverse a b f, add_neg_cancel]
```

**N1-RE-03 · An interval of zero width.** For any real $`a`, the value
$`I_f(a,a)` is zero. Both ordinary integrals in N1-IA-02 are the
same, so their difference is zero. This argument applies to every real
function and requires no division by the width. $`\square`

**Lean 4 · N1-RE-03**

```
theorem interval_integral_zero_width (a : ℝ) (f : ℝ → ℝ) :
    (∫ x in a..a, f x) = 0 := by
  rw [interval_integral_as_difference, sub_self]
```

**N1-RE-04 · Counterexample to positivity without endpoint order.**
The constant rate $`1` is positive at every real input and is integrable
on bounded slices. Its integral from $`2` to $`0` is $`(0-2)1=-2<0`
by N1-CA-02. Positivity of the rate therefore does not imply positivity
of the signed result with unrestricted endpoints. For increasing
endpoints the ordinary integral of a nonnegative integrable rate is
nonnegative, which is the signed statement after applying N1-IA-03.
$`\square`

**Lean 4 · N1-RE-04**

```
theorem interval_integral_positive_rate_negative :
    IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume 2 0 ∧
      (∀ x : ℝ, 0 < (fun _ : ℝ => (1 : ℝ)) x) ∧
      (∫ _ in (2 : ℝ)..0, (1 : ℝ)) < 0 := by
  refine ⟨continuous_const.intervalIntegrable 2 0, ?_, ?_⟩
  · intro x
    exact zero_lt_one
  · rw [interval_integral_constant]
    norm_num
```

## Splitting a path

**N1-RE-05 · An ordered partition.** Let $`a\le b\le c` and suppose
$`f` is interval integrable from $`a` to $`c`. Then
$$`I_f(a,b)+I_f(b,c)=I_f(a,c).`
By N1-IA-03 all three integrals can be taken over the corresponding
half-open slices. Both $`(a,b]` and $`(b,c]` are subsets of
$`(a,c]`, giving integrability on each. They are disjoint because
membership in both would require $`x\le b<x`. Their union is
$`(a,c]`: a point in the full slice belongs to the first piece when
$`x\le b`, and to the second when $`b<x`. Membership in either
piece implies $`a<x\le c` by the endpoint order. Apply disjoint-union
additivity. Lean uses the standard half-open union identity and supplies
the integrability of both restrictions explicitly. At $`b=a` or
$`b=c`, one of the intervals is empty and the proof still applies.
$`\square`

**Lean 4 · N1-RE-05**

```
theorem interval_integral_split_ordered {f : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c)
    (hf : IntervalIntegrable f MeasureTheory.volume a c) :
    (∫ x in a..b, f x) + (∫ x in b..c, f x) = ∫ x in a..c, f x := by
  have hleft : MeasureTheory.IntegrableOn f (Ioc a b) :=
    hf.1.mono_set (Ioc_subset_Ioc_right hbc)
  have hright : MeasureTheory.IntegrableOn f (Ioc b c) :=
    hf.1.mono_set (Ioc_subset_Ioc_left hab)
  have hdisjoint : Disjoint (Ioc a b) (Ioc b c) := by
    refine disjoint_left.2 ?_
    intro x hleftMem hrightMem
    exact (not_lt_of_ge hleftMem.2) hrightMem.1
  rw [interval_integral_in_order f hab, interval_integral_in_order f hbc,
    interval_integral_in_order f (hab.trans hbc), ← Ioc_union_Ioc_eq_Ioc hab hbc]
  exact (MeasureTheory.setIntegral_union hdisjoint measurableSet_Ioc hleft hright).symm
```

**N1-RE-06 · A path that overshoots.** Under the same hypotheses,
$$`I_f(a,c)+I_f(c,b)=I_f(a,b).`
Substitute the right side of N1-RE-05 for $`I_f(a,c)` and use N1-RE-01
to turn $`I_f(c,b)` into $`-I_f(b,c)`. The two contributions on the
overshoot cancel. This is the identity pictured in Figure RE.1. $`\square`

**Lean 4 · N1-RE-06**

```
theorem interval_integral_split_backtrack {f : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c)
    (hf : IntervalIntegrable f MeasureTheory.volume a c) :
    (∫ x in a..c, f x) + (∫ x in c..b, f x) = ∫ x in a..b, f x := by
  rw [interval_integral_reverse b c f, ← interval_integral_split_ordered hab hbc hf]
  ring
```

![Figure RE.1](../../library/04-undergraduate/analysis/N1/draft/figures/integral-detour.svg)

The figure shows the forward path to $`c` and the return to $`b` relative to the direct path.

## Exercises

### E1 · ★ Use a reversed reading

If the integral of $`f` from $`0` to $`1` is $`4`, find its
integral from $`1` to $`0`. [Solution](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-E1-10)

**Hint 1.** The rate is unchanged.

**Hint 2.** Apply N1-RE-01 before substituting the reading.

### E2 · ★★ Separate magnitude from direction

Show that exchanging the endpoints preserves the magnitude of the
accumulated reading, including if that reading is zero.
[Solution](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-E2-10)

**Hint 1.** Express the new reading in terms of the old one.

**Hint 2.** Compare the absolute value of a real number and of its
additive inverse.

### E3 · ★★★ Recover a partial measurement

An interval-integrable rate on the slice from $`0` to $`5` accumulates
$`11` from $`0` to $`5` and $`-7` from $`5` to $`2`. Recover the
integral from $`0` to $`2`. [Solution](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-E3-4)

**Hint 1.** The intermediate target $`2` lies between $`0` and $`5`.

**Hint 2.** Apply N1-RE-06 with $`a=0,b=2,c=5`. The return measurement
already has its direction recorded in its sign.

## Solutions

### Solution E1

By N1-RE-01 the integral from $`1` to $`0` is the additive inverse of
the integral from $`0` to $`1`. Its value is $`-4`.
[Exercise](MathBooks/Studies/CalculusProofCompanion/index.html#E1-___-___-Use-a-reversed-reading)

**Lean 4 · N1-RE-E1**

```
theorem interval_integral_reverse_four (f : ℝ → ℝ)
    (h : (∫ x in (0 : ℝ)..1, f x) = 4) :
    (∫ x in (1 : ℝ)..0, f x) = -4 := by
  rw [interval_integral_reverse, h]
```

### Solution E2

Taking absolute values in N1-RE-01 gives
$`\lvert I_f(b,a)\rvert=\lvert -I_f(a,b)\rvert=\lvert I_f(a,b)\rvert`.
The second equality uses $`\lvert-z\rvert=\lvert z\rvert` for every
real $`z`, so no separate nonzero assumption is needed.
[Exercise](MathBooks/Studies/CalculusProofCompanion/index.html#E2-___-______-Separate-magnitude-from-direction)

**Lean 4 · N1-RE-E2**

```
theorem interval_integral_abs_reverse (f : ℝ → ℝ) (a b : ℝ) :
    |∫ x in b..a, f x| = |∫ x in a..b, f x| := by
  rw [interval_integral_reverse, abs_neg]
```

### Solution E3

The hypothesis provides integrability on the entire slice required by
N1-RE-06. Since $`0\le2\le5`, this result gives
$`I_f(0,2)=I_f(0,5)+I_f(5,2)=11+(-7)=4`.
[Exercise](MathBooks/Studies/CalculusProofCompanion/index.html#E3-___-_________-Recover-a-partial-measurement)

**Lean 4 · N1-RE-E3**

```
theorem interval_integral_detour_reading {f : ℝ → ℝ}
    (hf : IntervalIntegrable f MeasureTheory.volume 0 5)
    (htotal : (∫ x in (0 : ℝ)..5, f x) = 11)
    (hreturn : (∫ x in (5 : ℝ)..2, f x) = -7) :
    (∫ x in (0 : ℝ)..2, f x) = 4 := by
  have h := interval_integral_split_backtrack (by norm_num : (0 : ℝ) ≤ 2)
    (by norm_num : (2 : ℝ) ≤ 5) hf
  rw [htotal, hreturn] at h
  linarith
```
-/

/-!
# Differentiating accumulation

A flow meter records a rate $`f(t)`, while a counter records the net amount that has passed since the initial time $`a`. Can you recover the rate at time $`x` by watching the counter over a short interval? The interval can end before $`x`. At the start or end of the observation you can approach from only one side. This lesson turns both facts into a single slope estimate.

You will need the secant slope from [The square function](MathBooks/Studies/CalculusProofCompanion/index.html#The-square-function), subtraction of interval integrals from [Integrating a sum](MathBooks/Studies/CalculusProofCompanion/index.html#Integrating-a-sum), the rectangle formula from [Constant accumulation](MathBooks/Studies/CalculusProofCompanion/index.html#Constant-accumulation), and the signed partition rule from [Reversing endpoints](MathBooks/Studies/CalculusProofCompanion/index.html#Reversing-endpoints). We use the ordinary integral bound that an integrand of absolute value at most $`K` on a set of length $`L` has an integral of absolute value at most $`KL`. It follows from the triangle inequality for integrals followed by comparison with the constant $`K`.

**N1-DA-01 · Definition.** For a real rate $`f` and a reference point $`a`, let
$$`A_a(x)=\int_a^x f(t)\,dt.`
We use the oriented integral. If $`x<a`, interchange endpoints and change the sign. Integrability requirements belong to the results that use this function. Lean represents it as a total function on $`\mathbb R`, so its type alone supplies no integrability assumption.

**Lean 4 · N1-DA-01**

```
noncomputable def accumulatedRate (f : ℝ → ℝ) (a x : ℝ) : ℝ :=
  ∫ t in a..x, f t
```

**N1-DA-02 · Local change.** If $`f` is interval-integrable from $`a` to $`x` and from $`x` to $`y`, then $`A_a(y)-A_a(x)=\int_x^y f`.

*Proof.* Signed interval additivity applies to the two consecutive segments $`a\to x` and $`x\to y`. It also covers overlapping segments traversed in opposite directions, since their contributions cancel. Thus $`A_a(x)+\int_x^y f=A_a(y)`. Subtract $`A_a(x)`. The Lean proof rewrites with the arbitrary-order version of the partition law and cancels that same term. $`\square`

**Lean 4 · N1-DA-02**

```
theorem accumulatedRate_change {f : ℝ → ℝ} {a x y : ℝ}
    (hax : IntervalIntegrable f MeasureTheory.volume a x)
    (hxy : IntervalIntegrable f MeasureTheory.volume x y) :
    accumulatedRate f a y - accumulatedRate f a x = ∫ t in x..y, f t := by
  unfold accumulatedRate
  have split := intervalIntegral.integral_add_adjacent_intervals hax hxy
  rw [← split]
  ring
```

**N1-DA-03 · Distance inside a segment.** If $`t` belongs to the closed segment with endpoints $`x,y`, then $`|t-x|\le |y-x|`.

*Proof.* When $`x\le t\le y`, both differences are nonnegative and $`t-x\le y-x`. When $`y\le t\le x`, the absolute values are $`x-t` and $`x-y`, respectively, and $`x-t\le x-y`. Lean splits the membership proposition into these two orders. $`\square`

**Lean 4 · N1-DA-03**

```
theorem distance_le_of_between {x y t : ℝ} (ht : t ∈ uIcc x y) :
    dist t x ≤ dist y x := by
  rw [Real.dist_eq, Real.dist_eq]
  rcases mem_uIcc.mp ht with ⟨hxt, hty⟩ | ⟨hyt, htx⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hxt), abs_of_nonneg (sub_nonneg.mpr (hxt.trans hty))]
    exact sub_le_sub_right hty x
  · rw [abs_of_nonpos (sub_nonpos.mpr htx), abs_of_nonpos (sub_nonpos.mpr (hyt.trans htx))]
    linarith
```

![Figure DA.1 — A short interval to the left of the observation point and the strip of rates within K of f(x)](../../library/04-undergraduate/analysis/N1/draft/figures/accumulation-local-strip.svg)

The figure shows the comparison with the horizontal line of height $`f(x)`.

**N1-DA-04 · Error in a secant reading.** Let $`y\ne x`, and assume the two integrability hypotheses of N1-DA-02. If $`|f(t)-f(x)|\le K` throughout the closed segment with endpoints $`x,y`, then
$$`\left|\frac{A_a(y)-A_a(x)}{y-x}-f(x)\right|\le K.`

*Proof.* Replace the change in $`A_a` by the integral over $`x\to y`. Put $`f(x)` over the common denominator and recognise the product $`(y-x)f(x)` as the oriented integral of the constant $`f(x)`. Subtraction passes inside the integral, giving the quotient of $`\int_x^y(f(t)-f(x))\,dt` by $`y-x`. The absolute value of this numerator is at most $`K|y-x|`. Indeed, orientation disappears under absolute value, and the half-open slice between the endpoints has length $`|y-x|` and is inside the closed segment in the hypothesis. Divide by the strictly positive number $`|y-x|`. Lean follows these steps with the integral subtraction lemma, the constant formula, and Mathlib's integral norm bound. Using the absolute width at the last step handles decreasing endpoints without reversing an inequality. $`\square`

**Lean 4 · N1-DA-04**

```
theorem accumulatedRate_slope_bound {f : ℝ → ℝ} {a x y K : ℝ}
    (hax : IntervalIntegrable f MeasureTheory.volume a x)
    (hxy : IntervalIntegrable f MeasureTheory.volume x y) (hyx : y ≠ x)
    (hbound : ∀ t ∈ uIcc x y, |f t - f x| ≤ K) :
    |slope (accumulatedRate f a) x y - f x| ≤ K := by
  have hwidth : y - x ≠ 0 := sub_ne_zero.mpr hyx
  have hpositive : 0 < |y - x| := abs_pos.mpr hwidth
  have herr :
      (∫ t in x..y, f t - f x) = (∫ t in x..y, f t) - (y - x) * f x := by
    rw [interval_integral_measurement_difference hxy (continuous_const.intervalIntegrable x y),
      interval_integral_constant]
  rw [slope_def_field, accumulatedRate_change hax hxy, div_sub' hwidth,
    ← herr, abs_div]
  apply (div_le_iff₀ hpositive).2
  simpa only [Real.norm_eq_abs] using
    (intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t => f t - f x) (fun t ht => by
        rw [Real.norm_eq_abs]
        exact hbound t (uIoc_subset_uIcc ht)))
```

## The derivative at an observation point

**N1-DA-05 · Differentiating within a closed interval.** Suppose $`f` is continuous on $`[a,b]`, and let $`x\in[a,b]`. The slope of $`A_a` from $`x` to $`y` tends to $`f(x)` as $`y\to x` through $`y\in[a,b]` with $`y\ne x`. Equivalently, $`A_a` has derivative $`f(x)` within $`[a,b]` at $`x`.

*Proof.* Let $`\varepsilon>0`. Continuity within $`[a,b]` at $`x` supplies $`\delta>0` such that $`|f(t)-f(x)|<\varepsilon/2` whenever $`t\in[a,b]` and $`|t-x|<\delta`. Pick $`y` in the punctured interval with $`|y-x|<\delta`. The segments joining $`a` to $`x` and $`x` to $`y` lie inside $`[a,b]`. The restrictions of the continuous rate to these compact segments are integrable. Each $`t` between $`x` and $`y` obeys $`|t-x|\le |y-x|<\delta` by N1-DA-03. Apply N1-DA-04 with $`K=\varepsilon/2`. The slope differs from $`f(x)` by at most $`\varepsilon/2<\varepsilon`, which is the claimed limit. Lean opens the metric definitions of continuity and convergence to keep the same $`\delta` and restricts the continuity hypothesis to the segments that supply integrability. $`\square`

**Lean 4 · N1-DA-05**

```
theorem accumulatedRate_derivative_on {f : ℝ → ℝ} {a b x : ℝ}
    (hx : x ∈ Icc a b) (hcont : ContinuousOn f (Icc a b)) :
    HasDerivWithinAt (accumulatedRate f a) (f x) (Icc a b) x := by
  apply hasDerivWithinAt_iff_tendsto_slope.2
  apply Metric.tendsto_nhdsWithin_nhds.2
  intro ε hε
  obtain ⟨δ, hδ, hosc⟩ := Metric.continuousWithinAt_iff.1 (hcont x hx)
    (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, ?_⟩
  intro y hy hydist
  have ha : a ∈ Icc a b := ⟨le_rfl, hx.1.trans hx.2⟩
  have hax : IntervalIntegrable f MeasureTheory.volume a x :=
    (hcont.mono (uIcc_subset_Icc ha hx)).intervalIntegrable
  have hsegment := uIcc_subset_Icc hx hy.1
  have hxy : IntervalIntegrable f MeasureTheory.volume x y :=
    (hcont.mono hsegment).intervalIntegrable
  have hyx : y ≠ x := fun heq => hy.2 (mem_singleton_iff.mpr heq)
  rw [Real.dist_eq]
  apply lt_of_le_of_lt (accumulatedRate_slope_bound hax hxy hyx ?_) (half_lt_self hε)
  intro t ht
  have htx := lt_of_le_of_lt (distance_le_of_between ht) hydist
  exact le_of_lt (by simpa only [Real.dist_eq] using hosc (hsegment ht) htx)
```

**N1-DA-06 · Direction at the endpoints.** A point $`y\in[a,b]` distinct from $`a` satisfies $`y-a>0`. A point $`y\in[a,b]` distinct from $`b` satisfies $`y-b<0`.

*Proof.* Membership gives $`a\le y\le b`. In the first case $`y\ne a` makes the lower inequality strict. In the second case $`y\ne b` makes the upper inequality strict. Subtract the corresponding endpoint. Thus for $`a<b`, N1-DA-05 gives the right derivative at $`a` and the left derivative at $`b`. $`\square`

**Lean 4 · N1-DA-06**

```
theorem closed_interval_endpoint_directions {a b : ℝ} :
    (∀ y ∈ Icc a b \ {a}, 0 < y - a) ∧ (∀ y ∈ Icc a b \ {b}, y - b < 0) := by
  constructor
  · intro y hy
    exact sub_pos.mpr (lt_of_le_of_ne hy.1.1 (fun h => hy.2 (mem_singleton_iff.mpr h.symm)))
  · intro y hy
    exact sub_neg.mpr (lt_of_le_of_ne hy.1.2 (fun h => hy.2 (mem_singleton_iff.mpr h)))
```

**N1-DA-06A · The degenerate observation interval.** Deleting $`a` from $`[a,a]` leaves the empty set.

*Proof.* Membership in $`[a,a]` forces equality to $`a` by antisymmetry, and the deleted singleton contains exactly that point. There are no admissible secants, so the slope limit condition in N1-DA-05 supplies no information about the rate in this case. $`\square`

**Lean 4 · N1-DA-06A**

```
theorem closed_interval_punctured_singleton (a : ℝ) :
    Icc a a \ {a} = ∅ := by
  rw [Icc_self, sdiff_self]
```

**N1-DA-07 · Interior derivative.** Under the same continuity hypothesis, if $`a<x<b`, then $`A_a` has the ordinary two-sided derivative $`f(x)`.

*Proof.* The open interval $`(a,b)` is a neighborhood of $`x` contained in $`[a,b]`. Points on either side sufficiently close to $`x` therefore satisfy the same conditions used in N1-DA-05. The slope limit within that interval is the ordinary punctured limit. Lean transfers the within-derivative using the neighborhood inclusion. $`\square`

**Lean 4 · N1-DA-07**

```
theorem accumulatedRate_derivative_inside {f : ℝ → ℝ} {a b x : ℝ}
    (hx : x ∈ Ioo a b) (hcont : ContinuousOn f (Icc a b)) :
    HasDerivAt (accumulatedRate f a) (f x) x := by
  have hinterior : Icc a b ∈ nhds x :=
    mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Icc_self
  exact (accumulatedRate_derivative_on ⟨hx.1.le, hx.2.le⟩ hcont).hasDerivAt hinterior
```

**N1-DA-08 · Worked example.** Start a counter at $`0` and feed it the affine rate $`f(t)=2t+1` on $`[0,2]`. Its right derivative at $`0` is $`1`, and its left derivative at $`2` is $`5`.

*Solution.* An affine function is continuous because the identity and the constants are continuous and addition and multiplication preserve continuity. Evaluate $`2(0)+1=1` and $`2(2)+1=5`. Apply N1-DA-05 at each endpoint. At $`2`, the numerator $`A_0(y)-A_0(2)` is taken in the direction of decreasing time. The denominator $`y-2` has the same direction. The result is a rate expressed per unit of increasing time, so the endpoint value is $`5`. $`\square`

**Lean 4 · N1-DA-08**

```
theorem accumulatedRate_endpoint_values :
    HasDerivWithinAt (accumulatedRate (fun t => 2 * t + 1) 0) 1 (Icc 0 2) 0 ∧
    HasDerivWithinAt (accumulatedRate (fun t => 2 * t + 1) 0) 5 (Icc 0 2) 2 := by
  have hcont : Continuous (fun t : ℝ => 2 * t + 1) :=
    (continuous_const.mul continuous_id).add continuous_const
  constructor
  · have hx : (0 : ℝ) ∈ Icc 0 2 := ⟨le_rfl, by norm_num⟩
    simpa only [mul_zero, zero_add] using
      (accumulatedRate_derivative_on hx hcont.continuousOn)
  · have hx : (2 : ℝ) ∈ Icc 0 2 := ⟨by norm_num, le_rfl⟩
    simpa only [show (2 : ℝ) * 2 + 1 = 5 by norm_num] using
      (accumulatedRate_derivative_on hx hcont.continuousOn)
```

## Exercises

### Exercise E1 — Move the reference point ★★★

Take two anchors $`a,b` and two observation points $`x,y`. Assume interval integrability on the segments $`a\to x`, $`b\to x`, and $`x\to y`. Prove $`A_a(y)-A_b(y)=A_a(x)-A_b(x)`.

*Hint 1.* Compare the two changes before expanding the individual amounts.

*Hint 2.* Apply N1-DA-02 twice to the same segment $`x\to y`.

[Solution E1](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-E1-11)

### Exercise E2 — A constant rate ★★

For $`f(t)=c`, prove that the secant slope of $`A_a` from $`x` to $`y` is exactly $`c` whenever $`y\ne x`. Include the case $`y<x`.

*Hint 1.* Write the numerator as one signed integral.

*Hint 2.* Use the rectangle formula with signed width $`y-x`.

[Solution E2](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-E2-11)

### Exercise E3 — A negative instantaneous rate ★★

For $`f(t)=t^2-3` and anchor $`0`, show that the ordinary derivative of $`A_0` at $`1` is $`-2`.

*Hint 1.* Find a closed observation interval containing $`1` in its interior.

*Hint 2.* Prove continuity of the rate using the power and subtraction rules for continuous functions.

[Solution E3](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-E3-5)

## Solutions

### Solution E1

The two changes $`A_a(y)-A_a(x)` and $`A_b(y)-A_b(x)` are both $`\int_x^y f` by N1-DA-02. Subtract these equations. The difference is zero, so regrouping gives $`A_a(y)-A_b(y)=A_a(x)-A_b(x)`. The initial reference shifts the value of the counter by a constant over such a comparison. $`\square`

[Exercise E1](MathBooks/Studies/CalculusProofCompanion/index.html#Exercise-E1-___-Move-the-reference-point-_________)

**Lean 4 · N1-DA-E1**

```
theorem accumulatedRate_reanchor {f : ℝ → ℝ} {a b x y : ℝ}
    (hax : IntervalIntegrable f MeasureTheory.volume a x)
    (hbx : IntervalIntegrable f MeasureTheory.volume b x)
    (hxy : IntervalIntegrable f MeasureTheory.volume x y) :
    accumulatedRate f a y - accumulatedRate f b y =
      accumulatedRate f a x - accumulatedRate f b x := by
  have ha := accumulatedRate_change hax hxy
  have hb := accumulatedRate_change hbx hxy
  linarith
```

### Solution E2

The constant rate is continuous and hence integrable on each of the segments. N1-DA-02 and the constant formula give $`A_a(y)-A_a(x)=(y-x)c`. Since $`y-x\ne0`, division yields $`c`. If the interval is traversed from right to left, $`y-x<0`, and the same factor cancels. No positivity hypothesis on $`c` or on $`y-x` is needed. $`\square`

[Exercise E2](MathBooks/Studies/CalculusProofCompanion/index.html#Exercise-E2-___-A-constant-rate-______)

**Lean 4 · N1-DA-E2**

```
theorem accumulatedRate_constant_slope (a c x y : ℝ) (hyx : y ≠ x) :
    slope (accumulatedRate (fun _ => c) a) x y = c := by
  have hc : Continuous (fun _ : ℝ => c) := continuous_const
  rw [slope_def_field,
    accumulatedRate_change (hc.intervalIntegrable a x) (hc.intervalIntegrable x y),
    interval_integral_constant]
  exact (div_eq_iff (sub_ne_zero.mpr hyx)).2 (mul_comm _ _)
```

### Solution E3

On $`[0,2]` the function $`t\mapsto t^2-3` is continuous as the difference of the square of the continuous identity and the constant $`3`. Since $`0<1<2`, N1-DA-07 gives the two-sided derivative $`1^2-3=-2`. The sign describes the local direction of change and can be found without evaluating the total accumulated amount. $`\square`

[Exercise E3](MathBooks/Studies/CalculusProofCompanion/index.html#Exercise-E3-___-A-negative-instantaneous-rate-______)

**Lean 4 · N1-DA-E3**

```
theorem accumulatedRate_quadratic_rate_at_one :
    HasDerivAt (accumulatedRate (fun t => t ^ 2 - 3) 0) (-2) 1 := by
  have hc : Continuous (fun t : ℝ => t ^ 2 - 3) :=
    (continuous_id.pow 2).sub continuous_const
  have hx : (1 : ℝ) ∈ Ioo 0 2 := ⟨by norm_num, by norm_num⟩
  simpa only [show (1 : ℝ) ^ 2 - 3 = -2 by norm_num] using
    (accumulatedRate_derivative_inside hx hc.continuousOn)
```
-/

-- Introductory lessons end here.

/-!
# Formal scope

The introductory lessons and the Newton and quadrature chapters link their registered arguments and solutions to checked Lean declarations. The repository pins Lean and Mathlib versions. Each proof is checked with those versions. A full treatment of convergence, Taylor expansions and the fundamental theorem of calculus requires further chapters and formal statements.

**Reference.** Duc-Tam Nguyen, *Math 3.0, Volume N1: Calculus*, version 0.1.90, 2026, CC BY-NC-SA 4.0.
-/

end MathBooks.CalculusProofCompanion

-- Newton lessons are generated below.

/-!
# A tangent step with an exact error

**Prerequisites.** The power rule for the derivative of a square, the tangent line, and the order rules for multiplication and division by positive numbers.

Given a target $`a>0`, how much does a tangent step improve an estimate for its square root? By the power rule the derivative of $`t\mapsto t^2` at $`x` is $`2x`. Subtracting a constant leaves the slope unchanged. Thus the derivative of $`t\mapsto t^2-a` is $`2x` too (**N1-NT-01**). Its tangent at $`x`, evaluated at $`t`, is
$$`T_{a,x}(t)=x^2-a+2x(t-x).`
The tangent passes through the graph at $`x` and has slope $`2x`. This is the affine function used throughout the lesson (**N1-NT-02**).

**Lean 4 · N1-NT-01**

```
theorem shifted_square_derivative (a x : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ 2 - a) (2 * x) x := by
  have hs : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    convert (hasDerivAt_id x).pow 2 using 1
    · funext t
      rfl
    · norm_num
  exact hs.sub_const a
```

**Lean 4 · N1-NT-02**

```
noncomputable def quadTangent (a x t : ℝ) : ℝ := x ^ 2 - a + 2 * x * (t - x)
```

## Where the tangent crosses the axis

**N1-NT-03 · The update.** For $`x\ne0`, define $`N_a(x)=(x+a/x)/2`. The algebraic definition is total in Lean because Lean defines real division by zero to be zero. Here the update represents a tangent-axis crossing only under the nonzero hypothesis.

**Lean 4 · N1-NT-03**

```
noncomputable def step (a x : ℝ) : ℝ := (x + a / x) / 2
```

**N1-NT-04 · Existence.** Substitute the update. The term $`2x(N_a(x)-x)` is $`x(a/x-x)=a-x^2`, using $`x\ne0`. Adding $`x^2-a` yields zero.

**Lean 4 · N1-NT-04**

```
theorem tangent_zero (a x : ℝ) (hx : x ≠ 0) :
    x ^ 2 - a + 2 * x * (step a x - x) = 0 := by
  unfold step
  field_simp [hx]
  ring
```

**N1-NT-05 · Uniqueness.** Suppose $`T_{a,x}(t)=0`. Subtract $`T_{a,x}(N_a(x))=0`. The constant terms cancel and the difference is $`2x(t-N_a(x))`. Since $`2x\ne0`, the second factor vanishes, giving $`t=N_a(x)`. Conversely, substitution yields zero by N1-NT-04. Lean cancels the slope using the zero-product law after explicitly calculating the difference of the tangent heights.

**Lean 4 · N1-NT-05**

```
theorem tangent_zero_iff (a x t : ℝ) (hx : x ≠ 0) :
    quadTangent a x t = 0 ↔ t = step a x := by
  have hs : quadTangent a x (step a x) = 0 := tangent_zero a x hx
  constructor
  · intro ht
    have hprod : 2 * x * (t - step a x) = 0 := by
      calc
        _ = quadTangent a x t - quadTangent a x (step a x) := by
          unfold quadTangent
          ring
        _ = 0 := by rw [ht, hs, sub_self]
    have hcoef : 2 * x ≠ 0 := mul_ne_zero (by norm_num) hx
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hcoef)
  · rintro rfl
    exact hs
```

**N1-NT-06 · Flat tangent.** Setting $`x=0` gives the constant function $`T_{a,0}(t)=-a`. **N1-NT-07 · Boundary cases.** Its value is zero at a given $`t` exactly when $`a=0`. For a positive target the tangent has no axis crossing at zero. For target zero every $`t` lies on the horizontal tangent and on the axis. This shows why tangency alone does not guarantee a unique Newton update.

**Lean 4 · N1-NT-06**

```
theorem tangent_at_zero (a t : ℝ) : quadTangent a 0 t = -a := by
  simp [quadTangent]
```

**Lean 4 · N1-NT-07**

```
theorem tangent_at_zero_zero_iff (a t : ℝ) : quadTangent a 0 t = 0 ↔ a = 0 := by
  rw [tangent_at_zero, neg_eq_zero]
```

## Where the error goes

**N1-NT-08 · Exact error.** Write $`a=r^2`, with $`r>0`. For $`x\ne0`, subtract $`r` from the average and put all three terms over the common denominator $`2x`. The numerator is $`x^2+r^2-2xr=(x-r)^2`. Hence
$$`N_{r^2}(x)-r=\frac{(x-r)^2}{2x}.`
**N1-NT-09 · First upper estimate.** When $`x>0`, the denominator is positive and the square is nonnegative. It follows that $`N_{r^2}(x)\ge r`, even if the input is below the root.

**Lean 4 · N1-NT-08**

```
theorem error_identity (r x : ℝ) (hx : x ≠ 0) :
    step (r ^ 2) x - r = (x - r) ^ 2 / (2 * x) := by
  unfold step
  field_simp [hx]
  ring
```

**Lean 4 · N1-NT-09**

```
theorem step_above_root (r x : ℝ) (hx : 0 < x) :
    r ≤ step (r ^ 2) x := by
  apply sub_nonneg.mp
  rw [error_identity r x (ne_of_gt hx)]
  exact div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) hx.le)
```

**N1-NT-10 · The upper error at least halves.** If $`x\ge r>0`, set $`e=x-r`. Then $`0\le e\le x`, hence $`e^2\le xe` by multiplication by $`e`. Dividing by $`2x>0` gives $`N_{r^2}(x)-r\le e/2`. This estimate uses the unknown root. The [next lesson](MathBooks/Studies/CalculusProofCompanion/index.html#Guaranteed-accuracy-from-two-Newton-endpoints) derives an analogous bound from two endpoints that the reader can compute.

**Lean 4 · N1-NT-10**

```
theorem step_halves_upper_error (r x : ℝ) (hr : 0 < r) (hrx : r ≤ x) :
    step (r ^ 2) x - r ≤ (x - r) / 2 := by
  have hx : 0 < x := lt_of_lt_of_le hr hrx
  rw [error_identity r x (ne_of_gt hx)]
  apply (div_le_iff₀ (show 0 < 2 * x by linarith)).2
  have h := mul_nonneg (sub_nonneg.mpr hrx) hr.le
  nlinarith only [h]
```

**N1-NT-11 · Negative fixed point.** At target $`4` and input $`-2`, the numerator of the average is $`-2+4/(-2)=-4`, giving $`N_4(-2)=-2`. This input is nonzero and the tangent crossing exists, but it stays at the negative root. The positivity condition is essential for N1-NT-09.

**Lean 4 · N1-NT-11**

```
theorem negative_fixed_point : step 4 (-2) = -2 := by
  norm_num [step]
```

## Problems

**N1-NT-E1 · ★ Fixed point.** With $`r>0`, show that a step leaves the positive root of target $`r^2` fixed. See [Solution E1](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-E1-12).

- Hint 1. Use the error formula at $`x=r`.
- Hint 2. Evaluate the square in the numerator.

**N1-NT-E2 · ★★ Two steps for $`\sqrt{2}`.** Starting at $`3/2`, compute two steps and prove the second is an upper estimate less than $`1/1000` above the positive root. See [Solution E2](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-E2-12).

- Hint 1. The first average combines $`3/2` and $`4/3`.
- Hint 2. After the second step, compute the difference of the squares and factor it.

## Solutions

### Solution E1

For [N1-NT-E1](MathBooks/Studies/CalculusProofCompanion/index.html#Problems-3), the error identity gives $`N_{r^2}(r)-r=0/(2r)=0`. The denominator is positive because $`r>0`. Thus $`N_{r^2}(r)=r`.

**Lean 4 · N1-NT-E1**

```
theorem positive_fixed_point (r : ℝ) (hr : 0 < r) : step (r ^ 2) r = r := by
  apply sub_eq_zero.mp
  rw [error_identity r r (ne_of_gt hr)]
  simp
```

### Solution E2

For [N1-NT-E2](MathBooks/Studies/CalculusProofCompanion/index.html#Problems-3), the first step is the average of $`3/2` and $`4/3`, giving $`17/12`. The second step is the average of $`17/12` and $`24/17`. Their sum has numerator $`17^2+2\cdot12^2=577` over $`12\cdot17=204`, so the average is $`y=577/408`. These are the intermediate and final values registered in the formal solution.

For $`r>0` with $`r^2=2`, we have $`y^2-r^2=(577^2-2\cdot408^2)/408^2=1/166464>0`. Write the left side as $`(y-r)(y+r)`. Because $`y>1` and $`r>0`, the sum $`y+r` is greater than one. Dividing by it gives $`0<y-r<1/166464<1/1000`, as required.

com/AItoBit/math-books/blob/main/MathBooks/Studies/CalculusNewton.lean).

**Lean 4 · N1-NT-E2**

```
theorem two_steps_first : step 2 (3 / 2) = 17 / 12 := by
  norm_num [step]
```

```
theorem two_steps : step 2 (step 2 (3 / 2)) = 577 / 408 := by
  rw [two_steps_first]
  norm_num [step]
```

```
theorem two_steps_certificate (r : ℝ) (hr : 0 < r) (hs : r ^ 2 = 2) :
    r < step 2 (step 2 (3 / 2)) ∧ step 2 (step 2 (3 / 2)) - r < 1 / 1000 := by
  rw [two_steps]
  have hsquare : ((577 / 408 : ℝ) - r) * (577 / 408 + r) = 1 / 166464 := by
    nlinarith only [hs]
  have hsum : (1 : ℝ) < 577 / 408 + r := by linarith
  have hpos : (0 : ℝ) < (577 / 408 - r) * (577 / 408 + r) := by
    rw [hsquare]
    norm_num
  have hdiff : 0 < (577 / 408 : ℝ) - r :=
    (lt_of_not_ge (fun h => (not_lt_of_ge
      (mul_nonpos_of_nonpos_of_nonneg h (by linarith))) hpos))
  have hsmall := mul_pos hdiff (sub_pos.mpr hsum)
  constructor
  · exact sub_pos.mp hdiff
  · nlinarith only [hsquare, hsmall]
```
-/

/-!
# Guaranteed accuracy from two Newton endpoints

How can a calculator prove it is finished when it does not know the root it is approximating? In the [previous lesson](MathBooks/Studies/CalculusProofCompanion/index.html#A-tangent-step-with-an-exact-error) we measured a Newton step against the unknown root. Here both endpoints can be computed without knowing it. The distance between them gives an error certificate.

**Prerequisites.** Positive division, the tangent-step identity from the previous lesson, and induction on the natural numbers. Fix a positive target $`a` and its positive square root $`r`, so $`r^2=a`. An *upper estimate* $`u` satisfies $`u\ge r`; in particular $`u>0`. In the algorithm $`r` occurs only in the proof. The input supplies $`a` and a positive starting value.

**Objectives.** Construct a bracket, prove that repeated steps nest the brackets, derive a finite error budget, and return a midpoint with a certified absolute error.

## Construct the missing endpoint

**N1-NE-01 · Lower endpoint.** Define $`L_a(u)=a/u` for $`u>0`. The definition is totalized in Lean, as is ordinary division on reals in Mathlib. Every interval argument below uses a positive divisor.

**Lean 4 · N1-NE-01**

```
noncomputable def lower (a u : ℝ) : ℝ := a / u
```

**N1-NE-02 · Why it is a lower estimate.** If $`r\le u`, multiply by $`r>0` to obtain $`r^2\le ru`, then divide by $`u>0` to get $`L_a(u)\le r`. Thus a single positive upper endpoint yields a lower endpoint through one division. The two endpoints now enclose $`r`.

**Lean 4 · N1-NE-02**

```
theorem lower_le_root (r u : ℝ) (hr : 0 < r) (hru : r ≤ u) :
    lower (r ^ 2) u ≤ r := by
  have hu := lt_of_lt_of_le hr hru
  unfold lower
  apply (div_le_iff₀ hu).2
  calc
    r ^ 2 = r * r := by ring
    _ ≤ r * u := mul_le_mul_of_nonneg_left hru hr.le
```

**N1-NE-03 · Where the new upper endpoint lies.** Put $`v=N_a(u)`. The previous lesson's square-over-positive-denominator identity gives $`r\le v`. The definition of the step gives $`v=(u+L_a(u))/2`, and $`L_a(u)\le r\le u` gives $`v\le u`. Therefore the midpoint of the old interval is itself an upper estimate. The key distinction is between the midpoint used as a *Newton update* and a midpoint returned as a final answer with a known absolute error.

**Lean 4 · N1-NE-03**

```
theorem upper_step (r u : ℝ) (hr : 0 < r) (hru : r ≤ u) :
    r ≤ step (r ^ 2) u ∧ step (r ^ 2) u ≤ u := by
  have hu := lt_of_lt_of_le hr hru
  have hl := (lower_le_root r u hr hru).trans hru
  change r ^ 2 / u ≤ u at hl
  refine ⟨step_above_root r u hu, ?_⟩
  unfold step
  linarith only [hl]
```

**N1-NE-04 · Why the lower endpoint rises.** For $`a\ge0` and $`0<v\le u`, multiply $`v\le u` by the nonnegative number $`a/u`. This gives $`(a/u)v\le(a/u)u=a`. Divide by $`v>0` to get $`L_a(u)\le L_a(v)`.

**Lean 4 · N1-NE-04**

```
theorem lower_mono_as_upper_decreases (a v u : ℝ) (ha : 0 ≤ a)
    (hv : 0 < v) (hvu : v ≤ u) :
    lower a u ≤ lower a v := by
  have hu := lt_of_lt_of_le hv hvu
  unfold lower
  apply (le_div_iff₀ hv).2
  calc
    a / u * v ≤ a / u * u :=
      mul_le_mul_of_nonneg_left hvu (div_nonneg ha hu.le)
    _ = a := by field_simp [ne_of_gt hu]
```

**N1-NE-05 · Nested interval theorem.** When $`r\le u`, the previous two results give $`0<v\le u`, since $`v\ge r>0`. Apply the reciprocal comparison to $`v,u`, and the lower-estimate proof to $`v`. The combined inequalities are
$$`L_a(u)\le L_a(v)\le r\le v\le u .`
This certifies containment of the new interval in the old one. Figure N1-NE-F1 shows the order schematically. Adjacent labels can coincide.

**Lean 4 · N1-NE-05**

```
theorem bracket_step (r u : ℝ) (hr : 0 < r) (hru : r ≤ u) :
    lower (r ^ 2) u ≤ lower (r ^ 2) (step (r ^ 2) u) ∧
    lower (r ^ 2) (step (r ^ 2) u) ≤ r ∧
    r ≤ step (r ^ 2) u ∧ step (r ^ 2) u ≤ u := by
  obtain ⟨hrv, hvu⟩ := upper_step r u hr hru
  exact ⟨lower_mono_as_upper_decreases (r ^ 2) _ _ (sq_nonneg r)
    (lt_of_lt_of_le hr hrv) hvu, lower_le_root r _ hr hrv, hrv, hvu⟩
```

![Schematic order on a line from left to right: the old lower endpoint, the new lower endpoint, the root, the new upper endpoint, and the old upper endpoint.](../../library/04-undergraduate/analysis/N1/draft/figures/newton-enclosures.svg)

**Figure N1-NE-F1.** The new interval lies inside the old one. The diagram encodes order, and its horizontal spacing has no numerical meaning.

## Budget the error without knowing the root

**N1-NE-06 · One-step width bound.** The new lower endpoint moves right, so
$$`v-L_a(v)\le v-L_a(u) =\frac{u+L_a(u)}2-L_a(u) =\frac{u-L_a(u)}2.`
Only the movement of the lower endpoint and the midpoint formula enter this calculation. A reader who proves only that the upper error decreases has yet to obtain a computable stopping criterion.

**Lean 4 · N1-NE-06**

```
theorem width_halves (r u : ℝ) (hr : 0 < r) (hru : r ≤ u) :
    step (r ^ 2) u - lower (r ^ 2) (step (r ^ 2) u) ≤
      (u - lower (r ^ 2) u) / 2 := by
  have hl := (bracket_step r u hr hru).1
  calc
    step (r ^ 2) u - lower (r ^ 2) (step (r ^ 2) u) ≤
        step (r ^ 2) u - lower (r ^ 2) u := sub_le_sub_left hl _
    _ = (u - lower (r ^ 2) u) / 2 := by unfold step lower; ring
```

**N1-NE-07 · Repeated updates.** For $`u_0=u`, define $`u_{n+1}=N_a(u_n)` for natural numbers $`n`, with lower endpoint $`L_a(u_n)` at stage $`n`. Here and below $`u_0\ge r`.

**Lean 4 · N1-NE-07**

```
noncomputable def iterates (a u : ℝ) : ℕ → ℝ
  | 0 => u
  | n + 1 => step a (iterates a u n)
```

**N1-NE-08 · The enclosure survives iteration.** At stage zero the lower-estimate lemma and the initial upper bound give $`L_a(u_0)\le r\le u_0`. If the stage-$`n` upper endpoint bounds $`r`, N1-NE-05 supplies both inequalities at stage $`n+1`. This proves $`L_a(u_n)\le r\le u_n` by induction and ensures that every denominator $`u_n` is positive.

**Lean 4 · N1-NE-08**

```
theorem iterates_enclose (r u : ℝ) (hr : 0 < r) (hru : r ≤ u) (n : ℕ) :
    lower (r ^ 2) (iterates (r ^ 2) u n) ≤ r ∧
      r ≤ iterates (r ^ 2) u n := by
  induction n with
  | zero => exact ⟨lower_le_root r u hr hru, hru⟩
  | succ n ih =>
      have h := (bracket_step r (iterates (r ^ 2) u n) hr ih.2).2
      exact ⟨h.1, h.2.1⟩
```

**N1-NE-09 · Finite budget.** At every stage,
$$`u_n-L_a(u_n)\le (1/2)^n\bigl(u_0-L_a(u_0)\bigr).`
At $`n=0` both sides are the same. In the induction step the new width is at most half the preceding width by N1-NE-06. Dividing the induction hypothesis by two preserves its direction and changes the factor $`(1/2)^n` to $`(1/2)^{n+1}`. The Lean proof uses separate declarations for the invariant and the width so the hypothesis needed by each step stays visible.

**Lean 4 · N1-NE-09**

```
theorem iterates_width (r u : ℝ) (hr : 0 < r) (hru : r ≤ u) (n : ℕ) :
    iterates (r ^ 2) u n - lower (r ^ 2) (iterates (r ^ 2) u n) ≤
      (1 / 2 : ℝ) ^ n * (u - lower (r ^ 2) u) := by
  induction n with
  | zero => simp [iterates]
  | succ n ih =>
      let v := iterates (r ^ 2) u n
      have hrv : r ≤ v := (iterates_enclose r u hr hru n).2
      change step (r ^ 2) v - lower (r ^ 2) (step (r ^ 2) v) ≤
        (1 / 2 : ℝ) ^ (n + 1) * (u - lower (r ^ 2) u)
      calc
        _ ≤ (v - lower (r ^ 2) v) / 2 := width_halves r v hr hrv
        _ ≤ ((1 / 2 : ℝ) ^ n * (u - lower (r ^ 2) u)) / 2 :=
          div_le_div_of_nonneg_right ih (by norm_num)
        _ = _ := by rw [pow_succ]; ring
```

**N1-NE-10 · The midpoint certificate.** If $`l\le r\le u` and $`m=(l+u)/2`, then $`|m-r|\le(u-l)/2`. Indeed, $`r\le u` gives $`m-r\ge m-u=-(u-l)/2`, and $`l\le r` gives $`m-r\le m-l=(u-l)/2`. These inequalities are the two sides of the absolute-value bound.

**Lean 4 · N1-NE-10**

```
theorem midpoint_error (l r u : ℝ) (hl : l ≤ r) (hu : r ≤ u) :
    |(l + u) / 2 - r| ≤ (u - l) / 2 := by
  apply abs_le.mpr
  constructor
  · linarith only [hu]
  · linarith only [hl]
```

**N1-NE-11 · Stopping test.** Given a tolerance $`\tau>0`, test $`u-l\le2\tau` using only the computed endpoints. When the test succeeds, N1-NE-10 and division of the test inequality by two give $`|m-r|\le\tau`. For a planned iteration budget, N1-NE-09 supplies a sufficient bound on the width before the iteration runs. The proof here concerns exact arithmetic. A floating-point implementation needs independently justified bounds for the rounded endpoints.

**Lean 4 · N1-NE-11**

```
theorem stop_with_midpoint (l r u tolerance : ℝ) (hl : l ≤ r) (hu : r ≤ u)
    (hwidth : u - l ≤ 2 * tolerance) :
    |(l + u) / 2 - r| ≤ tolerance := by
  calc
    _ ≤ (u - l) / 2 := midpoint_error l r u hl hu
    _ ≤ tolerance := by linarith only [hwidth]
```

## Worked example and exercises

**N1-NE-12 · Worked example.** For the target $`7`, begin at $`x=3`. The one-step upper-bound lemma applies to any positive input, so it suffices to compute $`N_7(3)=(3+7/3)/2=8/3`. Then $`L_7(8/3)=7/(8/3)=21/8`. The lower-estimate proof gives $`21/8\le\sqrt7\le8/3`. These rational endpoints are useful even when we decline to round the answer to decimals.

**Lean 4 · N1-NE-12**

```
theorem seven_first_bracket (r : ℝ) (hr : 0 < r) (hs : r ^ 2 = 7) :
    step 7 3 = 8 / 3 ∧ lower 7 (8 / 3) = 21 / 8 ∧
    (21 / 8 : ℝ) ≤ r ∧ r ≤ 8 / 3 := by
  have hu := step_above_root r 3 (by norm_num)
  rw [hs] at hu
  have hstep : step 7 3 = 8 / 3 := by norm_num [step]
  rw [hstep] at hu
  have hl := lower_le_root r (8 / 3) hr hu
  rw [hs] at hl
  have hv : lower 7 (8 / 3) = 21 / 8 := by norm_num [lower]
  rw [hv] at hl
  exact ⟨hstep, hv, hl, hu⟩
```

### Problems

**N1-NE-E1 · ★ Exact input.** Suppose the first upper endpoint equals $`r`. Find both endpoints after one step. See [Solution E1](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-E1-13).

- Hint 1. Substitute $`u=r` into the reciprocal endpoint.
- Hint 2. Use $`r>0` to cancel a factor of $`r`, then use the fixed-point result.

**N1-NE-E2 · ★★ Start below the root.** Assume $`0<x<r`. Prove that $`N_a(x)>r`. See [Solution E2](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-E2-13).

- Hint 1. Use the exact error identity from the previous lesson.
- Hint 2. The numerator is a square of a nonzero number. Check the denominator separately.

**N1-NE-E3 · ★★★ Choose an output for $`\sqrt7`.** Continue the worked example for one step. Give a rational midpoint with absolute error strictly less than $`1/10000`, using no decimal approximations to the root. See [Solution E3](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-E3-6).

- Hint 1. Average $`8/3` and $`21/8` first, then divide $`7` by the resulting upper endpoint.
- Hint 2. Use a common denominator for the width. Compare half that width with $`1/10000` by cross-multiplication.

### Solutions

#### Solution E1

For [N1-NE-E1](MathBooks/Studies/CalculusProofCompanion/index.html#Problems-4), $`L_a(r)=r^2/r=r` because $`r>0`. The fixed-point property gives $`N_a(r)=r`; hence the newly paired lower endpoint is again $`L_a(r)=r`. Both endpoints coincide. This is the zero-width boundary case.

**Lean 4 · N1-NE-E1**

```
theorem bracket_at_root (r : ℝ) (hr : 0 < r) :
    lower (r ^ 2) r = r ∧ step (r ^ 2) r = r := by
  refine ⟨?_, positive_fixed_point r hr⟩
  unfold lower
  field_simp [ne_of_gt hr]
```

#### Solution E2

For [N1-NE-E2](MathBooks/Studies/CalculusProofCompanion/index.html#Problems-4), $`x-r<0`, so its square is strictly positive. The denominator $`2x` is strictly positive because $`x>0`. The exact identity gives $`N_a(x)-r=(x-r)^2/(2x)>0`. Thus the first step from a positive underestimate produces a strict upper estimate and supplies a valid starting point for the interval construction.

**Lean 4 · N1-NE-E2**

```
theorem first_step_from_below (r x : ℝ) (hx : 0 < x)
    (hxr : x < r) : r < step (r ^ 2) x := by
  have hdiff : x - r ≠ 0 := sub_ne_zero.mpr (ne_of_lt hxr)
  have he : 0 < step (r ^ 2) x - r := by
    rw [error_identity r x (ne_of_gt hx)]
    have hsquare : 0 < (x - r) ^ 2 := by
      rcases lt_or_gt_of_ne hdiff with hneg | hpos
      · have hprod := mul_pos_of_neg_of_neg hneg hneg
        simpa only [pow_two] using hprod
      · exact pow_pos hpos 2
    exact div_pos hsquare (mul_pos (by norm_num) hx)
  exact sub_pos.mp he
```

#### Solution E3

For [N1-NE-E3](MathBooks/Studies/CalculusProofCompanion/index.html#Problems-4), the next upper endpoint is $`(8/3+21/8)/2=127/48`, and its reciprocal lower endpoint is $`7/(127/48)=336/127`. The nested interval theorem encloses $`r` between them. The width is
$$`\frac{127}{48}-\frac{336}{127} =\frac{127^2-48\cdot336}{48\cdot127} =\frac{1}{6096}.`
Return $`m=(336/127+127/48)/2`. Its error is at most $`1/12192<1/10000` by the midpoint certificate. The strict comparison follows by cross-multiplying the positive denominators. A comparison of consecutive upper iterates alone would omit the step that turns the numbers into a bound on the unknown root.

com/AItoBit/math-books/blob/main/MathBooks/Studies/CalculusNewton.lean). It is also the extraction map for the inline listings when the companion is assembled.

**Lean 4 · N1-NE-E3**

```
theorem seven_two_step_stop (r : ℝ) (hr : 0 < r) (hs : r ^ 2 = 7) :
    step 7 (8 / 3) = 127 / 48 ∧ lower 7 (127 / 48) = 336 / 127 ∧
    |((336 / 127 + 127 / 48) / 2 : ℝ) - r| < 1 / 10000 := by
  have hu := (seven_first_bracket r hr hs).2.2.2
  have h := bracket_step r (8 / 3) hr hu
  rw [hs] at h
  have hv : step 7 (8 / 3) = 127 / 48 := by norm_num [step]
  rw [hv] at h
  have hl : lower 7 (127 / 48) = 336 / 127 := by norm_num [lower]
  rw [hl] at h
  refine ⟨hv, hl, lt_of_le_of_lt (midpoint_error _ r _ h.2.1 h.2.2.1) ?_⟩
  norm_num
```
-/

/-!
# Quadratic width and relative accuracy

A bracket of width $`10^{-3}` is narrow on a metre scale and wide on a micrometre scale. This lesson develops two ways to decide what an interval means for an answer. One predicts the width of the **next** interval from the current computations. The other turns the width of the **current** interval into an error bound measured as a fraction of the root.

**Prerequisites and objectives.** Use the [tangent update](MathBooks/Studies/CalculusProofCompanion/index.html#A-tangent-step-with-an-exact-error) and [bracket construction](MathBooks/Studies/CalculusProofCompanion/index.html#Guaranteed-accuracy-from-two-Newton-endpoints). Given a positive target $`a=r^2`, a positive root $`r`, and an upper estimate $`u\ge r`, set $`l=L_a(u)=a/u` and $`v=N_a(u)=(u+l)/2`. The new lower endpoint is $`l'=L_a(v)`. By N1-NE-05, $`l\le l'\le r\le v\le u`. The endpoints in Figure N1-NE-F1 of the previous lesson have this order. The goals are to derive the next width from the arithmetic mean, choose an error tolerance relative to $`r`, and verify that the tolerance test is independent of the unit of measurement.

## The width contracts quadratically

**N1-NC-01 · Exact width identity.** For $`a\ge0` and $`u>0`, define $`l=a/u` and $`v=(u+l)/2` as above. Then
$$`v-\frac{a}{v}=\frac{(u-l)^2}{4v}.`
The identity holds even when the input $`u` is below the positive root. It describes the width of the bracket formed from $`v`, which is already an upper estimate by N1-NT-09 for a positive target.

*Proof.* Because $`u>0` and $`a\ge0`, we have $`l\ge0` and hence $`v>0`. The old pair satisfies $`ul=a`. Completing the square gives
$$`v^2-a=\left(\frac{u+l}{2}\right)^2-ul =\frac{u^2+2ul+l^2-4ul}{4}=\frac{(u-l)^2}{4}.`
Since $`v>0`, dividing by $`v` gives the claimed equality. In Lean, the intermediate equality for $`v^2-a` separates the square completion from the division. For an upper estimate, the numerator uses the old bracket width and the left side is the new width.

**Lean 4 · N1-NC-01**

```
theorem enclosure_width_exact (a u : ℝ) (ha : 0 ≤ a) (hu : 0 < u) :
    step a u - lower a (step a u) = (u - lower a u) ^ 2 / (4 * step a u) := by
  let v := step a u
  have hv : 0 < v := by
    exact div_pos (add_pos_of_pos_of_nonneg hu (div_nonneg ha hu.le)) (by norm_num)
  have hul : u * lower a u = a := by
    unfold lower
    field_simp [ne_of_gt hu]
  have hvform : v = (u + lower a u) / 2 := rfl
  have hsquare : v ^ 2 - a = (u - lower a u) ^ 2 / 4 := by
    calc
      _ = ((u + lower a u) / 2) ^ 2 - u * lower a u := by rw [hul, hvform]
      _ = _ := by ring
  change v - a / v = (u - lower a u) ^ 2 / (4 * v)
  calc
    _ = (v ^ 2 - a) / v := by field_simp [ne_of_gt hv]
    _ = _ := by rw [hsquare]; field_simp [ne_of_gt hv]
```

**N1-NC-02 · A bound before computing the next update.** For $`r>0` and $`u\ge r`,
$$`v-l'\le \frac{(u-l)^2}{4l}.`
*Proof.* Now $`l=r^2/u>0`. The nested bracket gives $`l\le r\le v`. Since $`(u-l)^2\ge0`, replacing its positive denominator $`4v` by the smaller positive number $`4l` gives a weakly larger fraction. Apply N1-NC-01. The cross multiplication in Lean uses positivity of both denominators. The inequality is useful when the old width is small compared with the lower endpoint. The halving bound N1-NE-06 also applies and requires no assessment of that ratio.

**Lean 4 · N1-NC-02**

```
theorem enclosure_width_budget (r u : ℝ) (hr : 0 < r) (hru : r ≤ u) :
    step (r ^ 2) u - lower (r ^ 2) (step (r ^ 2) u) ≤
      (u - lower (r ^ 2) u) ^ 2 / (4 * lower (r ^ 2) u) := by
  have hu := lt_of_lt_of_le hr hru
  have hl : 0 < lower (r ^ 2) u := div_pos (pow_pos hr _) hu
  have hrv := (upper_step r u hr hru).1
  have hv := lt_of_lt_of_le hr hrv
  have hlv := (lower_le_root r u hr hru).trans hrv
  have hfour : (0 : ℝ) < 4 := by norm_num
  rw [enclosure_width_exact _ _ (sq_nonneg r) hu]
  apply (div_le_div_iff₀ (mul_pos hfour hv) (mul_pos hfour hl)).2
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hlv hfour.le) (sq_nonneg _)
```

**N1-NC-03 · Worked example.** For target $`10`, take $`u=4`. The width identity takes any positive input, so it applies to this choice. The lower endpoint is $`10/4=5/2` and $`v=(4+5/2)/2=13/4`. The old width is $`3/2`. By the exact identity, the new width is $`(3/2)^2/(4\cdot13/4)=9/52`. Direct subtraction gives $`13/4-40/13=(169-160)/52`, the same width. This calculation certifies the size of the interval without a decimal approximation to the root.

**Lean 4 · N1-NC-03**

```
theorem ten_next_width :
    lower 10 4 = 5 / 2 ∧ step 10 4 = 13 / 4 ∧
      step 10 4 - lower 10 (step 10 4) = 9 / 52 := by
  have hl : lower 10 4 = 5 / 2 := by norm_num [lower]
  have hv : step 10 4 = 13 / 4 := by norm_num [step]
  refine ⟨hl, hv, ?_⟩
  rw [enclosure_width_exact 10 4 (by norm_num) (by norm_num), hl, hv]
  norm_num
```

```
theorem ten_next_width_direct :
    lower 10 (13 / 4) = 40 / 13 ∧ (13 / 4 : ℝ) - 40 / 13 = 9 / 52 := by
  norm_num [lower]
```

## Decide accuracy relative to the root

If $`0<l\le r\le u` and $`m=(l+u)/2`, the **relative error** of $`m` is $`|m-r|/r`. The denominator is the exact root, so a stopping test needs a computable upper bound for this ratio.

**N1-NC-04 · Relative midpoint error.** Under the stated hypotheses,
$$`\frac{|m-r|}{r}\le \frac{u-l}{2l}.`
*Proof.* The midpoint certificate N1-NE-10 gives $`|m-r|\le(u-l)/2`. Divide by $`r>0`. Then use $`0<l\le r` and nonnegativity of $`(u-l)/2` to replace $`r` in the denominator by $`l`. These two inequality steps correspond to the first two lines of the Lean calculation. This argument needs a positive lower endpoint even though the absolute certificate only needs ordering.

**Lean 4 · N1-NC-04**

```
theorem midpoint_relative_error (l r u : ℝ) (hl : 0 < l) (hlr : l ≤ r) (hru : r ≤ u) :
    |(l + u) / 2 - r| / r ≤ (u - l) / (2 * l) := by
  have hr := lt_of_lt_of_le hl hlr
  have hw : 0 ≤ (u - l) / 2 := by linarith only [hlr, hru]
  calc
    _ ≤ ((u - l) / 2) / r :=
      div_le_div_of_nonneg_right (midpoint_error l r u hlr hru) hr.le
    _ ≤ ((u - l) / 2) / l := by
      apply (div_le_div_iff₀ hr hl).2
      exact mul_le_mul_of_nonneg_left hlr hw
    _ = _ := by field_simp [ne_of_gt hl]
```

**N1-NC-05 · Relative stopping rule.** For a tolerance $`\tau\ge0`, test $`u-l\le 2l\tau`. If the test succeeds, the returned midpoint has relative error at most $`\tau`. Indeed, divide the test inequality by $`2l>0` and apply N1-NC-04. The check is valid in exact arithmetic. A floating-point implementation would first have to justify that its stored endpoints enclose the root.

**Lean 4 · N1-NC-05**

```
theorem stop_with_relative_midpoint (l r u tolerance : ℝ) (hl : 0 < l)
    (hlr : l ≤ r) (hru : r ≤ u) (hwidth : u - l ≤ 2 * l * tolerance) :
    |(l + u) / 2 - r| / r ≤ tolerance := by
  have htwo : 0 < 2 * l := mul_pos (by norm_num) hl
  exact (midpoint_relative_error l r u hl hlr hru).trans
    ((div_le_iff₀ htwo).2 (hwidth.trans_eq (mul_comm (2 * l) tolerance)))
```

**N1-NC-06 · Why an absolute test cannot certify the same numerical relative tolerance.** Take $`l=1/10`, $`r=1/5`, and $`u=3/5`. These are positive and in order. The half-width is $`1/4`, so the absolute certificate passes for tolerance $`1/4`. The midpoint is $`7/20`, so the absolute error is $`3/20` and the relative error is $`(3/20)/(1/5)=3/4>1/4`. This counterexample uses a genuine enclosure. It applies to the general midpoint rule and does not require the interval to come from Newton updates.

**Lean 4 · N1-NC-06**

```
theorem absolute_width_relative_counterexample :
    (0 : ℝ) < 1 / 10 ∧ (1 / 10 : ℝ) ≤ 1 / 5 ∧ (1 / 5 : ℝ) ≤ 3 / 5 ∧
      ((3 / 5 : ℝ) - 1 / 10) / 2 ≤ 1 / 4 ∧
      1 / 4 < |((1 / 10 + 3 / 5) / 2 : ℝ) - 1 / 5| / (1 / 5) := by
  norm_num
```

## Problems

**N1-NC-E1 · ★ Collapsed interval.** For $`l=r=u>0`, calculate the relative error of the midpoint. This checks the case of zero width. See [Solution E1](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-E1-14).

- Hint 1. Substitute $`r` for both endpoints in the midpoint.
- Hint 2. Keep the positive denominator when dividing the final error.

**N1-NC-E2 · ★★ Change units.** Let $`c>0` and $`l>0`. Prove that the certificate $`(u-l)/(2l)` is unchanged when the endpoints are replaced by $`cl,cu`. See [Solution E2](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-E2-14).

- Hint 1. Factor the common scale out of the new width.
- Hint 2. Justify cancellation by checking $`c\ne0` and $`l\ne0`.

**N1-NC-E3 · ★★★ Certify a fraction of the target length.** Use the two-step bracket from N1-NE-E3 to show that its midpoint has relative error below $`1/30000` for $`\sqrt7`. See [Solution E3](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-E3-7).

- Hint 1. The exact lower endpoint $`336/127` is positive, which is needed for N1-NC-04.
- Hint 2. Divide the previously computed width $`1/6096` by twice that lower endpoint. Cancel the common factor $`127` before comparing fractions.

## Solutions

### Solution E1

For [N1-NC-E1](MathBooks/Studies/CalculusProofCompanion/index.html#Problems-5), the midpoint is $`(r+r)/2=r`. The relative error is $`|r-r|/r=0/r=0`. No limiting argument is needed.

**Lean 4 · N1-NC-E1**

```
theorem zero_width_relative_error (r : ℝ) (_hr : 0 < r) :
    |(r + r) / 2 - r| / r = 0 := by
  have hm : (r + r) / 2 = r := by ring
  rw [hm, sub_self, abs_zero, zero_div]
```

### Solution E2

For [N1-NC-E2](MathBooks/Studies/CalculusProofCompanion/index.html#Problems-5), the new numerator is $`cu-cl=c(u-l)` and the new denominator is $`2cl=c(2l)`. Both $`c` and $`2l` are nonzero. After cancellation the ratio is exactly $`(u-l)/(2l)`. The numerical certificate therefore compares lengths in the same units even if the endpoints themselves change.

**Lean 4 · N1-NC-E2**

```
theorem relative_budget_scale (c l u : ℝ) (hc : 0 < c) (hl : 0 < l) :
    (c * u - c * l) / (2 * (c * l)) = (u - l) / (2 * l) := by
  field_simp [ne_of_gt hc, ne_of_gt hl]
```

### Solution E3

For [N1-NC-E3](MathBooks/Studies/CalculusProofCompanion/index.html#Problems-5), start with N1-NE-12 and apply the nesting theorem once. The endpoint calculations in N1-NE-E3 give $`l=336/127` and $`u=127/48`, with $`u-l=1/6096`. The ordered bracket and $`l>0` justify the application of N1-NC-04. Its bound is
$$`\frac{1/6096}{2(336/127)} =\frac{1}{48\cdot672} =\frac{1}{32256} <\frac{1}{30000}.`
The cancellation uses $`6096=48\cdot127`, and the last comparison reverses the positive denominators. The bound also explains why the earlier absolute stopping test and the new relative test have different conclusions for the same rational midpoint.

com/AItoBit/math-books/blob/main/MathBooks/Studies/CalculusNewton.lean). For the next section, compare how long a halving budget and a quadratic budget take to guarantee the same tolerance.

**Lean 4 · N1-NC-E3**

```
theorem seven_two_step_relative (r : ℝ) (hr : 0 < r) (hs : r ^ 2 = 7) :
    |((336 / 127 + 127 / 48) / 2 : ℝ) - r| / r < 1 / 30000 := by
  have hu := (seven_first_bracket r hr hs).2.2.2
  have h := bracket_step r (8 / 3) hr hu
  rw [hs] at h
  obtain ⟨hv, hl, _⟩ := seven_two_step_stop r hr hs
  rw [hv, hl] at h
  calc
    _ ≤ ((127 / 48 - 336 / 127) / (2 * (336 / 127)) : ℝ) :=
      midpoint_relative_error _ r _ (by norm_num) h.2.1 h.2.2.1
    _ < _ := by norm_num
```
-/

/-!
# When a Newton computation is guaranteed to stop

A stopping test can tell us that a computed answer is accurate. A termination proof tells us that the test will eventually succeed. We now prove termination for both the absolute and relative midpoint tests, using only the widths and endpoint estimates developed in the preceding lessons.

**Prerequisites.** Positive division, induction, the Archimedean property of the real numbers, and [the enclosure](MathBooks/Studies/CalculusProofCompanion/index.html#Guaranteed-accuracy-from-two-Newton-endpoints) and [relative accuracy](MathBooks/Studies/CalculusProofCompanion/index.html#Quadratic-width-and-relative-accuracy) lessons. Fix $`r>0`, $`a=r^2`, and an initial upper estimate $`u_0\ge r`. Use N1-NE-07 for $`u_n`, N1-NE-01 for $`l_n=L_a(u_n)`, and let $`w_n=u_n-l_n` denote their difference. These widths are nonnegative by N1-NE-08. A positive starting value below the root can be converted to an upper estimate by a single Newton step (N1-NT-09), before indexing this lesson's brackets. The [nested-endpoints diagram](MathBooks/Studies/CalculusProofCompanion/index.html#Guaranteed-accuracy-from-two-Newton-endpoints) shows the ordering behind the proof.

**Objectives.** Find an advance bound on the number of updates, derive simultaneous absolute and relative stopping guarantees, and explain when the quadratic estimate improves the global halving estimate. The termination argument uses exact real arithmetic. It provides the mathematical test that a finite-precision implementation would have to certify with its own rounding analysis.

## From halving to a finite budget

**N1-NS-01 · A dyadic comparison.** For each natural number $`n`,
$$`2^{-n}(n+1)\le1,\qquad 2^{-n}=(1/2)^n.`
At $`n=0` the product is $`1`. Suppose it is at most $`1` at $`n`. Because $`n\ge0`, $`(n+2)/2\le n+1`. Multiply by the positive number $`2^{-n}` and use the induction hypothesis to obtain $`2^{-(n+1)}(n+2)\le2^{-n}(n+1)\le1`. The Lean induction follows the same comparison of successive products. $`\square`

**Lean 4 · N1-NS-01**

```
theorem dyadic_linear_budget (n : ℕ) :
    (1 / 2 : ℝ) ^ n * ((n : ℝ) + 1) ≤ 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hfactor : ((n : ℝ) + 1 + 1) / 2 ≤ (n : ℝ) + 1 := by
        linarith only [hn]
      rw [Nat.cast_succ, pow_succ]
      calc
        _ = (1 / 2 : ℝ) ^ n * (((n : ℝ) + 1 + 1) / 2) := by ring
        _ ≤ (1 / 2 : ℝ) ^ n * ((n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hfactor (pow_nonneg (by norm_num) n)
        _ ≤ 1 := ih
```

**N1-NS-02 · A sufficient number of steps.** Let $`g\ge0` be a requested width. If $`w_0\le(n+1)g`, then $`w_n\le g`. Indeed, N1-NE-09 gives $`w_n\le2^{-n}w_0`, and multiplication of the proposed initial bound by $`2^{-n}>0` gives
$$`w_n\le2^{-n}w_0\le 2^{-n}(n+1)g\le g.`
The last comparison uses N1-NS-01 and the nonnegativity of $`g`. This estimate uses a linear condition on the step count to make the existence argument simple. For a numerical budget, use the sharper $`2^{-n}w_0` directly. $`\square`

**Lean 4 · N1-NS-02**

```
theorem iterates_width_at_budget (r u goal : ℝ) (hr : 0 < r) (hru : r ≤ u)
    (hgoal : 0 ≤ goal) (n : ℕ)
    (hbudget : u - lower (r ^ 2) u ≤ ((n : ℝ) + 1) * goal) :
    iterates (r ^ 2) u n - lower (r ^ 2) (iterates (r ^ 2) u n) ≤ goal := by
  calc
    _ ≤ (1 / 2 : ℝ) ^ n * (u - lower (r ^ 2) u) := iterates_width r u hr hru n
    _ ≤ (1 / 2 : ℝ) ^ n * (((n : ℝ) + 1) * goal) :=
      mul_le_mul_of_nonneg_left hbudget (pow_nonneg (by norm_num) n)
    _ = ((1 / 2 : ℝ) ^ n * ((n : ℝ) + 1)) * goal := by rw [mul_assoc]
    _ ≤ 1 * goal := mul_le_mul_of_nonneg_right (dyadic_linear_budget n) hgoal
    _ = goal := one_mul _
```

**N1-NS-03 · Attainment of a positive width.** For $`g>0`, there is a natural number $`N` such that $`w_n\le g` for every $`n\ge N`. By the Archimedean property, choose $`N>w_0/g`. Then $`w_0/g<n+1` for every $`n\ge N`. Multiply by the positive $`g` and apply N1-NS-02. Lean uses Mathlib's Archimedean property for this choice and the separately proved dyadic bound for the convergence estimate. The positivity assumption belongs to the division and witness selection and will be examined in [Exercise N1-NS-E3](MathBooks/Studies/CalculusProofCompanion/index.html#Exercise-N1-NS-E3). $`\square`

**Lean 4 · N1-NS-03**

```
theorem eventually_iterates_width (r u goal : ℝ) (hr : 0 < r) (hru : r ≤ u)
    (hgoal : 0 < goal) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      iterates (r ^ 2) u n - lower (r ^ 2) (iterates (r ^ 2) u n) ≤ goal := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((u - lower (r ^ 2) u) / goal)
  refine ⟨N, fun n hn => iterates_width_at_budget r u goal hr hru hgoal.le n ?_⟩
  have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  apply (div_le_iff₀ hgoal).1
  linarith only [hN, hn']
```

## One bracket for two error tolerances

**N1-NS-04 · A fixed positive lower bound.** For every $`n`, $`l_n\ge l_0`. At $`n=0` this is equality. For the induction step, N1-NE-05 gives $`l_n\le l_{n+1}` and transitivity proves $`l_0\le l_{n+1}`. The initial bound is positive because $`a=r^2>0` and $`u_0\ge r>0`. Thus later lower endpoints never approach zero. $`\square`

**Lean 4 · N1-NS-04**

```
theorem iterates_lower_ge_initial (r u : ℝ) (hr : 0 < r) (hru : r ≤ u) (n : ℕ) :
    lower (r ^ 2) u ≤ lower (r ^ 2) (iterates (r ^ 2) u n) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
      let v := iterates (r ^ 2) u n
      have hrv : r ≤ v := (iterates_enclose r u hr hru n).2
      exact ih.trans (bracket_step r v hr hrv).1
```

**N1-NS-05 · Simultaneous stopping.** Given positive absolute tolerance $`\varepsilon` and positive relative tolerance $`\delta`, there is a natural number $`N` such that every $`n\ge N` returns a midpoint $`m_n=(l_n+u_n)/2` satisfying
$$`|m_n-r|\le\varepsilon,\qquad \frac{|m_n-r|}{r}\le\delta.`

*Proof.* The absolute stopping test needs $`w_n\le2\varepsilon`. The relative test needs $`w_n\le 2l_n\delta`. Use the initial lower endpoint to pick a single positive width goal
$$`g=\min(2\varepsilon,\,2l_0\delta).`
Its two arguments are positive, so N1-NS-03 supplies an index $`N` from which $`w_n\le g`. By the minimum property, $`w_n\le 2\varepsilon` and $`w_n\le2l_0\delta`. Multiplication of $`l_0\le l_n` by $`2\delta>0` gives $`2l_0\delta\le2l_n\delta`, and $`l_n\ge l_0>0`. Apply N1-NE-11 and N1-NC-05 with the enclosure $`l_n\le r\le u_n`. In Lean, the witnesses and both comparisons appear before the separate calls to the stopping lemmas. $`\square`

For computation, keep applying the update until the two certificate inequalities hold. The proof guarantees that this first passing index exists. The coefficients in the width goal use only the positive target and initial estimate. The true root is used in the correctness proof and need not be supplied to the stopping test.

**Lean 4 · N1-NS-05**

```
theorem eventually_newton_midpoint (r u absolute relative : ℝ)
    (hr : 0 < r) (hru : r ≤ u) (habs : 0 < absolute) (hrel : 0 < relative) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      let v := iterates (r ^ 2) u n
      let l := lower (r ^ 2) v
      |(l + v) / 2 - r| ≤ absolute ∧ |(l + v) / 2 - r| / r ≤ relative := by
  have hu := lt_of_lt_of_le hr hru
  have hinit : 0 < lower (r ^ 2) u := div_pos (pow_pos hr 2) hu
  have htwo : (0 : ℝ) < 2 := by norm_num
  let goal := min (2 * absolute) (2 * lower (r ^ 2) u * relative)
  have hgoal : 0 < goal := lt_min (mul_pos htwo habs) (mul_pos (mul_pos htwo hinit) hrel)
  obtain ⟨N, hN⟩ := eventually_iterates_width r u goal hr hru hgoal
  refine ⟨N, ?_⟩
  intro n hn
  dsimp only
  let v := iterates (r ^ 2) u n
  let l := lower (r ^ 2) v
  have hold : lower (r ^ 2) u ≤ l := iterates_lower_ge_initial r u hr hru n
  have hw : v - l ≤ goal := hN n hn
  obtain ⟨hl, hv⟩ := iterates_enclose r u hr hru n
  have ha : v - l ≤ 2 * absolute := hw.trans (min_le_left _ _)
  have hbase : 2 * lower (r ^ 2) u * relative ≤ 2 * l * relative :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hold htwo.le) hrel.le
  have hb : v - l ≤ 2 * l * relative := (hw.trans (min_le_right _ _)).trans hbase
  exact ⟨stop_with_midpoint l r v absolute hl hv ha,
    stop_with_relative_midpoint l r v relative (hinit.trans_le hold) hl hv hb⟩
```

## What the quadratic bound improves

**N1-NS-06 · A narrow bracket gains a factor of four.** If the current width $`w=u-l` satisfies $`w\le l`, then the next width is at most $`w/4`. To see this, multiply $`w\le l` by $`w\ge0` to get $`w^2\le wl`. The bound N1-NC-02 gives $`w_{\mathrm{next}}\le w^2/(4l)\le wl/(4l)=w/4`, using $`l>0` to divide and cancel. The proof applies to a collapsed bracket as well. If the width is still large compared to the lower endpoint, the earlier halving estimate supplies the global guarantee. [Exercise N1-NS-E2](MathBooks/Studies/CalculusProofCompanion/index.html#Exercise-N1-NS-E2) establishes that the narrow-bracket hypothesis persists. $`\square`

**Lean 4 · N1-NS-06**

```
theorem width_quarters_of_narrow (r u : ℝ) (hr : 0 < r) (hru : r ≤ u)
    (hnarrow : u - lower (r ^ 2) u ≤ lower (r ^ 2) u) :
    step (r ^ 2) u - lower (r ^ 2) (step (r ^ 2) u) ≤
      (u - lower (r ^ 2) u) / 4 := by
  let l := lower (r ^ 2) u
  let w := u - l
  have hl : 0 < l := div_pos (pow_pos hr 2) (hr.trans_le hru)
  have hw : 0 ≤ w := sub_nonneg.mpr ((lower_le_root r u hr hru).trans hru)
  have hfour : 0 < 4 * l := mul_pos (by norm_num) hl
  have hsquare : w ^ 2 ≤ w * l := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left hnarrow hw
  calc
    _ ≤ w ^ 2 / (4 * l) := enclosure_width_budget r u hr hru
    _ ≤ w / 4 := (div_le_iff₀ hfour).2 (by nlinarith only [hsquare])
```

**N1-NS-07 · Worked example with two accuracy requirements.** Certify an approximation of the positive root of $`2` with $`\varepsilon=1/400` and $`\delta=1/560`, starting from $`u_0=3/2`. If the root exceeded $`3/2`, both $`r-3/2` and $`r+3/2` would be positive. Their product equals $`r^2-9/4=-1/4`, a contradiction. Hence $`u_0\ge r`. Here are the exact endpoints.

| Step | Lower endpoint | Upper endpoint | Width |
| --- | ---: | ---: | ---: |
| 0 | $`2/(3/2)=4/3` | $`3/2` | $`1/6` |
| 1 | $`2/(17/12)=24/17` | $`(3/2+4/3)/2=17/12` | $`1/204` |

Enclosure follows from N1-NE-05. The midpoint of the second row has absolute certificate $`w_1/2=1/408\le1/400`, and relative certificate $`w_1/(2l_1)=1/576\le1/560`. The exact comparisons can all be made by positive cross multiplication. The code checks the endpoint calculations and applies the two previously proved stopping lemmas. The first row shows a useful distinction: it supplies an enclosure, while its width alone is too large to certify the requested midpoint accuracy by these tests. A failed certificate leaves the actual error undecided. $`\square`

**Lean 4 · N1-NS-07**

```
theorem two_one_step_both_certificates (r : ℝ) (hr : 0 < r) (hs : r ^ 2 = 2) :
    (3 / 2 : ℝ) - lower 2 (3 / 2) = 1 / 6 ∧
    lower 2 (17 / 12) = 24 / 17 ∧
    (17 / 12 : ℝ) - 24 / 17 = 1 / 204 ∧
    (1 / 204 : ℝ) / 2 = 1 / 408 ∧
    (1 / 204 : ℝ) / (2 * (24 / 17)) = 1 / 576 ∧
    (2 * (1 / 400) : ℝ) < 1 / 6 ∧
    (2 * (4 / 3) * (1 / 560) : ℝ) < 1 / 6 ∧
    |((24 / 17 + 17 / 12) / 2 : ℝ) - r| ≤ 1 / 400 ∧
    |((24 / 17 + 17 / 12) / 2 : ℝ) - r| / r ≤ 1 / 560 := by
  have hu : r ≤ (3 / 2 : ℝ) := by
    by_contra h
    have hlt : (3 / 2 : ℝ) < r := lt_of_not_ge h
    have hp := mul_pos (sub_pos.mpr hlt)
      (show 0 < r + 3 / 2 by linarith only [hr])
    nlinarith only [hp, hs]
  have hb := bracket_step r (3 / 2) hr hu
  rw [hs, two_steps_first] at hb
  have hl : lower 2 (17 / 12) = 24 / 17 := by norm_num [lower]
  rw [hl] at hb
  refine ⟨by norm_num [lower], hl, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, ?_⟩
  · exact stop_with_midpoint _ r _ _ hb.2.1 hb.2.2.1 (by norm_num)
  · exact stop_with_relative_midpoint _ r _ _ (by norm_num) hb.2.1 hb.2.2.1 (by norm_num)
```

## Exercises

### Exercise N1-NS-E1

★ · Boundary case. If the initial upper estimate equals $`r>0`, prove that the step-zero midpoint has absolute and relative errors both equal to zero. Use N1-NE-E1 rather than running an update.

*Hint 1.* Find the lower endpoint at step zero.

*Hint 2.* Substitute both endpoints before evaluating the absolute value.

[Solution N1-NS-E1](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-N1-NS-E1)

### Exercise N1-NS-E2

★★ · Invariant. Prove that if an upper bracket for $`r>0` has width at most its lower endpoint, its next bracket also has width at most its own lower endpoint.

*Hint 1.* The next width is at most a quarter of the current width by N1-NS-06.

*Hint 2.* Use N1-NE-05 to compare the lower endpoints.

[Solution N1-NS-E2](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-N1-NS-E2)

### Exercise N1-NS-E3

★★★ · Necessity of a hypothesis. Starting with $`u_0>r>0`, prove by induction that $`u_n>r` at every finite index. Deduce $`w_n>0` for every $`n` and explain why a zero width goal cannot be promised by N1-NS-03.

*Hint 1.* Use the exact upper error formula N1-NT-08. When is its numerator strictly positive?

*Hint 2.* Combine strict upper comparison with the weak lower comparison in N1-NE-08.

[Solution N1-NS-E3](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-N1-NS-E3)

## Solutions

### Solution N1-NS-E1

The upper endpoint is $`r` because $`u_0` is the initial estimate. The lower endpoint is $`r` by N1-NE-E1. Their midpoint is $`(r+r)/2=r`, giving absolute error $`0`. The relative error is $`0/r=0`, with nonzero denominator because $`r>0`. Thus the first certificate is already exact. $`\square`

[Back to Exercise N1-NS-E1](MathBooks/Studies/CalculusProofCompanion/index.html#Exercise-N1-NS-E1)

**Lean 4 · N1-NS-E1**

```
theorem initial_exact_root_midpoint (r : ℝ) (hr : 0 < r) :
    |(lower (r ^ 2) (iterates (r ^ 2) r 0) + iterates (r ^ 2) r 0) / 2 - r| = 0 ∧
    |(lower (r ^ 2) (iterates (r ^ 2) r 0) + iterates (r ^ 2) r 0) / 2 - r| / r = 0 := by
  have hl := (bracket_at_root r hr).1
  change |(lower (r ^ 2) r + r) / 2 - r| = 0 ∧
    |(lower (r ^ 2) r + r) / 2 - r| / r = 0
  rw [hl]
  have hm : (r + r) / 2 = r := by ring
  simp [hm]
```

### Solution N1-NS-E2

Write $`w,l` for the old width and lower endpoint and $`w',l'` for the new ones. Since $`w\ge0`, the estimate in N1-NS-06 gives $`w'\le w/4\le w`. The hypothesis gives $`w\le l` and the enclosure nesting gives $`l\le l'`. Consequently $`w'\le l'`. This shows that the condition can be used again after taking the next step. $`\square`

[Back to Exercise N1-NS-E2](MathBooks/Studies/CalculusProofCompanion/index.html#Exercise-N1-NS-E2)

**Lean 4 · N1-NS-E2**

```
theorem narrow_bracket_persists (r u : ℝ) (hr : 0 < r) (hru : r ≤ u)
    (hnarrow : u - lower (r ^ 2) u ≤ lower (r ^ 2) u) :
    step (r ^ 2) u - lower (r ^ 2) (step (r ^ 2) u) ≤
      lower (r ^ 2) (step (r ^ 2) u) := by
  have hbox := bracket_step r u hr hru
  have hw := width_quarters_of_narrow r u hr hru hnarrow
  have hle : lower (r ^ 2) u ≤ u := (lower_le_root r u hr hru).trans hru
  linarith only [hbox.1, hw, hle, hnarrow]
```

### Solution N1-NS-E3

The initial strict comparison is assumed. Suppose $`u_n>r>0`. The difference $`u_n-r` is positive, so its square is positive. Since $`2u_n>0`, N1-NT-08 gives $`u_{n+1}-r=(u_n-r)^2/(2u_n)>0`. This proves $`u_n>r` at all finite indices by induction. The weak comparison $`l_n\le r` now gives $`l_n\le r<u_n`, hence $`w_n=u_n-l_n>0`. Therefore a width-based test with zero goal need not succeed at any finite step, even though arbitrarily small positive width goals are attainable. $`\square`

[Back to Exercise N1-NS-E3](MathBooks/Studies/CalculusProofCompanion/index.html#Exercise-N1-NS-E3)

**Lean 4 · N1-NS-E3**

```
theorem strict_upper_iterate (r u : ℝ) (hr : 0 < r) (hru : r < u) (n : ℕ) :
    r < iterates (r ^ 2) u n := by
  induction n with
  | zero => exact hru
  | succ n ih =>
      let v := iterates (r ^ 2) u n
      have hv : 0 < v := hr.trans ih
      change r < step (r ^ 2) v
      apply sub_pos.mp
      rw [error_identity r v (ne_of_gt hv)]
      exact div_pos (pow_pos (sub_pos.mpr ih) 2) (mul_pos (by norm_num) hv)
```

```
theorem strictly_positive_iterate_width (r u : ℝ) (hr : 0 < r) (hru : r < u) (n : ℕ) :
    0 < iterates (r ^ 2) u n - lower (r ^ 2) (iterates (r ^ 2) u n) := by
  have hlow := (iterates_enclose r u hr hru.le n).1
  exact sub_pos.mpr (hlow.trans_lt (strict_upper_iterate r u hr hru n))
```
-/

/-!
# Endpoint certificates for signed area

The [Newton lessons](MathBooks/Studies/CalculusProofCompanion/index.html#When-a-Newton-computation-is-guaranteed-to-stop) used two endpoints to locate an unknown number. Can sampled heights do the same for the integral of a function? Suppose a sensor records a nondecreasing rate $`f` over an interval $`[a,b]`. The height at the start gives a conservative total, and the height at the end gives an upper total. This inference uses the order of the intervening heights. The rate may be negative, as happens when a tank is draining.

We assume $`a\le b`, and write $`I=\int_a^b f(x)\,dx`, with $`f` integrable on the interval. Use order preservation of integration and the formula $`\int_a^b c\,dx=(b-a)c` for a constant. These are the only integral rules needed for the single-panel bound. The formal source uses Mathlib's real interval integral with volume measure. For the continuous examples here this is the usual definite integral.

After this lesson you should be able to certify an interval from ordered samples, explain why signed areas cause no change in the inequalities, and construct an example in which equal endpoint readings fail to certify the integral.

## The first panel

**N1-QE-01 · Endpoint sums.** Start with one panel, the interval $`[a,b]`. Its left and right rectangle contributions are
$$`L_0(a,b)=(b-a)f(a),\qquad U_0(a,b)=(b-a)f(b).`
For $`n+1` rounds, split the interval at $`m=(a+b)/2` and apply $`n` more rounds in each half. Thus
$$`L_{n+1}(a,b)=L_n(a,m)+L_n(m,b),\qquad U_{n+1}(a,b)=U_n(a,m)+U_n(m,b).`
This recursion defines both sums for every natural number $`n`, including $`0`. The first argument of Lean's `rectangles` chooses the sampled endpoint in the base case.

**Lean 4 · N1-QE-01**

```
noncomputable def rectangles (right : Bool) (f : ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, a, b => (b - a) * (if right then f b else f a)
  | n + 1, a, b =>
      rectangles right f n a ((a + b) / 2) + rectangles right f n ((a + b) / 2) b
```

**N1-QE-02 · One-panel enclosure.** If $`f` is nondecreasing on $`[a,b]`, then $`L_0(a,b)\le I\le U_0(a,b)`.

*Proof.* Every $`x\in[a,b]` satisfies $`a\le x\le b`. All three points belong to the interval. The hypothesis therefore gives $`f(a)\le f(x)\le f(b)`. Integrate each inequality on the same oriented interval with $`a\le b`. The two constant integrals are $`(b-a)f(a)` and $`(b-a)f(b)`, which gives the enclosure. The Lean proof constructs both pointwise comparisons before applying order preservation of integration. $`\square`

**Lean 4 · N1-QE-02**

```
theorem panel_encloses {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hm : MonotoneOn f (Icc a b)) :
    rectangles false f 0 a b ≤ (∫ x in a..b, f x) ∧
      (∫ x in a..b, f x) ≤ rectangles true f 0 a b := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hl := intervalIntegral.integral_mono_on hab
    (intervalIntegrable_const (c := f a)) hf (fun x hx => hm ha hx hx.1)
  have hu := intervalIntegral.integral_mono_on hab hf
    (intervalIntegrable_const (c := f b)) (fun x hx => hm hx hb hx.2)
  exact ⟨by simpa [rectangles, smul_eq_mul] using hl,
    by simpa [rectangles, smul_eq_mul] using hu⟩
```

![Figure N1-QE-F1](../../library/04-undergraduate/analysis/N1/draft/figures/quadrature-endpoints.svg)

The figure shows the comparison for a positive increasing graph. The proof uses the same inequalities when a height lies below the axis. In that case the products represent signed contributions.

## Why the ordering assumption matters

**N1-QE-03 · Equal readings with nonzero integral.** Let $`f(x)=x^2-x` on $`[0,1]`. Both endpoint readings are $`0`, so the two rectangle sums are $`0`. The function is a continuous polynomial. By linearity and the power rule for integration,
$$`\int_0^1 (x^2-x)\,dx =\left[\frac{x^3}{3}\right]_0^1-\left[\frac{x^2}{2}\right]_0^1 =\frac13-\frac12=-\frac16 .`
Thus the single point supplied by the two endpoint sums fails to enclose this integral. Endpoint agreement constrains two values of $`f`. Monotonicity supplies the comparisons throughout the interval, which is exactly the step that requires a hypothesis beyond integrability. The Lean proof checks the endpoint arithmetic and computes the two integrals separately. $`\square`

**Lean 4 · N1-QE-03**

```
theorem equal_endpoints_counterexample :
    rectangles false (fun x : ℝ => x ^ 2 - x) 0 0 1 = 0 ∧
      rectangles true (fun x : ℝ => x ^ 2 - x) 0 0 1 = 0 ∧
      (∫ x in (0 : ℝ)..1, x ^ 2 - x) = -(1 / 6 : ℝ) := by
  have hs : IntervalIntegrable (fun x : ℝ => x ^ 2) volume 0 1 :=
    (continuous_id.pow 2).intervalIntegrable 0 1
  have hi : IntervalIntegrable (fun x : ℝ => x) volume 0 1 :=
    continuous_id.intervalIntegrable 0 1
  refine ⟨by norm_num [rectangles], by norm_num [rectangles], ?_⟩
  rw [intervalIntegral.integral_sub hs hi, integral_pow,
    integral_id]
  norm_num
```

### Exercise N1-QE-E1

★ · Degenerate interval. Suppose both endpoints equal $`a`. Show that every left and right rectangle sum and the integral are zero at all refinement depths.

*Hint 1.* Begin with the width of the sole panel.

*Hint 2.* Find the midpoint of $`[a,a]` before applying the recursion.

[Solution N1-QE-E1](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-N1-QE-E1)

### Solution N1-QE-E1

[Exercise N1-QE-E1](MathBooks/Studies/CalculusProofCompanion/index.html#Exercise-N1-QE-E1). At depth $`0` the width is $`a-a=0`, and multiplying either sample by zero gives zero. At depth $`n+1` the midpoint is $`(a+a)/2=a`. Both child sums are depth-$`n` sums on $`[a,a]`, so both are zero by induction. The integral with equal endpoints is zero by the definition of the oriented integral. This conclusion needs no order hypothesis on $`f`. $`\square`

Continue to [a provable trapezoid error budget](MathBooks/Studies/CalculusProofCompanion/index.html#A-provable-trapezoid-error-budget) to choose a refinement depth and to account for error introduced by evaluation or arithmetic.

**Lean 4 · N1-QE-E1**

```
theorem degenerate_panel (f : ℝ → ℝ) (n : ℕ) (a : ℝ) :
    rectangles false f n a a = 0 ∧ rectangles true f n a a = 0 ∧
      (∫ x in a..a, f x) = 0 := by
  induction n with
  | zero => simp [rectangles]
  | succ n ih =>
    have hm : (a + a) / 2 = a := by ring
    simp [rectangles, hm, ih.1, ih.2.1]
```
-/

/-!
# A provable trapezoid error budget

A single panel can give a safe yet wide enclosure. Midpoint refinement adds samples while preserving the proof of enclosure. For equally sized panels the difference between the two sums depends only on the two outermost heights. We will use that cancellation to pick a depth before sampling the interior, and then combine the resulting certificate with an independent estimate of arithmetic error.

**Prerequisites.** [Endpoint sums and the one-panel enclosure](MathBooks/Studies/CalculusProofCompanion/index.html#Endpoint-certificates-for-signed-area), additivity of the interval integral, induction and the triangle inequality. Keep $`a\le b`, $`f` integrable on $`[a,b]` and $`f` nondecreasing there whenever we use the enclosure. In $`L_n(a,b)` and $`U_n(a,b)` the function $`f` is fixed. Here $`n` counts rounds of simultaneous bisection. The actual integral stays the same through all rounds.

## Enclosure through subdivision

**N1-QD-01 · Order of the cut.** If $`a\le b` and $`m=(a+b)/2`, then $`a\le m\le b`. Indeed, $`m-a=(b-a)/2=b-m`, and the common value is nonnegative. $`\square`

**Lean 4 · N1-QD-01**

```
theorem midpoint_order {a b : ℝ} (hab : a ≤ b) :
    a ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ b := by
  constructor <;> linarith
```

**N1-QD-02 · Integral enclosure at depth $`n`.** At every depth,
$$`L_n(a,b)\le \int_a^b f(x)\,dx\le U_n(a,b).`

*Proof.* At depth $`0` apply N1-QE-02. Suppose the claim holds at depth $`n` on every ordered interval where the hypotheses hold. The cut given by N1-QD-01 makes $`[a,m]` and $`[m,b]` subintervals of $`[a,b]`. Restriction preserves integrability and the inequalities defining monotonicity on each child. By the induction hypothesis, the integrals on each child lie between the respective left and right sums. Add the lower inequalities and the upper inequalities separately. The two child integrals add to $`\int_a^b f(x)\,dx`, and the sums add as in N1-QE-01. This proves the claim at depth $`n+1`. Lean generalizes the two interval endpoints during induction so that the same hypothesis can be applied to both children. $`\square`

**Lean 4 · N1-QD-02**

```
theorem dyadic_encloses {f : ℝ → ℝ} (n : ℕ) {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hm : MonotoneOn f (Icc a b)) :
    rectangles false f n a b ≤ (∫ x in a..b, f x) ∧
      (∫ x in a..b, f x) ≤ rectangles true f n a b := by
  induction n generalizing a b with
  | zero => exact panel_encloses hab hf hm
  | succ n ih =>
    let m : ℝ := (a + b) / 2
    have ham : a ≤ m := (midpoint_order hab).1
    have hmb : m ≤ b := (midpoint_order hab).2
    have hleft : Icc a m ⊆ Icc a b := fun _ hx => ⟨hx.1, hx.2.trans hmb⟩
    have hright : Icc m b ⊆ Icc a b := fun _ hx => ⟨ham.trans hx.1, hx.2⟩
    have hfl : IntervalIntegrable f volume a m := hf.mono_set (by
      rw [uIcc_of_le ham, uIcc_of_le hab]
      exact hleft)
    have hfr : IntervalIntegrable f volume m b := hf.mono_set (by
      rw [uIcc_of_le hmb, uIcc_of_le hab]
      exact hright)
    have hl := ih ham hfl (hm.mono hleft)
    have hr := ih hmb hfr (hm.mono hright)
    have hadd := intervalIntegral.integral_add_adjacent_intervals hfl hfr
    change rectangles false f n a m + rectangles false f n m b ≤
        (∫ x in a..b, f x) ∧
      (∫ x in a..b, f x) ≤ rectangles true f n a m + rectangles true f n m b
    rw [← hadd]
    exact ⟨add_le_add hl.1 hr.1, add_le_add hl.2 hr.2⟩
```

## Why the interior cancels

**N1-QD-03 · Exact width.** For every $`n` the signed difference of the endpoint sums is
$$`U_n(a,b)-L_n(a,b)=2^{-n}(b-a)\bigl(f(b)-f(a)\bigr), \qquad 2^{-n}=(1/2)^n.`
This identity is algebraic and holds for arbitrary real endpoints and any function $`f:\mathbb R\to\mathbb R`. For the enclosure of N1-QD-02, the signed difference is its nonnegative width.

*Proof.* At depth $`0` factor out $`b-a` from the difference. At depth $`n+1`, subtract the two sums by first subtracting the child contributions on each side of the cut. By induction the result is
$$`2^{-n}(m-a)(f(m)-f(a))+ 2^{-n}(b-m)(f(b)-f(m)).`
Use $`m-a=b-m=(b-a)/2` to factor out $`2^{-n}(b-a)/2`. The two remaining terms add to $`f(b)-f(a)`. This yields the claimed expression. In the formal argument, rewriting the two half-widths makes the cancellation a ring identity. Unequal weights would prevent that cancellation in this proof. $`\square`

**Lean 4 · N1-QD-03**

```
theorem dyadic_width (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) :
    rectangles true f n a b - rectangles false f n a b =
      (1 / 2 : ℝ) ^ n * (b - a) * (f b - f a) := by
  induction n generalizing a b with
  | zero =>
    simp [rectangles]
    ring
  | succ n ih =>
    let m : ℝ := (a + b) / 2
    change (rectangles true f n a m + rectangles true f n m b) -
      (rectangles false f n a m + rectangles false f n m b) = _
    calc
      _ = (rectangles true f n a m - rectangles false f n a m) +
          (rectangles true f n m b - rectangles false f n m b) := by ring
      _ = (1 / 2 : ℝ) ^ n * (m - a) * (f m - f a) +
          (1 / 2 : ℝ) ^ n * (b - m) * (f b - f m) := by rw [ih a m, ih m b]
      _ = (1 / 2 : ℝ) ^ (n + 1) * (b - a) * (f b - f a) := by
        have hleft : m - a = (b - a) / 2 := by dsimp [m]; ring
        have hright : b - m = (b - a) / 2 := by dsimp [m]; ring
        rw [hleft, hright, pow_succ]
        ring
```

**N1-QD-04A · Center estimate.** Define the composite trapezoid estimate as $`T_n=(L_n+U_n)/2`. Each panel contributes its width times the average of its two heights, since averaging distributes over the sums of the panel contributions.

**Lean 4 · N1-QD-04A**

```
noncomputable def trapezoidAverage (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) : ℝ :=
  (rectangles false f n a b + rectangles true f n a b) / 2
```

**N1-QD-04 · Certified error.** With the hypotheses of N1-QD-02,
$$`\left|T_n-\int_a^b f(x)\,dx\right| \le \frac{2^{-n}(b-a)(f(b)-f(a))}{2}.`
Indeed, if $`I` lies between $`L_n` and $`U_n`, then $`T_n-I\le T_n-L_n=(U_n-L_n)/2`, and $`T_n-I\ge T_n-U_n=-(U_n-L_n)/2`. The absolute-value inequality follows, and N1-QD-03 gives its displayed right-hand side. The code proves the two one-sided estimates after rewriting by the exact width. To certify an absolute tolerance, choose a depth at which the displayed budget is at most that tolerance. Only the two original endpoint heights enter this test. $`\square`

**Lean 4 · N1-QD-04**

```
theorem trapezoid_error {f : ℝ → ℝ} (n : ℕ) {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hm : MonotoneOn f (Icc a b)) :
    |trapezoidAverage f n a b - (∫ x in a..b, f x)| ≤
      ((1 / 2 : ℝ) ^ n * (b - a) * (f b - f a)) / 2 := by
  have h := dyadic_encloses n hab hf hm
  rw [← dyadic_width f n a b, abs_le]
  unfold trapezoidAverage
  constructor
  · linarith [h.2]
  · linarith [h.1]
```

## A signed example

**N1-QD-05 · A shifted square on $`[0,1]`.** Let $`f(x)=x^2-1`. This polynomial is continuous. If $`0\le x\le y\le1`, then $`(y-x)(y+x)\ge0`, and expansion gives $`x^2-1\le y^2-1`. Thus the hypotheses hold despite the negative samples. After one round the sample heights are $`-1`, $`-3/4` and $`0`. The left sum is $`(-1-3/4)/2=-7/8`, while the right sum is $`(-3/4+0)/2=-3/8`. The estimate is the average of these sums, so its possible error is at most $`({-3/8}+7/8)/2=1/4`. The proof in Lean evaluates the two sums and applies N1-QD-04 using the factored monotonicity argument. $`\square`

**Lean 4 · N1-QD-05**

```
theorem shifted_square_example :
    rectangles false (fun x : ℝ => x ^ 2 - 1) 1 0 1 = -(7 / 8 : ℝ) ∧
      rectangles true (fun x : ℝ => x ^ 2 - 1) 1 0 1 = -(3 / 8 : ℝ) ∧
      |trapezoidAverage (fun x : ℝ => x ^ 2 - 1) 1 0 1 -
        (∫ x in (0 : ℝ)..1, x ^ 2 - 1)| ≤ 1 / 4 := by
  have hf : Continuous (fun x : ℝ => x ^ 2 - 1) :=
    (continuous_id.pow 2).sub continuous_const
  have hm : MonotoneOn (fun x : ℝ => x ^ 2 - 1) (Icc 0 1) := by
    intro x hx y hy hxy
    have hp := mul_nonneg (sub_nonneg.mpr hxy) (add_nonneg hy.1 hx.1)
    change x ^ 2 - 1 ≤ y ^ 2 - 1
    nlinarith only [hp]
  refine ⟨by norm_num [rectangles], by norm_num [rectangles], ?_⟩
  have h := trapezoid_error 1 (by norm_num : (0 : ℝ) ≤ 1)
    (hf.intervalIntegrable 0 1) hm
  norm_num at h ⊢
  exact h
```

## Exercises

### Exercise N1-QD-E1

★★ · Exactness. Prove that for a constant function $`f(x)=c`, the estimate $`T_n` equals $`(b-a)c` at any depth on an ordered interval.

*Hint 1.* Compute the factor $`f(b)-f(a)` in N1-QD-03.

*Hint 2.* Apply N1-QD-04 and evaluate the integral of $`c`.

[Solution N1-QD-E1](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-N1-QD-E1)

### Exercise N1-QD-E2

★★★ · Error composition. Write $`B_n=2^{-n}(b-a)(f(b)-f(a))/2`. Under the hypotheses of N1-QD-02, suppose a reported value $`R` satisfies $`|R-T_n|\le\eta`. Show that $`|R-I|\le\eta+B_n`. The premise is a bound supplied by an evaluation or arithmetic analysis.

*Hint 1.* Insert $`T_n` into the difference $`R-I`.

*Hint 2.* Use the triangle inequality and then N1-QD-04.

[Solution N1-QD-E2](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-N1-QD-E2)

### Solution N1-QD-E1

[Exercise N1-QD-E1](MathBooks/Studies/CalculusProofCompanion/index.html#Exercise-N1-QD-E1). A constant is integrable and nondecreasing on the interval. Its endpoint difference is $`c-c=0`. N1-QD-04 gives $`|T_n-I|\le0`, which implies $`T_n=I` because the absolute value is nonnegative and vanishes only at zero. The constant integral is $`(b-a)c`, giving the asserted exactness. This proof includes $`a=b`. $`\square`

**Lean 4 · N1-QD-E1**

```
theorem constant_exact (n : ℕ) (a b c : ℝ) (hab : a ≤ b) :
    trapezoidAverage (fun _ : ℝ => c) n a b = (b - a) * c := by
  have hm : MonotoneOn (fun _ : ℝ => c) (Icc a b) :=
    fun _ _ _ _ _ => le_rfl
  have h := trapezoid_error n hab (intervalIntegrable_const (c := c) (μ := volume)) hm
  have hz : |trapezoidAverage (fun _ : ℝ => c) n a b - (b - a) * c| ≤ 0 := by
    simpa [smul_eq_mul] using h
  have he := le_antisymm hz (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp he)
```

### Solution N1-QD-E2

[Exercise N1-QD-E2](MathBooks/Studies/CalculusProofCompanion/index.html#Exercise-N1-QD-E2). The identity $`R-I=(R-T_n)+(T_n-I)` is obtained by adding and subtracting $`T_n`. The triangle inequality gives
$$`|R-I|\le |R-T_n|+|T_n-I|\le \eta+B_n .`
The two summands in the final bound come from different sources. The first is a bound on computing the estimate, and the second is a bound on replacing the integral by that exact estimate. Both are needed to certify the reported number. $`\square`

**Lean 4 · N1-QD-E2**

```
theorem error_with_report {f : ℝ → ℝ} (n : ℕ) {a b report η : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hm : MonotoneOn f (Icc a b))
    (hreport : |report - trapezoidAverage f n a b| ≤ η) :
    |report - (∫ x in a..b, f x)| ≤
      η + ((1 / 2 : ℝ) ^ n * (b - a) * (f b - f a)) / 2 := by
  let value := ∫ x in a..b, f x
  change |report - value| ≤ η + _
  have split : report - value =
      (report - trapezoidAverage f n a b) + (trapezoidAverage f n a b - value) := by
    ring
  rw [split]
  exact (abs_add_le _ _).trans (add_le_add hreport (trapezoid_error n hab hf hm))
```

## Reading notes

Duc-Tam Nguyen, *Math 3.0, Volume N1: Calculus*, v0.1.90 (2026), §§10.2–10.5 and 13.5, provides the surrounding course sequence on partitions, order of integration and trapezoidal quadrature. See the [reading's license](https://creativecommons.org/licenses/by-nc-sa/4.0/). The companion's [Real Analysis reading](https://aitobit.github.io/math-books/read/real-analysis/) supplies examples of signed integration, Darboux gaps and trapezoidal calculations. The lessons above develop their certificate through the same interval-enclosure reasoning as the earlier Newton lessons.
-/

/-!
# Which side of the integral is the trapezoid on?

An integrating instrument reports a rate at equally spaced times. The recorded heights give a trapezoid estimate of the accumulated quantity. If the rate first decreases and then increases, the two endpoint rectangles need not enclose the integral. Yet a bound on how quickly the slope bends can still locate the integral and can sometimes determine which way the instrument's estimate is biased.

**Prerequisites.** Derivatives of products, the fundamental theorem of calculus, integration by parts and the [dyadic trapezoid estimate](MathBooks/Studies/CalculusProofCompanion/index.html#A-provable-trapezoid-error-budget). In this lesson $`a\le b`, $`f:\mathbb R\to\mathbb R`, $`f_1` is the derivative of $`f` at each point of $`[a,b]`, and $`g` is the derivative of $`f_1` there. Assume $`g` is continuous on that interval. All integral comparisons use this ordered interval. The error is $`T_n-I`, where $`T_n` is the trapezoid estimate at bisection depth $`n`, and $`I=\int_a^b f(x)\,dx`. A positive error gives an upper estimate of $`I`.

After this lesson you should be able to derive the one-panel signed error, use separate lower and upper bounds on $`g`, and explain the factor of four in the guaranteed error budget when the mesh is halved.

## The weight carried by one panel

**N1-QS-01 · Definition.** Set $`w(x)=(x-a)(b-x)`. Each factor is the distance from $`x` to one endpoint when $`x\in[a,b]`. The product makes the endpoint contributions of $`w` vanish when integrating by parts, while retaining the effect of curvature in the interior.

**Lean 4 · N1-QS-01**

```
noncomputable def panelWeight (a b x : ℝ) : ℝ := (x - a) * (b - x)
```

**N1-QS-02 · Positivity.** If $`a\le x\le b`, then both $`x-a` and $`b-x` are nonnegative, so $`w(x)\ge0`. This allows us to multiply a pointwise lower or upper curvature bound by $`w(x)` without reversing the inequality. The proof in Lean uses exactly the two inequalities from interval membership.

**Lean 4 · N1-QS-02**

```
theorem panelWeight_nonneg {a b x : ℝ} (hx : x ∈ Icc a b) :
    0 ≤ panelWeight a b x :=
  mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)
```

![A parabolic weight that is zero at both endpoints and positive between them.](../../library/04-undergraduate/analysis/N1/draft/figures/quadrature-weight.svg)

*Figure N1-QS-1. The weight over the normalized panel $`[0,2]`. Its peak is $`1`, and the dashed line shows the midpoint. The shading indicates where the curvature enters the signed error.*

**N1-QS-03 · Total weight.** For real endpoints,
$$`\int_a^b w(x)\,dx=\frac{(b-a)^3}{6}.`
Expand $`w(x)` to $`(a+b)x-x^2-ab`. Use the integrals of $`x`, $`x^2` and the constant $`ab` to get
$$`\frac{(a+b)(b^2-a^2)}2-\frac{b^3-a^3}3-ab(b-a).`
Writing each difference of powers with a factor $`b-a` gives
$$`(b-a)\left(\frac{(a+b)^2}{2}-\frac{b^2+ab+a^2}{3}-ab\right) =(b-a)\frac{b^2-2ab+a^2}{6}.`
The last numerator is $`(b-a)^2`, giving the formula. The Lean proof uses the same polynomial expansion and integrates its three terms separately. $`\square`

**Lean 4 · N1-QS-03**

```
theorem panelWeight_integral (a b : ℝ) :
    (∫ x in a..b, panelWeight a b x) = (b - a) ^ 3 / 6 := by
  have hlinear : IntervalIntegrable (fun x : ℝ => (a + b) * x) volume a b :=
    (continuous_const.mul continuous_id).intervalIntegrable a b
  have hsquare : IntervalIntegrable (fun x : ℝ => x ^ 2) volume a b :=
    (continuous_id.pow 2).intervalIntegrable a b
  have hexpand : panelWeight a b = fun x => (a + b) * x - x ^ 2 - a * b := by
    funext x
    unfold panelWeight
    ring
  change intervalIntegral (panelWeight a b) a b volume = _
  rw [hexpand, intervalIntegral.integral_sub (hlinear.sub hsquare)
    (intervalIntegrable_const (c := a * b) (μ := volume)),
    intervalIntegral.integral_sub hlinear hsquare, intervalIntegral.integral_const_mul,
    integral_id, integral_pow, intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring
```

## How the curvature determines the error

**N1-QS-04 · Derivatives and boundary values.** The product rule gives
$`w'(x)=1\cdot(b-x)+(x-a)(-1)=a+b-2x`. Differentiating this affine expression gives $`w''(x)=-2`. Also $`w(a)=w(b)=0`, $`w'(a)=b-a`, and $`w'(b)=-(b-a)`. These are the derivative and endpoint rewrites inside the proof below.

**Lean 4 · N1-QS-04**

```
theorem panel_error_identity {f f₁ g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f₁ x) x)
    (hf₁ : ∀ x ∈ Icc a b, HasDerivAt f₁ (g x) x)
    (hg : ContinuousOn g (Icc a b)) :
    2 * (trapezoidAverage f 0 a b - (∫ x in a..b, f x)) =
      (∫ x in a..b, panelWeight a b x * g x) := by
  have hfu : ∀ x ∈ uIcc a b, HasDerivAt f (f₁ x) x := by
    simpa only [uIcc_of_le hab] using hf
  have hf₁u : ∀ x ∈ uIcc a b, HasDerivAt f₁ (g x) x := by
    simpa only [uIcc_of_le hab] using hf₁
  have hweight : ∀ x ∈ uIcc a b,
      HasDerivAt (panelWeight a b) (a + b - 2 * x) x := by
    intro x _
    have hl := (hasDerivAt_id' x).sub_const a
    have hr : HasDerivAt (fun y : ℝ => b - y) (-1) x := by
      convert (hasDerivAt_const x b).sub (hasDerivAt_id' x) using 1
      norm_num
    change HasDerivAt (fun y : ℝ => (y - a) * (b - y)) (a + b - 2 * x) x
    convert hl.mul hr using 1
    ring
  have hslope : ∀ x ∈ uIcc a b,
      HasDerivAt (fun y : ℝ => a + b - 2 * y) (-2) x := by
    intro x _
    convert (hasDerivAt_const x (a + b)).sub ((hasDerivAt_id' x).const_mul 2)
      using 1
    norm_num
  have hslopeInt : IntervalIntegrable (fun x : ℝ => a + b - 2 * x) volume a b :=
    (continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable a b
  have hgInt : IntervalIntegrable g volume a b := ContinuousOn.intervalIntegrable_of_Icc hab hg
  have hf₁Int : IntervalIntegrable f₁ volume a b :=
    (HasDerivAt.continuousOn hf₁u).intervalIntegrable
  have hfirst := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    hweight hf₁u hslopeInt hgInt
  have hsecond := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    hslope hfu (intervalIntegrable_const (c := (-2 : ℝ)) (μ := volume)) hf₁Int
  rw [hfirst, hsecond, intervalIntegral.integral_const_mul]
  simp [panelWeight, trapezoidAverage, rectangles]
  ring
```

**N1-QS-05 · Signed error identity.** With the hypotheses given above,
$$`2\left(T_0-I\right)=\int_a^b w(x)g(x)\,dx.`
To discover the identity, look for a weight that removes endpoint derivatives on the first integration by parts. A quadratic vanishing at the two ends does that, and its constant second derivative then leaves a multiple of $`I`.

*Proof.* The first integration by parts gives
$$`\int_a^b w(x)g(x)\,dx =[wf_1]_a^b-\int_a^b w'(x)f_1(x)\,dx =-\int_a^b w'(x)f_1(x)\,dx.`
Use integration by parts again, with $`w'` and $`f`, and substitute $`w''=-2`. The result is
$$`-[w'f]_a^b+\int_a^b w''(x)f(x)\,dx =(b-a)\bigl(f(a)+f(b)\bigr)-2I.`
Since $`T_0=(b-a)(f(a)+f(b))/2` by the endpoint-sum definition, this is $`2(T_0-I)`. In Lean, the witnesses for the derivatives of $`w` and $`w'` come before the two integration-by-parts calls. Differentiability gives continuity of $`f` and $`f_1` on the panel, and continuity of $`g` supplies the remaining integrability condition. The derivation also covers $`a=b`, with zero interval integral and zero trapezoid estimate. $`\square`

**Lean 4 · N1-QS-05**

```
theorem panel_error_identity {f f₁ g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f₁ x) x)
    (hf₁ : ∀ x ∈ Icc a b, HasDerivAt f₁ (g x) x)
    (hg : ContinuousOn g (Icc a b)) :
    2 * (trapezoidAverage f 0 a b - (∫ x in a..b, f x)) =
      (∫ x in a..b, panelWeight a b x * g x) := by
  have hfu : ∀ x ∈ uIcc a b, HasDerivAt f (f₁ x) x := by
    simpa only [uIcc_of_le hab] using hf
  have hf₁u : ∀ x ∈ uIcc a b, HasDerivAt f₁ (g x) x := by
    simpa only [uIcc_of_le hab] using hf₁
  have hweight : ∀ x ∈ uIcc a b,
      HasDerivAt (panelWeight a b) (a + b - 2 * x) x := by
    intro x _
    have hl := (hasDerivAt_id' x).sub_const a
    have hr : HasDerivAt (fun y : ℝ => b - y) (-1) x := by
      convert (hasDerivAt_const x b).sub (hasDerivAt_id' x) using 1
      norm_num
    change HasDerivAt (fun y : ℝ => (y - a) * (b - y)) (a + b - 2 * x) x
    convert hl.mul hr using 1
    ring
  have hslope : ∀ x ∈ uIcc a b,
      HasDerivAt (fun y : ℝ => a + b - 2 * y) (-2) x := by
    intro x _
    convert (hasDerivAt_const x (a + b)).sub ((hasDerivAt_id' x).const_mul 2)
      using 1
    norm_num
  have hslopeInt : IntervalIntegrable (fun x : ℝ => a + b - 2 * x) volume a b :=
    (continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable a b
  have hgInt : IntervalIntegrable g volume a b := ContinuousOn.intervalIntegrable_of_Icc hab hg
  have hf₁Int : IntervalIntegrable f₁ volume a b :=
    (HasDerivAt.continuousOn hf₁u).intervalIntegrable
  have hfirst := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    hweight hf₁u hslopeInt hgInt
  have hsecond := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    hslope hfu (intervalIntegrable_const (c := (-2 : ℝ)) (μ := volume)) hf₁Int
  rw [hfirst, hsecond, intervalIntegral.integral_const_mul]
  simp [panelWeight, trapezoidAverage, rectangles]
  ring
```

**N1-QS-06 · One-panel signed enclosure.** If $`L\le g(x)\le U` for each $`x\in[a,b]`, then
$$`L\frac{(b-a)^3}{12}\le T_0-I\le U\frac{(b-a)^3}{12}.`
Indeed, N1-QS-02 gives $`Lw(x)\le w(x)g(x)\le Uw(x)`. The integral preserves both pointwise inequalities. Pull $`L,U` out of their integrals, substitute N1-QS-03 for the total weight, and divide by $`2` using N1-QS-05. The two comparisons in the code follow the lower and upper inequalities individually. When $`L` is positive and $`a<b`, the lower bound is positive and certifies the direction of the bias. $`\square`

**Lean 4 · N1-QS-06**

```
theorem panel_signed_error {f f₁ g : ℝ → ℝ} {a b lower upper : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f₁ x) x)
    (hf₁ : ∀ x ∈ Icc a b, HasDerivAt f₁ (g x) x)
    (hg : ContinuousOn g (Icc a b))
    (hcurv : ∀ x ∈ Icc a b, lower ≤ g x ∧ g x ≤ upper) :
    lower * ((b - a) ^ 3 / 12) ≤ trapezoidAverage f 0 a b - (∫ x in a..b, f x) ∧
      trapezoidAverage f 0 a b - (∫ x in a..b, f x) ≤ upper * ((b - a) ^ 3 / 12) := by
  have hw : Continuous (panelWeight a b) := by
    unfold panelWeight
    exact (continuous_id.sub continuous_const).mul (continuous_const.sub continuous_id)
  have hl := intervalIntegral.integral_mono_on (μ := volume) hab
    ((hw.mul continuous_const).intervalIntegrable a b)
    (ContinuousOn.intervalIntegrable_of_Icc hab (hw.continuousOn.mul hg))
    (fun x hx => mul_le_mul_of_nonneg_left (hcurv x hx).1 (panelWeight_nonneg hx))
  have hu := intervalIntegral.integral_mono_on (μ := volume) hab
    (ContinuousOn.intervalIntegrable_of_Icc hab (hw.continuousOn.mul hg))
    ((hw.mul continuous_const).intervalIntegrable a b)
    (fun x hx => mul_le_mul_of_nonneg_left (hcurv x hx).2 (panelWeight_nonneg hx))
  change (∫ x in a..b, panelWeight a b x * lower) ≤
    (∫ x in a..b, panelWeight a b x * g x) at hl
  change (∫ x in a..b, panelWeight a b x * g x) ≤
    (∫ x in a..b, panelWeight a b x * upper) at hu
  have hid := panel_error_identity hab hf hf₁ hg
  rw [intervalIntegral.integral_mul_const, panelWeight_integral, ← hid] at hl
  rw [intervalIntegral.integral_mul_const, panelWeight_integral, ← hid] at hu
  have low : (b - a) ^ 3 / 6 * lower = 2 * (lower * ((b - a) ^ 3 / 12)) := by ring
  have high : (b - a) ^ 3 / 6 * upper = 2 * (upper * ((b - a) ^ 3 / 12)) := by ring
  rw [low] at hl
  rw [high] at hu
  exact ⟨by linarith only [hl], by linarith only [hu]⟩
```

## Carry the sign through bisection

**N1-QS-07 · Additivity of the signed error.** Cut at $`m=(a+b)/2`. The depth-$`n+1` endpoint sums add the two depth-$`n` sums of the children. Averaging the lower and upper sums therefore gives the sum of the two depth-$`n` trapezoid estimates. Since the two child integrals add to the parent integral, subtracting gives
$$`T_{n+1}(a,b)-I(a,b)=\bigl(T_n(a,m)-I(a,m)\bigr)+\bigl(T_n(m,b)-I(m,b)\bigr),`
where the signal $`f` is fixed. The Lean proof shows this equality before adding the inductive bounds. $`\square`

**Lean 4 · N1-QS-07**

```
theorem dyadic_signed_error (n : ℕ) {f f₁ g : ℝ → ℝ} {a b lower upper : ℝ}
    (hab : a ≤ b) (hf : ∀ x ∈ Icc a b, HasDerivAt f (f₁ x) x)
    (hf₁ : ∀ x ∈ Icc a b, HasDerivAt f₁ (g x) x)
    (hg : ContinuousOn g (Icc a b))
    (hcurv : ∀ x ∈ Icc a b, lower ≤ g x ∧ g x ≤ upper) :
    lower * ((1 / 4 : ℝ) ^ n * (b - a) ^ 3 / 12) ≤
        trapezoidAverage f n a b - (∫ x in a..b, f x) ∧
      trapezoidAverage f n a b - (∫ x in a..b, f x) ≤
        upper * ((1 / 4 : ℝ) ^ n * (b - a) ^ 3 / 12) := by
  induction n generalizing a b with
  | zero =>
    simpa using panel_signed_error hab hf hf₁ hg hcurv
  | succ n ih =>
    let m : ℝ := (a + b) / 2
    have ham : a ≤ m := (midpoint_order hab).1
    have hmb : m ≤ b := (midpoint_order hab).2
    have hleft : Icc a m ⊆ Icc a b := fun _ hx => ⟨hx.1, hx.2.trans hmb⟩
    have hright : Icc m b ⊆ Icc a b := fun _ hx => ⟨ham.trans hx.1, hx.2⟩
    have hl := ih ham (fun x hx => hf x (hleft hx)) (fun x hx => hf₁ x (hleft hx))
      (hg.mono hleft) (fun x hx => hcurv x (hleft hx))
    have hr := ih hmb (fun x hx => hf x (hright hx)) (fun x hx => hf₁ x (hright hx))
      (hg.mono hright) (fun x hx => hcurv x (hright hx))
    have hfl : IntervalIntegrable f volume a m :=
      ContinuousOn.intervalIntegrable_of_Icc ham
        (fun x hx => (hf x (hleft hx)).continuousAt.continuousWithinAt)
    have hfr : IntervalIntegrable f volume m b :=
      ContinuousOn.intervalIntegrable_of_Icc hmb
        (fun x hx => (hf x (hright hx)).continuousAt.continuousWithinAt)
    have hsplit : trapezoidAverage f (n + 1) a b - (∫ x in a..b, f x) =
        (trapezoidAverage f n a m - (∫ x in a..m, f x)) +
        (trapezoidAverage f n m b - (∫ x in m..b, f x)) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hfl hfr]
      simp only [trapezoidAverage, rectangles]
      change
        (rectangles false f n a m + rectangles false f n m b +
          (rectangles true f n a m + rectangles true f n m b)) / 2 - _ = _
      ring
    have hscale : (1 / 4 : ℝ) ^ n * (m - a) ^ 3 / 12 +
        (1 / 4 : ℝ) ^ n * (b - m) ^ 3 / 12 =
          (1 / 4 : ℝ) ^ (n + 1) * (b - a) ^ 3 / 12 := by
      dsimp [m]
      rw [pow_succ]
      ring
    rw [hsplit, ← hscale]
    simp only [mul_add]
    exact ⟨add_le_add hl.1 hr.1, add_le_add hl.2 hr.2⟩
```

**N1-QS-08 · Composite signed enclosure.** Under the same hypotheses as N1-QS-06, let $`C_n=4^{-n}(b-a)^3/12`, with $`4^{-n}=(1/4)^n`. Then
$$`LC_n\le T_n-I\le UC_n.`

*Proof.* The one-panel result supplies the base case. For the inductive step, both child intervals inherit the derivative, continuity and curvature hypotheses by restriction. The two lower bounds can be added, as can the two upper bounds, because N1-QS-07 says the errors themselves add. The two children have the same width, $`(b-a)/2`, so their two weight factors sum to
$$`\frac{4^{-n}}{12}\left(\left(\frac{b-a}{2}\right)^3+                          \left(\frac{b-a}{2}\right)^3\right) =\frac{4^{-(n+1)}(b-a)^3}{12}=C_{n+1}.`
Factoring out $`L` and $`U` gives the two asserted bounds at depth $`n+1`. Lean generalizes the interval endpoints before induction so the induction hypothesis can be applied to either child. $`\square`

**Lean 4 · N1-QS-08**

```
theorem dyadic_signed_error (n : ℕ) {f f₁ g : ℝ → ℝ} {a b lower upper : ℝ}
    (hab : a ≤ b) (hf : ∀ x ∈ Icc a b, HasDerivAt f (f₁ x) x)
    (hf₁ : ∀ x ∈ Icc a b, HasDerivAt f₁ (g x) x)
    (hg : ContinuousOn g (Icc a b))
    (hcurv : ∀ x ∈ Icc a b, lower ≤ g x ∧ g x ≤ upper) :
    lower * ((1 / 4 : ℝ) ^ n * (b - a) ^ 3 / 12) ≤
        trapezoidAverage f n a b - (∫ x in a..b, f x) ∧
      trapezoidAverage f n a b - (∫ x in a..b, f x) ≤
        upper * ((1 / 4 : ℝ) ^ n * (b - a) ^ 3 / 12) := by
  induction n generalizing a b with
  | zero =>
    simpa using panel_signed_error hab hf hf₁ hg hcurv
  | succ n ih =>
    let m : ℝ := (a + b) / 2
    have ham : a ≤ m := (midpoint_order hab).1
    have hmb : m ≤ b := (midpoint_order hab).2
    have hleft : Icc a m ⊆ Icc a b := fun _ hx => ⟨hx.1, hx.2.trans hmb⟩
    have hright : Icc m b ⊆ Icc a b := fun _ hx => ⟨ham.trans hx.1, hx.2⟩
    have hl := ih ham (fun x hx => hf x (hleft hx)) (fun x hx => hf₁ x (hleft hx))
      (hg.mono hleft) (fun x hx => hcurv x (hleft hx))
    have hr := ih hmb (fun x hx => hf x (hright hx)) (fun x hx => hf₁ x (hright hx))
      (hg.mono hright) (fun x hx => hcurv x (hright hx))
    have hfl : IntervalIntegrable f volume a m :=
      ContinuousOn.intervalIntegrable_of_Icc ham
        (fun x hx => (hf x (hleft hx)).continuousAt.continuousWithinAt)
    have hfr : IntervalIntegrable f volume m b :=
      ContinuousOn.intervalIntegrable_of_Icc hmb
        (fun x hx => (hf x (hright hx)).continuousAt.continuousWithinAt)
    have hsplit : trapezoidAverage f (n + 1) a b - (∫ x in a..b, f x) =
        (trapezoidAverage f n a m - (∫ x in a..m, f x)) +
        (trapezoidAverage f n m b - (∫ x in m..b, f x)) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hfl hfr]
      simp only [trapezoidAverage, rectangles]
      change
        (rectangles false f n a m + rectangles false f n m b +
          (rectangles true f n a m + rectangles true f n m b)) / 2 - _ = _
      ring
    have hscale : (1 / 4 : ℝ) ^ n * (m - a) ^ 3 / 12 +
        (1 / 4 : ℝ) ^ n * (b - m) ^ 3 / 12 =
          (1 / 4 : ℝ) ^ (n + 1) * (b - a) ^ 3 / 12 := by
      dsimp [m]
      rw [pow_succ]
      ring
    rw [hsplit, ← hscale]
    simp only [mul_add]
    exact ⟨add_le_add hl.1 hr.1, add_le_add hl.2 hr.2⟩
```

**N1-QS-08A · Enclosure for the integral.** This enclosure describes the signed error using $`[LC_n,UC_n]`. The enclosure for the integral itself is $`[T_n-UC_n,T_n-LC_n]`, obtained by solving the two inequalities for $`I`. Reversing the sign on subtracting the error also exchanges the roles of the lower and upper curvature bounds. An arithmetic error in the reported $`T_n` can be charged separately as in [N1-QD-E2](MathBooks/Studies/CalculusProofCompanion/index.html#Exercise-N1-QD-E2).

**Lean 4 · N1-QS-08A**

```
theorem signed_integral_enclosure (n : ℕ) {f f₁ g : ℝ → ℝ} {a b lower upper : ℝ}
    (hab : a ≤ b) (hf : ∀ x ∈ Icc a b, HasDerivAt f (f₁ x) x)
    (hf₁ : ∀ x ∈ Icc a b, HasDerivAt f₁ (g x) x)
    (hg : ContinuousOn g (Icc a b))
    (hcurv : ∀ x ∈ Icc a b, lower ≤ g x ∧ g x ≤ upper) :
    trapezoidAverage f n a b - upper * ((1 / 4 : ℝ) ^ n * (b - a) ^ 3 / 12) ≤
        (∫ x in a..b, f x) ∧
      (∫ x in a..b, f x) ≤
        trapezoidAverage f n a b - lower * ((1 / 4 : ℝ) ^ n * (b - a) ^ 3 / 12) := by
  obtain ⟨hl, hu⟩ := dyadic_signed_error n hab hf hf₁ hg hcurv
  exact ⟨by linarith only [hu], by linarith only [hl]⟩
```

## Worked example. A bowl without monotonicity

**N1-QS-09 · The monotone certificate is inapplicable.** For $`f(x)=x^2` on $`[-1,1]`, compare $`-1` with $`0` to disprove nondecreasing behavior: $`1>0`. Compare $`0` with $`1` to disprove nonincreasing behavior: $`0<1`. The two failures correspond to the two comparisons in the Lean proof.

**Lean 4 · N1-QS-09**

```
theorem square_on_symmetric_interval :
    ¬ MonotoneOn (fun x : ℝ => x ^ 2) (Icc (-1) 1) ∧
      ¬ AntitoneOn (fun x : ℝ => x ^ 2) (Icc (-1) 1) := by
  have hleft : (-1 : ℝ) ∈ Icc (-1) 1 := by constructor <;> norm_num
  have hmid : (0 : ℝ) ∈ Icc (-1) 1 := by constructor <;> norm_num
  have hright : (1 : ℝ) ∈ Icc (-1) 1 := by constructor <;> norm_num
  constructor
  · intro hm
    have h := hm hleft hmid (by norm_num : (-1 : ℝ) ≤ 0)
    norm_num at h
  · intro hm
    have h := hm hmid hright (by norm_num : (0 : ℝ) ≤ 1)
    norm_num at h
```

**N1-QS-10 · The signed certificate can be exact.** Differentiating $`x^2` gives $`2x`, whose derivative is the continuous function $`2`. Take $`L=U=2`. The two bounds coincide at every depth, proving $`T_n-I=2C_n`. This predicts an error of $`2(2^3/12)=4/3` at depth $`0` and $`1/3` at depth $`1`.

**Lean 4 · N1-QS-10**

```
theorem square_signed_certificate (n : ℕ) :
    trapezoidAverage (fun x : ℝ => x ^ 2) n (-1) 1 -
        (∫ x in (-1 : ℝ)..1, x ^ 2) = 2 * ((1 / 4 : ℝ) ^ n * (1 - (-1)) ^ 3 / 12) := by
  have hf : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    intro x _
    simpa using (hasDerivAt_pow 2 x)
  have hf₁ : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
    intro x _
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul (2 : ℝ)
  have hg : ContinuousOn (fun _ : ℝ => (2 : ℝ)) (Icc (-1) 1) :=
    continuous_const.continuousOn
  have h := dyadic_signed_error n (by norm_num : (-1 : ℝ) ≤ 1) hf hf₁ hg
    (fun _ _ => ⟨le_rfl, le_rfl⟩ : ∀ x ∈ Icc (-1 : ℝ) 1, (2 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 2)
  exact le_antisymm h.2 h.1
```

**N1-QS-10/direct · Direct calculation.** The antiderivative $`x^3/3` gives $`I=2/3`. The original panel of width $`2` samples height $`1` at both endpoints and gives $`T_0=2`. The two child panels have width $`1` and endpoint heights $`1,0` and $`0,1`, giving $`T_1=1/2+1/2=1`. Subtracting $`2/3` gives $`4/3` and $`1/3` respectively. The Lean example computes the integral and the trapezoid estimates independently, leaving the composite theorem available as a separate proof of the predicted values.

**Lean 4 · N1-QS-10/direct**

```
theorem square_signed_example :
    trapezoidAverage (fun x : ℝ => x ^ 2) 0 (-1) 1 -
        (∫ x in (-1 : ℝ)..1, x ^ 2) = 4 / 3 ∧
      trapezoidAverage (fun x : ℝ => x ^ 2) 1 (-1) 1 -
        (∫ x in (-1 : ℝ)..1, x ^ 2) = 1 / 3 := by
  rw [integral_pow]
  constructor <;> norm_num [trapezoidAverage, rectangles]
```

## Exercises

### Exercise N1-QS-E1

★★ · Direction of the bias. Under the derivative and continuity hypotheses of this lesson, suppose $`L\le g(x)\le0` throughout $`[a,b]` for a specified real number $`L`. Show that every $`T_n` is a lower estimate of the integral.

*Hint 1.* Identify the upper curvature bound in the composite enclosure.

*Hint 2.* Put that value into the upper error inequality and isolate $`T_n`.

[Solution N1-QS-E1](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-N1-QS-E1)

### Exercise N1-QS-E2

★★★ · An exact accumulation. Let $`f(x)=p x+q` on $`[a,b]`, where $`p,q` are real. Use the signed enclosure to show $`T_n=I` for every $`n`. Include a constant rate and a zero-width interval in your argument.

*Hint 1.* Differentiate twice. The sign of $`p` does not enter the second derivative.

*Hint 2.* Use the same lower and upper curvature bound.

[Solution N1-QS-E2](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-N1-QS-E2)

### Solution N1-QS-E1

[Exercise N1-QS-E1](MathBooks/Studies/CalculusProofCompanion/index.html#Exercise-N1-QS-E1). Take $`U=0` and use N1-QS-08. Its right inequality is $`T_n-I\le 0\cdot C_n=0`. Adding $`I` to both sides gives $`T_n\le I`. Taking the absolute value at the start would erase the sign needed for this conclusion. $`\square`

**Lean 4 · N1-QS-E1**

```
theorem concave_underestimate (n : ℕ) {f f₁ g : ℝ → ℝ} {a b lower : ℝ}
    (hab : a ≤ b) (hf : ∀ x ∈ Icc a b, HasDerivAt f (f₁ x) x)
    (hf₁ : ∀ x ∈ Icc a b, HasDerivAt f₁ (g x) x)
    (hg : ContinuousOn g (Icc a b))
    (hcurv : ∀ x ∈ Icc a b, lower ≤ g x ∧ g x ≤ 0) :
    trapezoidAverage f n a b ≤ (∫ x in a..b, f x) := by
  have h := (dyadic_signed_error n hab hf hf₁ hg hcurv).2
  exact sub_nonpos.mp (by simpa only [zero_mul] using h)
```

### Solution N1-QS-E2

[Exercise N1-QS-E2](MathBooks/Studies/CalculusProofCompanion/index.html#Exercise-N1-QS-E2). Differentiating $`px+q` gives $`p`, and differentiating the constant $`p` gives the continuous second derivative $`0`. Set both curvature bounds to zero in N1-QS-08. The enclosed error is simultaneously nonnegative and nonpositive, hence zero. This argument permits $`p=0`, because the second derivative remains zero. It also permits $`a=b`, because N1-QS-08 includes equality of the endpoints. Lean proves the two derivative premises for the affine rate before using the two sides of the error bound. $`\square`

**Lean 4 · N1-QS-E2**

```
theorem affine_exact (n : ℕ) {a b : ℝ} (hab : a ≤ b) (p q : ℝ) :
    trapezoidAverage (fun x : ℝ => p * x + q) n a b =
      (∫ x in a..b, p * x + q) := by
  have hf : ∀ x ∈ Icc a b, HasDerivAt (fun y : ℝ => p * y + q) p x := by
    intro x _
    simpa only [mul_one] using (((hasDerivAt_id' x).const_mul p).add_const q)
  have hg : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Icc a b) :=
    continuous_const.continuousOn
  have h := dyadic_signed_error n hab hf (fun x _ => hasDerivAt_const x p) hg
    (fun _ _ => ⟨le_rfl, le_rfl⟩ : ∀ x ∈ Icc a b, (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 0)
  rw [zero_mul] at h
  exact sub_eq_zero.mp (le_antisymm h.2 h.1)
```

## Reading notes

- The [Real Analysis reading](https://aitobit.github.io/math-books/read/real-analysis/) introduces trapezoidal quadrature in §75 and evaluates the positive square-function bias on $`[0,1]`. The symmetric-panel example above removes monotonicity and illustrates a two-sided certificate based on curvature.
- Duc-Tam Nguyen, *Math 3.0, Volume N1: Calculus*, v0.1.90 (2026), §13.5, gives the standard absolute-error treatment. The [reading’s license](https://creativecommons.org/licenses/by-nc-sa/4.0/) is CC BY-NC-SA 4.0.
- The [pinned Mathlib integration-by-parts source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/IntegrationByParts.lean) supplies the interval integration-by-parts lemma. The manuscript derives the signed identity and estimates from it.

The Lean replay and listing extraction are pending.
-/

/-!
# Integrating across a change of curvature

The preceding lesson gave a signed trapezoid error bound from two bounds on the second derivative. Here a single interval contains a concave stretch followed by a convex one. Where should we place the breakpoints, and how should we spend an extra refinement? We will combine separate intervals of possible error. Our decision will depend on the widths of those intervals and on the panel lengths.

**Prerequisites.** Use the interval integral of a continuous function, additivity of integrals over adjacent intervals, and the signed dyadic bound N1-QS-08 from [the preceding lesson](MathBooks/Studies/CalculusProofCompanion/index.html#Which-side-of-the-integral-is-the-trapezoid-on___). A *block* below is a closed subinterval of the original interval. On each block we use a dyadic mesh: depth $`n` means bisecting every panel $`n` times, then adding the endpoint trapezoids. Different blocks may use different depths.

After this lesson you should be able to compose certificates without dropping their signs, turn a signed error range into an estimate and a radius, and compare the benefit of refining two different blocks.

## A certificate for one block

**N1-QC-01 · The scale.** For a depth $`n\ge0` on an ordered block $`[a,b]`, write
$$`C_n(a,b)=\frac{(b-a)^3}{12\cdot4^n}.`
It is the factor that multiplies a curvature bound to give a bound in units of area. Lean writes the factor as $`(1/4)^n(b-a)^3/12` in the definition of *curvatureScale*.

**Lean 4 · N1-QC-01**

```
noncomputable def curvatureScale (n : ℕ) (a b : ℝ) : ℝ :=
  (1 / 4 : ℝ) ^ n * (b - a) ^ 3 / 12
```

**N1-QC-02 · The signed certificate.** Let $`f` be interval integrable, $`S` an estimate, and $`\ell,u` two real numbers. A certificate on $`[a,b]` consists of the integrability of $`f` there and the two inequalities
$$`\ell\le S-\int_a^b f(x)\,dx\le u.`
We use the convention “estimate minus integral” throughout. **N1-QC-02A.** Thus the same certificate gives $`S-u\le\int_a^b f\le S-\ell`, by subtracting each inequality from $`S`. Lean proves this conversion in `SignedCertificate.integral_bounds`. The definition records integrability because we will need that premise when removing a shared endpoint. Lean's *SignedCertificate* has one field for each of the three premises.

**Lean 4 · N1-QC-02**

```
structure SignedCertificate (f : ℝ → ℝ) (a b estimate lower upper : ℝ) : Prop where
  integrable : IntervalIntegrable f volume a b
  lower_le : lower ≤ estimate - (∫ x in a..b, f x)
  le_upper : estimate - (∫ x in a..b, f x) ≤ upper
```

**Lean 4 · N1-QC-02A**

```
theorem SignedCertificate.integral_bounds {f : ℝ → ℝ} {a b s lower upper : ℝ}
    (cert : SignedCertificate f a b s lower upper) :
    s - upper ≤ (∫ x in a..b, f x) ∧ (∫ x in a..b, f x) ≤ s - lower := by
  exact ⟨by linarith only [cert.le_upper], by linarith only [cert.lower_le]⟩
```

**N1-QC-03 · Constructing a block certificate.** Suppose $`a\le b`, $`f` has derivative $`f_1` at each point of $`[a,b]`, $`f_1` has continuous derivative $`g` there, and $`L\le g(x)\le U` throughout $`[a,b]`. Differentiability gives continuity of $`f` at each point and hence continuity on the block. The function is therefore interval integrable. The signed dyadic bound gives the other two fields, with estimate $`T_n`, lower bound $`LC_n(a,b)`, and upper bound $`UC_n(a,b)`. The Lean proof `dyadic_certificate` explicitly obtains continuity before applying the previous bound. $`\square`

**Lean 4 · N1-QC-03**

```
theorem dyadic_certificate (n : ℕ) {f f₁ g : ℝ → ℝ} {a b lower upper : ℝ}
    (hab : a ≤ b) (hf : ∀ x ∈ Icc a b, HasDerivAt f (f₁ x) x)
    (hf₁ : ∀ x ∈ Icc a b, HasDerivAt f₁ (g x) x)
    (hg : ContinuousOn g (Icc a b))
    (hcurv : ∀ x ∈ Icc a b, lower ≤ g x ∧ g x ≤ upper) :
    SignedCertificate f a b (trapezoidAverage f n a b)
      (lower * curvatureScale n a b) (upper * curvatureScale n a b) := by
  have hfcont : ContinuousOn f (Icc a b) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hb := dyadic_signed_error n hab hf hf₁ hg hcurv
  exact ⟨ContinuousOn.intervalIntegrable_of_Icc hab hfcont, hb.1, hb.2⟩
```

## How adjacent certificates combine

**N1-QC-04 · Composition.** Suppose that the left block $`[a,b]` has a certificate with estimate $`S_1` and error bounds $`[\ell_1,u_1]`, and that the right block $`[b,c]` has one with estimate $`S_2` and bounds $`[\ell_2,u_2]`. A certificate on $`[a,c]` has estimate $`S_1+S_2` and bounds $`[\ell_1+\ell_2,u_1+u_2]`.

**Proof.** Integrability on the two adjacent blocks gives integrability on the combined interval. **N1-QC-04A.** Additivity gives
$$`(S_1+S_2)-\int_a^c f  =\left(S_1-\int_a^b f\right)+\left(S_2-\int_b^c f\right).`
Add the two lower inequalities and, separately, the two upper inequalities. Substituting the displayed equality puts the two sums around the combined error. The proof in *SignedCertificate.append* mirrors this order. The shared point must be the same endpoint in both certificates for the integrals to add in this way. $`\square`

**Lean 4 · N1-QC-04**

```
theorem SignedCertificate.append {f : ℝ → ℝ}
    {a b c s t lo₁ hi₁ lo₂ hi₂ : ℝ}
    (left : SignedCertificate f a b s lo₁ hi₁)
    (right : SignedCertificate f b c t lo₂ hi₂) :
    SignedCertificate f a c (s + t) (lo₁ + lo₂) (hi₁ + hi₂) := by
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    left.integrable right.integrable
  have herr :
      s + t - (∫ x in a..c, f x) =
        (s - (∫ x in a..b, f x)) + (t - (∫ x in b..c, f x)) := by
    rw [← hadd]
    ring
  refine ⟨left.integrable.trans right.integrable, ?_, ?_⟩
  · rw [herr]
    exact add_le_add left.lower_le right.lower_le
  · rw [herr]
    exact add_le_add left.le_upper right.le_upper
```

**Lean 4 · N1-QC-04A**

```
theorem SignedCertificate.append {f : ℝ → ℝ}
    {a b c s t lo₁ hi₁ lo₂ hi₂ : ℝ}
    (left : SignedCertificate f a b s lo₁ hi₁)
    (right : SignedCertificate f b c t lo₂ hi₂) :
    SignedCertificate f a c (s + t) (lo₁ + lo₂) (hi₁ + hi₂) := by
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    left.integrable right.integrable
  have herr :
      s + t - (∫ x in a..c, f x) =
        (s - (∫ x in a..b, f x)) + (t - (∫ x in b..c, f x)) := by
    rw [← hadd]
    ring
  refine ⟨left.integrable.trans right.integrable, ?_, ?_⟩
  · rw [herr]
    exact add_le_add left.lower_le right.lower_le
  · rw [herr]
    exact add_le_add left.le_upper right.le_upper
```

**N1-QC-05 · A centered estimate.** Suppose $`\ell\le S-I\le u` for the integral $`I`. Report $`S-(\ell+u)/2` and take the radius $`(u-\ell)/2`. Subtracting $`(\ell+u)/2` from both sides of the error range gives
$$`-\frac{u-\ell}{2}  \le S-\frac{\ell+u}{2}-I  \le\frac{u-\ell}{2}.`
This is the asserted absolute error bound. In *SignedCertificate.centered*, the absolute-value bound is opened into the same pair of inequalities. $`\square`

**Lean 4 · N1-QC-05**

```
theorem SignedCertificate.centered {f : ℝ → ℝ} {a b s lower upper : ℝ}
    (cert : SignedCertificate f a b s lower upper) :
    |(s - (lower + upper) / 2) - (∫ x in a..b, f x)| ≤
      (upper - lower) / 2 := by
  apply abs_le.mpr
  exact ⟨by linarith only [cert.lower_le], by linarith only [cert.le_upper]⟩
```

**N1-QC-06 · Using coarser bounds.** If $`\ell'\le\ell` and $`u\le u'`, chaining inequalities on both sides gives the certificate $`[\ell',u']` for the same estimate. The integrability field is independent of the two error bounds. The Lean proof *SignedCertificate.widen* uses both chains directly. $`\square`

**Lean 4 · N1-QC-06**

```
theorem SignedCertificate.widen {f : ℝ → ℝ} {a b s lower upper lo hi : ℝ}
    (cert : SignedCertificate f a b s lower upper)
    (hl : lo ≤ lower) (hu : upper ≤ hi) :
    SignedCertificate f a b s lo hi :=
  ⟨cert.integrable, hl.trans cert.lower_le, cert.le_upper.trans hu⟩
```

## Worked example · A cubic with unequal refinement

We want a certified integral of $`f(x)=x^3` over $`[-2,1]`. The second derivative $`g(x)=6x` changes sign at zero. Use depth $`1` on $`[-2,0]` and depth $`0` on $`[0,1]`.

![Number line with quadrature nodes at minus two, minus one, zero and one. The two left panels share bounds minus twelve and zero on curvature. The right panel has bounds zero and six.](../../library/04-undergraduate/analysis/N1/draft/figures/quadrature-split.svg)

*Figure N1-QC-F1. Sample locations and curvature ranges for the split at zero. Tick marks are equally spaced. The labels above the line describe whole blocks, not sampled curvature values.*

**N1-QC-07 · Derivatives and local ranges.** The power rule gives $`f_1(x)=3x^2`, and applying the power and constant-multiple rules again gives $`g(x)=6x`, a continuous linear function. **N1-QC-07A.** Multiplying $`-2\le x\le0` by the positive constant $`6` gives $`-12\le 6x\le0`. Multiplying $`0\le x\le1` by the same constant gives $`0\le 6x\le6`. The formal proof of the derivatives is `cubic_derivatives`. The range comparisons are inside `cubic_split_certificate`.

**Lean 4 · N1-QC-07**

```
theorem cubic_derivatives (x : ℝ) :
    HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x ∧
      HasDerivAt (fun y : ℝ => 3 * y ^ 2) (6 * x) x := by
  constructor
  · exact hasDerivAt_pow 3 x
  · convert (hasDerivAt_pow 2 x).const_mul (3 : ℝ) using 1
    ring
```

**Lean 4 · N1-QC-07A**

```
theorem cubic_split_certificate (leftDepth rightDepth : ℕ) :
    SignedCertificate (fun x : ℝ => x ^ 3) (-2) 1
      (trapezoidAverage (fun x : ℝ => x ^ 3) leftDepth (-2) 0 +
        trapezoidAverage (fun x : ℝ => x ^ 3) rightDepth 0 1)
      ((-12) * curvatureScale leftDepth (-2) 0) (6 * curvatureScale rightDepth 0 1) := by
  have hg : Continuous (fun x : ℝ => 6 * x) := continuous_const.mul continuous_id
  have left := dyadic_certificate (f := fun x : ℝ => x ^ 3) leftDepth
    (by norm_num : (-2 : ℝ) ≤ 0) (fun x _ => (cubic_derivatives x).1)
    (fun x _ => (cubic_derivatives x).2) hg.continuousOn
    (fun x hx => show (-12 : ℝ) ≤ 6 * x ∧ 6 * x ≤ 0 from
      ⟨by linarith only [hx.1], by linarith only [hx.2]⟩)
  have right := dyadic_certificate (f := fun x : ℝ => x ^ 3) rightDepth
    (by norm_num : (0 : ℝ) ≤ 1) (fun x _ => (cubic_derivatives x).1)
    (fun x _ => (cubic_derivatives x).2) hg.continuousOn
    (fun x hx => show (0 : ℝ) ≤ 6 * x ∧ 6 * x ≤ 6 from
      ⟨by linarith only [hx.1], by linarith only [hx.2]⟩)
  simpa only [zero_mul, add_zero, zero_add] using left.append right
```

**N1-QC-08 · Local signed error.** **N1-QC-08A.** On the left block, $`C_1(-2,0)=2^3/(12\cdot4)=1/6`, so the error lies in $`[-12/6,0]=[-2,0]`. On the right, $`C_0(0,1)=1/12`, so the error lies in $`[0,6/12]=[0,1/2]`. Composition gives $`[-2,1/2]` for the error of the sum. The two signs alone do not tell us the sign of that sum. `cubic_split_certificate` establishes the composed bound with both depths as parameters. `cubic_split_enclosure` substitutes the chosen depths and evaluates the constants.

**Lean 4 · N1-QC-08**

```
theorem cubic_split_certificate (leftDepth rightDepth : ℕ) :
    SignedCertificate (fun x : ℝ => x ^ 3) (-2) 1
      (trapezoidAverage (fun x : ℝ => x ^ 3) leftDepth (-2) 0 +
        trapezoidAverage (fun x : ℝ => x ^ 3) rightDepth 0 1)
      ((-12) * curvatureScale leftDepth (-2) 0) (6 * curvatureScale rightDepth 0 1) := by
  have hg : Continuous (fun x : ℝ => 6 * x) := continuous_const.mul continuous_id
  have left := dyadic_certificate (f := fun x : ℝ => x ^ 3) leftDepth
    (by norm_num : (-2 : ℝ) ≤ 0) (fun x _ => (cubic_derivatives x).1)
    (fun x _ => (cubic_derivatives x).2) hg.continuousOn
    (fun x hx => show (-12 : ℝ) ≤ 6 * x ∧ 6 * x ≤ 0 from
      ⟨by linarith only [hx.1], by linarith only [hx.2]⟩)
  have right := dyadic_certificate (f := fun x : ℝ => x ^ 3) rightDepth
    (by norm_num : (0 : ℝ) ≤ 1) (fun x _ => (cubic_derivatives x).1)
    (fun x _ => (cubic_derivatives x).2) hg.continuousOn
    (fun x hx => show (0 : ℝ) ≤ 6 * x ∧ 6 * x ≤ 6 from
      ⟨by linarith only [hx.1], by linarith only [hx.2]⟩)
  simpa only [zero_mul, add_zero, zero_add] using left.append right
```

**Lean 4 · N1-QC-08A**

```
theorem cubic_split_enclosure :
    (-5 : ℝ) ≤ (∫ x in (-2 : ℝ)..1, x ^ 3) ∧
      (∫ x in (-2 : ℝ)..1, x ^ 3) ≤ -5 / 2 ∧
      |(-15 / 4 : ℝ) - (∫ x in (-2 : ℝ)..1, x ^ 3)| ≤ 5 / 4 := by
  have low : (-12 : ℝ) * curvatureScale 1 (-2) 0 = -2 := by norm_num [curvatureScale]
  have high : (6 : ℝ) * curvatureScale 0 0 1 = 1 / 2 := by norm_num [curvatureScale]
  have typed : SignedCertificate (fun x : ℝ => x ^ 3) (-2) 1 (-9 / 2) (-2) (1 / 2) := by
    simpa only [cubic_split_values.1, low, high] using cubic_split_certificate 1 0
  have hb := typed.integral_bounds
  have hc := typed.centered
  have left : (-9 / 2 : ℝ) - 1 / 2 = -5 := by norm_num
  have right : (-9 / 2 : ℝ) - (-2) = -5 / 2 := by norm_num
  have center : (-9 / 2 : ℝ) - (-2 + 1 / 2) / 2 = -15 / 4 := by norm_num
  have radius : (1 / 2 - (-2) : ℝ) / 2 = 5 / 4 := by norm_num
  rw [left, right] at hb
  rw [center, radius] at hc
  exact ⟨hb.1, hb.2, hc⟩
```

**N1-QC-09 · The samples and an independent check.** **N1-QC-09A.** The three unit-width panels have endpoint heights $`(-8,-1)`, $`(-1,0)`, and $`(0,1)`. Their areas are $`-9/2,-1/2,1/2`, with sum $`S=-9/2`. Independently, the power integral gives $`I=[x^4/4]_{-2}^1=(1-16)/4=-15/4`. The actual signed error is $`S-I=-3/4`. Lean evaluates the three panel contributions in `cubic_panel_values`, then computes the sum and the power integral independently in `cubic_split_values`.

**Lean 4 · N1-QC-09**

```
theorem cubic_split_values :
    trapezoidAverage (fun x : ℝ => x ^ 3) 1 (-2) 0 +
        trapezoidAverage (fun x : ℝ => x ^ 3) 0 0 1 = -9 / 2 ∧
      (∫ x in (-2 : ℝ)..1, x ^ 3) = -15 / 4 ∧
      trapezoidAverage (fun x : ℝ => x ^ 3) 1 (-2) 0 +
        trapezoidAverage (fun x : ℝ => x ^ 3) 0 0 1 - (∫ x in (-2 : ℝ)..1, x ^ 3) =
        -3 / 4 := by
  have hs : trapezoidAverage (fun x : ℝ => x ^ 3) 1 (-2) 0 +
      trapezoidAverage (fun x : ℝ => x ^ 3) 0 0 1 = -9 / 2 := by
    norm_num [trapezoidAverage, rectangles]
  have hi : (∫ x in (-2 : ℝ)..1, x ^ 3) = -15 / 4 := by
    rw [integral_pow]
    norm_num
  exact ⟨hs, hi, by rw [hs, hi]; norm_num⟩
```

**Lean 4 · N1-QC-09A**

```
theorem cubic_panel_values :
    trapezoidAverage (fun x : ℝ => x ^ 3) 0 (-2) (-1) = -9 / 2 ∧
      trapezoidAverage (fun x : ℝ => x ^ 3) 0 (-1) 0 = -1 / 2 ∧
      trapezoidAverage (fun x : ℝ => x ^ 3) 0 0 1 = 1 / 2 := by
  norm_num [trapezoidAverage, rectangles]
```

**N1-QC-10 · Converting the certificate.** From $`S=-9/2` and $`[\ell,u]=[-2,1/2]` we get $`[S-u,S-\ell]=[-5,-5/2]`. The midpoint correction uses $`(\ell+u)/2=-3/4` and gives $`-15/4` with radius $`(u-\ell)/2=5/4`. Its exact agreement with the integral in this example is established independently by N1-QC-09. The error bound required only derivative ranges and samples.

**Lean 4 · N1-QC-10**

```
theorem cubic_split_enclosure :
    (-5 : ℝ) ≤ (∫ x in (-2 : ℝ)..1, x ^ 3) ∧
      (∫ x in (-2 : ℝ)..1, x ^ 3) ≤ -5 / 2 ∧
      |(-15 / 4 : ℝ) - (∫ x in (-2 : ℝ)..1, x ^ 3)| ≤ 5 / 4 := by
  have low : (-12 : ℝ) * curvatureScale 1 (-2) 0 = -2 := by norm_num [curvatureScale]
  have high : (6 : ℝ) * curvatureScale 0 0 1 = 1 / 2 := by norm_num [curvatureScale]
  have typed : SignedCertificate (fun x : ℝ => x ^ 3) (-2) 1 (-9 / 2) (-2) (1 / 2) := by
    simpa only [cubic_split_values.1, low, high] using cubic_split_certificate 1 0
  have hb := typed.integral_bounds
  have hc := typed.centered
  have left : (-9 / 2 : ℝ) - 1 / 2 = -5 := by norm_num
  have right : (-9 / 2 : ℝ) - (-2) = -5 / 2 := by norm_num
  have center : (-9 / 2 : ℝ) - (-2 + 1 / 2) / 2 = -15 / 4 := by norm_num
  have radius : (1 / 2 - (-2) : ℝ) / 2 = 5 / 4 := by norm_num
  rw [left, right] at hb
  rw [center, radius] at hc
  exact ⟨hb.1, hb.2, hc⟩
```

**N1-QC-11 · Comparing the same samples with a global range.** The coarser curvature bounds $`-12\le6x\le6` apply on each block. Using them, the scale is $`1/6+1/12=1/4`, and the combined error range is $`[-12/4,6/4]=[-3,3/2]`. This strictly contains the local range $`[-2,1/2]` because $`-3<-2` and $`1/2<3/2`. Thus the improvement comes from supplying separate bounds. The sample locations and trapezoid estimate are identical. `cubic_coarse_budget` checks the two endpoints and the two strict comparisons.

**Lean 4 · N1-QC-11**

```
theorem cubic_coarse_budget :
    (-12 : ℝ) * (curvatureScale 1 (-2) 0 + curvatureScale 0 0 1) = -3 ∧
      6 * (curvatureScale 1 (-2) 0 + curvatureScale 0 0 1) = (3 / 2 : ℝ) ∧
      (-3 : ℝ) < -2 ∧ (1 / 2 : ℝ) < 3 / 2 := by
  norm_num [curvatureScale]
```

## Exercises

### Exercise N1-QC-E1

★ · Inserting a zero-width block. For a real function $`f` and a point $`a`, show that the depth-zero trapezoid on $`[a,a]`, the integral there, and the factor $`C_n(a,a)` for any depth $`n` all vanish. Use the definitions, including the zero-width case of the oriented integral.

*Hint 1.* Both endpoint samples are multiplied by the panel width.

*Hint 2.* The two primitive endpoints of the interval integral coincide, so the two contributions in its oriented definition cancel.

[Solution N1-QC-E1](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-N1-QC-E1)

### Exercise N1-QC-E2

★★ · Oddness on an asymmetric mesh. Show that $`x^3` has integral zero over $`[-1,1]` but its composite trapezoid estimate is $`-3/16` if the depths on $`[-1,0]` and $`[0,1]` are $`0` and $`1`, respectively. Explain which hypothesis a symmetry argument for the sampled sum would require.

*Hint 1.* The nodes on the right are $`0,1/2,1`.

*Hint 2.* Use the same power integral on the whole interval that was used in the worked example.

[Solution N1-QC-E2](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-N1-QC-E2)

### Exercise N1-QC-E3

★★★ · Spend one level of refinement. Start from the depths $`(1,0)` in the worked example. Using the same curvature bounds, compare the certified radii for depths $`(2,0)` and $`(1,1)`. Choose the smaller radius under this restriction of one extra level in one block.

*Hint 1.* Each extra depth divides that block's curvature factor by $`4`.

*Hint 2.* Recompute the signed range before taking half of its width.

[Solution N1-QC-E3](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-N1-QC-E3)

### Solution N1-QC-E1

[Exercise N1-QC-E1](MathBooks/Studies/CalculusProofCompanion/index.html#Exercise-N1-QC-E1). The depth-zero trapezoid is $`(a-a)(f(a)+f(a))/2=0`. The oriented integral is a difference of two integrals over the same empty half-open interval, so it is zero for every $`f`. The scale is $`(a-a)^3/(12\cdot4^n)=0`, since the denominator is positive and the numerator vanishes. The formal solution is `zero_width_panel`. $`\square`

**Lean 4 · N1-QC-E1**

```
theorem zero_width_panel (f : ℝ → ℝ) (a : ℝ) :
    trapezoidAverage f 0 a a = 0 ∧ (∫ x in a..a, f x) = 0 ∧
      ∀ n : ℕ, curvatureScale n a a = 0 := by
  refine ⟨?_, intervalIntegral.integral_same, ?_⟩
  · simp [trapezoidAverage, rectangles]
  · intro n
    simp [curvatureScale]
```

### Solution N1-QC-E2

[Exercise N1-QC-E2](MathBooks/Studies/CalculusProofCompanion/index.html#Exercise-N1-QC-E2). The trapezoid on $`[-1,0]` gives $`-1/2`. The right-hand panels have width $`1/2`, with successive heights $`0,1/8,1`. Their combined contribution is $`(0+1/8+1/8+1)/4=5/16`. Adding the left contribution gives $`-3/16`. The exact integral is $`(1^4-(-1)^4)/4=0`. The reflected right-hand node $`1/2` has no counterpart at $`-1/2` on this mesh. Pairwise cancellation of weighted samples would require both reflected nodes and matching weights. Lean computes the sample sum and integral in `cubic_asymmetric_mesh`. $`\square`

**Lean 4 · N1-QC-E2**

```
theorem cubic_asymmetric_mesh :
    trapezoidAverage (fun x : ℝ => x ^ 3) 0 (-1) 0 +
        trapezoidAverage (fun x : ℝ => x ^ 3) 1 0 1 = -3 / 16 ∧
      (∫ x in (-1 : ℝ)..1, x ^ 3) = 0 := by
  constructor
  · norm_num [trapezoidAverage, rectangles]
  · rw [integral_pow]
    norm_num
```

### Solution N1-QC-E3

[Exercise N1-QC-E3](MathBooks/Studies/CalculusProofCompanion/index.html#Exercise-N1-QC-E3). With the extra depth on the left, its factor becomes $`1/24`, so the new lower bound is $`-12/24=-1/2`. The upper bound from the right stays at $`1/2`. The radius is $`(1/2-(-1/2))/2=1/2`. With the extra depth on the right, the lower bound stays at $`-2`, while the upper bound becomes $`6/48=1/8`. The radius is $`(1/8+2)/2=17/16>1/2`. Choose the left refinement for the smaller certified radius. This compares the two choices under the stated depth rule. In terms of the number of new panels, the choices use different budgets, since the left block started at depth $`1`. Lean checks both radii and the strict comparison in `cubic_refinement_radii`. $`\square`

**Lean 4 · N1-QC-E3**

```
theorem cubic_refinement_radii :
    (6 * curvatureScale 0 0 1 - (-12) * curvatureScale 2 (-2) 0) / 2 =
        (1 / 2 : ℝ) ∧
      (6 * curvatureScale 1 0 1 - (-12) * curvatureScale 1 (-2) 0) / 2 = 17 / 16 ∧
      (1 / 2 : ℝ) < 17 / 16 := by
  norm_num [curvatureScale]
```

## Notes for further reading

- [Real Analysis, §75](https://aitobit.github.io/math-books/read/real-analysis/) supplies examples of composite quadrature and the usual uniform-mesh setup. This lesson carries distinct signed ranges over adjacent blocks.
- The [pinned Mathlib interval-integral source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean) gives integrability across adjacent intervals and interval-integral additivity. These are the library ingredients in the composition proof.

Complete listing extraction follows the pinned Lean replay and semantic comparison.
-/

/-!
# Spending panels to meet an error tolerance

A controller accumulates a signed rate over two time intervals. It already has a trapezoid table for each interval, with a bound on the second derivative on each block. One extra level of refinement costs more samples on a block whose table is already finer. How should the controller spend a limited budget, and how can it tell whether an answer is accurate enough?

Use the signed certificate and midpoint correction from [Integrating across a change of curvature](MathBooks/Studies/CalculusProofCompanion/index.html#Integrating-across-a-change-of-curvature). Throughout this lesson the block endpoints and their certified curvature ranges stay fixed. Only the dyadic depths change. After the lesson you should be able to compute both the gain in certified accuracy and the cost of a refinement, stop at a requested tolerance, and identify where a comparison of gains per sample is insufficient.

## A radius that can be budgeted

**N1-QR-01 · Block radius.** On a block $`[a,b]`, write $`m\le f''(x)\le M` for the certified range of the second derivative. With $`a\le b`, $`m\le M`, and depth $`n`, the radius contributed by this block is
$$`R_n(a,b;m,M)=\frac{M-m}{2}\,C_n(a,b),  \qquad C_n(a,b)=\frac{(b-a)^3}{12}\left(\frac14\right)^n .`
**N1-QR-01A.** This is half the width of the block's signed error interval, obtained by subtracting $`m C_n` from $`M C_n` and dividing by two. The width is nonnegative because both $`C_n` and $`M-m` are nonnegative. **N1-QR-01B.** It is zero on a collapsed block or when the two curvature bounds coincide. These cases are checked by `blockRadius_nonneg` and `blockRadius_vanishes`.

**Lean 4 · N1-QR-01**

```
noncomputable def blockRadius (n : ℕ) (a b lower upper : ℝ) : ℝ :=
  (upper - lower) * curvatureScale n a b / 2
```

**Lean 4 · N1-QR-01A**

```
theorem blockRadius_nonneg (n : ℕ) {a b lower upper : ℝ}
    (hab : a ≤ b) (hcurv : lower ≤ upper) :
    0 ≤ blockRadius n a b lower upper := by
  have hwidth : 0 ≤ b - a := sub_nonneg.mpr hab
  have hspread : 0 ≤ upper - lower := sub_nonneg.mpr hcurv
  unfold blockRadius curvatureScale
  positivity
```

**Lean 4 · N1-QR-01B**

```
theorem blockRadius_vanishes (n : ℕ) (a b lower upper : ℝ) :
    blockRadius n a a lower upper = 0 ∧ blockRadius n a b lower lower = 0 := by
  simp [blockRadius, curvatureScale]
```

**N1-QR-02 · One level buys three quarters of the old radius.** With the same endpoints and curvature range, $`R_{n+1}=R_n/4`. **N1-QR-02A.** The new factor $`C_{n+1}` equals $`C_n/4` by the power law, and the curvature spread is fixed. Subtract the new radius from the old to obtain a gain of $`3R_n/4`. A zero radius also satisfies these equalities. The Lean proof rewrites the power in `curvatureScale_succ` and then substitutes that identity into `blockRadius_refine`. $`\square`

**Lean 4 · N1-QR-02**

```
theorem blockRadius_refine (n : ℕ) (a b lower upper : ℝ) :
    blockRadius (n + 1) a b lower upper = blockRadius n a b lower upper / 4 ∧
      blockRadius n a b lower upper - blockRadius (n + 1) a b lower upper =
        3 * blockRadius n a b lower upper / 4 := by
  have h : blockRadius (n + 1) a b lower upper = blockRadius n a b lower upper / 4 := by
    unfold blockRadius
    rw [curvatureScale_succ]
    ring
  exact ⟨h, by rw [h]; ring⟩
```

**Lean 4 · N1-QR-02A**

```
theorem curvatureScale_succ (n : ℕ) (a b : ℝ) :
    curvatureScale (n + 1) a b = curvatureScale n a b / 4 := by
  simp only [curvatureScale, pow_succ]
  ring
```

**N1-QR-03 · The whole interval has the sum of the two radii.** For adjacent blocks $`[a,b]`, $`[b,c]`, suppose each satisfies the hypotheses of the signed dyadic theorem, including twice differentiability with a continuous second derivative there. Let $`S` be the sum of the sampled trapezoids and $`\ell,u` the sums of the signed lower and upper error bounds. The corrected value is $`A=S-(\ell+u)/2`. The signed certificate encloses the integral $`I` with $`|A-I|\le R_{\mathrm L}+R_{\mathrm R}`. To see this, append the local certificates, apply the centered bound $`|A-I|\le(u-\ell)/2`, and regroup the difference of the two endpoint sums as the sum of the two local widths. Here $`R_{\mathrm L}` and $`R_{\mathrm R}` denote the local radii at their current depths. Lean carries out these three steps in `dyadic_split_centered`. $`\square`

**Lean 4 · N1-QR-03**

```
theorem dyadic_split_centered {f : ℝ → ℝ} {a b c s t lo₁ hi₁ lo₂ hi₂ : ℝ}
    {n k : ℕ}
    (left : SignedCertificate f a b s
      (lo₁ * curvatureScale n a b) (hi₁ * curvatureScale n a b))
    (right : SignedCertificate f b c t
      (lo₂ * curvatureScale k b c) (hi₂ * curvatureScale k b c)) :
    |(s + t -
        ((lo₁ * curvatureScale n a b + lo₂ * curvatureScale k b c) +
          (hi₁ * curvatureScale n a b + hi₂ * curvatureScale k b c)) / 2) -
      (∫ x in a..c, f x)| ≤ blockRadius n a b lo₁ hi₁ + blockRadius k b c lo₂ hi₂ := by
  have composed := (left.append right).centered
  have regroup :
      (hi₁ * curvatureScale n a b + hi₂ * curvatureScale k b c -
        (lo₁ * curvatureScale n a b + lo₂ * curvatureScale k b c)) / 2 =
        blockRadius n a b lo₁ hi₁ + blockRadius k b c lo₂ hi₂ := by
    unfold blockRadius
    ring
  rw [regroup] at composed
  exact composed
```

**N1-QR-04 · A stopping and rejection test for the bound.** For a tolerance $`\varepsilon\ge0`, $`R_{\mathrm L}+R_{\mathrm R}\le\varepsilon` certifies the current corrected value. If only the left-hand block is refined once, the new test is $`R_{\mathrm L}/4+R_{\mathrm R}\le\varepsilon`. Equivalently, $`3R_{\mathrm L}/4\ge R_{\mathrm L}+R_{\mathrm R}-\varepsilon`, by subtracting the new radius from the old total. Interchanging the blocks gives the right-hand test. A failed test only says that these curvature ranges and depths have failed to certify the tolerance. The integral may still lie close to the corrected sample value.

**Lean 4 · N1-QR-04**

```
theorem refinement_tolerance (left right tolerance : ℝ) :
    (left / 4 + right ≤ tolerance ↔ left + right - tolerance ≤ 3 * left / 4) ∧
    (left + right / 4 ≤ tolerance ↔ left + right - tolerance ≤ 3 * right / 4) := by
  constructor <;> constructor <;> intro h <;> linarith only [h]
```

![Two adjacent blocks. The left has two panels and costs two added midpoint samples to refine once. The right has one panel and costs one added midpoint sample.](../../library/04-undergraduate/analysis/N1/draft/figures/quadrature-refinement.svg)

*Figure N1-QR-1.* Each old panel receives one midpoint. Circles are old nodes. The marked crosses are the new nodes for the corresponding refinement. The geometry is schematic.

## Compare gain and cost

**N1-QR-05 · New panels.** **N1-QR-05A.** At depth zero the panel count is one. Each increase in depth splits every current panel in two. **N1-QR-05B.** Thus the panel count at depth $`n` is $`2^n` by induction, and the number of added panels is $`2^{n+1}-2^n=2^n`. **N1-QR-05C.** For a panel $`[u,v]` with $`u<v`, the midpoint lies strictly between the endpoints because both gaps equal $`(v-u)/2>0`. If a second panel has left endpoint $`w\ge v`, its midpoint is strictly beyond $`w`. Thus the new nodes of distinct panels are distinct, and each falls between consecutive old nodes. A table containing the old nodes uses exactly one new evaluation per old panel. Lean makes the strict order explicit in `midpoint_nodes_distinct`. Skip collapsed blocks when counting operations on distinct nodes. Lean proves the doubling and net increase in `dyadicPanelCount_eq_pow` and `dyadicPanelCount_added`.

**Lean 4 · N1-QR-05**

```
theorem dyadicPanelCount_added (n : ℕ) :
    dyadicPanelCount (n + 1) - dyadicPanelCount n = 2 ^ n := by
  have h : dyadicPanelCount (n + 1) = dyadicPanelCount n + 2 ^ n := by
    change dyadicPanelCount n + dyadicPanelCount n = dyadicPanelCount n + 2 ^ n
    exact congrArg (dyadicPanelCount n + ·) (dyadicPanelCount_eq_pow n)
  rw [h]
  exact Nat.add_sub_cancel_left _ _
```

**Lean 4 · N1-QR-05A**

```
def dyadicPanelCount : ℕ → ℕ
  | 0 => 1
  | n + 1 => dyadicPanelCount n + dyadicPanelCount n
```

**Lean 4 · N1-QR-05B**

```
theorem dyadicPanelCount_eq_pow (n : ℕ) : dyadicPanelCount n = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change dyadicPanelCount n + dyadicPanelCount n = 2 ^ (n + 1)
      rw [ih, pow_succ, mul_two]
```

**Lean 4 · N1-QR-05C**

```
theorem midpoint_nodes_distinct {a b c d : ℝ}
    (hab : a < b) (hbc : b ≤ c) (hcd : c < d) :
    a < (a + b) / 2 ∧ (a + b) / 2 < b ∧
    c < (c + d) / 2 ∧ (c + d) / 2 < d ∧ (a + b) / 2 < (c + d) / 2 := by
  have first : a < (a + b) / 2 ∧ (a + b) / 2 < b :=
    ⟨by linarith only [hab], by linarith only [hab]⟩
  have second : c < (c + d) / 2 ∧ (c + d) / 2 < d :=
    ⟨by linarith only [hcd], by linarith only [hcd]⟩
  exact ⟨first.1, first.2, second.1, second.2,
    first.2.trans (hbc.trans_lt second.1)⟩
```

**N1-QR-06 · One-step efficiency.** Write $`k_{\mathrm L},k_{\mathrm R}>0` for the two costs, measured in added panels, and let $`g_i=3R_i/4` be the corresponding decrease in radius. The right refinement has at least as much certificate gain per panel as the left exactly when
$$`R_{\mathrm L} k_{\mathrm R}\le R_{\mathrm R} k_{\mathrm L}.`
Multiply the comparison $`g_{\mathrm L}/k_{\mathrm L}\le g_{\mathrm R}/k_{\mathrm R}` by the positive product $`k_{\mathrm L}k_{\mathrm R}`, then cancel $`3/4`. The converse reverses the same operations. With unequal costs, this is a rate comparison. An absolute tolerance and a budget require separate checks. **N1-QR-06A.** If the costs are equal, one compares the two radii directly, because multiplying by their common positive cost preserves and reflects order. $`\square`

**Lean 4 · N1-QR-06**

```
theorem gain_rate_iff (left right leftCost rightCost : ℝ)
    (hleft : 0 < leftCost) (hright : 0 < rightCost) :
    (3 * left / 4) / leftCost ≤ (3 * right / 4) / rightCost ↔
      left * rightCost ≤ right * leftCost := by
  rw [div_le_div_iff₀ hleft hright]
  constructor <;> intro h <;> nlinarith only [h]
```

**Lean 4 · N1-QR-06A**

```
theorem gain_rate_equal_cost (left right cost : ℝ) (hcost : 0 < cost) :
    (3 * left / 4) / cost ≤ (3 * right / 4) / cost ↔ left ≤ right := by
  rw [gain_rate_iff left right cost cost hcost hcost]
  constructor
  · intro h
    by_contra hn
    exact (not_lt_of_ge h) (mul_lt_mul_of_pos_right (lt_of_not_ge hn) hcost)
  · intro h
    exact mul_le_mul_of_nonneg_right h hcost.le
```

**N1-QR-07 · Stop the cubic calculation at tolerance $`3/4`.** Keep the example $`f(x)=x^3` on $`[-2,1]`, split at zero with depths $`(1,0)`. **N1-QR-07A.** The left spread is 12 and its factor is $`1/6`, so its radius is $`12(1/6)/2=1`. The right spread is 6 and its factor is $`1/12`, giving radius $`1/4`. One left refinement costs two panels and gives a radius of $`1/4+1/4=1/2`. One right refinement costs one panel and gives $`1+1/16=17/16`. The rate of gain is $`3/8` for the left and $`3/16` for the right. With two extra panels available, the left choice reaches tolerance $`3/4` since $`1/2\le3/4`, whereas $`17/16>3/4`. The conclusion certifies the corrected estimate using the new samples.

**Lean 4 · N1-QR-07**

```
theorem cubic_refinement_tolerance :
    blockRadius 1 (-2) 0 (-12) 0 = 1 ∧ blockRadius 0 0 1 0 6 = 1 / 4 ∧
      dyadicPanelCount 1 = 2 ∧ dyadicPanelCount 0 = 1 ∧
      (3 * blockRadius 1 (-2) 0 (-12) 0 / 4) / 2 = 3 / 8 ∧
      (3 * blockRadius 0 0 1 0 6 / 4) / 1 = 3 / 16 ∧
      blockRadius 2 (-2) 0 (-12) 0 + blockRadius 0 0 1 0 6 ≤ 3 / 4 ∧
      3 / 4 < blockRadius 1 (-2) 0 (-12) 0 + blockRadius 1 0 1 0 6 := by
  norm_num [blockRadius, curvatureScale, dyadicPanelCount]
```

**Lean 4 · N1-QR-07A**

```
theorem cubic_refinement_tolerance :
    blockRadius 1 (-2) 0 (-12) 0 = 1 ∧ blockRadius 0 0 1 0 6 = 1 / 4 ∧
      dyadicPanelCount 1 = 2 ∧ dyadicPanelCount 0 = 1 ∧
      (3 * blockRadius 1 (-2) 0 (-12) 0 / 4) / 2 = 3 / 8 ∧
      (3 * blockRadius 0 0 1 0 6 / 4) / 1 = 3 / 16 ∧
      blockRadius 2 (-2) 0 (-12) 0 + blockRadius 0 0 1 0 6 ≤ 3 / 4 ∧
      3 / 4 < blockRadius 1 (-2) 0 (-12) 0 + blockRadius 1 0 1 0 6 := by
  norm_num [blockRadius, curvatureScale, dyadicPanelCount]
```

**N1-QR-08 · A counterexample to spending a whole budget by rate.** Consider two blocks with initial radii $`1` and $`3/5` and respective depths 1 and 0. **N1-QR-08A.** Such radii can arise even for $`f=0` on two unit intervals. For the constant function both derivatives vanish by the constant derivative rule (**N1-QR-08B**, `greedy_zero_derivatives`). Take a lower curvature bound of zero on each and upper bounds $`96` and $`72/5`, respectively. The factors $`1/48` and $`1/12` give the specified radii. The gains per new panel are $`3/8` and $`9/20`. A rule that spends first on the higher rate chooses the right block and spends one of its two available panels. Both blocks then cost two panels to refine once, so the remaining single panel permits no further refinement under the rule. The resulting radius is $`1+3/20=23/20`. Spending the original two panels on the left gives $`1/4+3/5=17/20`, which is strictly smaller and passes tolerance $`1`. The failed greedy choice is a consequence of indivisible refinement steps. This compares the specified certificates with their fixed, deliberately loose curvature bounds. $`\square`

**Lean 4 · N1-QR-08**

```
theorem greedy_rate_counterexample :
    (3 * (1 : ℝ) / 4) / 2 = 3 / 8 ∧
    (3 * (3 / 5 : ℝ) / 4) / 1 = 9 / 20 ∧ (3 / 8 : ℝ) < 9 / 20 ∧
    dyadicPanelCount 1 ≤ 2 ∧ 1 < dyadicPanelCount 1 ∧
    (1 : ℝ) + (3 / 5) / 4 = 23 / 20 ∧ (1 : ℝ) < 23 / 20 ∧
    (1 : ℝ) / 4 + 3 / 5 = 17 / 20 ∧ (17 / 20 : ℝ) ≤ 1 := by
  norm_num [dyadicPanelCount]
```

**Lean 4 · N1-QR-08A**

```
theorem greedy_example_radii :
    (∀ x ∈ Icc (0 : ℝ) 1, (0 : ℝ) ≤ (fun _ : ℝ => 0) x ∧
      (fun _ : ℝ => 0) x ≤ 96) ∧
    (∀ x ∈ Icc (1 : ℝ) 2, (0 : ℝ) ≤ (fun _ : ℝ => 0) x ∧
      (fun _ : ℝ => 0) x ≤ 72 / 5) ∧
    blockRadius 1 0 1 0 96 = 1 ∧ blockRadius 0 1 2 0 (72 / 5) = 3 / 5 := by
  refine ⟨fun _ _ => ⟨le_rfl, by norm_num⟩, fun _ _ => ⟨le_rfl, by norm_num⟩, ?_, ?_⟩
  all_goals norm_num [blockRadius, curvatureScale]
```

**Lean 4 · N1-QR-08B**

```
theorem greedy_zero_derivatives (x : ℝ) :
    HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x ∧
    HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x :=
  ⟨hasDerivAt_const x 0, hasDerivAt_const x 0⟩
```

## Exercises

### Exercise N1-QR-E1

★ · Zero gain. If the curvature bounds agree on the left, prove that refining the left block once leaves the composite radius unchanged, including when both blocks have zero radius.

*Hint 1.* Substitute $`M=m` into the left radius.

*Hint 2.* The right radius appears unchanged in both sums.

[Solution N1-QR-E1](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-N1-QR-E1)

### Exercise N1-QR-E2

★★ · A tolerance without the integral. The current component radii are $`3/5` and $`2/5` with tolerance $`1/2`. Show that neither single refinement certifies the tolerance, but refining both blocks once does.

*Hint 1.* A block quartering its radius leaves the other block's radius unchanged.

*Hint 2.* Compare all three resulting totals with $`1/2` by using denominator 20.

[Solution N1-QR-E2](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-N1-QR-E2)

### Exercise N1-QR-E3

★★★ · An impossible one-sided budget. Prove that if the right-hand contribution $`R_{\mathrm R}` exceeds the tolerance, refining the left block to any depth with its fixed curvature range cannot certify the tolerance. Show why the strict inequality matters by considering a left block whose curvature bounds agree.

*Hint 1.* Use the nonnegativity of the left radius at arbitrary depth.

*Hint 2.* If the left radius vanishes and $`R_{\mathrm R}=\varepsilon`, substitute into the weak stopping test.

[Solution N1-QR-E3](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-N1-QR-E3)

### Solution N1-QR-E1

[Exercise N1-QR-E1](MathBooks/Studies/CalculusProofCompanion/index.html#Exercise-N1-QR-E1). The old left radius vanishes because its curvature spread is zero. Its new radius is $`0/4=0`, so the total equals the right radius both times. This proof includes the case where that radius is zero. Lean verifies the comparison in `refine_exact_left`. $`\square`

**Lean 4 · N1-QR-E1**

```
theorem refine_exact_left (n : ℕ) (a b lower right : ℝ) :
    blockRadius n a b lower lower + right = right ∧
      blockRadius (n + 1) a b lower lower + right = right := by
  simp [blockRadius, curvatureScale]
```

### Solution N1-QR-E2

[Exercise N1-QR-E2](MathBooks/Studies/CalculusProofCompanion/index.html#Exercise-N1-QR-E2). Left-only refinement leaves $`3/20+2/5=11/20>1/2`. Right-only refinement leaves $`3/5+1/10=7/10>1/2`. Refining both gives $`3/20+1/10=1/4\le1/2`. These comparisons use certified bounds alone. Lean checks the three cases in `two_refinements_required`. $`\square`

**Lean 4 · N1-QR-E2**

```
theorem two_refinements_required :
    (1 / 2 : ℝ) < (3 / 5) / 4 + 2 / 5 ∧
    (1 / 2 : ℝ) < 3 / 5 + (2 / 5) / 4 ∧
    (3 / 5 : ℝ) / 4 + (2 / 5) / 4 ≤ 1 / 2 := by
  norm_num
```

### Solution N1-QR-E3

[Exercise N1-QR-E3](MathBooks/Studies/CalculusProofCompanion/index.html#Exercise-N1-QR-E3). With $`a\le b` and an ordered curvature range, $`R_n(a,b;m,M)\ge0` for every $`n`. Hence $`R_n+R_{\mathrm R}\ge R_{\mathrm R}>\varepsilon` for every choice of depth on the left. **N1-QR-E3A.** If instead $`R_{\mathrm R}=\varepsilon` and the left curvature bounds agree, the radius is $`0+\varepsilon=\varepsilon` and the tolerance test passes with equality. Lean separates the strict obstruction and the equality calculation in `fixed_right_obstructs` and `refine_exact_left`. $`\square`

The [next lesson](MathBooks/Studies/CalculusProofCompanion/index.html#Which-refinements-fit-a-fixed-panel-budget___) finds the best affordable allocation for two blocks with these integer costs.

**Lean 4 · N1-QR-E3**

```
theorem fixed_right_obstructs {a b lower upper right tolerance : ℝ}
    (hab : a ≤ b) (hcurv : lower ≤ upper) (h : tolerance < right) (n : ℕ) :
    tolerance < blockRadius n a b lower upper + right := by
  have nonneg := blockRadius_nonneg n hab hcurv
  linarith only [h, nonneg]
```

**Lean 4 · N1-QR-E3A**

```
theorem refine_exact_left (n : ℕ) (a b lower right : ℝ) :
    blockRadius n a b lower lower + right = right ∧
      blockRadius (n + 1) a b lower lower + right = right := by
  simp [blockRadius, curvatureScale]
```

## Further reading

- [Mathlib, ordered-field division at the repository's pinned revision](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/GroupWithZero/Basic.lean). The declaration `div_le_div_iff₀` gives the cross-multiplication step and states both positivity hypotheses.
-/

/-!
# Which refinements fit a fixed panel budget?

A signed quadrature certificate tells us how much uncertainty remains after we sample a block. Suppose two tables are already in memory and we can afford only two more evaluations. In the [previous lesson](MathBooks/Studies/CalculusProofCompanion/index.html#Compare-gain-and-cost), choosing the refinement with the greatest gain per evaluation could leave us unable to reach an attainable tolerance. Here we will find an allocation with the smallest certified radius by accounting for every feasible choice.

The prerequisites are the centered two-block estimate, the quartering law, and the dyadic panel count from the previous lesson. The adjacent blocks have positive length, and the curvature bounds used for their certificates are fixed. An old table retains its nodes when refined. Our budget counts *new* evaluations of the integrand at those nodes, with the shared endpoint already stored. The initial depths and the numbers of further levels are nonnegative integers. The initial radii are nonnegative real numbers.

## From depths to a finite search

**N1-QA-01 · The cost of reaching a deeper mesh.** Write $`P(n)=2^n` for the number of panels at depth $`n`. Let $`C_s(k)` count the additions needed to go from the initial depth $`s` to $`s+k`. Define
$$`C_s(0)=0,\qquad C_s(k+1)=C_s(k)+P(s+k).`
The term $`P(s+k)` counts the distinct midpoint evaluations at the last step. Earlier levels have already supplied all the other nodes.

**Lean 4 · N1-QA-01**

```
def refinementCost (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => refinementCost start k + dyadicPanelCount (start + k)
```

**N1-QA-02 · Telescoping cost.** For all $`s,k\ge0`, $`C_s(k)+P(s)=P(s+k)`. When $`k=0` the identity reads $`0+P(s)=P(s)`. If it holds for $`k`, add $`P(s+k)` to both sides. The left side becomes $`C_s(k+1)+P(s)` by the cost recurrence. The right side becomes $`2P(s+k)=P(s+k+1)` by doubling. This proves the identity by induction. Lean keeps the panel counts as natural numbers and normalizes addition after applying the induction hypothesis. $`\square`

**Lean 4 · N1-QA-02**

```
theorem refinementCost_telescope (start k : ℕ) :
    refinementCost start k + dyadicPanelCount start = dyadicPanelCount (start + k) := by
  induction k with
  | zero => simp [refinementCost]
  | succ k ih =>
      change refinementCost start k + dyadicPanelCount (start + k) +
        dyadicPanelCount start = dyadicPanelCount (start + k) + dyadicPanelCount (start + k)
      rw [Nat.add_right_comm, ih]
```

**N1-QA-03 · Bounding the search by the budget.** Every step adds at least one node because $`P(s+k)=2^{s+k}\ge1`. Consequently $`k\le C_s(k)`: start with $`0\le C_s(0)`, and add at least one to the upper bound whenever the number of levels grows by one. This remains a cost bound when a block's radius is zero, because that does not change its mesh. $`\square`

**Lean 4 · N1-QA-03**

```
theorem levels_le_refinementCost (start k : ℕ) : k ≤ refinementCost start k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
      have panels : 0 < dyadicPanelCount (start + k) := by
        rw [dyadicPanelCount_eq_pow]
        positivity
      change k + 1 ≤ refinementCost start k + dyadicPanelCount (start + k)
      omega
```

**N1-QA-04 · Affordable pairs.** Let $`s,t` be the initial left and right depths and $`B` the available budget. Define $`F_{s,t}(B)` by taking all pairs $`(i,j)` from $`\{0,\ldots,B\}^2` and keeping the ones with $`C_s(i)+C_t(j)\le B`. The coordinates describe *extra* levels.

**Lean 4 · N1-QA-04**

```
def budgetAllocations (leftStart rightStart budget : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (budget + 1)) ×ˢ (Finset.range (budget + 1))).filter
    (fun p => refinementCost leftStart p.1 + refinementCost rightStart p.2 ≤ budget)
```

**N1-QA-05 · Completeness of the filter.** A pair of extra depths is in $`F_{s,t}(B)` exactly when its combined cost is at most $`B`. Membership supplies the inequality by definition. For the converse, each individual cost is at most the combined cost because both costs are nonnegative. By N1-QA-03 each depth is at most the corresponding cost, so $`i,j\le B` and the grid contains the pair. Lean uses the same bounds when introducing membership in the product of ranges. $`\square`

**Lean 4 · N1-QA-05**

```
theorem mem_budgetAllocations {leftStart rightStart budget : ℕ} {p : ℕ × ℕ} :
    p ∈ budgetAllocations leftStart rightStart budget ↔
      refinementCost leftStart p.1 + refinementCost rightStart p.2 ≤ budget := by
  simp only [budgetAllocations, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact And.right
  · intro cost
    have left := levels_le_refinementCost leftStart p.1
    have right := levels_le_refinementCost rightStart p.2
    exact ⟨⟨by omega, by omega⟩, cost⟩
```

## What the minimum certifies

**N1-QA-06 · Radius at an allocation.** Write $`r_{\mathrm L},r_{\mathrm R}` for the two starting radii. At extra depths $`(i,j)`, use the radius
$$`Q(i,j)=r_{\mathrm L}(1/4)^i+r_{\mathrm R}(1/4)^j.`

**Lean 4 · N1-QA-06**

```
noncomputable def allocationRadius (left right : ℝ) (p : ℕ × ℕ) : ℝ :=
  left * (1 / 4) ^ p.1 + right * (1 / 4) ^ p.2
```

**N1-QA-07 · Shifting the initial depth.** A local radius at depth $`s+k` is the local radius at depth $`s` times $`(1/4)^k`: the curvature factor contains $`(1/4)^{s+k}=(1/4)^s(1/4)^k`, with the width and curvature spread unchanged. Lean proves the identity by expanding the local radius and distributing the power over the sum of exponents. The two-block result from [the previous lesson](MathBooks/Studies/CalculusProofCompanion/index.html#A-radius-that-can-be-budgeted) adds those local radii. The corrected estimate for the chosen pair uses the samples and signed certificate *at that pair*, so one cannot take the radius from one row and attach it to the value from another. $`\square`

**Lean 4 · N1-QA-07**

```
theorem blockRadius_add_depth (start k : ℕ) (a b lower upper : ℝ) :
    blockRadius (start + k) a b lower upper =
      blockRadius start a b lower upper * (1 / 4) ^ k := by
  unfold blockRadius curvatureScale
  rw [pow_add]
  ring
```

**N1-QA-08 · A minimum exists and can be found by a scan.** There is an affordable pair $`p` for which $`Q(p)\le Q(q)` for every affordable pair $`q`. In fact $`(0,0)` is affordable. Put $`(0,0)` first and record its radius as the least radius seen so far. Visit each remaining affordable pair once. If its radius is smaller, keep the new pair. Otherwise keep the saved pair, which covers equality. After each visit the register still contains a visited pair, and its radius is at most every visited radius. This holds initially. After a replacement it holds by transitivity through the old minimum, and without replacement it holds by the comparison that kept the old minimum. The finite scan ends at the stated minimizer. Lean uses the same invariant in finite-set induction. It treats a singleton as the starting case and compares a newly inserted pair with the minimum of the other pairs. With rational input radii these comparisons can be implemented exactly. For arbitrary real input the mathematical existence statement does not promise that exact real comparisons can be performed on rounded data. $`\square`

**Lean 4 · N1-QA-08**

```
theorem budgetAllocations_minimum (leftStart rightStart budget : ℕ) (left right : ℝ) :
    ∃ p ∈ budgetAllocations leftStart rightStart budget,
      ∀ q ∈ budgetAllocations leftStart rightStart budget,
        allocationRadius left right p ≤ allocationRadius left right q := by
  classical
  have affordable : (budgetAllocations leftStart rightStart budget).Nonempty := by
    refine ⟨(0, 0), mem_budgetAllocations.mpr ?_⟩
    simp [refinementCost]
  let radius := allocationRadius left right
  have scan (s : Finset (ℕ × ℕ)) (nonempty : s.Nonempty) :
      ∃ p ∈ s, ∀ q ∈ s, radius p ≤ radius q := by
    induction s using Finset.induction_on with
    | empty => exact (Finset.not_nonempty_empty nonempty).elim
    | @insert next rest _ ih =>
        by_cases more : rest.Nonempty
        · obtain ⟨best, hbest, optimal⟩ := ih more
          by_cases improve : radius next < radius best
          · refine ⟨next, Finset.mem_insert_self _ _, ?_⟩
            intro q hq
            rcases Finset.mem_insert.mp hq with rfl | hq
            · exact le_rfl
            · exact improve.le.trans (optimal q hq)
          · refine ⟨best, Finset.mem_insert_of_mem hbest, ?_⟩
            intro q hq
            rcases Finset.mem_insert.mp hq with rfl | hq
            · exact le_of_not_gt improve
            · exact optimal q hq
        · refine ⟨next, Finset.mem_insert_self _ _, ?_⟩
          intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hq
          · exact le_rfl
          · exact (more ⟨q, hq⟩).elim
  exact scan _ affordable
```

**N1-QA-09 · The optimal tolerance test.** Given a minimizer $`p` and tolerance $`\varepsilon`, an affordable certificate reaches that tolerance exactly when $`Q(p)\le\varepsilon`. If the inequality holds, $`p` is a witness. If an affordable $`q` reaches the tolerance, $`Q(p)\le Q(q)\le\varepsilon`. If the test fails, every affordable pair fails for these particular curvature bounds. A smaller actual integration error or a tighter certificate with different bounds remains possible. $`\square`

**Lean 4 · N1-QA-09**

```
theorem optimal_allocation_tolerance {leftStart rightStart budget : ℕ}
    {left right tolerance : ℝ} {p : ℕ × ℕ}
    (hp : p ∈ budgetAllocations leftStart rightStart budget)
    (best : ∀ q ∈ budgetAllocations leftStart rightStart budget,
      allocationRadius left right p ≤ allocationRadius left right q) :
    allocationRadius left right p ≤ tolerance ↔
      ∃ q ∈ budgetAllocations leftStart rightStart budget,
        allocationRadius left right q ≤ tolerance := by
  constructor
  · intro pass
    exact ⟨p, hp, pass⟩
  · rintro ⟨q, hq, pass⟩
    exact (best q hq).trans pass
```

## Worked example — use the full two-panel decision

Continue with initial depths $`(1,0)` and radii $`(1,3/5)` from the earlier example. Use $`B=2`, so the left block's first increment costs $`2` and the right block's costs $`1`. The left block's second increment costs $`4` and the right block's costs $`2`.

**N1-QA-10 · The feasible grid.** Two steps on the left cost $`2+4=6`. Two steps on the right cost $`1+2=3`. A step on each costs $`2+1=3`. Thus the affordable pairs are exactly $`(0,0),(0,1),(1,0)`. Lean uses $`i,j\le2` from the budget inequality and evaluates the resulting nine cases.

**Lean 4 · N1-QA-10**

```
theorem budget_two_options {p : ℕ × ℕ} :
    p ∈ budgetAllocations 1 0 2 ↔ p = (0, 0) ∨ p = (0, 1) ∨ p = (1, 0) := by
  rcases p with ⟨i, j⟩
  rw [mem_budgetAllocations]
  constructor
  · intro cost
    change refinementCost 1 i + refinementCost 0 j ≤ 2 at cost
    have left := levels_le_refinementCost 1 i
    have right := levels_le_refinementCost 0 j
    have hi : i ≤ 2 := by omega
    have hj : j ≤ 2 := by omega
    interval_cases i <;> interval_cases j <;>
      norm_num [refinementCost, dyadicPanelCount] at cost <;> decide
  · rintro (h | h | h) <;> rw [Prod.mk.injEq] at h <;>
      rcases h with ⟨rfl, rfl⟩ <;> decide
```

![Feasible depth pairs for budget two: the origin and one step along each axis. The other six grid points exceed the budget.](../../library/04-undergraduate/analysis/N1/draft/figures/quadrature-allocation.svg)

*Figure N1-QA-1.* Rows count additional levels on the right and columns count additional levels on the left. The label on each point is its total cost in new evaluations. Filled dots mark affordable choices.

**N1-QA-11 · Minimal radius.** Doing nothing gives $`1+3/5=8/5`. Refining the right once gives $`1+3/20=23/20`. Refining the left once gives $`1/4+3/5=17/20`. Since $`17/20\le23/20` and $`17/20\le8/5`, the left-only choice minimizes the radius over the feasible grid. In particular it passes tolerance $`1`, as checked in the [rate counterexample](MathBooks/Studies/CalculusProofCompanion/index.html#Compare-gain-and-cost). The finite search proves in addition that no allocation can certify a smaller radius with two new panels. $`\square`

**Lean 4 · N1-QA-11**

```
theorem budget_two_minimum :
    allocationRadius 1 (3 / 5) (1, 0) = 17 / 20 ∧
      ∀ q ∈ budgetAllocations 1 0 2, 17 / 20 ≤ allocationRadius 1 (3 / 5) q := by
  constructor
  · norm_num [allocationRadius]
  · intro q hq
    rcases budget_two_options.mp hq with rfl | rfl | rfl <;> norm_num [allocationRadius]
```

## Exercises

### Exercise N1-QA-E1

★ · No remaining sample budget. Prove that the only affordable pair for $`B=0` is $`(0,0)`, regardless of the initial depths.

*Hint 1.* Apply the completeness of the filter to an arbitrary affordable pair.

*Hint 2.* Compare the sum of the two costs with zero, then bound each depth by its cost.

[Solution N1-QA-E1](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-N1-QA-E1)

### Exercise N1-QA-E2

★★ · Same cost, different mesh. In the worked example, compare $`(0,2)` with $`(1,1)` under a budget of three. Show they have the same cost and determine which certifies the smaller radius.

*Hint 1.* The two successive right refinements cost $`1` and $`2`.

*Hint 2.* For $`(0,2)`, apply the quartering factor twice to $`3/5`. For $`(1,1)`, apply it once to both radii.

[Solution N1-QA-E2](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-N1-QA-E2)

### Exercise N1-QA-E3

★★★ · Carry a certificate forward. For the same initial depths show that every affordable candidate at budget $`B` is still available at budget $`B'\ge B`, even though the grid and the minimizing pair may change.

*Hint 1.* Work with the cost inequality in N1-QA-05.

*Hint 2.* Apply the converse direction of N1-QA-05 at the larger budget.

[Solution N1-QA-E3](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-N1-QA-E3)

### Solution N1-QA-E1

[Exercise N1-QA-E1](MathBooks/Studies/CalculusProofCompanion/index.html#Exercise-N1-QA-E1). An affordable pair has total cost at most zero. Each cost is a nonnegative integer, so each must vanish. Each depth is bounded above by its cost and therefore also vanishes. Conversely the two zero depths give zero cost by the recurrence. The Lean proof uses the depth bounds and the combined cost before concluding equality of pairs. $`\square`

**Lean 4 · N1-QA-E1**

```
theorem zero_budget_allocation (leftStart rightStart : ℕ) {p : ℕ × ℕ} :
    p ∈ budgetAllocations leftStart rightStart 0 ↔ p = (0, 0) := by
  constructor
  · intro hp
    have cost := mem_budgetAllocations.mp hp
    have left := levels_le_refinementCost leftStart p.1
    have right := levels_le_refinementCost rightStart p.2
    exact Prod.ext (by omega) (by omega)
  · rintro rfl
    exact mem_budgetAllocations.mpr (by simp [refinementCost])
```

### Solution N1-QA-E2

[Exercise N1-QA-E2](MathBooks/Studies/CalculusProofCompanion/index.html#Exercise-N1-QA-E2). The cost of $`(0,2)` is $`0+1+2=3`, and the cost of $`(1,1)` is $`2+1=3`. Their radii are $`1+(3/5)(1/4)^2=83/80` and $`1/4+3/20=2/5`, respectively. Since $`2/5=32/80<83/80`, the balanced choice gives the smaller certificate. The comparison illustrates why the count of new evaluations alone does not identify a mesh. Lean evaluates the same cost recurrences and rational arithmetic. $`\square`

**Lean 4 · N1-QA-E2**

```
theorem same_cost_different_radius :
    refinementCost 1 0 + refinementCost 0 2 = 3 ∧
      refinementCost 1 1 + refinementCost 0 1 = 3 ∧
      allocationRadius 1 (3 / 5) (0, 2) = 83 / 80 ∧
      allocationRadius 1 (3 / 5) (1, 1) = 2 / 5 ∧
      allocationRadius 1 (3 / 5) (1, 1) < allocationRadius 1 (3 / 5) (0, 2) := by
  norm_num [refinementCost, dyadicPanelCount, allocationRadius]
```

### Solution N1-QA-E3

[Exercise N1-QA-E3](MathBooks/Studies/CalculusProofCompanion/index.html#Exercise-N1-QA-E3). If $`(i,j)` is available at budget $`B`, its cost satisfies $`C_s(i)+C_t(j)\le B\le B'`. By the reverse membership implication of N1-QA-05, $`(i,j)` belongs to $`F_{s,t}(B')`. This establishes set inclusion, so the certificate attached to the original pair remains available. The Lean proof applies transitivity to the same inequalities. $`\square`

A [remaining-budget recurrence](MathBooks/Studies/CalculusProofCompanion/index.html#A-remaining-budget-recurrence-for-several-blocks) for several adjacent blocks can keep a table indexed by the remaining budget and the number of blocks already considered. [Mathlib’s finite extrema chapter](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finset/Max.lean) gives a reusable minimum lemma for any real-valued score on a nonempty finite set.

**Lean 4 · N1-QA-E3**

```
theorem budgetAllocations_mono (leftStart rightStart : ℕ) {small large : ℕ}
    (h : small ≤ large) :
    budgetAllocations leftStart rightStart small ⊆ budgetAllocations leftStart rightStart large := by
  intro p hp
  exact mem_budgetAllocations.mpr (mem_budgetAllocations.mp hp |>.trans h)
```
-/

/-!
# A remaining-budget recurrence for several blocks

Suppose a measurement is split into many adjacent blocks. Each block comes with
its own starting dyadic mesh and curvature bounds. One extra level might cost
one new evaluation on a coarse block and eight on an already refined block.
The two-block search in [the previous lesson](MathBooks/Studies/CalculusProofCompanion/index.html#Which-refinements-fit-a-fixed-panel-budget___)
examined complete depth pairs. For many blocks, a shorter question can recur
several times: what can the same suffix of blocks achieve with the same
remaining budget?

Use the local quartering law and the telescoping refinement cost from
N1-QA-02 and N1-QA-07. The input is a list of pairs $`(s,r)`, where $`s` is
a starting depth and $`r` is the corresponding certified radius. The
result allocates extra levels. Once the levels are chosen, obtain the
numerical estimate from the samples at those levels and the corresponding
signed corrections. Here we optimize the radius of that certificate.
After this lesson you should be able to construct an optimality argument
by cutting a plan into its first decision and the remaining decisions.

## A decision and its remainder

**N1-QB-01 · Affordable first depths.** For starting depth $`s` and
budget $`b`, take $`k` from $`0,\ldots,b` and keep it when
$`C_s(k)\le b`. Here $`C_s(k)` counts the added midpoints needed for
$`k` extra levels. The set always contains zero because $`C_s(0)=0`.

**Lean 4 · N1-QB-01**

```
def affordableDepths (start budget : ℕ) : Finset ℕ :=
  (Finset.range (budget + 1)).filter (fun k => refinementCost start k ≤ budget)
```

**N1-QB-02 · Why the filter is exhaustive.** A chosen $`k` is in this
filter exactly when its cost fits. Membership gives the inequality. In the
opposite direction N1-QA-03 gives $`k\le C_s(k)`, so $`C_s(k)\le b`
also places $`k` in the initial range. This argument also applies if a
zero-radius block has an unused refinement budget. $`\square`

**Lean 4 · N1-QB-02**

```
theorem mem_affordableDepths {start budget k : ℕ} :
    k ∈ affordableDepths start budget ↔ refinementCost start k ≤ budget := by
  simp only [affordableDepths, Finset.mem_filter, Finset.mem_range]
  exact ⟨And.right, fun cost =>
    ⟨Nat.lt_succ_of_le ((levels_le_refinementCost start k).trans cost), cost⟩⟩
```

**N1-QB-03 · A feasible plan and its achieved radius.** The empty list has
plan $`[]` and radius zero for every budget. For a first block $`(s,r)`
followed by $`L`, first choose $`k` with $`C_s(k)\le b`. Take a plan
for $`L` at the remaining budget $`b-C_s(k)`, with achieved radius
$`q`. Prepend $`k` to that plan. The new achieved radius is
$`r(1/4)^k+q`. These two rules generate the feasible plans. The
subtraction on natural numbers is safe because the first rule for a
nonempty list requires the cost check. The sum uses the local radius law
at each step.

**Lean 4 · N1-QB-03**

```
inductive BudgetPlan : List (ℕ × ℝ) → ℕ → List ℕ → ℝ → Prop
  | empty (budget : ℕ) : BudgetPlan [] budget [] 0
  | step {start budget k : ℕ} {r tailRadius : ℝ} {blocks : List (ℕ × ℝ)}
      {depths : List ℕ} (cost : refinementCost start k ≤ budget)
      (tail : BudgetPlan blocks (budget - refinementCost start k) depths tailRadius) :
      BudgetPlan ((start, r) :: blocks) budget (k :: depths)
        (r * (1 / 4) ^ k + tailRadius)
```

**N1-QB-04 · The recurrence.** Write $`V(L,b)` for the value obtained by
the following rule. For the empty list put $`V([],b)=0`. For a nonempty
list put
$$`V([(s,r)]\mathbin{+\!+}L,b)= \min_{k\, :\, C_s(k)\le b} \left(r(1/4)^k+V(L,b-C_s(k))\right).`
The minimum is over the finite filter of N1-QB-01. The predecessor
state uses the tail, even when $`k=0` leaves the budget unchanged. One
can fill a table from the empty suffix toward the full list and save any
minimizing first depth at each state. Following those saved depths from
the initial state recovers a plan. The mathematical recurrence takes
minima of exact reals. In computations with rational radii the same
comparisons may use rational arithmetic.

**Lean 4 · N1-QB-04**

```
noncomputable def bestBudgetRadius : List (ℕ × ℝ) → ℕ → ℝ
  | [], _ => 0
  | (start, r) :: blocks, budget => by
      classical
      let choices := affordableDepths start budget
      let score := fun k => r * (1 / 4 : ℝ) ^ k +
        bestBudgetRadius blocks (budget - refinementCost start k)
      have zeroAffordable : 0 ∈ choices := mem_affordableDepths.mpr (by simp [refinementCost])
      exact (choices.image score).min' (Finset.Nonempty.image ⟨0, zeroAffordable⟩ _)
```

![A budget state branches to two tail states. Leaving the block unchanged preserves the budget; choosing an affordable extra depth subtracts its cost.](../../library/04-undergraduate/analysis/N1/draft/figures/quadrature-budget.svg)

*Figure N1-QB-F1.* A transition always drops one block, even when it spends
nothing. Each eligible extra depth has a transition of the second form.

**N1-QB-05 · A first decision attains the minimum.** The candidates form a
nonempty finite set of real scores. In Lean this is the image of the
affordable depths under the scoring function. Its minimum belongs to the
image, so it has at least one preimage $`k`. Because the minimum is
at most every score in the image, the value is also at most the score for
each affordable $`k`. A tie may supply more than one first decision. $`\square`

**Lean 4 · N1-QB-05**

```
theorem bestBudgetRadius_step (start : ℕ) (r : ℝ) (blocks : List (ℕ × ℝ)) (budget : ℕ) :
    (∃ k ∈ affordableDepths start budget,
      bestBudgetRadius ((start, r) :: blocks) budget =
        r * (1 / 4) ^ k + bestBudgetRadius blocks (budget - refinementCost start k)) ∧
    (∀ k ∈ affordableDepths start budget,
      bestBudgetRadius ((start, r) :: blocks) budget ≤
        r * (1 / 4) ^ k + bestBudgetRadius blocks (budget - refinementCost start k)) := by
  classical
  let score (k : ℕ) : ℝ :=
    r * (1 / 4) ^ k + bestBudgetRadius blocks (budget - refinementCost start k)
  let scores := (affordableDepths start budget).image score
  have zeroAffordable : 0 ∈ affordableDepths start budget :=
    mem_affordableDepths.mpr (by simp [refinementCost])
  have nonempty : scores.Nonempty := ⟨score 0, Finset.mem_image_of_mem score zeroAffordable⟩
  have unfoldValue : bestBudgetRadius ((start, r) :: blocks) budget = scores.min' nonempty := by
    rw [bestBudgetRadius]
  rw [unfoldValue]
  constructor
  · have attained := Finset.min'_mem scores nonempty
    rcases Finset.mem_image.mp attained with ⟨k, hk, value⟩
    exact ⟨k, hk, value.symm⟩
  · intro k hk
    exact Finset.min'_le scores (score k) (Finset.mem_image_of_mem score hk)
```

**N1-QB-06 · Optimality with a witness.** For every list and budget,
some feasible plan attains $`V`, and every feasible plan has radius at
least $`V`. Prove the statements together by induction on the list,
keeping the budget arbitrary. For the empty list the only plan has
radius zero. In the nonempty case take an affordable $`k` attaining
the least candidate. At the budget left after $`k`, the induction
hypothesis gives a tail plan attaining the tail value. Prefixing $`k`
gives an attainable radius equal to the least candidate. Now take any
feasible plan and let its first depth be $`j`. Its tail radius is at
least the value at budget $`b-C_s(j)`. Adding the same local radius to
both sides shows that the plan's radius is at least the candidate for
$`j`. The minimum is at most that candidate. These two inequalities
prove the lower bound. The Lean proof uses the plan constructors in
exactly these two directions. $`\square`

**Lean 4 · N1-QB-06**

```
theorem bestBudgetRadius_spec (blocks : List (ℕ × ℝ)) (budget : ℕ) :
    (∃ depths, BudgetPlan blocks budget depths (bestBudgetRadius blocks budget)) ∧
    (∀ depths radius, BudgetPlan blocks budget depths radius →
      bestBudgetRadius blocks budget ≤ radius) := by
  induction blocks generalizing budget with
  | nil =>
      refine ⟨⟨[], .empty budget⟩, ?_⟩
      intro depths radius plan
      cases plan
      exact le_rfl
  | cons block rest ih =>
      obtain ⟨start, r⟩ := block
      have split := bestBudgetRadius_step start r rest budget
      constructor
      · obtain ⟨k, hk, value⟩ := split.1
        obtain ⟨depths, tail⟩ := (ih (budget - refinementCost start k)).1
        exact ⟨k :: depths, value.symm ▸ BudgetPlan.step (mem_affordableDepths.mp hk) tail⟩
      · intro depths radius plan
        cases plan with
        | @step _ _ k _ tailRadius _ tailDepths cost tail =>
            exact (split.2 k (mem_affordableDepths.mpr cost)).trans
              (add_le_add_right ((ih _).2 tailDepths tailRadius tail) _)
```

## Worked example

**N1-QB-07 · Where can one new midpoint go?** Take starting depths
$`(0,1,1)`, initial radii $`(1,2,3)`, and budget one. A first
refinement on either of the last two blocks costs two, so we can buy a
refinement only on the first block. The feasible plan $`[1,0,0]` costs
one there and zero on the suffix. Build the suffix from the last block,
with radius $`3`, then prepend the second block, giving $`2+3=5`.
The first block's radius becomes $`1/4`, giving $`21/4` for the
whole interval. The witness is enough to certify a tolerance of $`11/2`,
since $`21/4\le11/2`. The Lean calculation constructs the plan from
its last block forward.

**Lean 4 · N1-QB-07**

```
theorem three_block_witness :
    BudgetPlan [(0, 1), (1, 2), (1, 3)] 1 [1, 0, 0] (21 / 4) ∧ (21 : ℝ) / 4 ≤ 11 / 2 := by
  refine ⟨?_, by norm_num⟩
  have third : BudgetPlan [(1, 3)] 0 [0] 3 := by
    simpa [refinementCost] using
      (BudgetPlan.step (start := 1) (k := 0) (r := 3)
        (by simp [refinementCost]) (BudgetPlan.empty 0))
  have second : BudgetPlan [(1, 2), (1, 3)] 0 [0, 0] 5 := by
    simpa [refinementCost, show (2 : ℝ) + 3 = 5 by norm_num] using
      (BudgetPlan.step (start := 1) (k := 0) (r := 2)
        (by simp [refinementCost]) third)
  have pay : refinementCost 0 1 ≤ 1 := by decide
  convert BudgetPlan.step (r := 1) pay second using 1
  norm_num
```

## Exercises

### Exercise N1-QB-E1

★ · Empty plan. Prove that any feasible plan for an empty list has no
depths and has radius zero, even when the remaining budget is positive.

**Hint 1.** Look at the input list in each plan rule.

**Hint 2.** A step requires a first block.

[Solution](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-N1-QB-E1)

### Exercise N1-QB-E2

★★ · Zero budget. Prove that every depth of a feasible plan at budget
zero is zero and its radius is the sum of the starting radii.

**Hint 1.** A first choice satisfies $`k\le C_s(k)`.

**Hint 2.** After choosing zero, apply induction to the tail at zero budget.

[Solution](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-N1-QB-E2)

### Exercise N1-QB-E3

★★★ · An extra evaluation. Prove that every plan feasible under budget
$`b` remains feasible under any larger budget $`b'`, with the same
depths and radius. Deduce $`V(L,b')\le V(L,b)`.

**Hint 1.** Compare the two remaining budgets after paying the same cost.

**Hint 2.** Apply the result to an attaining witness at the smaller budget.

[Solution](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-N1-QB-E3)

### Exercise N1-QB-E4

★★★ · An exact tolerance test. Show that some feasible plan attains a
radius at most $`\varepsilon` if and only if $`V(L,b)\le\varepsilon`.

**Hint 1.** Use the two parts of the optimality theorem for different implications.

**Hint 2.** In one direction choose its witness. In the other use transitivity.

[Solution](MathBooks/Studies/CalculusProofCompanion/index.html#Solution-N1-QB-E4)

### Solution N1-QB-E1

[Exercise N1-QB-E1](MathBooks/Studies/CalculusProofCompanion/index.html#Exercise-N1-QB-E1). The step rule has a nonempty
input list, so it cannot produce a plan for the empty list. The empty
rule gives exactly $`[]` and radius zero, independently of the budget.
Lean eliminates the impossibility by case analysis on the plan. $`\square`

**Lean 4 · N1-QB-E1**

```
theorem empty_budget_plan (budget : ℕ) {depths : List ℕ} {radius : ℝ}
    (plan : BudgetPlan [] budget depths radius) : depths = [] ∧ radius = 0 := by
  cases plan
  exact ⟨rfl, rfl⟩
```

### Solution N1-QB-E2

[Exercise N1-QB-E2](MathBooks/Studies/CalculusProofCompanion/index.html#Exercise-N1-QB-E2). Induct through the rules of the
plan. The empty rule has no depths and the empty sum is zero. At a step,
$`k\le C_s(k)\le 0`, so $`k=0`. The remaining budget is zero and
the local radius is $`r(1/4)^0=r`. Induction gives zero depths in the
tail and the sum of its starting radii. Prefixing zero and adding $`r`
proves both assertions. $`\square`

**Lean 4 · N1-QB-E2**

```
theorem zero_budget_plan {blocks : List (ℕ × ℝ)} {depths : List ℕ} {radius : ℝ}
    (plan : BudgetPlan blocks 0 depths radius) :
    depths = List.replicate blocks.length 0 ∧ radius = (blocks.map Prod.snd).sum := by
  generalize hbudget : (0 : ℕ) = budget at plan
  induction plan with
  | empty => simp
  | @step start budget k r tailRadius blocks depths cost tail ih =>
      subst budget
      have hk : k = 0 := Nat.eq_zero_of_le_zero ((levels_le_refinementCost start k).trans cost)
      subst k
      have h := ih (by simp [refinementCost])
      simp [h.1, h.2, List.replicate_succ]
```

### Solution N1-QB-E3

[Exercise N1-QB-E3](MathBooks/Studies/CalculusProofCompanion/index.html#Exercise-N1-QB-E3). Induct through the plan. The
empty case admits any budget. At a step the same first depth is
affordable because $`C_s(k)\le b\le b'`, and subtracting the same
natural number preserves the order of the budgets. The tail induction
hypothesis therefore keeps the old depths and radius at the new
remainder. The step rule then keeps the total radius. In particular use
a plan attaining $`V(L,b)` and regard it as feasible at $`b'`.
The lower-bound half of N1-QB-06 at budget $`b'` gives the claimed
inequality. $`\square`

**Lean 4 · N1-QB-E3**

```
theorem budgetPlan_mono {blocks : List (ℕ × ℝ)} {small large : ℕ}
    {depths : List ℕ} {radius : ℝ} (plan : BudgetPlan blocks small depths radius)
    (grow : small ≤ large) : BudgetPlan blocks large depths radius := by
  induction plan generalizing large with
  | empty => exact .empty large
  | step cost tail ih =>
      exact .step (cost.trans grow) (ih (Nat.sub_le_sub_right grow _))
```

```
theorem bestBudgetRadius_antitone (blocks : List (ℕ × ℝ)) {small large : ℕ}
    (grow : small ≤ large) : bestBudgetRadius blocks large ≤ bestBudgetRadius blocks small := by
  obtain ⟨depths, plan⟩ := (bestBudgetRadius_spec blocks small).1
  exact (bestBudgetRadius_spec blocks large).2 depths _ (budgetPlan_mono plan grow)
```

### Solution N1-QB-E4

[Exercise N1-QB-E4](MathBooks/Studies/CalculusProofCompanion/index.html#Exercise-N1-QB-E4). If the value passes the test,
the attaining plan in N1-QB-06 passes with that exact radius. If some
plan of radius $`q` passes, then the lower-bound property gives
$`V(L,b)\le q\le\varepsilon`. A failed test excludes feasible
certificates with these inputs. It leaves open whether tighter curvature
bounds would yield a different answer. $`\square`

**Lean 4 · N1-QB-E4**

```
theorem bestBudgetRadius_tolerance (blocks : List (ℕ × ℝ)) (budget : ℕ) (ε : ℝ) :
    bestBudgetRadius blocks budget ≤ ε ↔
      ∃ depths radius, BudgetPlan blocks budget depths radius ∧ radius ≤ ε := by
  obtain ⟨⟨depths, best⟩, lower⟩ := bestBudgetRadius_spec blocks budget
  constructor
  · intro pass
    exact ⟨depths, _, best, pass⟩
  · rintro ⟨other, radius, plan, pass⟩
    exact (lower other radius plan).trans pass
```
-/
