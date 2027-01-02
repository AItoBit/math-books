import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option warningAsError true

open MeasureTheory Set
open scoped Interval

namespace MathBooks.N1.Quadrature

/-- After n midpoint refinements, sum the left or right endpoint rectangles. -/
noncomputable def rectangles (right : Bool) (f : ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, a, b => (b - a) * (if right then f b else f a)
  | n + 1, a, b =>
      rectangles right f n a ((a + b) / 2) + rectangles right f n ((a + b) / 2) b

/-- Average the two endpoint sums of the same partition. -/
noncomputable def trapezoidAverage (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) : ℝ :=
  (rectangles false f n a b + rectangles true f n a b) / 2

/-- Monotonicity puts the integrand between the two constant heights. -/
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

/-- The order on the two subintervals also handles a degenerate panel. -/
theorem midpoint_order {a b : ℝ} (hab : a ≤ b) :
    a ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ b := by
  constructor <;> linarith

/-- Each child inherits the interval, which preserves the enclosure by additivity. -/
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

/-- Interior samples cancel because the two children have the same width. -/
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

/-- Half the endpoint gap is an absolute error budget. -/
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

/-- At a zero-length interval both sums and the integral vanish at every depth. -/
theorem degenerate_panel (f : ℝ → ℝ) (n : ℕ) (a : ℝ) :
    rectangles false f n a a = 0 ∧ rectangles true f n a a = 0 ∧
      (∫ x in a..a, f x) = 0 := by
  induction n with
  | zero => simp [rectangles]
  | succ n ih =>
    have hm : (a + a) / 2 = a := by ring
    simp [rectangles, hm, ih.1, ih.2.1]

/-- Zero endpoint heights do not control the integral of a general continuous function. -/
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

/-- Two panels certify the integral of a shifted square even where the heights are negative. -/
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

/-- A constant produces a zero-width enclosure at every depth. -/
theorem constant_exact (n : ℕ) (a b c : ℝ) (hab : a ≤ b) :
    trapezoidAverage (fun _ : ℝ => c) n a b = (b - a) * c := by
  have hm : MonotoneOn (fun _ : ℝ => c) (Icc a b) :=
    fun _ _ _ _ _ => le_rfl
  have h := trapezoid_error n hab (intervalIntegrable_const (c := c) (μ := volume)) hm
  have hz : |trapezoidAverage (fun _ : ℝ => c) n a b - (b - a) * c| ≤ 0 := by
    simpa [smul_eq_mul] using h
  have he := le_antisymm hz (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp he)

/-- If evaluation and accumulation add bounded error, charge it separately. -/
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

#print axioms rectangles
#print axioms trapezoidAverage
#print axioms panel_encloses
#print axioms midpoint_order
#print axioms dyadic_encloses
#print axioms dyadic_width
#print axioms trapezoid_error
#print axioms degenerate_panel
#print axioms equal_endpoints_counterexample
#print axioms shifted_square_example
#print axioms constant_exact
#print axioms error_with_report


/-- The nonnegative weight inside a panel vanishes at both endpoints. -/
noncomputable def panelWeight (a b x : ℝ) : ℝ := (x - a) * (b - x)

/-- Panel order is exactly what gives both factors the desired sign. -/
theorem panelWeight_nonneg {a b x : ℝ} (hx : x ∈ Icc a b) :
    0 ≤ panelWeight a b x :=
  mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)

/-- The total weight is the cube of the panel width divided by six. -/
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

/-- Twice integrating the panel weight against the second derivative gives the signed error. -/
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

/-- Lower and upper curvature bounds give distinct sides of the error enclosure. -/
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

/-- Two half-width panels add a quarter of the cubic weight at the previous depth. -/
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

/-- Solving the signed error inequalities gives an interval for the integral itself. -/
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

/-- Opposite endpoint comparisons at the midpoint rule out either monotonicity. -/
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

/-- For constant curvature, the two sides of the signed certificate coincide. -/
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

/-- Independent evaluation of the square verifies the signed error at two depths. -/
theorem square_signed_example :
    trapezoidAverage (fun x : ℝ => x ^ 2) 0 (-1) 1 -
        (∫ x in (-1 : ℝ)..1, x ^ 2) = 4 / 3 ∧
      trapezoidAverage (fun x : ℝ => x ^ 2) 1 (-1) 1 -
        (∫ x in (-1 : ℝ)..1, x ^ 2) = 1 / 3 := by
  rw [integral_pow]
  constructor <;> norm_num [trapezoidAverage, rectangles]

/-- A nonpositive second derivative gives a trapezoid underestimate. -/
theorem concave_underestimate (n : ℕ) {f f₁ g : ℝ → ℝ} {a b lower : ℝ}
    (hab : a ≤ b) (hf : ∀ x ∈ Icc a b, HasDerivAt f (f₁ x) x)
    (hf₁ : ∀ x ∈ Icc a b, HasDerivAt f₁ (g x) x)
    (hg : ContinuousOn g (Icc a b))
    (hcurv : ∀ x ∈ Icc a b, lower ≤ g x ∧ g x ≤ 0) :
    trapezoidAverage f n a b ≤ (∫ x in a..b, f x) := by
  have h := (dyadic_signed_error n hab hf hf₁ hg hcurv).2
  exact sub_nonpos.mp (by simpa only [zero_mul] using h)

/-- An affine rate integrates exactly with the trapezoid rule at every depth. -/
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

#print axioms panelWeight
#print axioms panelWeight_nonneg
#print axioms panelWeight_integral
#print axioms panel_error_identity
#print axioms panel_signed_error
#print axioms dyadic_signed_error
#print axioms signed_integral_enclosure
#print axioms square_on_symmetric_interval
#print axioms square_signed_certificate
#print axioms square_signed_example
#print axioms concave_underestimate
#print axioms affine_exact


/-- Width-dependent curvature factor for a depth-n dyadic block. -/
noncomputable def curvatureScale (n : ℕ) (a b : ℝ) : ℝ :=
  (1 / 4 : ℝ) ^ n * (b - a) ^ 3 / 12

/-- An integrable interval, an estimate, and bounds on estimate minus integral. -/
structure SignedCertificate (f : ℝ → ℝ) (a b estimate lower upper : ℝ) : Prop where
  integrable : IntervalIntegrable f volume a b
  lower_le : lower ≤ estimate - (∫ x in a..b, f x)
  le_upper : estimate - (∫ x in a..b, f x) ≤ upper

/-- Turn the preceding signed dyadic bound into a certificate for one block. -/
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

/-- Adjacent signed certificates compose by adding estimates and bounds. -/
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

/-- Solving the signed inequalities gives bounds on the integral. -/
theorem SignedCertificate.integral_bounds {f : ℝ → ℝ} {a b s lower upper : ℝ}
    (cert : SignedCertificate f a b s lower upper) :
    s - upper ≤ (∫ x in a..b, f x) ∧ (∫ x in a..b, f x) ≤ s - lower := by
  exact ⟨by linarith only [cert.le_upper], by linarith only [cert.lower_le]⟩

/-- Correct by the midpoint of the error range and retain half its width. -/
theorem SignedCertificate.centered {f : ℝ → ℝ} {a b s lower upper : ℝ}
    (cert : SignedCertificate f a b s lower upper) :
    |(s - (lower + upper) / 2) - (∫ x in a..b, f x)| ≤
      (upper - lower) / 2 := by
  apply abs_le.mpr
  exact ⟨by linarith only [cert.lower_le], by linarith only [cert.le_upper]⟩

/-- Widening both bounds preserves a certificate for the same estimate. -/
theorem SignedCertificate.widen {f : ℝ → ℝ} {a b s lower upper lo hi : ℝ}
    (cert : SignedCertificate f a b s lower upper)
    (hl : lo ≤ lower) (hu : upper ≤ hi) :
    SignedCertificate f a b s lo hi :=
  ⟨cert.integrable, hl.trans cert.lower_le, cert.le_upper.trans hu⟩

/-- The two derivatives of the cubic used in the split example. -/
theorem cubic_derivatives (x : ℝ) :
    HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x ∧
      HasDerivAt (fun y : ℝ => 3 * y ^ 2) (6 * x) x := by
  constructor
  · exact hasDerivAt_pow 3 x
  · convert (hasDerivAt_pow 2 x).const_mul (3 : ℝ) using 1
    ring

/-- Separate curvature bounds for the cubic on the two sides of zero. -/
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

/-- Evaluate the contribution of each of the three sampled panels. -/
theorem cubic_panel_values :
    trapezoidAverage (fun x : ℝ => x ^ 3) 0 (-2) (-1) = -9 / 2 ∧
      trapezoidAverage (fun x : ℝ => x ^ 3) 0 (-1) 0 = -1 / 2 ∧
      trapezoidAverage (fun x : ℝ => x ^ 3) 0 0 1 = 1 / 2 := by
  norm_num [trapezoidAverage, rectangles]

/-- Independently compute the estimate and the integral for the worked example. -/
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

/-- The integral interval, its center, and the certified radius in the example. -/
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

/-- A zero-width panel contributes neither sampled area, integral nor cubic weight. -/
theorem zero_width_panel (f : ℝ → ℝ) (a : ℝ) :
    trapezoidAverage f 0 a a = 0 ∧ (∫ x in a..a, f x) = 0 ∧
      ∀ n : ℕ, curvatureScale n a a = 0 := by
  refine ⟨?_, intervalIntegral.integral_same, ?_⟩
  · simp [trapezoidAverage, rectangles]
  · intro n
    simp [curvatureScale]

/-- Oddness does not force cancellation on an asymmetric mesh. -/
theorem cubic_asymmetric_mesh :
    trapezoidAverage (fun x : ℝ => x ^ 3) 0 (-1) 0 +
        trapezoidAverage (fun x : ℝ => x ^ 3) 1 0 1 = -3 / 16 ∧
      (∫ x in (-1 : ℝ)..1, x ^ 3) = 0 := by
  constructor
  · norm_num [trapezoidAverage, rectangles]
  · rw [integral_pow]
    norm_num

/-- A common curvature range gives a strictly wider interval on the same mesh. -/
theorem cubic_coarse_budget :
    (-12 : ℝ) * (curvatureScale 1 (-2) 0 + curvatureScale 0 0 1) = -3 ∧
      6 * (curvatureScale 1 (-2) 0 + curvatureScale 0 0 1) = (3 / 2 : ℝ) ∧
      (-3 : ℝ) < -2 ∧ (1 / 2 : ℝ) < 3 / 2 := by
  norm_num [curvatureScale]

/-- One extra bisection on the wider block reduces the certified radius more. -/
theorem cubic_refinement_radii :
    (6 * curvatureScale 0 0 1 - (-12) * curvatureScale 2 (-2) 0) / 2 =
        (1 / 2 : ℝ) ∧
      (6 * curvatureScale 1 0 1 - (-12) * curvatureScale 1 (-2) 0) / 2 = 17 / 16 ∧
      (1 / 2 : ℝ) < 17 / 16 := by
  norm_num [curvatureScale]

#print axioms curvatureScale
#print axioms SignedCertificate
#print axioms dyadic_certificate
#print axioms SignedCertificate.append
#print axioms SignedCertificate.integral_bounds
#print axioms SignedCertificate.centered
#print axioms SignedCertificate.widen
#print axioms cubic_derivatives
#print axioms cubic_split_certificate
#print axioms cubic_panel_values
#print axioms cubic_split_values
#print axioms cubic_split_enclosure
#print axioms zero_width_panel
#print axioms cubic_asymmetric_mesh
#print axioms cubic_coarse_budget
#print axioms cubic_refinement_radii

/-- Half the signed-error width contributed by one block. -/
noncomputable def blockRadius (n : ℕ) (a b lower upper : ℝ) : ℝ :=
  (upper - lower) * curvatureScale n a b / 2

/-- An ordered block and an ordered curvature range give a nonnegative radius. -/
theorem blockRadius_nonneg (n : ℕ) {a b lower upper : ℝ}
    (hab : a ≤ b) (hcurv : lower ≤ upper) :
    0 ≤ blockRadius n a b lower upper := by
  have hwidth : 0 ≤ b - a := sub_nonneg.mpr hab
  have hspread : 0 ≤ upper - lower := sub_nonneg.mpr hcurv
  unfold blockRadius curvatureScale
  positivity

/-- Collapsed intervals and exact curvature ranges contribute zero radius. -/
theorem blockRadius_vanishes (n : ℕ) (a b lower upper : ℝ) :
    blockRadius n a a lower upper = 0 ∧ blockRadius n a b lower lower = 0 := by
  simp [blockRadius, curvatureScale]

/-- At fixed endpoints the curvature factor is quartered by an extra level. -/
theorem curvatureScale_succ (n : ℕ) (a b : ℝ) :
    curvatureScale (n + 1) a b = curvatureScale n a b / 4 := by
  simp only [curvatureScale, pow_succ]
  ring

/-- One step buys three quarters of the old radius when the bounds stay fixed. -/
theorem blockRadius_refine (n : ℕ) (a b lower upper : ℝ) :
    blockRadius (n + 1) a b lower upper = blockRadius n a b lower upper / 4 ∧
      blockRadius n a b lower upper - blockRadius (n + 1) a b lower upper =
        3 * blockRadius n a b lower upper / 4 := by
  have h : blockRadius (n + 1) a b lower upper = blockRadius n a b lower upper / 4 := by
    unfold blockRadius
    rw [curvatureScale_succ]
    ring
  exact ⟨h, by rw [h]; ring⟩

/-- Two local curvature certificates yield a corrected estimate with additive radius. -/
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

/-- A one-block refinement passes exactly when the gain covers the shortfall. -/
theorem refinement_tolerance (left right tolerance : ℝ) :
    (left / 4 + right ≤ tolerance ↔ left + right - tolerance ≤ 3 * left / 4) ∧
    (left + right / 4 ≤ tolerance ↔ left + right - tolerance ≤ 3 * right / 4) := by
  constructor <;> constructor <;> intro h <;> linarith only [h]

/-- On a dyadic mesh, every panel becomes two panels at the next level. -/
def dyadicPanelCount : ℕ → ℕ
  | 0 => 1
  | n + 1 => dyadicPanelCount n + dyadicPanelCount n

theorem dyadicPanelCount_eq_pow (n : ℕ) : dyadicPanelCount n = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change dyadicPanelCount n + dyadicPanelCount n = 2 ^ (n + 1)
      rw [ih, pow_succ, mul_two]

theorem dyadicPanelCount_added (n : ℕ) :
    dyadicPanelCount (n + 1) - dyadicPanelCount n = 2 ^ n := by
  have h : dyadicPanelCount (n + 1) = dyadicPanelCount n + 2 ^ n := by
    change dyadicPanelCount n + dyadicPanelCount n = dyadicPanelCount n + 2 ^ n
    exact congrArg (dyadicPanelCount n + ·) (dyadicPanelCount_eq_pow n)
  rw [h]
  exact Nat.add_sub_cancel_left _ _

/-- Each new midpoint is interior, and the midpoint of a later panel is distinct. -/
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

/-- Positive panel costs allow comparison of gains without division. -/
theorem gain_rate_iff (left right leftCost rightCost : ℝ)
    (hleft : 0 < leftCost) (hright : 0 < rightCost) :
    (3 * left / 4) / leftCost ≤ (3 * right / 4) / rightCost ↔
      left * rightCost ≤ right * leftCost := by
  rw [div_le_div_iff₀ hleft hright]
  constructor <;> intro h <;> nlinarith only [h]

/-- With equal costs the gain-rate ordering is the radius ordering. -/
theorem gain_rate_equal_cost (left right cost : ℝ) (hcost : 0 < cost) :
    (3 * left / 4) / cost ≤ (3 * right / 4) / cost ↔ left ≤ right := by
  rw [gain_rate_iff left right cost cost hcost hcost]
  constructor
  · intro h
    by_contra hn
    exact (not_lt_of_ge h) (mul_lt_mul_of_pos_right (lt_of_not_ge hn) hcost)
  · intro h
    exact mul_le_mul_of_nonneg_right h hcost.le

/-- The left refinement works at tolerance three quarters on the split cubic. -/
theorem cubic_refinement_tolerance :
    blockRadius 1 (-2) 0 (-12) 0 = 1 ∧ blockRadius 0 0 1 0 6 = 1 / 4 ∧
      dyadicPanelCount 1 = 2 ∧ dyadicPanelCount 0 = 1 ∧
      (3 * blockRadius 1 (-2) 0 (-12) 0 / 4) / 2 = 3 / 8 ∧
      (3 * blockRadius 0 0 1 0 6 / 4) / 1 = 3 / 16 ∧
      blockRadius 2 (-2) 0 (-12) 0 + blockRadius 0 0 1 0 6 ≤ 3 / 4 ∧
      3 / 4 < blockRadius 1 (-2) 0 (-12) 0 + blockRadius 1 0 1 0 6 := by
  norm_num [blockRadius, curvatureScale, dyadicPanelCount]

/-- The constant example has zero first and second derivative. -/
theorem greedy_zero_derivatives (x : ℝ) :
    HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x ∧
    HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x :=
  ⟨hasDerivAt_const x 0, hasDerivAt_const x 0⟩

/-- Unit blocks with valid loose curvature ranges realize the two initial radii. -/
theorem greedy_example_radii :
    (∀ x ∈ Icc (0 : ℝ) 1, (0 : ℝ) ≤ (fun _ : ℝ => 0) x ∧
      (fun _ : ℝ => 0) x ≤ 96) ∧
    (∀ x ∈ Icc (1 : ℝ) 2, (0 : ℝ) ≤ (fun _ : ℝ => 0) x ∧
      (fun _ : ℝ => 0) x ≤ 72 / 5) ∧
    blockRadius 1 0 1 0 96 = 1 ∧ blockRadius 0 1 2 0 (72 / 5) = 3 / 5 := by
  refine ⟨fun _ _ => ⟨le_rfl, by norm_num⟩, fun _ _ => ⟨le_rfl, by norm_num⟩, ?_, ?_⟩
  all_goals norm_num [blockRadius, curvatureScale]

/-- With two panels available, the higher gain rate can miss a feasible tolerance. -/
theorem greedy_rate_counterexample :
    (3 * (1 : ℝ) / 4) / 2 = 3 / 8 ∧
    (3 * (3 / 5 : ℝ) / 4) / 1 = 9 / 20 ∧ (3 / 8 : ℝ) < 9 / 20 ∧
    dyadicPanelCount 1 ≤ 2 ∧ 1 < dyadicPanelCount 1 ∧
    (1 : ℝ) + (3 / 5) / 4 = 23 / 20 ∧ (1 : ℝ) < 23 / 20 ∧
    (1 : ℝ) / 4 + 3 / 5 = 17 / 20 ∧ (17 / 20 : ℝ) ≤ 1 := by
  norm_num [dyadicPanelCount]

/-- Refining a block with an exact curvature range leaves the total radius fixed. -/
theorem refine_exact_left (n : ℕ) (a b lower right : ℝ) :
    blockRadius n a b lower lower + right = right ∧
      blockRadius (n + 1) a b lower lower + right = right := by
  simp [blockRadius, curvatureScale]

/-- For these radii the tolerance requires at least one refinement on both sides. -/
theorem two_refinements_required :
    (1 / 2 : ℝ) < (3 / 5) / 4 + 2 / 5 ∧
    (1 / 2 : ℝ) < 3 / 5 + (2 / 5) / 4 ∧
    (3 / 5 : ℝ) / 4 + (2 / 5) / 4 ≤ 1 / 2 := by
  norm_num

/-- A fixed right-hand radius above tolerance cannot be offset on the left. -/
theorem fixed_right_obstructs {a b lower upper right tolerance : ℝ}
    (hab : a ≤ b) (hcurv : lower ≤ upper) (h : tolerance < right) (n : ℕ) :
    tolerance < blockRadius n a b lower upper + right := by
  have nonneg := blockRadius_nonneg n hab hcurv
  linarith only [h, nonneg]

#print axioms blockRadius
#print axioms blockRadius_nonneg
#print axioms blockRadius_vanishes
#print axioms curvatureScale_succ
#print axioms blockRadius_refine
#print axioms dyadic_split_centered
#print axioms refinement_tolerance
#print axioms dyadicPanelCount
#print axioms dyadicPanelCount_eq_pow
#print axioms dyadicPanelCount_added
#print axioms midpoint_nodes_distinct
#print axioms gain_rate_iff
#print axioms gain_rate_equal_cost
#print axioms cubic_refinement_tolerance
#print axioms greedy_example_radii
#print axioms greedy_zero_derivatives
#print axioms greedy_rate_counterexample
#print axioms refine_exact_left
#print axioms two_refinements_required
#print axioms fixed_right_obstructs

/-- Sum the number of new midpoint samples over the requested refinements. -/
def refinementCost (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => refinementCost start k + dyadicPanelCount (start + k)

/-- Each intermediate panel count cancels between consecutive mesh sizes. -/
theorem refinementCost_telescope (start k : ℕ) :
    refinementCost start k + dyadicPanelCount start = dyadicPanelCount (start + k) := by
  induction k with
  | zero => simp [refinementCost]
  | succ k ih =>
      change refinementCost start k + dyadicPanelCount (start + k) +
        dyadicPanelCount start = dyadicPanelCount (start + k) + dyadicPanelCount (start + k)
      rw [Nat.add_right_comm, ih]

/-- At each positive-length block, each level buys at least one new panel. -/
theorem levels_le_refinementCost (start k : ℕ) : k ≤ refinementCost start k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
      have panels : 0 < dyadicPanelCount (start + k) := by
        rw [dyadicPanelCount_eq_pow]
        positivity
      change k + 1 ≤ refinementCost start k + dyadicPanelCount (start + k)
      omega

/-- The extra depths that fit a two-block panel budget. -/
def budgetAllocations (leftStart rightStart budget : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (budget + 1)) ×ˢ (Finset.range (budget + 1))).filter
    (fun p => refinementCost leftStart p.1 + refinementCost rightStart p.2 ≤ budget)

/-- The finite grid discards no affordable allocation. -/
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

/-- Divide each initial radius by four for every additional level on that block. -/
noncomputable def allocationRadius (left right : ℝ) (p : ℕ × ℕ) : ℝ :=
  left * (1 / 4) ^ p.1 + right * (1 / 4) ^ p.2

/-- Increasing the depth multiplies the initial block radius by a power of one quarter. -/
theorem blockRadius_add_depth (start k : ℕ) (a b lower upper : ℝ) :
    blockRadius (start + k) a b lower upper =
      blockRadius start a b lower upper * (1 / 4) ^ k := by
  unfold blockRadius curvatureScale
  rw [pow_add]
  ring

/-- Some affordable pair attains a radius no greater than any other affordable pair. -/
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

/-- Testing a minimizer decides whether the fixed radii can certify the tolerance. -/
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

/-- Enlarging the budget preserves each existing option. -/
theorem budgetAllocations_mono (leftStart rightStart : ℕ) {small large : ℕ}
    (h : small ≤ large) :
    budgetAllocations leftStart rightStart small ⊆ budgetAllocations leftStart rightStart large := by
  intro p hp
  exact mem_budgetAllocations.mpr (mem_budgetAllocations.mp hp |>.trans h)

/-- The only allocation with a zero budget makes no extra refinements. -/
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

/-- Two panels permit no refinement, one additional right level, or one additional left level. -/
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

/-- The minimum over all two-panel options is achieved on the left. -/
theorem budget_two_minimum :
    allocationRadius 1 (3 / 5) (1, 0) = 17 / 20 ∧
      ∀ q ∈ budgetAllocations 1 0 2, 17 / 20 ≤ allocationRadius 1 (3 / 5) q := by
  constructor
  · norm_num [allocationRadius]
  · intro q hq
    rcases budget_two_options.mp hq with rfl | rfl | rfl <;> norm_num [allocationRadius]

/-- At budget three, refining the right twice has the same cost as refining each once,
but produces a strictly larger certified radius for the specified initial radii. -/
theorem same_cost_different_radius :
    refinementCost 1 0 + refinementCost 0 2 = 3 ∧
      refinementCost 1 1 + refinementCost 0 1 = 3 ∧
      allocationRadius 1 (3 / 5) (0, 2) = 83 / 80 ∧
      allocationRadius 1 (3 / 5) (1, 1) = 2 / 5 ∧
      allocationRadius 1 (3 / 5) (1, 1) < allocationRadius 1 (3 / 5) (0, 2) := by
  norm_num [refinementCost, dyadicPanelCount, allocationRadius]

#print axioms refinementCost
#print axioms refinementCost_telescope
#print axioms levels_le_refinementCost
#print axioms budgetAllocations
#print axioms mem_budgetAllocations
#print axioms allocationRadius
#print axioms blockRadius_add_depth
#print axioms budgetAllocations_minimum
#print axioms optimal_allocation_tolerance
#print axioms budgetAllocations_mono
#print axioms zero_budget_allocation
#print axioms budget_two_options
#print axioms budget_two_minimum
#print axioms same_cost_different_radius

end MathBooks.N1.Quadrature
