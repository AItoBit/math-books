import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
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
  rw [intervalIntegral.integral_sub hs hi, intervalIntegral.integral_pow,
    intervalIntegral.integral_id]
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
  norm_num at h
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

end MathBooks.N1.Quadrature
