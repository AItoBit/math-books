import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option warningAsError true

namespace MathBooks.N1.Newton

noncomputable def step (a x : ℝ) : ℝ := (x + a / x) / 2

theorem tangent_zero (a x : ℝ) (hx : x ≠ 0) :
    x ^ 2 - a + 2 * x * (step a x - x) = 0 := by
  unfold step
  field_simp [hx] <;> ring

theorem error_identity (r x : ℝ) (hx : x ≠ 0) :
    step (r ^ 2) x - r = (x - r) ^ 2 / (2 * x) := by
  unfold step
  field_simp [hx] <;> ring

theorem step_above_root (r x : ℝ) (hx : 0 < x) :
    r ≤ step (r ^ 2) x := by
  apply sub_nonneg.mp
  rw [error_identity r x (ne_of_gt hx)]
  exact div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) hx.le)

theorem step_halves_upper_error (r x : ℝ) (hr : 0 < r) (hrx : r ≤ x) :
    step (r ^ 2) x - r ≤ (x - r) / 2 := by
  have hx : 0 < x := lt_of_lt_of_le hr hrx
  rw [error_identity r x (ne_of_gt hx)]
  apply (div_le_iff₀ (show 0 < 2 * x by linarith)).2
  have h := mul_nonneg (sub_nonneg.mpr hrx) hr.le
  nlinarith only [h]

theorem negative_fixed_point : step 4 (-2) = -2 := by
  norm_num [step]

theorem positive_fixed_point (r : ℝ) (hr : 0 < r) : step (r ^ 2) r = r := by
  apply sub_eq_zero.mp
  rw [error_identity r r (ne_of_gt hr)]
  simp

theorem two_steps : step 2 (step 2 (3 / 2)) = 577 / 408 := by
  norm_num [step]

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

/-- The lower endpoint paired with a positive upper estimate. -/
noncomputable def lower (a u : ℝ) : ℝ := a / u

theorem lower_le_root (r u : ℝ) (hr : 0 < r) (hru : r ≤ u) :
    lower (r ^ 2) u ≤ r := by
  have hu := lt_of_lt_of_le hr hru
  unfold lower
  apply (div_le_iff₀ hu).2
  calc
    r ^ 2 = r * r := by ring
    _ ≤ r * u := mul_le_mul_of_nonneg_left hru hr.le

theorem upper_step (r u : ℝ) (hr : 0 < r) (hru : r ≤ u) :
    r ≤ step (r ^ 2) u ∧ step (r ^ 2) u ≤ u := by
  have hu := lt_of_lt_of_le hr hru
  have hl := (lower_le_root r u hr hru).trans hru
  change r ^ 2 / u ≤ u at hl
  refine ⟨step_above_root r u hu, ?_⟩
  unfold step
  linarith only [hl]

theorem lower_mono_as_upper_decreases (a v u : ℝ) (ha : 0 ≤ a)
    (hv : 0 < v) (hvu : v ≤ u) :
    lower a u ≤ lower a v := by
  have hu := lt_of_lt_of_le hv hvu
  unfold lower
  apply (div_le_iff₀ hv).2
  calc
    a / u * v ≤ a / u * u :=
      mul_le_mul_of_nonneg_left hvu (div_nonneg ha hu.le)
    _ = a := by field_simp [ne_of_gt hu]

theorem bracket_step (r u : ℝ) (hr : 0 < r) (hru : r ≤ u) :
    lower (r ^ 2) u ≤ lower (r ^ 2) (step (r ^ 2) u) ∧
    lower (r ^ 2) (step (r ^ 2) u) ≤ r ∧
    r ≤ step (r ^ 2) u ∧ step (r ^ 2) u ≤ u := by
  obtain ⟨hrv, hvu⟩ := upper_step r u hr hru
  exact ⟨lower_mono_as_upper_decreases (r ^ 2) _ _ (sq_nonneg r)
    (lt_of_lt_of_le hr hrv) hvu, lower_le_root r _ hr hrv, hrv, hvu⟩

theorem width_halves (r u : ℝ) (hr : 0 < r) (hru : r ≤ u) :
    step (r ^ 2) u - lower (r ^ 2) (step (r ^ 2) u) ≤
      (u - lower (r ^ 2) u) / 2 := by
  have hl := (bracket_step r u hr hru).1
  calc
    step (r ^ 2) u - lower (r ^ 2) (step (r ^ 2) u) ≤
        step (r ^ 2) u - lower (r ^ 2) u := sub_le_sub_left hl _
    _ = (u - lower (r ^ 2) u) / 2 := by unfold step lower; ring

/-- Iterate the upper update from the supplied initial upper endpoint. -/
noncomputable def iterates (a u : ℝ) : ℕ → ℝ
  | 0 => u
  | n + 1 => step a (iterates a u n)

theorem iterates_enclose (r u : ℝ) (hr : 0 < r) (hru : r ≤ u) (n : ℕ) :
    lower (r ^ 2) (iterates (r ^ 2) u n) ≤ r ∧
      r ≤ iterates (r ^ 2) u n := by
  induction n with
  | zero => exact ⟨lower_le_root r u hr hru, hru⟩
  | succ n ih =>
      have h := (bracket_step r (iterates (r ^ 2) u n) hr ih.2).2
      exact ⟨h.1, h.2.1⟩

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

theorem midpoint_error (l r u : ℝ) (hl : l ≤ r) (hu : r ≤ u) :
    |(l + u) / 2 - r| ≤ (u - l) / 2 := by
  apply abs_le.mpr
  constructor
  · linarith only [hu]
  · linarith only [hl]

theorem stop_with_midpoint (l r u tolerance : ℝ) (hl : l ≤ r) (hu : r ≤ u)
    (hwidth : u - l ≤ 2 * tolerance) :
    |(l + u) / 2 - r| ≤ tolerance := by
  calc
    _ ≤ (u - l) / 2 := midpoint_error l r u hl hu
    _ ≤ tolerance := by linarith only [hwidth]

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

theorem bracket_at_root (r : ℝ) (hr : 0 < r) :
    lower (r ^ 2) r = r ∧ step (r ^ 2) r = r := by
  refine ⟨?_, positive_fixed_point r hr⟩
  unfold lower
  field_simp [ne_of_gt hr] <;> ring

end MathBooks.N1.Newton

#print axioms MathBooks.N1.Newton.tangent_zero
#print axioms MathBooks.N1.Newton.error_identity
#print axioms MathBooks.N1.Newton.step_above_root
#print axioms MathBooks.N1.Newton.step_halves_upper_error
#print axioms MathBooks.N1.Newton.negative_fixed_point
#print axioms MathBooks.N1.Newton.positive_fixed_point
#print axioms MathBooks.N1.Newton.two_steps
#print axioms MathBooks.N1.Newton.two_steps_certificate
#print axioms MathBooks.N1.Newton.step
#print axioms MathBooks.N1.Newton.lower
#print axioms MathBooks.N1.Newton.lower_le_root
#print axioms MathBooks.N1.Newton.upper_step
#print axioms MathBooks.N1.Newton.lower_mono_as_upper_decreases
#print axioms MathBooks.N1.Newton.bracket_step
#print axioms MathBooks.N1.Newton.width_halves
#print axioms MathBooks.N1.Newton.iterates
#print axioms MathBooks.N1.Newton.iterates_enclose
#print axioms MathBooks.N1.Newton.iterates_width
#print axioms MathBooks.N1.Newton.midpoint_error
#print axioms MathBooks.N1.Newton.stop_with_midpoint
#print axioms MathBooks.N1.Newton.first_step_from_below
#print axioms MathBooks.N1.Newton.seven_first_bracket
#print axioms MathBooks.N1.Newton.seven_two_step_stop
#print axioms MathBooks.N1.Newton.bracket_at_root
