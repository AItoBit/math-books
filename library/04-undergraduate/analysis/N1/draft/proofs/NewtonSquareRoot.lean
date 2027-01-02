import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option warningAsError true

namespace MathBooks.N1.Newton

noncomputable def step (a x : ℝ) : ℝ := (x + a / x) / 2

/-- The height of the tangent to the shifted square at input x, evaluated at t. -/
noncomputable def quadTangent (a x t : ℝ) : ℝ := x ^ 2 - a + 2 * x * (t - x)

/-- Subtracting the target does not change the slope of the square. -/
theorem shifted_square_derivative (a x : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ 2 - a) (2 * x) x := by
  have hs : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    convert (hasDerivAt_id x).pow 2 using 1
    · funext t
      rfl
    · norm_num
  exact hs.sub_const a

theorem tangent_zero (a x : ℝ) (hx : x ≠ 0) :
    x ^ 2 - a + 2 * x * (step a x - x) = 0 := by
  unfold step
  field_simp [hx] <;> ring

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

theorem tangent_at_zero (a t : ℝ) : quadTangent a 0 t = -a := by
  simp [quadTangent]

theorem tangent_at_zero_zero_iff (a t : ℝ) : quadTangent a 0 t = 0 ↔ a = 0 := by
  rw [tangent_at_zero, neg_eq_zero]

theorem two_steps_first : step 2 (3 / 2) = 17 / 12 := by
  norm_num [step]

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
  rw [two_steps_first]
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

/-- The next width is the square of the old width divided by four times
    the newly computed upper endpoint. -/
theorem enclosure_width_exact (a u : ℝ) (ha : 0 ≤ a) (hu : 0 < u) :
    step a u - lower a (step a u) = (u - lower a u) ^ 2 / (4 * step a u) := by
  let v := step a u
  have hv : 0 < v := by
    exact div_pos (add_pos_of_pos_of_nonneg hu (div_nonneg ha hu.le)) (by norm_num)
  have hul : u * lower a u = a := by
    unfold lower
    field_simp [ne_of_gt hu] <;> ring
  have hvform : v = (u + lower a u) / 2 := rfl
  have hsquare : v ^ 2 - a = (u - lower a u) ^ 2 / 4 := by
    calc
      _ = ((u + lower a u) / 2) ^ 2 - u * lower a u := by rw [hul, hvform]
      _ = _ := by ring
  change v - a / v = (u - lower a u) ^ 2 / (4 * v)
  calc
    _ = (v ^ 2 - a) / v := by field_simp [ne_of_gt hv] <;> ring
    _ = _ := by rw [hsquare]; field_simp [ne_of_gt hv] <;> ring

/-- This bound uses only the old endpoints, before taking the next step. -/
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

/-- A positive computed lower endpoint turns absolute error into relative error. -/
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
    _ = _ := by field_simp [ne_of_gt hl] <;> ring

theorem stop_with_relative_midpoint (l r u tolerance : ℝ) (hl : 0 < l)
    (hlr : l ≤ r) (hru : r ≤ u) (hwidth : u - l ≤ 2 * l * tolerance) :
    |(l + u) / 2 - r| / r ≤ tolerance := by
  have htwo : 0 < 2 * l := mul_pos (by norm_num) hl
  exact (midpoint_relative_error l r u hl hlr hru).trans
    ((div_le_iff₀ htwo).2 (hwidth.trans_eq (mul_comm (2 * l) tolerance)))

theorem ten_next_width :
    lower 10 4 = 5 / 2 ∧ step 10 4 = 13 / 4 ∧
      step 10 4 - lower 10 (step 10 4) = 9 / 52 := by
  have hl : lower 10 4 = 5 / 2 := by norm_num [lower]
  have hv : step 10 4 = 13 / 4 := by norm_num [step]
  refine ⟨hl, hv, ?_⟩
  rw [enclosure_width_exact 10 4 (by norm_num) (by norm_num), hl, hv]
  norm_num

theorem ten_next_width_direct :
    lower 10 (13 / 4) = 40 / 13 ∧ (13 / 4 : ℝ) - 40 / 13 = 9 / 52 := by
  norm_num [lower]

theorem zero_width_relative_error (r : ℝ) (_hr : 0 < r) :
    |(r + r) / 2 - r| / r = 0 := by
  have hm : (r + r) / 2 = r := by ring
  rw [hm, sub_self, abs_zero, zero_div]

theorem relative_budget_scale (c l u : ℝ) (hc : 0 < c) (hl : 0 < l) :
    (c * u - c * l) / (2 * (c * l)) = (u - l) / (2 * l) := by
  field_simp [ne_of_gt hc, ne_of_gt hl] <;> ring

theorem absolute_width_relative_counterexample :
    (0 : ℝ) < 1 / 10 ∧ (1 / 10 : ℝ) ≤ 1 / 5 ∧ (1 / 5 : ℝ) ≤ 3 / 5 ∧
      ((3 / 5 : ℝ) - 1 / 10) / 2 ≤ 1 / 4 ∧
      1 / 4 < |((1 / 10 + 3 / 5) / 2 : ℝ) - 1 / 5| / (1 / 5) := by
  norm_num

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


/-- The factor 2⁻ⁿ is at most 1/(n+1), expressed without inversion. -/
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

/-- A sufficient step count using the initial width and the requested width. -/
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

/-- Every step at or beyond some finite index meets a positive width goal. -/
theorem eventually_iterates_width (r u goal : ℝ) (hr : 0 < r) (hru : r ≤ u)
    (hgoal : 0 < goal) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      iterates (r ^ 2) u n - lower (r ^ 2) (iterates (r ^ 2) u n) ≤ goal := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((u - lower (r ^ 2) u) / goal)
  refine ⟨N, fun n hn => iterates_width_at_budget r u goal hr hru hgoal.le n ?_⟩
  have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  apply (div_le_iff₀ hgoal).1
  linarith only [hN, hn']

/-- The initial lower endpoint remains a lower bound for all lower endpoints. -/
theorem iterates_lower_ge_initial (r u : ℝ) (hr : 0 < r) (hru : r ≤ u) (n : ℕ) :
    lower (r ^ 2) u ≤ lower (r ^ 2) (iterates (r ^ 2) u n) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
      let v := iterates (r ^ 2) u n
      have hrv : r ≤ v := (iterates_enclose r u hr hru n).2
      exact ih.trans (bracket_step r v hr hrv).1

/-- A single finite index suffices for both midpoint certificates. -/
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

/-- A narrow bracket gains a factor of at least four per update. -/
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

theorem initial_exact_root_midpoint (r : ℝ) (hr : 0 < r) :
    |(lower (r ^ 2) (iterates (r ^ 2) r 0) + iterates (r ^ 2) r 0) / 2 - r| = 0 ∧
    |(lower (r ^ 2) (iterates (r ^ 2) r 0) + iterates (r ^ 2) r 0) / 2 - r| / r = 0 := by
  have hl := (bracket_at_root r hr).1
  change |(lower (r ^ 2) r + r) / 2 - r| = 0 ∧
    |(lower (r ^ 2) r + r) / 2 - r| / r = 0
  rw [hl]
  have hm : (r + r) / 2 = r := by ring
  simp [hm]

theorem narrow_bracket_persists (r u : ℝ) (hr : 0 < r) (hru : r ≤ u)
    (hnarrow : u - lower (r ^ 2) u ≤ lower (r ^ 2) u) :
    step (r ^ 2) u - lower (r ^ 2) (step (r ^ 2) u) ≤
      lower (r ^ 2) (step (r ^ 2) u) := by
  have hbox := bracket_step r u hr hru
  have hw := width_quarters_of_narrow r u hr hru hnarrow
  have hle : lower (r ^ 2) u ≤ u := (lower_le_root r u hr hru).trans hru
  linarith only [hbox.1, hw, hle, hnarrow]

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

theorem strictly_positive_iterate_width (r u : ℝ) (hr : 0 < r) (hru : r < u) (n : ℕ) :
    0 < iterates (r ^ 2) u n - lower (r ^ 2) (iterates (r ^ 2) u n) := by
  have hlow := (iterates_enclose r u hr hru.le n).1
  exact sub_pos.mpr (hlow.trans_lt (strict_upper_iterate r u hr hru n))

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

#print axioms MathBooks.N1.Newton.quadTangent
#print axioms MathBooks.N1.Newton.shifted_square_derivative
#print axioms MathBooks.N1.Newton.tangent_zero_iff
#print axioms MathBooks.N1.Newton.tangent_at_zero
#print axioms MathBooks.N1.Newton.tangent_at_zero_zero_iff
#print axioms MathBooks.N1.Newton.two_steps_first
#print axioms MathBooks.N1.Newton.enclosure_width_exact
#print axioms MathBooks.N1.Newton.enclosure_width_budget
#print axioms MathBooks.N1.Newton.midpoint_relative_error
#print axioms MathBooks.N1.Newton.stop_with_relative_midpoint
#print axioms MathBooks.N1.Newton.ten_next_width
#print axioms MathBooks.N1.Newton.ten_next_width_direct
#print axioms MathBooks.N1.Newton.zero_width_relative_error
#print axioms MathBooks.N1.Newton.relative_budget_scale
#print axioms MathBooks.N1.Newton.absolute_width_relative_counterexample
#print axioms MathBooks.N1.Newton.seven_two_step_relative

#print axioms MathBooks.N1.Newton.dyadic_linear_budget
#print axioms MathBooks.N1.Newton.iterates_width_at_budget
#print axioms MathBooks.N1.Newton.eventually_iterates_width
#print axioms MathBooks.N1.Newton.iterates_lower_ge_initial
#print axioms MathBooks.N1.Newton.eventually_newton_midpoint
#print axioms MathBooks.N1.Newton.width_quarters_of_narrow
#print axioms MathBooks.N1.Newton.two_one_step_both_certificates
#print axioms MathBooks.N1.Newton.initial_exact_root_midpoint
#print axioms MathBooks.N1.Newton.narrow_bracket_persists
#print axioms MathBooks.N1.Newton.strict_upper_iterate
#print axioms MathBooks.N1.Newton.strictly_positive_iterate_width
