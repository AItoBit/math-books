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

end MathBooks.N1.Newton

#print axioms MathBooks.N1.Newton.tangent_zero
#print axioms MathBooks.N1.Newton.error_identity
#print axioms MathBooks.N1.Newton.step_above_root
#print axioms MathBooks.N1.Newton.step_halves_upper_error
#print axioms MathBooks.N1.Newton.negative_fixed_point
#print axioms MathBooks.N1.Newton.positive_fixed_point
#print axioms MathBooks.N1.Newton.two_steps
#print axioms MathBooks.N1.Newton.two_steps_certificate
