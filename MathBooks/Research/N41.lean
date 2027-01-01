import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

noncomputable section
namespace N41

/-!
# Holomorphic Dynamics

A study edition on quadratic maps, 2026

Iteration turns a holomorphic map into a sequence of maps.
Even the family z squared plus c displays fixed points,
attracting behavior and escaping orbits. This edition develops
these elementary mechanisms and a quantitative escape criterion.
The global theory of Julia sets and parameter space remains open
in this draft.
-/

/-!
# 1. Quadratic maps

For a fixed complex parameter c, the map sends z to z squared
plus c. We use ordinary function iteration to describe the orbit.

Exercise 1. Compute the first image.
-/
def step (c z : ℂ) : ℂ := z^2 + c
def orbit (c z : ℂ) (n : ℕ) : ℂ := (step c)^[n] z

theorem orbit_zero (c z : ℂ) : orbit c z 0 = z := rfl
theorem orbit_succ (c z : ℂ) (n : ℕ) :
    orbit c z (n+1) = step c (orbit c z n) := by
  exact Function.iterate_succ_apply' (step c) n z

theorem first_image (c z : ℂ) : orbit c z 1 = z^2+c := by
  rfl

/-!
# 2. The monomial case

At parameter zero, repeated squaring doubles the exponent at
every step. Induction turns this observation into a formula
valid for every iterate.

Exercise 2. Prove the iterate formula.
-/
theorem orbit_monomial (z : ℂ) (n : ℕ) :
    orbit 0 z n = z^(2^n) := by
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
    rw [orbit_succ]
    change (orbit 0 z n)^2 + 0 = z^(2^(n+1))
    rw [ih, add_zero, ← pow_mul, pow_succ (2 : ℕ) n]

/-!
# 3. Fixed points at zero

The fixed point equation factors into z times z minus one.
A product of complex numbers vanishes only when one factor does.

Exercise 3. Classify the fixed points.
-/
theorem fixed_zero_iff (z : ℂ) : step 0 z = z ↔ z = 0 ∨ z = 1 := by
  constructor
  · intro h
    have hz : z * (z-1) = 0 := by
      unfold step at h
      linear_combination h
    rcases mul_eq_zero.mp hz with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  · rintro (rfl | rfl) <;> norm_num [step]

/-!
# 4. Fixed points persist

A fixed point stays fixed under every iterate. The argument
applies to any function and will also be useful for periodic
orbits.

Exercise 4. Prove persistence for the quadratic family.
-/
theorem orbit_fixed (c z : ℂ) (h : step c z = z) (n : ℕ) :
    orbit c z n = z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [orbit_succ, ih, h]

/-!
# 5. Derivative of the map

The complex derivative at z is twice z. Its modulus at a fixed
point is the multiplier used to distinguish attracting and
repelling behavior.

Exercise 5. Differentiate the polynomial.
-/
theorem step_derivative (c z : ℂ) :
    HasDerivAt (step c) (2*z) z := by
  unfold step
  simpa using (HasDerivAt.add_const c (HasDerivAt.fun_pow (hasDerivAt_id z) 2))

theorem multiplier_zero : (2 : ℂ)*0 = 0 := by ring
theorem multiplier_one : (2 : ℂ)*1 = 2 := by ring

/-!
# 6. Moduli of the monomial orbit

The complex norm is multiplicative, so the modulus of the
orbit is the corresponding power of the initial modulus.
This reduces radial behavior to a real inequality.

Exercise 6. Compute the modulus.
-/
theorem orbit_norm (z : ℂ) (n : ℕ) :
    ‖orbit 0 z n‖ = ‖z‖^(2^n) := by
  rw [orbit_monomial, norm_pow]

theorem orbit_in_unit_disk (z : ℂ) (hz : ‖z‖ ≤ 1) (n : ℕ) :
    ‖orbit 0 z n‖ ≤ 1 := by
  rw [orbit_norm]
  exact pow_le_one₀ (norm_nonneg _) hz

/-!
# 7. A lower bound outside the disk

For a general parameter, the reverse triangle inequality
bounds the next modulus from below by the squared current
modulus minus the parameter modulus.

Exercise 7. Establish the reverse triangle estimate.
-/
theorem step_lower (c z : ℂ) : ‖z‖^2 - ‖c‖ ≤ ‖step c z‖ := by
  have h := norm_sub_norm_le (z^2) (-c)
  simpa [step, norm_pow, sub_neg_eq_add] using h

/-!
# 8. Escape in one step

If the modulus exceeds both three and the parameter modulus,
the next modulus exceeds the current one by at least one.
The choice of three makes the arithmetic uniform.

Exercise 8. Prove the quantitative growth estimate.
-/
theorem step_growth (c z : ℂ) (h3 : 3 < ‖z‖) (hc : ‖c‖ < ‖z‖) :
    ‖z‖ + 1 ≤ ‖step c z‖ := by
  have h := step_lower c z
  have hp := mul_nonneg (show 0 ≤ ‖z‖ - 3 by linarith) (norm_nonneg z)
  nlinarith

/-!
# 9. Escape along the whole orbit

The one-step estimate preserves its own hypotheses. Induction
then gives a lower bound linear in the iteration count. This
is enough to show that the orbit is unbounded.

Exercise 9. Prove the uniform lower bound.
-/
theorem orbit_growth (c z : ℂ) (h3 : 3 < ‖z‖) (hc : ‖c‖ < ‖z‖)
    (n : ℕ) : ‖z‖ + (n : ℝ) ≤ ‖orbit c z n‖ := by
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
    have h3' : 3 < ‖orbit c z n‖ := by
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      linarith
    have hc' : ‖c‖ < ‖orbit c z n‖ := by
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      linarith
    have hg := step_growth c (orbit c z n) h3' hc'
    rw [orbit_succ]
    push_cast
    linarith

/-!
# 10. The escape criterion

The preceding estimate supplies a witness beyond every real
threshold. Archimedean growth of the natural numbers provides
the required iteration count.

Exercise 10. Show that every threshold is crossed.
-/
theorem orbit_unbounded (c z : ℂ) (h3 : 3 < ‖z‖) (hc : ‖c‖ < ‖z‖)
    (R : ℝ) : ∃ n : ℕ, R < ‖orbit c z n‖ := by
  obtain ⟨n, hn⟩ := exists_nat_gt R
  refine ⟨n, ?_⟩
  have h := orbit_growth c z h3 hc n
  have hz := norm_nonneg z
  linarith

/-!
# 11. The critical point

The quadratic derivative vanishes precisely at zero. This
point plays a central role in parameter-space questions.

Exercise 11. Characterize the critical point.
-/
theorem critical_iff (z : ℂ) : (2 : ℂ)*z = 0 ↔ z = 0 := by
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · norm_num at h
    · exact h
  · intro h
    simp [h]

theorem critical_image (c : ℂ) : step c 0 = c := by simp [step]

/-!
# 12. Worked parameters

For c equal to minus one, the critical point belongs to a
two-cycle. Neither point is fixed. Direct evaluation gives
the two images.

Exercise 12. Verify the cycle.
-/
theorem minus_one_cycle : step (-1) 0 = -1 ∧ step (-1) (-1) = 0 := by
  norm_num [step]

theorem minus_one_not_fixed : step (-1) 0 ≠ 0 := by
  norm_num [step]

/-!
# 13. Further work

The escape criterion gives a sufficient condition for an orbit
to be unbounded. It does not classify all bounded orbits.
A full treatment of Julia sets needs normal families and
additional complex analysis. The Mandelbrot set also requires
studying the orbit of the critical point as the parameter varies.

Exercise 13. Check the critical orbit at parameter zero.
-/
theorem zero_critical_orbit (n : ℕ) : orbit 0 0 n = 0 := by
  apply orbit_fixed
  norm_num [step]

/-!
# 14. Composition of orbit segments

An orbit can be resumed from any iterate. The sum of the two
iteration counts gives the same endpoint as two successive
segments.

Exercise 14. Prove the composition rule.
-/
theorem orbit_add (c z : ℂ) (m n : ℕ) :
    orbit c z (m+n) = orbit c (orbit c z n) m := by
  exact Function.iterate_add_apply (step c) m n z

/-!
# 15. Escape implies divergence of the modulus

The linear lower bound from Section 9 holds at every iteration.
For each real threshold, choose a natural number above it.
All later iterates then exceed the threshold.

Exercise 15. Prove convergence to infinity in the order sense.
-/
theorem escape_tendsto (c z : ℂ) (h3 : 3 < ‖z‖) (hc : ‖c‖ < ‖z‖) :
    Filter.Tendsto (fun n => ‖orbit c z n‖) Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop.2
  intro R
  obtain ⟨N, hN⟩ := exists_nat_gt R
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have h := orbit_growth c z h3 hc n
  have hz := norm_nonneg z
  linarith

/-!
# 16. Escape after a finite prefix

The same escape test can be applied after an initial orbit
segment. Composition identifies the restarted orbit with the
original orbit at the shifted times.

Exercise 16. Transfer the lower bound to the tail.
-/
theorem tail_growth (c z : ℂ) (m : ℕ)
    (h3 : 3 < ‖orbit c z m‖) (hc : ‖c‖ < ‖orbit c z m‖) (n : ℕ) :
    ‖orbit c z m‖ + (n : ℝ) ≤ ‖orbit c z (n+m)‖ := by
  rw [orbit_add]
  exact orbit_growth c (orbit c z m) h3 hc n

/-!
# 17. Scope

These criteria are sufficient for escape. They do not characterize
the Julia set or give a complete description of parameter space.
-/
end N41
