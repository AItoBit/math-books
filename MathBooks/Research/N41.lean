import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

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
# 13. Composition of orbit segments

An orbit can be split into an initial segment and a later segment.
The second segment starts at the endpoint of the first. This
identity lets us apply an escape estimate after any initial delay.

Exercise 13. Prove the orbit composition law.

Solution. Apply the addition law for function iterates.
-/
theorem orbit_add (c z : ℂ) (m n : ℕ) :
    orbit c z (m+n) = orbit c (orbit c z n) m := by
  exact Function.iterate_add_apply (step c) m n z

/-!
# 14. Escape after a delay

An orbit may enter the escape region only after several steps.
Once it enters, the growth estimate applies to the remaining orbit.

Exercise 14. Establish the delayed growth bound.

Solution. Apply the growth theorem at the point reached after n
steps and rewrite the resulting orbit using composition.
-/
theorem delayed_growth (c z : ℂ) (n m : ℕ)
    (h3 : 3 < ‖orbit c z n‖) (hc : ‖c‖ < ‖orbit c z n‖) :
    ‖orbit c z n‖ + (m : ℝ) ≤ ‖orbit c z (m+n)‖ := by
  rw [orbit_add]
  exact orbit_growth c (orbit c z n) h3 hc m

/-!
# 15. Escape from the critical orbit

The critical orbit begins at zero and its first image is the
parameter itself. For parameters outside the disk of radius three,
the first image lies outside that disk. Its modulus equals the
parameter modulus, so the second strict inequality still needs proof.

Exercise 15. Bound the critical orbit from its second step onward.

Solution. The second image is c squared plus c. Its modulus is
at least the square of the modulus of c minus the modulus of c.
For a modulus above three this lower bound exceeds the original
modulus by at least one. Both strict inequalities now hold, so
the orbit growth theorem applies from the second image onward.
-/
theorem large_parameter_second_step (c : ℂ) (hc : 3 < ‖c‖) :
    ‖c‖ + 1 ≤ ‖step c c‖ := by
  have h := step_lower c c
  have hp := mul_nonneg (show 0 ≤ ‖c‖ - 3 by linarith) (norm_nonneg c)
  nlinarith

theorem large_parameter_growth (c : ℂ) (hc : 3 < ‖c‖) (m : ℕ) :
    ‖step c c‖ + (m : ℝ) ≤ ‖orbit c (step c c) m‖ := by
  have hg := large_parameter_second_step c hc
  apply orbit_growth
  · linarith
  · linarith

/-!
# 16. Periodic points

A return after a fixed number of steps implies a return after every
multiple of that period. The stated period need not be the least one.

Exercise 16. Prove persistence at multiples of a return time.

Solution. Induct on the multiple and use orbit composition.
-/
theorem periodic_multiple (c z : ℂ) (p : ℕ) (h : orbit c z p = z)
    (k : ℕ) : orbit c z (p*k) = z := by
  induction k with
  | zero => simp [orbit]
  | succ k ih =>
    rw [Nat.mul_succ, orbit_add, h, ih]

/-!
# 17. Further work

The escape criterion gives a sufficient condition for an orbit
to be unbounded. It does not classify all bounded orbits.
A full treatment of Julia sets needs normal families and
additional complex analysis. The Mandelbrot set also requires
studying the orbit of the critical point as the parameter varies.

Exercise 17. Check the critical orbit at parameter zero.
-/
theorem zero_critical_orbit (n : ℕ) : orbit 0 0 n = 0 := by
  apply orbit_fixed
  norm_num [step]

/-!
# 18. Periodic offsets

A return at time p lets us remove any multiple of p from
an orbit time. The orbit at a later offset therefore agrees
with the orbit at that offset from the initial point.

Exercise 18. Prove the offset identity.

Solution. Split the iterate at the multiple of p and use
persistence of the return.
-/
theorem periodic_offset (c z : ℂ) (p : ℕ) (h : orbit c z p = z)
    (r k : ℕ) : orbit c z (r + p*k) = orbit c z r := by
  rw [orbit_add, periodic_multiple c z p h k]

/-!
# 19. Reduction of periodic times

Division with remainder expresses any time as a remainder plus
a multiple of p. When p is positive the remainder is less than p,
so only the first p values are needed to describe the orbit.

Exercise 19. Reduce an arbitrary time to its remainder.

Solution. Apply the offset identity to the quotient and remainder.
-/
theorem periodic_remainder (c z : ℂ) (p : ℕ) (h : orbit c z p = z)
    (n : ℕ) : orbit c z n = orbit c z (n % p) := by
  calc
    orbit c z n = orbit c z (n % p + p * (n / p)) := by rw [Nat.mod_add_div]
    _ = _ := periodic_offset c z p h _ _

/-!
# 20. Escape implies divergence of the modulus

The linear lower bound from Section 9 holds at every iteration.
For each real threshold, choose a natural number above it.
All later iterates then exceed the threshold.

Exercise 20. Prove convergence to infinity in the order sense.

Solution. Fix a real threshold R. Choose a natural number N
strictly larger than R. For every n at least N, the lower bound
from Section 9 is at least n, hence strictly above R. This controls
the entire tail, which is stronger than finding one large iterate.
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
# 21. Divergence of the critical orbit

The escape test applies at a later time even when it fails at the
initial point. A finite delay changes the threshold time, while
the conclusion still concerns the original sequence.

Exercise 21. Prove that the orbit of zero tends to infinity in
modulus whenever the modulus of the parameter exceeds three.

Solution. The second iterate is the image of c under the quadratic
map. Section 15 puts it in the escape region. Given a threshold R,
choose N greater than R. At any time j at least N + 2, write j as
(j − 2) + 2. Composition expresses the modulus at j as the modulus
after j − 2 further steps from the second image. Its lower bound
is at least j − 2, which exceeds R. The subtraction is legitimate
because j is at least two.
-/
theorem critical_escape (c : ℂ) (hc : 3 < ‖c‖) :
    Filter.Tendsto (fun n => ‖orbit c 0 n‖) Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop.2
  intro R
  obtain ⟨N, hN⟩ := exists_nat_gt R
  filter_upwards [Filter.eventually_ge_atTop (N + 2)] with j hj
  have hn : (N : ℝ) ≤ ((j - 2 : ℕ) : ℝ) := by
    exact_mod_cast (show N ≤ j - 2 by omega)
  have he : orbit c 0 2 = step c c := by
    rw [orbit_succ, orbit_succ, orbit_zero, critical_image]
  change R ≤ ‖orbit c 0 j‖
  rw [show j = j - 2 + 2 by omega, orbit_add, he]
  exact le_trans (le_trans hN.le hn)
    (le_trans (le_add_of_nonneg_left (norm_nonneg _))
      (large_parameter_growth c hc (j - 2)))

end N41
