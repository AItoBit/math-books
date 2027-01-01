import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.InnerProductSpace.MeanErgodic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

open Filter
open scoped Topology

noncomputable section
namespace N42

/-!
# Smooth Ergodic Theory and Rigidity

A study edition on orbit sums and coboundaries, 2026

Ergodic theory studies averages along orbits of a transformation.
This edition develops the algebra of orbit sums and a quantitative
estimate for bounded coboundaries. These elementary statements
apply to smooth maps as well as arbitrary transformations.
Measure preservation, almost-everywhere convergence and rigidity
require additional hypotheses and remain outside this draft.
-/

/-!
# 1. Orbit sums

An orbit starts at x and visits f(x), f(f(x)) and so on.
A real observable assigns a number to every point. The sum of
the first n observations is the basic quantity in this study.

Exercise 1. Evaluate the empty sum.
-/
def orbitSum {X : Type} (f : X → X) (φ : X → ℝ) (n : ℕ) (x : X) : ℝ :=
  ∑ k ∈ Finset.range n, φ (f^[k] x)

theorem sum_zero {X : Type} (f : X → X) (φ : X → ℝ) (x : X) :
    orbitSum f φ 0 x = 0 := by
  simp [orbitSum]

theorem sum_succ {X : Type} (f : X → X) (φ : X → ℝ) (n : ℕ) (x : X) :
    orbitSum f φ (n+1) x = orbitSum f φ n x + φ (f^[n] x) := by
  simp [orbitSum, Finset.sum_range_succ]

/-!
# 2. Moving the starting point

Starting at f(x) removes the initial observation and adds the
observation at the next endpoint. The identity follows by
induction on the number of terms.

Exercise 2. Prove the shift identity.
-/
theorem sum_shift {X : Type} (f : X → X) (φ : X → ℝ) (n : ℕ) (x : X) :
    orbitSum f φ (n+1) x = φ x + orbitSum f φ n (f x) := by
  induction n with
  | zero => simp [orbitSum]
  | succ n ih =>
    rw [sum_succ f φ (n+1) x, ih, sum_succ f φ n (f x)]
    rw [Function.iterate_succ_apply]
    ring

/-!
# 3. Concatenating orbit segments

A segment of length m+n consists of the first m terms and the
next n terms starting at the m-th iterate. This decomposition
is useful when comparing averages over adjacent time intervals.

Exercise 3. Prove additivity under concatenation.
-/
theorem sum_append {X : Type} (f : X → X) (φ : X → ℝ)
    (m n : ℕ) (x : X) :
    orbitSum f φ (m+n) x = orbitSum f φ m x + orbitSum f φ n (f^[m] x) := by
  induction n with
  | zero => simp [sum_zero]
  | succ n ih =>
    rw [Nat.add_succ, sum_succ, ih, sum_succ]
    rw [← Function.iterate_add_apply]
    rw [Nat.add_comm n m]
    ring

/-!
# 4. Linearity

Orbit sums preserve addition and scalar multiplication of
observables. In particular a difference of observables can be
handled term by term.

Exercise 4. Establish linearity.
-/
theorem sum_add {X : Type} (f : X → X) (φ ψ : X → ℝ) (n : ℕ) (x : X) :
    orbitSum f (fun y => φ y + ψ y) n x =
      orbitSum f φ n x + orbitSum f ψ n x := by
  simp [orbitSum, Finset.sum_add_distrib]

theorem sum_scale {X : Type} (f : X → X) (φ : X → ℝ) (a : ℝ)
    (n : ℕ) (x : X) :
    orbitSum f (fun y => a * φ y) n x = a * orbitSum f φ n x := by
  simp [orbitSum, Finset.mul_sum]

/-!
# 5. Coboundaries

Given a function ψ, its coboundary is ψ composed with f minus
ψ. Along an orbit the intermediate terms cancel. Only the
endpoints remain.

Exercise 5. Prove the telescoping formula.
-/
def coboundary {X : Type} (f : X → X) (ψ : X → ℝ) : X → ℝ :=
  fun x => ψ (f x) - ψ x

theorem telescope {X : Type} (f : X → X) (ψ : X → ℝ) (n : ℕ) (x : X) :
    orbitSum f (coboundary f ψ) n x = ψ (f^[n] x) - ψ x := by
  induction n with
  | zero => simp [orbitSum]
  | succ n ih =>
    rw [sum_succ, ih, Function.iterate_succ_apply']
    unfold coboundary
    ring

/-!
# 6. Time averages

The time average divides the orbit sum by the number of
observations. For a coboundary the average depends only on the
two endpoint values. The empty average is defined by the
field convention for division by zero.

Exercise 6. Express the average as an endpoint difference.
-/
def average {X : Type} (f : X → X) (φ : X → ℝ) (n : ℕ) (x : X) : ℝ :=
  orbitSum f φ n x / n

theorem average_coboundary {X : Type} (f : X → X) (ψ : X → ℝ)
    (n : ℕ) (x : X) :
    average f (coboundary f ψ) n x = (ψ (f^[n] x) - ψ x) / n := by
  rw [average, telescope]

/-!
# 7. A uniform bound

Suppose the absolute value of ψ is at most M everywhere.
The triangle inequality bounds the endpoint difference by 2M.
For a positive observation count this bounds the magnitude of
the average by 2M divided by n.

Exercise 7. Prove the quantitative estimate.
-/
theorem average_bound {X : Type} (f : X → X) (ψ : X → ℝ)
    (M : ℝ) (h : ∀ x, |ψ x| ≤ M) (n : ℕ) (hn : 0 < n) (x : X) :
    |average f (coboundary f ψ) n x| ≤ 2*M / (n : ℝ) := by
  rw [average_coboundary, abs_div, abs_of_pos (show (0:ℝ) < n by exact_mod_cast hn)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have ht := abs_sub (ψ (f^[n] x)) (ψ x)
  linarith [h (f^[n] x), h x]

/-!
# 8. Periodic orbits

If the orbit returns to its starting point after n steps, its
coboundary sum over that period vanishes. The average of any
observable over the period is unchanged by moving the start
one step along the orbit.

Exercise 8. Verify the period identities.
-/
theorem periodic_coboundary {X : Type} (f : X → X) (ψ : X → ℝ)
    (n : ℕ) (x : X) (h : f^[n] x = x) :
    orbitSum f (coboundary f ψ) n x = 0 := by
  rw [telescope, h, sub_self]

theorem periodic_shift {X : Type} (f : X → X) (φ : X → ℝ)
    (n : ℕ) (x : X) (h : f^[n] x = x) :
    orbitSum f φ n (f x) = orbitSum f φ n x := by
  have hs := sum_shift f φ n x
  rw [sum_succ, h] at hs
  linarith

/-!
# 9. Reflection as a worked example

Reflection on the real line has period two. Averaging an
observable at x and minus x produces a reflection-invariant
function.

Exercise 9. Check invariance of the two-point average.
-/
def reflectionAverage (φ : ℝ → ℝ) (x : ℝ) : ℝ := (φ x + φ (-x)) / 2

theorem reflection_invariant (φ : ℝ → ℝ) (x : ℝ) :
    reflectionAverage φ (-x) = reflectionAverage φ x := by
  simp [reflectionAverage, add_comm]

theorem reflection_period (x : ℝ) : (Neg.neg : ℝ → ℝ)^[2] x = x := by
  simp [Function.iterate_succ_apply]

/-!
# 10. Uniform decay of coboundary averages

The bound from Section 7 is independent of the starting point.
Given any positive tolerance, choose an integer larger than
2M divided by that tolerance. Every later average is then
smaller than the tolerance in absolute value.

Exercise 10. Give a common cutoff for all starting points.
-/
theorem uniform_coboundary {X : Type} (f : X → X) (ψ : X → ℝ)
    (M : ℝ) (h : ∀ x, |ψ x| ≤ M) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x,
      |average f (coboundary f ψ) n x| < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2*M/ε)
  refine ⟨N+1, ?_⟩
  intro n hn x
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
  have he : 2*M < ε*(n : ℝ) := by
    have hh := (div_lt_iff₀ hε).mp (lt_of_lt_of_le hN hNn)
    nlinarith
  exact lt_of_le_of_lt (average_bound f ψ M h n hn0 x)
    ((div_lt_iff₀ hnR).2 (by nlinarith))

/-!
# 11. Pointwise convergence

The uniform cutoff also gives convergence to zero at each
starting point in the usual topology of the real line.

Exercise 11. Translate the estimate into a limit statement.
-/
theorem coboundary_tendsto {X : Type} (f : X → X) (ψ : X → ℝ)
    (M : ℝ) (h : ∀ x, |ψ x| ≤ M) (x : X) :
    Filter.Tendsto (fun n => average f (coboundary f ψ) n x)
      Filter.atTop (nhds 0) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N, hN⟩ := uniform_coboundary f ψ M h ε hε
  refine ⟨N, ?_⟩
  intro n hn
  simpa only [Real.dist_eq, sub_zero] using hN n hn x

/-!
# 12. Mean ergodic convergence in Hilbert space

For a linear contraction on a complete real inner product space,
the averages of the iterates converge in norm to the orthogonal
projection onto the fixed-point subspace. This is the von Neumann
mean ergodic theorem. The statement below uses Mathlib's Hilbert
space theorem. Norm convergence is distinct from pointwise
almost-everywhere convergence for a measure-preserving map.

Exercise 12. Identify our scalar average with the library average,
then state the contraction theorem.
-/
theorem average_eq_birkhoff {X : Type} (f : X → X) (φ : X → ℝ)
    (n : ℕ) (x : X) : average f φ n x = birkhoffAverage ℝ f φ n x := by
  simp [average, orbitSum, birkhoffAverage, birkhoffSum, div_eq_mul_inv,
    smul_eq_mul, mul_comm]

theorem hilbert_mean {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : E →L[ℝ] E) (hT : ‖T‖ ≤ 1) (x : E) :
    Tendsto (birkhoffAverage ℝ T id · x) atTop
      (𝓝 ((T.eqLocus (1 : E →L[ℝ] E)).orthogonalProjectionOnto x : E)) := by
  exact T.tendsto_birkhoffAverage_orthogonalProjection hT x

/-!
# 13. Cohomologous observables

Adding a coboundary to an observable changes its orbit sum by
an endpoint difference. Thus two observables in the same
cohomology class have explicitly related time averages.

Exercise 13. Compute the difference of the orbit sums.

Solution. Use linearity of the sum and the telescoping identity.
-/
theorem sum_coboundary {X : Type} (f : X → X) (φ ψ : X → ℝ)
    (n : ℕ) (x : X) :
    orbitSum f (fun y => φ y + coboundary f ψ y) n x =
      orbitSum f φ n x + ψ (f^[n] x) - ψ x := by
  rw [sum_add, telescope]
  ring

/-!
# 14. Stability of averages under bounded coboundaries

For a positive length, the difference between the two averages
is controlled by twice the bound on the transfer function,
divided by the length.

Exercise 14. Prove the quantitative stability estimate.

Solution. Expand the average of the sum, cancel the original
average and apply the endpoint bound.
-/
theorem average_coboundary_error {X : Type} (f : X → X) (φ ψ : X → ℝ)
    (M : ℝ) (h : ∀ x, |ψ x| ≤ M) (n : ℕ) (hn : 0 < n) (x : X) :
    |average f (fun y => φ y + coboundary f ψ y) n x - average f φ n x|
      ≤ 2*M / (n : ℝ) := by
  have he : average f (fun y => φ y + coboundary f ψ y) n x - average f φ n x =
      average f (coboundary f ψ) n x := by
    unfold average
    rw [sum_add]
    ring
  rw [he]
  exact average_bound f ψ M h n hn x

/-!
# 15. Equal averages over a periodic orbit

The endpoint difference vanishes on a periodic orbit. Consequently
adding a coboundary leaves every period average unchanged.

Exercise 15. Establish exact equality for a periodic point.

Solution. Substitute the endpoint identity and the return hypothesis.
-/
theorem periodic_average_invariant {X : Type} (f : X → X) (φ ψ : X → ℝ)
    (n : ℕ) (x : X) (h : f^[n] x = x) :
    average f (fun y => φ y + coboundary f ψ y) n x = average f φ n x := by
  unfold average
  rw [sum_coboundary, h]
  ring

/-!
# 16. Scope

The endpoint estimate explains why bounded coboundaries have
small time averages. Birkhoff's theorem for general integrable
observables requires a measure-preserving transformation and
a measure-theoretic argument. Smooth rigidity introduces further
geometric assumptions. Neither conclusion follows from the
algebraic identities alone.

Exercise 16. Check a constant observable.
-/
theorem constant_sum {X : Type} (f : X → X) (a : ℝ) (n : ℕ) (x : X) :
    orbitSum f (fun _ => a) n x = n*a := by
  simp [orbitSum]

/-!
# 17. Vanishing difference of cohomologous averages

For a bounded transfer function, the difference between the
averages of two cohomologous observables tends to zero at each
point. This follows by reducing the difference to the average
of a coboundary.

Exercise 17. Prove convergence of the difference.

Solution. Expand the average of the sum and cancel the original
observable. The bounded-coboundary limit then applies.
-/
theorem cohomologous_average_difference {X : Type} (f : X → X)
    (φ ψ : X → ℝ) (M : ℝ) (h : ∀ x, |ψ x| ≤ M) (x : X) :
    Filter.Tendsto
      (fun n => average f (fun y => φ y + coboundary f ψ y) n x -
        average f φ n x) Filter.atTop (nhds 0) := by
  have he : (fun n => average f (fun y => φ y + coboundary f ψ y) n x -
        average f φ n x) = (fun n => average f (coboundary f ψ) n x) := by
    funext n
    unfold average
    rw [sum_add]
    ring
  rw [he]
  exact coboundary_tendsto f ψ M h x

/-!
# 18. Bounded observables

A uniform bound on the observable bounds every nonempty time average.
The empty average is zero by the division convention.

Exercise 18. Prove the bound by applying the triangle inequality to
the finite sum and counting its terms.

Solution. Each absolute value is at most M, so the sum of the n
absolute values is at most n times M. The triangle inequality bounds
the absolute value of the sum by that same quantity. For positive n,
division by n preserves the order and gives the desired bound.
-/
theorem sum_bound {X : Type} (f : X → X) (φ : X → ℝ)
    (M : ℝ) (h : ∀ x, |φ x| ≤ M) (n : ℕ) (x : X) :
    |orbitSum f φ n x| ≤ n * M := by
  unfold orbitSum
  calc
    |∑ k ∈ Finset.range n, φ (f^[k] x)| ≤
        ∑ k ∈ Finset.range n, |φ (f^[k] x)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range n, M := Finset.sum_le_sum (fun k _ => h _)
    _ = n * M := by simp

theorem bounded_average {X : Type} (f : X → X) (φ : X → ℝ)
    (M : ℝ) (h : ∀ x, |φ x| ≤ M) (n : ℕ) (hn : 0 < n) (x : X) :
    |average f φ n x| ≤ M := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [average, abs_div, abs_of_pos hn']
  apply (div_le_iff₀ hn').2
  simpa only [mul_comm M] using sum_bound f φ M h n x

/-!
# 19. Repeating a periodic orbit

When a point returns after m steps, the same block of m observations
can be repeated. The sum over k blocks is k times the block sum.

Exercise 19. Establish the block formula by induction on k.

Solution. After any whole number of periods the starting point
is x again. Split off the last period using the sum formula in
Section 3. It contributes exactly the first block sum. Starting
with zero blocks and adding this amount k times proves the formula.
-/
theorem periodic_blocks {X : Type} (f : X → X) (φ : X → ℝ)
    (m k : ℕ) (x : X) (h : f^[m] x = x) :
    orbitSum f φ (m*k) x = k * orbitSum f φ m x := by
  have hit : ∀ j : ℕ, f^[m*j] x = x := by
    intro j
    rw [Function.iterate_mul]
    exact Function.iterate_fixed h _
  induction k with
  | zero => simp [orbitSum]
  | succ k ih =>
    rw [Nat.mul_succ, sum_append, hit k, ih]
    push_cast
    ring

/-!
# 20. Averages over whole periods

For a positive period, repeating the block a positive number of
times preserves its average. The positive period ensures a nonempty
block. Positivity of the repetition count permits cancellation.

Exercise 20. Cancel the number of repeated blocks.

Solution. The numerator is k times the sum over one period,
while the denominator is k times the period length. Dividing by
the positive factor k gives the one-period average. For instance,
a cycle with readings 2, 5 and 8 has mean 5 after three readings
and again after six, although its first two readings average 3.5.
-/
theorem periodic_blocks_average {X : Type} (f : X → X) (φ : X → ℝ)
    (m k : ℕ) (hm : 0 < m) (hk : 0 < k) (x : X) (h : f^[m] x = x) :
    average f φ (m*k) x = average f φ m x := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  unfold average
  rw [periodic_blocks f φ m k x h, Nat.cast_mul]
  field_simp

/-!
# 21. Shifting the start of an average

Changing the starting point by one iterate changes the orbit sum
by the difference between the new last observation and the old
first observation. For a bounded observable this yields an error
of at most twice its bound divided by the observation count.

Exercise 21. Derive the endpoint formula for the average difference.

Solution. Write both sums out before dividing. Each interior
reading occurs once with each sign, so only the observation at
time n and the negative of the observation at time zero survive.
Their absolute difference is at most twice M. Dividing by n gives
a bound independent of the starting point for every positive n.
-/
theorem average_shift_error {X : Type} (f : X → X) (φ : X → ℝ)
    (n : ℕ) (x : X) :
    average f φ n (f x) - average f φ n x =
      (φ (f^[n] x) - φ x) / n := by
  have hs := sum_shift f φ n x
  rw [sum_succ] at hs
  unfold average
  have he : orbitSum f φ n (f x) - orbitSum f φ n x =
      φ (f^[n] x) - φ x := by linarith
  rw [← sub_div, he]

theorem average_shift_bound {X : Type} (f : X → X) (φ : X → ℝ)
    (M : ℝ) (h : ∀ x, |φ x| ≤ M) (n : ℕ) (hn : 0 < n) (x : X) :
    |average f φ n (f x) - average f φ n x| ≤ 2*M / n := by
  rw [average_shift_error, abs_div, abs_of_pos (show (0:ℝ) < n by exact_mod_cast hn)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have ht := abs_sub (φ (f^[n] x)) (φ x)
  linarith [h (f^[n] x), h x]

end N42
