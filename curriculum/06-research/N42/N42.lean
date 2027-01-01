import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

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
# 10. Scope

The endpoint estimate explains why bounded coboundaries have
small time averages. Birkhoff's theorem for general integrable
observables requires a measure-preserving transformation and
a measure-theoretic argument. Smooth rigidity introduces further
geometric assumptions. Neither conclusion follows from the
algebraic identities alone.

Exercise 10. Check a constant observable.
-/
theorem constant_sum {X : Type} (f : X → X) (a : ℝ) (n : ℕ) (x : X) :
    orbitSum f (fun _ => a) n x = n*a := by
  simp [orbitSum]

end N42
