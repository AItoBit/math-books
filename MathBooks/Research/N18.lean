import Std

set_option warningAsError true
set_option doc.verso true
set_option doc.verso.suggestions false

namespace N18

/-!
# Nonlinear Dispersive and Wave Equations

Research study draft · 2026

Energy estimates control how solutions evolve and how errors accumulate.
This draft develops a discrete comparison argument and a simple wave
recurrence. Continuous PDE estimates, dispersion and nonlinear
well-posedness remain to be developed.
-/

/-!
# 1. Recursive evolution

A time-stepping rule defines a trajectory from an initial state.
The value at time zero is the initial state.

Exercise 1. Two applications of a successor rule add two.
-/
def evolve {X : Type} (step : X → X) (x : X) : Nat → X
  | 0 => x
  | n+1 => step (evolve step x n)

theorem evolve_zero {X : Type} (f : X → X) (x : X) : evolve f x 0 = x := rfl
theorem evolve_succ {X : Type} (f : X → X) (x : X) (n : Nat) :
    evolve f x (n+1) = f (evolve f x n) := rfl
theorem exercise_evolve : evolve (fun n => n+1) 3 2 = 5 := by decide

/-!
# 2. Time translation

Starting again from the state at time m gives the same trajectory
as continuing for another n steps.

Exercise 2. Split five steps into two and three.
-/
theorem evolve_add {X : Type} (f : X → X) (x : X) (m n : Nat) :
    evolve f x (m+n) = evolve f (evolve f x m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change f (evolve f x (m+n)) = f (evolve f (evolve f x m) n)
    rw [ih]

theorem exercise_split {X : Type} (f : X → X) (x : X) :
    evolve f x 5 = evolve f (evolve f x 2) 3 := evolve_add f x 2 3

/-!
# 3. Comparison sequences

An upper bound can be advanced by the same nondecreasing rule
as the quantity being bounded.

Exercise 3. The recurrence for a bound starts at its initial value.
-/
def bound (a b initial : Nat) : Nat → Nat
  | 0 => initial
  | n+1 => a * bound a b initial n + b

def Estimate (e : Nat → Nat) (a b : Nat) : Prop :=
  ∀ n, e (n+1) ≤ a * e n + b

theorem compare_bound (e : Nat → Nat) (a b initial : Nat)
    (h : Estimate e a b) (h0 : e 0 ≤ initial) :
    ∀ n, e n ≤ bound a b initial n := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    exact Nat.le_trans (h n) (Nat.add_le_add_right (Nat.mul_le_mul_left a ih) b)

theorem exercise_bound : bound 2 1 1 3 = 15 := by decide

/-!
# 4. No amplification

When the multiplier is one, the upper bound grows by at most
the forcing term per step.

Exercise 4. Three steps with forcing two give a bound of seven.
-/
theorem bound_linear (b initial n : Nat) :
    bound 1 b initial n = initial + n*b := by
  induction n with
  | zero => simp [bound]
  | succ n ih =>
    simp only [bound, ih, Nat.one_mul, Nat.succ_mul]
    omega

theorem linear_estimate (e : Nat → Nat) (b : Nat) (h : Estimate e 1 b) (n : Nat) :
    e n ≤ e 0 + n*b := by
  have q := compare_bound e 1 b (e 0) h (Nat.le_refl _) n
  simpa only [bound_linear] using q

theorem exercise_linear : bound 1 2 1 3 = 7 := by decide

/-!
# 5. Zero forcing

A vanishing initial quantity remains zero when the forcing
vanishes. This is a discrete uniqueness argument.

Exercise 5. The zero bound is invariant.
-/
theorem bound_zero (a n : Nat) : bound a 0 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [bound, ih, Nat.mul_zero, Nat.add_zero]

theorem zero_estimate (e : Nat → Nat) (a : Nat) (h : Estimate e a 0)
    (h0 : e 0 = 0) (n : Nat) : e n = 0 := by
  have q := compare_bound e a 0 0 h (by rw [h0]) n
  rw [bound_zero] at q
  exact Nat.eq_zero_of_le_zero q

/-!
# 6. Monotonicity of bounds

A larger initial bound or forcing term gives a larger bound
at every time. The multiplier is held fixed.

Exercise 6. Compare two trajectories with different initial bounds.
-/
theorem bound_mono (a b c u v : Nat) (hb : b ≤ c) (hu : u ≤ v) (n : Nat) :
    bound a b u n ≤ bound a c v n := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    exact Nat.add_le_add (Nat.mul_le_mul_left a ih) hb

theorem exercise_mono (n : Nat) : bound 2 1 0 n ≤ bound 2 2 1 n :=
  bound_mono _ _ _ _ _ (by decide) (by decide) _

/-!
# 7. A discrete wave mode

A two-coordinate recurrence gives a simple oscillatory model.
The update maps (x,y) to (y,y-x). It preserves the quadratic
quantity x squared minus xy plus y squared.

Exercise 7. Compute one update.
-/
def wave (v : Int × Int) : Int × Int := (v.2, v.2-v.1)
def energy (v : Int × Int) : Int := v.1*v.1 - v.1*v.2 + v.2*v.2

theorem wave_energy (v : Int × Int) : energy (wave v) = energy v := by
  cases v with
  | mk x y =>
    simp only [energy, wave, Int.mul_sub, Int.sub_mul]
    simp only [Int.mul_comm]
    omega

theorem exercise_wave : wave (2, 3) = (3, 1) := by decide

/-!
# 8. Conservation over time

A quantity preserved by one step is preserved by every iterate.
This argument applies to any state space and any observable.

Exercise 8. The wave energy is conserved.
-/
theorem conserved {X Y : Type} (f : X → X) (q : X → Y)
    (h : ∀ x, q (f x) = q x) (x : X) (n : Nat) :
    q (evolve f x n) = q x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change q (f (evolve f x n)) = q x
    rw [h, ih]

theorem wave_conserved (x : Int × Int) (n : Nat) :
    energy (evolve wave x n) = energy x :=
  conserved wave energy wave_energy x n

/-!
# 9. Periodic wave mode

Three applications of the update give the negative of the
initial state. Six applications give the original state.

Exercise 9. Verify the three-step identity.
-/
theorem wave_three (x y : Int) :
    evolve wave (x,y) 3 = (-x,-y) := by
  simp [evolve, wave] <;> omega

theorem wave_six (x y : Int) : evolve wave (x,y) 6 = (x,y) := by
  simp [evolve, wave] <;> omega

theorem exercise_six : evolve wave (2,3) 6 = (2,3) := wave_six _ _

/-!
# 10. Scope

These finite recurrences illustrate comparison and conservation.
A full PDE theory requires function spaces, boundary conditions,
estimates uniform in the discretization and a convergence argument.

Exercise 10. Energy conservation holds after any split of the trajectory.
-/
theorem exercise_energy_split (x : Int × Int) (m n : Nat) :
    energy (evolve wave (evolve wave x m) n) = energy x :=
  (wave_conserved _ _).trans (wave_conserved x m)

end N18
