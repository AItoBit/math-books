import Std

set_option warningAsError true
set_option doc.verso true
set_option doc.verso.suggestions false

namespace N43

/-!
# Ergodic Ramsey Theory

Research study draft · 2026

Dynamical systems can reveal combinatorial patterns through
recurrence. This draft proves recurrence and arithmetic progression
statements for a periodic orbit. General measure-preserving systems,
multiple recurrence and the ergodic proof of Szemerédi's theorem
remain to be developed.

The Lean 4.36.0 code uses Std. The periodic assumption is explicit.
The results do not assert that every orbit is periodic.
-/

/-!
# 1. Iterating a map

An orbit follows a function one step at a time. At time zero
it is the starting point. At each successor time it applies the
function to the previous state.

Exercise 1. Starting at two and adding one three times gives five.
-/
def orbit {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (orbit f n x)

theorem orbit_zero {α : Type} (f : α → α) (x : α) : orbit f 0 x = x := rfl

theorem orbit_step {α : Type} (f : α → α) (n : Nat) (x : α) :
    orbit f (n + 1) x = f (orbit f n x) := rfl

theorem exercise_orbit : orbit (fun n => n + 1) 3 2 = 5 := by decide

/-!
# 2. Concatenating times

Running for a+b steps is the same as running a steps and then
b more steps. This allows a long orbit to be decomposed into
shorter segments.

Exercise 2. Two steps followed by three steps give five steps.
-/
theorem orbit_add {α : Type} (f : α → α) (a b : Nat) (x : α) :
    orbit f (a + b) x = orbit f b (orbit f a x) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change f (orbit f (a + b) x) = f (orbit f b (orbit f a x))
    rw [ih]

theorem exercise_concat : orbit (fun n => n + 1) (2 + 3) 2 = 7 := by decide

/-!
# 3. Periodic points

If the orbit returns to x after p steps, each multiple of p
also returns to x. The proof uses concatenation and induction.
A positive p is required for a nontrivial period.

Exercise 3. A two-step return implies a four-step return.
-/
def PeriodicAt {α : Type} (f : α → α) (x : α) (p : Nat) : Prop :=
  orbit f p x = x

theorem orbit_multiple {α : Type} (f : α → α) (x : α) (p k : Nat)
    (h : PeriodicAt f x p) : orbit f (k * p) x = x := by
  induction k with
  | zero => simp [orbit]
  | succ k ih =>
    rw [Nat.succ_mul, orbit_add, ih]
    exact h

theorem exercise_period : PeriodicAt (fun b : Bool => !b) false 2 := by unfold PeriodicAt; decide

/-!
# 4. Shifting a period

A return at x gives the same return along the entire orbit.
The two segments can be exchanged because both consist of
iterations of the same map.

Exercise 4. In a two-cycle, times one and three have the
same state.
-/
theorem orbit_shift {α : Type} (f : α → α) (x : α) (p n : Nat)
    (h : PeriodicAt f x p) : orbit f (p + n) x = orbit f n x := by
  rw [orbit_add]
  exact congrArg (orbit f n) h

theorem exercise_shift : orbit (fun b : Bool => !b) 3 false =
    orbit (fun b : Bool => !b) 1 false := by decide

/-!
# 5. Arithmetic progressions

The states at times n, n+p, n+2p and so on coincide for a
periodic orbit. Any coloring of states therefore gives the
same color at these times.

Exercise 5. In a two-cycle, times 1, 3 and 5 share a state.
-/
theorem orbit_progression {α : Type} (f : α → α) (x : α) (p n k : Nat)
    (h : PeriodicAt f x p) : orbit f (n + k * p) x = orbit f n x := by
  rw [Nat.add_comm n (k * p), orbit_add, orbit_multiple f x p k h]

theorem color_progression {α β : Type} (f : α → α) (color : α → β)
    (x : α) (p n k : Nat) (h : PeriodicAt f x p) :
    color (orbit f (n + k * p) x) = color (orbit f n x) :=
  congrArg color (orbit_progression f x p n k h)

theorem exercise_progression :
    orbit (fun b : Bool => !b) (1 + 2 * 2) false =
      orbit (fun b : Bool => !b) 1 false := by decide

/-!
# 6. Arbitrarily late returns

A positive period gives returns after any prescribed time.
For a bound B, take B periods. Their total length is at least B.

Exercise 6. A period of three gives a return at or after time ten.
-/
theorem late_return {α : Type} (f : α → α) (x : α) (p bound : Nat)
    (hp : 0 < p) (h : PeriodicAt f x p) :
    ∃ n, bound ≤ n ∧ orbit f n x = x := by
  refine ⟨bound * p, ?_, orbit_multiple f x p bound h⟩
  calc
    bound = bound * 1 := (Nat.mul_one _).symm
    _ ≤ bound * p := Nat.mul_le_mul_left _ hp

theorem exercise_late : ∃ n, 10 ≤ n ∧ orbit (fun b : Bool => !b) n false = false :=
  late_return _ _ 2 10 (by decide) exercise_period

/-!
# 7. Returns to a set

If a periodic point belongs to a set, its return times also
visit that set. This elementary implication uses equality of
states and requires no measure structure.

Exercise 7. A return to zero is a return to the singleton predicate.
-/
theorem return_set {α : Type} (f : α → α) (x : α) (p k : Nat)
    (s : α → Prop) (h : PeriodicAt f x p) (hx : s x) :
    s (orbit f (k * p) x) := by
  rw [orbit_multiple f x p k h]
  exact hx

theorem exercise_set : (fun b : Bool => b = false)
    (orbit (fun b : Bool => !b) (3 * 2) false) :=
  return_set _ _ 2 3 _ exercise_period rfl

/-!
# 8. Multiples of a period

A multiple of a period is itself a return time. This gives
many periods for the same point. The statement includes the
zero multiple, which corresponds to time zero.

Exercise 8. Six is a return time for a two-cycle.
-/
theorem multiple_periodic {α : Type} (f : α → α) (x : α) (p k : Nat)
    (h : PeriodicAt f x p) : PeriodicAt f x (k * p) :=
  orbit_multiple f x p k h

theorem exercise_multiple : PeriodicAt (fun b : Bool => !b) false (3 * 2) :=
  multiple_periodic _ _ 2 3 exercise_period

/-!
# 9. Comparing orbit segments

If two times give the same state, advancing both times by
the same number of steps preserves equality. The result applies
to a state space without an ordering.

Exercise 9. Equal states remain equal after four more steps.
-/
theorem advance_equal {α : Type} (f : α → α) (x : α) (a b k : Nat)
    (h : orbit f a x = orbit f b x) : orbit f (a + k) x = orbit f (b + k) x := by
  rw [orbit_add, orbit_add, h]

theorem exercise_advance : orbit (fun b : Bool => !b) (2 + 4) false =
    orbit (fun b : Bool => !b) (0 + 4) false := by decide

/-!
# 10. Detecting periodicity in a finite example

A concrete two-state system can be checked directly. Once a
return is established, the general lemmas give infinitely many
return times without separate calculations.

Exercise 10. The swap map returns false after two steps.
-/
theorem swap_periodic (b : Bool) : PeriodicAt (fun c : Bool => !c) b 2 := by
  cases b <;> unfold PeriodicAt <;> decide

theorem exercise_swap_many (b : Bool) (k : Nat) :
    orbit (fun c : Bool => !c) (k * 2) b = b :=
  orbit_multiple _ _ 2 k (swap_periodic b)

/-!
# 11. From equal states to equal observations

A color is an observation of the state. Equal states always
have equal observations, although different states may also
share a color. Recurrence of the state therefore implies
recurrence of every fixed observation.

Exercise 11. Any observation of a periodic point returns with it.
-/
theorem observation_return {α β : Type} (f : α → α) (g : α → β)
    (x : α) (p k : Nat) (h : PeriodicAt f x p) :
    g (orbit f (k * p) x) = g x :=
  congrArg g (orbit_multiple f x p k h)

theorem exercise_observation (g : Bool → Nat) (k : Nat) :
    g (orbit (fun b : Bool => !b) (k * 2) false) = g false :=
  observation_return _ _ _ 2 k exercise_period

/-!
# 12. Scope

The periodic case illustrates how recurrence produces patterns.
General ergodic Ramsey theory replaces this special assumption
with measure-theoretic hypotheses. A proof of multiple recurrence
requires more than the orbit identities in this draft.

Exercise 12. A periodic orbit has a return beyond every bound.
-/
theorem exercise_recurrence {α : Type} (f : α → α) (x : α) (p : Nat)
    (hp : 0 < p) (h : PeriodicAt f x p) :
    ∀ b, ∃ n, b ≤ n ∧ orbit f n x = x :=
  fun b => late_return f x p b hp h

end N43
