import Std
import Lean

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option doc.verso true
set_option doc.verso.suggestions false
set_option maxHeartbeats 3000000

namespace P11

/-!
# Stochastic PDE

Research study draft · 2026

A discrete random walk provides a simple model for accumulated
independent noise. We sum over all equally weighted paths and
prove the first two moment identities without division.
Stochastic integration, function-space solutions and convergence
of numerical schemes need further development.
-/

/-!
# 1. Noise paths

At each step a particle moves one unit left or right.
The sum over paths is computed recursively, retaining the
multiplicity of paths with the same endpoint.

Exercise 1. Sum the endpoints of the two one-step paths.
-/
def walkSum : Nat → (Int → Int) → Int → Int
  | 0, f, x => f x
  | n+1, f, x => walkSum n f (x+1) + walkSum n f (x-1)

theorem exercise_endpoints : walkSum 1 id 0 = 0 := by decide

/-!
# 2. Number of paths

Each additional step doubles the number of paths. The
constant observable one counts all paths.

Exercise 2. There are eight paths of length three.
-/
def mass : Nat → Int
  | 0 => 1
  | n+1 => mass n + mass n

theorem walk_constant (n : Nat) (c x : Int) :
    walkSum n (fun _ => c) x = mass n * c := by
  induction n generalizing x with
  | zero => simp [walkSum, mass]
  | succ n ih =>
    simp only [walkSum, ih, mass]
    grind

theorem exercise_paths : mass 3 = 8 := by decide

/-!
# 3. Linearity of path sums

Summing the sum of two observables gives the sum of their
separate path sums. This is finite linearity.

Exercise 3. Apply additivity to two coordinate observables.
-/
theorem walk_add (n : Nat) (f g : Int → Int) (x : Int) :
    walkSum n (fun y => f y + g y) x = walkSum n f x + walkSum n g x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [walkSum, ih]
    omega

theorem exercise_add (n : Nat) (x : Int) :
    walkSum n (fun y => y+y) x = walkSum n id x + walkSum n id x :=
  walk_add _ _ _ _

/-!
# 4. Mean displacement

Symmetric left and right steps have zero mean displacement.
The sum of the endpoints over all paths is the number of
paths times the initial position.

Exercise 4. Start at the origin.
-/
theorem walk_mean (n : Nat) (x : Int) :
    walkSum n id x = mass n * x := by
  induction n generalizing x with
  | zero => simp [walkSum, mass]
  | succ n ih =>
    simp only [walkSum, ih, mass]
    grind

theorem exercise_mean (n : Nat) : walkSum n id 0 = 0 := by
  rw [walk_mean]
  simp

/-!
# 5. Second moment

Each step contributes one unit to the variance. In the
unnormalized path sum the squared endpoint equals the
number of paths times the sum of initial square and step count.

Exercise 5. Two steps from zero have total squared endpoint eight.
-/
theorem walk_square (n : Nat) (x : Int) :
    walkSum n (fun y => y*y) x = mass n * (x*x + (n : Int)) := by
  induction n generalizing x with
  | zero => simp [walkSum, mass]
  | succ n ih =>
    simp only [walkSum, ih, mass]
    have e : (↑(n+1) : Int) = (n : Int)+1 := rfl
    rw [e]
    grind

theorem exercise_square : walkSum 2 (fun y => y*y) 0 = 8 := by decide

/-!
# 6. Centered noise

Subtracting the starting position leaves a displacement
whose squared path sum depends only on the number of steps.
Translation invariance can be read from the second moment.

Exercise 6. Evaluate the second moment at zero.
-/
theorem origin_square (n : Nat) :
    walkSum n (fun y => y*y) 0 = mass n * (n : Int) := by
  rw [walk_square]
  simp

theorem exercise_origin : walkSum 3 (fun y => y*y) 0 = 24 := by decide

/-!
# 7. A shifted observable

Adding a constant to the position shifts the first moment
by that constant for every path.

Exercise 7. Sum the endpoints shifted by a constant.
-/
theorem shifted_mean (n : Nat) (x c : Int) :
    walkSum n (fun y => y+c) x = mass n * (x+c) := by
  have e := walk_add n id (fun _ => c) x
  change walkSum n (fun y => y+c) x = walkSum n id x +
    walkSum n (fun _ => c) x at e
  rw [walk_mean, walk_constant] at e
  rw [e]
  grind

theorem exercise_shift (n : Nat) : walkSum n (fun y => y+2) 0 = mass n * 2 := by
  simpa using shifted_mean n 0 2

/-!
# 8. Splitting time

Summing over a longer walk can be done by first summing
over its initial steps and then over the remaining paths.

Exercise 8. Split a five-step path into two and three steps.
-/
theorem walk_split (m n : Nat) (f : Int → Int) (x : Int) :
    walkSum (m+n) f x = walkSum m (fun y => walkSum n f y) x := by
  induction m generalizing x with
  | zero => simp [walkSum]
  | succ m ih =>
    rw [Nat.succ_add]
    change walkSum (m+n) f (x+1) + walkSum (m+n) f (x-1) =
      walkSum m (fun y => walkSum n f y) (x+1) +
        walkSum m (fun y => walkSum n f y) (x-1)
    rw [ih, ih]

theorem exercise_split (f : Int → Int) (x : Int) :
    walkSum 5 f x = walkSum 2 (fun y => walkSum 3 f y) x :=
  walk_split 2 3 f x

/-!
# 9. Conditional averaging

Averaging over the two next steps preserves a linear
observable. The unnormalized sum is twice its current value.

Exercise 9. Check one-step cancellation of noise.
-/
theorem one_step_mean (x : Int) : (x+1) + (x-1) = 2*x := by omega
theorem one_step_variance (x : Int) :
    (x+1)*(x+1) + (x-1)*(x-1) = 2*(x*x+1) := by grind
theorem exercise_variance : (4+1 : Int)*(4+1) + (4-1)*(4-1) = 34 := by decide

/-!
# 10. Scope

These are exact identities for a finite noise model.
An SPDE requires spatial fields, a noise covariance and a
notion of solution. The finite walk alone does not establish
existence or convergence for an SPDE.

Exercise 10. The endpoint mean stays centered for every path length.
-/
theorem exercise_centered (n : Nat) : walkSum n id 0 = 0 :=
  exercise_mean n

end P11
