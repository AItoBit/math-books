import Std
import Lean

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option doc.verso true
set_option doc.verso.suggestions false
set_option maxHeartbeats 3000000

namespace N48

/-!
# Quantum Chaos and Scattering Resonances

Research study draft · 2026

A discrete wave carries a current determined by neighboring
complex amplitudes. For a real potential the current is
conserved. This draft proves the finite algebra of that
conservation law. Resonances and chaotic scattering require
further spectral and dynamical analysis.
-/

/-!
# 1. Complex amplitudes

Represent an amplitude by its real and imaginary parts.
The imaginary part of the product with a conjugate gives
an oriented area in the amplitude plane.

Exercise 1. Compute the current numerator of two amplitudes.
-/
abbrev Amp := Int × Int
def area (a b : Amp) : Int := a.1*b.2-a.2*b.1
def normSq (a : Amp) : Int := a.1*a.1+a.2*a.2
theorem exercise_area : area (1,0) (0,1) = 1 := by decide
theorem area_self (a : Amp) : area a a = 0 := by
  simp [area] <;> grind
theorem area_reverse (a b : Amp) : area b a = -(area a b) := by
  simp [area] <;> grind

/-!
# 2. A real potential step

For a real coefficient k, the next amplitude is k times
the current amplitude minus the preceding one.

Exercise 2. Compute one recurrence step.
-/
def next (k : Int) (a b : Amp) : Amp :=
  (k*b.1-a.1, k*b.2-a.2)
theorem exercise_next : next 2 (1,0) (0,1) = (-1,2) := by decide

/-!
# 3. Conserved current

The oriented area of two neighboring amplitudes is unchanged
by the recurrence. Terms proportional to the same amplitude
cancel.

Exercise 3. Check one transfer step.
-/
theorem current_step (k : Int) (a b : Amp) :
    area b (next k a b) = area a b := by
  simp [area, next] <;> grind
theorem exercise_current : area (0,1) (next 2 (1,0) (0,1)) = 1 := by
  decide

/-!
# 4. Solutions

A sequence solves the recurrence when every consecutive triple
obeys the same local update, with a possibly varying coefficient.

Exercise 4. Express the recurrence at a site.
-/
def Solves (k : Nat → Int) (u : Nat → Amp) : Prop :=
  ∀ n, u (n+2) = next (k n) (u n) (u (n+1))
def current (u : Nat → Amp) (n : Nat) : Int := area (u n) (u (n+1))
theorem current_constant (k : Nat → Int) (u : Nat → Amp)
    (h : Solves k u) (n : Nat) : current u n = current u 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change area (u (n+1)) (u (n+2)) = current u 0
    rw [h n, current_step]
    exact ih
theorem exercise_current_constant (k : Nat → Int) (u : Nat → Amp)
    (h : Solves k u) (n : Nat) : current u n = current u 0 :=
  current_constant _ _ h n

/-!
# 5. Reversing propagation

Knowing two adjacent values determines the preceding amplitude.
The real and imaginary components obey the same inverse rule.

Exercise 5. Recover the previous amplitude.
-/
def previous (k : Int) (b c : Amp) : Amp :=
  (k*b.1-c.1, k*b.2-c.2)
theorem previous_next (k : Int) (a b : Amp) :
    previous k b (next k a b) = a := by
  cases a
  simp [previous, next] <;> omega
theorem next_previous (k : Int) (b c : Amp) :
    next k (previous k b c) b = c := by
  cases c
  simp [previous, next] <;> omega
theorem exercise_reverse (k : Int) (a b : Amp) :
    previous k b (next k a b) = a := previous_next _ _ _

/-!
# 6. Initial data

A solution is determined by its first two values. The induction
tracks two adjacent equalities at once.

Exercise 6. Equal initial data determine equal solutions.
-/
theorem unique (k : Nat → Int) (u v : Nat → Amp)
    (hu : Solves k u) (hv : Solves k v)
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  have q : ∀ n, u n = v n ∧ u (n+1) = v (n+1) := by
    intro n
    induction n with
    | zero => exact ⟨h0,h1⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      change u (n+2) = v (n+2)
      rw [hu n, hv n, ih.1, ih.2]
  funext n
  exact (q n).1

/-!
# 7. A free oscillation

At coefficient zero the recurrence sends a,b to b,-a.
The resulting sequence has period four.

Exercise 7. Compute the second step.
-/
def free : Nat → Amp
  | 0 => (1,0)
  | 1 => (0,1)
  | n+2 => next 0 (free n) (free (n+1))
theorem exercise_free : free 2 = (-1,0) ∧ free 3 = (0,-1) := by decide
theorem free_solves : Solves (fun _ => 0) free := fun _ => rfl
theorem free_current (n : Nat) : current free n = 1 := by
  have h := current_constant _ _ free_solves n
  change current free n = 1 at h
  exact h

/-!
# 8. Opposite directions

Conjugating an amplitude reverses the sign of its imaginary
component. Conjugation of both neighboring amplitudes
therefore reverses the current.

Exercise 8. Reverse a current by conjugation.
-/
def conjugate (a : Amp) : Amp := (a.1,-a.2)
theorem conjugate_current (a b : Amp) :
    area (conjugate a) (conjugate b) = -(area a b) := by
  simp [area, conjugate] <;> grind
theorem conjugate_norm (a : Amp) : normSq (conjugate a) = normSq a := by
  simp [normSq, conjugate] <;> grind
theorem exercise_conjugate : area (conjugate (1,0)) (conjugate (0,1)) = -1 :=
  by decide

/-!
# 9. Superposition

The recurrence is linear. A linear combination of solutions
at the same coefficient sequence is again a solution.

Exercise 9. Check the coefficient-wise combination rule.
-/
def combine (a b : Int) (u v : Nat → Amp) (n : Nat) : Amp :=
  (a*(u n).1+b*(v n).1, a*(u n).2+b*(v n).2)
theorem next_combine (k a b : Int) (u v w z : Amp) :
    next k (a*u.1+b*v.1,a*u.2+b*v.2) (a*w.1+b*z.1,a*w.2+b*z.2) =
      (a*(next k u w).1+b*(next k v z).1,
       a*(next k u w).2+b*(next k v z).2) := by
  simp [next] <;> grind
theorem solves_combine (k : Nat → Int) (a b : Int) (u v : Nat → Amp)
    (hu : Solves k u) (hv : Solves k v) : Solves k (combine a b u v) := by
  intro n
  unfold combine
  rw [hu n, hv n]
  exact (next_combine _ _ _ _ _ _ _).symm

/-!
# 10. Scope

Current conservation is a constraint on scattering solutions.
It supplies neither a resonance condition nor a distribution
of resonances by itself.

Exercise 10. Propagate current conservation across the free model.
-/
theorem exercise_free_current (n : Nat) : current free n = 1 := free_current n

end N48
