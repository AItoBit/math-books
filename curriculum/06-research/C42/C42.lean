import Std
import Lean

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option doc.verso true
set_option doc.verso.suggestions false

namespace C42

/-!
# Electromagnetic Waves and Photonics

Research study draft · 2026

A one-dimensional source-free wave can be expressed using right-
and left-moving amplitudes. This draft develops the algebra of
those amplitudes and the associated energy and flux identities
in an integer model. Material dispersion, boundary scattering
and continuous Maxwell equations require further treatment.
-/

/-!
# 1. Traveling amplitudes

Two amplitudes describe waves traveling in opposite directions.
The electric and magnetic components are their sum and difference
in a choice of units.

Exercise 1. Compute the fields for a right-moving unit pulse.
-/
structure Mode where
  right : Int
  left : Int
  deriving DecidableEq, Repr

def electric (v : Mode) : Int := v.right + v.left
def magnetic (v : Mode) : Int := v.right - v.left

theorem exercise_right : electric ⟨1,0⟩ = 1 ∧ magnetic ⟨1,0⟩ = 1 := by decide
theorem exercise_left : electric ⟨0,1⟩ = 1 ∧ magnetic ⟨0,1⟩ = -1 := by decide

/-!
# 2. Recovering the modes

Adding and subtracting the field components recovers twice
each amplitude. This also proves uniqueness of the decomposition.

Exercise 2. Recover the doubled amplitudes.
-/
theorem recover (v : Mode) :
    electric v + magnetic v = 2*v.right ∧
    electric v - magnetic v = 2*v.left := by
  simp [electric, magnetic] <;> omega

theorem mode_unique (u v : Mode) (he : electric u = electric v)
    (hh : magnetic u = magnetic v) : u = v := by
  have a := recover u
  have b := recover v
  cases u with
  | mk r l =>
    cases v with
    | mk s t =>
      simp only [electric, magnetic] at he hh
      have e : r = s := by omega
      have h : l = t := by omega
      rw [e, h]

theorem exercise_recover : electric ⟨3,2⟩ - magnetic ⟨3,2⟩ = 4 := by decide

/-!
# 3. Energy and flux

The energy density is half the sum of the squares of the two
field components. Multiplying by two avoids division in the
integer model. The flux is their product.

Exercise 3. Compute energy and flux for a pure right-moving mode.
-/
def energy (v : Mode) : Int := electric v * electric v + magnetic v * magnetic v
def flux (v : Mode) : Int := electric v * magnetic v

theorem energy_modes (v : Mode) :
    energy v = 2*(v.right*v.right + v.left*v.left) := by
  simp [energy, electric, magnetic, Int.mul_add, Int.add_mul,
    Int.mul_sub, Int.sub_mul, Int.mul_comm] <;> grind

theorem flux_modes (v : Mode) :
    flux v = v.right*v.right - v.left*v.left := by
  simp [flux, electric, magnetic, Int.mul_sub, Int.add_mul,
    Int.mul_comm] <;> grind

theorem exercise_energy : energy ⟨2,0⟩ = 8 ∧ flux ⟨2,0⟩ = 4 := by decide

/-!
# 4. Reflection

Exchanging the two amplitudes preserves energy and reverses
the flux. This is the algebraic effect of reversing the
direction of propagation.

Exercise 4. Reflect a mixed mode.
-/
def reflect (v : Mode) : Mode := ⟨v.left, v.right⟩
theorem reflect_twice (v : Mode) : reflect (reflect v) = v := by
  cases v
  rfl
theorem reflect_energy (v : Mode) : energy (reflect v) = energy v := by
  rw [energy_modes, energy_modes]
  simp [reflect, Int.add_comm]
theorem reflect_flux (v : Mode) : flux (reflect v) = -(flux v) := by
  rw [flux_modes, flux_modes]
  simp [reflect] <;> omega
theorem exercise_reflect : reflect ⟨3,1⟩ = ⟨1,3⟩ := rfl

/-!
# 5. Superposition

The field components of a sum of modes are sums of the
corresponding field components. Energy includes cross terms.

Exercise 5. Check the electric component of superposition.
-/
def combine (u v : Mode) : Mode := ⟨u.right+v.right, u.left+v.left⟩
theorem electric_add (u v : Mode) :
    electric (combine u v) = electric u + electric v := by
  simp [electric, combine] <;> omega
theorem magnetic_add (u v : Mode) :
    magnetic (combine u v) = magnetic u + magnetic v := by
  simp [magnetic, combine] <;> omega
theorem exercise_add : electric (combine ⟨1,2⟩ ⟨3,4⟩) = 10 := by decide

/-!
# 6. Traveling on a grid

At unit speed and unit time step, the right-moving amplitude
at a grid point comes from its left neighbor. The left-moving
amplitude comes from its right neighbor. Integer indices avoid
an artificial boundary.

Exercise 6. Determine the next state at a point.
-/
def step (u : Int → Mode) (i : Int) : Mode := ⟨(u (i-1)).right, (u (i+1)).left⟩
theorem step_right (u : Int → Mode) (i : Int) :
    (step u i).right = (u (i-1)).right := rfl
theorem step_left (u : Int → Mode) (i : Int) :
    (step u i).left = (u (i+1)).left := rfl
theorem exercise_step (u : Int → Mode) :
    step u 0 = ⟨(u (-1)).right, (u 1).left⟩ := rfl

/-!
# 7. Time translation

Repeated stepping translates the two amplitudes in opposite
directions. Induction on time gives the exact grid solution.

Exercise 7. State the two-step right-moving amplitude.
-/
def evolve (u : Int → Mode) : Nat → Int → Mode
  | 0 => u
  | n+1 => step (evolve u n)

theorem evolve_right (u : Int → Mode) (n : Nat) (i : Int) :
    (evolve u n i).right = (u (i - (n : Int))).right := by
  induction n generalizing i with
  | zero => simp [evolve]
  | succ n ih =>
    change (evolve u n (i-1)).right = (u (i - (↑(n+1) : Int))).right
    rw [ih]
    have e : i - 1 - (n : Int) = i - (↑(n+1) : Int) := by omega
    rw [e]

theorem evolve_left (u : Int → Mode) (n : Nat) (i : Int) :
    (evolve u n i).left = (u (i + (n : Int))).left := by
  induction n generalizing i with
  | zero => simp [evolve]
  | succ n ih =>
    change (evolve u n (i+1)).left = (u (i + (↑(n+1) : Int))).left
    rw [ih]
    have e : i + 1 + (n : Int) = i + (↑(n+1) : Int) := by omega
    rw [e]

theorem exercise_two (u : Int → Mode) (i : Int) :
    (evolve u 2 i).right = (u (i-2)).right := evolve_right _ _ _

/-!
# 8. Reversing propagation

Knowing the state after one step determines the previous
state by shifting each amplitude in the opposite direction.

Exercise 8. Undo one propagation step.
-/
def back (u : Int → Mode) (i : Int) : Mode := ⟨(u (i+1)).right, (u (i-1)).left⟩
theorem back_step (u : Int → Mode) : back (step u) = u := by
  funext i
  simp [back, step]
theorem step_back (u : Int → Mode) : step (back u) = u := by
  funext i
  simp [back, step]
theorem exercise_reverse (u : Int → Mode) : back (step u) = u := back_step u

/-!
# 9. Directional observations

A measurement of the right-moving component alone cannot
identify the left-moving component. Both components together
specify the mode.

Exercise 9. Equal components determine equal modes.
-/
theorem components_unique (u v : Mode) (hr : u.right = v.right)
    (hl : u.left = v.left) : u = v := by
  cases u
  cases v
  simp at hr hl
  rw [hr, hl]

theorem exercise_ambiguous :
    (Mode.mk 2 0).right = (Mode.mk 2 3).right ∧
      Mode.mk 2 0 ≠ Mode.mk 2 3 := by decide

/-!
# 10. Scope

The exact shifts in this model rely on a homogeneous medium
and a matching time and space step. Dispersive materials and
higher-dimensional fields require additional equations.

Exercise 10. A reflected mode has the same energy.
-/
theorem exercise_reflected_energy (v : Mode) : energy (reflect v) = energy v :=
  reflect_energy v

end C42
