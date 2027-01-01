import Std
import Lean

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option doc.verso true
set_option doc.verso.suggestions false

namespace C16

/-!
# Quantum Field Theory

Research study draft · 2026

A single bosonic mode illustrates creation and annihilation
operators. We represent states by coefficient sequences in a
formal polynomial basis and work over integers. The oscillator
commutator is exact in this model. Relativistic fields,
renormalization and scattering require further development.
-/

/-!
# 1. Coefficient sequences

A state is a sequence of coefficients indexed by occupation
number. The operations below are pointwise.

Exercise 1. The zero state has zero coefficient at every index.
-/
abbrev State := Nat → Int
def plus (u v : State) : State := fun n => u n + v n
def minus (u v : State) : State := fun n => u n - v n
def scale (k : Int) (u : State) : State := fun n => k * u n
def zero : State := fun _ => 0
theorem exercise_zero (n : Nat) : zero n = 0 := rfl
theorem plus_zero (u : State) : plus u zero = u := by
  funext n
  simp [plus, zero]

/-!
# 2. Creation

Creation raises the occupation number of a basis monomial.
In coefficient form, the new coefficient at zero vanishes
and the coefficient at n+1 is the old coefficient at n.

Exercise 2. Creation has no vacuum coefficient.
-/
def create (u : State) : State
  | 0 => 0
  | n+1 => u n
theorem create_zero (u : State) : create u 0 = 0 := rfl
theorem create_succ (u : State) (n : Nat) : create u (n+1) = u n := rfl
theorem exercise_create (u : State) : create u 1 = u 0 := rfl

/-!
# 3. Annihilation

Annihilation differentiates a monomial. The coefficient
at n is n+1 times the original coefficient at n+1.

Exercise 3. Differentiate the third monomial.
-/
def annihilate (u : State) (n : Nat) : Int := (↑(n+1) : Int) * u (n+1)
theorem annihilate_at_zero (u : State) : annihilate u 0 = u 1 := by
  simp [annihilate]
theorem exercise_annihilate :
    annihilate (fun n => if n = 3 then 1 else 0) 2 = 3 := by decide

/-!
# 4. The number operator

Creation after annihilation multiplies the coefficient of
occupation n by n. The number operator thus acts diagonally.

Exercise 4. Check the coefficient at zero.
-/
def number (u : State) : State := create (annihilate u)
theorem number_at (u : State) (n : Nat) : number u n = (n : Int) * u n := by
  cases n with
  | zero => simp [number, create]
  | succ n => rfl
theorem exercise_number (u : State) : number u 0 = 0 := by
  rw [number_at]
  simp

/-!
# 5. The commutator

Annihilation after creation has coefficient n+1 at occupation n.
Subtracting the number operator leaves the original state.

Exercise 5. Establish the canonical commutation relation.
-/
theorem annihilate_create (u : State) (n : Nat) :
    annihilate (create u) n = (↑(n+1) : Int) * u n := rfl
theorem commutator (u : State) : minus (annihilate (create u)) (create (annihilate u)) = u := by
  funext n
  change annihilate (create u) n - number u n = u n
  rw [annihilate_create, number_at]
  change ((n : Int)+1)*u n - (n : Int)*u n = u n
  grind
theorem exercise_commutator (u : State) :
    annihilate (create u) 0 - create (annihilate u) 0 = u 0 := by
  have e := congrFun (commutator u) 0
  exact e

/-!
# 6. Linearity

Creation and annihilation are linear on coefficient sequences.
The integer coefficient model avoids analytic domain questions.

Exercise 6. Create a sum of states.
-/
theorem create_add (u v : State) : create (plus u v) = plus (create u) (create v) := by
  funext n
  cases n with
  | zero => rfl
  | succ n => rfl
theorem annihilate_add (u v : State) :
    annihilate (plus u v) = plus (annihilate u) (annihilate v) := by
  funext n
  simp [annihilate, plus, Int.mul_add]
theorem exercise_linear (u v : State) :
    number (plus u v) = plus (number u) (number v) := by
  unfold number
  rw [annihilate_add, create_add]

/-!
# 7. Basis states

The basis state at occupation k has one nonzero coefficient.
Creation moves that coefficient to the next index.

Exercise 7. Create a particle in the vacuum.
-/
def basis (k : Nat) : State := fun n => if n = k then 1 else 0
theorem create_basis (k : Nat) : create (basis k) = basis (k+1) := by
  funext n
  cases n with
  | zero => simp [create, basis]
  | succ n => simp [create, basis]
theorem exercise_vacuum : create (basis 0) = basis 1 := create_basis 0

/-!
# 8. Annihilating a basis state

Annihilation lowers occupation and multiplies by the old
occupation number in this unnormalized polynomial basis.

Exercise 8. Annihilate the first excited state.
-/
theorem annihilate_basis_succ (k : Nat) :
    annihilate (basis (k+1)) = scale (↑(k+1) : Int) (basis k) := by
  funext n
  by_cases h : n = k
  · subst n
    simp [annihilate, basis, scale]
  · have q : n+1 ≠ k+1 := by omega
    simp [annihilate, basis, scale, h, q]
theorem exercise_lower : annihilate (basis 1) = basis 0 := by
  rw [annihilate_basis_succ]
  funext n
  simp [scale]

/-!
# 9. Number eigenstates

A basis state is an eigenstate of the number operator
with eigenvalue equal to its occupation number.

Exercise 9. Verify the number eigenvalue at occupation two.
-/
theorem number_basis (k : Nat) :
    number (basis k) = scale (k : Int) (basis k) := by
  funext n
  rw [number_at]
  by_cases h : n = k
  · subst n
    rfl
  · simp [basis, scale, h]
theorem exercise_number_basis : number (basis 2) = scale 2 (basis 2) :=
  number_basis 2

/-!
# 10. Raising and lowering commutators

The number operator increases by one under creation.
This follows by comparing coefficients at each index.

Exercise 10. Check the commutator at every state.
-/
theorem number_create (u : State) :
    number (create u) = plus (create (number u)) (create u) := by
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    change number (create u) (n+1) = number u n + u n
    rw [number_at, number_at]
    change (↑(n+1) : Int) * u n = (n : Int) * u n + u n
    change ((n : Int)+1)*u n = (n : Int)*u n + u n
    grind

theorem exercise_raise (u : State) (n : Nat) :
    number (create u) (n+1) = number u n + u n :=
  congrFun (number_create u) (n+1)

/-!
# 11. Scope

This is the algebra of one oscillator mode on formal
coefficient sequences. A field theory requires modes
indexed by space or momentum, a state space with an inner
product and control of operator domains.

Exercise 11. The vacuum has zero occupation.
-/
theorem exercise_vacuum_number : number (basis 0) = zero := by
  rw [number_basis]
  funext n
  simp [scale, zero]

end C16
