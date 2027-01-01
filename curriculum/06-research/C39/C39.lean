import Std

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option doc.verso true
set_option doc.verso.suggestions false

namespace C39

/-!
# Quantum Many-Body Systems

Research study draft · 2026

Two fermionic modes give a finite model of antisymmetric
occupation states. A sign depending on the first occupation
makes creation operators for different modes anticommute.
This draft proves the two-mode algebra. Many-body limits,
interactions and spectral theory require further development.
-/

/-!
# 1. Occupation states

Each mode is either empty or occupied. A state assigns an
integer coefficient to each of the four occupation patterns.

Exercise 1. The vacuum has coefficient one at the empty pattern.
-/
abbrev Occupation := Bool × Bool
abbrev State := Occupation → Int
def vacuum : State := fun p => if p = (false,false) then 1 else 0
def plus (u v : State) : State := fun p => u p + v p
def neg (u : State) : State := fun p => -u p
def zero : State := fun _ => 0
theorem exercise_vacuum : vacuum (false,false) = 1 := by decide

/-!
# 2. First-mode creation

Creation in the first mode is zero on output patterns where
that mode is empty. Otherwise the coefficient comes from the
pattern with the first mode empty.

Exercise 2. Create the first particle in the vacuum.
-/
def create0 (u : State) : State := fun p =>
  if p.1 then u (false,p.2) else 0
def annihilate0 (u : State) : State := fun p =>
  if p.1 then 0 else u (true,p.2)
theorem exercise_create0 : create0 vacuum (true,false) = 1 := by decide
theorem create0_blocked (u : State) (b : Bool) : create0 u (false,b) = 0 := rfl
theorem annihilate0_blocked (u : State) (b : Bool) :
    annihilate0 u (true,b) = 0 := rfl

/-!
# 3. Second-mode creation

The sign of a second-mode operation changes when the first
mode is occupied. This sign records the ordering of the modes.

Exercise 3. Create the second particle after the first.
-/
def sign0 (a : Bool) (x : Int) : Int := if a then -x else x
def create1 (u : State) : State := fun p =>
  if p.2 then sign0 p.1 (u (p.1,false)) else 0
def annihilate1 (u : State) : State := fun p =>
  if p.2 then 0 else sign0 p.1 (u (p.1,true))
theorem exercise_sign : create1 (create0 vacuum) (true,true) = -1 := by decide
theorem exercise_other_order : create0 (create1 vacuum) (true,true) = 1 := by decide

/-!
# 4. Pauli exclusion

Applying creation or annihilation twice in the same mode
gives zero. This encodes the binary occupation restriction.

Exercise 4. Create twice in the first mode.
-/
theorem create0_square (u : State) : create0 (create0 u) = zero := by
  funext p
  cases p with
  | mk a b => cases a <;> cases b <;> rfl
theorem create1_square (u : State) : create1 (create1 u) = zero := by
  funext p
  cases p with
  | mk a b => cases a <;> cases b <;> rfl
theorem annihilate0_square (u : State) : annihilate0 (annihilate0 u) = zero := by
  funext p
  cases p with
  | mk a b => cases a <;> cases b <;> rfl

/-!
# 5. Anticommuting creation operators

Changing the order of creation reverses the sign. The
identity holds for every coefficient sequence.

Exercise 5. Check the anticommutator on the vacuum.
-/
theorem creation_anticommute (u : State) :
    plus (create0 (create1 u)) (create1 (create0 u)) = zero := by
  funext p
  cases p with
  | mk a b => cases a <;> cases b <;> simp [plus, create0, create1, sign0, zero] <;> omega
theorem exercise_anticommute :
    plus (create0 (create1 vacuum)) (create1 (create0 vacuum)) (true,true) = 0 := by
  exact congrFun (creation_anticommute vacuum) _

/-!
# 6. Same-mode anticommutators

Creation followed by annihilation, plus the reverse order,
acts as the identity in the same mode.

Exercise 6. Check the first-mode relation.
-/
theorem car0 (u : State) : plus (annihilate0 (create0 u)) (create0 (annihilate0 u)) = u := by
  funext p
  cases p with
  | mk a b => cases a <;> cases b <;> simp [plus, annihilate0, create0]
theorem car1 (u : State) : plus (annihilate1 (create1 u)) (create1 (annihilate1 u)) = u := by
  funext p
  cases p with
  | mk a b => cases a <;> cases b <;> simp [plus, annihilate1, create1, sign0]
theorem exercise_car (u : State) (p : Occupation) :
    plus (annihilate0 (create0 u)) (create0 (annihilate0 u)) p = u p :=
  congrFun (car0 u) p

/-!
# 7. Mixed anticommutators

Operators belonging to different modes anticommute, including
a creation operator paired with an annihilation operator.

Exercise 7. Check the mixed relation.
-/
theorem mixed_car (u : State) :
    plus (annihilate0 (create1 u)) (create1 (annihilate0 u)) = zero := by
  funext p
  cases p with
  | mk a b => cases a <;> cases b <;> simp [plus, annihilate0, create1, sign0, zero] <;> omega
theorem mixed_car_reverse (u : State) :
    plus (annihilate1 (create0 u)) (create0 (annihilate1 u)) = zero := by
  funext p
  cases p with
  | mk a b => cases a <;> cases b <;> simp [plus, annihilate1, create0, sign0, zero] <;> omega
theorem exercise_mixed (u : State) (p : Occupation) :
    plus (annihilate0 (create1 u)) (create1 (annihilate0 u)) p = 0 :=
  congrFun (mixed_car u) p

/-!
# 8. Number operators

The number operator for a mode retains coefficients where
that mode is occupied. Its eigenvalues are zero and one.

Exercise 8. Compute the first-mode number operator.
-/
def number0 (u : State) : State := create0 (annihilate0 u)
def number1 (u : State) : State := create1 (annihilate1 u)
theorem number0_at (u : State) (p : Occupation) :
    number0 u p = if p.1 then u p else 0 := by
  cases p with
  | mk a b => cases a <;> cases b <;> simp [number0, create0, annihilate0]
theorem number1_at (u : State) (p : Occupation) :
    number1 u p = if p.2 then u p else 0 := by
  cases p with
  | mk a b => cases a <;> cases b <;> simp [number1, create1, annihilate1, sign0]
theorem exercise_number : number0 vacuum (false,false) = 0 := by
  rw [number0_at]
  rfl

/-!
# 9. Projections

Applying the number operator twice has the same effect as
applying it once. The two number operators commute because
they inspect different coordinates.

Exercise 9. Check idempotence in the first mode.
-/
theorem number0_idem (u : State) : number0 (number0 u) = number0 u := by
  funext p
  rw [number0_at, number0_at]
  split <;> simp [number0_at, *]
theorem number_commute (u : State) : number0 (number1 u) = number1 (number0 u) := by
  funext p
  cases p with
  | mk a b => cases a <;> cases b <;> simp [number0_at, number1_at]
theorem exercise_idem (u : State) : number0 (number0 u) = number0 u :=
  number0_idem u

/-!
# 10. Scope

This finite representation exhibits the fermionic canonical
anticommutation relations for two modes. Infinite systems
require a choice of state space and additional analytic tools.

Exercise 10. The vacuum contains no particles in either mode.
-/
theorem vacuum_empty : number0 vacuum = zero ∧ number1 vacuum = zero := by
  constructor
  · funext p
    cases p with
    | mk a b => cases a <;> cases b <;> decide
  · funext p
    cases p with
    | mk a b => cases a <;> cases b <;> decide

end C39
