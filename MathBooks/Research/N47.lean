import Std
import Lean

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option doc.verso true
set_option doc.verso.suggestions false
set_option maxHeartbeats 3000000

namespace N47

/-!
# Random and Quasi-Periodic Schrödinger Operators

Research study draft · 2026

The one-dimensional discrete Schrödinger equation can be
written as a second-order recurrence. This draft proves
the transfer and Wronskian identities for integer potentials
and energies. Spectral measures, localization and random
or quasi-periodic potentials need further development.
-/

/-!
# 1. The recurrence

For a potential V and energy E, a solution at adjacent sites
determines the next value. The sign convention uses the
negative discrete Laplacian with its diagonal term absorbed
into the potential.

Exercise 1. Compute one step at zero potential and energy minus two.
-/
def next (v e a b : Int) : Int := (v-e)*b-a
def Solves (v : Nat → Int) (e : Int) (u : Nat → Int) : Prop :=
  ∀ n, u (n+2) = next (v (n+1)) e (u n) (u (n+1))
theorem exercise_next : next 0 (-2) 1 3 = 5 := by decide

/-!
# 2. Transfer matrices

A transfer step sends a pair of adjacent values to the next
pair. Its inverse recovers the previous value for every
potential and energy.

Exercise 2. Undo a transfer step.
-/
def transfer (v e : Int) (p : Int × Int) : Int × Int :=
  (p.2, next v e p.1 p.2)
def undo (v e : Int) (p : Int × Int) : Int × Int :=
  ((v-e)*p.1-p.2, p.1)
theorem undo_transfer (v e : Int) (p : Int × Int) :
    undo v e (transfer v e p) = p := by
  cases p with
  | mk a b =>
    simp [undo, transfer, next] <;> omega
theorem transfer_undo (v e : Int) (p : Int × Int) :
    transfer v e (undo v e p) = p := by
  cases p with
  | mk a b =>
    simp [undo, transfer, next] <;> omega
theorem exercise_transfer : undo 4 2 (transfer 4 2 (1,3)) = (1,3) :=
  undo_transfer _ _ _

/-!
# 3. Wronskians

For two solutions at the same energy, the discrete Wronskian
is the determinant of their adjacent-value pairs.

Exercise 3. Compute a Wronskian from two pairs.
-/
def wr (p q : Int × Int) : Int := p.2*q.1-p.1*q.2
theorem exercise_wr : wr (1,2) (3,4) = 2 := by decide
theorem wr_reverse (p q : Int × Int) : wr q p = -(wr p q) := by
  simp [wr] <;> grind
theorem wr_self (p : Int × Int) : wr p p = 0 := by
  simp [wr] <;> grind

/-!
# 4. Wronskian conservation

Applying the same transfer step to both pairs preserves
their determinant. This follows from the determinant-one
property of the transfer matrix.

Exercise 4. Verify transfer conservation.
-/
theorem wr_transfer (v e : Int) (p q : Int × Int) :
    wr (transfer v e p) (transfer v e q) = wr p q := by
  simp [wr, transfer, next] <;> grind
theorem exercise_wr_transfer (p q : Int × Int) :
    wr (transfer 2 1 p) (transfer 2 1 q) = wr p q :=
  wr_transfer _ _ _ _

/-!
# 5. Adjacent pairs of a solution

A solution supplies a pair of values at each site.
The recurrence is precisely the transfer rule for those pairs.

Exercise 5. State the next adjacent pair.
-/
def pairAt (u : Nat → Int) (n : Nat) : Int × Int := (u n, u (n+1))
theorem pair_step (v : Nat → Int) (e : Int) (u : Nat → Int)
    (h : Solves v e u) (n : Nat) :
    pairAt u (n+1) = transfer (v (n+1)) e (pairAt u n) := by
  change (u (n+1), u (n+2)) = (u (n+1), next (v (n+1)) e (u n) (u (n+1)))
  rw [h n]
theorem exercise_pair (u : Nat → Int) (n : Nat) : (pairAt u n).1 = u n := rfl

/-!
# 6. Conservation along a solution

The Wronskian of two solutions is constant in the site
index. Both must use the same potential and energy.

Exercise 6. Apply the result at an arbitrary site.
-/
theorem wr_constant (v : Nat → Int) (e : Int) (u w : Nat → Int)
    (hu : Solves v e u) (hw : Solves v e w) (n : Nat) :
    wr (pairAt u n) (pairAt w n) = wr (pairAt u 0) (pairAt w 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pair_step _ _ _ hu, pair_step _ _ _ hw, wr_transfer, ih]
theorem exercise_constant (v : Nat → Int) (e : Int) (u : Nat → Int)
    (_h : Solves v e u) (n : Nat) :
    wr (pairAt u n) (pairAt u n) = 0 := wr_self _

/-!
# 7. Linearity

A linear combination of solutions at a common energy
is another solution. Integer coefficients suffice for
the algebraic statement.

Exercise 7. Add two solutions.
-/
def combine (a b : Int) (u w : Nat → Int) : Nat → Int :=
  fun n => a*u n + b*w n
theorem solves_combine (v : Nat → Int) (e a b : Int) (u w : Nat → Int)
    (hu : Solves v e u) (hw : Solves v e w) : Solves v e (combine a b u w) := by
  intro n
  unfold combine
  rw [hu n, hw n]
  simp [next] <;> grind
theorem exercise_add (v : Nat → Int) (e : Int) (u w : Nat → Int)
    (hu : Solves v e u) (hw : Solves v e w) : Solves v e (combine 1 1 u w) :=
  solves_combine _ _ _ _ _ _ hu hw

/-!
# 8. Uniqueness from initial data

Two solutions with equal initial values agree at every site.
The proof carries two consecutive equalities through
the recurrence.

Exercise 8. Equal initial pairs determine the same sequence.
-/
theorem solution_unique (v : Nat → Int) (e : Int) (u w : Nat → Int)
    (hu : Solves v e u) (hw : Solves v e w)
    (h0 : u 0 = w 0) (h1 : u 1 = w 1) :
    ∀ n, u n = w n ∧ u (n+1) = w (n+1) := by
  intro n
  induction n with
  | zero => exact ⟨h0,h1⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    change u (n+2) = w (n+2)
    rw [hu n, hw n, ih.1, ih.2]
theorem exercise_unique (v : Nat → Int) (e : Int) (u w : Nat → Int)
    (hu : Solves v e u) (hw : Solves v e w)
    (h0 : u 0 = w 0) (h1 : u 1 = w 1) : u = w := by
  funext n
  exact (solution_unique _ _ _ _ hu hw h0 h1 n).1

/-!
# 9. Periodic potentials

If the potential repeats after a period, translating a
solution by that period gives another solution at the
same energy.

Exercise 9. Shift by a period of the potential.
-/
theorem shift_solution (v : Nat → Int) (e : Int) (u : Nat → Int)
    (p : Nat) (hv : ∀ n, v (n+p) = v n) (hu : Solves v e u) :
    Solves v e (fun n => u (n+p)) := by
  intro n
  change u ((n+2)+p) = next (v (n+1)) e (u (n+p)) (u ((n+1)+p))
  have a : (n+2)+p = (n+p)+2 := by omega
  have b : (n+1)+p = (n+p)+1 := by omega
  rw [a, hu (n+p), b]
  have c : v (n+p+1) = v (n+1) := by
    have d : n+p+1 = (n+1)+p := by omega
    rw [d, hv]
  rw [c]

/-!
# 10. Scope

Transfer matrices and their conserved determinants are
starting points for spectral analysis. The algebra here
does not establish localization or describe random spectra.

Exercise 10. Transfer preserves the Wronskian for arbitrary data.
-/
theorem exercise_transfer_invariant (v e : Int) (p q : Int × Int) :
    wr (transfer v e p) (transfer v e q) = wr p q := wr_transfer _ _ _ _

end N47
