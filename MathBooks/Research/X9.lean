import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

open scoped BigOperators
namespace X9

/-!
# Motives

A study edition on finite correspondences, 2026

Correspondences between spaces are composed by summing
over an intermediate space in a finite model. This edition
uses integer-valued matrices of correspondences to make
that composition explicit. Algebraic cycles and equivalence
relations on cycles require further development.
-/

variable {X Y Z W : Type*}

/-!
# 1. Correspondences

An integer-valued correspondence assigns a multiplicity
to every ordered pair. Composition sums products of the
multiplicities over the middle set.

Exercise 1. Define composition and verify associativity.
-/
abbrev Corr (X Y : Type*) := X → Y → ℤ

def compose [Fintype Y] (g : Corr Y Z) (f : Corr X Y) : Corr X Z :=
  fun x z => ∑ y, f x y * g y z

theorem compose_assoc [Fintype Y] [Fintype Z]
    (h : Corr Z W) (g : Corr Y Z) (f : Corr X Y) :
    compose h (compose g f) = compose (compose h g) f := by
  funext x w
  simp only [compose, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  apply Finset.sum_congr rfl
  intro z hz
  ring

/-!
# 2. Diagonal correspondences

The identity correspondence is supported on the diagonal.
Composing with it on either side leaves the original
multiplicities unchanged.

Exercise 2. Verify the two identity rules.
-/
def diagonal [DecidableEq X] : Corr X X :=
  fun x y => if x = y then 1 else 0

theorem compose_diagonal [Fintype Y] [DecidableEq Y] (f : Corr X Y) :
    compose diagonal f = f := by
  funext x y
  simp [compose, diagonal, mul_ite]

theorem diagonal_compose [Fintype X] [DecidableEq X] (f : Corr X Y) :
    compose f diagonal = f := by
  funext x y
  simp [compose, diagonal, ite_mul]

/-!
# 3. Linear combinations

Adding correspondences adds multiplicities. Composition
distributes over addition in both arguments.

Exercise 3. Prove bilinearity in the two factors.
-/
theorem compose_add_left [Fintype Y] (g h : Corr Y Z) (f : Corr X Y) :
    compose (fun y z => g y z + h y z) f =
      fun x z => compose g f x z + compose h f x z := by
  funext x z
  simp only [compose, mul_add, Finset.sum_add_distrib]

theorem compose_add_right [Fintype Y] (g : Corr Y Z) (f h : Corr X Y) :
    compose g (fun x y => f x y + h x y) =
      fun x z => compose g f x z + compose g h x z := by
  funext x z
  simp only [compose, add_mul, Finset.sum_add_distrib]

/-!
# 4. Scope

This finite matrix model illustrates the algebra of
correspondences. Motivic correspondences carry geometric
cycle classes and intersection products, which require
additional constructions.
-/

end X9
