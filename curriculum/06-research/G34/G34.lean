import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

namespace G34

/-!
# Homotopy Groups of Spheres

A study edition on the interchange argument, 2026

Higher homotopy groups admit two compatible ways of composing
loops in different coordinates. The interchange argument forces
the resulting operations to agree and be commutative. This
edition proves the abstract algebraic argument. Computing the
homotopy groups of spheres requires further topology.
-/

variable {X : Type*}

/-!
# 1. Two operations

Suppose two binary operations share a unit and satisfy an
interchange law. The first step is to show that they agree.

Exercise 1. Derive equality of the operations.
-/
theorem operations_equal (op star : X → X → X) (e : X)
    (ol : ∀ x, op e x = x) (orr : ∀ x, op x e = x)
    (sl : ∀ x, star e x = x) (sr : ∀ x, star x e = x)
    (interchange : ∀ a b c d,
      op (star a b) (star c d) = star (op a c) (op b d)) (x y : X) :
    op x y = star x y := by
  calc
    op x y = op (star x e) (star e y) := by rw [sr, sl]
    _ = star (op x e) (op e y) := interchange _ _ _ _
    _ = star x y := by rw [orr, ol]

/-!
# 2. Commutativity

The same interchange law permits a second arrangement of
the units. Combining the two arrangements reverses the order.

Exercise 2. Prove that the first operation commutes.
-/
theorem operation_comm (op star : X → X → X) (e : X)
    (ol : ∀ x, op e x = x) (orr : ∀ x, op x e = x)
    (sl : ∀ x, star e x = x) (sr : ∀ x, star x e = x)
    (interchange : ∀ a b c d,
      op (star a b) (star c d) = star (op a c) (op b d)) (x y : X) :
    op x y = op y x := by
  have he := operations_equal op star e ol orr sl sr interchange
  calc
    op x y = op (star e x) (star y e) := by rw [sl, sr]
    _ = star (op e y) (op x e) := interchange _ _ _ _
    _ = star y x := by rw [ol, orr]
    _ = op y x := (he y x).symm

/-!
# 3. Scope

This argument applies whenever the stated unit and
interchange laws hold. Establishing them for homotopy classes
of based maps requires the topological construction of the
operations and the appropriate homotopies.
-/

end G34
