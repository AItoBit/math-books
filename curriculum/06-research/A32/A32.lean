import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

namespace A32

/-!
# Derived Categories

A study edition on chain homotopies, 2026

Chain homotopies compare maps of complexes up to boundaries.
This is one ingredient in the construction of derived
categories. The present edition studies a single degree
of the homotopy equation. Localization and derived functors
require further development.
-/

variable {K A B C D E : Type*} [Field K]
  [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  [AddCommGroup C] [Module K C] [AddCommGroup D] [Module K D]
  [AddCommGroup E] [Module K E]

/-!
# 1. Homotopy in one degree

Let d be the outgoing differential from B and e the incoming
differential into C. For maps f and g from B to C, a homotopy
equation has the form f − g = e s + t d.

Exercise 1. Evaluate the equation on a vector.
-/
def HomotopyEquation (d : B →ₗ[K] D) (e : A →ₗ[K] C)
    (f g : B →ₗ[K] C) (s : B →ₗ[K] A) (t : D →ₗ[K] C) : Prop :=
  f - g = e.comp s + t.comp d

theorem evaluate (d : B →ₗ[K] D) (e : A →ₗ[K] C)
    {f g : B →ₗ[K] C} {s : B →ₗ[K] A} {t : D →ₗ[K] C}
    (h : HomotopyEquation d e f g s t) (x : B) :
    f x - g x = e (s x) + t (d x) := by
  exact congrArg (fun m : B →ₗ[K] C => m x) h

/-!
# 2. Cycles

On a cycle the outgoing differential vanishes. The two maps
therefore differ by an incoming boundary.

Exercise 2. Construct the boundary witness.
-/
theorem difference_boundary (d : B →ₗ[K] D) (e : A →ₗ[K] C)
    {f g : B →ₗ[K] C} {s : B →ₗ[K] A} {t : D →ₗ[K] C}
    (h : HomotopyEquation d e f g s t) {x : B} (hx : d x = 0) :
    f x - g x ∈ e.range := by
  refine LinearMap.mem_range.mpr ⟨s x, ?_⟩
  have he := evaluate d e h x
  rw [hx, map_zero, add_zero] at he
  exact he.symm

theorem same_mod_boundary (d : B →ₗ[K] D) (e : A →ₗ[K] C)
    {f g : B →ₗ[K] C} {s : B →ₗ[K] A} {t : D →ₗ[K] C}
    (h : HomotopyEquation d e f g s t) {x : B} (hx : d x = 0)
    (he : e.range = ⊥) : f x = g x := by
  have hh := difference_boundary d e h hx
  rw [he] at hh
  exact sub_eq_zero.mp (Submodule.mem_bot K |>.mp hh)

/-!
# 3. Combining homotopies

Adding two homotopy equations gives an equation between
the first and last maps. The homotopy terms add pointwise.

Exercise 3. Prove the telescoping identity.
-/
theorem transitive (d : B →ₗ[K] D) (e : A →ₗ[K] C)
    {f g k : B →ₗ[K] C} {s s' : B →ₗ[K] A} {t t' : D →ₗ[K] C}
    (h : HomotopyEquation d e f g s t)
    (h' : HomotopyEquation d e g k s' t') :
    HomotopyEquation d e f k (s+s') (t+t') := by
  apply LinearMap.ext
  intro x
  have h₁ := evaluate d e h x
  have h₂ := evaluate d e h' x
  change f x - k x = e (s x + s' x) + (t (d x) + t' (d x))
  rw [map_add]
  calc
    f x - k x = (f x - g x) + (g x - k x) := by abel
    _ = _ := by rw [h₁, h₂]; abel

theorem reflexive (d : B →ₗ[K] D) (e : A →ₗ[K] C) (f : B →ₗ[K] C) :
    HomotopyEquation d e f f 0 0 := by
  simp [HomotopyEquation]

/-!
# 4. Scope

These equations describe homotopy at one degree. A chain
homotopy requires compatible equations in every degree.
Derived categories also invert quasi-isomorphisms, which
requires a categorical localization construction.
-/

end A32
