import Mathlib.Logic.Function.Basic
import Mathlib.Tactic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

namespace X6

/-!
# Condensed Mathematics

A study edition on descent of functions, 2026

Condensed mathematics organizes objects through their values
on suitable compact spaces and gluing conditions. This
edition isolates the elementary descent principle for a
surjective map of sets. The condensed site and its sheaves
require additional topology.
-/

variable {X Y Z : Type*}

/-!
# 1. Fiberwise constancy

A function on X descends along a surjection X to Y precisely
when it has the same value at any two points in a fiber.

Exercise 1. Construct the descended function.
-/
def FiberConstant (q : X → Y) (f : X → Z) : Prop :=
  ∀ x x', q x = q x' → f x = f x'

noncomputable def descend (q : X → Y) (hq : Function.Surjective q)
    (f : X → Z) : Y → Z :=
  fun y => f (Classical.choose (hq y))

theorem descend_apply (q : X → Y) (hq : Function.Surjective q)
    (f : X → Z) (hf : FiberConstant q f) (x : X) :
    descend q hq f (q x) = f x := by
  exact hf _ _ (Classical.choose_spec (hq (q x)))

theorem descend_comp (q : X → Y) (hq : Function.Surjective q)
    (f : X → Z) (hf : FiberConstant q f) :
    descend q hq f ∘ q = f := by
  funext x
  exact descend_apply q hq f hf x

/-!
# 2. Uniqueness

Surjectivity means that equality after precomposition
implies equality of the descended functions.

Exercise 2. Prove uniqueness and the converse criterion.
-/
theorem descent_unique (q : X → Y) (hq : Function.Surjective q)
    {f g : Y → Z} (h : f ∘ q = g ∘ q) : f = g := by
  funext y
  obtain ⟨x, hx⟩ := hq y
  rw [← hx]
  exact congrFun h x

theorem fiber_constant_of_comp (q : X → Y) (g : Y → Z) :
    FiberConstant q (g ∘ q) := by
  intro x x' h
  exact congrArg g h

theorem descent_iff (q : X → Y) (hq : Function.Surjective q)
    (f : X → Z) : FiberConstant q f ↔ ∃ g : Y → Z, g ∘ q = f := by
  constructor
  · intro hf
    exact ⟨descend q hq f, descend_comp q hq f hf⟩
  · rintro ⟨g, hg⟩
    rw [← hg]
    exact fiber_constant_of_comp q g

/-!
# 3. Iterated descent

If a map factors through two successive surjections, it
also factors through their composite.

Exercise 3. Verify the composition rule.
-/
theorem compose_surjective_descent {W : Type*}
    (q : X → Y) (r : Y → Z) (f : X → W)
    (g : Y → W) (h : Z → W) (hq : g ∘ q = f) (hr : h ∘ r = g) :
    h ∘ (r ∘ q) = f := by
  rw [← Function.comp_assoc, hr, hq]

/-!
# 4. Scope

For topological descent one must also prove continuity of
the descended function under appropriate quotient hypotheses.
The set-theoretic result establishes the underlying factorization.
-/

end X6
