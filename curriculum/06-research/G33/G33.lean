import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Tactic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

noncomputable section
namespace G33

/-!
# Diffeomorphism Groups

A study edition on smooth bijections of the line, 2026

A diffeomorphism is a smooth bijection whose inverse is smooth.
Composition and inversion preserve this property. The real line
provides a concrete setting for the basic constructions.
Infinite-dimensional group structures require further analysis.
-/

/-!
# 1. Smooth equivalences

An equivalence of the real line carries both a forward and a
backward function. We require both to be infinitely differentiable.

Exercise 1. Construct the identity and inverse.
-/
structure SmoothEquiv where
  equiv : ℝ ≃ ℝ
  smooth : ContDiff ℝ ⊤ equiv
  smooth_inv : ContDiff ℝ ⊤ equiv.symm

def identity : SmoothEquiv where
  equiv := Equiv.refl ℝ
  smooth := contDiff_id
  smooth_inv := contDiff_id

def inverse (f : SmoothEquiv) : SmoothEquiv where
  equiv := f.equiv.symm
  smooth := f.smooth_inv
  smooth_inv := f.smooth

/-!
# 2. Composition

The composite of smooth maps is smooth. The inverse of a
composite reverses the order of the factors.

Exercise 2. Construct the composite equivalence.
-/
def thenApply (f g : SmoothEquiv) : SmoothEquiv where
  equiv := f.equiv.trans g.equiv
  smooth := g.smooth.comp f.smooth
  smooth_inv := f.smooth_inv.comp g.smooth_inv

theorem inverse_apply (f : SmoothEquiv) (x : ℝ) :
    (inverse f).equiv (f.equiv x) = x :=
  f.equiv.symm_apply_apply x

theorem apply_inverse (f : SmoothEquiv) (x : ℝ) :
    f.equiv ((inverse f).equiv x) = x :=
  f.equiv.apply_symm_apply x

theorem composition_apply (f g : SmoothEquiv) (x : ℝ) :
    (thenApply f g).equiv x = g.equiv (f.equiv x) := rfl

theorem associative (f g h : SmoothEquiv) (x : ℝ) :
    (thenApply (thenApply f g) h).equiv x =
      (thenApply f (thenApply g h)).equiv x := rfl

/-!
# 3. Cancellation

A smooth equivalence can be cancelled from an equality
of values because its underlying equivalence is injective.

Exercise 3. Prove cancellation.
-/
theorem cancel (f : SmoothEquiv) {x y : ℝ}
    (h : f.equiv x = f.equiv y) : x = y :=
  f.equiv.injective h

theorem reverse_composition (f g : SmoothEquiv) (x : ℝ) :
    (inverse (thenApply f g)).equiv x =
      (thenApply (inverse g) (inverse f)).equiv x := rfl

/-!
# 4. Scope

The constructions give the group laws pointwise on the line.
The topology and Lie algebra of a diffeomorphism group on
a manifold require a separate treatment.
-/

end G33
