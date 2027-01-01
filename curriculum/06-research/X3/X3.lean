import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Tactic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

namespace X3

/-!
# The Langlands Program

A study edition on representations and intertwiners, 2026

The Langlands program relates representations arising from
arithmetic and harmonic analysis. An elementary common language
is the theory of linear representations and maps commuting with
their actions. This edition develops that language. Reciprocity
and functoriality require substantially more structure.
-/

variable {K V W U G : Type*} [Field K] [Monoid G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup U] [Module K U]

/-!
# 1. Representations

A representation of a monoid on a vector space is a
homomorphism into the monoid of linear endomorphisms.
The multiplication of endomorphisms is composition.

Exercise 1. Recover the action of a product and the identity.
-/
theorem action_one (ρ : G →* Module.End K V) (x : V) :
    ρ 1 x = x := by
  rw [map_one]
  rfl

theorem action_mul (ρ : G →* Module.End K V) (g h : G) (x : V) :
    ρ (g*h) x = ρ g (ρ h x) := by
  rw [map_mul]
  rfl

/-!
# 2. Intertwining maps

An intertwiner is a linear map compatible with the action
of each element. Equality of linear maps can be tested on
individual vectors.

Exercise 2. Give the pointwise form of the condition.
-/
def Intertwines (ρ : G →* Module.End K V)
    (σ : G →* Module.End K W) (f : V →ₗ[K] W) : Prop :=
  ∀ g, f.comp (ρ g) = (σ g).comp f

theorem intertwines_iff (ρ : G →* Module.End K V)
    (σ : G →* Module.End K W) (f : V →ₗ[K] W) :
    Intertwines ρ σ f ↔ ∀ g x, f (ρ g x) = σ g (f x) := by
  constructor
  · intro h g x
    exact congrArg (fun t : V →ₗ[K] W => t x) (h g)
  · intro h g
    ext x
    exact h g x

theorem intertwines_id (ρ : G →* Module.End K V) :
    Intertwines ρ ρ (LinearMap.id : V →ₗ[K] V) := by
  intro g
  ext x
  rfl

/-!
# 3. Composition

Compatibility with an action is preserved by composition.
The proof applies each of the two compatibility equations
in turn.

Exercise 3. Prove the composition rule.
-/
theorem intertwines_comp (ρ : G →* Module.End K V)
    (σ : G →* Module.End K W) (τ : G →* Module.End K U)
    {f : V →ₗ[K] W} {h : W →ₗ[K] U}
    (hf : Intertwines ρ σ f) (hh : Intertwines σ τ h) :
    Intertwines ρ τ (h.comp f) := by
  apply (intertwines_iff _ _ _).2
  intro g x
  have hf' := (intertwines_iff _ _ _).1 hf g x
  have hh' := (intertwines_iff _ _ _).1 hh g (f x)
  change h (f (ρ g x)) = τ g (h (f x))
  rw [hf', hh']

/-!
# 4. Kernels

The kernel of an intertwiner is stable under the source
action. This is a first step toward subrepresentations
and quotient representations.

Exercise 4. Prove stability of the kernel.
-/
theorem kernel_stable (ρ : G →* Module.End K V)
    (σ : G →* Module.End K W) {f : V →ₗ[K] W}
    (hf : Intertwines ρ σ f) (g : G) {x : V}
    (hx : x ∈ f.ker) : ρ g x ∈ f.ker := by
  apply LinearMap.mem_ker.mpr
  have hx' : f x = 0 := LinearMap.mem_ker.mp hx
  rw [(intertwines_iff _ _ _).1 hf g x, hx', map_zero]

theorem range_stable (ρ : G →* Module.End K V)
    (σ : G →* Module.End K W) {f : V →ₗ[K] W}
    (hf : Intertwines ρ σ f) (g : G) {y : W}
    (hy : y ∈ f.range) : σ g y ∈ f.range := by
  obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hy
  refine LinearMap.mem_range.mpr ⟨ρ g x, ?_⟩
  rw [(intertwines_iff _ _ _).1 hf g x, hx]

/-!
# 5. Scope

The results describe morphisms of representations over a
fixed coefficient field. Arithmetic Galois groups, automorphic
representations and the correspondence between them require
further constructions.
-/

end X3
