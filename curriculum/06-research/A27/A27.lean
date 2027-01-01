import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

namespace A27

/-!
# The Homological Conjectures

A study edition on complexes and exactness, 2026

Homological conjectures connect the behavior of modules
with invariants built from complexes. The elementary
construction here starts with two consecutive differentials.
It develops cycles, boundaries and exactness at the middle
term. The conjectures themselves require additional ring
hypotheses and remain outside this edition.
-/

variable {K V W U : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup U] [Module K U]

/-!
# 1. Cycles and boundaries

Consider maps from U to V and from V to W. A complex
condition says their composite vanishes. Cycles are the
kernel of the outgoing map and boundaries the range of
the incoming map.

Exercise 1. Show that every boundary is a cycle.
-/
def cycles (d : V →ₗ[K] W) : Submodule K V := d.ker

def boundaries (d : U →ₗ[K] V) : Submodule K V := d.range

def IsComplex (d₀ : U →ₗ[K] V) (d₁ : V →ₗ[K] W) : Prop :=
  d₁.comp d₀ = 0

theorem boundary_cycle (d₀ : U →ₗ[K] V) (d₁ : V →ₗ[K] W)
    (h : IsComplex d₀ d₁) : boundaries d₀ ≤ cycles d₁ := by
  intro x hx
  obtain ⟨y, hy⟩ := LinearMap.mem_range.mp hx
  change d₁ x = 0
  rw [← hy]
  exact congrArg (fun f : U →ₗ[K] W => f y) h

theorem complex_of_inclusion (d₀ : U →ₗ[K] V) (d₁ : V →ₗ[K] W)
    (h : boundaries d₀ ≤ cycles d₁) : IsComplex d₀ d₁ := by
  ext x
  have hx : d₀ x ∈ boundaries d₀ := LinearMap.mem_range.mpr ⟨x, rfl⟩
  exact h hx

/-!
# 2. Exactness

Exactness at the middle term says that every cycle is a
boundary. Under the complex condition, this is equivalent
to equality of the two submodules.

Exercise 2. Prove the equivalence.
-/
def ExactAt (d₀ : U →ₗ[K] V) (d₁ : V →ₗ[K] W) : Prop :=
  cycles d₁ ≤ boundaries d₀

theorem exact_iff_equal (d₀ : U →ₗ[K] V) (d₁ : V →ₗ[K] W)
    (h : IsComplex d₀ d₁) :
    ExactAt d₀ d₁ ↔ boundaries d₀ = cycles d₁ := by
  constructor
  · intro he
    exact le_antisymm (boundary_cycle d₀ d₁ h) he
  · intro he
    exact he.ge

theorem exact_surjective_zero (d : U →ₗ[K] V)
    (hd : Function.Surjective d) : ExactAt d (0 : V →ₗ[K] W) := by
  intro x hx
  exact LinearMap.mem_range.mpr (hd x)

theorem exact_injective_zero (d : V →ₗ[K] W)
    (hd : Function.Injective d) : ExactAt (0 : U →ₗ[K] V) d := by
  intro x hx
  have hx' : d x = 0 := hx
  have hz : x = 0 := hd (by simpa using hx')
  rw [hz]
  exact Submodule.zero_mem _

/-!
# 3. Maps of complexes

A commuting square carries cycles to cycles. A second
commuting square carries boundaries to boundaries.
Together they provide the ingredients for an induced map
on homology.

Exercise 3. Verify both transport statements.
-/
variable {U' V' W' : Type*}
  [AddCommGroup U'] [Module K U'] [AddCommGroup V'] [Module K V']
  [AddCommGroup W'] [Module K W']

theorem cycle_transport (d : V →ₗ[K] W) (d' : V' →ₗ[K] W')
    (f : V →ₗ[K] V') (g : W →ₗ[K] W')
    (h : d'.comp f = g.comp d) {x : V} (hx : x ∈ cycles d) :
    f x ∈ cycles d' := by
  change d x = 0 at hx
  change d' (f x) = 0
  have he := congrArg (fun t : V →ₗ[K] W' => t x) h
  change d' (f x) = g (d x) at he
  rw [he, hx, map_zero]

theorem boundary_transport (d : U →ₗ[K] V) (d' : U' →ₗ[K] V')
    (f : V →ₗ[K] V') (g : U →ₗ[K] U')
    (h : f.comp d = d'.comp g) {x : V} (hx : x ∈ boundaries d) :
    f x ∈ boundaries d' := by
  obtain ⟨y, hy⟩ := LinearMap.mem_range.mp hx
  refine LinearMap.mem_range.mpr ⟨g y, ?_⟩
  have he := congrArg (fun t : U →ₗ[K] V' => t y) h
  change f (d y) = d' (g y) at he
  exact he.symm.trans (congrArg f hy)

/-!
# 4. Scope

Homology is the quotient of cycles by boundaries, with
boundaries regarded as a submodule of cycles. The present
results supply the inclusion needed for that quotient.
The study of derived functors and conjectures over general
Noetherian rings requires further chapters.
-/

end A27
