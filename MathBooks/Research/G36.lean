import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

namespace G36

/-!
# Floer Theory

A study edition on square-zero differentials, 2026

Floer homology is built from complexes whose differentials
square to zero. This edition studies the algebraic relation
between cycles and boundaries and the effect of commuting
maps. Constructing Floer differentials from moduli spaces
of trajectories requires analytic foundations.
-/

variable {K V W : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-!
# 1. Square-zero maps

A differential on a module has square zero. Its image is
therefore contained in its kernel.

Exercise 1. Prove the containment.
-/
def SquareZero (d : V →ₗ[K] V) : Prop := d.comp d = 0

theorem square_zero_apply {d : V →ₗ[K] V} (h : SquareZero d)
    (x : V) : d (d x) = 0 :=
  congrArg (fun f : V →ₗ[K] V => f x) h

theorem image_cycle {d : V →ₗ[K] V} (h : SquareZero d) :
    d.range ≤ d.ker := by
  intro x hx
  obtain ⟨y, hy⟩ := LinearMap.mem_range.mp hx
  apply LinearMap.mem_ker.mpr
  rw [← hy]
  exact square_zero_apply h y

/-!
# 2. Homology

The image is viewed as a submodule of the kernel by taking
its preimage under the kernel inclusion. The quotient then
identifies cycles differing by boundaries.

Exercise 2. Define the boundary submodule inside cycles.
-/
def boundaryInCycles (d : V →ₗ[K] V) : Submodule K d.ker :=
  d.range.comap d.ker.subtype

def Homology (d : V →ₗ[K] V) : Type _ :=
  d.ker ⧸ boundaryInCycles d

theorem boundary_in_cycles_iff (d : V →ₗ[K] V) (x : d.ker) :
    x ∈ boundaryInCycles d ↔ (x : V) ∈ d.range := Iff.rfl

theorem boundary_witness {d : V →ₗ[K] V} (x : d.ker)
    (y : V) (hy : d y = (x : V)) : x ∈ boundaryInCycles d :=
  LinearMap.mem_range.mpr ⟨y, hy⟩

/-!
# 3. Commuting maps

A map commuting with two differentials carries cycles
to cycles and boundaries to boundaries.

Exercise 3. Prove both transport statements.
-/
theorem cycles_map {d : V →ₗ[K] V} {e : W →ₗ[K] W}
    (f : V →ₗ[K] W) (h : e.comp f = f.comp d)
    {x : V} (hx : x ∈ d.ker) : f x ∈ e.ker := by
  apply LinearMap.mem_ker.mpr
  have he := congrArg (fun m : V →ₗ[K] W => m x) h
  change e (f x) = f (d x) at he
  rw [he, LinearMap.mem_ker.mp hx, map_zero]

theorem boundaries_map {d : V →ₗ[K] V} {e : W →ₗ[K] W}
    (f : V →ₗ[K] W) (h : e.comp f = f.comp d)
    {x : V} (hx : x ∈ d.range) : f x ∈ e.range := by
  obtain ⟨y, hy⟩ := LinearMap.mem_range.mp hx
  refine LinearMap.mem_range.mpr ⟨f y, ?_⟩
  have he := congrArg (fun m : V →ₗ[K] W => m y) h
  change e (f y) = f (d y) at he
  exact he.trans (congrArg f hy)

/-!
# 4. Scope

The quotient is an algebraic construction for a square-zero
map. Floer theory additionally requires gradings, compactness,
transversality and a proof that the trajectory counts define
the required differential.
-/

end G36
