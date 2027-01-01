import Mathlib.Topology.Basic
import Mathlib.Tactic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

namespace G35

/-!
# Equivariant Homotopy Theory

A study edition on equivariant maps, 2026

Equivariant homotopies deform maps while respecting a group
action at every time. The algebra of these constructions uses
equivariant maps and pointwise composition. This edition
proves those compatibility rules. Genuine equivariant spectra
and their homotopy groups require further development.
-/

variable {G X Y Z : Type*} [Group G] [MulAction G X]
  [MulAction G Y] [MulAction G Z]

/-!
# 1. Equivariant maps

A map is equivariant when acting before or after applying
the map has the same result.

Exercise 1. Verify identity and composition.
-/
def Equivariant (f : X → Y) : Prop :=
  ∀ (g : G) x, f (g • x) = g • f x

theorem identity_equivariant : Equivariant (G := G) (id : X → X) := by
  intro g x
  rfl

theorem compose_equivariant {f : X → Y} {h : Y → Z}
    (hf : Equivariant (G := G) f) (hh : Equivariant (G := G) h) :
    Equivariant (G := G) (h ∘ f) := by
  intro g x
  change h (f (g • x)) = g • h (f x)
  rw [hf g x, hh g (f x)]

/-!
# 2. Homotopies

A homotopy is a family of maps indexed by time. Requiring
each time slice to be equivariant gives the algebraic
condition used in an equivariant homotopy. Continuity in
time is an additional requirement for topological homotopies.

Exercise 2. Show that postcomposition preserves the condition.
-/
def SliceEquivariant {I : Type*} (H : I → X → Y) : Prop :=
  ∀ t, Equivariant (G := G) (H t)

theorem slice_postcompose {I : Type*} {H : I → X → Y}
    {f : Y → Z} (hH : SliceEquivariant (G := G) H)
    (hf : Equivariant (G := G) f) :
    SliceEquivariant (G := G) (fun t => f ∘ H t) := by
  intro t
  exact compose_equivariant (hH t) hf

theorem slice_precompose {I : Type*} {H : I → Y → Z}
    {f : X → Y} (hH : SliceEquivariant (G := G) H)
    (hf : Equivariant (G := G) f) :
    SliceEquivariant (G := G) (fun t => H t ∘ f) := by
  intro t
  exact compose_equivariant hf (hH t)

/-!
# 3. Fixed points

Equivariant maps send points fixed by every group element
to points with the same property.

Exercise 3. Prove preservation of fixed points.
-/
def Fixed (x : X) : Prop := ∀ g : G, g • x = x

theorem fixed_map {f : X → Y} (hf : Equivariant (G := G) f)
    {x : X} (hx : Fixed (G := G) x) : Fixed (G := G) (f x) := by
  intro g
  rw [← hf g x, hx g]

/-!
# 4. Scope

These statements concern equivariance of functions.
Topological homotopies also impose continuity and endpoint
conditions. Equivariant homotopy groups require based spaces
and appropriate representation spheres.
-/

end G35
