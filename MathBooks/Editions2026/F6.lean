import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Yoneda
set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true
open CategoryTheory
/-!
# Arrows and Natural Maps

F6 · Category Theory · AItoBit Mathematics Series · 2026 working edition

This original English study edition follows selected ideas from Duc-Tam Nguyen, *Math 3.0, Volume F6: Category Theory*, version 0.1.93. The explanations and examples in this edition have been rewritten and the scope is recorded below. The reference text and this adaptation are distributed under [CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/).

The edition text is CC BY-NC-SA 4.0. Repository code is distributed under GPL-3.0; imported libraries retain their own licenses.

The executable listings use Lean 4.36.0 and the repository's pinned Mathlib. Read the mathematical statements first, then inspect their types and proofs. Imported results retain their original hypotheses. The edition is a working study text with selected formal results.
-/

namespace EditionF6
universe u v w z
variable {C : Type u} [Category.{v} C]
variable {D : Type w} [Category.{z} D]
/-!
## 1. Objects and arrows

An isomorphism consists of arrows in both directions whose composites are identities. Composition is written in travel order in the Lean notation f ≫ g. An isomorphism lets us cancel an arrow on either side. The cancellation proof inserts the inverse and then uses associativity and the identity laws.
-/
theorem conjugate_identity {X Y : C} (i : X ≅ Y) :
    i.hom ≫ i.inv = 𝟙 X := i.hom_inv_id
/-!
## 2. Functors

A functor sends objects to objects and arrows to arrows, preserving identities and composites. The `map_chain` statement expresses preservation of a two-step route. Its proof uses the functor law supplied by Mathlib. The naturality square compares applying a functor to an arrow before or after a component of a natural transformation.
-/
theorem map_chain (F : C ⥤ D) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    F.map (f ≫ g) = F.map f ≫ F.map g := F.map_comp f g
theorem natural_square (F G : C ⥤ D) (η : F ⟶ G)
    {X Y : C} (f : X ⟶ Y) :
    F.map f ≫ η.app Y = η.app X ≫ G.map f := η.naturality f
theorem natural_chain (F G : C ⥤ D) (η : F ⟶ G)
    {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    F.map (f ≫ g) ≫ η.app Z = η.app X ≫ G.map (f ≫ g) :=
  η.naturality (f ≫ g)
/-!
## 3. Cancellation and naturality

To cancel an isomorphism, precompose both sides with its inverse. The two isomorphism identities reduce the resulting composites. Naturality for a composite follows by applying the naturality law to the composite itself. These arguments use categorical laws without choosing coordinates for arrows.
-/
theorem cancel_iso {X Y Z : C} (i : X ≅ Y) (f g : Y ⟶ Z)
    (h : i.hom ≫ f = i.hom ≫ g) : f = g := by
  calc
    f = i.inv ≫ (i.hom ≫ f) := by simp
    _ = i.inv ≫ (i.hom ≫ g) := by rw [h]
    _ = g := by simp
/-!
## 4. Representable functors

For a presheaf F and object X, Yoneda identifies natural maps from the representable at X to F with elements of F at X. Evaluation at the identity of X supplies the forward map. The two round-trip results show that constructing a natural map and recovering its element undo each other. The equivalence and its proof come from Mathlib.
-/
theorem yoneda_roundtrip {X : C} (F : Cᵒᵖ ⥤ Type v)
    (x : F.obj (Opposite.op X)) : yonedaEquiv (yonedaEquiv.symm x) = x :=
  yonedaEquiv.apply_symm_apply x
theorem yoneda_recover {X : C} (F : Cᵒᵖ ⥤ Type v)
    (η : yoneda.obj X ⟶ F) : yonedaEquiv.symm (yonedaEquiv η) = η :=
  yonedaEquiv.symm_apply_apply η
end EditionF6

/-!
## Scope and further study

The edition uses Mathlib for categorical laws and Yoneda. Limits, adjunctions, monads and sheaf theory are not developed here.

For the reference text, see the attached Math 3.0 volume identified on the title page. The Lean source is the authoritative checked text for this edition.
-/
