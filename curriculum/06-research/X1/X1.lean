import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.Tactic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

open CategoryTheory
namespace X1

/-!
# Higher Categories

A study edition on categorical composition, 2026

Higher categories extend the composition laws of ordinary
categories with higher morphisms and coherence data.
This edition develops the ordinary categorical identities
that underlie a nerve. Higher coherence and models of
∞-categories require further development.
-/

variable {C D : Type*} [Category C] [Category D]

/-!
# 1. Composable arrows

A composable string can be evaluated by composing adjacent
arrows. Associativity makes the result independent of
parenthesization.

Exercise 1. Verify the four-arrow coherence equation.
-/
theorem four_arrows {A B E F G : C} (f : A ⟶ B) (g : B ⟶ E)
    (h : E ⟶ F) (k : F ⟶ G) :
    ((f ≫ g) ≫ h) ≫ k = f ≫ (g ≫ (h ≫ k)) := by
  simp only [Category.assoc]

theorem identity_between {A B E : C} (f : A ⟶ B) (g : B ⟶ E) :
    (f ≫ 𝟙 B) ≫ g = f ≫ g := by simp

/-!
# 2. Functors

A functor sends composable strings to composable strings
and preserves their composite.

Exercise 2. Prove the three-arrow formula.
-/
theorem map_three (F : C ⥤ D) {A B E G : C}
    (f : A ⟶ B) (g : B ⟶ E) (h : E ⟶ G) :
    F.map (f ≫ g ≫ h) = F.map f ≫ F.map g ≫ F.map h := by
  simp only [Functor.map_comp]

theorem map_identity (F : C ⥤ D) (A : C) :
    F.map (𝟙 A) = 𝟙 (F.obj A) := F.map_id A

/-!
# 3. Natural transformations

Naturality gives a commuting square for each arrow.
Applying it twice gives a commuting rectangle.

Exercise 3. Prove the rectangle identity.
-/
theorem natural_rectangle {F G : C ⥤ D} (α : F ⟶ G)
    {A B E : C} (f : A ⟶ B) (g : B ⟶ E) :
    F.map f ≫ F.map g ≫ α.app E =
      α.app A ≫ G.map f ≫ G.map g := by
  rw [← Category.assoc, ← F.map_comp, α.naturality, G.map_comp]

/-!
# 4. Scope

These equations hold in ordinary categories. Higher
categorical coherence compares homotopies between
composites and requires a model of higher morphisms.
-/

end X1
