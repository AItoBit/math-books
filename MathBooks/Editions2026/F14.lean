import Mathlib.CategoryTheory.Monoidal.Category
set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true
open CategoryTheory
open scoped MonoidalCategory
/-!
# Tensor Products and Coherence

F14 · Monoidal Categories · AItoBit Mathematics Series · 2026 working edition

This original English study edition follows selected ideas from Duc-Tam Nguyen, *Math 3.0, Volume F14: Monoidal Categories*, version 0.1.93. The explanations and examples in this edition have been rewritten and the scope is recorded below. The reference text and this adaptation are distributed under [CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/).

The edition text is CC BY-NC-SA 4.0. Repository code is distributed under GPL-3.0; imported libraries retain their own licenses.

The executable listings use Lean 4.36.0 and the repository's pinned Mathlib. Read the mathematical statements first, then inspect their types and proofs. Imported results retain their original hypotheses. The edition is a working study text with selected formal results.
-/

namespace EditionF14
universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
/-!
## 1. Tensoring arrows

A monoidal category has a tensor operation on objects and arrows. Tensoring two composites agrees with composing their tensor products. This interchange law lets independent operations on the two factors be grouped in either order. The formal statement uses the monoidal structure of Mathlib.
-/
theorem tensor_composition {A B D E F G : C}
    (f : A ⟶ B) (g : B ⟶ D) (h : E ⟶ F) (k : F ⟶ G) :
    (f ⊗ₘ h) ≫ (g ⊗ₘ k) = (f ≫ g) ⊗ₘ (h ≫ k) :=
  MonoidalCategory.tensorHom_comp_tensorHom f h g k
/-!
## 2. The pentagon

Four factors admit several parenthesizations. The associator changes a triple from left grouping to right grouping. The pentagon equates two routes between the extreme groupings of four factors. Its equation compares arrows with the same source and target; the intermediate objects depend on the chosen route.
-/
theorem reassociation {A B D E : C} :
    ((α_ A B D).hom ▷ E) ≫ (α_ A (B ⊗ D) E).hom ≫ (A ◁ (α_ B D E).hom) =
      (α_ (A ⊗ B) D E).hom ≫ (α_ A B (D ⊗ E)).hom :=
  MonoidalCategory.pentagon A B D E
/-!
## 3. The unit triangle

The tensor unit comes with left and right unitors. In a triple with the unit in the middle, removing the unit before or after reassociation gives the same arrow. The triangle law states this compatibility. The associator is an isomorphism and need not be definitional equality of objects.
-/
theorem unit_triangle (A B : C) :
    (α_ A (𝟙_ C) B).hom ≫ (A ◁ (λ_ B).hom) = ((ρ_ A).hom ▷ B) :=
  MonoidalCategory.triangle A B
/-!
## 4. Naturality and whiskering

The associator is natural in all three factors. Applying three arrows and then reassociating agrees with reassociating and then applying them in the new grouping. Whiskering tensors an arrow with an identity on one side and preserves composition. General coherence and braided or rigid structures require further results.
-/
theorem associator_square {A B D E F G : C}
    (f : A ⟶ E) (g : B ⟶ F) (h : D ⟶ G) :
    ((f ⊗ₘ g) ⊗ₘ h) ≫ (α_ E F G).hom =
      (α_ A B D).hom ≫ (f ⊗ₘ (g ⊗ₘ h)) :=
  MonoidalCategory.associator_naturality f g h
theorem whisker_composition (A : C) {B D E : C} (f : B ⟶ D) (g : D ⟶ E) :
    A ◁ (f ≫ g) = (A ◁ f) ≫ (A ◁ g) :=
  MonoidalCategory.whiskerLeft_comp A f g
end EditionF14

/-!
## Scope and further study

The formal statements use Mathlib monoidal axioms and their consequences. General coherence, braidings, rigidity and Tannaka reconstruction are not proved here.

For the reference text, see the attached Math 3.0 volume identified on the title page. The Lean source is the authoritative checked text for this edition.
-/
