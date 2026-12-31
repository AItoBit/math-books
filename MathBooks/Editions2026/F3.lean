import Std
set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true
/-!
# Sets as Predicates

F3 · Set Theory · AItoBit Mathematics Series · 2026 working edition

This original English study edition follows selected ideas from Duc-Tam Nguyen, *Math 3.0, Volume F3: Set Theory*, version 0.1.89. The explanations and examples in this edition have been rewritten and the scope is recorded below. The reference text and this adaptation are distributed under [CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/).

The edition text is CC BY-NC-SA 4.0. Repository code is distributed under GPL-3.0; imported libraries retain their own licenses.

The executable listings use Lean 4.36.0 and the repository's pinned Mathlib. Read the mathematical statements first, then inspect their types and proofs. Imported results retain their original hypotheses. The edition is a working study text with selected formal results.
-/

namespace EditionF3
/-!
## 1. Membership and inclusion

For a fixed type of objects, a predicate selects the objects belonging to a set. Inclusion means that every witness of membership in the first predicate yields membership in the second. An image records outputs with a source witness. A preimage tests membership after applying the function.
-/
abbrev Subset (α : Type) := α → Prop
def Included {α : Type} (s t : Subset α) : Prop := ∀ x, s x → t x
def Image {α β : Type} (f : α → β) (s : Subset α) : Subset β :=
  fun y => ∃ x, s x ∧ f x = y
def Preimage {α β : Type} (f : α → β) (t : Subset β) : Subset α :=
  fun x => t (f x)
/-!
## 2. Images and preimages

The image of s under f is included in t precisely when s is included in the preimage of t. In one direction, supply the input as a witness to image membership. In the other, unpack the witness and substitute its output. This argument works even when f is neither injective nor surjective.
-/
theorem image_preimage {α β : Type} (f : α → β) (s : Subset α) (t : Subset β) :
    Included (Image f s) t ↔ Included s (Preimage f t) := by
  constructor
  · intro h x hx
    exact h _ ⟨x, hx, rfl⟩
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact h x hx
/-!
## 3. The diagonal obstruction

Suppose a list indexed by objects of α contains every predicate on α. Form the predicate that holds at a exactly when the predicate indexed by a fails at a. If the list contains this predicate at x, evaluation at x yields a proposition equivalent to its negation. The contradiction rules out surjectivity.
-/
theorem cantor {α : Type} (f : α → Subset α) :
    ¬ (∀ s : Subset α, ∃ x, f x = s) := by
  intro h
  obtain ⟨x, hx⟩ := h (fun a => ¬ f a a)
  have he : f x x = (¬ f x x) := congrFun hx x
  have hn : ¬ f x x := fun hxx => (Eq.mp he hxx) hxx
  exact hn (Eq.mpr he hn)
theorem image_comp {α β γ : Type} (f : α → β) (g : β → γ) (s : Subset α) (z : γ) :
    Image g (Image f s) z ↔ Image (g ∘ f) s z := by
  constructor
  · rintro ⟨y, ⟨x, hx, rfl⟩, hy⟩
    exact ⟨x, hx, hy⟩
  · rintro ⟨x, hx, hz⟩
    exact ⟨f x, ⟨x, hx, rfl⟩, hz⟩
/-!
## 4. Composition and reflection

Preimages respect composition by evaluation. Images and preimages preserve inclusion. Reflection of inclusion by images requires injectivity in the stated result. Without injectivity, two different singleton sets can have the same image. The proof recovers the original input by cancelling the equality of outputs.
-/
theorem preimage_comp {α β γ : Type} (f : α → β) (g : β → γ)
    (s : Subset γ) (x : α) : Preimage (g ∘ f) s x ↔ Preimage f (Preimage g s) x :=
  Iff.rfl
theorem image_mono {α β : Type} (f : α → β) {s t : Subset α}
    (h : Included s t) : Included (Image f s) (Image f t) := by
  rintro y ⟨x, hx, rfl⟩
  exact ⟨x, h x hx, rfl⟩
theorem preimage_mono {α β : Type} (f : α → β) {s t : Subset β}
    (h : Included s t) : Included (Preimage f s) (Preimage f t) :=
  fun x hx => h (f x) hx
theorem image_reflects {α β : Type} (f : α → β) (hf : Function.Injective f)
    {s t : Subset α} (h : Included (Image f s) (Image f t)) : Included s t := by
  intro x hx
  obtain ⟨y, hy, he⟩ := h (f x) ⟨x, hx, rfl⟩
  exact (hf he) ▸ hy
end EditionF3

/-!
## Scope and further study

The results concern predicates on a fixed type. They do not construct ZFC, ordinals or cardinals, or establish the reflection principle.

For the reference text, see the attached Math 3.0 volume identified on the title page. The Lean source is the authoritative checked text for this edition.
-/
