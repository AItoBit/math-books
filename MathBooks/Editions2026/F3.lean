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
/-!
## 5. Comparing cardinalities by injections

Given injections f from A to B and g from B to A, a bijection from A to B can be built by selecting which injection to follow at each point. Start with the elements of A that have no predecessor under g, and close this starting set under g after f. Call its elements reachable. On reachable elements use f. On the remaining elements use the inverse of g on its image. Every remaining element has a g-predecessor, since an element without one would be a starting point.

For injectivity, two reachable elements have distinct images by injectivity of f. Two remaining elements have distinct images because g recovers the original elements. If a reachable element x and a remaining element y had the same image, y would be g(f(x)) and therefore reachable.

For surjectivity, take b in B. If g(b) is outside the reachable set, the inverse branch sends it back to b. If g(b) is reachable, it cannot be a starting point. It must therefore have the form g(f(a)) for a reachable a. Injectivity of g gives f(a) = b. The construction uses classical choice to select an inverse on the image. In Lean, the inductive predicate records the starting rule and the closure rule.
-/

inductive Reachable {A B : Type} (f : A → B) (g : B → A) : A → Prop where
  | start {a} : (¬ ∃ b, g b = a) → Reachable f g a
  | next {a} : Reachable f g a → Reachable f g (g (f a))

theorem cantor_schroeder_bernstein {A B : Type} (f : A → B) (g : B → A)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ h : A → B, Function.Injective h ∧ Function.Surjective h := by
  classical
  have preimage (a : A) (ha : ¬ Reachable f g a) : ∃ b, g b = a :=
    Classical.byContradiction (fun h => ha (.start h))
  let h (a : A) : B :=
    if ha : Reachable f g a then f a else Classical.choose (preimage a ha)
  have onReach (a : A) (ha : Reachable f g a) : h a = f a := dite_eq_left ha
  have offReach (a : A) (ha : ¬ Reachable f g a) : g (h a) = a := by
    change g (if hr : Reachable f g a then f a else Classical.choose (preimage a hr)) = a
    rw [dite_eq_right ha]
    exact Classical.choose_spec (preimage a ha)
  refine ⟨h, ?_, ?_⟩
  · intro x y he
    by_cases hx : Reachable f g x <;> by_cases hy : Reachable f g y
    · exact hf ((onReach x hx).symm.trans (he.trans (onReach y hy)))
    · have eq : g (f x) = y := by
        rw [← onReach x hx, he, offReach y hy]
      exact False.elim (hy (eq ▸ Reachable.next hx))
    · have eq : g (f y) = x := by
        rw [← onReach y hy, ← he, offReach x hx]
      exact False.elim (hx (eq ▸ Reachable.next hy))
    · exact (offReach x hx).symm.trans ((congrArg g he).trans (offReach y hy))
  · intro b
    by_cases hr : Reachable f g (g b)
    · have comesFrom (a : A) (ha : Reachable f g a) (eq : a = g b) :
          ∃ x, Reachable f g x ∧ f x = b := by
        cases ha with
        | start absent => exact False.elim (absent ⟨b, eq.symm⟩)
        | @next x hx => exact ⟨x, hx, hg eq⟩
      obtain ⟨a, ha, hab⟩ := comesFrom (g b) hr rfl
      exact ⟨a, (onReach a ha).trans hab⟩
    · exact ⟨g b, hg (offReach (g b) hr)⟩

/-!
**Exercise 5.1.** Suppose a family indexed by A contains every subset of A if repeated entries are allowed. Show why repetitions cannot help. In the diagonal proof, membership at the index of the diagonal subset still leads to a contradiction.

**Exercise 5.2.** Prove that the singleton map is injective, including when A is empty. If the predicates selecting x and y coincide, evaluate them at x. The predicate selecting x holds there, so the one selecting y does too.
-/
def singleton {A : Type} (x : A) : Subset A :=
  fun y => y = x

theorem singleton_injective {A : Type} :
    Function.Injective (singleton : A → Subset A) := by
  intro x y h
  exact Eq.mp (congrFun h x) rfl

end EditionF3

/-!
## Scope and further study

The results concern predicates on a fixed type. They do not construct ZFC, ordinals or cardinals, or establish the reflection principle.

For the reference text, see the attached Math 3.0 volume identified on the title page. The Lean source is the authoritative checked text for this edition.
-/
