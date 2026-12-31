import Std
set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true
/-!
# Proofs by Construction

F1 · Proofs · AItoBit Mathematics Series · 2026 working edition

This original English study edition follows selected ideas from Duc-Tam Nguyen, *Math 3.0, Volume F1: Proofs*, version 0.1.93. The explanations and examples in this edition have been rewritten and the scope is recorded below. The reference text and this adaptation are distributed under [CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/).

The edition text is CC BY-NC-SA 4.0. Repository code is distributed under GPL-3.0; imported libraries retain their own licenses.

The executable listings use Lean 4.36.0 and the repository's pinned Mathlib. Read the mathematical statements first, then inspect their types and proofs. Imported results retain their original hypotheses. The edition is a working study text with selected formal results.
-/

namespace EditionF1
/-!
## 1. Implications as instructions

A proof of an implication accepts evidence for its premise and returns evidence for its conclusion. If a library card gives borrowing rights and borrowing rights permit renewal, a card is enough for renewal. The converse needs another argument. The function chain records the two steps in the order they are used. Contraposition instead takes a refutation of the conclusion and turns it into a refutation of the premise.
-/
theorem chain {P Q R : Prop} (h : P → Q) (k : Q → R) : P → R :=
  fun p => k (h p)
theorem contrapose {P Q : Prop} (h : P → Q) : ¬ Q → ¬ P :=
  fun nq p => nq (h p)
theorem witness {α : Type} {P Q : α → Prop}
    (h : ∀ x, P x → Q x) : (∃ x, P x) → ∃ x, Q x :=
  fun ⟨x, hx⟩ => ⟨x, h x hx⟩
/-!
## 2. Functions and witnesses

To show that a composite is injective, begin with equal outputs. Cancel the outer function using its injectivity, then cancel the inner function. An existential statement carries a witness together with its property. The witness theorem keeps the same element while changing the property proved about it.
-/
theorem compose_injective {α β γ : Type} {f : α → β} {g : β → γ}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (g ∘ f) :=
  fun _ _ h => hf (hg h)
/-!
## 3. Induction on a construction

Define doubling by starting at zero and adding two at each successor. The closed expression n + n satisfies the same recurrence. Induction compares the two constructions at zero and at a successor. In the successor case the induction hypothesis replaces the recursive call with the expression already understood.
-/
def double : Nat → Nat
  | 0 => 0
  | n + 1 => double n + 2
theorem double_eq (n : Nat) : double n = n + n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [double, ih]; omega
/-!
## 4. Cases and relations

A proof of a disjunction gives one of two cases. If the left case implies the desired right case, both branches end at the same conclusion. For a function f, the relation f x = f y is transitive because equality is transitive. It can identify distinct inputs, so it need not be ordinary equality.
-/
theorem cases_imp {P Q : Prop} (h : P ∨ Q) (p : P → Q) : Q := by
  cases h with
  | inl hp => exact p hp
  | inr hq => exact hq
theorem forall_comp {α β γ : Type} (f : α → β) (g : β → γ)
    (p : γ → Prop) (h : ∀ x, p (g (f x))) : ∀ x, p ((g ∘ f) x) := h
theorem kernel_trans {α β : Type} (f : α → β) {x y z : α}
    (h : f x = f y) (k : f y = f z) : f x = f z := h.trans k
/-!
## 5. Arithmetic with witnesses

Write an even number as twice a natural number. If a = 2i and b = 2j, then i + j witnesses that a + b is even. The proof separates extracting witnesses from checking their arithmetic. Equal remainders also compose transitively, including the convention Lean uses for remainder modulo zero.
-/
theorem even_add (a b : Nat) (ha : ∃ k, a = 2*k) (hb : ∃ k, b = 2*k) :
    ∃ k, a+b = 2*k := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  exact ⟨i+j, by omega⟩
theorem remainder_unique (a b q r s : Nat)
    (h : a = b*q+r) (k : a = b*q+s) : r = s := by omega
theorem congruence_trans (a b c m : Nat) (h : a % m = b % m)
    (k : b % m = c % m) : a % m = c % m := h.trans k
theorem induction_step_example (n : Nat) : n ≤ double n := by
  rw [double_eq]
  omega
end EditionF1

/-!
## Scope and further study

The edition covers selected elementary proof patterns, functions and arithmetic. The source chapters on rational numbers, full cardinality theory and prime factorization are not formalized here.

For the reference text, see the attached Math 3.0 volume identified on the title page. The Lean source is the authoritative checked text for this edition.
-/

/-!
## Repository material

The PDF and EPUB include the existing checked repository material as an appendix. Its source is maintained separately and retains the repository license.

* [Proofs](https://github.com/AItoBit/math-books/blob/main/MathBooks/Proofs.lean)
-/
