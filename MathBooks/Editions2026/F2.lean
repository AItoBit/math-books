import Std
set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true
/-!
# Truth and Derivation

F2 · Logic · AItoBit Mathematics Series · 2026 working edition

This original English study edition follows selected ideas from Duc-Tam Nguyen, *Math 3.0, Volume F2: Logic*, version 0.1.89. The explanations and examples in this edition have been rewritten and the scope is recorded below. The reference text and this adaptation are distributed under [CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/).

The edition text is CC BY-NC-SA 4.0. Repository code is distributed under GPL-3.0; imported libraries retain their own licenses.

The executable listings use Lean 4.36.0 and the repository's pinned Mathlib. Read the mathematical statements first, then inspect their types and proofs. Imported results retain their original hypotheses. The edition is a working study text with selected formal results.
-/

namespace EditionF2
/-!
## 1. A language of formulas

A formula is a finite tree. Here its leaves are numbered atoms or bottom, and its internal nodes are implications. A valuation assigns a proposition to each atom. Evaluation follows the tree recursively. Keeping syntax separate from evaluation lets us ask whether a formula is derivable before choosing a valuation.
-/
inductive Form where
  | atom : Nat → Form
  | bot : Form
  | imp : Form → Form → Form
  deriving DecidableEq
def eval (v : Nat → Prop) : Form → Prop
  | .atom n => v n
  | .bot => False
  | .imp p q => eval v p → eval v q
/-!
## 2. Rules and soundness

A derivation may use an assumption, discharge an assumption to introduce an implication, or apply an implication to its premise. Soundness says that a valuation satisfying the assumptions satisfies the conclusion. In the introduction case, assume the premise is true and extend the valuation argument to the extra assumption. In the elimination case, apply the semantic implication to its premise.
-/
inductive Deriv : (Form → Prop) → Form → Prop where
  | hyp {Γ p} : Γ p → Deriv Γ p
  | intro {Γ p q} : Deriv (fun r => Γ r ∨ r = p) q → Deriv Γ (.imp p q)
  | elim {Γ p q} : Deriv Γ (.imp p q) → Deriv Γ p → Deriv Γ q
theorem sound {Γ : Form → Prop} {p : Form} (h : Deriv Γ p)
    (v : Nat → Prop) (hv : ∀ q, Γ q → eval v q) : eval v p := by
  induction h with
  | hyp hp => exact hv _ hp
  | intro h ih =>
    intro hp
    apply ih
    intro q hq
    cases hq with
    | inl hq => exact hv q hq
    | inr hq => subst q; exact hp
  | elim _ _ ih₁ ih₂ => exact (ih₁ hv) (ih₂ hv)
theorem semantic_modus_ponens {p q : Form} (v : Nat → Prop)
    (h : eval v (.imp p q)) (hp : eval v p) : eval v q := h hp
theorem identity_deriv (Γ : Form → Prop) (p : Form) : Deriv Γ (.imp p p) :=
  .intro (.hyp (Or.inr rfl))
/-!
## 3. Classical connectives

Negation abbreviates implication to bottom. Disjunction can be encoded as an implication from the negation of the left operand to the right operand. The equivalence with ordinary disjunction uses classical case analysis. The derivation system given here contains implication rules only, so the semantic equivalence does not establish completeness for classical logic.
-/
def neg (p : Form) := Form.imp p .bot
def disj (p q : Form) := Form.imp (neg p) q
theorem eval_neg (v : Nat → Prop) (p : Form) : eval v (neg p) ↔ ¬ eval v p := Iff.rfl
theorem eval_disj_classical (v : Nat → Prop) (p q : Form) :
    eval v (disj p q) ↔ (eval v p ∨ eval v q) := by
  classical
  change (¬ eval v p → eval v q) ↔ _
  constructor
  · intro h
    by_cases hp : eval v p
    · exact Or.inl hp
    · exact Or.inr (h hp)
  · intro h hn
    cases h with
    | inl hp => exact False.elim (hn hp)
    | inr hq => exact hq
/-!
## 4. Adding assumptions

A derivation remains valid if every old assumption is available in the new context. Under implication introduction both contexts gain the same formula. The proof follows the derivation tree and transports each assumption. As an exercise, consider what happens when the new context omits a used assumption. An assumption leaf then has no immediate replacement.
-/
theorem derivation_monotone {Γ Δ : Form → Prop}
    (h : ∀ p, Γ p → Δ p) {p : Form} (d : Deriv Γ p) : Deriv Δ p := by
  induction d generalizing Δ with
  | hyp hp => exact .hyp (h _ hp)
  | intro d ih =>
    apply Deriv.intro
    apply ih
    intro q hq
    cases hq with
    | inl hq => exact Or.inl (h q hq)
    | inr hq => exact Or.inr hq
  | elim _ _ ih₁ ih₂ => exact .elim (ih₁ h) (ih₂ h)
end EditionF2

/-!
## Scope and further study

The formal calculus is the implication and bottom fragment. The full first-order completeness, compactness and incompleteness theorems are outside this edition.

For the reference text, see the attached Math 3.0 volume identified on the title page. The Lean source is the authoritative checked text for this edition.
-/

/-!
## Repository material

The PDF and EPUB include the existing checked repository material as an appendix. Its source is maintained separately and retains the repository license.

* [UndergraduateLogic](https://github.com/AItoBit/math-books/blob/main/MathBooks/UndergraduateLogic.lean)
-/
