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
/-!
## 5. Evaluating formulas by computation

A Boolean valuation gives each atom the value true or false. To evaluate an implication, return the disjunction of the negated antecedent and the consequent. This implements the truth table in which an implication fails exactly when its antecedent is true and its consequent is false.

**Theorem 5.1.** A computed truth value is true exactly when propositional evaluation holds under the corresponding decidable valuation. Induct on the syntax. In the implication case, use the two induction hypotheses and examine the Boolean values of the immediate subformulas.

**Exercise 5.2.** Check the converse of the implication from atom zero to atom one. Give atom one the value true and atom zero the value false. The implication from atom one to atom zero fails under that valuation.
-/
def compute (v : Nat → Bool) : Form → Bool
  | .atom n => v n
  | .bot => false
  | .imp p q => !compute v p || compute v q

theorem compute_correct (v : Nat → Bool) (p : Form) :
    compute v p = true ↔ eval (fun n => v n = true) p := by
  induction p with
  | atom n => rfl
  | bot => simp [compute, eval]
  | imp p q ihp ihq =>
    simp only [compute, eval, ← ihp, ← ihq]
    cases compute v p <;> cases compute v q <;> decide

theorem converse_countervaluation :
    compute (fun n => n == 1) (.imp (.atom 1) (.atom 0)) = false := rfl

/-!
## 6. First-order formulas and assignments

Fix a language with equality and one binary relation E. A structure consists of a carrier and an interpretation of E on that carrier. A variable is a position in an assignment tuple. A formula with n free positions can compare two positions, test an edge between them, combine formulas by implication, or quantify over one new position. Bottom is false under every assignment.

For an existential formula, put a proposed witness at position zero and shift the old assignment by one position. The existential holds precisely when some witness gives a true body. In the example of a directed graph, the formula “the selected vertex has an outgoing edge” uses position one for the original vertex and position zero for the witness.

**Exercise 6.1.** Read the resulting satisfaction statement aloud. It says that there exists a vertex y with an edge from the selected vertex to y. Lean checks the translation by unfolding both definitions.
-/
structure Structure where
  Carrier : Type
  edge : Carrier → Carrier → Prop

inductive First : Nat → Type where
  | eq {n} : Fin n → Fin n → First n
  | edge {n} : Fin n → Fin n → First n
  | bot {n} : First n
  | imp {n} : First n → First n → First n
  | ex {n} : First (n + 1) → First n

def assign {A : Type} {n : Nat} (x : A) (s : Fin n → A) : Fin (n + 1) → A :=
  Fin.cases x s

def satisfies (M : Structure) : {n : Nat} → (Fin n → M.Carrier) → First n → Prop
  | _, s, .eq i j => s i = s j
  | _, s, .edge i j => M.edge (s i) (s j)
  | _, _, .bot => False
  | _, s, .imp p q => satisfies M s p → satisfies M s q
  | _, s, .ex p => ∃ a : M.Carrier, satisfies M (assign a s) p

def hasSuccessor : First 1 :=
  .ex (.edge (Fin.succ 0) 0)

theorem hasSuccessor_meaning (M : Structure) (a : M.Carrier) :
    satisfies M (fun _ => a) hasSuccessor ↔ ∃ b, M.edge a b := Iff.rfl

/-!
## 7. Satisfaction under a change of structure

An isomorphism of relational structures is a bijection preserving and reflecting the edge relation. Applying it to the entries of an assignment transports satisfaction of every formula. For equality use injectivity. For an edge test use preservation and reflection. In the implication case use the equivalence for each immediate subformula. In the existential case transport a witness forward by the bijection and pull it back using surjectivity.

**Exercise 7.1.** Show that the property of having a successor is preserved and reflected by a graph isomorphism. Apply the structural theorem to the one-variable formula from the preceding section, then unfold its satisfaction relation.
-/
structure RelIso (M N : Structure) where
  map : M.Carrier → N.Carrier
  injective : Function.Injective map
  surjective : Function.Surjective map
  edge_iff : ∀ a b, M.edge a b ↔ N.edge (map a) (map b)

theorem assign_map {A B : Type} {n : Nat} (f : A → B) (a : A) (s : Fin n → A) :
    assign (f a) (fun i => f (s i)) = fun i => f (assign a s i) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem satisfaction_iso {M N : Structure} (e : RelIso M N)
    {n : Nat} (p : First n) (s : Fin n → M.Carrier) :
    satisfies M s p ↔ satisfies N (fun i => e.map (s i)) p := by
  induction p with
  | eq i j =>
    exact ⟨congrArg e.map, fun h => e.injective h⟩
  | edge i j => exact e.edge_iff (s i) (s j)
  | bot => exact Iff.rfl
  | imp p q ihp ihq =>
    exact ⟨fun h hp => (ihq s).mp (h ((ihp s).mpr hp)),
      fun h hp => (ihq s).mpr (h ((ihp s).mp hp))⟩
  | ex p ih =>
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨e.map a, ?_⟩
      rw [assign_map]
      exact (ih (assign a s)).mp ha
    · rintro ⟨b, hb⟩
      obtain ⟨a, rfl⟩ := e.surjective b
      rw [assign_map] at hb
      exact ⟨a, (ih (assign a s)).mpr hb⟩

theorem successor_iso {M N : Structure} (e : RelIso M N) (a : M.Carrier) :
    (∃ b, M.edge a b) ↔ ∃ b, N.edge (e.map a) b := by
  exact (hasSuccessor_meaning M a).symm.trans
    ((satisfaction_iso e hasSuccessor (fun _ => a)).trans
      (hasSuccessor_meaning N (e.map a)))

end EditionF2

/-!
## Scope and further study

The natural deduction rules cover the implication and bottom fragment. The first-order development covers satisfaction and isomorphism invariance for a language with equality and a binary relation. The full first-order completeness, compactness and incompleteness theorems are outside this edition.

For the reference text, see the attached Math 3.0 volume identified on the title page. The Lean source is the authoritative checked text for this edition.
-/

/-!
## Repository material

The PDF and EPUB include the existing checked repository material as an appendix. Its source is maintained separately and retains the repository license.

* [UndergraduateLogic](https://github.com/AItoBit/math-books/blob/main/MathBooks/UndergraduateLogic.lean)
-/
