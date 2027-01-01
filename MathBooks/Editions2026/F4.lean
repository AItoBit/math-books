import Std
set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true
/-!
# From Statements to Checked Programs

F4 · Formal Mathematics · AItoBit Mathematics Series · 2026 working edition

This original English study edition follows selected ideas from Duc-Tam Nguyen, *Math 3.0, Volume F4: Formal Mathematics*, version 0.1.93. The explanations and examples in this edition have been rewritten and the scope is recorded below. The reference text and this adaptation are distributed under [CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/).

The edition text is CC BY-NC-SA 4.0. Repository code is distributed under GPL-3.0; imported libraries retain their own licenses.

The executable listings use Lean 4.36.0 and the repository's pinned Mathlib. Read the mathematical statements first, then inspect their types and proofs. Imported results retain their original hypotheses. The edition is a working study text with selected formal results.
-/

namespace EditionF4
/-!
## 1. Evidence as data

A proposition can be stored in a structure together with its proof. To move evidence across an equality, use transport. The motive is the predicate whose argument changes. Checking the direction of the equality is often the first step when a transport proof fails.
-/
structure Certificate (p : Prop) where
  proof : p
theorem transport {α : Type} (P : α → Prop) {a b : α} (e : a = b)
    (h : P a) : P b := e ▸ h
/-!
## 2. Induction on lists

Mapping a function over a list preserves its length. The empty case reduces by computation. In the cons case, the induction hypothesis identifies the lengths of the tails, and applying successor gives the result. Inspect the types of the hypotheses before selecting a rewrite.
-/
theorem map_length {α β : Type} (f : α → β) (xs : List α) :
    (xs.map f).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]
theorem reverse_append {α : Type} (xs ys : List α) :
    (xs ++ ys).reverse = ys.reverse ++ xs.reverse := List.reverse_append
theorem certified_map {P Q : Prop} (f : P → Q) (c : Certificate P) :
    Certificate Q := ⟨f c.proof⟩
/-!
## 3. Preserving an invariant

If every element of each of two lists satisfies a predicate, every element of their append does too. Membership in an append splits into two alternatives. Each branch uses the corresponding hypothesis. This is a small example of choosing a proof by the shape of the data.
-/
theorem list_invariant {α : Type} (p : α → Prop) (xs ys : List α)
    (hx : ∀ x ∈ xs, p x) (hy : ∀ y ∈ ys, p y) :
    ∀ z ∈ xs ++ ys, p z := by
  intro z hz
  rcases List.mem_append.mp hz with h | h
  · exact hx z h
  · exact hy z h
/-!
## 4. Reusable proof components

Congruence transports an equality through a function. Transitivity joins equalities before congruence is applied. The remaining examples pair certificates and use list identities. To audit a theorem, inspect its statement and dependencies with the Lean command that prints axioms. A successful build alone does not establish that the statement matches the intended mathematics.
-/
theorem compose_transport {α β : Type} (f : α → β) {x y z : α}
    (h : x = y) (k : y = z) : f x = f z := congrArg f (h.trans k)
theorem pair_proofs {P Q : Prop} (p : Certificate P) (q : Certificate Q) :
    Certificate (P ∧ Q) := ⟨⟨p.proof, q.proof⟩⟩
theorem reverse_twice {α : Type} (xs : List α) : xs.reverse.reverse = xs :=
  List.reverse_reverse xs
theorem mapped_append {α β : Type} (f : α → β) (xs ys : List α) :
    (xs ++ ys).map f = xs.map f ++ ys.map f := List.map_append
/-!
## 5. Formalizing a program transformation

Consider arithmetic expressions with natural-number literals, variables, and addition. Each expression denotes a natural number once an environment assigns a value to every variable. Our optimization folds a sum when both operands are literals and otherwise rebuilds the sum. A recursive pass optimizes the operands before attempting that local step.

Specify the transformation and its correctness separately. Its specification quantifies over every environment. The local proof splits on the shapes of the operands. When both are literals the two sides evaluate to the same arithmetic expression. Otherwise the result already is the original sum. In the proof for the pass, structural induction supplies the meaning of the optimized left and right branches.
-/
inductive Expr where
  | lit : Nat → Expr
  | var : Nat → Expr
  | add : Expr → Expr → Expr

def evaluate (env : Nat → Nat) : Expr → Nat
  | .lit n => n
  | .var n => env n
  | .add a b => evaluate env a + evaluate env b

def smartAdd : Expr → Expr → Expr
  | .lit m, .lit n => .lit (m + n)
  | a, b => .add a b

def foldConstants : Expr → Expr
  | .lit n => .lit n
  | .var n => .var n
  | .add a b => smartAdd (foldConstants a) (foldConstants b)

theorem smartAdd_correct (env : Nat → Nat) (a b : Expr) :
    evaluate env (smartAdd a b) = evaluate env a + evaluate env b := by
  cases a <;> cases b <;> rfl

theorem foldConstants_correct (env : Nat → Nat) (e : Expr) :
    evaluate env (foldConstants e) = evaluate env e := by
  induction e with
  | lit n => rfl
  | var n => rfl
  | add a b ihA ihB =>
    change evaluate env (smartAdd (foldConstants a) (foldConstants b)) =
      evaluate env a + evaluate env b
    rw [smartAdd_correct, ihA, ihB]

/-!
## 6. Proving a size bound

Count a literal or variable as one node, and an addition as one plus the size of its two operands. Folding two literals replaces three nodes with one. In every other case the local step leaves the node count unchanged. Apply this bound at each addition and combine the two induction hypotheses for the operands.

**Exercise 6.1.** Optimize the expression consisting of the sum of two and three, followed by addition of variable zero. The inner sum folds to five. The outer sum remains because one operand is a variable. The listing checks the structural output by computation.
-/
def nodes : Expr → Nat
  | .lit _ => 1
  | .var _ => 1
  | .add a b => 1 + nodes a + nodes b

theorem smartAdd_nodes (a b : Expr) :
    nodes (smartAdd a b) ≤ 1 + nodes a + nodes b := by
  cases a <;> cases b <;> simp [smartAdd, nodes]

theorem foldConstants_nodes (e : Expr) : nodes (foldConstants e) ≤ nodes e := by
  induction e with
  | lit n => exact Nat.le_refl _
  | var n => exact Nat.le_refl _
  | add a b ihA ihB =>
    have localBound := smartAdd_nodes (foldConstants a) (foldConstants b)
    change nodes (smartAdd (foldConstants a) (foldConstants b)) ≤ 1 + nodes a + nodes b
    omega

theorem fold_example :
    foldConstants (.add (.add (.lit 2) (.lit 3)) (.var 0)) = .add (.lit 5) (.var 0) :=
  rfl

end EditionF4

/-!
## Scope and further study

The examples check small programs and proof transformations. A full treatment of Lean internals, automation and large project engineering remains open.

For the reference text, see the attached Math 3.0 volume identified on the title page. The Lean source is the authoritative checked text for this edition.
-/
