import Std

set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true

namespace A22

/-!
# Constraint Satisfaction

Three seminars need rooms for the same hour. Each pair of seminars shares an attendee, so each pair must be placed in different rooms. There are only two rooms. Looking at any one pair produces a feasible arrangement. Can those arrangements be made to agree?

A constraint satisfaction problem begins with variables, possible values for each variable, and relations that say which combinations are permitted. We use binary constraints, which involve two variables at a time. An assignment chooses one value for each variable. A solution must satisfy every relation on the same assignment. The example above emphasizes the words same assignment.

# 1. Support and simultaneous choice

Let V be a type of variables and A a type of values. Let edge x y indicate that variables x and y must satisfy the relation allowed x y. An assignment is a function from V to A. We allow directional edges and directional relations. The term arc consistency here means that for every edge and every value at its source there is a supporting value at its target. All variables have the same domain A in this chapter.
-/

def Solution {V A : Type} (edge : V → V → Prop)
    (allowed : V → V → A → A → Prop) (f : V → A) : Prop :=
  ∀ x y, edge x y → allowed x y (f x) (f y)

def Supported {V A : Type} (edge : V → V → Prop)
    (allowed : V → V → A → A → Prop) : Prop :=
  ∀ x y, edge x y → ∀ a, ∃ b, allowed x y a b

/-!
Let the variables be the three seminars. Two distinct variables have constraints in both directions. The values false and true denote the two rooms. The relation forbids equal values.
-/

inductive Seminar where
  | algebra | geometry | logic
  deriving DecidableEq

open Seminar

def shares (x y : Seminar) : Prop := x ≠ y

def different (_ _ : Seminar) (a b : Bool) : Prop := a ≠ b

/-!
**Lemma 1.1 · Every local request has support.** The two-room instance satisfies arc consistency for the domain containing both rooms.

**Proof.** Fix any edge and any room at its source. Offer the other room at the target. If the first room is false, the target room is true, and if the first room is true, the target room is false. In both cases the forbidden equality is false. The supporting value depends on the choice at the source.
-/

theorem supported : Supported shares different := by
  intro _ _ _ a
  refine ⟨!a, ?_⟩
  cases a <;> simp [different]

/-!
**Theorem 1.2 · The triangle has no solution.** No assignment of the three seminars to the two rooms satisfies all the constraints.

**Proof.** Fix the room of algebra. Both geometry and logic must avoid that room, so the only way to satisfy those two constraints is to give both the opposite room. But then geometry and logic violate their own constraint. In the formal proof we inspect the three room values. The assumptions used in each impossible row are exactly the three directed edges just described.
-/

theorem inconsistent : ¬ ∃ f, Solution shares different f := by
  rintro ⟨f,h⟩
  have first := h algebra geometry (by simp [shares] : shares algebra geometry)
  have second := h algebra logic (by simp [shares] : shares algebra logic)
  have third := h geometry logic (by simp [shares] : shares geometry logic)
  unfold different at first second third
  cases a : f algebra <;> cases b : f geometry <;> cases c : f logic <;>
    simp [a, b, c] at first second third

/-!
**Exercise 1.3 · Remove a constraint.** Remove the edge between geometry and logic in both directions. Formulate the residual relation and give an assignment that obeys it.

**Solution.** Forbid the same room exactly when one endpoint is algebra and the other is a different seminar. Give algebra false and both other seminars true. Each remaining edge joins unlike values. The edges between the two seminars with the same room are absent. This residual instance has a solution even though each deleted constraint, considered on its own, was satisfiable.
-/

def residual (x y : Seminar) : Prop :=
  x ≠ y ∧ (x = algebra ∨ y = algebra)

theorem residualFeasible :
    ∃ f, Solution residual different f ∧
      f algebra = false ∧ f geometry = true ∧ f logic = true := by
  refine ⟨fun x => if x = algebra then false else true, ?_, rfl, rfl, rfl⟩
  intro x y h
  cases x <;> cases y <;> simp [residual, different] at h ⊢

end A22
