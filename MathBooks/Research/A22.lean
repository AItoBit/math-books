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
The residual edge relation keeps exactly the constraints incident to algebra.
-/

def residual (x y : Seminar) : Prop :=
  x ≠ y ∧ (x = algebra ∨ y = algebra)

/-!
**Exercise 1.3 · Remove a constraint.** Remove the edge between geometry and logic in both directions. Formulate the residual relation and give an assignment that obeys it.

**Solution.** Forbid the same room exactly when one endpoint is algebra and the other is a different seminar. Give algebra false and both other seminars true. Each remaining edge joins unlike values. The edges between the two seminars with the same room are absent. This residual instance has a solution even though each deleted constraint, considered on its own, was satisfiable.
-/

theorem residualFeasible :
    ∃ f, Solution residual different f ∧
      f algebra = false ∧ f geometry = true ∧ f logic = true := by
  refine ⟨fun x => if x = algebra then false else true, ?_, rfl, rfl, rfl⟩
  intro x y h
  cases x <;> cases y <;> simp [residual, different] at h ⊢

/-!
# 2. Shrinking domains safely

In a large problem we usually discover information before finding a full solution. A variable may already be forbidden from using some values. We express that information as a domain predicate D at each variable. An assignment respects D when every chosen value belongs to its own domain.

A filtering round keeps a source value if it is in the old domain and can find a support at every outgoing edge, using the old target domains. This is a simultaneous update. A domain can shrink again in the next round as other values disappear. If a value is removed from a domain, we need a reason that holds for every solution of the initial problem.
-/

def Prune {V A : Type} (edge : V → V → Prop)
    (allowed : V → V → A → A → Prop) (D : V → A → Prop) (x : V) (a : A) :
    Prop :=
  D x a ∧ ∀ y, edge x y → ∃ b, D y b ∧ allowed x y a b

def Round {V A : Type} (edge : V → V → Prop)
    (allowed : V → V → A → A → Prop) (D : V → A → Prop) :
    Nat → V → A → Prop
  | 0 => D
  | n+1 => Prune edge allowed (Round edge allowed D n)

/-!
**Theorem 2.1 · A solution survives each round.** If a solution f respects the original domains D, every value chosen by f survives all rounds of filtering.

**Proof.** At round zero the assertion is precisely the domain hypothesis. Assume the values of the assignment survived round n. The value at x survives the membership test. For any outgoing edge to y, the value chosen at y survived too, and the solution property exhibits that value as a support for the value at x. This proof uses the very same assignment as a witness throughout. It works equally well on a graph with cycles.
-/

theorem survives {V A : Type} {edge : V → V → Prop}
    {allowed : V → V → A → A → Prop} (D : V → A → Prop) (f : V → A)
    (sol : Solution edge allowed f) (initial : ∀ x, D x (f x)) (n : Nat) :
    ∀ x, Round edge allowed D n x (f x) := by
  induction n with
  | zero => exact initial
  | succ n ih =>
    intro x
    exact ⟨ih x, fun y e => ⟨f y, ih y, sol x y e⟩⟩

/-!
We now compute two rounds on a path. The following definitions specify the edges, relations and initial domains.
-/

def path (x y : Nat) : Prop := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)
def agree (_ _ : Nat) (a b : Bool) : Prop := a = b
def domain (x : Nat) (b : Bool) : Prop := x = 2 → b = false

/-!
**Exercise 2.2 · Two rounds are needed.** Take variables numbered by natural numbers, with just two directed edges, from zero to one and from one to two. Constrain the two endpoints of each edge to use the same Boolean value. Give every variable both values except variable two, which is forced to false. Show that the value true at variable zero survives the first round and vanishes in the second.

**Solution.** In the first round zero sees only its neighbor one. At that time one still allows true, so zero retains true. But one cannot retain true, because its only neighbor is forced to false. In the second round a support for true at zero would have to be true at one and belong to the pruned domain of one. There is no such value. The directed path thus makes the timing of the simultaneous updates visible.
-/

theorem twoRounds :
    Round path agree domain 1 0 true ∧ ¬ Round path agree domain 2 0 true := by
  constructor
  · change Prune path agree domain 0 true
    refine ⟨by simp [domain], ?_⟩
    intro y hy
    have hy1 : y = 1 := by unfold path at hy; omega
    subst y
    exact ⟨true, by simp [domain], rfl⟩
  · intro h
    obtain ⟨b,hb,eq⟩ := h.2 1 (Or.inl ⟨rfl,rfl⟩)
    change true = b at eq
    subst b
    obtain ⟨c,hc,eq'⟩ := hb.2 2 (Or.inr ⟨rfl,rfl⟩)
    change domain 2 c at hc
    change true = c at eq'
    exact Bool.noConfusion (eq'.trans (hc rfl))

end A22
