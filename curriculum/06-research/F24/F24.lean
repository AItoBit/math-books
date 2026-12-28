import Std

set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true

namespace F24

/-!
# Large-Scale Formalization

A maintainer changes the definition of a graph. Several hundred proofs still have exactly the same text. Which certificates can the maintainer safely carry over to tomorrow's build?

We will turn that question into two separate problems. The first is combinatorial. How far can an edit travel? The second is logical. Under which hypotheses does a certificate outside that region still certify the right thing? Keeping the questions separate makes it possible to audit a build rule independently of a particular compiler.

We assume familiarity with predicates and implication. A predicate on a type assigns a proposition to each of its elements. We represent a collection by its membership predicate, so inclusion means implication at every element. An inductively defined predicate is introduced by rules for building evidence. Induction examines how that evidence was built.

# 1. From edit to rebuild

Let D be a type of declarations. Write uses x y when checking x reads y. Read the arguments aloud before drawing any arrows. The information needed by a checker runs from y to x. A request to discover prerequisites travels in the opposite direction.

Mark the edited declarations red. If a declaration uses a red prerequisite, paint the declaration red too. A certificate of redness records a finite history, beginning with an edit and ending at the declaration under consideration. We call this predicate Affected.
-/

variable {D : Type} {uses : D → D → Prop} {edit : D → Prop}

inductive Affected (uses : D → D → Prop) (edit : D → Prop) : D → Prop
  | seed {x} : edit x → Affected uses edit x
  | step {x y} : uses x y → Affected uses edit y → Affected uses edit x

/-!
**Theorem 1.1 · Least propagation.** Let R contain every edit. Suppose that whenever x uses y and y belongs to R, x also belongs to R. Then every affected declaration belongs to R.

**Proof.** Inspect a history of redness by induction. A one-node history begins with an edit, so the first assumption places it in R. In the other case the last edge points from a user to its prerequisite. The shorter history places the prerequisite in R by induction. The second assumption now puts the user in R. No ranking of the declarations was used.
-/

theorem least (R : D → Prop) (base : ∀ x, edit x → R x)
    (closed : ∀ x y, uses x y → R y → R x) :
    ∀ x, Affected uses edit x → R x := by
  intro x h
  induction h with
  | seed e => exact base _ e
  | step edge _ ih => exact closed _ _ edge ih

/-!
**Exercise 1.2 · The clean boundary.** Call a declaration clean if it is unaffected. Prove that a clean declaration is unedited and all its immediate prerequisites are clean. Give a direct argument that remains valid in the presence of cycles.

**Solution.** An edit at the declaration would itself supply a forbidden history. For a prerequisite, assume a history reaching it. Extend that finite history by the given edge. This reaches the clean declaration, a contradiction. Nothing in this construction requires following a cycle until it terminates.
-/

theorem boundary (x : D) (clean : ¬ Affected uses edit x) :
    ¬ edit x ∧ ∀ y, uses x y → ¬ Affected uses edit y := by
  exact ⟨fun e => clean (.seed e), fun _ edge h => clean (.step edge h)⟩

end F24
