import Std

set_option doc.verso.suggestions false
set_option warningAsError true

/-!
# Large Cardinals and Inner Models

## Can the least measurable cardinal move?

Imagine a library in which every object has a description. The library grows by stages. At any stage you can look back at the collection already assembled and describe a subcollection using its members as parameters. At the next stage each such subcollection becomes an object in its own right. At limit times you simply take the union of the earlier shelves. How much of the universe of sets does this procedure reach?

The words “has a description” need care. If a parameter could be the very set we wanted, we would have gained nothing. If formulas could be infinitely long, we could name too many objects at once. The precise construction, using finite formulas and parameters from the previous stage, gives Gödel's constructible universe L.

Now consider a quite different experiment. Choose an infinite set of indices. Make a rule that assigns each subset either zero or one. Give the whole set one and every singleton zero. Demand that the intersection of any sufficiently short list of sets of value one again have value one. A successful rule of the strength we shall specify makes its underlying cardinal measurable.

One question is about definitions, the other about intersections. The link is a map. From a measure we shall build a new universe and a map into it that preserves the truth of every first-order formula. The map moves the measured cardinal upward. If every set were constructible, the new universe would have to be the old one. But a truth-preserving map from a universe to itself must fix anything uniquely described without parameters. Apply this to the least measurable cardinal. The contradiction is Scott's theorem.

## A first calculation

On three points, assign value one to a subset when it contains at least two points. The rule chooses exactly one side of every division into a set and its complement. Yet the pairs consisting of the first two points and the last two points each win, while their intersection loses. A demand about intersections has mathematical content even when there are only three points.

It will take some work to see why a rule about subsets can make an ordinal move. We shall follow one object through the proof. It is the function that returns its input. Its class in a quotient will sit above every old ordinal below the measured cardinal and below the image of that cardinal. When a measure is normal we can say exactly which ordinal this class becomes.

## Working conventions

We reason in classical set theory with the axiom of choice, abbreviated ZFC. We use induction, functions and elementary logic. We recall the particular set-theoretic tools when they enter. You can read these chapters without a course in forcing. The later use of proper classes is shorthand for definitions and arguments about sets, one formula at a time.

Read the paragraphs before each listing as an independent argument. A Lean block then makes a particular claim precise. In the code a type I supplies a domain, a term i of type I is an element, and a predicate I → Prop represents a subset by its membership test. The expression ∀ i, P i means that every input passes the test. The expression ∃ i, P i asks for one successful input. An arrow between propositions expresses implication. The symbol ↔ asks for both directions. A pair of angle brackets often supplies the two halves of a proof or a witness with its justification.

The code works with types and relations. In particular it never assumes that a measurable cardinal exists. Some of the deepest arguments concern the entire universe of sets. For those arguments we will say which pieces the kernel verifies and which are mathematical arguments in the surrounding text. Distinguishing a conditional result from an existence proof is a habit worth acquiring at the start.

# 1. Deciding which sets are large

## A rule for ignoring exceptional cases

Suppose two thermometers disagree on a few days. If the dates that matter form a set A and both devices give the same answer on A, we would like to substitute one record for the other. If we make two substitutions, each valid on its own important set, we need a set of dates on which both substitutions are safe. This elementary problem dictates the intersection law.

Fix an index set I. A proper filter U on I is a collection of subsets called large. It contains I and excludes the empty set. Every superset of a large set is large, and the intersection of two large sets is large. An ultrafilter also decides every subset A. Either A or its complement is large. Both cannot be large, because their intersection is empty.

The collection of subsets containing a fixed point a is an ultrafilter. It is called principal at a. The collection of cofinite subsets of the natural numbers is a proper filter because a finite union of finite sets is finite. It makes no decision between even numbers and odd numbers. Confusing these two examples would lose control of negation when we start evaluating formulas.

In Lean a structure is a record. The first field below is the rule, and the remaining fields are the evidence that it behaves as required. Fullness and the complement law already exclude the empty set. We include the exclusion as a derived theorem to see the argument.
-/

namespace LargeCardinals

universe u v

structure Measure (I : Type u) where
  large : (I → Prop) → Prop
  full : large (fun _ => True)
  up : ∀ {A B}, (∀ i, A i → B i) → large A → large B
  meet : ∀ {A B}, large A → large B → large (fun i => A i ∧ B i)
  neg : ∀ A, large (fun i => ¬ A i) ↔ ¬ large A

namespace Measure

variable {I : Type u} (U : Measure I)

/-!
**Proposition 1.1.** Every large set contains a point. Indeed, if A had none, every index would lie in its complement. Upward closure from the full set would make that complement large, in contradiction with the complement law. In particular no ultrafilter exists on the empty set.

The command intro accepts a hypothesis. The expression U.up uses upward closure. For an equivalence h, the term h.mp uses its forward implication, while h.mpr uses the reverse implication. To prove existence here we suppose there is no witness and derive a contradiction.
-/

theorem hasPoint {A : I → Prop} (h : U.large A) : ∃ i, A i := by
  apply Classical.byContradiction
  intro none
  have other : U.large (fun i => ¬ A i) :=
    U.up (fun i _ a => none ⟨i, a⟩) U.full
  exact (U.neg A).mp other h

theorem noEmpty : ¬ U.large (fun _ => False) := by
  intro h
  obtain ⟨_, absurd⟩ := U.hasPoint h
  exact absurd

/-!
## Substitution on a large set

**Proposition 1.2.** Suppose A and B agree at every point of a large set S. Then A is large exactly when B is large.

**Proof.** If A is large, so is its intersection with S. Every point in the intersection lies in B, so B is large. Reverse the roles of A and B to recover the other implication. The exceptional set may be infinite. What matters is the set where the two tests agree.

A useful special case concerns a proposition p independent of the index. Its truth set is large exactly when p holds. One direction follows by taking a point, the other by starting with the whole index set.
-/

theorem replaceOn {A B S : I → Prop} (s : U.large S)
    (same : ∀ i, S i → (A i ↔ B i)) : U.large A ↔ U.large B := by
  constructor
  · intro a
    exact U.up (fun i h => (same i h.1).mp h.2) (U.meet s a)
  · intro b
    exact U.up (fun i h => (same i h.1).mpr h.2) (U.meet s b)

theorem constant (p : Prop) : U.large (fun _ => p) ↔ p := by
  constructor
  · intro h
    obtain ⟨_, hp⟩ := U.hasPoint h
    exact hp
  · exact fun hp => U.up (fun _ _ => hp) U.full

/-!
## The two-valued calculation

**Proposition 1.3.** An intersection is large if and only if both factors are large. A union is large if and only if at least one factor is large.

**Proof.** An intersection lies inside each factor. The converse is the intersection axiom. For the union, a large factor suffices by upward closure. Conversely assume the union is large. If the first factor is small, its complement is large. Intersecting that complement with the union leaves a large subset of the second factor.

This explains the term measure. Assign mass one to a large set and zero otherwise. Disjoint sets cannot both have mass one. The union calculation now says that the mass of a union of two disjoint sets is the sum of their masses. Countable additivity will require a new hypothesis.
-/

theorem both (A B : I → Prop) :
    U.large (fun i => A i ∧ B i) ↔ U.large A ∧ U.large B :=
  ⟨fun h => ⟨U.up (fun _ e => e.1) h, U.up (fun _ e => e.2) h⟩,
   fun h => U.meet h.1 h.2⟩

theorem either (A B : I → Prop) :
    U.large (fun i => A i ∨ B i) ↔ U.large A ∨ U.large B := by
  constructor
  · intro h
    by_cases a : U.large A
    · exact Or.inl a
    · exact Or.inr (U.up (fun _ e => e.1.resolve_left e.2)
        (U.meet h ((U.neg A).mpr a)))
  · rintro (a | b)
    · exact U.up (fun _ x => Or.inl x) a
    · exact U.up (fun _ x => Or.inr x) b

/-!
## Exercises with solutions

**Exercise 1.1 · Recognition.** Suppose the singleton containing a is large. Show that a belongs to every large set and that the rule is principal at a.

**Hint.** Intersect with the singleton before choosing a point.

**Solution.** The intersection of a large set A with the singleton is large. Its witness is necessarily a, so a belongs to A. Conversely, any set containing a contains the large singleton. This also shows that a nonprincipal ultrafilter can be defined by requiring every singleton to be small.
-/

def atPoint (a : I) : Measure I where
  large A := A a
  full := True.intro
  up := fun h e => h a e
  meet := fun h k => ⟨h, k⟩
  neg := fun _ => Iff.rfl

def Free : Prop := ∀ a : I, ¬ U.large (fun i => i = a)

theorem principalAt {a : I} (ha : U.large (fun i => i = a))
    (A : I → Prop) : U.large A ↔ (atPoint a).large A := by
  constructor
  · intro h
    obtain ⟨i, hi, e⟩ := U.hasPoint (U.meet h ha)
    exact e ▸ hi
  · intro ha'
    exact U.up (fun i (e : i = a) => e.symm ▸ (show A a from ha')) ha

/-!
**Exercise 1.2 · Counterexample.** On a set with two points, show that every ultrafilter is principal. Why does the cofinite example on the natural numbers evade the argument?

**Hint.** Cover the set by two singletons. Then ask how many uses of Proposition 1.3 would be needed for an infinite cover.

**Solution.** The full set is the union of the two singletons, so one must be large. The previous exercise finishes the proof. In a countably infinite cover there is no last application of the binary union law. In fact each singleton is small for the cofinite filter. Its failure to decide parity is a further reason that one cannot apply the ultrafilter argument to it.
-/

theorem twoPoints (W : Measure Bool) : ¬ W.Free := by
  intro free
  have cover : W.large (fun i => i = false ∨ i = true) := by
    apply W.up _ W.full
    intro i _
    cases i <;> simp
  exact ((W.either _ _).mp cover).elim (free false) (free true)

