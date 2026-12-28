import Std

set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true

/-!
# Large Cardinals and Inner Models

## Can the least measurable cardinal move?

Imagine a library in which every object has a description. The library grows by stages. At any stage you can look back at the collection already assembled and describe a subcollection using its members as parameters. At the next stage each such subcollection becomes an object in its own right. At limit times you simply take the union of the earlier shelves. How much of the universe of sets does this procedure reach?

The words “has a description” need care. If a parameter could be the very set we wanted, we would have gained nothing. If formulas could be infinitely long, we could name too many objects at once. The precise construction, using finite formulas and parameters from the previous stage, gives Gödel's constructible universe L.

Now consider a quite different experiment. Choose an infinite set of indices. Make a rule that assigns each subset either zero or one. Give the whole set one and every singleton zero. Demand that the intersection of any sufficiently short list of sets of value one again have value one. For measurability we will also require the two sides of every division into a set and its complement to receive opposite values. The size of the index set is its cardinality. A rule with all these properties, on an uncountable set and with “short” meaning strictly smaller than that set, witnesses measurability of its cardinality.

One question is about definitions, the other about intersections. The link is a map. From a measure we shall build a new universe and a map into it that preserves the truth of every first-order formula. The map moves the measured cardinal upward. If every set were constructible, the new universe would have to be the old one. But a truth-preserving map from a universe to itself must fix anything uniquely described without parameters. Apply this to the least measurable cardinal. The contradiction is Scott's theorem.

## A first calculation

On three points, assign value one to a subset when it contains at least two points. The rule chooses exactly one side of every division into a set and its complement. Yet the pairs consisting of the first two points and the last two points each win, while their intersection loses. A demand about intersections has mathematical content even when there are only three points.

It will take some work to see why a rule about subsets can make an ordinal move. We shall follow one object through the proof. It is the function that returns its input. Its class in a quotient will sit above every old ordinal below the measured cardinal and below the image of that cardinal. When a measure is normal we can say exactly which ordinal this class becomes.

## Working conventions

We reason in Zermelo–Fraenkel set theory with the axiom of choice, abbreviated ZFC. Separation forms a subset by testing a formula on an existing set. Replacement collects the outputs of a definable function on a set. Choice selects one element from each member of a set of nonempty sets. We use induction, functions and elementary logic. We recall the particular set-theoretic tools when they enter. You can read these chapters without a course in forcing. A class is a collection specified by a formula, possibly with parameters. A proper class is one that is too large to be a set. For example, if there were a set of all sets, forming the subset of its members which do not belong to themselves would produce a set belonging to itself exactly when it does not. We use proper classes as shorthand for definitions and arguments about sets, one formula at a time.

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

**Solution.** The full set is the union of the two singletons, so one must be large. The previous exercise finishes the proof. In a countably infinite cover there is no last application of the binary union law. In fact each singleton is small for the cofinite filter. Every cofinite subset contains a tail since its finitely many excluded indices have a common bound. A singleton cannot contain a tail because it would contain two consecutive natural numbers. Its failure to decide parity is a further reason that one cannot apply the ultrafilter argument to it.
-/

theorem twoPoints (W : Measure Bool) : ¬ W.Free := by
  intro free
  have cover : W.large (fun i => i = false ∨ i = true) := by
    apply W.up _ W.full
    intro i _
    cases i <;> simp
  exact ((W.either _ _).mp cover).elim (free false) (free true)


theorem twoPrincipal (W : Measure Bool) :
    ∃ a, ∀ B, W.large B ↔ (atPoint a).large B := by
  classical
  apply Classical.byContradiction
  intro h
  exact twoPoints W (fun a ha => h ⟨a, W.principalAt ha⟩)

theorem noSingletonTail (a : Nat) :
    ¬ ∃ n : Nat, ∀ k, n ≤ k → k = a := by
  rintro ⟨n, h⟩
  have h₀ := h n (Nat.le_refl n)
  have h₁ := h (n+1) (Nat.le_succ n)
  omega

/-!
# 2. How many decisions can coexist?

## Intersections with a specified index set

For each day n, let Aₙ consist of days later than n. Each Aₙ is cofinite. Their intersection is empty, since a day cannot come after itself. Any nonprincipal ultrafilter on the natural numbers contains every Aₙ. Indeed every singleton is small, so a finite intersection of their complements is large. Thus a decision rule can pass every finite test and fail the countable one.

Given a set J, say that U is closed under J-indexed intersections if the following holds. Whenever Aⱼ is large for each j in J, the set of indices belonging to all the Aⱼ is large. This is the meaning of ClosedUnder below. Taking J empty gives the full set. Taking J to be the natural numbers gives countable completeness.

The size of the indexing set is distinct from the size of the sets being intersected. For example, two uncountable sets still make a family of size two. Forgetting which quantity is bounded leads to erroneous arguments about measurable cardinals.
-/

def ClosedUnder (J : Type v) : Prop :=
  ∀ A : J → I → Prop, (∀ j, U.large (A j)) →
    U.large (fun i => ∀ j, A j i)

/-!
**Theorem 2.1 · The color test.** Suppose U is closed under J-indexed intersections. For each function f from I to J exactly one color j has a large fiber, meaning that the set of i with f i equal to j is large.

**Proof.** If no fiber were large, the complement of every fiber would be large. Their intersection would be large, so choose an index i in it. At i use the very color f i. Membership in the intersection says f i differs from itself. Thus a large fiber exists. If the fibers for j and k are large, choose a point of their intersection. At that point f has both values, so j equals k.

Notice that existence needs completeness. Uniqueness uses only binary intersections. Keeping these arguments separate will be useful when the colors are ordinals of different sizes.
-/

theorem oneColor {J : Type v} (closed : U.ClosedUnder J) (f : I → J) :
    ∃ j, U.large (fun i => f i = j) := by
  apply Classical.byContradiction
  intro none
  have avoid (j : J) : U.large (fun i => ¬ f i = j) :=
    (U.neg _).mpr (fun h => none ⟨j, h⟩)
  obtain ⟨i, hi⟩ := U.hasPoint (closed _ avoid)
  exact hi (f i) rfl

theorem uniqueColor {J : Type v} {f : I → J} {j k : J}
    (a : U.large (fun i => f i = j))
    (b : U.large (fun i => f i = k)) : j = k := by
  obtain ⟨_, e, d⟩ := U.hasPoint (U.meet a b)
  exact e.symm.trans d

/-!
## Recovering intersections from colors

Here is a converse worth discovering. Suppose someone lets us ask questions only about partitions, one color per point. Can we infer how U behaves on an overlapping family of sets?

**Theorem 2.2.** If every coloring into a nonempty set J has a large fiber, U is closed under J-indexed intersections.

**Proof.** Given large sets Aⱼ, suppose their common intersection is small. On its large complement every point has at least one failure. Give the point a color naming a set that missed it. Points in the intersection have no failures, so give them an arbitrary default color. The color test produces a large fiber, say for k. Intersect that fiber with the large complement and with Aₖ. A point in the result belongs to Aₖ and has selected k as a failure. This is impossible.

Making the selection at every point invokes choice. Our use of a default color is the only reason we ask that J be nonempty. If J is empty, the intersection law follows from fullness without reference to the color test.
-/

theorem closedOfColors {J : Type v} (defaultColor : J)
    (colors : ∀ f : I → J, ∃ j, U.large (fun i => f i = j)) :
    U.ClosedUnder J := by
  intro A large
  apply Classical.byContradiction
  intro fail
  have pick (i : I) : ∃ j, (¬ ∀ k, A k i) → ¬ A j i := by
    by_cases all : ∀ k, A k i
    · exact ⟨defaultColor, fun e => False.elim (e all)⟩
    · have miss : ∃ k, ¬ A k i := by
        apply Classical.byContradiction
        intro none
        exact all (fun k => Classical.byContradiction (fun e => none ⟨k, e⟩))
      obtain ⟨k, h⟩ := miss
      exact ⟨k, fun _ => h⟩
  obtain ⟨f, hf⟩ := Classical.skolem.mp pick
  obtain ⟨k, hk⟩ := colors f
  obtain ⟨i, e, bad, yes⟩ :=
    U.hasPoint (U.meet hk (U.meet ((U.neg _).mpr fail) (large k)))
  exact hf i bad (e.symm ▸ yes)

/-!
## Counting on a set rather than an ordinal

A function is a rule with exactly one output for each input in its domain. An injection sends distinct inputs to distinct outputs. A surjection reaches every member of its stated target. A bijection is both. A countable set has an injection into the natural numbers, which start at zero here. An uncountable set has no such injection. The power set of a set consists of all its subsets.

A strict linear order compares any two distinct elements in one direction, never relates an element to itself and is transitive. Transitivity here means that an earlier point remains earlier when we move the later one further along. A well-order is a strict linear order in which every nonempty subset has a least element. The integers with their usual order fail this test, while the natural numbers pass it.

An ordinal is a transitive set well ordered by membership. Here transitive means that every member of a member is again a member. Thus the members of an ordinal are exactly its predecessors. For example the first three ordinals are the empty set, the singleton consisting of the empty set, and the pair of those first two ordinals. We write α < β for membership between ordinals. A cardinal is an ordinal that is in bijection with no smaller ordinal. We use the least ordinal in bijection with a set to represent its size.

Why can we compare sizes using ordinals? We use the well-ordering form of choice, which allows a well-order on any set. Replace each point, in order, by the set of the replacements of its predecessors. This identifies the given order with an ordinal. Chapters 6 and 10 give the uniqueness and recursion arguments. Among all ordinals in bijection with our set, take the least, searching only as far as this first example. Ordinals are comparable by inclusion. Indeed two well-orders agree under successive matching of their least unused points until one is exhausted. If the matching stopped with points on both sides, their least unused points would extend it. For ordinals the matched points are equal by induction, since each is the set of all preceding points.

The successor of an ordinal α is formed by adjoining α itself to α. A nonzero ordinal that is not a successor is a limit. The supremum of a set of ordinals is their union, because the union contains each of them as a subset and is contained in any common upper bound. To prove a claim by ordinal induction, prove it at a stage assuming it at every smaller stage. Any counterexample would give a least one by looking no further than the given counterexample. At that least one the induction step rules out failure.

 We say a set J is smaller than I when it injects into I but I does not inject into J. With choice any two sets can be compared this way. Their sizes are equal precisely when they are in bijection. In particular, the absence of an injection from I into J suffices to say that J is smaller in our classical setting.

For an uncountable cardinal κ, a κ-complete ultrafilter is closed under intersections indexed by every set of size strictly below κ. We call κ measurable when there is a nonprincipal κ-complete ultrafilter on κ. The adjective uncountable is part of the definition. On a countably infinite set closure under fewer than countably many intersections would just mean closure under finite intersections.

Here and below Lean uses a record of hypotheses on an actual type I. The comparison Small I J rules out an injection from I to J. The completeness field ranges over small types in the same universe. The field uncountable rules out an injection into the natural numbers. This is a type-level formulation of the combinatorial data. We shall deal with the ordering of ordinals separately.
-/

def Small (I J : Type u) : Prop :=
  ∀ f : I → J, ¬ Function.Injective f

structure MeasurableData (U : Measure I) : Prop where
  uncountable : ∀ f : I → Nat, ¬ Function.Injective f
  free : U.Free
  complete : ∀ J : Type u, Small I J → U.ClosedUnder J

/-!
**Proposition 2.3 · Uniformity.** Under these hypotheses every large set has the full size of I.

**Proof.** First let f map a small set J into I. For every j the complement of the singleton containing f j is large. Intersect these complements. The result is large and misses the entire range of f. If a large set could be listed by f, its intersection with this result would yield an index at once listed and missed. Now take J to be the large set itself, and f its inclusion. Hence the large set cannot have smaller size.

The code uses a subtype to regard the elements satisfying A as a separate type. Its first projection is the original index. Its second projection certifies membership.
-/

theorem avoidsRange {J : Type v} (free : U.Free)
    (closed : U.ClosedUnder J) (f : J → I) :
    U.large (fun i => ∀ j, i ≠ f j) :=
  closed _ (fun j => (U.neg _).mpr (free (f j)))

theorem uniform (h : U.MeasurableData) {A : I → Prop} (a : U.large A) :
    ¬ Small I (Subtype A) := by
  intro sm
  have avoid := U.avoidsRange h.free (h.complete _ sm)
    (fun j : Subtype A => j.val)
  obtain ⟨i, hi, miss⟩ := U.hasPoint (U.meet a avoid)
  exact miss ⟨i, hi⟩ rfl

/-!
## Exercises with solutions

**Exercise 2.1 · The strict inequality.** Show that no free ultrafilter on I can be closed under I-indexed intersections.

**Hint.** Give each point its own color.

**Solution.** The identity map has singleton fibers. The color test would make one large. This explains why replacing “fewer than κ” by “at most κ” would make the definition impossible to satisfy.
-/

theorem strictBound (free : U.Free) : ¬ U.ClosedUnder I := by
  intro closed
  obtain ⟨i, hi⟩ := U.oneColor closed (fun i => i)
  exact free i hi

/-!
**Exercise 2.2 · Changing the labels.** Suppose every J-indexed intersection of large sets is large. Show that the same holds for a type K that is the image of J under a surjection e.

**Hint.** Repeat some entries of a K-indexed family.

**Solution.** At j place the set originally indexed by e j. A point in all the repeated sets is in every original set because each k occurs at some e j. Use upward closure. Even an index repeated infinitely often makes only one demand.
-/

theorem relabel {J : Type v} {K : Type u} (closed : U.ClosedUnder J)
    (e : J → K) (onto : ∀ k, ∃ j, e j = k) : U.ClosedUnder K := by
  intro A large
  have h := closed (fun j => A (e j)) (fun j => large (e j))
  refine U.up ?_ h
  intro i all k
  obtain ⟨j, rfl⟩ := onto k
  exact all j


/-!
# 3. The two obstructions to measurability

## A small union cannot cover the index set

Think of a floor tiled with rectangles. A countable supply of finite tiles might cover a countable floor. Can a short list of pieces, each smaller than κ, cover a measurable κ? The answer would be immediate if the pieces all had a fixed small bound and we knew how cardinal multiplication behaved. The interesting case is when their sizes keep rising toward κ.

A subset of an infinite cardinal κ is unbounded in κ if for every α below κ it contains an element greater than α. The least size of such a subset is the cofinality of κ. We call κ regular if this least size is κ. For comparison, take a sequence indexed by the natural numbers of strictly increasing infinite cardinals and form its supremum. This supremum is a cardinal. A bijection to any smaller ordinal would inject some term larger than that ordinal into it, contradicting the size of the term. The sequence is countable and unbounded in that supremum. The supremum is singular, meaning its cofinality is smaller than itself.

**Theorem 3.1.** A measurable cardinal is regular.

**Proof.** A family of fewer than κ small sets cannot cover κ. Each member is small in the sense of the measure by uniformity. Each complement is therefore large. By completeness these complements have a common point, which lies outside the proposed cover. Now suppose a set C of size less than κ were unbounded. For each β in C take the initial segment of all α below β. It has size less than κ because κ is a cardinal. These segments cover κ, a contradiction.

The formal result proves the covering obstruction and then states the cofinality argument for any relation whose proper initial segments are small. The ordinal interpretation tells us why that hypothesis is valid.
-/

theorem missesUnion {J : Type v} (closed : U.ClosedUnder J)
    (A : J → I → Prop) (small : ∀ j, ¬ U.large (A j)) :
    ∃ i, ∀ j, ¬ A j i := by
  apply U.hasPoint
  exact closed _ (fun j => (U.neg _).mpr (small j))

theorem noSmallCover (h : U.MeasurableData) {J : Type u}
    (size : Small I J) (A : J → I → Prop)
    (pieces : ∀ j, Small I (Subtype (A j))) :
    ∃ i, ∀ j, ¬ A j i :=
  U.missesUnion (h.complete J size) A
    (fun j big => U.uniform h big (pieces j))

theorem regularity (h : U.MeasurableData) (r : I → I → Prop)
    (segments : ∀ b, Small I (Subtype (fun a => r a b)))
    {J : Type u} (size : Small I J) (f : J → I) :
    ¬ (∀ a, ∃ j, r a (f j)) := by
  intro cofinal
  obtain ⟨a, avoid⟩ := U.noSmallCover h size
    (fun j x => r x (f j)) (fun j => segments (f j))
  obtain ⟨j, hj⟩ := cofinal a
  exact avoid j hj

/-!
## The columns of a binary table

Here is a second obstruction with a different flavor. Choose a small set J and try to assign every index in I a distinct subset of J. Draw a row for each index i and a column for each j. Put a dot in position i,j if the subset assigned to i contains j. Distinctness says that any two rows differ in at least one column.

Inspect one column. Either the dotted rows form a large set or the blank rows do. Mark the winning answer at the top of the column. Now apply completeness across columns. A large set of rows agrees with the entire marked pattern. When the rule is free that set must contain two distinct rows. Our table cannot have distinct rows after all.

**Proposition 3.2 · Simultaneous decisions.** For any table of propositions whose columns are indexed by J, closure under J-indexed intersections gives a large set of identical rows.

**Proof.** Let the proposed pattern at j be the statement that column j is large. If it is large, every row with a dot there agrees with the pattern at j. If it is small, every row without a dot agrees with it. Both sets of agreeing rows are large in their respective cases. Intersect them over j.

The listing expresses agreement using an equivalence for each entry. A row is a function returning propositions. To turn pointwise agreement into equality of rows we shall use propositional extensionality, which identifies equivalent propositions, and function extensionality, which identifies functions agreeing at every input.
-/

theorem columnPattern {J : Type v} (closed : U.ClosedUnder J)
    (table : I → J → Prop) :
    U.large (fun i => ∀ j, table i j ↔ U.large (fun k => table k j)) := by
  apply closed
  intro j
  by_cases h : U.large (fun i => table i j)
  · exact U.up (fun _ e => ⟨fun _ => h, fun _ => e⟩) h
  · exact U.up (fun _ e => ⟨fun a => False.elim (e a),
      fun b => False.elim (h b)⟩) ((U.neg _).mpr h)

/-!
**Theorem 3.3 · Strong limit.** If κ is measurable and λ is a smaller cardinal, then the power set of λ has size less than κ.

**Proof.** If its size were at least κ there would be an injection from κ into that power set. Use this map for the table just described. Pick a row a in the large set of rows matching the winning pattern. Every other row there agrees with a in every column. Injectivity makes all these indices equal to a. Upward closure makes the singleton of a large, contradicting freeness. The comparison of sizes used in the first sentence uses choice.

An uncountable regular strong limit cardinal is called strongly inaccessible. Theorems 3.1 and 3.3 therefore prove that every measurable cardinal is strongly inaccessible. We have deduced a restriction on where a measure could live without constructing any such measure.
-/

theorem noEncoding {J : Type v} (free : U.Free)
    (closed : U.ClosedUnder J) (f : I → J → Prop) :
    ¬ Function.Injective f := by
  intro injective
  have good := U.columnPattern closed f
  obtain ⟨a, ha⟩ := U.hasPoint good
  apply free a
  refine U.up ?_ good
  intro i hi
  apply injective
  funext j
  exact propext ((hi j).trans (ha j).symm)

theorem strongLimit (h : U.MeasurableData) {J : Type u}
    (size : Small I J) : Small I (J → Prop) :=
  fun f => U.noEncoding h.free (h.complete J size) f

/-!
## Exercises with solutions

**Exercise 3.1 · Boundary case.** Locate the failed step in the table proof if the number of columns is κ. Give an explicit table with κ distinct rows.

**Hint.** Put one dot in each row.

**Solution.** Use the table whose entry is true exactly when the row and column labels agree. The row at i has its only dot at i, so distinct rows disagree. For a free measure the winning pattern is blank in every column. No row matches that pattern. We have asked for an intersection of κ large sets. Exercise 2.1 explains the failure.
-/

theorem diagonalCoding : Function.Injective (fun i : I => fun j => i = j) := by
  intro i k e
  have h : (i = k) = (k = k) := congrFun e k
  exact Eq.mpr h rfl

theorem noMatchingRow (free : U.Free) (i : I) :
    ¬ ∀ j, (i = j ↔ U.large (fun x => x = j)) :=
  fun all => free i ((all i).mp rfl)

/-!
**Exercise 3.2 · Refinement.** Given a cover of I by a J-indexed family, prove that one member is large whenever U is closed under J-indexed intersections. Overlaps are allowed. Explain why the large member need not be unique.

**Hint.** Look again at the point outside a union.

**Solution.** If all members were small, the proof of Theorem 3.1 would give a point missed by the cover. Uniqueness used disjointness of fibers in Theorem 2.1. For two copies of I both members are large. More generally two large members may share a large intersection.
-/

theorem largeMember {J : Type v} (closed : U.ClosedUnder J)
    (A : J → I → Prop) (cover : ∀ i, ∃ j, A j i) :
    ∃ j, U.large (A j) := by
  apply Classical.byContradiction
  intro none
  obtain ⟨i, miss⟩ := U.missesUnion closed A (fun j h => none ⟨j, h⟩)
  obtain ⟨j, hit⟩ := cover i
  exact miss j hit


/-!
# 4. One constraint for each earlier stage

## A diagonal intersection

Let κ carry a free κ-complete ultrafilter. For each ξ below κ the set of α greater than ξ is large. Its complement is an initial segment of size below κ. Taking the ordinary intersection of all these tails would leave nothing. What if, at α, we insist only on the conditions named before α?

For a sequence of sets Aξ define its diagonal intersection to consist of the α such that α belongs to Aξ for every ξ less than α. For the sequence of tails just considered the diagonal intersection is the entire cardinal. Every α is greater than each earlier ξ. At zero the requirement is empty.

A measure on κ is normal if the diagonal intersection of every κ-sequence of large sets is large. This property goes beyond the given rule for short intersections. We shall see a second description that is often easier to use. To avoid concealing the order in the notation, the formalization takes a relation r as a separate argument. Think of r ξ α as “ξ comes before α.”
-/

def Diagonal (r : I → I → Prop) : Prop :=
  ∀ A : I → I → Prop, (∀ j, U.large (A j)) →
    U.large (fun i => ∀ j, r j i → A j i)

def Pressing (r : I → I → Prop) : Prop :=
  ∀ f : I → I, U.large (fun i => r (f i) i) →
    ∃ j, U.large (fun i => f i = j)

/-!
## A function that points backward

A function f is regressive on S when f α is smaller than α for every α in S. In particular zero cannot lie in S. One may specify f arbitrarily outside S. The pressing down property of a measure says that a function regressive on a large set is constant on some large set.

**Theorem 4.1.** Diagonal closure implies pressing down.

**Proof.** Suppose f is regressive on a large set and that no fiber of f is large. For each ξ let Aξ be the complement of its fiber. Take the diagonal intersection of the Aξ and intersect it with the set of regressivity. Pick α there. By regressivity, ξ equal to f α is an earlier index. The diagonal condition therefore requires α to avoid the fiber of f α. It belongs to precisely that fiber.

This proof works for any relation. We have only used the fact that a value to be tested is among the labels being inspected.
-/

theorem pressOfDiagonal {r : I → I → Prop} (diag : U.Diagonal r) :
    U.Pressing r := by
  intro f reg
  apply Classical.byContradiction
  intro none
  have outside (j : I) : U.large (fun i => f i ≠ j) :=
    (U.neg _).mpr (fun h => none ⟨j, h⟩)
  obtain ⟨i, hi, avoid⟩ := U.hasPoint (U.meet reg (diag _ outside))
  exact avoid (f i) hi rfl

/-!
**Theorem 4.2.** Pressing down implies diagonal closure.

**Proof.** Suppose a sequence of large sets has a small diagonal intersection. Its complement B is large. For each α in B choose an earlier ξ for which α is missing from Aξ. Send α to that ξ. Off B send α to itself. This gives a function regressive on B. Pressing down yields a large fiber with some fixed value ξ. A point of that fiber which also lies in B must miss Aξ. But the fiber, B and Aξ have large intersection, a contradiction.

The proof uses choice for the selection of a failed test. On actual ordinals we could simply take the least failure. Stating the result for arbitrary relations lets us see which feature of the selection is essential.
-/

theorem diagonalOfPress {r : I → I → Prop} (press : U.Pressing r) :
    U.Diagonal r := by
  intro A big
  apply Classical.byContradiction
  intro bad
  let B := fun i => ¬ ∀ j, r j i → A j i
  have b : U.large B := (U.neg _).mpr bad
  have select (i : I) : ∃ j, B i → r j i ∧ ¬ A j i := by
    by_cases bi : B i
    · have fail : ∃ j, r j i ∧ ¬ A j i := by
        apply Classical.byContradiction
        intro none
        exact bi (fun j e => Classical.byContradiction
          (fun n => none ⟨j, e, n⟩))
      obtain ⟨j, h⟩ := fail
      exact ⟨j, fun _ => h⟩
    · exact ⟨i, fun e => False.elim (bi e)⟩
  obtain ⟨f, hf⟩ := Classical.skolem.mp select
  have reg : U.large (fun i => r (f i) i) :=
    U.up (fun i hi => (hf i hi).1) b
  obtain ⟨j, fiber⟩ := press f reg
  obtain ⟨i, bi, e, inside⟩ :=
    U.hasPoint (U.meet b (U.meet fiber (big j)))
  exact (hf i bi).2 (e.symm ▸ inside)

/-!
## Choosing a color for every pair

Color the two-element subsets of κ red and blue. A homogeneous set is one on which all pairs have the same color. For an ordinary infinite sequence, finding even an infinite homogeneous subsequence is an interesting problem. A normal measure produces a homogeneous set belonging to the measure.

**Theorem 4.3.** Let U be normal. Color each increasing pair with one of two colors. There is a large homogeneous set.

**Proof.** Extend the coloring to the whole square however you like. Write red as true. For each row α, let p α say that red is large along that row. Let Aα consist of the column labels whose color in row α agrees with p α. If p α holds this is the red set. Otherwise it is the blue set. In either case Aα is large.

Next let b be the truth value of the statement that the set of rows favoring red is large. The set of rows whose preference agrees with b is large. Intersect that set with the diagonal intersection of the Aα. Call the result H. If α and β are in H with α below β, the diagonal condition at β tells us the color of their pair agrees with the preference of α. The other condition at α tells us that preference agrees with b. This proves homogeneity.

Notice the order of the two tests. A row's preference is read at the earlier member. The later member has promised to respect the choices of all earlier rows. No demand on the diagonal entries of the square enters the conclusion.
-/

theorem agreesWithVote (P : I → Prop) :
    U.large (fun i => P i ↔ U.large P) := by
  by_cases h : U.large P
  · exact U.up (fun _ e => ⟨fun _ => h, fun _ => e⟩) h
  · exact U.up (fun _ e => ⟨fun a => False.elim (e a),
      fun b => False.elim (h b)⟩) ((U.neg P).mpr h)

theorem homogeneousPairs {r : I → I → Prop} (diag : U.Diagonal r)
    (red : I → I → Prop) :
    ∃ H : I → Prop, U.large H ∧
      ∃ b : Prop, ∀ i j, H i → H j → r i j → (red i j ↔ b) := by
  let p := fun i => U.large (red i)
  let D := fun j => ∀ i, r i j → (red i j ↔ p i)
  have d : U.large D := diag _ (fun i => U.agreesWithVote (red i))
  refine ⟨_, U.meet (U.agreesWithVote p) d, U.large p, ?_⟩
  intro i j hi hj before
  exact (hj.2 i before).trans hi.1

/-!
## Exercises with solutions

**Exercise 4.1 · Reading a hypothesis.** Suppose r is irreflexive, meaning r i i never holds. Use the complements of the singletons as your family. Compute the diagonal intersection and compare it with the ordinary intersection.

**Hint.** A test indexed by i would reject i. Does the diagonal rule at i ever inspect that test?

**Solution.** Every i passes all the earlier tests because an earlier j cannot equal i. The ordinary intersection contains no point, since at i it inspects the test indexed by i. This computation is independent of whether we have a measure.
-/

theorem earlierOnly (r : I → I → Prop) (irr : ∀ i, ¬ r i i) (i : I) :
    (∀ j, r j i → i ≠ j) ∧ ¬ (∀ j, i ≠ j) := by
  constructor
  · intro j h e
    subst j
    exact irr i h
  · exact fun h => h i rfl

/-!
**Exercise 4.2 · More than two colors.** Replace red and blue by a set J of colors. Suppose U is closed under J-indexed intersections. Prove the same conclusion.

**Hint.** Choose a preferred color for each row by Theorem 2.1 and then apply that theorem once more to the preferences.

**Solution.** For each row i choose c i with large fiber in that row. Apply diagonal closure to those fibers. Choose b such that c equals b on a large set. Intersect the latter set with the diagonal intersection. At a pair i before j in the result, the row entry at j equals c i, and c i equals b. In the measurable cardinal setting the resulting set has size κ by uniformity.
-/

theorem manyColors {r : I → I → Prop} (diag : U.Diagonal r)
    {J : Type v} (closed : U.ClosedUnder J) (paint : I → I → J) :
    ∃ H : I → Prop, U.large H ∧
      ∃ b, ∀ i j, H i → H j → r i j → paint i j = b := by
  obtain ⟨c, hc⟩ := Classical.skolem.mp
    (fun i => U.oneColor closed (paint i))
  obtain ⟨b, hb⟩ := U.oneColor closed c
  have d := diag (fun i j => paint i j = c i) hc
  refine ⟨_, U.meet hb d, b, ?_⟩
  intro i j hi hj e
  exact (hj.2 i e).trans hi.1


/-!
# 5. Building an ultrapower

## When two functions name the same point

The color test says that a function from the index set to a small set is constant on a large set. Now we shall interpret this as a statement about a new structure. In this structure, two descriptions of a point need only agree on a large set.

Let M be a nonempty set equipped with a binary relation E. We have two examples in mind. The first is the natural numbers with their usual strict order. The second is a set with the membership relation restricted to it. For the moment E could even be the arrow relation of a directed graph.

Our raw material consists of functions from I to M. Call f and g equivalent if their agreement set is large. Reflexivity follows from fullness and symmetry from symmetry of equality. For transitivity, intersect the agreement set for f and g with that for g and h. At every point of the intersection, f and h agree. Upward closure finishes the proof.

The equivalence class of f is written ⟦f⟧. The quotient, the set of these classes, is the underlying set of the ultrapower. The Lean type Setoid stores an equivalence relation and its three laws. Quotient forms its classes. We call the map sending a representative to its class pack.
-/

variable {M : Type v}

def agreement (M : Type v) : Setoid (I → M) where
  r f g := U.large (fun i => f i = g i)
  iseqv := {
    refl := fun _ => U.up (fun _ _ => rfl) U.full
    symm := fun h => U.up (fun _ e => Eq.symm e) h
    trans := fun h k =>
      U.up (fun _ e => Eq.trans e.1 e.2) (U.meet h k) }

abbrev Power (M : Type v) := Quotient (U.agreement M)

def pack (f : I → M) : U.Power M :=
  Quotient.mk (U.agreement M) f

theorem samePoint (f g : I → M) :
    U.pack f = U.pack g ↔ U.large (fun i => f i = g i) :=
  ⟨Quotient.exact,
   fun h => Quotient.sound (s := U.agreement M) (a := f) (b := g) h⟩

/-!
## A relation on classes

Define E in the new structure by declaring ⟦f⟧ related to ⟦g⟧ if E holds of f i and g i on a large set of indices. Before doing anything else with this definition, try to break it. Could a different representative of the very same point reverse the answer?

**Proposition 5.1.** The proposed relation is well defined.

**Proof.** Replace f by an equivalent f′ and g by an equivalent g′. On the intersection of the two large agreement sets we have both equalities simultaneously. Hence the two relation tests agree there. Proposition 1.2 transfers largeness from either test to the other. The operation Quotient.lift₂ asks for exactly this independence from both representatives. Propositional extensionality converts agreement in truth value to the equality expected by the operation.
-/

def liftRel (E : M → M → Prop) : U.Power M → U.Power M → Prop :=
  Quotient.lift₂ (fun f g => U.large (fun i => E (f i) (g i))) (by
    intro f g a b h k
    have left : U.large (fun i => f i = a i) := h
    have right : U.large (fun i => g i = b i) := k
    apply propext
    apply U.replaceOn (U.meet left right)
    intro i e
    rw [e.1, e.2])

theorem relationTest (E : M → M → Prop) (f g : I → M) :
    U.liftRel E (U.pack f) (U.pack g) ↔ U.large (fun i => E (f i) (g i)) :=
  Iff.rfl

/-!
## The old structure inside the new one

Send x in M to the class of the function with constant value x. We denote this map by j and call it the diagonal map. This use of the word diagonal refers to constant tuples in a product. It is distinct from the intersection operation of Chapter 4.

**Proposition 5.2.** The map j is injective and preserves and reflects E.

**Proof.** Two constant functions agree at a coordinate precisely when their values agree. A constant truth test is large precisely when it is true. Apply this observation once to equality and once to E. The same calculation will soon apply to every formula, including formulas with quantifiers.
-/

def diag (x : M) : U.Power M := U.pack (fun _ => x)

theorem diagInjective : Function.Injective (U.diag (M := M)) := by
  intro x y h
  exact (U.constant (x = y)).mp ((U.samePoint _ _).mp h)

theorem diagRelation (E : M → M → Prop) (x y : M) :
    U.liftRel E (U.diag x) (U.diag y) ↔ E x y :=
  U.constant (E x y)

/-!
**Proposition 5.3.** If U is closed under M-indexed intersections, every point in the ultrapower is in the range of j.

**Proof.** Choose a representative f for the point. The color test, with M as the set of colors, makes f equal to some constant on a large set. The two functions represent the same point. This is the only place where the size of M enters.

One can reason about an arbitrary class by proving a statement for all representatives. This is quotient induction. Unlike defining a new function from classes, proving a proposition already stated about classes does not require a second proof of independence from representatives.
-/

theorem representative (z : U.Power M) : ∃ f, U.pack f = z :=
  Quotient.inductionOn z (fun f => ⟨f, rfl⟩)

theorem noNewPoints (closed : U.ClosedUnder M) (z : U.Power M) :
    ∃ x, U.diag x = z := by
  obtain ⟨f, rfl⟩ := U.representative z
  obtain ⟨x, hx⟩ := U.oneColor closed f
  exact ⟨x, ((U.samePoint f (fun _ => x)).mpr hx).symm⟩

/-!
## Exercises with solutions

**Exercise 5.1 · Evaluation.** Compute the ultrapower when the rule is principal at a. Identify a canonical representative of each class.

**Hint.** Look only at the value of the function at a.

**Solution.** A function f agrees with the constant function of value f a at a, which is all the rule requires. Thus every point is diagonal, regardless of the size of M. Injectivity shows that the constant value is unique. Under this identification the relation is the original relation by Proposition 5.2.
-/

theorem atPointEvaluation (a : I) (f : I → M) :
    (atPoint a).pack f = (atPoint a).diag (f a) :=
  ((atPoint a).samePoint f (fun _ => f a)).mpr rfl

theorem principalRepresentative (a : I) (z : (atPoint a).Power M) :
    ∃ b, z = (atPoint a).diag b ∧ ∀ c, z = (atPoint a).diag c → c = b := by
  obtain ⟨f, rfl⟩ := (atPoint a).representative z
  have h := atPointEvaluation a f
  exact ⟨f a, h, fun _ e => (atPoint a).diagInjective (e.symm.trans h)⟩

/-!
**Exercise 5.2 · A genuinely new point.** Set M equal to I and suppose U is free. Exhibit a point outside the range of j. If all strict upper tails of an order on I are large, where does your point lie relative to the diagonal points?

**Hint.** A function with no repeated values has small fibers.

**Solution.** Use the identity function. Equality of its class with j a would make the singleton of a large. For a strict comparison between j a and the identity class, the coordinate test asks precisely whether i lies above a. That is the upper tail at a. In the measurable cardinal example every such tail is large. We are seeing an order with a point above all the original points.
-/

theorem identityIsNew (free : U.Free) (a : I) :
    U.pack (fun i => i) ≠ U.diag a := by
  intro h
  exact free a ((U.samePoint _ _).mp h)

theorem aboveConstants (r : I → I → Prop)
    (tails : ∀ a, U.large (fun i => r a i)) (a : I) :
    U.liftRel r (U.diag a) (U.pack (fun i => i)) :=
  tails a

/-!
# 6. What normality means inside the quotient

## The first new ordinal

The last exercise leaves an ambiguity. We have found a point above the old order. There could be other new points between it and the old order. The question is whether every point strictly below the identity class is already diagonal.

Let κ be measurable. In the ultrapower of the order on κ, a class ⟦f⟧ lies below the identity class exactly when f is regressive on a large set. That one translation gives a useful characterization of normality.

**Theorem 6.1.** The diagonal intersection law holds exactly when every predecessor of the identity class is a constant class.

**Proof.** Suppose the law holds. Represent a predecessor by f. By the meaning of the lifted order, f points backward on a large set. Theorem 4.1 makes f equal to a constant on a large set, so its class is diagonal. Conversely suppose all predecessors are diagonal. Whenever f is regressive on a large set, its class is a predecessor. Write that class as the class of a constant. Equality of the classes says that the fiber of that value is large. This proves pressing down. Theorem 4.2 recovers the diagonal intersection law.

The computation is valid for any relation. Calling the result the first new ordinal uses the additional facts that the relation is an ordinal order, that every tail is large, and that the ultrapower is well founded. We will prove the relevant well-foundedness assertion in the next chapter.
-/

theorem firstNew (r : I → I → Prop) :
    U.Diagonal r ↔
      ∀ z : U.Power I, U.liftRel r z (U.pack (fun i => i)) →
        ∃ a, z = U.diag a := by
  constructor
  · intro d z less
    obtain ⟨f, rfl⟩ := U.representative z
    obtain ⟨a, h⟩ := U.pressOfDiagonal d f less
    exact ⟨a, (U.samePoint _ _).mpr h⟩
  · intro initial
    apply U.diagonalOfPress
    intro f reg
    obtain ⟨a, e⟩ := initial (U.pack f) reg
    exact ⟨a, (U.samePoint _ _).mp e⟩

/-!
## Recovering the original order

Recall the well-orders of Chapter 2. Two orders are isomorphic when a bijection preserves and reflects the comparison of points. The order type of a well-order is the unique ordinal isomorphic to it. To see the uniqueness, an isomorphism between two ordinals has to send zero to zero, and each later point to the set of images of its predecessors. Induction therefore makes it the identity wherever it is defined. Existence follows by that same recursive assignment of a set to each point of the well-order.

**Corollary 6.2.** For a normal measure on κ, the predecessors of the identity class in the ultrapower of κ have order type κ.

**Proof.** Map each α below κ to the constant class j α. All these classes are predecessors by the upper tail calculation. They are distinct, and their comparisons agree with the original order. They exhaust the predecessors by Theorem 6.1. Thus our map is an order isomorphism onto that initial segment.

The record used by the formal proof spells out precisely these four properties. It also applies to a relation without a global well-order, in which case it describes an isomorphism of relational structures below the indicated point.
-/

structure SegmentCopy {A : Type u} {B : Type v} (r : A → A → Prop)
    (s : B → B → Prop) (t : B) (j : A → B) : Prop where
  injective : Function.Injective j
  compare : ∀ a b, s (j a) (j b) ↔ r a b
  below : ∀ a, s (j a) t
  exhaust : ∀ z, s z t → ∃ a, z = j a

theorem segmentAtIdentity (r : I → I → Prop) (d : U.Diagonal r)
    (tails : ∀ a, U.large (fun i => r a i)) :
    SegmentCopy r (U.liftRel r) (U.pack (fun i => i)) U.diag :=
  ⟨U.diagInjective, U.diagRelation r, U.aboveConstants r tails,
    (U.firstNew r).mp d⟩

/-!
## Exercises with solutions

**Exercise 6.1 · An exact obstruction.** Suppose a function points backward on a large set and has no large fiber. Identify a point that prevents the conclusion of Corollary 6.2 for the specified diagonal map.

**Hint.** Test membership in the predecessor set and in the range separately.

**Solution.** The class of the given function is a predecessor by the first assumption. If it were diagonal at a, the fiber of a would be large, contradicting the second assumption. Even if some other isomorphism were proposed, the diagonal map itself would miss this point.
-/

theorem missedPredecessor (r : I → I → Prop) (f : I → I)
    (reg : U.large (fun i => r (f i) i))
    (small : ∀ a, ¬ U.large (fun i => f i = a)) :
    U.liftRel r (U.pack f) (U.pack (fun i => i)) ∧
      ∀ a, U.pack f ≠ U.diag a :=
  ⟨reg, fun a e => small a ((U.samePoint _ _).mp e)⟩

/-!
**Exercise 6.2 · Missing hypothesis.** Does the diagonal intersection law alone guarantee that the identity class is a new point?

**Hint.** Reconsider a principal measure.

**Solution.** For a rule principal at a, every large set contains a. The diagonal intersection of large sets therefore contains a, since all required tests at a pass. But the identity represents the same point as the constant function at a. In a strict order the upper tail at a is small for this rule. The hypothesis about tails in Corollary 6.2 is doing real work.
-/

theorem principalDiagonal (a : I) (r : I → I → Prop) :
    (atPoint a).Diagonal r ∧
      (atPoint a).pack (fun i => i) = (atPoint a).diag a := by
  constructor
  · intro A all j _
    exact all j
  · exact atPointEvaluation a (fun i => i)


theorem principalTail (a : I) (r : I → I → Prop) (irr : ∀ i, ¬ r i i) :
    ¬ (atPoint a).large (r a) := irr a

/-!
# 7. Detecting a descending staircase

## Why countable completeness matters

For every n a descending list of n natural numbers exists. There is no infinite descending sequence. The distinction becomes delicate after taking a quotient. We can ask each coordinate to descend just one more step, permitting different coordinates to fail at different times.

Here is a concrete illustration. Let the indices be the natural numbers and suppose U is free. For each n let fₙ at i be i minus n, stopping at zero. For every n the inequality fₙ₊₁ < fₙ holds on the cofinite set of indices greater than n. Thus in the ultrapower the classes form an infinite descent. At any particular coordinate the descent is finite. The failing coordinates are allowed to depend on n.

Say that a relation has no descent if there is no sequence x₀, x₁, … with xₙ₊₁ related to xₙ for every n. A relation is well founded when every nonempty subset has a minimal element. A descent rules this out by taking its range. Conversely, from a nonempty subset without a minimal element choose a starting point and then, at each step, a strictly earlier point in that subset. The needed dependent choices are available in ZFC.

**Theorem 7.1.** If U is countably complete and E has no descent, the lifted relation has no descent.

**Proof.** Suppose a sequence of classes descends. Choose representatives fₙ simultaneously. For each n the coordinate relation between fₙ₊₁ and fₙ holds on a large set. Countable completeness gives a large intersection of these sets. At one point of this intersection the representatives form an infinite descent in E. This contradicts the hypothesis.

The proof selects representatives first. Only then are the countably many sets whose intersection is needed available.
-/

def NoDescent {A : Type v} (r : A → A → Prop) :=
  ∀ f : Nat → A, (∀ n, r (f (n+1)) (f n)) → False

theorem descentTransfer (countable : U.ClosedUnder Nat)
    {E : M → M → Prop} (ground : NoDescent E) :
    NoDescent (U.liftRel E) := by
  intro z steps
  obtain ⟨f, hf⟩ := Classical.skolem.mp (fun n => U.representative (z n))
  have valid (n : Nat) : U.large (fun i => E (f (n+1) i) (f n i)) := by
    apply (U.relationTest E _ _).mp
    rw [hf, hf]
    exact steps n
  obtain ⟨i, all⟩ := U.hasPoint (countable _ valid)
  exact ground (fun n => f n i) all

/-!
## From failed completeness to unbounded numbers

What is the weakest test for this transfer? It turns out to suffice to test a single relation, the usual order on the natural numbers.

**Lemma 7.2.** If countable completeness fails, there is a function h from I to the natural numbers such that for every n the indices where h exceeds n form a large set.

**Proof.** There is a sequence of large sets whose intersection is small. On the large complement of that intersection let h i be the first test failed at i. Elsewhere assign zero. Fix n. The first n plus one tests all pass on a large set by finite intersection. Intersect also with the large set of eventual failures. At the remaining indices the first failure occurs after n. This proves the lemma.

Here is a useful variation that shortens the formal proof. We do not need the first failure. Any chosen failure must occur after n on the same intersection. Better still, the color test from Chapter 2 supplies a function with no large fiber. Otherwise Theorem 2.2 would give countable completeness. Intersect the complements of its first n plus one fibers to obtain the required bound.
-/

theorem escapeFinite (h : I → Nat)
    (small : ∀ m, ¬ U.large (fun i => h i = m)) (n : Nat) :
    U.large (fun i => n < h i) := by
  induction n with
  | zero =>
    refine U.up ?_ ((U.neg _).mpr (small 0))
    intro i e
    exact Nat.pos_of_ne_zero e
  | succ n ih =>
    refine U.up ?_ (U.meet ih ((U.neg _).mpr (small (n+1))))
    intro i e
    have a := e.1
    have b := e.2
    omega

theorem escapes (failure : ¬ U.ClosedUnder Nat) :
    ∃ h : I → Nat, ∀ n, U.large (fun i => n < h i) := by
  apply Classical.byContradiction
  intro none
  apply failure
  apply U.closedOfColors 0
  intro h
  apply Classical.byContradiction
  intro noColor
  exact none ⟨h, U.escapeFinite h (fun m big => noColor ⟨m, big⟩)⟩

/-!
## The converse

**Theorem 7.3.** Countable completeness of U is equivalent to the absence of an infinite descent in the ultrapower of the ordinary natural number order.

**Proof.** First verify absence of descent in the ordinary order. If n steps of a proposed descent have been taken, its initial value must be at least its current value plus n. This follows by induction since each step drops by at least one. Take n one more than the initial value. This contradiction proves the ground assertion. Apply Theorem 7.1.

For the reverse implication take h as in Lemma 7.2 whenever completeness fails. At time n use the class of the function i sent to h i minus n with subtraction truncated at zero. It strictly decreases on the large set where h i exceeds n. These classes form an infinite descent. This is the opening example with a variable starting height.

The Lean tactic omega handles the elementary inequalities with natural numbers. It cannot supply the large sets. Those come from the mathematical argument.
-/

theorem naturalsDescendFinitely : NoDescent (fun a b : Nat => a < b) := by
  intro f step
  have bound (n : Nat) : f n + n ≤ f 0 := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      have d := step n
      omega
  have impossible := bound (f 0 + 1)
  omega

theorem countableCriterion :
    U.ClosedUnder Nat ↔ NoDescent (U.liftRel (fun a b : Nat => a < b)) := by
  constructor
  · exact fun h => U.descentTransfer h naturalsDescendFinitely
  · intro noChain
    apply Classical.byContradiction
    intro failure
    obtain ⟨h, big⟩ := U.escapes failure
    apply noChain (fun n => U.pack (fun i => h i - n))
    intro n
    apply (U.relationTest _ _ _).mpr
    refine U.up ?_ (big n)
    intro i larger
    change h i - (n + 1) < h i - n
    omega

/-!
## Exercise with solution

**Exercise 7.1 · Three equivalent tests.** Show that the diagonal map on the natural numbers is onto exactly when U is countably complete. Explain why this result is stronger than the claim that constants remain distinct.

**Hint.** Read a preimage of a class as a color.

**Solution.** Completeness gives the result by Proposition 5.3. Conversely for any function h into the natural numbers there is a constant representing its class. Thus h has a large fiber. Recover completeness by Theorem 2.2. Constants remain distinct for every ultrafilter, even when the ultrapower has elements above every constant and supports an infinite descent. Surjectivity detects those extra elements.
-/

theorem noExtraNaturals :
    U.ClosedUnder Nat ↔ ∀ z : U.Power Nat, ∃ n, U.diag n = z := by
  constructor
  · exact fun h => U.noNewPoints h
  · intro onto
    apply U.closedOfColors 0
    intro f
    obtain ⟨n, eq⟩ := onto (U.pack f)
    exact ⟨n, (U.samePoint _ _).mp eq.symm⟩

end Measure


/-!
# 8. Passing a formula through a quotient

## A test with a hidden witness

Knowing that a map preserves and reflects membership can be quite weak. Include the one-element domain containing just the empty set into the two-element domain containing the empty set and its singleton. The old object's membership facts about itself do not change. But “I belong to something” becomes true for the empty set. A quantifier can look beyond the image.

To say a map is elementary is to rule out that phenomenon for every first-order formula with parameters from the source. We shall prove that the diagonal map of an ultrapower is elementary. The theorem of Łoś gives more. It tells us the truth value of a formula even at points outside the diagonal image.

## A language with a single relation

We need equality and one binary relation. Write x E y for the latter. In a membership structure it means x belongs to y. Our variables occupy numbered slots. If n slots are available, Fin n is the type of numbers from zero up to but excluding n. A formula in context n is built from equalities and relation tests on those slots by negation, conjunction and existential quantification. Other familiar connectives can be expressed with these. For example “for all x, P” abbreviates “there does not exist x for which P fails.”

The body of an existential quantifier has one extra slot. A witness fills slot zero and the previous slots all move up by one. For example with parameter a in slot zero the statement that a belongs to something is represented by an existential with body E applied to slots one and zero in that order. Reversing the slots asks whether something belongs to a.

An assignment gives an element to each available slot. With no slots there is exactly one assignment, the empty function. In particular a sentence is evaluated without picking any default element. In the proof of transfer the nonemptiness of the domain will matter for a different reason.
-/

inductive Formula : Nat → Type where
  | eq {n} : Fin n → Fin n → Formula n
  | rel {n} : Fin n → Fin n → Formula n
  | neg {n} : Formula n → Formula n
  | conj {n} : Formula n → Formula n → Formula n
  | ex {n} : Formula (n+1) → Formula n

variable {M : Type v} {n : Nat}

def Formula.holds (E : M → M → Prop) :
    {n : Nat} → Formula n → (Fin n → M) → Prop
  | _, .eq j k, a => a j = a k
  | _, .rel j k, a => E (a j) (a k)
  | _, .neg p, a => ¬ p.holds E a
  | _, .conj p q, a => p.holds E a ∧ q.holds E a
  | _, .ex p, a => ∃ x, p.holds E (Fin.cases x a)

namespace Measure

variable {I : Type u} (U : Measure I)

/-!
## Two ways to extend a table

Represent an assignment in the ultrapower by a rectangular table. Its n rows are functions on I. For each index i, the column at i is an assignment in the ground structure. Reading each row as an equivalence class gives an assignment in the ultrapower.

If we add a new first row f and then take column i, we have simply put f i in front of the old column. Likewise converting rows into classes commutes with putting a row first. Both assertions are equalities of functions. Check them at slot zero and at a successor slot. The first case selects the new row. The other selects an unchanged old row.
-/

def column (s : Fin n → I → M) (i : I) : Fin n → M :=
  fun j => s j i

def classes (s : Fin n → I → M) : Fin n → U.Power M :=
  fun j => U.pack (s j)

theorem columnStep (s : Fin n → I → M) (f : I → M) (i : I) :
    column (Fin.cases f s) i = Fin.cases (f i) (column s i) := by
  funext j
  cases j using Fin.cases <;> rfl

theorem classesStep (s : Fin n → I → M) (f : I → M) :
    U.classes (Fin.cases f s) = Fin.cases (U.pack f) (U.classes s) := by
  funext j
  cases j using Fin.cases <;> rfl

/-!
## From many local witnesses to one row

**Lemma 8.1.** Suppose M contains a specified element d. For a relation P between indices and elements, the set of indices i at which some x satisfies P is large if and only if there is a function f for which P holds of i and f i on a large set.

**Proof.** In one direction f i itself is the required witness. In the other direction choose at each successful coordinate an element that works. At a failing coordinate put d. This defines a total function f, successful at every coordinate at which a witness existed. Its success set is large.

There is a logical trap here. The row may depend on i. Pulling one element x outside the assertion of largeness would make the conclusion false. For example, take a free ultrafilter on I and the test x equals i. The identity row works at every coordinate and no constant row works on a large set.
-/

theorem chooseRow (d : M) (P : I → M → Prop) :
    U.large (fun i => ∃ x, P i x) ↔
      ∃ f : I → M, U.large (fun i => P i (f i)) := by
  constructor
  · intro h
    have localWitness (i : I) : ∃ x, (∃ y, P i y) → P i x := by
      by_cases some : ∃ y, P i y
      · exact ⟨Classical.choose some, fun _ => Classical.choose_spec some⟩
      · exact ⟨d, fun e => False.elim (some e)⟩
    obtain ⟨f, hf⟩ := Classical.skolem.mp localWitness
    exact ⟨f, U.up hf h⟩
  · rintro ⟨f, h⟩
    exact U.up (fun i hi => ⟨f i, hi⟩) h

/-!
## Łoś's theorem

**Theorem 8.2.** Let M be nonempty and let E be a binary relation on M. A formula holds of the classes of a table of rows exactly when the set of columns at which it holds in M is large.

**Proof.** Induct on the construction of the formula while allowing the table to vary. For equality, being the same class means agreement at a large set of coordinates. For E use the definition of the lifted relation. For negation, the set of satisfying columns becomes the complement of the old set. The decision law converts largeness of that complement to failure of largeness of the original set. Conjunction uses the intersection equivalence of Proposition 1.3.

For an existential assertion in the ultrapower, represent the witness by a new row. Apply induction to the body with this row first. The two extension identities show that the resulting test is the coordinate test with the chosen witness in slot zero. Lemma 8.1 gives the coordinatewise existential assertion on a large set. Conversely use the same lemma to choose a row from the local existential assertions. Induction makes that row's class a witness in the ultrapower.

Both directions use the same enlarged table. That is why induction only on sentences would have failed. The body of a closed existential sentence generally has a free variable.
-/

theorem los (E : M → M → Prop) (d : M) (p : Formula n)
    (s : Fin n → I → M) :
    p.holds (U.liftRel E) (U.classes s) ↔
      U.large (fun i => p.holds E (column s i)) := by
  induction p with
  | eq j k => exact U.samePoint (s j) (s k)
  | rel j k => exact U.relationTest E (s j) (s k)
  | neg p ih =>
    simp only [Formula.holds, U.neg, ih]
  | conj p q ih ik =>
    simp only [Formula.holds, U.both, ih, ik]
  | ex p ih =>
    simp only [Formula.holds, U.chooseRow d]
    have step (f : I → M) := ih (Fin.cases f s)
    simp only [classesStep, columnStep] at step
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨f, rfl⟩ := U.representative z
      exact ⟨f, (step f).mp hz⟩
    · rintro ⟨f, hf⟩
      exact ⟨U.pack f, (step f).mpr hf⟩

/-!
**Corollary 8.3.** The diagonal map is elementary.

**Proof.** Use one constant row for each parameter. Every column is exactly the original assignment. By Theorem 8.2 truth at the diagonal tuple amounts to largeness of a constant truth test. Apply Proposition 1.2's constant case. No completeness assumption was needed.

Notice what happens to a sentence asserting that some particular kind of object exists. An ultrapower can add objects, yet if it has any witness to that sentence, the original structure already had a witness. It is the truth value that is preserved. The newly exhibited witness itself need not come from the original structure.
-/

theorem elementary (E : M → M → Prop) (d : M) (p : Formula n)
    (a : Fin n → M) :
    p.holds (U.liftRel E) (fun j => U.diag (a j)) ↔ p.holds E a :=
  (U.los E d p (fun j _ => a j)).trans (U.constant (p.holds E a))

/-!
## Exercise with solution

**Exercise 8.1 · A quantifier in context.** Write “a has an E-successor” in the one-parameter language. Show directly that if a diagonal point has a successor in the ultrapower, a already has one in M. Avoid using the full transfer theorem for this direction.

**Hint.** Represent the successor, then select a single successful coordinate.

**Solution.** Use the existential formula with body E applied first to the old slot and then to the new one. Given a successor class, take a representing function f. The lifted relation holds precisely if the set of i satisfying E of a and f i is large. Select i from this set. The element f i works. Conversely, given a successor in M, its diagonal image works. The code checks both the slot convention and the direct reflection argument.
-/

def successorTest : Formula 1 := .ex (.rel 1 0)

theorem successorMeaning (E : M → M → Prop) (a : M) :
    successorTest.holds E (fun _ => a) ↔ ∃ x, E a x :=
  Iff.rfl

theorem reflectSuccessor (E : M → M → Prop) (a : M)
    (h : ∃ z, U.liftRel E (U.diag a) z) : ∃ x, E a x := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨f, rfl⟩ := U.representative z
  obtain ⟨i, hi⟩ := U.hasPoint ((U.relationTest E _ _).mp hz)
  exact ⟨f i, hi⟩

end Measure


/-!
# 9. The boundary of a transitive world

## Which witnesses can be missing?

Let a be a set in a smaller universe. If a is nonempty outside that universe, must the smaller universe know this? Something can go wrong if one only includes the set a and forgets all its members. For example, in the structure with sole object the singleton of the empty set, the only available object is not a member of itself. Internally that singleton appears empty.

A class M of sets is transitive if every member of every set in M belongs to M. Thus the failure just seen cannot occur in a transitive class. In an inner model we additionally require all ordinals and the axioms of set theory. We shall isolate what follows from transitivity alone.

A quantifier is bounded if it searches only inside a previously supplied set. In “there exists x in a such that P”, the candidate x must belong to a and satisfy P. A bounded universal quantifier is obtained by denying a bounded existential counterexample. Formulas built from membership and equality by Boolean operations and bounded quantifiers are called bounded formulas, also known as Δ₀ formulas. The subscript records that there are no unbounded quantifier blocks.

If a formula has the same truth value in two structures at corresponding parameters, it is absolute between them at those parameters. We will prove bounded absoluteness by isolating the precise property of membership that the proof needs.

## Embeddings with no missing predecessors

Let j embed a relation E on A into a relation F on B. This means j is injective and E holds of x and y exactly when F holds of j x and j y. Suppose also that every F-predecessor of j y is j x for some x. Call this last property fullness below the image. For the inclusion of a transitive class in the universe, membership gives precisely this property.

In the syntax of Chapter 8, a bounded existential has the form “there is a new slot zero such that zero belongs to the old bounding slot and the body holds.” The bounding slot i becomes its successor when we put the new slot first. We record evidence of boundedness as a separate inductive predicate. A formula may now be used by the transfer theorem without changing its syntax.
-/

namespace Worlds

variable {A : Type u} {B : Type v} {n : Nat}

structure Initial (E : A → A → Prop) (F : B → B → Prop) (j : A → B) : Prop where
  inj : Function.Injective j
  rel : ∀ x y, F (j x) (j y) ↔ E x y
  below : ∀ y b, F b (j y) → ∃ x, j x = b

def boundedEx (i : Fin n) (p : Formula (n+1)) : Formula n :=
  .ex (.conj (.rel 0 i.succ) p)

inductive Bounded : {n : Nat} → Formula n → Prop where
  | eq {n : Nat} (i j : Fin n) : Bounded (.eq i j)
  | rel {n : Nat} (i j : Fin n) : Bounded (.rel i j)
  | neg {n : Nat} {p : Formula n} : Bounded p → Bounded (.neg p)
  | conj {n : Nat} {p q : Formula n} : Bounded p → Bounded q → Bounded (.conj p q)
  | search {n : Nat} (i : Fin n) {p : Formula (n+1)} :
      Bounded p → Bounded (boundedEx i p)

/-!
**Lemma 9.1.** The semantics of a bounded existential at a tuple a is exactly the existence of x with E of x and a i and with the body true at the tuple extended by x. Applying j to an extended tuple agrees with extending the image tuple by j x.

**Proof.** Slot zero evaluates to x and the successor of i evaluates to a i. The first claim follows by unfolding the two constructors. For the second, evaluate the two tuples at zero and then at any successor slot. Both comparisons are equalities by definition.
-/

theorem searchMeaning (E : A → A → Prop) (i : Fin n)
    (p : Formula (n+1)) (a : Fin n → A) :
    (boundedEx i p).holds E a ↔ ∃ x, E x (a i) ∧ p.holds E (Fin.cases x a) :=
  Iff.rfl

theorem extendImage (j : A → B) (a : Fin n → A) (x : A) :
    (fun k => j (Fin.cases x a k)) = Fin.cases (j x) (fun k => j (a k)) := by
  funext k
  cases k using Fin.cases <;> rfl

/-!
**Theorem 9.2 · Bounded absoluteness.** An embedding full below its image preserves and reflects every bounded formula at every tuple.

**Proof.** Equality uses injectivity in one direction and application of the map in the other. A relation test is the embedding condition. Negate an equivalence for negation, and combine two equivalences for conjunction.

Suppose the larger structure has a witness b in the bound j of a i. Fullness below the image supplies x with j x equal to b. Reflection of the relation puts x in the old bound. Induction on the body and the tuple identity show that x satisfies the body in the old structure. In the opposite direction send a given witness x to j x. Preservation of the relation and induction verify both requirements.

The step of finding a preimage applies only because b was required to lie below a particular old parameter. We have proved nothing about arbitrary elements of B. This limitation is exactly what makes the result apply to proper subuniverses.
-/

theorem absolute {E : A → A → Prop} {F : B → B → Prop} {j : A → B}
    (h : Initial E F j) {p : Formula n} (bounded : Bounded p) (a : Fin n → A) :
    p.holds F (fun k => j (a k)) ↔ p.holds E a := by
  induction bounded with
  | eq i k => exact ⟨fun e => h.inj e, fun e => congrArg j e⟩
  | rel i k => exact h.rel _ _
  | neg b ih => exact not_congr (ih a)
  | conj b c ih ik => exact and_congr (ih a) (ik a)
  | search i b ih =>
    rw [searchMeaning, searchMeaning]
    constructor
    · rintro ⟨y, hy, body⟩
      obtain ⟨x, rfl⟩ := h.below (a i) y hy
      refine ⟨x, (h.rel _ _).mp hy, (ih (Fin.cases x a)).mp ?_⟩
      rw [extendImage]
      exact body
    · rintro ⟨x, hx, body⟩
      refine ⟨j x, (h.rel _ _).mpr hx, ?_⟩
      rw [← extendImage]
      exact (ih (Fin.cases x a)).mpr body

/-!
## The direction of an unbounded quantifier

A statement of the form “there exists x such that P” with P bounded is called a Σ₁ statement in existential form. It is upward absolute between transitive structures for old parameters. If the smaller domain has a witness, the same witness works in the larger domain by bounded absoluteness. An unbounded universal statement with bounded body has the reverse direction, by negating a counterexample. Neither conclusion needs the domain to satisfy the power set axiom.

**Proposition 9.3.** Under the assumptions of Theorem 9.2, existence of a witness to a bounded body transfers from the source to the target.

**Proof.** Take the witness x, apply Theorem 9.2 to the tuple beginning with x and rewrite the image of the tuple by Lemma 9.1. This supplies the body at j x.
-/

theorem upward {E : A → A → Prop} {F : B → B → Prop} {j : A → B}
    (h : Initial E F j) {p : Formula (n+1)} (b : Bounded p)
    (a : Fin n → A) (w : (Formula.ex p).holds E a) :
    (Formula.ex p).holds F (fun k => j (a k)) := by
  obtain ⟨x, hx⟩ := w
  refine ⟨j x, ?_⟩
  rw [← extendImage]
  exact (absolute h b (Fin.cases x a)).mpr hx

/-!
## Exercises with solutions

**Exercise 9.1 · A smallest counterexample.** Make an embedding full below its image for which an existential statement with bounded body fails to transfer downward.

**Hint.** Add an object above the old object and none below it.

**Solution.** Let the small structure have one point and no relations. Let the larger one have two points, false and true, with the single arrow from false to true. Send the old point to false. No point is below false, so fullness holds. The parameter false has a successor in the larger structure and the old point has none in the smaller structure. The body is a single relation atom. This models the inclusion of the first two nonempty finite stages of the cumulative hierarchy.
-/

def single (_ _ : Unit) : Prop := False
def pair (x y : Bool) : Prop := x = false ∧ y = true
def inclusion (_ : Unit) : Bool := false

theorem pairInitial : Initial single pair inclusion := by
  constructor
  · intro x y _
    cases x
    cases y
    rfl
  · intro x y
    simp [pair, single, inclusion]
  · intro x y h
    cases h.2

theorem failsDownward :
    Measure.successorTest.holds pair (fun _ => false) ∧
    ¬ Measure.successorTest.holds single (fun _ => ()) := by
  rw [Measure.successorMeaning, Measure.successorMeaning]
  exact ⟨⟨true, rfl, rfl⟩, fun ⟨_, h⟩ => h⟩

/-!
**Exercise 9.2 · Subsets.** Let a and b belong to a transitive class. Explain why the claim that a is a subset of b is absolute, although the collection of all subsets of b can differ between worlds.

**Hint.** To disprove inclusion, where must you look?

**Solution.** A counterexample is a member of a that fails to belong to b. All candidates are already in the smaller domain by transitivity. The membership tests on those candidates agree. To assert that a collection c contains every subset of b we would instead have to search for a set outside c that happens to be a subset of b. That search has no supplied bound known to contain every candidate in both worlds. The following direct argument verifies the inclusion claim in the language of relations.
-/

theorem subsetAbsolute {E : A → A → Prop} {F : B → B → Prop} {j : A → B}
    (h : Initial E F j) (a b : A) :
    (∀ y, F y (j a) → F y (j b)) ↔ (∀ x, E x a → E x b) := by
  constructor
  · intro large x hx
    exact (h.rel x b).mp (large (j x) ((h.rel x a).mpr hx))
  · intro small y hy
    obtain ⟨x, rfl⟩ := h.below a y hy
    exact (h.rel x b).mpr (small x ((h.rel x a).mp hy))


/-!
# 10. Giving each point its set of predecessors

## An unlabeled diagram

Draw a point a with no predecessors. Put a single point b above it, and a point c above both a and b. If an arrow is to mean membership, a must represent the empty set, b must represent its singleton, and c must represent the pair of the first two sets. The labels a, b and c have disappeared. We have recovered the first three ordinals from the arrows alone.

What could prevent this procedure from working? Two isolated points would both have to represent the empty set. A point pointing to itself would have to be a member of itself. The first difficulty concerns uniqueness of a predecessor set. The second concerns the possibility of completing a recursive definition.

A relation E on A is extensional if two elements with exactly the same predecessors are equal. It is set-like if the predecessors of any given point form a set. This second condition is automatic on a set domain. It becomes essential on a proper class.

## The collapse theorem

**Theorem 10.1 · Mostowski collapse.** A well-founded extensional relation on a set is isomorphic to membership on a unique transitive set, by a unique such isomorphism.

**Construction.** Recursively send x to the set of all images of its E-predecessors. Write π for this assignment. The target at x is a set, since its predecessors form a set and Replacement collects their images. This is a definition by well-founded recursion. To see why the values can be assembled, consider for each x its downward closure, including x. Two proposed solutions on downward closed domains agree on the overlap. A minimal point of disagreement would have only predecessors on which they agreed, forcing the same value there too.

Inductively assume there is a solution below and including each predecessor of x. Each such solution is unique by the overlap argument. Collect these solutions by Replacement and take their union. They agree where their domains meet. The resulting map has values at all predecessors of x, so append the required set as the value at x. No cycle leads back to x because E is well founded. This constructs the solution through x. Applying the same argument across the domain gives π.

**Why no two points collapse together.** Induct on x, with the assertion that for every y, equality of π x and π y forces x equal to y. Every predecessor a of x has its image in π y and therefore has the same image as some predecessor b of y. Induction at a yields a equal to b. Conversely each predecessor b of y has the same image as some predecessor a of x. Induction at a again gives equality. Extensionality of E finishes the proof. This is the reason for keeping y arbitrary in the induction.

**Why the range is transitive.** Every member of π x is the image of an actual predecessor of x, so it lies in the range. The defining equation preserves membership, and injectivity gives reflection. An isomorphism onto any transitive set must satisfy the same equation. Uniqueness of the recursion forces the same map and hence the same range.

The Lean proof separates set formation from recursion. Its target has an operation make that forms the image of the predecessors of a point under an already given assignment. The law for make says exactly what belongs to that image. The recursor supplies the assignments at earlier points. Unfolding the recursion once therefore proves the collapse equation. The target need not contain arbitrary subsets. It must support this particular set formation operation, provided in ZFC by Replacement.
-/

def Extensional (E : A → A → Prop) : Prop :=
  ∀ x y, (∀ a, E a x ↔ E a y) → x = y

def CollapseRule (E : A → A → Prop) (F : B → B → Prop) (j : A → B) : Prop :=
  ∀ x b, F b (j x) ↔ ∃ a, E a x ∧ j a = b

theorem buildCollapse {E : A → A → Prop} {F : B → B → Prop}
    (wf : WellFounded E) (make : ∀ x : A, (∀ a, E a x → B) → B)
    (image : ∀ x f z, F z (make x f) ↔ ∃ a, ∃ h : E a x, f a h = z) :
    ∃ j, CollapseRule E F j := by
  let j : A → B := wf.fix make
  refine ⟨j, ?_⟩
  intro x z
  have eq : j x = make x (fun a _ => j a) := WellFounded.fix_eq wf make x
  rw [eq, image]
  constructor
  · rintro ⟨a, h, e⟩
    exact ⟨a, h, e⟩
  · rintro ⟨a, h, e⟩
    exact ⟨a, h, e⟩

theorem collapseInjective {E : A → A → Prop} {F : B → B → Prop}
    {j : A → B} (wf : WellFounded E)
    (ext : Extensional E) (rule : CollapseRule E F j) :
    Function.Injective j := by
  have main (x : A) : ∀ y, j x = j y → x = y := by
    induction x using wf.induction with
    | h x ih =>
      intro y eq
      apply ext
      intro a
      constructor
      · intro ax
        have ha := (rule x (j a)).mpr ⟨a, ax, rfl⟩
        rw [eq] at ha
        obtain ⟨b, by', same⟩ := (rule y (j a)).mp ha
        exact (ih a ax b same.symm).symm ▸ by'
      · intro ay
        have ha := (rule y (j a)).mpr ⟨a, ay, rfl⟩
        rw [← eq] at ha
        obtain ⟨b, bx, same⟩ := (rule x (j a)).mp ha
        exact ih b bx a same ▸ bx
  exact fun {x y} e => main x y e

theorem collapseInitial {E : A → A → Prop} {F : B → B → Prop}
    {j : A → B} (wf : WellFounded E) (ext : Extensional E)
    (rule : CollapseRule E F j) : Initial E F j := by
  have inj := collapseInjective wf ext rule
  refine ⟨inj, ?_, ?_⟩
  · intro x y
    constructor
    · intro h
      obtain ⟨a, ay, same⟩ := (rule y (j x)).mp h
      exact inj same ▸ ay
    · intro xy
      exact (rule y (j x)).mpr ⟨x, xy, rfl⟩
  · intro y b h
    obtain ⟨a, _, e⟩ := (rule y b).mp h
    exact ⟨a, e⟩

/-!
## Two kinds of extensionality

**Proposition 10.2.** Any two maps satisfying the collapse rule into an extensional target agree, even if the source is not extensional.

**Proof.** Induct along the source relation. If j and k agree at all predecessors of x, an element below j x is j a for such a predecessor a. By induction this is k a and hence lies below k x. The reverse direction is identical with the two maps exchanged. Apply extensionality in the target.

In Theorem 10.1 extensionality of the source kept distinct points apart. Here extensionality of the target prevents a single point from having two legitimate values. The direction of that distinction is easy to reverse in a first reading.
-/

theorem collapseUnique {E : A → A → Prop} {F : B → B → Prop}
    {j k : A → B} (wf : WellFounded E) (ext : Extensional F)
    (left : CollapseRule E F j) (right : CollapseRule E F k) : j = k := by
  funext x
  induction x using wf.induction with
  | h x ih =>
    apply ext
    intro b
    rw [left, right]
    constructor
    · rintro ⟨a, ax, e⟩
      exact ⟨a, ax, (ih a ax).symm.trans e⟩
    · rintro ⟨a, ax, e⟩
      exact ⟨a, ax, (ih a ax).trans e⟩

/-!
## Exercises with solutions

**Exercise 10.1 · Rigidity.** Prove that a self-map of a well-founded extensional relation satisfying the collapse rule is the identity. Then explain why this does not make every elementary embedding of the universe with transitive target the identity.

**Hint.** Check the rule for the identity. Ask whether elementarity puts every member of an image in the range of the map.

**Solution.** Under the identity, being a predecessor is exactly being an image of a predecessor. Apply Proposition 10.2. An elementary embedding can have a transitive target while its range fails to be transitive. The extra elements of an image are precisely what allow a critical point. They obstruct the collapse rule for the embedding itself.
-/

theorem rigid {E : A → A → Prop} {j : A → A}
    (wf : WellFounded E) (ext : Extensional E)
    (rule : CollapseRule E E j) : j = id := by
  apply collapseUnique wf ext rule
  intro x b
  constructor
  · intro h
    exact ⟨b, h, rfl⟩
  · rintro ⟨a, h, e⟩
    exact (show a = b from e) ▸ h

/-!
**Exercise 10.2 · Testing necessity.** On a two-point domain let the relation have no arrows. Give a solution to the collapse rule in a one-point target and show why injectivity fails.

**Hint.** Both predecessor sets are empty.

**Solution.** Map both Boolean values to the single target point, with no arrows there either. The left side of the collapse rule is always false. So is the right side, which requires a source predecessor. The two input points have the same image. The missing assumption is extensionality of the source.
-/

theorem twoRoots :
    CollapseRule (fun _ _ : Bool => False) single (fun _ => ()) ∧
    ¬ Function.Injective (fun _ : Bool => ()) := by
  constructor
  · intro x b
    exact ⟨fun h => False.elim h, fun ⟨_, h, _⟩ => h⟩
  · intro h
    have e : false = true := h rfl
    cases e

end Worlds


/-!
# 11. Subsets made by definitions

## A smaller power set operation

Consider a set a. Its power set contains all subsets, including ones for which we have no description in the structure with domain a. Which subsets can be picked out by a finite formula that talks only about a and uses a finite list of members of a as parameters?

For a structure with domain A and relation E, call a subset X definable with parameters if there is a finite tuple p from A and a formula φ with one extra free slot such that x belongs to X exactly when φ holds of x and p in that structure. The collection of all such subsets is Def of the structure. On a set a with membership as its relation we write Def(a).

There are two different levels of discourse here. The formula that picks out X ranges over the objects of a. We, outside the structure, collect the successful objects into a set. The set X need not be one of the objects about which its defining formula can quantify.

For example, the formula x equals x picks out all of a. Foundation prevents a from being one of its own members. Thus Def(a) always contains at least one object not in a. An equality with a parameter picks out a singleton. A membership test with a parameter b picks out the part of b that is visible in a.
-/

namespace Definitions

variable {A : Type u} {B : Type v} (E : A → A → Prop)

def Definable (X : A → Prop) : Prop :=
  ∃ n : Nat, ∃ p : Formula (n+1), ∃ s : Fin n → A,
    ∀ x, X x ↔ p.holds E (Fin.cases x s)

theorem everything : Definable E (fun _ => True) := by
  refine ⟨0, .eq 0 0, Fin.elim0, ?_⟩
  exact fun _ => ⟨fun _ => rfl, fun _ => True.intro⟩

theorem singleton (a : A) : Definable E (fun x => x = a) :=
  ⟨1, .eq 0 1, fun _ => a, fun _ => Iff.rfl⟩

theorem visiblePart (a : A) : Definable E (fun x => E x a) :=
  ⟨1, .rel 0 1, fun _ => a, fun _ => Iff.rfl⟩

/-!
**Proposition 11.1.** Definable subsets are closed under complementation relative to the domain. When two definitions use the same tuple of parameters, their intersection is defined by conjunction.

**Proof.** Keep the tuple and negate the original formula. Its truth set consists of exactly those points where the original failed. For the intersection the same assignment can be fed to both formulas. Their conjunction requires both tests.

When the parameter lists differ, concatenate the two lists and relabel the free parameter slots in the component formulas. In the first formula keep the old parameter positions. In the second shift each parameter position past the first list. Leave the candidate slot shared. Under a quantifier the new bound slot stays fixed and the renaming of the older slots is shifted one place. Induction on the formula verifies this substitution. The code below treats the common-tuple case explicitly.
-/

theorem complement {X : A → Prop} (h : Definable E X) :
    Definable E (fun x => ¬ X x) := by
  obtain ⟨n, p, s, test⟩ := h
  exact ⟨n, .neg p, s, fun x => not_congr (test x)⟩

theorem intersectSameTuple {n : Nat} (p q : Formula (n+1)) (s : Fin n → A)
    {X Y : A → Prop} (h : ∀ x, X x ↔ p.holds E (Fin.cases x s))
    (k : ∀ x, Y x ↔ q.holds E (Fin.cases x s)) :
    Definable E (fun x => X x ∧ Y x) :=
  ⟨n, .conj p q, s, fun x => and_congr (h x) (k x)⟩

/-!
## Why the presentation does not matter

An isomorphism j is a bijection that preserves and reflects the given relation. It changes the names of all points, including the parameters used by a definition. Does it change the collection of definable sets?

**Theorem 11.2.** Transporting a formula and its parameters across an isomorphism preserves its truth. In particular a subset defined on the source transports to a definable subset of the target.

**Proof.** Use induction on formulas. For equality use injectivity and for the relation use its defining equivalence. Negation and conjunction preserve equivalence. In the existential case any target witness has a preimage by surjectivity. Use this preimage as the source witness and apply induction to the extended tuple. In the reverse direction, use the image of a source witness. The tuple identity in Chapter 9 works in both cases.

Now suppose X is defined by a formula with parameters s and Y is its transport. To test membership of y in Y, choose x with j x equal to y. Membership of x in X is characterized by the original formula. Apply the result just proved with tuple consisting of x followed by s. It gives precisely the test for y with the transported parameters. This proves definability of Y.
-/

theorem invariance (F : B → B → Prop) (j : A → B) (inj : Function.Injective j)
    (onto : ∀ y, ∃ x, j x = y) (rel : ∀ x y, F (j x) (j y) ↔ E x y)
    {n : Nat} (p : Formula n) (a : Fin n → A) :
    p.holds F (fun k => j (a k)) ↔ p.holds E a := by
  induction p with
  | eq i k => exact ⟨fun e => inj e, fun e => congrArg j e⟩
  | rel i k => exact rel _ _
  | neg p ih => exact not_congr (ih a)
  | conj p q ih ik => exact and_congr (ih a) (ik a)
  | ex p ih =>
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := onto y
      refine ⟨x, (ih (Fin.cases x a)).mp ?_⟩
      rw [Worlds.extendImage]
      exact hy
    · rintro ⟨x, hx⟩
      refine ⟨j x, ?_⟩
      rw [← Worlds.extendImage]
      exact (ih (Fin.cases x a)).mpr hx

theorem transport (F : B → B → Prop) (j : A → B) (inj : Function.Injective j)
    (onto : ∀ y, ∃ x, j x = y) (rel : ∀ x y, F (j x) (j y) ↔ E x y)
    {X : A → Prop} {Y : B → Prop} (matchSets : ∀ x, Y (j x) ↔ X x)
    (defined : Definable E X) : Definable F Y := by
  obtain ⟨n, p, s, h⟩ := defined
  refine ⟨n, p, fun k => j (s k), ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := onto y
  have eq := invariance E F j inj onto rel p (Fin.cases x s)
  rw [Worlds.extendImage] at eq
  exact (matchSets x).trans ((h x).trans eq.symm)

/-!
## Parameters make a visible difference

**Exercise 11.1 · Symmetry.** Consider two points with no relations. Can one of the singletons be defined without parameters? Can it be defined with one parameter?

**Hint.** Exchange the two points. The language has no symbol naming either of them.

**Solution.** Swapping the points is an isomorphism of the structure with itself, called an automorphism. A parameter-free definition would give the same answer at a point and its image, by Theorem 11.2. The swap exchanges the points, so a singleton is impossible. With a parameter a the equality test x equals a works.

The proof of the negative statement is a universal argument about formulas. We never have to search through possible definitions. Below the two points are Boolean values and the automorphism is Boolean negation.
-/

theorem swapInvariant (p : Formula 1) :
    p.holds (fun _ _ : Bool => False) (fun _ => true) ↔
    p.holds (fun _ _ : Bool => False) (fun _ => false) := by
  have inj : Function.Injective Bool.not := by
    intro x y h
    cases x <;> cases y <;> simp_all
  have onto : ∀ y, ∃ x, Bool.not x = y := by
    intro y
    exact ⟨!y, Bool.not_not y⟩
  exact invariance (fun _ _ : Bool => False) (fun _ _ : Bool => False)
    Bool.not inj onto (fun _ _ => Iff.rfl) p (fun _ => false)

theorem noNamedPoint (p : Formula 1) :
    ¬ (∀ x : Bool, x = true ↔
      p.holds (fun _ _ => False) (fun _ => x)) := by
  intro defines
  have atTrue := (defines true).mp rfl
  have eq := (defines false).mpr ((swapInvariant p).mp atTrue)
  cases eq

/-!
**Exercise 11.2 · The full power set at a finite stage.** Prove that for a finite domain each subset is definable with parameters. What happens to the analogous assertion for a countably infinite domain in a countable language?

**Hint.** Name the elements of a finite subset one at a time. For an infinite domain, count descriptions.

**Solution.** For a nonempty finite subset list its elements and take the finite disjunction of equalities to the corresponding parameters. The empty subset is defined by the failure of x equals x. Over a countably infinite set there are only countably many finite strings of symbols and named parameters. For each length a finite product of countable sets is countable, and the union over lengths is countable. But a list of all subsets cannot exist. Given any proposed list indexed by the domain, take the set of points that are absent from the subset at their own index. At the index of that set, membership would be equivalent to nonmembership. Thus some subsets are missing.

Here is the diagonal obstruction in its general form. It even applies to finite domains, where descriptions with parameters outnumber the available indices.
-/

theorem missingSubset (book : A → A → Prop) :
    ∃ D : A → Prop, ∀ i, book i ≠ D := by
  refine ⟨fun x => ¬ book x x, ?_⟩
  intro i e
  have bad : book i i ↔ ¬ book i i := Iff.of_eq (congrFun e i)
  have no : ¬ book i i := fun h => bad.mp h h
  exact no (bad.mpr no)

end Definitions


/-!
# 12. From a single definition to L

## An exact finite calculation

Start with the empty set. The only subset of it is empty, so the first application of Def gives a singleton. Def of that singleton gives the two-element set consisting of the empty set and its singleton. Applying Def once more gives four elements. Could an early calculation ever distinguish the new operation from taking power sets?

Exercise 11.2 says no finite example can. Let us fill in the finite construction explicitly. With a tuple of n parameters we have n plus one slots including the candidate x. For each selected parameter slot use the equality test between slot zero and that slot's successor in the full context. The empty disjunction is a contradiction. Add one test by expressing disjunction as the negation of a conjunction of negations.

**Lemma 12.1.** A list of parameter indices gives a formula that accepts exactly the elements at one of those indices.

**Proof.** Induct on the list. The empty list accepts nothing because equality of the candidate with itself cannot fail. For a nonempty list, the new disjunction succeeds if the first equality succeeds or the formula for the remaining list succeeds. By induction this is exactly membership among the listed parameters. If a finite set X is listed by a tuple, taking all its positions gives a definition of X. The final implication is stated for any list that covers precisely X, so unused parameters and repetitions are harmless.
-/

namespace Construction

variable {A : Type u} {n : Nat}

def unionTest (p q : Formula n) : Formula n :=
  .neg (.conj (.neg p) (.neg q))

theorem disjunction (E : A → A → Prop) (p q : Formula n) (s : Fin n → A) :
    (unionTest p q).holds E s ↔ p.holds E s ∨ q.holds E s := by
  change (¬ (¬ p.holds E s ∧ ¬ q.holds E s)) ↔ _
  constructor
  · intro h
    by_cases a : p.holds E s
    · exact .inl a
    · exact .inr (Classical.byContradiction (fun b => h ⟨a, b⟩))
  · rintro (a | b) h
    · exact h.1 a
    · exact h.2 b

def listed : List (Fin n) → Formula (n+1)
  | [] => .neg (.eq 0 0)
  | i :: rest => unionTest (.eq 0 i.succ) (listed rest)

theorem listedMeaning (E : A → A → Prop) (s : Fin n → A)
    (x : A) (l : List (Fin n)) :
    (listed l).holds E (Fin.cases x s) ↔ ∃ i ∈ l, x = s i := by
  induction l with
  | nil => simp [listed, Formula.holds]
  | cons i rest ih =>
    rw [listed, disjunction, ih]
    change (x = s i ∨ ∃ j ∈ rest, x = s j) ↔ _
    constructor
    · rintro (e | ⟨j, h, e⟩)
      · exact ⟨i, .head _, e⟩
      · exact ⟨j, .tail _ h, e⟩
    · rintro ⟨j, h, e⟩
      rcases List.mem_cons.mp h with rfl | h
      · exact .inl e
      · exact .inr ⟨j, h, e⟩

theorem listedDefinable (E : A → A → Prop) {X : A → Prop}
    (s : Fin n → A) (l : List (Fin n))
    (covers : ∀ x, X x ↔ ∃ i ∈ l, x = s i) :
    Definitions.Definable E X :=
  ⟨n, listed l, s, fun x => (covers x).trans (listedMeaning E s x l).symm⟩

/-!
## The hierarchy

Write V for the universe of all sets. Its cumulative hierarchy starts with V₀ empty, takes the power set at a successor stage and takes the union of all previous stages at a nonzero limit ordinal. An ordinal is a successor if it is obtained by adjoining a preceding ordinal to itself, and a nonzero limit if it is neither zero nor a successor. The ordinal ω of natural numbers is the first nonzero limit.

Make a second hierarchy in parallel. Set L₀ equal to the empty set. At a successor take L at the next stage to be Def of the preceding stage, with membership as its relation. At a nonzero limit take the union of earlier stages. A set is constructible if it belongs to some L stage. The class of all such sets is L.

These instructions give an actual definition in set theory. Finite formulas can be coded by natural numbers, finite assignments by tuples. Truth in a given set structure is defined recursively on the formula, with each quantifier ranging over the given set. Separation on the power set then collects the definable subsets. The resulting operation is single valued. Transfinite recursion yields the levels by the same agreement-on-overlaps reasoning as in Chapter 10.

**Proposition 12.2.** The L stages are transitive, increase by inclusion and satisfy Lα contained in Vα for every ordinal α.

**Proof.** Suppose a is transitive. For each b in a the formula “x belongs to b” defines exactly b as a subset of a. So a is contained in Def(a). Every member of Def(a) is a subset of a, hence a subset of Def(a). This proves transitivity of the next stage. At a limit, an element lies in an earlier transitive stage, which already contains all its members. This proves transitivity and increase by induction, starting at the empty set.

For the comparison with V, if the old L stage is contained in the corresponding V stage, each subset of the former is a subset of the latter. Each definable subset is therefore present at the next V stage. At limits simply take unions. At every finite stage the two constructions agree, by Lemma 12.1. They agree again at ω. There are only countably many hereditarily finite sets, since each finite stage is finite and there are countably many stages before ω. There are infinitely many because all finite ordinals occur. Thus Exercise 11.2 separates the two hierarchies at the very next stage.

We can check the structural induction without building a universe of sets inside the type theory. Represent a stage by a predicate on objects. A successor B of a transitive stage A must contain every old object, and each new object has only old members. The first fact is the parameter argument above. The following proofs isolate the remaining successor and limit reasoning.
-/

def TransitivePart (E : A → A → Prop) (S : A → Prop) :=
  ∀ x y, E x y → S y → S x

theorem successorTransitive {E : A → A → Prop} {S T : A → Prop}
    (retain : ∀ x, S x → T x)
    (subsets : ∀ x y, E x y → T y → S x) :
    TransitivePart E T :=
  fun x y e h => retain x (subsets x y e h)

theorem limitTransitive {E : A → A → Prop} {J : Type v}
    (stages : J → A → Prop) (transitive : ∀ j, TransitivePart E (stages j)) :
    TransitivePart E (fun x => ∃ j, stages j x) := by
  rintro x y e ⟨j, yj⟩
  exact ⟨j, transitive j x y e yj⟩

/-!
## Why different worlds compute the same levels

Let N be a transitive class containing every ordinal and satisfying ZF. By this last phrase we mean that each axiom, with all quantifiers restricted to N, is true. We use the term inner model in this sense. Some authors require choice as well. Our application will have choice.

**Theorem 12.3 · Minimality.** Every constructible set belongs to N.

**Proof.** First fix a set a in N. All its members are in N by transitivity. N computes the natural numbers correctly. It contains ω and all its finite ordinals, and the ordinal successor and limit tests give the same answers there. In particular the finite syntax codes are the same. A finite tuple of elements of a can be formed inside N by its pairing and union operations. There are no extra tuples in N, since their entries really are elements of a.

Now compare truth for a formula evaluated over a in the two worlds. Atomic membership and equality have the same meaning. The Boolean operations commute with agreement. At an existential quantifier the witnesses available in either calculation are exactly the elements of a, so induction on the body proves agreement. Each definition with parameters therefore picks out the same subset in both worlds. Separation in N provides that subset internally. The collection of all of them computed in N is precisely the external Def(a). We did not assert that N contains every subset of a.

Induct on α to show that the internally computed Lα of N equals the external Lα. Zero is immediate. The successor step uses the Def calculation on the common preceding level. At a limit both computations have the same earlier ordinals, and their unions have the same elements. This proves agreement at every stage. Every level computed in N is a set in N. Its elements belong to N by transitivity. Since every constructible set occurs in such a level, the conclusion follows.

One often summarizes the last step by saying that a transfinite recursion is absolute. It is worth checking the hypothesis behind that phrase. A power set recursion would fail at exactly the point where we used agreement about Def. The following abstract lemma checks the induction once agreement of the one-step rules on matching predecessor data has been supplied.
-/

theorem matchingStages {D : Type v} {r : A → A → Prop} (wf : WellFounded r)
    (inside outside : A → D)
    (step : ∀ a, (∀ b, r b a → inside b = outside b) → inside a = outside a) :
    inside = outside := by
  funext a
  exact wf.induction a step

/-!
## Exercise with solution

**Exercise 12.1 · A conditional equality.** Suppose every set is constructible. Show that no inner model can omit even one set. Does this argument require that N and V agree on their power sets at the outset?

**Hint.** For an arbitrary set find one of its stages. Pay attention to the distinction between a stage and a member of that stage.

**Solution.** For each x choose an ordinal α such that x belongs to Lα. By agreement of the two constructions the stage Lα is a set of N, so its transitivity puts x in N. We needed agreement only on definable subsets along the construction. Equality of power sets follows afterward because the two worlds now have all the same objects.

The formal lemma states this last inclusion argument. The variables level and member stand for the external hierarchy and membership. Internal computation of the levels is represented by the hypothesis that every level belongs to N.
-/

theorem noOmissions {D : Type v} (level : D → A) (member : A → A → Prop)
    (N : A → Prop) (transitive : TransitivePart member N)
    (internal : ∀ d, N (level d)) (exhaust : ∀ x, ∃ d, member x (level d)) :
    ∀ x, N x := by
  intro x
  obtain ⟨d, hx⟩ := exhaust x
  exact transitive x _ hx (internal d)

end Construction


/-!
# 13. The ultrapower of the universe

## When the domain is too large to be a set

Return to the diagonal map of Chapter 5. We now want to take the ultrapower of V itself, using membership. The temptation is to write down the collection of all functions from κ into V, quotient it, and apply Chapter 10. Each function is a set. Their collection is a proper class. Worse, the collection of representatives equivalent to a given function can be a proper class too. Before applying the collapse argument we must say what the points of our structure actually are.

Recall the background conventions. The axioms of ZF allow pairing, union, power sets, the empty set and an inductive infinite set. Extensionality identifies sets by their members. Separation forms subsets by a formula, and Replacement collects the outputs of a definable functional rule on a set. Foundation permits induction down membership. Choice, added to obtain ZFC, allows selections from set-indexed families of nonempty sets. Nothing here supplies a simultaneous choice from every nonempty class.

Each set x has a rank, the supremum of the successors of the ranks of its members. This recursion is legitimate by Foundation applied to the transitive closure of x. That closure is a set, formed by taking all finite iterations of union starting with a set containing x. Induction gives that x belongs to V at the successor of its rank. Consequently the sets of any one rank are contained in a set.

## Choosing a class code without choosing a representative

For a function f with domain κ, consider all functions equivalent to it. Among their ranks there is a least one. Indeed it suffices to look at ranks no larger than that of f. Take as the code of f the set of all equivalent functions of that least rank. This is Scott's trick. A code is nonempty. Equivalent functions give the same code since they have the same candidates. Equal codes contain a common representative and hence come from equivalent functions. We have obtained a definable class of points, each point a set.

Give this class the lifted membership relation. The argument of Proposition 5.1 proves independence from representatives. The proof of Łoś's theorem also goes through for each fixed formula. In the existential step, for each successful index form the set of witnesses of least possible rank by the same bounded-rank argument. For an unsuccessful index use the singleton of the empty set. Replacement collects these sets over κ. Choice now supplies the desired row. No choice from a proper class has been invoked, and no single formula defining truth for V was required.

In particular the structure is extensional, since Extensionality is a first-order sentence true in V. It satisfies each axiom of ZFC, with each instance of a scheme transferred separately.

## The predecessors of one point

**Lemma 13.1.** Lifted membership is set-like.

**Proof.** Fix a point represented by g. Collect all members of all the sets g i into a single set B and include the empty set as a default. If the class of f is a predecessor, the coordinates where f i belongs to g i form a large set. Keep f there and use the default elsewhere. This gives an equivalent function into B. All functions from κ into B form a set. Replacing each by its code and using Separation bounds the predecessors by a set, proving the claim.

In a type the collection of functions is already a type. The useful formal calculation is the repair of the representative. In the lemma below P tests membership of B and d is its default. Equivalence is certified by the original large success set.
-/

namespace Measure

variable {I : Type u} {A : Type v} (U : Measure I)

theorem repair (f : I → A) (P : A → Prop) (d : A) (defaultOK : P d)
    (works : U.large (fun i => P (f i))) :
    ∃ g : I → A, (∀ i, P (g i)) ∧ U.pack g = U.pack f := by
  classical
  let g := fun i => if P (f i) then f i else d
  refine ⟨g, ?_, (U.samePoint _ _).mpr ?_⟩
  · intro i
    by_cases h : P (f i)
    · simp [g, h]
    · simpa [g, h] using defaultOK
  · refine U.up ?_ works
    intro i hi
    simp [g, hi]

/-!
## Well-foundedness from outside

The truth of Foundation inside a structure is not enough to establish its external well-foundedness. A descending sequence found by an observer need not be an element of the structure. Here countable completeness supplies the external argument.

**Proposition 13.2.** If U is countably complete, the class of codes with lifted membership collapses to a transitive class M. The diagonal map followed by that collapse is an elementary map j from V to M.

**Proof.** An infinite descending sequence of codes would have a sequence of representatives since each code is a nonempty set. Intersect the countably many success sets of consecutive membership tests as in Theorem 7.1. At a single coordinate we get a descending membership sequence of sets, contrary to Foundation applied to the range of that sequence.

From any fixed point collect its predecessors, then their predecessors, and continue for all finite depths. Each layer is a set by Lemma 13.1, Replacement and Union. Their union together with the original point is a downward closed set. Its relation is well founded by the preceding argument and the equivalence in Chapter 7. It is extensional since no predecessors are omitted. Collapse this set as in Chapter 10. For any two such domains the collapse maps agree on their intersection by the uniqueness argument. Hence the value of a point is independent of the domain used.

For injectivity across two domains apply the same reasoning to their union, which is again a downward closed set. This gives a single definable collapse to a transitive class M. The collapse is an isomorphism, so the elementary property of the diagonal map passes to its composition with the collapse, by induction on each formula. In particular M satisfies ZFC.

**Why M contains every ordinal.** If α is an ordinal, j α is an ordinal in M by elementarity. Being an ordinal can be checked by transitivity, transitivity of the members, and linearity of membership there. Foundation in V supplies well-foundedness. These bounded tests agree by Chapter 9. Thus j α is an actual ordinal. If β is below α, j β is below j α. By ordinal induction j α is at least α, since it is larger than j β and hence larger than or equal to the successor of β for every β below α. Now α belongs to j of the successor of α. Transitivity puts α in M. This makes M an inner model.

Here is the order argument with its domain restricted to the ordinals. A strictly increasing map cannot decrease a point. If it did, the image of that point would be smaller and strict increase would make the map decrease there too, contradicting induction. Given a point, choose a larger one. Its image is still larger than the original point, so any downward closed part containing all images contains the original point.
-/

theorem neverDecreases (r : A → A → Prop) (wf : WellFounded r) (j : A → A)
    (strict : ∀ x y, r x y → r (j x) (j y)) (x : A) : ¬ r (j x) x := by
  apply wf.induction x
  intro a ih lower
  exact ih (j a) lower (strict _ _ lower)

theorem allOrdinals (r : A → A → Prop) (wf : WellFounded r) (j : A → A)
    (strict : ∀ x y, r x y → r (j x) (j y))
    (linear : ∀ a b, r a b ∨ a = b ∨ r b a)
    (trans : ∀ a b c, r a b → r b c → r a c)
    (larger : ∀ a, ∃ b, r a b)
    (M : A → Prop) (down : Construction.TransitivePart r M)
    (images : ∀ a, M (j a)) (x : A) : M x := by
  obtain ⟨b, xb⟩ := larger x
  apply down x (j b) _ (images b)
  rcases linear b (j b) with h | h | h
  · exact trans _ _ _ xb h
  · exact h ▸ xb
  · exact False.elim (neverDecreases r wf j strict b h)

/-!
## Points below the critical point

An ordinal moved by j is one whose image differs from itself. The least such ordinal, when one exists, is the critical point. To locate it, first examine a set a of cardinality below κ. Every member of j a is the image of an actual member of a.

**Proof.** Represent a member of j a, before collapse, by a function f. On a large set its values belong to a. There must therefore be at least one element d of a. Change the other values to d. We now have a function into a. The color test and κ-completeness make it constant on a large set. Thus its class is the constant class of an element of a. If a is empty there could have been no such predecessor to start with.

The next lemma records the proof for any predicate P. A large set of coordinates satisfying P provides the default value internally, so we need no nonemptiness assumption on P. Its subtype serves as the set of colors.
-/

theorem smallTarget (f : I → A) (P : A → Prop)
    (closed : U.ClosedUnder (Subtype P)) (hit : U.large (fun i => P (f i))) :
    ∃ a, P a ∧ U.pack f = U.diag a := by
  obtain ⟨i, hi⟩ := U.hasPoint hit
  obtain ⟨g, hg, eq⟩ := U.repair f P (f i) hi hit
  let colors : I → Subtype P := fun k => ⟨g k, hg k⟩
  obtain ⟨a, ha⟩ := U.oneColor closed colors
  refine ⟨a.val, a.property, eq.symm.trans ?_⟩
  apply (U.samePoint _ _).mpr
  exact U.up (fun _ e => congrArg Subtype.val e) ha

theorem oldPredecessor (E : A → A → Prop) (b : A)
    (closed : U.ClosedUnder (Subtype (fun x => E x b))) (z : U.Power A)
    (below : U.liftRel E z (U.diag b)) :
    ∃ a, E a b ∧ z = U.diag a := by
  obtain ⟨f, rfl⟩ := U.representative z
  exact U.smallTarget f (fun x => E x b) closed below

/-!
**Theorem 13.3 · The critical point.** For a free κ-complete ultrafilter on an uncountable cardinal κ, the embedding just constructed fixes every ordinal below κ and moves κ strictly upward.

**Proof.** Since κ is uncountable, countable completeness holds, so the collapse exists. Suppose every ordinal less than α is fixed and α is below κ. The preceding argument shows that every member of j α is j β for some β below α, hence is β itself. Every such β is in j α by elementarity. Extensionality gives j α equal to α. This includes zero and proves the assertion by induction.

The identity class lies in the constant class of κ, since every index belongs to κ. It is distinct from every constant class of a member of κ by freeness. After collapse it is an ordinal below j κ that cannot be below κ because every ordinal below κ is fixed. Consequently j κ exceeds κ. If U is normal, Chapter 6 identifies the collapsed identity class exactly with κ. The strict inequality itself needed no normality.

For a set-sized check, suppose we are given a collapse into the ambient relation E. Its image is full below each image point, as in Chapter 10. Let the indices enumerate distinct predecessors of k. Closure on each smaller predecessor set makes the corresponding point fixed by well-founded induction. The class of the enumeration then gives an extra predecessor at the image of k. The last hypothesis is ordinal comparability for just k and its image. No assertion of the existence of the class collapse is used in the code.
-/

theorem firstMovement (E : A → A → Prop) (k : A) (wf : WellFounded E)
    (ext : Worlds.Extensional E)
    (down : ∀ x y, E x y → E y k → E x k)
    (closed : ∀ a, E a k → U.ClosedUnder (Subtype (fun b => E b a)))
    (free : U.Free) (e : I → A) (inj : Function.Injective e)
    (indices : ∀ i, E (e i) k)
    (c : U.Power A → A) (iso : Worlds.Initial (U.liftRel E) E c)
    (compare : E k (c (U.diag k)) ∨ k = c (U.diag k) ∨ E (c (U.diag k)) k) :
    (∀ a, E a k → c (U.diag a) = a) ∧ E k (c (U.diag k)) := by
  have fixed : ∀ a, E a k → c (U.diag a) = a := by
    intro a
    apply wf.induction a
    intro b ih bk
    apply ext
    intro x
    constructor
    · intro hx
      obtain ⟨z, rfl⟩ := iso.below _ _ hx
      obtain ⟨t, tb, rfl⟩ := U.oldPredecessor E b (closed b bk) z
        ((iso.rel _ _).mp hx)
      rw [ih t tb (down _ _ tb bk)]
      exact tb
    · intro xb
      have h := (iso.rel _ _).mpr ((U.diagRelation E x b).mpr xb)
      rwa [ih x xb (down _ _ xb bk)] at h
  have below : E (c (U.pack e)) (c (U.diag k)) :=
    (iso.rel _ _).mpr (U.up (fun i _ => indices i) U.full)
  have outside : ¬ E (c (U.pack e)) k := by
    intro small
    have eq := iso.inj (fixed _ small)
    have big := (U.samePoint (fun _ => c (U.pack e)) e).mp eq
    obtain ⟨i, hi⟩ := U.hasPoint big
    exact free i (U.up (fun _ h => inj (h.symm.trans hi)) big)
  refine ⟨fixed, ?_⟩
  rcases compare with h | h | h
  · exact h
  · exact False.elim (outside (h.symm ▸ below))
  · exact False.elim (outside (down _ _ below h))

/-!
## Exercise with solution

**Exercise 13.1 · Where does the first gap appear?** Let E be a relation on A. A function f represents an element below the constant b. Suppose f has no large fiber. Can the set of predecessors of b have an indexing type for which U is closed under intersections?

**Hint.** Use the small-target calculation with the predicate of being a predecessor of b.

**Solution.** If closure held for that subtype, the old-predecessor lemma would identify the class of f with a constant class. Equality of classes would produce a large fiber. The contrapositive identifies the precise failure at κ. The identity has no large fiber, so closure fails for the indexing set of all its possible values.
-/

theorem firstGap (E : A → A → Prop) (b : A) (f : I → A)
    (below : U.liftRel E (U.pack f) (U.diag b))
    (small : ∀ a, ¬ U.large (fun i => f i = a)) :
    ¬ U.ClosedUnder (Subtype (fun x => E x b)) := by
  intro closed
  obtain ⟨a, _, eq⟩ := U.oldPredecessor E b closed (U.pack f) below
  exact small a ((U.samePoint _ _).mp eq)

end Measure


/-!
# 14. The least measurable cardinal

## Two ways to name an ordinal

Suppose a town moves every house one block east. A letter addressed to the house next door to yours will still reach the correct relative location if you and your neighbor both move. A letter addressed to the westernmost house has a different problem. It singles out a location by reference to the whole town. If the town itself stays put, that location cannot move with you.

The mathematical distinction is between naming an object with a parameter that moves and defining an object uniquely with no parameter. An elementary map transports both kinds of descriptions. In the second case the description received at the destination is exactly the one sent from the source. Even then there is one question left. Are the two descriptions evaluated in the same world?

**Lemma 14.1 · The fixed object test.** Suppose j is an elementary map from a structure to itself. If a is the unique object satisfying a formula with one free variable and no parameters, then j a equals a.

**Proof.** Apply elementarity to the formula at a. Its truth at a implies its truth at j a. Both statements concern the same structure. Uniqueness gives the result. In fact we needed only preservation of this one formula in the forward direction.

The next two lemmas separate the logical principle from its application to the syntax of Chapter 8. A test on objects is a predicate P. To express uniqueness we name its witness and require that any other success equal it.
-/

namespace Scott

variable {A : Type u}

theorem fixed (j : A → A) (P : A → Prop) (a : A)
    (witness : P a) (unique : ∀ b, P b → b = a)
    (preserves : ∀ b, P b → P (j b)) : j a = a :=
  unique (j a) (preserves a witness)

theorem fixedFormula (E : A → A → Prop) (j : A → A)
    (elementary : ∀ p : Formula 1, ∀ b : A,
      p.holds E (fun _ => j b) ↔ p.holds E (fun _ => b))
    (p : Formula 1) (a : A) (witness : p.holds E (fun _ => a))
    (unique : ∀ b : A, p.holds E (fun _ => b) → b = a) : j a = a :=
  fixed j (fun b => p.holds E (fun _ => b)) a witness unique
    (fun b => (elementary p b).mpr)

/-!
## Can a formula recognize measurability?

We need a single formula, independent of any choice of measure. Here is how to assemble it in the language of membership. The test for an ordinal was given in Chapter 13. A cardinal is an ordinal with no bijection to a smaller ordinal. To say it is uncountable, require it to be strictly above the first infinite ordinal, which is itself specified as the least nonzero limit ordinal.

A subset test quantifies over members of its first argument. An ordered pair of a and b is coded by the set whose elements are the singleton of a and the pair set containing a and b. This determines a as the unique element common to all members of the code. The union of the code then determines b, with b equal to a if that union has only one element. A function with domain d is a set of such pairs with precisely one output for each member of d and no other inputs. Injectivity and surjectivity are now statements about pairs.

For an uncountable cardinal x ask for a set U of subsets of x. Require the filter laws of Chapter 1, the decision of every subset of x, and exclusion of all singletons. Finally, for every ordinal α below x and every function from α into U, require the set of points of x lying in every value of that function to belong to U. This covers every family of size less than x by enumeration, including the empty family. Each instruction expands to a finite formula. Quantifying over α and the function at once replaces what might at first have looked like an infinite list of formulas.

Call the resulting test P. The test for being the least measurable cardinal is P applied to x together with the assertion that P fails at every member of x. It contains no symbol for a particular measure or cardinal. If it succeeds anywhere it succeeds uniquely, since ordinals are comparable. If there is any measurable cardinal μ, Separation on the successor of μ gives a nonempty set of measurable ordinals with a least element. No choice of a minimum from a proper class is needed.

## Moving to another world

Let κ be this least cardinal and take the embedding of Chapter 13 from V to M using a measure on κ. Let Q be the measurability test as evaluated by M. Elementarity tells us that j κ is the least ordinal passing Q. The ordinal κ belongs to M and lies strictly below j κ. It follows that Q fails at κ although P succeeds there.

This is a concrete disagreement about the very same ordinal. It would be a mistake to replace Q by P merely because M is transitive. When M tests the existence of a measure it can search only among its own sets. In particular, the search is not bounded by a shared set of candidates of the kind used in Chapter 9.
-/

def Least (r : A → A → Prop) (P : A → Prop) (a : A) : Prop :=
  P a ∧ ∀ b, r b a → ¬ P b

theorem disagreement (r : A → A → Prop) (P Q : A → Prop) (a b : A)
    (old : P a) (newLeast : Least r Q b) (moved : r a b) :
    P a ∧ ¬ Q a :=
  ⟨old, newLeast.2 a moved⟩

/-!
## Scott's theorem

**Theorem 14.2.** In ZFC, if a measurable cardinal exists, then V differs from L.

**Proof.** Choose the least measurable κ and a witnessing measure as above. Theorem 13.3 gives a map into an inner model M with κ strictly below j κ. By elementarity and the preceding test, M does not regard κ as measurable. If every set were constructible, Theorem 12.3 would put every set into M. Membership is the actual membership relation there. With the same objects and the same membership relation, evaluation of each formula gives the same answer, by induction on its construction. In particular the two tests of κ agree. This is a contradiction.

Equivalently, under the assumption V equals L the map would be an elementary map back to V. Lemma 14.1 would fix the least measurable, contradicting the strict movement. Neither proof assumes that an arbitrary measurable cardinal is uniquely definable. Passing to the least one is an essential move in this argument.

The formal statement below exposes the precise boundary of the verification. The hypotheses supply the stages inside a transitive part, the two tests, their agreement if that part contains everything, and the movement and leastness data. The conclusion exhibits an object outside all the stages. In the application those data come from the set-theoretic arguments above. The theorem in Lean works for set-sized types. It does not construct a proper-class elementary embedding or formalize all of ZFC.
-/

theorem omitted {D : Type v} (level : D → A) (E : A → A → Prop)
    (M : A → Prop) (transitive : Construction.TransitivePart E M)
    (internal : ∀ d, M (level d))
    (P Q : A → Prop) (agree : (∀ x, M x) → ∀ x, P x ↔ Q x)
    (a b : A) (old : P a) (newLeast : Least E Q b) (moved : E a b) :
    ∃ x, ¬ M x ∧ ∀ d, ¬ E x (level d) := by
  have bad := disagreement E P Q a b old newLeast moved
  have partialWorld : ¬ ∀ x, M x := fun all =>
    bad.2 ((agree all a).mp bad.1)
  obtain ⟨x, hx⟩ := Classical.not_forall.mp partialWorld
  exact ⟨x, hx, fun d h => hx (transitive x _ h (internal d))⟩

/-!
## Exercises with solutions

**Exercise 14.1 · Test the parameters.** In the structure with two points and an empty binary relation, describe one point uniquely using a parameter. Explain how a map preserving all formulas can still move that point.

**Hint.** Compare the original parameter with its image under the swap.

**Solution.** Use the formula saying that the input equals the parameter. Take the parameter to be the first point. Interchanging the two points preserves equality and the empty relation. It also preserves every formula by the induction in Chapter 11. The new parameter is the second point, so uniqueness holds at both ends without fixing the original point. The computation in Lemma 14.1 would try to apply uniqueness with two different parameters.

The two tests in this calculation are the equality formula with its original parameter and the same formula with the parameter interchanged. Each has a unique solution. The solutions differ.
-/

theorem movingName (b : Bool) :
    ((Formula.eq (n := 2) 0 1).holds (fun _ _ : Bool => False)
      (Fin.cases b (fun _ => false)) ↔ b = false) ∧
    ((Formula.eq (n := 2) 0 1).holds (fun _ _ : Bool => False)
      (Fin.cases b (fun _ => true)) ↔ b = true) ∧
    false ≠ true :=
  ⟨Iff.rfl, Iff.rfl, by decide⟩

/-!
**Exercise 14.2 · A missing witness.** Prove that every witness in V to the measurability of the least measurable κ lies outside the corresponding inner model M in the proof of Theorem 14.2. Simply observing that power sets can differ between inner models will not settle the question.

**Hint.** Suppose such a measure belongs to M. First determine what this implies for subsets of κ that it declares large. Then consider their complements.

**Solution.** If U belongs to M, every member of U belongs to M by transitivity. Every subset of κ in V is either a member of U or the complement in κ of a member of U. In the second case Separation in M constructs that complement correctly. Thus all those subsets are in M. The ordinal κ is still an uncountable cardinal there, since a counterexample bijection in M would also be one in V. The ultrafilter tests are now correct in M. For completeness, every internal short sequence is an actual short sequence, and its intersection computed in M is the actual intersection by the bounded membership test. Thus M would recognize U as a witness, a contradiction. This reasoning says nothing about arbitrary ultrafilters which lack the stated completeness or freeness.

Here is the subset calculation in isolation. The predicate inside represents those subsets present in the smaller world. Closure under relative complements and access to every winning set suffice.
-/

theorem allSubsets (U : Measure A) (inside : (A → Prop) → Prop)
    (wins : ∀ X, U.large X → inside X)
    (complement : ∀ X, inside X → inside (fun a => ¬ X a)) :
    ∀ X, inside X := by
  classical
  intro X
  by_cases big : U.large X
  · exact wins X big
  · have h := complement _ (wins _ ((U.neg X).mpr big))
    have e : (fun a => ¬ ¬ X a) = X := by
      funext a
      apply propext
      exact Classical.not_not
    rw [e] at h
    exact h

/-!
**Exercise 14.3 · Locate a missing level.** In the abstract setting of the last theorem, suppose in addition that every object of the ambient domain belongs to some stage. Derive the contradiction without first choosing a missing object.

**Hint.** Apply the last lemma of Chapter 12 to the transitive part.

**Solution.** For an arbitrary x use a stage containing it. The stage is internal, and transitivity gives membership of x in M. This proves the antecedent of agreement. The old test now forces the new test to succeed at a, contradicting leastness at b. The conclusion uses no induction because stage membership was already given.
-/

theorem incompatible {D : Type v} (level : D → A) (E : A → A → Prop)
    (M : A → Prop) (transitive : Construction.TransitivePart E M)
    (internal : ∀ d, M (level d)) (exhaust : ∀ x, ∃ d, E x (level d))
    (P Q : A → Prop) (agree : (∀ x, M x) → ∀ x, P x ↔ Q x)
    (a b : A) (old : P a) (newLeast : Least E Q b) (moved : E a b) :
    False := by
  have all := Construction.noOmissions level E M transitive internal exhaust
  exact newLeast.2 a moved ((agree all a).mp old)

end Scott


/-!
# 15. Finding a normal measure

## A map that changes the vote

At the end of Chapter 13 the identity function left us with a small mystery. Its class collapses to an ordinal at least κ and below j κ. For a normal measure that ordinal is exactly κ. If we begin with any witness to measurability, can we rearrange the votes so that the identity lands at the earliest possible place?

To see what rearrangement means, let U be an ultrafilter on I and let g map I into J. Put a rule W on J by declaring a subset B large for W precisely when the set of indices whose g-value belongs to B is large for U. We call W the pushforward of U by g. In the example of a principal vote at 3, mapping a natural number to its parity moves the vote to odd. Every preimage of a set that contains odd contains 3, and every preimage of a set missing odd misses 3.

**Proposition 15.1.** The pushforward is an ultrafilter. It inherits closure under intersections of each size for which U has that closure. It is free exactly when no fiber of g is large.

**Proof.** The preimage of the whole space is the whole space. Preimages preserve inclusions, commute with complements, and turn intersections into intersections of preimages, even for an infinite family. This proves the first two assertions by applying the corresponding laws of U. The preimage of a singleton is the corresponding fiber, proving the last assertion. In particular, pushing by a constant can destroy freeness, despite preserving completeness.
-/

namespace Measure

universe w

variable {I : Type u} {J : Type v} (U : Measure I)

def push (g : I → J) : Measure J where
  large B := U.large (fun i => B (g i))
  full := U.full
  up h a := U.up (fun i => h (g i)) a
  meet a b := U.meet a b
  neg B := U.neg (fun i => B (g i))

theorem pushClosed {K : Type w} (g : I → J) (h : U.ClosedUnder K) :
    (U.push g).ClosedUnder K :=
  fun A large => h (fun k i => A k (g i)) large

theorem pushFree (g : I → J) :
    (U.push g).Free ↔ ∀ a, U.pack g ≠ U.diag a := by
  constructor
  · intro free a eq
    exact free a ((U.samePoint _ _).mp eq)
  · intro h a fiber
    exact h a ((U.samePoint _ _).mpr fiber)

/-!
## Minimal does not mean least

We need a way to find a good function without guessing its values. Call a point of the ultrapower new when it is different from every constant class. Identity provides a new point if U is free. Our plan is to find a new point whose predecessors are all old.

For a relation R and a subset S, an element of S is minimal in S when no element of S lies strictly below it in R. If two isolated points have no arrows, both are minimal, and neither is below the other. To speak of the least element uses additional order structure. The calculation about regressive functions will need minimality alone.

**Lemma 15.2.** For a relation with no infinite descent, every nonempty subset contains a minimal point, assuming choice.

**Proof.** Suppose otherwise. From each member of the subset choose another member below it. The chosen predecessor now defines a function on the subset. Start with any member and iterate the function. At every step we descend, contradicting the hypothesis. Choosing the function before iterating keeps the recursion on the natural numbers entirely ordinary.

The subtype in the proof stores a point together with evidence of membership. In particular the predecessor operation cannot leave the chosen subset. The equality defining the next term of the sequence is built into recursion.
-/

theorem minimalPoint {A : Type v} {r : A → A → Prop} (wf : NoDescent r)
    (S : A → Prop) (start : ∃ a, S a) :
    ∃ a, S a ∧ ∀ b, r b a → ¬ S b := by
  classical
  obtain ⟨a, ha⟩ := start
  apply Classical.byContradiction
  intro none
  have lower (x : Subtype S) : ∃ y : Subtype S, r y.val x.val := by
    apply Classical.byContradiction
    intro bad
    exact none ⟨x.val, x.property, fun b h hb => bad ⟨⟨b, hb⟩, h⟩⟩
  obtain ⟨step, drops⟩ := Classical.skolem.mp lower
  let chain : Nat → Subtype S := fun n =>
    Nat.rec (motive := fun _ => Subtype S) ⟨a, ha⟩ (fun _ x => step x) n
  exact wf (fun n => (chain n).val) (fun n => drops (chain n))

/-!
## Replacing the identity

**Theorem 15.3 · Normalization.** Let U be a free, countably complete ultrafilter on I. Let r be a relation on I with no infinite descent. Some function g from I to I pushes U to a free ultrafilter satisfying diagonal intersection for r.

**Proof.** Chapter 7 transfers absence of infinite descent to the lifted relation on the ultrapower of I. Apply Lemma 15.2 to the new points. Choose a representative g of a minimal new point. By Proposition 15.1 its pushforward W is free.

Let f point strictly backward on a W-large set. Translate this statement into the language of U. For a U-large set of indices i, the point f applied to g i is below g i. Thus the class of the composite lies below the class of g. By minimality it is old. Consequently on a U-large set this composite has some fixed value a. The definition of W translates that back to saying that f has value a on a W-large set. We have proved pressing down. The equivalence in Chapter 4 gives diagonal intersection.

Notice where completeness was spent. It supplied the minimal new point. After that single use, the proof consists entirely of changing between three descriptions of the same large sets.
-/

theorem normalize (r : I → I → Prop) (ground : NoDescent r)
    (free : U.Free) (countable : U.ClosedUnder Nat) :
    ∃ g : I → I, (U.push g).Free ∧ (U.push g).Diagonal r := by
  classical
  let fresh := fun z : U.Power I => ∀ a : I, z ≠ U.diag a
  have start : ∃ z, fresh z := ⟨U.pack (fun i => i), U.identityIsNew free⟩
  obtain ⟨z, hz, minimal⟩ :=
    minimalPoint (U.descentTransfer countable ground) fresh start
  obtain ⟨g, rfl⟩ := U.representative z
  refine ⟨g, (U.pushFree g).mpr hz, (U.push g).diagonalOfPress ?_⟩
  intro f reg
  have below : U.liftRel r (U.pack (fun i => f (g i))) (U.pack g) :=
    (U.relationTest r _ _).mpr reg
  apply Classical.byContradiction
  intro noFiber
  apply minimal _ below
  intro a eq
  exact noFiber ⟨a, (U.samePoint _ _).mp eq⟩

/-!
## From uncountability to countable completeness

**Corollary 15.4.** Every measurable cardinal carries a normal measure.

**Proof.** Apply Theorem 15.3 with the ordinal order. The natural numbers have smaller cardinality by uncountability, so the starting measure is countably complete. The new measure is free and normal, and it remains κ-complete by Proposition 15.1. This proves the conclusion without assuming that a given witness was normal.

For the type formulation we lift the natural numbers to the same universe as I. This merely changes their type label. If there were an injection into the lifted copy, forgetting the label would give an injection into the natural numbers. For an intersection indexed by natural numbers, put the same sets at the corresponding lifted indices, apply completeness there, and read off the result.
-/

theorem countableOfData (data : U.MeasurableData) : U.ClosedUnder Nat := by
  have small : Small I (ULift.{u} Nat) := by
    intro f inj
    apply data.uncountable (fun i => (f i).down)
    intro a b h
    exact inj (ULift.ext h)
  intro A big
  have h := data.complete _ small (fun n => A n.down) (fun n => big n.down)
  exact U.up (fun _ all n => all ⟨n⟩) h

theorem normalWitness (data : U.MeasurableData)
    (r : I → I → Prop) (ground : NoDescent r) :
    ∃ g : I → I, (U.push g).MeasurableData ∧ (U.push g).Diagonal r := by
  obtain ⟨g, free, normal⟩ :=
    U.normalize r ground data.free (U.countableOfData data)
  exact ⟨g, ⟨data.uncountable, free,
    fun _ small => U.pushClosed g (data.complete _ small)⟩, normal⟩


/-!
## Exercises with solutions

**Exercise 15.1 · Losing the index.** Give an index map for which pushing the measure forward would destroy freeness. What happens if the representative is changed on a small set?

**Hint.** Try a map with a one-point range. Decide whether the vote can detect the exceptional indices.

**Solution.** Map every index to a fixed a. The singleton of a has the whole domain as preimage, so its pushforward is principal. Changing the values on a small set does not help. Each preimage agrees with the original preimage off that set, so it receives the same vote by the replacement rule of Chapter 1. More generally the pushforward depends only on the class of the function.
-/

theorem samePush (g h : I → J) (eq : U.pack g = U.pack h) (B : J → Prop) :
    (U.push g).large B ↔ (U.push h).large B :=
  U.replaceOn ((U.samePoint _ _).mp eq) (fun _ e => by rw [e])

theorem constantWins (b : J) (S : J → Prop) :
    (U.push (fun _ => b)).large S ↔ S b := U.constant (S b)

/-!
**Exercise 15.2 · A measure that needs no change.** Assume U is free and normal. Show that the identity class is already minimal among new points. Does this show it is the unique minimal point for every relation r?

**Hint.** Translate an arrow into the identity class back into a comparison at individual indices.

**Solution.** A predecessor is represented by some f regressive on a large set. Normality makes f constant on a large set, so it is old. The identity class is new by freeness. For the empty relation every point is minimal. In that case take a free ultrafilter on the natural numbers as given. Both identity and successor have singleton or empty fibers and hence give new points. They never agree, so they give distinct ones. The relation, not the cardinality of the underlying set, is responsible for the failure of uniqueness.
-/

theorem identityMinimal (r : I → I → Prop) (d : U.Diagonal r)
    (z : U.Power I) (below : U.liftRel r z (U.pack (fun i => i))) :
    ∃ a, z = U.diag a := by
  obtain ⟨f, rfl⟩ := U.representative z
  obtain ⟨a, ha⟩ := U.pressOfDiagonal d f ((U.relationTest r _ _).mp below)
  exact ⟨a, (U.samePoint _ _).mpr ha⟩

/-!
# 16. Two ultrapowers and one comparison

## The arrow goes backward

Normalization produced a second ultrafilter. What became of the elementary map attached to the first one? We can answer without choosing collapse maps and without mentioning ordinals. Fix a nonempty structure A with a binary relation E. Let g send I to J and let W be the pushforward of U by g.

A point of the ultrapower by W has a representative f from J to A. To get a point of the ultrapower by U, precompose f with g. The resulting function sends i to f applied to g i. Denote the induced map on classes by k. It goes from the W structure to the U structure, in the direction opposite to the map on indices.

For example, let g read only the first coordinate of a pair. A row indexed by first coordinates becomes an array which is constant across each row of fixed first coordinate. This may seem to leave out much of the original array space. The actual question is how much survives after identifying arrays that agree on a large set.

**Proposition 16.1.** The map k is well defined and injective. It sends the diagonal copy of each object to its diagonal copy and the identity class on J to the class of g.

**Proof.** Two functions f and h agree on a W-large set exactly when the preimage of their agreement set is U-large. That preimage is the agreement set of the composites. The forward implication makes k well defined and the reverse proves injectivity. Precomposing a constant leaves the value unchanged. Precomposing the identity returns g.
-/

variable {A : Type w}

def factor (g : I → J) : (U.push g).Power A → U.Power A :=
  Quotient.lift (fun f => U.pack (fun i => f (g i))) (by
    intro f h e
    exact (U.samePoint _ _).mpr e)

theorem factorRow (g : I → J) (f : J → A) :
    U.factor g ((U.push g).pack f) = U.pack (fun i => f (g i)) := rfl

theorem factorInjective (g : I → J) :
    Function.Injective (U.factor (A := A) g) := by
  intro x y eq
  obtain ⟨f, rfl⟩ := (U.push g).representative x
  obtain ⟨h, rfl⟩ := (U.push g).representative y
  rw [factorRow, factorRow] at eq
  exact ((U.push g).samePoint f h).mpr ((U.samePoint _ _).mp eq)

theorem factorDiagonal (g : I → J) (a : A) :
    U.factor g ((U.push g).diag a) = U.diag a := rfl

theorem factorSeed (g : I → J) :
    U.factor g ((U.push g).pack (fun j => j)) = U.pack g := rfl

/-!
## All formulas, including those with witnesses

**Theorem 16.2.** The comparison k is elementary for the language of Chapter 8.

**Proof.** Choose a representing function for every entry of a finite tuple in the W ultrapower. For a fixed formula let B consist of all j in J where the formula holds of the column at j. By Łoś's theorem the formula holds of the tuple precisely when B is W-large. The columns for the image tuple at indices i are the original columns at g i. Consequently the success set for the image tuple is precisely the preimage of B. It is U-large exactly when B is W-large. Apply Łoś's theorem once more, this time in the U ultrapower.

In particular, if a witness exists on the U side for parameters in the image of k, a witness can be found in the image. This does not require pulling back the particular witness first presented to us. The distinction matters whenever k misses a point.
-/

theorem factorElementary {n : Nat} (g : I → J) (E : A → A → Prop)
    (d : A) (p : Formula n) (t : Fin n → (U.push g).Power A) :
    p.holds (U.liftRel E) (fun a => U.factor g (t a)) ↔
      p.holds ((U.push g).liftRel E) t := by
  obtain ⟨s, hs⟩ := Classical.skolem.mp (fun a => (U.push g).representative (t a))
  have eq : (U.push g).classes s = t := funext hs
  rw [← eq]
  exact (U.los E d p (fun a i => s a (g i))).trans
    (((U.push g).los E d p s).symm)

/-!
## Exactly when information is lost

A left inverse of g is a function h from J to I with h applied to g i equal to i. For a left inverse modulo U we require this equality only on a U-large set.

**Theorem 16.3.** The following conditions are equivalent. First, the comparison on the domain I reaches the identity class. Second, g has a left inverse modulo U. Third, g is injective on some U-large set. When these conditions hold the comparison is onto for every domain A.

**Proof.** Reaching the identity means some h from J to I has composite with g equal to the identity on a large set, exactly the second condition. On that set the equality of two g-values forces equality of the original indices after application of h. This gives the third condition.

Conversely, suppose g is injective on a large set S. For each value in its image on S, return its unique preimage there. Elsewhere return a fixed point of S, which exists because S is large. This supplies a left inverse modulo U, and therefore a preimage for the identity class. For an arbitrary function f on I, take the class of the function on J sending j to f applied to h j. Its image under the comparison agrees with f wherever h undoes g, so it represents precisely the desired point.

A useful feature of this proof is that the test uses one carefully chosen point in one ultrapower. Surjectivity everywhere follows from that test.
-/

def Undo (g : I → J) : Prop := ∃ h : J → I, U.large (fun i => h (g i) = i)

def Thin (g : I → J) : Prop :=
  ∃ S, U.large S ∧ ∀ a b, S a → S b → g a = g b → a = b

theorem reachesIdentity (g : I → J) :
    (∃ z, U.factor g z = U.pack (fun i => i)) ↔ U.Undo g := by
  constructor
  · rintro ⟨z, eq⟩
    obtain ⟨h, rfl⟩ := (U.push g).representative z
    rw [factorRow] at eq
    exact ⟨h, (U.samePoint _ _).mp eq⟩
  · rintro ⟨h, good⟩
    exact ⟨(U.push g).pack h, (U.samePoint _ _).mpr good⟩

theorem undoIffThin (g : I → J) : U.Undo g ↔ U.Thin g := by
  classical
  constructor
  · rintro ⟨h, good⟩
    exact ⟨_, good, fun _ _ ha hb e => ha.symm.trans ((congrArg h e).trans hb)⟩
  · rintro ⟨S, big, inj⟩
    obtain ⟨d, _⟩ := U.hasPoint big
    let h (j : J) := if e : ∃ a, S a ∧ g a = j then e.choose else d
    refine ⟨h, U.up ?_ big⟩
    intro i si
    have ex : ∃ a, S a ∧ g a = g i := ⟨i, si, rfl⟩
    unfold h
    rw [dite_eq_left ex]
    exact inj _ _ ex.choose_spec.1 si ex.choose_spec.2

theorem ontoFactor (g : I → J) (undo : U.Undo g) (x : U.Power A) :
    ∃ z, U.factor g z = x := by
  obtain ⟨f, rfl⟩ := U.representative x
  obtain ⟨h, good⟩ := undo
  refine ⟨(U.push g).pack (fun j => f (h j)), ?_⟩
  rw [factorRow]
  exact (U.samePoint _ _).mpr (U.up (fun _ e => congrArg f e) good)


/-!
## Exercises with solutions

**Exercise 16.1 · A missing point.** Suppose U is free and g is constant with value a. Describe the range of k on the domain I and give a point outside that range.

**Hint.** What remains of a function after precomposition with a constant?

**Solution.** Every composite has constant value f a, so every image point is old. Every old point is hit by a constant row. The identity class is new because all its fibers are singletons. It therefore lies outside the range. For a principal starting vote the last argument would fail.
-/

theorem constantMiss (free : U.Free) (a : J)
    (z : (U.push (fun _ => a)).Power I) :
    U.factor (fun _ => a) z ≠ U.pack (fun i => i) := by
  obtain ⟨f, rfl⟩ := (U.push (fun _ => a)).representative z
  exact (U.identityIsNew free (f a)).symm

theorem constantRange (a : J) (x : U.Power A) :
    (∃ z, U.factor (fun _ => a) z = x) ↔ ∃ b, U.diag b = x := by
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨f, rfl⟩ := (U.push (fun _ => a)).representative z
    exact ⟨f a, rfl⟩
  · rintro ⟨b, rfl⟩
    exact ⟨(U.push (fun _ => a)).diag b, rfl⟩

/-!
**Exercise 16.2 · A dichotomy for normal measures.** Let U be normal for a strict linear order. Show that every function g on the indices is either constant on a large set or injective on a large set. Deduce that a free pushforward gives a surjective comparison on every domain. Could the two alternatives both hold for a free U?

**Hint.** Color a pair according to whether the two values of g agree. The order is used to compare any two distinct indices.

**Solution.** Chapter 4 supplies a large homogeneous set H. If the common color is agreement, choose a point a of H. Every member of H either equals a or is comparable with a in one direction, so its value equals g a. Otherwise two distinct points of H cannot share a value, since the earlier and later points would then receive the agreement color. This proves the dichotomy. The first outcome makes the pushforward principal. For a free pushforward the second outcome must hold and Theorem 16.3 applies.

If both outcomes held, intersect the two large sets. The intersection is large but has at most one point. Taking a point in it, upward closure would make that singleton large, contrary to freeness. The proof below assumes only that distinct points can be compared in at least one direction.
-/

theorem constantOrThin (r : I → I → Prop) (d : U.Diagonal r)
    (compare : ∀ a b, a = b ∨ r a b ∨ r b a) (g : I → J) :
    (∃ j, U.large (fun i => g i = j)) ∨ U.Thin g := by
  classical
  obtain ⟨H, big, color, same⟩ :=
    U.homogeneousPairs d (fun a b => g a = g b)
  by_cases c : color
  · obtain ⟨a, ha⟩ := U.hasPoint big
    left
    refine ⟨g a, U.up ?_ big⟩
    intro b hb
    rcases compare b a with e | h | h
    · exact congrArg g e
    · exact (same b a hb ha h).mpr c
    · exact ((same a b ha hb h).mpr c).symm
  · right
    refine ⟨H, big, ?_⟩
    intro a b ha hb eq
    rcases compare a b with e | h | h
    · exact e
    · exact False.elim (c ((same a b ha hb h).mp eq))
    · exact False.elim (c ((same b a hb ha h).mp eq.symm))

theorem normalFactorOnto (r : I → I → Prop) (d : U.Diagonal r)
    (compare : ∀ a b, a = b ∨ r a b ∨ r b a) (g : I → J)
    (free : (U.push g).Free) (x : U.Power A) :
    ∃ z, U.factor g z = x := by
  rcases U.constantOrThin r d compare g with ⟨j, fiber⟩ | thin
  · exact False.elim (free j fiber)
  · exact U.ontoFactor g ((U.undoIffThin g).mpr thin) x

theorem thinExcludesConstant (free : U.Free) (g : I → J) (thin : U.Thin g)
    (b : J) : ¬ U.large (fun i => g i = b) := by
  intro fiber
  obtain ⟨S, big, injects⟩ := thin
  have bothLarge := U.meet big fiber
  obtain ⟨a, sa, ga⟩ := U.hasPoint bothLarge
  exact free a (U.up (fun i h => injects i a h.1 sa (h.2.trans ga.symm)) bothLarge)

/-!
**Exercise 16.3 · Two successive changes of index.** Push first along g from I to J and then along h from J to K. Compare the two resulting maps on ultrapowers with the comparison for the composite.

**Hint.** Take the preimage of a single test set in two steps, then repeat with one representative.

**Solution.** A subset of K is large after the two changes exactly when its preimage under h has large preimage under g. This is the preimage under the composite. For a representative f on K, both ways of moving back produce the function sending i to f applied to h applied to g i. The order of the two comparison maps reverses the order of the index maps. This explains why keeping track of source and target mattered throughout the chapter.
-/

theorem twoChanges {K : Type v} (g : I → J) (h : J → K)
    (x : ((U.push g).push h).Power A) :
    U.factor g ((U.push g).factor h x) = U.factor (fun i => h (g i)) x := by
  obtain ⟨f, rfl⟩ := ((U.push g).push h).representative x
  rfl


/-!
# 17. Taking two votes in succession

## Rows before columns

Chapter 16 left open a natural question about a projection. If the index consists of a pair and we remember only one coordinate, is the lost coordinate really lost in the ultrapower? To answer we need an ultrafilter on pairs. There is a particularly useful construction in which we can see exactly what each coordinate contributes.

Take ultrafilters U on I and W on J. To test a subset S of the Cartesian product, first fix i and ask W whether the row of j with the pair (i,j) in S is large. Collect the rows receiving a yes. If this collection is large for U, declare S large. Call the resulting rule the ordered product of U and W, with U outside. It is also called the Fubini product. Thinking of the large-set test as a quantifier, we have put one quantifier inside another.

Suppose first U is principal at i₀. The decision reduces to the decision of W on row i₀. If instead W is principal at j₀, only the column j₀ matters. With both principal we test just the pair (i₀,j₀). It is tempting to conclude from these examples that voting by columns first will always produce the same result. Infinite index sets have a surprise in store.

**Proposition 17.1.** The ordered product is an ultrafilter. Its projections recover the two original ultrafilters.

**Proof.** Every row of the whole space wins. Increasing the tested subset increases every row, so the set of winning rows can only grow. In an intersection a row wins exactly when both original rows win. Apply the same intersection law to the outer vote. Complementing the subset reverses every row vote, and complementing the collection of winning rows reverses the outer vote.

A test restricted to the first coordinate gives either a full or an empty row for each i, according to the truth of the test at i. The outer vote is therefore exactly U applied to that test. A test restricted to the second coordinate gives the same row for every i. Its inner answer survives the outer vote unchanged.
-/

def product (W : Measure J) : Measure (I × J) where
  large S := U.large (fun i => W.large (fun j => S (i,j)))
  full := (U.constant _).mpr W.full
  up h a := U.up (fun i hi => W.up (fun j => h (i,j)) hi) a
  meet a b := U.up (fun _ h => W.meet h.1 h.2) (U.meet a b)
  neg S := by
    change U.large (fun i => W.large (fun j => ¬ S (i,j))) ↔
      ¬ U.large (fun i => W.large (fun j => S (i,j)))
    simp only [W.neg, U.neg]

theorem firstVote (W : Measure J) (S : I → Prop) :
    ((U.product W).push Prod.fst).large S ↔ U.large S := by
  change U.large (fun i => W.large (fun _ => S i)) ↔ U.large S
  simp only [W.constant]

theorem secondVote (W : Measure J) (S : J → Prop) :
    ((U.product W).push Prod.snd).large S ↔ W.large S :=
  U.constant (W.large S)

/-!
## How much completeness survives?

**Theorem 17.2.** For each index set K, the product is closed under K-indexed intersections if and only if both factors are.

**Proof.** Push a closed product along either projection and use Chapter 15 and Proposition 17.1. For the converse let each of the given sets win the product vote. For each test, the rows winning that test form a U-large set. By closure of U we can restrict to a single U-large set of rows on which every test wins. Within each such row, apply closure of W to the columns. The intersection wins there, and hence on a U-large set of rows. This is exactly a product vote for the intersection.

The order of these two uses of completeness is important. We did not demand that one collection of columns work simultaneously for every winning row. Each row can keep its own large subset of columns.
-/

theorem productClosed (W : Measure J) (K : Type w) :
    (U.product W).ClosedUnder K ↔ U.ClosedUnder K ∧ W.ClosedUnder K := by
  constructor
  · intro h
    constructor
    · intro B big
      exact (U.firstVote W _).mp
        ((U.product W).pushClosed Prod.fst h B
          (fun k => (U.firstVote W _).mpr (big k)))
    · intro B big
      exact (U.secondVote W _).mp
        ((U.product W).pushClosed Prod.snd h B
          (fun k => (U.secondVote W _).mpr (big k)))
  · rintro ⟨outer, inner⟩ B big
    have rows := outer (fun k i => W.large (fun j => B k (i,j))) big
    exact U.up (fun i hi => inner (fun k j => B k (i,j)) hi) rows

/-!
## A triangle that distinguishes the order

Let the two factors now be the same free κ-complete measure on a measurable cardinal κ. Take the subset of the square where the first coordinate is strictly below the second. Every row contains a final segment and wins. Each column is a bounded initial segment and loses. The two possible orders of voting give opposite answers.

**Proposition 17.3.** Suppose r is an asymmetric relation and for each i the set of j with r i j is large. The product of U with itself declares the relation large and its transpose small.

**Proof.** All rows win by assumption. In the transposed test each row is disjoint from the corresponding original row by asymmetry. No such row can win. Equivalently the entire transposed set lies in the complement of an already winning set. For the ordinal order the assumption follows from uniformity, since the complement of a final segment has smaller cardinality.
-/

theorem triangle (r : I → I → Prop) (tails : ∀ i, U.large (r i))
    (asym : ∀ i j, r i j → ¬ r j i) :
    (U.product U).large (fun z => r z.1 z.2) ∧
      ¬ (U.product U).large (fun z => r z.2 z.1) := by
  have front : (U.product U).large (fun z => r z.1 z.2) :=
    U.up (fun i _ => tails i) U.full
  refine ⟨front, ?_⟩
  intro back
  obtain ⟨z, h, k⟩ := (U.product U).hasPoint ((U.product U).meet front back)
  exact asym _ _ h k

/-!
## When can the order be reversed?

**Theorem 17.4.** If U is closed under intersections indexed by J, the two orders of voting agree for every subset of I times J. No completeness assumption on W beyond the ultrafilter laws is required.

**Proof.** For a test S mark a column j when U declares that column large. The simultaneous decisions of Proposition 3.2 give a U-large set of rows matching this entire pattern. On those rows the answer of W is fixed. It is precisely the answer of W on the set of marked columns. The outer vote of U therefore returns that answer, which is also obtained by testing columns with U first.

For instance, a countably complete vote on one axis commutes with an arbitrary vote on an axis indexed by the natural numbers. In the triangular counterexample both axes have size κ. Closure at that particular size is exactly what Exercise 2.1 ruled out.
-/

theorem commute (W : Measure J) (h : U.ClosedUnder J) (S : I × J → Prop) :
    (U.product W).large S ↔ (W.product U).large (fun z => S (z.2,z.1)) := by
  let pattern := fun j => U.large (fun i => S (i,j))
  have good : U.large (fun i => ∀ j, S (i,j) ↔ pattern j) :=
    h _ (fun j => U.agreesWithVote (fun i => S (i,j)))
  change U.large (fun i => W.large (fun j => S (i,j))) ↔ W.large pattern
  refine Iff.trans (U.replaceOn good ?_) (U.constant (W.large pattern))
  intro i hi
  exact W.replaceOn W.full (fun j _ => hi j)

/-!
## Exercises with solutions

**Exercise 17.1 · An invisible graph.** Assume W is free. Prove that the graph of any function from I into J is small in the product. Deduce that the comparison obtained from the first projection misses the class of the second projection on the domain J.

**Hint.** Describe a representative in the range of that comparison without using the word quotient.

**Solution.** The graph has exactly one point in each row, so every row loses. An image representative must depend on the first coordinate alone. If its value is f i, the set where it agrees with the second projection is the graph of f. That set is small, ruling out equality of classes. Thus even a surjective map on index sets may induce a comparison missing a point.
-/

theorem graphSmall (W : Measure J) (free : W.Free) (f : I → J) :
    ¬ (U.product W).large (fun z => z.2 = f z.1) := by
  intro big
  obtain ⟨i, row⟩ := U.hasPoint (A := fun i => W.large (fun j => j = f i)) big
  exact free _ row

theorem lostCoordinate (W : Measure J) (free : W.Free)
    (z : ((U.product W).push Prod.fst).Power J) :
    (U.product W).factor Prod.fst z ≠ (U.product W).pack Prod.snd := by
  obtain ⟨f, rfl⟩ := ((U.product W).push Prod.fst).representative z
  rw [factorRow]
  intro eq
  exact U.graphSmall W free f (((U.product W).samePoint _ _).mp eq.symm)

/-!
**Exercise 17.2 · Recovering a column.** If W is principal at b, show that the first projection comparison is onto on every domain. Identify a left inverse modulo the product.

**Hint.** Send a first coordinate back to the one pair whose second coordinate is b.

**Solution.** The proposed map returns (i,b). Its composite after projection agrees with the identity throughout the column with second coordinate b. The product declares that column large by Proposition 17.1. Hence the projection has a left inverse modulo the product. Theorem 16.3 gives surjectivity. Together with Exercise 17.1 this gives an exact criterion, since an ultrafilter which is not free contains a singleton.
-/

theorem regainCoordinate (W : Measure J) (b : J) (point : W.large (fun j => j = b))
    (x : (U.product W).Power A) :
    ∃ z, (U.product W).factor Prod.fst z = x := by
  apply (U.product W).ontoFactor
  refine ⟨fun i => (i,b), ?_⟩
  have col := (U.secondVote W (fun j => j = b)).mpr point
  exact (U.product W).up (fun z h => Prod.ext rfl (Eq.symm h)) col


theorem projectionCriterion (W : Measure J) :
    (∀ x : (U.product W).Power J, ∃ z, (U.product W).factor Prod.fst z = x) ↔
      ∃ b, W.large (fun j => j = b) := by
  constructor
  · intro onto
    obtain ⟨z, hz⟩ := onto ((U.product W).pack Prod.snd)
    apply Classical.byContradiction
    intro none
    exact U.lostCoordinate W (fun b big => none ⟨b, big⟩) z hz
  · rintro ⟨b, hb⟩ x
    exact U.regainCoordinate W b hb x

/-!
# 18. Reading a product as an iteration

## Two descriptions of the same array

Start with a structure A carrying a binary relation E. There are now two ways to use our pair of ultrafilters. We may form the ultrapower on the whole grid by the product of U with W. Or we may first take the ultrapower by W and use the resulting structure as the domain for an ultrapower by U. To see why these yield the same structure, imagine a spreadsheet with entries in A. The first construction regards the spreadsheet as one function. The second regards it as a list of rows, each already considered up to W-agreement.

One subtlety deserves attention. Two spreadsheets can agree on a large set without having a large rectangle of agreement. Take the triangle of Chapter 17. It is large. Yet no rectangle with both sides large can be contained in it. A point in the intersection of the two sides would put a diagonal pair into the rectangle. The correct test permits the large set of columns to change with the row.

**Lemma 18.1 · The row test.** Two arrays represent the same point of the product ultrapower exactly when the functions assigning to each row its W-class represent the same point of the iterated ultrapower.

**Proof.** Equality of the two points on the right requires a U-large set of indices where the two row classes are equal. At a fixed index i, equality of the rows as classes requires a W-large set of columns where the two entries agree. The combination of these two tests is precisely the definition of product largeness for the set of agreeing pairs.

The code uses the name rows for this intermediate function. The statement of the lemma compares equality before and after taking classes twice.
-/

def rows (W : Measure J) (f : I × J → A) : I → W.Power A :=
  fun i => W.pack (fun j => f (i,j))

theorem rowTest (W : Measure J) (f h : I × J → A) :
    (U.product W).pack f = (U.product W).pack h ↔
      U.pack (rows W f) = U.pack (rows W h) := by
  rw [(U.product W).samePoint, U.samePoint]
  exact U.replaceOn U.full (fun i _ => (W.samePoint _ _).symm)

/-!
## The comparison is a bijection

**Proposition 18.2.** Sending an array class to the class of its row classes defines a bijection from the product ultrapower to the iterated ultrapower.

**Proof.** Lemma 18.1 gives well-definedness in one direction and injectivity in the other. For surjectivity take a point on the iterated side. Choose a representative s assigning a W-class to each i. For each i choose a function representing s i. Now assemble one array by taking its entry at (i,j) to be the value at j of the chosen function at i. Its row classes are precisely the values of s. Thus its image is the given point.

This is a useful place to audit choice. Selecting a representative for one specified point uses the definition of the quotient. Selecting representatives simultaneously for all the rows uses choice for an I-indexed family. We neither specify a canonical selection nor need one for the definition of the forward map.
-/

def byRows (W : Measure J) : (U.product W).Power A → U.Power (W.Power A) :=
  Quotient.lift (fun f => U.pack (rows W f)) (by
    intro f h e
    exact (U.rowTest W f h).mp (((U.product W).samePoint f h).mpr e))

theorem byRowsPack (W : Measure J) (f : I × J → A) :
    U.byRows W ((U.product W).pack f) = U.pack (rows W f) := rfl

theorem rowsInjective (W : Measure J) :
    Function.Injective (U.byRows (A := A) W) := by
  intro x y h
  obtain ⟨f, rfl⟩ := (U.product W).representative x
  obtain ⟨g, rfl⟩ := (U.product W).representative y
  exact (U.rowTest W f g).mpr h

theorem rowsOnto (W : Measure J) (z : U.Power (W.Power A)) :
    ∃ x, U.byRows W x = z := by
  obtain ⟨s, rfl⟩ := U.representative z
  obtain ⟨f, hf⟩ := Classical.skolem.mp (fun i => W.representative (s i))
  refine ⟨(U.product W).pack (fun z => f z.1 z.2), ?_⟩
  rw [byRowsPack]
  exact congrArg U.pack (funext hf)

/-!
## Transport of the structure

**Theorem 18.3.** The bijection of Proposition 18.2 is an isomorphism for the indicated lifted relations. Under it, the diagonal map for the product becomes the diagonal into the W ultrapower followed by the diagonal into the U ultrapower of that structure.

**Proof.** Choose representatives f and h on the grid. In the iterated structure their images are related when, on a U-large set of rows, the row of f is related to the row of h in the W ultrapower. At each such row, the set of columns whose entries satisfy E must be W-large. This is the product test for E on the grid. For a constant array every row has the same constant class. Its image is therefore constant with that class as its value.

By the isomorphism argument of Chapter 11 all formulas have matching truth values at corresponding tuples. In the formal proof the comparison of relations reduces to the definitions after choosing representatives. The short proof is an advantage of keeping both votes in their original order.
-/

theorem rowsRelation (W : Measure J) (E : A → A → Prop)
    (x y : (U.product W).Power A) :
    U.liftRel (W.liftRel E) (U.byRows W x) (U.byRows W y) ↔
      (U.product W).liftRel E x y := by
  obtain ⟨f, rfl⟩ := (U.product W).representative x
  obtain ⟨g, rfl⟩ := (U.product W).representative y
  exact Iff.rfl

theorem rowsDiagonal (W : Measure J) (a : A) :
    U.byRows W ((U.product W).diag a) = U.diag (W.diag a) := rfl

/-!
## What the iteration does and does not say

Our second step takes all functions from I to the first ultrapower that are available in the surrounding universe. In the theory of inner models a different instruction often occurs. The second ultrapower is formed inside the first model, using a measure belonging to that model and only the functions that model contains. The distinction affects the domain, the measure and the proof of well-foundedness. No identification of these two instructions has been assumed here.

One conclusion does transfer immediately to the external construction. If both measures are countably complete and the original relation has no infinite descent, the iterated relation has none either. Apply Theorem 7.1 first to W and then to U. Alternatively apply Theorem 17.2 with the natural numbers, transfer absence of descent to the product and use the isomorphism. In both arguments the two levels of completeness are visible.
-/

theorem twoSteps (W : Measure J) (hu : U.ClosedUnder Nat)
    (hw : W.ClosedUnder Nat) (E : A → A → Prop) (base : NoDescent E) :
    NoDescent (U.liftRel (W.liftRel E)) :=
  U.descentTransfer hu (W.descentTransfer hw base)

/-!
## Exercises with solutions

**Exercise 18.1 · Two surviving parameters.** In the grid with both axes I and both measures U, locate the two coordinate classes after applying the row map. Which one is constant as an outer class?

**Hint.** Freeze the first index i and write down the two resulting rows.

**Solution.** The first projection gives the constant row i. Its image assigns to i the old point named by i in the inner ultrapower. The second projection gives the identity row regardless of i. Its image is the outer constant whose value is the inner identity class. If U is free, the first image is not outer constant. Its representing function is injective by Proposition 5.2, and every fiber of an injection is empty or a singleton.
-/

theorem firstRows :
    U.byRows U ((U.product U).pack Prod.fst) =
      U.pack (fun i => U.diag i) := rfl

theorem secondRows :
    U.byRows U ((U.product U).pack Prod.snd) =
      U.diag (U.pack (fun i => i)) := rfl

theorem varyingRows (free : U.Free) (a : U.Power I) :
    U.pack (fun i => U.diag i) ≠ U.diag a := by
  intro h
  have big := (U.samePoint (fun i => U.diag i) (fun _ => a)).mp h
  obtain ⟨i, hi⟩ := U.hasPoint big
  exact free i (U.up (fun _ hj => U.diagInjective (hj.trans hi.symm)) big)

/-!
**Exercise 18.2 · Reordering the two steps.** If U is closed under J-indexed intersections, show that transposing arrays gives an isomorphism between the product structures formed in the two orders. Which part of the proof breaks in the triangular example?

**Hint.** Test equality of arrays and the relation on arrays separately, using Theorem 17.4 twice.

**Solution.** The agreement set of transposed arrays is the transpose of their agreement set. By commutation the two receive the same vote. This gives well-definedness and injectivity. Every array in the opposite order has a preimage by transposing it, so the map is onto. The same vote computation on the set of pairs whose entries are related shows preservation and reflection of the lifted relation.

For the triangle, choose two arrays of zeros and ones. Let one be constantly zero and let the other be zero exactly on the triangle. They agree in the original product. Their transposes disagree on a large set, so transposition does not even define a map on classes in that case. The counterexample concerns this proposed map. It does not rule out a different isomorphism.
-/

def turn (W : Measure J) (h : U.ClosedUnder J) :
    (U.product W).Power A → (W.product U).Power A :=
  Quotient.lift (fun f => (W.product U).pack (fun z => f (z.2,z.1))) (by
    intro f g he
    exact ((W.product U).samePoint _ _).mpr
      ((U.commute W h (fun z => f z = g z)).mp he))

theorem turnInjective (W : Measure J) (h : U.ClosedUnder J) :
    Function.Injective (U.turn (A := A) W h) := by
  intro x y eq
  obtain ⟨f, rfl⟩ := (U.product W).representative x
  obtain ⟨g, rfl⟩ := (U.product W).representative y
  exact ((U.product W).samePoint f g).mpr
    ((U.commute W h (fun z => f z = g z)).mpr
      (((W.product U).samePoint (fun z => f (z.2,z.1))
        (fun z => g (z.2,z.1))).mp eq))

theorem turnOnto (W : Measure J) (h : U.ClosedUnder J)
    (z : (W.product U).Power A) : ∃ x, U.turn W h x = z := by
  obtain ⟨f, rfl⟩ := (W.product U).representative z
  exact ⟨(U.product W).pack (fun z => f (z.2,z.1)), rfl⟩

theorem turnRelation (W : Measure J) (h : U.ClosedUnder J)
    (E : A → A → Prop) (x y : (U.product W).Power A) :
    (W.product U).liftRel E (U.turn W h x) (U.turn W h y) ↔
      (U.product W).liftRel E x y := by
  obtain ⟨f, rfl⟩ := (U.product W).representative x
  obtain ⟨g, rfl⟩ := (U.product W).representative y
  exact (U.commute W h (fun z => E (f z) (g z))).symm


/-!
# 19. What a normal measure must see

## The difference between frequent and unavoidable

We have spent two chapters combining ultrafilters. Return now to a single normal measure on an uncountable cardinal κ. How much can we say about its large sets without knowing which normal measure was chosen? One answer comes from a notion of largeness defined entirely by the order on κ.

A subset C of κ is unbounded when there is a member of C strictly above any prescribed bound below κ. Say a nonzero ordinal δ below κ is a limit point of C if for every β below δ there is a member of C strictly between β and δ. Such a δ cannot be a successor. We call C closed in κ if all its limit points below κ are members. A closed unbounded subset is called a club. A subset S of κ is stationary if it meets every club.

For example, the ordinals above a fixed bound form a club. Their limit points are above the bound too. The set of successor ordinals is unbounded, but it misses the club of nonzero limit ordinals. To see that this last club is unbounded when κ is regular and uncountable, start above any given bound and take successive successors countably many times. Their supremum is below κ by regularity, and is a nonzero limit. Closedness follows because a limit point is itself a nonzero limit. Thus meeting every tail and meeting every club are genuinely different demands.

## Closing an ordinal under a function

For a function f from κ to κ, say that δ is closed under f if f sends every ordinal below δ to an ordinal below δ. The value of f at δ is deliberately left unrestricted.

**Lemma 19.1.** Suppose U is normal and every upper tail is large. For every function f the set of δ closed under f is large.

**Proof.** For each β require the eventual index to lie above f β. This is a large set by the tail hypothesis. The diagonal intersection imposes at δ exactly those requirements indexed by β below δ. This is the closure condition. Normality gives the result.

The tail hypothesis holds for a witness to measurability, since a bounded set of ordinals below a cardinal has smaller cardinality. We keep it separate so that the same proof applies to other ordered domains.
-/

def Tails (r : I → I → Prop) : Prop := ∀ i, U.large (r i)

def Stable (r : I → I → Prop) (f : I → I) (a : I) : Prop :=
  ∀ b, r b a → r (f b) a

theorem largeStable (r : I → I → Prop) (d : U.Diagonal r)
    (tails : U.Tails r) (f : I → I) : U.large (Stable r f) :=
  d (fun b => r (f b)) (fun b => tails (f b))

/-!
## From closure under a function to closure of a set

**Proposition 19.2.** For every unbounded set S, its set of limit points is large under a normal measure with large upper tails.

**Proof.** For every β choose a point f β in S strictly above β. A nonzero δ closed under f is a limit point of S. Indeed, for any β below δ, the point f β is above β and below δ. The nonzero condition costs nothing. Restrict to an upper tail above one fixed index, so that all remaining indices have a predecessor. Now apply Lemma 19.1.

**Corollary 19.3.** Every club belongs to the measure, and every large set is stationary.

**Proof.** A club contains the set of its limit points, so upward closure proves the first assertion. A large set and a club have a large intersection. That intersection has a point, proving the second assertion.

The definitions below use “has a predecessor” in place of “nonzero”. This convention gives the same condition for ordinals. It also prevents an empty initial segment from passing a universal test by accident.
-/

def UnboundedIn (r : I → I → Prop) (S : I → Prop) :=
  ∀ b, ∃ c, S c ∧ r b c

def Accum (r : I → I → Prop) (S : I → Prop) (a : I) :=
  (∃ b, r b a) ∧ ∀ b, r b a → ∃ c, S c ∧ r b c ∧ r c a

def Club (r : I → I → Prop) (C : I → Prop) :=
  UnboundedIn r C ∧ ∀ a, Accum r C a → C a

def Stationary (r : I → I → Prop) (S : I → Prop) :=
  ∀ C, Club r C → ∃ a, S a ∧ C a

theorem largeAccum (r : I → I → Prop) (d : U.Diagonal r) (tails : U.Tails r)
    (S : I → Prop) (unbounded : UnboundedIn r S) : U.large (Accum r S) := by
  obtain ⟨f, hf⟩ := Classical.skolem.mp unbounded
  obtain ⟨b, _⟩ := U.hasPoint U.full
  refine U.up ?_ (U.meet (tails b) (U.largeStable r d tails f))
  intro a ha
  exact ⟨⟨b, ha.1⟩, fun x e => ⟨f x, (hf x).1, (hf x).2, ha.2 x e⟩⟩

theorem largeClub (r : I → I → Prop) (d : U.Diagonal r) (tails : U.Tails r)
    (C : I → Prop) (club : Club r C) : U.large C :=
  U.up club.2 (U.largeAccum r d tails C club.1)

theorem stationaryOfLarge (r : I → I → Prop) (d : U.Diagonal r)
    (tails : U.Tails r) {S : I → Prop} (big : U.large S) :
    Stationary r S :=
  fun C club => U.hasPoint (U.meet big (U.largeClub r d tails C club))

/-!
## Exercises with solutions

**Exercise 19.1 · A diagonal collection of clubs.** For each β below κ let Cβ be a club. Show that the set D of δ belonging to Cβ for every β below δ is stationary. Prove also that D is closed. Which parts use the measure?

**Hint.** First get stationarity from the previous corollary. Then fix a limit point of D and just one earlier test. For closedness you will have to meet two lower bounds at once.

**Solution.** Each club is large. Normality makes D large, and Corollary 19.3 makes D stationary. Now let δ be a limit point of D and fix β below δ. For every γ below δ find a point of D strictly between the larger of β and γ and δ. This point lies in Cβ and exceeds γ. Hence δ is a limit point of Cβ, so it lies in Cβ. This holds for every β below δ, giving δ in D. This last argument needs only the order and closedness. Finally a stationary set meets every tail, so D is unbounded as well.

For the abstract proof of closedness it suffices that two predecessors of a point have a common bound below the point in the precise sense that every higher point above that bound exceeds both. On ordinals their maximum works.
-/

def DiagSet (r : I → I → Prop) (C : I → I → Prop) (a : I) :=
  ∀ b, r b a → C b a

theorem stationaryDiagonal (r : I → I → Prop) (d : U.Diagonal r)
    (tails : U.Tails r) (C : I → I → Prop) (club : ∀ b, Club r (C b)) :
    Stationary r (DiagSet r C) :=
  U.stationaryOfLarge r d tails (d C (fun b => U.largeClub r d tails _ (club b)))

theorem closedDiagonal (r : I → I → Prop)
    (bound : ∀ a b c, r b a → r c a →
      ∃ m, r m a ∧ ∀ t, r m t → r b t ∧ r c t)
    (C : I → I → Prop) (club : ∀ b, Club r (C b))
    (a : I) (ha : Accum r (DiagSet r C) a) : DiagSet r C a := by
  intro b hb
  apply (club b).2
  refine ⟨ha.1, ?_⟩
  intro c hc
  obtain ⟨m, hm, top⟩ := bound a b c hb hc
  obtain ⟨t, ht, mt, ta⟩ := ha.2 m hm
  exact ⟨t, ht b (top t mt).1, (top t mt).2, ta⟩

/-!
**Exercise 19.2 · A closed set that is too small.** Is a closed set necessarily large? Can a large set fail to be closed?

**Hint.** Consider a singleton, then remove a single limit point from the whole domain.

**Solution.** A singleton has no limit points. A point at or below its member cannot be approached from below by the singleton. Above that member, use the member itself as a bound. Thus the singleton is closed, yet it is small for a free measure. Conversely remove the first infinite ordinal from the whole uncountable cardinal. The result is large since its complement is a singleton, but it still contains every finite ordinal. The missing ordinal remains a limit point.

In the second calculation any limit point of the whole domain works. Its lower witnesses survive deletion because a strictly earlier point cannot be the deleted point.
-/

theorem deletingLimit (r : I → I → Prop) (irr : ∀ a, ¬ r a a)
    (free : U.Free) (a : I) (limit : Accum r (fun _ => True) a) :
    U.large (fun b => b ≠ a) ∧ Accum r (fun b => b ≠ a) a := by
  refine ⟨(U.neg _).mpr (free a), limit.1, ?_⟩
  intro b hb
  obtain ⟨c, _, bc, ca⟩ := limit.2 b hb
  exact ⟨c, fun e => irr a (e ▸ ca), bc, ca⟩


/-!
# 20. A measurable cardinal looks below itself

## Finding smaller inaccessible cardinals

Chapter 3 showed that a measurable cardinal κ is regular and a strong limit. We can now ask for more. How often does that combination recur below κ? We will prove that the strongly inaccessible cardinals below κ form a stationary subset. In fact they belong to every normal measure on κ. If the original witness to measurability was not normal, Chapter 15 supplies a normal one.

There are two separate difficulties. At a smaller ordinal a we have to bound the sizes of power sets of smaller ordinals. We must also rule out a short list that approaches a from below. Power sets will be handled by closure under a single function. A hypothetical short list, on the other hand, might be chosen differently at every ordinal. Pressing down will turn those many lists into one.

## How to recognize a short list

For an ordinal a, a sequence of length b in a is a function assigning an ordinal below a to each c below b. Call it cofinal when for every d below a some entry is at least d. We allow equality to handle successor ordinals correctly. A sequence of length one whose only entry is the last point is cofinal in a nonzero successor. At a limit the present definition is equivalent to requiring an entry strictly above each bound, by applying the test at its successor.

A cofinal sequence in a is short if its length b is strictly below a. An infinite ordinal without a short cofinal sequence must be a cardinal. Indeed a bijection from any smaller ordinal onto it would supply a short cofinal sequence. Once it is a cardinal, absence of short cofinal sequences says precisely that it is regular.

Here is the uniform bound we need at κ. Fix b below κ and a list of ordinals g c below κ for c below b. For each entry take its strict upper tail. There are fewer than κ tails, so some ordinal d lies in all of them. Every entry is strictly below d. That is the one place in the coming argument where we need a bound for many constants at once.

Lists are written as total functions with their unused entries ignored. At a candidate a, a length b below a specifies exactly which entries matter. The entry bound and the cofinality condition are separate fields of the test.
-/

def Reaches (r : I → I → Prop) (a b : I) (f : I → I) : Prop :=
  (∀ c, r c b → r (f c) a) ∧
  (∀ d, r d a → ∃ c, r c b ∧ ¬ r (f c) d)

def ShortCofinal (r : I → I → Prop) (a : I) : Prop :=
  ∃ b, r b a ∧ ∃ f, Reaches r a b f

def BoundsLists (r : I → I → Prop) :=
  ∀ b (g : I → I), ∃ d, ∀ c, r c b → r (g c) d

theorem boundByTails (r : I → I → Prop) (tails : U.Tails r)
    (closed : ∀ b, U.ClosedUnder (Subtype (fun c => r c b))) :
    BoundsLists r := by
  intro b g
  have high := closed b (fun c => r (g c.val)) (fun c => tails (g c.val))
  obtain ⟨d, hd⟩ := U.hasPoint high
  exact ⟨d, fun c hc => hd ⟨c, hc⟩⟩

/-!
## Holding the length fixed

**Lemma 20.1.** Fix b. Under normality, large upper tails and the bound for lists just proved, the ordinals admitting a cofinal sequence of length b cannot form a large set.

**Proof.** Suppose they did. For each successful a choose such a sequence fₐ. Fill the other rows with arbitrary values. For each c below b, the function taking a to the c-th entry of its row is regressive on the large set of successful rows. Press down to obtain a value g c and a large set of rows on which the entry is g c. Choose these values simultaneously and extend g arbitrarily outside b.

There is a subtle quantifier change here. Every column has a large set of good rows, but a proof about cofinality needs a row on which every relevant column is good. For c outside b impose no test. Diagonal intersection gives a large set of a that pass the tests for all c below a. Restrict also to a above b. Now every relevant test is passed because c below b implies c below a.

Choose d above all the g c for c below b by the bound for lists. Choose a successful row in the diagonal intersection above both b and d. Every entry of that row before b is below d, even though d is below a. This contradicts cofinality at d.

The selection lemma from Chapter 8 will keep the proof readable. When a relation has witnesses on a large set of inputs and the output domain is inhabited, we can choose a total function satisfying the relation on a large set. This is the forward implication of the witness calculation in Chapter 8.
-/

theorem fixedLengthSmall (r : I → I → Prop)
    (trans : ∀ a b c, r a b → r b c → r a c)
    (diag : U.Diagonal r) (tails : U.Tails r) (bounds : BoundsLists r) (b : I) :
    ¬ U.large (fun a => ∃ f, Reaches r a b f) := by
  classical
  intro many
  obtain ⟨rowsAt, works⟩ :=
    (U.chooseRow (fun _ : I => b) (fun a f => Reaches r a b f)).mp many
  have column (c : I) :
      ∃ v, U.large (fun a => r c b → rowsAt a c = v) := by
    by_cases hc : r c b
    · have lower : U.large (fun a => r (rowsAt a c) a) :=
        U.up (fun _ e => e.1 c hc) works
      obtain ⟨v, big⟩ := U.pressOfDiagonal diag (fun a => rowsAt a c) lower
      exact ⟨v, U.up (fun _ e _ => e) big⟩
    · exact ⟨b, U.up (fun _ _ h => False.elim (hc h)) U.full⟩
  obtain ⟨g, good⟩ := Classical.skolem.mp column
  obtain ⟨d, hd⟩ := bounds b g
  have together := diag (fun c a => r c b → rowsAt a c = g c) good
  obtain ⟨a, ha, matchRow, ba, da⟩ := U.hasPoint
    (U.meet works (U.meet together (U.meet (tails b) (tails d))))
  obtain ⟨c, cb, failure⟩ := ha.2 d da
  have eq := matchRow c (trans _ _ _ cb ba) cb
  exact failure (eq.symm ▸ hd c cb)

/-!
## Letting the length vary

**Theorem 20.2.** Under the same hypotheses the ordinals without a short cofinal sequence form a large set.

**Proof.** Otherwise, on a large set choose a length b witnessing a short cofinal sequence at a. This length is strictly below a. Pressing down makes it constant on a large subset. We then have a large set of rows admitting cofinal sequences of that one length, contrary to Lemma 20.1. The argument presses down twice, first on lengths and then, inside the lemma, on entries.

There is an instructive failure at length a itself. The identity list is always cofinal. Its length as a function of a is never regressive, so the first use of pressing down cannot even begin.
-/

theorem noShortCofinal (r : I → I → Prop)
    (trans : ∀ a b c, r a b → r b c → r a c)
    (diag : U.Diagonal r) (tails : U.Tails r) (bounds : BoundsLists r) :
    U.large (fun a => ¬ ShortCofinal r a) := by
  apply (U.neg _).mpr
  intro many
  obtain ⟨d, _⟩ := U.hasPoint U.full
  obtain ⟨len, works⟩ :=
    (U.chooseRow d (fun a b => r b a ∧ ∃ f, Reaches r a b f)).mp many
  have reg : U.large (fun a => r (len a) a) := U.up (fun _ e => e.1) works
  obtain ⟨b, fixed⟩ := U.pressOfDiagonal diag len reg
  apply U.fixedLengthSmall r trans diag tails bounds b
  refine U.up ?_ (U.meet works fixed)
  intro a ha
  exact ha.2 ▸ ha.1.2

/-!
## Closing under the power set sizes

**Theorem 20.3.** Every normal measure on a measurable cardinal κ concentrates on strongly inaccessible cardinals. In particular the strongly inaccessible cardinals below κ form a stationary set.

**Proof.** To each ordinal β below κ assign the cardinality of the power set of β, viewed as an ordinal. This defines a function from κ to κ. Indeed β has cardinality less than κ, and a bijection of β with its cardinal induces a bijection on power sets by taking images. Apply the strong limit property of κ proved in Chapter 3.

Intersect three large sets. The first is the tail above ω. The second consists of points closed under the power set size function, by Lemma 19.1. The third consists of points without a short cofinal sequence, by Theorem 20.2 and the list bound. Each point in this intersection is a cardinal by the bijection argument, is uncountable by the first condition and regular by the third. For every smaller cardinal the power set size is strictly below our point by the second condition. Hence this point is strongly inaccessible. Corollary 19.3 proves stationarity.

An uncountable regular cardinal with a stationary set of strongly inaccessible cardinals below it is called Mahlo in the convention used here. Such a cardinal is itself a strong limit, since for any smaller cardinal we can choose a strongly inaccessible cardinal strictly between it and the original one and bound the power set size there. We have proved that every measurable cardinal is Mahlo.

In the formal theorem the function sizeAt is arbitrary. The interpretation by power set sizes uses the set-theoretic argument just given. The relation represents ordinal comparison, the chosen low point represents ω, and target stands for the desired class of points. Its introduction rule in the last hypothesis makes the interpretation explicit.
-/

theorem stationaryStages (r : I → I → Prop)
    (trans : ∀ a b c, r a b → r b c → r a c)
    (diag : U.Diagonal r) (tails : U.Tails r)
    (closed : ∀ b, U.ClosedUnder (Subtype (fun c => r c b)))
    (low : I) (sizeAt : I → I) (target : I → Prop)
    (recognize : ∀ a, r low a → Stable r sizeAt a → ¬ ShortCofinal r a → target a) :
    U.large target ∧ Stationary r target := by
  have regular := U.noShortCofinal r trans diag tails
    (U.boundByTails r tails closed)
  have big : U.large target :=
    U.up (fun a e => recognize a e.1 e.2.1 e.2.2)
      (U.meet (tails low) (U.meet (U.largeStable r diag tails sizeAt) regular))
  exact ⟨big, U.stationaryOfLarge r diag tails big⟩

/-!
## Exercises with solutions

**Exercise 20.1 · A sharp length bound.** Prove that the identity list reaches a at length a for any irreflexive relation. Why would this spoil an attempt to allow the same length in the definition of a short cofinal sequence?

**Hint.** When asked to reach the bound d use the entry at d itself.

**Solution.** Every relevant entry is below a by its own index condition. For d below a take c equal to d. Irreflexivity says the entry is not strictly below d. Thus allowing equality of lengths would give a short cofinal sequence at every point, including those that are regular.
-/

theorem ownLength (r : I → I → Prop) (irr : ∀ d, ¬ r d d) (a : I) :
    Reaches r a a (fun c => c) :=
  ⟨fun _ h => h, fun d h => ⟨d, h, irr d⟩⟩

/-!
**Exercise 20.2 · One more reflection.** Let S be any large set for a normal measure on κ. Prove that on a large set of strongly inaccessible a, the set of members of S below a is unbounded in a. Apply this when S itself consists of the strongly inaccessible cardinals. Does the conclusion alone give stationarity of the smaller sections?

**Hint.** Meet each upper tail with S, and then apply Proposition 19.2. Compare the answer with the example of successor ordinals in Chapter 19.

**Solution.** Because S meets each upper tail, S is unbounded. Its limit points form a large set. Intersect that set with the large set in Theorem 20.3. At any point a of the intersection the very definition of a limit point gives unboundedness of the section. Taking S to consist of the strongly inaccessible cardinals yields strongly inaccessible limits of strongly inaccessible cardinals on a large set. The argument only handles unboundedness. Unboundedness by itself does not imply stationarity, as the successor example shows. Proving stationarity of these particular sections would require an additional argument about clubs in a.
-/

theorem reflectUnbounded (r : I → I → Prop) (d : U.Diagonal r) (tails : U.Tails r)
    (S T : I → Prop) (big : U.large S) (target : U.large T) :
    U.large (fun a => T a ∧ Accum r S a) := by
  have unbounded : UnboundedIn r S := fun b => U.hasPoint (U.meet big (tails b))
  exact U.meet target (U.largeAccum r d tails S unbounded)


/-!
# 21. Reflecting stationarity

## A family of local objections

At the end of Chapter 20 we found many points where a large set is unbounded below the point. Let us return to the harder question left open there. A set S reflects at an ordinal a if its intersection with a is stationary in a. This means every club of a meets S below a. We will be interested in uncountable regular a, though the tests make sense on other initial segments.

**Theorem 21.1.** If U is a normal measure on κ and S is stationary in κ, then the set of a below κ at which S reflects belongs to U.

The hypothesis on S is weaker than in the exercise. We do not assume that U considers S large. This is why simply intersecting with S is not going to work.

Suppose reflection fails at many a. Each such a supplies a local objection, a club Cₐ in a missing S. We would like to build a single club in κ missing S. Taking a union is unhelpful, since the clubs live on different domains and their union can acquire new limit points. Instead we will ask the measure to decide membership of each possible ordinal separately.

For a family Cₐ define its limit C by putting ξ in C when the set of a with ξ in Cₐ is large. No assumption is made about the rows outside the large set of successful objections. The entire proof turns on showing that this limit is a club.

The formal definition of a local club requires that every member be below a, that every bound below a be exceeded by a member, and that all limit points below a belong to the club. Since each member is already below a, the reflection test can use S directly.
-/

def LocalClub (r : I → I → Prop) (a : I) (C : I → Prop) :=
  (∀ c, C c → r c a) ∧ (∀ b, r b a → ∃ c, C c ∧ r b c) ∧
    ∀ b, r b a → Accum r C b → C b

def Reflects (r : I → I → Prop) (S : I → Prop) (a : I) :=
  ∀ C, LocalClub r a C → ∃ b, S b ∧ C b

def voted (C : I → I → Prop) (b : I) := U.large (fun a => C a b)

/-!
## Why the limit keeps moving upward

**Lemma 21.2.** If a large set of rows are local clubs, then their limit is unbounded.

**Proof.** Fix a proposed bound β below κ. On a large set of a the row is a club and a exceeds β. Choose a point f a in that row strictly above β. Choose arbitrary values elsewhere. The selected point lies below a on the successful rows, so pressing down makes f constant with value γ on a large set. Intersect that set with the successful rows. It witnesses membership of γ in the limit, and any one index in the intersection shows that γ exceeds β.

This argument needs one use of normality for each proposed bound. It never needs to intersect the resulting κ many large sets. The witnesses to unboundedness may live on quite different sets of rows.
-/

theorem votedUnbounded (r : I → I → Prop) (diag : U.Diagonal r)
    (tails : U.Tails r) (C : I → I → Prop)
    (good : U.large (fun a => LocalClub r a (C a))) :
    UnboundedIn r (U.voted C) := by
  intro b
  have available : U.large (fun a => ∃ c, C a c ∧ r b c ∧ r c a) := by
    refine U.up ?_ (U.meet good (tails b))
    intro a ha
    obtain ⟨c, hc, bc⟩ := ha.1.2.1 b ha.2
    exact ⟨c, hc, bc, ha.1.1 c hc⟩
  obtain ⟨f, hits⟩ :=
    (U.chooseRow b (fun a c => C a c ∧ r b c ∧ r c a)).mp available
  have small : U.large (fun a => r (f a) a) := U.up (fun _ e => e.2.2) hits
  obtain ⟨c, fixed⟩ := U.pressOfDiagonal diag f small
  have many : U.large (fun a => C a c ∧ r b c) := by
    refine U.up ?_ (U.meet hits fixed)
    intro a h
    rw [← h.2]
    exact ⟨h.1.1, h.1.2.1⟩
  obtain ⟨_, _, bc⟩ := U.hasPoint many
  exact ⟨c, U.up (fun _ h => h.1) many, bc⟩

/-!
## Why the limit stays closed

**Lemma 21.3.** Under the same hypotheses the limit is closed.

**Proof.** Let δ be a limit point of the limit C. A first approach is to choose, for each β below δ, a point of C between β and δ. Each of those chosen points occurs in a large set of rows. Intersect the fewer than κ resulting large sets, and restrict also to successful rows with a above δ. Then δ is a limit point of every such row. By local closedness δ belongs to each of them. This is exactly membership of δ in C.

We can save even the explicit appeal to short intersections. For every ordinal ξ ask that the row contain ξ whenever ξ belongs to C. This requirement is large by definition of C. In the diagonal intersection every point of C below the row index is present. At rows beyond δ this includes every witness needed at δ. The following proof uses this version.
-/

theorem votedClosed (r : I → I → Prop) (trans : ∀ a b c, r a b → r b c → r a c)
    (diag : U.Diagonal r) (tails : U.Tails r) (C : I → I → Prop)
    (good : U.large (fun a => LocalClub r a (C a))) (x : I)
    (limit : Accum r (U.voted C) x) : U.voted C x := by
  classical
  have test (b : I) : U.large (fun a => U.voted C b → C a b) := by
    by_cases h : U.voted C b
    · exact U.up (fun _ e _ => e) (show U.large (fun a => C a b) from h)
    · exact U.up (fun _ _ e => False.elim (h e)) U.full
  have matched := diag (fun b a => U.voted C b → C a b) test
  refine U.up ?_ (U.meet good (U.meet (tails x) matched))
  intro a ha
  apply ha.1.2.2 x ha.2.1
  refine ⟨limit.1, ?_⟩
  intro b bx
  obtain ⟨c, hc, bc, cx⟩ := limit.2 b bx
  exact ⟨c, ha.2.2 c (trans c x a cx ha.2.1) hc, bc, cx⟩

/-!
## From a single global point back to the rows

**Proof of Theorem 21.1.** If the reflecting points did not form a large set, their complement would be large. On that complement select clubs missing S. Use empty rows elsewhere. Lemmas 21.2 and 21.3 show that the limit of these clubs is a club. Stationarity of S supplies an element b common to S and the limit. A large set of rows contain b. Some such row must also be a successful objection. That row meets S at b, a contradiction.

The last use of the ultrafilter law is easy to overlook. Ruling out a large set of objections would in an arbitrary filter show only that reflecting points meet every large set. For an ultrafilter the complement decision upgrades this to largeness.
-/

theorem reflectStationary (r : I → I → Prop)
    (trans : ∀ a b c, r a b → r b c → r a c)
    (diag : U.Diagonal r) (tails : U.Tails r) (S : I → Prop)
    (stationary : Stationary r S) : U.large (Reflects r S) := by
  classical
  apply Classical.byContradiction
  intro no
  have bad : U.large (fun a => ∃ C, LocalClub r a C ∧ ¬ ∃ b, S b ∧ C b) := by
    refine U.up ?_ ((U.neg _).mpr no)
    intro a failure
    obtain ⟨C, notImp⟩ := Classical.not_forall.mp failure
    exact ⟨C, Classical.byContradiction
      (fun h => notImp (fun l => False.elim (h l))),
      fun e => notImp (fun _ => e)⟩
  obtain ⟨C, rowsBad⟩ := (U.chooseRow (fun _ : I => False)
    (fun a D => LocalClub r a D ∧ ¬ ∃ b, S b ∧ D b)).mp bad
  have good : U.large (fun a => LocalClub r a (C a)) :=
    U.up (fun _ h => h.1) rowsBad
  have club : Club r (U.voted C) :=
    ⟨U.votedUnbounded r diag tails C good, U.votedClosed r trans diag tails C good⟩
  obtain ⟨b, sb, win⟩ := stationary _ club
  have hit : U.large (fun a => C a b) := win
  obtain ⟨_, h, hb⟩ := U.hasPoint (U.meet rowsBad hit)
  exact h.2 ⟨b, sb, hb⟩

/-!
## Exercises with solutions

**Exercise 21.1 · A common point of reflection.** Let fewer than κ stationary subsets of κ be given. Prove that they all reflect at a single strongly inaccessible cardinal below κ. Prove also that the point can be required to exceed any fixed bound.

**Hint.** Use completeness on the sets of reflecting points, even when the stationary sets themselves are disjoint.

**Solution.** Each set of reflecting points belongs to U by Theorem 21.1. Intersect these sets using completeness, then intersect with the strongly inaccessible cardinals from Theorem 20.3 and with the specified upper tail. The result is large, hence nonempty. Any member answers the question. This includes the empty family, whose common reflection requirement is vacuous.
-/

theorem commonReflection (r : I → I → Prop)
    (trans : ∀ a b c, r a b → r b c → r a c)
    (diag : U.Diagonal r) (tails : U.Tails r) (complete : U.ClosedUnder J)
    (S : J → I → Prop) (stat : ∀ j, Stationary r (S j))
    (T : I → Prop) (big : U.large T) (b : I) :
    ∃ a, T a ∧ r b a ∧ ∀ j, Reflects r (S j) a := by
  have each := fun j => U.reflectStationary r trans diag tails (S j) (stat j)
  exact U.hasPoint (U.meet big (U.meet (tails b)
    (complete (fun j => Reflects r (S j)) each)))

/-!
**Exercise 21.2 · A sequence as long as κ.** For each ordinal β below κ let Sβ be stationary. Find a strongly inaccessible a such that every Sβ with β below a reflects at a. Why can we not demand this for every β below κ simultaneously?

**Hint.** Use diagonal intersection for existence. For failure of the stronger assertion, let each Sβ start late.

**Solution.** Apply diagonal intersection to the large sets of reflection points. Intersect the result with the large set of strongly inaccessible cardinals and choose a member a. The diagonal test at a makes exactly the required promises. For the stronger assertion take Sβ to be the strict tail above β. Such a tail is large and hence stationary. At any proposed strongly inaccessible a, the set indexed by a has empty intersection with a. It cannot be stationary there because the whole initial segment is a club in that limit ordinal.
-/

theorem diagonalReflection (r : I → I → Prop)
    (trans : ∀ a b c, r a b → r b c → r a c)
    (diag : U.Diagonal r) (tails : U.Tails r)
    (S : I → I → Prop) (stat : ∀ j, Stationary r (S j))
    (T : I → Prop) (big : U.large T) :
    ∃ a, T a ∧ ∀ j, r j a → Reflects r (S j) a :=
  U.hasPoint (U.meet big (diag (fun j => Reflects r (S j))
    (fun j => U.reflectStationary r trans diag tails (S j) (stat j))))


/-!
# 22. How much of a sequence survives?

## Reading old coordinates

Return to the embedding j from V into the transitive class M of Chapter 13. Its critical point is κ. We know M must omit sets if κ is the least measurable. Which sets can it possibly omit? Could it be missing a sequence of its own members, even a sequence with only κ terms?

To prepare for this question let U be an ultrafilter on I and let J label a family of coordinates. An array f assigns to each i in I a function from J to A. We can first take the class of the whole array and then read the coordinate b by taking the class of the function sending i to f i b. Call this operation evaluation at b. The ordered list of evaluations, one for each b in J, is the restriction to old coordinates.

**Proposition 22.1.** Evaluation at a fixed coordinate is well defined. Every J-indexed family of points of the ultrapower of A arises by evaluation of one array class.

**Proof.** On a large set where the rows of two arrays agree as functions, their values agree at any specified input. This proves the first assertion. For the second, let x be the proposed family. For each b choose a representative function for x b. At i make a row whose value at b is the value of that representative at i. Reading the assembled array at b returns the very representative chosen for x b. No completeness is needed to assemble the array.
-/

def evaluate (b : J) : U.Power (J → A) → U.Power A :=
  Quotient.lift (fun f => U.pack (fun i => f i b)) (by
    intro f g h
    apply (U.samePoint _ _).mpr
    have eq : U.large (fun i => f i = g i) := h
    exact U.up (fun _ e => congrFun e b) eq)

theorem evaluateRow (b : J) (f : I → J → A) :
    U.evaluate b (U.pack f) = U.pack (fun i => f i b) := rfl

theorem assemble (x : J → U.Power A) :
    ∃ z : U.Power (J → A), ∀ b, U.evaluate b z = x b := by
  obtain ⟨f, hf⟩ := Classical.skolem.mp (fun b => U.representative (x b))
  exact ⟨U.pack (fun i b => f b i), hf⟩

/-!
## Is the whole row determined?

**Theorem 22.2.** If U is closed under J-indexed intersections, the old coordinates determine the array class. Conversely, if they determine every array class with truth values as entries, then U is closed under J-indexed intersections.

**Proof.** Choose representatives f and g for two classes. For each coordinate b the set where their values at b agree is large. Intersect these sets. On the resulting large set every coordinate agrees, so the rows are equal as functions. This gives equality of the classes.

Conversely let B be a J-indexed family of large subsets of I. At row i enter the truth value of membership of i in B b at coordinate b. Compare this array with the one whose entries are all true. Each fixed coordinate agrees on a large set by hypothesis on B. If that determines the array class, there must be a large set of indices on which each entire row is true. That is the required intersection.

In the converse the entries have Lean type Prop. Propositional extensionality allows us to identify a true proposition with True. Function extensionality then identifies rows by all their entries in the forward direction.
-/

theorem determined (closed : U.ClosedUnder J) (x y : U.Power (J → A))
    (eq : ∀ b, U.evaluate b x = U.evaluate b y) : x = y := by
  obtain ⟨f, rfl⟩ := U.representative x
  obtain ⟨g, rfl⟩ := U.representative y
  have pointwise (b : J) : U.large (fun i => f i b = g i b) :=
    (U.samePoint (fun i => f i b) (fun i => g i b)).mp (eq b)
  exact (U.samePoint _ _).mpr
    (U.up (fun _ all => funext all) (closed _ pointwise))

theorem closedOfDetermined
    (unique : ∀ x y : U.Power (J → Prop),
      (∀ b, U.evaluate b x = U.evaluate b y) → x = y) :
    U.ClosedUnder J := by
  intro B large
  let f := fun i b => B b i
  let g := fun (_ : I) (_ : J) => True
  have eq : U.pack f = U.pack g := by
    apply unique
    intro b
    rw [evaluateRow, evaluateRow]
    exact (U.samePoint _ _).mpr
      (U.up (fun _ h => propext ⟨fun _ => trivial, fun _ => h⟩) (large b))
  refine U.up ?_ ((U.samePoint _ _).mp eq)
  intro i e b
  change f i b
  rw [e]
  exact True.intro

/-!
## Closure of the inner model

**Theorem 22.3.** Let U witness measurability of κ. Every sequence in V of length κ whose terms belong to the collapsed ultrapower M is itself a member of M.

**Proof.** For each ξ below κ choose a representative fξ of the point xξ in the given sequence. This selection is legitimate in V. The inverse collapse gives a unique code for each term. Replacement collects those codes and each is a nonempty set of representatives by Chapter 13. Choice selects one function from each code.

At every index i form the function with domain κ that sends ξ to fξ evaluated at i. The array F of these functions is a set in V by Replacement. In the ultrapower the class of F represents a function with domain j κ. This follows by applying Łoś's theorem to the assertion that each row is a function on κ. Evaluation at j ξ returns exactly xξ by the column calculation. For every ξ below κ, j ξ equals ξ. The resulting function in M thus agrees with the given sequence at every ordinal below κ.

Finally κ belongs to M, and M can restrict a function to that set by Separation. Because M is transitive, the restricted graph has precisely the ordered pairs we want. It is the original sequence. This last restriction is essential. We built a function on j κ but wanted a function on κ.

Here is a consequence worth pausing over. At exactly the length where uniqueness of the array class can fail, existence of the restricted sequence still holds. The two assertions answer quite different questions.

Here is the closure argument when the collapse and the operation of restricting an internal function have already been supplied. The map read sends a class to its collapsed value. The predicate internal tests that a sequence is in the smaller world. The closure assumption applies only to functions given by a single array class. To handle an arbitrary sequence of elements of the smaller world, choose a class for each term, assemble them by Proposition 22.1 and identify the restricted function by extensionality.
-/

theorem sequenceClosure (read : U.Power A → A) (M : A → Prop)
    (rep : ∀ a, M a → ∃ z, read z = a)
    (internal : (I → A) → Prop)
    (restrict : ∀ z : U.Power (I → A),
      internal (fun b => read (U.evaluate b z)))
    (x : I → A) (members : ∀ b, M (x b)) : internal x := by
  obtain ⟨f, hf⟩ := Classical.skolem.mp (fun b => rep _ (members b))
  obtain ⟨z, hz⟩ := U.assemble f
  have eq : (fun b => read (U.evaluate b z)) = x := by
    funext b
    exact (congrArg read (hz b)).trans (hf b)
  exact eq ▸ restrict z

/-!
## Exercises with solutions

**Exercise 22.1 · An undetectable entry.** Let U be free on I and put J equal to I. Exhibit two distinct array classes of truth values agreeing at every old coordinate.

**Hint.** Place one false entry in each row and let the column of that entry vary with the row.

**Solution.** Compare the array of all true entries with the one having a false entry precisely on the diagonal. Any given column disagrees at one singleton, so the column classes agree. Every row disagrees at its own index, so the array classes differ. A new coordinate, represented by the identity function, detects the discrepancy.
-/

theorem hiddenEntry (free : U.Free) :
    ∃ x y : U.Power (I → Prop), x ≠ y ∧
      ∀ b, U.evaluate b x = U.evaluate b y := by
  let f := fun i b : I => i ≠ b
  let g := fun (_ _ : I) => True
  refine ⟨U.pack f, U.pack g, ?_, ?_⟩
  · intro eq
    obtain ⟨i, e⟩ := U.hasPoint ((U.samePoint _ _).mp eq)
    have fail : f i i := by rw [e]; exact True.intro
    exact fail rfl
  · intro b
    rw [evaluateRow, evaluateRow]
    exact (U.samePoint _ _).mpr
      (U.up (fun _ h => propext ⟨fun _ => trivial, fun _ => h⟩)
        ((U.neg _).mpr (free b)))

/-!
**Exercise 22.2 · Shorter sequences.** Show that every sequence of members of M of length α below κ belongs to M. Give a direct argument using the array construction. Where did normality enter either version?

**Hint.** Identify the domain of the resulting function after collapse. For α equal to zero there are no representatives to select.

**Solution.** Assemble the rows on the domain α. After collapse the domain is j α, which is α itself. Each coordinate is fixed, so no final restriction is necessary. For zero this gives the empty function. The calculation requires the critical point computation and choice of representatives, and neither argument assumes normality. In the abstract setting of Proposition 22.1, whenever closure at the index type holds there is even a unique array class for the specified coordinates.
-/

theorem uniqueAssembly (closed : U.ClosedUnder J) (x : J → U.Power A) :
    ∃ z : U.Power (J → A), (∀ b, U.evaluate b z = x b) ∧
      ∀ y, (∀ b, U.evaluate b y = x b) → y = z := by
  obtain ⟨z, hz⟩ := U.assemble x
  exact ⟨z, hz, fun y hy => U.determined closed y z
    (fun b => (hy b).trans (hz b).symm)⟩


/-!
# 23. The first ranks of the inner model

## What else must be in M?

Let U be a free κ-complete ultrafilter witnessing the measurability of κ, with j and M as in Chapter 13. Every subset X of κ belongs to M. Indeed its characteristic function, with values zero and one, is a sequence of members of M of length κ. Chapter 22 puts the sequence in M, and Separation there recovers X as the coordinates where the value is one.

There is a shorter proof, and it reveals a wider pattern. The ordinal κ belongs to M, as does j X. For every ξ below κ, membership of ξ in X is equivalent to membership of j ξ in j X. Since j ξ is ξ, we recover X by intersecting j X with κ. The one intersection discards whatever happens at the new coordinates.

Here is the general principle. A point x is fixed by j when j x equals x. If j preserves and reflects membership and fixes every member of a set B, then every subset X of B equals the intersection of B with j X. In this calculation j need not fix B as an object, and generally does not fix X either.
-/

end Measure

namespace Ranks

variable {D : Type u} (E : D → D → Prop) (j : D → D)

def Within (B X : D) : Prop := ∀ x, E x X → E x B

theorem recover (reflects : ∀ a b, E (j a) (j b) ↔ E a b) (B X : D)
    (fixed : ∀ x, E x B → j x = x) (sub : Within E B X) (z : D) :
    E z X ↔ E z B ∧ E z (j X) := by
  constructor
  · intro hx
    have hb := sub z hx
    have hj := (reflects z X).mpr hx
    rw [fixed z hb] at hj
    exact ⟨hb, hj⟩
  · rintro ⟨hb, hj⟩
    apply (reflects z X).mp
    rw [fixed z hb]
    exact hj

/-!
## The rank bound behind the proof

Recall Vα from Chapter 12. The set Vκ consists exactly of sets of rank below κ. We claim that Vα has cardinality below κ for every α below κ.

**Proof.** The claim holds at zero. At a successor it follows from the strong limit property of κ. At a limit λ below κ, take the union of the earlier stages. Here is a way to justify the size bound without using a formula for infinite cardinal multiplication. If the union had size at least κ, choose an injection of κ into it. The preimage of each earlier stage under this injection has smaller size than κ. These preimages cover κ and there are fewer than κ of them. This contradicts the small-cover obstruction of Theorem 3.1. This proof works for any union of fewer than κ sets of smaller size.

The formal calculation proves the general union bound. For each j the restriction of the proposed injection to the preimage of the j-th piece is still injective. Thus if that preimage had full size, the original piece would also have full size. The missing point supplied by the small-cover theorem then contradicts the definition of the union.
-/

theorem smallUnion {I J : Type u} (U : Measure I) (h : U.MeasurableData)
    (size : Measure.Small I J) (parts : J → D → Prop)
    (small : ∀ j, Measure.Small I (Subtype (parts j))) :
    Measure.Small I (Subtype (fun x => ∃ j, parts j x)) := by
  intro f inj
  let B := fun j i => parts j (f i).val
  have each (j : J) : Measure.Small I (Subtype (B j)) := by
    intro g embed
    apply small j (fun i => ⟨(f (g i).val).val, (g i).property⟩)
    intro x y eq
    apply embed
    apply Subtype.ext
    apply inj
    exact Subtype.ext (congrArg (fun x : Subtype (parts j) => x.val) eq)
  obtain ⟨i, missed⟩ := U.noSmallCover h size B each
  obtain ⟨j, member⟩ := (f i).property
  exact missed j member

/-!
**Proposition 23.1.** The map j fixes every member of Vκ.

**Proof.** Induct on rank. The set x under consideration has rank α below κ. It is a subset of Vα and therefore has size less than κ. By the old-predecessor argument of Chapter 13 every member of j x is j y for some y in x. By induction each such y is fixed. Conversely every y in x belongs to j x by the same fixedness and elementarity. Extensionality gives equality.

This is the rigidity argument of Chapter 10 on a restricted domain. The hypothesis called smallImage below says that the image of a point in the domain has exactly the images of its predecessors as members. It is a conclusion of completeness for the small sets just considered. Stating it for all sets without the size restriction would incorrectly force κ to be fixed.
-/

theorem fixedRegion (wf : WellFounded E) (ext : Worlds.Extensional E)
    (region : D → Prop) (down : Construction.TransitivePart E region)
    (smallImage : ∀ a, region a → ∀ z, E z (j a) ↔ ∃ b, E b a ∧ j b = z)
    (a : D) (ha : region a) : j a = a := by
  suffices all : ∀ x, region x → j x = x from all a ha
  intro x
  apply wf.induction x
  intro y ih hy
  apply ext
  intro z
  rw [smallImage y hy z]
  constructor
  · rintro ⟨b, hb, rfl⟩
    rw [ih b hb (down b y hb hy)]
    exact hb
  · intro hz
    exact ⟨z, hz, ih z hz (down z y hz hy)⟩

/-!
## One level farther

**Theorem 23.2.** The two worlds have the same cumulative hierarchy through the stage immediately after κ.

**Proof.** By Proposition 23.1 every set in Vκ lies in M, since every image of j does. A set in M has the same rank there and in V. To see this, induct on membership. Its members are exactly the same, their ranks agree by induction, and the supremum of their successor ranks is computed by the same union of ordinals. Thus the set which M computes as its κ-th stage is exactly Vκ. In particular Vκ itself belongs to M.

Now apply the intersection calculation to an arbitrary subset X of Vκ. The bounding set Vκ is in M, as is j X. Separation in M forms their intersection and transitivity gives the correct answer. Hence every such X is in M. Conversely any set M regards as a subset of Vκ really is one by bounded absoluteness. The two power sets coincide. These are exactly the two stages immediately after κ.

There is a useful distinction here between having each element of a collection and containing the collection as a set. We proved that M has the correct stage at κ by comparing ranks, then used the fact that this stage is an internal set. An arbitrary subclass of M with only members in M might fail to be a set of M.

The next result makes the final separation step explicit. The closure hypothesis provides an internal object realizing the intersection. Extensionality identifies it with X.
-/

theorem subsetsInside (ext : Worlds.Extensional E)
    (reflects : ∀ a b, E (j a) (j b) ↔ E a b)
    (M : D → Prop) (image : ∀ x, M (j x))
    (inter : ∀ a b, M a → M b → ∃ c, M c ∧ ∀ z, E z c ↔ E z a ∧ E z b)
    (B : D) (bound : M B) (fixed : ∀ x, E x B → j x = x)
    (X : D) (sub : Within E B X) : M X := by
  obtain ⟨c, hc, desc⟩ := inter B (j X) bound (image X)
  have eq : c = X := ext c X (fun z =>
    (desc z).trans (recover E j reflects B X fixed sub z).symm)
  exact eq ▸ hc

/-!
## Exercises with solutions

**Exercise 23.1 · An image larger than its original.** Interpret the intersection formula first with X equal to κ and then with X a subset of κ. Why would replacing the formula by j X equals X be wrong? Give a criterion using the identity class for a difference to occur.

**Hint.** The identity class lies in j κ and its membership in j X can be tested on the original indices.

**Solution.** With X equal to κ, intersecting j κ with κ simply gives κ, since j κ is strictly larger. For an arbitrary X the same intersection recovers exactly the old members of X. The collapsed identity class is at least κ, so is outside X. It lies in j X exactly when the set of indices belonging to X is large. Thus a large X always gains a new member. The formal calculation below checks the difference once a point outside the bound is supplied.
-/

theorem gainsPoint (B X z : D) (sub : Within E B X)
    (outside : ¬ E z B) (gained : E z (j X)) : j X ≠ X := by
  intro same
  rw [same] at gained
  exact outside (sub z gained)

/-!
**Exercise 23.2 · The next cardinal.** Let κ⁺ denote the least cardinal greater than κ. Prove that κ⁺ is the same in M and V. You may first show that every ordinal of size at most κ in V is seen to have size at most κ in M.

**Hint.** Transport its order to a subset of κ and recover the ordinal by a collapse inside M. Explain why the transported relation belongs to M.

**Solution.** In V choose an injection from the ordinal α into κ. Let D be its range and transfer the well-order to D. Both D and the transferred relation belong to M. Indeed D is a subset of κ and each ordered pair of ordinals below κ has rank below κ, since its rank is bounded by the larger ordinal plus a fixed finite number. Thus the relation is a subset of Vκ, and Theorem 23.2 applies.

Every nonempty subset of D in M has the same least element under that order as it has in V. Hence M regards the order as a well-order. It constructs an isomorphism from D onto an ordinal by the recursion of Chapter 10. In V this is still an isomorphism because its domain, range and comparisons can all be checked on the same sets. Uniqueness of order type identifies the ordinal with α. Therefore M sees an injection of α into κ.

Conversely an injection in M remains an injection in V, so no larger ordinal is accidentally counted as small. The two worlds agree on which ordinals have size at most κ, and hence on the first one which does not. The code checks this final least-element argument using two predicates for smallness.
-/

theorem sameBoundary (linear : ∀ a b, E a b ∨ a = b ∨ E b a)
    (P Q : D → Prop) (agree : ∀ x, P x ↔ Q x) (a b : D)
    (left : Scott.Least E (fun x => ¬ P x) a)
    (right : Scott.Least E (fun x => ¬ Q x) b) : a = b := by
  rcases linear a b with ab | eq | ba
  · exact False.elim (right.2 a ab (fun qa => left.1 ((agree a).mpr qa)))
  · exact eq
  · exact False.elim (left.2 b ba (fun pb => right.1 ((agree b).mp pb)))

end Ranks

namespace Measure
variable {I : Type u} (U : Measure I)


/-!
# 24. A measure outside its own ultrapower

## A collection of subsets

Every subset of κ is in the inner model M, and the power set of κ computed inside M is the actual power set. A measure U is a subset of that power set. Does M contain U?

In Exercise 14.2 we answered the question for a measure on the least measurable cardinal. There the decisive fact was that M saw no measurable cardinal before j κ. When κ is an arbitrary measurable cardinal, that argument is unavailable. M could regard κ itself as measurable, witnessed by a different measure. We need an argument capable of distinguishing one particular measure from all the others.

**Theorem 24.1.** If U is a normal measure on a measurable cardinal κ, then U does not belong to the transitive collapse of the ultrapower of V by U.

We will prove this by making one subset of κ whose membership in U cannot be predicted from its initial segments. There are two ingredients. First we must find a way to represent each actual subset of κ by a row of short initial segments. Then we must solve a recursion in which a decision at an index can refer to all preceding decisions but cannot refer to itself.

## Representing a subset by its initial segments

For a subset X of κ let its trace at α be the intersection of X with α. In particular the trace at α carries no information about whether α itself belongs to X.

**Lemma 24.2.** The class of the function sending α to the trace of X at α collapses to X.

**Proof.** Before collapse, taking the intersection of the constant class of X with the identity class gives the class of these traces. Indeed a point represented by f belongs to the latter exactly when on a large set of indices α the value f α belongs both to X and to α. By the binary intersection law this is equivalent to the two separate membership tests. After collapse the intersection is therefore j X intersected with the ordinal represented by identity. Normality identifies this ordinal with κ by Chapter 6 and the critical point calculation. Chapter 23 now says that the intersection is X.

The code checks the coordinate calculation for an arbitrary relation E. The operation cut is assumed to give an intersection with respect to E. In the application this operation is set intersection.
-/

variable {D : Type v}

theorem traceTest (E : D → D → Prop) (cut : D → D → D)
    (law : ∀ a b x, E x (cut a b) ↔ E x a ∧ E x b)
    (X : D) (index : I → D) (z : U.Power D) :
    U.liftRel E z (U.pack (fun i => cut X (index i))) ↔
      U.liftRel E z (U.diag X) ∧ U.liftRel E z (U.pack index) := by
  obtain ⟨f, rfl⟩ := U.representative z
  exact (U.replaceOn U.full (fun i _ => law X (index i) (f i))).trans
    (U.both (fun i => E (f i) X) (fun i => E (f i) (index i)))

/-!
## What a representative of the measure would do

Suppose U itself belonged to M. Choose a function F whose class collapses to U. We do not need the values F α to be measures. Each is a set, so we can ask whether the trace of an arbitrary X at α belongs to F α. Call the answer the prediction at α.

The lifted membership test and Lemma 24.2 now imply the following equivalence for every subset X of κ. The set X belongs to U exactly when the set of indices α predicting yes for X belongs to U. In other words the original ultrafilter vote on X is recovered by a vote on predictions made using only the past of X.

Try this on three stages. At stage zero the predictor sees only the empty history. Suppose it answers yes, and we deliberately record no. At the next stage the history is still the empty set of selected indices, though the stage label is now one. Suppose that predictor answers no. We record yes. The predictor at stage two now sees precisely the singleton of one. Whatever answer it gives we can still record the opposite. Nothing we record changes an earlier predictor's input.

## The recursion that defeats every prediction

Let r be a well-founded relation on a type I. A prediction rule assigns to each i a test of a subset of I. At i we give it the subset of earlier indices where our final record is true. No regularity of these tests is needed. They can be arbitrary functions of their input.

**Lemma 24.3.** There is a record X such that for every i, membership of i in X is the negation of the prediction made at i using the earlier part of X.

**Proof.** By well-founded recursion, at i first form the subset of the predecessors already marked true. Apply the test at i to this subset and record the opposite. The earlier values are available by the recursion hypothesis. If two proposed records disagreed, take a minimal point of disagreement. They would give the test there identical inputs and hence would record the same answer. This also proves uniqueness.

The Lean recursor supplies a function on predecessors, with a proof of the comparison required at each input. The conditional below returns false outside those predecessors. This makes the input an ordinary predicate on all of I while keeping the use of the recursive function legitimate.
-/

def past (r : I → I → Prop) (X : I → Prop) (i : I) : I → Prop :=
  fun k => r k i ∧ X k

theorem opposite (r : I → I → Prop) (wf : WellFounded r)
    (predict : I → (I → Prop) → Prop) :
    ∃ X, ∀ i, X i ↔ ¬ predict i (past r X i) := by
  classical
  let step := fun (i : I) (prev : ∀ k, r k i → Prop) =>
    ¬ predict i (fun k => if h : r k i then prev k h else False)
  let X : I → Prop := wf.fix step
  refine ⟨X, ?_⟩
  intro i
  have eq : X i = step i (fun k _ => X k) := WellFounded.fix_eq wf step i
  have mask : (fun k => if _ : r k i then X k else False) = past r X i := by
    funext k
    by_cases e : r k i
    · simp [past, e]
    · simp [past, e]
  rw [eq]
  change (¬ predict i (fun k => if _ : r k i then X k else False)) ↔ _
  rw [mask]

theorem oppositeUnique (r : I → I → Prop) (wf : WellFounded r)
    (predict : I → (I → Prop) → Prop) (X Y : I → Prop)
    (hx : ∀ i, X i ↔ ¬ predict i (past r X i))
    (hy : ∀ i, Y i ↔ ¬ predict i (past r Y i)) : X = Y := by
  funext i
  apply wf.induction i
  intro j prev
  have e : past r X j = past r Y j := by
    funext k
    apply propext
    exact ⟨fun h => ⟨h.1, (prev k h.1) ▸ h.2⟩,
      fun h => ⟨h.1, (prev k h.1).symm ▸ h.2⟩⟩
  exact propext ((hx j).trans (by rw [e]; exact (hy j).symm))

/-!
## The contradiction

**Proof of Theorem 24.1.** Apply Lemma 24.3 to the ordinal order below κ with the test at α asking whether the supplied set belongs to F α. Let X be the resulting record. The set of indices predicting yes is exactly the complement of X in κ. Yet the representation of U would give the same vote to X and this set of predictions. An ultrafilter gives opposite votes to complementary sets. This contradiction shows that no such representative F exists.

Where was normality needed? Only in Lemma 24.2, to give the identity class the prescribed collapse. The impossibility of recovering every vote from predictions about past values is a theorem about any ultrafilter and any well-founded relation. The following proof verifies this general conclusion.
-/

theorem noPastVote (r : I → I → Prop) (wf : WellFounded r)
    (predict : I → (I → Prop) → Prop) :
    ¬ ∀ X, U.large X ↔ U.large (fun i => predict i (past r X i)) := by
  intro recovers
  obtain ⟨X, oppositeAt⟩ := opposite r wf predict
  let Y := fun i => predict i (past r X i)
  have eq : U.large X ↔ ¬ U.large Y :=
    (U.replaceOn U.full (fun i _ => oppositeAt i)).trans (U.neg Y)
  have bad : U.large Y ↔ ¬ U.large Y := (recovers X).symm.trans eq
  have no : ¬ U.large Y := fun h => bad.mp h h
  exact no (bad.mpr no)

/-!
To connect this obstruction directly to a quotient, suppose each subset has a code in a domain D with a relation E. Present a subset X in the quotient by the row of codes of its traces. No point of the quotient can have exactly the winning rows as its predecessors among these tests. Indeed a representative f of such a point would predict at i by testing the supplied code against f i. This gives the prohibited recovery rule. The identification of these trace rows with the actual subsets of κ after collapse remains the set-theoretic argument of Lemma 24.2.
-/

theorem noRepresentative (r : I → I → Prop) (wf : WellFounded r)
    (code : (I → Prop) → D) (E : D → D → Prop) (z : U.Power D) :
    ¬ ∀ X, U.large X ↔ U.liftRel E (U.pack (fun i => code (past r X i))) z := by
  obtain ⟨f, rfl⟩ := U.representative z
  exact U.noPastVote r wf (fun i S => E (code S) (f i))

/-!
## A first comparison of measures

For two normal measures W and U on the same cardinal, say W is below U in the Mitchell relation when W belongs to the transitive ultrapower by U. Theorem 24.1 proves irreflexivity of this relation. This is one part of understanding its order structure. Irreflexivity alone cannot imply well-foundedness, as the usual strict order on the integers reminds us.

Suppose W is below U. Every subset of κ has already survived the passage to M. Since W is a member of M, the argument of Exercise 14.2 makes it an internal witness to measurability. Under this hypothesis M sees κ as measurable, despite being unable to contain the original U. The contrast with the least measurable cardinal explains why identifying a specific missing measure was necessary.

## Exercises with solutions

**Exercise 24.1 · Permit a glance at the present.** Change the rule so that the predictor at i can also see the decision at i. Construct a predictor recovering every vote, for every ultrafilter.

**Hint.** The predictor may ignore all strictly earlier entries.

**Solution.** Ask whether i belongs to the supplied record. If the input includes the present entry this reproduces X point by point. Hence it reproduces its vote. Trying to form the opposite record now requires the decision at i to be the negation of itself. The recursive argument fails exactly where the comparison ceases to be strict.
-/

def throughNow (r : I → I → Prop) (X : I → Prop) (i k : I) :=
  (r k i ∨ k = i) ∧ X k

theorem presentAllowed (r : I → I → Prop) :
    ∃ predict : I → (I → Prop) → Prop, ∀ X,
      U.large X ↔ U.large (fun i => predict i (throughNow r X i)) := by
  refine ⟨fun i input => input i, ?_⟩
  intro X
  exact U.replaceOn U.full (fun _ _ =>
    ⟨fun h => ⟨Or.inr rfl, h⟩, fun h => h.2⟩)

/-!
**Exercise 24.2 · Predicting on a large set.** Suppose a fixed family of predictions recovers the vote correctly whenever X is large. Is the argument of Theorem 24.1 alone sufficient to refute this weaker claim? What if recovery is required for all X but the predictions are changed arbitrarily off a fixed large set of indices?

**Hint.** First consider the constant yes predictor. For the second question recall the replacement principle of Chapter 1.

**Solution.** A predictor that always answers yes has a large set of yes answers for every large X. The weaker claim is true for that predictor. For the opposite record in the diagonal argument, X is empty. It lies outside the promised domain of correctness. On the other hand, editing predictions off a fixed large set never changes the vote for any input. If the edited predictions recovered all votes, the original ones would too. This contradicts the theorem even if the edited values themselves used the whole record.
-/

theorem editedVote (r : I → I → Prop) (wf : WellFounded r)
    (predict : I → (I → Prop) → Prop)
    (editor : (I → Prop) → I → Prop) (S : I → Prop) (big : U.large S)
    (same : ∀ X i, S i → (editor X i ↔ predict i (past r X i))) :
    ¬ ∀ X, U.large X ↔ U.large (editor X) := by
  intro works
  exact U.noPastVote r wf predict (fun X =>
    (works X).trans (U.replaceOn big (same X)))

theorem alwaysYes (r : I → I → Prop) :
    ∃ predictor : I → (I → Prop) → Prop,
      (∀ X, U.large X → U.large (fun i => predictor i (past r X i))) ∧
      ¬ (∀ X, U.large X ↔ U.large (fun i => predictor i (past r X i))) := by
  refine ⟨fun _ _ => True, fun _ _ => U.full, ?_⟩
  intro all
  exact U.noEmpty ((all (fun _ => False)).mpr U.full)

end Measure
end LargeCardinals

/-!
# Reading notes and conventions

## Following the arguments in the literature

The construction in Chapters 5 through 8 works for an arbitrary binary relation. To compare it with accounts of measurable cardinals, specialize that relation to membership. Our word “large” means membership in an ultrafilter. In a discussion of a general filter, meeting every large set can be weaker than being large. For an ultrafilter these tests coincide by the complement law.

Kameryn J. Williams, [MATH655 Lecture Notes, Part 1.1, Measurable Cardinals](https://juliakw.net/teaching/2019/math655/part1.1.pdf). Compare Proposition 31 with the sequence and rank arguments in Chapters 22 and 23, Proposition 41 with Chapters 4 and 6, and Exercises 42 and 43 with Chapter 15. To see how the two constructions there fit together, represent κ in the collapsed ultrapower by g. Membership of κ in j X means precisely that the preimage of X under g belongs to the original measure. Thus the vote defined from the embedding and the pushforward agree on every subset of κ.

Andrew Marks, [Set Theory](https://math.berkeley.edu/~marks/notes/set_theory_notes_4.pdf). Sections 18 through 20 develop the background for Chapters 9 through 12. Compare Lemma 20.7 with the agreement of levels in Theorem 12.3. In Section 23, Lemma 23.8 and Theorem 23.11 give the critical point computation and Scott's theorem. When reading the latter, mark every occurrence of the word measurable with the world where its quantifiers are evaluated.

## The scope of the formal arguments

The Lean development starts with ordinary types and predicates. Its quotient is a quotient of a type of functions. Every time we move to the whole universe, a separate mathematical argument accounts for the size change. In particular the class construction in Chapter 13, the existence and absoluteness of the constructible hierarchy in ZFC and the interpretation of measurability as a first-order formula are arguments in the text. The formal results on those topics state their structural hypotheses explicitly.

A useful test of the distinction is the surjectivity result in Exercise 16.2. Its proof applies to a relation comparing all distinct indices, to a diagonally closed ultrafilter and to a map with free pushforward. No cardinal existence principle is required for that implication. Producing an uncountable cardinal with its own free, sufficiently complete measure is an entirely different assertion.
-/

