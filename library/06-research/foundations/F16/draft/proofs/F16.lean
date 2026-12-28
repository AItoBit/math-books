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

## Paths through the book

The first fourteen chapters form a route to Scott's theorem. If this is your first encounter with ultrapowers, stop at the end of Chapter 8 and try to recover the witness step of the formula induction without the listing. Then compare the witness you have chosen with the representatives in Chapter 13. The issue of size is the reason a second construction is necessary.

For compactness follow Chapters 15 to 18 and 25 to 36. Read Chapters 37 to 48 before returning to the finite supports of Chapters 73 to 76. For a combinatorial route start with Chapter 4, then read Chapters 19 to 21 and 61 to 72. Chapters 77 to 80 explain how a small supply of names can still generate an elementary substructure. The route through forcing starts with Chapters 49 to 60 and ends with the ideal games in Chapters 81 to 84. Along any route, the first line of a Lean declaration is a way to check the scope of a claim. Keep track of the hypotheses in the preceding variable declarations too.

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

theorem emptyHasNoEdges (V : Measure Nat) (x y : V.Power Nat) :
    ¬ V.liftRel (fun _ _ => False) x y := by
  obtain ⟨f, rfl⟩ := V.representative x
  obtain ⟨g, rfl⟩ := V.representative y
  exact V.noEmpty

theorem twoMinimal (V : Measure Nat) (free : V.Free) :
    V.pack id ≠ V.pack Nat.succ ∧
    (∀ n, V.pack id ≠ V.diag n) ∧ (∀ n, V.pack Nat.succ ≠ V.diag n) := by
  refine ⟨?_, V.identityIsNew free, ?_⟩
  · intro eq
    obtain ⟨i, hi⟩ := V.hasPoint ((V.samePoint _ _).mp eq)
    exact (Nat.ne_of_lt (Nat.lt_succ_self i)) hi
  · intro n eq
    have big : V.large (fun i => i.succ = n) := (V.samePoint _ _).mp eq
    exact free (n-1) (V.up (fun i hi => by omega) big)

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

theorem transposeFails (r : I → I → Prop) (tails : ∀ i, U.large (r i))
    (asym : ∀ i j, r i j → ¬ r j i) :
    ∃ f g : I × I → Bool, (U.product U).pack f = (U.product U).pack g ∧
      (U.product U).pack (fun z => f (z.2,z.1)) ≠
        (U.product U).pack (fun z => g (z.2,z.1)) := by
  classical
  obtain ⟨yes, no⟩ := U.triangle r tails asym
  refine ⟨fun _ => false, fun z => if r z.1 z.2 then false else true, ?_, ?_⟩
  · apply ((U.product U).samePoint _ _).mpr
    exact (U.product U).up (fun z hz => (ite_eq_left hz).symm) yes
  · intro eq
    apply no
    refine (U.product U).up ?_ (((U.product U).samePoint _ _).mp eq)
    intro z hz
    apply Classical.byContradiction
    intro bad
    simp [bad] at hz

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

theorem stationarilyUnbounded (r : I → I → Prop)
    (trans : ∀ a b c, r a b → r b c → r a c)
    (tails : U.Tails r)
    (S : I → Prop) (h : Stationary r S) : UnboundedIn r S := by
  intro a
  apply h (r a)
  constructor
  · intro b
    exact U.hasPoint (U.meet (tails a) (tails b))
  · intro x acc
    obtain ⟨b, hb⟩ := acc.1
    obtain ⟨c, ac, _, cx⟩ := acc.2 b hb
    exact trans _ _ _ ac cx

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

theorem noSingletonLimit (r : I → I → Prop) (irr : ∀ a, ¬ r a a)
    (c a : I) : ¬ Accum r (fun i => i = c) a := by
  intro acc
  obtain ⟨b, hb⟩ := acc.1
  obtain ⟨x, rfl, _, xa⟩ := acc.2 b hb
  obtain ⟨y, eq, xy, _⟩ := acc.2 x xa
  exact irr x (eq ▸ xy)

def belowOmega : Option Nat → Option Nat → Prop
  | some n, some m => n < m
  | some _, none => True
  | none, _ => False

theorem firstLimit : Accum belowOmega (fun i => i ≠ none) none := by
  refine ⟨⟨some 0, trivial⟩, ?_⟩
  rintro (_ | n) h
  · contradiction
  · exact ⟨some (n+1), by simp, Nat.lt_succ_self n, trivial⟩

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

theorem noTotalReflection (r : I → I → Prop) (asym : ∀ a b, r a b → ¬ r b a)
    (d : U.Diagonal r) (tails : U.Tails r) :
    (∀ b, Stationary r (r b)) ∧
    ∀ a, Accum r (fun _ => True) a → ¬ ∀ b, Reflects r (r b) a := by
  refine ⟨fun b => U.stationaryOfLarge r d tails (tails b), ?_⟩
  intro a acc all
  have club : LocalClub r a (fun b => r b a) := by
    refine ⟨fun _ hb => hb, ?_, fun _ hb _ => hb⟩
    intro b ba
    obtain ⟨c, _, bc, ca⟩ := acc.2 b ba
    exact ⟨c, ca, bc⟩
  obtain ⟨b, ab, ba⟩ := all a _ club
  exact asym a b ab ba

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
# 25. A small set with room for every name

Imagine a problem with λ requirements. We can solve any fewer than κ of them together. A first impulse is to take an increasing chain of partial solutions. At limit stages the solutions chosen earlier may be incompatible. Even a chain of small domains can run out of room before it has covered the requirements. We will use all the small domains at once and postpone every decision about compatibility.

Let κ be an uncountable cardinal. For a set X write Pκ X for the set of all subsets of X of size strictly less than κ. A member s of Pκ X will be called a window. We will ask which requirements are visible through s. The cone at x consists of all windows containing x. An ultrafilter U on the windows is **fine** if each cone is large.

The quantifiers matter. For each x, almost every window contains x. It can happen that no window contains every x. Take X of size at least κ. Any particular s misses some x, yet the cone at that x is required to be large. The intersection of all the cones is empty. Thus the number of intersections we can take at once will control the mathematics.

## Two parameters and one convention

We call U κ-complete if intersections of fewer than κ large sets are large. The Lean parameter K is a type of size κ. As in Chapter 2, saying that J is small relative to K means that no injection from K into J exists. When comparing cardinals in the text we use choice. In the code the relation of size is stated using the actual maps, so a proof never has to choose a cardinal representative.

For now several rows may display the same subset. Write R i x if row i displays name x. Fineness is a property of the pair U and R. In the usual example the row is a window and R is membership. Later we shall see why the distinction between arbitrary rows and windows matters for normality.
-/

namespace LargeCardinals
namespace Fine

universe u

variable {K X Y I J A B : Type u}

structure Window (K X : Type u) where
  has : X → Prop
  bound : Measure.Small K {x // has x}

def Sees (U : Measure I) (R : I → X → Prop) : Prop :=
  ∀ x, U.large (fun i => R i x)

def Complete (K : Type u) (U : Measure I) : Prop :=
  ∀ J : Type u, Measure.Small K J → U.ClosedUnder J

def FineAt (K X : Type u) : Prop :=
  ∃ U : Measure (Window K X), Complete K U ∧ Sees U Window.has

/-!
**Proposition 25.1 · Taking a cone over a set.** Suppose U sees each name in X and is closed under intersections indexed by J. For any list e of names indexed by J, almost every row sees every name on the list. In particular, if the rows are windows and U is κ-complete, any prescribed small window is contained in almost every window.

**Proof.** For each j take the cone at e j. The set in question is exactly their intersection. For the second assertion take J to be the set of pairs consisting of a name and evidence that it belongs to the prescribed window. Use the function forgetting that evidence. This application also works for the empty window. No arbitrary element of that window is needed.

If S is large, intersect S with the cone over the prescribed window and take a point. We have proved that every large S is cofinal for inclusion. Cofinality alone gives no decision procedure for membership in U. We will meet disjoint cofinal sets in Chapter 32.
-/

theorem jointCone {U : Measure I} {R : I → X → Prop}
    (fine : Sees U R) (closed : U.ClosedUnder J) (e : J → X) :
    U.large (fun i => ∀ j, R i (e j)) :=
  closed (fun j i => R i (e j)) (fun j => fine (e j))

def Extends (s t : Window K X) : Prop :=
  ∀ x, s.has x → t.has x

theorem containsWindow {U : Measure (Window K X)}
    (fine : Sees U Window.has) (all : Complete K U) (s : Window K X) :
    U.large (Extends s) := by
  have h := jointCone fine (all _ s.bound) Subtype.val
  exact U.up (fun t a x hx => a ⟨x, hx⟩) h

theorem cofinal {U : Measure (Window K X)}
    (fine : Sees U Window.has) (all : Complete K U)
    {S : Window K X → Prop} (large : U.large S) (s : Window K X) :
    ∃ t, S t ∧ Extends s t :=
  U.hasPoint (U.meet large (containsWindow fine all s))

/-!
## The boundary at κ

**Proposition 25.2.** If K injects into X, every fine ultrafilter on Pκ X is free. Such an ultrafilter fails closure under K-indexed intersections.

**Proof.** Suppose the singleton of s were large. Every cone would meet this singleton, so s would contain X. Restricting the given injection to its codomain inside s contradicts smallness. For the second assertion merely demand the cones at the names in the range of the injection simultaneously. A point in their intersection gives the same impossible injection.

The second conclusion explains a common convention. A κ-complete measure can fail at an intersection of exactly κ sets. Demanding closure at κ itself would rule out the examples we are trying to study.
-/

theorem missingName (s : Window K X) (e : K → X)
    (inj : Function.Injective e) : ¬ ∀ k, s.has (e k) := by
  intro hit
  apply s.bound (fun k => ⟨e k, hit k⟩)
  exact fun _ _ h => inj (congrArg Subtype.val h)

theorem freeWindows {U : Measure (Window K X)}
    (fine : Sees U Window.has) (e : K → X) (inj : Function.Injective e) :
    U.Free := by
  intro s point
  apply missingName s e inj
  intro k
  obtain ⟨_, rfl, h⟩ := U.hasPoint (U.meet point (fine (e k)))
  exact h

theorem tooManyCones {U : Measure (Window K X)}
    (fine : Sees U Window.has) (e : K → X) (inj : Function.Injective e) :
    ¬ U.ClosedUnder K := by
  intro closed
  obtain ⟨s, h⟩ := U.hasPoint (jointCone fine closed e)
  exact missingName s e inj h

/-!
**Exercise 25.1 · The tiny case.** Construct a fine κ-complete ultrafilter when X has size less than κ. Locate the point supporting any such ultrafilter.

**Hint.** Check whether X itself is a window.

**Solution.** Use the window whose membership test is always true. An injection into its subtype would yield an injection into X by forgetting the proof of membership. The principal measure there is closed under arbitrary intersections. Conversely intersect all the cones, using smallness of X. Almost every window contains every name, so by extensionality it equals the full window. The two proofs of smallness introduce no distinction between windows.
-/

def whole (h : Measure.Small K X) : Window K X where
  has := fun _ => True
  bound := by
    intro f inj
    exact h (fun k => (f k).val) (fun _ _ e => inj (Subtype.ext e))

theorem fineSmall (h : Measure.Small K X) : FineAt K X :=
  ⟨Measure.atPoint (whole h), fun _ _ _ good j => good j, fun _ => trivial⟩

theorem forcedPoint (h : Measure.Small K X) {U : Measure (Window K X)}
    (fine : Sees U Window.has) (all : Complete K U) :
    U.large (fun s => s = whole h) := by
  refine U.up ?_ (jointCone fine (all _ h) id)
  rintro ⟨p, hp⟩ hit
  have e : p = (fun _ => True) :=
    funext (fun x => propext ⟨fun _ => trivial, fun _ => hit x⟩)
  cases e
  rfl

/-!
**Exercise 25.2 · Compress the rows.** Suppose rows indexed by I are all small, and a κ-complete ultrafilter on I sees every name. Obtain a witness to FineAt on the actual set of windows.

**Hint.** Send a row to the set of names it displays.

**Solution.** Push U forward by that map. The preimage of a cone is the original set of indices displaying the chosen name. The calculation of intersections under pushforward in Chapter 15 supplies completeness. This compression will allow us to construct measures using convenient auxiliary index sets.
-/

theorem compress {U : Measure I} {R : I → X → Prop}
    (all : Complete K U) (fine : Sees U R)
    (bound : ∀ i, Measure.Small K {x // R i x}) : FineAt K X := by
  let p : I → Window K X := fun i => ⟨R i, bound i⟩
  exact ⟨U.push p, fun J small => U.pushClosed p (all J small), fine⟩


/-!
# 26. A measurable cardinal in the margins

How large must the index set of the preceding construction be? Suppose that to each x in X we assign a large set A x of indices, with the restriction that any one index belongs to fewer than κ of the sets, counting repetitions. Such an indexed family is called a **regularizing family** of this size and multiplicity. Reading the incidence matrix by rows, we see a list of small windows. Reading by columns, we see evidence of fineness. Exercise 25.2 turns this observation into a criterion for obtaining a fine measure.

In this chapter assume κ ≤ λ, where λ is the size of X. We will recover a measure on κ itself, and learn how the larger parameter λ continues to matter.

## A counting argument with two outputs

**Proposition 26.1.** If S is a large set of rows of a regularizing family, then X is the union of the windows in S. More precisely, X injects into the set of incident pairs whose first coordinate belongs to S. For infinite κ and λ as above, S has size at least λ provided λ exceeds κ or κ is regular or U is κ-complete.

**Proof.** The cone at x meets S, so choose a row in the intersection. Send x to that row together with the very occurrence of x in it. Projecting to the name recovers x. The argument bounds λ by the sum of the sizes of the windows in S.

For λ greater than κ this sum is at most the size of S times κ. If S had size less than λ, the product would be at most the larger of the two factors and hence less than λ, an impossibility. At λ equal to κ, the estimate by the product can give equality even for small S. If κ is regular, a union of fewer than κ small sets is small and this settles the endpoint. Without regularity, assume also κ-completeness of U. For each row in S choose a missed name. If S were small, intersect the corresponding cones with S. A row in this intersection sees the very name chosen to be missing there.

The last proof is especially useful because it avoids assuming regularity of κ on the way to proving it. The Lean statements record the injection and the direct argument at the endpoint. The comparison of products above is the ordinary arithmetic of infinite cardinals with choice. The claim about the size of S uses either λ greater than κ, regularity, or κ-completeness.
-/

def Incidence (R : I → X → Prop) (S : I → Prop) :=
  {p : I × X // S p.1 ∧ R p.1 p.2}

theorem countPairs {U : Measure I} {R : I → X → Prop}
    (fine : Sees U R) {S : I → Prop} (large : U.large S) :
    ∃ f : X → Incidence R S, Function.Injective f := by
  have hit (x : X) := U.hasPoint (U.meet large (fine x))
  obtain ⟨row, good⟩ := Classical.skolem.mp hit
  refine ⟨fun x => ⟨(row x, x), good x⟩, ?_⟩
  exact fun _ _ h => congrArg (fun p : Incidence R S => p.val.2) h

theorem manyRows {U : Measure (Window K X)}
    (fine : Sees U Window.has) (all : Complete K U)
    (e : K → X) (inj : Function.Injective e)
    {S : Window K X → Prop} (large : U.large S) :
    ¬ Measure.Small K {s // S s} := by
  intro small
  have miss (s : {s // S s}) : ∃ k, ¬ s.val.has (e k) :=
    Classical.not_forall.mp (missingName s.val e inj)
  obtain ⟨m, hm⟩ := Classical.skolem.mp miss
  have cones := jointCone fine (all _ small) (fun s => e (m s))
  obtain ⟨s, hs, hit⟩ := U.hasPoint (U.meet large cones)
  exact hm ⟨s, hs⟩ (hit ⟨s, hs⟩)

/-!
## Choosing a hole

**Theorem 26.2 · Measurability from a single target.** Let κ be uncountable and let X have size at least κ. If Pκ X carries a fine κ-complete measure, then κ is measurable.

**Proof.** Fix an injection e of κ into X. Each window s omits at least one point e k. Choose an index m s of an omission and push the measure forward by m. For any fixed k, the fiber over k is disjoint from the cone at e k. Since the latter is large, the fiber is small in the sense of the measure. Hence the new measure is free. Completeness passes to the pushforward, which therefore witnesses measurability.

There is no need to choose the least omitted point. An arbitrary choice gives the required free measure. Choosing the least one will tell us more about the distribution of the choices. The difference is worth tracking because a free image of a normal measure can lose normality.
-/

theorem omittedFree {U : Measure I} {R : I → X → Prop}
    (fine : Sees U R) (e : K → X) (m : I → K)
    (miss : ∀ i, ¬ R i (e (m i))) : (U.push m).Free := by
  intro k h
  obtain ⟨i, hki, hit⟩ := U.hasPoint (U.meet h (fine (e k)))
  exact miss i (hki.symm ▸ hit)

theorem measurableFromWindows (h : FineAt K X)
    (e : K → X) (inj : Function.Injective e)
    (unc : ∀ f : K → Nat, ¬ Function.Injective f) :
    ∃ V : Measure K, V.MeasurableData := by
  obtain ⟨U, all, fine⟩ := h
  have miss (s : Window K X) : ∃ k, ¬ s.has (e k) :=
    Classical.not_forall.mp (missingName s e inj)
  obtain ⟨m, hm⟩ := Classical.skolem.mp miss
  exact ⟨U.push m, unc, omittedFree fine e m hm,
    fun J small => U.pushClosed m (all J small)⟩

/-!
**Corollary 26.3.** A single witness at or above κ forces regularity and the strong limit property of κ. Indeed, apply Theorem 26.2 and the two obstructions of Chapter 3. The hypotheses for that chapter now hold on a set of size κ. Applying them directly to the index set Pκ X would require a stronger completeness assumption.

For the checked version, regularity is expressed as the impossibility of covering K by a small family of small subsets. Taking the subsets to be initial segments gives the usual cofinality consequence. The strong limit assertion excludes an injection of K into the power set of any smaller type.
-/

theorem twoBounds (h : FineAt K X) (e : K → X)
    (inj : Function.Injective e) (unc : ∀ f : K → Nat, ¬ Function.Injective f)
    (sm : Measure.Small K J) :
    (∀ S : J → K → Prop, (∀ j, Measure.Small K {i // S j i}) →
      ∃ i, ∀ j, ¬ S j i) ∧ Measure.Small K (J → Prop) := by
  obtain ⟨V, data⟩ := measurableFromWindows h e inj unc
  exact ⟨V.noSmallCover data sm, V.strongLimit data sm⟩

/-!
**Exercise 26.1 · A distribution of holes.** Order K by a strict relation. Suppose the segment up to and including each k is small. Prove that the omitted index is above k almost everywhere if the relation compares any two distinct elements.

**Hint.** Form the cone over all names whose indices are at most k.

**Solution.** Intersect the cones at the images of all indices below or equal to k. On the resulting large set, the omitted index cannot be one of those indices. By comparability it is above k. Even here the choice of the omission did not matter. A least omission would say additionally that the whole segment strictly below the moving index is visible in its own row.
-/

theorem holesHigh {U : Measure I} {R : I → X → Prop}
    (fine : Sees U R) (all : Complete K U) (e : K → X) (m : I → K)
    (miss : ∀ i, ¬ R i (e (m i))) (r : K → K → Prop)
    (cmp : ∀ a b, r a b ∨ a = b ∨ r b a) (k : K)
    (small : Measure.Small K {a // r a k ∨ a = k}) :
    U.large (fun i => r k (m i)) := by
  have h := jointCone fine (all _ small) (fun a => e a.val)
  refine U.up ?_ h
  intro i hit
  rcases cmp (m i) k with lt | eq | gt
  · exact False.elim (miss i (hit ⟨m i, Or.inl lt⟩))
  · exact False.elim (miss i (hit ⟨m i, Or.inr eq⟩))
  · exact gt

/-!
**Exercise 26.2 · Return from κ.** Starting with a measurable κ, make a fine κ-complete measure on Pκ κ. This gives the converse to Theorem 26.2 at the endpoint.

**Hint.** Put all the predecessors of α in the row indexed by α.

**Solution.** In the ordinal order every strict predecessor set is small. The rows showing a fixed β are the indices greater than β. Their complement is small, hence cannot be large by uniformity. Push forward by the predecessor map. In the formal argument the order hypotheses state explicitly that the rows and the complements of the columns are small. This also works for relations that have no least element.
-/

theorem windowsFromOrder {V : Measure K} (data : V.MeasurableData)
    (r : K → K → Prop)
    (rows : ∀ i, Measure.Small K {x // r x i})
    (miss : ∀ x, Measure.Small K {i // ¬ r x i}) : FineAt K K := by
  have fine : Sees V (fun i x => r x i) := by
    intro x
    apply Classical.byContradiction
    intro h
    exact V.uniform data ((V.neg _).mpr h) (miss x)
  exact compress data.complete fine rows


/-!
# 27. Changing the set of names

Fix sets X and Y. A city map uses street addresses, while a county map uses districts. Replacing each visible address by its district produces a small collection of districts from any small collection of addresses. In the other direction, asking for every address in a displayed district may produce a very large set. This asymmetry explains why two useful ways of changing names have different hypotheses.

## Restriction along an injection

Given an injection e from Y to X, project a window s on X to the window of those y for which e y belongs to s. This is inverse image. Any injection of K into the projection would compose with e to give an injection into s. We denote the projection by p. If U is a measure on the original windows, a property B belongs to the projected measure just when B of p s holds for almost every s.

**Theorem 27.1 · Downward passage.** If Y injects into X, then FineAt K X implies FineAt K Y.

**Proof.** The preimage under p of the cone at y is the cone at e y. Thus pushing the measure forward by p preserves fineness. The proof for completeness is exactly the pushforward calculation of Chapter 15.

There is a useful strengthening. Given injections from Z into Y and Y into X, projecting twice and projecting along the composite give equal windows at every row. Consequently every subset of Pκ Z receives the same decision along either route. This is stronger than showing that some measure exists at the smaller target.
-/

theorem sameWindow {s t : Window K X}
    (h : ∀ x, s.has x ↔ t.has x) : s = t := by
  cases s with
  | mk p hp =>
    cases t with
    | mk q hq =>
      have e : p = q := funext (fun x => propext (h x))
      cases e
      rfl

def project (e : Y → X) (inj : Function.Injective e)
    (s : Window K X) : Window K Y where
  has := fun y => s.has (e y)
  bound := by
    intro f hf
    apply s.bound (fun k => ⟨e (f k).val, (f k).property⟩)
    exact fun _ _ h => hf (Subtype.ext (inj (congrArg Subtype.val h)))

theorem down (w : FineAt K X) (e : Y → X) (inj : Function.Injective e) :
    FineAt K Y := by
  obtain ⟨U, all, fine⟩ := w
  exact ⟨U.push (project e inj),
    fun J sm => U.pushClosed _ (all J sm), fun y => fine (e y)⟩

theorem projectTwice (e : Y → X) (he : Function.Injective e)
    (d : A → Y) (hd : Function.Injective d) (s : Window K X) :
    project d hd (project e he s) = project (e ∘ d) (he.comp hd) s :=
  sameWindow (fun _ => Iff.rfl)

theorem twiceOnSets (U : Measure (Window K X))
    (e : Y → X) (he : Function.Injective e)
    (d : A → Y) (hd : Function.Injective d) (S : Window K A → Prop) :
    ((U.push (project e he)).push (project d hd)).large S ↔
      (U.push (project (e ∘ d) (he.comp hd))).large S := by
  change U.large (fun s => S (project d hd (project e he s))) ↔ _
  simp only [projectTwice]
  rfl

/-!
## Direct image under an arbitrary map

Send each name x to q x in Y. Define the image of s to consist of all q x with x in s. To prove that the image is small, suppose K injects into it. Choose one preimage in s for each value of the injection. If two selected points agree, applying q shows that the two original values agree, so their indices agree. We have contradicted smallness of s. This is a small but genuine use of choice in our treatment.

**Proposition 27.2.** For fine U, the image construction gives a fine pushforward precisely when q is onto.

**Proof.** When q hits y at x, a row showing x has image showing y. Upward closure gives the required cone. Conversely a large image cone has a point. The definition of that point being in the cone supplies a preimage of y.

Both results apply to a bijection. They also apply to a nonempty subset Y of X. For the direct image method, send names outside Y to one fixed element of Y. This last choice changes some windows. It is natural to ask whether it changes the measure.
-/

def image (q : X → Y) (s : Window K X) : Window K Y where
  has := fun y => ∃ x, s.has x ∧ q x = y
  bound := by
    intro f inj
    have pick (k : K) : ∃ x, s.has x ∧ q x = (f k).val :=
      (f k).property
    obtain ⟨g, h⟩ := Classical.skolem.mp pick
    apply s.bound (fun k => ⟨g k, (h k).1⟩)
    intro a b eq
    have e : g a = g b := congrArg Subtype.val eq
    exact inj (Subtype.ext ((h a).2.symm.trans
      ((congrArg q e).trans (h b).2)))

theorem fineImage {U : Measure (Window K X)} (fine : Sees U Window.has)
    (q : X → Y) :
    Sees (U.push (image q)) Window.has ↔ ∀ y, ∃ x, q x = y := by
  constructor
  · intro see y
    have hit : U.large (fun s => (image q s).has y) := see y
    obtain ⟨_, x, _, eq⟩ := U.hasPoint hit
    exact ⟨x, eq⟩
  · intro onto y
    obtain ⟨x, rfl⟩ := onto y
    exact U.up (fun _ h => ⟨x, h, rfl⟩) (fine x)

/-!
**Exercise 27.1 · One default name.** Let e from Y to X be injective. Suppose q sends e y back to y and sends every point outside the range of e to b. Compare direct image under q with projection along e for a fine measure.

**Hint.** Work on the cone at e b.

**Solution.** If the projection shows y, then e y witnesses that the image shows y. Conversely suppose x in s maps to y. In the range of e, the inverse law gives e y equal to x. Off that range we have y equal to b, and the cone has already put e b in s. Thus the two windows agree almost everywhere, and the pushforwards make exactly the same decisions.
-/

theorem defaultImage {U : Measure (Window K X)} (fine : Sees U Window.has)
    (e : Y → X) (inj : Function.Injective e) (q : X → Y) (b : Y)
    (left : ∀ y, q (e y) = y)
    (rest : ∀ x, e (q x) = x ∨ q x = b) :
    U.pack (image q) = U.pack (project e inj) := by
  apply (U.samePoint _ _).mpr
  refine U.up ?_ (fine (e b))
  intro s hb
  apply sameWindow
  intro y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change s.has (e (q x))
    rcases rest x with eq | eq
    · exact eq.symm ▸ hx
    · rw [eq]
      exact hb
  · exact fun hy => ⟨e y, hy, left y⟩

/-!
**Exercise 27.2 · The missing direction.** For inclusion of Y in X, send a window on Y to the same subset of X. Prove that restriction gets the original window back. Can a measure obtained by this inclusion be fine on X if any name is omitted?

**Hint.** Inspect a single cone outside the range.

**Solution.** A point e y belongs to the image of a window precisely when some e z with z in that window equals e y. Injectivity forces z equal to y. In the other direction use z equal to y. Nevertheless any omitted x has empty cone preimage. A right inverse for the projection on windows need not lift fineness. Establishing fineness at larger and larger targets is a substantive requirement.
-/

theorem projectImage (e : Y → X) (inj : Function.Injective e)
    (s : Window K Y) : project e inj (image e s) = s := by
  apply sameWindow
  intro y
  constructor
  · rintro ⟨z, hz, eq⟩
    exact inj eq ▸ hz
  · exact fun h => ⟨y, h, rfl⟩

theorem noLift (V : Measure (Window K Y)) (e : Y → X) (x : X)
    (omitted : ∀ y, e y ≠ x) : ¬ Sees (V.push (image e)) Window.has := by
  intro h
  have hit : V.large (fun s => (image e s).has x) := h x
  obtain ⟨_, y, _, eq⟩ := V.hasPoint hit
  exact omitted y eq


/-!
# 28. Strong compactness as an extension principle

A proper filter can leave many questions undecided. An ordinary ultrafilter extension answers them, but finite intersection arguments do not ensure that the answers respect countably many earlier decisions. For a κ-complete filter one would like to extend it and keep its entire completeness. We now have a precise candidate for the extra strength needed.

Throughout this chapter κ is an uncountable regular cardinal. We say that κ is **strongly compact** if for every set X there is a fine κ-complete ultrafilter on Pκ X. By Chapter 27 it suffices to consider arbitrarily large cardinals as targets. We shall prove the extension characterization. To locate the role of regularity we first treat arbitrary systems of sets.

## A criterion using only intersections

Take a set A of possible answers and a set X of tests. Write H x a if answer a passes test x. Assume that each small subfamily of tests has a common answer. We include the empty subfamily, which in particular requires A to be nonempty.

**Theorem 28.1 · Simultaneous extension.** The following principles are equivalent. Every target carries a fine κ-complete measure on its small windows. Every family of tests as above has a κ-complete ultrafilter on A which regards each test as large.

**Proof.** Choose an answer a s passing the tests in s. Put the fine measure on the windows and push it forward by this choice of answers. For a fixed test x, the rows on which a s passes include the cone at x. Hence passing x is large. Completeness passes to the pushforward.

Conversely, let A be the set of windows on X, and use membership of x as test x. Any small list of these tests has a simultaneous answer, namely the window of the names on the list. By the extension principle there is a κ-complete ultrafilter regarding each such test as large. This is precisely fineness.

The argument has placed an ultrafilter on possible answers. It gives no single answer passing every test. For the cone tests themselves and large X, such an answer is impossible. Chapter 29 will isolate additional features of a problem that permit a single answer.
-/

def AllTargets (K : Type u) : Prop :=
  ∀ X : Type u, FineAt K X

def Locally (K : Type u) (H : X → A → Prop) : Prop :=
  ∀ s : Window K X, ∃ a, ∀ x, s.has x → H x a

def ExtendFamilies (K : Type u) : Prop :=
  ∀ X A : Type u, ∀ H : X → A → Prop, Locally K H →
    ∃ W : Measure A, Complete K W ∧ ∀ x, W.large (H x)

theorem measureOnAnswers (h : FineAt K X) (H : X → A → Prop)
    (loc : Locally K H) :
    ∃ W : Measure A, Complete K W ∧ ∀ x, W.large (H x) := by
  obtain ⟨U, all, fine⟩ := h
  obtain ⟨answer, ok⟩ := Classical.skolem.mp loc
  refine ⟨U.push answer, fun J sm => U.pushClosed _ (all J sm), ?_⟩
  intro x
  exact U.up (fun s hx => ok s x hx) (fine x)

theorem familiesIff : AllTargets K ↔ ExtendFamilies K := by
  constructor
  · exact fun h X _ H loc => measureOnAnswers (h X) H loc
  · intro ext X
    exact ext X (Window K X) (fun x s => s.has x)
      (fun s => ⟨s, fun _ hx => hx⟩)

/-!
## Extension of a proper filter

**Theorem 28.2.** For a regular uncountable κ, strong compactness is equivalent to the assertion that every proper κ-complete filter extends to a κ-complete ultrafilter on the same set.

**Proof, forward direction.** Make one test for every member B of the filter. The test asks that a point belong to B. A small list of filter members has intersection in the filter. Since the filter is proper, this intersection has a point. Apply Theorem 28.1. The resulting measure regards each filter member as large and so extends the filter.

In the following record we can use the existence of a point in every filter member as the properness condition. Given upward closure this is equivalent in classical logic to excluding the empty set.
-/

structure CompleteFilter (K A : Type u) where
  big : (A → Prop) → Prop
  hasPoint : ∀ {S}, big S → ∃ a, S a
  up : ∀ {S T}, (∀ a, S a → T a) → big S → big T
  full : big (fun _ => True)
  meet : ∀ {S T}, big S → big T → big (fun a => S a ∧ T a)
  many : ∀ J : Type u, Measure.Small K J → ∀ B : J → A → Prop,
    (∀ j, big (B j)) → big (fun a => ∀ j, B j a)

def ExtendFilters (K : Type u) : Prop :=
  ∀ A : Type u, ∀ F : CompleteFilter K A,
    ∃ W : Measure A, Complete K W ∧ ∀ S, F.big S → W.large S

theorem extendFilter (strong : AllTargets K) : ExtendFilters K := by
  intro A F
  let D := {B // F.big B}
  have loc : Locally K (fun b : D => b.val) := by
    intro s
    let H := fun j : {b // s.has b} => j.val.val
    have h := F.many _ s.bound H (fun j => j.val.property)
    obtain ⟨a, hit⟩ := F.hasPoint h
    exact ⟨a, fun b hb => hit ⟨b, hb⟩⟩
  obtain ⟨W, all, large⟩ := measureOnAnswers (strong D) _ loc
  exact ⟨W, all, fun S h => large ⟨S, h⟩⟩

/-!
**Proof, reverse direction.** On Pκ X take as filter members those sets containing a full cone over some small window s. Each member contains its witnessing window. The entire space contains the cone over the empty set. Upward closure uses the same witness. The union of two witnesses works for a binary intersection. For a family of fewer than κ witnesses, take their union. Regularity makes this a window, and every extension of it belongs to every set in the family. This proves κ-completeness. Extending this filter as in the hypothesis gives a fine ultrafilter, since each cone over a singleton is a filter member.

For clarity we package the elementary size facts as a property of the partially ordered set of windows. We require a window through each name, a common upper bound for every pair, and upper bounds for all small families, including the empty family. For a regular infinite cardinal the union argument just given verifies these hypotheses.
-/

structure Directed (K X : Type u) : Prop where
  start : Nonempty (Window K X)
  point : ∀ x : X, ∃ s : Window K X, s.has x
  pair : ∀ s t : Window K X, ∃ w, Extends s w ∧ Extends t w
  family : ∀ J : Type u, Measure.Small K J → ∀ s : J → Window K X,
    ∃ w, ∀ j, Extends (s j) w

def ConeBig (S : Window K X → Prop) : Prop :=
  ∃ s, ∀ t, Extends s t → S t

theorem transWindow {s t w : Window K X} (a : Extends s t)
    (b : Extends t w) : Extends s w :=
  fun x h => b x (a x h)

def coneFilter (d : Directed K X) : CompleteFilter K (Window K X) where
  big := ConeBig
  hasPoint := by
    rintro S ⟨s, h⟩
    exact ⟨s, h s (fun _ a => a)⟩
  up := by
    rintro S T sub ⟨s, h⟩
    exact ⟨s, fun t ht => sub t (h t ht)⟩
  full := by
    obtain ⟨s⟩ := d.start
    exact ⟨s, fun _ _ => trivial⟩
  meet := by
    rintro S T ⟨s, hs⟩ ⟨t, ht⟩
    obtain ⟨w, sw, tw⟩ := d.pair s t
    exact ⟨w, fun z wz =>
      ⟨hs z (transWindow sw wz), ht z (transWindow tw wz)⟩⟩
  many := by
    intro J sm B h
    unfold ConeBig at h
    obtain ⟨s, hs⟩ := Classical.skolem.mp h
    obtain ⟨w, hw⟩ := d.family J sm s
    exact ⟨w, fun z wz j => hs j z (transWindow (hw j) wz)⟩

theorem filtersIff (reg : ∀ X : Type u, Directed K X) :
    AllTargets K ↔ ExtendFilters K := by
  refine ⟨extendFilter, ?_⟩
  intro ext X
  obtain ⟨U, all, big⟩ := ext _ (coneFilter (reg X))
  refine ⟨U, all, fun x => big _ ?_⟩
  obtain ⟨s, hs⟩ := (reg X).point x
  exact ⟨s, fun _ sub => sub x hs⟩

/-!
**Exercise 28.1 · The least filter.** Show that every fine κ-complete ultrafilter contains the cone filter. Does this step use regularity?

**Hint.** Return to a prescribed window in Proposition 25.1.

**Solution.** If a set contains everything above s, intersect the cones at the names in s and apply upward closure. Only the size of s matters. Regularity entered the argument to show that the cone filter itself was complete. The same containment proof works for a fine κ-complete proper filter.
-/

theorem extendsCones {U : Measure (Window K X)}
    (fine : Sees U Window.has) (all : Complete K U)
    {S : Window K X → Prop} (h : ConeBig S) : U.large S := by
  obtain ⟨s, hs⟩ := h
  exact U.up hs (containsWindow fine all s)

/-!
**Exercise 28.2 · Singular failure.** Suppose a small family of windows has union X and K injects into X. Can a fine κ-complete measure exist? Explain the case of a singular cardinal κ.

**Hint.** Demand each of the windows separately before demanding all of them.

**Solution.** Each window determines a large cone. Intersect those cones with the proposed completeness. A point in the intersection contains the union, contradicting its own size. When X is κ and κ is singular, express κ as the union of an increasing cofinal sequence of bounded initial segments of length less than κ. These segments give the forbidden family. This proves failure without first recovering a measurable cardinal.
-/

theorem smallCoverImpossible (sm : Measure.Small K J)
    (s : J → Window K X) (cover : ∀ x, ∃ j, (s j).has x)
    (e : K → X) (inj : Function.Injective e) : ¬ FineAt K X := by
  rintro ⟨U, all, fine⟩
  have h := all _ sm _ (fun j => containsWindow fine all (s j))
  obtain ⟨t, ht⟩ := U.hasPoint h
  apply missingName t e inj
  intro k
  obtain ⟨j, hj⟩ := cover (e k)
  exact ht j _ hj


/-!
# 29. Local truth and a global assignment

Consider a puzzle with a set A of switches, each either on or off. A rule can depend on any small set of switches, and the entire puzzle can have arbitrarily many rules. A rule might say that exactly one of a countable list is on. Another may forbid a specified pattern. The rules need not be given by finite sentences. We ask whether solving every small collection of rules guarantees a single solution to them all.

An assignment is a predicate v on A, with v a meaning that a is on. A test P on assignments has **support** s if the truth of P is unchanged when two assignments agree on s. An assignment to just the switches mentioned by a collection of rules can be extended to all the others by turning them off.

## How to take a limit of solutions

Given assignments v i and an ultrafilter U on the indices, define their limit w by turning on a exactly if the indices turning on a are large. For each fixed a, almost every v i agrees with w there by the decision law. If U is κ-complete, this agreement holds simultaneously on any one small support.

**Theorem 29.1.** Suppose Pκ X carries a fine κ-complete ultrafilter. For each rule x in X let H x have a small support. If every small selection of the rules can be solved, they can all be solved.

**Proof.** By Theorem 28.1 put a κ-complete ultrafilter on assignments that makes each rule large. Form the limit of the assignments using this measure, taking the assignment itself at each index. Fix x and a small support for its rule. Almost every assignment agrees with the limit on this support, and almost every assignment passes the rule. A point in the intersection witnesses that the limit passes. The limit was chosen before x, so it works for every x.

Observe the two uses of smallness. The hypothesis on the number of rules solved together produces the ultrafilter. The bound on the number of switches examined by one rule enables the last inference.
-/

def Supports (s : Window K A) (P : (A → Prop) → Prop) : Prop :=
  ∀ v w, (∀ a, s.has a → (v a ↔ w a)) → (P v ↔ P w)

def limitVote (U : Measure I) (v : I → A → Prop) (a : A) : Prop :=
  U.large (fun i => v i a)

theorem matchOn {U : Measure I} (all : Complete K U)
    (v : I → A → Prop) (s : Window K A) :
    U.large (fun i => ∀ a, s.has a → (v i a ↔ limitVote U v a)) := by
  have h := all _ s.bound _
    (fun a => U.agreesWithVote (fun i => v i a.val))
  exact U.up (fun _ ok a ha => ok ⟨a, ha⟩) h

theorem testAtLimit {U : Measure I} (all : Complete K U)
    (v : I → A → Prop) {s : Window K A} {P : (A → Prop) → Prop}
    (supp : Supports s P) :
    U.large (fun i => P (v i)) ↔ P (limitVote U v) := by
  have replace := U.replaceOn (matchOn all v s)
    (fun i ok => supp (v i) (limitVote U v) ok)
  exact replace.trans (U.constant _)

def Solvable (K : Type u) : Prop :=
  ∀ X A : Type u, ∀ H : X → (A → Prop) → Prop,
    (∀ x, ∃ s : Window K A, Supports s (H x)) →
    Locally K H → ∃ w, ∀ x, H x w

theorem solveTests (h : FineAt K X) (H : X → (A → Prop) → Prop)
    (supp : ∀ x, ∃ s : Window K A, Supports s (H x))
    (loc : Locally K H) : ∃ w, ∀ x, H x w := by
  obtain ⟨U, all, hit⟩ := measureOnAnswers h H loc
  refine ⟨limitVote U id, ?_⟩
  intro x
  obtain ⟨s, hs⟩ := supp x
  exact (testAtLimit all id hs).mp (hit x)

/-!
## Reversing the argument

To turn a puzzle back into an ultrafilter, make one switch for every subset of a set B. A point b gives an assignment by turning on exactly the sets containing b. We shall force a global assignment w to look like a point on every small list of switches. The point is allowed to change with the list.

**Lemma 29.2 · Local evaluation.** If every small restriction of w agrees with evaluation at some point, then w is a κ-complete ultrafilter.

**Proof.** Inspect the switch for the whole space. Every possible evaluating point turns it on. For upward closure inspect two switches S and T together, where S is contained in T. A point in S belongs to T. For complementation inspect S and its complement. Exactly one contains the point. Finally, for any small collection of sets, inspect its switches along with the switch for the intersection. The evaluating point is in that intersection precisely when all the given switches are on. This gives both ordinary intersection and κ-completeness.

We use a common upper bound for the windows holding the switches to be inspected. Only the names of these switches need to be collected. Their underlying subsets of B may be enormous.
-/

def LooksLikePoint (K : Type u) (w : (B → Prop) → Prop) : Prop :=
  ∀ s : Window K (B → Prop), ∃ b, ∀ S, s.has S → (w S ↔ S b)

theorem inspectPair (d : Directed K (B → Prop))
    {w : (B → Prop) → Prop} (h : LooksLikePoint K w) (S T : B → Prop) :
    ∃ b, (w S ↔ S b) ∧ (w T ↔ T b) := by
  obtain ⟨s, hs⟩ := d.point S
  obtain ⟨t, ht⟩ := d.point T
  obtain ⟨r, sr, tr⟩ := d.pair s t
  obtain ⟨b, hb⟩ := h r
  exact ⟨b, hb S (sr S hs), hb T (tr T ht)⟩

def pointMeasure (d : Directed K (B → Prop))
    (w : (B → Prop) → Prop) (h : LooksLikePoint K w) : Measure B where
  large := w
  full := by
    obtain ⟨b, hit, _⟩ := inspectPair d h (fun _ => True) (fun _ => True)
    exact hit.mpr trivial
  up := by
    intro S T sub a
    obtain ⟨b, hs, ht⟩ := inspectPair d h S T
    exact ht.mpr (sub b (hs.mp a))
  meet := by
    intro S T a b
    obtain ⟨s, hs⟩ := d.point S
    obtain ⟨t, ht⟩ := d.point T
    obtain ⟨r, hr⟩ := d.point (fun i => S i ∧ T i)
    obtain ⟨p, sp, tp⟩ := d.pair s t
    obtain ⟨q, pq, rq⟩ := d.pair p r
    obtain ⟨i, hi⟩ := h q
    exact (hi _ (rq _ hr)).mpr
      ⟨(hi _ (pq _ (sp _ hs))).mp a, (hi _ (pq _ (tp _ ht))).mp b⟩
  neg := by
    intro S
    obtain ⟨i, hs, hn⟩ := inspectPair d h S (fun i => ¬ S i)
    exact hn.trans (not_congr hs.symm)

theorem pointComplete (d : Directed K (B → Prop))
    (w : (B → Prop) → Prop) (h : LooksLikePoint K w) :
    Complete K (pointMeasure d w h) := by
  intro J sm S large
  obtain ⟨s, hs⟩ := Classical.skolem.mp (fun j => d.point (S j))
  obtain ⟨r, hr⟩ := d.family J sm s
  obtain ⟨t, ht⟩ := d.point (fun b => ∀ j, S j b)
  obtain ⟨q, rq, tq⟩ := d.pair r t
  obtain ⟨i, hi⟩ := h q
  exact (hi _ (tq _ ht)).mpr
    (fun j => (hi _ (rq _ (hr j _ (hs j)))).mp (large j))

/-!
**Theorem 29.3 · The puzzle characterization.** For regular uncountable κ, solvability of these puzzles at all sizes is equivalent to strong compactness.

**Proof.** The forward construction of solutions was Theorem 29.1. To recover a fine measure on B equal to Pκ X, use all the local evaluation tests on subsets of B. Add the demand that every cone be turned on. We can combine these two kinds of rules by indexing rules by a small window s of subsets of B. Demand local evaluation on s, and demand that every cone listed in s be on. This is supported on s.

Why can we solve a small selection of rules? Collect the switches they mention. By regularity this is a small set. Among these switches, collect the names x for which the cone at x occurs. Distinct names have distinct cones, since the window consisting of x alone distinguishes x from any other name. Thus the collected names form a window b on X. Evaluation at b passes every rule selected. A global solution now gives a complete measure by the lemma, and fineness follows by inspecting the rule for each singleton list of switches.

The following proof takes a slightly different route through the same construction. Index one kind of rule by the windows of switches and the other directly by names. The names occurring in a small selection then form a small set by injection into the selection itself. This avoids the argument about distinct cones.
-/

def puzzle (K X : Type u) :=
  Sum (Window K (Window K X → Prop)) X

def rule (r : puzzle K X) (w : (Window K X → Prop) → Prop) : Prop :=
  match r with
  | .inl s => ∃ b, ∀ S, s.has S → (w S ↔ S b)
  | .inr x => w (fun b => b.has x)

theorem ruleSupported (d : Directed K (Window K X → Prop))
    (r : puzzle K X) :
    ∃ s : Window K (Window K X → Prop), Supports s (rule r) := by
  cases r with
  | inl s =>
    refine ⟨s, fun v w agree => ?_⟩
    constructor
    · rintro ⟨b, h⟩
      exact ⟨b, fun S a => (agree S a).symm.trans (h S a)⟩
    · rintro ⟨b, h⟩
      exact ⟨b, fun S a => (agree S a).trans (h S a)⟩
  | inr x =>
    obtain ⟨s, hs⟩ := d.point (fun b => b.has x)
    exact ⟨s, fun _ _ same => same _ hs⟩

theorem rulesLocal : Locally K (rule (X := X) (K := K)) := by
  intro s
  let b := project (fun x : X => (Sum.inr x : puzzle K X))
    (fun _ _ eq => Sum.inr.inj eq) s
  refine ⟨fun S => S b, ?_⟩
  intro r hr
  cases r with
  | inl a => exact ⟨b, fun _ _ => Iff.rfl⟩
  | inr x => exact hr

theorem puzzlesIff (reg : ∀ A : Type u, Directed K A) :
    Solvable K ↔ AllTargets K := by
  constructor
  · intro solve X
    have d := reg (Window K X → Prop)
    obtain ⟨w, h⟩ := solve _ _ rule (ruleSupported d) rulesLocal
    have looks : LooksLikePoint K w := fun s => h (.inl s)
    exact ⟨pointMeasure d w looks, pointComplete d w looks,
      fun x => h (.inr x)⟩
  · exact fun strong X _ H => solveTests (strong X) H

/-!
**Exercise 29.1 · A forbidden pattern.** Suppose on a fixed small set of switches almost every assignment differs somewhere from a given pattern p. Prove that there is one switch at which the limit differs from p.

**Hint.** Take the agreement set for all the switches before selecting the witness.

**Solution.** Choose an index where the assignment matches the limit on the support and also violates the pattern there. A switch witnessing that violation works for the limit. The order of the choices saves us from requiring all the assignments to have the same first error.
-/

theorem patternFails {U : Measure I} (all : Complete K U)
    (v : I → A → Prop) (s : Window K A) (p : A → Prop)
    (avoid : U.large (fun i => ∃ a, s.has a ∧ ¬ (v i a ↔ p a))) :
    ∃ a, s.has a ∧ ¬ (limitVote U v a ↔ p a) := by
  obtain ⟨i, ok, a, ha, bad⟩ := U.hasPoint (U.meet (matchOn all v s) avoid)
  exact ⟨a, ha, fun e => bad ((ok a ha).trans e)⟩

/-!
**Exercise 29.2 · All switches at once.** Let the assignments be the membership predicates of the windows themselves. Suppose X has size at least κ and the measure is fine. Determine the limit. Can the rule that some switch is off be passed to that limit?

**Hint.** Check one name at a time and then apply Proposition 25.2.

**Solution.** Fineness turns every switch on in the limit. Each individual row has a switch off because the window is small. Thus the proposed rule holds everywhere in the family and fails at the limit. Under completeness it follows from the limit theorem that the rule cannot have small support.
-/

theorem globalFailure {U : Measure (Window K X)} (fine : Sees U Window.has)
    (e : K → X) (inj : Function.Injective e) :
    U.large (fun s => ∃ x, ¬ s.has x) ∧
      ¬ ∃ x, ¬ limitVote U Window.has x := by
  constructor
  · refine U.up ?_ U.full
    intro s _
    obtain ⟨k, hk⟩ := Classical.not_forall.mp (missingName s e inj)
    exact ⟨e k, hk⟩
  · rintro ⟨x, no⟩
    exact no (fine x)


/-!
# 30. A model assembled from local models

A graph is described by the truth values of its edge statements. Passing to a limit as in Chapter 29 handles rules involving small sets of named edges. But the requirement that every vertex have a neighbor can look at a very long row of the adjacency matrix. There is a more flexible construction. Let a vertex of the new graph be a whole sequence of vertices, considered up to agreement on a large set. A witness can now move as the graph varies.

We shall build an ultraproduct in which the interpretations of the relations vary. This extends the reasoning of Chapter 8 in two ways. A symbol may mean something different at every index, and one conjunction may have infinitely many parts.

## A language with long conjunctions

Take any set X of binary relation symbols. Equality retains its usual meaning. Formulas have finitely many available variable slots and are built using negation, a single existential quantifier at a time, and conjunctions indexed by sets of size less than κ. The empty conjunction is true. Disjunction is the negation of the conjunction of the negations. Universal quantification is obtained by negating an existential with negated body.

The constructor for conjunction takes a type of indices and a proof of the size bound. Its family of subformulas may use the same variable slots in different ways. Each formula is a well-founded tree, so a proof by induction has access to a separate induction hypothesis for every immediate subformula. The symbol Lκω usually permits more general vocabularies. This language gives its binary relational fragment with a finite context at each node.
-/

inductive Long (K X : Type u) : Nat → Type (u + 1) where
  | eq {n} : Fin n → Fin n → Long K X n
  | edge {n} : X → Fin n → Fin n → Long K X n
  | neg {n} : Long K X n → Long K X n
  | many {n} (J : Type u) : Measure.Small K J →
      (J → Long K X n) → Long K X n
  | ex {n} : Long K X (n+1) → Long K X n

def Long.trueAt (E : X → A → A → Prop) :
    {n : Nat} → Long K X n → (Fin n → A) → Prop
  | _, .eq a b, v => v a = v b
  | _, .edge x a b, v => E x (v a) (v b)
  | _, .neg p, v => ¬ p.trueAt E v
  | _, .many _ _ parts, v => ∀ j, (parts j).trueAt E v
  | _, .ex p, v => ∃ z, p.trueAt E (Fin.cases z v)

/-!
## Moving the interpretation

At index i let E i interpret all symbols on a common nonempty domain A. On classes of functions f and g, declare the x relation to hold when E i relates f i and g i under symbol x at a large set of indices. Changing representatives leaves the answer unchanged because both replacements are valid on one large set. This assertion uses only finite intersections.

The new logical ingredient is an equivalence. A conjunction over J is true on a large set exactly when each conjunct is true on a large set, provided U is closed under J-indexed intersections. One direction follows from containment in each factor. The other is the definition of closure.
-/

def combined (U : Measure I) (E : I → X → A → A → Prop)
    (x : X) : U.Power A → U.Power A → Prop :=
  Quotient.lift₂ (fun f g => U.large (fun i => E i x (f i) (g i))) (by
    intro f g a b h k
    have left : U.large (fun i => f i = a i) := h
    have right : U.large (fun i => g i = b i) := k
    apply propext
    apply U.replaceOn (U.meet left right)
    intro i eq
    rw [eq.1, eq.2])

theorem longMeet {U : Measure I} (closed : U.ClosedUnder J)
    (P : J → I → Prop) :
    U.large (fun i => ∀ j, P j i) ↔ ∀ j, U.large (P j) :=
  ⟨fun h j => U.up (fun _ a => a j) h, closed P⟩

/-!
**Theorem 30.1 · Transfer for varying structures.** Let U be κ-complete. A formula holds in the combined structure at a tuple of row classes exactly if it holds in the component structures at the corresponding columns on a large set.

**Proof.** For equality use the quotient relation, and for a symbol use its new interpretation. Negation uses the complement law. For a conjunction first apply the induction hypothesis to every conjunct, then use the equivalence just proved. The bound on the arity enters here.

Suppose an existential statement holds in the combined structure. Choose a representative for its witness. Applying the induction hypothesis to the enlarged table shows that at almost all indices the entry from this row witnesses the formula in the local structure. Conversely, if a large set of components has witnesses, choose one at each successful index and fill all other positions with a fixed element of A. The extended table satisfies the body almost everywhere. Its first row class gives the required witness in the combined structure. This last step uses choice and nonemptiness, independently of the size of conjunctions.
-/

theorem transferLong {U : Measure I} (all : Complete K U)
    (E : I → X → A → A → Prop) (d : A) {n : Nat}
    (p : Long K X n) (s : Fin n → I → A) :
    p.trueAt (combined U E) (U.classes s) ↔
      U.large (fun i => p.trueAt (E i) (Measure.column s i)) := by
  induction p with
  | eq a b => exact U.samePoint _ _
  | edge x a b => exact Iff.rfl
  | neg p ih => simp only [Long.trueAt, U.neg, ih]
  | many J sm parts ih =>
    simp only [Long.trueAt]
    exact (forall_congr' (fun j => ih j s)).trans
      (longMeet (all J sm)
        (fun j i => (parts j).trueAt (E i) (Measure.column s i))).symm
  | ex p ih =>
    simp only [Long.trueAt, U.chooseRow d]
    have step (f : I → A) := ih (Fin.cases f s)
    simp only [Measure.classesStep, Measure.columnStep] at step
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨f, rfl⟩ := U.representative z
      exact ⟨f, (step f).mp hz⟩
    · rintro ⟨f, hf⟩
      exact ⟨U.pack f, (step f).mpr hf⟩

/-!
## Compactness for a theory

**Theorem 30.2.** Let T index a family of sentences. Assume a fine κ-complete measure on Pκ T. Suppose each small subtheory has an interpretation on the same nonempty set A. There is one model of all the sentences, possibly on a larger domain.

**Proof.** For each window of sentences select a satisfying interpretation on A. Pass to their combined structure. A fixed sentence holds in each component whose window contains its index, so the set of successful components contains a cone. Transfer puts that sentence in the combined structure. This holds for every index of T. Since there are no free variables, the two empty tuples used in transfer agree with the unique empty assignments.

A common domain is a real hypothesis on the local interpretations. For example, a theory requiring at least n distinct elements for every positive integer n has finite models for every finite part but no single fixed finite domain adequate for all parts. We discuss how to remove the common domain after the proof.
-/

def sentence (p : Long K X 0) (E : X → A → A → Prop) : Prop :=
  p.trueAt E Fin.elim0

theorem emptySlots (f : Fin 0 → A) : f = Fin.elim0 :=
  funext (fun j => Fin.elim0 j)

theorem sentencesTransfer {U : Measure I} (all : Complete K U)
    (E : I → X → A → A → Prop) (d : A) (p : Long K X 0) :
    sentence p (combined U E) ↔ U.large (fun i => sentence p (E i)) := by
  have h := transferLong all E d p Fin.elim0
  rw [emptySlots (U.classes (M := A) Fin.elim0)] at h
  have col (i : I) : Measure.column (M := A) Fin.elim0 i =
      (Fin.elim0 : Fin 0 → A) := emptySlots _
  simp only [col] at h
  exact h

theorem commonModel {T : Type u} (h : FineAt K T)
    (d : A) (p : T → Long K X 0)
    (loc : Locally K (fun t (E : X → A → A → Prop) => sentence (p t) E)) :
    ∃ (V : Type u) (_ : Nonempty V) (E : X → V → V → Prop),
      ∀ t, sentence (p t) E := by
  obtain ⟨U, all, fine⟩ := h
  obtain ⟨E, ok⟩ := Classical.skolem.mp loc
  refine ⟨U.Power A, ⟨U.diag d⟩, combined U E, ?_⟩
  intro t
  exact (sentencesTransfer all E d _).mpr
    (U.up (fun s ht => ok s t ht) (fine t))

/-!
## Changing domains in the set-theoretic argument

For arbitrary nonempty local models choose one model for each window. In ZFC one can first bound the ranks needed to make these choices. For each window take the least rank of any witnessing structure, collect these ordinals by Replacement, and choose from a single sufficiently high rank. Then form the disjoint union A of the chosen domains. Mark the copy of the active domain in each interpretation with an extra predicate D, coded by a binary symbol applied twice to the same argument.

Relativize every existential quantifier to D, meaning that the witness must satisfy D as well as the translated body. Keep atomic statements unchanged on active elements, and let the translation commute with negation and conjunction. Induction shows that truth on active assignments is preserved. The existential step works because the tagged copy of each original element is active and every active element is such a copy. Add the sentence that D is nonempty to every component requirement. In the resulting ultraproduct it holds by transfer. Restrict to that nonempty domain and use the induction in reverse. This gives a model of the original theory.

This reduction is a set-theoretic application of the preceding proof. The checked model theorem uses one common domain. Its formula type does not contain blocks of infinitely many existential quantifiers. For a block of fewer than κ witnesses one can choose whole tuples at successful indices and use one row per coordinate. Doing so requires a syntax with the corresponding longer contexts.

**Exercise 30.1 · An escaping neighbor.** At index i declare a vertex to be a neighbor of a fixed vertex precisely when it equals i. With a free measure on I and vertex set I, find the neighbor in the combined graph. Can any constant class work?

**Hint.** The condition on the second vertex ignores the first.

**Solution.** Take the class of the identity function. It satisfies the relation at every index. A fixed vertex b would require the singleton of b to be large. Freeness rules this out. This is why a pointwise limit of edge decisions would lose the neighbor.
-/

theorem movingNeighbor (U : Measure I) (free : U.Free) (a : I) :
    let E := fun (i : I) (_ : I) (_ b : I) => b = i
    combined U E a (U.diag a) (U.pack id) ∧
      ∀ b, ¬ combined U E a (U.diag a) (U.diag b) := by
  constructor
  · exact U.up (fun _ _ => rfl) U.full
  · intro b h
    have point : U.large (fun i => b = i) := h
    exact free b (U.up (fun _ e => e.symm) point)

/-!
**Exercise 30.2 · Excessive conjunction.** Exhibit a conjunction for which the direction from the individual votes to a vote on the conjunction fails if the bound on the arity is dropped.

**Hint.** Put one symbol at each index and consider a structure on one point.

**Solution.** At coordinate i, let symbol j hold of the point with itself precisely when i differs from j. Each symbol is true almost everywhere for a free measure. At each coordinate its own symbol is false. The long conjunction therefore fails everywhere. The proof below records both sides of this semantic obstruction.
-/

theorem oversizedMeet (U : Measure I) (free : U.Free) :
    (∀ j, U.large (fun i => i ≠ j)) ∧
      ¬ U.large (fun i => ∀ j, i ≠ j) := by
  refine ⟨fun j => (U.neg _).mpr (free j), ?_⟩
  intro h
  obtain ⟨i, bad⟩ := U.hasPoint h
  exact bad i rfl


/-!
# 31. Choosing a branch through small levels

Let a tree have height λ. This means that its nodes are organized into levels indexed by the ordinals below λ, every level is nonempty, and the predecessors of any node form a well-ordered chain of the appropriate length. In particular a node at level β determines a unique ancestor at each level α below β. A cofinal branch selects one node on each level with all these choices compatible.

When λ is regular, κ is at most λ and every level has size less than κ, a fine κ-complete ultrafilter on Pκ λ gives a cofinal branch. The interesting part is that the tree can have many incompatible nodes, even nodes that die immediately. We do not need an algorithm that always picks a node with a future.

## A selection lemma with different sets of colors

Each coordinate x has its own nonempty palette C x. At each index i we have a proposal f i x drawn from C x. Suppose U is closed under intersections indexed by each C x. By the color test in Chapter 2, exactly one value b x occurs at a large set of indices. Choice puts those values together as a single function b.

**Lemma 31.1.** Every condition on a pair of coordinates that holds for almost all proposals holds for b.

**Proof.** Fix the pair x and y and intersect three large sets. On the first set the x coordinate gives b x. On the second the y coordinate gives b y. On the third the condition holds. A point in their intersection proves it for the selected values. If the palettes depend on their coordinates, all equalities still compare elements of the same palette. No identification between C x and C y is needed.
-/

def Selected {C : X → Type u} (U : Measure I) (f : I → ∀ x, C x)
    (b : ∀ x, C x) : Prop :=
  ∀ x, U.large (fun i => f i x = b x)

theorem selectValues (U : Measure I) {C : X → Type u}
    (small : ∀ x, U.ClosedUnder (C x)) (f : I → ∀ x, C x) :
    ∃ b, Selected U f b :=
  Classical.skolem.mp (fun x => U.oneColor (small x) (fun i => f i x))

theorem selectedPair {U : Measure I} {C : X → Type u}
    {f : I → ∀ x, C x} {b : ∀ x, C x} (sel : Selected U f b)
    (x y : X) (P : C x → C y → Prop)
    (h : U.large (fun i => P (f i x) (f i y))) : P (b x) (b y) := by
  obtain ⟨i, ⟨hx, hy⟩, good⟩ :=
    U.hasPoint (U.meet (U.meet (sel x) (sel y)) h)
  rw [hx, hy] at good
  exact good

/-!
## From tall nodes to a branch

At a level a write C a for the set of nodes. Write R a b for the assertion that a is no higher than b and P a b u v for compatibility between the chosen nodes there. The following general statement also applies when levels are partially ordered.

**Theorem 31.2.** Suppose U is a measure on the levels, the levels above each fixed level form a large set, and U is closed under intersections indexed by each C a. Suppose every top level t provides a proposal for all coordinates which is compatible on pairs a and b below t with a below b. Then there is a branch.

**Proof.** For each level use the selected node of Lemma 31.1. Given comparable levels a and b, almost all tops are above both. Their proposals satisfy P on the two nodes. The lemma now gives compatibility at that pair. The branch consists of the selected nodes on all levels.

For ordinary trees, a proposal is obtained by choosing a node at the top and taking its ancestors. At levels above the top choose arbitrary nodes. If a tree is defined by nonempty levels with restriction maps, the corresponding hypothesis is that restricting first to b and then to a agrees with restricting directly to a.
-/

theorem branch (U : Measure I) {C : I → Type u}
    (small : ∀ a, U.ClosedUnder (C a))
    (R : I → I → Prop) (P : ∀ a b, C a → C b → Prop)
    (above : ∀ a, U.large (R a)) (f : I → ∀ a, C a)
    (ok : ∀ t a b, R a b → R a t → R b t → P a b (f t a) (f t b)) :
    ∃ v : ∀ a, C a, ∀ a b, R a b → P a b (v a) (v b) := by
  obtain ⟨v, sel⟩ := selectValues U small f
  refine ⟨v, ?_⟩
  intro a b ab
  apply selectedPair sel a b (P a b)
  exact U.up (fun t h => ok t a b ab h.1 h.2) (U.meet (above a) (above b))

/-!
**Corollary 31.3.** Suppose FineAt K X holds and every small subset of X has an upper bound in a given order R. Any tree of the indicated kind over X with levels of size less than κ has a branch.

**Proof.** Choose an upper bound t s for each small window s. Push the fine measure along this choice. For a fixed a the cone at a is sent into the tail above a, so that tail is large. Each palette is small and the pushed measure remains complete. Apply Theorem 31.2.

When X is a regular cardinal λ at least κ, the supremum of a small window works. When the cofinality of λ is less than κ a small window can be cofinal, so this particular argument cannot use such an upper bound. The hypothesis concerns the indexing order rather than the branching of the tree.
-/

theorem branchFromBounds (h : FineAt K X) {C : X → Type u}
    (small : ∀ a, Measure.Small K (C a))
    (R : X → X → Prop) (P : ∀ a b, C a → C b → Prop)
    (bounds : ∀ s : Window K X, ∃ t, ∀ a, s.has a → R a t)
    (f : X → ∀ a, C a)
    (ok : ∀ t a b, R a b → R a t → R b t → P a b (f t a) (f t b)) :
    ∃ v : ∀ a, C a, ∀ a b, R a b → P a b (v a) (v b) := by
  obtain ⟨U, all, fine⟩ := h
  obtain ⟨top, bound⟩ := Classical.skolem.mp bounds
  exact branch (U.push top) (fun a => U.pushClosed top (all _ (small a)))
    R P (fun a => U.up (fun s ha => bound s a ha) (fine a)) f ok

/-!
## A tree with windows for levels

Take the levels themselves to be Pκ X, ordered by inclusion. A typical node at s is a function from s to two values. Specify a nonempty family of such functions at each s and require every restriction to a smaller window to appear at the corresponding level. If there are fewer than κ functions on each level we can choose coherent functions. This conclusion uses only FineAt K X. Indeed the same measure already lives on the levels. The cones over individual levels are large by Proposition 25.1.

The compatible functions determine a single function on X. For each name take its value in any window containing it. In two such windows, restrict to the singleton containing the name. Agreement with that common restriction gives independence of the choice. This argument uses the availability of singletons, automatic for infinite κ. It also shows that every selected node is exactly the restriction of the resulting function.
-/

theorem branchOnWindows (h : FineAt K X) {C : Window K X → Type u}
    (small : ∀ s, Measure.Small K (C s))
    (P : ∀ s t, C s → C t → Prop)
    (f : Window K X → ∀ s, C s)
    (ok : ∀ t a b, Extends a b → Extends a t → Extends b t →
      P a b (f t a) (f t b)) :
    ∃ v : ∀ s, C s, ∀ a b, Extends a b → P a b (v a) (v b) := by
  obtain ⟨U, all, fine⟩ := h
  exact branch U (fun s => all _ (small s)) Extends P
    (containsWindow fine all) f ok

theorem glueNodes (d : Directed K X) (v : Window K X → X → A)
    (ok : ∀ s t, Extends s t → ∀ x, s.has x → v s x = v t x) :
    ∃ g : X → A, ∀ s x, s.has x → g x = v s x := by
  obtain ⟨p, hp⟩ := Classical.skolem.mp d.point
  refine ⟨fun x => v (p x) x, ?_⟩
  intro s x hx
  obtain ⟨t, pt, st⟩ := d.pair (p x) s
  exact (ok _ t pt x (hp x)).trans (ok _ t st x hx).symm

/-!
**Exercise 31.1 · Lists on a graph.** At each vertex x allow a nonempty list of fewer than κ colors from some common set. Assume a fine κ-complete measure at the vertex set. If the induced graph on every small set can be colored from the lists, color the entire graph.

**Hint.** Let the palette be the subtype of allowed colors at the vertex. Use proposals that are arbitrary outside the induced graph.

**Solution.** For each window choose a list coloring and extend it to a proposal by selecting allowed colors at the remaining vertices. Pick a value at each vertex by Lemma 31.1. On the intersection of the cones at the two ends of an edge the proposed colors differ. The selected colors therefore differ. The total number of colors used across the whole graph need not be small.
-/

theorem lists (h : FineAt K X) (edge : X → X → Prop)
    (allow : X → A → Prop)
    (sm : ∀ x, Measure.Small K {a // allow x a})
    (f : Window K X → ∀ x, {a // allow x a})
    (ok : ∀ s x y, s.has x → s.has y → edge x y →
      (f s x).val ≠ (f s y).val) :
    ∃ g : X → A, (∀ x, allow x (g x)) ∧ ∀ x y, edge x y → g x ≠ g y := by
  obtain ⟨U, all, fine⟩ := h
  obtain ⟨v, sel⟩ := selectValues U (fun x => all _ (sm x)) f
  refine ⟨fun x => (v x).val, fun x => (v x).property, ?_⟩
  intro x y e
  apply selectedPair sel x y (fun a b => a.val ≠ b.val)
  exact U.up (fun s h => ok s x y h.1 h.2 e) (U.meet (fine x) (fine y))

/-!
**Exercise 31.2 · Unique votes.** Suppose two families of proposals coincide on all coordinates visible in each window. Show that the two selected families coincide everywhere. Does it suffice that for each name the proposals agree almost everywhere there?

**Hint.** Fix one coordinate. Collect the agreement and the two votes.

**Solution.** The second hypothesis suffices. Intersect the three large sets and read the two selected values at a point of the intersection. The first hypothesis implies the second by fineness. In particular, the arbitrary colors used outside the small graphs in Exercise 31.1 have no effect on the result for fixed local colorings.
-/

theorem uniqueSelection {U : Measure I} {C : X → Type u}
    {f g : I → ∀ x, C x} {a b : ∀ x, C x}
    (sa : Selected U f a) (sb : Selected U g b)
    (agree : ∀ x, U.large (fun i => f i x = g i x)) : a = b := by
  funext x
  obtain ⟨i, eq, ha, hb⟩ := U.hasPoint (U.meet (agree x)
    (U.meet (sa x) (sb x)))
  exact ha.symm.trans (eq.trans hb)


/-!
# 32. Normality on small subsets

A fine measure lets us select a value separately at each name. In the coloring problem of Chapter 31, the selected colors on a small graph were not required to be the coloring originally chosen for that graph. We now ask for almost every graph to recognize the global solution on all of its own vertices simultaneously. The number of required equalities depends on the graph. Even a very complete filter may have difficulty with such a moving intersection.

## Two formulations

Let R i x mean that row i displays name x. An assignment f of one name to each row is **regressive** on those rows that display their assigned name. We call U normal for R if any f regressive almost everywhere is constant almost everywhere. For windows the condition reads f s belongs to s. It is the natural replacement for an ordinal being less than the index at which it is selected.

Given large sets D x of rows, the diagonal intersection consists of the rows i lying in D x for every x displayed at i. For an empty window there is nothing to check.

**Theorem 32.1.** Normality for R is equivalent to closure under these diagonal intersections.

**Proof.** Assume diagonal closure. If a regressive assignment had no large fiber, the complements of the fibers would all be large. Take their diagonal intersection and meet it with the set of regressive rows. At a row in the intersection the displayed name f i forces i to avoid its own fiber.

Conversely suppose some diagonal intersection fails to be large. On a large set each row displays a name whose assigned large set omits the row. Choose one such name at each failing row. To complete the function elsewhere, use any one name obtained from a failing row. Normality yields a fixed name x selected on a large set. Intersect that fiber with the failing rows and with D x. The chosen violation contradicts membership in D x. This proof includes the empty set of names, because an assumed failure would already produce a name.
-/

def Normal (U : Measure I) (R : I → X → Prop) : Prop :=
  ∀ f : I → X, U.large (fun i => R i (f i)) →
    ∃ x, U.large (fun i => f i = x)

def DiagClosed (U : Measure I) (R : I → X → Prop) : Prop :=
  ∀ D : X → I → Prop, (∀ x, U.large (D x)) →
    U.large (fun i => ∀ x, R i x → D x i)

theorem normalFromDiag {U : Measure I} {R : I → X → Prop}
    (d : DiagClosed U R) : Normal U R := by
  intro f reg
  apply Classical.byContradiction
  intro none
  have avoid (x : X) : U.large (fun i => f i ≠ x) :=
    (U.neg _).mpr (fun h => none ⟨x, h⟩)
  obtain ⟨i, hit, no⟩ := U.hasPoint (U.meet reg (d _ avoid))
  exact no (f i) hit rfl

theorem diagFromNormal {U : Measure I} {R : I → X → Prop}
    (n : Normal U R) : DiagClosed U R := by
  intro D large
  apply Classical.byContradiction
  intro fail
  have bad : U.large (fun i => ∃ x, R i x ∧ ¬ D x i) := by
    refine U.up ?_ ((U.neg _).mpr fail)
    intro i h
    obtain ⟨x, hx⟩ := Classical.not_forall.mp h
    exact ⟨x, Classical.byContradiction (fun no => hx
      (fun hit => False.elim (no hit))), fun yes => hx (fun _ => yes)⟩
  obtain ⟨_, a, _⟩ := U.hasPoint bad
  obtain ⟨f, hf⟩ := (U.chooseRow a
    (fun i x => R i x ∧ ¬ D x i)).mp bad
  obtain ⟨x, eq⟩ := n f (U.up (fun _ h => h.1) hf)
  obtain ⟨i, hi, e, yes⟩ := U.hasPoint (U.meet hf (U.meet eq (large x)))
  exact hi.2 (e.symm ▸ yes)

/-!
## Closure under operations

**Proposition 32.2.** For a normal fine measure, almost every window is closed under any one prescribed unary operation on names. The same holds for binary operations.

**Proof.** At x prescribe the cone over the value of the unary operation at x. The diagonal intersection gives exactly the desired closure. For a binary operation fix x first and apply the unary result to the second coordinate. The large set so obtained depends on x. Take a second diagonal intersection. At each successful row all pairs of displayed names now have their prescribed values displayed there.

One can repeat this proof for each fixed finite arity. Given countable completeness, one can then impose all arities of a particular countable family of finitary operations together. This argument concerns finite tuples from each window. An operation of countably infinite arity would require a separate argument.
-/

theorem unaryClosed {U : Measure I} {R : I → X → Prop}
    (n : Normal U R) (fine : Sees U R) (g : X → X) :
    U.large (fun i => ∀ x, R i x → R i (g x)) :=
  diagFromNormal n _ (fun x => fine (g x))

theorem binaryClosed {U : Measure I} {R : I → X → Prop}
    (n : Normal U R) (fine : Sees U R) (g : X → X → X) :
    U.large (fun i => ∀ x, R i x → ∀ y, R i y → R i (g x y)) :=
  diagFromNormal n _ (fun x => unaryClosed n fine (g x))

def ClosedTuples (r : X → Prop) :
    {m : Nat} → (Fin m → X) → Prop :=
  fun {_} a => ∀ j, r (a j)

theorem finiteClosed {U : Measure I} {R : I → X → Prop}
    (n : Normal U R) (fine : Sees U R) (m : Nat) (g : (Fin m → X) → X) :
    U.large (fun i => ∀ a, ClosedTuples (R i) a → R i (g a)) := by
  induction m with
  | zero =>
    refine U.up ?_ (fine (g Fin.elim0))
    intro i h a _
    rw [emptySlots a]
    exact h
  | succ m ih =>
    have h := diagFromNormal n _
      (fun x => ih (fun a => g (Fin.cases x a)))
    refine U.up ?_ h
    intro i hi a ha
    let t := fun j : Fin m => a j.succ
    have eq : Fin.cases (a 0) t = a := by
      funext j
      cases j using Fin.cases <;> rfl
    have step := hi (a 0) (ha 0) t (fun j => ha j.succ)
    simpa only [eq] using step

/-!
## Disjoint cofinal families

Consider Pκ κ with κ regular and uncountable. The family of windows having a greatest member is cofinal. Given s, choose α strictly above every member, possible by regularity, and adjoin α. The family closed under ordinal successor is also cofinal. Starting at s, adjoin the successors of all current members and repeat for all finite stages. The countable union remains small by regularity and is closed under successor. A window with a greatest member cannot belong to this second family.

A normal fine measure chooses the second family by Proposition 32.2. The first family, despite being cofinal, has measure zero. The next calculation gives a useful general version of their incompatibility.
-/

theorem noLast {U : Measure I} {R : I → X → Prop}
    (n : Normal U R) (fine : Sees U R) (g : X → X) :
    ¬ U.large (fun i => ∃ x, R i x ∧ ¬ R i (g x)) := by
  intro h
  obtain ⟨_, ok, x, hx, fail⟩ :=
    U.hasPoint (U.meet (unaryClosed n fine g) h)
  exact fail (ok x hx)

/-!
**Exercise 32.1 · A recognizable branch.** Suppose each window s proposes a pattern of truth values on its names, with no coherence assumed. Prove that some global pattern agrees with the full proposed pattern on almost every window for a normal measure. When does the measure determine it uniquely?

**Hint.** Let the pattern on names outside the window be arbitrary and vote one name at a time.

**Solution.** At x the set of rows agreeing with the limiting truth value is large by the decision law. Take the diagonal intersection of these agreement sets. Every row there agrees on all of its displayed names. For uniqueness assume fineness. Given any name, its cone meets the large sets on which two proposed global patterns both work. Compare the two values on a row of this intersection. In particular the arbitrary extensions outside the windows have no effect.
-/

theorem recognizes {U : Measure I} {R : I → X → Prop}
    (n : Normal U R) (p : I → X → Prop) :
    U.large (fun i => ∀ x, R i x → (p i x ↔ limitVote U p x)) :=
  diagFromNormal n _ (fun x => U.agreesWithVote (fun i => p i x))

theorem recognizedUnique {U : Measure I} {R : I → X → Prop}
    (fine : Sees U R) (p : I → X → Prop) (a b : X → Prop)
    (ha : U.large (fun i => ∀ x, R i x → (p i x ↔ a x)))
    (hb : U.large (fun i => ∀ x, R i x → (p i x ↔ b x))) : a = b := by
  funext x
  obtain ⟨i, hx, aa, bb⟩ := U.hasPoint (U.meet (fine x) (U.meet ha hb))
  exact propext ((aa x hx).symm.trans (bb x hx))

/-!
**Exercise 32.2 · Recover normality.** Suppose that for every table of truth values the row agrees with the vote on all its displayed names almost everywhere. Deduce normality without assuming fineness.

**Hint.** Turn a given family of large sets into the columns of the table.

**Solution.** Use D x as column x. All the votes are affirmative. A row on which the recognition hypothesis holds must lie in D x for every displayed x. Thus the diagonal intersection is large and Theorem 32.1 applies. The full strength of recognition is already present in tables with only affirmative votes.
-/

theorem normalFromRecognition {U : Measure I} {R : I → X → Prop}
    (h : ∀ p : I → X → Prop,
      U.large (fun i => ∀ x, R i x → (p i x ↔ limitVote U p x))) :
    Normal U R := by
  apply normalFromDiag
  intro D large
  have ok := h (fun i x => D x i)
  exact U.up (fun _ hi x hx => (hi x hx).mpr (large x)) ok


/-!
# 33. The seed and its extra elements

When a row displays a subset of X, the entire table R represents one point of the ultrapower of the power set of X. It can also be regarded as a set of points of the ultrapower of X. We will describe the relation between these two descriptions carefully. Only after that will we interpret the result in a transitive class.

## Membership between different sorts

Write a for the class of the row function i ↦ R i. For a class z represented by f with values in X, put z in a if the rows displaying f i form a large set. This test does not depend on either representative. Indeed, take the large intersection on which both replacements agree. On it the two membership tests coincide.

In this chapter we call a the **seed** of the table. For the actual window space the row function is membership in the window itself, so a is the subset represented by the identity on windows. We keep the distinction between the window, which carries evidence of its size in Lean, and its underlying subset. This distinction disappears when discussing sets in a transitive ultrapower.
-/

def Inside (U : Measure I) : U.Power X → U.Power (X → Prop) → Prop :=
  Quotient.lift₂ (fun f R => U.large (fun i => R i (f i))) (by
    intro f R g S h k
    have left : U.large (fun i => f i = g i) := h
    have right : U.large (fun i => R i = S i) := k
    apply propext
    apply U.replaceOn (U.meet left right)
    intro i eq
    rw [eq.1, eq.2])

theorem insideRows (U : Measure I) (f : I → X) (R : I → X → Prop) :
    Inside U (U.pack f) (U.pack R) ↔ U.large (fun i => R i (f i)) :=
  Iff.rfl

theorem oldInside (U : Measure I) (x : X) (R : I → X → Prop) :
    Inside U (U.diag x) (U.pack R) ↔ U.large (fun i => R i x) :=
  Iff.rfl

/-!
**Theorem 33.1 · Exactness of the seed.** The table is fine exactly when the seed contains every constant class. It is normal exactly when every member of the seed is a constant class. Consequently the seed has precisely the old points as members if and only if both properties hold.

**Proof.** For a constant row with value x the membership test is exactly the cone at x. For a general row f the test is regressiveness on a large set. Its class is constant exactly when a fiber of f is large. Every class has a representative, so these two calculations prove all the assertions.

A subset in an ultrapower may have more elements than those in the range of the diagonal map. Recall that the full image of a set X under an embedding j is j of X, while the set of individually imaged points is written j″X. The latter notation denotes the collection of j x for x in X. Equality of a seed with that collection is a substantial gain over mere containment.
-/

def ExactSeed (U : Measure I) (R : I → X → Prop) : Prop :=
  ∀ z, Inside U z (U.pack R) ↔ ∃ x, U.diag x = z

theorem noExtras (U : Measure I) (R : I → X → Prop) :
    Normal U R ↔
      ∀ z, Inside U z (U.pack R) → ∃ x, U.diag x = z := by
  constructor
  · intro n z hz
    obtain ⟨f, rfl⟩ := U.representative z
    obtain ⟨x, hx⟩ := n f hz
    exact ⟨x, ((U.samePoint f (fun _ => x)).mpr hx).symm⟩
  · intro old f reg
    obtain ⟨x, hx⟩ := old (U.pack f) reg
    exact ⟨x, (U.samePoint f (fun _ => x)).mp hx.symm⟩

theorem exactCriterion (U : Measure I) (R : I → X → Prop) :
    ExactSeed U R ↔ Sees U R ∧ Normal U R := by
  constructor
  · intro h
    exact ⟨fun x => (h _).mpr ⟨x, rfl⟩,
      (noExtras U R).mpr (fun z => (h z).mp)⟩
  · rintro ⟨fine, n⟩ z
    refine ⟨(noExtras U R).mp n z, ?_⟩
    rintro ⟨x, rfl⟩
    exact fine x

/-!
## Restricting an exact seed

The two kinds of projections in Chapter 27 interact well with normality. We give the argument for restriction, since it is the one used for the supercompactness hierarchy.

**Theorem 33.2.** If a fine normal κ-complete measure exists on Pκ X and e injects Y into X, then its projection to Pκ Y is fine, normal and κ-complete.

**Proof.** Only normality remains. Suppose f selects a name belonging to the projected window almost everywhere. On the original window s, select the name e applied to f of the projection of s. It belongs to s almost everywhere by the definition of projection. Normality makes it equal to a single x on a large set. Choose a row of this set to see that x has a preimage y. On the entire large set injectivity forces the original selection in the projected windows to equal y. This argument also shows exactly how to avoid presuming Y nonempty.

We call the existence assertion at one target SuperAt. Its mathematical reading for a cardinal λ at least κ is that κ is λ-supercompact. We will justify the terminology with elementary embeddings in the next two chapters.
-/

def SuperAt (K X : Type u) : Prop :=
  ∃ U : Measure (Window K X),
    Complete K U ∧ Sees U Window.has ∧ Normal U Window.has

theorem normalProject {U : Measure (Window K X)}
    (n : Normal U Window.has) (e : Y → X) (inj : Function.Injective e) :
    Normal (U.push (project e inj)) Window.has := by
  intro f reg
  let g := fun s : Window K X => f (project e inj s)
  obtain ⟨x, hit⟩ := n (fun s => e (g s)) reg
  obtain ⟨s, hs⟩ := U.hasPoint hit
  exact ⟨g s, U.up (fun _ h => inj (h.trans hs.symm)) hit⟩

theorem superDown (w : SuperAt K X) (e : Y → X)
    (inj : Function.Injective e) : SuperAt K Y := by
  obtain ⟨U, all, fine, n⟩ := w
  exact ⟨U.push (project e inj), fun J sm => U.pushClosed _ (all J sm),
    fun y => fine (e y), normalProject n e inj⟩

theorem forgetNormal (w : SuperAt K X) : FineAt K X := by
  obtain ⟨U, all, fine, _⟩ := w
  exact ⟨U, all, fine⟩

/-!
## How to produce extra elements

Even when a normal witness is available, a fine witness at the same target can behave differently. Take Pκ κ with κ regular uncountable. To each window s adjoin an ordinal above every element of s, for instance the successor of its supremum. The enlarged window is still small. Push any fine κ-complete measure forward by enlargement. The old cones are contained in the preimages of the new cones, so fineness survives. But every resulting window has a greatest member. Proposition 32.2 rules out normality, since closure under successor can hold on none of them. Thus in the quotient an extra point appears inside the new seed. It is represented by the greatest member, with an arbitrary value at exceptional windows.

**Exercise 33.1 · An explicit extra point.** Suppose U is fine on its rows and a selector m displays a name almost everywhere. If a fixed operation g sends m outside the displayed names almost everywhere, show that the class of m lies in the seed and is new.

**Hint.** If m had constant value x almost everywhere, look at g x.

**Solution.** Membership is the first hypothesis. On the intersection of a proposed constant fiber, the set of successful escapes and the cone at g x, the name g x would both appear and be absent. This excludes every old point without invoking diagonal closure.
-/

theorem extraPoint {U : Measure I} {R : I → X → Prop}
    (fine : Sees U R) (m : I → X) (g : X → X)
    (reg : U.large (fun i => R i (m i)))
    (outside : U.large (fun i => ¬ R i (g (m i)))) :
    Inside U (U.pack m) (U.pack R) ∧ ∀ x, U.pack m ≠ U.diag x := by
  refine ⟨reg, ?_⟩
  intro x eq
  have fiber := (U.samePoint m (fun _ => x)).mp eq
  obtain ⟨i, hi, no, hit⟩ :=
    U.hasPoint (U.meet fiber (U.meet outside (fine (g x))))
  exact no (hi.symm ▸ hit)

/-!
**Exercise 33.2 · A disguised duplicate.** Suppose the displayed names are given by R i, and a map p from I to J records a compressed row with exactly the same names. Show that normality passes from U to its pushforward. Why is the reverse reasoning suspect?

**Hint.** Lift selectors by precomposition and identify what would be required to descend them.

**Solution.** For a selector on J, use its composite with p. Regressiveness lifts to I by the row identity and a large constant fiber pushes back. For the reverse proof a selector on I might depend on information omitted by p. The reverse implication does hold if a map q recovers i from p i almost everywhere. Compose the selector with q and use the recovery set twice, once for regressiveness and once for constancy.
-/

theorem compressNormal {U : Measure I} {R : I → X → Prop}
    (n : Normal U R) (p : I → J) (S : J → X → Prop)
    (same : ∀ i x, R i x ↔ S (p i) x) : Normal (U.push p) S := by
  intro f h
  have hit : U.large (fun i => S (p i) (f (p i))) := h
  exact n (fun i => f (p i)) (U.up (fun i hi => (same i _).mpr hi) hit)

theorem recoverNormal {U : Measure I} {R : I → X → Prop}
    (p : I → J) (S : J → X → Prop) (same : ∀ i x, R i x ↔ S (p i) x)
    (undo : U.Undo p) (n : Normal (U.push p) S) : Normal U R := by
  obtain ⟨q, hq⟩ := undo
  intro f h
  have reg : U.large (fun i => S (p i) (f (q (p i)))) := by
    refine U.up ?_ (U.meet hq h)
    intro i hi
    rw [hi.1]
    exact (same i _).mp hi.2
  obtain ⟨x, hx⟩ := n (fun j => f (q j)) reg
  have constant : U.large (fun i => f (q (p i)) = x) := hx
  refine ⟨x, U.up ?_ (U.meet hq constant)⟩
  intro i hi
  exact (congrArg f hi.1).symm.trans hi.2


/-!
# 34. Deriving a measure from an embedding

Let j be an elementary embedding of the universe V into a transitive inner model M with critical point κ. Write λ for a cardinal at least κ. Imagine that M can exhibit a set b belonging to j of Pκ λ which contains every j α for α below λ. Thus M considers b a subset of j λ of size less than j κ. Externally it covers the images of all the ordinals below λ.

This is a local covering requirement. It says nothing about covering arbitrary subsets of M by sets in M of comparable size. At this stage b may have elements beyond those required for the cover.

## Taking a trace at b

For a subset S of Pκ λ, declare S large if b belongs to j S. As usual with class embeddings, assume the restrictions needed to form these sets are available. For instance the embedding can be given by a definable class with set parameters. Then Separation forms the collection of large S inside the power set of Pκ λ.

**Theorem 34.1 · The derived measure.** The trace just defined is a fine κ-complete ultrafilter. If b is exactly j″λ, it is normal.

**Proof.** The entire domain is large by choice of b. The image of a relative complement is the relative complement of the image, so exactly one of S and its complement is large. Binary intersections are preserved, and inclusion is preserved. For a family indexed by an ordinal δ below κ, the image family has length j δ equal to δ. Its ξ-th entry is the image of the original ξ-th entry, since j fixes ξ. Thus if b lies in each of the images, it lies in the image of the intersection. Reindex any family of size less than κ by such an ordinal.

For fineness fix α below λ. Elementarity identifies the image cone as the windows in the image domain containing j α. Our b is one of them. Now suppose that f is regressive on a large set. At b the transformed selection j f takes a value in b. If b is exactly j″λ, this value equals j α for some α. Elementarity applied to the definition of a fiber says b belongs to the image of the fiber over α. That fiber is large.

We separate the trace calculation from the interpretation of j. In the next record, T S d is the transformed test for S evaluated at a point d of the transformed domain. The last law expresses the small intersection calculation, including the reindexing. Arbitrary large intersections are deliberately absent.
-/

structure Transport (K I A : Type u) where
  test : (I → Prop) → A → Prop
  full : ∀ a, test (fun _ => True) a
  neg : ∀ S a, test (fun i => ¬ S i) a ↔ ¬ test S a
  and : ∀ S T a, test (fun i => S i ∧ T i) a ↔ test S a ∧ test T a
  many : ∀ J : Type u, Measure.Small K J → ∀ S : J → I → Prop,
    ∀ a, test (fun i => ∀ j, S j i) a ↔ ∀ j, test (S j) a

def derived (T : Transport K I A) (a : A) : Measure I where
  large := fun S => T.test S a
  full := T.full a
  neg := fun S => T.neg S a
  meet := fun {S B} h k => (T.and S B a).mpr ⟨h, k⟩
  up := by
    intro S B sub h
    have e : (fun i => S i ∧ B i) = S :=
      funext (fun i => propext ⟨And.left, fun hi => ⟨hi, sub i hi⟩⟩)
    have hit : T.test (fun i => S i ∧ B i) a := e.symm ▸ h
    exact ((T.and S B a).mp hit).2

theorem derivedComplete (T : Transport K I A) (a : A) :
    Complete K (derived T a) :=
  fun J sm S large => (T.many J sm S a).mpr large

/-!
For the transformed names we use a separate type Y, a map e sending a name to its image, and a displayed-name relation S at transformed rows. A selector f becomes a function from transformed rows to transformed names. We require precisely the three tests of the proof involving cones, regressive selectors and fibers.
-/

structure LiftTable (T : Transport K I A) (R : I → X → Prop)
    (e : X → Y) (S : A → Y → Prop) where
  lift : (I → X) → A → Y
  cone : ∀ x a, T.test (fun i => R i x) a ↔ S a (e x)
  reg : ∀ f a, T.test (fun i => R i (f i)) a ↔ S a (lift f a)
  fiber : ∀ f x a, T.test (fun i => f i = x) a ↔ lift f a = e x

theorem coverFine {T : Transport K I A} {R : I → X → Prop}
    {e : X → Y} {S : A → Y → Prop} (L : LiftTable T R e S)
    (a : A) (cover : ∀ x, S a (e x)) : Sees (derived T a) R :=
  fun x => (L.cone x a).mpr (cover x)

theorem exactNormal {T : Transport K I A} {R : I → X → Prop}
    {e : X → Y} {S : A → Y → Prop} (L : LiftTable T R e S)
    (a : A) (exactly : ∀ y, S a y → ∃ x, e x = y) :
    Normal (derived T a) R := by
  intro f h
  obtain ⟨x, hx⟩ := exactly _ ((L.reg f a).mp h)
  exact ⟨x, (L.fiber f x a).mpr hx.symm⟩

/-!
## The converse and the critical point

**Theorem 34.2 · Local covering characterization.** For κ uncountable and λ at least κ, a fine κ-complete measure on Pκ λ exists exactly when there is an embedding with critical point κ and a set b as at the start of this chapter, with the usual class interpretation. Such an embedding satisfies j κ greater than λ.

**Proof.** We already have one direction. For the other take the class ultrapower by the measure. Countable completeness gives well-foundedness, by the descent argument of Chapters 7 and 13. After collapse, let b be the point represented by the identity on the windows. It belongs to j of Pκ λ by the test on every row. Fineness makes b a cover of j″λ by Theorem 33.1.

For each ordinal δ below κ, every function into δ has a large constant fiber. Consequently the members of j δ are exactly the j ξ for ξ below δ. Here a row taking values in δ only on a large set can be repaired elsewhere when δ is nonempty. For δ zero there can be no member. Induction gives j δ equal to δ.

Inside M the set b injects into some ordinal γ below j κ. The injection is an actual injection in V, since M is transitive. Compose it externally with the map α ↦ j α from λ into b. This gives an injection of the cardinal λ into γ. Therefore λ is at most γ and strictly below j κ. In particular κ has moved, so the critical point is exactly κ. No enumeration of j″λ inside M was used in this comparison.

The next calculation with types isolates the size obstruction. Once K injects into X, no cover of all the e x can be small relative to K itself if e is injective. In the application it is the bound j κ that accommodates the cover. The class construction and ordinal induction remain arguments in set theory.
-/

theorem coverSize (e : X → Y) (inj : Function.Injective e)
    (C : Y → Prop) (cover : ∀ x, C (e x))
    (p : K → X) (emb : Function.Injective p) :
    ¬ Measure.Small K {y // C y} := by
  intro sm
  exact sm (fun k => ⟨e (p k), cover (p k)⟩)
    (fun _ _ eq => emb (inj (congrArg Subtype.val eq)))

/-!
**Exercise 34.1 · Evaluate at the seed.** Given the derived measure, suppose transformed functions respect equality tests at b. Prove that evaluating a transformed representative at b defines an injective map from the quotient into the target.

**Hint.** The two implications in the equality test have different jobs.

**Solution.** If f and g agree almost everywhere, the equality test at b holds and the evaluations agree. Hence evaluation descends. Conversely, if the evaluations agree, the same test puts the set on which f and g agree in the measure. Their classes coincide. For an embedding this is the familiar map sending a class to j f evaluated at b. It need not exhaust the target model.
-/

def atSeed (T : Transport K I A) (a : A) (v : (I → X) → Y)
    (test : ∀ f g, T.test (fun i => f i = g i) a ↔ v f = v g) :
    (derived T a).Power X → Y :=
  Quotient.lift v (fun f g eq => (test f g).mp eq)

theorem atSeedInjective (T : Transport K I A) (a : A) (v : (I → X) → Y)
    (test : ∀ f g, T.test (fun i => f i = g i) a ↔ v f = v g) :
    Function.Injective (atSeed T a v test) := by
  intro z w eq
  obtain ⟨f, rfl⟩ := (derived T a).representative z
  obtain ⟨g, rfl⟩ := (derived T a).representative w
  exact ((derived T a).samePoint f g).mpr ((test f g).mpr eq)

/-!
**Exercise 34.2 · What normality recovers.** Suppose a trace is normal. Show that every transformed selector whose value at the seed belongs to the seed takes an old value there. Does the argument account for points unreachable by any selector?

**Hint.** Apply normality to the original selector after using the regressive test.

**Solution.** If the transformed value belongs to the seed, the original selector is regressive almost everywhere. A large fiber now gives the desired old value by the fiber law. The proof only treats values of transformed selectors. To conclude exactness of the entire seed in a larger target one would need all its elements to be obtained in this way. In the original ultrapower every point is represented, which explains the stronger equivalence in Theorem 33.1.
-/

theorem accessibleOnly {T : Transport K I A} {R : I → X → Prop}
    {e : X → Y} {S : A → Y → Prop} (L : LiftTable T R e S)
    (a : A) (n : Normal (derived T a) R) (f : I → X)
    (hit : S a (L.lift f a)) : ∃ x, e x = L.lift f a := by
  obtain ⟨x, hx⟩ := n f ((L.reg f a).mpr hit)
  exact ⟨x, ((L.fiber f x a).mp hx).symm⟩


/-!
# 35. A sequence with exactly the right domain

Chapter 22 showed how to assemble an external list of classes into one internal array. There was a catch. Evaluating that array at old coordinates need not determine it. In Chapter 33 we found a set whose elements, under normality and fineness, are exactly the old coordinates. Restricting to this domain removes the ambiguity. It also explains why the embedding associated with supercompactness is closed under long sequences.

## Storing only the visible entries

A table at row i is a function from names X to optional values in A. It returns no value outside R i. At a visible name x we can store a value. The table reads a class z at x if for some representative f of z it returns the value f i at x almost everywhere. This is independent of the representative. Intersect the reading set with the agreement set of any two representatives. On that intersection the values can be substituted.

The optional value makes the absence of an entry explicit. No default member of A is required. This point matters when X is empty, and it keeps a missing entry distinct from any ordinary value in a coding of A.
-/

def Reads (U : Measure I) (t : I → X → Option A)
    (x : X) (z : U.Power A) : Prop :=
  ∃ f, U.pack f = z ∧ U.large (fun i => t i x = some (f i))

def Stored (U : Measure I) (R : I → X → Prop)
    (v : X → U.Power A) (t : I → X → Option A) : Prop :=
  (∀ i x, ¬ R i x → t i x = none) ∧ ∀ x, Reads U t x (v x)

theorem readAny {U : Measure I} {t : I → X → Option A}
    {x : X} {z : U.Power A} (read : Reads U t x z)
    (g : I → A) (rep : U.pack g = z) :
    U.large (fun i => t i x = some (g i)) := by
  obtain ⟨f, hf, hit⟩ := read
  have eq := (U.samePoint f g).mp (hf.trans rep.symm)
  exact U.up (fun _ h => h.1.trans (congrArg some h.2)) (U.meet hit eq)

noncomputable def restrictRows (R : I → X → Prop)
    (v : I → X → A) (i : I) (x : X) : Option A := by
  classical
  exact if R i x then some (v i x) else none

/-!
**Proposition 35.1 · Exact assembly.** Suppose U is fine for R. Every sequence of classes indexed by X can be stored in a table restricted to the displayed names. If U is normal for R, any two such tables storing the same sequence are equal in the quotient.

**Proof.** For each x choose a representative f x of the requested class. In row i store f x evaluated at i whenever x is displayed, and leave all other entries empty. Fineness gives successful reading at every x.

Now suppose two tables store the same sequence. At each fixed x both give the value of the same representative almost everywhere. Hence they agree there almost everywhere. Take a diagonal intersection of the agreement sets. On it the two rows agree at every displayed name. At the other names both give the empty entry. Thus the two rows are equal as functions on a large set, giving equality in the quotient.

Notice that normality was used to obtain uniqueness, while fineness made existence possible. Even for X of size at least κ we have avoided taking a full intersection indexed by X.
-/

theorem storeSequence {U : Measure I} {R : I → X → Prop}
    (fine : Sees U R) (v : X → U.Power A) :
    ∃ t, Stored U R v t := by
  obtain ⟨f, hf⟩ := Classical.skolem.mp (fun x => U.representative (v x))
  refine ⟨restrictRows R (fun i x => f x i), ?_, ?_⟩
  · intro i x no
    simp [restrictRows, no]
  · intro x
    refine ⟨f x, hf x, U.up ?_ (fine x)⟩
    intro i hit
    simp [restrictRows, hit]

theorem sameStorage {U : Measure I} {R : I → X → Prop}
    (n : Normal U R) {v : X → U.Power A} {t w : I → X → Option A}
    (ht : Stored U R v t) (hw : Stored U R v w) :
    U.pack t = U.pack w := by
  have agree (x : X) : U.large (fun i => t i x = w i x) := by
    obtain ⟨f, hf⟩ := U.representative (v x)
    have a := readAny (ht.2 x) f hf
    have b := readAny (hw.2 x) f hf
    exact U.up (fun _ h => h.1.trans h.2.symm) (U.meet a b)
  apply (U.samePoint _ _).mpr
  refine U.up ?_ (diagFromNormal n _ agree)
  intro i hi
  funext x
  by_cases hit : R i x
  · exact hi x hit
  · exact (ht.1 i x hit).trans (hw.1 i x hit).symm

/-!
## A converse using one bit per entry

**Proposition 35.2.** Under fineness, uniqueness of storage even for the constant sequence of true bits implies normality.

**Proof.** Let D x be a family of large sets. Store true at each displayed name in the first table. In the second, store true there if i belongs to D x and false otherwise. At any fixed name, the cone and D x have large intersection. Thus both tables read the requested class. Uniqueness gives a large set of equal rows. At any displayed x in such a row the second table must store true, putting the row in D x. This is diagonal closure.

This identifies a concrete failure of uniqueness whenever the seed has an extra element. A disagreement can be invisible to each fixed coordinate and still visible at a name chosen separately in each row.
-/

def onBit : ULift.{u} Bool := ⟨true⟩
def offBit : ULift.{u} Bool := ⟨false⟩

def BitsUnique (U : Measure I) (R : I → X → Prop) : Prop :=
  ∀ t w : I → X → Option (ULift.{u} Bool),
    Stored U R (fun _ => U.diag onBit) t →
    Stored U R (fun _ => U.diag onBit) w → U.pack t = U.pack w

theorem bitsCriterion {U : Measure I} {R : I → X → Prop}
    (fine : Sees U R) : BitsUnique U R ↔ Normal U R := by
  classical
  refine ⟨?_, fun n _ _ h k => sameStorage n h k⟩
  intro uniq
  apply normalFromDiag
  intro D large
  let t := restrictRows R (fun _ _ => onBit)
  let w := restrictRows R
    (fun i x => if D x i then onBit else offBit)
  have a : Stored U R (fun _ => U.diag onBit) t := by
    refine ⟨fun i x no => ?_, fun x => ⟨fun _ => onBit, rfl, ?_⟩⟩
    · simp [t, restrictRows, no]
    · refine U.up ?_ (fine x)
      intro i hi
      simp [t, restrictRows, hi]
  have b : Stored U R (fun _ => U.diag onBit) w := by
    refine ⟨fun i x no => ?_, fun x => ⟨fun _ => onBit, rfl, ?_⟩⟩
    · simp [w, restrictRows, no]
    · refine U.up ?_ (U.meet (fine x) (large x))
      intro i hi
      simp [w, restrictRows, hi.1, hi.2]
  refine U.up ?_ ((U.samePoint t w).mp (uniq t w a b))
  intro i hi x hx
  have e := congrFun hi x
  by_cases yes : D x i
  · exact yes
  · simp [t, w, restrictRows, hx, yes, onBit, offBit] at e

/-!
## Closure of the transitive ultrapower

**Theorem 35.3 · The embedding characterization of supercompactness.** Let κ be uncountable and λ a cardinal at least κ. In the usual set-theoretic interpretation of embeddings, a fine normal κ-complete measure exists on Pκ λ if and only if there is an elementary embedding j of V into a transitive inner model M with critical point κ, with j κ greater than λ, and with every λ-sequence in V of members of M belonging to M.

**Proof from the measure.** Use the class ultrapower of Chapter 34. We have already checked the critical point and the inequality. The seed b is j″λ by exactness. Since j preserves ordinal order, its restriction to λ is the increasing enumeration of b. The well-order of b in M is the actual ordinal order, and its order type is absolute by uniqueness of the order isomorphism onto an ordinal. Thus the increasing enumeration is in M and has domain λ.

Take any sequence of members z α of M for α below λ. Choose representatives f α. As with the choices of models in Chapter 30 one can bound the ranks of the representatives before choosing, using definability of this ultrapower. Form in V the function F whose value at window s has domain s and sends each α there to f α evaluated at s. In M the class of F is a function with domain b. At j α its value is z α by fineness. Composing this function with the increasing enumeration of b produces exactly our sequence in M.

**Proof from the embedding.** By sequence closure the function α ↦ j α on λ belongs to M, assuming as usual that its restriction to λ is available in V. Its range b belongs to M. Inside M this range has size at most λ, which is less than j κ, and is contained in j λ. Thus b belongs to j of Pκ λ. Apply Theorem 34.1 with this exact seed.

The formal storage argument models the passage from the family of representatives to one table, including uniqueness on an exact domain. It does not assert the existence of a proper class model. The order type argument above is what converts a function on j″λ into one on λ. Omitting this conversion would leave the requested closure unproved.

The precise analogue for types is an equivalence with the existence of a transport of tests and selectors as in Chapter 34 that has an injective name map and an exact seed. We construct the forward transport on full ultrapowers. A test at the class of a function g asks whether the set of indices at which g passes the test is large. A transformed selector f sends this class to the class of the composite of f with g. Both operations respect agreement on a large set, by substitution there. Preservation of small conjunctions follows from completeness. The three laws for selectors now reduce on representatives to the original cone, membership and equality tests.
-/

def transformTest (U : Measure I) (S : I → Prop) : U.Power I → Prop :=
  Quotient.lift (fun g => U.large (fun i => S (g i))) (by
    intro f g h
    have eq : U.large (fun i => f i = g i) := h
    exact propext (U.replaceOn eq
      (fun _ e => iff_of_eq (congrArg S e))))

def standardTransport (U : Measure I) (all : Complete K U) :
    Transport K I (U.Power I) where
  test := transformTest U
  full := by
    intro z
    obtain ⟨g, rfl⟩ := U.representative z
    exact U.full
  neg := by
    intro S z
    obtain ⟨g, rfl⟩ := U.representative z
    exact U.neg (fun i => S (g i))
  and := by
    intro S T z
    obtain ⟨g, rfl⟩ := U.representative z
    exact U.both (fun i => S (g i)) (fun i => T (g i))
  many := by
    intro J sm S z
    obtain ⟨g, rfl⟩ := U.representative z
    exact longMeet (all J sm) (fun j i => S j (g i))

def transformFunction (U : Measure I) (f : I → X) :
    U.Power I → U.Power X :=
  Quotient.lift (fun g => U.pack (fun i => f (g i))) (by
    intro g h eq
    have hit : U.large (fun i => g i = h i) := eq
    exact (U.samePoint _ _).mpr (U.up (fun _ e => congrArg f e) hit))

def transformedRows (U : Measure I) (R : I → X → Prop)
    (z : U.Power I) (y : U.Power X) : Prop :=
  Inside U y (transformFunction U R z)

def standardTable (U : Measure I) (all : Complete K U)
    (R : I → X → Prop) :
    LiftTable (standardTransport U all) R U.diag (transformedRows U R) where
  lift := transformFunction U
  cone := by
    intro x z
    obtain ⟨g, rfl⟩ := U.representative z
    exact Iff.rfl
  reg := by
    intro f z
    obtain ⟨g, rfl⟩ := U.representative z
    exact Iff.rfl
  fiber := by
    intro f x z
    obtain ⟨g, rfl⟩ := U.representative z
    exact (U.samePoint (fun i => f (g i)) (fun _ => x)).symm

/-!
At the identity class, exactness of the transformed display is precisely Theorem 33.1. In the other direction a transport with an exact display derives a measure by Theorem 34.1. That measure gives elementary diagonal maps for the formulas of Chapter 8 and unique storage for all sequences indexed by X by Proposition 35.1. We include these two consequences in the witness constructed below. This makes the formal conclusion about long sequences explicit while keeping it separate from a claim of closure of a transitive inner model.
-/

def ExactTransport (K X : Type u) : Prop :=
  ∃ (A Y : Type u) (T : Transport K (Window K X) A)
    (e : X → Y) (S : A → Y → Prop) (b : A),
    Function.Injective e ∧ Nonempty (LiftTable T Window.has e S) ∧
    ∀ y, S b y ↔ ∃ x, e x = y

theorem transportIff : SuperAt K X ↔ ExactTransport K X := by
  constructor
  · rintro ⟨U, all, fine, n⟩
    refine ⟨U.Power (Window K X), U.Power X, standardTransport U all,
      U.diag, transformedRows U Window.has, U.pack id, U.diagInjective,
      ⟨standardTable U all Window.has⟩, ?_⟩
    exact (exactCriterion U Window.has).mpr ⟨fine, n⟩
  · rintro ⟨A, Y, T, e, S, b, _, ⟨L⟩, exactDisplay⟩
    exact ⟨derived T b, derivedComplete T b,
      coverFine L b (fun x => (exactDisplay _).mpr ⟨x, rfl⟩),
      exactNormal L b (fun y => (exactDisplay y).mp)⟩

theorem embeddingAndStorage (h : ExactTransport K X) :
    ∃ U : Measure (Window K X), Complete K U ∧ ExactSeed U Window.has ∧
      (∀ (A : Type u) (E : A → A → Prop) (_ : A) (m : Nat)
        (p : Formula m) (v : Fin m → A),
        p.holds (U.liftRel E) (fun j => U.diag (v j)) ↔ p.holds E v) ∧
      ∀ (A : Type u) (v : X → U.Power A), ∃ t, Stored U Window.has v t ∧
        ∀ w, Stored U Window.has v w → U.pack t = U.pack w := by
  obtain ⟨U, all, fine, n⟩ := transportIff.mpr h
  refine ⟨U, all, (exactCriterion U Window.has).mpr ⟨fine, n⟩,
    fun _ E d _ p v => U.elementary E d p v, ?_⟩
  intro A v
  obtain ⟨t, ht⟩ := storeSequence fine v
  exact ⟨t, ht, fun _ hw => sameStorage n ht hw⟩

/-!
**Exercise 35.1 · Smaller domains.** If a table stores a sequence on X, construct representatives for a sequence indexed by Y obtained by precomposing with any e from Y to X.

**Hint.** Restrict the displayed-name relation and the table together.

**Solution.** In each row use the old entry at e y. An invisible y now means precisely that e y was invisible. A representative witnessing the old reading is already a witness for the new one. No injectivity is needed since this operation concerns functions. To insist that the new rows are small windows one must also check the size of inverse images, as in Chapter 27.
-/

theorem readAlong {U : Measure I} {R : I → X → Prop}
    {v : X → U.Power A} {t : I → X → Option A} (h : Stored U R v t)
    (e : Y → X) :
    Stored U (fun i y => R i (e y)) (fun y => v (e y))
      (fun i y => t i (e y)) :=
  ⟨fun i y => h.1 i (e y), fun y => h.2 (e y)⟩

/-!
**Exercise 35.2 · Reading is functional.** Can one table store two different sequences? Compare the assumption needed for this question with the one needed for uniqueness of storage.

**Hint.** Fix a single name and intersect its two reading sets.

**Solution.** At every row in that intersection, the two representative values have equal nonempty optional values. The constructor for a present value is injective, so the representatives agree there. Their classes are equal. Apply function extensionality to all names. No diagonal intersection was needed. Recovering a sequence from a table is easier than recovering the table from a sequence.
-/

theorem uniqueReading {U : Measure I} {R : I → X → Prop}
    {v w : X → U.Power A} {t : I → X → Option A}
    (a : Stored U R v t) (b : Stored U R w t) : v = w := by
  funext x
  obtain ⟨f, hf, af⟩ := a.2 x
  obtain ⟨g, hg, bg⟩ := b.2 x
  have eq := U.up (fun _ h => Option.some.inj (h.1.symm.trans h.2))
    (U.meet af bg)
  exact hf.symm.trans (((U.samePoint f g).mpr eq).trans hg)


/-!
# 36. Combining two degrees of supercompactness

Suppose κ is λ-supercompact and λ is μ-supercompact, where κ is at most λ and λ is at most μ. Is κ necessarily μ-supercompact? The first hypothesis gives measures on sets no larger than λ. The second can examine μ, but its windows may be too large for the measure we want. We shall exploit both scales by taking a small window inside a larger one.

For a set X of size μ take a fine normal λ-complete measure U on Pλ X. Each outer window s has size less than λ. By projection, the hypothesis at κ gives a fine normal κ-complete measure V s on Pκ s. Regard its windows as subsets of X by inclusion. First decide a question about small windows with V s. Then ask whether the affirmative decisions are large for U.

## A sum with a common target

For now let U be a measure on I and let W i be measures on a single set J. Define the mixture to regard B as large if the indices i at which W i regards B as large form a large set. No relationship between the W i is required to make this an ultrafilter.

**Proposition 36.1.** If U and every W i are κ-complete, so is their mixture.

**Proof.** The whole space is accepted at every index. Upward closure passes first through each inner measure and then through the outer one. If two sets are accepted, almost every index accepts both, hence their intersection. The inner complement law changes each vote to its opposite and the outer complement law changes the aggregate vote to its opposite. Finally suppose a small family has been accepted. By completeness of U there is a large set of indices accepting all its members simultaneously. At each of those indices inner completeness gives acceptance of the intersection. This is exactly the desired assertion.

The distinction from the product of Chapter 17 is the set on which the final measure lives. The mixture makes decisions on J. It does not keep the outer index as an extra coordinate.
-/

def mix (U : Measure I) (W : I → Measure J) : Measure J where
  large := fun S => U.large (fun i => (W i).large S)
  full := U.up (fun i _ => (W i).full) U.full
  up := fun sub h => U.up (fun i hi => (W i).up sub hi) h
  meet := fun a b =>
    U.up (fun i hi => (W i).meet hi.1 hi.2) (U.meet a b)
  neg := by
    intro S
    have eq : (fun i => (W i).large (fun j => ¬ S j)) =
        (fun i => ¬ (W i).large S) :=
      funext (fun i => propext ((W i).neg S))
    rw [eq]
    exact U.neg _

theorem mixComplete {U : Measure I} {W : I → Measure J}
    (outer : Complete K U) (inner : ∀ i, Complete K (W i)) :
    Complete K (mix U W) := by
  intro A sm D big
  have h := outer A sm (fun a i => (W i).large (D a)) big
  exact U.up (fun i hi => inner i A sm D hi) h

/-!
## Fineness and normality of the mixture

Let R i record the outer display and S j the inner display, both on the same set X of names. Assume that for almost every inner row at i, all its names belong to R i. In addition suppose W i sees each name in R i. These are different statements. For instance an inner row may be empty even when the outer row contains many names.

**Lemma 36.2.** If the outer measure is fine, the mixture is fine. If the outer measure is normal for R and each W i is normal for S, then the mixture is normal for S under the containment hypothesis.

**Proof.** A fixed name appears in almost every outer row. At every such row the inner measure gives its cone full measure. This proves fineness.

For normality take sets D x large in the mixture. At each fixed x the indices accepting D x form an outer large set. By outer diagonal closure, almost every index accepts D x for all its own displayed names x. Fix such an index i. To use inner diagonal closure, specify a large set for every possible name. Use D x when x is displayed at i and the whole space otherwise. Almost every inner row satisfies these requirements at its displayed names. Intersect with the inner set of rows contained in the outer display. On the intersection every relevant requirement was D x. Hence W i accepts the desired diagonal intersection. Since this holds for almost every i the mixture accepts it too.

The step of substituting the whole space for the missing requirements prevents an invalid application of diagonal closure to a family with some small members.
-/

theorem mixFine {U : Measure I} {W : I → Measure J}
    {R : I → X → Prop} {S : J → X → Prop}
    (outer : Sees U R)
    (inner : ∀ i x, R i x → (W i).large (fun j => S j x)) :
    Sees (mix U W) S :=
  fun x => U.up (fun i hi => inner i x hi) (outer x)

theorem mixNormal {U : Measure I} {W : I → Measure J}
    {R : I → X → Prop} {S : J → X → Prop}
    (outer : Normal U R) (inner : ∀ i, Normal (W i) S)
    (sub : ∀ i, (W i).large (fun j => ∀ x, S j x → R i x)) :
    Normal (mix U W) S := by
  apply normalFromDiag
  intro D big
  have good := diagFromNormal outer (fun x i => (W i).large (D x)) big
  refine U.up ?_ good
  intro i hi
  have req (x : X) : (W i).large (fun j => R i x → D x j) := by
    by_cases h : R i x
    · exact (W i).up (fun _ hj _ => hj) (hi x h)
    · exact (W i).up (fun _ _ hx => False.elim (h hx)) (W i).full
  have step := diagFromNormal (inner i) _ req
  exact (W i).up (fun _ h x hx => h.1 x hx (h.2 x hx))
    ((W i).meet step (sub i))

/-!
## Bringing the inner measures to a common space

For each s, send a window t on s to its direct image in X under the inclusion. The pushed measure sees every name belonging to s. All its windows are contained in s almost everywhere. It is normal for membership on X even though it generally fails to be fine on all of X.

**Proof of normality.** Given large sets D x on the image space, work on the original space. For each name y in the smaller set, prescribe the preimage of D at the image of y. These sets are all large. A row in their diagonal intersection has image satisfying D x at every displayed name x, since such x comes from some y in the original row. We have actually proved preservation of normality under direct image by any function. Surjectivity was required only for fineness in Chapter 27.
-/

theorem normalImage {V : Measure (Window K Y)}
    (n : Normal V Window.has) (q : Y → X) :
    Normal (V.push (image q)) Window.has := by
  apply normalFromDiag
  intro D big
  have h := diagFromNormal n
    (fun y t => D (q y) (image q t)) (fun y => big (q y))
  refine V.up ?_ h
  intro t ht x hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact ht y hy

theorem includedWitness {L : Type u} (s : Window L X)
    (w : SuperAt K {x // s.has x}) :
    ∃ W : Measure (Window K X), Complete K W ∧ Normal W Window.has ∧
      (∀ x, s.has x → W.large (fun t => t.has x)) ∧
      W.large (fun t => ∀ x, t.has x → s.has x) := by
  obtain ⟨V, all, fine, n⟩ := w
  let q : {x // s.has x} → X := Subtype.val
  refine ⟨V.push (image q), fun A sm => V.pushClosed _ (all A sm),
    normalImage n q, ?_, ?_⟩
  · intro x hx
    exact V.up (fun _ h => ⟨⟨x, hx⟩, h, rfl⟩) (fine ⟨x, hx⟩)
  · refine V.up ?_ V.full
    intro t _ x hx
    obtain ⟨y, _, rfl⟩ := hx
    exact y.property

/-!
**Theorem 36.3 · Transitivity.** If κ is λ-supercompact and λ is μ-supercompact, then κ is μ-supercompact.

**Proof.** Choose U and the inner measures as at the beginning of the chapter. Existence of the latter follows by Theorem 33.2, since each s injects into λ. Use choice to select the resulting common-target measures together. The outer measure is κ-complete because any family of size less than κ also has size less than λ. Proposition 36.1 gives completeness of the mixture. Lemma 36.2 gives fineness and normality. These are all the requirements.

In the formal version L represents λ. The function witnessing that each outer window injects into L is supplied as a hypothesis. In the cardinal argument this follows from comparability of cardinals with choice and the defining size bound. In particular one may take a principal inner measure when the outer window has size less than κ. Such windows cause no exception in the construction.
-/

theorem composeDegrees {L : Type u} (low : SuperAt K L)
    (high : SuperAt L X) (e : K → L) (inj : Function.Injective e)
    (compare : ∀ s : Window L X,
      ∃ p : {x // s.has x} → L, Function.Injective p) : SuperAt K X := by
  obtain ⟨U, all, fine, n⟩ := high
  have outer : Complete K U := by
    intro A sm
    exact all A (fun f hf => sm (f ∘ e) (hf.comp inj))
  have smallTarget (s : Window L X) : SuperAt K {x // s.has x} := by
    obtain ⟨p, hp⟩ := compare s
    exact superDown low p hp
  obtain ⟨W, hw⟩ := Classical.skolem.mp
    (fun s => includedWitness s (smallTarget s))
  exact ⟨mix U W, mixComplete outer (fun i => (hw i).1),
    mixFine fine (fun i => (hw i).2.2.1),
    mixNormal n (fun i => (hw i).2.1) (fun i => (hw i).2.2.2)⟩

/-!
**Exercise 36.1 · Remove the middle bound.** Suppose κ is λ-supercompact and λ is supercompact at every target. Deduce supercompactness of κ. Which parts of the argument are needed to get strong compactness of κ?

**Hint.** Apply the preceding theorem separately to each target.

**Solution.** At each target choose the high witness given for λ. The same injection of κ into λ works each time. Transitivity gives the desired witness and forgetting normality gives the strong compactness assertion. If one only wants strong compactness, the mixture proof itself uses only completeness and fineness, so the analogous implication for two fine measures needs no normality. No single choice of measures indexed by all sets is required.
-/

def EverySuper (K : Type u) : Prop :=
  ∀ X : Type u, SuperAt K X

theorem passAllTargets {L : Type u} (low : SuperAt K L)
    (high : EverySuper L) (e : K → L) (inj : Function.Injective e)
    (compare : ∀ X : Type u, ∀ s : Window L X,
      ∃ p : {x // s.has x} → L, Function.Injective p) :
    EverySuper K ∧ AllTargets K := by
  have h : EverySuper K :=
    fun X => composeDegrees low (high X) e inj (compare X)
  exact ⟨h, fun X => forgetNormal (h X)⟩

theorem composeFine {L : Type u} (low : FineAt K L)
    (high : FineAt L X) (e : K → L) (inj : Function.Injective e)
    (compare : ∀ s : Window L X,
      ∃ p : {x // s.has x} → L, Function.Injective p) : FineAt K X := by
  obtain ⟨U, all, fine⟩ := high
  have outer : Complete K U :=
    fun A sm => all A (fun f hf => sm (f ∘ e) (hf.comp inj))
  have get (s : Window L X) :
      ∃ V : Measure (Window K X), Complete K V ∧
        ∀ x, s.has x → V.large (fun t => t.has x) := by
    obtain ⟨p, hp⟩ := compare s
    obtain ⟨V, cv, fv⟩ := down low p hp
    let q : {x // s.has x} → X := Subtype.val
    refine ⟨V.push (image q), fun A sm => V.pushClosed _ (cv A sm), ?_⟩
    intro x hx
    exact V.up (fun _ h => ⟨⟨x, hx⟩, h, rfl⟩) (fv ⟨x, hx⟩)
  obtain ⟨W, hw⟩ := Classical.skolem.mp get
  exact ⟨mix U W, mixComplete outer (fun s => (hw s).1),
    mixFine fine (fun s => (hw s).2)⟩

/-!
**Exercise 36.2 · A constant inner family.** Compute a mixture when every W i is the same measure V. Then compute it when W i is principal at a point p i.

**Hint.** In the first case the outer question is constant. In the second the inner question is point evaluation.

**Solution.** For a fixed set B the first mixture asks whether a constant proposition is large, and this is equivalent to V accepting B. For the second it asks whether p i lies in B on a large set of indices. This is the pushforward by p. The progression from point evaluation to a measure varying with i is exactly what allowed us to combine two different size bounds in Theorem 36.3.
-/

theorem constantMixture (U : Measure I) (V : Measure J) (B : J → Prop) :
    (mix U (fun _ => V)).large B ↔ V.large B :=
  U.constant _

theorem principalMixture (U : Measure I) (p : I → J) (B : J → Prop) :
    (mix U (fun i => Measure.atPoint (p i))).large B ↔ (U.push p).large B :=
  Iff.rfl

end Fine
end LargeCardinals

/-!
# 37. Keeping track of an iteration

## Two meanings of “the same ordinal”

Perform an ultrapower, collapse it, and repeat. Suppose the first embedding sends the ordinal κ to λ, and the second sends λ to μ. In the last model we can point both to κ and to μ. Which one continues the object we marked in the first model? If we marked an input to be followed through the maps, the answer is μ. If we wanted the original ordinal as an initial segment of the ordinals, the answer is κ. At a limit stage these instructions can give very different answers.

For the next few chapters let us solve a precise problem. We have structures at earlier stages and maps telling us how to follow each object. We want one structure in which every such instruction has been carried out. We will construct its elements, its relation and its truth definition in that order. Only then will we ask whether it can be collapsed to a transitive set.

## A diagram that commutes

A **directed preorder** is a nonempty collection of indices with a reflexive transitive comparison ≤ such that each pair has a common upper bound. Antisymmetry will play no role. In applications the indices can be the ordinals below a nonzero limit ordinal. Another example takes all finite subsets of a given set, ordered by inclusion. Union gives an upper bound even for two incomparable indices.

A **system** assigns a set Aᵢ to i and a map fᵢⱼ from Aᵢ to Aⱼ whenever i ≤ j. We impose three laws. The map from i to i is the identity. Following two maps has the same effect as following the direct map. Every map is injective. The first two are called coherence. The third holds for elementary embeddings and will let us cancel a final stretch of a journey.

The code packages these assumptions together. An argument of type i ≤ j is evidence that the map may be used. Any two proofs of the same comparison are equal in Lean. In particular two different proofs of i ≤ k do not lead to two different direct maps.
-/

namespace Iteration

open LargeCardinals

structure System (I : Type) [LE I] where
  inhabited : Nonempty I
  refl : ∀ i : I, i ≤ i
  trans : ∀ {i j k : I}, i ≤ j → j ≤ k → i ≤ k
  meetAbove : ∀ i j : I, ∃ k, i ≤ k ∧ j ≤ k
  A : I → Type
  send : ∀ {i j : I}, i ≤ j → A i → A j
  stay : ∀ {i : I} (h : i ≤ i) (x : A i), send h x = x
  chain : ∀ {i j k : I} (h : i ≤ j) (g : j ≤ k) (x : A i),
    send g (send h x) = send (trans h g) x
  inj : ∀ {i j : I} (h : i ≤ j), Function.Injective (send h)

variable {I : Type} [LE I]

namespace System

variable (D : System I) {i j k l : I}

/-!
**Lemma 37.1 · Cancellation.** Suppose x and y live at stages i and j, and both k and l lie above i and j. Their images agree at k if and only if they agree at l.

**Proof.** Pick m above k and l. Equality at k implies equality at m by applying the map from k to m. Coherence lets us express these same images at m by going through l. Injectivity of the map from l to m gives equality at l. Interchanging k and l proves the converse.

The useful intermediate calculation compares a test at k with a test above k. In the line that rewrites the goal, the two instances of the composition law are read backwards. This exposes a common outer function on the two sides.
-/

theorem equalityAbove (a : i ≤ k) (b : j ≤ k) (h : k ≤ l)
    (x : D.A i) (y : D.A j) :
    D.send (D.trans a h) x = D.send (D.trans b h) y ↔
      D.send a x = D.send b y := by
  rw [← D.chain a h, ← D.chain b h]
  exact ⟨fun e => D.inj h e, congrArg (D.send h)⟩

theorem sameTest (a : i ≤ k) (b : j ≤ k) (c : i ≤ l) (d : j ≤ l)
    (x : D.A i) (y : D.A j) :
    D.send a x = D.send b y ↔ D.send c x = D.send d y := by
  obtain ⟨m, km, lm⟩ := D.meetAbove k l
  exact (D.equalityAbove a b km x y).symm.trans
    (D.equalityAbove c d lm x y)

/-!
## A worked square

Take the indices to be the subsets of a two-element set with elements red and blue. At the bottom put the natural numbers. Put them also at both singletons and at the top. Going from a smaller set to a larger one adds two if red is new and three if blue is new. The total increment depends only on the endpoints because a color is new at most once. Thus either route around the square sends 7 to 12.

At red we find 9, at blue we find 10. These values are unequal as natural numbers. Yet they agree at the top, and each represents the original value 7. Conversely 9 at red and 9 at blue represent distinct objects. Their images are 12 and 11. Even when the sets assigned to all stages are literally identical, the instruction to follow a map carries information.

Change just the map from red to the top to addition by four. Both upward paths still use injections, but one now sends 7 to 13 and the other to 12. If we insist that every step identify each object with its image, two distinct points of the last stage would be identified. This is the failure that coherence rules out.

## Exercises with solutions

**Exercise 37.1 · A common test stage.** Find a single stage at which three objects can be compared. Show that following the first object to this stage through the upper bound chosen for the first pair gives the direct image.

**Hint.** Preserve the first chosen upper bound as an intermediate step.

**Solution.** Choose u above i and j, then v above u and k. The inequalities from i and j to v follow by transitivity. The equality of the two images of x is the composition law for the path i, u, v. The same construction inductively gives an upper bound for each finite nonempty family.
-/

theorem threeStages (i j k : I) :
    ∃ u v : I, ∃ a : i ≤ u, ∃ b : u ≤ v,
      j ≤ u ∧ k ≤ v ∧
      ∀ x : D.A i, D.send b (D.send a x) = D.send (D.trans a b) x := by
  obtain ⟨u, a, c⟩ := D.meetAbove i j
  obtain ⟨v, b, d⟩ := D.meetAbove u k
  exact ⟨u, v, a, b, c, d, D.chain a b⟩

/-!
**Exercise 37.2 · Equivalent stages.** What if i ≤ j and j ≤ i? Prove that the map in either direction is onto.

**Hint.** To lift y at j, first send y to i.

**Solution.** The round trip from j to i and back is the direct map from j to j. That is the identity. The image of y at i is therefore the desired preimage. Interchange the indices for the other assertion. This argument uses coherence alone.
-/

theorem equivalentSurj (h : i ≤ j) (g : j ≤ i) :
    Function.Surjective (D.send h) := by
  intro y
  exact ⟨D.send g y, (D.chain g h y).trans (D.stay _ y)⟩

/-!
# 38. The direct limit as a quotient

## How to name a point

Write a name as a pair (i,x) with x in Aᵢ. Attach the stage even if the underlying sets happen to be nested. The collection of all names is the disjoint union of the Aᵢ. In type theory this is a dependent pair because the type of the second component depends on the first.

Call two names **equivalent** if at some common upper stage their images agree. Lemma 37.1 turns “some” into “every.” Having both versions of the test saves effort. To prove equivalence we exhibit one witness. To use equivalence we choose a stage adapted to the rest of the proof.

**Proposition 38.1.** Equivalence of names is reflexive, symmetric and transitive.

**Proof.** To compare a name with itself, use its own stage and the reflexive comparison twice. To reverse a comparison keep the same witness and reverse the equality. Suppose now that p agrees with q and q with r. A witness for the first assertion might be incomparable with a witness for the second. Choose a bound for all three starting stages. Both equalities hold there by cancellation, so transitivity of ordinary equality finishes the proof.

One can construct a direct limit even if the maps fail to be injective. In that setting, for the last step take a bound of both witnessing stages. The equalities persist upward. An arbitrary bound of the starting stages need no longer work.
-/

abbrev Name := Σ i : I, D.A i

def Same (p q : D.Name) : Prop :=
  ∃ k, ∃ a : p.1 ≤ k, ∃ b : q.1 ≤ k, D.send a p.2 = D.send b q.2

theorem compareNames (p q : D.Name) (a : p.1 ≤ k) (b : q.1 ≤ k) :
    D.Same p q ↔ D.send a p.2 = D.send b q.2 := by
  constructor
  · rintro ⟨_, c, d, e⟩
    exact (D.sameTest c d a b _ _).mp e
  · exact fun e => ⟨k, a, b, e⟩

theorem namesTrans (p q r : D.Name)
    (h : D.Same p q) (g : D.Same q r) : D.Same p r := by
  obtain ⟨u, v, a, b, c, d, _⟩ := D.threeStages p.1 q.1 r.1
  have pv := D.trans a b
  have qv := D.trans c b
  exact ⟨v, pv, d, ((D.compareNames p q pv qv).mp h).trans
    ((D.compareNames q r qv d).mp g)⟩

def names : Setoid D.Name where
  r := D.Same
  iseqv := by
    constructor
    · exact fun p => ⟨p.1, D.refl _, D.refl _, rfl⟩
    · rintro p q ⟨k, a, b, e⟩
      exact ⟨k, b, a, e.symm⟩
    · exact fun {p q r} => D.namesTrans p q r

/-!
## The canonical maps

The **direct limit** L is the set of equivalence classes. Let eᵢ take x to the class of (i,x). Three facts about these maps are worth memorizing. Every point has a name. The maps eᵢ commute with all transition maps. Each eᵢ is injective.

**Proof.** For the first fact simply unpack a representative of a class. For commutation compare (i,x) and (j,fᵢⱼ x) at j. The map from j to itself is the identity. For injectivity compare two names starting at i by testing at i. The resulting equality is exactly equality of their values.

In Lean, Quotient.inductionOn lets us prove a proposition about an arbitrary class by treating a class with a displayed representative. It does not select one representative for each class. The difference will matter when a whole sequence of representatives is needed at once.
-/

abbrev Limit := Quotient D.names

def put (i : I) (x : D.A i) : D.Limit := Quotient.mk D.names ⟨i, x⟩

theorem hasName (z : D.Limit) : ∃ i, ∃ x : D.A i, D.put i x = z := by
  induction z using Quotient.inductionOn with
  | _ p => exact ⟨p.1, p.2, rfl⟩

theorem compareAt (a : i ≤ k) (b : j ≤ k) (x : D.A i) (y : D.A j) :
    D.put i x = D.put j y ↔ D.send a x = D.send b y := by
  have t := D.compareNames ⟨i, x⟩ ⟨j, y⟩ a b
  exact ⟨fun e => t.mp (Quotient.exact e), fun e => Quotient.sound (t.mpr e)⟩

theorem commute (h : i ≤ j) (x : D.A i) :
    D.put j (D.send h x) = D.put i x :=
  (D.compareAt (D.refl j) h _ _).mpr (D.stay _ _)

theorem faithful (i : I) : Function.Injective (D.put i) := by
  intro x y e
  have h := (D.compareAt (D.refl i) (D.refl i) x y).mp e
  exact D.inj _ h

/-!
## What the quotient buys us

Take the system of finite subsets of a set S. At a finite subset u put its power set. The map to a larger v regards a subset of u as a subset of v. The limit is naturally the collection of finite subsets of S. Indeed the underlying subset is an invariant of a name, two names with equal invariant agree at the union of their stages, and every finite subset appears at its own stage. An infinite subset of S does not appear. Passing to classes gives no operation for gluing one point from each of infinitely many different stages.

Compare this with the square from Chapter 37. There the top stage alone supplies a representative for every class. Consequently the natural numbers at the top are in bijection with the limit. This exercise in changing representatives is the basis of the more general cofinality argument below.

## Exercises with solutions

**Exercise 38.1 · A final stage.** Suppose t is above every index. Produce a bijection from Aₜ to the limit. Why is no choice of inverses for individual transition maps required?

**Hint.** Use the canonical map and compute the value of an arbitrary name at t.

**Solution.** The map eₜ is injective by faithfulness. For a point named (i,x), the element fᵢₜ x maps to it by commutation. There is no need to reverse the direction of any transition map, which could fail to be onto.
-/

theorem finalStage (t : I) (top : ∀ i, i ≤ t) :
    Function.Injective (D.put t) ∧ Function.Surjective (D.put t) := by
  refine ⟨D.faithful t, ?_⟩
  intro z
  obtain ⟨i, x, rfl⟩ := D.hasName z
  exact ⟨D.send (top i) x, D.commute _ _⟩

/-!
**Exercise 38.2 · A smaller list of names.** Let C be cofinal, meaning every index lies below some member of C. Given z and a prescribed lower bound i, find a name for z at a member of C above i.

**Hint.** Combine the two lower bounds before invoking cofinality.

**Solution.** Pick a name (j,y) for z and choose k above j and i. Take l in C above k. Transport y along j ≤ k ≤ l. Its image still represents z by commutation, and i ≤ l. In particular the even stages suffice for any system indexed by the natural numbers.
-/

theorem cofinalName (C : I → Prop) (dense : ∀ i, ∃ j, i ≤ j ∧ C j)
    (i : I) (z : D.Limit) :
    ∃ j, i ≤ j ∧ C j ∧ ∃ y : D.A j, D.put j y = z := by
  obtain ⟨k, x, rfl⟩ := D.hasName z
  obtain ⟨l, a, b⟩ := D.meetAbove i k
  obtain ⟨j, c, hj⟩ := dense l
  exact ⟨j, D.trans a c, hj, D.send (D.trans b c) x, D.commute _ _⟩

/-!
# 39. Giving the limit a relation

## Edges with witnesses

Think of each stage as a directed graph. In the application to models of set theory an arrow from a to b will mean a belongs to b. Denote the relation at i by Eᵢ. Require every transition to preserve and reflect the relation. That is, Eᵢ(x,y) holds exactly when Eⱼ(fᵢⱼ x,fᵢⱼ y) does. The forward implication transports witnesses. The reverse lets us draw conclusions at an earlier stage.

Define E on the limit by declaring an edge from p to q if some stage contains an edge whose endpoints map to p and q. This definition quantifies over names for both endpoints together. It refers to no special system of chosen representatives. We must still show that it gives the expected answer on the images of stages.
-/

structure Diagram where
  R : ∀ i, D.A i → D.A i → Prop
  transport : ∀ {i j : I} (h : i ≤ j) (x y : D.A i),
    R j (D.send h x) (D.send h y) ↔ R i x y

variable {D} (G : D.Diagram)

namespace Diagram

def edge (p q : D.Limit) : Prop :=
  ∃ i, ∃ x y : D.A i, D.put i x = p ∧ D.put i y = q ∧ G.R i x y

/-!
**Theorem 39.1 · The edge test.** For any two elements x and y at i there is an edge between their images in the indicated direction exactly when Eᵢ(x,y). For two names at different stages transport both to any common upper stage and use the same test there.

**Proof.** If the edge already holds at i, this very stage witnesses the definition. Conversely, suppose the definition gives a witness at j with endpoints a and b. Take k above i and j. Equality of endpoint classes becomes literal equality at k, twice by Chapter 38. Transport the edge from j to k. Replace the images of a and b there by the images of x and y. Reflect the resulting edge back to i. For the last assertion, commutation identifies each given class with its representative at the selected upper stage.
-/

theorem edgeAt (i : I) (x y : D.A i) :
    G.edge (D.put i x) (D.put i y) ↔ G.R i x y := by
  constructor
  · rintro ⟨j, a, b, ex, ey, ab⟩
    obtain ⟨k, h, g⟩ := D.meetAbove j i
    have e := (G.transport h a b).mpr ab
    rw [(D.compareAt h g _ _).mp ex, (D.compareAt h g _ _).mp ey] at e
    exact (G.transport g x y).mp e
  · exact fun xy => ⟨i, x, y, rfl, rfl, xy⟩

theorem edgeBetween (a : i ≤ k) (b : j ≤ k) (x : D.A i) (y : D.A j) :
    G.edge (D.put i x) (D.put j y) ↔ G.R k (D.send a x) (D.send b y) := by
  have t := G.edgeAt k (D.send a x) (D.send b y)
  rw [D.commute, D.commute] at t
  exact t

/-!
## A finite configuration at one stage

Suppose finitely many points of the limit have been marked. Take names, choose a common bound for their starting stages, and transport all the names there. The edge test now gives the entire configuration, including all missing edges. For example a directed triangle in the limit gives a directed triangle at one stage. If the three vertices are distinct, they are still distinct there, since equal representatives would have equal classes.

The following form of the argument takes a tuple whose slots are numbered from zero to n minus one. Induct on n. For the empty tuple we need only an index, supplied by nonemptiness. At the successor step first represent the tail. Put the head and the tail at a common upper bound and prepend the new head. Verify slot zero separately from the successor slots. This modest calculation is often the entire use of finiteness in a transfer proof.
-/

end Diagram

variable (D)

theorem finiteNames {n : Nat} (s : Fin n → D.Limit) :
    ∃ i, ∃ a : Fin n → D.A i, ∀ t, D.put i (a t) = s t := by
  induction n with
  | zero =>
    obtain ⟨i⟩ := D.inhabited
    exact ⟨i, Fin.elim0, fun t => Fin.elim0 t⟩
  | succ n ih =>
    obtain ⟨i, x, hx⟩ := D.hasName (s 0)
    obtain ⟨j, a, ha⟩ := ih (fun t => s t.succ)
    obtain ⟨k, h, g⟩ := D.meetAbove i j
    refine ⟨k, Fin.cases (D.send h x) (fun t => D.send g (a t)), ?_⟩
    intro t
    cases t using Fin.cases with
    | zero => exact (D.commute h x).trans hx
    | succ t => exact (D.commute g (a t)).trans (ha t)

/-!
## Why both directions matter

Consider a two-stage diagram of graphs on a single vertex. Put no loop at the first stage and a loop at the second. The identity carries every old edge to an edge, vacuously. The limit has a loop, so the first stage gives an incorrect answer about the very vertex it contributes. Reflection is exactly the missing hypothesis. On the other hand, if we erase a loop at the second stage, the edge witnessed by the first stage remains in our definition. Now the second stage gives an incorrect answer. That failure comes from loss of preservation.

The next exercise uses a subtler distinction. A point of the limit can have a predecessor outside the image of a chosen stage. To prove extensionality it is enough to compare old predecessors when the two objects being compared are old. To deduce equality of old objects from equality of all predecessor sets, one never has to recover every predecessor.

## Exercises with solutions

**Exercise 39.1 · Extensionality.** Suppose each Eᵢ is extensional. Prove that two limit points with exactly the same predecessors are equal.

**Hint.** Name the two points at a common stage. Test their predecessor sets only on images from that stage.

**Solution.** Let a and b at k represent the points. For each c at k, the edge test turns Eₖ(c,a) into a limit edge. Replace its target by the other point using equality of predecessor sets. The test in reverse gives Eₖ(c,b). All steps reverse. Extensionality at k yields a equal to b. Applying the canonical map gives equality in the limit.
-/

namespace Diagram

variable {D}

theorem limitExt (ext : ∀ i, Worlds.Extensional (G.R i)) :
    Worlds.Extensional G.edge := by
  intro p q all
  obtain ⟨i, x, rfl⟩ := D.hasName p
  obtain ⟨j, y, rfl⟩ := D.hasName q
  obtain ⟨k, a, b⟩ := D.meetAbove i j
  apply (D.compareAt a b x y).mpr
  apply ext k
  intro c
  have e := all (D.put k c)
  rw [← D.commute a x, ← D.commute b y, G.edgeAt, G.edgeAt] at e
  exact e

/-!
**Exercise 39.2 · Initial images.** Assume that every transition map has range full below its image, as in Chapter 9. Show that each canonical map into the limit also has this property.

**Hint.** Name a proposed predecessor at an arbitrary stage, then compare it with the old point at a common upper stage.

**Solution.** Let the predecessor be named (j,y) and the old target (i,x). At a common upper stage k the image of y is a predecessor of the image of x. By fullness of the map from i to k it is the image of some z at i. The equality test at k gives the desired representation of the predecessor. Together with faithfulness and the edge test this proves all three clauses of initiality.
-/

theorem limitInitial
    (full : ∀ {i j : I} (h : i ≤ j),
      Worlds.Initial (G.R i) (G.R j) (D.send h)) (i : I) :
    Worlds.Initial (G.R i) G.edge (D.put i) := by
  refine ⟨D.faithful i, G.edgeAt i, ?_⟩
  intro x p e
  obtain ⟨j, y, rfl⟩ := D.hasName p
  obtain ⟨k, a, b⟩ := D.meetAbove i j
  have h := (G.edgeBetween b a y x).mp e
  obtain ⟨z, eq⟩ := (full a).below x _ h
  exact ⟨z, (D.compareAt a b z y).mpr eq⟩

end Diagram

/-!
# 40. Comparing proposed limits

## A map specified one stage at a time

We constructed the limit using pairs and an equivalence relation. Another mathematician might instead have nested copies of all the stages and take their union. To compare the answers it helps to ask what a function out of the limit must do.

Fix a target B. A **cocone** with vertex B is a family of functions uᵢ from Aᵢ to B such that uⱼ applied after fᵢⱼ is uᵢ. Draw B above all the stages. Every triangle with top vertex B commutes. Constant functions with a common value give an example. The canonical maps into the limit give another.

**Theorem 40.1 · Universal property.** For every cocone there exists a unique function u from the limit to B whose composite with eᵢ is uᵢ for every i.

**Proof.** Send the class of (i,x) to uᵢ x. If (j,y) is another name for it, choose a witness k to agreement. Computing both answers through uₖ gives equal values because the inputs there are equal. Thus our rule defines a function on the quotient. It has the required composites by its definition. Conversely the composite requirement forces its value on every name, and names exhaust the limit.

The code uses Quotient.lift. The first argument computes on names. The next proves independence from the name. Once this proof has been supplied, evaluating on a displayed class reduces to the original function by definition.
-/

structure Cocone (B : Type) where
  leg : ∀ i, D.A i → B
  agrees : ∀ {i j : I} (h : i ≤ j) (x : D.A i),
    leg j (D.send h x) = leg i x

namespace Cocone

variable {D} {B : Type} (U : D.Cocone B)

def fold : D.Limit → B :=
  Quotient.lift (fun p : D.Name => U.leg p.1 p.2) (by
    rintro p q ⟨k, a, b, eq⟩
    exact (U.agrees a p.2).symm.trans
      ((congrArg (U.leg k) eq).trans (U.agrees b q.2)))

theorem foldAt (i : I) (x : D.A i) : U.fold (D.put i x) = U.leg i x :=
  rfl

theorem forced (v : D.Limit → B)
    (h : ∀ i x, v (D.put i x) = U.leg i x) : v = U.fold := by
  funext z
  obtain ⟨i, x, rfl⟩ := D.hasName z
  exact h i x

/-!
## Recognizing the right target

A cocone is **covering** if every point of its vertex is in the range of some leg. Say its legs are faithful if each is injective. In this case the function of Theorem 40.1 is a bijection. Covering gives surjectivity as soon as we write down the definition. For injectivity, if two names give the same answer, compute both answers at a common stage k. Injectivity of the single leg uₖ gives equality there, and hence equality of the classes.

Add a relation F on the target and assume each leg preserves and reflects edges. Then the bijection is an isomorphism. To see this, put two names at a common stage k. The edge test computes the limit relation there. Testing F on the answers through uₖ gives exactly the same result. This last argument works even without covering, in which case the isomorphism is onto the range.

This criterion lets us recognize a limit on first sight. Take a chain of subsets of B ordered by inclusion, with transition maps the inclusions. Give the subsets the relations induced from F. Their union, with the induced relation, is a covering vertex with faithful legs. Its identification with the direct limit sends every class to its underlying element.
-/

def Covers : Prop := ∀ b : B, ∃ i, ∃ x : D.A i, U.leg i x = b

def Faithful : Prop := ∀ i, Function.Injective (U.leg i)

theorem foldOnto (h : U.Covers) : Function.Surjective U.fold := by
  intro b
  obtain ⟨i, x, eq⟩ := h b
  exact ⟨D.put i x, eq⟩

theorem foldInj (h : U.Faithful) : Function.Injective U.fold := by
  intro p q eq
  obtain ⟨i, x, rfl⟩ := D.hasName p
  obtain ⟨j, y, rfl⟩ := D.hasName q
  obtain ⟨k, a, b⟩ := D.meetAbove i j
  apply (D.compareAt a b _ _).mpr
  apply h k
  rw [U.agrees a, U.agrees b]
  exact eq

theorem foldEdge (F : B → B → Prop)
    (h : ∀ i x y, F (U.leg i x) (U.leg i y) ↔ G.R i x y)
    (p q : D.Limit) : F (U.fold p) (U.fold q) ↔ G.edge p q := by
  obtain ⟨i, x, rfl⟩ := D.hasName p
  obtain ⟨j, y, rfl⟩ := D.hasName q
  obtain ⟨k, a, b⟩ := D.meetAbove i j
  have t := h k (D.send a x) (D.send b y)
  rw [U.agrees a, U.agrees b] at t
  exact t.trans (G.edgeBetween a b x y).symm

/-!
## A uniqueness proof without names

Here is a second proof of the uniqueness of a limit up to isomorphism. Suppose B and C both carry cocones satisfying the universal property, in the sense that their own legs can replace eᵢ in Theorem 40.1. Use the property of B with target C to get a map u and the property of C with target B to get v. Both v after u and the identity on B preserve all the legs into B. Uniqueness makes them equal. The same argument on C gives the other composite. The maps are inverse, and uniqueness also says exactly which isomorphism we have found.

Notice the qualification about the legs. A two-point set with no edges admits a nonidentity permutation. If both points appear in the specified legs, requiring a permutation to commute with the legs fixes both. Abstract isomorphism alone says less than comparison over a given diagram.

## Exercises with solutions

**Exercise 40.1 · Testing on a tail.** To check uniqueness, is it enough to compare two functions on images of stages belonging to a cofinal set C?

**Hint.** Start with the point at which equality is wanted and change its name.

**Solution.** Yes. Every point has a name at a member of C by Exercise 38.2. Evaluate both functions at that name. The unneeded lower bound in the exercise can be any index, which exists by nonemptiness. Function extensionality now gives equality. No compatibility assumption on the two functions is required.
-/

theorem agreeOnTail (v w : D.Limit → B) (C : I → Prop)
    (dense : ∀ i, ∃ j, i ≤ j ∧ C j)
    (same : ∀ i, C i → ∀ x, v (D.put i x) = w (D.put i x)) :
    v = w := by
  funext z
  obtain ⟨i⟩ := D.inhabited
  obtain ⟨j, _, hj, x, rfl⟩ := D.cofinalName C dense i z
  exact same j hj x

/-!
**Exercise 40.2 · Folding twice.** Postcompose each leg of a cocone by a function g from B to C. Show that the induced map is g after the original induced map. Deduce a criterion for this composite to be injective.

**Hint.** Compare the two proposed maps on one name before invoking uniqueness.

**Solution.** The new family is compatible since applying g preserves equality. On the name (i,x) both maps have value g applied to uᵢ x. By uniqueness they agree. The composite is injective exactly when all the new legs are injective. One direction is the faithful legs criterion. For the other, restrict an injective composite along the injective map eᵢ.
-/

def post {C : Type} (g : B → C) : D.Cocone C where
  leg i x := g (U.leg i x)
  agrees h x := congrArg g (U.agrees h x)

theorem foldPost {C : Type} (g : B → C) :
    (U.post g).fold = g ∘ U.fold :=
  ((U.post g).forced _ (fun _ _ => rfl)).symm

theorem postCriterion {C : Type} (g : B → C) :
    Function.Injective (g ∘ U.fold) ↔ (U.post g).Faithful := by
  rw [← U.foldPost]
  constructor
  · intro h i x y e
    exact D.faithful i (@h (D.put i x) (D.put i y) e)
  · exact (U.post g).foldInj

end Cocone

/-!
# 41. Elementary direct limits

## What happens to a new witness?

An elementary embedding is a map which preserves and reflects satisfaction of every first-order formula at every tuple of parameters. The definition refers to the language. We use the formulas of Chapter 8, containing equality and one binary relation. We will need a separate argument to work in a language with an additional symbol for a measure.

Suppose all the transitions in our system are elementary. Can a new object at the limit make a previously false existential assertion true? The object might fail to lie in the image of the original stage. Reflecting that particular object would demand too much. Instead, choose another stage containing a name for it as well as images of the old parameters. There we can reflect the truth of the existential statement back to the original stage.

Let us give a name to the exact hypothesis. The relation in the target goes on the left of the equivalence. Thus the forward implication takes truth back to the source.
-/

end System

def Elementary {A B : Type} (E : A → A → Prop) (F : B → B → Prop)
    (f : A → B) : Prop :=
  ∀ {n : Nat} (p : Formula n) (a : Fin n → A),
    p.holds F (fun t => f (a t)) ↔ p.holds E a

namespace System.Diagram

variable {D : System I} (G : D.Diagram)

def AllElementary : Prop :=
  ∀ {i j : I} (h : i ≤ j), Elementary (G.R i) (G.R j) (D.send h)

/-!
## Induction with a moving stage

**Theorem 41.1.** If every transition map is elementary, so is every canonical map into the direct limit.

**Proof.** For each formula prove the assertion simultaneously for all stages and all assignments of its slots. Equality works by injectivity. An atomic relation works by Theorem 39.1. The equivalences for negation and conjunction are propositional consequences of the equivalences for their subformulas.

Suppose the formula asks for a witness satisfying p. Start with truth in the limit at the image of a tuple a from i. Name a witness by (j,y). Choose k above i and j. Write b for the image of a at k and z for the image of y there. By commutation, the extended assignment consisting of z followed by b maps to precisely the assignment we have in the limit. Apply induction for p at k to see that p holds of this extended assignment at k. So the existential statement holds at k with parameters b. Elementarity from i to k reflects it to i with parameters a.

Conversely, given a witness at i, take its image in the limit. Induction for p at i gives the required truth there. In each direction we use the fact from Chapter 9 that applying a function to an extended tuple agrees with extending the image tuple.

The instruction “simultaneously for all stages” carries real weight. If we had fixed i before the induction, our induction hypothesis would only apply to witnesses coming from i. This would be just the missing assertion that we set out to avoid.
-/

theorem intoLimit (elem : G.AllElementary) (i : I) :
    Elementary (G.R i) G.edge (D.put i) := by
  intro n p a
  induction p generalizing i with
  | eq r s =>
    simp only [Formula.holds]
    exact ⟨fun e => D.faithful i e, congrArg (D.put i)⟩
  | rel r s => exact G.edgeAt i (a r) (a s)
  | neg p ih => exact not_congr (ih i a)
  | conj p q ih ig => exact and_congr (ih i a) (ig i a)
  | ex p ih =>
    simp only [Formula.holds]
    constructor
    · rintro ⟨w, hw⟩
      obtain ⟨j, y, rfl⟩ := D.hasName w
      obtain ⟨k, f, g⟩ := D.meetAbove i j
      let b := fun t => D.send f (a t)
      let z := D.send g y
      apply (elem f (.ex p) a).mp
      refine ⟨z, (ih k (Fin.cases z b)).mp ?_⟩
      rw [Worlds.extendImage]
      simpa only [b, z, D.commute] using hw
    · rintro ⟨x, hx⟩
      refine ⟨D.put i x, ?_⟩
      have h := (ih i (Fin.cases x a)).mpr hx
      rw [Worlds.extendImage] at h
      exact h

/-!
## A sentence and a parameter

A sentence has no free slots. Choose any stage and apply Theorem 41.1 to its empty assignment. There is just one function from the empty set into any type, so the choice of assignment has no effect. In particular if one stage satisfies every sentence of a given first-order theory, so does the limit. For an infinite theory we apply this argument separately to each sentence. We never form an infinite conjunction inside the language.

Consider instead the formula saying that some object lies below the parameter in slot zero. Its body uses the new slot zero as the predecessor and slot one as the target. Suppose the old parameter has no predecessor. If a candidate appears in the limit, put it beside the parameter at k. Existence of a predecessor there reflects to the original stage. This contradiction proves that no such candidate appears. When there is an old predecessor, this reasoning gives no assertion that all new predecessors are old.

For a sharp contrast, in a well-founded ultrapower of a transitive set containing a moved ordinal κ, the image of κ has a predecessor κ which need not be an image of any smaller ordinal. If κ is the first moved ordinal, every smaller ordinal is fixed. No one of them maps to κ. Elementarity still transfers the existence of a predecessor of κ. Fullness and truth transfer answer different questions.
-/

def hasBelow : Formula 1 := .ex (.rel 0 1)

theorem oldPredecessor (elem : G.AllElementary) (i : I) (x : D.A i) :
    (∃ p, G.edge p (D.put i x)) ↔ ∃ y, G.R i y x :=
  G.intoLimit elem i hasBelow (fun _ => x)

/-!
## External questions remain

A first-order model can satisfy the axiom of foundation while admitting an external infinite descending chain. For a direct illustration of the logical issue, the axiom speaks about nonempty sets belonging to that model. An external sequence might have no range object in it. Consequently an external proof that our limit admits a transitive collapse requires additional work. The next chapters isolate both a counterexample for weaker maps and two sufficient conditions for well-foundedness.

## Exercises with solutions

**Exercise 41.1 · Cancel a common target.** Suppose f maps A to B and g maps B to C. If g and the composite are elementary in the indicated structures, show that f is elementary.

**Hint.** Use the equivalence for g at the f-image of a tuple.

**Solution.** Starting with truth in B at the image tuple, move it along g to C. The new tuple is the image under the composite. Reflect along that composite to obtain truth in A. Both steps are equivalences. This argument applies in particular to any commuting family of elementary canonical maps, recovering elementarity of its transitions.
-/

theorem cancelElementary {A B C : Type} {E : A → A → Prop}
    {F : B → B → Prop} {H : C → C → Prop} {f : A → B} {g : B → C}
    (hg : Elementary F H g) (hc : Elementary E H (g ∘ f)) :
    Elementary E F f := by
  intro n p a
  exact (hg p (fun t => f (a t))).symm.trans (hc p a)

/-!
**Exercise 41.2 · An elementary fold.** Let a cocone into a structure B have elementary legs. Prove that its induced map from the limit is elementary when the transitions are elementary.

**Hint.** The tuple in the limit may use several starting stages. Use the finite tuple result of Chapter 39.

**Solution.** Put the entire tuple at one stage i, with values a. Applying the fold to the limit tuple gives the image of a under the leg at i. The elementary leg compares truth in B with truth at i. The elementary canonical map compares truth at i with truth in the limit. Compose the two equivalences in that order. The legs need not cover B.
-/

theorem elementaryFold (elem : G.AllElementary)
    {B : Type} (F : B → B → Prop) (U : D.Cocone B)
    (good : ∀ i, Elementary (G.R i) F (U.leg i)) :
    Elementary G.edge F U.fold := by
  intro n p s
  obtain ⟨i, a, ha⟩ := D.finiteNames s
  have eq : (fun t => D.put i (a t)) = s := funext ha
  rw [← eq]
  exact (good i p a).trans (G.intoLimit elem i p a).symm

end System.Diagram

/-!
# 42. A limit with infinitely many predecessors

## Look at zero

Place the natural numbers with their usual strict order at every natural stage. At each successor send x to x plus one. From i to j, then, add j minus i. These maps preserve and reflect strict order, and they commute. Every stage is well ordered. Is the direct limit well ordered?

Track zero at stage zero. At stage one its image is one, with a new predecessor zero. At stage two those two elements have become two and one, with a further zero below both. The points named by zero at stages zero, one, two and so on form an infinite descending chain. An instruction to follow an old zero and an instruction to mark a fresh zero at every stage give quite different sequences.

We verify the system carefully. Natural subtraction truncates negative results to zero. All calculations using j minus i rely on the hypothesis i ≤ j. Lean's arithmetic tactic omega handles linear equalities and inequalities on natural numbers and integers, including this form of subtraction.
-/

namespace Shift

abbrev steps : System Nat where
  inhabited := ⟨0⟩
  refl := Nat.le_refl
  trans := Nat.le_trans
  meetAbove i j := ⟨i + j, by omega, by omega⟩
  A _ := Nat
  send := fun {i j} _ x => x + (j - i)
  stay := by intro i h x; omega
  chain := by intro i j k h g x; omega
  inj := by intro i j h x y e; dsimp at e; omega

def order : steps.Diagram where
  R _ x y := (x : Nat) < y
  transport := by
    intro i j h x y
    change Nat at x y
    change x + (j - i) < y + (j - i) ↔ x < y
    omega

def fresh (n : Nat) := steps.put n 0

theorem newBelow (n : Nat) : order.edge (fresh (n+1)) (fresh n) := by
  apply (order.edgeBetween (steps.refl (n+1)) (Nat.le_succ n) 0 0).mpr
  change 0 + (n+1 - (n+1)) < 0 + (n+1 - n)
  omega

theorem failsDescent : ¬ Measure.NoDescent order.edge :=
  fun h => h fresh newBelow

/-!
## Solving for an invariant

At stage i, subtract the stage number from the displayed value x, this time in the integers. Moving to j adds j minus i to x and replaces i by j in the subtraction. The two changes cancel. We have discovered a cocone from the system to the integers.

**Proposition 42.1.** The limit order is isomorphic to the ordinary order on the integers under the map sending a name (i,x) to the integer x minus i.

**Proof.** The invariant is constant along the maps by the computation above. For fixed i, subtracting i preserves and reflects strict inequality and is injective. For any integer z, take i equal to the nonnegative part of its negative and x equal to the nonnegative part of z. If z is nonnegative this gives stage zero and value z. If z is negative this gives stage minus z and value zero. In either case x minus i equals z. Thus the cocone covers the target and all conclusions follow from Chapter 40.
-/

def location : steps.Cocone Int where
  leg i x := (↑x : Int) - (↑i : Int)
  agrees := by
    intro i j h x
    change Nat at x
    change (↑(x + (j - i)) : Int) - (↑j : Int) =
      (↑x : Int) - (↑i : Int)
    omega

theorem coordinate (i x : Nat) :
    location.fold (steps.put i x) = (↑x : Int) - (↑i : Int) := rfl

theorem separates : location.Faithful := by
  intro i x y e
  change Nat at x y
  change (↑x : Int) - (↑i : Int) = (↑y : Int) - (↑i : Int) at e
  change (x : Nat) = y
  omega

theorem hitsAll : location.Covers := by
  intro z
  refine ⟨(-z).toNat, z.toNat, ?_⟩
  change (↑z.toNat : Int) - (↑(-z).toNat : Int) = z
  omega

theorem coordinateInj : Function.Injective location.fold :=
  location.foldInj separates

theorem coordinateSurj : Function.Surjective location.fold :=
  location.foldOnto hitsAll

theorem coordinateOrder (p q : steps.Limit) :
    location.fold p < location.fold q ↔ order.edge p q := by
  apply System.Cocone.foldEdge order location (· < ·) _ p q
  intro i x y
  change Nat at x y
  change (↑x : Int) - (↑i : Int) < (↑y : Int) - (↑i : Int) ↔ x < y
  omega

/-!
## Reading a cut in the limit

Under this identification the image of stage i consists of the integers greater than or equal to minus i. One inclusion is immediate since x is nonnegative. For the other, if z is at least minus i then z plus i is a nonnegative integer, so its natural value gives a representative at stage i. At each step we add a new least point to the left of the old copy of the natural numbers. The image of each stage is a final segment.

This calculation gives a useful way of detecting a hidden quantifier error. Every finite initial piece of the descending sequence appears at one stage. In fact the points through the nth one appear at stage n, with values n, n minus one, down to zero. But no single stage can contain the whole sequence. The statement “for each length there exists a stage” gives no uniform bound. Even the ordinary natural numbers have finite descending sequences of every finite length.

In particular, no inference about ultrapowers by countably complete measures follows from this counterexample alone. These shifts are order embeddings. They fail even the first-order test of having a predecessor at zero. A counterexample satisfying stronger hypotheses would have to meet those hypotheses separately.

## Exercises with solutions

**Exercise 42.1 · The exact support.** For which pairs of natural numbers i and n does the point fresh n have a name at i? Give a formula for the unique representative there.

**Hint.** Compare coordinates in the integers before using natural subtraction.

**Solution.** The coordinate of fresh n is minus n. A value x at i must satisfy x minus i equal to minus n. Thus i must be at least n and x must be i minus n. Conversely transport zero from n to i whenever n ≤ i. Its value is i minus n, as required. Injectivity settles uniqueness.
-/

theorem freshSupport (i n : Nat) :
    (∃ x : steps.A i, steps.put i x = fresh n) ↔ n ≤ i := by
  constructor
  · rintro ⟨x, eq⟩
    have h := congrArg location.fold eq
    unfold fresh at h
    rw [coordinate, coordinate] at h
    omega
  · intro h
    exact ⟨steps.send h 0, steps.commute h 0⟩

theorem uniqueSupport (i n x : Nat) (h : steps.put i x = fresh n) :
    x = i - n := by
  obtain g := (freshSupport i n).mp ⟨x, h⟩
  have t := steps.faithful i (h.trans (steps.commute g 0).symm)
  change x = 0 + (i - n) at t
  omega

/-!
**Exercise 42.2 · Find the failed formula.** Write down a one-parameter formula witnessing the failure of elementarity for each successor shift. Is the map into the limit elementary either?

**Hint.** Use the predecessor test from Chapter 41 and start at the least element of a stage.

**Solution.** The formula asks whether there exists something below the parameter. At zero it is false. The shifted parameter is one, and zero is a witness. In the limit the next fresh zero witnesses the same failure for the image of zero. This locates a defect already present at every successor step.
-/

theorem successorDefect (i : Nat) :
    ¬ Elementary (order.R i) (order.R (i+1)) (steps.send (Nat.le_succ i)) := by
  intro h
  have e := h System.Diagram.hasBelow (fun _ => 0)
  change (∃ x : Nat, x < 0 + (i+1 - i)) ↔ (∃ x : Nat, x < 0) at e
  obtain ⟨x, hx⟩ := e.mp ⟨0, by omega⟩
  omega

theorem limitDefect (i : Nat) :
    ¬ Elementary (order.R i) order.edge (steps.put i) := by
  intro h
  have e := h System.Diagram.hasBelow (fun _ => 0)
  change (∃ p, order.edge p (fresh i)) ↔ (∃ x : Nat, x < 0) at e
  obtain ⟨x, hx⟩ := e.mp ⟨fresh (i+1), newBelow i⟩
  omega

end Shift

/-!
# 43. Putting a descent in one stage

## External well-foundedness

For a relation E on a set A we will use two tests. An **infinite descent** is a function s from the natural numbers to A with E(s(n+1),s(n)) at each n. An element is **accessible** if it can be built by the inductive rule admitting x once all its predecessors have been admitted. A relation is well founded in Lean when every element is accessible. Accessibility gives an induction principle even for points with infinitely many predecessors.

**Lemma 43.1.** In classical set theory with choice a relation on a set is well founded if and only if it has no infinite descent.

**Proof.** By induction on an accessible point x, rule out all descents starting with x. If a descent starts there, its tail starts with a predecessor, contradicting the induction hypothesis for that predecessor. Conversely, if x fails to be accessible, some predecessor fails too. Otherwise the inductive rule would admit x. On the subtype of inaccessible points choose one such predecessor for each point. Starting at the proposed x and iterating this choice produces an infinite descent.

The second direction uses a choice principle. Dependent choice suffices to construct the descending sequence. Our implementation uses the available classical choice function on a set of inputs. Here “inaccessible point” means only failure of accessibility for the particular relation, with no reference to an inaccessible cardinal.
-/

theorem accessibleStops {A : Type} {E : A → A → Prop} {x : A}
    (hx : Acc E x) :
    ∀ s : Nat → A, s 0 = x → (∀ n, E (s (n+1)) (s n)) → False := by
  induction hx with
  | intro x _ ih =>
    intro s eq steps
    have h : E (s 1) x := eq ▸ steps 0
    exact ih _ h (fun n => s (n+1)) rfl (fun n => steps (n+1))

theorem noChain {A : Type} {E : A → A → Prop}
    (wf : WellFounded E) : Measure.NoDescent E :=
  fun s h => accessibleStops (wf.apply (s 0)) s rfl h

theorem fromNoChain {A : Type} {E : A → A → Prop}
    (h : Measure.NoDescent E) : WellFounded E := by
  classical
  constructor
  intro x
  apply Classical.byContradiction
  intro bad
  let B := {y : A // ¬ Acc E y}
  have prior (b : B) : ∃ c : B, E c.val b.val := by
    apply Classical.byContradiction
    intro none
    apply b.property
    constructor
    intro y hy
    exact Classical.byContradiction (fun n => none ⟨⟨y, n⟩, hy⟩)
  let s : Nat → B := Nat.rec ⟨x, bad⟩ (fun _ b => (prior b).choose)
  exact h (fun n => (s n).val) (fun n => (prior (s n)).choose_spec)

/-!
## The countable bound argument

Call a directed preorder **countably directed** if every sequence of indices has an upper bound. This supplies one stage for an entire countable list of names. For the natural numbers with their usual order this condition fails. For the set of countable subsets of a fixed set it holds in ZFC, since a countable union of countable sets is countable.

**Theorem 43.2.** Suppose that the index preorder is countably directed and every stage relation is well founded. Then the limit relation is well founded.

**Proof.** Assume an infinite descent in the limit. For each term choose a name. More precisely, apply choice to pairs consisting of an index and a value at that index. This avoids trying to choose a value in a type whose index has not yet been determined. Bound all the indices by one k and transport every chosen value to k. Commutation shows these new values still name the given terms. By the edge test every consecutive pair descends in the relation at k. This contradicts well-foundedness there. Apply Lemma 43.1 to finish.

There is no elementarity assumption. Reflection of atomic edges is enough. Equally important, the proof is external to the stages. The upper bound must exist for sequences chosen in the surrounding universe.
-/

namespace System

variable (D : System I)

def CountablyDirected (_ : System I) : Prop := ∀ f : Nat → I, ∃ k, ∀ n, f n ≤ k

theorem countableNames (bound : D.CountablyDirected) (s : Nat → D.Limit) :
    ∃ k, ∃ a : Nat → D.A k, ∀ n, D.put k (a n) = s n := by
  have namesExist (n : Nat) : ∃ p : D.Name, D.put p.1 p.2 = s n := by
    obtain ⟨i, x, eq⟩ := D.hasName (s n)
    exact ⟨⟨i, x⟩, eq⟩
  obtain ⟨p, hp⟩ := Classical.skolem.mp namesExist
  obtain ⟨k, hk⟩ := bound (fun n => (p n).1)
  refine ⟨k, fun n => D.send (hk n) (p n).2, ?_⟩
  exact fun n => (D.commute (hk n) _).trans (hp n)

namespace Diagram

variable {D} (G : D.Diagram)

theorem boundedLimit (bound : D.CountablyDirected)
    (wf : ∀ i, WellFounded (G.R i)) : WellFounded G.edge := by
  apply fromNoChain
  intro s desc
  obtain ⟨k, a, ha⟩ := D.countableNames bound s
  apply noChain (wf k) a
  intro n
  apply (G.edgeAt k _ _).mp
  rw [ha, ha]
  exact desc n

/-!
## The cofinality distinction

Take the ordinals below a nonzero limit ordinal δ. A subset is cofinal if it meets or exceeds every index below δ. The cofinality of δ is the least cardinality of such a subset. Assume δ has uncountable cofinality. The range of any sequence is countable, so there is an index above all its values. This is precisely the hypothesis of Theorem 43.2. In contrast, at an ordinal of countable cofinality, a cofinal sequence would have to evade every bound. Given any proposed bound k, its successor still lies below δ and is reached or exceeded by the sequence.

To apply this observation to an iteration of models, take the cofinality in the universe where the descending sequence is being considered. A countable transitive model may contain an ordinal it calls uncountable. Outside the model, even that ordinal has only countably many elements. If it is a limit ordinal, an external enumeration of it is cofinal. An internal cofinality computation alone cannot supply our bound.

## Exercises with solutions

**Exercise 43.1 · A cofinal obstruction.** In a preorder in which each index k has some l with no comparison l ≤ k, prove that a cofinal sequence prevents countable directedness.

**Hint.** If k bounded the sequence, what would cofinality say about l?

**Solution.** Pick l failing to lie below k. Some term lies above l by cofinality. Every term lies below k by the proposed bound. Transitivity yields l ≤ k, a contradiction. This proof isolates the reason for excluding a final stage. A constant sequence at a top element is cofinal and bounded.
-/

theorem unboundedSequence (room : ∀ k : I, ∃ l, ¬ l ≤ k)
    (s : Nat → I) (cof : ∀ l, ∃ n, l ≤ s n) :
    ¬ D.CountablyDirected := by
  intro bound
  obtain ⟨k, hk⟩ := bound s
  obtain ⟨l, hl⟩ := room k
  obtain ⟨n, hn⟩ := cof l
  exact hl (D.trans hn (hk n))

/-!
**Exercise 43.2 · Only cofinally often.** Weaken the stage hypothesis in Theorem 43.2 to well-foundedness at cofinally many stages. Can even one earlier stage then have a descending chain?

**Hint.** Carry the proposed chain into a single later good stage.

**Solution.** For i choose a good stage j above it. If s descends at i, applying the transition to each term produces a descent at j by preservation of edges. This is impossible. Lemma 43.1 gives well-foundedness at i and Theorem 43.2 applies. The first part of this argument uses no countable bound because the original chain already lies at one stage.
-/

theorem earlierGood {i j : I} (h : i ≤ j) (wf : WellFounded (G.R j)) :
    WellFounded (G.R i) := by
  apply fromNoChain
  intro s desc
  exact noChain wf (fun n => D.send h (s n))
    (fun n => (G.transport h _ _).mpr (desc n))

theorem cofinalGood (bound : D.CountablyDirected)
    (good : ∀ i, ∃ j, i ≤ j ∧ WellFounded (G.R j)) :
    WellFounded G.edge := by
  apply G.boundedLimit bound
  intro i
  obtain ⟨j, h, wf⟩ := good i
  exact G.earlierGood h wf

end Diagram

end System

/-!
# 44. Two ways of controlling predecessors

## Pulling an induction through a map

Countable directedness constrains the index set. There is another route to well-foundedness that puts the demand on the maps. Suppose each point in the limit comes from a stage whose image is full below that point and all its predecessors. An infinite descent starting there cannot escape. In fact an accessibility proof at the stage will already suffice.

**Lemma 44.1.** Let f map a relation E on A to a relation F on B. Suppose that whenever b lies below f x there is a predecessor a of x with f a equal to b. Then f carries every accessible point to an accessible point.

**Proof.** Induct on accessibility of x. To prove accessibility of f x we must establish accessibility of an arbitrary predecessor b. Lift b to a predecessor a of x. Induction at a gives accessibility of f a, which is b. This proves the claim by the defining rule for accessibility. No assumption about images of nonedges is needed in this formulation.

A second version goes in the reverse direction. Suppose E-predecessors always map to F-predecessors and f x is accessible. To show x accessible, perform induction below f x for all its preimages simultaneously. Each predecessor a of x maps below f x and so its accessibility follows by induction at f a. This is the familiar reasoning behind a ranking function.
-/

theorem liftAccess {A B : Type} {E : A → A → Prop} {F : B → B → Prop}
    (f : A → B) (lift : ∀ x b, F b (f x) → ∃ a, E a x ∧ f a = b)
    {x : A} (hx : Acc E x) : Acc F (f x) := by
  induction hx with
  | intro x _ ih =>
    constructor
    intro b hb
    obtain ⟨a, h, rfl⟩ := lift x b hb
    exact ih a h

theorem pullAccess {A B : Type} {E : A → A → Prop} {F : B → B → Prop}
    (f : A → B) (moves : ∀ x y, E x y → F (f x) (f y))
    {b : B} (hb : Acc F b) : ∀ x, f x = b → Acc E x := by
  induction hb with
  | intro b _ ih =>
    intro x e
    constructor
    intro a h
    apply ih (f a) _ a rfl
    rw [← e]
    exact moves _ _ h

/-!
**Theorem 44.2 · Full transitions.** If every stage is well founded and every transition is full below its image, the limit is well founded.

**Proof.** Exercise 39.2 gives fullness for every canonical map. If b is below the image of x, write it as the image of a by fullness. Reflection says that a really is below x. This is exactly the lifting hypothesis of Lemma 44.1. Now give a point of the limit any name. The value in that name is accessible by stage well-foundedness. Its image is accessible by the lemma.

For example, the finite ordinals included into one another have limit the natural numbers. Every predecessor of a finite ordinal is already present when the ordinal first appears. At the other extreme, the shifts of Chapter 42 miss a predecessor of the image of zero at every step. Testing fullness at this one point detects the difficulty immediately.
-/

namespace System.Diagram

variable {D : System I} (G : D.Diagram)

theorem fullLimit
    (full : ∀ {i j : I} (h : i ≤ j),
      Worlds.Initial (G.R i) (G.R j) (D.send h))
    (wf : ∀ i, WellFounded (G.R i)) : WellFounded G.edge := by
  constructor
  intro p
  obtain ⟨i, x, rfl⟩ := D.hasName p
  apply liftAccess (D.put i) _ ((wf i).apply x)
  intro y b h
  obtain ⟨a, rfl⟩ := (G.limitInitial full i).below y b h
  exact ⟨a, (G.edgeAt i a y).mp h, rfl⟩

/-!
## One ranking for the whole diagram

The reverse form of Lemma 44.1 gives a different criterion. Assign a value in a common well-founded order to each object at each stage. Require the value to be unchanged by transitions, and require it to decrease strictly along predecessors within each stage.

**Theorem 44.3 · Coherent ranks.** The existence of such an assignment implies well-foundedness of the limit.

**Proof.** Unchanged values give a cocone. Fold it to a function on the limit. If p is below q, the definition of the edge gives a single stage witnessing that fact. At that stage the two rank values are in the required strict relation, and folding computes precisely those values. Thus the rank of p is below the rank of q. Pull back accessibility in the common order.

Using a separate well-founded order for each stage would leave the key question unanswered. In the shift example, the natural value x is a rank at a given stage but changes under the maps. The compatible value x minus i is a rank in the integers, which have an infinite descent. Each candidate meets just one part of the criterion.
-/

theorem rankLimit {B : Type} {F : B → B → Prop}
    (wf : WellFounded F) (U : D.Cocone B)
    (strict : ∀ i x y, G.R i x y → F (U.leg i x) (U.leg i y)) :
    WellFounded G.edge := by
  have moves (p q : D.Limit) (h : G.edge p q) :
      F (U.fold p) (U.fold q) := by
    obtain ⟨i, x, y, rfl, rfl, e⟩ := h
    exact strict i x y e
  constructor
  intro p
  exact pullAccess U.fold moves (wf.apply (U.fold p)) p rfl

/-!
## A local version

The fullness argument also works on a designated part of each stage. Suppose the distinguished points are closed under taking predecessors. If a transition out of the stage covers all predecessors of each distinguished image, the canonical map has the same property at distinguished points. Induction therefore certifies accessibility of their limit images, even if the remainder of the system is uncontrolled.

The application to critical points is worth anticipating. For an ordinal below the first ordinal moved by an elementary embedding between transitive models, all its elements are also fixed and are still exactly its predecessors in the target. A local argument can protect such an initial segment without establishing well-foundedness of the whole proposed limit.

## Exercises with solutions

**Exercise 44.1 · A protected region.** Fix i and let P be a predecessor-closed part of Aᵢ. Assume each transition out of i lifts all predecessors of the image of any point of P. Prove that every accessible x in P has accessible image in the limit.

**Hint.** Use induction on accessibility with membership in P as an implication. Test a limit predecessor at a common stage.

**Solution.** Given x in P, name a predecessor by (j,y). At k above i and j, lift the image of y to a predecessor a of x at i. Then a belongs to P. The induction hypothesis yields accessibility of the image of a. Its class coincides with that of y by the equality test at k. Thus all predecessors have the desired property.
-/

theorem safeRegion (i : I) (P : D.A i → Prop)
    (closed : ∀ x a, P x → G.R i a x → P a)
    (lift : ∀ {k} (h : i ≤ k) x, P x → ∀ b, G.R k b (D.send h x) →
      ∃ a, G.R i a x ∧ D.send h a = b)
    (x : D.A i) (hx : Acc (G.R i) x) : P x → Acc G.edge (D.put i x) := by
  induction hx with
  | intro x _ ih =>
    intro px
    constructor
    intro p e
    obtain ⟨j, y, rfl⟩ := D.hasName p
    obtain ⟨k, f, g⟩ := D.meetAbove i j
    have h := (G.edgeBetween g f y x).mp e
    obtain ⟨a, ax, eq⟩ := lift f x px _ h
    rw [← (D.compareAt f g a y).mpr eq]
    exact ih a ax (closed x a px ax)

/-!
**Exercise 44.2 · Is a rank necessary?** Allow an arbitrary well-founded relation as the common ranking relation. Show that existence of a coherent rank is then equivalent to well-foundedness of the limit.

**Hint.** A well-founded limit supplies its own candidate for the ranking relation.

**Solution.** Use the limit as the common target and its edge relation as the order of descent. The canonical maps commute and carry stage edges to limit edges. They form a coherent rank. Conversely apply Theorem 44.3. To require ordinal values specifically, one would additionally construct ordinal ranks by well-founded recursion, taking at each point the supremum of the successors of the predecessor ranks.
-/

theorem rankCharacterization : WellFounded G.edge ↔
    ∃ B : Type, ∃ F : B → B → Prop, ∃ U : D.Cocone B,
      WellFounded F ∧ ∀ i x y, G.R i x y → F (U.leg i x) (U.leg i y) := by
  constructor
  · intro wf
    let U : D.Cocone D.Limit := {
      leg := D.put
      agrees := fun h x => D.commute h x }
    exact ⟨D.Limit, G.edge, U, wf, fun i x y => (G.edgeAt i x y).mpr⟩
  · rintro ⟨_, _, U, wf, h⟩
    exact G.rankLimit wf U h

end System.Diagram

/-!
# 45. Following a critical sequence

## Which object reaches the supremum?

Assume a sequence of elementary embeddings between transitive models of set theory. The critical point of a nontrivial map on the ordinals, when it exists, is the least ordinal moved. Suppose the map from n to n plus one has critical point κₙ and sends it to κ at stage n plus one. Here and below that last phrase means the next critical point κₙ₊₁. Since the embedding preserves ordinal comparison and fixes all smaller ordinals, it must move κₙ upward. Indeed every smaller ordinal belongs to the image, and equality is ruled out by movement.

Let λ be the supremum of the critical points. Each κₙ is strictly below λ, since a later term exceeds it. Every α below λ is strictly below some κₙ, since otherwise α would bound the sequence. To simplify notation assume every stage contains all ordinals below λ. This is automatic for transitive proper class models containing all ordinals. Our formal argument treats the relevant segment as a set of labels with a strict order and records its representation in each stage explicitly.

There are now two instructions to keep distinct. Follow κ₀ along the transitions. At stage n its image is κₙ, so all these names give one point c. Or take a fixed α below λ, wait until κₙ exceeds it, and use α at that stage. All later maps leave that value unchanged. Call the resulting class b(α). In particular b(κ₀) uses a later copy of the ordinal κ₀ and will be strictly below c.

## The data behind the calculation

The record below gives exactly what we use. The labels compare correctly at each stage. Each stage contains all predecessors of its marked ordinal in the displayed list of labels. Marked ordinals move together. A label strictly below a marked ordinal is unchanged under later maps. For actual ordinals these last two conditions follow by finite composition. To see the second, a label below κₙ remains below every later critical point, so each successive embedding fixes it.

The assumptions require no collapse of the entire limit. They will certify the order type of a particular predecessor set, even if other parts of the limit are in doubt.
-/

structure Trace {D : System Nat} (G : D.Diagram) (O : Type) [LT O] where
  crit : Nat → O
  rising : ∀ {n m}, n < m → crit n < crit m
  reaches : ∀ a, ∃ n, a < crit n
  trans : ∀ {a b c : O}, a < b → b < c → a < c
  label : ∀ n, O → D.A n
  distinct : ∀ n, Function.Injective (label n)
  correct : ∀ n a b, G.R n (label n a) (label n b) ↔ a < b
  below : ∀ n x, G.R n x (label n (crit n)) → ∃ a, label n a = x
  moves : ∀ {n m} (h : n ≤ m),
    D.send h (label n (crit n)) = label m (crit m)
  fixed : ∀ {n m} (h : n ≤ m) a, a < crit n →
    D.send h (label n a) = label m a

namespace Trace

variable {D : System Nat} {G : D.Diagram} {O : Type} [LT O]
variable (T : Trace G O)

def marked := D.put 0 (T.label 0 (T.crit 0))

theorem markedAt (n : Nat) :
    D.put n (T.label n (T.crit n)) = T.marked := by
  rw [← T.moves (Nat.zero_le n)]
  exact D.commute _ _

noncomputable def late (a : O) := (T.reaches a).choose

noncomputable def settled (a : O) :=
  D.put (T.late a) (T.label (T.late a) a)

theorem settledAt (a : O) (n : Nat) (h : a < T.crit n) :
    D.put n (T.label n a) = T.settled a := by
  obtain ⟨k, f, g⟩ := D.meetAbove n (T.late a)
  apply (D.compareAt f g _ _).mpr
  rw [T.fixed f a h, T.fixed g a (T.reaches a).choose_spec]

/-!
**Theorem 45.1 · The critical cut.** The function b is an order isomorphism of the labels onto the predecessors of c.

**Proof.** For any two labels choose stages late enough for each and take a common upper bound. The fixed-value rule ensures that their representatives there are exactly the displayed labels. Thus equality of classes implies equality of labels, and the edge test agrees with their original order. For any one label use a stage at which it lies below the marked ordinal. The edge test gives b(α) below c.

Conversely, suppose p lies below c and give p a name (n,x). The marked point c can also be named at n. By reflection of edges, x is a predecessor of the marked ordinal there. By the list of predecessors, x is the label for some α, and the order test gives α below κₙ. This is already a late enough stage, so p equals b(α). The argument proves surjectivity onto the predecessor set with no assumption that other points of the limit are accessible.
-/

theorem settledInj : Function.Injective T.settled := by
  intro a b eq
  obtain ⟨k, f, g⟩ := D.meetAbove (T.late a) (T.late b)
  have e := (D.compareAt f g _ _).mp eq
  rw [T.fixed f a (T.reaches a).choose_spec,
    T.fixed g b (T.reaches b).choose_spec] at e
  exact T.distinct k e

theorem settledOrder (a b : O) :
    G.edge (T.settled a) (T.settled b) ↔ a < b := by
  obtain ⟨k, f, g⟩ := D.meetAbove (T.late a) (T.late b)
  unfold settled
  rw [G.edgeBetween f g, T.fixed f a (T.reaches a).choose_spec,
    T.fixed g b (T.reaches b).choose_spec, T.correct]

theorem exactCut (p : D.Limit) :
    G.edge p T.marked ↔ ∃ a, T.settled a = p := by
  constructor
  · intro h
    obtain ⟨n, x, rfl⟩ := D.hasName p
    rw [← T.markedAt n, G.edgeAt] at h
    obtain ⟨a, rfl⟩ := T.below n x h
    exact ⟨a, (T.settledAt a n ((T.correct n _ _).mp h)).symm⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨n, h⟩ := T.reaches a
    rw [← T.settledAt a n h, ← T.markedAt n, G.edgeAt, T.correct]
    exact h

/-!
## Interpreting the cut after collapse

Suppose we also know that the direct limit is well founded and extensional. By the collapse of Chapter 10, its membership structure can be read as a transitive set. The members of the collapsed c are exactly the collapsed values b(α), in the membership order of the ordinals below λ. To conclude that c collapses to λ itself we need to exclude additional elements inside those values.

For membership in transitive stages the edge relation has the required local property. If q lies below p and p lies below c, put all three points at one stage, using its marked ordinal as the representative of c. Since an ordinal is transitive, q then lies below c. The same holds in the limit by the edge test. Every predecessor of b(α) thus belongs to the cut and, by Theorem 45.1, is exactly some b(β) for β below α. Induction on α now identifies the collapsed b(α) with α, since its members are precisely the smaller ordinals. The collapse equation gives the collapsed c as λ.

## Exercises with solutions

**Exercise 45.1 · Old and new copies.** Show that b(κₙ) is below c and that the sequence of these settled points is strictly increasing. At which stage can one use κₙ itself as a settled name?

**Hint.** The successor stage is already late enough.

**Solution.** Since κₙ is strictly below κₙ₊₁, the name at stage n plus one has settled value b(κₙ). The exact cut theorem puts this value below c, while the marked name at n gives c itself. Comparison of any two settled values is precisely comparison of their labels, so strict increase follows.
-/

theorem successorCopy (n : Nat) :
    D.put (n+1) (T.label (n+1) (T.crit n)) = T.settled (T.crit n) ∧
      G.edge (T.settled (T.crit n)) T.marked :=
  ⟨T.settledAt _ _ (T.rising (Nat.lt_succ_self n)),
    (T.exactCut _).mpr ⟨_, rfl⟩⟩

theorem copiesIncrease {n m : Nat} (h : n < m) :
    G.edge (T.settled (T.crit n)) (T.settled (T.crit m)) :=
  (T.settledOrder _ _).mpr (T.rising h)

/-!
**Exercise 45.2 · Inside the cut.** Assume the predecessors of c are closed under predecessors. Prove the precise formula for the predecessors of b(α). If the label order is well founded, deduce accessibility of c.

**Hint.** Recover the label of a proposed predecessor before comparing labels.

**Solution.** Any predecessor q of b(α) lies below c by closure, hence equals b(β) by the exact cut theorem. The order test gives β below α. Conversely any such β gives a predecessor. This is the lifting condition of Lemma 44.1, so every b(α) is accessible. These are all predecessors of c. The defining rule proves accessibility of c.
-/

theorem insideCut
    (closed : ∀ x y, G.edge x y → G.edge y T.marked → G.edge x T.marked)
    (a : O) (q : D.Limit) :
    G.edge q (T.settled a) ↔ ∃ b, b < a ∧ T.settled b = q := by
  constructor
  · intro h
    have t := closed _ _ h ((T.exactCut _).mpr ⟨a, rfl⟩)
    obtain ⟨b, rfl⟩ := (T.exactCut q).mp t
    exact ⟨b, (T.settledOrder b a).mp h, rfl⟩
  · rintro ⟨b, h, rfl⟩
    exact (T.settledOrder b a).mpr h

theorem markedAccess
    (closed : ∀ x y, G.edge x y → G.edge y T.marked → G.edge x T.marked)
    (wf : WellFounded ((· < ·) : O → O → Prop)) : Acc G.edge T.marked := by
  constructor
  intro p hp
  obtain ⟨a, rfl⟩ := (T.exactCut _).mp hp
  exact liftAccess T.settled (fun x b => (T.insideCut closed x b).mp)
    (wf.apply a)

end Trace

/-!
# 46. Assembling successor maps

## From a recipe to a diagram

So far we have taken all the transition maps as given. An iteration usually comes with much less data. One knows how to move from stage n to stage n plus one. All longer transitions are composites. We now construct the entire directed system from this recipe and derive a criterion for seeing a descent without first computing its limit.

A **ladder** here consists of sets Aₙ, relations Eₙ and maps sₙ into the next stage that are injective and preserve and reflect the relation. The sets may change type at every step. For example A₀ could be a set X, A₁ an ultrapower of X and A₂ an ultrapower of that quotient. A simple iteration of one endofunction would miss the change of type.
-/

structure Ladder where
  A : Nat → Type
  R : ∀ n, A n → A n → Prop
  next : ∀ n, A n → A (n+1)
  inj : ∀ n, Function.Injective (next n)
  rel : ∀ n x y, R (n+1) (next n x) (next n y) ↔ R n x y

namespace Ladder

variable (L : Ladder) {i j k : Nat}

/-!
## The last step first

Fix a starting stage i and an object x. Define its value at j for every j at least i by recursion on j. If i equals j, return x, interpreted at stage j using the equality of indices. Otherwise j must be a successor, say k plus one, and i ≤ k. Compute the value at k recursively and apply sₖ. In the zero case the inequality forces i equal to zero.

This is dependent recursion. The result type is Aⱼ and changes as j varies. The triangular symbol in the code uses an equality to move a term of type Aᵢ into the equal type Aⱼ. Such bookkeeping disappears in the two rules we prove next. A value at its own starting stage is unchanged. A value one step past any reached stage is obtained by taking that last step.
-/

def arrive (i : Nat) (x : L.A i) : ∀ j, i ≤ j → L.A j
  | 0, h => (show i = 0 by omega) ▸ x
  | j+1, h =>
    if e : i = j+1 then e ▸ x
    else L.next j (arrive i x j (by omega))

def move (h : i ≤ j) (x : L.A i) : L.A j := L.arrive i x j h

theorem start (h : i ≤ i) (x : L.A i) : L.move h x = x := by
  cases i with
  | zero => rfl
  | succ i => simp [move, arrive]

theorem last (h : i ≤ j) (x : L.A i) :
    L.move (Nat.le.step h) x = L.next j (L.move h x) := by
  have diff : i ≠ j + 1 := by omega
  simp only [move, arrive, dite_eq_right diff]

theorem one (i : Nat) (x : L.A i) :
    L.move (Nat.le_succ i) x = L.next i x := by
  rw [L.last (Nat.le_refl i), L.start]

/-!
**Proposition 46.1 · Splitting a journey.** For i ≤ j ≤ k, moving from i to j and then from j to k is the same as moving from i to k. All such moves are injective and preserve and reflect the stage relations.

**Proof.** Induct on the proof that j ≤ k. At equality the second journey does nothing. Extending the journey by a final step applies the same successor map to both sides of the induction hypothesis. This proves composition. For injectivity induct instead on i ≤ j. At equality use the identity. At a successor cancel the last map by its injectivity and use the induction hypothesis. The relation test follows by replacing cancellation with the equivalence for the last map.

Induction on a proof of inequality here expresses ordinary induction starting at a chosen lower bound. Its first case is equality at that bound, its step extends the upper endpoint by one. Unlike the recursion defining the value, these three inductions produce propositions.
-/

theorem splitMove (h : i ≤ j) (g : j ≤ k) (x : L.A i) :
    L.move g (L.move h x) = L.move (Nat.le_trans h g) x := by
  induction g with
  | refl => exact L.start _ _
  | @step m t ih =>
    rw [L.last t, L.last (Nat.le_trans h t), ih]

theorem moveInj (h : i ≤ j) : Function.Injective (L.move h) := by
  induction h with
  | refl =>
    intro x y e
    rwa [L.start, L.start] at e
  | @step m t ih =>
    intro x y e
    rw [L.last t, L.last t] at e
    exact ih (L.inj m e)

theorem moveRel (h : i ≤ j) (x y : L.A i) :
    L.R j (L.move h x) (L.move h y) ↔ L.R i x y := by
  induction h with
  | refl => rw [L.start, L.start]
  | @step m t ih => rw [L.last t, L.last t, L.rel, ih]

def system : System Nat where
  inhabited := ⟨0⟩
  refl := Nat.le_refl
  trans := Nat.le_trans
  meetAbove i j := ⟨i+j, by omega, by omega⟩
  A := L.A
  send := L.move
  stay := L.start
  chain := L.splitMove
  inj := L.moveInj

def graph : L.system.Diagram where
  R := L.R
  transport := L.moveRel

/-!
## Recognizing a descent from its local steps

Suppose aₙ belongs to stage n plus one. In order that these names descend in the limit it suffices that aₙ₊₁ lie below the image of aₙ at stage n plus two. Indeed, transport each pair to the later stage and apply the edge test. The criterion compares two different instructions, taking the next chosen object and taking the next image of the previous object. Confusing them would replace strict descent by equality.

This is how we found the fresh zeros in Chapter 42. A more surprising example will use actual ultrapowers. We first verify that if each successor map is elementary, all the transition maps and hence the canonical maps are elementary as well.
-/

theorem stepEdge (n : Nat) (x : L.A n) (y : L.A (n+1)) :
    L.graph.edge (L.system.put (n+1) y) (L.system.put n x) ↔
      L.R (n+1) y (L.next n x) := by
  have e := L.graph.edgeAt (n+1) y (L.system.send (Nat.le_succ n) x)
  rw [L.system.commute (Nat.le_succ n) x] at e
  change _ ↔ L.R (n+1) y (L.move (Nat.le_succ n) x) at e
  rwa [L.one] at e

/-!
## Exercises with solutions

**Exercise 46.1 · All finite composites.** Prove elementarity of every move from elementarity of the successor maps. Obtain elementarity of each canonical map into the limit.

**Hint.** For an assignment a use function extensionality to identify the tuple at the last step.

**Solution.** At equality the transported tuple is the original one. At a successor write the new image tuple as the pointwise image of the previously transported tuple. Elementarity of the final step reduces its truth test to the previous one, and induction finishes the argument. Theorem 41.1 now applies directly.
-/

def GoodSteps : Prop :=
  ∀ n, Elementary (L.R n) (L.R (n+1)) (L.next n)

theorem allMoves (good : L.GoodSteps) : L.graph.AllElementary := by
  intro i j h n p a
  change p.holds (L.R j) (fun t => L.move h (a t)) ↔ p.holds (L.R i) a
  induction h with
  | refl =>
    have e : (fun u => L.move (Nat.le_refl i) (a u)) = a :=
      funext (fun _ => L.start _ _)
    rw [e]
  | @step m t ih =>
    have e : (fun u => L.move (Nat.le.step t) (a u)) =
        (fun u => L.next m (L.move t (a u))) :=
      funext (fun _ => L.last _ _)
    rw [e]
    exact (good m p (fun u => L.move t (a u))).trans ih

theorem allLegs (good : L.GoodSteps) (i : Nat) :
    Elementary (L.R i) L.graph.edge (L.system.put i) :=
  L.graph.intoLimit (L.allMoves good) i

/-!
**Exercise 46.2 · A local certificate.** Suppose a sequence of objects as above satisfies the indicated successor comparisons. Prove that there can be no coherent ranking of this diagram in a well-founded relation.

**Hint.** First derive failure of well-foundedness from the sequence itself.

**Solution.** Name the nth term of a limit sequence by aₙ at stage n plus one. Its consecutive pairs descend by the local edge test. Lemma 43.1 rules out well-foundedness. Any coherent ranking would give well-foundedness by Theorem 44.3, which is a contradiction.
-/

theorem badLimit (a : ∀ n, L.A (n+1))
    (h : ∀ n, L.R (n+2) (a (n+1)) (L.next (n+1) (a n))) :
    ¬ WellFounded L.graph.edge := by
  intro wf
  exact noChain wf (fun n => L.system.put (n+1) (a n))
    (fun n => (L.stepEdge (n+1) _ _).mpr (h n))

theorem noRanking (a : ∀ n, L.A (n+1))
    (h : ∀ n, L.R (n+2) (a (n+1)) (L.next (n+1) (a n)))
    {B : Type} {F : B → B → Prop} (wf : WellFounded F)
    (U : L.system.Cocone B) :
    ¬ ∀ i x y, L.R i x y → F (U.leg i x) (U.leg i y) :=
  fun ranks => L.badLimit a h (L.graph.rankLimit wf U ranks)

end Ladder

/-!
# 47. Reusing one external ultrafilter

## Which functions are allowed?

A temptation in building an iteration is to repeat the very same ultrapower construction forever. Fix one ultrafilter U on a set J in the ambient universe. At every step use all functions with domain J in that universe and codomain the preceding stage. Carry the old elements forward by the diagonal maps of Chapter 5. We will call this the **external construction**. It is a legitimate diagram of structures, and it is particularly instructive to work out exactly what it does.

At stage zero take J itself with a relation r. At stage n plus one take the U-ultrapower of the entire structure at n. Denote the underlying sets by Xₙ and the relations by Rₙ. Write dₙ for the diagonal embedding at stage n. At stage one a representative has ordinary values in J. At stage two its values are equivalence classes of functions into J. Choosing representatives for those values would make a table as in Chapter 18. The nested quotients below let us reason without choosing such a table.
-/

namespace External

variable {J : Type} (U : Measure J) (r : J → J → Prop)

def domain : Nat → Type
  | 0 => J
  | n+1 => U.Power (domain n)

def relation : ∀ n, domain U n → domain U n → Prop
  | 0 => r
  | n+1 => U.liftRel (relation n)

def tower : Ladder where
  A := domain U
  R := relation U r
  next _ := U.diag
  inj _ := U.diagInjective
  rel n := U.diagRelation (relation U r n)

/-!
## Tracking the ground elements

Let tₙ map a ground element i to its image after n steps. Thus t₀ is the identity and tₙ₊₁(i) is the constant class at tₙ(i). The embedding property of the diagonal gives the following comparison at every finite stage.
-/

def track : ∀ n, J → domain U n
  | 0 => id
  | n+1 => fun i => U.diag (track n i)

theorem groundComparison (n : Nat) (i j : J) :
    relation U r n (track U n i) (track U n j) ↔ r i j := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih => exact (U.diagRelation (relation U r n) _ _).trans ih

/-!
In words, Rₙ compares tₙ(i) to tₙ(j) exactly as r compares i to j. This follows by induction, stripping off one diagonal comparison in the successor case. Similarly the tracks are injective. They also agree with the composite moves constructed in Chapter 46. These identities are useful when we change from a stagewise computation to a statement about the limit.
-/

theorem trackInj (n : Nat) : Function.Injective (track U n) := by
  induction n with
  | zero => exact fun _ _ e => e
  | succ n ih =>
    intro i j e
    exact ih (U.diagInjective e)

theorem tracksMove (n : Nat) (i : J) :
    (tower U r).move (Nat.zero_le n) i = track U n i := by
  induction n with
  | zero => exact (tower U r).start _ _
  | succ n ih =>
    exact ((tower U r).last (Nat.zero_le n) i).trans
      (congrArg ((tower U r).next n) ih)

/-!
**Proposition 47.1.** Every transition map is elementary. If U is countably complete and r well founded, then every finite stage is well founded.

**Proof.** The underlying set J is nonempty. Otherwise the full set would be empty, contradicting the ultrafilter laws. Choose a point d in it. Its track tₙ(d) provides a default element at stage n, so Corollary 8.3 shows that dₙ is elementary. Exercise 46.1 gives the assertion about all finite composites. For well-foundedness begin at r. At each step apply the countable intersection argument of Chapter 7 to transfer absence of infinite descent through the ultrapower. Lemma 43.1 gives well-foundedness at the next stage.

The two arguments use different hypotheses. Countable completeness is needed to find a single coordinate witnessing all the comparisons of a proposed infinite descent. An individual first-order formula uses only the ordinary ultrafilter argument.
-/

theorem existsIndex (U : Measure J) : Nonempty J := by
  apply Classical.byContradiction
  intro empty
  exact (U.neg (fun _ => True)).mp
    (U.up (fun i _ => False.elim (empty ⟨i⟩)) U.full) U.full

theorem elementarySteps : (tower U r).GoodSteps := by
  obtain ⟨d⟩ := existsIndex U
  intro n arity p a
  exact U.elementary (relation U r n) (track U n d) p a

theorem elementaryMaps : (tower U r).graph.AllElementary :=
  (tower U r).allMoves (elementarySteps U r)

theorem finiteWellFounded (closed : U.ClosedUnder Nat)
    (ground : WellFounded r) (n : Nat) :
    WellFounded (relation U r n) := by
  induction n with
  | zero => exact ground
  | succ n ih => exact fromNoChain (U.descentTransfer closed (noChain ih))

/-!
## An element obtained by varying the coordinate

Fix n. Besides the constant classes, stage n plus one has a distinguished class aₙ. Its value at i is tₙ(i). For n equal to zero this is the familiar identity class. For n equal to one its value at i is the constant class at i. Although each of those inner classes is constant, the outer function varies from one coordinate to another.

Suppose every strict upper tail is U-large. In symbols, for each i the set of j with r(i,j) is large. Then aₙ lies above every tₙ₊₁(i). Indeed the coordinate test for the comparison is precisely Rₙ(tₙ(i),tₙ(j)) as j varies. By the track calculation this test holds on the upper tail of i. In particular, when r is irreflexive, aₙ cannot be in the range of the ground track into stage n plus one.

When J is an infinite cardinal regarded as a set of ordinals, upper tails are large for any uniform ultrafilter on it, meaning one in which all large sets have full cardinality. Each complement of a strict upper tail is a bounded initial segment of smaller cardinality and therefore cannot be large. The proof below only uses the explicit tail hypothesis.
-/

def seed (n : Nat) : domain U (n+1) := U.pack (track U n)

theorem aboveTracks (tails : U.Tails r) (n : Nat) (i : J) :
    relation U r (n+1) (track U (n+1) i) (seed U n) := by
  apply (U.relationTest (relation U r n) (fun _ => track U n i)
    (track U n)).mpr
  exact U.up (fun j h => (groundComparison U r n i j).mpr h) (tails i)

/-!
## Exercises with solutions

**Exercise 47.1 · A fresh point.** Assume that r is irreflexive and all upper tails are large. Can aₙ be in the range of the last diagonal map, even at a stage where the ground track is far from onto?

**Hint.** Equality to a constant would force tₙ to be constant on a large set. Use injectivity of the track.

**Solution.** If aₙ were the constant class at x, the set of i with tₙ(i) equal to x would be large. Pick such an i. Intersect this set with the upper tail of i. A member j of the intersection would have tₙ(j) equal to tₙ(i), hence j equal to i. The upper-tail condition would then give r(i,i), impossible. Thus the new class is outside even the last diagonal image.
-/

theorem chooseLarge {P : J → Prop} (h : U.large P) : ∃ i, P i := by
  apply Classical.byContradiction
  intro empty
  exact (U.neg P).mp (U.up (fun i _ hi => empty ⟨i, hi⟩) U.full) h

theorem freshSeed (tails : U.Tails r) (irr : ∀ i, ¬ r i i)
    (n : Nat) (x : domain U n) : seed U n ≠ U.diag x := by
  intro eq
  have h := (U.samePoint (track U n) (fun _ => x)).mp eq
  obtain ⟨i, hi⟩ := chooseLarge U h
  obtain ⟨j, hj, lt⟩ := chooseLarge U (U.meet h (tails i))
  have e := trackInj U n (hj.trans hi.symm)
  exact irr i (e ▸ lt)

/-!
**Exercise 47.2 · The principal control.** If U is principal at d, identify the seed at every stage. Explain why the tail hypothesis for an irreflexive relation is then impossible.

**Hint.** Two functions agree on a large set exactly when they agree at d.

**Solution.** The seed represented by tₙ agrees at d with the constant function of value tₙ(d). Its class is tₙ₊₁(d). The upper tail of d would have to contain d, contradicting irreflexivity. In this control case the seed cannot produce a new point at any stage.
-/

theorem principalSeed (d : J) (n : Nat) :
    seed (Measure.atPoint d) n = track (Measure.atPoint d) (n+1) d :=
  ((Measure.atPoint d).samePoint (track (Measure.atPoint d) n)
    (fun _ => track (Measure.atPoint d) n d)).mpr rfl

theorem principalTails (d : J) (irr : ∀ i, ¬ r i i) :
    ¬ (Measure.atPoint d).Tails r := fun tails => irr d (tails d)

/-!
# 48. A failure of iterability at the first limit

## A calculation with two seeds

At the first stage of the external construction, the identity class a₀ lies above the constant image of every i in J. At the second stage consider two functions with values in the first ultrapower. One is the constant function with value a₀. It represents the image of the previous seed. The other takes i to the first constant image of i. It represents the new seed a₁.

Compare them at a single coordinate i. We just observed that the first constant image of i is below a₀. So the second function is below the first at every coordinate. The ultrapower comparison gives a₁ strictly below the diagonal image of a₀. The striking point is that we have used the full set of coordinates for the outer comparison. Better completeness of the ultrafilter cannot change this calculation.

**Theorem 48.1 · External repetition.** Suppose U contains every strict upper tail for r. Then the limit of the external construction has an infinite descending sequence. If U is also countably complete and r well founded, every finite stage is well founded, every transition is elementary, every canonical map into the limit is elementary, and the limit is ill founded.

**Proof.** At stage n plus two, the new seed has representative sending i to tₙ₊₁(i). The diagonal image of the old seed has constant representative aₙ. The comparison between their values holds for every i by Chapter 47. Taking classes gives the required comparison at this stage. Exercise 46.2 puts all these comparisons together. Proposition 47.1 gives the stage assertions and Theorem 41.1 gives the assertion about the canonical maps.

This is a conditional theorem. One example of data meeting its hypotheses is a measurable cardinal with a witnessing measure and the ordinal order. We have proved the implication from those data. We have made no argument establishing the existence of a measurable cardinal.
-/

theorem seedDrops (tails : U.Tails r) (n : Nat) :
    relation U r (n+2) (seed U (n+1)) (U.diag (seed U n)) := by
  apply (U.relationTest (relation U r (n+1)) (track U (n+1))
    (fun _ => seed U n)).mpr
  exact U.up (fun i _ => aboveTracks U r tails n i) U.full

def sequence (n : Nat) : (tower U r).system.Limit :=
  (tower U r).system.put (n+1) (seed U n)

theorem sequenceDrops (tails : U.Tails r) (n : Nat) :
    (tower U r).graph.edge (sequence U r (n+1)) (sequence U r n) :=
  ((tower U r).stepEdge (n+1) (seed U n) (seed U (n+1))).mpr
    (seedDrops U r tails n)

theorem illFounded (tails : U.Tails r) :
    ¬ WellFounded (tower U r).graph.edge :=
  (tower U r).badLimit (seed U) (seedDrops U r tails)

theorem externalRepetition (tails : U.Tails r) (closed : U.ClosedUnder Nat)
    (ground : WellFounded r) :
    (∀ n, WellFounded (relation U r n)) ∧
    (tower U r).graph.AllElementary ∧
    (∀ n, Elementary (relation U r n) (tower U r).graph.edge
      ((tower U r).system.put n)) ∧
    ¬ WellFounded (tower U r).graph.edge :=
  ⟨finiteWellFounded U r closed ground, elementaryMaps U r,
    (tower U r).allLegs (elementarySteps U r), illFounded U r tails⟩

/-!
## Why a model with a measure is different

Suppose a transitive model M contains a normal measure U on a cardinal κ. Form an ultrapower using functions belonging to M, and assume it is well founded. After collapse write j for the resulting embedding into N. If our instruction is to iterate the measure appearing in the model, the next measure is j(U) in N, on j(κ). At the next step the functions available are those of N on this new domain. The old external construction used U again, on precisely the original domain, and allowed all external functions into N.

Look back at the two seeds. In the external calculation every coordinate i was below κ. In the new domain j(κ), the old ordinal κ is already a point of the domain. Most crucially, the tail above κ is large for the new measure, provided N sees the usual tail property. Thus the new identity function is above the constant κ on a large set. When the first seed collapses to κ by normality, the comparison of the new identity seed with the image of the old seed now goes in the other direction.

The precise elementary calculation is worth isolating. For any measure W on an ordered domain K, the diagonal image of a lies below the identity class exactly when the upper tail of a is W-large. If the order is asymmetric, that same tail rules out the reverse comparison. No model-theoretic assumption is involved in this calculation. Applying it inside a model requires that its constants, identity function and relevant sets belong to that model.
-/

end External

theorem seedDirection {K : Type} (W : Measure K) (s : K → K → Prop)
    (a : K) : W.liftRel s (W.diag a) (W.pack id) ↔ W.large (s a) :=
  W.relationTest s (fun _ => a) id

theorem cannotDrop {K : Type} (W : Measure K) (s : K → K → Prop)
    (asym : ∀ a b, s a b → ¬ s b a) (a : K) (tail : W.large (s a)) :
    ¬ W.liftRel s (W.pack id) (W.diag a) := by
  intro h
  have e := (W.relationTest s id (fun _ => a)).mp h
  obtain ⟨b, ab, ba⟩ := External.chooseLarge W (W.meet tail e)
  exact asym _ _ ab ba

/-!
## What an iterability assertion must specify

In a linear iteration one specifies an initial model, a rule for the measure or other data at a successor stage, and a direct limit at a limit stage. If a transitive model is required at each step, one must prove that the proposed ultrapowers and limits are well founded and extensional before collapsing them. An assertion of iterability through a given length says that the indicated process can be carried through that length with the required well-foundedness. State whether the length itself is included.

When several choices of measure are allowed, different runs can produce different diagrams. Some comparison arguments also allow trees of models. Along a branch the predecessors are linearly ordered and compatible maps can give the diagram considered here. Distinct incomparable nodes of the tree need not have a common extension on that tree. At a limit the selection of a cofinal branch with well-founded direct limit becomes an additional problem. A strategy prescribes choices from the preceding play under specified rules. Merely knowing that some branch works separately for each completed tree does not describe a strategy whose earlier choices have already constrained the play.

For these reasons a proof of iterability has to say which diagrams are legal, which moves each side controls, what becomes of the embeddings at a limit and how well-foundedness is certified. Theorem 43.2 handles branches with an externally countably directed index order. Theorem 44.3 can handle a branch copied coherently into a known well-founded target. Neither provides such a target or selects a branch in general. The construction in Theorem 48.1 shows why checking finite stages alone cannot take their place.

## Exercises with solutions

**Exercise 48.1 · A cut above the ground.** Show that every term of the bad descending sequence lies above every point from the ground stage. Where is the failure of well-foundedness located?

**Hint.** Represent the ground point at the same stage as the seed.

**Solution.** At stage n plus one the ground point i is represented by tₙ₊₁(i). The seed lies above this track by the large-tail hypothesis. Applying the edge test gives the comparison in the limit. Thus the descent lies entirely among points above the whole ground copy. Even complete information about the order of the ground copy misses this descending sequence.
-/

namespace External

variable {J : Type} (U : Measure J) (r : J → J → Prop)

theorem groundAt (i : J) (n : Nat) :
    (tower U r).system.put n (track U n i) =
      (tower U r).system.put 0 i := by
  have h := (tower U r).system.commute (Nat.zero_le n) i
  exact (congrArg ((tower U r).system.put n)
    (tracksMove U r n i).symm).trans h

theorem aboveGround (tails : U.Tails r) (i : J) (n : Nat) :
    (tower U r).graph.edge ((tower U r).system.put 0 i) (sequence U r n) := by
  have h := ((tower U r).graph.edgeAt (n+1) (track U (n+1) i)
    (seed U n)).mpr (aboveTracks U r tails n i)
  exact (congrArg (fun x => (tower U r).graph.edge x (sequence U r n))
    (groundAt U r i (n+1))) ▸ h

/-!
**Exercise 48.2 · A failed comparison.** A proposed proof of well-foundedness maps each finite stage into a common well-founded structure, preserving edges. Show that these maps cannot commute with all successor steps. Do they need to be injective for the argument?

**Hint.** Compare the values assigned directly to consecutive seeds.

**Solution.** Suppose the maps commute. Apply the map at stage n plus two to the strict comparison of the two seeds there. The value at the image of the old seed is its previous value by commutation. Thus the successive values of the seeds descend in the common target, contradicting its well-foundedness. Edge preservation suffices. No use was made of injectivity, reflection or elementary equivalence.
-/

theorem failedComparison (tails : U.Tails r) {B : Type}
    {F : B → B → Prop} (wf : WellFounded F)
    (v : ∀ n, domain U n → B)
    (keep : ∀ n x y, relation U r n x y → F (v n x) (v n y)) :
    ¬ ∀ n x, v (n+1) (U.diag x) = v n x := by
  intro commutes
  apply noChain wf (fun n => v (n+1) (seed U n))
  intro n
  have h := keep (n+2) _ _ (seedDrops U r tails n)
  rw [commutes (n+1)] at h
  exact h

end External

end Iteration

/-!
# 49. The sets we may discard

## Three answers to a question about size

When does a set of days count as negligible? One observer keeps only the record for Tuesday. A second keeps every Tuesday. A third ignores any finite stretch of the record. Ask each observer about the even days. The first gives a definite answer about the one day in question. The second and third find evidence on both sides. We shall learn how to work with this last kind of uncertainty.

Let X be a set. A proper ideal I on X is a collection of subsets of X containing the empty set, closed under taking subsets and finite unions, and omitting X. A member of I is **small**. Write I⁺ for the collection of **positive** sets, those outside I. Call a set **large** when its complement is small. These adjectives will always be relative to a specified ideal. Some authors require all singletons to belong to an ideal. We will say so explicitly whenever we impose this condition.

In the formal development a subset is a predicate. The words cap, cup, out and diff denote intersection, union, complement and relative difference. The last two take different numbers of arguments. The expression diff A B means the points of A outside B.
-/

namespace Ideals

universe u v w

abbrev Region (X : Type u) := X → Prop

variable {X : Type u}

def cap (A B : Region X) : Region X := fun x => A x ∧ B x
def cup (A B : Region X) : Region X := fun x => A x ∨ B x
def out (A : Region X) : Region X := fun x => ¬ A x
def diff (A B : Region X) : Region X := cap A (out B)

structure Ideal (X : Type u) where
  small : Region X → Prop
  empty : small (fun _ => False)
  down : ∀ {A B}, (∀ x, A x → B x) → small B → small A
  join : ∀ {A B}, small A → small B → small (cup A B)
  proper : ¬ small (fun _ => True)

namespace Ideal

variable (I : Ideal X) {A B C : Region X}

def Pos (A : Region X) : Prop := ¬ I.small A
def Big (A : Region X) : Prop := I.small (out A)

theorem negligible {S : Region X} (h : ∀ x, ¬ S x) : I.small S :=
  I.down h I.empty

theorem somePoint (p : I.Pos A) : ∃ x, A x :=
  Classical.byContradiction fun h =>
    p (I.negligible fun x a => h ⟨x, a⟩)

theorem enlarge (p : I.Pos A) (h : ∀ x, A x → B x) : I.Pos B :=
  fun s => p (I.down h s)

/-!
**Example 49.1.** On a calendar numbered by the natural numbers let I contain exactly those sets missing every Tuesday, with Tuesday assigned the residue 2 modulo 7. A set is positive if it includes some Tuesday. It is large if it includes every Tuesday. A single Tuesday is positive and its complement is also positive. The two sets are disjoint, so positivity need not survive intersection.

**Proof.** A small set contains none of the chosen days. This condition passes to subsets and unions of two such sets. Day 2 witnesses that the whole set fails the condition. Negating smallness gives the existence of a Tuesday, and applying smallness to the complement gives membership of every Tuesday. For the last assertion use the two different Tuesdays 2 and 9.
-/

def calendar : Ideal Nat where
  small S := ∀ x, x % 7 = 2 → ¬ S x
  empty := fun _ _ h => h
  down := fun h small x hx hit => small x hx (h x hit)
  join := fun a b x hx hit => hit.elim (a x hx) (b x hx)
  proper := fun h => h 2 rfl trivial

theorem calendarTest (S : Region Nat) :
    (calendar.Pos S ↔ ∃ x, x % 7 = 2 ∧ S x) ∧
    (calendar.Big S ↔ ∀ x, x % 7 = 2 → S x) := by
  constructor
  · constructor
    · intro h
      apply Classical.byContradiction
      intro none
      exact h (fun x hx hs => none ⟨x, hx, hs⟩)
    · rintro ⟨x,hx,hs⟩ small
      exact small x hx hs
  · exact ⟨fun h x hx => Classical.byContradiction (h x hx),
      fun h x hx hn => hn (h x hx)⟩

theorem incompatibleDays :
    calendar.Pos (fun n => n = 2) ∧ calendar.Pos (fun n => n ≠ 2) ∧
    ¬ calendar.Pos (fun n => n = 2 ∧ n ≠ 2) :=
  ⟨fun h => h 2 rfl rfl, fun h => h 9 rfl (by decide),
    fun h => h (fun _ _ e => e.2 e.1)⟩

/-!
**Example 49.2.** On the natural numbers the ideal Fin consists of the finite subsets. Here a set is positive if it is infinite, and large if it is cofinite. Deleting a finite initial segment preserves positivity. The sets of even numbers and odd numbers are positive, yet neither is large. In a moment the role of these two sets will pass to a pair of incompatible choices.

**Proof.** On the natural numbers we use boundedness as the test of finiteness. For a union take the maximum of the two bounds. A bound on a set after deleting all numbers below k would give a bound on the original set by taking the maximum with k. For any suggested bound b, the numbers twice b and twice b plus one reach or exceed b and have opposite parities. Each parity class and each complement therefore fail the boundedness test.
-/

def boundedNat : Ideal Nat where
  small S := ∃ b, ∀ x, S x → x < b
  empty := ⟨0, fun _ h => False.elim h⟩
  down := by
    rintro _ _ h ⟨b,hb⟩
    exact ⟨b, fun x hx => hb x (h x hx)⟩
  join := by
    rintro _ _ ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨max a b, ?_⟩
    intro x hx
    exact hx.elim (fun h => Nat.lt_of_lt_of_le (ha x h) (Nat.le_max_left _ _))
      (fun h => Nat.lt_of_lt_of_le (hb x h) (Nat.le_max_right _ _))
  proper := by
    rintro ⟨b,h⟩
    exact Nat.lt_irrefl b (h b trivial)

theorem discardBeginning (S : Region Nat) (p : boundedNat.Pos S) (k : Nat) :
    boundedNat.Pos (fun n => S n ∧ k ≤ n) := by
  rintro ⟨b,h⟩
  apply p
  refine ⟨max b k, ?_⟩
  intro n hn
  by_cases e : k ≤ n
  · exact Nat.lt_of_lt_of_le (h n ⟨hn,e⟩) (Nat.le_max_left _ _)
  · omega

theorem parity (r : Nat) (h : r < 2) :
    boundedNat.Pos (fun x => x % 2 = r) ∧
    ¬ boundedNat.Big (fun x => x % 2 = r) := by
  constructor
  · rintro ⟨b, hb⟩
    have := hb (2*b+r) (by omega)
    omega
  · rintro ⟨b, hb⟩
    have := hb (2*b+(1-r)) (by change (2*b+(1-r)) % 2 ≠ r; omega)
    omega

/-!
## Why the complement is the right operation

**Proposition 49.3.** The large sets form a proper filter. Every positive set meets every large set in a positive set. In particular each large set is positive.

**Proof.** The whole space has empty complement. The empty set has the whole space as complement. Taking complements reverses inclusions and changes intersections into unions, giving the remaining two filter laws. If A is positive and B large, a small intersection A ∩ B would cover A together with the small complement of B. This contradicts positivity. Take A equal to the whole space to obtain the final assertion.

Conversely, from a proper filter F define a set to be small when its complement belongs to F. The same complement identities give an ideal. Taking the complement twice recovers the original set, so these operations undo one another. This is the duality between filters and ideals. It holds before we have made a single choice between a set and its complement.
-/

theorem bigSpace : I.Big (fun _ => True) :=
  I.negligible fun _ n => n trivial

theorem bigUp (a : I.Big A) (h : ∀ x, A x → B x) : I.Big B :=
  I.down (fun x n t => n (h x t)) a

theorem bigCap (a : I.Big A) (b : I.Big B) : I.Big (cap A B) := by
  apply I.down _ (I.join a b)
  intro x n
  exact (Classical.em (A x)).elim (fun a => Or.inr (fun b => n ⟨a, b⟩)) Or.inl

theorem cutByBig (a : I.Pos A) (b : I.Big B) : I.Pos (cap A B) := by
  intro s
  apply a
  apply I.down _ (I.join s b)
  intro x ax
  exact (Classical.em (B x)).imp_left fun bx => ⟨ax, bx⟩

theorem bigPos (b : I.Big B) : I.Pos B :=
  I.enlarge (I.cutByBig I.proper b) (fun _ h => h.2)

/-!
## Localization

Imagine learning that the day in question belongs to A. Among subsets of X we may now ignore any B whose intersection with A is small. This rule defines the restriction of I to A, written I ↾ A. We keep X as the underlying space to make two successive restrictions easy to compare. The sole obstacle to properness is that A itself might be small.

**Proposition 49.4.** For A positive, I ↾ A is proper. A set B is large for this restriction exactly when the part of A outside B is small for I.

**Proof.** Intersect each set in the defining laws with A. This preserves inclusion and distributes over a union. If the whole space became small, its intersection with A would be small, contradicting the choice of A. The last assertion expands the new test for the complement of B. We have found an order relation in disguise. Chapter 50 develops it.
-/

def localize (a : I.Pos A) : Ideal X where
  small B := I.small (cap A B)
  empty := I.negligible fun _ h => h.2
  down h s := I.down (fun x t => ⟨t.1, h x t.2⟩) s
  join p q := I.down (fun _ h =>
    h.2.imp (fun t => ⟨h.1, t⟩) (fun t => ⟨h.1, t⟩)) (I.join p q)
  proper := fun s => a (I.down (fun _ t => ⟨t, trivial⟩) s)

theorem localBig (a : I.Pos A) :
    (I.localize a).Big B ↔ I.small (diff A B) := Iff.rfl

/-!
**Exercise 49.1 · Testing positivity.** Prove that A is positive exactly when it meets every large set. Why would testing against the whole space alone give a wrong answer for Fin?

**Hint.** If A is small, build a large test from A itself.

**Solution.** The intersection in Proposition 49.3 has a point. Conversely, the complement of a small A is large and misses A. For Fin the singleton containing zero meets the whole space but misses the large set of positive integers.
-/

theorem testBig (A : Region X) :
    I.Pos A ↔ ∀ B, I.Big B → ∃ x, A x ∧ B x := by
  constructor
  · exact fun a _ b => I.somePoint (I.cutByBig a b)
  · intro test s
    have b : I.Big (out A) :=
      I.down (fun _ n => Classical.byContradiction n) s
    obtain ⟨_, t, n⟩ := test _ b
    exact n t

/-!
**Exercise 49.2 · Restricting twice.** Suppose A is positive and B is positive after restriction to A. Prove that restricting first to A and then to B gives precisely the small sets of the restriction to A ∩ B.

**Hint.** Write the membership condition for a test set C before applying the smallness predicate.

**Solution.** The hypothesis on B says that A ∩ B is positive in the original ideal. The two tests are smallness of A ∩ (B ∩ C) and of (A ∩ B) ∩ C. Their members coincide by reassociation, so downward closure works in both directions.
-/

theorem twoRestrictions (a : I.Pos A) (b : (I.localize a).Pos B)
    (C : Region X) :
    ((I.localize a).localize b).small C ↔
    (I.localize (A := cap A B) b).small C := by
  constructor
  · exact I.down (fun _ t => ⟨t.1.1, t.1.2, t.2⟩)
  · exact I.down (fun _ t => ⟨⟨t.1, t.2.1⟩, t.2.2⟩)

/-!
# 50. Inclusion up to an exception

## Which condition carries more information?

Let A and B be records of possible outcomes. If information in A entails information in B apart from a negligible error, we should be willing to pass from A to B. Write A ≤ B modulo I when A outside B is small. We will use ≤ with this meaning for the rest of this part. The smaller set in the order expresses the stronger condition. An example on the natural numbers is useful for checking the direction. All multiples of four belong to the even numbers. Allow the single exception 1 among the multiples of four. The resulting set still lies below the even numbers modulo Fin. The reverse comparison fails at every number of the form 4n + 2.

**Proposition 50.1.** This comparison is reflexive and transitive. It extends ordinary inclusion. A set below a small set is small.

**Proof.** An inclusion has an empty exceptional set. If x lies in A outside C it either misses B, witnessing a failure of the first comparison, or belongs to B outside C, witnessing a failure of the second. The union of these two exceptions is small. Finally, B together with A outside B covers A. If both are small, A is small.

A and B may compare in both directions and still differ at individual points. Call this mutual comparison equivalence modulo I and write A ≡ B. Its geometric meaning is that the symmetric difference of the two sets is small. Each of the two differences lies in their union, proving the converse from smallness of the symmetric difference.
-/

def Below (A B : Region X) : Prop := I.small (diff A B)

def Same (A B : Region X) : Prop := I.Below A B ∧ I.Below B A

theorem belowOf (h : ∀ x, A x → B x) : I.Below A B :=
  I.negligible fun x t => t.2 (h x t.1)

theorem selfBelow (A : Region X) : I.Below A A :=
  I.belowOf fun _ a => a

theorem through (h : I.Below A B) (k : I.Below B C) : I.Below A C := by
  apply I.down _ (I.join h k)
  intro x t
  by_cases b : B x
  · exact Or.inr ⟨b, t.2⟩
  · exact Or.inl ⟨t.1, b⟩

theorem shrink (h : I.Below A B) (k : I.small B) : I.small A := by
  apply I.down _ (I.join k h)
  intro x a
  exact (Classical.em (B x)).imp_right fun b => ⟨a, b⟩

theorem upward (a : I.Pos A) (h : I.Below A B) : I.Pos B :=
  fun b => a (I.shrink h b)

theorem swapSame (h : I.Same A B) : I.Same B A := ⟨h.2, h.1⟩

theorem chainSame (h : I.Same A B) (k : I.Same B C) : I.Same A C :=
  ⟨I.through h.1 k.1, I.through k.2 h.2⟩

/-!
## A quotient whose elements really are classes

Let P(X) denote the power set. We write P(X) modulo I for the set of equivalence classes under ≡. Write q(A) for the class of A. There is just one class of small sets, denoted by 0. The class of X is denoted by 1. For the ideal of sets missing every Tuesday, the map sending a class to its set of Tuesdays is a bijection onto the power set of the Tuesdays. To check injectivity, observe that a disagreement on any Tuesday is a positive exception. Surjectivity follows by taking a set consisting solely of the specified Tuesdays.

**Proposition 50.2.** The rule q(A) ≤ q(B) if A ≤ B is a partial order on classes. Its least element is 0 and its greatest element is 1.

**Proof.** For other representatives A′ and B′, follow the path A′ ≤ A ≤ B ≤ B′. Reversing the changes of representative gives the converse implication. Reflexivity and transitivity descend to classes. The two inequalities in antisymmetry say precisely that the representatives belong to one class. The empty set is included in every set and every set is included in X.

The expression Quotient.lift₂ asks us to pay for independence of representatives when defining the order. After that proof, Lean allows the order to be used on arbitrary quotient elements. The final argument by induction on two classes is simply the instruction to take representatives for both.
-/

def equivalence : Setoid (Region X) where
  r := I.Same
  iseqv := {
    refl := fun A => ⟨I.selfBelow A, I.selfBelow A⟩
    symm := I.swapSame
    trans := I.chainSame }

abbrev Algebra := Quotient I.equivalence

def q (A : Region X) : I.Algebra := Quotient.mk I.equivalence A

theorem sameClass (A B : Region X) :
    I.q A = I.q B ↔ I.Same A B :=
  ⟨Quotient.exact,
   fun h => Quotient.sound (s := I.equivalence) (a := A) (b := B) h⟩

def precedes : I.Algebra → I.Algebra → Prop :=
  Quotient.lift₂ I.Below (by
    intro A B C D h k
    have a : I.Same A C := h
    have b : I.Same B D := k
    exact propext
      ⟨fun t => I.through a.2 (I.through t b.1),
       fun t => I.through a.1 (I.through t b.2)⟩)

theorem antiClasses (p r : I.Algebra) :
    I.precedes p r → I.precedes r p → p = r := by
  induction p using Quotient.inductionOn with
  | _ A =>
    induction r using Quotient.inductionOn with
    | _ B => exact fun h k => (I.sameClass A B).mpr ⟨h, k⟩

/-!
## An order with no smallest positive part

A nonzero element is an atom when no strictly smaller nonzero element lies below it. In the Tuesday example each singleton Tuesday gives an atom. An infinite set A of natural numbers can be enumerated in increasing order. Split its enumeration by even and odd positions. Both pieces are infinite, so their classes are nonzero and strictly below q(A) modulo Fin. Thus P(ω) modulo Fin is atomless.

This example also illustrates why it would be a mistake to picture the quotient as a power set on a new list of points. Every nonempty power set algebra has singletons below each nonzero element. The atomless algebra has no such elements. A later construction recovers a different kind of point, a coherent assignment of truth values to all the classes.

**Exercise 50.1 · Finding zero.** Prove q(A) = 0 exactly when A is small. Deduce that q(X) differs from 0.

**Hint.** Inspect both comparisons with the empty set. Only one needs a hypothesis.

**Solution.** A below the empty set is small by Proposition 50.1. Conversely, if A is small, then any part of A is small, so A lies below the empty set. The other comparison follows from inclusion. Apply properness of the ideal for the last assertion.
-/

theorem zeroTest (A : Region X) :
    I.q A = I.q (fun _ => False) ↔ I.small A := by
  rw [I.sameClass]
  exact ⟨fun h => I.shrink h.1 I.empty,
    fun s => ⟨I.down (fun _ t => t.1) s,
      I.belowOf (fun _ h => False.elim h)⟩⟩

theorem endpoints : I.q (fun _ => True) ≠ I.q (fun _ => False) :=
  fun h => I.proper ((I.zeroTest _).mp h)

/-!
**Exercise 50.2 · A real subset.** Suppose q(A) ≤ q(B). Find a representative of q(A) that is literally contained in B. Why might one need this refinement when choosing a sequence of points?

**Hint.** Keep just the part of A that already behaves correctly.

**Solution.** Replace A by A ∩ B. We lose only the exceptional part of the comparison. The new set is included in A, giving the reverse inequality. Now every point chosen from the new representative belongs to B. Choosing from an arbitrary representative of a nonzero class could repeatedly pick exceptional points.
-/

theorem actualPart (h : I.Below A B) : I.Same A (cap A B) := by
  constructor
  · exact I.down (fun _ t => ⟨t.1, fun b => t.2 ⟨t.1, b⟩⟩) h
  · exact I.belowOf fun _ t => t.1

/-!
# 51. Boolean arithmetic and its limits

## When do operations descend?

The order on classes came from an order on representatives. We would like the class of A ∩ B to depend only on the two classes supplied to the intersection. It is worth settling this issue for every operation on two truth values at once. For a point x consider the pair of answers to the questions x ∈ A and x ∈ B. Apply any fixed function of these answers and keep the points at which it returns true.

**Lemma 51.1.** Every such operation passes to the quotient.

**Proof.** Replace A by an equivalent C and B by an equivalent D. Outside the union of their two symmetric differences, both input answers are unchanged. The output is unchanged as well. Its two possible exceptional sets are subsets of the same small union. This proves both comparisons. In the Lean proof equality of propositions comes from propext, the principle that equivalent propositions are equal. No test of decidability of the original membership predicates is required.

There is a useful limit to this argument. A rule that asks whether A contains a particular point can detect the replacement of A by another representative. Modulo Fin we may delete that very point. In the lemma the operation must act on the input answers at the point currently under consideration.
-/

variable {D : Region X}

def agree (A B : Region X) : Region X := fun x => A x = B x

theorem agreeBig (h : I.Same A B) : I.Big (agree A B) := by
  apply I.down _ (I.join h.1 h.2)
  intro x n
  by_cases a : A x
  · exact Or.inl ⟨a, fun b => n (propext ⟨fun _ => b, fun _ => a⟩)⟩
  · refine Or.inr ⟨?_, a⟩
    exact Classical.byContradiction fun b =>
      n (propext ⟨fun t => False.elim (a t), fun t => False.elim (b t)⟩)

theorem sameOfAgree (h : I.Big (agree A B)) : I.Same A B :=
  ⟨I.down (fun _ t e => t.2 (Eq.mp e t.1)) h,
   I.down (fun _ t e => t.2 (Eq.mpr e t.1)) h⟩

def applyTwo (op : Prop → Prop → Prop) : I.Algebra → I.Algebra → I.Algebra :=
  Quotient.lift₂ (fun P Q => I.q (fun x => op (P x) (Q x))) (by
    intro P Q R S h k
    apply (I.sameClass _ _).mpr
    apply I.sameOfAgree
    have a : I.Same P R := h
    have b : I.Same Q S := k
    exact I.bigUp (I.bigCap (I.agreeBig a) (I.agreeBig b))
      (fun _ t => congr (congrArg op t.1) t.2))

/-!
## Finding the greatest lower bound

Define the meet p ∧ r by intersection, the join p ∨ r by union and the complement of p by taking the complementary set. To use the two-input construction for complement one may simply ignore the second argument. A Boolean algebra is a bounded distributive lattice with complements. Here a lattice means an ordered set with binary greatest lower bounds and least upper bounds. Bounded means it has a least and a greatest element. Distributivity means that intersecting with a union gives the union of the intersections, together with the dual identity. A complement of p meets p in 0 and joins it to 1.

**Proposition 51.2.** These operations give P(X) modulo I the structure of a Boolean algebra.

**Proof.** Intersection lies below both factors by inclusion. If C lies below both A and B, the part of C outside A ∩ B lies inside the union of the two exceptions. This proves greatestness. Union lies above both inputs. If C is an upper bound, the part of A ∪ B outside C is covered by the two exceptions to the upper bound. This proves leastness. All remaining identities are true as set identities before applying q. For example, at a point in A that belongs to B ∪ C, either membership in B witnesses the first intersection or membership in C witnesses the second. Either witness conversely works for the left side. Interchange union and intersection for the dual law. No point lies both in and outside A, and every point satisfies one of these alternatives.

In the following proofs the order is still expressed in terms of representatives. The two equivalences characterize the operations by their universal properties, so they also give a way of recognizing a proposed answer without guessing a representative for it.
-/

theorem belowCap (A B C : Region X) :
    I.Below C (cap A B) ↔ I.Below C A ∧ I.Below C B := by
  constructor
  · intro h
    exact ⟨I.through h (I.belowOf fun _ t => t.1),
      I.through h (I.belowOf fun _ t => t.2)⟩
  · rintro ⟨a, b⟩
    apply I.down _ (I.join a b)
    intro x t
    by_cases h : A x
    · exact Or.inr ⟨t.1, fun k => t.2 ⟨h, k⟩⟩
    · exact Or.inl ⟨t.1, h⟩

theorem cupBelow (A B C : Region X) :
    I.Below (cup A B) C ↔ I.Below A C ∧ I.Below B C := by
  constructor
  · intro h
    exact ⟨I.through (I.belowOf fun _ t => Or.inl t) h,
      I.through (I.belowOf fun _ t => Or.inr t) h⟩
  · rintro ⟨a, b⟩
    exact I.down (fun _ t =>
      t.1.imp (fun h => ⟨h, t.2⟩) (fun h => ⟨h, t.2⟩)) (I.join a b)

/-!
## A failed countable calculation

Take the classes of the successive singletons of ω modulo Fin. Each class is 0, and the least upper bound of these classes exists and equals 0. Taking the union of the displayed representatives would yield 1. Even existence of a supremum gives no permission to compute it by an arbitrary union of representatives.

For a sharper failure, divide ω into disjoint infinite blocks B₀, B₁, and so on. For example, put n in block k when n + 1 is divisible by 2 to exactly the power k. If C represents an upper bound of the classes of all the blocks, it contains all but finitely many points in each. Delete the first remaining point of every block from C. The result is another upper bound strictly below it, since we deleted infinitely many points in all. Thus this sequence has no supremum. We will work directly with the positive classes and avoid assuming a complete Boolean algebra.

For a family indexed by J, say I is closed under J-unions if the union of every J-indexed family of small sets is small. For an infinite cardinal κ, closure under all unions of fewer than κ sets is called κ-completeness. In particular countable completeness allows countably many terms. This is a condition on the ideal, separate from the assertion that a Boolean algebra has arbitrary suprema.
-/

variable {J : Type v}

def collect (S : J → Region X) : Region X := fun x => ∃ j, S j x

def Closed (J : Type v) : Prop :=
  ∀ S : J → Region X, (∀ j, I.small (S j)) → I.small (collect S)

/-!
**Exercise 51.1 · Computing a supremum.** Under closure for J-unions prove that q of the union of a family indexed by J is the least upper bound of its classes. Include the case of an empty family.

**Hint.** If B is an upper bound, make one small exceptional set for each index.

**Solution.** Every member is included in the union. If B bounds all members modulo I, the difference of the union from B is covered by the union of the individual differences. Closure makes that union small. With no indices the existential condition defining the union is false at every point. This gives 0, as required.
-/

theorem boundUnion (c : I.Closed J) (S : J → Region X) (B : Region X) :
    I.Below (collect S) B ↔ ∀ j, I.Below (S j) B := by
  constructor
  · exact fun h j => I.through (I.belowOf fun _ t => ⟨j, t⟩) h
  · intro h
    apply I.down _ (c (fun j => diff (S j) B) h)
    rintro _ ⟨⟨j, s⟩, n⟩
    exact ⟨j, s, n⟩

/-!
**Exercise 51.2 · Recovering closure.** Suppose for every J-indexed family of representatives the class of its union is the least upper bound of the classes. Show that I is closed under J-unions. Is existence of each such bound enough for this argument?

**Hint.** Test on a family all of whose classes coincide with 0.

**Solution.** The empty set gives an upper bound for any family of small sets. By leastness the displayed union lies below the empty set and must be small. Existence of a bound for a particular family of zeros only tells us something about the classes. To see that even global existence is weaker, take the ideal dual to a free ultrafilter on ω. Its quotient has just two elements and hence every supremum. The union of the singletons is still the entire space. Such an ultrafilter exists in ZFC by extending the cofinite filter to a maximal proper filter using Zorn's lemma. A chain of proper filters has a proper union when nonempty, and any undecided set could be added while preserving properness.
-/

theorem closureFromBounds
    (h : ∀ S : J → Region X, ∀ B : Region X,
      (∀ j, I.Below (S j) B) → I.Below (collect S) B) :
    I.Closed J := by
  intro S s
  apply I.shrink _ I.empty
  exact h S _ (fun j => I.down (fun _ t => t.1) (s j))

/-!
# 52. Conditions, compatibility and density

## A calculus for partial information

We now use the quotient as a forcing order. A condition is a nonzero class. We usually display a positive set A in its place. A strengthening B of A is positive and satisfies B ≤ A. When we work with representatives, two conditions may represent the same class. None of the assertions about compatibility or density below requires distinct representatives for equal classes.

Two conditions are compatible if some condition strengthens both of them. A collection is an antichain when any two distinct members are incompatible. A collection D of conditions is dense if every condition has a strengthening in D. Density below A requires this only for conditions below A. A collection is open in the forcing convention when every stronger condition remains in it. Think of a dense open collection as a demand we can always satisfy by making the current information more precise, and which remains satisfied after any further refinement.

**Proposition 52.1.** A and B are compatible exactly when A ∩ B is positive. If A fails to lie below B, some strengthening of A is incompatible with B.

**Proof.** A common strengthening lies below the intersection by Proposition 51.2. Its positivity passes up the order to the intersection. Conversely, a positive intersection is itself the required strengthening. For the last assertion, failure of A ≤ B says exactly that A outside B is positive. This part of A has empty intersection with B.

The final assertion is called separativity. It says one can detect order by experiments. If every strengthening of A is compatible with B, then A ≤ B. Conversely any strengthening of A is also below B whenever A ≤ B. In particular the full list of conditions compatible with a given positive class determines that class uniquely.
-/

def Compatible (A B : Region X) : Prop :=
  ∃ S, I.Pos S ∧ I.Below S A ∧ I.Below S B

theorem compatibleTest (A B : Region X) :
    I.Compatible A B ↔ I.Pos (cap A B) := by
  constructor
  · rintro ⟨_, p, a, b⟩
    exact I.upward p ((I.belowCap _ _ _).mpr ⟨a, b⟩)
  · intro p
    exact ⟨_, p, I.belowOf fun _ t => t.1, I.belowOf fun _ t => t.2⟩

theorem separates (h : ¬ I.Below A B) :
    ∃ S, I.Pos S ∧ I.Below S A ∧ ¬ I.Compatible S B := by
  refine ⟨diff A B, h, I.belowOf (fun _ t => t.1), ?_⟩
  intro k
  exact ((I.compatibleTest _ _).mp k)
    (I.negligible fun _ t => t.1.2 t.2)

/-!
## Deciding one question

Given any subset B of X, let D(B) consist of the positive sets that lie below B or below its complement. No positive set can lie below both. Otherwise it would lie below their empty intersection.

**Lemma 52.2.** D(B) is dense and open.

**Proof.** If A ≤ B we may keep A. Otherwise A outside B is a condition below the complement. Transitivity preserves either choice under strengthening. Another way to make the decision is to inspect A ∩ B. When this intersection is positive we may answer yes. When it is small we may answer no. Both procedures are valid, yet on a condition split into two positive parts they can return opposite answers. Density is a statement about availability.

In code, a demand D is a predicate on representatives. We include the check for positivity explicitly in the definition of density, so a predicate may safely be used even on a small input. Only its answers on positive inputs matter.
-/

abbrev Demand (X : Type u) := Region X → Prop

def Dense (T : Demand X) : Prop :=
  ∀ A, I.Pos A → ∃ B, I.Pos B ∧ I.Below B A ∧ T B

def Persistent (T : Demand X) : Prop :=
  ∀ {A B}, I.Pos B → I.Below B A → T A → T B

def Decides (B A : Region X) : Prop := I.Below A B ∨ I.Below A (out B)

theorem denseAnswer (B : Region X) : I.Dense (I.Decides B) := by
  intro A a
  by_cases h : I.Below A B
  · exact ⟨A, a, I.selfBelow A, Or.inl h⟩
  · exact ⟨diff A B, h, I.belowOf (fun _ t => t.1),
      Or.inr (I.belowOf fun _ t => t.2)⟩

theorem keepAnswer (B : Region X) : I.Persistent (I.Decides B) :=
  fun _ h t => t.imp (I.through h) (I.through h)

/-!
## The difference between a limit and a lower bound

To decide finitely many questions, take one strengthening at a time. At the end all the previous answers still hold. After infinitely many decisions we have a decreasing sequence of conditions. Is there one condition preserving them all? There are two ways to misread this question. We need a positive lower bound, and it is enough to lie below each term modulo I. Literal intersections can mislead in either direction if we neglect positivity or the order.

**Worked example.** Modulo Fin let Aₙ consist of the numbers at least n. These form a decreasing sequence with empty intersection. Nevertheless every positive set is a lower bound. In fact every decreasing sequence modulo Fin has an infinite lower bound. Given the first n + 1 terms, their intersection contains all but finitely many points of Aₙ, by the n earlier comparisons. Choose a point there strictly larger than all previously chosen points. The set of chosen points is infinite, and all but the first k of them lie in Aₖ. This diagonal construction proves countable closure of the forcing order modulo Fin.

Now use the ideal containing only the empty set on the same space. The same sequence of tails has no positive lower bound because comparison is literal inclusion. This ideal is closed under arbitrary unions of its members. Thus countable completeness of an ideal and countable closure of its positive order are different properties, with neither one implying the other.

**Workshop.** Apply the diagonal construction to a sequence of sets obtained by deciding whether an integer lies in each of countably many given subsets of ω. The infinite lower bound is almost contained in one side of every split. It may have a different finite exceptional set for each decision. Attempting to delete all these exceptions in one step would repeat the failed union calculation of Chapter 51.

**Exercise 52.1 · Two demands.** Given dense demands P and Q, prove that some strengthening of every condition meets both if P is persistent. Show by example that persistence cannot simply be dropped.

**Hint.** Which of the two demands should be met first?

**Solution.** First meet P. Strengthen again to meet Q. The second refinement preserves P by persistence. For the counterexample on infinite subsets of ω modulo Fin take the demands that the least member be even and that it be odd. Adjoining 0 always meets the first, while removing 0 and adjoining 1 always meets the second. These finite changes preserve the class. No representative meets both demands. This example uses the freedom to impose demands on representatives.
-/

theorem densePair {P Q : Demand X} (p : I.Dense P) (q : I.Dense Q)
    (keep : I.Persistent P) : I.Dense (fun A => P A ∧ Q A) := by
  intro A a
  obtain ⟨B, b, h, s⟩ := p A a
  obtain ⟨C, c, k, t⟩ := q B b
  exact ⟨C, c, I.through k h, keep c k s, t⟩

/-!
**Exercise 52.2 · Local to global.** A demand P is dense below A. Make a globally dense demand that can be met on a condition compatible with A only by meeting P below A.

**Hint.** Permit a second way to satisfy the demand on conditions that already rule out A.

**Solution.** Accept either a condition incompatible with A or a condition below A satisfying P. Given B incompatible with A there is nothing to change. Otherwise find a common strengthening of A and B and apply the local hypothesis to it. Transitivity ensures that the result still strengthens B. We shall later use this device for generic filters that contain A.
-/

theorem makeGlobal (A : Region X) (P : Demand X)
    (localD : ∀ B, I.Pos B → I.Below B A →
      ∃ C, I.Pos C ∧ I.Below C B ∧ P C) :
    I.Dense (fun B => ¬ I.Compatible B A ∨ (I.Below B A ∧ P B)) := by
  intro B b
  by_cases h : I.Compatible B A
  · obtain ⟨S, s, u, v⟩ := h
    obtain ⟨C, c, w, t⟩ := localD S s v
    exact ⟨C, c, I.through w u, Or.inr ⟨I.through w v, t⟩⟩
  · exact ⟨B, b, I.selfBelow B, Or.inl h⟩

/-!
# 53. From a generic filter to an ultrafilter

## A record of compatible answers

In Chapter 52 one condition could settle a finite list of questions. A filter on the forcing order keeps a record of answers even when no single condition lies below the entire record. We call this filter G. It contains some condition, it includes each weaker condition whenever it includes a stronger one, and any two conditions in it have a common strengthening in it. By working with representatives we see G as a collection of positive subsets of X. Upward closure ensures that membership in G depends only on the class.

G meets a demand when some member of G satisfies it. We will always specify the demands under consideration. For forcing in set theory the customary choice is all dense collections of conditions belonging to a fixed **ground model** M. In that case we call G generic over M. Both the ideal and the ordered set must belong to M. Each condition is an old set, meaning an element of M. The collection G itself is usually new.

**Proposition 53.1.** Suppose G meets the decision demand D(B) for every B under consideration. On the full algebra of these subsets, G induces an ultrafilter U by declaring B to be in U when q(B) belongs to G. This ultrafilter contains every large set for I and omits every small set.

**Proof.** The whole space is weaker than any condition and the empty set is excluded by positivity. The common strengthening of two members lies below their intersection. Upward closure puts the intersection in U. Ordinary inclusion implies the quotient comparison and hence also preserves membership. Meeting D(B) puts B or its complement in U, by upward closure again. Both cannot be members by the intersection property. Finally every I-large set represents 1 and every small set represents 0.

We first implement the argument with all subsets of a type available. A Route stores the forcing filter and Hits records a single demand. The decision hypothesis is exactly the input needed to build the structure Measure of Chapter 1. We do not assume that this filter meets every dense collection in the ambient universe.
-/

structure Route (I : Ideal X) where
  takes : Demand X
  starts : ∃ A, takes A
  valid : ∀ {A}, takes A → I.Pos A
  weaker : ∀ {A B}, takes A → I.Below A B → takes B
  directed : ∀ {A B}, takes A → takes B →
    ∃ S, takes S ∧ I.Below S A ∧ I.Below S B

variable {I} (G : I.Route)

def Hits (P : Demand X) : Prop := ∃ A, G.takes A ∧ P A

theorem routeSpace : G.takes (fun _ => True) := by
  obtain ⟨_, t⟩ := G.starts
  exact G.weaker t (I.belowOf fun _ _ => trivial)

theorem routeCap (a : G.takes A) (b : G.takes B) : G.takes (cap A B) := by
  obtain ⟨_, h, k, r⟩ := G.directed a b
  exact G.weaker h ((I.belowCap _ _ _).mpr ⟨k, r⟩)

theorem routeBig (h : I.Big A) : G.takes A :=
  G.weaker (routeSpace G) (I.down (fun _ t => t.2) h)

theorem routeDecision (h : Hits G (I.Decides A)) :
    G.takes (out A) ↔ ¬ G.takes A := by
  constructor
  · intro n a
    exact G.valid (routeCap G a n) (I.negligible fun _ t => t.2 t.1)
  · intro n
    obtain ⟨_, p, k | k⟩ := h
    · exact False.elim (n (G.weaker p k))
    · exact G.weaker p k

def asMeasure (d : ∀ S, Hits G (I.Decides S)) : LargeCardinals.Measure X where
  large := G.takes
  full := routeSpace G
  up h a := G.weaker a (I.belowOf h)
  meet := routeCap G
  neg A := routeDecision G (d A)

/-!
## Constructing a filter for a list

Suppose dense demands P₀, P₁, and so on have been listed. Starting with a condition A₀ choose a strengthening A₁ in P₀. Continue to obtain Aₙ₊₁ in Pₙ below Aₙ. At each step we have a nonempty collection of choices. Dependent choice supplies the sequence. Let G consist of the conditions above some Aₙ. This filter contains A₀ and meets every listed demand. To check directedness, if two members arise at stages i and j, take the term at the larger index. It lies below both members and belongs to G.

Here is the construction from any supplied descending sequence. Lean verifies the passage from the successive comparisons to arbitrary earlier indices, constructs the filter and checks that it meets each prescribed demand. The set-theoretic choice of the sequence was made in the preceding paragraph.
-/

variable (I) (S : Nat → Region X)

def Falling : Prop := ∀ n, I.Below (S (n + 1)) (S n)

theorem laterBelow (h : I.Falling S) {i j : Nat} (k : i ≤ j) :
    I.Below (S j) (S i) := by
  induction k with
  | refl => exact I.selfBelow _
  | step _ ih => exact I.through (h _) ih

def fromList (p : ∀ n, I.Pos (S n)) (h : I.Falling S) : I.Route where
  takes A := ∃ n, I.Below (S n) A
  starts := ⟨S 0, 0, I.selfBelow _⟩
  valid := by
    rintro A ⟨n, a⟩
    exact I.upward (p n) a
  weaker := by
    rintro A B ⟨n, a⟩ k
    exact ⟨n, I.through a k⟩
  directed := by
    rintro A B ⟨i, a⟩ ⟨j, b⟩
    exact ⟨S (max i j), ⟨_, I.selfBelow _⟩,
      I.through (I.laterBelow S h (Nat.le_max_left _ _)) a,
      I.through (I.laterBelow S h (Nat.le_max_right _ _)) b⟩

theorem listHits (p : ∀ n, I.Pos (S n)) (h : I.Falling S)
    (P : Nat → Demand X) (m : ∀ n, P n (S (n + 1))) (n : Nat) :
    Hits (I.fromList S p h) (P n) :=
  ⟨S (n + 1), ⟨_, I.selfBelow _⟩, m n⟩

/-!
## Whose list?

Suppose M is a countable transitive model of a sufficient portion of set theory. Transitivity means that elements of its sets are themselves in M. From outside M we may list all the dense subsets of the forcing order that belong to M. Each is dense in this very order, since its elements and all the conditions of the order are present in M. Applying the construction gives a generic G over M. From inside M there may be no such enumeration. In particular this argument does not prove the existence of a countable transitive model of ZFC.

The resulting U decides every subset of X in M. If another subset of X is present in the surrounding universe, neither its class nor its decision demand need occur in the ground order. We refer to U as an ultrafilter on the old subsets. The formal structure asMeasure models the complete decision step on its own domain of tests. The distinction between old and new sets is handled by the model argument in prose.

**Exercise 53.1 · Decisions from inclusion.** Suppose a forcing filter already takes A or its complement. Show that it meets D(A). Why does every ultrafilter extending the dual filter of I produce a forcing filter?

**Hint.** A chosen set serves as its own strengthening. For the second question intersect a chosen set with the complement of an exceptional set.

**Solution.** Use A or its complement together with reflexivity of the order. For the second claim the ultrafilter contains no small set since it contains the complement of each. It is directed by intersections. If A is chosen and A ≤ B, remove the small part of A outside B. The remainder is still chosen and lies inside B, so B is chosen. This verifies upward closure for the quotient order.
-/

theorem answerHits (G : I.Route) (h : G.takes A ∨ G.takes (out A)) :
    Hits G (I.Decides A) := by
  cases h with
  | inl a => exact ⟨A, a, Or.inl (selfBelow _ _)⟩
  | inr b => exact ⟨out A, b, Or.inr (selfBelow _ _)⟩

/-!
**Exercise 53.2 · Escaping a filter.** In an atomless quotient, show that the conditions outside a given forcing filter are dense. What follows if the filter is itself a ground-model object?

**Hint.** Split any condition into two incompatible strengthenings. How many of them can belong to one filter?

**Solution.** If the first strengthening is outside the filter, use it. Otherwise the second must be outside, since directedness would witness compatibility. When the filter belongs to the ground model its complement in the forcing order also belongs to that model. This dense collection is missed by the filter. Consequently no such filter can be generic over that same model.
-/

def Splits : Prop :=
  ∀ A, I.Pos A → ∃ B C, I.Pos B ∧ I.Pos C ∧
    I.Below B A ∧ I.Below C A ∧ ¬ I.Compatible B C

theorem denseOutside (H : I.Route) (split : I.Splits) :
    I.Dense (fun A => ¬ H.takes A) := by
  intro A a
  obtain ⟨B, C, b, c, h, k, n⟩ := split A a
  by_cases t : H.takes B
  · refine ⟨C, c, k, fun u => ?_⟩
    obtain ⟨D, d, f, g⟩ := H.directed t u
    exact n ⟨D, H.valid d, f, g⟩
  · exact ⟨B, b, h, t⟩

/-!
# 54. Maximal antichains as simultaneous choices

## Covering points and covering conditions

A maximal antichain is an antichain to which no further condition can be added. Occasionally the word partition is used for such a family in the quotient. The qualification matters. The members may overlap in small sets, and a family covering every point may still fail to be maximal.

Fix a family W indexed by J, with each Wⱼ positive. It is **predense** when every positive A is compatible with at least one Wⱼ. If the family is an antichain, this is equivalent to maximality. Indeed, a condition incompatible with every member could be added to the antichain, and any new member of a larger antichain would have this property. The set left outside the union of a predense family must be small. Otherwise it would be incompatible with all of them.

-/

def Anti (W : J → Region X) : Prop :=
  (∀ j, I.Pos (W j)) ∧
    ∀ i j, i ≠ j → ¬ I.Compatible (W i) (W j)

def Predense (W : J → Region X) : Prop :=
  ∀ A, I.Pos A → ∃ j, I.Compatible A (W j)

def Refines (W : J → Region X) (A : Region X) : Prop :=
  ∃ j, I.Below A (W j)

/-!
**Counterexample 54.1.** Use the infinite blocks Bₖ from Chapter 51 modulo Fin. Their union is ω. Take A to consist of the first element of every block. Then A is infinite and each intersection A ∩ Bₖ has one element. Thus this partition of ω fails to give a maximal antichain. A stronger conclusion follows. No countably infinite family of pairwise almost disjoint infinite subsets of ω is maximal. Enumerate the family and at step n choose a new point from its nth member outside all earlier members. This is possible since only finitely many points of the nth member lie in their union. The resulting set meets each member in at most finitely many points.

For a precise selection rule, require the point at step n to be at least n as well. A positive member remains unbounded after avoiding finitely many bounded overlaps. The selected range is therefore unbounded. In block j every chosen point comes from one of the first j plus one steps, so the intersection has a finite bound. The next argument proves the stronger statement and hence covers the disjoint case.
-/

theorem escapeEarlier (W : Nat → Region Nat) (anti : boundedNat.Anti W)
    (n : Nat) (m : Nat) (le : m ≤ n) :
    boundedNat.Pos (fun x => W n x ∧ ∀ j, j < m → ¬ W j x) := by
  induction m with
  | zero => exact boundedNat.enlarge (anti.1 n) (fun _ h => ⟨h, by simp⟩)
  | succ m ih =>
    have negligibleOverlap : boundedNat.small (cap (W n) (W m)) :=
      Classical.byContradiction (fun h =>
        anti.2 n m (by omega) ((boundedNat.compatibleTest _ _).mpr h))
    have cut := boundedNat.cutByBig (ih (by omega))
      (B := out (cap (W n) (W m)))
      (boundedNat.down (fun _ h => Classical.byContradiction h) negligibleOverlap)
    refine boundedNat.enlarge cut ?_
    intro x hx
    refine ⟨hx.1.1, ?_⟩
    intro j hj hit
    by_cases e : j = m
    · exact hx.2 ⟨hx.1.1, e ▸ hit⟩
    · exact hx.1.2 j (by omega) hit

theorem finiteBound (f : Nat → Nat) (k : Nat) :
    ∃ b, ∀ i, i < k → f i < b := by
  induction k with
  | zero => exact ⟨0, by omega⟩
  | succ k ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨max b (f k+1), ?_⟩
    intro i hi
    by_cases e : i = k
    · subst i; omega
    · have := hb i (by omega)
      omega

theorem countableNotPredense (W : Nat → Region Nat)
    (anti : boundedNat.Anti W) : ¬ boundedNat.Predense W := by
  have step (n : Nat) := boundedNat.somePoint
    (discardBeginning _ (escapeEarlier W anti n n (Nat.le_refl n)) n)
  obtain ⟨f, hf⟩ := Classical.skolem.mp step
  let S := fun x => ∃ i, f i = x
  have p : boundedNat.Pos S := by
    rintro ⟨b,hb⟩
    exact Nat.not_lt_of_ge (hf b).2 (hb (f b) ⟨b,rfl⟩)
  intro dense
  obtain ⟨j,hj⟩ := dense S p
  obtain ⟨b,hb⟩ := finiteBound f (j+1)
  apply (boundedNat.compatibleTest S (W j)).mp hj
  refine ⟨b, ?_⟩
  rintro _ ⟨⟨i,rfl⟩, hit⟩
  exact hb i (by
    have small : ¬ j < i := fun h => (hf i).1.2 j h hit
    omega)

/-!
**Proposition 54.2.** Predensity of W is equivalent to density of the demand to lie below some Wⱼ.

**Proof.** Given a condition A, compatibility with Wⱼ produces a common strengthening. It witnesses the desired density. In the opposite direction a strengthening supplied by density is already a witness to compatibility. This is the reason for distinguishing “compatible with” from “below”. A predense family may have very few members while its downward closure is dense.
-/

theorem predenseTest (W : J → Region X) :
    I.Predense W ↔ I.Dense (I.Refines W) := by
  constructor
  · intro h A a
    obtain ⟨j, B, b, k, t⟩ := h A a
    exact ⟨B, b, k, j, t⟩
  · intro d A a
    obtain ⟨B, b, k, j, t⟩ := d A a
    exact ⟨j, B, b, k, t⟩

theorem predenseCovers {W : J → Region X} (h : I.Predense W) :
    I.Big (collect W) := by
  apply Classical.byContradiction
  intro n
  obtain ⟨j, k⟩ := h (out (collect W)) n
  exact ((I.compatibleTest _ _).mp k)
    (I.negligible fun _ t => t.1 ⟨j, t.2⟩)

/-!
## Making a choice in the generic filter

**Theorem 54.3.** A filter generic over M contains exactly one member of each maximal antichain belonging to M. Conversely a forcing filter meeting every ground-model maximal antichain is generic over M.

**Proof.** The downward closure of a maximal antichain is dense by Proposition 54.2 and belongs to M. Meet it and use upward closure of the filter to obtain a member. Two distinct members would be incompatible, whereas any two members of the filter have a common strengthening in the filter.

For the converse, work inside M with a dense collection D. Order the antichains contained in D by inclusion. The empty family starts the construction and the union of a chain is an antichain, since any two of its members already appear together at one stage. Zorn's lemma gives a maximal antichain among those contained in D. If a condition p were incompatible with every member, choose a stronger q in D. Any common strengthening of q and a member would strengthen p as well. Thus q could be added, contradicting maximality inside D. The antichain is maximal in the entire order and belongs to M. Meeting it meets D.

We have used choice in M to obtain the antichain for the converse. The formal argument checks the existence and uniqueness of the member once the dense demand is met, and the transfer of compatibility to weaker conditions used in the converse. It makes no assertion that every ultrafilter can meet every such family.
-/

variable (H : I.Route) {W : J → Region X}

theorem takesMember (h : Hits H (I.Refines W)) : ∃ j, H.takes (W j) := by
  obtain ⟨_, t, j, k⟩ := h
  exact ⟨j, H.weaker t k⟩

theorem uniqueMember (w : I.Anti W) {i j : J}
    (a : H.takes (W i)) (b : H.takes (W j)) : i = j := by
  apply Classical.byContradiction
  intro n
  obtain ⟨S, s, h, k⟩ := H.directed a b
  exact w.2 i j n ⟨S, H.valid s, h, k⟩

theorem weakenCompatible (h : I.Compatible A B) (k : I.Below A C) :
    I.Compatible C B := by
  obtain ⟨S, s, a, b⟩ := h
  exact ⟨S, s, I.through a k, b⟩

/-!
## Working below a condition

Inside the order below a fixed condition S, call a family a maximal antichain below S if each member is below S, distinct members are incompatible, and every condition below S is compatible with a member. In this case the downward closure is dense below S. Exercise 52.2 turns that demand into a global one. A generic filter containing S cannot satisfy it by taking a condition incompatible with S. It must therefore choose a unique member of the family.

Here is a typical calculation. A maximal antichain W below S decides which one of several ground objects a name denotes. A second antichain V below S refines W, meaning that every member of V lies below a member of W. A filter containing S that chooses from both families makes coherent choices. If it chooses v in V, its parent in W also belongs to the filter. Uniqueness at W forces that parent to have been chosen. In the argument about precipitousness we shall build a whole sequence of these refinements.

**Exercise 54.1 · Families of small size.** Assume I is closed under J-unions. If the union of W is large, show that W is predense. The conclusion does not require pairwise incompatibility. Why does this argument fail for the blocks in Counterexample 54.1?

**Hint.** For each j record the part of A inside Wⱼ. What covers their union?

**Solution.** If every intersection were small, closure would make the union of the intersections small. It contains the intersection of A with the large union of W, a positive set by Proposition 49.3. For the blocks, a countable union of singletons can be infinite, so the closure hypothesis fails.
-/

theorem coverPredense (c : I.Closed J) (b : I.Big (collect W)) :
    I.Predense W := by
  intro A a
  apply Classical.byContradiction
  intro n
  have small : ∀ j, I.small (cap A (W j)) := by
    intro j
    exact Classical.byContradiction fun p =>
      n ⟨j, (I.compatibleTest _ _).mpr p⟩
  apply I.cutByBig a b
  apply I.down _ (c _ small)
  rintro x ⟨t, j, k⟩
  exact ⟨j, t, k⟩

/-!
**Exercise 54.2 · Recover the parent.** Suppose V is indexed by K, a map f from K to J satisfies Vₖ ≤ W at f(k), and W is an antichain. If a filter chooses Vₖ and Wⱼ, prove f(k) = j. Is the assumption that V is maximal used?

**Hint.** Pass from the child to its parent by upward closure.

**Solution.** W at f(k) belongs to the filter along with Wⱼ. Apply uniqueness in the antichain W. The conclusion only refers to choices already made, so V need not be maximal. Maximality is a way to arrange that a generic filter makes a choice in the first place.
-/

theorem parentIndex {K : Type w} {V : K → Region X}
    (f : K → J) (r : ∀ k, I.Below (V k) (W (f k)))
    (w : I.Anti W) {k : K} {j : J}
    (v : H.takes (V k)) (a : H.takes (W j)) : f k = j :=
  I.uniqueMember H w (H.weaker v (r k)) a

/-!
# 55. Completeness for old sequences

## The place where the model matters

Assume that M is a transitive ground model, that κ is an uncountable cardinal in M, and that I is a proper κ-complete ideal in M on X. Let U be the ultrafilter on old subsets obtained from an M-generic filter. The following statement will sound familiar. Its qualification about M is essential.

**Theorem 55.1.** Let λ be an ordinal less than κ and let the entire sequence of sets Aᵢ, for i less than λ, belong to M. If each Aᵢ lies in U, then their intersection lies in U.

**Proof.** Work first in M. Given a condition B, try to strengthen it into the complement of one Aᵢ. This succeeds as soon as B outside Aᵢ is positive. If every attempt fails, the parts of B outside the various Aᵢ are all small. Their union is small by κ-completeness in M. The union is exactly the part of B outside the full intersection. Thus B itself lies below the intersection.

We have proved the density of a single demand. A condition must rule out some Aᵢ or lie below the whole intersection. The definition of that demand uses only the old sequence and the ideal. In particular it uses no information about U. Genericity now supplies a member of the filter meeting it. No member can rule out an Aᵢ already in the filter. Hence the intersection belongs to U.

The code keeps the density proof and the filter proof separate. The type J can be any indexing type. Notice that the filter proof asks to meet a single demand, with no assumption of completeness of the filter.
-/

def common (F : J → Region X) : Region X := fun x => ∀ j, F j x

def testAll (F : J → Region X) (A : Region X) : Prop :=
  (∃ j, I.Below A (out (F j))) ∨ I.Below A (common F)

theorem denseAll (c : I.Closed J) (F : J → Region X) :
    I.Dense (I.testAll F) := by
  intro A a
  by_cases b : ∃ j, I.Pos (diff A (F j))
  · obtain ⟨j, p⟩ := b
    exact ⟨_, p, I.belowOf (fun _ t => t.1),
      Or.inl ⟨j, I.belowOf fun _ t => t.2⟩⟩
  · refine ⟨A, a, I.selfBelow A, Or.inr ?_⟩
    have small : ∀ j, I.small (diff A (F j)) :=
      fun j => Classical.byContradiction fun p => b ⟨j, p⟩
    apply I.down _ (c _ small)
    intro x t
    exact Classical.byContradiction fun n =>
      t.2 (fun j => Classical.byContradiction fun f => n ⟨j, t.1, f⟩)

theorem oldIntersection {F : J → Region X}
    (m : Hits H (I.testAll F)) (h : ∀ j, H.takes (F j)) :
    H.takes (common F) := by
  obtain ⟨B, b, k | k⟩ := m
  · obtain ⟨j, u⟩ := k
    have t := routeCap H (h j) (H.weaker b u)
    exact False.elim (H.valid t (I.negligible fun _ p => p.2 p.1))
  · exact H.weaker b k

/-!
## A form with colors

**Corollary 55.2.** Every ground function f from X to a ground set J of size less than κ in M is constant on some member of U.

**Proof.** Otherwise the complements of all its fibers belong to U. They constitute a sequence in M. Apply the theorem after enumerating J in M. The resulting intersection is empty. Conversely one can run the density argument directly. For any positive A the fibers of f restricted to A cover A, so they cannot all be small. A positive one gives a strengthening deciding the color. The filter then takes one of the full fibers. Two different fibers are disjoint, so the chosen color is unique.

The second proof is particularly useful because the set of possible colors may vary with the condition. We shall encounter a function on κ with potentially κ different values but with its value at each nonzero argument bounded by that argument. In that situation normality will replace the present closure hypothesis.
-/

def colorTest (f : X → J) (A : Region X) : Prop :=
  ∃ j, I.Below A (fun x => f x = j)

theorem denseColor (c : I.Closed J) (f : X → J) :
    I.Dense (I.colorTest f) := by
  intro A a
  have e : ∃ j, I.Pos (fun x => A x ∧ f x = j) := by
    apply Classical.byContradiction
    intro n
    have s : ∀ j, I.small (fun x => A x ∧ f x = j) :=
      fun j => Classical.byContradiction fun h => n ⟨j, h⟩
    exact a (I.down (fun x t => ⟨f x, t, rfl⟩) (c _ s))
  obtain ⟨j, p⟩ := e
  exact ⟨_, p, I.belowOf (fun _ t => t.1),
    j, I.belowOf (fun _ t => t.2)⟩

theorem oldColor {f : X → J} (h : Hits H (I.colorTest f)) :
    ∃ j, H.takes (fun x => f x = j) := by
  obtain ⟨_, b, j, k⟩ := h
  exact ⟨j, H.weaker b k⟩

/-!
## A sequence made after the choices

Why was it necessary for the entire sequence to belong to M? Suppose M is countable from outside, X is infinite in M and I contains all singletons. Enumerate X externally as x₀, x₁, and so on. Each complement of a singleton belongs to M and to U. The sequence of these complements has empty intersection. If M regards X as uncountable, this particular enumeration cannot belong to M. Even the sequence of complements would allow M to recover the enumeration by taking the unique omitted point at each stage.

This example takes place in the surrounding universe. The enumeration need not appear in the forcing extension M with G adjoined. It demonstrates that a universal quantifier over all sequences of old sets can have quite different meanings in three places, namely M, its forcing extension, and the universe in which we are studying them. Later we ask whether a new sequence of old functions in the extension can witness ill-foundedness. Theorem 55.1 alone cannot exclude one.

**Worked comparison.** In the quotient modulo Fin the identity function on ω has no fiber that can belong to U. The sequence of complements of its fibers is already in M. Here the failure occurs earlier. The ideal lacks countable completeness, so density of the test for this particular sequence fails. Each condition is infinite, none lies below a singleton and none lies below the empty intersection. Thus the demand has no positive witness at all.

**Exercise 55.1 · A failed color test.** Suppose every fiber of f is small. Prove that the demand to decide its exact value fails to be dense. Explain why failure of the demand concerns this particular coloring even if many other functions have a positive fiber.

**Hint.** Use the whole space as your starting condition.

**Solution.** A positive refinement deciding the value would lie below a small fiber. Proposition 50.1 would make that refinement small. The density requirement concerns refinements for a fixed f. Choosing a different coloring with a constant value changes the demand.
-/

theorem noColorDemand (f : X → J)
    (s : ∀ j, I.small (fun x => f x = j)) : ¬ I.Dense (I.colorTest f) := by
  intro d
  obtain ⟨_, p, _, j, k⟩ := d _ I.proper
  exact p (I.shrink k (s j))

/-!
**Exercise 55.2 · A relative witness.** Assume the generic filter takes A and f takes values in J on A. Suppose a total extension g of f has a color j chosen by the filter. Prove that the part of A on which f has value j belongs to the filter. Show that a different extension cannot change the chosen value.

**Hint.** Compare two extensions only where they agree.

**Solution.** Intersect A with the chosen fiber of g. This gives exactly the required part. For another extension g′ with chosen value k, intersect A with both chosen fibers. The resulting member of the filter has a point. At that point g and g′ agree, so j = k. Values assigned outside A have no effect on this calculation.
-/

theorem relativeColor {g : X → J} {j : J}
    (a : H.takes A) (p : H.takes (fun x => g x = j)) :
    H.takes (fun x => A x ∧ g x = j) := routeCap H a p

theorem extensionColor {g f : X → J} {j k : J}
    (a : H.takes A) (e : ∀ x, A x → g x = f x)
    (p : H.takes (fun x => g x = j)) (q : H.takes (fun x => f x = k)) :
    j = k := by
  obtain ⟨x, t, u, v⟩ := I.somePoint
    (H.valid (routeCap H a (routeCap H p q)))
  exact u.symm.trans ((e x t).trans v)

/-!
# 56. Taking an ultrapower with old functions

## What lives in the domain?

Fix the transitive ground model M and a generic filter G. The surrounding universe can see more functions on X than M does. To construct the generic ultrapower of M take exactly the functions in M with domain X. Their values are elements of M by transitivity. Write ⟦f⟧ for the class of f under the equivalence that f and g agree on a set in the induced ultrafilter U. Define ⟦f⟧ E ⟦g⟧ when the set of x at which f(x) belongs to g(x) is in U. Both test sets belong to M by separation. No decision about a new subset of X enters these definitions.

To see exactly what is needed for a quotient we use a type F of permitted names. A function called read evaluates a name at a point of X. There is no promise that every function is represented. Even the same function may have several names. The relation R on a type Y models the relation on values, which in the principal application is membership. For a general collection of names the proof below only produces a well-defined relation. Elementarity needs further hypotheses about the available names.

**Proposition 56.1.** Agreement on a member of the filter is an equivalence, and the proposed relation is independent of names.

**Proof.** For reflexivity use the whole space. For symmetry reverse an equality at each point. For transitivity take the intersection of two agreement sets. To test the relation after changing both names, intersect both agreement sets with the set on which the old relation holds. At every remaining point substitution gives the new relation. Interchange old and new names for the reverse implication. Even a filter with no decision property supports these arguments.
-/

variable {F : Type v} {Y : Type w} (read : F → X → Y)

def matching : Setoid F where
  r a b := H.takes (fun x => read a x = read b x)
  iseqv := {
    refl := fun _ => H.weaker (routeSpace H) (I.belowOf fun _ _ => rfl)
    symm := fun h => H.weaker h (I.belowOf fun _ t => Eq.symm t)
    trans := fun h k => H.weaker (routeCap H h k)
      (I.belowOf fun _ t => Eq.trans t.1 t.2) }

abbrev Names := Quotient (I.matching H read)

def name (a : F) : I.Names H read := Quotient.mk (I.matching H read) a

variable (R : Y → Y → Prop)

def test (a b : F) : Region X := fun x => R (read a x) (read b x)

theorem changeNames {a b c d : F}
    (u : H.takes (fun x => read a x = read c x))
    (v : H.takes (fun x => read b x = read d x))
    (h : H.takes (test read R a b)) : H.takes (test read R c d) := by
  apply H.weaker (routeCap H (routeCap H u v) h)
  apply I.belowOf
  intro x t
  unfold test
  rw [← t.1.1, ← t.1.2]
  exact t.2

def relation : I.Names H read → I.Names H read → Prop :=
  Quotient.lift₂ (fun a b => H.takes (test read R a b)) (by
    intro a b c d h k
    have u : H.takes (fun x => read a x = read c x) := h
    have v : H.takes (fun x => read b x = read d x) := k
    exact propext ⟨I.changeNames H read R u v,
      I.changeNames H read R
        (H.weaker u (I.belowOf fun _ t => Eq.symm t))
        (H.weaker v (I.belowOf fun _ t => Eq.symm t))⟩)

theorem readRelation (a b : F) :
    I.relation H read R (I.name H read a) (I.name H read b) ↔
    H.takes (test read R a b) := Iff.rfl

/-!
## Why the witnesses remain old

**Theorem 56.2.** For the full collection of ground functions, the map sending a to the class of the constant function with value a is elementary from M into its generic ultrapower.

**Proof.** For each fixed first-order formula and tuple of old functions form the set of indices where M satisfies the formula on their values. This set belongs to M. Indeed, for that fixed formula it is given by a separation instance interpreted in M. There is no need for a single truth predicate for all formulas inside M.

Proceed by induction on formulas. Atomic cases are the definitions of equality and E. Conjunction uses closure under intersections and upward closure. Negation uses the decision of the old truth set and exclusion of its complement when that set is chosen. For the existential case, if a name witnesses the formula in the quotient, the truth set for that witness is contained in the truth set for existence. Conversely suppose the truth set for existence is in U. In M, for each successful index take the least rank containing a witness, then the nonempty set of witnesses at that bounded rank. Replacement collects the required bounds and choice selects one witness at each successful index. Assign the empty set elsewhere. We have built a function in M. Its class witnesses existence by induction. Finally constant parameters give a truth set equal to X or the empty set, proving elementarity.

The witness calculation is the set-theoretic step that would fail for an arbitrary type F of names. For example, allow only constant functions with even natural values, with R the ordinary strict order on all natural numbers. Between the constant values 0 and 2 there is a witness in the ground order. No permitted function supplies such a witness. The code gives a separate implication below for the case in which a uniform witness can in fact be selected.
-/

theorem witnessName (P : X → Y → Prop)
    (choose : ∃ a, ∀ x, (∃ y, P x y) → P x (read a x))
    (h : H.takes (fun x => ∃ y, P x y)) :
    ∃ a, H.takes (fun x => P x (read a x)) := by
  obtain ⟨a, k⟩ := choose
  exact ⟨a, H.weaker h (I.belowOf k)⟩

/-!
## A sequence outside the model

Assume for simplicity that M is a transitive set model and evaluate well-foundedness in the extension M with G adjoined, using the usual interpretation there of the ultrapower of its ground universe. In a discussion from outside the extension we will say explicitly where a proposed sequence lives. Membership descent in the generic ultrapower is witnessed by a sequence of old functions fₙ for which each comparison set belongs to U. The list of functions need not be old. Choosing representatives of countably many classes is a use of choice. For the ultrapower of the universe one can take representatives of minimal rank first, so each subsequent choice is from a set.

It suffices to look for functions into the ordinals. Replace each f by the old function assigning to x the rank of f(x). Membership gives a strict decrease of ranks wherever the corresponding membership test succeeds. Hence every membership descent yields an ordinal descent in the quotient. Conversely strict order between ordinals is membership, so an ordinal descent is itself a membership descent.

**Exercise 56.1 · Lifting a descent.** Given an infinite descent of classes of permitted names, extract a sequence of permitted names whose successive relation tests are all taken by the filter. Prove the converse. Does either argument need U to decide complements?

**Hint.** Choose representatives simultaneously before looking at the successive comparisons.

**Solution.** Each class is represented by a name by construction of the quotient. Choose a sequence of such names for the sequence of classes. For every n rewrite the step using the representatives at n + 1 and n. The result is the required test. Conversely map the supplied sequence to classes and read the tests as relation steps. Neither direction uses the complement law.
-/

theorem descentNames :
    (∃ z : Nat → I.Names H read,
      ∀ n, I.relation H read R (z (n + 1)) (z n)) ↔
    ∃ a : Nat → F, ∀ n, H.takes (test read R (a (n + 1)) (a n)) := by
  constructor
  · rintro ⟨z, h⟩
    have rep : ∀ n, ∃ a, I.name H read a = z n := by
      intro n
      exact Quotient.exists_rep (z n)
    obtain ⟨a, e⟩ := Classical.skolem.mp rep
    refine ⟨a, fun n => ?_⟩
    apply (I.readRelation H read R _ _).mp
    rw [e, e]
    exact h n
  · rintro ⟨a, h⟩
    exact ⟨fun n => I.name H read (a n), h⟩

/-!
**Exercise 56.2 · Where descent fails.** Suppose R has no infinite descent on Y. Show that for a sequence of names with all successive tests in the filter, the demand of Theorem 55.1 for those tests must be missed by the filter. What conclusion follows when I is countably complete in M?

**Hint.** One common point in the tests is enough.

**Solution.** Meeting the demand gives a filter member contained in every test, so positivity supplies a point x. The values of the names at x form an infinite R-descent. In particular, for ground ordinal functions and a countably complete ideal, any descent in the generic ultrapower has to use a sequence of comparison sets absent from M. Otherwise the demand is ground-model dense and is met.
-/

theorem missingTest (ground : LargeCardinals.Measure.NoDescent R)
    (a : Nat → F)
    (h : ∀ n, H.takes (test read R (a (n + 1)) (a n))) :
    ¬ Hits H (I.testAll (fun n => test read R (a (n + 1)) (a n))) := by
  intro m
  obtain ⟨x, k⟩ := I.somePoint (H.valid (I.oldIntersection H m h))
  exact ground (fun n => read (a n) x) k

/-!
# 57. Precipitousness and a tree of decisions

## A ground test for a new sequence

An ideal I is **precipitous** if forcing with its positive quotient makes the generic ultrapower well founded. We use this term for proper countably complete ideals here. The assertion is required below every positive condition. A single generic extension with a well-founded ultrapower would not certify it. By Chapter 56 the bad event is the appearance of an infinite descending sequence of classes of ordinal functions.

We shall translate the bad event into a problem about a tree in the ground model. First some conventions. A partition of S modulo I is a maximal antichain below S, displayed by positive subsets of S. In a sequence of such partitions each cell on level n + 1 will have one designated parent at level n containing it literally. It cannot lie below two different parents, by positivity and incompatibility. A branch chooses a cell at each level consistently with these parent maps. Call the branch realized if some point of S belongs to every chosen cell. Only a single point is required.

**Theorem 57.1 · Partition criterion.** A proper countably complete ideal is precipitous exactly when, for every positive S and every sequence of refining partitions of S as above, some branch is realized in the ground model.

There are two different existential assertions nearby. Every generic filter through S picks a branch by Theorem 54.3. This does not ensure that the branch it picks is realized. The criterion asks for some realized branch, which can be quite different from the generic one.

## From missing points to decreasing ranks

Suppose a sequence of partitions in the ground model has no realized branch. Form the set of triples consisting of a level n, a cell at that level and a point of that cell. A triple has a successor when one moves to a child while keeping the point fixed. An infinite succession would give a realized branch, extending backwards through the finitely many parents if necessary. By dependent choice the successor relation, oriented with successors smaller, is well founded. Indeed any nonempty set with no terminal triple would give an infinite succession by repeatedly choosing a successor within the set.

Assign each triple its ordinal rank by well-founded recursion. The rank is the supremum of the ranks of all successor triples increased by one, with value zero for a terminal triple. For each cell make a function on X assigning this rank at points of the cell and zero elsewhere. These are old functions. Along a parent edge the child function is strictly smaller at every point of the child.

Take a generic filter through S. On each level it chooses one cell, consistently with the parent maps. Every comparison of the corresponding rank functions succeeds on at least the whole child cell, which belongs to U. This produces the forbidden descent. The construction explains why it would be insufficient merely to require an infinite branch. The ranks are attached to cells together with points.

Our formal model allows the type of indices to vary with the level. A System contains the cells and parent maps. Its separate Nested property demands actual containment. The relation R will play the role of strict comparison of ranks. Lean checks how cellwise comparisons become a descent in a filter. The existence of ordinal ranks is the set-theoretic recursion just given.
-/

structure System (X : Type u) (L : Nat → Type v) where
  cell : ∀ n, L n → Region X
  parent : ∀ n, L (n + 1) → L n

variable {L : Nat → Type v} (T : System X L)

def Nested : Prop :=
  ∀ n i x, T.cell (n + 1) i x → T.cell n (T.parent n i) x

def Branch (b : ∀ n, L n) : Prop :=
  ∀ n, T.parent n (b (n + 1)) = b n

def Realized : Prop :=
  ∃ b : ∀ n, L n, Branch T b ∧ ∃ x, ∀ n, T.cell n (b n) x

variable (rank : ∀ n, L n → X → Y)

def Drops : Prop :=
  ∀ n i x, T.cell (n + 1) i x →
    R (rank (n + 1) i x) (rank n (T.parent n i) x)

theorem takenDescent (d : Drops R T rank) (b : ∀ n, L n)
    (path : Branch T b) (picked : ∀ n, H.takes (T.cell n (b n))) :
    ∀ n, H.takes (fun x => R (rank (n + 1) (b (n + 1)) x)
      (rank n (b n) x)) := by
  intro n
  apply H.weaker (picked (n + 1))
  apply I.belowOf
  intro x t
  have k := d n (b (n + 1)) x t
  rw [path n] at k
  exact k

/-!
## From a name for a descent to partitions

For the reverse implication we state the forcing input explicitly. A name describes an object of a generic extension by ground data. A condition forces a statement when it guarantees that statement in the forcing interpretation. We use the forcing theorem and maximum principle in the following forms. If well-foundedness fails in some generic extension, some condition S and a ground name for a sequence witness the forced failure. Stronger conditions preserve forced assertions. For a name forced to denote an old object, conditions deciding its value are dense below the condition making that assertion. For ordinal functions one may first bound the ranks of possible values using the rank of the name, so the candidates form a set. These facts about the forcing language are hypotheses for the proof here. A construction of its semantics is beyond this part.

By Chapter 56 we can take the name to list old ordinal functions representing a descent. Work in the ground model. Below S take a maximal antichain deciding the first representative. For each member choose a positive representative literally inside S by Exercise 50.2. Label the member by the function it decides.

Inductively, below each cell A on level n take a maximal antichain deciding the next function. Suppose such a decision below A gives the next function g, while the label of A is f. Its deciding condition forces the set of points where g(x) is less than f(x) to belong to U. A condition forcing membership of a ground set B in U lies below B. Otherwise its positive difference from B would force the opposite answer. We may thus intersect the deciding condition with A and with the successful comparison set while keeping its class. The new representative is literally contained in its parent and the inequality holds at every point of it.

The union of these families is a maximal antichain below S. Conditions below different parents are incompatible. Any positive condition below S can first be strengthened below a compatible parent and then below a compatible child. This proves maximality. The recursion can be made in the ground model by fixing choice functions for the sets of candidate antichains and labels. A point in a realized branch would now supply an infinite decreasing sequence of actual ordinals. No such branch exists. This proves the converse with the stated forcing input.

In the next declaration the branches and labels are arbitrary. The theorem checks the contradiction for every relation with no infinite descent. In particular it works for ordinal labels bounded by any one ordinal, as these labels are since the tree of cells and its pointwise labels form a set.
-/

theorem noRealization (ground : LargeCardinals.Measure.NoDescent R)
    (d : Drops R T rank) : ¬ Realized T := by
  rintro ⟨b, path, x, all⟩
  apply ground (fun n => rank n (b n) x)
  intro n
  have h := d n (b (n + 1)) x (all (n + 1))
  rw [path n] at h
  exact h

/-!
## A check on the quantifiers

Take I dual to a countably complete ultrafilter. Every positive set is large, so a partition has only one member. The sequence of these members has a large intersection. Thus the criterion holds. At the other extreme, dropping maximality would make the proposed test fail even for the ideal consisting only of the empty set on ω. Take one cell at each level, namely the successive tails of ω. No branch has a point in common. These singleton families cease to be maximal as soon as a point has been removed. A condition consisting of that point cannot be refined into the proposed cell.

**Exercise 57.1 · Coherent choices.** Suppose a filter chooses at least one cell on each level of a nested system of antichains. Prove it makes a coherent choice of a branch. Specify exactly where choice is used.

**Hint.** The cell at the next level determines a parent already accepted by the filter.

**Solution.** Select one accepted cell at every level. The selected index is unique by the antichain property, so unique choice suffices. In the code the general selection principle packages the selections as a dependent function. Containment puts the parent of each chosen cell in the filter. Uniqueness identifies that parent with the selected cell at the preceding level.
-/

theorem chosenPath (nest : Nested T) (anti : ∀ n, I.Anti (T.cell n))
    (m : ∀ n, ∃ i, H.takes (T.cell n i)) :
    ∃ b : ∀ n, L n, Branch T b ∧ ∀ n, H.takes (T.cell n (b n)) := by
  let b := fun n => Classical.choose (m n)
  have e : ∀ n, H.takes (T.cell n (b n)) :=
    fun n => Classical.choose_spec (m n)
  refine ⟨b, ?_, e⟩
  intro n
  exact I.parentIndex H (T.parent n) (fun i => I.belowOf (nest n i))
    (anti n) (e (n + 1)) (e n)

/-!
**Exercise 57.2 · Two refinements at once.** A deciding condition C lies below the parent A and the comparison set B. Verify that one can arrange both literal containments without disturbing the class. Explain why mere positivity of the intersection would be less useful.

**Hint.** First form a single comparison target.

**Solution.** The meet property gives C ≤ A ∩ B. Replace C by C ∩ (A ∩ B) using Exercise 50.2. This preserves the class, hence also every compatibility with a test condition. A smaller positive subset in a different class could destroy maximality by leaving a positive remainder no longer compatible with any cell.
-/

theorem exactDecision (h : I.Below C A) (k : I.Below C B) :
    ∃ D, I.Same C D ∧ (∀ x, D x → A x) ∧ (∀ x, D x → B x) :=
  ⟨cap C (cap A B), I.actualPart ((I.belowCap _ _ _).mpr ⟨h, k⟩),
    fun _ t => t.2.1, fun _ t => t.2.2⟩

/-!
# 58. Saturation bounds the width of the tree

## Separating overlapping cells

How can one find a point common to a branch of countably many partitions? There is an easy answer when the cells on each level are literally disjoint, the children lie inside their parents, and each level covers all of S except for a small error. By countable completeness, some point of S escapes the union of these errors. At every level there is exactly one cell containing it. Its parent contains it too, so the choices constitute a branch. The work is to secure literal disjointness while preserving maximality.

For a cardinal λ an ideal is **λ-saturated** when there is no antichain of size λ in its positive quotient. By choice this says that every antichain has size less than λ. In applications an ideal on κ is often called saturated when it is κ⁺-saturated, where κ⁺ denotes the least cardinal greater than κ. We include the size explicitly. For instance, the ideal of sets missing a fixed infinite subset Y has a quotient isomorphic to the power set of Y. The singletons give an antichain of size the cardinality of Y. No larger antichain is possible since one can select distinct points of Y from its members.

**Lemma 58.1.** If I is κ-complete and an antichain has size at most κ, it has pairwise disjoint representatives, each contained in its original representative.

**Proof.** Index the representatives Wᵢ by an initial ordinal at most κ. From Wᵢ delete every point that belongs to an earlier Wⱼ. The set removed is the union of the intersections of Wᵢ with those earlier sets. Each intersection is small by incompatibility. There are fewer than κ earlier indices for every i, even when the whole list has length κ. Thus the removed set is small. The new sets give the same classes and are pairwise disjoint, since a point retained at a later stage was absent from all earlier original sets.

The proof uses an ordering with short initial segments. Listing a family of size κ in order type κ + 1 could invalidate the argument at its last index. We state the exact closure hypothesis in Lean using the type of earlier indices. No regularity of κ is needed for this calculation.
-/

variable (before : J → J → Prop)

def trim (W : J → Region X) (i : J) : Region X :=
  fun x => W i x ∧ ∀ j, before j i → ¬ W j x

theorem trimPart (i : J) (x : X) (h : trim before W i x) : W i x :=
  h.1

theorem trimDisjoint (total : ∀ i j, i ≠ j → before i j ∨ before j i)
    (i j : J) (n : i ≠ j) (x : X) :
    ¬ (trim before W i x ∧ trim before W j x) := by
  rintro ⟨a, b⟩
  cases total i j n with
  | inl h => exact b.2 i h a.1
  | inr h => exact a.2 j h b.1

theorem trimPreserves (irr : ∀ i, ¬ before i i)
    (short : ∀ i, I.Closed {j // before j i}) (anti : I.Anti W)
    (i : J) : I.Same (W i) (trim before W i) := by
  let E := fun j : {j // before j i} => cap (W i) (W j.val)
  have each : ∀ j, I.small (E j) := by
    intro j
    have ne : i ≠ j.val := by
      intro e
      have t : before j.val i := j.property
      rw [← e] at t
      exact irr i t
    exact Classical.byContradiction fun p =>
      anti.2 i j.val ne ((I.compatibleTest _ _).mpr p)
  refine ⟨?_, I.belowOf (trimPart before i)⟩
  apply I.down _ (short i E each)
  intro x t
  apply Classical.byContradiction
  intro n
  exact t.2 ⟨t.1, fun j r s => n ⟨⟨j, r⟩, t.1, s⟩⟩

/-!
## A realization theorem

**Theorem 58.2.** Let κ be uncountable. Every proper κ-complete, κ⁺-saturated ideal is precipitous.

**Proof.** Work in the ground model with S and its refining partitions as in Theorem 57.1. Every level has at most κ cells. Apply Lemma 58.1 at level zero. At the next level disjointify the cells and intersect each new cell with the already corrected representative of its designated parent. This second operation preserves its class because the child lay below that parent modulo I. Repeat the procedure at each finite level. The resulting cells are positive subsets of the original cells, pairwise disjoint on their level and nested literally.

At any one level, the remainder of S outside the corrected cells is small. Otherwise that positive remainder would be incompatible with every cell of a maximal antichain, since the corrections preserved their classes. This use of maximality avoids taking a union of κ many small errors. We need to remove just one small remainder per level. The countable union of the remainders is small because κ is uncountable. A point in what remains chooses the required branch. The corrected cells were subsets of the original cells with the same parent designations, so this realizes a branch of the given system. Apply Theorem 57.1.

The code below isolates the last step. The hypothesis loss is the smallness of the one remainder on each level. The theorem produces both the sequence of indices and the common point, without postulating a global list of chosen cells.
-/

def Separate : Prop :=
  ∀ n i j x, T.cell n i x → T.cell n j x → i = j

theorem realizeSeparated (nest : Nested T) (sep : Separate T)
    (c : I.Closed Nat) (s : I.Pos A)
    (loss : ∀ n, I.small (diff A (collect (T.cell n)))) : Realized T := by
  let E := fun n => diff A (collect (T.cell n))
  have p : I.Pos (diff A (collect E)) :=
    I.cutByBig s (B := out (collect E))
      (I.down (fun _ t => Classical.byContradiction t) (c E loss))
  obtain ⟨x, a, h⟩ := I.somePoint p
  have each : ∀ n, ∃ i, T.cell n i x :=
    fun n => Classical.byContradiction fun k => h ⟨n, a, k⟩
  let b := fun n => Classical.choose (each n)
  have mem : ∀ n, T.cell n (b n) x :=
    fun n => Classical.choose_spec (each n)
  exact ⟨b, fun n => sep n _ _ x (nest n _ x (mem (n + 1))) (mem n),
    x, mem⟩

/-!
## Another effect of the same width bound

**Proposition 58.3.** Under the hypotheses of Theorem 58.2 the quotient Boolean algebra is complete, meaning that every family of classes has a supremum.

**Proof.** For a family B of classes consider the demand that a condition either lie below some member of B or be incompatible with every nonzero member of B. This is dense. If compatibility with one member is possible, take a common strengthening. Take a maximal antichain inside this dense demand as in Chapter 54. Disjointify it by Lemma 58.1. Color its cells white when they lie below a member of B and black otherwise. Let U be the union of the white representatives. Each black cell is disjoint from U as an actual set.

If some member b of B failed to lie below q(U), its positive part outside U would be compatible with a cell of our maximal antichain. That cell cannot be white, since white cells are contained in U. It cannot be black, since then it would be incompatible with b. Thus q(U) bounds B. If c is any upper bound of B and the part of q(U) outside c were positive, a cell compatible with this part would have to be white. But each white cell lies below c, a contradiction. This proves leastness.

The argument never forms a union of an arbitrary collection of representatives of the input B. Taking such a union can fail even for a complete two-element quotient, as Exercise 51.2 shows. Disjoint representatives of a carefully chosen maximal antichain are what make the calculation work.

Lean treats an arbitrary family of classes by a family V of representatives. It verifies the density argument and constructs a least upper bound from any predense, disjoint family W deciding the demand. The selection of a maximal antichain and the bound on its size are the set-theoretic inputs above. The deciding property survives the replacement by equivalent representatives because order and compatibility depend only on the classes.
-/

variable {K : Type w}

def decidesFamily (V : K → Region X) (A : Region X) : Prop :=
  (∃ k, I.Below A (V k)) ∨ ∀ k, ¬ I.Compatible A (V k)

theorem denseFamily (V : K → Region X) : I.Dense (I.decidesFamily V) := by
  intro A a
  by_cases h : ∃ k, I.Compatible A (V k)
  · obtain ⟨k, B, p, u, v⟩ := h
    exact ⟨B, p, u, Or.inl ⟨k, v⟩⟩
  · exact ⟨A, a, I.selfBelow A, Or.inr fun k t => h ⟨k, t⟩⟩

theorem stableDecision (V : K → Region X)
    (h : I.decidesFamily V A) (k : I.Below B A) : I.decidesFamily V B := by
  rcases h with ⟨j, t⟩ | n
  · exact Or.inl ⟨j, I.through k t⟩
  · exact Or.inr fun j t => n j (I.weakenCompatible t k)

theorem supremumByCells (V : K → Region X) (p : I.Predense W)
    (disjoint : ∀ i j x, W i x → W j x → i = j)
    (d : ∀ j, I.decidesFamily V (W j)) :
    ∃ U, (∀ k, I.Below (V k) U) ∧
      ∀ B, (∀ k, I.Below (V k) B) → I.Below U B := by
  let white := fun j => ∃ k, I.Below (W j) (V k)
  let U := fun x => ∃ j, W j x ∧ white j
  refine ⟨U, ?_, ?_⟩
  · intro k
    apply Classical.byContradiction
    intro bad
    obtain ⟨j, h⟩ := p (diff (V k) U) bad
    have a := (I.compatibleTest _ _).mp h
    cases d j with
    | inl w =>
      obtain ⟨x, t, b⟩ := I.somePoint a
      exact t.2 ⟨j, b, w⟩
    | inr n =>
      exact n k ⟨_, a, I.belowOf (fun _ t => t.2),
        I.belowOf (fun _ t => t.1.1)⟩
  · intro B upper
    apply Classical.byContradiction
    intro bad
    obtain ⟨j, h⟩ := p (diff U B) bad
    have a := (I.compatibleTest _ _).mp h
    obtain ⟨x, ⟨⟨i, u, k, w⟩, _⟩, v⟩ := I.somePoint a
    have e := disjoint i j x u v
    subst i
    have t := I.through w (upper k)
    exact a (I.down (fun _ z => ⟨z.2, z.1.2⟩) t)

/-!
**Exercise 58.1 · Synchronizing a child.** A child C has already been trimmed to D with D ≡ C. Its parent A has been trimmed to B with A ≡ B. Assuming C ≤ A, show that D ∩ B represents C. Explain how this avoids a possible failure of literal nesting.

**Hint.** First verify D ≤ B.

**Solution.** The chain D ≤ C ≤ A ≤ B gives D ≤ B. Hence D ∩ B represents D and therefore C. A point in D may have been removed from the original parent when resolving an overlap with another parent. Intersecting D with B removes exactly these potential violations.
-/

theorem repairChild (u : I.Same C D) (v : I.Same A B)
    (k : I.Below C A) : I.Same C (cap D B) :=
  I.chainSame u (I.actualPart (I.through u.2 (I.through k v.1)))

/-!
**Exercise 58.2 · Detecting an upper bound.** Let W be predense. Assume that for every j, either Wⱼ is incompatible with A or Wⱼ ≤ B. Prove A ≤ B. How does this reprove the leastness step in Proposition 58.3?

**Hint.** Test the part of A outside B against the family W.

**Solution.** If that part were positive, a common strengthening with some Wⱼ would lie below A. Hence this Wⱼ must lie below B. The strengthening would then lie below B and its complement, which is impossible. For leastness take A to be the union of the white cells. The black cells are incompatible with A and the white cells lie below every proposed upper bound.
-/

theorem detectBound (p : I.Predense W)
    (h : ∀ j, ¬ I.Compatible (W j) A ∨ I.Below (W j) B) :
    I.Below A B := by
  apply Classical.byContradiction
  intro n
  obtain ⟨j, S, s, d, w⟩ := p (diff A B) n
  cases h j with
  | inl k => exact k ⟨S, s, w, I.through d (I.belowOf fun _ t => t.1)⟩
  | inr k =>
    have f := (I.belowCap B (out B) S).mpr
      ⟨I.through w k, I.through d (I.belowOf fun _ t => t.2)⟩
    exact (I.upward s f) (I.negligible fun _ t => t.2 t.1)

/-!
# 59. Pressing down before and after forcing

## One exception per earlier index

Suppose κ is a regular uncountable cardinal and I is a κ-complete ideal on κ containing all singletons. In particular every bounded subset is small. We want to control functions f such that f(α) is less than α for all α in a positive set S. Such functions are called regressive on S. A regressive function may have κ many values, so the ordinary color argument of Chapter 55 is insufficient.

For a sequence of sets Eᵢ indexed by i less than κ, its diagonal union consists of the α for which α belongs to Eᵢ for some i less than α. Call I **normal** if diagonal unions of sequences of small sets are small. The restriction i less than α is crucial. For the sequence of singletons Eᵢ containing just i, the ordinary union is all of κ whereas the diagonal union is empty.

**Theorem 59.1.** Normality is equivalent to the following pressing down property. Every function regressive on a positive set has a positive constant part there.

**Proof.** If every fiber on S were small, form the sequence of these small fibers. Its diagonal union contains S since for each α in S the index f(α) is earlier than α. This contradicts normality. Conversely, if a diagonal union of small sets were positive, choose for each point of the union an earlier index witnessing membership. Extend the resulting function arbitrarily away from the union. A positive constant part would be a positive subset of one small set. This contradiction proves normality.

The abstract proof below also works with a relation r expressing which indices are eligible at each point. In the reverse direction no default point of X is needed. The point itself is an available output when there is no witness.
-/

variable (r : X → X → Prop)

def diagonalUnion (E : X → Region X) : Region X :=
  fun x => ∃ i, r i x ∧ E i x

def Normal : Prop :=
  ∀ E : X → Region X, (∀ i, I.small (E i)) → I.small (diagonalUnion r E)

def Press : Prop :=
  ∀ S, I.Pos S → ∀ f : X → X, (∀ x, S x → r (f x) x) →
    ∃ i, I.Pos (fun x => S x ∧ f x = i)

theorem pressFromNormal (n : I.Normal r) : I.Press r := by
  intro S s f reg
  apply Classical.byContradiction
  intro bad
  have small : ∀ i, I.small (fun x => S x ∧ f x = i) :=
    fun i => Classical.byContradiction fun p => bad ⟨i, p⟩
  exact s (I.down (fun x h => ⟨f x, reg x h, h, rfl⟩) (n _ small))

theorem normalFromPress (p : I.Press r) : I.Normal r := by
  intro E small
  apply Classical.byContradiction
  intro pos
  have avail : ∀ x, ∃ i, diagonalUnion r E x → r i x ∧ E i x := by
    intro x
    by_cases h : diagonalUnion r E x
    · obtain ⟨i, t⟩ := h
      exact ⟨i, fun _ => t⟩
    · exact ⟨x, fun k => False.elim (h k)⟩
  obtain ⟨f, h⟩ := Classical.skolem.mp avail
  obtain ⟨i, a⟩ := p _ pos f (fun x s => (h x s).1)
  apply a
  apply I.down _ (small i)
  intro x t
  rw [← t.2]
  exact (h x t.1).2

/-!
## The least normal ideal containing all bounded sets

A club in κ is a closed unbounded set, where closed means containing every nonzero limit below κ at which the set is unbounded. A set is stationary if it meets every club, and nonstationary otherwise. Write NS for the family of nonstationary sets.

**Proposition 59.2.** NS is a proper normal κ-complete ideal and every normal ideal as above contains it.

**Proof.** First intersect a nonempty family of fewer than κ clubs. Closedness is inherited. To exceed a bound b choose for each club its next point above b, and let the new bound be the supremum of the chosen points. Repeat for ω steps. Every bound and their supremum δ lie below κ by regularity. The chosen points in each club approach δ, so δ belongs to every club. For an empty family take the entire space. Taking complements yields closure of NS under unions of fewer than κ sets. Tails show that bounded sets are nonstationary, and κ itself meets every club.

For normality let Cᵢ be a club disjoint from each small set Eᵢ of a given sequence in NS. The diagonal intersection consists of α belonging to Cᵢ for every i less than α. It is closed. At a limit point δ and any fixed i less than δ, the diagonal intersection above i supplies cofinally many points of Cᵢ below δ. For unboundedness, start above a proposed bound and choose each next ordinal strictly larger and in every Cᵢ indexed at or below the current ordinal. The preceding intersection argument allows this choice. At the supremum of the ω steps, each earlier club contains a tail of the sequence, so contains the supremum. This diagonal club misses the diagonal union of the exceptional sets.

Finally let C be any club. If its complement were positive for I, remove the bounded initial segment through the first point of C. On the remaining points α of the complement take f(α) to be the supremum of C below α. This is strictly below α by closedness and the fact that α is outside C. Each fiber is bounded, since once we pass a club point above a proposed value the supremum must be larger. Theorem 59.1 gives a contradiction. Thus every subset of the complement is small for I.

The proof establishes normality of NS in ZFC. It makes no claim of saturation or precipitousness for NS. A useful contrasting example is the ideal of bounded sets on κ. On the unbounded set of successor ordinals the predecessor function is regressive with singleton fibers. The bounded ideal fails the pressing down test.

To separate the ordinal arguments from the ideal laws, Lean takes a family of club tests with the intersection properties proved above. It constructs the nonstationary ideal and verifies closure and normality. For minimality the inputs are unboundedness of the tests, smallness of bounded sets and the two facts about the supremum below a point. Beyond an initial bound and outside the club it is strictly earlier, and no earlier club point exceeds it. The last proof uses these two facts to bound every fiber.
-/

structure ClubFamily (X : Type u) where
  club : Demand X
  space : club (fun _ => True)
  inhabited : ∀ C, club C → ∃ x, C x
  both : ∀ A B, club A → club B → club (cap A B)

variable (F₀ : ClubFamily X)

def stationaryIdeal : Ideal X where
  small A := ∃ D, F₀.club D ∧ ∀ x, D x → ¬ A x
  empty := ⟨_, F₀.space, fun _ _ t => t⟩
  down := by
    rintro A B h ⟨D, d, miss⟩
    exact ⟨D, d, fun x k a => miss x k (h x a)⟩
  join := by
    rintro A B ⟨C, c, u⟩ ⟨D, d, v⟩
    exact ⟨_, F₀.both _ _ c d,
      fun x t k => k.elim (u x t.1) (v x t.2)⟩
  proper := by
    rintro ⟨C, c, n⟩
    obtain ⟨x, t⟩ := F₀.inhabited C c
    exact n x t trivial

theorem clubWitnesses (E : J → Region X)
    (h : ∀ j, (stationaryIdeal F₀).small (E j)) :
    ∃ D : J → Region X,
      ∀ j, F₀.club (D j) ∧ ∀ x, D j x → ¬ E j x :=
  Classical.skolem.mp h

theorem nonstationaryClosed
    (inter : ∀ D : J → Region X, (∀ j, F₀.club (D j)) → F₀.club (common D)) :
    (stationaryIdeal F₀).Closed J := by
  intro E h
  obtain ⟨D, d⟩ := clubWitnesses F₀ E h
  refine ⟨_, inter D (fun j => (d j).1), ?_⟩
  rintro x t ⟨j, k⟩
  exact (d j).2 x (t j) k

def clubDiagonal (D : X → Region X) : Region X :=
  fun x => ∀ i, r i x → D i x

theorem nonstationaryNormal
    (diag : ∀ D : X → Region X,
      (∀ i, F₀.club (D i)) → F₀.club (clubDiagonal r D)) :
    (stationaryIdeal F₀).Normal r := by
  intro E h
  obtain ⟨D, d⟩ := clubWitnesses F₀ E h
  refine ⟨_, diag D (fun i => (d i).1), ?_⟩
  rintro x t ⟨i, k, s⟩
  exact (d i).2 x (t i k) s

theorem leastNormal (n : I.Normal r)
    (bounded : ∀ b, I.small (fun x => ¬ r b x))
    (unbounded : ∀ C, F₀.club C → ∀ i, ∃ c, C c ∧ r i c)
    (sup : ∀ C, F₀.club C → ∃ b, ∃ f : X → X,
      ∀ x, r b x → ¬ C x →
        r (f x) x ∧ ∀ c, C c → r c x → ¬ r (f x) c)
    (h : (stationaryIdeal F₀).small A) : I.small A := by
  obtain ⟨D, d, miss⟩ := h
  obtain ⟨b, f, bound⟩ := sup _ d
  apply Classical.byContradiction
  intro p
  have a := I.cutByBig (B := fun x => r b x) p (bounded b)
  have t (x) (k : A x ∧ r b x) :=
    bound x k.2 (fun u => miss x u k.1)
  obtain ⟨i, q⟩ := I.pressFromNormal r n _ a f (fun x k => (t x k).1)
  obtain ⟨c, u, v⟩ := unbounded _ d i
  apply q
  apply I.down _ (bounded c)
  intro x k z
  apply (t x k.1).2 c u z
  rw [k.2]
  exact v

/-!
## What the generic filter receives

**Proposition 59.3.** Let f be a ground function regressive on a ground set S that belongs to the generic filter. If I is normal, then U contains a constant part of f inside S.

**Proof.** For each condition A either A ∩ S is small or it is positive. In the latter case press down on A ∩ S to obtain a positive strengthening on which f is constant. This makes a global dense demand, with incompatibility with S as the other allowed answer. The generic filter cannot give the incompatibility answer. Upward closure puts the selected fiber in U. Intersect with S to conclude. This step passes from the positive fiber supplied by normality to a fiber actually selected by the filter. A single use of Theorem 59.1 on S would not justify the passage.
-/

def localColor (A : Region X) (f : X → X) (B : Region X) : Prop :=
  ¬ I.Compatible B A ∨ I.colorTest f B

theorem denseRegressive (n : I.Normal r) (f : X → X)
    (reg : ∀ x, A x → r (f x) x) : I.Dense (I.localColor A f) := by
  intro B b
  by_cases h : I.Compatible B A
  · have p := (I.compatibleTest _ _).mp h
    obtain ⟨i, t⟩ := I.pressFromNormal r n _ p f (fun x k => reg x k.2)
    exact ⟨_, t, I.belowOf (fun _ k => k.1.1),
      Or.inr ⟨i, I.belowOf (fun _ k => k.2)⟩⟩
  · exact ⟨B, b, I.selfBelow B, Or.inl h⟩

theorem takesRegressive (a : H.takes A) (f : X → X)
    (h : Hits H (I.localColor A f)) :
    ∃ i, H.takes (fun x => A x ∧ f x = i) := by
  obtain ⟨_, b, k | k⟩ := h
  · obtain ⟨S, s, u, v⟩ := H.directed b a
    exact False.elim (k ⟨S, H.valid s, u, v⟩)
  · obtain ⟨i, j⟩ := k
    exact ⟨i, routeCap H a (H.weaker b j)⟩

/-!
**Exercise 59.1 · Restriction and normality.** Show that localizing a normal ideal to a positive set preserves normality. Must the chosen set be large?

**Hint.** Intersect the diagonal union with the chosen set and move the intersection into the rows.

**Solution.** If Eᵢ is small in the restriction to A, then A ∩ Eᵢ is small for I. The diagonal union of these intersections is small by normality. It contains every point of A in the diagonal union of the original Eᵢ. This is exactly the test for smallness in the restriction. Positivity of A guarantees properness and no additional largeness assumption is needed.
-/

theorem localNormal (n : I.Normal r) (a : I.Pos A) :
    (I.localize a).Normal r := by
  intro E h
  apply I.down _ (n (fun i => cap A (E i)) h)
  rintro x ⟨t, i, k, s⟩
  exact ⟨i, k, t, s⟩

/-!
**Exercise 59.2 · A diagonal obstruction.** Suppose S is positive and f is one-to-one on S and regressive there. Prove that I cannot be normal if all singletons are small.

**Hint.** Investigate what a positive fiber of f on S would contain.

**Solution.** A positive fiber has a point x. Injectivity on S puts every other point of that fiber in the singleton of x, which is small. This contradicts the conclusion of pressing down. Applied to the predecessor map it gives the obstruction above.
-/

theorem injectiveObstruction (s : I.Pos A) (f : X → X)
    (reg : ∀ x, A x → r (f x) x)
    (inj : ∀ x y, A x → A y → f x = f y → x = y)
    (single : ∀ x, I.small (fun y => y = x)) : ¬ I.Normal r := by
  intro n
  obtain ⟨i, p⟩ := I.pressFromNormal r n _ s f reg
  obtain ⟨x, a, e⟩ := I.somePoint p
  exact p (I.down (fun y t => inj y x t.1 a (t.2.trans e.symm)) (single x))

/-!
# 60. Reading an embedding from a generic choice

## Which ordinal moves first?

Put the ingredients together. Work in a ground model M of ZFC. Let κ be regular uncountable there, let I be a proper κ-complete ideal on κ containing the singletons, and suppose I is precipitous. A generic filter G gives an ultrafilter U on the ground subsets. By precipitousness and extensionality the generic ultrapower can be collapsed to a transitive model N in the extension. Extensionality follows from elementarity. For an ultrapower of a whole universe the relation is set-like because all predecessors of the class of f have representatives whose values lie in the union of the range of f together with a fixed default value. Indeed, any representative of a predecessor can be changed to that default wherever its membership test fails. The collapse therefore works as in Chapter 13. Write j for the resulting elementary map.

**Theorem 60.1.** The critical point of j is κ. If I is normal, the class of the identity function collapses to κ itself. In this case, for each ground subset A of κ, A belongs to U exactly when κ belongs to j(A).

**Proof.** Use induction on α less than κ. Every element of j(α) is represented by a ground function taking values in α on a member of U. For α zero this is impossible. Otherwise modify the function off that member to take value zero, obtaining an old function into α. The modification is old because the successful membership set is defined by the old function and α. Corollary 55.2 makes the modified function constant on a member of U. Thus every element of j(α) is j(β) for some β less than α. Conversely all those images belong to j(α). By induction they are precisely the ordinals below α, proving j(α) = α.

The identity function represents an ordinal below j(κ). It lies above each constant β less than κ since the tail above β has small complement. Thus it collapses to an ordinal at least κ, and j(κ) exceeds κ. This proves the critical point assertion.

Under normality a representative below the identity takes values less than its input on a member of U. Make it a function on κ with values in κ by assigning zero elsewhere, using the old set of successful comparisons. Proposition 59.3 makes it constant on a member of U. Consequently the predecessors of the identity class are exactly the old constants below κ. Its collapse is κ. Finally the membership test between the identity and the constant function with value A asks whether the set of indices belonging to A is chosen. This set is A itself.

The Lean statements below record the two comparisons around the identity without constructing a universe of sets. The hypothesis tails is checked mathematically by the closure and singleton assumptions. The demand used for the second comparison is dense by Proposition 59.3 under normality. In the formal statements R is replaced by the earlier-index relation r.
-/

theorem identityAbove
    (tails : ∀ i, I.Big (fun x => r i x)) (i : X) :
    H.takes (fun x => r i x) :=
  routeBig H (tails i)

theorem identityPredecessor (f : X → X)
    (lower : H.takes (fun x => r (f x) x))
    (m : Hits H (I.localColor (fun x => r (f x) x) f)) :
    ∃ i, H.takes (fun x => f x = i) := by
  obtain ⟨i, t⟩ := I.takesRegressive H lower f m
  exact ⟨i, H.weaker t (I.belowOf fun _ z => z.2)⟩

/-!
## Changing the space of indices

There is a second way to get an ultrafilter from the generic embedding. Suppose π maps X to J and belongs to the ground model. Write π⁻¹B for the inverse image of B. Define the projected ideal K on J by declaring B small when its inverse image is I-small. Every Boolean operation commutes with inverse image. This proves the ideal laws and gives an injective Boolean map from the quotient for K into the quotient for I, taking q(B) to the class of its inverse image. Indeed the comparison of two classes on J is exactly the comparison of the two inverse images.

Define V on the old subsets of J by taking B when U takes its inverse image. The same inverse-image identities show that V is an ultrafilter and omits K. When the generic ultrapower is well founded, write s for the collapse of the class of π. Then B belongs to V exactly when s belongs to j(B). This equation is sometimes called the seed description of the ultrafilter. The seed specifies which point in the larger set j(J) tests the old subsets. The identity calculation was its first example.
-/

variable (π : X → J)

def pull (B : Region J) : Region X := fun x => B (π x)

def project : Ideal J where
  small B := I.small (pull π B)
  empty := I.empty
  down h s := I.down (fun x t => h (π x) t) s
  join a b := I.join a b
  proper := I.proper

theorem comparePull (B C : Region J) :
    (I.project π).Below B C ↔ I.Below (pull π B) (pull π C) := Iff.rfl

theorem faithfulPull (B C : Region J) :
    I.q (pull π B) = I.q (pull π C) ↔
    (I.project π).q B = (I.project π).q C := by
  rw [I.sameClass, (I.project π).sameClass]
  exact Iff.rfl

def imageRoute : (I.project π).Route where
  takes B := H.takes (pull π B)
  starts := ⟨fun _ => True, routeSpace H⟩
  valid t := H.valid t
  weaker t h := H.weaker t h
  directed := by
    intro B C b c
    exact ⟨cap B C, routeCap H b c,
      (I.project π).belowOf fun _ t => t.1,
      (I.project π).belowOf fun _ t => t.2⟩

theorem seedTest (B : Region J) :
    (I.imageRoute H π).takes B ↔ H.takes (fun x => B (π x)) := Iff.rfl

/-!
## Why an injection is not enough for genericity

One might conclude that the projected filter must be generic for K. Here is an explicit failure. This example concerns arbitrary ideals, so we temporarily drop the large cardinal assumptions. In the ground model take a free ultrafilter V on ω. Put two copies of ω side by side, and project both copies to ω by forgetting the copy label. For a subset of the two copies write A₀ and A₁ for its sections. Declare A small if A₀ is finite and A₁ is outside V. These two requirements define an ideal since the sets outside an ultrafilter form an ideal.

An inverse image has equal sections. Its smallness is exactly finiteness of the original set, as V omits all finite sets. Hence K is Fin. But the entire second copy represents an atom in the larger quotient. Any positive subset of that copy has its section in V and differs from the whole copy by a small set. The filter generated by the atom is generic. Every dense family has a condition below the atom and all such conditions are equivalent to it. The projection of this filter is precisely the old V. By Exercise 53.2 this cannot be generic for the atomless quotient modulo Fin.

The failure can be repaired by a hypothesis about maximal antichains. Assume the inverse images of every ground maximal antichain for K are predense for I. Inverse images preserve incompatibility exactly, so these inverse images are themselves maximal antichains. G chooses one member of each, and the projected filter chooses the corresponding member of the original antichain. Apply Theorem 54.3 to get genericity. This is a useful reason to check maximal antichains whenever comparing two forcing orders.

**Exercise 60.1 · A sufficient lifting rule.** Suppose every I-positive A admits a K-positive B such that each K-positive C below B has inverse image compatible with A. Prove that inverse images carry predense families to predense families.

**Hint.** A predense family need not supply a member below B. Use a common strengthening.

**Solution.** Choose B for A and a family member Wⱼ compatible with B. Let C be positive below both B and Wⱼ. Its inverse image is compatible with A by hypothesis and lies below the inverse image of Wⱼ by preservation of order. Any common strengthening witnessing the former compatibility now witnesses the latter as well.
-/

def Lifts : Prop :=
  ∀ A, I.Pos A → ∃ B, (I.project π).Pos B ∧
    ∀ C, (I.project π).Pos C → (I.project π).Below C B →
      I.Compatible A (pull π C)

theorem preservePredense {K : Type w} (V : K → Region J)
    (lift : I.Lifts π) (p : (I.project π).Predense V) :
    I.Predense (fun i => pull π (V i)) := by
  intro A a
  obtain ⟨B, b, h⟩ := lift A a
  obtain ⟨i, C, c, k, t⟩ := p B b
  obtain ⟨D, d, u, v⟩ := h C c k
  exact ⟨i, D, d, u, I.through v ((I.comparePull π _ _).mp t)⟩

/-!
**Exercise 60.2 · Factoring the ultrapower.** For old functions f and g on J compare their classes for V with the classes of their compositions with π for U. Prove that composition defines an injective map preserving and reflecting the relation. What happens to the diagonal embedding?

**Hint.** Each comparison on X is the inverse image of a comparison on J.

**Solution.** The agreement set of the composites is the inverse image of the agreement set of f and g. The definition of V therefore gives equivalence of equality in the two quotients. This supplies well-definedness and injectivity. The same calculation with R in place of equality gives preservation and reflection. A constant function remains constant after composition, so the embedding by constants factors through the smaller ultrapower. For the full old function collections the argument applies to the truth sets of every fixed formula, giving elementarity by Theorem 56.2. Genericity of V was not needed.
-/

theorem factorEquality (f g : J → Y) :
    (I.imageRoute H π).takes (fun j => f j = g j) ↔
    H.takes (fun x => f (π x) = g (π x)) := Iff.rfl

theorem factorRelation (f g : J → Y) :
    (I.imageRoute H π).takes (fun j => R (f j) (g j)) ↔
    H.takes (fun x => R (f (π x)) (g (π x))) := Iff.rfl

end Ideal

end Ideals

/-!
# 61. What a sequence of guesses can remember

A list is delivered in sealed envelopes. Envelope a contains a subset of the ordinals below a. You may open as many envelopes as you like, but the task is to find one subset B of the whole cardinal whose initial segments appear in stationarily many envelopes. The envelopes might have been filled quite independently. Why should there be even a pair of compatible answers?

The question defines the ineffability property of an uncountable regular cardinal κ. For every sequence with entry A at stage a contained in a, there must be a set B of ordinals below κ such that the stages where A agrees with B below a form a stationary set. Recall from Chapter 19 that stationary means meeting every closed unbounded set. A normal measure gives a stronger conclusion. The set of agreements can be chosen large for that very measure.

## The transpose of an array

Put an entry in row a and column b when b belongs to the contents of envelope a. The rectangle above the diagonal is irrelevant. Imagine that someone has filled it in anyway. Fix a column b and call the vote of the column the truth value of the assertion that a large set of rows contains b. This defines a single predicate on the columns. Earlier, the same operation produced a club from a family of local clubs. Here there is no assumption of closedness.

For an arbitrary relation r, think of r b a as permission to inspect column b at row a. A row is correct for B if each permitted inspection gives the answer B would give. In Lean, correctness is a predicate on rows, so it can itself be the subject of a vote.
-/

namespace LargeCardinals
namespace Consensus

universe u v w
variable {I : Type u} (U : Measure I) (r : I → I → Prop)

def Correct (A : I → I → Prop) (B : I → Prop) (a : I) :=
  ∀ b, r b a → (A a b ↔ B b)

/-!
**Theorem 61.1 · Simultaneous agreement.** For every array A, diagonal closure makes the rows correct for the column vote a large set. If U also contains all strict tails, this set is stationary.

**Proof.** Fix b. If the column wins, every row containing b agrees with the vote, and these rows are large. If it loses, the complementary set of rows is large and these rows agree. Thus for every b the test of agreement with column b succeeds on a large set. The diagonal intersection of the success sets requires precisely the inspections permitted at each row. It is large by hypothesis. With the tail hypothesis we can apply the club theorem from Chapter 19.
-/

theorem correctVote (d : U.Diagonal r) (A : I → I → Prop) :
    U.large (Correct r A (U.voted A)) :=
  d (fun b a => A a b ↔ U.voted A b)
    (fun b => U.agreesWithVote (fun a => A a b))

theorem ineffable (d : U.Diagonal r) (tails : U.Tails r)
    (A : I → I → Prop) :
    ∃ B, Measure.Stationary r (Correct r A B) :=
  ⟨_, U.stationaryOfLarge r d tails (correctVote U r d A)⟩

/-!
## A form of uniqueness

It is tempting to think that two stationary sets must meet. Our proof of uniqueness will actually use common membership in U. This is a significant change in the assertion. The property of being large refers to one fixed measure throughout.

**Proposition 61.2.** Suppose the strict tails are large. If a large set of rows is correct for B, then B equals the column vote.

**Proof.** Given a column b, intersect the good rows with the tail of b. On this large intersection the column and the constant truth value B b coincide. They therefore have the same vote. The vote of a constant is the constant itself. Extensionality, first for propositions and then for functions, turns these pointwise equivalences into equality of predicates. Notice that the proof of uniqueness did not need diagonal closure.
-/

theorem voteUnique (tails : U.Tails r) (A : I → I → Prop)
    (B : I → Prop) (h : U.large (Correct r A B)) : U.voted A = B := by
  funext b
  apply propext
  have e : U.large (fun a => A a b) ↔ U.large (fun _ => B b) :=
    U.replaceOn (U.meet h (tails b)) (fun _ ha => ha.1 b ha.2)
  exact e.trans (U.constant (B b))

/-!
**Exercise 61.1 · The blank half of the array.** Change the array wherever the column is invisible. Under the tail hypothesis prove that the entire voted predicate stays the same.

**Hint.** For one column, on which set of rows is the old answer guaranteed to survive?

**Solution.** At b that set contains the tail of b. Apply the substitution rule to the two columns on that tail. The votes at b are equivalent, so the two predicates coincide. In particular a sequence of genuine subsets of initial segments can always be extended by writing false at invisible entries.
-/

theorem eraseInvisible (tails : U.Tails r) (A D : I → I → Prop)
    (same : ∀ a b, r b a → (A a b ↔ D a b)) : U.voted A = U.voted D := by
  funext b
  exact propext (U.replaceOn (tails b) (fun a ha => same a b ha))

/-!
**Exercise 61.2 · Recover diagonal closure.** Suppose U contains all tails. Assume that for every array there is some B for which a large set of rows is correct. Recover diagonal closure without assuming that your choice of B was obtained by voting.

**Hint.** The desired intersection is indexed by columns. Transpose the input family before applying the hypothesis.

**Solution.** Given a family F of large sets, put the entry F b a into row a, column b. Every column has a positive vote. The hypothesis gives an answer B and many correct rows. By uniqueness B is exactly the voted predicate, so every B b holds. In a correct row a the permitted entries must all be positive. These rows witness diagonal closure. This shows why replacing large by stationary in the hypothesis changes the problem.
-/

theorem recoverDiagonal (tails : U.Tails r)
    (solve : ∀ A, ∃ B, U.large (Correct r A B)) : U.Diagonal r := by
  intro F big
  let A := fun a b => F b a
  obtain ⟨B, good⟩ := solve A
  have eq := voteUnique U r tails A B good
  refine U.up ?_ good
  intro a ha b hb
  apply (ha b hb).mpr
  rw [← eq]
  exact big b

/-!
# 62. Coherence and the shape of a branch

Suppose two envelopes are correct. They cannot disagree on any coordinate both are allowed to inspect. This gives a useful change of viewpoint. We can ask for a family of mutually compatible local decisions before we have named any global answer.

## Gluing partial information

Let S be a selection of rows. The array is coherent on S when two selected rows give the same answer at every common visible coordinate. The two row numbers need not be comparable. If b is never visible in any selected row we can choose either global answer at b. A convenient convention is to answer no.

The union of the visible positive answers is a candidate global set. This is the same construction that glues compatible functions on overlapping domains. The risk with an arbitrary union is that a positive answer might overrule a negative one. Coherence removes precisely this risk.
-/

def Coherent (A : I → I → Prop) (S : I → Prop) :=
  ∀ a c, S a → S c → ∀ b, r b a → r b c → (A a b ↔ A c b)

def glue (A : I → I → Prop) (S : I → Prop) (b : I) :=
  ∃ a, S a ∧ r b a ∧ A a b

/-!
**Theorem 62.1 · Gluing criterion.** Coherence on S is equivalent to the existence of a single predicate B for which every selected row is correct.

**Proof.** Assume coherence and take the union just described. In row a, any visible positive entry gives a witness a to membership in the union. Conversely suppose a visible b belongs to the union by way of row c. Coherence between a and c gives a positive entry at a as well. For the converse direction of the theorem take two selected rows. Compare each answer with B at the common coordinate and compose the equivalences. No choice of a distinguished row, even for an empty selection, was needed.
-/

theorem glueCriterion (A : I → I → Prop) (S : I → Prop) :
    Coherent r A S ↔ ∃ B, ∀ a, S a → Correct r A B a := by
  constructor
  · intro agree
    refine ⟨glue r A S, ?_⟩
    intro a ha b ba
    constructor
    · exact fun hit => ⟨a, ha, ba, hit⟩
    · rintro ⟨c, hc, bc, hit⟩
      exact (agree a c ha hc b ba bc).mpr hit
  · rintro ⟨B, h⟩ a c ha hc b ba bc
    exact (h a ha b ba).trans (h c hc b bc).symm

/-!
## From a large family to a stationary one

**Corollary 62.2.** If U is diagonally closed and contains the tails, every array has a stationary coherent family. Moreover the family can be required to lie inside any prescribed large set P.

**Proof.** Intersect P with the rows correct for the column vote. This is still large, hence stationary. The backward direction of the gluing criterion gives coherence. The added requirement is useful when envelopes of interest come only from a specific kind of stage, for example the regular stages identified in Chapter 20.
-/

theorem stationaryFamily (d : U.Diagonal r) (tails : U.Tails r)
    (A : I → I → Prop) (P : I → Prop) (hp : U.large P) :
    ∃ S, Measure.Stationary r S ∧ (∀ a, S a → P a) ∧ Coherent r A S := by
  have good := U.meet hp (correctVote U r d A)
  refine ⟨_, U.stationaryOfLarge r d tails good, fun _ h => h.1, ?_⟩
  exact (glueCriterion r _ _).mpr ⟨_, fun _ h => h.2⟩

/-!
**Exercise 62.1 · Least extension.** Show that the union of the visible answers lies in every global solution, ordered by inclusion. What happens on an unobserved coordinate?

**Hint.** Open the existential statement in the definition of the union.

**Solution.** A witness a for membership of b supplies a selected row and visibility at a. Correctness there implies B b. If no selected row can see b, a witness is impossible. The union is therefore the least choice, taking the value false on every unobserved coordinate.
-/

theorem leastGlue (A : I → I → Prop) (S B : I → Prop)
    (h : ∀ a, S a → Correct r A B a) (b : I) :
    (glue r A S b → B b) ∧
    ((∀ a, S a → ¬ r b a) → ¬ glue r A S b) := by
  constructor
  · rintro ⟨a, ha, ba, hit⟩
    exact (h a ha b ba).mp hit
  · rintro none ⟨a, ha, ba, _⟩
    exact none a ha ba

/-!
**Exercise 62.2 · An obstruction at the first infinite limit.** At stage n of the natural numbers let row n contain just the immediate predecessor of n, if there is one. Prove that no unbounded selection of rows is coherent.

**Hint.** First choose a positive selected stage a. Now compare its predecessor with the answer at a later selected stage.

**Solution.** Choose a above zero, then c above a. The number a minus one is visible in both rows. It occurs in row a, but equality of its successor with c would force a to equal c. Hence the two answers disagree. This example explains why the quantifier over all lists is a serious demand even before stationarity enters.
-/

theorem isolatedLast (S : Nat → Prop) (unb : ∀ n, ∃ m, S m ∧ n < m) :
    ¬ Coherent (· < ·) (fun a b => b + 1 = a) S := by
  intro h
  obtain ⟨a, ha, pos⟩ := unb 0
  obtain ⟨c, hc, lt⟩ := unb a
  have e := (h a c ha hc (a-1) (by omega) (by omega)).mp (by omega)
  omega

end Consensus
end LargeCardinals

/-!
# 63. Why the order of a tuple matters

Consider a game played with three distinct ordinals. One player writes the three numbers and another has to predict a bit attached to the triple. The first player may choose a different order every time. A bit saying whether the first ordinal is smaller than the second defeats any prediction that uses only the underlying set. This is a warning about the syntax of partition relations. The usual argument uses increasing tuples. Each finite subset of a well order has a canonical enumeration in that order.

We will use lists to record the enumeration. This makes it possible to handle every finite length by the same induction. It also forces a decision about a subtle base case. Is there an increasing tuple of length zero in the empty set? There is exactly one, the empty list. A coloring of all finite tuples must therefore assign it a color too.

## An invariant under deletion

Fix a relation r on a type I and a candidate set H. A list is good when every entry belongs to H and each entry precedes all entries to its right. The recursive test on a nonempty list separates the membership of the head, its comparisons with the tail, and the test on the tail. We require the comparisons with every later entry explicitly. Transitivity will then be unnecessary in the main induction.
-/

namespace LargeCardinals
namespace Partition

universe u v w
variable {I : Type u} {J : Type v} {K : Type w}
variable (U : Measure I) (r : I → I → Prop)

def Good (H : I → Prop) : List I → Prop
  | [] => True
  | x :: xs => H x ∧ (∀ y ∈ xs, r x y) ∧ Good H xs

/-!
**Lemma 63.1.** Every entry of a good list belongs to H. If the list is good in H and all its entries belong to K, it is good in K as well.

**Proof.** For membership use induction. The empty list offers no entry. The first entry passes by definition, and an entry of the tail passes by the induction hypothesis. For the second assertion keep all comparison proofs, replace the first membership proof, and ask the induction hypothesis to replace the remaining ones. Every member of the tail is a member of the original list. This operation will let us restrict a large set without rebuilding the order information.
-/

theorem member {H : I → Prop} {xs : List I} (h : Good r H xs) :
    ∀ x ∈ xs, H x := by
  induction xs with
  | nil => simp
  | cons a s ih =>
    intro x hx
    rcases List.mem_cons.mp hx with eq | later
    · exact eq.symm ▸ h.1
    · exact ih h.2.2 x later

theorem rebase {H K : I → Prop} {xs : List I} (h : Good r H xs)
    (hk : ∀ x ∈ xs, K x) : Good r K xs := by
  induction xs with
  | nil => trivial
  | cons a s ih =>
    exact ⟨hk a (by simp), h.2.1,
      ih h.2.2 (fun x hx => hk x (List.mem_cons_of_mem a hx))⟩

/-!
**Exercise 63.1 · The orientation obstruction.** Suppose a precedes b but b does not precede a. Prove that the color given by the truth value of the comparison cannot be constant on both orders of this pair.

**Hint.** Convert a supposed agreement of colors into an implication.

**Solution.** If the two truth values agreed, the true comparison at a,b would give the reverse comparison. This contradicts the hypothesis. In particular the obstruction does not depend on how many other points are available.
-/

theorem orientation (a b : I) (ab : r a b) (ba : ¬ r b a) :
    ¬ (r a b ↔ r b a) :=
  fun same => ba (same.mp ab)

/-!
**Exercise 63.2 · No repetitions.** Show that when r is irreflexive a good list cannot repeat an entry. What is the exact role of the comparison against the entire tail?

**Hint.** In the induction step separate repetitions involving the first entry from repetitions wholly inside the tail.

**Solution.** By induction the tail has no repetition. If the first entry a appeared in it, the comparison clause for a would require r a a. This is excluded by irreflexivity. The proof uses no comparison between arbitrary elements of I. With only comparisons between neighbors, a directed cycle could allow the first entry to reappear.
-/

theorem distinct (irr : ∀ a, ¬ r a a) {H : I → Prop}
    {xs : List I} (good : Good r H xs) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a s ih =>
    exact List.nodup_cons.mpr
      ⟨fun ha => irr a (good.2.1 a ha), ih good.2.2⟩

/-!
# 64. The normal measure partition theorem

The pair argument of Chapter 4 had two stages. A row first chose its preferred color, then the row preferences were made constant. At higher arity a row is already a whole partition problem. Its preferred color must be accompanied by a large set of allowed continuations. The essential question is how to use so many possibly different continuation sets without intersecting all of them.

## Reading a diagonal intersection from the right

For each possible first point x let D x be a set of acceptable successors. A diagonal intersection contains those y that belong to D x for every x earlier than y. A good tuple taken from that intersection has exactly the desired property. Once its first point x has been named, every later point belongs to D x. This reverses the apparent order of play. The final set of points can be fixed before x is known.

**Lemma 64.1.** Suppose that membership of a point y in H guarantees membership of y in D x for every earlier x. In a nonempty good list from H beginning with a, the tail is good in D a.

**Proof.** Every entry y of the tail lies in H by Lemma 63.1. The initial comparison gives r a y. Together these facts put y in D a. Change the base set of the tail and leave its comparisons untouched.
-/

theorem continuation (H : I → Prop) (D : I → I → Prop)
    (test : ∀ y, H y → ∀ x, r x y → D x y)
    {a : I} {s : List I} (good : Good r H (a :: s)) :
    Good r (D a) s := by
  refine rebase r good.2.2 ?_
  intro y hy
  exact test y (member r good.2.2 y hy) a (good.2.1 y hy)

/-!
## The induction

**Theorem 64.2 · Fixed arity.** Let U be diagonally closed for r and closed under intersections indexed by a color type J. For every natural number n and every coloring of lists by J, there exist a large H and a color c such that every good list of length n from H has color c.

**Proof.** At zero take the entire domain and the color assigned to the empty list. For the successor step temporarily fix a point a. Color each list s of length n by the color of a followed by s. By induction obtain a large set D a and a color g a that works on its good lists of length n. Make this choice for every a.

By the color test there is a color c such that the points with g a equal to c form a large set. Intersect this set with the diagonal intersection of the sets D a. Both sets are large. Any test list of length n plus one from the result has a head a and a tail s. The lemma puts s in D a in the required sense. The induction hypothesis gives color g a, and membership of a in the chosen fiber gives g a equal to c. The induction is complete.

There is no requirement on the color of a list that fails the order test. In particular, calling the induction hypothesis on the total function that prepends a is legitimate even when a would make that list fail the test. Only at the final use of the hypothesis do we need a good list.
-/

def UniformAt (f : List I → J) (H : I → Prop) (n : Nat) (c : J) :=
  ∀ xs : List I, xs.length = n → Good r H xs → f xs = c

theorem fixedArity (d : U.Diagonal r) (cl : U.ClosedUnder J)
    (n : Nat) (f : List I → J) :
    ∃ H, U.large H ∧ ∃ c, UniformAt r f H n c := by
  induction n generalizing f with
  | zero =>
    refine ⟨_, U.full, f [], ?_⟩
    intro xs eq _
    rw [List.length_eq_zero_iff.mp eq]
  | succ n ih =>
    obtain ⟨D, hD⟩ := Classical.skolem.mp
      (fun a : I => ih (fun s => f (a :: s)))
    obtain ⟨g, hg⟩ := Classical.skolem.mp (fun a => (hD a).2)
    obtain ⟨c, hc⟩ := U.oneColor cl g
    have hd := d D (fun a => (hD a).1)
    refine ⟨_, U.meet hc hd, c, ?_⟩
    intro xs len good
    cases xs with
    | nil => contradiction
    | cons a s =>
      have gs := continuation r _ D (fun _ h => h.2) good
      exact (hg a s (Nat.succ.inj len) gs).trans good.1.1

/-!
**Exercise 64.1 · A prescribed reservoir.** Require H to be contained in a given large set S. Do we need to rerun the induction with a stronger statement?

**Hint.** Being homogeneous is inherited by subsets.

**Solution.** Take the intersection of S with the H already obtained. Every good tuple from the intersection remains good in H by changing the membership proofs to their first components. The color works unchanged. This restriction is useful in successive applications of the theorem.
-/

theorem shrink {f : List I → J} {H S : I → Prop} {n : Nat} {c : J}
    (h : UniformAt r f H n c) (sub : ∀ x, S x → H x) :
    UniformAt r f S n c := by
  intro xs len good
  exact h xs len (rebase r good (fun x hx => sub x (member r good x hx)))

theorem inside (d : U.Diagonal r) (cl : U.ClosedUnder J)
    (n : Nat) (f : List I → J) (S : I → Prop) (hs : U.large S) :
    ∃ H, U.large H ∧ (∀ x, H x → S x) ∧ ∃ c, UniformAt r f H n c := by
  obtain ⟨H, h, c, uniform⟩ := fixedArity U r d cl n f
  exact ⟨_, U.meet h hs, fun _ hh => hh.2, c,
    shrink r uniform (fun _ hh => hh.1)⟩

/-!
**Exercise 64.2 · A genuine large tuple.** A homogeneous set with no admissible tuple would win vacuously. Show that if U contains the tails, then every large H contains a good list of every prescribed finite length.

**Hint.** After choosing a first point a, make the remaining choices from H intersected with the tail of a.

**Solution.** At length zero take the empty list. For the next length pick a in H and use induction in the smaller large set suggested in the hint. Every member of the resulting list lies after a, and forgetting that extra requirement makes the list good in H. Prepending a finishes the construction. The induction chooses only finitely many points for each length.
-/

theorem realize (tails : U.Tails r) (H : I → Prop) (h : U.large H)
    (n : Nat) : ∃ s : List I, s.length = n ∧ Good r H s := by
  induction n generalizing H with
  | zero => exact ⟨[], rfl, trivial⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := U.hasPoint h
    obtain ⟨s, len, gs⟩ := ih _ (U.meet h (tails a))
    exact ⟨a :: s, congrArg Nat.succ len, ha,
      fun x hx => (member r gs x hx).2,
      rebase r gs (fun x hx => (member r gs x hx).1)⟩


/-!
# 65. All finite lengths at once

Apply the fixed-arity theorem first to pairs, then to triples, then to quadruples. Each time we can shrink our set. After infinitely many steps there is a gap in this argument. Even a decreasing family of infinite sets may have empty intersection. For example, the natural numbers at least n form such a family. The conclusion we kept in Chapter 64 was stronger than infinitude. We kept membership in one measure. Countable completeness was waiting for precisely this use.

## The Ramsey conclusion

**Theorem 65.1.** Suppose U is diagonally closed, countably complete and closed under intersections indexed by J. For any coloring f of finite lists by J there is a single large set H and a function c from natural numbers to J such that the color of every good list from H is c of its length.

**Proof.** For each n choose a large H n and a color c n by the fixed-arity theorem. Intersect these countably many sets. The result is large. A tuple from it qualifies in particular for the set corresponding to its own length. The color there is exactly the promised answer. We never take an intersection over all colorings.

At a measurable cardinal with its normal measure, read r as the ordinal order. For a palette smaller than the cardinal, the completeness conditions hold. The large homogeneous set has full size by the uniformity argument in Chapter 2. The usual arrow notation with exponent less than ω allows the preferred color to change with the length. Forgetting this convention would make the assertion false even for two colors.
-/

theorem ramsey (d : U.Diagonal r) (ct : U.ClosedUnder Nat)
    (cl : U.ClosedUnder J) (f : List I → J) :
    ∃ H, U.large H ∧ ∃ c : Nat → J,
      ∀ xs : List I, Good r H xs → f xs = c xs.length := by
  obtain ⟨D, hD⟩ := Classical.skolem.mp
    (fun n => fixedArity U r d cl n f)
  obtain ⟨c, hc⟩ := Classical.skolem.mp (fun n => (hD n).2)
  refine ⟨_, ct D (fun n => (hD n).1), c, ?_⟩
  intro xs good
  exact shrink r (hc xs.length) (fun _ h => h xs.length) xs rfl good

/-!
**Proposition 65.2 · A canonical sequence of colors.** If the tails are large, two such descriptions of the same coloring on possibly different large sets give the same sequence of colors.

**Proof.** Fix n. The intersection of the two sets is large. Use Exercise 64.2 to choose a good tuple of length n there. Its color is computed by both descriptions because its membership proofs can be projected to either set. Equate the answers and then use function extensionality. Canonicity refers to the measure being used. A change of measure could change the answer.
-/

theorem canonical (tails : U.Tails r) (f : List I → J)
    (H D : I → Prop) (h : U.large H) (k : U.large D) (c e : Nat → J)
    (left : ∀ xs, Good r H xs → f xs = c xs.length)
    (right : ∀ xs, Good r D xs → f xs = e xs.length) : c = e := by
  funext n
  obtain ⟨s, len, hs⟩ := realize U r tails _ (U.meet h k) n
  rw [← len]
  exact (left s (rebase r hs (fun x hx => (member r hs x hx).1))).symm.trans
    (right s (rebase r hs (fun x hx => (member r hs x hx).2)))

/-!
**Exercise 65.1 · The wrong quantifier.** Color an empty list false and every nonempty list true. Prove that no large set can have one color for every arity.

**Hint.** Find a witness for the color true without using tails.

**Solution.** A large set contains a point a. The singleton list consisting of a is good because its comparison clause has no instances. Its color and that of the empty list would have to be equal. Lean distinguishes the Boolean constructors, so simplifying the two equalities gives a contradiction.
-/

theorem twoLengths (H : I → Prop) (h : U.large H) :
    ¬ ∃ b, ∀ xs : List I, Good r H xs → (!xs.isEmpty) = b := by
  rintro ⟨b, eq⟩
  obtain ⟨a, ha⟩ := U.hasPoint h
  have diff := (eq [] trivial).trans
    (eq [a] ⟨ha, by simp, trivial⟩).symm
  contradiction

/-!
**Exercise 65.2 · Many experiments.** A family of colorings is indexed by K. Give a sufficient closure assumption to find a single large set working for all the colorings at all finite lengths.

**Hint.** Use two intersections, one over lengths and one over experiments. There is no need to code a whole vector of colors as a new color.

**Solution.** Assume closure under K-indexed intersections as well. For each experiment use Theorem 65.1 to choose a large set and an answer sequence. Intersect the sets over K. A good list from the intersection can be read in the set chosen for any fixed experiment. Use that experiment's sequence to compute its color.
-/

theorem experiments (d : U.Diagonal r) (ct : U.ClosedUnder Nat)
    (cl : U.ClosedUnder J) (ck : U.ClosedUnder K) (F : K → List I → J) :
    ∃ H, U.large H ∧ ∀ k, ∃ c : Nat → J,
      ∀ xs, Good r H xs → F k xs = c xs.length := by
  obtain ⟨D, hD⟩ := Classical.skolem.mp (fun k => ramsey U r d ct cl (F k))
  refine ⟨_, ck D (fun k => (hD k).1), ?_⟩
  intro k
  obtain ⟨c, hc⟩ := (hD k).2
  refine ⟨c, fun s hs => hc s ?_⟩
  exact rebase r hs (fun x hx => member r hs x hx k)

/-!
# 66. A language that cannot distinguish its tuples

A structure comes with many ways of telling its elements apart. In a linearly ordered structure a formula can ask whether there is an element strictly between two parameters. In a model of set theory a formula can ask whether one parameter is the power set of another. Can we find a long sequence on which the answers depend only on the positions of the parameters?

Fix a family of tests, each giving a truth value on finite tuples. Say H is indiscernible for the tests when any two good tuples from H of the same length give identical answers to each test. This is order indiscernibility. We compare tuples in increasing order. A formula with a fixed number of free variables can be extended to a test by assigning it any fixed answer at other lengths.

## Turning truth into a small palette

We use propositions directly as colors. Closure under intersections indexed by all propositions might sound like a strong extra demand. In classical logic a proposition is equal to True or to False by propositional extensionality. Two intersections suffice.

**Lemma 66.1.** Every measure is closed under intersections indexed by propositions.

**Proof.** Intersect the sets indexed by True and False. At any point of that intersection, decide p. If it holds, transport the first membership proof along the equality of p with True. Otherwise use the second. The vote of the intersection is therefore positive. The use of classical logic here avoids any assumption about a procedure for deciding formulas in a model.
-/

theorem truthPalette : U.ClosedUnder Prop := by
  intro A h
  refine U.up ?_ (U.meet (h True) (h False))
  intro x hx p
  by_cases hp : p
  · rw [propext (iff_true_intro hp)]
    exact hx.1
  · rw [propext (iff_false_intro hp)]
    exact hx.2

def Indiscernible (T : K → List I → Prop) (H : I → Prop) :=
  ∀ k xs ys, Good r H xs → Good r H ys → xs.length = ys.length →
    (T k xs ↔ T k ys)

/-!
**Theorem 66.2 · Simultaneous indiscernibility.** For any family of tests indexed by K, diagonal closure, countable completeness and K-indexed completeness give a large set of indiscernibles.

**Proof.** Apply Exercise 65.2 with propositions as colors. For a fixed test the answer on a good tuple is the value of its answer sequence at the tuple length. The same test on a second good tuple of that length has the same value. Equality of propositions gives the required equivalence.

To apply this result to formulas, take the test index to record the formula and any permitted fixed parameters. The proof itself never needs a bound on the quantifier depth. It needs a bound on how many tests we ask to handle together. For a countable family a single countable completeness assumption does both jobs.
-/

theorem indiscernibles (d : U.Diagonal r) (ct : U.ClosedUnder Nat)
    (ck : U.ClosedUnder K) (T : K → List I → Prop) :
    ∃ H, U.large H ∧ Indiscernible r T H := by
  obtain ⟨H, h, answer⟩ := experiments U r d ct (truthPalette U) ck T
  refine ⟨H, h, ?_⟩
  intro k xs ys gx gy len
  obtain ⟨c, hc⟩ := answer k
  rw [hc xs gx, hc ys gy, len]

/-!
**Exercise 66.1 · Restricting the language.** Replace each test in a new language by a designated test of the old one. Does this preserve indiscernibility when the translation identifies distinct tests?

**Hint.** Look for a place in the definition where two test indices are compared.

**Solution.** There is none. Given a new index apply the original hypothesis at its translation. No recovery of the new name from the old is needed. This applies, for example, when the language has two symbols interpreted by the same relation.
-/

theorem changeLanguage {L : Type w} (T : K → List I → Prop)
    (H : I → Prop) (h : Indiscernible r T H) (g : L → K) :
    Indiscernible r (fun l => T (g l)) H :=
  fun l => h (g l)

/-!
**Exercise 66.2 · Naming every point.** Suppose the test family contains, for each a, the question whether the input is exactly the singleton list containing a. Show that an indiscernible set has at most one element. Deduce that a free measure cannot produce a large indiscernible set for this family.

**Hint.** Apply the test named by one of the two points to both singleton lists.

**Solution.** The test for a accepts the list containing just a. If b belongs to the same indiscernible set, the test must also accept the list containing just b. Equality of these lists implies b equals a. If the set were large it would contain a point a and be contained in its singleton. Upward closure would violate freeness. Parameters really do count toward the size of the language.
-/

theorem namesSeparate (T : K → List I → Prop)
    (names : ∀ a, ∃ k, ∀ x, T k [x] ↔ x = a)
    (H : I → Prop) (h : Indiscernible r T H) (a b : I)
    (ha : H a) (hb : H b) : b = a := by
  obtain ⟨k, hk⟩ := names a
  exact (hk b).mp ((h k [a] [b] ⟨ha, by simp, trivial⟩
    ⟨hb, by simp, trivial⟩ rfl).mp ((hk a).mpr rfl))

theorem noAllNames (free : U.Free) (T : K → List I → Prop)
    (names : ∀ a, ∃ k, ∀ x, T k [x] ↔ x = a) :
    ¬ ∃ H, U.large H ∧ Indiscernible r T H := by
  rintro ⟨H, big, same⟩
  obtain ⟨a, ha⟩ := U.hasPoint big
  exact free a (U.up (fun b hb => namesSeparate r T names H same a b ha hb) big)


/-!
# 67. Making a sequence of indiscernibles

A homogeneous set is a supply of points. A shift argument needs something more concrete, a sequence from which we can discard the first point. We now build such a sequence and prove the comparison of all its finite windows. This is the part of the argument that makes an infinite object useful for first-order formulas.

## One successor at a time

A run in H is a map s on the natural numbers taking values in H with r from each value to the next. Suppose that H is large and every tail is large. To construct a run choose any starting point in H. For each point a choose a next point in H lying after a. The choices are available because H meets each tail. Apply the chosen function recursively. We did not yet need transitivity.
-/

def Run (H : I → Prop) (s : Nat → I) :=
  (∀ n, H (s n)) ∧ ∀ n, r (s n) (s (n+1))

theorem startRun (tails : U.Tails r) (H : I → Prop) (h : U.large H) :
    ∃ s, Run r H s := by
  obtain ⟨a, ha⟩ := U.hasPoint h
  obtain ⟨next, step⟩ := Classical.skolem.mp
    (fun x => U.hasPoint (U.meet h (tails x)))
  let s : Nat → I := Nat.rec a (fun _ x => next x)
  refine ⟨s, ?_, fun n => (step (s n)).2⟩
  intro n
  cases n with
  | zero => exact ha
  | succ n => exact (step (s n)).1

/-!
## Looking a finite distance ahead

Write window s i n for the list of n consecutive values of s starting at position i. Windows beginning after i consist of later points. The right way to prove this is to hold the point of comparison fixed and move the start of the window forward in the induction.

**Lemma 67.1.** A window has its specified length. If r is transitive and a precedes the first value at the start of a window of a run, it precedes every entry of that window.

**Proof.** Length increases by one on adjoining a first entry. For the comparison, the empty list has no member. In a nonempty window the first entry already satisfies the comparison, and the next value is later by the run condition. Transitivity allows us to apply induction with the new starting position.
-/

def window (s : Nat → I) (i : Nat) : Nat → List I
  | 0 => []
  | n+1 => s i :: window s (i+1) n

theorem windowLength (s : Nat → I) (i n : Nat) :
    (window s i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ (ih (i+1))

variable {H : I → Prop} {s : Nat → I}

theorem beforeWindow (tr : ∀ a b c, r a b → r b c → r a c)
    (run : Run r H s) (a : I) (i n : Nat) (h : r a (s i)) :
    ∀ y ∈ window s i n, r a y := by
  induction n generalizing i with
  | zero => simp [window]
  | succ n ih =>
    intro y member
    rw [window] at member
    rcases List.mem_cons.mp member with eq | later
    · exact eq.symm ▸ h
    · exact ih (i+1) (tr _ _ _ h (run.2 i)) y later

/-!
**Proposition 67.2.** Under transitivity every window of a run in H is good in H. Hence if H is indiscernible for T, each test gives the same answer at any two windows of the same length.

**Proof.** Induct on the window length. For a successor length take the head membership from the run, the comparison with the tail from the lemma, and goodness of the tail from the induction hypothesis at the next position. For the second assertion apply indiscernibility, using the length calculation twice. Windows may overlap. Nothing in the definition says the two test tuples must be disjoint.
-/

theorem goodWindow (tr : ∀ a b c, r a b → r b c → r a c)
    (run : Run r H s) (i n : Nat) : Good r H (window s i n) := by
  induction n generalizing i with
  | zero => trivial
  | succ n ih =>
    rw [window]
    exact ⟨run.1 i, beforeWindow r tr run _ _ n (run.2 i), ih (i+1)⟩

theorem slide (tr : ∀ a b c, r a b → r b c → r a c)
    (run : Run r H s) {T : K → List I → Prop}
    (same : Indiscernible r T H) (k : K) (i j n : Nat) :
    T k (window s i n) ↔ T k (window s j n) :=
  same k _ _ (goodWindow r tr run i n) (goodWindow r tr run j n)
    ((windowLength s i n).trans (windowLength s j n).symm)

/-!
**Exercise 67.1 · Recover the first point.** Can a window of positive length coincide with its immediate successor window if r is irreflexive?

**Hint.** Compare heads. Do not try to compare every coordinate.

**Solution.** Equality forces s i to equal s at i plus one. Transporting the step of the run across that equality yields the forbidden self comparison. This is why agreement on tests is much weaker than equality of tuples.
-/

theorem slidingMoves (irr : ∀ a, ¬ r a a) (run : Run r H s) (i n : Nat) :
    window s i (n+1) ≠ window s (i+1) (n+1) := by
  intro eq
  rw [window, window] at eq
  have head := (List.cons.inj eq).1
  have step := run.2 i
  rw [← head] at step
  exact irr _ step

/-!
**Exercise 67.2 · Skip every second point.** Show that the subsequence with even indices is still a run under transitivity. Does it need to be formed by the same successor rule?

**Hint.** Compose two consecutive steps.

**Solution.** Every retained value is in H. The steps with indices twice n and twice n plus one compose to a comparison from twice n to twice n plus two. The latter index is twice the successor of n. No selected successor function appears in the definition of a run, so the new rule need not coincide with the old one.
-/

theorem evenRun (tr : ∀ a b c, r a b → r b c → r a c)
    (run : Run r H s) : Run r H (fun i => s (2*i)) := by
  refine ⟨fun i => run.1 _, ?_⟩
  intro n
  change r (s (2*n)) (s (2*(n+1)))
  rw [Nat.mul_add, Nat.mul_one]
  exact tr _ _ _ (run.2 (2*n)) (run.2 (2*n+1))

/-!
# 68. Passing from windows to names

Consider a calculation that starts with an infinite list of parameters but actually uses just the first four. If its answer is a truth value, we can ask for that calculation as a test on four-element windows. A more interesting example is equality of the results of two calculations. Even when the two outputs range over a very large universe, the test comparing them still has only two answers.

## Recording a finite observation

Take a type N of names and a type M of values. For each starting position i let e i x be the value of name x at that position. We say that a question P about starting positions has a finite test if there are an index k and a length n such that at every i the answer P i is equivalent to test k applied to the window starting at i of length n. Both k and n must be independent of i.

**Lemma 68.1 · Transport of an observation.** In an indiscernible run with transitive order, any question with a finite test has the same truth value at every two starting positions.

**Proof.** Choose the promised test and length. Replace the question at the first position by the test, slide the window by Proposition 67.2, and undo the replacement at the second position. A length of zero is allowed. It describes questions about fixed information alone.
-/

def Observed (T : K → List I → Prop) (seq : Nat → I) (P : Nat → Prop) :=
  ∃ k n, ∀ i, P i ↔ T k (window seq i n)

theorem transferTest (tr : ∀ a b c, r a b → r b c → r a c)
    (run : Run r H s) {T : K → List I → Prop}
    (same : Indiscernible r T H) {P : Nat → Prop} (test : Observed T s P)
    (i j : Nat) : P i ↔ P j := by
  obtain ⟨k, n, hk⟩ := test
  exact (hk i).trans ((slide r tr run same k i j n).trans (hk j).symm)

/-!
## Atomic diagrams

The atomic diagram here means all questions of equality and of one specified relation E between the values of names. Suppose that every such question has a finite test. The observations express a genuine constraint. For example, we could deliberately change the interpretation of a distinguished name after the first step so that an equality begins to hold. The calculation would no longer have a test on indiscernible windows.

**Theorem 68.2.** If all atomic questions about e are observed along the run, then both equality and E between named values are preserved and reflected from position zero to position one.

**Proof.** For equality fix x and y and take the question whose answer at i says that the values at i coincide. Apply the lemma at zero and one. Do the same with the question about E. Keep both directions. The reverse implication for equality will later give injectivity, while the forward implication will give independence of names.
-/

variable {N : Type v} {M : Type w}

def Atomic (E : M → M → Prop) (a b : N → M) :=
  (∀ x y, a x = a y ↔ b x = b y) ∧
  (∀ x y, E (a x) (a y) ↔ E (b x) (b y))

theorem compareNames (tr : ∀ a b c, r a b → r b c → r a c)
    (run : Run r H s) {T : K → List I → Prop}
    (same : Indiscernible r T H) (E : M → M → Prop) (e : Nat → N → M)
    (eq : ∀ x y, Observed T s (fun i => e i x = e i y))
    (rel : ∀ x y, Observed T s (fun i => E (e i x) (e i y))) :
    Atomic E (e 0) (e 1) :=
  ⟨fun x y => transferTest r tr run same (eq x y) 0 1,
   fun x y => transferTest r tr run same (rel x y) 0 1⟩

/-!
**Exercise 68.1 · A name for the first entry.** Take names to be functions on lists. If each name is evaluated on a window of a fixed length n, exhibit a single test family handling all equality questions.

**Hint.** Index the family by pairs of names.

**Solution.** The pair f,g names the test that compares their outputs on its input list. On the actual n-window the defining equivalence is reflexive. This constructs the test family. Applying the indiscernibility theorem would also require completeness for the set of pairs, so constructing the family alone does not justify that application.
-/

def equalTests (p : (List I → M) × (List I → M)) (xs : List I) :=
  p.1 xs = p.2 xs

theorem observeFunctions (n : Nat) (seq : Nat → I) (f g : List I → M) :
    Observed (equalTests (M := M)) seq
      (fun i => f (window seq i n) = g (window seq i n)) :=
  ⟨(f,g), n, fun _ => Iff.rfl⟩

/-!
**Exercise 68.2 · Unequal supports.** One calculation uses m parameters and another uses n. Show that their equality is still a finite observation when the language includes the test comparing their outputs on prefixes of those two lengths.

**Hint.** Supply a window of length the maximum of m and n and use list truncation twice.

**Solution.** Truncating a window of length b to length a at most b gives the window of length a at the same position. Prove this by induction on a. At zero both sides are empty. At a successor, b must be positive, so strip the common head and recurse on the two predecessors. Now take b to be the maximum. The two truncations reduce exactly to the required inputs and the given test does the comparison.
-/

theorem takeWindow (seq : Nat → I) (i a b : Nat) (h : a ≤ b) :
    (window seq i b).take a = window seq i a := by
  induction a generalizing i b with
  | zero => simp [window]
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      simp only [window, List.take_succ_cons]
      rw [ih _ _ (Nat.le_of_succ_le_succ h)]

theorem twoSupports (seq : Nat → I) (T : K → List I → Prop)
    (f g : List I → M) (m n : Nat) (k : K)
    (test : ∀ xs, T k xs ↔ f (xs.take m) = g (xs.take n)) :
    Observed T seq (fun i => f (window seq i m) = g (window seq i n)) := by
  refine ⟨k, max m n, ?_⟩
  intro i
  rw [test, takeWindow _ _ _ _ (Nat.le_max_left m n),
    takeWindow _ _ _ _ (Nat.le_max_right m n)]


/-!
# 69. When a substitution descends to values

Suppose a student proposes the following map. Take an object written as a term in a sequence of parameters and replace every parameter by its successor in the sequence. The suggestion is attractive precisely because it gives a recipe on expressions. An object, however, could have two different expressions. We have to show that replacing the parameters respects the equality of their values.

## Naming an entire domain

Let a and b be two evaluations of the same names in M. Assume that a is onto. Assume also the agreement of the atomic diagrams from Chapter 68. The intended map sends a x to b x. This works whenever each element has a name. If only a part of a structure is named, first regard that part as a structure in its own right. Whether this changes the truth of formulas is a separate question.

**Theorem 69.1 · Descent.** There is a function j on M satisfying j of a x equals b x for every x. It is injective and preserves and reflects E.

**Proof.** For every value z choose a name t z whose first evaluation is z. Define j z to be the second evaluation of t z. At z equal to a x the chosen name and x have the same first evaluation. Agreement of equalities gives equal second evaluations, proving the equation. To establish injectivity name both arguments. Equality of their images becomes equality of their second evaluations, hence of the first evaluations. To transport E carry out the same replacement using the relation clause. Choice supplies one definition of the function, but cannot influence its answers.
-/

theorem descend (E : M → M → Prop) (a b : N → M)
    (onto : Function.Surjective a) (h : Atomic E a b) :
    ∃ j : M → M, (∀ x, j (a x) = b x) ∧ Function.Injective j ∧
      ∀ y z, E (j y) (j z) ↔ E y z := by
  obtain ⟨t, ht⟩ := Classical.skolem.mp onto
  let j := fun z => b (t z)
  have rule : ∀ x, j (a x) = b x := fun x => (h.1 _ _).mp (ht (a x))
  refine ⟨j, rule, ?_, ?_⟩
  · intro y z
    obtain ⟨x, rfl⟩ := onto y
    obtain ⟨w, rfl⟩ := onto z
    rw [rule, rule]
    exact (h.1 x w).mpr
  · intro y z
    obtain ⟨x, rfl⟩ := onto y
    obtain ⟨w, rfl⟩ := onto z
    rw [rule, rule]
    exact (h.2 x w).symm

/-!
## Two ways to detect a proper image

A substitution may discard an object. The first evaluation may give every value while the second omits one. Injectivity of the descended map does not prevent this.

**Proposition 69.2.** When a is onto and j follows the substitution rule, the values in the image of j are exactly the values named by b.

**Proof.** From a preimage y choose an a-name x. Replace y by a x and apply the rule. Conversely, given a b-name x for a value z, the value a x is a preimage of z. This proof uses neither clause of the atomic diagram once the rule is available.
-/

theorem imageTest (a b : N → M) (onto : Function.Surjective a)
    (j : M → M) (rule : ∀ x, j (a x) = b x) (z : M) :
    (∃ y, j y = z) ↔ ∃ x, b x = z := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := onto y
    exact ⟨x, (rule x).symm.trans hy⟩
  · rintro ⟨x, hx⟩
    exact ⟨a x, (rule x).trans hx⟩

/-!
**Exercise 69.1 · Independence of the naming scheme.** Show that any two functions following the same substitution rule agree everywhere, provided the first evaluation is onto.

**Hint.** Apply function extensionality before choosing a name.

**Solution.** For any argument z choose x with a x equal to z. Both outputs at z are b x. The choice may depend on z, since we only need equality at that one argument.
-/

theorem descentUnique (a b : N → M) (onto : Function.Surjective a)
    (j k : M → M) (hj : ∀ x, j (a x) = b x)
    (hk : ∀ x, k (a x) = b x) : j = k := by
  funext z
  obtain ⟨x, rfl⟩ := onto z
  exact (hj x).trans (hk x).symm

/-!
**Exercise 69.2 · Detecting movement.** Characterize the fixed values of j by their names. Is it enough for one name to be unchanged?

**Hint.** Write a fixed value z as a x. Compare b x with z before trying to reason about other names.

**Solution.** If j fixes z then every name x of z has second evaluation z by the rule. Conversely, one unchanged name suffices because the rule applied at that name computes j z. In the forward direction use surjectivity to get the one name asserted by the equivalence.
-/

theorem fixedName (a b : N → M) (onto : Function.Surjective a)
    (j : M → M) (hj : ∀ x, j (a x) = b x) (z : M) :
    j z = z ↔ ∃ x, a x = z ∧ b x = z := by
  constructor
  · intro h
    obtain ⟨x, rfl⟩ := onto z
    exact ⟨x, rfl, (hj x).symm.trans h⟩
  · rintro ⟨x, rfl, eq⟩
    exact (hj x).trans eq

/-!
# 70. Why a shift need not be elementary

An embedding of relational structures preserves atomic statements. A first-order elementary embedding preserves the truth of formulas with arbitrary nested quantifiers. The difference is already visible in a familiar shift. Embed the natural numbers into themselves by the successor operation. It preserves and reflects strict order. Zero has no predecessor, while its image has one. The extra witness lies outside the range.

## A counterexample with one quantifier

In the syntax of Chapter 8, slot zero after a quantifier is the new witness and slot one is the former parameter. To ask for a predecessor we test the relation from zero to one. Reversing them would ask a question to which every natural number gives the same answer.

**Example.** The identity evaluation and the successor evaluation have identical atomic diagrams for strict order on the natural numbers. Nevertheless the formula asserting the existence of a predecessor separates the two evaluations at the name zero.

**Proof.** Cancellation of successor gives the equality clause. Successor preserves and reflects strict inequalities by the successor law. There is no natural number below zero. The number zero itself is a witness below one. Both evaluations and the formula are specified in the next listing.
-/

def predecessor : Formula 1 := .ex (.rel 0 1)

theorem successorExample :
    Atomic (fun a b : Nat => a < b) id Nat.succ ∧
    ¬ predecessor.holds (fun a b : Nat => a < b) (fun _ => 0) ∧
    predecessor.holds (fun a b : Nat => a < b) (fun _ => 1) := by
  refine ⟨⟨fun _ _ => Nat.succ.injEq _ _ |>.symm.to_iff,
    fun _ _ => Nat.succ_lt_succ_iff.symm⟩, ?_, ?_⟩
  · change ¬ ∃ n : Nat, n < 0
    exact fun ⟨n, hn⟩ => Nat.not_lt_zero n hn
  · change ∃ n : Nat, n < 1
    exact ⟨0, Nat.zero_lt_one⟩

/-!
## Testing all formulas at named assignments

There is a direct remedy. For each formula p and tuple of names x ask whether p is true at the current values of x. Such a question is still binary, however many quantifiers occur in p. Making this a finite observation is an extra obligation. It cannot be inferred from agreement on atomic questions.

**Theorem 70.1 · From named tests to elementarity.** Suppose a is onto M and j sends a x to b x. If every formula has the same truth value at every tuple of names evaluated by a or by b, then j is elementary for E.

**Proof.** Take an arbitrary assignment of values to the finite set of free slots. Choose a name for each value. The resulting assignment evaluated by a recovers the original assignment point by point. Its evaluation by b gives the assignment obtained by applying j, by the substitution rule. Use the assumed test at this tuple of names. The choice also works for a sentence, whose assignment contains no entries.
-/

def ElementaryOn (E : M → M → Prop) (j : M → M) :=
  ∀ n (p : Formula n) (x : Fin n → M),
    p.holds E x ↔ p.holds E (fun i => j (x i))

def SameTheory (E : M → M → Prop) (a b : N → M) :=
  ∀ n (p : Formula n) (x : Fin n → N),
    p.holds E (fun i => a (x i)) ↔ p.holds E (fun i => b (x i))

theorem elementaryNames (E : M → M → Prop) (a b : N → M)
    (onto : Function.Surjective a) (j : M → M) (hj : ∀ x, j (a x) = b x)
    (same : SameTheory E a b) : ElementaryOn E j := by
  intro n p x
  obtain ⟨t, ht⟩ := Classical.skolem.mp (fun i => onto (x i))
  have l : (fun i => a (t i)) = x := funext ht
  have h : (fun i => b (t i)) = (fun i => j (x i)) :=
    funext (fun i => (hj _).symm.trans (congrArg j (ht i)))
  have test := same n p t
  rw [l,h] at test
  exact test

/-!
**Exercise 70.1 · Extracting the atomic part.** Derive agreement of atomic diagrams from agreement on all formulas with named assignments.

**Hint.** Use two slots and fill the first with x and the second with y.

**Solution.** For each pair of names evaluate the equality formula on those two slots and then the relation formula on the same assignment. The defining equations of satisfaction give exactly the desired equivalences. No selection of preimages is involved.
-/

theorem forgetQuantifiers (E : M → M → Prop) (a b : N → M)
    (same : SameTheory E a b) : Atomic E a b := by
  let pair := fun (x y : N) (i : Fin 2) => if i.val = 0 then x else y
  exact ⟨fun x y => same 2 (.eq 0 1) (pair x y),
    fun x y => same 2 (.rel 0 1) (pair x y)⟩

/-!
**Exercise 70.2 · Composition.** Prove that the composition of two elementary self maps is elementary. Why is the order of composition visible in the proof?

**Hint.** The second equivalence must start at the assignment produced by the first.

**Solution.** First use the equivalence for the inner map j. Apply the equivalence for k to the assignment of j-images. Its conclusion contains k evaluated at j of each argument, exactly the composite. Composing the two equivalences avoids a new induction on formulas.
-/

theorem composeElementary (E : M → M → Prop) (j k : M → M)
    (hj : ElementaryOn E j) (hk : ElementaryOn E k) :
    ElementaryOn E (fun x => k (j x)) :=
  fun n p x => (hj n p x).trans (hk n p (fun i => j (x i)))


/-!
# 71. The elementary shift criterion

We can now state exactly what a sequence of indiscernibles contributes to the construction of an embedding. The inputs are a single run, a language of tests, and an interpretation of names that can be compared by these tests. The conclusion is an elementary self map of the domain of values. The proof singles out the additional condition that makes the map move something.

## Finiteness of the questions

Fix e i x as the value of x after dropping i initial parameters. Suppose that for every formula p and every assignment of names to its slots the question about p at the corresponding values is observed by a finite test in the language. In a concrete construction one must exhibit these tests, for example by expressing each name by a term in finitely many parameters. The tests can be chosen separately for different assignments and formulas.

**Lemma 71.1.** Under these hypotheses the evaluations at any two positions have the same theory with names.

**Proof.** Fix a formula and a tuple of names. By assumption the question has one test on windows of a specified length. Apply Lemma 68.1 to the two given starting positions. The result is precisely the equivalence required for this formula at this assignment. Since the positions are arbitrary this works for a shift of any finite distance.
-/

def ObservesTheory (T : K → List I → Prop) (seq : Nat → I)
    (E : M → M → Prop) (e : Nat → N → M) :=
  ∀ n (p : Formula n) (x : Fin n → N),
    Observed T seq (fun i => p.holds E (fun k => e i (x k)))

theorem namedTransfer (tr : ∀ a b c, r a b → r b c → r a c)
    (run : Run r H s) {T : K → List I → Prop}
    (same : Indiscernible r T H) (E : M → M → Prop) (e : Nat → N → M)
    (obs : ObservesTheory T s E e) (i j : Nat) :
    SameTheory E (e i) (e j) :=
  fun n p x => transferTest r tr run same (obs n p x) i j

/-!
**Theorem 71.2 · The shift.** Assume transitivity, indiscernibility of H, a run through H and the finite observation hypothesis above. Suppose the names at position zero cover the whole domain and a name t changes value between positions zero and one. There is an injective elementary self map j following the one-step substitution rule. It moves the value of t.

**Proof.** Apply the lemma at positions zero and one. Its atomic part provides the two equivalences needed for descent. Theorem 69.1 gives an injective function satisfying the required rule. Theorem 70.1 promotes the function to an elementary embedding. If it fixed the value of t, its substitution rule would identify the two given distinct values. This contradicts the movement hypothesis.

The conclusion concerns the particular structure with domain M. Quantifier preservation for this structure does not assert that it is a model of set theory. A construction of indiscernibles for the full constructible universe would have to justify the class-sized interpretations and the existence of the appropriate indiscernibles. We have isolated a reusable implication and can inspect each input.
-/

theorem shiftCriterion (tr : ∀ a b c, r a b → r b c → r a c)
    (run : Run r H s) {T : K → List I → Prop}
    (same : Indiscernible r T H) (E : M → M → Prop) (e : Nat → N → M)
    (obs : ObservesTheory T s E e) (onto : Function.Surjective (e 0))
    (t : N) (move : e 0 t ≠ e 1 t) :
    ∃ j : M → M, (∀ x, j (e 0 x) = e 1 x) ∧ Function.Injective j ∧
      ElementaryOn E j ∧ j (e 0 t) ≠ e 0 t := by
  have theory := namedTransfer r tr run same E e obs 0 1
  obtain ⟨j, rule, inj, _⟩ :=
    descend E _ _ onto (forgetQuantifiers E _ _ theory)
  exact ⟨j, rule, inj, elementaryNames E _ _ onto j rule theory,
    fun h => move (h.symm.trans (rule t))⟩

/-!
**Exercise 71.1 · The first parameter.** Suppose the value of t at i is obtained by applying an injection q to the point of the run at i. Derive the movement hypothesis from irreflexivity.

**Hint.** Cancel q before using the run condition.

**Solution.** If the two values coincide, the injectivity of q identifies the first two points. The first step of the run then gives a self comparison, contrary to irreflexivity. This supplies a convenient witness to nontriviality when parameters themselves have names.
-/

theorem parameterMoves (irr : ∀ a, ¬ r a a) (run : Run r H s)
    (e : Nat → N → M) (q : I → M) (inj : Function.Injective q)
    (t : N) (value : ∀ i, e i t = q (s i)) : e 0 t ≠ e 1 t := by
  rw [value, value]
  intro h
  have step := run.2 0
  rw [inj h] at step
  exact irr _ step

/-!
**Exercise 71.2 · The cost of a chosen language.** Assume U has the closure properties from Theorem 66.2 and contains the tails. Produce a large indiscernible H and a run through H for the chosen tests. At what stage must the tests be fixed?

**Hint.** Choosing the interpretation of names is unnecessary for this part of the construction.

**Solution.** First use the theorem of simultaneous indiscernibility for the given family T. Start a run in the resulting large set by the selection argument of Chapter 67. The family T is an input to the first step. If one invents a new test after seeing the run, there is no reason for it to be among the questions already controlled. The separate observation hypothesis in the shift criterion prevents precisely that error.
-/

theorem supply (d : U.Diagonal r) (ct : U.ClosedUnder Nat)
    (ck : U.ClosedUnder K) (tails : U.Tails r) (T : K → List I → Prop) :
    ∃ D, U.large D ∧ Indiscernible r T D ∧ ∃ seq, Run r D seq := by
  obtain ⟨D, h, same⟩ := indiscernibles U r d ct ck T
  exact ⟨D, h, same, startRun U r tails D h⟩

/-!
# 72. A complete example and a boundary

Does the shift criterion ever give a proper elementary self embedding? To see all the quantifiers at work we will use a language that forgets almost everything about the ambient order. Interpret the binary relation on the natural numbers as always false. Equality is still part of the syntax. The successor map will be elementary in this reduct, although it failed for strict order in Chapter 70.

The obstacle to an induction on formulas is the missing point zero. An existential witness in the target could be exactly that point. We need a way of borrowing an unused name in the source. Since a formula has only finitely many free variables, there is always a fresh value.

## Renaming a finite assignment

Say that assignments a and b have the same equality pattern when two slots in a are equal precisely when the corresponding slots in b are equal. For example, the triples with entries 8, 3, 8 and 2, 4, 2 have the same pattern. Numeric order plays no role.

**Lemma 72.1 · Fresh values.** Every finite tuple of natural numbers has a strict upper bound.

**Proof.** For zero slots choose zero. For a successor number of slots, bound the tail by induction. Take the larger of the tail bound and one more than the first entry. This number strictly exceeds the value in each slot, so it is unused.
-/

def Pattern {n : Nat} (a b : Fin n → Nat) :=
  ∀ i j, a i = a j ↔ b i = b j

theorem fresh (n : Nat) (a : Fin n → Nat) : ∃ t, ∀ i, a i < t := by
  induction n with
  | zero => exact ⟨0, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih (fun i => a i.succ)
    refine ⟨max (a 0 + 1) t, ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact Nat.le_max_left _ _
    | succ i => exact Nat.lt_of_lt_of_le (ht i) (Nat.le_max_right _ _)

/-!
**Lemma 72.2 · One more slot.** Given assignments with the same pattern and a new first value x for the left assignment, choose a first value y for the right assignment so that the extended patterns still agree.

**Proof.** If x coincides with an old slot i, take y from slot i on the right. Comparisons with all the other old slots agree by the pattern hypothesis. If x is new, take a fresh value on the right using the previous lemma. Then every comparison with an old slot fails on both sides. In either case, comparisons between old slots are unchanged, comparing the new slot with itself succeeds, and the reversed comparisons follow by symmetry of equality.
-/

theorem extendPattern {n : Nat} {a b : Fin n → Nat} (h : Pattern a b)
    (x : Nat) : ∃ y, Pattern (Fin.cases x a) (Fin.cases y b) := by
  have row : ∃ y, ∀ i, x = a i ↔ y = b i := by
    by_cases hx : ∃ i, x = a i
    · obtain ⟨i, rfl⟩ := hx
      exact ⟨b i, h i⟩
    · obtain ⟨y, hy⟩ := fresh n b
      exact ⟨y, fun i => ⟨fun hi => False.elim (hx ⟨i, hi⟩),
        fun eq => False.elim ((Nat.ne_of_lt (hy i)) eq.symm)⟩⟩
  obtain ⟨y, test⟩ := row
  refine ⟨y, ?_⟩
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · exact test _
  · exact eq_comm.trans ((test _).trans eq_comm)
  · exact h _ _

/-!
**Theorem 72.3 · Equality determines truth.** In the structure on the natural numbers with empty relation, any two assignments with the same equality pattern satisfy the same formulas.

**Proof.** Induct on the formula. Equality is the hypothesis, and both relation tests are false. Negation and conjunction follow by applying the corresponding logical operations to the equivalences from induction. For an existential formula, begin with a witness x on the left. Extend the pattern to obtain y on the right. Induction on the body transfers its truth and makes y a witness. In the other direction use the same construction with the two assignments exchanged. It is this second direction that prevented a naive argument by shifting the witnesses.
-/

def blank (_ _ : Nat) : Prop := False

theorem patternTruth {n : Nat} (p : Formula n) (a b : Fin n → Nat)
    (h : Pattern a b) : p.holds blank a ↔ p.holds blank b := by
  induction p with
  | eq i j => exact h i j
  | rel i j => exact Iff.rfl
  | neg p ih => exact not_congr (ih a b h)
  | conj p q hp hq => exact and_congr (hp a b h) (hq a b h)
  | ex p ih =>
    simp only [Formula.holds]
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨y, hy⟩ := extendPattern h x
      exact ⟨y, (ih _ _ hy).mp hx⟩
    · rintro ⟨y, hy⟩
      obtain ⟨x, hx⟩ := extendPattern (a := b) (b := a)
        (fun i j => (h i j).symm) y
      exact ⟨x, (ih _ _ hx).mp hy⟩

/-!
**Exercise 72.1 · All injections.** Characterize the elementary self maps of this structure. In particular, exhibit a proper one.

**Hint.** One direction needs only the equality formula on two slots.

**Solution.** An injection preserves equality patterns, so Theorem 72.3 gives elementarity. Conversely, test equality on the assignment with the two proposed arguments. Reflection of equality gives injectivity. Successor is injective and omits zero. We have exhibited a proper elementary self map without using any large cardinal hypothesis.
-/

theorem pureMaps (j : Nat → Nat) :
    ElementaryOn blank j ↔ Function.Injective j := by
  constructor
  · intro h x y eq
    let a : Fin 2 → Nat := fun i => if i.val = 0 then x else y
    exact (h 2 (.eq 0 1) a).mpr eq
  · intro inj n p a
    exact patternTruth p a _ (fun i k => ⟨congrArg j, fun e => inj e⟩)

theorem properExample :
    ElementaryOn blank Nat.succ ∧ ¬ Function.Surjective Nat.succ := by
  refine ⟨(pureMaps _).mpr (fun _ _ => Nat.succ.inj), ?_⟩
  intro onto
  obtain ⟨x, hx⟩ := onto 0
  exact Nat.succ_ne_zero x hx

/-!
**Exercise 72.2 · Checking the observations.** Use the run of natural numbers in their ordinary order. Evaluate a name x at stage i as x plus i. Exhibit tests satisfying the finite observation requirement of Chapter 71, and apply the criterion. Why is the order used to make a run harmless here?

**Hint.** By the pattern theorem the required answers can already be computed at position zero. Use constant tests.

**Solution.** Index the tests by truth values, each test returning its index independently of the window. Every set is indiscernible for this family. Addition of a fixed natural number is injective, so every evaluation has the equality pattern of the original assignment. For each formula take the constant test for its answer on that assignment and a window of length zero. Evaluation at zero covers all values, and name zero moves to one. The shift criterion now supplies the map. Its rule identifies it with successor. The order governed the run externally. The relation interpreted inside the structure remained empty throughout.
-/

theorem constantObservation :
    ObservesTheory (fun (p : Prop) (_ : List Nat) => p) id blank
      (fun i x => x + i) := by
  intro n p x
  refine ⟨p.holds blank x, 0, ?_⟩
  intro i
  exact patternTruth p _ x (fun a b =>
    ⟨fun e => Nat.add_right_cancel e, fun e => congrArg (· + i) e⟩)

theorem shiftExample :
    ∃ j, ElementaryOn blank j ∧ j 0 ≠ 0 ∧ ∀ x, j x = x + 1 := by
  have run : Run (· < ·) (fun _ => True) (id : Nat → Nat) :=
    ⟨fun _ => trivial, fun i => Nat.lt_succ_self i⟩
  have same : Indiscernible (· < ·) (fun p (_ : List Nat) => p)
      (fun _ => True) := fun _ _ _ _ _ _ => Iff.rfl
  obtain ⟨j, rule, _, elem, move⟩ :=
    shiftCriterion (· < ·) (fun _ _ _ => Nat.lt_trans) run same blank
      (fun i x => x + i) constantObservation (fun x => ⟨x, rfl⟩) 0 (by decide)
  exact ⟨j, elem, move, rule⟩

end Partition
end LargeCardinals

/-!
# 73. One measure for each finite support

Suppose we want to describe an elementary embedding by recording how it acts at selected points of its target. A single seed may recover only a small part of that target. Taking several seeds at once lets us ask about their relations. The measurements for different finite lists of seeds must then agree whenever we forget coordinates. The purpose of the next four chapters is to construct an elementary extension from these local data.

## An example with three names

Choose names α, β and γ. Think of a row on all three names as a triple of values. A question about α and γ alone can be asked on this triple by ignoring the middle entry. If we have ultrafilters both on triples and on pairs, coherence asks that these two ways of deciding the question give the same answer. This applies to all sets of pairs, including relations between the entries. Agreement on single names alone would miss that information.

For an elementary embedding j with critical point κ and a set of ordinals λ at most j κ, take a finite support a contained in λ. Use as row space the functions from a to κ. In its image under j, consider the row assigning to j α the ordinal α for α in a. This row is available in the transitive target because it is finite and its entries are below j κ. Its domain is j a, since the image of a finite set consists precisely of the images of its members. Derive a measure by testing transformed subsets at this row as in Chapter 34.

For a contained in b, the restriction from b to a transforms into restriction from j b to j a. It sends the seed at b to the seed at a. Testing an inverse image at the larger seed therefore gives precisely the result of testing at the smaller seed. This explains the coherence law for measures derived from an embedding. Our construction uses its conclusion directly. It treats the directed system of ultrapowers underlying a short extender. Further requirements, including well-foundedness of the final model, will be considered separately.

## The projection laws

Let D be a nonempty collection of supports with a reflexive transitive relation of extension. Any two have a common extension. Each support a has its row space P a. A projection from b to a is specified whenever a is contained in b. Projecting from a to itself changes nothing, and projecting in two steps agrees with projecting directly. These are laws of functions, before any measures have been chosen.
-/

namespace LargeCardinals
namespace Towers

universe u

variable {D X M I : Type u} {P : D → Type u} {a b c : D}

structure Frame (P : D → Type u) where
  base : D
  sub : D → D → Prop
  refl : ∀ a, sub a a
  trans : ∀ {a b c}, sub a b → sub b c → sub a c
  join : ∀ a b, ∃ c, sub a c ∧ sub b c
  proj : ∀ {a b}, sub a b → P b → P a
  own : ∀ a i, proj (refl a) i = i
  chain : ∀ {a b c} (h : sub a b) (k : sub b c) i,
    proj h (proj k i) = proj (trans h k) i

structure Coherent (F : Frame P) where
  vote : ∀ a, Measure (P a)
  pull : ∀ {a b} (h : F.sub a b) (S : P a → Prop),
    (vote b).large (fun i => S (F.proj h i)) ↔ (vote a).large S

/-!
**Example 73.1 · Supports as lists.** Represent a finite set of names by a list. Inclusion means that every name in the first list occurs in the second. A row assigns a value to a name together with evidence of its occurrence. Repeated names add no coordinate, since evidence of membership is irrelevant to the value. The empty list is a base and concatenation is a common extension. Restriction simply supplies the new membership proof.

The supports here form a preorder. Distinct lists can give identical sets of names. Requiring antisymmetry would force us to identify these lists before doing anything with rows. The construction of a direct limit needs only the preorder laws.
-/

def Tuple (M : Type u) (s : List X) := {x // x ∈ s} → M

def lists (X M : Type u) : Frame (fun s : List X => Tuple M s) where
  base := []
  sub := fun s t => ∀ x, x ∈ s → x ∈ t
  refl := fun _ _ h => h
  trans := fun h k x hx => k x (h x hx)
  join := fun s t => ⟨s ++ t,
    fun _ hx => List.mem_append.mpr (Or.inl hx),
    fun _ hx => List.mem_append.mpr (Or.inr hx)⟩
  proj := fun h r x => r ⟨x.val, h x.val x.property⟩
  own := fun _ _ => rfl
  chain := fun _ _ _ => rfl

theorem restrictName {s t : List X} (h : (lists X M).sub s t)
    (r : Tuple M t) (x : X) (hs : x ∈ s) :
    (lists X M).proj h r ⟨x, hs⟩ = r ⟨x, h x hs⟩ := rfl

/-!
**Proposition 73.2 · A common source.** Suppose a single ultrafilter W on I and maps g a from I to the row spaces are given. If projecting g b to a agrees with g a almost everywhere for each inclusion, the pushforwards of W are coherent.

**Proof.** For a fixed inclusion, restrict to the large set on which the two row functions agree. Membership of their values in any set S is equivalent there. The substitution principle of Chapter 1 identifies the votes. We never intersect the agreement sets for all inclusions, so the assertion has no hidden completeness assumption.

This supplies easy examples. In the list frame start with a measure on full assignments X to M. Reading just the entries of each list commutes with every restriction, even before taking classes.
-/

def shared (F : Frame P) (W : Measure I) (g : ∀ a, I → P a)
    (ok : ∀ {a b} (h : F.sub a b),
      W.large (fun i => F.proj h (g b i) = g a i)) : Coherent F where
  vote := fun a => W.push (g a)
  pull := by
    intro a b h S
    exact W.replaceOn (ok h) (fun i eq => iff_of_eq (congrArg S eq))

def readLists (W : Measure (X → M)) : Coherent (lists X M) :=
  shared (lists X M) W (fun _ f x => f x.val)
    (fun _ => W.up (fun _ _ => rfl) W.full)

theorem listDecision (W : Measure (X → M)) {s t : List X}
    (h : (lists X M).sub s t) (S : Tuple M s → Prop) :
    ((readLists W).vote t).large (fun i => S ((lists X M).proj h i)) ↔
      ((readLists W).vote s).large S :=
  (readLists W).pull h S

/-!
**Exercise 73.1 · Stable completeness.** If the measure at b is closed under I-indexed intersections and a is below b, prove the same closure at a.

**Hint.** Pull back each set and then the desired conclusion.

**Solution.** The preimages at b are large by coherence. Intersect them using the hypothesis. This is exactly the preimage of the intersection at a, so coherence gives its largeness. No cardinal arithmetic or comparison of support sizes occurs.
-/

variable {F : Frame P} (U : Coherent F)

theorem lowerClosure (h : F.sub a b) (closed : (U.vote b).ClosedUnder I) :
    (U.vote a).ClosedUnder I := by
  intro A large
  apply (U.pull h _).mp
  exact closed (fun j i => A j (F.proj h i))
    (fun j => (U.pull h _).mpr (large j))

/-!
**Exercise 73.2 · A shared coordinate.** Suppose functions on two supports pull back to the same function almost everywhere on a common extension. Show that their pushforwards give the same vote on every set.

**Hint.** Test one set at the common extension.

**Solution.** Replace the function from the first support by the one from the second on the agreement set. Pull the resulting vote back to its original support using coherence. In particular a name appearing on different lists has a single distribution whenever the two coordinate readings agree after restriction.
-/

theorem commonVote (h : F.sub a c) (k : F.sub b c)
    (f : P a → M) (g : P b → M)
    (eq : (U.vote c).large (fun i => f (F.proj h i) = g (F.proj k i)))
    (S : M → Prop) :
    ((U.vote a).push f).large S ↔ ((U.vote b).push g).large S := by
  have e := (U.vote c).replaceOn eq
    (fun _ hit => iff_of_eq (congrArg S hit))
  exact (U.pull h (fun i => S (f i))).symm.trans
    (e.trans (U.pull k (fun i => S (g i))))


/-!
# 74. The direction of the factor maps

Projection of rows runs from a larger support to a smaller one. A function on rows travels in the opposite direction by precomposition. This reversal is the reason we obtain an increasing system of elementary embeddings from a decreasing system of restrictions.

Fix a nonempty structure M with binary relation E. At support a take the ultrapower by the measure there. For an inclusion h from a to b define the factor map to send the class of f to the class of f after projecting from b to a.

## Compatibility on a chain

**Proposition 74.1.** Every factor map is well defined and injective. The map for an identity inclusion is the identity. For successive inclusions of a in b and b in c the composite is the map directly from a to c.

**Proof.** The set of rows on which two functions agree pulls back under projection to the agreement set of their composites. By coherence, largeness is equivalent for these sets. The two directions give well-definedness and injectivity respectively. Projection to the same support is the identity. For composition take a representative f. At a row on c, the two-step result evaluates f after projecting twice. The chain law for the frame identifies that input with the one used by direct projection. We get equality of actual representatives even before taking classes.
-/

abbrev Stage (U : Coherent F) (M : Type u) (a : D) :=
  (U.vote a).Power M

def carry (h : F.sub a b) : Stage U M a → Stage U M b :=
  Quotient.lift (fun f => (U.vote b).pack (fun i => f (F.proj h i))) (by
    intro f g eq
    exact ((U.vote b).samePoint _ _).mpr
      ((U.pull h (fun i => f i = g i)).mpr eq))

theorem carryRow (h : F.sub a b) (f : P a → M) :
    carry U h ((U.vote a).pack f) =
      (U.vote b).pack (fun i => f (F.proj h i)) := rfl

theorem carryInj (h : F.sub a b) :
    Function.Injective (carry (M := M) U h) := by
  intro x y e
  obtain ⟨f, rfl⟩ := (U.vote a).representative x
  obtain ⟨g, rfl⟩ := (U.vote a).representative y
  rw [carryRow, carryRow] at e
  exact ((U.vote a).samePoint f g).mpr
    ((U.pull h (fun i => f i = g i)).mp (((U.vote b).samePoint _ _).mp e))

theorem ownStage (x : Stage U M a) : carry U (F.refl a) x = x := by
  obtain ⟨f, rfl⟩ := (U.vote a).representative x
  rw [carryRow]
  simp only [F.own]

theorem carryTwice (h : F.sub a b) (k : F.sub b c) (x : Stage U M a) :
    carry U k (carry U h x) = carry U (F.trans h k) x := by
  obtain ⟨f, rfl⟩ := (U.vote a).representative x
  rw [carryRow, carryRow, carryRow]
  simp only [F.chain]

/-!
## Reading a formula at a larger support

**Theorem 74.2.** Each factor map is elementary in the language of Chapter 8.

**Proof.** For each entry of a finite tuple at a choose a representing function. The set where the formula holds of the column is a set of rows at a. At b the representing functions of the image tuple are obtained by precomposition. Their column at a row is precisely the original column at its projection. Thus the success set at b is the inverse image of the success set at a. Apply coherence and the transfer theorem on the two supports.

The argument includes existential formulas. For example if an object at b satisfies a relation with parameters carried up from a, some object at a satisfies the original existence assertion. There is no assertion that the particular object first found belongs to the image of the factor. We shall rely on exactly this distinction when constructing the limit.
-/

def stageRel (E : M → M → Prop) (a : D) : Stage U M a → Stage U M a → Prop :=
  (U.vote a).liftRel E

theorem carryFormula (h : F.sub a b) (E : M → M → Prop) (d : M)
    {n : Nat} (p : Formula n) (v : Fin n → Stage U M a) :
    p.holds (stageRel U E b) (fun j => carry U h (v j)) ↔
      p.holds (stageRel U E a) v := by
  obtain ⟨s, hs⟩ := Classical.skolem.mp
    (fun j => (U.vote a).representative (v j))
  have eq : (U.vote a).classes s = v := funext hs
  rw [← eq]
  have transfer := (U.vote b).los E d p (fun j i => s j (F.proj h i))
  have decision := U.pull h (fun i => p.holds E (Measure.column s i))
  exact transfer.trans (decision.trans ((U.vote a).los E d p s).symm)

theorem carryRelation (h : F.sub a b) (E : M → M → Prop)
    (x y : Stage U M a) :
    stageRel U E b (carry U h x) (carry U h y) ↔ stageRel U E a x y := by
  obtain ⟨f, rfl⟩ := (U.vote a).representative x
  obtain ⟨g, rfl⟩ := (U.vote a).representative y
  exact U.pull h (fun i => E (f i) (g i))

/-!
**Exercise 74.1 · Ground parameters.** Show that every factor sends a ground element at the smaller stage to the same ground element at the larger one. How does the identity row behave?

**Hint.** Precompose a constant function and then precompose the identity function.

**Solution.** The first composite is the same constant, giving the commutative triangle for diagonal embeddings. The second composite is the projection. Its class lives in the ultrapower at b of the row space at a. Even the types tell us why it would be wrong to replace it by the full identity row of b.
-/

theorem carryGround (h : F.sub a b) (x : M) :
    carry U h ((U.vote a).diag x) = (U.vote b).diag x := rfl

theorem carryIdentity (h : F.sub a b) :
    carry U h ((U.vote a).pack id) = (U.vote b).pack (F.proj h) := rfl

/-!
**Exercise 74.2 · Two routes across a square.** Suppose a lies below b and c, which both lie below d. Starting with a point at a, compare its two images at d. What if b and c cannot be compared?

**Hint.** Compare each route with the direct map.

**Solution.** The composite through b and the composite through c both equal the map for the inclusion of a in d. An inclusion is a proposition, so any two proofs of that inclusion give the same projection. The argument never compares b and c. This is the essential compatibility needed when different common extensions are used to compare points.
-/

theorem square {d : D} (ab : F.sub a b) (ac : F.sub a c)
    (bd : F.sub b d) (cd : F.sub c d) (x : Stage U M a) :
    carry U bd (carry U ab x) = carry U cd (carry U ac x) :=
  (carryTwice U ab bd x).trans (carryTwice U ac cd x).symm


/-!
# 75. Comparing points on a union of supports

At the stage for α alone suppose we have a function of the α entry. At the stage for β and γ suppose we have a function of those two entries. To compare their classes, go to a support containing all three names. The new representatives can be evaluated on the same row. If we choose an even larger support, coherence gives the same answer. This elementary observation will define equality in a new structure.

## Equality eventually seen

A named point consists of a support a and a class at a. Declare two named points equivalent if at some common extension their images are equal. This definition avoids making a permanent choice of common extension.

**Lemma 75.1.** Eventual equality is an equivalence relation.

**Proof.** For reflexivity compare a point with itself at its own support. Symmetry reverses an equality. For transitivity suppose the first two points agree at c and the last two agree at d. Go up to a common extension e of c and d. Apply the respective factor maps into e to the two equalities. By the composition law the middle point has the same image along both paths. Transitivity of ordinary equality now makes e a witness to eventual equality of the outside points.

We use a dependent pair in Lean. Its first component records where the point lives. This determines the type of its second component. One must transport those second components to a common stage before even writing an equality between them.
-/

abbrev Named (U : Coherent F) (M : Type u) :=
  Sigma (fun a => Stage U M a)

def Same (p q : Named U M) : Prop :=
  ∃ c, ∃ h : F.sub p.1 c, ∃ k : F.sub q.1 c,
    carry U h p.2 = carry U k q.2

theorem forwardEquality {x : Stage U M a} {y : Stage U M b}
    {d : D} {h : F.sub a c} {k : F.sub b c}
    (eq : carry U h x = carry U k y) (cd : F.sub c d) :
    carry U (F.trans h cd) x = carry U (F.trans k cd) y := by
  rw [← carryTwice U h cd x, ← carryTwice U k cd y, eq]

theorem sameTrans {p q r : Named U M} (first : Same U p q)
    (second : Same U q r) : Same U p r := by
  obtain ⟨c, h, k, e⟩ := first
  obtain ⟨d, l, m, f⟩ := second
  obtain ⟨t, ct, dt⟩ := F.join c d
  exact ⟨t, F.trans h ct, F.trans m dt,
    (forwardEquality U e ct).trans (forwardEquality U f dt)⟩

def names (U : Coherent F) (M : Type u) : Setoid (Named U M) where
  r := Same U
  iseqv := {
    refl := fun p => ⟨p.1, F.refl _, F.refl _, rfl⟩
    symm := by
      rintro p q ⟨c, h, k, e⟩
      exact ⟨c, k, h, e.symm⟩
    trans := fun h k => sameTrans U h k }

abbrev Limit (U : Coherent F) (M : Type u) := Quotient (names U M)

def enter (a : D) (x : Stage U M a) : Limit U M :=
  Quotient.mk (names U M) ⟨a, x⟩

/-!
**Proposition 75.2 · Any common extension works.** Two points have the same image in the quotient if and only if their images agree at a prescribed common extension c. Every stage embeds injectively and passing to a higher stage leaves the quotient point unchanged.

**Proof.** Equality in the quotient yields agreement at some extension d. Choose e above c and d. The preceding composition argument gives equality at e. The two images at c must already have been equal, since the factor from c to e is injective. The converse simply uses c as a witness. For injectivity compare two points of one stage there. To see independence under transport compare a point and its transported copy at the higher stage.

The injectivity used on the way back down matters. In a general system of maps two unequal points might first become equal at a later stage. Our equivalence relation would still make sense but a comparison at an earlier support could then give the wrong answer.
-/

theorem equalAt (h : F.sub a c) (k : F.sub b c)
    (x : Stage U M a) (y : Stage U M b) :
    enter U a x = enter U b y ↔ carry U h x = carry U k y := by
  constructor
  · intro eq
    have same : Same U ⟨a, x⟩ ⟨b, y⟩ := Quotient.exact eq
    obtain ⟨d, ad, bd, hit⟩ := same
    obtain ⟨e, ce, de⟩ := F.join c d
    apply carryInj U ce
    rw [carryTwice, carryTwice]
    exact forwardEquality U hit de
  · intro eq
    apply Quotient.sound
    exact ⟨c, h, k, eq⟩

theorem enterInj (a : D) : Function.Injective (enter (M := M) U a) := by
  intro x y eq
  exact carryInj U (F.refl a) ((equalAt U _ _ x y).mp eq)

theorem enterCarry (h : F.sub a b) (x : Stage U M a) :
    enter U b (carry U h x) = enter U a x :=
  (equalAt U (F.refl b) h _ _).mpr (ownStage U _)

theorem hasName (z : Limit U M) : ∃ a, ∃ x, enter U a x = z :=
  Quotient.inductionOn z (fun p => ⟨p.1, p.2, rfl⟩)

/-!
## Putting a relation on the quotient

Define the limit relation between z and w by asking for a stage with representatives x and y of those points satisfying the stage relation there.

**Proposition 75.3.** At two points presented on one stage a, truth of the limit relation is exactly truth of the stage relation.

**Proof.** A positive test at a supplies the witnesses in the definition. Conversely let b witness the limit relation, possibly with different representatives. Go to c above a and b. Each representative from a agrees at c with the corresponding representative from b, by Proposition 75.2. Transport the true relation from b to c, substitute equals, and reflect it from c to a. This proves that the definition is insensitive to how the two points were presented.
-/

def limitRel (E : M → M → Prop) (z w : Limit U M) : Prop :=
  ∃ a, ∃ x y : Stage U M a,
    enter U a x = z ∧ enter U a y = w ∧ stageRel U E a x y

theorem relationAt (E : M → M → Prop) (x y : Stage U M a) :
    limitRel U E (enter U a x) (enter U a y) ↔ stageRel U E a x y := by
  constructor
  · rintro ⟨b, u, v, ex, ey, e⟩
    obtain ⟨c, h, k⟩ := F.join a b
    apply (carryRelation U h E x y).mp
    rw [← (equalAt U k h u x).mp ex, ← (equalAt U k h v y).mp ey]
    exact (carryRelation U k E u v).mpr e
  · exact fun e => ⟨a, x, y, rfl, rfl, e⟩

/-!
**Exercise 75.1 · Two supports.** Give a direct relation test for points presented at possibly different stages, using any one common extension.

**Hint.** Replace both names by their images at the chosen extension.

**Solution.** Transport both points. Their quotient images are unchanged by Proposition 75.2. At the new common support use Proposition 75.3. In the list example the concatenation of the two lists can always serve as this support.
-/

theorem compareAt (E : M → M → Prop) (h : F.sub a c) (k : F.sub b c)
    (x : Stage U M a) (y : Stage U M b) :
    limitRel U E (enter U a x) (enter U b y) ↔
      stageRel U E c (carry U h x) (carry U k y) := by
  rw [← relationAt U E, enterCarry, enterCarry]

/-!
**Exercise 75.2 · A finite tuple.** Show that any finite tuple of limit points can be presented on a single support. Include the case of zero entries.

**Hint.** Remove the first coordinate and use induction on the remaining tuple.

**Solution.** For an empty tuple take the base support and the empty assignment. For a longer tuple, present its first entry at a and the other entries together at b. Choose c above both, carry the chosen representatives to c and prepend the transported first entry. At position zero and at each successor position the comparison follows from invariance under transport. There is no corresponding argument for countably many supports without more directedness.
-/

theorem gather {n : Nat} (v : Fin n → Limit U M) :
    ∃ a, ∃ s : Fin n → Stage U M a, ∀ j, enter U a (s j) = v j := by
  induction n with
  | zero => exact ⟨F.base, Fin.elim0, fun j => Fin.elim0 j⟩
  | succ n ih =>
    obtain ⟨a, x, hx⟩ := hasName U (v 0)
    obtain ⟨b, s, hs⟩ := ih (fun j => v j.succ)
    obtain ⟨c, h, k⟩ := F.join a b
    refine ⟨c, Fin.cases (carry U h x) (fun j => carry U k (s j)), ?_⟩
    intro j
    cases j using Fin.cases with
    | zero => exact (enterCarry U h x).trans hx
    | succ j => exact (enterCarry U k (s j)).trans (hs j)


/-!
# 76. Why the direct limit is elementary

We have a quotient, a relation and an injective map from each stage. The real question is what happens to witnesses. A parameter may come from one support and a witness from another. No single stage has access to all possible future witnesses. Elementarity will allow us to work with one at a time.

## Moving a witness to a common support

**Theorem 76.1 · Elementarity of the stage maps.** For any formula of Chapter 8 and any tuple at a fixed support a, the formula is true there if and only if it is true of the image tuple in the limit.

**Proof.** Proceed by induction on the formula, allowing the stage and assignment to vary. Equality is handled by injectivity and the relation by Proposition 75.3. Negation and conjunction follow from the induction hypotheses.

Suppose an existential statement holds at a. Choose a witness there and send it to the quotient. The induction hypothesis for the body shows that this is a witness in the limit. In the converse direction choose a witness in the limit and present it on some support b. Choose c above a and b. Carry the parameters and the witness to c. Their limit images are still the given parameters and witness, by Proposition 75.2. Apply the induction hypothesis for the body at c. We have proved the existential statement in the stage at c for the transported parameters. The factor map from a to c is elementary by Theorem 74.2, so the original existential statement holds at a.

The proof goes down from c with an existence assertion. Trying to go down with the selected witness itself would require a surjectivity property the factor maps need not have.
-/

theorem enterFormula (E : M → M → Prop) (d : M) {n : Nat}
    (p : Formula n) (a : D) (v : Fin n → Stage U M a) :
    p.holds (limitRel U E) (fun j => enter U a (v j)) ↔
      p.holds (stageRel U E a) v := by
  induction p generalizing a with
  | eq j k =>
    exact ⟨fun h => enterInj U a h, fun h => congrArg (enter U a) h⟩
  | rel j k => exact relationAt U E (v j) (v k)
  | neg p ih => exact not_congr (ih a v)
  | conj p q ih ik => exact and_congr (ih a v) (ik a v)
  | ex p ih =>
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨b, y, rfl⟩ := hasName U z
      obtain ⟨c, h, k⟩ := F.join a b
      apply (carryFormula U h E d (.ex p) v).mp
      let t := fun j => carry U h (v j)
      refine ⟨carry U k y, ?_⟩
      apply (ih c (Fin.cases (carry U k y) t)).mp
      rw [Worlds.extendImage]
      simp only [t, enterCarry]
      exact hz
    · rintro ⟨x, hx⟩
      have lift := (ih a (Fin.cases x v)).mpr hx
      rw [Worlds.extendImage] at lift
      exact ⟨enter U a x, lift⟩

/-!
**Corollary 76.2.** The map taking a ground element to its diagonal class at the base stage and then to the limit is elementary. Any other starting stage gives exactly the same map.

**Proof.** The indicated composition preserves and reflects formulas, first by the diagonal theorem of Chapter 8 and then by Theorem 76.1. For independence, compare the two diagonal classes at a common extension. By Exercise 74.1 their images there are the same diagonal class. Their quotient points are therefore equal.

In a system derived from a class embedding this is the analogue of the extender embedding. Our checked statement constructs the map on any type with a binary relation and checks the indicated language. Passing from a structure whose domain is a type to the whole universe calls for the class considerations of Chapter 13.
-/

def ground (x : M) : Limit U M :=
  enter U F.base ((U.vote F.base).diag x)

theorem groundAt (a : D) (x : M) :
    ground U x = enter U a ((U.vote a).diag x) := by
  obtain ⟨c, h, k⟩ := F.join F.base a
  exact (equalAt U h k _ _).mpr rfl

theorem groundFormula (E : M → M → Prop) (d : M) {n : Nat}
    (p : Formula n) (v : Fin n → M) :
    p.holds (limitRel U E) (fun j => ground U (v j)) ↔ p.holds E v :=
  (enterFormula U E d p F.base
    (fun j => (U.vote F.base).diag (v j))).trans
    ((U.vote F.base).elementary E d p v)

/-!
## Comparison with a target model

Return to the motivating embedding of Chapter 73. For a support a, send the class of f at a to the value of j f at the seed for a. As in Exercise 34.1 the equality test gives well-definedness and injectivity. For any fixed formula, Łoś at a says it holds just when its success set belongs to the measure. By definition of the measure, this means that the transformed success set contains the seed. Elementarity of j identifies the latter assertion with truth at the transformed values of the representatives in the target. Thus each evaluation map is elementary. The seed projection identity gives compatibility with the factor maps.

We now prove a comparison theorem using just that compatibility and elementarity. This separates the construction of a direct limit from a reason for trusting that it is well founded.

**Theorem 76.3 · Comparison.** Suppose that from every stage we have a map to one structure N, and applying a factor map before the map to N has no effect. There is a unique map from the limit agreeing with these maps. If every given map is elementary, the resulting map is elementary.

**Proof.** Send a named point to the prescribed value at its own stage. For equivalent names take a support where their images agree. Evaluating there gives the same result for both, and compatibility gives the original values. Hence we have a well-defined map from the quotient. Each point has a name, so no other map with the required values is possible.

Given a formula with a finite tuple in the quotient, gather all its entries at one stage by Exercise 75.2. The formula has the same truth value in the limit and at that stage by Theorem 76.1. By elementarity of the given map at this stage the truth value agrees with that in N. The tuple used in N is exactly the image tuple under the quotient map.
-/

variable {N : Type u}

def Compatible (q : ∀ a, Stage U M a → N) : Prop :=
  ∀ {a b} (h : F.sub a b) x, q b (carry U h x) = q a x

def compare (q : ∀ a, Stage U M a → N) (ok : Compatible U q) :
    Limit U M → N :=
  Quotient.lift (fun p : Named U M => q p.1 p.2) (by
    intro x y same
    obtain ⟨c, h, k, hit⟩ := show Same U x y from same
    exact (ok h x.2).symm.trans ((congrArg (q c) hit).trans (ok k y.2)))

theorem compareValue (q : ∀ a, Stage U M a → N) (ok : Compatible U q)
    (a : D) (x : Stage U M a) :
    compare U q ok (enter U a x) = q a x := rfl

theorem compareUnique (q : ∀ a, Stage U M a → N) (ok : Compatible U q)
    (g : Limit U M → N) (values : ∀ a x, g (enter U a x) = q a x) :
    g = compare U q ok := by
  funext z
  obtain ⟨a, x, rfl⟩ := hasName U z
  exact values a x

theorem compareFormula (q : ∀ a, Stage U M a → N) (ok : Compatible U q)
    (E : M → M → Prop) (d : M) (R : N → N → Prop)
    (elem : ∀ (a : D) (m : Nat) (p : Formula m) (v : Fin m → Stage U M a),
      p.holds R (fun j => q a (v j)) ↔ p.holds (stageRel U E a) v)
    {n : Nat} (p : Formula n) (v : Fin n → Limit U M) :
    p.holds R (fun j => compare U q ok (v j)) ↔
      p.holds (limitRel U E) v := by
  obtain ⟨a, s, hs⟩ := gather U v
  have eq : (fun j => enter U a (s j)) = v := funext hs
  rw [← eq]
  exact (elem a n p s).trans (enterFormula U E d p a s).symm

/-!
**Exercise 76.1 · Range of the comparison.** Describe the image of the limit in N. When can the comparison hit a point that is missed by each stage separately?

**Hint.** Name a proposed preimage by a stage and a point of that stage.

**Solution.** Its image is the union of the stage images. Every limit point has a name and its comparison value is precisely the value at that stage. Conversely any point coming from a stage is the image of its name in the limit. Thus a point missed by every stage cannot appear. In the embedding example the image consists exactly of values of transformed functions at the various finite seeds. Equality with the whole target would require a separate generation hypothesis.
-/

theorem comparisonRange (q : ∀ a, Stage U M a → N) (ok : Compatible U q)
    (y : N) :
    (∃ z, compare U q ok z = y) ↔ ∃ a, ∃ x, q a x = y := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨a, x, rfl⟩ := hasName U z
    exact ⟨a, x, hz⟩
  · rintro ⟨a, x, hx⟩
    exact ⟨enter U a x, hx⟩

/-!
**Exercise 76.2 · A descending sequence.** Assume the target relation has no infinite descending sequence. Prove that the limit has none if the compatible maps preserve the stage relations. Do we need elementarity for this conclusion?

**Hint.** Map a proposed descent into the target one edge at a time.

**Solution.** Each edge in the limit comes from an edge at a stage. Preservation and compatibility make its image an edge of the target relation. A descending sequence therefore maps to a descending sequence. Only preservation was used. For an extender derived from an embedding into a transitive class, membership in the target supplies the required obstruction to descent. For an abstract family of measures, the work of proving well-foundedness still has to be done. A countable chain of points may require infinitely many distinct supports, and the finite union argument of Chapter 75 does not put them all in one stage.
-/

theorem limitNoDescent (q : ∀ a, Stage U M a → N) (ok : Compatible U q)
    (E : M → M → Prop) (R : N → N → Prop)
    (maps : ∀ a x y, stageRel U E a x y → R (q a x) (q a y))
    (wf : Measure.NoDescent R) : Measure.NoDescent (limitRel U E) := by
  intro f step
  apply wf (fun n => compare U q ok (f n))
  intro n
  obtain ⟨a, x, y, ex, ey, hit⟩ := step n
  rw [← ex, ← ey]
  exact maps a x y hit

end Towers
end LargeCardinals

/-!
# 77. Finding a smaller elementary world

## Can we throw most of a structure away?

In a comparison argument one may want a small structure containing a few specified objects and still capable of making all the first-order decisions about them correctly. Imagine starting with a large structure and circling the objects needed for a calculation. For every existential assertion true of circled parameters, circle one witness. The new witnesses become parameters in their own right. How much of the structure must eventually be circled?

Our setting for the next four chapters is a set A with one binary relation E. A part P of A is a predicate. The induced structure consists of objects x equipped with a proof of P(x), and its relation simply compares the underlying objects using E. We use the syntax of Chapter 8 and the definition of elementarity in Chapter 41. Write v for the map forgetting the proof of membership in P.

The **witness condition** says that whenever a formula with one distinguished slot has a solution in A for parameters from P, it has a solution lying in P. Crucially, both satisfaction tests in this condition are made in A. This is a useful test because there is as yet no information about the truth of complicated formulas in the smaller structure.
-/

namespace SmallWorld

open LargeCardinals Iteration

variable {A : Type} (E : A → A → Prop) (P : A → Prop)

def inside (x y : Subtype P) : Prop := E x.val y.val

def Witnesses : Prop :=
  ∀ {n : Nat} (p : Formula (n+1)) (a : Fin n → Subtype P),
    (∃ x, p.holds E (Fin.cases x (fun t => (a t).val))) →
    ∃ y : Subtype P, p.holds E (Fin.cases y.val (fun t => (a t).val))

/-!
**Theorem 77.1 · Tarski–Vaught test.** The inclusion of the induced structure on P is elementary if and only if the witness condition holds.

**Proof.** Assume elementarity. Bring an ambient existential assertion down to the smaller structure. Its semantics there supplies a witness y from P. Apply elementarity once more to the body with y followed by the old tuple. This time carry truth up. The resulting assertion is exactly the ambient witness condition.

Conversely, proceed by induction on formulas. Equality is reflected because the underlying object determines an element of the subtype. Atomic relations agree by definition. Negation and conjunction follow by logic. Suppose the formula asks for some x satisfying p. If true in A, the witness condition allows us to take a y in P such that p is true of y and the parameters in A. By induction p holds of them in the smaller structure. This proves the desired existential there. Conversely bring any witness in the smaller structure up to A using induction on the body.

One might try to test witnesses only for atomic formulas. The proof shows the obstruction. In the existential step the body can itself contain negations and quantifiers. The induction requires a witness that satisfies that entire body.
-/

theorem test : Elementary (inside E P) E Subtype.val ↔ Witnesses E P := by
  constructor
  · intro e n p a h
    obtain ⟨y, hy⟩ := (e (.ex p) a).mp h
    have t := (e p (Fin.cases y a)).mpr hy
    rw [Worlds.extendImage] at t
    exact ⟨y, t⟩
  · intro w n p a
    induction p with
    | eq j k => exact ⟨Subtype.ext, fun h => congrArg Subtype.val h⟩
    | rel j k => exact Iff.rfl
    | neg p ih => exact not_congr (ih a)
    | conj p q ih ig => exact and_congr (ih a) (ig a)
    | ex p ih =>
      constructor
      · intro h
        obtain ⟨y, hy⟩ := w p a h
        refine ⟨y, (ih (Fin.cases y a)).mp ?_⟩
        rw [Worlds.extendImage]
        exact hy
      · rintro ⟨y, hy⟩
        have t := (ih (Fin.cases y a)).mpr hy
        rw [Worlds.extendImage] at t
        exact ⟨y.val, t⟩

/-!
## What a witness can distinguish

Suppose two distinct objects x and y have different predecessors in the ambient structure. We want to ensure the difference is visible in the smaller structure whenever both objects are there. The formula that asks for a predecessor of x which fails to be a predecessor of y has two parameters. After inserting the witness into slot zero, x is in slot one and y in slot two. The opposite type of difference is covered by switching the parameters.

If E is extensional, this observation implies extensionality of the induced relation under the witness condition. To prove it directly, suppose the predecessors within P of x and y coincide. If some ambient predecessor of x fails to be a predecessor of y, reflect this difference to P. The reflected difference contradicts the hypothesis. Reversing the roles yields the other inclusion, and ambient extensionality gives equality.

This step genuinely needs a hypothesis. Consider three points u, x, y with edges only from u to x and from x to y. The predecessor sets are empty, the singleton u and the singleton x. They are all distinct. Restrict to u and y. Both now have empty predecessor sets. The lost middle point x would have witnessed a difference.
-/

def gap : Formula 3 := .conj (.rel 0 1) (.neg (.rel 0 2))

theorem gapWitness (w : Witnesses E P) (x y : Subtype P)
    (h : ∃ z, E z x.val ∧ ¬ E z y.val) :
    ∃ a : Subtype P, E a.val x.val ∧ ¬ E a.val y.val := by
  let s : Fin 2 → Subtype P := Fin.cases x (fun _ => y)
  exact w gap s h

theorem smallerExt (ext : Worlds.Extensional E) (w : Witnesses E P) :
    Worlds.Extensional (inside E P) := by
  intro x y same
  apply Subtype.ext
  apply ext
  intro z
  constructor
  · intro zx
    apply Classical.byContradiction
    intro no
    obtain ⟨a, ax, ay⟩ := gapWitness E P w x y ⟨z, zx, no⟩
    exact ay ((same a).mp ax)
  · intro zy
    apply Classical.byContradiction
    intro no
    obtain ⟨a, ay, ax⟩ := gapWitness E P w y x ⟨z, zy, no⟩
    exact ax ((same a).mpr ay)

/-!
## Exercises with solutions

**Exercise 77.1 · The empty tuple.** If A is inhabited and P satisfies the witness condition, prove that P is inhabited. Explain the role of formulas without parameters.

**Hint.** Ask for an object equal to itself.

**Solution.** Apply the condition to the equality of slot zero with itself, with the unique assignment of zero old slots. Any inhabitant of A is a witness in A. The resulting subtype witness inhabits P. Restricting the test to nonempty parameter lists would have let the empty part pass vacuously.
-/

theorem witnessPoint (w : Witnesses E P) (x : A) : Nonempty (Subtype P) := by
  obtain ⟨y, _⟩ := w (n := 0) (.eq 0 0) Fin.elim0 ⟨x, rfl⟩
  exact ⟨y⟩

/-!
**Exercise 77.2 · Unique definitions.** Suppose a formula with parameters in P defines exactly one object in A. Show that this object belongs to P. Does the argument apply to every object of a definable pair?

**Hint.** Obtain the witness first, then ask what forces its identity.

**Solution.** Given the defining formula and the unique object x, invoke the witness condition. It produces y in P satisfying the same formula in A. By uniqueness y equals x. For a pair the witness condition applied once gives only one member. After finding it we can use it as an extra parameter and require inequality to it. This isolates the second member, which must therefore also be in P.
-/

theorem uniqueInPart (w : Witnesses E P) {n : Nat}
    (p : Formula (n+1)) (a : Fin n → Subtype P) (x : A)
    (h : p.holds E (Fin.cases x (fun t => (a t).val)))
    (one : ∀ y, p.holds E (Fin.cases y (fun t => (a t).val)) → y = x) :
    P x := by
  obtain ⟨y, hy⟩ := w p a ⟨x, h⟩
  exact one y.val hy ▸ y.property

/-!
# 78. Counting finite descriptions

## The cost of a witness list

Closing under witnesses looks expensive. At a single round one must consider every formula, every arity and every tuple already available. We will show explicitly why this can be done with just countably many descriptions when we start with a countable list of parameters. The construction will code whole finite trees of choices, including witnesses used to obtain later witnesses.

Here **at most countable** means admitting an injection into the natural numbers. A coding is an injection of that kind. We do not require that a given natural number decode to a legitimate expression. Nor do we need to decide truth of the coded formulas in an arbitrary structure. Counting syntax and evaluating syntax are separate tasks.

## A pairing function with space to spare

Code the pair (a,b) by the square of a plus b, followed by adding a. To remove any ambiguity, if s equals a plus b then the answer is s² + a. Thus pairs of sum s are assigned consecutive values from s² through s² + s. The next interval begins at the square of s plus one, which equals s² + 2s + 1 and is strictly larger than the previous endpoint. Within an interval, the offset determines a and the sum determines b.

**Lemma 78.1.** Equality of pair codes is equivalent to equality in both coordinates.

**Proof.** If s is less than the other sum t then s plus one is at most t, so the next interval already starts no later than the interval for t. Every code at sum s is strictly smaller than every code at sum t. The reversed inequality is excluded in the same way. Once the sums are equal, cancel their common square, then cancel the first coordinates from the sums. The converse follows by substitution.
-/

namespace Codes

def pair (a b : Nat) := (a+b) * (a+b) + a

theorem earlierBand {a b c d : Nat} (h : a+b < c+d) :
    pair a b < pair c d := by
  have t : a+b+1 ≤ c+d := h
  have k := Nat.mul_le_mul t t
  rw [Nat.succ_mul, Nat.mul_succ] at k
  unfold pair
  omega

theorem pairEq (a b c d : Nat) : pair a b = pair c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have s : a+b = c+d := by
      rcases Nat.lt_trichotomy (a+b) (c+d) with e | e | e
      · exact False.elim ((Nat.ne_of_lt (earlierBand e)) h)
      · exact e
      · exact False.elim ((Nat.ne_of_lt (earlierBand e)) h.symm)
    unfold pair at h
    rw [s] at h
    omega
  · rintro ⟨rfl, rfl⟩
    rfl

/-!
## Formulas as tagged trees

At a node of the syntax tree place a tag. Use zero for equality, one for the binary relation, two for negation, three for conjunction and four for existential quantification. Pair the tag with the data needed to reconstruct the node. At either atom the data are the pair of slot numbers. A unary node needs the code of its child. Conjunction needs the ordered pair of its two child codes.

For example the formula comparing slots zero and one by E has data code one, since the sum of the slot numbers is one and the first slot is zero. Its total code is the pair code of one and one, namely five. Its negation therefore has code equal to the pair code of two and five, namely fifty-one.

**Proposition 78.2.** For fixed arity the formula code is injective.

**Proof.** Induct on the first formula and compare with a second one. Pair injectivity forces their outer tags to agree. Two atomic formulas then have the same slot numbers, which determine the elements of the same finite index type. At a negation or existential node we get equality of the single child codes. At a conjunction, use pair injectivity once more to recover both equalities. Induction reconstructs each child. In the existential case both children have the same increased arity, exactly what the inductive statement needs.
-/

def formula : {n : Nat} → Formula n → Nat
  | _, .eq i j => pair 0 (pair i.val j.val)
  | _, .rel i j => pair 1 (pair i.val j.val)
  | _, .neg p => pair 2 (formula p)
  | _, .conj p q => pair 3 (pair (formula p) (formula q))
  | _, .ex p => pair 4 (formula p)

theorem applyTwo {X Y Z : Type} (f : X → Y → Z)
    {a b : X} {c d : Y} (h : a = b) (g : c = d) : f a c = f b d := by
  rw [h, g]

theorem formulaInj {n : Nat} (p q : Formula n)
    (h : formula p = formula q) : p = q := by
  induction p with
  | eq i j =>
    cases q <;> simp [formula, pairEq] at h
    exact applyTwo Formula.eq (Fin.ext h.1) (Fin.ext h.2)
  | rel i j =>
    cases q <;> simp [formula, pairEq] at h
    exact applyTwo Formula.rel (Fin.ext h.1) (Fin.ext h.2)
  | neg p ih =>
    cases q <;> simp [formula, pairEq] at h
    exact congrArg Formula.neg (ih _ h)
  | conj p q ih ig =>
    cases q <;> simp [formula, pairEq] at h
    exact applyTwo Formula.conj (ih _ h.1) (ig _ h.2)
  | ex p ih =>
    cases q <;> simp [formula, pairEq] at h
    exact congrArg Formula.ex (ih _ h)

/-!
## A row of codes

For a tuple of length zero use zero. For a nonempty tuple pair its first entry with the code of its tail. At fixed length this rule is injective. Indeed a pair equality gives equality of the first entries and equality of the tail codes. By induction the tails are equal. Slot zero and every successor slot therefore agree, proving equality of the tuples by function extensionality.

Length matters here. The empty row and the row containing just zero both have code zero. For rows of varying length we will store their length separately in an outer pair. When the length can already be recovered from the surrounding syntax, there is no need to record it twice.
-/

def row : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _+1, a => pair (a 0) (row (fun t => a t.succ))

theorem rowInj {n : Nat} (a b : Fin n → Nat)
    (h : row a = row b) : a = b := by
  induction n with
  | zero => exact funext (fun t => Fin.elim0 t)
  | succ n ih =>
    simp only [row, pairEq] at h
    have e := ih (fun t => a t.succ) (fun t => b t.succ) h.2
    funext t
    cases t using Fin.cases with
    | zero => exact h.1
    | succ u => exact congrFun e u

/-!
## Exercises with solutions

**Exercise 78.1 · Supply the arity.** Give two formulas of different arities with identical formula code. Repair the problem by coding the pair of arity and formula. Prove the repaired coding injective.

**Hint.** Equality of slot zero with itself does not use any other available slot.

**Solution.** Use that equality at arity one and at arity two. Their tags and both slot numbers coincide. In the repaired coding, the outer pair first gives equality of arities. Substitute this equality before comparing the formulas, which now have the same type. Proposition 78.2 then applies.
-/

abbrev ArityForm := Σ n, Formula n

def withArity (p : ArityForm) := pair p.1 (formula p.2)

theorem repeatedCode : formula (.eq (0 : Fin 1) 0) =
    formula (.eq (0 : Fin 2) 0) := rfl

theorem arityInj : Function.Injective withArity := by
  rintro ⟨n, p⟩ ⟨m, q⟩ h
  have e := (pairEq n (formula p) m (formula q)).mp h
  obtain ⟨rfl, same⟩ := e
  rw [formulaInj p q same]

/-!
**Exercise 78.2 · A row of objects.** Suppose each object has an injective natural code. Prove that coding a fixed-length row of their codes determines the original tuple of objects.

**Hint.** Recover the row of numbers before the row of objects.

**Solution.** Row injectivity yields equality of the tuples of numbers as functions on the finite slot type. Apply that equality at an arbitrary slot and cancel the object coding. All slots agree, so the original tuples agree.
-/

theorem objectRows {X : Type} (code : X → Nat)
    (inj : Function.Injective code) {n : Nat} (a b : Fin n → X)
    (h : row (fun t => code (a t)) = row (fun t => code (b t))) :
    a = b := by
  have e := rowInj (fun t => code (a t)) (fun t => code (b t)) h
  exact funext (fun t => inj (congrFun e t))

end Codes

/-!
# 79. The countable Skolem hull

## Names for the objects we keep

Start with a list a of parameters in A indexed by the natural numbers. Repetitions are allowed, so a finite nonempty list can be extended by repeating its first point. To work without prescribed parameters in a nonempty structure, choose one point and use the constant list.

For every formula p with one distinguished slot and every assignment of the remaining n slots, select a solution in A when one exists. When there is no solution, use a fixed default point. The resulting functions of finite tuples are called **Skolem functions** for the structure. Their existence here is an external application of choice to a set of requests. There is no claim that they are definable in the original language or that the structure itself knows the choice we made.

The **Skolem hull** of the list, for the given functions, is obtained by evaluating finite terms. A leaf refers to an entry of a. An internal node carries a formula with n parameters and n child terms. Evaluate the children, then apply the corresponding Skolem function to the resulting tuple. This includes nodes of arity zero. A finite term records the entire history of choices needed to obtain its value.
-/

structure Selection where
  pick : ∀ {n : Nat}, Formula (n+1) → (Fin n → A) → A
  valid : ∀ {n : Nat} (p : Formula (n+1)) (s : Fin n → A),
    (∃ x, p.holds E (Fin.cases x s)) → p.holds E (Fin.cases (pick p s) s)

noncomputable def selection (d : A) : Selection E := by
  classical
  refine {
    pick := fun p s =>
      if h : ∃ x, p.holds E (Fin.cases x s) then h.choose else d
    valid := ?_ }
  intro n p s h
  rw [dite_eq_left h]
  exact h.choose_spec

inductive Term where
  | leaf : Nat → Term
  | node (n : Nat) : Formula (n+1) → (Fin n → Term) → Term

namespace Term

open Codes

def number : Term → Nat
  | .leaf i => pair 0 i
  | .node n p s => pair 1 (pair n (pair (formula p)
      (row (fun t => number (s t)))))

/-!
**Lemma 79.1.** The collection of terms is at most countable.

**Proof.** The number assigned above stores either a leaf index or the triple consisting of arity, formula code and row of child numbers, using different initial tags. To prove it injective, induct on the first term. Tag equality determines whether the other term is a leaf or a node. The leaf indices can be read off immediately. For nodes recover the common arity first. Proposition 78.2 recovers the formula and the row argument recovers each child number. Apply the induction hypothesis at every child. The two child functions are equal by extensionality, determining the node.

Observe that the coding concerns the terms themselves. Two very different terms can denote the same element. If the initial list is constant, even distinct leaves already do so.
-/

theorem sameTerm (u v : Term) (h : number u = number v) : u = v := by
  induction u generalizing v with
  | leaf i =>
    cases v with
    | leaf j => exact congrArg leaf ((pairEq 0 i 0 j).mp h).2
    | node => simp [number, pairEq] at h
  | node n p s ih =>
    cases v with
    | leaf => simp [number, pairEq] at h
    | node m q t =>
      simp only [number, pairEq] at h
      obtain ⟨_, rfl, e, g⟩ := h
      have rowEq := rowInj (fun j => number (s j))
        (fun j => number (t j)) g
      have children : s = t := funext (fun j => ih j _ (congrFun rowEq j))
      rw [children, formulaInj p q e]

end Term

namespace Selection

variable {E} (S : Selection E) (a : Nat → A)

def value : Term → A
  | .leaf i => a i
  | .node _ p s => S.pick p (fun t => value (s t))

def hull (x : A) : Prop := ∃ u, S.value a u = x

def Closed (Q : A → Prop) : Prop :=
  ∀ {n : Nat} (p : Formula (n+1)) (s : Fin n → A),
    (∀ t, Q (s t)) → Q (S.pick p s)

/-!
## Closing the parameter list

**Theorem 79.2 · Downward Löwenheim–Skolem in one relation.** Every list of parameters in a structure with one binary relation is contained in an at most countable elementary substructure.

**Proof.** Fix Skolem functions and take the hull just defined. Each parameter belongs to it by a leaf. Given a tuple of hull elements, select a representing term for each entry. A node with precisely these children evaluates to the chosen Skolem value. Thus the hull is closed under every chosen function. In particular any satisfiable witness request with hull parameters receives a witness in the hull. By Theorem 77.1 the inclusion is elementary.

To see the size bound, choose for each hull element one term denoting it and take the number of that term. Equality of numbers gives equality of chosen terms by Lemma 79.1. Evaluating gives equality of the elements. The resulting injection into the natural numbers proves the bound.

If A is infinite the resulting hull cannot be finite. Were it finite, each of its elements could be included in one finite parameter list. In the ambient structure there is an element different from every entry. The finite conjunction of these inequalities is a formula, so the witness condition would give one more element in the hull.
-/

theorem includes (i : Nat) : S.hull a (a i) := ⟨.leaf i, rfl⟩

theorem closes : S.Closed (S.hull a) := by
  intro n p s h
  obtain ⟨u, hu⟩ := Classical.skolem.mp h
  refine ⟨.node n p u, ?_⟩
  exact congrArg (S.pick p) (funext hu)

theorem fulfills (Q : A → Prop) (h : S.Closed Q) : Witnesses E Q := by
  intro n p s yes
  let b := fun t => (s t).val
  exact ⟨⟨S.pick p b, h p b (fun t => (s t).property)⟩, S.valid p b yes⟩

theorem elementaryHull :
    Elementary (inside E (S.hull a)) E Subtype.val :=
  (test E (S.hull a)).mpr (S.fulfills _ (S.closes a))

theorem countHull :
    ∃ c : Subtype (S.hull a) → Nat, Function.Injective c := by
  let name (x : Subtype (S.hull a)) : Term := x.property.choose
  have spec (x : Subtype (S.hull a)) : S.value a (name x) = x.val :=
    x.property.choose_spec
  refine ⟨fun x => (name x).number, ?_⟩
  intro x y h
  have e := Term.sameTerm (name x) (name y) h
  apply Subtype.ext
  exact (spec x).symm.trans ((congrArg (S.value a) e).trans (spec y))

theorem downward (E : A → A → Prop) (a : Nat → A) :
    ∃ Q : A → Prop, (∀ i, Q (a i)) ∧ Elementary (inside E Q) E Subtype.val ∧
      ∃ c : Subtype Q → Nat, Function.Injective c := by
  let T := selection E (a 0)
  exact ⟨T.hull a, T.includes a, T.elementaryHull a, T.countHull a⟩

/-!
## What the hull depends on

The witness condition allows any successful witness. Closure under S demands the particular one selected by S, even specifying what happens when the formula has no solution. This extra information explains in what sense there is a smallest hull. Once S is fixed, it makes sense to intersect parts closed under S. Intersecting arbitrary elementary substructures need not retain even a single element.

For example take a countably infinite set with empty relation and two disjoint infinite subsets. Either subset satisfies the witness condition. If a solution lies outside it, choose a new point of the subset outside the finite parameter list. The permutation swapping the two points and fixing the rest preserves the empty relation and equality. It fixes the parameters and carries the solution to one in the subset. Invariance under the permutation follows by induction on formulas, using its inverse to transport existential witnesses back. But the empty intersection fails Exercise 77.1.

## Exercises with solutions

**Exercise 79.1 · The least closed part.** Show that the hull lies in every part containing the parameters and closed under the same selection functions.

**Hint.** Induct on the construction of a term denoting the proposed member.

**Solution.** Each leaf evaluates to a prescribed parameter. For a node, the values of the children all lie in the part by induction. Closure under the selected function puts the node value there too. Every point of the hull has such a term.
-/

theorem least (Q : A → Prop) (initial : ∀ i, Q (a i)) (cl : S.Closed Q) :
    ∀ x, S.hull a x → Q x := by
  rintro _ ⟨u, rfl⟩
  induction u with
  | leaf i => exact initial i
  | node n p s ih => exact cl p _ ih

/-!
**Exercise 79.2 · Enlarging generators.** Suppose each entry of a belongs to the hull of b for the same selection S. Show that the hull of a is contained in that of b. What happens if the reverse hypothesis also holds?

**Hint.** Use the previous exercise with the second hull as the closed part.

**Solution.** The hull of b is closed and contains each prescribed entry of a. Minimality yields the inclusion. With the reverse hypothesis we have both inclusions, so predicate extensionality gives equal hulls. The lists can differ in order, repetition and even in the actual points used to generate the same closed part.
-/

theorem extendList (b : Nat → A) (base : ∀ i, S.hull b (a i)) :
    ∀ x, S.hull a x → S.hull b x :=
  S.least a _ base (S.closes b)

theorem sameHull (b : Nat → A) (ab : ∀ i, S.hull b (a i))
    (ba : ∀ i, S.hull a (b i)) : S.hull a = S.hull b :=
  funext (fun x => propext ⟨S.extendList a b ab x, S.extendList b a ba x⟩)

end Selection

/-!
# 80. Comparison after transitive collapse

## A small model and its two maps

Let A be a transitive set with membership as its relation, and let P be the elementary hull of a countable parameter list in A. The elements of P need not be closed under membership. For instance, if P contains an uncountable set x then P cannot contain every member of x. Yet the relation on P is well founded and extensional. Well-foundedness follows by restricting the ambient relation. Extensionality uses the witness argument of Chapter 77.

Apply the transitive collapse of Chapter 10 to the induced structure. Write B for the transitive result. The collapse sends x in P to the set of the collapsed values of the members of x that belong to P. There are two useful maps. The collapse goes down from P to B. Its inverse goes up from B to P. Following the inverse by inclusion gives a map u from B into A whose range is exactly P.

Although B is transitive, u need not have transitive range. Under the preceding hypothesis the element of B representing x is countable externally, since B is countable and transitive. Its image x in A is uncountable externally. The unrestricted claim that a transitive collapse fixes every set in the hull would therefore be false.
-/

theorem restrictWellFounded (wf : WellFounded E) :
    WellFounded (inside E P) := by
  constructor
  intro x
  exact pullAccess (E := inside E P) Subtype.val (fun _ _ h => h)
    (wf.apply x.val) x rfl

theorem readyToCollapse (wf : WellFounded E) (ext : Worlds.Extensional E)
    (elementary : Elementary (inside E P) E Subtype.val) :
    WellFounded (inside E P) ∧ Worlds.Extensional (inside E P) :=
  ⟨restrictWellFounded E P wf, smallerExt E P ext ((test E P).mp elementary)⟩

/-!
## Abstracting the change of names

For the comparison we only need the fact that B is an isomorphic copy of the induced structure on P. The following record stores both directions of the isomorphism. This allows comparison in other settings, including structures whose relation is unrelated to membership. In the transitive application the existence of the copy as a transitive set is supplied by the collapse construction, with the set-theoretic scope explained in Chapter 10.

**Proposition 80.1.** If inclusion of P into A is elementary, the map u from its copy B to A is elementary. The map u is injective and has range P.

**Proof.** The upward map from B to P is bijective by its inverse laws. It preserves and reflects the relation by hypothesis. Thus Theorem 11.2 transfers satisfaction along it. Compose with the elementary inclusion. The two equivalences of truth give the required equivalence for u. Injectivity follows by first recovering the subtype element and then applying the inverse. Every u-value belongs to P, and collapsing a member of P gives a preimage of it.
-/

structure Copy {B : Type} (F : B → B → Prop) where
  up : B → Subtype P
  down : Subtype P → B
  undo : ∀ b, down (up b) = b
  redo : ∀ x, up (down x) = x
  matchesRel : ∀ b c, inside E P (up b) (up c) ↔ F b c

namespace Copy

variable {E P} {Q R : A → Prop} {B C D : Type}
variable {F : B → B → Prop} {G : C → C → Prop} {H : D → D → Prop}
variable (X : Copy E P F) (Y : Copy E Q G) (Z : Copy E R H)

def embed (b : B) := (X.up b).val

theorem upInj : Function.Injective X.up := by
  intro b c h
  exact (X.undo b).symm.trans ((congrArg X.down h).trans (X.undo c))

theorem embedInj : Function.Injective X.embed :=
  fun _ _ h => X.upInj (Subtype.ext h)

theorem embedRange (x : A) : (∃ b, X.embed b = x) ↔ P x := by
  constructor
  · rintro ⟨b, rfl⟩
    exact (X.up b).property
  · intro hx
    exact ⟨X.down ⟨x, hx⟩, congrArg Subtype.val (X.redo ⟨x, hx⟩)⟩

theorem reentry (e : Elementary (inside E P) E Subtype.val) :
    Elementary F E X.embed := by
  intro n p a
  have t := Definitions.invariance F (inside E P) X.up X.upInj
    (fun x => ⟨X.down x, X.redo x⟩) X.matchesRel p a
  exact (e p (fun j => X.up (a j))).trans t

/-!
## Comparing two hulls in the same ambient structure

Suppose P lies inside a second elementary hull Q. Let C be the collapse of Q and let v map C into A by uncollapsing. There is a distinguished comparison k from B to C. Given b, uncollapse it to an element of P, treat that element as a member of Q, and collapse in Q. This gives v(k(b)) equal to u(b). We have kept the ambient object fixed and changed its representation.

**Theorem 80.2 · The comparison triangle.** There is exactly one map k with v after k equal to u. It is elementary and injective. Conversely the existence of any such map forces P to lie inside Q.

**Proof.** The construction gives existence because every u-value lies in Q. Its equation follows by cancelling the second collapse with its inverse. Injectivity of v forces uniqueness pointwise. If k identifies two arguments, applying v shows that u identifies them. Injectivity of u makes them equal. Since both u and v are elementary, Exercise 41.1 gives elementarity of k. Conversely any factorization of u through v puts the range of u inside the range of v. Proposition 80.1 identifies those ranges.

For the hulls of Chapter 79 the inclusion hypothesis follows whenever the generators of the first hull lie in the second and both hulls use the same selection. No choice of a common selection is needed once inclusion is known.
-/

def compare (inc : ∀ x, P x → Q x) (b : B) : C :=
  Y.down ⟨X.embed b, inc _ (X.up b).property⟩

theorem triangle (inc : ∀ x, P x → Q x) (b : B) :
    Y.embed (X.compare Y inc b) = X.embed b :=
  congrArg Subtype.val (Y.redo ⟨X.embed b, inc _ (X.up b).property⟩)

theorem uniqueMap (inc : ∀ x, P x → Q x) (k : B → C)
    (h : ∀ b, Y.embed (k b) = X.embed b) : k = X.compare Y inc :=
  funext (fun b => Y.embedInj ((h b).trans (X.triangle Y inc b).symm))

theorem comparisonInj (inc : ∀ x, P x → Q x) :
    Function.Injective (X.compare Y inc) := by
  intro b c eq
  apply X.embedInj
  rw [← X.triangle Y inc b, ← X.triangle Y inc c, eq]

theorem comparisonElementary (inc : ∀ x, P x → Q x)
    (p : Elementary (inside E P) E Subtype.val)
    (q : Elementary (inside E Q) E Subtype.val) :
    Elementary F G (X.compare Y inc) := by
  apply System.Diagram.cancelElementary (Y.reentry q)
  have e : Y.embed ∘ X.compare Y inc = X.embed := funext (X.triangle Y inc)
  rw [e]
  intro n f a
  exact X.reentry p f a

theorem inclusionForced (k : B → C)
    (h : ∀ b, Y.embed (k b) = X.embed b) : ∀ x, P x → Q x := by
  intro x hx
  obtain ⟨b, rfl⟩ := (X.embedRange x).mpr hx
  exact (Y.embedRange _).mp ⟨k b, h b⟩

/-!
## What this comparison establishes

Nested elementary hulls of a fixed structure give compatible maps between their collapses. In a directed collection of such hulls the inverse collapse maps form a cocone with the original ambient structure as vertex. The criterion of Chapter 40 identifies the direct limit with the union of their ranges. If the ambient relation is well founded, Theorem 44.3 proves well-foundedness of the limit using that same cocone. This conclusion uses a common ambient structure and actual containment of the hulls.

A condensation theorem identifying a particular collapse with a specific level of a canonical hierarchy would say more. The argument above alone gives no such identification. Similarly, comparison of two unrelated models by iterating measures would first have to construct suitable maps and certify well-foundedness at limits. The triangle here tells us exactly what would follow from one type of successful construction.

## Exercises with solutions

**Exercise 80.1 · Three collapses.** Given nested hulls P, Q and R, compare the composite through the middle collapse with the direct comparison. What is the self-comparison of a collapse?

**Hint.** Apply the last inverse collapse map to both proposed answers.

**Solution.** The inverse collapse for R takes the composite to the inverse collapse for Q applied after the first comparison. This is the original inverse collapse for P by the triangle. The direct map has the same property, so uniqueness gives equality. The identity has the triangle property for a self-comparison and is therefore that comparison.
-/

theorem comparisonChain (i : ∀ x, P x → Q x) (j : ∀ x, Q x → R x) :
    Y.compare Z j ∘ X.compare Y i =
      X.compare Z (fun x h => j x (i x h)) := by
  apply X.uniqueMap Z
  intro b
  exact (Y.triangle Z j _).trans (X.triangle Y i b)

theorem comparisonSelf : X.compare X (fun _ h => h) = id :=
  (X.uniqueMap X _ id (fun _ => rfl)).symm

/-!
**Exercise 80.2 · When is it onto?** Prove that the comparison from B to C is onto exactly when Q is contained in P as well.

**Hint.** Ask whether every point of the second range has a preimage under the first embedding.

**Solution.** If the comparison is onto, write any member of Q first as v(c), then as v(k(b)). The triangle identifies this with u(b), which belongs to P. Conversely, if Q lies inside P, then for every c the point v(c) equals u(b) for some b. The triangle now gives v(k(b)) equal to v(c). Injectivity of v forces k(b) equal to c. Thus equality of the ambient ranges is the exact condition for an isomorphism over A.
-/

theorem ontoCriterion (inc : ∀ x, P x → Q x) :
    Function.Surjective (X.compare Y inc) ↔ ∀ x, Q x → P x := by
  constructor
  · intro onto x hx
    obtain ⟨c, rfl⟩ := (Y.embedRange _).mpr hx
    obtain ⟨b, rfl⟩ := onto c
    exact (X.embedRange _).mp ⟨b, (X.triangle Y inc b).symm⟩
  · intro back c
    have h := back (Y.embed c) (Y.up c).property
    obtain ⟨b, e⟩ := (X.embedRange _).mpr h
    exact ⟨b, Y.embedInj ((X.triangle Y inc b).trans e)⟩

end Copy

end SmallWorld

/-!
# 81. A game about a single surviving point

## The rules and the order of the quantifiers

Return to a proper ideal I on a set X. Recall from Chapter 49 that a set is positive when it lies outside I. Two players, Empty and Nonempty, choose positive sets alternately. Empty begins with A₀. Nonempty responds with a positive subset B₀ of A₀. Empty chooses a positive subset A₁ of B₀, Nonempty chooses a positive subset B₁ of A₁, and play continues through the natural numbers. Equality is allowed at each move. The inclusions here are literal. Empty wins if no point belongs to all the sets played. Nonempty wins if at least one point survives. The players need never announce which point might survive.

A play records a sequence of moves. A strategy for one player prescribes a legal move after every possible history at which it is that player's turn. A winning strategy must win against every legal sequence of replies. The difference between a winning play and a winning strategy is visible on ω with the ideal containing only the empty set. Empty can produce a winning play if Nonempty cooperates by repeating successive tails. Yet Nonempty can pick a singleton on the first turn, forcing that point to remain forever.

**Example 81.1.** Change the ideal on ω to Fin. Now Empty can win against all replies. Start with ω. After response Bₙ remove n from Bₙ to form Aₙ₊₁. The remainder is infinite and no point can survive its own turn. Recall that the quotient order modulo Fin is countably closed. A lower bound modulo the ideal in that order can have a different finite exception for every comparison. It need not supply a point common to the actual moves.

## Recording memory explicitly

Represent a strategy for Empty by a type of states at each time n, an initial state, an output A for each state, and an update taking a state and the latest reply to the next state. A state may store the entire history. A conventional strategy gives this representation by storing the history of replies and reconstructing the strategy's own earlier moves. Conversely a state machine can be run along a history to determine the move at its end. We can use an arbitrary default update on illegal replies. One can also add default states after an illegal history which simply repeat the last positive reply or play X. This ensures legal behavior everywhere we require it.

In Lean, Part denotes literal inclusion. A Plan includes the proofs that the opening and subsequent outputs are positive and that a legal reply is respected. A Play consists of a state sequence and the replies together with their consistency conditions. We check the winning test using just Empty's moves, since each of Nonempty's moves contains the next move of Empty.
-/

namespace Ideals

namespace Ideal

universe u v w

variable {X : Type u} {I : Ideal X} {P : Nat → Type v}

def Part (A B : Region X) : Prop := ∀ x, A x → B x

structure Plan (I : Ideal X) (P : Nat → Type v) where
  start : P 0
  move : ∀ n, P n → Region X
  update : ∀ n, P n → Region X → P (n + 1)
  valid : ∀ n p, I.Pos (move n p)
  respond : ∀ n p B, I.Pos B → Part B (move n p) →
    Part (move (n + 1) (update n p B)) B

structure Play (σ : Plan I P) where
  state : ∀ n, P n
  answer : Nat → Region X
  first : state 0 = σ.start
  legal : ∀ n, I.Pos (answer n) ∧ Part (answer n) (σ.move n (state n))
  follows : ∀ n, σ.update n (state n) (answer n) = state (n + 1)

variable (σ : Plan I P) (t : Play σ)

def Survives : Prop := ∃ x, ∀ n, σ.move n (t.state n) x

def Wins : Prop := ∀ t : Play σ, ¬ Survives σ t

theorem moveInside (n : Nat) :
    Part (σ.move (n + 1) (t.state (n + 1))) (t.answer n) := by
  rw [← t.follows n]
  exact σ.respond _ _ _ (t.legal n).1 (t.legal n).2

theorem sameSurvivors (x : X) :
    (∀ n, σ.move n (t.state n) x) ↔ ∀ n, t.answer n x :=
  ⟨fun h n => moveInside σ t n x (h (n + 1)),
    fun h n => (t.legal n).2 x (h n)⟩

/-!
## Every plan has a play

One possible opponent simply repeats the current set. Starting at the initial state, iterate the update against that reply. The moves are always positive by the strategy requirements, and reflexivity supplies the subset check. This constructs a play without any choice of points in X. It also rules out a formal loophole. A statement about every play could be vacuously true if we had accidentally written inconsistent rules.
-/

def echoState : ∀ n, P n
  | 0 => σ.start
  | n + 1 => σ.update n (echoState n) (σ.move n (echoState n))

def echo : Play σ where
  state := echoState σ
  answer n := σ.move n (echoState σ n)
  first := rfl
  legal _ := ⟨σ.valid _ _, fun _ h => h⟩
  follows _ := rfl

/-!
**Exercise 81.1 · Preserving a point.** Suppose that every positive subset of the opening move contains the same point x. Show this strategy for Empty cannot win. Why would merely requiring the opening move to contain x be insufficient?

**Hint.** Use the repeating opponent and show by induction that each later move lies in the opening.

**Solution.** Every later move is positive and lies inside its predecessor by the two move rules. Thus it is a positive subset of the opening and must contain x. This even proves survival against every opponent. If only the opening contains x, the next player may delete it while making a legal move, as in the game modulo Fin.
-/

theorem staysInside (n : Nat) :
    Part (σ.move n (t.state n)) (σ.move 0 σ.start) := by
  induction n with
  | zero =>
    rw [t.first]
    exact fun _ h => h
  | succ n ih =>
    exact fun x h => ih x ((t.legal n).2 x (moveInside σ t n x h))

theorem persistentPoint (x : X)
    (keep : ∀ A, I.Pos A → Part A (σ.move 0 σ.start) → A x) :
    ¬ Wins σ :=
  fun win => win (echo σ)
    ⟨x, fun n => keep _ (σ.valid _ _) (staysInside σ (echo σ) n)⟩

/-!
**Exercise 81.2 · One deletion per turn.** Suppose the opening move is covered by a countable family Eₙ of small sets. Show that Empty can win from this opening. Verify both the legality of each deletion and the conclusion from the deletion rule.

**Hint.** The current reply need not be contained in the part of the cover already examined.

**Solution.** Subtract Eₙ from the nth reply. The remainder is positive since otherwise the reply would be a union of two small pieces. A point surviving the entire play would belong to the opening, hence to some Eₙ. The next move excludes it. Thus a failure of countable completeness gives a winning strategy for Empty by taking as opening a positive union of small sets.
-/

theorem legalDeletion {A B : Region X} (a : I.Pos A) (b : I.small B) :
    I.Pos (diff A B) :=
  I.cutByBig (B := out B) a
    (I.down (fun _ t => Classical.byContradiction t) b)

theorem deletionWins (E : Nat → Region X)
    (cover : Part (σ.move 0 σ.start) (collect E))
    (remove : ∀ t : Play σ, ∀ n x,
      σ.move (n + 1) (t.state (n + 1)) x → ¬ E n x) :
    Wins σ := by
  rintro play ⟨x, h⟩
  have a := h 0
  rw [play.first] at a
  obtain ⟨n, e⟩ := cover x a
  exact remove play n x (h (n + 1)) e

/-!
# 82. How a partition tells Empty what to play

## Preserving a cell through an arbitrary reply

Suppose S is positive and we have the refining partitions of Theorem 57.1. Each level is a maximal antichain below S, displayed by actual subsets of S, and each child is a subset of its parent. Suppose no coherent sequence of cells has a common point. How can Empty exploit this information? Simply announcing a branch in advance is dangerous. A player can force the next move into a different child by replying with a part of that child. We need an adaptive strategy.

**Lemma 82.1.** Let W be a cell at level n. Every positive subset B of W has positive intersection with some child of W at level n + 1.

**Proof.** By maximality at level n + 1, some cell V on that level is compatible with B. The intersection B ∩ V is positive. It lies below W and also below the designated parent of V. Thus these two parents are compatible. They belong to the antichain at level n and must be the same cell.

This local assertion contains the key use of maximality. We have to respond to every legal opponent move, including one concentrated entirely on points missed by any particular proposed child. In Lean the property called CoversLevel records predensity below S. The stronger assumption of pairwise incompatibility on the previous level identifies the correct parent.
-/

variable {L : Nat → Type w} (T : System X L)

def CoversLevel (I : Ideal X) (S : Region X) : Prop :=
  ∀ n B, I.Pos B → Part B S → ∃ i, I.Compatible B (T.cell n i)

def HasChild (I : Ideal X) : Prop :=
  ∀ n i B, I.Pos B → Part B (T.cell n i) →
    ∃ j, T.parent n j = i ∧ I.Pos (cap B (T.cell (n + 1) j))

theorem findChild {S : Region X} (nest : Nested T)
    (inside : ∀ n i, Part (T.cell n i) S)
    (anti : ∀ n, I.Anti (T.cell n)) (cover : CoversLevel T I S) :
    HasChild T I := by
  intro n i B b sub
  obtain ⟨j, h⟩ := cover (n + 1) B b
    (fun x t => inside n i x (sub x t))
  have p := (I.compatibleTest _ _).mp h
  refine ⟨j, ?_, p⟩
  apply Classical.byContradiction
  intro ne
  exact (anti n).2 _ _ ne
    ⟨_, p, I.belowOf (fun x t => nest n j x t.2),
      I.belowOf (fun x t => sub x t.1)⟩

/-!
## What the strategy stores

Start with any cell of level zero, which exists by maximality below the positive set S. The state at level n will consist of a cell index i and a positive set A contained in that cell. Empty plays A. When Nonempty replies with B, choose a child j meeting B positively and play B ∩ Wⱼ. The new state is the pair of j and that intersection. In particular the actual set played can be smaller than its cell. Storing only the cell and replaying the entire child would generally violate the rule that we stay inside B.

The next type records the two conditions on a state. The update lemma supplies a witness for every input, including illegal replies for which no constraint is imposed. At an illegal reply we use the current positive set as a substitute. This keeps the state space inhabited along the construction without deciding in advance how the opponent will behave.
-/

abbrev Position (I : Ideal X) (n : Nat) :=
  {p : L n × Region X // I.Pos p.2 ∧ Part p.2 (T.cell n p.1)}

def StepOK {n : Nat} (p : Position T I n) (B : Region X)
    (q : Position T I (n + 1)) : Prop :=
  I.Pos B → Part B p.val.2 →
    T.parent n q.val.1 = p.val.1 ∧ Part q.val.2 B

theorem updateExists (h : HasChild T I) (n : Nat)
    (p : Position T I n) (B : Region X) :
    ∃ q, StepOK T p B q := by
  by_cases ok : I.Pos B ∧ Part B p.val.2
  · obtain ⟨j, e, k⟩ := h n p.val.1 B ok.1
      (fun x b => p.property.2 x (ok.2 x b))
    exact ⟨⟨(j, cap B (T.cell (n + 1) j)), k, fun _ t => t.2⟩,
      fun _ _ => ⟨e, fun _ t => t.1⟩⟩
  · obtain ⟨j, _, k⟩ := h n p.val.1 p.val.2 p.property.1 p.property.2
    exact ⟨⟨(j, cap p.val.2 (T.cell (n + 1) j)), k, fun _ t => t.2⟩,
      fun t s => False.elim (ok ⟨t, s⟩)⟩

noncomputable def followCells (h : HasChild T I) (a : Position T I 0) :
    Plan I (Position T I) where
  start := a
  move _ p := p.val.2
  update n p B := Classical.choose (updateExists T h n p B)
  valid _ p := p.property.1
  respond n p B b s :=
    (Classical.choose_spec (updateExists T h n p B) b s).2

/-!
## Converting the obstruction

**Theorem 82.2.** A refining system of partitions with no realized branch gives a winning strategy for Empty.

**Proof.** The state of each play selects one index per level. By the update lemma these indices follow the parent maps. Every surviving point belongs to the set played by Empty on each turn, hence to its containing cell on each level. It would realize the selected branch, which is impossible. The proof only uses the local child property after the initial state has been supplied.
-/

theorem playPath (h : HasChild T I) (a : Position T I 0)
    (play : Play (followCells T h a)) :
    Branch T (fun n => (play.state n).val.1) := by
  intro n
  dsimp only
  rw [← play.follows n]
  exact (Classical.choose_spec
    (updateExists T h n (play.state n) (play.answer n))
    (play.legal n).1 (play.legal n).2).1

theorem cellVictory (h : HasChild T I) (a : Position T I 0)
    (miss : ¬ Realized T) : Wins (followCells T h a) := by
  rintro play ⟨x, all⟩
  exact miss ⟨_, playPath T h a play, x,
    fun n => (play.state n).property.2 x (all n)⟩

/-!
**Exercise 82.1 · Getting started.** Use the covering property below S to produce an initial state. Do you need to take a whole cell?

**Hint.** Test the first level on S itself.

**Solution.** Some cell is compatible with S. Use its positive intersection with S as the opening. This works even if a displayed representative of the cell extends outside S. Under our normal convention that cells are actual subsets of S, the intersection equals the cell.
-/

theorem startExists {S : Region X} (s : I.Pos S)
    (c : CoversLevel T I S) : Nonempty (Position T I 0) := by
  obtain ⟨i, h⟩ := c 0 S s (fun _ t => t)
  exact ⟨⟨(i, cap S (T.cell 0 i)), (I.compatibleTest _ _).mp h,
    fun _ t => t.2⟩⟩

/-!
**Exercise 82.2 · A rank instead of a tree.** Suppose someone gives ordinal labels depending on the level, cell and point, decreasing on every child at each of its points. Deduce a winning strategy from these labels and the local child property, given a starting position. How much of the order on the labels is used?

**Hint.** Evaluate the labels at a hypothetical survivor.

**Solution.** Along a branch with a surviving point the labels there form an infinite descent. Thus the labels rule out every realized branch. Theorem 82.2 supplies the winning strategy. The only required property of the comparison on labels is absence of an infinite descending sequence. Totality and even transitivity play no role in this direction.
-/

theorem rankedVictory {Y : Type v} (R : Y → Y → Prop)
    (rank : ∀ n, L n → X → Y) (ground : LargeCardinals.Measure.NoDescent R)
    (d : Drops R T rank) (h : HasChild T I) (a : Position T I 0) :
    Wins (followCells T h a) :=
  cellVictory T h a (noRealization R T rank ground d)

/-!
# 83. Recovering partitions from a strategy

## The family of possible responses

We will now run the construction of Chapter 82 in the other direction. Fix a strategy σ for Empty. A finite position consists of a state p after n replies from Nonempty. Let A be the move of Empty in this state. For every legal reply B to A, compute the next output of σ. Let D be the family of all these possible next outputs. Each is positive and contained in the corresponding reply B.

**Lemma 83.1.** D is dense below A in the quotient order, even if Nonempty is required to play literal subsets.

**Proof.** Suppose C is positive and C ≤ A modulo I. The set C ∩ A has the class of C by Exercise 50.2, so it is positive. Use it as the reply. The next output of the strategy lies inside this intersection and hence inside C. This proves density. If a single next output can be obtained by several different replies, we keep a witness for just one of them.

Take a maximal antichain of members of D by the same chain-union argument as in Chapter 54. It is maximal below A. If a positive C below A were incompatible with every selected member, a member of D below C could be added. Retain the selected next outputs and their witnessing replies. Observe that we have discarded many possible plays. A strategy that wins against every reply must still win against the replies retained.
-/

def CanAnswer (n : Nat) (p : P n) (A : Region X) : Prop :=
  ∃ B, I.Pos B ∧ Part B (σ.move n p) ∧
    σ.move (n + 1) (σ.update n p B) = A

theorem possibleDense (n : Nat) (p : P n) {C : Region X}
    (c : I.Pos C) (h : I.Below C (σ.move n p)) :
    ∃ A, CanAnswer σ n p A ∧ I.Pos A ∧ Part A C := by
  let B := cap C (σ.move n p)
  have b : I.Pos B := I.upward c (I.actualPart h).1
  have sub : Part B (σ.move n p) := fun _ t => t.2
  exact ⟨_, ⟨B, b, sub, rfl⟩, σ.valid _ _,
    fun x t => (σ.respond n p B b sub x t).1⟩

theorem maximalAnswers (n : Nat) (p : P n) {J : Type w}
    (W : J → Region X)
    (maximal : ∀ A, CanAnswer σ n p A → ∃ j, I.Compatible A (W j))
    {C : Region X} (c : I.Pos C) (h : I.Below C (σ.move n p)) :
    ∃ j, I.Compatible C (W j) := by
  obtain ⟨A, a, _, sub⟩ := possibleDense σ n p c h
  obtain ⟨j, k⟩ := maximal A a
  exact ⟨j, I.weakenCompatible k (I.belowOf sub)⟩

/-!
## Unfolding a tree of actual plays

Put the opening move S alone on level zero, labeled by the initial state. At every cell on the current level carry out Lemma 83.1 and the maximal selection following it. Attach to each selected child both the reply that produced it and the resulting state. Use separate child indices for separate parents. This is a recursion on finite levels with choices from sets. For example, one can well-order the possible replies and families of replies in advance and make the least suitable choices. All data remain in the ground model.

Children of one parent are incompatible by construction. Children of different parents are incompatible since a common strengthening would witness compatibility of their parents. Every condition below S is compatible with a parent by induction. A common strengthening with that parent lies below it and is therefore compatible with one of its selected children. This proves maximality of the new level below S. By the move rules each child is contained in the reply that produced it and the reply is contained in the parent. Thus every level is a partition of the required kind.

Checking just the sequence of sets leaves a gap. A strategy can remember how it reached a particular set. Two histories ending in the same move need not lead to identical behavior on the next turn. Our extra labels record precisely the data needed to turn a branch back into a legal play. The following record encodes the compatibility of those labels with each edge.
-/

structure RecordTree where
  label : ∀ n, L n → P n
  reply : ∀ n, L (n + 1) → Region X
  root : ∀ i, label 0 i = σ.start
  shows : ∀ n i, σ.move n (label n i) = T.cell n i
  valid : ∀ n j, I.Pos (reply n j) ∧
    Part (reply n j) (T.cell n (T.parent n j))
  edge : ∀ n j, σ.update n (label n (T.parent n j)) (reply n j) =
    label (n + 1) j

variable (M : RecordTree σ T) (b : ∀ n, L n)

def replay (path : Branch T b) : Play σ where
  state n := M.label n (b n)
  answer n := M.reply n (b (n + 1))
  first := M.root _
  legal n := by
    rw [M.shows, ← path n]
    exact M.valid n _
  follows n := by
    rw [← path n]
    exact M.edge n _

/-!
**Theorem 83.2 · The ideal game criterion.** For a proper countably complete ideal, precipitousness is equivalent to the assertion that Empty has no winning strategy in the ideal game.

**Proof.** If precipitousness fails, Theorem 57.1 supplies a sequence of refining partitions with no realized branch. Chapter 82 converts this sequence into a winning strategy for Empty. Conversely, given a winning strategy for Empty, form the labeled tree above. If some branch had a point in every cell, the recorded replies and states along that branch would make a legal play in which that point survives. This contradicts the strategy's victory. Hence we have a system with no realized branch. The partition criterion implies failure of precipitousness.

The equivalence between the two combinatorial tests, a winning strategy and a system with no realized branch, uses the ordinary choice and recursion arguments just given. The connection with generic ultrapowers inherits the forcing input stated in Chapter 57. The Lean proof below checks the contradiction once the labeled tree is supplied. The maximal selections for a general strategy are made in prose.
-/

theorem winningTree (tree : RecordTree σ T) (win : Wins σ) :
    ¬ Realized T := by
  rintro ⟨path, h, x, all⟩
  apply win (replay σ T tree path h)
  refine ⟨x, fun n => ?_⟩
  change σ.move n (tree.label n (path n)) x
  rw [tree.shows]
  exact all n

/-!
## Why the conclusion is asymmetric

The negation of “there is a strategy for Empty winning every play” says that for each strategy for Empty there is some play defeating it. The defeating replies can depend on the entire proposed strategy. A winning strategy for Nonempty must select replies using only the observed history and must work against every strategy of Empty. The theorem gives the first conclusion under precipitousness. It supplies no general way to exchange these quantifiers. Chapter 84 investigates a sufficient extra hypothesis for the second conclusion.

**Exercise 83.1 · Different parents.** Let i and j be children on the same level with different parents. Prove that incompatibility of distinct parents rules out compatibility of these children.

**Hint.** Keep the witness to compatibility and change only the two comparisons it satisfies.

**Solution.** A common strengthening of the children lies below their respective parents by containment and transitivity. Its positivity witnesses compatibility of distinct parents, contradicting the antichain condition.
-/

theorem separateFamilies (n : Nat) (nest : Nested T)
    (a : I.Anti (T.cell n)) (i j : L (n + 1))
    (ne : T.parent n i ≠ T.parent n j) :
    ¬ I.Compatible (T.cell (n + 1) i) (T.cell (n + 1) j) := by
  rintro ⟨A, p, h, k⟩
  exact a.2 _ _ ne
    ⟨A, p, I.through h (I.belowOf (nest n i)),
      I.through k (I.belowOf (nest n j))⟩

/-!
**Exercise 83.2 · A branch of replies.** Along a coherent branch of the labeled tree, is it enough to find a point common to the recorded replies? Prove that the common points of the replies are exactly the common points of the cells.

**Hint.** Use the replayed game and interleave its two sequences of sets.

**Solution.** Membership in a reply implies membership in the current parent cell. Membership in the next cell implies membership in the reply that produced it. Both implications hold along the entire branch by the update labels. Equivalently, apply the survivor identity of Chapter 81 to the replayed game.
-/

theorem replyTest (tree : RecordTree σ T) (path : Branch T b) (x : X) :
    (∀ n, T.cell n (b n) x) ↔
    ∀ n, tree.reply n (b (n + 1)) x := by
  have e := sameSurvivors σ (replay σ T tree b path) x
  change (∀ n, σ.move n (tree.label n (b n)) x) ↔
    ∀ n, tree.reply n (b (n + 1)) x at e
  simpa only [tree.shows] using e

/-!
# 84. When Nonempty can choose a reply without memory

## A strengthened objective

We have a criterion saying precisely when Empty has no winning strategy. For our final game consider a more demanding task for Nonempty. Ask for a single response rule depending only on the current move of Empty, with no memory of the past. Ask also that the intersection of all moves be positive. Such a rule is often called a winning tactic for the positive intersection game.

The two objectives differ. On an uncountable set X with the ideal of countable sets take a distinguished point a and divide the remaining points into countably many uncountable pieces. At time n keep a together with all pieces whose numbers are at least n. These sets make legal moves for both players. Their intersection is the singleton of a, which wins for Nonempty in the original game but loses under the strengthened objective. This is an example about a play. It does not decide who can force either outcome.

## Turning a lower bound into an actual intersection

**Lemma 84.1.** Suppose I is countably complete. If a countable sequence of sets Bₙ has a positive lower bound D modulo I, then its actual intersection is positive.

**Proof.** For every n the part of D outside Bₙ is small. Their union is small by countable completeness. Remove that union from D. What remains is positive and contained in every Bₙ. Notice that the sequence need not be decreasing. It is the single lower bound that makes it possible to remove all the errors together.
-/

theorem lowerGivesCommon (c : I.Closed Nat) (B : Nat → Region X)
    {D : Region X} (d : I.Pos D) (h : ∀ n, I.Below D (B n)) :
    I.Pos (common B) := by
  let E := fun n => diff D (B n)
  apply I.enlarge (legalDeletion d (c E h))
  intro x t n
  exact Classical.byContradiction fun b => t.2 ⟨n, t.1, b⟩

/-!
## A closed dense family

Suppose a family Q of positive classes is dense in the quotient order and every countable decreasing sequence from Q has a positive lower bound. We do not require the lower bound itself to belong to Q. We regard membership in Q as a predicate on representatives that respects equality modulo I.

For each positive move A choose a representative C in Q lying below A modulo I. Replace C by C ∩ A. This is a positive literal subset of A representing the same class, and it still belongs to Q. Making all these choices in advance produces a tactic τ. The following code first deals with one legal move and then packages the selection. Its behavior on a small input is irrelevant to play.
-/

structure Tactic (I : Ideal X) where
  reply : Region X → Region X
  positive : ∀ A, I.Pos A → I.Pos (reply A)
  inside : ∀ A, I.Pos A → Part (reply A) A

variable {Q : Demand X}

def Respects (I : Ideal X) (Q : Demand X) : Prop :=
  ∀ A B, I.Same A B → Q A → Q B

def HasBounds (I : Ideal X) (Q : Demand X) : Prop :=
  ∀ B : Nat → Region X, (∀ n, I.Pos (B n)) → (∀ n, Q (B n)) →
    I.Falling B → ∃ D, I.Pos D ∧ ∀ n, I.Below D (B n)

theorem chooseInside (d : I.Dense Q) (r : Respects I Q)
    (A : Region X) : ∃ B, I.Pos A → I.Pos B ∧ Part B A ∧ Q B := by
  by_cases a : I.Pos A
  · obtain ⟨C, c, k, t⟩ := d A a
    have e := I.actualPart k
    exact ⟨cap C A, fun _ =>
      ⟨I.upward c e.1, fun _ h => h.2, r _ _ e t⟩⟩
  · exact ⟨A, fun h => False.elim (a h)⟩

noncomputable def chooseTactic (d : I.Dense Q) (r : Respects I Q) :
    Tactic I where
  reply A := Classical.choose (chooseInside d r A)
  positive A a := (Classical.choose_spec (chooseInside d r A) a).1
  inside A a := (Classical.choose_spec (chooseInside d r A) a).2.1

def Secures (τ : Tactic I) : Prop :=
  ∀ A : Nat → Region X, (∀ n, I.Pos (A n)) →
    (∀ n, Part (A (n + 1)) (τ.reply (A n))) →
    I.Pos (common (fun n => τ.reply (A n)))

/-!
**Theorem 84.2.** If I is countably complete and its quotient has such a dense family Q, Nonempty has a tactic securing positive intersection.

**Proof.** Use τ as constructed above. No matter how Empty plays, the replies form a decreasing sequence in Q. Indeed, each reply lies inside the corresponding move of Empty, which after the opening lies inside the preceding reply. Obtain a positive lower bound modulo I and apply Lemma 84.1 to the replies. Their intersection is also the intersection of the full play because each reply is inside the corresponding move. The same rule works simultaneously against all strategies for Empty.
-/

theorem secureTactic (c : I.Closed Nat) (d : I.Dense Q)
    (r : Respects I Q) (bounds : HasBounds I Q) :
    Secures (chooseTactic d r) := by
  let τ := chooseTactic d r
  intro A a next
  let B := fun n => τ.reply (A n)
  have p : ∀ n, I.Pos (B n) := fun n => τ.positive _ (a n)
  have q : ∀ n, Q (B n) := fun n =>
    (Classical.choose_spec (chooseInside d r (A n)) (a n)).2.2
  have f : I.Falling B := by
    intro n
    exact I.belowOf fun x h =>
      next n x (τ.inside _ (a (n + 1)) x h)
  obtain ⟨D, u, v⟩ := bounds B p q f
  exact lowerGivesCommon c B u v

/-!
## Replaying a tactic against an arbitrary strategy

There is one logical step left. We defined a tactic by its effect on any sequence respecting the reply rule. To refute a proposed winning strategy for Empty we must exhibit such a sequence following that strategy. Recursively start the state machine at its initial state and feed it the answer of τ on its current output. All moves are positive by the two legality checks. This gives a play whose replies have positive intersection, hence a surviving point. In particular, Theorem 83.2 gives precipitousness under the hypotheses of Theorem 84.2. This route does not use an antichain size bound.
-/

variable (τ : Tactic I)

def versusState : ∀ n, P n
  | 0 => σ.start
  | n + 1 => σ.update n (versusState n) (τ.reply (σ.move n (versusState n)))

def versus : Play σ where
  state := versusState σ τ
  answer n := τ.reply (σ.move n (versusState σ τ n))
  first := rfl
  legal _ := ⟨τ.positive _ (σ.valid _ _), τ.inside _ (σ.valid _ _)⟩
  follows _ := rfl

theorem tacticDefeats (secure : Secures τ) : ¬ Wins σ := by
  let play := versus σ τ
  have p : I.Pos (common play.answer) :=
    secure (fun n => σ.move n (play.state n))
      (fun _ => σ.valid _ _) (moveInside σ play)
  obtain ⟨x, all⟩ := I.somePoint p
  exact fun win => win play ⟨x, (sameSurvivors σ play x).mpr all⟩

/-!
## Three diagnostic examples

For the ideal containing only the empty set on ω, the family of singleton classes is dense. A decreasing sequence of singletons is constant, so the theorem recovers the tactic of selecting one point. For Fin, Chapter 52 gives countable closure of the entire positive quotient. The ideal fails countable completeness and Empty wins by deletion. Thus the closure assumption on I cannot be dropped. Finally, for the ideal dual to a countably complete ultrafilter every positive set is large. Countable completeness of the ultrafilter implies that every legal play already has positive intersection.

The arguments separate three questions one can ask about any proposed large cardinal hypothesis. Does it force a lower bound in the quotient order? Does that bound yield an actual point? Can the decisions be made uniformly as a strategy? Each passage has its own proof, and the example of Fin shows why a proof of the first assertion alone can give the wrong prediction about the game.

**Exercise 84.1 · Constant replies.** Suppose there is a point a belonging to every positive set. Prove that the singleton containing a is positive and that always replying with this singleton is a tactic securing positive intersection.

**Hint.** Test the complement of the singleton before trying to prove its positivity.

**Solution.** The complement cannot be positive because it omits a. Thus the singleton is large and hence positive. Every legal move contains it, so this response is always available. The common intersection of the replies is the singleton itself.
-/

theorem fixedTactic (a : X) (fixed : ∀ A, I.Pos A → A a) :
    ∃ ρ : Tactic I, Secures ρ ∧ ∀ A x, ρ.reply A x ↔ x = a := by
  have b : I.Big (fun x => x = a) :=
    Classical.byContradiction fun p => fixed (out (fun x => x = a)) p rfl
  have p := I.bigPos b
  let ρ : Tactic I := {
    reply := fun _ x => x = a
    positive := fun _ _ => p
    inside := fun A h x e => Eq.mpr (congrArg A e) (fixed A h) }
  exact ⟨ρ, fun _ _ _ => I.enlarge p (fun _ t _ => t), fun _ _ => Iff.rfl⟩

/-!
**Exercise 84.2 · When the moves are large.** Assume I is countably complete and every positive set is large. Show directly that any sequence of positive sets has positive intersection. Prove that every legal tactic then secures positive intersection, even without inspecting how successive moves are related.

**Hint.** Estimate the complement of the entire intersection by a countable union.

**Solution.** The complements of the positive sets are small. Their union is small and contains the complement of the intersection, so the intersection is large. In the tactic game every reply is positive. The result just proved applies to these replies regardless of the pattern of inclusions.
-/

theorem automaticIntersection (c : I.Closed Nat)
    (decisive : ∀ A, I.Pos A → I.Big A) (A : Nat → Region X)
    (a : ∀ n, I.Pos (A n)) : I.Pos (common A) := by
  apply I.bigPos
  apply I.down _ (c (fun n => out (A n)) (fun n => decisive _ (a n)))
  intro x h
  exact Classical.byContradiction fun k =>
    h (fun n => Classical.byContradiction fun t => k ⟨n, t⟩)

theorem everyTactic (c : I.Closed Nat) (decisive : ∀ A, I.Pos A → I.Big A) :
    Secures τ :=
  fun _ a _ => automaticIntersection c decisive _ (fun n => τ.positive _ (a n))

end Ideal

end Ideals

/-!
# Reading notes and conventions

## Following the arguments in the literature

The construction in Chapters 5 through 8 works for an arbitrary binary relation. To compare it with accounts of measurable cardinals, specialize that relation to membership. Our word “large” means membership in an ultrafilter. In a discussion of a general filter, meeting every large set can be weaker than being large. For an ultrafilter these tests coincide by the complement law.

Kameryn J. Williams, [MATH655 Lecture Notes, Part 1.1, Measurable Cardinals](https://juliakw.net/teaching/2019/math655/part1.1.pdf). Compare Proposition 31 with the sequence and rank arguments in Chapters 22 and 23, Proposition 41 with Chapters 4 and 6, and Exercises 42 and 43 with Chapter 15. To see how the two constructions there fit together, represent κ in the collapsed ultrapower by g. Membership of κ in j X means precisely that the preimage of X under g belongs to the original measure. Thus the vote defined from the embedding and the pushforward agree on every subset of κ.

Andrew Marks, [Set Theory](https://math.berkeley.edu/~marks/notes/set_theory_notes_4.pdf). Sections 18 through 20 develop the background for Chapters 9 through 12. Compare Lemma 20.7 with the agreement of levels in Theorem 12.3. In Section 23, Lemma 23.8 and Theorem 23.11 give the critical point computation and Scott's theorem. When reading the latter, mark every occurrence of the word measurable with the world where its quantifiers are evaluated.

## Three comparisons to make while reading

In [MATH655, Part 1.2](https://juliakw.net/teaching/2019/math655/part1.2.pdf), Kameryn J. Williams presents stronger large cardinal notions. For Chapters 25 to 36, keep two columns in your notes. In the first record what one element of the target model must cover. In the second record when that element must consist exactly of the images of the old parameters. An extra element is harmless for covering but fatal for exactness. The difference is the reason the regression test in Chapter 32 matters.

For a second account of partitions compare [Measurable Cardinals](https://publish.uwo.ca/~jbell/Measurable%20Cardinals.pdf), hosted by John L. Bell, with Chapters 63 to 66. Translate a finite subset of an ordinal into its increasing list. The step in which a preferred color is selected uses completeness for the palette. The step in which the entire tail must lie in the chosen continuation set uses diagonal closure. The passage to all lengths uses countable completeness. Try marking those three uses separately before reading the Lean induction.

In Matthew Foreman's chapter “Ideals and Generic Elementary Embeddings” in the Handbook of Set Theory, compare the Boolean algebra approach with the representatives used in Chapters 49 to 60. The distinction between membership in a fixed measure and a decision by a generic filter becomes essential at a countable sequence. Before applying a completeness assertion ask which world contains the sequence of tests. In a generic extension a newly assembled sequence need not qualify.

## Sources for the ideal game

Fred Galvin, Thomas Jech and Menachem Magidor, [An ideal game](https://doi.org/10.2307/2272827), Journal of Symbolic Logic 43 (1978), 284–292. Thomas Jech, Menachem Magidor, William Mitchell and Karel Prikry, [Precipitous ideals](https://doi.org/10.2307/2273349), Journal of Symbolic Logic 45 (1980), 1–8. Compare the quantifiers in Chapters 81 through 84. A point surviving each move of one play can depend on the whole play. A strategy must choose the next move using only the part of the play already seen. Lack of a winning strategy for one player by itself supplies no strategy for the other.

## The scope of the formal arguments

The Lean development starts with ordinary types and predicates. Its quotient is a quotient of a type of functions. Every time we move to the whole universe, a separate mathematical argument accounts for the size change. In particular the class construction in Chapter 13, the existence and absoluteness of the constructible hierarchy in ZFC and the interpretation of measurability as a first-order formula are arguments in the text. The formal results on those topics state their structural hypotheses explicitly.

A useful test of the distinction is the surjectivity result in Exercise 16.2. Its proof applies to a relation comparing all distinct indices, to a diagonally closed ultrafilter and to a map with free pushforward. No cardinal existence principle is required for that implication. Producing an uncountable cardinal with its own free, sufficiently complete measure is an entirely different assertion.

The distinction recurs for stronger measures. Chapter 35 constructs the transport on a typed ultrapower and gives the storage operation for a family of representatives. Passing to a transitive class with its internal ordinal lengths requires the additional set-theoretic argument there. In Chapters 37 to 48 the stages and maps form explicit systems. The proofs test hypotheses that secure well-foundedness at a limit. The counterexample uses an external measure repeatedly. An internal iteration must instead explain where each of its measures came from.

For Chapters 49 to 60 and 81 to 84 the Lean statements specify the choices of cells, comparisons and completeness laws that they consume. The forcing theorem, the construction of a generic extension and the ordinal arithmetic used to obtain some of those inputs are outside this development. Chapters 61 to 72 prove the finite tuple argument, the shift criterion and a complete example in the language of one relation. The final four chapters on hulls and comparison before the ideal games work with sets of names and explicit collapse maps. They do not establish a general comparison theorem for arbitrary inner models.
-/
