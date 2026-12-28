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

An injection sends distinct inputs to distinct outputs. We say a set J is smaller than I when it injects into I but I does not inject into J. With choice any two sets can be compared this way. Their sizes are equal precisely when they are in bijection. In particular, the absence of an injection from I into J suffices to say that J is smaller in our classical setting.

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

An ordinal is a transitive set well ordered by membership. Here transitive means that every member of a member is again a member. Thus the members of an ordinal are exactly its predecessors. For example the first three ordinals are the empty set, the singleton consisting of the empty set, and the pair of those first two ordinals. We write α < β for membership between ordinals. A cardinal is an ordinal that is in bijection with no smaller ordinal. By choice every set has a cardinal as its size.

A subset of an infinite cardinal κ is unbounded in κ if for every α below κ it contains an element greater than α. The least size of such a subset is the cofinality of κ. We call κ regular if this least size is κ. For comparison, take an increasing sequence of infinite cardinals and its supremum. If each is strictly smaller than the next, the sequence is countable and unbounded in that supremum. The supremum is singular, meaning its cofinality is smaller than itself.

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

