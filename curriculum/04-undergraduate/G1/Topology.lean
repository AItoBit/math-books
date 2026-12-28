-- Adapted and extended proofs from AItoBit/mathematics, third year, general topology.
-- Source revision 18864285e68a6fa27bd9a294659cf79518f14324 (Apache-2.0).
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Instances.RatLemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Sequences

open Filter Function Set TopologicalSpace Topology

namespace MathBooks.Topology

/-!
# General Topology

Can a continuous bijection lose information? Imagine taking the real
line with every subset open and sending each number to itself on the
usual line. No point is lost. Yet the inverse would have to pull the
open singleton at zero back to a singleton with no room around zero.
Chapter 16 proves this failure and finds hypotheses that prevent it.

Prerequisites. We use sets, logic, induction and the usual ordered real
numbers with their least upper bound property. The geometry in Chapter 14
also uses vector spaces and norms. No earlier topology course is assumed.
Each chapter gives the argument in words. The shaded listings record the
exact hypotheses, including those introduced by a section's variables.

Reading routes. On a first pass read Chapters 1 to 5 in order. Chapters
6 to 8 continue the theory of covers, completeness and category. Chapters
9 to 11 return to functions, boundaries and pasting, then Chapters 12 to
15 develop connectedness and paths. Chapters 16 and 17 bring the two
parts together through identifications, extrema and uniform estimates.

For an analysis course, take Chapters 1 to 5, 7, 8 and 17. For geometry,
read Chapters 1 to 4, the product basis in 5, then 9 to 16. In either
route, try the exercises before uncovering the hints in study mode.

Notation. For a set A, read x ∈ A as membership and Aᶜ as complement
in the current space. In Lean, univ is the whole space and Nonempty
asserts existence. The symbols → and ↔ mean implication and equivalence
in propositions. Quantifiers ∀ and ∃ mean for every and there exists.
A hypothesis in square brackets, such as a topology on X, supplies
structure implicitly to the rest of the statement.

Conventions. A set of points of X is a predicate on X. A point of a subspace A
is a point of X together with evidence of membership in A. The empty set is
compact. Connected sets must be nonempty. We use classical logic and choice,
including the maximal principle that a partially ordered set in which each
chain has an upper bound has a maximal element. Lean's short proofs sometimes
invoke general library results. The accompanying arguments explain the
mathematical steps, including the hypotheses that make those calls work.
-/

/-!
## 1. Sets, witnesses and diagonal arguments

Which answers survive a round trip through a function? Keep track of
the input used to reach a value. A single witness will explain both
the image formula below and the failure of an intersection law in
Chapter 9.

For sets A and B, inclusion means that every member of A belongs to B.
Equality amounts to both inclusions. Membership in an intersection requires
both conditions, membership in a union requires at least one, and membership
in a complement denies the original condition. For an indexed union a witness
is an index. For an indexed intersection every index has to work.

Lemma. The complement of a union is the intersection of the complements,
even for an empty family.

Proof. A point fails to belong to the union exactly when there is no index
at which it belongs. This says that for every index it belongs to the
complement. With no indices both descriptions include every point.
-/

theorem complementOfUnion {X ι : Type*} (A : ι → Set X) :
    (⋃ i, A i)ᶜ = ⋂ i, (A i)ᶜ := by
  ext x
  simp

/-!
For a function f from X to Y, the inverse image of B consists of points x
such that f(x) belongs to B. The image of A consists of values f(x) with
x in A. Its membership test therefore asks for a witness in X. The range
consists of all values taken by f.

Lemma. Taking the image of the inverse image of B recovers exactly the part
of B in the range.

Proof. A witness on the left gives both membership in B and a preimage.
Conversely take a witness for range membership. Its value lies in B, so the
same witness belongs to the inverse image.
-/

theorem reachablePart {X Y : Type*} (f : X → Y) (B : Set Y) :
    f '' (f ⁻¹' B) = B ∩ range f := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, mem_range_self x⟩
  · rintro ⟨hy, x, rfl⟩
    exact ⟨x, hy, rfl⟩

/-!
Example. A constant function on the two truth values with value false
loses the entire singleton containing true in this round trip.

Proof. A preimage would have to send some input to true. Both inputs go
to false. The inverse image is empty, hence so is its image.
-/

theorem missedSingleton :
    let f : Bool → Bool := fun _ ↦ false
    f '' (f ⁻¹' {true}) = ∅ := by
  ext x
  simp

/-!
Theorem. A function is injective, meaning equal outputs force equal inputs,
exactly when taking the inverse image of the image recovers every subset
of its domain.

Proof. If x lands in the image of A, choose a point a in A with f(a) = f(x).
Injectivity forces x = a. The reverse inclusion always holds by using the
point itself. Conversely test the identity on the singleton containing y.
Every x with f(x) = f(y) must belong to this singleton, giving x = y.
-/

theorem recoverInputs {X Y : Type*} (f : X → Y) :
    Injective f ↔ ∀ A : Set X, f ⁻¹' (f '' A) = A := by
  constructor
  · intro hf A
    ext x
    constructor
    · rintro ⟨a, ha, he⟩
      exact hf he ▸ ha
    · exact fun hx ↦ ⟨x, hx, rfl⟩
  · intro h x y he
    have hx : x ∈ f ⁻¹' (f '' {y}) := ⟨y, mem_singleton y, he.symm⟩
    rw [h] at hx
    exact hx

/-!
Example. A map to a one-point set can identify two different inputs.
For the constant map from the two truth values, pulling back the image
of the singleton containing true recovers the whole domain.

Proof. The value at any input is also the value at true. Thus true is
a witness, even when the input was false. This is the obstruction to
the reverse inclusion in the preceding criterion.
-/

theorem collapsedInputs :
    let f : Bool → Unit := fun _ ↦ ()
    f ⁻¹' (f '' {true}) = univ := by
  apply eq_univ_of_forall
  intro x
  exact ⟨true, rfl, rfl⟩

/-!

Exercise. An equivalence relation is reflexive, symmetric and transitive.
Its class at a consists of all x related to a. Prove that any two classes
are equal or disjoint.

Hint. If c lies in both classes, traverse the relation from a to c and then
back to b.

Solution. If a and b are related, compose that relation or its reverse with
each class membership to obtain both inclusions. If they are unrelated,
a shared point c would make them related by the route in the hint. There
can be no shared point.
-/

theorem classesPartition {X : Type*} {r : X → X → Prop}
    (hr : Equivalence r) (a b : X) :
    {x | r a x} = {x | r b x} ∨ Disjoint {x | r a x} {x | r b x} := by
  by_cases hab : r a b
  · left
    ext x
    exact ⟨fun hx ↦ hr.trans (hr.symm hab) hx, fun hx ↦ hr.trans hab hx⟩
  · right
    exact Set.disjoint_left.mpr fun _ ha hb ↦ hab (hr.trans ha (hr.symm hb))

/-!
Workshop. A surjection reaches every point of its target. Can a function
from X onto the set of all subsets of X exist, even when X is infinite?

Hint. Think of one row per x in a table whose entry in column y records
whether y belongs to the subset listed in row x. Reverse the diagonal.

Solution. Given any proposed list F, form D by including x exactly when
x is absent from F(x). If F hits D at d, then d belongs to D exactly when
it does not. Either membership decision gives a contradiction. No such
list is onto, and in particular no sequence lists all subsets of the
natural numbers.

Scope. These are arguments about arbitrary sets and functions. We count
the natural numbers starting at zero. Countable means admitting an
injection into the natural numbers, allowing finite and empty sets.
-/

theorem diagonalObstruction {X : Type*} (F : X → Set X) : ¬ Surjective F := by
  intro onto
  obtain ⟨d, hd⟩ := onto {x | x ∉ F x}
  have flip : d ∈ F d ↔ d ∉ F d := by
    conv => lhs; rw [hd]
    rfl
  have hn : d ∉ F d := fun h ↦ flip.mp h h
  exact hn (flip.mpr hn)

/-!
## 2. Open sets, closure and continuity

A topology on X specifies open subsets including the empty set and X,
closed under arbitrary unions and finite intersections. Complements of
opens are closed. A neighborhood of x contains an open set containing x.
A basis is a family of open sets from which every open set can be made
by taking unions.

Lemma. A set U is open exactly when each of its points lies in a basic
set contained in U.

Proof. In a union of basic sets, any point comes with a choice of one
member containing it. In reverse, take the union of all basic sets
contained in U. It lies inside U and the proposed test puts every point
of U in this union. Openness follows from the union rule.
-/

theorem localBasisTest {X : Type*} [TopologicalSpace X] {B : Set (Set X)}
    (hb : IsTopologicalBasis B) (U : Set X) :
    IsOpen U ↔ ∀ x ∈ U, ∃ V ∈ B, x ∈ V ∧ V ⊆ U :=
  hb.isOpen_iff

/-!
The closure of A is the intersection of all closed sets containing A.
It is closed since complements turn intersections into unions.

Theorem. A point belongs to the closure of A exactly when every basic
open neighborhood of that point meets A.

Proof. An open neighborhood disjoint from A has closed complement
containing A and missing the point. Conversely a point outside the
closure has the open complement of the closure as a neighborhood
disjoint from A. This proves the test with all open neighborhoods.
For the smaller test, choose a basic neighborhood inside any proposed
open one by the previous lemma. A witness of intersection for the
smaller neighborhood works for the larger.
-/

theorem closureByBasis {X : Type*} [TopologicalSpace X] {B : Set (Set X)}
    (hb : IsTopologicalBasis B) (A : Set X) (x : X) :
    x ∈ closure A ↔ ∀ U ∈ B, x ∈ U → (U ∩ A).Nonempty := by
  rw [mem_closure_iff]
  refine ⟨fun h U hU hx ↦ h U (hb.isOpen hU) hx, ?_⟩
  intro h U ho hx
  obtain ⟨V, hV, hxV, hVU⟩ := (localBasisTest hb U).mp ho x hx
  obtain ⟨a, ha, haA⟩ := h V hV hxV
  exact ⟨a, hVU ha, haA⟩

/-!
Example. In a discrete space every subset is open. The closure operation
fixes every set.

Proof. The complement of a given set is open, so the set itself is closed.
It already occurs among its closed supersets. Their intersection contains
the set and cannot go beyond it.
-/

theorem discreteClosure {X : Type*} [TopologicalSpace X] [DiscreteTopology X]
    (A : Set X) : closure A = A :=
  (isClosed_discrete A).closure_eq

/-!
Definition. The interior of A is the union of all open sets contained
in A. It is the largest open subset of A. A set is dense if its closure
is the whole space. The closure test says equivalently that every
nonempty open set meets it.

Exercise. Show that taking interior is the same as taking the complement
of the closure of the complement. Then find the interior of a binary
intersection.

Hint. Write down what it means to have one open neighborhood contained
in each set. Can the two witnesses be replaced by one?

Solution. To miss the closure of the complement is to have an open
neighborhood disjoint from that complement. This says exactly that the
neighborhood lies in A. For the second claim, a neighborhood inside
both sets works separately for each. Conversely intersect two witnessing
open neighborhoods. The intersection is open, still contains the point
and lies inside both sets. This last step uses finiteness.
-/

theorem interiorTests {X : Type*} [TopologicalSpace X] (A B : Set X) :
    interior A = (closure Aᶜ)ᶜ ∧
    interior (A ∩ B) = interior A ∩ interior B := by
  rw [closure_compl, compl_compl, interior_inter]
  exact ⟨rfl, rfl⟩

/-!

A function is continuous when inverse images of open sets are open.
To switch to closed sets, note that x belongs to the preimage of a complement precisely when f(x)
misses the original set. Thus the preimage is the complement of the
preimage. This also lets us test continuity on closed sets.

Theorem. Continuity is equivalent to sending the closure of each A into
the closure of its image.

Proof. Under continuity the inverse image of the closure of the image is
a closed set containing A. It therefore contains the closure of A.
Conversely, let F be closed and take A to be its inverse image. The image
of A lies in F, and so does its closure. By the proposed condition the
closure of A maps into F. Thus A contains its own closure and is closed.
-/

theorem closureContinuity {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Continuous f ↔ ∀ A, f '' closure A ⊆ closure (f '' A) :=
  continuous_iff_image_closure_subset_closure_image

/-!
Exercise. Suppose a continuous map carries A into a closed set F. Show
that the same conclusion holds on the closure of A.

Hint. Pull F back before taking a closure.

Solution. The inverse image is closed by continuity. The assumption says
it contains A. The least closed superset of A lies inside this inverse
image, so each point of the closure maps into F.
-/

theorem closedConstraint {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {A : Set X} {F : Set Y} (hf : Continuous f) (hF : IsClosed F)
    (h : MapsTo f A F) : MapsTo f (closure A) F :=
  closure_minimal (show A ⊆ f ⁻¹' F from h) (hF.preimage hf)

/-!
Workshop. The subspace topology on A consists of intersections of A
with ambient opens. Continuity on A means continuity for this restricted
domain. Suppose closed sets A and B cover X. Show that a function
continuous on each is continuous on X.

Hint. Track the inverse image of one closed set through both pieces.

Solution. On each piece this inverse image is closed in the subspace,
hence the intersection of that piece with an ambient closed set. Since
each piece is itself closed, each of the two intersections is closed in
X. Their union is closed and equals the full inverse image by the cover.
Agreement on the overlap is automatic because we started with one function.

Scope. Closure and continuity here require no metric or separation
hypothesis. The pasting argument uses two closed pieces, so the union
of the inverse images is finite.
-/

theorem pasteClosedPieces {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hcov : A ∪ B = univ) {f : X → Y} (ha : ContinuousOn f A)
    (hb : ContinuousOn f B) : Continuous f := by
  rw [← continuousOn_univ, ← hcov]
  exact ha.union_of_isClosed hb hA hB


/-!
## 3. Connected sets and compact sets

A connected set cannot be pulled into two open pieces. A compact set
lets us shrink an open cover to a finite one. Keep these questions
separate. Two distinct points of the real line already illustrate how
different the answers can be.

A separation divides a set into two disjoint nonempty relatively open
pieces. A preconnected set has no separation. Connected means preconnected
and nonempty. For instance, a singleton is connected because both pieces
of a proposed separation would have to contain its only point.

Example. The singleton at any point is connected, in any topology.

Proof. The sole point witnesses nonemptiness. The preceding argument
rules out a separation.
-/

theorem onePointConnected {X : Type*} [TopologicalSpace X] (x : X) :
    IsConnected ({x} : Set X) :=
  isConnected_singleton

/-!
Theorem. The union of a nonempty family of connected sets sharing a point
is connected.

Proof. The shared point belongs to the union since there is some index.
If the union were separated, label the side containing this point first.
Each member meets that side. Meeting the other side would separate the
member by restriction. Every member therefore lies on the first side,
leaving the second empty.
-/

section Connected

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem connectedStar {ι : Type*} [Nonempty ι]
    {A : ι → Set X} {x : X} (hx : ∀ i, x ∈ A i) (hA : ∀ i, IsConnected (A i)) :
    IsConnected (⋃ i, A i) := by
  refine ⟨⟨x, mem_iUnion.mpr ⟨Classical.choice inferInstance, hx _⟩⟩, ?_⟩
  exact isPreconnected_iUnion ⟨x, mem_iInter.mpr hx⟩ (fun i ↦ (hA i).isPreconnected)

/-!
Lemma. Any set between a connected set A and its closure is connected.

Proof. The intermediate set B contains a point of A. Both sides of a
separation of B would meet A. Indeed each side contains a point of
the closure and is the intersection of B with an ambient open neighborhood
of that point. The closure test supplies a member of A there. Restricting
the separation to A now contradicts its connectedness.
-/

theorem fillBoundary {A B : Set X} (hA : IsConnected A)
    (hAB : A ⊆ B) (hBA : B ⊆ closure A) : IsConnected B :=
  ⟨hA.nonempty.mono hAB, hA.isPreconnected.subset_closure hAB hBA⟩

/-!
Theorem. A continuous image of a connected set is connected.

Proof. An image point is obtained from any point of the original set.
A separation of the image would pull back to disjoint relatively open
pieces covering the original set. Each piece would be nonempty since
each image point has a preimage. This contradicts connectedness.
-/

theorem connectedImage {A : Set X} {f : X → Y}
    (hA : IsConnected A) (hf : ContinuousOn f A) : IsConnected (f '' A) :=
  hA.image f hf

/-!
A cover of K is a family whose union contains K. Compactness means that
every open cover has a finite subcover, with the original sets retained.
Hausdorff means that any two distinct points have disjoint open
neighborhoods.

Lemma. In a Hausdorff space a compact set is closed.

Proof. Fix a point outside the compact set. For each member of the set
choose disjoint neighborhoods of the member and the fixed point. Finitely
many of the first neighborhoods cover the set. Intersect the corresponding
second neighborhoods. This open neighborhood of the fixed point misses
the set. The complement is thus open, even when the subcover is empty.
-/

theorem compactClosed [T2Space X] {K : Set X} (hK : IsCompact K) :
    IsClosed K :=
  hK.isClosed

/-!
Example. The two real numbers zero and one form a compact disconnected
set.

Proof. To cover the pair it suffices to retain one open set containing
zero and one containing one. To separate the pair, cut the line at one
half. The two strict rays are open, disjoint and meet the pair on
opposite sides.
-/

theorem compactSplit :
    IsCompact ({0, 1} : Set ℝ) ∧ ¬ IsPreconnected ({0, 1} : Set ℝ) := by
  refine ⟨(Set.finite_singleton (1 : ℝ) |>.insert 0).isCompact, ?_⟩
  intro h
  have hc : ({0, 1} : Set ℝ) ⊆ Iio (1 / 2) ∪ Ioi (1 / 2) := by
    intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> norm_num
  obtain ⟨x, _, hl, hr⟩ := h _ _ isOpen_Iio isOpen_Ioi hc
    ⟨0, by simp, by norm_num⟩ ⟨1, by simp, by norm_num⟩
  change x < (1 / 2 : ℝ) at hl
  change (1 / 2 : ℝ) < x at hr
  exact lt_asymm hl hr

/-!

Exercise. Prove that a continuous image of a compact set is compact and
deduce that it is closed whenever the target is Hausdorff.

Hint. Draw the cover on the target but choose the finite list on the source.

Solution. Pull the cover back by the restriction of the map to the compact
set. Each preimage is relatively open, so it is cut out by an ambient open
set. Choose finitely many of the latter covering the compact set. Every
image point has a preimage covered by one of these choices. Its value lies
in the corresponding original open set. Apply the previous lemma in the
target for the second conclusion.
-/

theorem compactImage {K : Set X} {f : X → Y}
    (hK : IsCompact K) (hf : ContinuousOn f K) : IsCompact (f '' K) :=
  hK.image_of_continuousOn hf

theorem closedImage [T2Space Y] {K : Set X} {f : X → Y}
    (hk : IsCompact K) (hf : ContinuousOn f K) : IsClosed (f '' K) :=
  compactClosed (compactImage hk hf)

/-!
Workshop. In the product topology, open rectangles form a basis. Suppose
an open set W contains the vertical slice over x with compact fiber K.
Prove the tube lemma. There is one open neighborhood U of x with the
entire rectangle U times K in W.

Hint. The neighborhoods of x may first depend on the point in K. Use
compactness to reduce the number of dependencies.

Solution. For every y in K fit an open rectangle about (x,y) in W.
Finitely many of its second factors suffice to cover K. Intersect the
corresponding first factors to obtain U. Given a pair in U times K,
select a retained second factor containing its second coordinate.
Its first coordinate lies in every retained first factor, so the pair
lies in the selected rectangle. If K is empty take U to be the whole space.

Scope. Compactness here does not presume Hausdorff separation. The
closedness conclusions state that extra assumption precisely where used.
-/

theorem openTube {K : Set Y} {W : Set (X × Y)} {x : X}
    (hK : IsCompact K) (hW : IsOpen W) (ht : {x} ×ˢ K ⊆ W) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ×ˢ K ⊆ W := by
  obtain ⟨U, V, hU, _, hx, hV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hK hW ht
  exact ⟨U, hU, hx (mem_singleton x), (prod_mono_right hV).trans hUV⟩

end Connected

/-!
## 4. Countability and separation

A space is first countable if each point has a countable neighborhood
basis. This means every neighborhood contains one from the list. A space
is second countable if it has one countable basis of opens for the whole
space. A sequence converges to x if every neighborhood of x contains all
terms beyond some index. Lean writes this with the filter of tails atTop
and the neighborhood filter 𝓝 x.

A set is countable if its elements can be assigned distinct natural
numbers. This includes finite sets and the empty set. A neighborhood
basis at x need only refine neighborhoods of x. A basis of the topology
has to do this at every point at once.

Lemma. Second countability implies first countability.

Proof. Keep just the members of a countable basis that contain the
given point. Every neighborhood contains an open neighborhood, which
in turn contains such a member by the local basis test.
-/

section Countability

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem pointwiseBasis [SecondCountableTopology X] :
    FirstCountableTopology X :=
  inferInstance

/-!
Theorem. In a first countable space a point is in the closure of A
exactly when a sequence in A converges to that point.

Proof. List a neighborhood basis at the point, repeating entries if
necessary. There is at least one entry because the whole space is a
neighborhood. For the nth term choose a point of A in the intersection
of the first n + 1 neighborhoods. The intersection is a neighborhood so
the closure test applies. Every fixed basic neighborhood contains a
tail. Conversely each open neighborhood of a limit meets the sequence,
which supplies a point in A.
-/

theorem sequentialClosure [FirstCountableTopology X] {A : Set X} {x : X} :
    x ∈ closure A ↔ ∃ u : ℕ → X, (∀ n, u n ∈ A) ∧ Tendsto u atTop (𝓝 x) :=
  mem_closure_iff_seq_limit

/-!
Example. A sequence in a Hausdorff space cannot converge to two
distinct points.

Proof. Disjoint neighborhoods of the proposed distinct limits must
both contain a tail. Any index beyond both thresholds would give a
point in their empty intersection.
-/

theorem oneLimit [T2Space X] {u : ℕ → X} {x y : X}
    (hx : Tendsto u atTop (𝓝 x)) (hy : Tendsto u atTop (𝓝 y)) : x = y :=
  tendsto_nhds_unique hx hy

/-!
A subset is dense when its closure is the whole space. Equivalently it
meets every nonempty open set, by the neighborhood test.

Theorem. Every second countable space contains a countable dense subset.

Proof. Choose one point from each nonempty basic open set. The collection
of choices is countable as an image of part of the basis. Every nonempty
open contains a nonempty basic set and hence one chosen point. If the
space is empty the family of choices is empty too.
-/

theorem countableSample [SecondCountableTopology X] :
    ∃ D : Set X, D.Countable ∧ Dense D :=
  exists_countable_dense X

/-!
Exercise. Extract a countable subcover from any open cover of a second
countable space. This conclusion is the Lindelöf property.

Hint. Count the basic sets that fit inside some cover member.

Solution. For each such basic set retain one cover index whose member
contains it. The set of retained indices is countable. Given a point,
first take an original cover member containing it, then a smaller basic
set around it. The retained index for this basic set still covers the
point, even if it differs from the original index.
-/

theorem countableSubcover [SecondCountableTopology X] {ι : Type*}
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hc : ⋃ i, U i = univ) :
    ∃ J : Set ι, J.Countable ∧ ⋃ i ∈ J, U i = univ := by
  rw [← hc]
  exact isOpen_iUnion_countable U hU

/-!
A T₁ space has closed singletons. A regular space separates a point
from any closed set missing it by disjoint open neighborhoods. We use
T₃ for regular with T₁, and T₄ for T₁ with disjoint open neighborhoods
for every disjoint pair of closed sets.

Lemma. In a T₃ space an open neighborhood U of x contains the closure
of a smaller open neighborhood of x.

Proof. Separate x from the complement of U. The neighborhood V of x
lies in the closed complement of the other neighborhood. That closed
complement contains the closure of V and lies inside U.
-/

theorem shrinkAtPoint [T3Space X] {x : X} {U : Set X} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ closure V ⊆ U := by
  obtain ⟨V, hV, hxV, hVU⟩ :=
    (isTopologicalBasis_opens (α := X)).exists_closure_subset (hU.mem_nhds hx)
  exact ⟨V, hV, hxV, hVU⟩

/-!
Exercise. Suppose two maps into a Hausdorff space are continuous.
Prove that the set where they agree is closed.

Hint. Start with a point of disagreement. Use two target neighborhoods,
then bring both of them back to the same domain.

Solution. Disjoint open neighborhoods of the different values pull
back to open neighborhoods of the given point. Throughout their
intersection the values are still different. The complement of the
agreement set is therefore open. This is the uniqueness argument we
will need in Chapter 5.
-/

theorem agreementClosed [T2Space Y] {f g : X → Y}
    (hf : Continuous f) (hg : Continuous g) :
    IsClosed {x | f x = g x} :=
  isClosed_eq hf hg

/-!

Workshop. In a T₄ space, let U be open and let A be a closed subset
of U. Find an open set containing A whose closure still lies inside U.

Hint. Replace the point by the entire closed subset before separating.

Solution. The subset and the complement of U are disjoint closed sets.
Choose disjoint open neighborhoods V and W of them respectively. The
closure of V lies in the closed complement of W, hence inside U.
The neighborhood V contains the entire prescribed subset.

Scope. Sequence tests use first countability only in constructing a
sequence from a closure point. The two shrinking lemmas impose no
countability assumptions.
-/

theorem shrinkClosedSet [T4Space X] {A U : Set X} (hA : IsClosed A)
    (hU : IsOpen U) (hAU : A ⊆ U) :
    ∃ V : Set X, IsOpen V ∧ A ⊆ V ∧ closure V ⊆ U :=
  normal_exists_closure_subset hA hU hAU

end Countability

/-!
## 5. Compactness in arbitrary products

A point of a product chooses one point in each factor. A basic open set
specifies open conditions on finitely many coordinates, leaving all the
others free. Such sets are finite intersections of inverse images of opens
under coordinate projections.

Lemma. A map into the product is continuous exactly when each coordinate
map is continuous.

Proof. Projections are continuous because their inverse images of opens
are basic open cylinders. Composing with a continuous map proves necessity.
For sufficiency pull back a basic set. The result is a finite intersection
of opens by the coordinate hypotheses. Pullback commutes with arbitrary
unions, so this also handles all opens.
-/

section Products

variable {ι : Type*} {Z : ι → Type*} [∀ i, TopologicalSpace (Z i)]

theorem coordinateTest {T : Type*} [TopologicalSpace T] (f : T → (∀ i, Z i)) :
    Continuous f ↔ ∀ i, Continuous (fun x ↦ f x i) :=
  continuous_pi_iff

/-!
A proper filter is a family containing the whole space, excluding the empty
set, closed under finite intersections and passage to larger sets. An
ultrafilter is a maximal proper filter. For any set it contains that set
or its complement. Indeed, if the set met every member one could adjoin
it and all supersets of the resulting finite intersections. Maximality
then puts it in the filter. Otherwise the complement contains a member.

Lemma. If a set meets every member of an ultrafilter then it belongs to
the ultrafilter.

Proof. If the complement belonged, a point where the set meets its
complement would satisfy contradictory membership conditions. The
ultrafilter alternative leaves only the set itself.
-/

theorem ultrafilterTest {X : Type*} (u : Ultrafilter X) (A : Set X)
    (h : ∀ B ∈ u, (A ∩ B).Nonempty) : A ∈ u := by
  rcases u.mem_or_compl_mem A with ha | hn
  · exact ha
  · obtain ⟨x, hx, hxc⟩ := h _ hn
    exact (hxc hx).elim

/-!
A filter converges to a point if it contains every neighborhood of that
point. Compactness is equivalent to convergence of every ultrafilter.
In a compact space, if no point were a limit we could choose one open
neighborhood at each point absent from the filter. Finitely many cover.
Their complements would belong to the filter with empty intersection.
Conversely an open cover with no finite subcover gives a family of
complements whose finite intersections are nonempty. The supersets of
those intersections form a proper filter. Extend it to a maximal one by
the maximal principle, since the union of a nonempty chain of extending
filters is again such a filter. A limit would belong to some cover
member, forcing that member and its complement into the filter.

Theorem. A space is compact exactly when every ultrafilter on it has
a limit. In Lean, the inequality below says every neighborhood of x
belongs to the filter. The two directions are the finite cover and
maximal extension arguments just given.
-/

theorem compactByUltrafilters {X : Type*} [TopologicalSpace X] :
    CompactSpace X ↔ ∀ u : Ultrafilter X, ∃ x : X, (u : Filter X) ≤ 𝓝 x := by
  rw [← isCompact_univ_iff, isCompact_iff_ultrafilter_le_nhds']
  simp
  constructor
  · intro h f
    exact h f (show (univ : Set X) ∈ (f : Filter X) from Filter.univ_mem)
  · exact fun h f _ ↦ h f

/-!

Theorem. An arbitrary product of compact spaces is compact.

Proof. Project an ultrafilter to each factor by accepting a subset
precisely when its inverse image belongs to the original ultrafilter.
Inverse images preserve complements and intersections, so these too are
ultrafilters. Choose a limit in each compact factor. The resulting point
is a limit in the product because every basic neighborhood imposes just
finitely many coordinate conditions. Their inverse images belong to the
original filter, and so does their finite intersection. Apply the
ultrafilter criterion. If the product is empty there is no proper filter
on it and the same criterion applies vacuously.
-/

theorem compactProduct [∀ i, CompactSpace (Z i)] : CompactSpace (∀ i, Z i) := by
  classical
  refine isCompact_univ_iff.mp (isCompact_iff_ultrafilter_le_nhds'.mpr ?_)
  intro u hu0
  have hcoord (i : ι) : ∃ x : Z i, Tendsto (Function.eval i) u (𝓝 x) := by
    obtain ⟨x, _, hx⟩ := isCompact_univ.ultrafilter_le_nhds' (u.map (Function.eval i)) (by simpa using hu0)
    exact ⟨x, hx⟩
  choose x hx using hcoord
  exact ⟨x, mem_univ _, tendsto_pi_nhds.mpr hx⟩

/-!
Example. In a product of compact spaces, the set of points satisfying
a prescribed closed condition in every coordinate is compact.

Proof. For each coordinate the corresponding inverse image is closed
by continuity of the projection. Intersecting these closed sets gives the
desired subset. A closed subset of a compact space is compact because
one may add its open complement to any open cover, extract finitely
many members and discard that complement.
-/

theorem closedCoordinates [∀ i, CompactSpace (Z i)]
    (F : ∀ i, Set (Z i)) (hc : ∀ i, IsClosed (F i)) :
    IsCompact (⋂ i, (Function.eval i : (∀ j, Z j) → Z i) ⁻¹' F i) := by
  let _ : CompactSpace (∀ i, Z i) := compactProduct
  exact (isClosed_iInter fun i ↦ (hc i).preimage (continuous_apply i)).isCompact

/-!
Exercise. Suppose a family of closed constraints on this compact product
can be satisfied simultaneously for each finite subfamily. Prove the
existence of a point satisfying all constraints.

Hint. Pass to the open sets on which individual constraints fail.

Solution. If no point satisfies all constraints, these open sets cover
the product. A finite subcover would rule out a simultaneous solution
even for the corresponding finite subfamily, a contradiction. Including
the empty subfamily in the test protects against an empty product space.
-/

theorem simultaneousConstraints [∀ i, CompactSpace (Z i)]
    {A : Set (Set (∀ i, Z i))} (hc : ∀ s ∈ A, IsClosed s)
    (hA : ∀ B ⊆ A, B.Finite → (⋂₀ B).Nonempty) : (⋂₀ A).Nonempty := by
  let _ : CompactSpace (∀ i, Z i) := compactProduct
  exact CompactSpace.nonempty_sInter hc hA

end Products

/-!
Definition. A map j has dense range when every point of the target
lies in the closure of its range. Thus each nonempty target open set
contains a value j(x). The equation f ∘ j = g ∘ j records agreement
on every such value.

Workshop. A compactification puts a space inside a compact Hausdorff
space as a dense subspace. Show that any continuous extension to such
a space with Hausdorff target is unique. In fact dense range of the
original map into the larger domain suffices.

Hint. Study the set of points where two extensions agree.

Solution. Where the values differ, disjoint target neighborhoods pull
back to neighborhoods whose intersection still gives different values.
Hence the agreement set is closed. It contains the dense range, so it
contains its closure, which is the entire larger domain.

Scope. Compactness of products uses the product topology and choice.
Uniqueness of an extension does not imply existence.
-/

theorem uniqueContinuation {X Y W : Type*} [TopologicalSpace Y]
    [TopologicalSpace W] [T2Space W] {j : X → Y} (hd : DenseRange j)
    {f g : Y → W} (hf : Continuous f) (hg : Continuous g) (h : f ∘ j = g ∘ j) :
    f = g := by
  have included : range j ⊆ {y | f y = g y} := by
    rintro _ ⟨x, rfl⟩
    exact congrFun h x
  funext y
  exact closure_minimal included (agreementClosed hf hg) (hd y)


/-!
## 6. Metrization and locally finite covers

A distance must do two jobs. It must distinguish points, and its
small balls must recover precisely the neighborhoods we started with.
We first build continuous functions that tell closed sets apart. Later
we use them as coordinates of a distance.

A metric assigns a nonnegative real distance to each pair of points,
symmetric in the pair, zero exactly on the diagonal, and bounded above
by the sum of the distances through any third point. A ball consists of
points at distance strictly below a specified positive radius from its
center. A space is metrizable if some metric has the open balls as a basis.

Lemma. In a T₄ space, disjoint closed sets A and B can be distinguished
by a continuous function with values between zero and one, taking value
zero on A and one on B.

Proof. Take the complement of B as the open set at level one and use
closed-set shrinking to fit an open set at level zero around A with
closure inside it. Insert a set at the midpoint of each successive pair
of levels by shrinking around the closure of the lower set inside the
upper. This gives opens at every dyadic level from zero to one. The
closure at a lower level lies in the open at every higher level.

At each point take the infimum of levels whose open contains it, with
value one for an empty list. This gives the prescribed endpoint values.
For a threshold strictly above zero and at most one, the strict sublevel
set is the union of opens at lower levels. For a threshold at least zero
and below one, the strict superlevel set is the union of complements
of closures at higher levels. Indeed a point above the threshold has
two dyadic levels strictly between the threshold and its value. It is
outside the upper open and thus outside the lower closure. Conversely
being outside a closure excludes membership at every lower level.
The remaining rays pull back to the empty or whole space. These tests
give continuity.
-/

section Covers

variable {X : Type*} [TopologicalSpace X]

theorem separateByFunction [T4Space X] {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hd : Disjoint A B) :
    ∃ f : C(X, ℝ), EqOn f 0 A ∧ EqOn f 1 B ∧ ∀ x, f x ∈ Icc (0 : ℝ) 1 :=
  exists_continuous_zero_one_of_isClosed hA hB hd

/-!
Theorem. A second countable T₃ space is metrizable.

Proof. First it is T₄. For two disjoint closed sets A and B cover A
by open sets with closures missing B, using pointwise shrinking. Retain
a countable list by adjoining the complement of A to the cover of A
and applying the countable subcover result. Do the same for B.
If either set is empty the separation is immediate. Otherwise repeat
terms as needed to form sequences. From each open in either list delete
the closures in the other list through the same index. The resulting
unions still cover A and B respectively and are disjoint, since the
later member of any pair avoids the earlier one.

List all pairs of basic opens U,V with closure of U inside V. For each
pair choose a continuous function as above, zero on the closure of U
and one outside V. Number these functions by distinct natural numbers.
Write fₙ for the function given index n and fill unused slots with
the constant zero. Set d(x,y) = supₙ 2⁻ⁿ |fₙ(x) − fₙ(y)|. Each term
lies between zero and one, so this supremum exists.
The triangle inequality holds coordinate by coordinate. For any point
and any open neighborhood, take a basic V inside it and a basic U around
the point with closure in V by shrinking. A ball of radius the corresponding
weight stays inside V. Taking the neighborhood to exclude another point
shows that distinct points have positive distance. Conversely any ball
about a point contains an original neighborhood. Beyond a finite cutoff
all weights are below half the radius, and continuity controls the
remaining finitely many functions simultaneously. The topologies agree.
-/

theorem countableMetrization [T3Space X] [SecondCountableTopology X] : MetrizableSpace X :=
  inferInstance

/-!
A family is locally finite if every point has a neighborhood meeting
only finitely many members, counted by index. The neighborhood can be
taken open by passing to a smaller one.

Example. Any subfamily selected by distinct indices from a locally
finite family remains locally finite.

Proof. Reuse the neighborhood at a point. Every index of the new family
that meets it maps injectively into the finite list of old indices meeting
it. Thus the new list is finite.
-/

theorem thinFamily {ι κ : Type*} {A : ι → Set X}
    (hA : LocallyFinite A) {j : κ → ι} (hj : Function.Injective j) :
    LocallyFinite (A ∘ j) :=
  hA.comp_injective hj

/-!
Lemma. Taking the closure of each member preserves local finiteness.

Proof. Select an open neighborhood meeting only finitely many members.
If it met another member's closure, the closure test at the meeting
point would force it to meet that member already.
-/

theorem closeFamily {ι : Type*} {A : ι → Set X}
    (hA : LocallyFinite A) : LocallyFinite (fun i ↦ closure (A i)) :=
  hA.closure

/-!
Exercise. Prove that closure commutes with the union of a locally finite
family.

Hint. At a point outside every individual closure, only finitely many
members need further attention.

Solution. Pick an open neighborhood meeting only finitely many members.
Remove the closures of those finitely many. This still gives an open
neighborhood and now misses the whole union. Thus a point outside the
union of closures lies outside the closure of the union. Conversely every
individual closure is contained in the closure of the union by inclusion.
-/

theorem closeUnion {ι : Type*} {A : ι → Set X}
    (hA : LocallyFinite A) : closure (⋃ i, A i) = ⋃ i, closure (A i) :=
  hA.closure_iUnion

/-!
A refinement is a cover in which each member is contained in some
member of the original cover. Paracompactness asks that every open cover
have a locally finite open refinement.

Workshop. Prove that every metrizable space is paracompact.

Hint. Work in a compatible metric. At each scale introduce balls only
around centers that earlier scales have missed. Group them by the first
cover member containing the center.

Solution. Well-order the cover, obtainable by applying the maximal
principle to well-orders of subsets ordered by end extension. A chain
has a union well-order since any nonempty collection has a point in some
stage, and all later additions come after that stage. A maximal order
must include all indices since one more could otherwise be appended.

At stage n let r be two to the power minus n, starting at n equal to zero.
Use a ball of radius r about each still uncovered center whose ball of
radius 3r fits in its first cover member. Union the balls of this stage
having the same first member. These unions refine the cover and cover
every point eventually because the first member is open.

At a fixed stage a ball of radius r divided by two meets at most one
group. The distance between two contributing centers is strictly less
than r + r/2 + r/2 + r = 3r by the triangle inequality, putting
each in the other's first member. Minimality forces those indices to be
equal. Finally any point has a ball of some radius δ in one group at a
fixed stage. After that stage centers avoid this ball. Once r is below
δ divided by two, later groups miss the concentric ball of half that
radius. Shrink once more for the finitely many earlier scales using the
fixed-stage bound. This proves local finiteness.

Scope. The metrization criterion is sufficient. The cover argument
allows an arbitrary number of members and uses classical choice to order
them.
-/

theorem metricRefinements [MetrizableSpace X] : ParacompactSpace X := by
  let _ := metrizableSpaceMetric X
  infer_instance

end Covers

/-!
## 7. Completeness and spaces of functions

A Cauchy sequence eventually has small internal distances, even before
we know where it goes. The question is whether its proposed destination
still belongs to the space. The compactness test here uses the filter
criterion proved in Chapter 5.

A sequence is Cauchy when for every positive tolerance all sufficiently
late terms lie within that tolerance of one another. A metric space is
complete if every such sequence converges in the space.

Lemma. A closed subspace of a complete metric space is complete.

Proof. Its Cauchy sequence is Cauchy with the very same distances in
the ambient space. Take an ambient limit. Every neighborhood of the
limit meets the sequence, so the limit lies in the closure of the
subspace and hence in the subspace. The subspace balls are intersections
with ambient balls, giving convergence there too.
-/

section Complete

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

theorem closedComplete [CompleteSpace X] {A : Set X} (hA : IsClosed A) :
    CompleteSpace A :=
  hA.completeSpace_coe

/-!
A set is totally bounded if for every positive radius it can be covered
by finitely many balls of that radius. A set is complete if it is complete
with its inherited metric.

Theorem. Compactness of a metric subset is equivalent to total boundedness
and completeness.

Proof. Compactness gives a finite subcover of each cover by balls.
For a Cauchy sequence in the set the relative closures of the tails
are nested and have the finite intersection property. Compactness
gives a common point, since otherwise the complements would have a
finite subcover. At each tolerance take a tail of diameter at most half
that tolerance and a term in the tail within half the tolerance of
the common point. The triangle inequality gives convergence.

Conversely, an ultrafilter on a totally bounded subset must contain
one member of each finite ball cover restricted to the subset. Otherwise
it would contain every complement. At stage n use radius 1/2ⁿ. Choose one point from each successive finite intersection. Later
points lie in every earlier chosen ball, so the sequence is Cauchy and
has a limit by completeness. Given any neighborhood of the limit, take
a small ball around the limit inside the neighborhood. A sufficiently
late selected ball has diameter below half this radius and contains a
chosen point within half this radius of the limit. The entire selected
ball in the subset is therefore in the neighborhood. The ultrafilter
converges, proving compactness.
-/

theorem compactCriterion {A : Set X} :
    IsCompact A ↔ TotallyBounded A ∧ IsComplete A :=
  isCompact_iff_totallyBounded_isComplete

/-!
Example. A closed totally bounded subset of a complete metric space
is compact.

Proof. Closedness gives completeness by the first lemma. Combine this
with the assumed finite ball covers in the reverse implication of the
criterion.
-/

theorem compactFromNets [CompleteSpace X] {A : Set X} (hc : IsClosed A)
    (ht : TotallyBounded A) : IsCompact A :=
  compactCriterion.mpr ⟨ht, hc.isComplete⟩

/-!
A completion is a complete metric space containing a distance-preserving
copy of the given space with dense range.

Theorem. Every metric space has a completion. In particular its canonical
map preserves distances and has dense range.

Proof. Represent a new point by a Cauchy sequence, identifying two when
the distances between corresponding terms tend to zero. The triangle
inequality makes this an equivalence relation. Define distance by the
limit of the distances between corresponding terms. These real distances
are Cauchy since their changes are bounded by the sum of the two changes
in the inputs, so real completeness gives a limit. The same estimate
proves independence of representatives. Symmetry and the triangle
inequality pass to limits, and distance zero is the chosen identification.

Constant sequences preserve distances. The terms of a representing
sequence, viewed as constants, converge to its class by the Cauchy test.
Thus the copy is dense. For a Cauchy sequence of classes choose a constant
within one divided by n + 1 of the nth class. These constants form a
Cauchy sequence by the triangle inequality. The class they represent
is their limit, and the vanishing errors give the same limit for the
original sequence.
-/

theorem completionProperties :
    CompleteSpace (UniformSpace.Completion X) ∧
      Isometry ((↑) : X → UniformSpace.Completion X) ∧
      DenseRange ((↑) : X → UniformSpace.Completion X) :=
  ⟨inferInstance, UniformSpace.Completion.coe_isometry, UniformSpace.Completion.denseRange_coe⟩

/-!
Exercise. Uniform continuity uses one positive input tolerance for
every pair of points at a given positive output tolerance. Extend a
uniformly continuous function uniquely to the completion when its
target is complete, keeping uniform continuity.

Hint. Map the terms of a representative and take a limit. Check that the
construction survives a change of representative.

Solution. Uniform continuity sends Cauchy sequences to Cauchy sequences
and sends pairs with vanishing distance to pairs with vanishing distance.
Thus the limits exist and agree on equivalent representatives. Constant
sequences give the original values. For a desired tolerance take an input
bound for half that tolerance. If two classes are closer than this input
bound, corresponding terms eventually satisfy it. Their image limits
are at distance at most half the desired tolerance. This proves uniform
continuity. Uniqueness follows from agreement on the dense copy and the
Hausdorff property of metric spaces.
-/

theorem extendToCompletion [CompleteSpace Y] {f : X → Y}
    (hf : UniformContinuous f) :
    ∃! g : UniformSpace.Completion X → Y, UniformContinuous g ∧
      ∀ x : X, g x = f x := by
  refine ⟨UniformSpace.Completion.extension f,
    ⟨UniformSpace.Completion.uniformContinuous_extension, UniformSpace.Completion.extension_coe hf⟩, ?_⟩
  intro g hg
  apply hg.1.continuous.ext_on UniformSpace.Completion.denseRange_coe
    UniformSpace.Completion.uniformContinuous_extension.continuous
  rintro _ ⟨x, rfl⟩
  exact (hg.2 x).trans (UniformSpace.Completion.extension_coe hf x).symm

end Complete

/-!
For functions with metric target, uniform convergence requires that for
each tolerance a single tail works at all inputs. Pointwise convergence
allows the tail to depend on the input. For fixed ε the uniform order
is one index N for all x and all n at least N. In the pointwise order
we take each x first and then choose N for that x. The proof below
needs a single approximant at two inputs, one of which still varies.

Workshop. Show that the uniform limit of a sequence of continuous
functions is continuous.

Hint. At a fixed point use one approximating function to compare the
limit at two inputs.

Solution. Given ε positive, choose one continuous approximant within
ε divided by three of the limit at every input. By its continuity at
the chosen point it varies by less than ε divided by three on some
neighborhood of that point. The two approximation errors and the
variation sum to less than ε. This gives continuity of the limit.

Scope. The domain in the workshop needs only a topology. Completeness
is needed for existence of the limits in the extension exercise. In
the workshop a uniform limit is given.
-/

theorem uniformLimit {S Y : Type*} [TopologicalSpace S] [MetricSpace Y]
    {F : ℕ → S → Y} {f : S → Y} (h : TendstoUniformly F f atTop)
    (hc : ∀ n, Continuous (F n)) : Continuous f :=
  h.continuous (Eventually.of_forall hc).frequently

/-!
## 8. Baire category and dimension zero

Suppose every point of a complete space is covered by one of a sequence
of closed sets. Can all these sets be thin? We will force a whole open
piece into one member, then change the question from size to dimension.

A space is Baire when every countable intersection of dense open sets
is dense. For a nonempty space the dense union of interiors below must
therefore meet the whole space. A set is nowhere dense when its closure contains no nonempty
open set. In particular, a closed set with empty interior is nowhere
dense. The interior of a set is the union of all opens inside it.

Theorem. Every complete metric space is Baire.

Proof. Start with a nonempty open set W and a sequence of dense opens.
The first dense open meets W. Inside their intersection choose a closed
ball of positive radius at most one, by taking a smaller radius than
an available open ball. In its open ball intersect the next dense open
and repeat, requiring at stage n a radius at most two to the power
minus n. The closed balls are nested. The centers form a Cauchy sequence
because two centers after stage n both lie in that closed ball.
Their distance is at most twice its radius, which tends to zero. Completeness supplies
a limit, which lies in every closed ball since the tail lies there.
This point belongs to W and every prescribed open. This proves density.
-/

theorem completeBaire (Y : Type*) [MetricSpace Y] [CompleteSpace Y] :
    BaireSpace Y :=
  inferInstance

/-!
Lemma. In a Baire space, a countable closed cover has dense union of
interiors.

Proof. For each closed set remove its interior. The remainder is closed
and contains no nonempty open set since any such open would belong to
the interior. The complements of the remainders are dense open, and
so their intersection is dense. Any point of this intersection must lie
in some cover member, and having avoided that member's remainder must
lie in its interior.
-/

section Baire

variable {X : Type*} [TopologicalSpace X]

theorem denseInteriors [BaireSpace X] (F : ℕ → Set X)
    (hF : ∀ n, IsClosed (F n)) (hc : ⋃ n, F n = univ) :
    Dense (⋃ n, interior (F n)) :=
  dense_iUnion_interior_of_closed hF hc

/-!
Exercise. Prove that a nonempty T₁ Baire space without isolated points
is uncountable. A point is isolated if its singleton is open.

Hint. Remove one point at a time.

Solution. Suppose the space is countable. Each singleton has open
complement by T₁ and that complement is dense since the singleton
contains no nonempty open. Baire gives a dense intersection of all
these complements. This intersection must have a point since the space
is nonempty. That point would have to belong to the complement of its
own singleton.
-/

theorem noCountablePerfectSpace [BaireSpace X] [T1Space X] [Nonempty X]
    (h : ∀ x : X, ¬ IsOpen ({x} : Set X)) : ¬ Countable X := by
  intro hc
  let _ := hc
  have hd : Dense (⋂ x : X, ({x} : Set X)ᶜ) :=
    dense_iInter_of_isOpen (fun _ ↦ isOpen_compl_singleton)
      (fun x ↦ dense_compl_singleton_iff_not_open.mpr (h x))
  obtain ⟨x, hx⟩ := hd.nonempty
  exact (mem_iInter.mp hx x) (mem_singleton x)

end Baire

/-!
We say the covering dimension is at most zero if every finite open
cover has a finite open refinement in which each point belongs to at
most one member. The covering condition then puts each point in exactly
one member. We index finite families by the first k natural numbers,
allowing k equal to zero.
-/

def DimensionAtMostZero (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ k : ℕ, ∀ U : Fin k → Set X, (∀ i, IsOpen (U i)) → (⋃ i, U i = univ) →
    ∃ m : ℕ, ∃ V : Fin m → Set X,
      (∀ j, IsOpen (V j)) ∧ (⋃ j, V j = univ) ∧ (∀ j, ∃ i, V j ⊆ U i) ∧
        ∀ x, ∀ a b, x ∈ V a → x ∈ V b → a = b

/-!
Example. Every finite discrete space has covering dimension at most zero.

Proof. Enumerate the points without repetitions and take their singletons.
These are open, cover the space, and each lies in an original cover
member containing its point. Distinct indices give disjoint singletons.
-/

theorem discreteDimension {X : Type*} [TopologicalSpace X] [Finite X]
    [DiscreteTopology X] : DimensionAtMostZero X := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let e := (Fintype.equivFin X).symm
  intro k U _ hc
  refine ⟨Fintype.card X, fun j ↦ {e j}, fun _ ↦ isOpen_discrete _, ?_, ?_, ?_⟩
  · exact iUnion_eq_univ_iff.mpr fun x ↦ ⟨e.symm x, by simp⟩
  · intro j
    obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.mp hc (e j)
    exact ⟨i, singleton_subset_iff.mpr hi⟩
  · intro x a b ha hb
    exact e.injective ((mem_singleton_iff.mp ha).symm.trans (mem_singleton_iff.mp hb))

/-!
Workshop. A clopen set is both closed and open. Prove that a T₁ space
of covering dimension at most zero has a basis of clopen sets.

Hint. Given x in an open U, make a two-member cover for which only U
can contain x.

Solution. Use U and the complement of the singleton at x. The second
member is open by T₁. In a disjoint open refinement, the member V
containing x must refine U. Its complement equals the union of the
remaining refinement members by disjointness and the cover condition.
Hence V is closed as well as open. This constructs a clopen neighborhood
inside any prescribed open neighborhood, which is the basis test.

Scope. The dimension argument establishes a bound of zero through
finite open covers. It makes no assertion about the dimensions of
higher-dimensional spaces.
-/

theorem clopenBasis {X : Type*} [TopologicalSpace X] [T1Space X]
    (h : DimensionAtMostZero X) : IsTopologicalBasis {U : Set X | IsClopen U} := by
  classical
  refine isTopologicalBasis_of_isOpen_of_nhds (fun _ hU ↦ hU.isOpen) ?_
  intro x U hx ho
  let A : Fin 2 → Set X := fun i ↦ if i = 0 then U else {x}ᶜ
  have ha (i : Fin 2) : IsOpen (A i) := by
    by_cases hi : i = 0
    · simpa [A, hi] using ho
    · simp [A, hi]
  have hc : ⋃ i, A i = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro y
    by_cases hy : y = x
    · exact ⟨0, by simpa [A, hy] using hx⟩
    · exact ⟨1, by simpa [A] using hy⟩
  obtain ⟨l, V, hVo, hVc, hr, hV⟩ := h 2 A ha hc
  obtain ⟨j, hxj⟩ := iUnion_eq_univ_iff.mp hVc x
  have hcompl : (V j)ᶜ = ⋃ i : {i // i ≠ j}, V i := by
    ext y
    constructor
    · intro hy
      obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.mp hVc y
      refine mem_iUnion.mpr ⟨⟨i, ?_⟩, hi⟩
      rintro rfl
      exact hy hi
    · intro hy hji
      obtain ⟨i, hi⟩ := mem_iUnion.mp hy
      exact i.property (hV y i j hi hji)
  refine ⟨V j, ⟨?_, hVo j⟩, hxj, ?_⟩
  · apply isOpen_compl_iff.mp
    rw [hcompl]
    exact isOpen_iUnion fun i ↦ hVo i
  · obtain ⟨i, hi⟩ := hr j
    by_cases h0 : i = 0
    · simpa [A, h0] using hi
    · exact False.elim (by simpa [A, h0] using hi hxj)

/-!
## 9. Calculus of images and inverse images

What information survives a change of coordinates? Write g ∘ f for the
map sending x to g(f(x)). A left inverse g of f undoes f on the domain.
A right inverse h assigns each target point a preimage, so f undoes h
on the target.

Example. Let f(x) = 3x² + 2 and g(x) = 5x on the real line. The two
orders of composition give different maps.

Proof. Scaling after squaring gives 15x² + 10. Scaling first gives
75x² + 2. At zero these yield ten and two respectively.
-/

theorem compositionOrder :
    let f := fun x : ℝ ↦ 3 * x ^ 2 + 2
    let g := fun x : ℝ ↦ 5 * x
    (∀ x, (g ∘ f) x = 15 * x ^ 2 + 10) ∧
    (∀ x, (f ∘ g) x = 75 * x ^ 2 + 2) ∧ g ∘ f ≠ f ∘ g := by
  dsimp only [comp_apply]
  refine ⟨fun x ↦ by ring, fun x ↦ by ring, ?_⟩
  intro he
  have h := congrFun he 0
  norm_num [comp_apply] at h

/-!
Lemma. If a function has both a left inverse and a right inverse then
it is bijective and the two inverses agree.

Proof. Applying the left inverse to equal outputs gives equal inputs.
The right inverse supplies a preimage of every target. For a target y
apply the left inverse to the equality f(h(y)) = y. This gives
h(y) = g(y). The common map now satisfies both inverse identities.
-/

section Images

variable {X Y Z : Type*}

theorem twoInverses {f : X → Y} {g h : Y → X}
    (hg : LeftInverse g f) (hh : RightInverse h f) : Bijective f ∧ g = h := by
  refine ⟨⟨hg.injective, hh.surjective⟩, funext fun y ↦ ?_⟩
  exact (congrArg g (hh y)).symm.trans (hg (h y))

/-!
Example. For the quadratic f above, starting with the closed interval
from zero to one and taking its image followed by the inverse image
gives the interval from minus one to one. Starting instead with the
interval from zero to five and applying inverse image then image
gives only the interval from two to five.

Proof. On the first interval the square lies between zero and one.
Conversely for any y between two and five use the nonnegative square
root of (y − 2)/3. Its square is at most one, so this root lies between
zero and one. This proves that the first image is exactly the interval
from two to five. Membership of f(x) there is equivalent to x² ≤ 1,
or −1 ≤ x ≤ 1. For the last calculation every reachable value is at
least two, and the very same square-root witnesses reach every value
between two and five.
-/

theorem quadraticFibers :
    let f := fun x : ℝ ↦ 3 * x ^ 2 + 2
    f '' Icc 0 1 = Icc 2 5 ∧
    f ⁻¹' (f '' Icc 0 1) = Icc (-1) 1 ∧ f '' (f ⁻¹' Icc 0 5) = Icc 2 5 := by
  let f := fun x : ℝ ↦ 3 * x ^ 2 + 2
  have hit : f '' Icc 0 1 = Icc 2 5 := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
      change 2 ≤ 3 * x ^ 2 + 2 ∧ 3 * x ^ 2 + 2 ≤ 5
      constructor <;> nlinarith [sq_nonneg x]
    · rintro ⟨hy, hy'⟩
      have h := Real.sq_sqrt (show 0 ≤ (y - 2) / 3 by linarith)
      refine ⟨Real.sqrt ((y - 2) / 3), ⟨Real.sqrt_nonneg _, ?_⟩, ?_⟩
      · nlinarith [Real.sqrt_nonneg ((y - 2) / 3)]
      · unfold f
        rw [h]
        ring
  refine ⟨hit, ?_, ?_⟩
  · change f ⁻¹' (f '' Icc 0 1) = _
    rw [hit]
    ext x
    change (2 ≤ 3 * x ^ 2 + 2 ∧ 3 * x ^ 2 + 2 ≤ 5) ↔ -1 ≤ x ∧ x ≤ 1
    constructor
    · rintro ⟨_, hx⟩
      constructor <;> nlinarith [sq_nonneg (x + 1), sq_nonneg (x - 1)]
    · rintro ⟨hx, hx'⟩
      constructor <;> nlinarith [sq_nonneg x, mul_nonneg (sub_nonneg.mpr hx') (show 0 ≤ x + 1 by linarith)]
  · change f '' (f ⁻¹' Icc 0 5) = _
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨by unfold f; nlinarith [sq_nonneg x], hx.2⟩
    · intro hy
      have hh : y ∈ f '' Icc 0 1 := hit.symm ▸ hy
      obtain ⟨x, _, rfl⟩ := hh
      exact ⟨x, ⟨le_trans (by norm_num) hy.1, hy.2⟩, rfl⟩

/-!
Exercise. Determine which inclusion always holds for either round trip
and give sufficient hypotheses for equality.

Hint. For a domain point use that same point as witness. For a target
point ask whether it can be reached.

Solution. Every member of a domain set maps into its image. A point in
the inverse image of that image agrees in value with some member, hence
is that member under injectivity. In the other direction the image of
an inverse image lies inside the original target set. Surjectivity
makes every member reachable. Chapter 1 supplies both precise tests.
-/

theorem roundTrips (f : X → Y) (A : Set X) (B : Set Y) :
    A ⊆ f ⁻¹' (f '' A) ∧ (Injective f → f ⁻¹' (f '' A) = A) ∧
    f '' (f ⁻¹' B) ⊆ B ∧ (Surjective f → f '' (f ⁻¹' B) = B) :=
  ⟨subset_preimage_image f A, fun h ↦ (recoverInputs f).mp h A,
    image_preimage_subset f B, image_preimage_eq B⟩

/-!
Exercise. Compare inverse images and images on inclusions, binary
unions, intersections and differences. Determine what improves when
the function is injective.

Hint. An image point may have two different witnesses, one for each
of two sets. An inverse image tests a single output throughout.

Solution. Evaluate target membership at f(x). This preserves an
implication, a disjunction, a conjunction and a conjunction with a
negation. These give the four inverse image rules. For images reuse
a witness under inclusion, and for unions record which side it came
from. A common domain witness gives membership in both images.
In reverse, injectivity identifies the two witnesses. For a difference
of images a witness on the first side cannot lie in the second set.
Conversely a witness outside the second set can have its value there
only through another witness, which injectivity excludes.
-/

theorem inverseBooleanRules (f : X → Y) (A B : Set Y) :
    (A ⊆ B → f ⁻¹' A ⊆ f ⁻¹' B) ∧
    f ⁻¹' (A ∪ B) = f ⁻¹' A ∪ f ⁻¹' B ∧
    f ⁻¹' (A ∩ B) = f ⁻¹' A ∩ f ⁻¹' B ∧
    f ⁻¹' (A \ B) = f ⁻¹' A \ f ⁻¹' B :=
  ⟨fun h _ hx ↦ h hx, rfl, rfl, rfl⟩

theorem directBooleanRules (f : X → Y) (A B : Set X) :
    (A ⊆ B → f '' A ⊆ f '' B) ∧ f '' (A ∪ B) = f '' A ∪ f '' B ∧
    f '' (A ∩ B) ⊆ f '' A ∩ f '' B ∧
    (Injective f → f '' (A ∩ B) = f '' A ∩ f '' B) ∧
    f '' A \ f '' B ⊆ f '' (A \ B) ∧
    (Injective f → f '' (A \ B) = f '' A \ f '' B) :=
  ⟨fun h ↦ image_mono h, image_union f A B, image_inter_subset f A B,
    fun h ↦ image_inter h, subset_image_sdiff f A B, fun h ↦ image_sdiff h A B⟩

/-!
Example. Collapsing the two truth values to one point makes both
exceptional inclusions strict.

Proof. Take the two distinct singletons. Their intersection is empty
but both images contain the unique point. Their difference in the
first order contains false, whose value also occurs on the second
side. Thus this value disappears from the difference of the images.
-/

theorem mergedWitnesses :
    let f := fun _ : Bool ↦ ()
    let A : Set Bool := {false}
    let B : Set Bool := {true}
    f '' (A ∩ B) ≠ f '' A ∩ f '' B ∧ f '' (A \ B) ≠ f '' A \ f '' B := by
  dsimp only
  constructor
  · intro h
    have hh := Set.ext_iff.mp h ()
    simp at hh
  · intro h
    have hh := Set.ext_iff.mp h ()
    simp at hh

/-!
Exercise. Extend the union and intersection rules to arbitrary indexed
families. Take special care over the intersection with no indices.

Hint. For a nonempty family choose one witness at a fixed index and
use injectivity to compare it with all others.

Solution. For inverse images, testing f(x) commutes with either an
existential or a universal quantifier over the index. For a direct
image of a union one can exchange the witness and the index. For an
intersection, one common witness works at all indices. In reverse
choose a witness from the first available index. Injectivity forces
every other witness to coincide with it. With no index the two sides
are the range and the whole target, so equality requires surjectivity.
-/

theorem indexedOperations {ι : Type*} (f : X → Y) (A : ι → Set X) (B : ι → Set Y) :
    f ⁻¹' (⋃ i, B i) = ⋃ i, f ⁻¹' B i ∧ f ⁻¹' (⋂ i, B i) = ⋂ i, f ⁻¹' B i ∧
    f '' (⋃ i, A i) = ⋃ i, f '' A i ∧ f '' (⋂ i, A i) ⊆ ⋂ i, f '' A i :=
  ⟨preimage_iUnion, preimage_iInter, image_iUnion, image_iInter_subset A f⟩

theorem indexedInjective {ι : Type*} [Nonempty ι] {f : X → Y} (hf : Injective f)
    (A : ι → Set X) : f '' (⋂ i, A i) = ⋂ i, f '' A i :=
  InjOn.image_iInter_eq (s := A) (fun _ _ _ _ h ↦ hf h)

theorem emptyIntersectionTest {ι : Type*} [IsEmpty ι] (f : X → Y) (A : ι → Set X) :
    f '' (⋂ i, A i) = (⋂ i, f '' A i) ↔ Surjective f := by
  simp only [iInter_of_empty, image_univ, range_eq_univ]

/-!
Exercise. Pull back a set by a composite. Then classify what can be
inferred about injectivity and surjectivity of either factor and the
composite.

Hint. Ask which factor first sees a repeated value, and which one has
to hit the final target.

Solution. A point is accepted by the composite exactly when its first
image passes the second inverse-image test. If both maps are injective
cancel the outer and then the inner equality. If both are surjective,
lift the target through the second and then the first. Injectivity
of the composite forces injectivity of the first factor, since the
second preserves equalities. Surjectivity forces surjectivity of the
last factor, since every composite value is one of its outputs.
-/

theorem compositeTests (f : X → Y) (g : Y → Z) (C : Set Z) :
    (g ∘ f) ⁻¹' C = f ⁻¹' (g ⁻¹' C) ∧
    (Injective f → Injective g → Injective (g ∘ f)) ∧
    (Injective (g ∘ f) → Injective f) ∧
    (Surjective f → Surjective g → Surjective (g ∘ f)) ∧
    (Surjective (g ∘ f) → Surjective g) := by
  refine ⟨rfl, fun hf hg ↦ hg.comp hf, ?_, fun hf hg ↦ hg.comp hf, ?_⟩
  · intro h x y he
    exact h (congrArg g he)
  · intro h z
    obtain ⟨x, hx⟩ := h z
    exact ⟨f x, hx⟩

/-!
Example. Include a one-point set as false in the truth values and
then forget the truth value.

Proof. The composite is the identity on the one-point set. The first
map misses true. The second identifies true with false. This disproves
both remaining implications even for a bijective composite.
-/

theorem missingConverses :
    let f := fun _ : Unit ↦ false
    let g := fun _ : Bool ↦ ()
    Bijective (g ∘ f) ∧ ¬Surjective f ∧ ¬Injective g := by
  refine ⟨⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨(), Subsingleton.elim _ _⟩⟩, ?_, ?_⟩
  · intro h
    obtain ⟨x, hx⟩ := h true
    exact Bool.false_ne_true hx
  · intro h
    exact Bool.false_ne_true (h (show (fun _ : Bool ↦ ()) false = () from rfl) : false = true)

/-!
A section of f is a map s back with f ∘ s equal to the identity.
A retraction of an inclusion i is a map r back with r ∘ i equal to
the identity. A section chooses one representative in each fiber.
A retraction must undo the inclusion on its image.

Workshop. Decide when a one-sided inverse forces cancellation. Find
examples with just one kind of inverse, test uniqueness for each kind,
and settle the case where both exist.

Hint. Make a choice on a missing target value for a left inverse. For
a right inverse make a choice among several preimages.

Solution. A left inverse cancels equal outputs. A right inverse supplies
a preimage of every target. Including false as a single point has a
left inverse by forgetting the truth value but no right inverse because
true is missed. Forgetting the truth value has a right inverse but no
left inverse since the two inputs agree in value. There are two sections
choosing false or true. For two left inverses insert a truth value as
a pair of equal truth values and use either projection. They disagree
on the pair (false,true). When both kinds exist the lemma at the start
of the chapter proves bijectivity and identifies the inverses.

Scope. In the examples Unit denotes a one-point type. All positive
composition and inverse statements hold on arbitrary types.
-/

theorem inverseConsequences (f : X → Y) :
    ((∃ g, LeftInverse g f) → Injective f) ∧ ((∃ h, RightInverse h f) → Surjective f) :=
  ⟨fun ⟨_, hg⟩ ↦ hg.injective, fun ⟨_, hh⟩ ↦ hh.surjective⟩

theorem oneSidedExamples :
    let f := fun _ : Unit ↦ false
    let g := fun _ : Bool ↦ ()
    LeftInverse g f ∧ (¬ ∃ k, RightInverse k f) ∧
    RightInverse f g ∧ (¬ ∃ k, LeftInverse k g) := by
  obtain ⟨_, hns, hni⟩ := missingConverses
  exact ⟨fun _ ↦ Subsingleton.elim _ _, fun ⟨_, h⟩ ↦ hns h.surjective,
    fun _ ↦ Subsingleton.elim _ _, fun ⟨_, h⟩ ↦ hni h.injective⟩

theorem nonuniqueSections :
    ∃ f : Bool → Unit, ∃ g h : Unit → Bool, RightInverse g f ∧ RightInverse h f ∧ g ≠ h :=
  ⟨fun _ ↦ (), fun _ ↦ false, fun _ ↦ true, fun _ ↦ Subsingleton.elim _ _,
    fun _ ↦ Subsingleton.elim _ _, fun h ↦ Bool.false_ne_true (congrFun h ())⟩

theorem nonuniqueRetractions :
    ∃ f : Bool → Bool × Bool, ∃ g h : Bool × Bool → Bool,
      LeftInverse g f ∧ LeftInverse h f ∧ g ≠ h :=
  ⟨fun b ↦ (b, b), Prod.fst, Prod.snd, fun _ ↦ rfl, fun _ ↦ rfl,
    fun h ↦ Bool.false_ne_true (congrFun h (false, true))⟩

end Images

/-!
## 10. Detecting boundaries and separating points

Delete a point from an open interval. Which operation notices the
deletion? Closure fills the gap. Taking interior first leaves it in
place. The workshop will make this difference precise on the real line.

A subspace keeps the ambient opens by intersecting them with the
subspace. A closed subspace can therefore transfer closedness to the
ambient space.

Exercise. Prove that a closed subset of a closed subspace is closed
in the ambient space.

Hint. Write the relative complement as the trace of an open set.

Solution. The subset is the intersection of the subspace with the
complement of that open set. Both factors are closed. The image under
the subtype inclusion expresses the same set in ambient coordinates.
-/

section Boundaries

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem closedTransitivity {S : Set X} (hs : IsClosed S)
    {A : Set S} (ha : IsClosed A) : IsClosed ((Subtype.val : S → X) '' A) :=
  hs.isClosedEmbedding_subtypeVal.isClosedMap A ha

/-!
Exercise. Prove closedness of the product of two closed subsets.

Hint. Exclude one coordinate at a time.

Solution. A point outside the rectangle either misses the first factor
or misses the second. In the first case take the open complement of
the first factor times the entire second space. In the second case
reverse the roles. These open cylinders cover the complement exactly.
-/

theorem closedRectangle {A : Set X} {B : Set Y} (ha : IsClosed A)
    (hb : IsClosed B) : IsClosed (A ×ˢ B) :=
  ha.prod hb

/-!
Exercise. Remove a closed set from an open one, then an open set from
a closed one. Determine the type of set left in each case.

Hint. Removing a set intersects with its complement.

Solution. The first intersection has two open factors and is open.
The second intersection has two closed factors and is closed.
-/

theorem oppositeDifferences {U A : Set X} (hu : IsOpen U) (ha : IsClosed A) :
    IsOpen (U \ A) ∧ IsClosed (A \ U) :=
  ⟨hu.sdiff ha, ha.sdiff hu⟩

/-!
Theorem. Closure preserves inclusion and binary unions. For an arbitrary
union it contains the union of the closures.

Proof. The closure of a larger set is a closed superset of every smaller
one. This gives monotonicity and hence containment of the closure of
each individual member in the closure of the union. For two sets the
union of their closures is itself closed and contains both sets,
giving the reverse inclusion.
-/

theorem closureLaws {ι : Type*} (A B : Set X) (C : ι → Set X) :
    (A ⊆ B → closure A ⊆ closure B) ∧
    closure (A ∪ B) = closure A ∪ closure B ∧
    (⋃ i, closure (C i)) ⊆ closure (⋃ i, C i) :=
  ⟨fun h ↦ closure_mono h, closure_union,
    iUnion_subset fun i ↦ closure_mono (subset_iUnion C i)⟩

/-!
Example. On the real line take the family of singletons at all nonzero
reals. Zero lies in the closure of the union but in none of the separate
closures.

Proof. Their union is the complement of zero. Every neighborhood of
zero contains a small positive real, so zero lies in its closure.
Each individual singleton is closed and omits zero. This also diagnoses
a tempting quantifier error. A neighborhood may meet some member of
the family while the choice of member depends on the neighborhood.
-/

theorem missingLimit :
    let A := fun x : {x : ℝ // x ≠ 0} ↦ ({x.val} : Set ℝ)
    (0 : ℝ) ∈ closure (⋃ i, A i) ∧ (0 : ℝ) ∉ ⋃ i, closure (A i) := by
  let A := fun x : {x : ℝ // x ≠ 0} ↦ ({x.val} : Set ℝ)
  have he : (⋃ i, A i) = ({0} : Set ℝ)ᶜ := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact (mem_singleton_iff.mp hi : x = i.val) ▸ i.property
    · intro hx
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, rfl⟩
  change (0 : ℝ) ∈ closure (⋃ i, A i) ∧ (0 : ℝ) ∉ ⋃ i, closure (A i)
  constructor
  · rw [he, closure_compl_singleton]
    exact mem_univ _
  · intro h
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    change (0 : ℝ) ∈ closure ({i.val} : Set ℝ) at hi
    rw [isClosed_singleton.closure_eq] at hi
    exact i.property (mem_singleton_iff.mp hi).symm

/-!
Exercise. Show that the closure of a rectangle is the rectangle made
from the two closures.

Hint. Work with a basic neighborhood about a proposed pair.

Solution. Each coordinate neighborhood lifts to a cylinder. If every
neighborhood of the pair meets the original rectangle, these cylinders
give the respective closure tests. Conversely shrink an arbitrary open
neighborhood of the pair to a basic rectangle. The two closure conditions
supply points in the respective factors. Together they give a point of
the desired intersection.
-/

theorem rectangleClosure (A : Set X) (B : Set Y) :
    closure (A ×ˢ B) = closure A ×ˢ closure B :=
  closure_prod_eq

/-!
Theorem. A linearly ordered space with its order topology is Hausdorff.
A product of two Hausdorff spaces and any subspace of a Hausdorff space
are Hausdorff as well. The order topology is generated by the strict
upper and lower rays.

Proof. Take x smaller than y. If a third point lies strictly between
them, use the rays strictly below and above that point. Otherwise the
rays strictly below y and strictly above x are already disjoint.
For two different pairs use disjoint neighborhoods in a coordinate
where they differ, lifted to cylinders in the product. For a subspace,
intersect the ambient neighborhoods with the subspace.
-/

theorem orderSeparation (L : Type*) [TopologicalSpace L] [LinearOrder L]
    [OrderTopology L] : T2Space L := inferInstance

theorem productSeparation [T2Space X] [T2Space Y] : T2Space (X × Y) := inferInstance

theorem subspaceSeparation [T2Space X] (S : Set X) : T2Space S := inferInstance

/-!
Exercise. The diagonal is the set of pairs with equal coordinates.
Prove it is closed precisely for Hausdorff spaces.

Hint. A rectangle misses the diagonal exactly when its factors are
disjoint.

Solution. In a Hausdorff space, surround each pair of distinct points
by the product of disjoint neighborhoods. These rectangles cover the
complement of the diagonal. Conversely, if that complement is open,
fit a basic rectangle around any pair in it. The two factors separate
the two points.
-/

theorem diagonalTest : T2Space X ↔ IsClosed (diagonal X) :=
  t2_iff_isClosed_diagonal

/-!
Exercise. Characterize T₁ by demanding that for any ordered pair of
distinct points there be an open set containing the first and missing
the second.

Hint. Fix the point to be omitted and take a union.

Solution. In a T₁ space the complement of the second singleton works.
Conversely the union of the proposed open sets, as the first point
varies, equals that complement. Thus every singleton is closed.
-/

theorem singlePointTest :
    T1Space X ↔ Pairwise fun x y ↦ ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ y ∉ U :=
  t1Space_iff_exists_open

/-!
Workshop. The boundary of A consists of points in both its closure and
the closure of its complement. Split the closure into interior and
boundary, characterize clopen sets by the boundary and compute it for
open sets. Does this formula characterize openness? Does every
open set equal the interior of its closure?

Hint. A point fails to be interior exactly when every neighborhood meets
the complement. Try deleting one point of the real line.

Solution. The hint says the boundary consists of closure points left
over after removing the interior. This gives a disjoint decomposition.
If the boundary is empty, the closure equals the interior. Since A lies
between these sets it is both open and closed. Conversely a clopen set
already equals both, so its boundary is empty. For open A the interior
is A itself, leaving the closure minus A. Conversely suppose the
boundary equals the closure minus A. A point of A outside its interior
would belong to its closure and hence to its boundary. The formula
would put that point outside A, a contradiction. So A is open.

The punctured real line is open because its missing singleton is closed.
It is dense because every interval about zero also contains a positive
number. Taking closure then interior therefore restores zero.

Scope. The last counterexample depends on the absence of isolated points
on the real line. The preceding boundary formulas hold in every topology.
-/

theorem boundaryRules (A : Set X) :
    Disjoint (interior A) (frontier A) ∧
    closure A = interior A ∪ frontier A ∧
    (frontier A = ∅ ↔ IsClopen A) ∧
    (IsOpen A ↔ frontier A = closure A \ A) := by
  have hi : interior A ⊆ closure A := interior_subset.trans subset_closure
  refine ⟨Set.disjoint_left.mpr (fun _ hx h ↦ h.2 hx), ?_,
    isClopen_iff_frontier_eq_empty.symm, fun h ↦ h.frontier_eq, ?_⟩
  · ext x
    change x ∈ closure A ↔ x ∈ interior A ∨ x ∈ closure A ∧ x ∉ interior A
    exact ⟨fun h ↦ or_iff_not_imp_left.mpr (fun hn ↦ ⟨h, hn⟩),
      fun h ↦ h.elim (fun hx ↦ hi hx) And.left⟩
  · intro h
    apply interior_eq_iff_isOpen.mp
    apply Subset.antisymm interior_subset
    intro x hx
    by_contra hn
    have hh : x ∈ frontier A := ⟨subset_closure hx, hn⟩
    rw [h] at hh
    exact hh.2 hx

theorem punctureRestored :
    IsOpen ({0} : Set ℝ)ᶜ ∧ ({0} : Set ℝ)ᶜ ≠ interior (closure ({0} : Set ℝ)ᶜ) := by
  refine ⟨isClosed_singleton.isOpen_compl, ?_⟩
  rw [closure_compl_singleton, interior_univ]
  intro h
  have hz : (0 : ℝ) ∈ ({0} : Set ℝ)ᶜ := h.symm ▸ mem_univ _
  exact hz rfl

end Boundaries

/-!
## 11. Assembling continuous maps

Lemma. On the real line the open-set definition of continuity is
equivalent to the following requirement. At each x and for every
positive ε some positive δ forces the output distance below ε whenever
the input distance from x is below δ.

Proof. If inverse images of opens are open, pull back the ε-ball about
the output at x. It contains an open δ-ball about x. Conversely, for a
point of the inverse image of an open set choose an ε-ball at its image
inside the given open. The δ supplied by the test gives an open ball
inside the inverse image. This works at every point, proving openness.
-/

theorem realContinuity (f : ℝ → ℝ) :
    Continuous f ↔ ∀ x, ∀ ε > 0, ∃ δ > 0, ∀ y, |y - x| < δ → |f y - f x| < ε := by
  simp only [continuous_iff_continuousAt, Metric.continuousAt_iff, Real.dist_eq]

/-!
Theorem. Besides the closure criterion of Chapter 2, two further
conditions are equivalent to continuity. Every closed set has closed
inverse image. At each point any neighborhood of the value contains
the image of some neighborhood of the point.

Proof. The first equivalence follows by complementing before and
after inverse image. For the second, take the inverse image of a
neighborhood under a continuous map. It contains the inverse image
of an open neighborhood, hence is a neighborhood. Conversely the
proposed neighborhood lies inside the inverse image. Applying this
at every point of the inverse image of an open set proves it open.
-/

section Assembly

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem closedPreimages (f : X → Y) :
    Continuous f ↔ ∀ B, IsClosed B → IsClosed (f ⁻¹' B) :=
  continuous_iff_isClosed

theorem neighborhoodImages (f : X → Y) :
    Continuous f ↔ ∀ x, ∀ V ∈ 𝓝 (f x), ∃ U ∈ 𝓝 x, f '' U ⊆ V := by
  rw [continuous_iff_continuousAt]
  constructor
  · intro h x V hV
    exact ⟨f ⁻¹' V, (h x).preimage_mem_nhds hV, image_preimage_subset f V⟩
  · intro h x
    apply tendsto_def.mpr
    intro V hV
    obtain ⟨U, hU, hUV⟩ := h x V hV
    exact mem_of_superset hU (fun y hy ↦ hUV ⟨y, hy, rfl⟩)

/-!
Example. A homeomorphism is a continuous map with a continuous two-sided
inverse. On the real line the affine map x ↦ 3x + 1 is a homeomorphism.

Proof. Put g(y) = (y − 1)/3. Then g(3x + 1) = (3x + 1 − 1)/3 = x
and 3g(y) + 1 = y − 1 + 1 = y. For an error ε choose δ = ε/3
in the forward direction, since the output difference is three times
the input difference in absolute value. In the reverse direction the
difference is divided by three, so δ = 3ε works.
-/

theorem affineHomeomorphism :
    let f := fun x : ℝ ↦ 3 * x + 1
    let g := fun y : ℝ ↦ (y - 1) / 3
    Continuous f ∧ Continuous g ∧ LeftInverse g f ∧ RightInverse g f := by
  refine ⟨(continuous_const.mul continuous_id).add continuous_const,
    (continuous_id.sub continuous_const).div_const _, ?_, ?_⟩
  · intro x
    change (3 * x + 1 - 1) / 3 = x
    ring
  · intro y
    change 3 * ((y - 1) / 3) + 1 = y
    ring

/-!
Theorem. Constant maps, inclusions of subspaces and composites of
continuous maps are continuous. One may restrict the domain or view
the same output as an element of a subspace containing all values.
Conversely one may enlarge that target back to the ambient space.

Proof. A constant pulls back opens to the empty or whole space. An
inclusion pulls them back to their traces, open by definition. For
composition pull back first through the outer and then through the
inner map. Domain restriction and target enlargement are compositions
with inclusions. For target restriction, lift an open set of the smaller
target to an ambient open set. Its inverse image is unchanged because
all values already belong to the smaller target.
-/

theorem constantMap (y : Y) : Continuous (fun _ : X ↦ y) :=
  continuous_const

theorem includeSubspace (A : Set X) : Continuous (Subtype.val : A → X) :=
  continuous_subtype_val

theorem composeMaps {f : X → Y} {g : Y → Z} (hf : Continuous f) (hg : Continuous g) :
    Continuous (g ∘ f) :=
  hg.comp hf

theorem restrictInput {f : X → Y} (hf : Continuous f) (A : Set X) :
    Continuous (fun x : A ↦ f x) :=
  composeMaps (includeSubspace A) hf

theorem changeTarget {S : Set Y} (f : X → S) :
    Continuous f ↔ Continuous (fun x ↦ (f x : Y)) :=
  IsInducing.subtypeVal.continuous_iff

/-!
Lemma. Continuity on every member of an open cover gives continuity
on the entire space.

Proof. Intersect the inverse image of an open set with each cover
member. Each intersection is relatively open there. Since the member
itself is open the intersection is open in the entire domain. Their
union is the desired inverse image.
-/

theorem openPasting {ι : Type*} {f : X → Y} (U : ι → Set X)
    (ho : ∀ i, IsOpen (U i)) (hc : ⋃ i, U i = univ)
    (hf : ∀ i, ContinuousOn f (U i)) : Continuous f := by
  refine continuous_of_cover_nhds ?_ hf
  intro x
  obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.mp hc x
  exact ⟨i, (ho i).mem_nhds hi⟩

/-!
Theorem. A map into a binary product is continuous exactly when its
two components are continuous.

Proof. Projecting the map onto either coordinate preserves continuity.
In reverse the inverse image of a basic rectangle is the intersection
of the two corresponding inverse images, which is open. Unions handle
all other opens.
-/

theorem twoCoordinates (f : X → Y) (g : X → Z) :
    Continuous (fun x ↦ (f x, g x)) ↔ Continuous f ∧ Continuous g :=
  ⟨fun h ↦ ⟨continuous_fst.comp h, continuous_snd.comp h⟩,
    fun ⟨hf, hg⟩ ↦ hf.prodMk hg⟩

/-!
Exercise. An embedding is a map giving a homeomorphism onto its image
with the subspace topology. Prove that inserting a fixed coordinate
on either side gives an embedding.

Hint. Project away the inserted coordinate.

Solution. Both insertions are continuous by the coordinate criterion,
using an identity and a constant. Projection is continuous and gives
a left inverse. Hence insertion is injective and restricting the
projection to the image supplies its continuous inverse.
-/

theorem coordinateSlices (x : X) (y : Y) :
    IsEmbedding (fun a : X ↦ (a, y)) ∧ IsEmbedding (fun b : Y ↦ (x, b)) :=
  ⟨isEmbedding_prodMkLeft y, isEmbedding_prodMkRight x⟩

/-!
Exercise. Given two continuous maps into a linearly ordered space
with the order topology, prove that the set where the first value
is at most the second is closed and the pointwise minimum is continuous.

Hint. First separate any two values in strictly decreasing order.
Then paste along the equality set.

Solution. For a strict inequality take disjoint ordered rays around
the values as in Chapter 10. Throughout the intersection of their
inverse images the same strict inequality persists. This proves that
the complement of the weak comparison is open. The two weak comparison
sets, in opposite orders, are therefore closed and cover the space.
On each the minimum is the corresponding smaller function. The two
choices agree on the overlap, so closed pasting applies.
-/

theorem orderedMinimum {L : Type*} [LinearOrder L] [TopologicalSpace L] [OrderTopology L]
    {f g : X → L} (hf : Continuous f) (hg : Continuous g) :
    IsClosed {x | f x ≤ g x} ∧ Continuous (fun x ↦ min (f x) (g x)) :=
  ⟨isClosed_le hf hg, hf.min hg⟩

/-!
Exercise. Show that applying a continuous map to each factor of a
product gives a continuous map of products.

Hint. Compose each map with its input projection.

Solution. Each resulting component is a composite of two continuous
maps. Pairing these composites gives exactly the desired map, so the
two-coordinate criterion applies.
-/

theorem mapBothFactors {W : Type*} [TopologicalSpace W] {f : X → Y} {g : Z → W}
    (hf : Continuous f) (hg : Continuous g) : Continuous (Prod.map f g) :=
  hf.prodMap hg

/-!
Exercise. Prove that a continuous function of two variables is
continuous in either variable when the other is held fixed.

Hint. Insert a fixed coordinate before applying the function.

Solution. The two insertions are continuous as shown above. Composing
the joint function with each one gives the respective partial function.
-/

theorem separateVariables {F : X × Y → Z} (hf : Continuous F) :
    (∀ y, Continuous (fun x ↦ F (x, y))) ∧ (∀ x, Continuous (fun y ↦ F (x, y))) :=
  ⟨fun y ↦ hf.comp (.prodMk_left y), fun x ↦ hf.comp (.prodMk_right x)⟩

end Assembly

/-!
Workshop. On the plane divide xy by x² + y² off the origin and use
zero at the origin. Prove continuity on every horizontal and vertical
line, compute the diagonal restriction and decide joint continuity.

Hint. At a nonzero fixed coordinate the denominator stays positive.
At a zero fixed coordinate the numerator vanishes.

Solution. Each slice with a nonzero fixed coordinate is a quotient of
continuous polynomials with positive denominator. All remaining slices
are constant zero. Along the diagonal the value is one half away from
zero and zero at zero. Were the function continuous, the diagonal
restriction would also be continuous. The inverse image of the closed
singleton containing one half would be closed. This is the punctured
real line, whose closure also contains zero. The contradiction proves
failure of joint continuity.

Scope. In Lean division of zero by zero gives zero. This convention
implements exactly the assigned value at the origin in this formula.
-/

noncomputable def crossRatioField (p : ℝ × ℝ) : ℝ :=
  p.1 * p.2 / (p.1 ^ 2 + p.2 ^ 2)

theorem sliceContinuity :
    (∀ y, Continuous (fun x ↦ crossRatioField (x, y))) ∧
    (∀ x, Continuous (fun y ↦ crossRatioField (x, y))) := by
  constructor
  · intro y
    by_cases h : y = 0
    · simp [crossRatioField, h, continuous_const]
    · exact (continuous_id.mul continuous_const).div
        ((continuous_id.pow 2).add continuous_const) (fun x ↦
          (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero h)).ne')
  · intro x
    by_cases h : x = 0
    · simp [crossRatioField, h, continuous_const]
    · exact (continuous_const.mul continuous_id).div
        (continuous_const.add (continuous_id.pow 2)) (fun y ↦
          (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg y)).ne')

theorem diagonalValues (x : ℝ) :
    crossRatioField (x, x) = if x = 0 then 0 else 1 / 2 := by
  by_cases hx : x = 0
  · simp [hx, crossRatioField]
  · rw [ite_eq_right hx]
    change x * x / (x ^ 2 + x ^ 2) = 1 / 2
    rw [div_eq_iff (add_pos (sq_pos_of_ne_zero hx) (sq_pos_of_ne_zero hx)).ne']
    ring

theorem jointFailure : ¬ Continuous crossRatioField := by
  intro h
  have hc : Continuous (fun x : ℝ ↦ crossRatioField (x, x)) :=
    h.comp (continuous_id.prodMk continuous_id)
  have he : (fun x : ℝ ↦ crossRatioField (x, x)) ⁻¹' {1 / 2} = ({0} : Set ℝ)ᶜ := by
    ext x
    by_cases hx : x = 0 <;> norm_num [diagonalValues, hx]
  have hclosed := (show IsClosed ({1 / 2} : Set ℝ) from isClosed_singleton).preimage hc
  rw [he] at hclosed
  have hz : (0 : ℝ) ∈ closure ({0} : Set ℝ)ᶜ := by
    rw [closure_compl_singleton]
    exact mem_univ _
  rw [hclosed.closure_eq] at hz
  exact hz rfl

/-!
## 12. Recognizing separations

A separation divides a space into two nonempty open pieces with no
overlap. For a subset S the two pieces must be open relative to S.
We call S preconnected if there is no separation. As in Chapter 3 we
use connected for the nonempty case. A clopen set is both closed and
open.

Theorem. A space is preconnected exactly when its only clopen sets
are the empty set and the whole space.

Proof. Each member of a separation is the complement of an open set,
so it is clopen. Conversely, pair a proper nonempty clopen set with
its complement. Both pieces are open, both are inhabited, and every
point belongs to exactly one.
-/

section Separations

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem noClopenCut :
    PreconnectedSpace X ↔ ∀ U : Set X, IsClopen U → U = ∅ ∨ U = univ :=
  preconnectedSpace_iff_clopen

/-!
Lemma. Suppose disjoint open sets U and V cover a preconnected set S.
Then S lies wholly on one side.

Proof. If both sides meet S, their traces give a separation. If the
trace of U is empty, the cover forces S into V. The other case is
symmetric. This argument also applies when S is empty.
-/

theorem chooseSide {U V S : Set X} (hu : IsOpen U) (hv : IsOpen V)
    (hd : Disjoint U V) (hc : S ⊆ U ∪ V) (hs : IsPreconnected S) :
    S ⊆ U ∨ S ⊆ V :=
  hs.subset_or_subset hu hv hd hc

/-!
Example. Any inhabited indiscrete space is connected, in particular
one with two points. The empty set and the whole space already
exhaust its open sets, so there is no possible cut.
-/

theorem indiscreteIsConnected [Nonempty X] [IndiscreteTopology X] : ConnectedSpace X :=
  ConnectedSpace.mk (toPreconnectedSpace :=
    noClopenCut.mpr (fun U h ↦ (IndiscreteTopology.isOpen_iff U).mp h.isOpen)) inferInstance

/-!
Example. Remove zero from the real interval from −1 to 1, keeping
the two endpoints. The negative and positive rays separate the
remaining set. On the full interval there is no separation, even
if we assign zero to the left piece.

Proof. The two open rays are disjoint, cover the punctured interval,
and respectively contain −1 and 1. For the unpunctured interval
the least upper bound property rules out a cut. In detail, suppose
a left point and a right point belong to opposite open pieces.
The supremum of the first piece between them belongs to the closed
interval. It cannot be in the second open piece since points of the
first approach it. It cannot be in the first open piece since that
would give points of the first piece further to the right.
-/

theorem splitInterval : ¬ IsPreconnected (Ico (-1 : ℝ) 0 ∪ Ioc 0 1) := by
  intro h
  have hc : Ico (-1 : ℝ) 0 ∪ Ioc 0 1 ⊆ Iio 0 ∪ Ioi 0 := by
    rintro x (hx | hx)
    · exact Or.inl hx.2
    · exact Or.inr hx.1
  have hd : Disjoint (Iio (0 : ℝ)) (Ioi 0) :=
    Set.disjoint_left.mpr fun x hl hr ↦ (lt_asymm (show x < 0 from hl) hr)
  rcases chooseSide isOpen_Iio isOpen_Ioi hd hc h with hn | hp
  · have : (1 : ℝ) ∈ Iio 0 := hn (Or.inr ⟨zero_lt_one, le_rfl⟩)
    norm_num at this
  · have : (-1 : ℝ) ∈ Ioi 0 := hp (Or.inl ⟨le_rfl, by norm_num⟩)
    norm_num at this

theorem wholeInterval : IsConnected (Icc (-1 : ℝ) 1) :=
  isConnected_Icc (by norm_num)

/-!
Example. Every connected subset of the rationals is a singleton,
and the rationals themselves fail to be preconnected.

Proof. Between distinct rationals lies an irrational number. The
open rays on either side cut the proposed connected subset into
two nonempty parts, and none of its points lies at the cut.
Applying the result to all rationals would identify zero with one.
-/

theorem rationalPieces {S : Set ℚ} (hs : IsConnected S) : ∃ q, S = {q} := by
  obtain ⟨q, hq⟩ := hs.nonempty
  exact ⟨q, Set.Subset.antisymm (fun _ hx ↦ hs.isPreconnected.subsingleton hx hq)
    (singleton_subset_iff.mpr hq)⟩

theorem rationalCut : ¬ PreconnectedSpace ℚ := by
  intro h
  exact zero_ne_one (h.isPreconnected_univ.subsingleton (mem_univ (0 : ℚ)) (mem_univ 1))

/-!
Example. Consider the horizontal axis together with the positive
branch of the graph y = 1/x. Although the vertical distance between
the curves becomes arbitrarily small, the union is disconnected.

Proof. The continuous function sending a pair to the product of its
coordinates takes value zero on the axis and one on the graph.
The points (0,0) and (1,1) realize these values. Pull back the open
rays below and above one half. These two opens are disjoint, cover
the union and both meet it. This directly separates the union.
The formal proof packages this same cut as an intermediate value
test, developed in Chapter 14.
-/

theorem axisAndGraph : ¬ IsPreconnected
    {p : ℝ × ℝ | p.2 = 0 ∨ (0 < p.1 ∧ p.2 = 1 / p.1)} := by
  intro h
  obtain ⟨p, hp, he⟩ := h.intermediate_value
    (a := (0, 0)) (b := (1, 1)) (Or.inl rfl) (Or.inr ⟨zero_lt_one, by norm_num⟩)
    (continuous_fst.mul continuous_snd).continuousOn (show (1 : ℝ) / 2 ∈ Icc (0 * 0) (1 * 1)
      by norm_num)
  change p.1 * p.2 = 1 / 2 at he
  rcases hp with hz | ⟨hp, hy⟩
  · rw [hz] at he
    norm_num at he
  · rw [hy, one_div, mul_inv_cancel₀ hp.ne'] at he
    norm_num at he

/-!
Exercise. Compare preconnectedness for two topologies on the same
set when every open set for the first is open for the second.

Hint. Ask where a separation of the first could disappear.

Solution. A separation remains one when more sets are declared open.
Thus preconnectedness descends from the finer topology to the coarser
one. The reverse implication fails already on two points. The
indiscrete topology admits no cut and the discrete topology isolates
each point.
-/

theorem coarsenConnectedness {Z : Type*} (coarse fine : TopologicalSpace Z)
    (h : ∀ U, @IsOpen Z coarse U → @IsOpen Z fine U)
    (hc : @PreconnectedSpace Z fine) : @PreconnectedSpace Z coarse := by
  refine @PreconnectedSpace.mk Z coarse ?_
  intro U V hu hv
  exact hc.isPreconnected_univ U V (h U hu) (h V hv)

theorem twoPointChange :
    @PreconnectedSpace Bool ⊤ ∧ ¬ @PreconnectedSpace Bool ⊥ := by
  constructor
  · let _ : TopologicalSpace Bool := ⊤
    exact (indiscreteIsConnected (X := Bool)).toPreconnectedSpace
  · let _ : TopologicalSpace Bool := ⊥
    intro h
    have hc : IsClopen ({true} : Set Bool) :=
      ⟨isClosed_discrete _, isOpen_discrete _⟩
    rcases (noClopenCut.mp h _ hc) with h₀ | h₁
    · exact Set.singleton_nonempty true |>.ne_empty h₀
    · have : false ∈ ({true} : Set Bool) := h₁.symm ▸ mem_univ false
      simp at this

/-!
Exercise. A sequence of connected sets has each term meeting its
successor. Prove that the union is connected.

Hint. Start with the side containing the zeroth term.

Solution. Every term lies entirely on one side of a proposed
separation. An intersection point forces consecutive terms to use
the same side. Induction puts them all there, leaving the other
piece empty. The first term witnesses nonemptiness.
-/

theorem connectedChain (A : ℕ → Set X) (ha : ∀ n, IsConnected (A n))
    (h : ∀ n, (A n ∩ A (n + 1)).Nonempty) : IsConnected (⋃ n, A n) :=
  IsConnected.iUnion_of_chain ha h

/-!
Exercise. Adjoin to a connected set B a family of connected sets,
each meeting B. Show that the resulting union is connected.

Hint. Work with the enlarged pieces B ∪ Aᵢ.

Solution. Each enlarged piece is connected because the two original
pieces share a point. Every point of B belongs to every enlarged
piece, so the common point criterion applies. If the index type is
empty we are left with B alone.
-/

theorem connectedWithBase {ι : Type*} (A : ι → Set X) {B : Set X}
    (hb : IsConnected B) (ha : ∀ i, IsConnected (A i))
    (h : ∀ i, (B ∩ A i).Nonempty) : IsConnected (B ∪ ⋃ i, A i) := by
  cases isEmpty_or_nonempty ι with
  | inl he => simp [hb]
  | inr hn =>
    obtain ⟨b, hbb⟩ := hb.nonempty
    rw [union_iUnion]
    exact connectedStar (x := b) (fun _ ↦ Or.inl hbb) fun i ↦ hb.union (h i) (ha i)

/-!
Exercise. Prove connectedness of any infinite space in which each
nonempty open set has finite complement. This includes the cofinite
topology, where every set with finite complement is open.

Hint. Two finite complements cannot cover the whole infinite set.

Solution. If a clopen set and its complement are both nonempty,
both are open. Apply the cofinite condition to each to see that
both are finite. Their union would make the whole space finite.
Thus the clopen test applies, and infinitude supplies a point.
-/

theorem cofiniteConnected [Infinite X]
    (h : ∀ U : Set X, IsOpen U → U.Nonempty → Uᶜ.Finite) : ConnectedSpace X := by
  refine ConnectedSpace.mk (toPreconnectedSpace := noClopenCut.mpr ?_) inferInstance
  intro U hu
  rcases U.eq_empty_or_nonempty with h₀ | h₀
  · exact Or.inl h₀
  rcases Uᶜ.eq_empty_or_nonempty with h₁ | h₁
  · exact Or.inr (compl_empty_iff.mp h₁)
  have hc := h U hu.isOpen h₀
  have hf : U.Finite := by simpa using h Uᶜ hu.isClosed.isOpen_compl h₁
  exact False.elim (Set.infinite_univ (by simpa using hf.union hc))

/-!
Exercise. A space is totally disconnected if every preconnected
subset has at most one point. Prove this for discrete spaces and
decide the converse.

Hint. In a discrete space the singleton of any chosen point is
clopen. Compare the rational example.

Solution. A preconnected subset containing x cannot meet the
complement of the clopen singleton of x. Conversely the rationals
are totally disconnected, but no rational singleton is open.
Indeed, a singleton is compact, and every compact rational subset
has empty interior. Its real image is closed and cannot contain
a rational interval whose real closure contains irrational points.
-/

theorem discretePieces [DiscreteTopology X] {S : Set X} (hs : IsPreconnected S) :
    S.Subsingleton :=
  hs.subsingleton

theorem rationalConverse : TotallyDisconnectedSpace ℚ ∧
    ∀ q : ℚ, connectedComponent q = {q} ∧ ¬ IsOpen (connectedComponent q) := by
  refine ⟨inferInstance, fun q ↦ ?_⟩
  rw [connectedComponent_eq_singleton]
  refine ⟨rfl, fun h ↦ (Set.singleton_nonempty q).ne_empty ?_⟩
  exact h.interior_eq.symm.trans (Rat.interior_compact_eq_empty isCompact_singleton)

/-!
Workshop. Let a connected set C meet both A and its complement.
Must it meet the frontier of A?

Hint. Describe the complement of the frontier by two open sets.

Solution. A point outside the frontier lies in the interior of A
or of its complement. Those interiors are disjoint. If C missed
the frontier, it would therefore lie in one of them. Either choice
contradicts one of our two witnesses.

Scope. These criteria concern arbitrary topological spaces. The
real examples use order completeness and the rational examples
use the usual subspace topology.
-/

theorem crossFrontier {C A : Set X} (hc : IsConnected C) (ha : (C ∩ A).Nonempty)
    (hb : (C ∩ Aᶜ).Nonempty) : (C ∩ frontier A).Nonempty := by
  by_contra hn
  have hu : C ⊆ interior A ∪ interior Aᶜ := by
    rw [← compl_frontier_eq_union_interior]
    exact fun x hx hx' ↦ hn ⟨x, hx, hx'⟩
  have hd : Disjoint (interior A) (interior Aᶜ) :=
    Set.disjoint_left.mpr fun _ hx hy ↦ interior_subset hy (interior_subset hx)
  rcases chooseSide isOpen_interior isOpen_interior hd hu hc.isPreconnected with hl | hr
  · obtain ⟨x, hx, hxc⟩ := hb
    exact hxc (interior_subset (hl hx))
  · obtain ⟨x, hx, hxa⟩ := ha
    exact interior_subset (hr hx) hxa

end Separations

/-!
## 13. Products, fibers and components

We now combine the separation test with the common point, closure
and continuous image theorems from Chapter 3. Read the product
construction first if you want to understand the role of a basic
neighborhood in an infinite product.

Theorem. A product of two connected spaces is connected. Iterating
this fact gives any finite product.

Proof. Fix a horizontal copy of the first factor. Each vertical
copy of the second factor meets that copy at exactly one point.
The connected union with a base from Chapter 12 therefore gives
the entire product. Nonemptiness follows by pairing any two points.
-/

section Frames

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem binaryConnectedProduct [ConnectedSpace X] [ConnectedSpace Y] :
    ConnectedSpace (X × Y) := by
  apply connectedSpace_iff_univ.mpr
  simpa using (isConnected_univ (α := X)).prod (isConnected_univ (α := Y))

/-!
Exercise. Delete the rectangle A × B from a product of connected
spaces, where both A and B omit at least one point. Prove that the
remainder is connected without imposing any conditions on the
boundaries of A and B.

Hint. Choose a safe column x₀ and a safe row y₀. Join each surviving
point to their intersection using a pair of whole coordinate slices.

Solution. If the first coordinate x lies outside A, take the column
at x and the row at y₀. Otherwise the second coordinate y must lie
outside B, so take the row at y and the column at x₀. In either
case both slices survive the deletion. Their union is connected
because they meet. Each such union contains the chosen base point,
so another common point argument finishes the proof.
-/

theorem removeRectangle [ConnectedSpace X] [ConnectedSpace Y]
    {A : Set X} {B : Set Y} {a : X} {b : Y} (ha : a ∉ A) (hb : b ∉ B) :
    IsConnected (A ×ˢ B)ᶜ := by
  have column (x : X) : IsConnected ({x} ×ˢ (univ : Set Y)) :=
    isConnected_singleton.prod isConnected_univ
  have row (y : Y) : IsConnected ((univ : Set X) ×ˢ {y}) :=
    isConnected_univ.prod isConnected_singleton
  refine ⟨⟨(a, b), fun h ↦ ha h.1⟩, isPreconnected_of_forall (a, b) ?_⟩
  rintro ⟨x, y⟩ hxy
  by_cases hx : x ∈ A
  · have hy : y ∉ B := fun h ↦ hxy ⟨hx, h⟩
    have hc := IsConnected.union (s := {a} ×ˢ (univ : Set Y))
      (t := (univ : Set X) ×ˢ {y}) ⟨(a, y), ⟨rfl, trivial⟩, ⟨trivial, rfl⟩⟩ (column a) (row y)
    refine ⟨_, ?_, Or.inl ⟨rfl, trivial⟩, Or.inr ⟨trivial, rfl⟩, hc.isPreconnected⟩
    rintro ⟨s,t⟩ (⟨rfl, _⟩ | ⟨_, rfl⟩) hs
    · exact ha hs.1
    · exact hy hs.2
  · have hc := IsConnected.union (s := {x} ×ˢ (univ : Set Y))
      (t := (univ : Set X) ×ˢ {b}) ⟨(x, b), ⟨rfl, trivial⟩, ⟨trivial, rfl⟩⟩ (column x) (row b)
    refine ⟨_, ?_, Or.inr ⟨trivial, rfl⟩, Or.inl ⟨rfl, trivial⟩, hc.isPreconnected⟩
    rintro ⟨s,t⟩ (⟨rfl, _⟩ | ⟨_, rfl⟩) hs
    · exact hx hs.1
    · exact hb hs.2

/-!
Definition. A quotient map q from X onto Y is a surjection for which
a subset of Y is open exactly when its preimage is open. Complements
give the same test for closed sets. The fiber over y is the set of all
points sent to y. A saturated set contains every fiber it meets.

Exercise. Show that if all fibers of a map are preconnected then every
clopen subset of the source is saturated. If the map is also a quotient
map and its target is preconnected, prove the source is preconnected.

Hint. A fiber must lie entirely inside or entirely outside any
clopen set. Express this as a preimage equality.

Solution. If one point of a fiber belongs to U, a clopen subset of
the source, the whole fiber belongs to U by the separation test.
Hence pulling back the image of U gives precisely U. This first step
needs no topology on the target. For the second step the quotient
topology detects openness and closedness by preimages, so the image
is clopen. It is empty or the whole target. Its preimage then has
the same alternative. If the target is inhabited, surjectivity
also makes the source inhabited.
-/

omit [TopologicalSpace Y] in
theorem clopenSaturation {q : X → Y} {U : Set X} (hu : IsClopen U)
    (hf : ∀ y, IsPreconnected (q ⁻¹' {y})) : q ⁻¹' (q '' U) = U := by
  apply Subset.antisymm _ (subset_preimage_image q U)
  rintro x ⟨z, hz, he⟩
  exact (hf (q x)).subset_isClopen hu ⟨z, he, hz⟩ rfl

theorem connectedQuotientSource [PreconnectedSpace Y] {q : X → Y}
    (hq : IsQuotientMap q) (hf : ∀ y, IsPreconnected (q ⁻¹' {y})) : PreconnectedSpace X := by
  apply noClopenCut.mpr
  intro U hu
  have hsat := clopenSaturation hu hf
  have hi : IsClopen (q '' U) := by
    constructor
    · rw [← hq.isCoinducing.isClosed_preimage, hsat]
      exact hu.isClosed
    · rw [← hq.isCoinducing.isOpen_preimage, hsat]
      exact hu.isOpen
  rw [← hsat]
  rcases isClopen_iff.mp hi with he | he <;> simp [he]

end Frames

/-!
Workshop. Let each coordinate space be connected and fix a point a
in the product. For a finite set K of indices, allow the coordinates
in K to vary freely, fixing all others at a. Show that each such
face is connected, their union is connected and its closure fills
the product. Deduce connectedness of the product.

Hint. Finite changes suffice to reach an arbitrary basic neighborhood
of any target point.

Solution. Induct on the finite set of free indices. With none free
the only point is a. To free one more coordinate i, take the product
of the previous face with the whole space at i. Send a pair (x,t)
to x with its ith coordinate replaced by t. Each coordinate of this
map is continuous, being a projection. Its image is contained in the
larger face since no other coordinate changes. Conversely reset the
ith coordinate of a point in the larger face to the base value a(i).
This gives a point in the smaller face. Restoring the saved value
recovers the original point. The image is therefore the entire larger
face. Binary products and continuous images preserve connectedness,
so the induction closes without assuming an infinite product theorem.

Every finite face contains a, which proves the union assertion.
Given a neighborhood of x, agree with x on a finite set of tested
coordinates and with a elsewhere. This witnesses that x belongs
to the closure of the union. Taking a closure preserves connectedness.
An arbitrary product of inhabited spaces has a base point by choice.
-/

section FiniteChanges

variable {ι : Type*} {Z : ι → Type*} [∀ i, TopologicalSpace (Z i)]

open Classical in
noncomputable def faceAt (a : ∀ i, Z i) (K : Finset ι) : Set (∀ i, Z i) :=
  Set.pi univ (fun i ↦ if i ∈ K then univ else {a i})

theorem connectedFace [∀ i, ConnectedSpace (Z i)] (a : ∀ i, Z i) (K : Finset ι) :
    IsConnected (faceAt a K) := by
  classical
  induction K using Finset.induction_on with
  | empty =>
    have he : faceAt a ∅ = {a} := by
      ext x
      simp [faceAt, funext_iff]
    rw [he]
    exact isConnected_singleton
  | insert i K _ ih =>
    let F : (∀ j, Z j) × Z i → (∀ j, Z j) := fun p ↦ update p.1 i p.2
    have hc : Continuous F := continuous_fst.update i continuous_snd
    have he : F '' (faceAt a K ×ˢ univ) = faceAt a (insert i K) := by
      ext x
      constructor
      · rintro ⟨⟨y, t⟩, ⟨hy, _⟩, rfl⟩ j _
        by_cases hj : j ∈ insert i K
        · simp [hj]
        · obtain ⟨hne, hn⟩ := not_or.mp (mt Finset.mem_insert.mpr hj)
          simpa [F, hj, hne, hn] using hy j trivial
      · intro hx
        refine ⟨⟨update x i (a i), x i⟩, ⟨?_, trivial⟩, ?_⟩
        · intro j _
          by_cases h : j = i
          · subst j
            simp
          · simpa [h] using hx j trivial
        · simp [F]
    rw [← he]
    exact (ih.prod (isConnected_univ (α := Z i))).image F hc.continuousOn

theorem connectedChanges [∀ i, ConnectedSpace (Z i)] (a : ∀ i, Z i) :
    IsConnected (⋃ K : Finset ι, faceAt a K) := by
  classical
  apply connectedStar (x := a) _ (connectedFace a)
  intro K i _
  by_cases h : i ∈ K <;> simp [h]

theorem denseChanges (a : ∀ i, Z i) :
    closure (⋃ K : Finset ι, faceAt a K) = univ := by
  classical
  apply eq_univ_of_forall
  intro x
  rw [mem_closure_iff]
  intro U ho hx
  obtain ⟨K, hK⟩ := exists_finset_piecewise_mem_of_mem_nhds (ho.mem_nhds hx) a
  refine ⟨_, hK, mem_iUnion.mpr ⟨K, ?_⟩⟩
  intro i _
  by_cases h : i ∈ K <;> simp [h, Finset.piecewise]

theorem allConnectedProducts [∀ i, ConnectedSpace (Z i)] :
    ConnectedSpace (∀ i, Z i) := by
  let a : ∀ i, Z i := fun i ↦ Classical.choice inferInstance
  apply connectedSpace_iff_univ.mpr
  rw [← denseChanges a]
  exact (connectedChanges a).closure

end FiniteChanges

/-!
Example. Real sequences are connected in the product topology.
Taking zero as the base sequence, sequences with only finitely
many nonzero entries form a connected dense subset. In particular
there is no requirement that a sequence in the full product be
bounded.

Scope. These faces use the product topology. An open neighborhood
in the box topology may constrain every coordinate simultaneously.
For example requiring every coordinate to lie between one half and
three halves gives a box neighborhood of the constant one sequence.
It misses every sequence supported on finitely many indices, since
at least one coordinate of such a sequence is zero.
-/

theorem sequenceProduct :
    let S := ⋃ K : Finset ℕ, faceAt (fun _ : ℕ ↦ (0 : ℝ)) K
    IsConnected S ∧ closure S = univ ∧ ConnectedSpace (ℕ → ℝ) :=
  ⟨connectedChanges _, denseChanges _, allConnectedProducts⟩

/-!
## 14. Intermediate values and paths

An ordered subset is order convex if, along with any two points, it
contains every point between them. A linear continuum is a nontrivial
densely ordered set with least upper bounds for every nonempty
bounded above subset.

Theorem. In a linear continuum with the order topology, preconnected
sets are exactly the order convex sets. This includes the whole
line, intervals of every endpoint type and rays. In particular
the real line is connected. The equivalence still holds in the
degenerate one-point order, where every subset satisfies both tests.

Proof. A missing intermediate point gives two disjoint open rays
which separate the set. Conversely, if two points lie on opposite
sides of a separation of an order convex set, the entire closed
interval between them is in the set. Consider the supremum of the
points on the left side in this interval. If it lies on the right
side, an open interval about it misses the left side, giving a
smaller upper bound. If it lies on the left side, it is strictly
below the right endpoint, and density and openness supply a larger
point on the left side. Both alternatives fail.
-/

theorem orderConvexTest {L : Type*} [ConditionallyCompleteLinearOrder L]
    [TopologicalSpace L] [OrderTopology L] [DenselyOrdered L] (S : Set L) :
    IsPreconnected S ↔ S.OrdConnected :=
  isPreconnected_iff_ordConnected

theorem realIntervals : ConnectedSpace ℝ ∧
    ∀ S : Set ℝ, S.OrdConnected → IsPreconnected S :=
  ⟨inferInstance, fun S ↦ (orderConvexTest S).mpr⟩

/-!
Theorem. Let f be continuous on a preconnected set S with values
in a linearly ordered space carrying its order topology. Every
value between f(a) and f(b), for a and b in S, is attained on S.

Proof. A missed intermediate value would put f(a) and f(b) on
opposite sides of two disjoint open rays covering the image.
The image is preconnected by continuity, so this is impossible.
An endpoint value already has its witness. The formal interval Icc
runs from the lower to the upper value. If f(b) is smaller than f(a),
apply the statement with b first and a second.
-/

theorem betweenValues {X L : Type*} [TopologicalSpace X] [LinearOrder L]
    [TopologicalSpace L] [OrderTopology L] {S : Set X} {a b : X} {f : X → L}
    (hs : IsPreconnected S) (ha : a ∈ S) (hb : b ∈ S) (hf : ContinuousOn f S) :
    Icc (f a) (f b) ⊆ f '' S :=
  hs.intermediate_value ha hb hf

/-!
Exercise. Prove a continuous self-map of the closed unit interval
has a fixed point. Decide what happens on the interval with the
right endpoint removed and on the open interval.

Hint. Compare the function with the identity at the endpoints.
For the other domains try moving halfway toward the missing endpoint.

Solution. At zero the function is at least the identity. At one
it is at most the identity. The continuous difference must vanish
somewhere between them. On either smaller domain, the average of
x and one is strictly between x and one. It stays in the domain
and never fixes x.
-/

theorem intervalFixedPoint {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hm : MapsTo f (Icc 0 1) (Icc 0 1)) : ∃ x ∈ Icc (0 : ℝ) 1, f x = x :=
  isPreconnected_Icc.intermediate_value₂
    (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one) hf continuousOn_id
    (hm (right_mem_Icc.mpr zero_le_one)).2 (hm (left_mem_Icc.mpr zero_le_one)).1

theorem moveTowardOne :
    ∃ f : ℝ → ℝ, Continuous f ∧ MapsTo f (Ico 0 1) (Ico 0 1) ∧
      MapsTo f (Ioo 0 1) (Ioo 0 1) ∧ ∀ x < 1, f x ≠ x := by
  refine ⟨fun x ↦ (x + 1) / 2, (continuous_id.add continuous_const).div_const _, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro x hx he
    linarith

/-!
A path from a to b is a continuous map from the closed unit
interval taking zero to a and one to b. A set is path connected
if it is inhabited and any two points in it are joined by a path
remaining in the set.

Theorem. Every path connected set is connected.

Proof. If a separation existed, join points on opposite sides by
a path. Its image is connected, being a continuous image of an
interval, and meets both pieces. This contradicts the separation.
-/

theorem pathsGiveConnectedness {X : Type*} [TopologicalSpace X] {S : Set X}
    (hs : IsPathConnected S) : IsConnected S :=
  hs.isConnected

/-!
Example. In a real normed vector space, open balls of positive
radius and closed balls of nonnegative radius are path connected.

Proof. For endpoints u and v use the segment (1−t)u + tv. At a
parameter t between zero and one, distance from the center is at
most the same weighted average of endpoint distances, by the
triangle inequality and homogeneity of the norm. This preserves
both the weak and strict bounds. The center supplies a point.
-/

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem ballPaths (x : E) {r : ℝ} (hr : 0 < r) : IsPathConnected (Metric.ball x r) :=
  Metric.isPathConnected_ball hr

theorem closedBallPaths (x : E) {r : ℝ} (hr : 0 ≤ r) :
    IsPathConnected (Metric.closedBall x r) :=
  Metric.isPathConnected_closedBall hr

/-!
Example. In real dimension greater than one, removing a point
leaves a path connected set. The sphere of any nonnegative radius is
also path connected.

Proof. Take a nonzero vector v. The point c + v survives deletion of
c. For positive r, the point c + r(v/‖v‖) lies on the sphere of radius
r. Thus both sets are inhabited. For points u and v off the deleted
point, the segment works
unless it meets that point. In this case choose w off the line
through u and v, which is possible by the dimension hypothesis.
Neither segment through w can hit the deleted point, since either
would then lie in the original line. For a sphere centered at c,
take paths in the space punctured at c and project a point y
radially to c + r(y−c)/‖y−c‖. The denominator never vanishes.
The projection fixes the sphere and therefore the two endpoints.
When the radius is zero the sphere is a singleton instead.
-/

theorem puncturedPaths (hd : 1 < Module.rank ℝ E) (x : E) : IsPathConnected {x}ᶜ :=
  isPathConnected_compl_singleton_of_one_lt_rank hd x

theorem spherePaths (hd : 1 < Module.rank ℝ E) (x : E) {r : ℝ} (hr : 0 ≤ r) :
    IsPathConnected (Metric.sphere x r) :=
  isPathConnected_sphere hd x hr

/-!
Exercise. In a real normed space of dimension greater than one,
show that a real-valued function continuous on the unit sphere takes
equal values at some antipodal pair. The unit circle is the plane case.

Hint. Compare the function with its composition with negation.

Solution. Divide a nonzero vector by its positive norm to obtain a
unit vector x. The comparison at −x reverses
the comparison at x because double negation is the identity.
Both points lie on the sphere and the sphere is connected. Apply
the intermediate value argument to the difference. We formulate
the result for any normed real space of dimension greater than one.
-/

theorem antipodalValues (hd : 1 < Module.rank ℝ E)
    {f : E → ℝ} (hf : ContinuousOn f (Metric.sphere 0 1)) :
    ∃ x ∈ Metric.sphere (0 : E) 1, f x = f (-x) := by
  have hc := (spherePaths hd (0 : E) zero_le_one).isConnected
  have hm : MapsTo (fun x : E ↦ -x) (Metric.sphere 0 1) (Metric.sphere 0 1) := by
    intro x hx
    simpa [Metric.mem_sphere] using hx
  have hg := hf.comp continuous_neg.continuousOn hm
  obtain ⟨x, hx⟩ := hc.nonempty
  rcases le_total (f x) (f (-x)) with h | h
  · exact hc.isPreconnected.intermediate_value₂ hx (hm hx) hf hg h
      (by simpa [Function.comp_def] using h)
  · exact hc.isPreconnected.intermediate_value₂ (hm hx) hx hf hg
      (by simpa [Function.comp_def] using h) h

end Geometry

/-!
Workshop. Remove any countable set from a real normed space of
dimension greater than one. Show the complement is path connected.
Specialize the result to the plane.

Hint. Vary the middle vertex of a broken line in a direction
transverse to the segment through the two endpoints.

Solution. Any line in the space is a copy of the uncountable real
line, so some point survives. Fix
distinct surviving points a and b and let m be their midpoint.
Let w be independent of b−a. For each real t use m + tw as the
middle vertex. Two distinct choices give first segments meeting
only at a. Indeed the points on the first segment are
a + s(b−a)/2 + stw for s between zero and one. Equality for two
choices forces equality of the coefficients of b−a, hence the same
s. Away from a we may cancel this positive s in the coefficients of w.
This forces the same t. Each forbidden point rules out at most one t for
the first segment. The same count for the last segment uses b.
The union of these two countable exceptional sets misses some t.
Concatenate the two remaining segments. For equal endpoints use
a constant path.

Scope. Dimension greater than one supplies the transverse vector.
Separating the line by deleting its origin shows exactly why the
statement needs a dimension assumption.
-/

theorem avoidCountable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hd : 1 < Module.rank ℝ E) {S : Set E} (hs : S.Countable) :
    IsPathConnected Sᶜ :=
  hs.isPathConnected_compl_of_one_lt_rank hd

theorem planeDetour {A : Set (ℝ × ℝ)} (ha : A.Countable) : IsPathConnected Aᶜ := by
  apply avoidCountable _ ha
  rw [rank_prod', Module.rank_self, one_add_one_eq_two]
  exact Cardinal.one_lt_two

/-!
## 15. Components and their neighborhoods

Two points belong to the same component if some connected set
contains both. The component C(x) is the union of all connected
sets containing x. The path component P(x) consists of all endpoints
that can be joined to x by a path.

Theorem. Sharing a component is an equivalence relation. Components
are connected, disjoint unless equal and cover the space. Any
connected subset lies in the component of each of its points.

Proof. Singletons give reflexivity. Exchanging the named points
gives symmetry. For transitivity take the union of two witnessing
connected sets meeting at the shared point. Every set in the
definition of C(x) contains x, so the common point criterion
makes C(x) connected. Any connected set containing x belongs to
that union by definition. If z belongs to C(x) and C(y), both lie
in C(z) by maximality. In particular x and y belong to C(z), so the
same argument puts C(z) inside both C(x) and C(y). Each x lies in C(x), proving coverage.
-/

section Components

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem componentRelation : Equivalence (fun x y : X ↦ y ∈ connectedComponent x) := by
  refine ⟨fun _ ↦ mem_connectedComponent, ?_, ?_⟩
  · intro x y h
    rw [← connectedComponent_eq h]
    exact mem_connectedComponent
  · intro x y z h h'
    rw [connectedComponent_eq h]
    exact h'

theorem componentPartition (x y : X) :
    IsConnected (connectedComponent x) ∧
      (connectedComponent x = connectedComponent y ∨
       Disjoint (connectedComponent x) (connectedComponent y)) :=
  ⟨isConnected_connectedComponent, or_iff_not_imp_left.mpr connectedComponent_disjoint⟩

theorem componentCoverage : (⋃ x : X, connectedComponent x) = univ :=
  eq_univ_of_forall fun x ↦ mem_iUnion.mpr ⟨x, mem_connectedComponent⟩

theorem componentMaximal {S : Set X} {x : X} (hs : IsConnected S) (hx : x ∈ S) :
    S ⊆ connectedComponent x :=
  hs.subset_connectedComponent hx

/-!
Theorem. Joining by paths is also an equivalence relation. Path
components partition the space into path connected sets, and a
path connected subset lies in the path component of any of its
points.

Proof. Use a constant path, reverse the parameter, and concatenate
paths γ and η by using γ(2t) up to the midpoint and η(2t−1)
afterwards. Their common value γ(1) = η(0) makes the closed pasting
argument apply at the seam. Every point on a path starting at x
belongs to P(x), since restricting the path to its initial segment
by using s ↦ γ(st) gives a path to γ(t), even when t is zero. Hence
the witnessing paths stay inside P(x). Joining two points through
x proves path connectedness. The equivalence relation gives the
remaining partition claims, and a path inside a subset is still
a path in the ambient space.
-/

theorem pathRelation : Equivalence (Joined (X := X)) :=
  ⟨Joined.refl, fun h ↦ h.symm, fun h k ↦ h.trans k⟩

theorem pathPartition (x y : X) :
    IsPathConnected (pathComponent x) ∧
      (pathComponent x = pathComponent y ∨ Disjoint (pathComponent x) (pathComponent y)) := by
  refine ⟨isPathConnected_pathComponent, or_iff_not_imp_left.mpr ?_⟩
  intro hn
  exact Set.disjoint_left.mpr fun _ h h' ↦
    hn ((pathComponent_congr h).symm.trans (pathComponent_congr h'))

theorem pathCoverage : (⋃ x : X, pathComponent x) = univ :=
  eq_univ_of_forall fun x ↦ mem_iUnion.mpr ⟨x, mem_pathComponent_self x⟩

theorem pathMaximal {S : Set X} {x : X} (hs : IsPathConnected S) (hx : x ∈ S) :
    S ⊆ pathComponent x :=
  hs.subset_pathComponent hx

/-!
Corollary. Components are closed. With finitely many distinct
components, each is open as well.

Proof. The closure of C(x) is connected and contains x. Maximality
forces it into C(x), giving closedness. The complement of C(x)
is the union of all other components. When there are just finitely
many, this union is closed.
-/

theorem componentsClosed (x : X) : IsClosed (connectedComponent x) := by
  apply isClosed_of_closure_subset
  exact componentMaximal isConnected_connectedComponent.closure
    (subset_closure mem_connectedComponent)

theorem finiteComponentsOpen (x : X)
    (h : (Set.range (connectedComponent (α := X))).Finite) : IsOpen (connectedComponent x) := by
  let F := Set.range (connectedComponent (α := X)) \ {connectedComponent x}
  have he : (connectedComponent x)ᶜ = ⋃₀ F := by
    ext y
    constructor
    · intro hy
      refine mem_sUnion.mpr ⟨connectedComponent y, ⟨⟨y, rfl⟩, ?_⟩, mem_connectedComponent⟩
      intro heq
      exact hy ((show connectedComponent y = connectedComponent x from heq) ▸
        (mem_connectedComponent (x := y)))
    · intro hy
      obtain ⟨S, ⟨⟨z, rfl⟩, hn⟩, hz⟩ := mem_sUnion.mp hy
      exact fun hx ↦ hn ((connectedComponent_eq hz).trans (connectedComponent_eq hx).symm)
  rw [← isClosed_compl_iff, he]
  apply Set.Finite.isClosed_sUnion (h.sdiff)
  rintro S ⟨⟨z, rfl⟩, _⟩
  exact componentsClosed z

/-!
A space is locally connected if every neighborhood of each point
contains a connected open neighborhood of that point. Local path
connectedness uses path connected neighborhoods instead. Components
inside an open set U are computed using only connected subsets
of U, and likewise for path components.

Theorem. Local connectedness is equivalent to openness of all
components inside every open set. The same test with paths
characterizes local path connectedness.

Proof. For a point y of a component of U, choose a connected open
neighborhood inside U. Maximality puts it in the component of y,
so that component is open. Conversely shrink a neighborhood first
to an open set U, then to the component of the point inside U.
It is connected and open as required. The argument for paths
uses the path version of maximality at both steps. If x lies
outside U, no path starting at x stays in U, so its relative path
component is empty and hence open. This explains the unrestricted
quantifier over x in the path test.
-/

theorem localComponentTest : LocallyConnectedSpace X ↔
    ∀ U : Set X, IsOpen U → ∀ x ∈ U, IsOpen (connectedComponentIn U x) :=
  locallyConnectedSpace_iff_connectedComponentIn_open

theorem localPathTest : LocallyPathConnectedSpace X ↔
    ∀ (x : X) (U : Set X), IsOpen U → IsOpen (pathComponentIn U x) :=
  locallyPathConnectedSpace_iff_isOpen_pathComponentIn

/-!
Theorem. The path component of x lies in C(x). Under local path
connectedness they coincide.

Proof. P(x) is path connected, hence connected, so it lies in C(x).
Local path connectedness makes every path component open. The
complement of P(x) is a union of such components, so P(x) is
clopen. Since it meets C(x), it contains C(x).
-/

theorem pathInsideComponent (x : X) : pathComponent x ⊆ connectedComponent x :=
  componentMaximal isPathConnected_pathComponent.isConnected (mem_pathComponent_self x)

theorem sameComponents [LocallyPathConnectedSpace X] (x : X) :
    pathComponent x = connectedComponent x :=
  pathComponent_eq_connectedComponent x

/-!
Exercise. Prove that any open connected set in a locally path
connected space is path connected. Apply this to open connected
subsets of the real plane.

Hint. Use the criterion inside the open subset with its own topology.

Solution. Open subsets inherit local path connectedness because
every relative open neighborhood is open in the ambient space.
There is just one component, hence just one path component. The
plane has a basis of open balls, which are path connected by the
segment argument.
-/

theorem openPaths [LocallyPathConnectedSpace X] {U : Set X} (ho : IsOpen U)
    (hc : IsConnected U) : IsPathConnected U :=
  ho.isConnected_iff_isPathConnected.mp hc

theorem planeOpenPaths {U : Set (ℝ × ℝ)} (ho : IsOpen U) (hc : IsConnected U) :
    IsPathConnected U :=
  openPaths ho hc

/-!
Exercise. Suppose every neighborhood of each point contains a
connected subset which itself contains a neighborhood of the
point. Prove local connectedness.

Hint. A set containing a neighborhood is already a neighborhood.

Solution. Given an open set and one of its components, apply the
hypothesis at each point of that component. The connected subset
must lie in the same component and contains a neighborhood of the
point. The component is therefore open, proving the criterion.
-/

theorem weakToLocal
    (h : ∀ (x : X) (U : Set X), U ∈ 𝓝 x →
      ∃ V ⊆ U, IsConnected V ∧ ∃ W ∈ 𝓝 x, W ⊆ V) : LocallyConnectedSpace X := by
  apply locallyConnectedSpace_iff_connected_subsets.mpr
  intro x U hu
  obtain ⟨V, hv, hc, W, hw, hsub⟩ := h x U hu
  exact ⟨V, mem_of_superset hw hsub, hc.isPreconnected, hv⟩

/-!
Exercise. Pass local connectedness through a quotient map.

Hint. Pull a component of an open set back to the source.

Solution. The preimage of the open set is open. Every component
of this preimage maps to a connected subset and is therefore
entirely over one target component. Consequently the preimage
of a target component is a union of source components, hence
open. The quotient topology now makes the target component open.
-/

theorem quotientLocalConnectedness [LocallyConnectedSpace X] {q : X → Y}
    (hq : IsQuotientMap q) : LocallyConnectedSpace Y :=
  hq.isCoinducing.locallyConnectedSpace

end Components

/-!
A subgroup contains the identity and is closed under products and
inverses. It is normal if conjugation by each group element carries
it onto itself. In the last workshop the topology will supply all
three closure properties from connectedness.

Workshop. In a topological group, show that the identity component
is a normal subgroup. Here multiplication and inversion are
continuous, and normality means invariance under conjugation by
every group element.

Hint. Use continuous maps fixing the identity, and use the product
of the identity component with itself for multiplication.

Solution. The identity belongs to its component. Multiplication maps
the product of this component with itself to a connected subset
containing the identity, so the subset stays in the component.
The same reasoning applies to inversion. For fixed g the map
sending a to gag⁻¹ is continuous and fixes the identity, hence
preserves the component. Applying this also with g⁻¹ gives
invariance.

Scope. No separation axiom is required. The subgroup appearing
below has the identity component itself as its underlying set.
-/

theorem identityComponentGroup {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] :
    ((Subgroup.connectedComponentOfOne G : Subgroup G) : Set G) = connectedComponent 1 :=
  rfl

theorem normalIdentityComponent {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] : (Subgroup.connectedComponentOfOne G).Normal := by
  constructor
  intro n hn g
  have hc : Continuous (fun x : G ↦ g * x * g⁻¹) :=
    (continuous_const.mul continuous_id).mul continuous_const
  have h := hc.mapsTo_connectedComponent 1 (show n ∈ connectedComponent (1 : G) from hn)
  change g * n * g⁻¹ ∈ connectedComponent (1 : G)
  simpa using h

/-!
## 16. Identifications and inverse maps

Take an interval and identify its two ends. A function on the glued
space has to take a single value at the seam. What else has to be
checked? The quotient topology of Chapter 13 turns the topological
part of this question into a test on the original space.

Definition. Write q for a surjection from X onto Y. Its fibers are
the classes of the relation x related to x′ when q(x) = q(x′).
A map f out of X descends if it can be written g ∘ q. The map g is
called a factor of f through q. Recall that q is quotient if the
preimage test detects precisely the opens of Y.

Lemma. A map out of the target of a quotient map is continuous exactly
when its composite with that quotient map is continuous.

Proof. Given an open V in the final target, first pull it back along g.
The result is open exactly when its pullback along q is open. This
second pullback is the preimage of V under g ∘ q. Testing all V gives
both implications.
-/

section Descent

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z]

theorem quotientContinuity {q : X → Y} (hq : IsQuotientMap q) (g : Y → Z) :
    Continuous g ↔ Continuous (g ∘ q) :=
  hq.continuous_iff

/-!
Theorem. A continuous map f descends through a quotient map q to a
unique continuous map exactly when f is constant on every fiber of q.

Proof. Given a factor, equal q-values give equal f-values by applying
that factor. Conversely choose a representative r(y) above each y by
surjectivity. Define g(y) = f(r(y)). Since r(q(x)) and x have the
same image, the fiber condition gives g(q(x)) = f(x). The preceding
lemma proves continuity without asking that r be continuous. If k
is another factor, evaluate the two factorizations at r(y). They give
k(y) = f(r(y)) = g(y). This proves uniqueness at every y, including
the vacuous case of an empty target.
-/

theorem quotientDescent {q : X → Y} (hq : IsQuotientMap q)
    {f : X → Z} (hf : Continuous f) :
    (∃! g : Y → Z, Continuous g ∧ g ∘ q = f) ↔
      ∀ a b, q a = q b → f a = f b := by
  constructor
  · rintro ⟨g, ⟨_, rfl⟩, _⟩ a b h
    exact congrArg g h
  · intro h
    choose r hr using hq.surjective
    let g : Y → Z := f ∘ r
    have hg : g ∘ q = f := funext fun x ↦ h _ _ (hr (q x))
    refine ⟨g, ⟨(quotientContinuity hq g).mpr (hg.symm ▸ hf), hg⟩, ?_⟩
    rintro k ⟨_, hk⟩
    funext y
    have e : k (q (r y)) = f (r y) := congrFun hk (r y)
    rw [hr] at e
    exact e

/-!
Example. On a product, forgetting the second coordinate is a quotient
map as long as a value of the second coordinate is available.

Proof. Fix that value y. The slice sending x to (x,y) is a continuous
right inverse to projection, proving surjectivity. Projection is
continuous, so opens pull back to opens. If a pullback is open,
pull it back once more along the slice. The result is the original
set, which must therefore be open.
-/

theorem projectionQuotient (y : Y) : IsQuotientMap (Prod.fst : X × Y → X) :=
  isOpenMap_fst.isQuotientMap continuous_fst (fun x ↦ ⟨(x, y), rfl⟩)

/-!
Exercise. A continuous measurement F on X times Y does not change
when the second coordinate varies. Given y in Y, show there is a
unique continuous measurement on X producing exactly F.

Hint. Compare the values at (x,y₁) and (x,y₂). Which map has precisely
these pairs in its fibers?

Solution. Equal first coordinates put both points over the same x.
Our hypothesis then makes the values equal, so descent along projection
works. Concretely the factor is x ↦ F(x,y). The choice of y is harmless
because all values above x agree. Having a y also ensures uniqueness
by making the projection onto.
-/

theorem ignoreCoordinate (y : Y) {F : X × Y → Z} (hF : Continuous F)
    (h : ∀ x y₁ y₂, F (x, y₁) = F (x, y₂)) :
    ∃! g : X → Z, Continuous g ∧ g ∘ Prod.fst = F := by
  apply (quotientDescent (projectionQuotient y) hF).mpr
  rintro ⟨x, a⟩ ⟨z, b⟩ he
  change x = z at he
  subst z
  exact h x a b

/-!
Lemma. A continuous map from a compact space to a Hausdorff space
is closed, meaning it sends each closed subset to a closed subset.

Proof. A closed subset of the source is compact. Its continuous image
is compact and the Hausdorff condition makes that image closed. Notice
how the three hypotheses enter in different steps.
-/

theorem closedFromCompact [CompactSpace X] [T2Space Y] {q : X → Y}
    (hq : Continuous q) : IsClosedMap q := by
  intro A hA
  exact (hA.isCompact.image hq).isClosed

/-!
Theorem. A continuous surjection from a compact space to a Hausdorff
space is a quotient map.

Proof. Test closed sets. If a subset has closed preimage, that preimage
has closed image by the lemma. This image recovers the original subset
because the map is onto. In the other direction use continuity. Passing
to complements gives the quotient test.
-/

theorem quotientFromCompact [CompactSpace X] [T2Space Y] {q : X → Y}
    (hq : Continuous q) (hs : Surjective q) : IsQuotientMap q :=
  (closedFromCompact hq).isQuotientMap hq hs

/-!
Workshop. Let e be a continuous bijection from a compact space to a
Hausdorff space. Show its inverse is continuous. Can we drop compactness?

Hint. Test the inverse after composing with e. For the second part give
the domain of the identity on the real line the discrete topology.

Solution. The surjection e is quotient by the preceding theorem. The
composite of its inverse with e is the identity, which pulls every
open set back to itself. The quotient continuity test therefore proves
continuity of the inverse. In particular e is a homeomorphism.

In the proposed example every preimage in the discrete domain is open.
The map is a bijection. The inverse would make the singleton at zero
open in the usual topology. Its complement would then be closed, yet
the closure of the punctured line contains zero. Thus inverse continuity
fails. The discrete domain cannot be compact, since the cover by all
singletons has no finite subcover.

Scope. In the example ULift labels a second copy of the real numbers
so that both topologies can appear at the same time. The theorem uses
an equivalence e, a bijection supplied with its inverse. Neither
continuity of that inverse nor separation of the domain is assumed.
-/

theorem inverseFromCompact [CompactSpace X] [T2Space Y] (e : X ≃ Y)
    (he : Continuous e) : Continuous e.symm := by
  apply (quotientContinuity (quotientFromCompact he e.surjective) e.symm).mpr
  have h : e.symm ∘ e = id := funext e.symm_apply_apply
  rw [h]
  exact continuous_id

theorem discreteLineFailure :
    letI : TopologicalSpace (ULift.{0} ℝ) := ⊥
    Continuous (ULift.down : ULift.{0} ℝ → ℝ) ∧
    Bijective (ULift.down : ULift.{0} ℝ → ℝ) ∧
    ¬ Continuous (ULift.up : ℝ → ULift.{0} ℝ) := by
  let _ : TopologicalSpace (ULift.{0} ℝ) := ⊥
  let _ : DiscreteTopology (ULift.{0} ℝ) := ⟨rfl⟩
  refine ⟨continuous_of_discreteTopology, Equiv.ulift.bijective, ?_⟩
  intro h
  have ho : IsOpen ({0} : Set ℝ) := by
    simpa [preimage] using
      (isOpen_discrete ({ULift.up 0} : Set (ULift.{0} ℝ))).preimage h
  have he := ho.isClosed_compl.closure_eq
  rw [closure_compl_singleton] at he
  exact (show (0 : ℝ) ∉ ({0} : Set ℝ)ᶜ from fun h0 ↦ h0 rfl)
    (he ▸ mem_univ _)

end Descent

/-!
## 17. One scale for an entire compact set

At a point, continuity gives a radius once an error tolerance is fixed.
On a long interval these radii may shrink. How can we choose a single
radius before anyone tells us which two points to compare? Another
question has the same source. If a function takes ever larger values,
when is there an actual point attaining the largest one?

Lemma. In a compact subset of a metric space covered by open sets,
there is a positive radius δ such that each point of the subset has
its entire open δ-ball inside some one cover member. The member may
depend on the point. Such a radius is a Lebesgue number in the ball
form of the lemma.

Proof. For each x choose a cover member containing x and a positive
r(x) for which the ball of radius 2r(x) lies inside that member.
The smaller balls of radius r(x) cover the compact set. Retain a
finite subcover. If the set is empty, take δ = 1. Otherwise take the
minimum of the finitely many retained radii. It is positive. If p
belongs to the smaller ball at x and d(p,q) is less than δ, then
d(x,q) is at most d(x,p) + d(p,q), strictly less than 2r(x).
Thus all such q lie in the same chosen member, even if q lies
outside the compact set.
-/

section UniformScale

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

theorem commonRadius {ι : Type*} {K : Set X} (hk : IsCompact K)
    (U : ι → Set X) (ho : ∀ i, IsOpen (U i)) (hc : K ⊆ ⋃ i, U i) :
    ∃ δ > 0, ∀ x ∈ K, ∃ i, Metric.ball x δ ⊆ U i :=
  lebesgue_number_lemma_of_metric hk ho hc

/-!
Theorem. A continuous map on a compact metric space with values in
any metric space is uniformly continuous.

Proof. Fix ε positive. Around each image point take a ball of radius
ε/2 and pull it back. These opens cover the domain since each x lies
in the set indexed by x. Use the common radius lemma on the whole
space. When two points are closer than δ they both lie in the same
pullback. Their images are each less than ε/2 from its center.
The triangle inequality gives the strict error bound ε. The order of
choices matters. The point pair is chosen after δ.
-/

theorem uniformOnCompactSpace [CompactSpace X] {f : X → Y} (hf : Continuous f) :
    UniformContinuous f := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  let U := fun z : X ↦ f ⁻¹' Metric.ball (f z) (ε / 2)
  have ho : ∀ z, IsOpen (U z) := fun _ ↦ Metric.isOpen_ball.preimage hf
  have hc : (univ : Set X) ⊆ ⋃ z, U z := by
    intro x _
    exact mem_iUnion.mpr ⟨x, Metric.mem_ball_self (half_pos hε)⟩
  obtain ⟨δ, hd, h⟩ := commonRadius isCompact_univ U ho hc
  refine ⟨δ, hd, ?_⟩
  intro x y hxy
  obtain ⟨z, hz⟩ := h y trivial
  have hx : dist (f x) (f z) < ε / 2 := hz (Metric.mem_ball.mpr hxy)
  have hy : dist (f y) (f z) < ε / 2 := hz (Metric.mem_ball_self hd)
  exact lt_of_le_of_lt (dist_triangle_right _ _ _) (by linarith)

/-!
Corollary. A map continuous on a compact subset is uniformly continuous
on that subset. Its values elsewhere may be arbitrary.

Proof. Give the subset the inherited metric. An open cover there lifts
to ambient open sets by the definition of the subspace topology. The
compactness assumption extracts finitely many, so the subspace is
compact. Restrict the map to it and apply the preceding theorem.
Distances in both copies agree, hence the same δ works for all pairs
of points of the subset.
-/

theorem uniformOnCompactSet {K : Set X} (hk : IsCompact K)
    {f : X → Y} (hf : ContinuousOn f K) : UniformContinuousOn f K :=
  hk.uniformContinuousOn_of_continuous hf

/-!
Example. Squaring is uniformly continuous on every closed bounded
real interval, including a degenerate or empty interval.

Proof. A closed interval is compact. To see the finite cover argument
when a is less than b, take the supremum s of the endpoints t for which
the interval from a to t has a finite subcover, with t between a and b.
The point a qualifies. Choose an open interval about s inside one
cover member. By the supremum property this interval reaches left to
a qualifying t, allowing t = a when s = a. Adding this member covers up
to s and, if s is below b, a little farther. That contradicts the
supremum property unless s = b, in which case we have also proved
finite coverage at b. A singleton needs only one member and the empty
interval needs none. Multiplication is continuous, so the corollary
applies.
-/

theorem intervalSquares (a b : ℝ) :
    UniformContinuousOn (fun x : ℝ ↦ x * x) (Icc a b) :=
  uniformOnCompactSet isCompact_Icc (continuous_id.mul continuous_id).continuousOn

/-!
Exercise. Does the square function stay uniformly continuous on the
entire real line?

Hint. After a proposed δ is announced, choose a fixed positive step
h smaller than δ. Make the starting point depend on h.

Solution. Demand an error less than one. Put h = δ/2 and x = 1/h.
Then x+h and x differ by less than δ, yet the difference of the squares
is 2xh + h² = 2 + h². It exceeds one. This defeats every proposed
positive radius. Nothing here contradicts local continuity at x.
-/

theorem squaresFailGlobally : ¬ UniformContinuous (fun x : ℝ ↦ x * x) := by
  intro hu
  obtain ⟨δ, hd, h⟩ := Metric.uniformContinuous_iff.mp hu 1 zero_lt_one
  let t := δ / 2
  have ht : 0 < t := half_pos hd
  have near : dist (1 / t + t) (1 / t) < δ := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos ht]
    exact half_lt_self hd
  have small := h near
  rw [Real.dist_eq, abs_lt] at small
  have he : (1 / t + t) * (1 / t + t) - 1 / t * (1 / t) = 2 + t * t := by
    field_simp
    ring
  linarith [small.2, mul_self_nonneg t]

end UniformScale

/-!
Theorem. A continuous real-valued function on a nonempty compact
subset of a topological space attains a minimum and a maximum.

Proof. The image is nonempty and compact. If there were no maximum,
each value would lie in an open ray below some larger image value.
A finite subcover would have a largest endpoint. This endpoint belongs
to the image yet lies in none of the selected rays. The contradiction
proves existence of the maximum. Use rays above smaller image values
and the smallest selected endpoint for the minimum. Choose preimages
of both extrema in the original set. The domain needs no metric.
-/

theorem extremePair {X : Type*} [TopologicalSpace X] {K : Set X}
    (hk : IsCompact K) (hn : K.Nonempty) {f : X → ℝ} (hf : ContinuousOn f K) :
    ∃ a ∈ K, ∃ b ∈ K, ∀ x ∈ K, f a ≤ f x ∧ f x ≤ f b := by
  obtain ⟨a, ha, hlo⟩ := hk.exists_isMinOn hn hf
  obtain ⟨b, hb, hhi⟩ := hk.exists_isMaxOn hn hf
  exact ⟨a, ha, b, hb, fun x hx ↦ ⟨hlo hx, hhi hx⟩⟩

/-!
Workshop. How far is a point outside a nonempty compact metric set
from the set? Prove that a nearest point exists and its distance is
strictly positive. Then give an open ball around the original point
that misses the whole set.

Hint. Keep the outside point fixed. Apply the minimum statement to the
distance as a function of its second argument.

Solution. The triangle inequality in both directions bounds the change
in distance by the distance between the two inputs. Thus the function
is continuous. It attains a minimum at some a in the set. Since the
outside point p differs from a, the minimum r = d(p,a) is positive.
Every point in the set has distance at least r from p. The open ball
of radius r misses the set, while the corresponding closed ball meets
it at a. The argument gives no uniqueness claim.

Scope. Compactness supplies a finite choice of scales and actual
extremizers. Nonemptiness matters only when a point has to be produced.
In the last problem the metric ensures that distinct points have
positive distance.
-/

theorem nearestOutside {X : Type*} [MetricSpace X] {K : Set X}
    (hk : IsCompact K) (hn : K.Nonempty) {p : X} (hp : p ∉ K) :
    ∃ a ∈ K, 0 < dist p a ∧ (∀ x ∈ K, dist p a ≤ dist p x) ∧
      Disjoint (Metric.ball p (dist p a)) K ∧ a ∈ Metric.closedBall p (dist p a) := by
  obtain ⟨a, ha, _, _, h⟩ :=
    extremePair hk hn (f := fun x ↦ dist p x) (continuous_const.dist continuous_id).continuousOn
  have hne : p ≠ a := by rintro rfl; exact hp ha
  refine ⟨a, ha, dist_pos.mpr hne, fun x hx ↦ (h x hx).1, ?_, ?_⟩
  · apply Set.disjoint_left.mpr
    intro x hx hxK
    rw [Metric.mem_ball, dist_comm] at hx
    exact (not_lt_of_ge (h x hxK).1) hx
  · rw [Metric.mem_closedBall, dist_comm]

end MathBooks.Topology
