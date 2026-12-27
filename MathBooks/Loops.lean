-- Adapted and extended proofs from AItoBit/mathematics, third year, chapters 9–14.
-- Source revision 18864285e68a6fa27bd9a294659cf79518f14324 (Apache-2.0).
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.GroupTheory.PushoutI
import Mathlib.Topology.Covering.Deck
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Topology.Order.IntermediateValue

import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.GroupTheory.Schreier
import Mathlib.Topology.Homotopy.Product
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace MathBooks.Loops

open Set Topology unitInterval

/-!
# Loops, Surfaces and Coverings

Walk once around a circle, then twice. The finishing point tells a friend
nothing about the difference. Unroll the circle into a line and the two
journeys finish one full turn apart. This book asks what survives when we
stretch a journey continuously while keeping its ends fixed.

Reading routes. For a first reading, go from Chapter 1 to 7, 8 and 9.
Return to 2 for a plane example, then read 5 and 10 together. Finish with
4 and 11 to see how a square becomes a torus. Chapters 3, 6 and 12 form
an algebra route through gluing, spanning trees and free subgroups.

Prerequisites. We use basic set operations, real and complex arithmetic,
continuity and elementary group laws. The chapters give the definitions
needed to follow the arguments. Standard results on real intervals,
compactness and continuous maps are named where they enter. You can read
the English proofs straight through before opening a Lean listing.

Notation. Write I for the closed interval from 0 to 1. A path from x to y is
a continuous map γ from I with γ(0) = x and γ(1) = y. A loop at x has
y = x. To deform γ into δ relative to their endpoints, give a continuous
map H on I × I with H(0,t) = γ(t), H(1,t) = δ(t), H(s,0) = x and
H(s,1) = y. In a homotopy of unbased maps the last two constraints
disappear. Chapter 7 explains why the distinction matters.

Conventions. The fundamental group π₁(X,x) consists of the classes of
loops at x under these endpoint-preserving homotopies. The constant loop
is the identity. Reversing time gives the inverse. In the path expression
p.trans q travel along p first, then q. In the group product ab travel
along b first, then a. Try writing the path for ab before reading on.
It is the path for b followed by the path for a.

Reading note. In a Lean statement, braces mark arguments usually inferred
from context. Square brackets supply structure or a hypothesis through
typeclass inference. For instance, Fact (0 < p) makes positivity available
when the proof cancels p. Read an arrow as a function type, or as an
implication between propositions. An equivalence with a star preserves
multiplication. An equivalence with a subscript t is a homeomorphism,
a continuous bijection with continuous inverse.
-/

/-!
## 1. Counting full turns

Two runners finish at the starting line. One has gone once around the track
and the other twice. The finishing point has lost the lap count. Unroll the
track onto a line and keep the starting coordinate fixed. What do the two
finishing coordinates tell us?

For p > 0 the additive circle identifies real numbers that differ by an
integer multiple of p. Write q for projection onto this circle. A lift of
a loop γ is a continuous real function L on the time interval I with
q(L(t)) = γ(t) at every t. Unrolling a full turn increases L by p.
For example, the motion u − 2pt has displacement −2p and makes two turns
in the negative direction.

Each open arc shorter than a period has disjoint copies on the line. Pull
such arcs back along γ to cover I by open sets. By the Lebesgue number
lemma for a compact metric space, there is a positive length δ such that
every subinterval shorter than δ lies in one of these sets. Subdivide I
into equal parts of length below δ. On each part choose the copy of the
arc containing the previous endpoint, beginning with the prescribed
starting coordinate. These local lifts agree at the joins.

Two lifts have continuous difference with values in pℤ, the discrete set
of multiples of p. A continuous image of a connected interval is connected,
and a connected subset of a discrete space has at most one point. Hence
that difference is constant.

Lemma. The winding number is the displacement of any lift divided by p.

Proof. The endpoints have the same residue, so L(1) − L(0) = np for an
integer n, unique because p > 0. Changing the lift translates both ends
equally. During a based homotopy lift the entire square with the initial
coordinate fixed, as in Chapter 9. The final coordinate now varies
continuously in the discrete set of lifts of the base point, so it remains
fixed. Thus the quotient by p depends only on the class of γ. In Lean this
is the displacement formula for the covering construction of winding.
-/

section Turns

variable {p : ℝ} [Fact (0 < p)] {x : AddCircle p}

theorem turns_from_lift (γ : Path x x) (L : C(I, ℝ)) (h : (↑) ∘ L = γ) :
    (AddCircle.windingNumber (FundamentalGroup.fromPath (.mk γ)) : ℝ) =
      (L 1 - L 0) / p :=
  AddCircle.windingNumber_eq_div γ L h

/-!
Theorem. Winding number classifies based loops on the circle.

Proof. Homotopic loops have equal winding by the preceding argument. Conversely,
choose lifts with the same starting point. Equal winding gives the same endpoint.
Call the lifts L and M. At deformation time s and path time t take
(1 − s)L(t) + sM(t). This continuous function equals L at s = 0 and M
at s = 1. It is constant along t = 0 and along t = 1 since the two
starting values and the two final values agree. Project the square to
the circle to get the required homotopy. The Lean proof uses injectivity
of the winding isomorphism, then interprets equality of classes as
endpoint-preserving homotopy.
-/

theorem turns_classify (γ δ : Path x x) :
    γ.Homotopic δ ↔ AddCircle.windingNumber (FundamentalGroup.fromPath (.mk γ)) =
      AddCircle.windingNumber (FundamentalGroup.fromPath (.mk δ)) := by
  rw [← Path.Homotopic.Quotient.eq]
  constructor
  · intro h
    rw [h]
  · intro h
    have he : FundamentalGroup.fromPath (.mk γ) = FundamentalGroup.fromPath (.mk δ) :=
      (AddCircle.windingNumberIso x).injective (congrArg Multiplicative.ofAdd h)
    exact congrArg FundamentalGroup.toPath he

/-!
Lemma. Winding is additive on products of loop classes.

Proof. In the product ab, follow b first. Translate the lift of a so that
it starts at the end of the lift of b. If the three consecutive coordinates
are u, v and w, then w − u = (v − u) + (w − v). Divide by p and exchange
the two integer summands to get the winding of a plus the winding of b.
This exchange uses commutativity in the target group.
-/

theorem turns_product (a b : FundamentalGroup (AddCircle p) x) :
    AddCircle.windingNumber (a * b) = AddCircle.windingNumber a + AddCircle.windingNumber b :=
  congrArg Multiplicative.toAdd (map_mul (AddCircle.windingNumberIso x) a b)

/-!
Exercise. Determine the winding of the inverse class. Can a loop and its
reverse represent the same class if its winding is nonzero?

Hint. The inverse undoes a journey. In the additive group of integers,
undoing a translation negates its displacement.

Solution. The winding isomorphism carries an inverse to the inverse in its
target. The target uses multiplicative notation for the integers, so this
inverse reads as a negative sign. If the class equals its inverse then the
winding n satisfies n = −n. Thus 2n = 0 and n = 0.
-/

theorem turns_reverse (a : FundamentalGroup (AddCircle p) x) :
    AddCircle.windingNumber a⁻¹ = -AddCircle.windingNumber a ∧
      (a = a⁻¹ → AddCircle.windingNumber a = 0) := by
  have h : AddCircle.windingNumber a⁻¹ = -AddCircle.windingNumber a :=
    congrArg Multiplicative.toAdd (map_inv (AddCircle.windingNumberIso x) a)
  refine ⟨h, fun ha ↦ ?_⟩
  have he := (congrArg (fun z ↦ AddCircle.windingNumber z) ha).trans h
  omega

/-!
Example. The projection of the affine motion from u to u + np winds n times.

Proof. Its real coordinate at time t is u + ntp. At the two endpoints subtract
u from u + np, then cancel the positive period.
-/

theorem affine_turns (p : ℝ) [Fact (0 < p)] (u : ℝ) (n : ℤ) :
    AddCircle.windingNumber (FundamentalGroup.fromPath
      (.mk (AddCircle.zsmulLoop p u n))) = n :=
  AddCircle.windingNumber_zsmulLoop u n

/-!
Example. Make three positive turns and then two negative turns from the
same point. What is the winding of the resulting loop?

Proof. Write A(n) for the class of the affine motion of n turns. In the
order used by Lean the product is A(−2)A(3). The winding is −2 + 3 = 1.
Both factors end at the base point, so they really can be concatenated.
-/

theorem three_then_back_two (p : ℝ) [Fact (0 < p)] (u : ℝ) :
    AddCircle.windingNumber
      (FundamentalGroup.fromPath (.mk (AddCircle.zsmulLoop p u (-2))) *
       FundamentalGroup.fromPath (.mk (AddCircle.zsmulLoop p u 3))) = 1 := by
  rw [turns_product, affine_turns, affine_turns]
  norm_num

/-!
Exercise. When are two affine motions with the same initial coordinate homotopic?

Hint. Record signed turns. Reversing the direction changes the sign.

Solution. The classification theorem compares winding numbers. Substitute the
two affine formulas, leaving equality of their integer parameters.
-/

theorem affine_homotopy (p : ℝ) [Fact (0 < p)] (u : ℝ) (m n : ℤ) :
    (AddCircle.zsmulLoop p u m).Homotopic (AddCircle.zsmulLoop p u n) ↔ m = n := by
  rw [turns_classify, affine_turns, affine_turns]

/-!
Workshop. Find a straight representative of any loop based at the residue of u.

Hint. Choose the number of turns before choosing the parametrization.

Solution. Read off its winding n and take the affine motion of n turns. Any
other candidate must have that same winding. This gives existence and uniqueness
of the integer even though many different paths have that winding.

Scope. Classification here concerns based loops on a circle of positive period.
The lift and its displacement formula use Mathlib's covering theory.
-/

theorem unique_affine_representative (p : ℝ) [Fact (0 < p)] (u : ℝ)
    (γ : Path (u : AddCircle p) u) :
    ∃! n : ℤ, γ.Homotopic (AddCircle.zsmulLoop p u n) := by
  refine ⟨AddCircle.windingNumber (FundamentalGroup.fromPath (.mk γ)), ?_, ?_⟩
  · exact (turns_classify _ _).mpr (affine_turns p u _).symm
  · intro n hn
    rw [turns_classify, affine_turns] at hn
    exact hn.symm

end Turns

/-!
## 2. Two sides of a round circle

Represent the plane by the complex numbers. The radius of z is its norm.
A set is preconnected when it cannot be split into two disjoint nonempty
relatively open parts. A component in a set S is a maximal preconnected
subset of S containing the specified point. A path-connected set is nonempty
and joins any two of its points by a path in the set.

A continuous image of a preconnected set is preconnected, since pulling
a separation back would separate the original set. In the real line this
forces every intermediate value to occur. A missing value would separate
the image into the two open rays on its sides.

Lemma. If a preconnected set avoids radius r and contains an inside point,
all of it lies inside.

Proof. The norm is continuous. An outside point and the inside point
would force the image to contain r, contrary to avoidance.
-/

section Separation

variable {r : ℝ}

theorem radius_barrier {S : Set ℂ} (hS : IsPreconnected S)
    (avoid : S ⊆ {z : ℂ | ‖z‖ ≠ r}) {a b : ℂ} (ha : a ∈ S) (hb : b ∈ S)
    (hin : ‖a‖ < r) : ‖b‖ < r := by
  by_contra! h
  obtain ⟨c, hc, he⟩ := hS.intermediate_value ha hb continuous_norm.continuousOn ⟨hin.le, h⟩
  exact avoid hc he

/-!
Exercise. A path in the plane starts strictly inside and ends strictly
outside the circle of radius r. Show that it touches the circle at some
time. Is any condition on its speed needed?

Hint. Look at a single real function on the time interval.

Solution. The radius at time t is continuous because the path and the norm
are continuous. At times 0 and 1 its values straddle r. The intermediate
value theorem on the connected interval gives a time with radius exactly r.
The path may stop, reverse or cross the circle several times.
-/

theorem path_crosses_circle {a b : ℂ} (γ : Path a b) (ha : ‖a‖ < r) (hb : r < ‖b‖) :
    ∃ t : I, ‖γ t‖ = r := by
  have h : Continuous (fun t : I ↦ ‖γ t‖) := γ.continuous.norm
  obtain ⟨t, _, ht⟩ := isPreconnected_univ.intermediate_value
    (mem_univ (0 : I)) (mem_univ (1 : I)) h.continuousOn
    (show r ∈ Icc ‖γ 0‖ ‖γ 1‖ from ⟨by simpa using ha.le, by simpa using hb.le⟩)
  exact ⟨t, ht⟩

/-!
Theorem. For r positive, the component of any inside point in the complement
of the round circle is the whole open disk.

Proof. Every point in the component is inside by the radius barrier
applied to the component itself.

For the other inclusion, the open disk is convex. The triangle inequality
bounds the norm of (1 − t)z + tw by (1 − t)‖z‖ + t‖w‖, strictly below r
when both endpoints are inside. Segments thus connect all its points.
A separation of the disk would pull back along a segment joining the
two parts to a separation of I. Hence the disk is preconnected, contains
the chosen point and misses the circle. Maximality gives the inclusion.
-/

theorem inside_component (hr : 0 < r) {a : ℂ} (ha : ‖a‖ < r) :
    connectedComponentIn {z : ℂ | ‖z‖ ≠ r} a = {z : ℂ | ‖z‖ < r} := by
  apply Subset.antisymm
  · intro b hb
    exact radius_barrier isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _) (mem_connectedComponentIn ha.ne) hb ha
  · have h : IsConnected {z : ℂ | ‖z‖ < r} := by
      simpa only [Metric.ball, dist_zero_right] using (Metric.isConnected_ball (x := (0 : ℂ)) hr)
    exact h.isPreconnected.subset_connectedComponentIn ha (fun _ hz ↦ LT.lt.ne hz)

/-!
Lemma. When r is nonnegative, the region of radii greater than r is path connected.

Proof. For an exterior point z we have ‖z‖ > r ≥ 0, so z divided by its
norm is a unit direction. Choose arguments α and β separately for the
two endpoint directions, and write a and b for the two radii.

At time t take radius (1 − t)a + tb and angle (1 − t)α + tβ. Multiply
the radius by the unit direction at this angle. This gives a continuous
path between the endpoints, with radius strictly greater than r throughout.
Only two angles were chosen. No continuous choice of argument on the
entire exterior is required. Lean expresses the same construction as
the image of the product of the unit circle and the open ray above r.
-/

theorem outside_paths (hr : 0 ≤ r) : IsPathConnected {z : ℂ | r < ‖z‖} := by
  let F : Circle × ℝ → ℂ := fun v ↦ (v.2 : ℂ) * (v.1 : ℂ)
  have hF : Continuous F :=
    (Complex.continuous_ofReal.comp continuous_snd).mul (continuous_subtype_val.comp continuous_fst)
  have hS : IsPathConnected ((univ : Set Circle) ×ˢ Ioi r) :=
    isPathConnected_univ.prod ((convex_Ioi r).isPathConnected nonempty_Ioi)
  have he : F '' ((univ : Set Circle) ×ˢ Ioi r) = {z : ℂ | r < ‖z‖} := by
    ext z
    constructor
    · rintro ⟨⟨u, t⟩, ht, rfl⟩
      have h : r < t := ht.2
      change r < ‖(t : ℂ) * (u : ℂ)‖
      simpa [norm_mul, abs_of_nonneg (hr.trans h.le)] using h
    · intro hz
      have hn : ‖z‖ ≠ 0 := (hr.trans_lt hz).ne'
      let u : Circle := ⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by simp [hn])⟩
      refine ⟨(u, ‖z‖), ⟨mem_univ _, hz⟩, ?_⟩
      change (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) = z
      exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hn)
  rw [← he]
  exact hS.image hF

/-!
Exercise. Identify the component of an exterior point, allowing r to be zero.

Hint. If a smaller radius occurs, interchange the two points in the barrier lemma.

Solution. Equality with r is already excluded. A smaller radius would force
the original exterior point inside as well. Conversely exterior paths put all
larger radii in that component.
-/

theorem outside_component (hr : 0 ≤ r) {a : ℂ} (ha : r < ‖a‖) :
    connectedComponentIn {z : ℂ | ‖z‖ ≠ r} a = {z : ℂ | r < ‖z‖} := by
  apply Subset.antisymm
  · intro b hb
    have hm : ‖b‖ ≠ r := connectedComponentIn_subset _ _ hb
    rcases hm.lt_or_gt with h | h
    · exact False.elim (ha.not_gt (radius_barrier isPreconnected_connectedComponentIn
        (connectedComponentIn_subset _ _) hb (mem_connectedComponentIn ha.ne') h))
    · exact h
  · exact (outside_paths hr).isConnected.isPreconnected.subset_connectedComponentIn
      ha (fun _ hz ↦ LT.lt.ne' hz)

/-!
Theorem. For a positive radius the complement has exactly two components.
The interior and exterior both occur, and no point in the complement
has a third component.

Proof. The origin lies inside. The real point 2r has norm 2r and lies
outside. Their components are the two regions just computed, which are
distinct since only the first contains zero. Every other point of the
complement has radius strictly less or strictly greater than r. Apply
the corresponding component formula.
-/

theorem exactly_two_components (hr : 0 < r) :
    {C : Set ℂ | ∃ a : ℂ, ‖a‖ ≠ r ∧ connectedComponentIn {z : ℂ | ‖z‖ ≠ r} a = C}
      = {{z : ℂ | ‖z‖ < r}, {z : ℂ | r < ‖z‖}} ∧
    {z : ℂ | ‖z‖ < r} ≠ {z : ℂ | r < ‖z‖} := by
  have hi : ‖(0 : ℂ)‖ < r := by simpa using hr
  have ho : r < ‖((r + r : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (add_pos hr hr)]
    exact lt_add_of_pos_right _ hr
  constructor
  · ext C
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rcases ha.lt_or_gt with h | h
      · exact Or.inl (inside_component hr h)
      · exact Or.inr (outside_component hr.le h)
    · rintro (rfl | rfl)
      · exact ⟨0, hi.ne, inside_component hr hi⟩
      · exact ⟨_, ho.ne', outside_component hr.le ho⟩
  · intro he
    have hz : (0 : ℂ) ∈ {z : ℂ | ‖z‖ < r} := hi
    rw [he] at hz
    exact hi.not_gt hz

/-!
Workshop. What remains of the two regions if the circle shrinks to a point?

Hint. Set the radius to zero in the description of the exterior and check whether
an interior point can exist.

Solution. Every nonzero point has positive norm. The exterior for r equal to
zero therefore coincides with the punctured plane and is path connected.
The open disk has disappeared because no norm is strictly negative.

Scope. The argument computes components for round circles. An arbitrary simple
closed curve need not be a level set of distance from a point.
-/

theorem punctured_plane_paths : IsPathConnected {z : ℂ | z ≠ 0} := by
  simpa only [norm_pos_iff] using outside_paths (r := 0) le_rfl

end Separation

/-!
## 3. Gluing groups along a common part

To compare loops computed in different pieces of a space, record the group H
of a common part, the piece groups Gᵢ and the induced maps φᵢ from H into Gᵢ.
The algebraic construction in the Seifert–van Kampen method is a pushout P.
Take words in letters from the pieces and from H. Allow multiplication within
each group and identify the letter φᵢ(x) with the base letter x. Write jᵢ
and b for the maps to P. Thus jᵢ ∘ φᵢ = b for every i. The relation makes
sense even for a noninjective φᵢ.

Think of a word as a finite list of labelled elements. Multiply words by
concatenation, delete identity letters and merge adjacent letters from
the same group using its multiplication. The quotient allows each move
in either direction, at any position. Reversing a word and inverting
each letter supplies its inverse. To define a homomorphism from P it
therefore suffices to assign images that respect all these moves.

Lemma. Letters that come from one common element agree in any two pieces.

Proof. Replace each letter with the same base letter using the defining relation.
-/

section Gluing

open Monoid.PushoutI

variable {ι H K : Type*} {G : ι → Type*} [Group H] [Group K] [∀ i, Group (G i)]

theorem overlap_agrees (φ : ∀ i, H →* G i) (i j : ι) (x : H) :
    (of i (φ i x) : Monoid.PushoutI φ) = of j (φ j x) := by
  rw [of_apply_eq_base, of_apply_eq_base]

/-!
Theorem. Suppose the family is nonempty. Homomorphisms fᵢ from the pieces
to a target group K that agree on H via a homomorphism k extend uniquely
to P. In symbols, fᵢ ∘ φᵢ = k for each i implies there is exactly one
homomorphism F from P to K with F ∘ jᵢ = fᵢ for all i.

Proof. Replace each letter of a word by its assigned image and multiply in K.
The multiplication relations hold because the assignments are homomorphisms.
The overlap relations hold by the compatibility condition. Evaluation therefore
descends to P. Each base letter also comes from a piece since the index type is
nonempty. Thus every letter has a forced image, which proves uniqueness.
-/

theorem glue_hom [Nonempty ι] (φ : ∀ i, H →* G i)
    (f : ∀ i, G i →* K) (k : H →* K) (h : ∀ i, (f i).comp (φ i) = k) :
    ∃! F : Monoid.PushoutI φ →* K, ∀ i, F.comp (of i) = f i := by
  have he : ∀ i, (lift f k h).comp (of i) = f i := by
    intro i
    exact MonoidHom.ext fun x ↦ lift_of f k h x
  exact ⟨lift f k h, he, fun _ hg ↦ hom_ext_nonempty fun i ↦ (hg i).trans (he i).symm⟩

/-!
Example. If φᵢ(x) is the identity for one index i, then every letter
jⱼ(φⱼ(x)) is the identity in P.

Proof. By overlap, jⱼ(φⱼ(x)) = jᵢ(φᵢ(x)) = jᵢ(1) = 1. The conclusion
concerns images in P. It does not assert that φⱼ(x) is trivial in Gⱼ.
-/

theorem killed_on_one_side (φ : ∀ i, H →* G i) (i j : ι) {x : H}
    (hx : φ i x = 1) : (of j (φ j x) : Monoid.PushoutI φ) = 1 := by
  rw [overlap_agrees φ j i, hx, map_one]

/-!
Exercise. Prove that disagreement at one common element obstructs every extension.

Hint. Apply the proposed extension to the overlap lemma.

Solution. The two letters agree in P, so their images agree. The two required
restrictions identify those images with the incompatible values.
-/

theorem obstruct_gluing (φ : ∀ i, H →* G i) (f : ∀ i, G i →* K)
    (i j : ι) (x : H) (h : f i (φ i x) ≠ f j (φ j x)) :
    ¬ ∃ F : Monoid.PushoutI φ →* K, ∀ i, F.comp (of i) = f i := by
  rintro ⟨F, hF⟩
  apply h
  rw [← hF i, ← hF j, MonoidHom.comp_apply, MonoidHom.comp_apply, overlap_agrees φ i j]

/-!
Exercise. Suppose there is at least one piece. Can you decide whether the
maps extend uniquely without being given a separate map k from H?

Hint. Compare every composite with the composite for one chosen index.

Solution. If there is an extension then disagreement at any x would contradict
the obstruction just proved. Conversely, assume pairwise agreement for every
x. Choose an index j and define k by first applying φⱼ and then fⱼ. This is
a homomorphism, and pointwise agreement gives equality of each composite
with k. The universal property now supplies the unique extension.
-/

theorem gluing_iff_agreement [Nonempty ι] (φ : ∀ i, H →* G i)
    (f : ∀ i, G i →* K) :
    (∃! F : Monoid.PushoutI φ →* K, ∀ i, F.comp (of i) = f i) ↔
      ∀ i j x, f i (φ i x) = f j (φ j x) := by
  constructor
  · intro h i j x
    by_contra hn
    exact obstruct_gluing φ f i j x hn h.exists
  · intro h
    obtain ⟨j⟩ := ‹Nonempty ι›
    exact glue_hom φ f ((f j).comp (φ j)) (fun i ↦ MonoidHom.ext (h i j))

/-!
Workshop. If every piece retracts onto the base group, can gluing collapse
two distinct base elements?

Hint. Try to extend all retractions to a single left inverse for the glued map.

Solution. Assign the identity on H to the base letters. All retractions agree
with that assignment. The word construction gives an extension even for an
empty family, since we have fixed the base map explicitly. This extension is
a left inverse L to b. In particular, if b(x) = b(y), then
x = L(b(x)) = L(b(y)) = y.

Scope. This chapter proves the algebraic universal property and its consequences.
Identifying P with the fundamental group of an open cover requires a separate
topological subdivision argument.
-/

theorem common_part_survives (φ : ∀ i, H →* G i) (r : ∀ i, G i →* H)
    (h : ∀ i, (r i).comp (φ i) = MonoidHom.id H) : Function.Injective (base φ) := by
  have hl : Function.LeftInverse (lift r (MonoidHom.id H) h) (base φ) :=
    fun x ↦ lift_base r (MonoidHom.id H) h x
  exact hl.injective

/-!
Exercise. Assume each φᵢ has a left inverse rᵢ. Can an element coming
from H vanish in the pushout without already being the identity in H?

Hint. Compare with the image of the identity under the base map.

Solution. Rewrite the letter from the piece as the corresponding base
letter. If it equals the identity then the base letters for x and 1 agree.
Injectivity proved in the workshop forces x = 1. Conversely both maps
preserve the identity. This explains why the earlier collapse example
requires different hypotheses for a nonidentity x.
-/

theorem common_letter_trivial_iff (φ : ∀ i, H →* G i) (r : ∀ i, G i →* H)
    (h : ∀ i, (r i).comp (φ i) = MonoidHom.id H) (i : ι) (x : H) :
    (of i (φ i x) : Monoid.PushoutI φ) = 1 ↔ x = 1 := by
  rw [of_apply_eq_base]
  constructor
  · intro he
    exact common_part_survives φ r h (he.trans (map_one (base φ)).symm)
  · rintro rfl
    exact map_one _

end Gluing

/-!
## 4. A square with paired edges

Build the square model of a torus by identifying opposite sides in the same
coordinate direction. Write q for projection. The quotient topology declares
a set open precisely when its inverse image under q is open. Lean's quotient
identifies the points required by the relation called Seam.
The horizontal pairing fixes the first coordinate and changes the second
from 0 to 1. The vertical pairing fixes the second and changes the first
from 0 to 1. The relation lists these moves in one direction. Equality
of classes allows their reverses and finite chains as well.
-/

inductive Seam : I × I → I × I → Prop
  | horizontal (t : I) : Seam (t, 0) (t, 1)
  | vertical (t : I) : Seam (0, t) (1, t)

abbrev GluedSquare := Quot Seam

def sew : I × I → GluedSquare := Quot.mk Seam

/-!
Lemma. Both pairs of opposite edges have the same image point by point.

Proof. A generating identification gives equality of quotient classes.
Apply it once with fixed first coordinate and once with fixed second coordinate.
-/

theorem opposite_edges (t : I) :
    sew (t, 0) = sew (t, 1) ∧ sew (0, t) = sew (1, t) :=
  ⟨Quot.sound (.horizontal t), Quot.sound (.vertical t)⟩

/-!
Example. The two diagonal corners represent a single point.

Proof. Move from the lower left to the upper left using the horizontal
pairing. The vertical pairing there reaches the upper right.
-/

theorem corner_diagonal : sew (0, 0) = sew (1, 1) :=
  (opposite_edges 0).1.trans (opposite_edges 1).2

/-!
Theorem. A continuous function on the square descends uniquely to a continuous
function on the sewn surface if and only if it agrees on both pairs of edges.

Proof. A function on classes must assign equal values to equal classes. For the
converse, set g(q(s,t)) = f(s,t). The two compatibilities make this
well-defined on generators, hence on chains of identifications. Pulling an open
set back to the square gives an open set by continuity of the original function.
The quotient topology gives continuity on the surface. Every class has a
representative, so no second function with these values can differ.
-/

theorem descends_exactly {Y : Type*} [TopologicalSpace Y] {f : I × I → Y}
    (hf : Continuous f) :
    (∃! g : GluedSquare → Y, Continuous g ∧ g ∘ sew = f) ↔
      ∀ t : I, f (t, 0) = f (t, 1) ∧ f (0, t) = f (1, t) := by
  constructor
  · rintro ⟨g, ⟨_, rfl⟩, _⟩ t
    exact ⟨congrArg g (opposite_edges t).1, congrArg g (opposite_edges t).2⟩
  · intro h
    let g : GluedSquare → Y := Quot.lift f (by
      intro a b hab
      cases hab with
      | horizontal t => exact (h t).1
      | vertical t => exact (h t).2)
    have hq : IsQuotientMap sew := isQuotientMap_quot_mk
    refine ⟨g, ⟨hq.continuous_iff.mpr hf, rfl⟩, ?_⟩
    intro k hk
    funext y
    obtain ⟨x, rfl⟩ := hq.surjective y
    exact congrFun hk.2 x

/-!
Exercise. Does the first coordinate alone give a function to I on the quotient?

Hint. Test the bottom corners.

Solution. A descended function would take the common point q(0,0) = q(1,0)
to both 0 and 1. These are distinct in I. Even a discontinuous function
on the quotient cannot do this.
-/

theorem first_coordinate_obstructed :
    ¬ ∃ g : GluedSquare → I, g ∘ sew = Prod.fst := by
  rintro ⟨g, h⟩
  have he : (0 : I) = 1 :=
    (congrFun h (0, 0)).symm.trans ((congrArg g (opposite_edges 0).2).trans (congrFun h (1, 0)))
  exact zero_ne_one he

/-!
Workshop. Show that the surface is compact and path connected.

Hint. Start with the closed square. Which two properties survive a continuous
surjection?

Solution. The closed interval is compact and path connected. Its square is
compact by the finite product theorem and paths can be taken coordinatewise.
Projection is continuous and onto. Pull an open cover back to the square
and take a finite subcover. Surjectivity ensures the corresponding original
sets cover the quotient. For representatives u and v, take a path α in the
square between them. The projected path q ∘ α starts at q(u) and ends at q(v).

Scope. These pairings give a single surface. The next argument identifies
that surface explicitly with the torus. Other side pairings can give
different quotients.
-/

theorem square_surface_properties : CompactSpace GluedSquare ∧ PathConnectedSpace GluedSquare := by
  have hq : IsQuotientMap sew := isQuotientMap_quot_mk
  let _ : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
  exact ⟨hq.surjective.compactSpace hq.continuous,
    hq.surjective.pathConnectedSpace hq.continuous⟩

/-!
Exercise. Suppose a function on I takes the same value at 0 and 1.
Show that it also takes the same value at any two points of I whose
residues modulo one agree. The target needs no topology.

Hint. Replace every occurrence of 1 by 0 to work in the half-open interval.

Solution. A point strictly below 1 already represents its own residue.
Replace 1 by 0. This preserves both the residue and the function value.
Two such representatives differ by an integer of absolute value less than
one, hence coincide. Their function values therefore agree.
-/

theorem ends_determine_residue {Y : Type*} (f : I → Y) (hf : f 0 = f 1)
    {s t : I} (h : ((s : ℝ) : AddCircle (1 : ℝ)) = (t : ℝ)) : f s = f t := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have rep (u : I) : ∃ v : I, (v : ℝ) ∈ Ico (0 : ℝ) (0 + 1) ∧
      ((v : ℝ) : AddCircle (1 : ℝ)) = (u : ℝ) ∧ f v = f u := by
    rcases u.2.2.lt_or_eq with hu | hu
    · exact ⟨u, ⟨u.2.1, by simpa using hu⟩, rfl, rfl⟩
    · have he : u = 1 := Subtype.ext hu
      subst u
      exact ⟨0, by simp, (AddCircle.coe_period (1 : ℝ)).symm, hf⟩
  obtain ⟨a, ha, ea, fa⟩ := rep s
  obtain ⟨b, hb, eb, fb⟩ := rep t
  have he : a = b := Subtype.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico ha hb).mp
    (ea.trans (h.trans eb.symm)))
  exact fa.symm.trans ((congrArg f he).trans fb)

/-!
Theorem. The square with these two edge pairings is homeomorphic to the
product of two unit circles.

Proof. Send each coordinate to its residue modulo one. The resulting pair
is continuous and has equal values on both pairs of opposite edges, so it
descends to a continuous map from the quotient. Each residue has a
representative t with 0 ≤ t < 1. Choosing one in each coordinate proves
surjectivity.

Suppose two representatives have the same pair of residues. Keeping the
second coordinate fixed, apply the exercise to the quotient projection as
a function of the first coordinate. This lets us change the first coordinate
without changing the class. Repeat for the second coordinate. The two
classes agree, proving injectivity even at the corners.

A continuous bijection from a compact space to a Hausdorff space is a
homeomorphism. Indeed any closed subset of the source is compact, so its
image is compact and hence closed in the target. Thus inverse images of
closed sets under the inverse are closed. Apply this to our map and
identify each period-one circle with the unit circle by the angle 2πt.
Chapter 11 computes the fundamental group of the resulting product.
-/

theorem sewn_square_is_torus : Nonempty (GluedSquare ≃ₜ Circle × Circle) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let c : I → AddCircle (1 : ℝ) := fun t ↦ ((t : ℝ) : AddCircle (1 : ℝ))
  have hc : Continuous c := (AddCircle.continuous_mk' (1 : ℝ)).comp continuous_subtype_val
  have he : c 0 = c 1 := (AddCircle.coe_period (1 : ℝ)).symm
  have hs : Function.Surjective c := by
    intro x
    let a := AddCircle.equivIco (1 : ℝ) 0 x
    have hu : (a : ℝ) < 1 := by simpa using a.2.2
    exact ⟨⟨a, a.2.1, hu.le⟩, AddCircle.coe_equivIco⟩
  let F : I × I → AddCircle (1 : ℝ) × AddCircle (1 : ℝ) := fun z ↦ (c z.1, c z.2)
  have hF : Continuous F := (hc.comp continuous_fst).prodMk (hc.comp continuous_snd)
  obtain ⟨g, ⟨hg, hgf⟩, _⟩ := (descends_exactly hF).mpr (by intro t; simp [F, he])
  have hgq (a b : I) : g (sew (a, b)) = (c a, c b) := congrFun hgf (a, b)
  have hq : Function.Surjective sew := (show IsQuotientMap sew from isQuotientMap_quot_mk).surjective
  have hinj : Function.Injective g := by
    intro x y hxy
    obtain ⟨⟨s,t⟩, rfl⟩ := hq x
    obtain ⟨⟨u,v⟩, rfl⟩ := hq y
    rw [hgq, hgq, Prod.mk.injEq] at hxy
    exact (ends_determine_residue (s := s) (t := u) (fun z ↦ sew (z, t)) (opposite_edges t).2 hxy.1).trans
      (ends_determine_residue (s := t) (t := v) (fun z ↦ sew (u, z)) (opposite_edges u).1 hxy.2)
  have hsurj : Function.Surjective g := by
    rintro ⟨x, y⟩
    obtain ⟨a, rfl⟩ := hs x
    obtain ⟨b, rfl⟩ := hs y
    exact ⟨sew (a, b), hgq a b⟩
  let _ : CompactSpace GluedSquare := square_surface_properties.1
  let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hinj, hsurj⟩) hg
  let u := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
  exact ⟨e.trans (u.prodCongr u)⟩

/-!
## 5. Which coverings are the same?

A covering p from E to X has a neighborhood of each base point whose inverse
image splits into pairwise disjoint open sheets mapped homeomorphically
to the neighborhood. Such an open neighborhood is called evenly covered.
The fiber over x consists of all e with p(e) = x. Empty fibers are allowed.

A lift of f through p is a continuous F satisfying p ∘ F = f. For coverings
p and q over X, mark a and b with p(a) = q(b) = x. A pointed map from
the first covering to the second is a continuous F with F(a) = b and
q ∘ F = p. The induced map on π₁ projects each loop. Its range is the
covering subgroup at the marked point. The Lean operation mapOfEq uses
the specified base point equalities to place both subgroups in π₁(X,x).

Lemma. Lifts from a preconnected space agreeing at one point are equal.

Proof. Near any point, use an evenly covered neighborhood. By continuity each
lift stays locally in the sheet containing its value. If the sheets agree,
injectivity there forces equality. Distinct sheets give inequality nearby.
The equality set and its complement are both open. The former contains our
point, so the latter must be empty.
-/

section Covers

open FundamentalGroup

variable {X A E D : Type*} [TopologicalSpace X] [TopologicalSpace A]
  [TopologicalSpace E] [TopologicalSpace D] {p : E → X} {q : D → X}

theorem agree_at_one_point [PreconnectedSpace A] (hp : IsCoveringMap p) (f g : C(A, E))
    (h : p ∘ f = p ∘ g) (a : A) (ha : f a = g a) : f = g :=
  DFunLike.coe_injective (hp.eq_of_comp_eq f.continuous g.continuous h a ha)

/-!
Example. A deck transformation is a homeomorphism of E commuting with p.
On a preconnected covering space, a deck transformation fixing a point is
the identity.

Proof. Compare it with the identity as two lifts of p. They agree at the
fixed point. The lemma gives equality everywhere.
-/

theorem deck_fixed_point [PreconnectedSpace E] (hp : IsCoveringMap p)
    (g : deck p) (e : E) (he : g.val e = e) : g = 1 := by
  have h : (⇑g.val : E → E) = id :=
    hp.eq_of_comp_eq g.val.continuous continuous_id g.property e he
  exact Subtype.ext (Homeomorph.ext (fun x ↦ congrFun h x))

/-!
Lemma. A pointed map from E to D over X implies inclusion of the corresponding
subgroup images. Here the two projections need only be continuous.

Proof. Choose a loop representing an element of the first image. Apply the
pointed map to that loop. It is now based at the chosen point in D, and
projecting it gives the original projected loop because the diagram commutes.
-/

theorem subgroup_inclusion (P : C(E, X)) (Q : C(D, X)) {x : X} {a : E} {b : D}
    (ha : P a = x) (hb : Q b = x) (F : C(E, D)) (hF : F a = b) (hc : Q.comp F = P) :
    (mapOfEq P ha).range ≤ (mapOfEq Q hb).range := by
  subst P
  subst b
  rintro _ ⟨γ, rfl⟩
  refine ⟨map F a γ, ?_⟩
  rw [mapOfEq_apply, mapOfEq_apply]
  apply CategoryTheory.End.ext
  exact congrArg (fun l : Path.Homotopic.Quotient (Q (F a)) (Q (F a)) ↦
    l.cast hb.symm hb.symm) Path.Homotopic.Quotient.map_comp.symm

/-!
A space is locally path connected if every open neighborhood of a point
contains a path-connected open neighborhood of that point. Chapter 9
proves the lifting results used below. Chapter 10 states the general
version of the lifting criterion for maps into the base.

Theorem. Suppose p and q are coverings and E is path connected and locally
path connected. Inclusion of the subgroup for p at a in that for q at b
gives a unique pointed map over X.

Proof. For y in E choose a path α from a to y. Project by p and lift through
q starting at b. Define F(y) to be the endpoint. The constant path gives
F(a) = b, and taking endpoints gives q(F(y)) = p(y).

For a second choice β, follow α then reverse β. Its projection represents
a class in the image for q by inclusion. That projection is homotopic
with fixed endpoints to the projection of a loop at b. By homotopy
lifting its lift from b must therefore end at b. Reverse the second
part of this lift. It lifts the projection of β starting at b and ends at
F(y). Uniqueness proves independence of the path.

Choose an open neighborhood of p(y) evenly covered by q. By local path
connectedness choose a path-connected open neighborhood of y inside
its inverse image under p. For points there, continue α by paths within
this smaller neighborhood. Their projections lift in the one sheet
containing F(y). Thus F locally equals p followed by a continuous inverse
sheet map. Finally, any two such lifts agree at a, so they agree everywhere.
-/

theorem map_of_inclusion [PathConnectedSpace E] [LocallyPathConnectedSpace E]
    (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    {x : X} {a : E} {b : D} (ha : p a = x) (hb : q b = x)
    (h : (mapOfEq ⟨p, hp.continuous⟩ ha).range ≤ (mapOfEq ⟨q, hq.continuous⟩ hb).range) :
    ∃! f : C(E, D), f a = b ∧ q ∘ f = p := by
  subst x
  apply hq.existsUnique_continuousMap_lifts_of_range_le (f := ⟨p, hp.continuous⟩) hb
  refine le_trans ?_ h
  rintro _ ⟨γ, rfl⟩
  refine ⟨γ, ?_⟩
  rw [mapOfEq_apply]
  apply CategoryTheory.End.ext
  exact Path.Homotopic.Quotient.cast_rfl_rfl _

/-!
Exercise. Suppose pointed maps exist in both directions between path-connected
covering spaces and commute with the projections to X. Show that they give a
homeomorphism over the base.

Hint. Compare each composite with the identity as lifts of one projection.

Solution. Write f and g for the two maps. The composite g ∘ f fixes a
and projects by p to p, so g ∘ f = id on E. Likewise f ∘ g fixes b and
projects by q to q, so f ∘ g = id on D. In each case uniqueness applies
because a path-connected space is preconnected. Both original maps are
continuous, hence they are inverse homeomorphisms.
-/

theorem inverse_lifts [PathConnectedSpace E] [PathConnectedSpace D]
    (hp : IsCoveringMap p) (hq : IsCoveringMap q) (a : E) (b : D)
    (f : C(E, D)) (g : C(D, E))
    (hf : f a = b ∧ q ∘ f = p) (hg : g b = a ∧ p ∘ g = q) :
    ∃ h : E ≃ₜ D, h a = b ∧ q ∘ h = p := by
  have hl : g.comp f = ContinuousMap.id E :=
    agree_at_one_point hp _ _
      (funext fun x ↦ (congrFun hg.2 (f x)).trans (congrFun hf.2 x)) a
      (by change g (f a) = a; rw [hf.1, hg.1])
  have hr : f.comp g = ContinuousMap.id D :=
    agree_at_one_point hq _ _
      (funext fun x ↦ (congrFun hf.2 (g x)).trans (congrFun hg.2 x)) b
      (by change f (g b) = b; rw [hg.1, hf.1])
  exact ⟨⟨⟨f, g, DFunLike.congr_fun hl, DFunLike.congr_fun hr⟩, f.continuous, g.continuous⟩, hf⟩

/-!
Workshop. Classify two given pointed coverings whose total spaces are path
connected and locally path connected. Mark a and b with p(a) = q(b) = x.
Show that the coverings are equivalent by a map carrying a to b exactly
when their covering subgroups in π₁(X,x) coincide.

Hint. Translate equality of subgroups into two inclusions. Use each inclusion to
build a lift.

Solution. A homeomorphism and its inverse give opposite inclusions by the
subgroup lemma. Conversely, use equality as two inclusions, construct lifts
both ways and apply the exercise. The chosen points matter in both directions.

Scope. This is an equivalence test for given coverings. It leaves out the
existence problem of constructing a covering for an arbitrary subgroup.
-/

theorem pointed_classification [PathConnectedSpace E] [LocallyPathConnectedSpace E]
    [PathConnectedSpace D] [LocallyPathConnectedSpace D]
    (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    {x : X} {a : E} {b : D} (ha : p a = x) (hb : q b = x) :
    (∃ h : E ≃ₜ D, h a = b ∧ q ∘ h = p) ↔
      (mapOfEq ⟨p, hp.continuous⟩ ha).range = (mapOfEq ⟨q, hq.continuous⟩ hb).range := by
  constructor
  · rintro ⟨h, hab, hqf⟩
    refine le_antisymm
      (subgroup_inclusion ⟨p, hp.continuous⟩ ⟨q, hq.continuous⟩ ha hb ⟨h, h.continuous⟩ hab
        (DFunLike.coe_injective hqf)) ?_
    refine subgroup_inclusion ⟨q, hq.continuous⟩ ⟨p, hp.continuous⟩ hb ha
      ⟨h.symm, h.symm.continuous⟩ (h.symm_apply_eq.mpr hab.symm) ?_
    ext y
    simpa using (congrFun hqf (h.symm y)).symm
  · intro h
    obtain ⟨f, hf, _⟩ := map_of_inclusion hp hq ha hb h.le
    obtain ⟨g, hg, _⟩ := map_of_inclusion hq hp hb ha h.ge
    exact inverse_lifts hp hq a b f g hf hg

/-!
Exercise. Suppose two points a and b lie above the same base point in
one path-connected, locally path-connected covering space. When does a
deck transformation carry a to b? How many can do so?

Hint. Compare the same covering with itself using two different marked
points. Apply uniqueness to any two proposed transformations.

Solution. Treat the covering as both source and target of the pointed
classification. A homeomorphism over the base is precisely a deck
transformation. One carrying a to b exists exactly when the two subgroups
agree. Two such maps agree at a, and the lift uniqueness lemma then gives
equality everywhere. Hence whenever one exists it is unique.
-/

theorem deck_orbit_criterion [PathConnectedSpace E] [LocallyPathConnectedSpace E]
    (hp : IsCoveringMap p) {x : X} {a b : E} (ha : p a = x) (hb : p b = x) :
    (∃! g : deck p, g.val a = b) ↔
      (mapOfEq ⟨p, hp.continuous⟩ ha).range = (mapOfEq ⟨p, hp.continuous⟩ hb).range := by
  rw [← pointed_classification hp hp ha hb]
  constructor
  · rintro ⟨g, hg, _⟩
    exact ⟨g.val, hg, g.property⟩
  · rintro ⟨g, hg, hproj⟩
    refine ⟨⟨g, hproj⟩, hg, ?_⟩
    intro k hk
    have he := hp.eq_of_comp_eq k.val.continuous g.continuous
      ((show p ∘ k.val = p from k.property).trans hproj.symm) a (hk.trans hg.symm)
    exact Subtype.ext (Homeomorph.ext (fun u ↦ congrFun he u))

end Covers

/-!
## 6. Trees and the count of independent loops

A simple graph joins distinct vertices by undirected edges, at most one per
pair. A walk is a finite list of vertices with consecutive vertices adjacent.
A path has no repeated vertices. A cycle is a closed walk of length at
least three with no repetitions except the final return to its start.
A forest has no cycle. A tree is a nonempty forest in which every two
vertices can be joined by a walk. A spanning tree T uses all
vertices of G and only edges of G. In Lean this last condition is T ≤ G for
graphs on the same type. Each edge left outside the tree is a chord.
We count these chords here. The first two results also apply to infinite
graphs.

Theorem. Any acyclic collection of edges in a connected graph extends to a
spanning tree.

Proof. Partially order all acyclic extensions in G by edge inclusion. Every
nonempty chain has an acyclic union, since a cycle would use finitely many
edges and hence already occur in a member. The original collection handles
the empty chain. Zorn's lemma gives a maximal extension. If disconnected, a
walk in G between components supplies a first edge between components. Adding
it creates no cycle, since deleting that edge from a proposed cycle
would give a path between the two previously distinct components.
This contradicts maximality.
-/

section Trees

variable {V : Type*} {G T S : SimpleGraph V}

theorem extend_forest (hG : G.Connected) (hS : S.IsAcyclic) (h : S ≤ G) :
    ∃ T : SimpleGraph V, S ≤ T ∧ T ≤ G ∧ T.IsTree :=
  hG.exists_isTree_le_of_le_of_isAcyclic h hS

/-!
Lemma. Each pair of vertices in a tree determines a unique path.

Proof. Shorten a connecting walk by removing portions between repeated
vertices. Each deletion shortens a finite walk, so the process terminates.
If there were two distinct paths with these endpoints, take their first
divergence. Follow one until its first subsequent meeting with the other,
which occurs at the latest at the common endpoint. The two internally
disjoint portions make a forbidden cycle. For equal endpoints only the
zero-length path has no repeated vertices.
-/

theorem unique_tree_path (hT : T.IsTree) (a b : V) :
    ∃! w : T.Walk a b, w.IsPath :=
  (SimpleGraph.isTree_iff_existsUnique_path.mp hT).2 a b

/-!
Lemma. A finite tree has one fewer edge than vertex.

Proof. A one-vertex tree has no edges. Otherwise the endpoint of a longest
path has only one neighbor. Another neighbor would extend the path or close
a cycle. Delete this leaf and its edge. The remaining graph is a tree because
no path between surviving vertices needs the leaf. Induction removes one
edge and one vertex at a time.
-/

theorem tree_balance [Finite V] (hT : T.IsTree) :
    T.edgeSet.ncard + 1 = Nat.card V :=
  hT.ncard_edgeSet_add_one

/-!
Theorem. In a finite graph with a spanning tree, let c count chords, V
vertices and E edges. Then c + V = E + 1.

Proof. Partition the edges into tree edges and the rest. Substitute the
tree balance in the resulting sum. Each remaining edge closes a loop with
the unique tree path between its endpoints.
-/

theorem chord_balance [Finite V] (h : T ≤ G) (ht : T.IsTree) :
    (G.edgeSet \ T.edgeSet).ncard + Nat.card V = G.edgeSet.ncard + 1 := by
  have he := ncard_sdiff_add_ncard_of_subset (SimpleGraph.edgeSet_mono h)
  rw [← tree_balance ht, ← Nat.add_assoc, he]

/-!
Exercise. In a finite graph could choosing a different spanning tree leave
fewer edges outside it?

Hint. Add the vertex count on both sides.

Solution. Both sums equal the edge count plus one. Cancel the common summand.
-/

theorem choice_independent [Finite V] (h : T ≤ G) (ht : T.IsTree)
    (k : S ≤ G) (hs : S.IsTree) :
    (G.edgeSet \ T.edgeSet).ncard = (G.edgeSet \ S.edgeSet).ncard :=
  Nat.add_right_cancel ((chord_balance h ht).trans (chord_balance k hs).symm)

/-!
Example. A connected graph on four vertices has five edges. For instance,
draw a square and add a single diagonal. How many edges remain outside
any spanning tree?

Proof. Write c for the number of unused edges. The balance gives c + 4
equal to 5 + 1, so c is 2. In the drawing, retaining three consecutive
sides of the square leaves the fourth side and the diagonal.
-/

theorem four_vertices_five_edges [Finite V] (h : T ≤ G) (ht : T.IsTree)
    (hv : Nat.card V = 4) (he : G.edgeSet.ncard = 5) :
    (G.edgeSet \ T.edgeSet).ncard = 2 := by
  have hb := chord_balance h ht
  rw [hv, he] at hb
  omega

/-!
Exercise. Prove that a finite graph with a spanning tree is itself a
tree exactly when there are no edges outside that spanning tree.

Hint. A set of edges of a finite graph has cardinality zero exactly when
it is empty. For the reverse implication, compare edge sets directly.

Solution. If the graph is a tree, apply the balance for a tree to the
whole graph and cancel the vertex count in the chord formula. Conversely,
if the count is zero the difference of the edge sets is empty. Together
with the spanning inclusion this makes the edge sets equal. An undirected
simple graph is determined by its edges, so the original graph is the tree.
-/

theorem no_chords_iff_tree [Finite V] (h : T ≤ G) (ht : T.IsTree) :
    (G.edgeSet \ T.edgeSet).ncard = 0 ↔ G.IsTree := by
  constructor
  · intro hn
    have he : G.edgeSet \ T.edgeSet = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp hn
    have hsub : G.edgeSet ⊆ T.edgeSet := by
      intro e heG
      by_contra heT
      have hbad : e ∈ G.edgeSet \ T.edgeSet := ⟨heG, heT⟩
      rw [he] at hbad
      exact hbad
    have heq : G = T := le_antisymm (SimpleGraph.edgeSet_subset_edgeSet.mp hsub) h
    rw [heq]
    exact ht
  · intro hg
    have hb := chord_balance h ht
    rw [tree_balance hg] at hb
    omega

/-!
Workshop. Suppose a second finite graph has k times as many vertices and k
times as many edges. Both graphs have spanning trees. If the first graph
has n + 1 edges outside its tree, find the number for the second.

Hint. Write the edge count as the size of a spanning tree plus the number of
unused edges, then multiply by k.

Solution. The first balance says that the total edge count is the vertex
count plus n. Multiply by k. In the second balance the two copies of k times
the vertex count cancel, leaving kn + 1. Keeping the last one separate is
essential when the first graph has just one edge outside the tree. In
that case n = 0 and the second graph again has one chord. A tree as
the first graph is excluded by the assumption c = n + 1.

Scope. This proves the counting step used for finite graph coverings. The
two scaling laws are explicit hypotheses. The geometric realization of a
graph and the identification of its fundamental group require further work.
-/

theorem scaled_chords [Finite V] {W : Type*} [Finite W] {G' T' : SimpleGraph W}
    (h : T ≤ G) (ht : T.IsTree) (h' : T' ≤ G') (ht' : T'.IsTree) {k n : ℕ}
    (hv : Nat.card W = k * Nat.card V) (he : G'.edgeSet.ncard = k * G.edgeSet.ncard)
    (hn : (G.edgeSet \ T.edgeSet).ncard = n + 1) :
    (G'.edgeSet \ T'.edgeSet).ncard = k * n + 1 := by
  have hb := chord_balance h ht
  rw [hn] at hb
  have hd : G.edgeSet.ncard = Nat.card V + n := by omega
  have hc := chord_balance h' ht'
  rw [hv, he, hd, Nat.mul_add] at hc
  omega

/-!
Exercise. The first graph has four vertices and five edges. In a second
graph both counts double. Assume both graphs admit spanning trees.
Find the two chord counts and check the scaling formula.

Hint. Reuse the earlier example before choosing n.

Solution. The first count is 2, so n = 1. With k = 2 the formula gives
2 · 1 + 1 = 3. The balances are 2 + 4 = 5 + 1 and 3 + 8 = 10 + 1.
-/

theorem doubled_four_vertex_count [Finite V] {W : Type*} [Finite W]
    {G' T' : SimpleGraph W} (h : T ≤ G) (ht : T.IsTree)
    (h' : T' ≤ G') (ht' : T'.IsTree) (hv : Nat.card V = 4) (he : G.edgeSet.ncard = 5)
    (hv' : Nat.card W = 2 * Nat.card V) (he' : G'.edgeSet.ncard = 2 * G.edgeSet.ncard) :
    (G.edgeSet \ T.edgeSet).ncard = 2 ∧ (G'.edgeSet \ T'.edgeSet).ncard = 3 := by
  have hc := four_vertices_five_edges h ht hv he
  exact ⟨hc, scaled_chords (n := 1) h ht h' ht' hv' he' hc⟩

end Trees

/-!
## 7. Deforming an entire family of maps

A clock can change the speed of a journey without changing its route. If a
traveller pauses at the start, the two paths usually have different values
at the same instant. What justifies ignoring the pause? We need to vary the
clock continuously while keeping the starting and finishing points fixed.

Two maps from X to Y are homotopic when a continuous function of time and
input traces the first at time zero and the second at time one. The notation
H(X,Y) below refers to the set of homotopy classes. Showing this set has
one member requires existence as well as equality of every pair. In
particular, the absence of a map would make the pairwise condition vacuous.
For paths write s for the journey parameter and t for deformation time.
The two edges at s equal to zero and one stay fixed. The other two edges
of the square record the old and new paths.

Lemma. Homotopy of maps and endpoint-preserving homotopy of paths are
equivalence relations.

Proof. Keeping the map still gives reflexivity. Replacing t by 1 − t
reverses a homotopy. For transitivity run two deformations on consecutive
half intervals. At the common time they agree on every input, so the closed
pasting rule proves continuity. To see the rule, pull a closed set back
on each half. Both inverse images are closed in their closed halves and
hence closed in the whole space. Their finite union is closed. The same
operations preserve fixed endpoints.
-/

section Deforming

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem deformation_relations (x y : X) :
    Equivalence (@ContinuousMap.Homotopic X Y _ _) ∧ Equivalence (@Path.Homotopic X _ x y) :=
  ⟨ContinuousMap.Homotopic.equivalence, Path.Homotopic.equivalence⟩

/-!
Lemma. Concatenation respects path homotopy in both arguments.

Proof. At each deformation time concatenate the current two paths. On the
first half use the first homotopy at twice the path parameter. On the second
use the second at twice the parameter minus one. Their common endpoint stays
fixed throughout, so pasting gives a continuous square.
-/

theorem path_homotopy_respects_composition {x y z : X}
    {p p' : Path x y} {q q' : Path y z} (hp : p.Homotopic p') (hq : q.Homotopic q') :
    (p.trans q).Homotopic (p'.trans q') :=
  hp.hcomp hq

/-!
Theorem. Concatenating three paths in either order of association gives
homotopic paths.

Proof. The first schedule gives the three paths durations 1/4, 1/4 and
1/2. The other gives them 1/2, 1/4 and 1/4. Use a single route that
runs each path for a third of the time. For each schedule make a clock
by linearly joining its breakpoints to the route times 0, 1/3, 2/3 and 1.
The weighted average of the two clocks with weights 1 − t and t is
continuous, stays in I and fixes both ends. Evaluating the route at this
average gives the desired homotopy.
-/

theorem path_associativity {w x y z : X} (p : Path w x) (q : Path x y) (r : Path y z) :
    ((p.trans q).trans r).Homotopic (p.trans (q.trans r)) :=
  Path.Homotopic.trans_assoc p q r

/-!
Lemma. Constant paths act as units on both sides. A path followed by its
reverse, in either order, contracts to the appropriate constant.

Proof. A pause before a path uses the clock max(0, 2s − 1). A pause
afterwards uses min(2s, 1). Interpolate either clock with s as above.
For an outward and return trip evaluate the path at
(1 − t) min(2s, 2 − 2s). Both endpoints always use parameter zero.
At t equal to one the whole journey has shrunk to its starting point.
Apply the same argument to the reversed path for the other contraction.
-/

theorem path_unit_inverse {x y : X} (p : Path x y) :
    ((Path.refl x).trans p).Homotopic p ∧ (p.trans (Path.refl y)).Homotopic p ∧
      (p.trans p.symm).Homotopic (Path.refl x) ∧ (p.symm.trans p).Homotopic (Path.refl y) :=
  ⟨Path.Homotopic.refl_trans p, Path.Homotopic.trans_refl p,
    Path.Homotopic.trans_symm p, Path.Homotopic.symm_trans p⟩

/-!
Exercise. Two paths from x to y continue along the same road r to z.
If the resulting journeys are homotopic fixing endpoints, can we cancel
the common road? Prove the converse as well.

Hint. After reaching z, turn around and return to y.

Solution. Append the reverse of r to each journey. The homotopy extends
using the stationary deformation of the return trip. Reassociate each
journey so that the last two pieces form the excursion along r and back.
Contract that excursion, then remove the final pause. This identifies the
original paths. Conversely, concatenate a given deformation of the paths
with the stationary deformation of r.
-/

theorem cancel_common_road {x y z : X} (p q : Path x y) (r : Path y z) :
    (p.trans r).Homotopic (q.trans r) ↔ p.Homotopic q := by
  have undo (u : Path x y) : ((u.trans r).trans r.symm).Homotopic u :=
    (path_associativity u r r.symm).trans
      (((Path.Homotopic.refl u).hcomp (path_unit_inverse r).2.2.1).trans
        (path_unit_inverse u).2.1)
  exact ⟨fun h ↦ (undo p).symm.trans ((h.hcomp (.refl r.symm)).trans (undo q)),
    fun h ↦ h.hcomp (.refl r)⟩

/-!
Exercise. Given homotopic maps f and f′ from X to Y and homotopic maps
g and g′ from Y to Z, deform g after f into g′ after f′.

Hint. Use the same time variable in the two deformations.

Solution. Send (t,x) to (t,F(t,x)), then apply the second homotopy G.
Both maps are continuous. Substitution at zero gives g after f, and at
one gives g′ after f′.
-/

theorem simultaneous_deformation {f f' : C(X, Y)} {g g' : C(Y, Z)}
    (hf : f.Homotopic f') (hg : g.Homotopic g') :
    (g.comp f).Homotopic (g'.comp f') :=
  hg.comp hf

/-!
A space is contractible when the identity deforms to a constant map. We
write SingleClass X Y when H(X,Y) has exactly one member. The definition
exhibits a representative and requires all maps to be homotopic to it.
-/

def SingleClass (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] : Prop :=
  ∃ g : C(X, Y), ∀ f : C(X, Y), f.Homotopic g

/-!
Workshop. Contract both the interval and the line. In the next three
steps use this idea to count homotopy classes of maps.

Hint. Move all inputs to the same point at the same time.

Solution. At time t multiply each coordinate by 1 − t. This continuous
operation begins with the identity and finishes at zero. On the interval,
multiplication by a number between zero and one keeps each input between
zero and one. The same formula works on the whole line.
-/

theorem interval_line_contract : ContractibleSpace I ∧ ContractibleSpace ℝ :=
  ⟨(convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩, inferInstance⟩

/-!
Lemma. Every contractible space is path connected.

Proof. A contraction supplies a center and hence a point of the space.
Each point travels to the center along a continuous path. Follow one such
path and then reverse a second to join any prescribed pair.
-/

theorem contraction_connects [ContractibleSpace X] : PathConnectedSpace X :=
  inferInstance

/-!
Lemma. For a contractible target Y and any source X, H(X,Y) has one member.

Proof. Choose a contraction of Y to y. Applying it to the output of f
deforms every map f into the same constant map with value y. This constant
map also exhibits a representative, including when X is empty.
-/

theorem into_contractible (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [ContractibleSpace Y] : SingleClass X Y := by
  obtain ⟨y, hy⟩ := id_nullhomotopic Y
  exact ⟨ContinuousMap.const X y, fun f ↦ hy.comp (.refl f)⟩

/-!
Theorem. For a contractible source X and path-connected target Y, H(X,Y)
has one member.

Proof. Choose a contraction of X to x and a point y in Y. Apply the
contraction before f. This deforms f to the constant map with value f(x),
which can still depend on f. A path from f(x) to y supplies the remaining
deformation, independent of the input. All maps now end at the same
constant map. This explains the need for a nonempty target.
-/

theorem from_contractible (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [ContractibleSpace X] [PathConnectedSpace Y] : SingleClass X Y := by
  obtain ⟨x, hx⟩ := id_nullhomotopic X
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  refine ⟨ContinuousMap.const X y, fun f ↦ ?_⟩
  have hc : f.Homotopic (ContinuousMap.const X (f x)) :=
    (ContinuousMap.Homotopic.refl f).comp hx
  let p := PathConnectedSpace.somePath (f x) y
  exact hc.trans ⟨⟨⟨fun z ↦ p z.1, p.continuous.comp continuous_fst⟩,
    fun _ ↦ p.source, fun _ ↦ p.target⟩⟩

/-!
Exercise. Let i include X in Y and let r take Y back to X with r after i
equal to the identity. If Y contracts, must X contract?

Hint. Follow the contraction in Y and apply r to each frame.

Solution. The composite of i, the contraction and r begins at the
identity of X and ends at the constant map whose value is r applied to
the center in Y. Both surrounding maps are continuous, so this is a
contraction. We record the actual deformation to a constant.
-/

theorem retract_has_contraction [ContractibleSpace Y] (i : C(X, Y)) (r : C(Y, X))
    (h : r.comp i = ContinuousMap.id X) :
    ∃ x : X, (ContinuousMap.id X).Homotopic (ContinuousMap.const X x) := by
  obtain ⟨y, hy⟩ := id_nullhomotopic Y
  have hc : (r.comp i).Homotopic (ContinuousMap.const X (r y)) :=
    (ContinuousMap.Homotopic.refl r).comp (hy.comp (.refl i))
  exact ⟨r y, h ▸ hc⟩

/-!
Exercise. Compute H(X,I) for an arbitrary X and H(I,Y) for path-connected Y.

Hint. The interval can occur on either side of the mapping problem.

Solution. In the first case move every output to zero along an interval
segment. In the second shrink the time interval to its left endpoint, then
move the resulting constant value to a chosen point of Y. Each calculation
produces one class, with a constant representative.

Scope. Homotopies of maps in these exercises are free to move endpoints.
Requiring endpoints to stay fixed can change the answer, as the winding
calculation in Chapter 1 demonstrates.
-/

theorem interval_classes (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace Y] : SingleClass X I ∧ SingleClass I Y := by
  let _ : ContractibleSpace I := interval_line_contract.1
  exact ⟨into_contractible X I, from_contractible I Y⟩

end Deforming

/-!
## 8. Changing the base point and the space

A change of starting point and a change of space are two different
operations. Walking to another point lets us transport loops back and
forth. Mapping the whole space into a second one may erase a loop.
A retraction gives a way to rule out such erasure.

The fundamental group is built out of paths whose two endpoints agree.
A simply connected space is path connected and every loop contracts with
its base point fixed. A star-shaped set contains a point c such that all
segments joining c to its other points lie in the set. Convexity would
require every pair of points to have that property. Explicitly, the
segment from u to v consists of the points (1 − t)u + tv for t in I.
When using Lean we include the center in the hypotheses because an empty
set would satisfy a condition quantified over all its members.

Lemma. Any two paths between the same endpoints in a simply connected
space are homotopic.

Proof. Follow the first path and then return along the second. Contract
that loop. Append the second path on the right, and cancel the return
trip with the outward trip using Chapter 7. This identifies the two paths.
-/

section Based

open CategoryTheory

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem paths_in_simple_space [SimplyConnectedSpace X] {x y : X} (p q : Path x y) :
    p.Homotopic q :=
  SimplyConnectedSpace.paths_homotopic p q

/-!
Example. Any two plane-valued continuous maps with the same domain
are homotopic.

Proof. Send (t,x) to (1 − t)f(x) + tg(x). Addition and scalar
multiplication are continuous. At times zero and one the formula gives
the proposed maps. Equivalently, contract both maps to the origin and
reverse the second contraction.
-/

theorem plane_maps (f g : C(X, ℝ × ℝ)) : f.Homotopic g := by
  obtain ⟨_, h⟩ := into_contractible X (ℝ × ℝ)
  exact (h f).trans (h g).symm

/-!
Lemma. In a convex subset of a real normed vector space, two paths with
the same endpoints are homotopic relative to those endpoints.

Proof. The preceding interpolation now uses x as the path parameter.
Convexity keeps every intermediate point in the subset. Each common
endpoint stays fixed because the two coefficients sum to one. In Lean,
the starting point witnesses nonemptiness, so we may instead contract
the entire subset to that point and use simple connectedness.
-/

theorem paths_in_convex {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : Set V} (ha : Convex ℝ A) {x y : A} (p q : Path x y) : p.Homotopic q := by
  let _ : ContractibleSpace A := ha.contractibleSpace ⟨x, x.property⟩
  exact paths_in_simple_space p q

/-!
Exercise. Exhibit a star-shaped set that fails to be convex.

Hint. Cross two straight lines and examine a midpoint.

Solution. The coordinate axes in the plane are star-shaped at zero.
Any segment from zero to an axis point has a zero coordinate throughout.
The points (1,0) and (0,1) belong to the union. Their midpoint
(1/2, 1/2) lies on neither axis.
-/

theorem crossed_axes :
    ∃ S : Set (ℝ × ℝ), (0 : ℝ × ℝ) ∈ S ∧ StarConvex ℝ 0 S ∧ ¬ Convex ℝ S := by
  let S := {p : ℝ × ℝ | p.1 = 0 ∨ p.2 = 0}
  refine ⟨S, Or.inl rfl, ?_, ?_⟩
  · intro y hy a b _ _ _
    rcases hy with h | h <;> simp [S, h]
  · intro h
    have hc := h (show ((1, 0) : ℝ × ℝ) ∈ S from Or.inr rfl)
      (show ((0, 1) : ℝ × ℝ) ∈ S from Or.inl rfl)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    norm_num [S] at hc

/-!
Exercise. Prove that a star-shaped subset of any real normed vector
space containing its center is simply connected.

Hint. Follow the base point during a contraction.

Solution. The deformation sending v to (1 − t)v + tc stays in the set
and ends at c. It gives paths to c, so the set is path connected. When
we apply it to a loop based at x, the base point moves. At time t attach
the segment from x to the current base point before the deformed loop
and its reverse afterwards. Fixed thirds of the time interval suffice.
Initially this adds two removable pauses. Finally only a retraced segment
and a pause remain, which contract by Chapter 7.
-/

theorem star_simple {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : Set V} {c : V} (hc : c ∈ A) (ha : StarConvex ℝ c A) :
    SimplyConnectedSpace A := by
  let _ : ContractibleSpace A := ha.contractibleSpace ⟨c, hc⟩
  infer_instance

/-!
Theorem. A path p from x to y gives an isomorphism between the two
fundamental groups.

Proof. A loop at x becomes a loop at y by travelling backwards to x along
p, running the loop, then returning along p. For two loops the intermediate
trip cancels, so multiplication is preserved. Transport along the reverse
path undoes the construction on either side. The two inserted excursions
are exactly the retracings contracted in Chapter 7.
-/

noncomputable def change_basepoint {x y : X} (p : Path x y) :
    FundamentalGroup X x ≃* FundamentalGroup X y :=
  FundamentalGroup.fundamentalGroupMulEquivOfPath p

/-!
Theorem. At any two points of a path-connected space the fundamental
groups are isomorphic.

Proof. Choose a connecting path and apply the construction above. The
conclusion asserts existence. It does not specify which connecting path to use.
-/

theorem fundamental_group_independent_of_basepoint [PathConnectedSpace X] (x y : X) :
    Nonempty (FundamentalGroup X x ≃* FundamentalGroup X y) :=
  ⟨FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x y⟩

/-!
A continuous map f sends a loop based at x to the loop obtained by
applying f at each time, now based at f(x). Applying f to a homotopy
preserves the endpoint condition, so this acts on classes. It preserves
products because f acts on values while the two clocks act on time.
The symbol f∗ denotes this induced group homomorphism.

Lemma. The identity map induces the identity on the fundamental group.

Proof. Choose a representative loop. Applying the identity leaves all
its values unchanged. Equal loops give equal classes.
-/

theorem induced_identity (x : X) (a : FundamentalGroup X x) :
    FundamentalGroup.map (ContinuousMap.id X) x a = a := by
  change End.of ((FundamentalGroupoid.map (ContinuousMap.id X)).map a.asHom) = a
  apply End.ext
  change a.toPath.map (ContinuousMap.id X) = a.toPath
  induction a.toPath using Path.Homotopic.Quotient.ind with
  | mk p =>
    rw [← Path.Homotopic.Quotient.mk_map]
    congr 1

/-!
Theorem. The induced homomorphism for g after f is g∗ after f∗, with
intermediate base point f(x).

Proof. For a loop p the two procedures both produce the value g(f(p(t)))
at time t. The paths agree at all times and represent the same class.
-/

theorem induced_composition (f : C(X, Y)) (g : C(Y, Z)) (x : X) (a : FundamentalGroup X x) :
    FundamentalGroup.map (g.comp f) x a =
      FundamentalGroup.map g (f x) (FundamentalGroup.map f x a) := by
  apply End.ext
  exact Path.Homotopic.Quotient.map_comp

/-!
Workshop. Suppose i includes a space as a retract and r takes the larger
space back, with r after i equal to the identity. Prove that i induces
an injection on fundamental groups.

Hint. Keep the point i(x) as the base point in the larger space.

Solution. The induced composite is the identity by the theorem. If two
classes have equal images under i, applying r recovers their equality.
The equality r(i(x)) = x identifies the final base point with the one
we started from.
-/

theorem retract_induced_injective (i : C(X, Y)) (r : C(Y, X))
    (h : r.comp i = ContinuousMap.id X) (x : X) :
    Function.Injective (FundamentalGroup.map i x) := by
  have hi : Function.Injective (FundamentalGroup.map (r.comp i) x) := by
    rw [h]
    intro a b hab
    exact (induced_identity x a).symm.trans (hab.trans (induced_identity x b))
  intro a b hab
  apply hi
  rw [induced_composition, induced_composition, hab]

/-!
Exercise. Suppose r after i is the identity on X. Prove that r induces
a surjection from the group based at i(x).

Hint. To lift a loop in X, use i.

Solution. For a given class a take its image i∗(a) in the larger space.
Applying r∗ now gives a because r after i is the identity. The endpoint
equality r(i(x)) = x identifies the groups used in this argument.
-/

theorem retract_induced_surjective (i : C(X, Y)) (r : C(Y, X))
    (h : r.comp i = ContinuousMap.id X) (x : X) :
    Function.Surjective (FundamentalGroup.map r (i x)) := by
  have hs : Function.Surjective (FundamentalGroup.map (r.comp i) x) := by
    rw [h]
    exact fun a ↦ ⟨a, induced_identity x a⟩
  intro b
  obtain ⟨a, ha⟩ := hs b
  exact ⟨FundamentalGroup.map i x a, (induced_composition i r x a).symm.trans ha⟩

/-!
Exercise. The graph of a continuous function f from X to Y is drawn
inside X × Y by sending u to (u,f(u)). Can this map erase the distinction
between two based loop classes? Does every class in X arise by projecting
a loop based at (x,f(x))?

Hint. Project the graph onto the first coordinate.

Solution. Projection after drawing the graph returns u itself. The two
preceding results give injectivity for the graph map and surjectivity for
projection. For a concrete lift of a loop p take (p(t), f(p(t))).

Scope. These are one-sided conclusions. They require neither a contraction
of Y nor a choice of paths between arbitrary points in Y.
-/

theorem graph_and_projection (f : C(X, Y)) (x : X) :
    Function.Injective (FundamentalGroup.map ((ContinuousMap.id X).prodMk f) x) ∧
    Function.Surjective (FundamentalGroup.map ContinuousMap.fst (x, f x)) :=
  ⟨retract_induced_injective ((ContinuousMap.id X).prodMk f) ContinuousMap.fst rfl x,
   retract_induced_surjective ((ContinuousMap.id X).prodMk f) ContinuousMap.fst rfl x⟩

end Based

/-!
## 9. From local sheets to lifted paths

Try to follow a square root as a point travels once around the unit circle.
Nearby points always have compatible choices of root. Will the root at the
finish equal the one at the start? To answer we must distinguish a local
choice from a choice around the entire circle.

An open set U is evenly covered by p if its full preimage is a disjoint
union of open sets, called sheets, each mapped homeomorphically onto U.
For a covering map every base point has such a neighborhood. The fiber
at x is the set of all points mapping to x. A sheet contains exactly one
point above each point of U. We allow an empty union of sheets and specify
surjectivity separately when every point must have a preimage.

Lemma. A covering projection is continuous and open. Here an open map
sends every open set to an open set.

Proof. Each point has a sheet neighborhood on which projection is a
homeomorphism to an open set. This proves continuity locally. Intersect
an open set with the sheets, take its open images and unite them.
-/

section LiftingLab

variable {E X A D : Type*} [TopologicalSpace E] [TopologicalSpace X]
  [TopologicalSpace A] [TopologicalSpace D]

theorem covering_is_open_and_continuous {p : E → X} (hp : IsCoveringMap p) :
    IsOpenMap p ∧ Continuous p :=
  ⟨hp.isOpenMap, hp.continuous⟩

/-!
Lemma. Each fiber is discrete, meaning every subset is open in the fiber.

Proof. Each point of the fiber has an open sheet meeting that fiber only
at the given point. Thus every singleton is relatively open. A union of
such singletons is relatively open too, including the empty union.
-/

theorem covering_fiber_discrete {p : E → X} (hp : IsCoveringMap p) (x : X) :
    DiscreteTopology (p ⁻¹' {x}) :=
  (hp x).discreteTopology_fiber

/-!
Theorem. Restricting a covering projection to the full preimage of a
subspace again gives a covering projection.

Proof. Intersect each evenly covered open set with the subspace and
each sheet with its inverse image. The original homeomorphisms restrict
to homeomorphisms between these relatively open pieces.
-/

theorem covering_restriction {p : E → X} (hp : IsCoveringMap p) (S : Set X) :
    IsCoveringMap (S.restrictPreimage p) :=
  hp.restrictPreimage S

/-!
Lemma. Restricting any surjection to the full preimage of a subset gives
a surjection onto that subset.

Proof. Take a point of the subset. Any preimage supplied by surjectivity
already belongs to the required full preimage. This uses only sets.
-/

omit [TopologicalSpace E] [TopologicalSpace X] in
theorem onto_restriction {p : E → X} (hs : Function.Surjective p) (S : Set X) :
    Function.Surjective (S.restrictPreimage p) := by
  intro x
  obtain ⟨e, he⟩ := hs x.val
  exact ⟨⟨e, show p e ∈ S from he.symm ▸ x.property⟩, Subtype.ext he⟩

/-!
Example. The angle map from the line to the unit circle is an onto covering.

Proof. An open arc of angular width less than one turn admits a continuous
angle coordinate. Its inverse image is the union of copies of that interval,
translated by integer multiples of 2π. They are disjoint sheets. Every
unit complex number has an argument, proving surjectivity.
-/

theorem angle_cover : IsCoveringMap Circle.exp ∧ Function.Surjective Circle.exp :=
  ⟨Circle.isCoveringMap_exp, Circle.exp_surjective⟩

/-!
Exercise. Prove that every positive integer power on the unit circle
is a surjective covering.

Hint. Divide angular coordinates by the exponent.

Solution. Over a sufficiently short arc choose a continuous argument θ.
The inverse branches for exponent n have angles (θ + 2πj) divided by n
for j from zero to n − 1. Distinct indices give disjoint sheets, and
any solution must be on one of them because equal angles modulo a turn
differ by an integer multiple of 2π. Each branch is continuous and inverts
the power map on its open arc. This proves surjectivity as well. We need
a positive exponent because the zeroth power is constant.
-/

theorem power_cover (n : ℕ) [NeZero n] :
    IsCoveringMap (fun z : Circle ↦ z ^ n) ∧ Function.Surjective (fun z : Circle ↦ z ^ n) :=
  ⟨(Circle.isQuotientCoveringMap_npow n).isCoveringMap,
    (Circle.isQuotientCoveringMap_npow n).surjective⟩

/-!
Example. Squaring on the circle is a surjective covering.

Proof. Take n equal to two. The two inverse branches have angles θ/2
and θ/2 + π. They differ by a half turn.
-/

theorem square_cover :
    IsCoveringMap (fun z : Circle ↦ z ^ 2) ∧ Function.Surjective (fun z : Circle ↦ z ^ 2) :=
  power_cover 2

/-!
Lemma. A path has a unique lift once a point over its starting value is chosen.

Proof. The preimages of evenly covered neighborhoods cover the interval.
Choose at each time a radius so that the relative open interval of
twice that radius lies in one member of the cover. The intervals of the
original radii cover I. Take a finite subcover by compactness and choose
a mesh smaller than the least selected radius. On each mesh interval
the left endpoint belongs to some selected interval. The whole piece
then lies inside the corresponding doubled interval by the triangle
inequality. On the first piece invert the
sheet containing the chosen point. At each subsequent breakpoint the
previous endpoint selects the next sheet. Pasting gives continuity and
the agreement lemma of Chapter 5 proves uniqueness.
-/

theorem unique_path_lift {p : E → X} (hp : IsCoveringMap p)
    (γ : C(I, X)) (e : E) (h : γ 0 = p e) :
    ∃! Γ : C(I, E), p ∘ Γ = γ ∧ Γ 0 = e :=
  ⟨hp.liftPath γ e h, ⟨hp.liftPath_lifts γ e h, hp.liftPath_zero γ e h⟩,
    fun _ hΓ ↦ (hp.eq_liftPath_iff' h).mpr hΓ⟩

/-!
Exercise. Lift the path with angle 2πt through the squaring map, starting
at the unit point. Find the endpoint and decide whether the lift closes.

Hint. Halve the continuously varying angle, including at the final time.

Solution. The path with angle πt is continuous, starts at 1 and squares
to the given path by addition of angles. Uniqueness forces every lift
starting at 1 to be this one. At t equal to one its angle is π, the point
opposite 1. Yet the projected endpoint has angle 2π and is 1. This gives
a closed journey whose lift has distinct endpoints.
-/

theorem half_turn_lift :
    ∃! Γ : C(I, Circle), (∀ t : I, (Γ t) ^ 2 = Circle.exp (2 * Real.pi * (t : ℝ))) ∧
      Γ 0 = 1 := by
  let L : C(I, Circle) := ⟨fun t ↦ Circle.exp (Real.pi * (t : ℝ)),
    Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)⟩
  have he (t : I) : (L t) ^ 2 = Circle.exp (2 * Real.pi * (t : ℝ)) := by
    change Circle.exp (Real.pi * (t : ℝ)) ^ 2 = _
    rw [pow_two, ← Circle.exp_add, mul_assoc, two_mul]
  have hz : L 0 = 1 := by simp [L]
  refine ⟨L, ⟨he, hz⟩, ?_⟩
  intro Γ hΓ
  exact agree_at_one_point square_cover.1 Γ L
    (funext fun t ↦ (hΓ.1 t).trans (he t).symm) 0 (hΓ.2.trans hz.symm)

/-!
Lemma. Every lift in the exercise starts at 1, ends at the half turn and
fails to close, even though its projection returns to 1.

Proof. Compare it with the path of angle πt using the uniqueness just
proved. At the final time substitute t equal to one and use the facts
that the exponential at π differs from 1 and at 2π equals 1.
-/

theorem half_turn_endpoint (Γ : C(I, Circle))
    (h : ∀ t : I, (Γ t) ^ 2 = Circle.exp (2 * Real.pi * (t : ℝ))) (h₀ : Γ 0 = 1) :
    Γ 1 = Circle.exp Real.pi ∧ Γ 1 ≠ Γ 0 ∧ (Γ 1) ^ 2 = 1 := by
  let L : C(I, Circle) := ⟨fun t ↦ Circle.exp (Real.pi * (t : ℝ)),
    Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)⟩
  have he : Γ = L := by
    apply half_turn_lift.unique ⟨h, h₀⟩
    refine ⟨fun t ↦ ?_, by simp [L]⟩
    change Circle.exp (Real.pi * (t : ℝ)) ^ 2 = _
    rw [pow_two, ← Circle.exp_add, mul_assoc, two_mul]
  have h₁ : Γ 1 = Circle.exp Real.pi := by simp [he, L]
  exact ⟨h₁, by rw [h₁, h₀]; exact Circle.exp_pi_ne_one, by simpa using h 1⟩

/-!
Theorem. A continuously parametrized family of paths lifts uniquely from
a continuous family of initial points.

Proof. Lift each path separately. Near one fixed parameter use a finite
subdivision as above. Each closed time segment is compact. To keep it
above one evenly covered neighborhood, choose around each of its times
a product of a time interval and a parameter neighborhood mapping there.
Finitely many such intervals cover the segment. Intersect their parameter
neighborhoods. Throughout this intersection the entire segment still maps
into that same evenly covered neighborhood. Continuity of the initial data lets
us restrict to parameters that start on the chosen sheet. On this first
piece the lift is a continuous inverse sheet applied to the family. Its
endpoint varies continuously, so repeat this restriction finitely often
and paste. Uniqueness holds path by path.
-/

theorem unique_homotopy_lift {p : E → X} (hp : IsCoveringMap p)
    (H : C(I × A, X)) (f : C(A, E)) (h : ∀ a, H (0, a) = p (f a)) :
    ∃! G : C(I × A, E), p ∘ G = H ∧ ∀ a, G (0, a) = f a :=
  ⟨hp.liftHomotopy H f h, ⟨hp.liftHomotopy_lifts H f h, hp.liftHomotopy_zero H f h⟩,
    fun G hG ↦ (hp.eq_liftHomotopy_iff' h G).mpr hG⟩

/-!
Theorem. Paths homotopic relative to their endpoints have lifts that
end together and are themselves homotopic relative to the endpoints,
provided their initial points coincide.

Proof. Lift the homotopy from one lifted path. Its two endpoint tracks
are continuous maps of an interval into discrete fibers and hence
constant. The final lifted path therefore has the prescribed starting
point. Uniqueness identifies it with the other lift.
-/

theorem lift_deformation {p : E → X} (hp : IsCoveringMap p)
    {a b : C(I, X)} (h : a.HomotopicRel b {0, 1}) (e : E)
    (ha : a 0 = p e) (hb : b 0 = p e) :
    hp.liftPath a e ha 1 = hp.liftPath b e hb 1 ∧
      (hp.liftPath a e ha).HomotopicRel (hp.liftPath b e hb) {0, 1} :=
  ⟨hp.liftPath_apply_one_eq_of_homotopicRel h e ha hb,
    hp.homotopicRel_liftPath h e ha hb⟩

/-!
Exercise. Show that following two compatible lifted paths in succession
lifts the concatenation of their projections.

Hint. The covering map acts on the output of the path. The clock changes
only its input.

Solution. At each time in the first half, projection of the concatenation
evaluates the first projected path at twice that time. In the second half
the same argument uses the second path at twice the time minus one.
The common endpoint makes these formulas agree at the join.
-/

theorem concatenate_lifts {p : E → X} (hp : IsCoveringMap p) {a b c : E}
    (α : Path a b) (β : Path b c) :
    (α.trans β).map hp.continuous = (α.map hp.continuous).trans (β.map hp.continuous) := by
  exact Path.map_trans α β hp.continuous

/-!
Workshop. Prove that the covering projection induces an injection of
fundamental groups.

Hint. Lift the homotopy between projected loops.

Solution. If projected loops are homotopic, lift their deformation from
the common starting point. The endpoint argument makes the original
loops homotopic, proving injectivity.
-/

open CategoryTheory

theorem covering_injective_on_loops {p : E → X} (hp : IsCoveringMap p) (e : E) :
    Function.Injective (FundamentalGroup.map ⟨p, hp.continuous⟩ e) := by
  intro a b h
  apply End.ext
  exact hp.injective_path_homotopic_map e e (congrArg End.asHom h)

/-!
Exercise. Show that a path class transports its initial fiber bijectively
to its final fiber. Call this endpoint map the transport along the class.

Hint. Travel back along the same route.

Solution. From each starting point take the endpoint of the unique lift.
This depends only on the class by the homotopy lifting result. The reversed
lift projects to the reversed path. Uniqueness therefore shows that
transport along the reverse takes each endpoint back to its start.
Interchange the two paths to get the other inverse law.
-/

theorem covering_endpoint_bijection {p : E → X} (hp : IsCoveringMap p) {x y : X}
    (γ : Path.Homotopic.Quotient x y) : Function.Bijective (hp.monodromy γ) :=
  hp.monodromy_bijective γ

/-!
Exercise. Let a and b be endpoint-preserving homotopy classes of paths
from x to y. Starting at e over x, follow a representative of a and
return along the reverse of a representative of b. Prove that the lift closes exactly
when the lifts of a and b from e have the same endpoint.

Hint. Apply the return transport to both endpoints.

Solution. Transport along the concatenation is the composite of the two
transports, since we can concatenate lifts. Following b and its reverse
returns e to itself. Thus equality after applying the return transport
is exactly the closure test. Cancel the return transport by injectivity.

Scope. Transport requires a chosen path, with no global connectedness
assumption. The test compares lifts with the same starting point.
-/

theorem return_test {p : E → X} (hp : IsCoveringMap p) {x y : X}
    (a b : Path.Homotopic.Quotient x y) (e : p ⁻¹' {x}) :
    hp.monodromy (a.trans b.symm) e = e ↔ hp.monodromy a e = hp.monodromy b e := by
  have cancel : hp.monodromy b.symm (hp.monodromy b e) = e := by
    simpa only [Path.Homotopic.Quotient.trans_symm, hp.monodromy_refl, id_eq] using
      (hp.monodromy_trans_apply b b.symm e).symm
  rw [hp.monodromy_trans_apply]
  exact ⟨fun h ↦ (covering_endpoint_bijection hp b.symm).1 (h.trans cancel.symm),
    fun h ↦ by rw [h, cancel]⟩

end LiftingLab

/-!
## 10. Detecting holes and comparing covers

A loop downstairs acts on the fiber by endpoint transport, called monodromy.
Now hold one starting point fixed and vary the loop. The set of possible
endpoints measures how much of the covering space can be reached.
For the square covering, Chapter 9 exhibited a loop moving the point 1.
Here we will see why no single continuous choice of square root can work
on the entire circle.

Theorem. If the total space is path connected, endpoint transport from a
fixed starting point reaches every point of the target fiber. This also
works for distinct base endpoints x and y. In that case the target fiber
can be empty, and surjectivity makes no existence claim about its points.

Proof. Join the initial point upstairs to the requested point. Project
that path. Its unique lift from the selected start is the original path,
so the projected class has the desired endpoint. If there is no point
over y, a path from x to y would lift from our fixed start, giving just
such a point. Both sets in the surjectivity assertion are then empty.
-/

section Holes

open CategoryTheory FundamentalGroup Function

variable {X Y E D A : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace E] [TopologicalSpace D] [TopologicalSpace A]

theorem covering_endpoint_surjective {p : E → X} (hp : IsCoveringMap p) [PathConnectedSpace E]
    {x y : X} (e : p ⁻¹' {x}) :
    Function.Surjective (fun γ : Path.Homotopic.Quotient x y ↦ hp.monodromy γ e) := by
  intro z
  let Γ := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath e.val z.val)
  let γ := (Γ.map ⟨p, hp.continuous⟩).cast e.property.symm z.property.symm
  refine ⟨γ, hp.monodromy_eq_of_map_eq Γ ?_⟩
  exact ((Path.Homotopic.Quotient.cast_cast (Γ.map ⟨p, hp.continuous⟩)
    e.property.symm z.property.symm e.property z.property).trans
      (Path.Homotopic.Quotient.cast_rfl_rfl _)).symm

/-!
Lemma. A loop class fixes a point of the fiber exactly when the class
belongs to the image of the fundamental group based at that point.

Proof. A lift that ends where it starts represents a loop upstairs.
Its projection recovers the original class. Conversely choose a loop
representing a preimage class. By uniqueness its projection lifts back
to that loop. The endpoint is unchanged by a based homotopy.
-/

set_option backward.isDefEq.respectTransparency.types false in
theorem monodromy_fixed_iff_induced_range {p : E → X} (hp : IsCoveringMap p)
    {x : X} (e : p ⁻¹' {x}) (γ : FundamentalGroup X x) :
    hp.monodromy γ.toPath e = e ↔ γ ∈ (mapOfEq ⟨p, hp.continuous⟩ e.property).range := by
  constructor
  · intro h
    refine ⟨.of ((hp.liftPathQuotient γ.toPath e).cast rfl (congrArg Subtype.val h.symm)), ?_⟩
    rw [mapOfEq_apply, Path.Homotopic.Quotient.map_cast, IsCoveringMap.map_liftPathQuotient]
    aesop
  · rintro ⟨a, rfl⟩
    refine hp.monodromy_eq_of_map_eq a.toPath ?_
    rw [mapOfEq_apply]
    change a.toPath.map ⟨p, hp.continuous⟩ =
      ((a.toPath.map ⟨p, hp.continuous⟩).cast e.property.symm e.property.symm).cast
        e.property e.property
    exact ((Path.Homotopic.Quotient.cast_cast _ e.property.symm e.property.symm
      e.property e.property).trans (Path.Homotopic.Quotient.cast_rfl_rfl _)).symm

/-!
The covering subgroup at e is the image of the induced homomorphism
from the fundamental group upstairs based at e. For a map f and point a,
the induced subgroup consists of the images of loops based at a. The
condition p(e) = f(a) puts these subgroups inside the same group.

Lemma. If a continuous lift F with F(a) = e exists, then the induced
subgroup of f is contained in the covering subgroup at e.

Proof. Given a loop based at a, apply F to obtain a loop based at e.
Project it by p. Because p after F is f, the projected loop represents
the required image class. This direction uses no connectedness.
-/

theorem induced_range_le_of_lift {p : E → X} (hp : IsCoveringMap p)
    {f : C(A, X)} {a : A} {e : E} (he : p e = f a)
    (F : C(A, E)) (hFa : F a = e) (hF : p ∘ F = f) :
    (map f a).range ≤ (mapOfEq ⟨p, hp.continuous⟩ he).range := by
  have hcomp : (⟨p, hp.continuous⟩ : C(E, X)).comp F = f := DFunLike.coe_injective hF
  subst e
  subst f
  rintro _ ⟨γ, rfl⟩
  refine ⟨map F a γ, ?_⟩
  apply CategoryTheory.End.ext
  rw [mapOfEq_apply]
  change ((γ.toPath.map F).map ⟨p, hp.continuous⟩).cast rfl rfl =
    γ.toPath.map ((⟨p, hp.continuous⟩ : C(E, X)).comp F)
  rw [Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.map_comp]

/-!
A locally path-connected space has arbitrarily small open path-connected
neighborhoods around every point.

Theorem. Let A be path connected and locally path connected. Take a
continuous map f from A to the base and points a and e with p(e) = f(a).
A unique lift carrying a to e exists if and only if the induced subgroup
of f at a lies in the covering subgroup at e.

Proof. The lemma gives necessity. For sufficiency, join a to the
argument by a path, lift its image from e and take the endpoint. Traverse
one choice and return along the reverse of another. The projected loop
belongs to the subgroup by hypothesis, so its lift closes. The return
test of Chapter 9 gives equality of the two proposed endpoints.

For continuity, fix a point and choose a path-connected open neighborhood
of it mapping inside an evenly covered set. Reach nearby arguments by
first travelling to the fixed point and then moving inside this neighborhood.
The lift of that last piece stays in the sheet selected at the fixed point.
Thus our formula is locally f followed by one continuous inverse sheet.
Uniqueness follows from agreement at a, by Chapter 5.
-/

theorem lifting_criterion [PathConnectedSpace A] [LocallyPathConnectedSpace A]
    {p : E → X} (hp : IsCoveringMap p) {f : C(A, X)} {a : A} {e : E} (he : p e = f a) :
    (∃! F : C(A, E), F a = e ∧ p ∘ F = f) ↔
      (map f a).range ≤ (mapOfEq ⟨p, hp.continuous⟩ he).range := by
  refine ⟨fun ⟨F, hF, _⟩ ↦ induced_range_le_of_lift hp he F hF.1 hF.2, ?_⟩
  exact hp.existsUnique_continuousMap_lifts_of_range_le he

/-!
Example. For a simply connected, locally path-connected source every
choice of compatible marked points works.

Proof. Every source loop contracts, so its image is the identity class,
which lies in every subgroup. Apply the lifting criterion.
-/

theorem simply_connected_lift [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]
    {p : E → X} (hp : IsCoveringMap p) (f : C(A, X)) (a : A) (e : E)
    (he : p e = f a) : ∃! F : C(A, E), F a = e ∧ p ∘ F = f :=
  hp.existsUnique_continuousMap_lifts f a e he

/-!
Exercise. Let the total space be path connected and the base simply
connected. Show that the covering projection itself is a homeomorphism.

Hint. Compare the endpoints of paths starting at the same point upstairs.

Solution. Choose a point upstairs. To reach any base point lift a path to
it from the chosen projection. For injectivity, take two points of one
fiber and connect them upstairs. The projected loop contracts and therefore
its lift has the same endpoint as the constant lift. Thus the original
two points coincide. An open continuous bijection has continuous inverse.
-/

theorem simple_base_homeomorphism [PathConnectedSpace E] [SimplyConnectedSpace X]
    {p : E → X} (hp : IsCoveringMap p) : IsHomeomorph p := by
  have hs : Function.Surjective p := by
    obtain ⟨a⟩ := (inferInstance : Nonempty E)
    intro x
    let γ := PathConnectedSpace.somePath (p a) x
    exact ⟨hp.liftPath γ a γ.source 1, (congrFun (hp.liftPath_lifts γ a γ.source) 1).trans γ.target⟩
  have hi : Function.Injective p := by
    intro a b hab
    let u : p ⁻¹' {p a} := ⟨a, rfl⟩
    let v : p ⁻¹' {p a} := ⟨b, hab.symm⟩
    obtain ⟨γ, hγ⟩ := covering_endpoint_surjective hp u v
    have hr : γ = Path.Homotopic.Quotient.refl (p a) := Subsingleton.elim _ _
    change hp.monodromy γ u = v at hγ
    rw [hr, hp.monodromy_refl] at hγ
    exact congrArg Subtype.val hγ
  exact ⟨hp.continuous, hp.isOpenMap, hi, hs⟩

/-!
Exercise. A section is a continuous map s from the base to the total
space with p(s(x)) = x for all x. Prove that a covering with a nonempty
preconnected total space and such a section is a homeomorphism.

Hint. Compare the identity of the total space with s after p. Where
can you be sure they agree?

Solution. Choose u upstairs. The point s(p(u)) is fixed by s after p
because p after s is the identity. Both maps project to p. Uniqueness
from that single point forces s after p to be the identity everywhere.
The section now gives both inverse laws. Equivalently, p is a continuous
open bijection.
-/

theorem covering_with_section [PreconnectedSpace E] [Nonempty E]
    {p : E → X} (hp : IsCoveringMap p) (s : C(X, E)) (hs : ∀ x, p (s x) = x) :
    IsHomeomorph p := by
  obtain ⟨u⟩ := (inferInstance : Nonempty E)
  have he : (fun v ↦ s (p v)) = id :=
    hp.eq_of_comp_eq (s.continuous.comp hp.continuous) continuous_id
      (funext fun v ↦ hs (p v)) (s (p u)) (congrArg s (hs (p u)))
  have hl : LeftInverse s p := fun v ↦ congrFun he v
  have hr : RightInverse s p := hs
  exact ⟨hp.continuous, hp.isOpenMap, hl.injective, hr.surjective⟩

/-!
Example. There is no continuous choice of square root on the unit circle.

Proof. Such a choice would give a section of the square covering. Its
total space is path connected because the real line maps onto it by the
continuous angle map. The preceding exercise would make squaring injective.
Yet 1 and the half turn are distinct, and both square to 1.
-/

theorem no_continuous_square_root :
    ¬ ∃ s : C(Circle, Circle), ∀ z, (s z) ^ 2 = z := by
  rintro ⟨s, hs⟩
  have h := covering_with_section square_cover.1 s hs
  apply Circle.exp_pi_ne_one
  apply h.bijective.1
  change (Circle.exp Real.pi) ^ 2 = (1 : Circle) ^ 2
  rw [pow_two, ← Circle.exp_add, ← two_mul, Circle.exp_two_pi, one_pow]

/-!
Theorem. Two simply connected, locally path-connected covering spaces of
the same base are equivalent over that base once compatible points have
been chosen.

Proof. Lift each projection through the other, prescribing the corresponding
marked point. Each composite is a lift of the same projection as the identity,
with the same value at its marked point. Uniqueness proves both inverse laws.
-/

theorem universal_pair [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    [SimplyConnectedSpace D] [LocallyPathConnectedSpace D] {p : E → X} {q : D → X}
    (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (a : E) (b : D) (h : q b = p a) :
    ∃ F : E ≃ₜ D, F a = b ∧ q ∘ F = p := by
  obtain ⟨f, hf, _⟩ := simply_connected_lift hq ⟨p, hp.continuous⟩ a b h
  obtain ⟨g, hg, _⟩ := simply_connected_lift hp ⟨q, hq.continuous⟩ b a h.symm
  exact inverse_lifts hp hq a b f g hf hg

/-!
A deck transformation is a homeomorphism g of the total space satisfying
p(g(u)) = p(u). Evaluation at a sends g to g(a). The displayed equality
keeps the image in the same fiber as a.
-/

variable {p : E → X}

def deckEvaluation {x : X} (a : p ⁻¹' {x}) (g : deck p) : p ⁻¹' {x} :=
  ⟨g • a.val, (deck.proj_smul g a.val).trans a.property⟩

/-!
Workshop. In a path-connected cover prove that evaluating a deck
transformation at one point determines the transformation everywhere.

Hint. What do the two proposed transformations project to?

Solution. Both project to p. A path-connected space is preconnected,
so agreement at the specified point implies agreement everywhere by
Chapter 5. Thus evaluation is injective.
-/

theorem deck_evaluation_injective [PathConnectedSpace E] (hp : IsCoveringMap p)
    {x : X} (a : p ⁻¹' {x}) : Injective (deckEvaluation a) := by
  intro g h he
  apply Subtype.ext
  apply Homeomorph.ext
  exact congrFun (hp.eq_of_comp_eq g.val.continuous h.val.continuous
    (g.property.trans h.property.symm) a.val (congrArg Subtype.val he))

/-!
Exercise. Suppose the total space is simply connected and locally path
connected. Can a deck transformation send a to any b in the same fiber?

Hint. Compare the cover with itself using different marked points.

Solution. The equality p(a) = p(b) gives compatible points in two copies
of the cover. The theorem comparing simply connected coverings supplies
a homeomorphism over the base carrying a to b. This is precisely a deck
transformation with the specified value.
-/

theorem universal_deck_evaluation_surjective [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    (hp : IsCoveringMap p) {x : X} (a : p ⁻¹' {x}) :
    Surjective (deckEvaluation a) := by
  intro b
  obtain ⟨g, hgab, hg⟩ := universal_pair hp hp a.val b.val
    (b.property.trans a.property.symm)
  exact ⟨⟨g, hg⟩, Subtype.ext hgab⟩

/-!
Theorem. For a simply connected, locally path-connected covering space,
evaluation at one point is a bijection from the deck group to its fiber.

Proof. The exercise gives existence for each proposed value. Simple
connectedness includes path connectedness, so the workshop gives uniqueness.

Scope. The fiber here is a set. This bijection alone supplies no preferred
group law on an unmarked fiber. The argument for surjectivity used the two
additional hypotheses on the total space.
-/

theorem universal_deck_evaluation_bijective [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    (hp : IsCoveringMap p) {x : X} (a : p ⁻¹' {x}) : Bijective (deckEvaluation a) :=
  ⟨deck_evaluation_injective hp a, universal_deck_evaluation_surjective hp a⟩

end Holes

/-!
## 11. The disk and the torus

Place a rubber band along the rim of a disk. In the disk it can shrink
to a point. On the rim it cannot. If a continuous map from the disk to
the rim fixed the rim pointwise, it would carry the first contraction to
the second. We make this obstruction precise by comparing loop classes.

The unit circle consists of complex numbers of absolute value one. It
can also be viewed as real angles modulo one full turn. Both descriptions
use the map taking the angle θ to the point with coordinates cos θ and
sin θ. Its period is 2π.

Theorem. At any base point the fundamental group of the complex unit
circle is isomorphic to the additive integers.

Proof. Lift a loop to a real angle starting at an argument of the base
point. The final angle differs from the initial one by an integer multiple
of 2π. Changing the starting lift adds the same multiple of 2π to
both endpoints. The difference is therefore unambiguous. Chapter 1 gives
classification and addition of these integers.
Equivalently the deck translations are the multiples of 2π. Sending that
multiple to its coefficient gives the isomorphism. The multiplicative
notation on the target encodes ordinary integer addition.
-/

section Shapes

open CategoryTheory

variable {Y : Type*} [TopologicalSpace Y]

noncomputable def circle_fundamental_group (x : Circle) :
    FundamentalGroup Circle x ≃* Multiplicative ℤ :=
  (Circle.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv
    ⟨Complex.arg (x : ℂ), Circle.exp_arg x⟩).trans
    (MulOpposite.opMulEquiv.symm.trans
      (AddSubgroup.zmultiplesEquivInt (by positivity : 2 * Real.pi ≠ 0)).toMultiplicative)

/-!
Lemma. The circle cannot be a retract of a simply connected space.

Proof. An inclusion with a left inverse induces an injection by Chapter 8.
The target group has one element. The circle has distinct loop classes
corresponding to zero and one, so no such injection exists.
-/

theorem circle_not_retract_of_simply_connected [SimplyConnectedSpace Y]
    (i : C(Circle, Y)) (r : C(Y, Circle)) :
    r.comp i ≠ ContinuousMap.id Circle := by
  intro h
  let e := circle_fundamental_group (1 : Circle)
  have hi := retract_induced_injective i r h (1 : Circle)
  have he : e.symm (Multiplicative.ofAdd (0 : ℤ)) =
      e.symm (Multiplicative.ofAdd (1 : ℤ)) :=
    hi (Subsingleton.elim _ _)
  exact (zero_ne_one : (0 : ℤ) ≠ 1) (by simpa using congrArg (fun z ↦ (e z).toAdd) he)

/-!
The closed unit disk consists of complex numbers of absolute value at
most one. Its boundary is the unit circle. The inclusion regards a point
of norm one as a point of norm at most one.

Exercise. Can we continuously send the closed unit disk to its boundary
while fixing every boundary point?

Hint. The disk contains every segment between its points.

Solution. The inclusion is continuous because it preserves the underlying
complex coordinate. Contract the disk along segments to its center.
Contractibility implies simple connectedness, so the lemma rules out a
continuous map back with identity composite.
-/

noncomputable abbrev Disk := Metric.closedBall (0 : ℂ) 1

noncomputable def circle_inclusion : C(Circle, Disk) where
  toFun x := ⟨x, Metric.mem_closedBall.mpr (by simp)⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

theorem disk_no_retraction (r : C(Disk, Circle)) :
    r.comp circle_inclusion ≠ ContinuousMap.id Circle := by
  let _ : ContractibleSpace Disk := Metric.contractibleSpace_closedBall (by norm_num)
  exact circle_not_retract_of_simply_connected circle_inclusion r

/-!
Theorem. The fundamental group of a product is the direct product of
the two fundamental groups, using the corresponding base points.

Proof. Project any loop to the two factors. This respects multiplication
since projection commutes with the two halves of concatenation. In reverse
pair two representative loops at each time. Pairing homotopies gives a
homotopy in the product, making this operation independent of representatives.
Projection and pairing undo one another on both sides.
-/

variable {X : Type*} [TopologicalSpace X]

noncomputable def product_fundamental_group (x : X) (y : Y) :
    FundamentalGroup (X × Y) (x, y) ≃* FundamentalGroup X x × FundamentalGroup Y y where
  toFun a := (FundamentalGroup.map ContinuousMap.fst (x, y) a,
    FundamentalGroup.map ContinuousMap.snd (x, y) a)
  invFun a := FundamentalGroup.fromPath (Path.Homotopic.prod a.1.toPath a.2.toPath)
  left_inv a := by
    apply End.ext
    exact Path.Homotopic.prod_projLeft_projRight a.toPath
  right_inv a := by
    apply Prod.ext
    · apply End.ext
      exact Path.Homotopic.projLeft_prod a.1.toPath a.2.toPath
    · apply End.ext
      exact Path.Homotopic.projRight_prod a.1.toPath a.2.toPath
  map_mul' a b := Prod.ext (map_mul _ _ _) (map_mul _ _ _)

/-!
Theorem. The fundamental group of the torus presented as a product of
circles is isomorphic to the group of ordered pairs of integers under
coordinatewise addition.

Proof. Project onto the two coordinates and apply the circle isomorphism
to each. Every pair occurs by taking the product of two loops winding the
prescribed numbers of times. The inverse in the product theorem shows that
the pair determines the original class. Combining these isomorphisms gives
the stated group law.
-/

noncomputable def torus_fundamental_group (x y : Circle) :
    FundamentalGroup (Circle × Circle) (x, y) ≃* Multiplicative ℤ × Multiplicative ℤ :=
  (product_fundamental_group x y).trans
    (MulEquiv.prodCongr (circle_fundamental_group x) (circle_fundamental_group y))

/-!
Workshop. Decide when two loop classes on the product torus agree.

Hint. Which two winding numbers can be measured independently?

Solution. Equal classes have equal images under the isomorphism. If
both coordinates agree then the ordered pairs agree. Apply the inverse
isomorphism to recover the original classes. The order of the coordinates
matters because it records which circle each loop travels around.
-/

theorem torus_winding_classification (x y : Circle)
    (γ δ : FundamentalGroup (Circle × Circle) (x, y)) :
    torus_fundamental_group x y γ = torus_fundamental_group x y δ ↔ γ = δ :=
  (torus_fundamental_group x y).injective.eq_iff

/-!
Exercise. Does following two based torus loops in the opposite order
change their class?

Hint. Keep the two coordinates separate and add in each one.

Solution. The images of the two products are the sums of the same
two pairs in opposite orders. Integer addition is commutative in each
coordinate. Injectivity gives equality of the loop classes, even when
the parametrized paths differ.
-/

theorem torus_loops_commute (x y : Circle)
    (a b : FundamentalGroup (Circle × Circle) (x, y)) : a * b = b * a := by
  apply (torus_fundamental_group x y).injective
  rw [map_mul, map_mul, mul_comm]

/-!
Example. Two torus loops have coordinate windings that add to three.
One has winding pair (2,1) and the other has pair (1,2). Exhibit two such
classes at an arbitrary base point and prove they are distinct.

Proof. Apply the inverse isomorphism to each prescribed pair. Applying
the forward map returns the specified coordinates. Equality of classes
would force equality of their first winding numbers, giving 2 = 1.

Scope. The product coordinates keep track of the two directions separately.
The calculations distinguish based homotopy classes. They do not measure
the length or speed of a particular journey.
-/

theorem torus_three_turns (x y : Circle) :
    ∃ a b : FundamentalGroup (Circle × Circle) (x, y),
      torus_fundamental_group x y a = (Multiplicative.ofAdd 2, Multiplicative.ofAdd 1) ∧
      torus_fundamental_group x y b = (Multiplicative.ofAdd 1, Multiplicative.ofAdd 2) ∧ a ≠ b := by
  let e := torus_fundamental_group x y
  let m := (Multiplicative.ofAdd (2 : ℤ), Multiplicative.ofAdd (1 : ℤ))
  let n := (Multiplicative.ofAdd (1 : ℤ), Multiplicative.ofAdd (2 : ℤ))
  refine ⟨e.symm m, e.symm n, e.apply_symm_apply m, e.apply_symm_apply n, ?_⟩
  intro h
  have he : (2 : ℤ) = 1 :=
    congrArg (fun v : Multiplicative ℤ × Multiplicative ℤ ↦ v.1.toAdd) (e.symm.injective h)
  norm_num at he

/-!
Theorem. A homeomorphism induces a bijection on based loop classes, with
the base point carried along by the map.

Proof. Call the map f and its inverse g. The composite g after f is the
identity, so the first retraction argument in Chapter 8 gives injectivity.
Apply the second retraction argument to the composite f after g, starting
at f(x). This gives surjectivity at g(f(x)). Since this point is x, both
conclusions concern the very same homomorphism.
-/

theorem homeomorphism_on_loops {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) (x : A) :
    Function.Bijective (FundamentalGroup.map (⟨e, e.continuous⟩ : C(A, B)) x) := by
  let f : C(A, B) := ⟨e, e.continuous⟩
  let g : C(B, A) := ⟨e.symm, e.symm.continuous⟩
  have h₁ : g.comp f = ContinuousMap.id A := ContinuousMap.ext fun a ↦ e.symm_apply_apply a
  have h₂ : f.comp g = ContinuousMap.id B := ContinuousMap.ext fun b ↦ e.apply_symm_apply b
  refine ⟨retract_induced_injective f g h₁ x, ?_⟩
  have h := retract_induced_surjective g f h₂ (e x)
  change Function.Surjective (FundamentalGroup.map f (e.symm (e x))) at h
  rw [e.symm_apply_apply] at h
  exact h

/-!
Workshop. Return to the square from Chapter 4. At any chosen point of the
sewn square, prove that its fundamental group is isomorphic to the group
of ordered pairs of integers under addition.

Hint. Which of the two maps from the original square can you invert after
passing to equivalence classes?

Solution. Sewing alone forgets which edge a representative occupied.
The two circle coordinates agree precisely on the classes
identified by sewing. Chapter 4 gives a homeomorphism e from the quotient
to the product. Send the chosen point q to e(q) and carry each loop through
e. The preceding theorem makes this homomorphism an isomorphism. Now apply
the product calculation at the two coordinates of e(q). The composite is
bijective and preserves multiplication, so it identifies concatenation
with addition in each integer coordinate.
-/

theorem sewn_square_fundamental_group (q : GluedSquare) :
    Nonempty (FundamentalGroup GluedSquare q ≃* Multiplicative ℤ × Multiplicative ℤ) := by
  obtain ⟨e⟩ := sewn_square_is_torus
  let m : C(GluedSquare, Circle × Circle) := ⟨e, e.continuous⟩
  let f := MulEquiv.ofBijective (FundamentalGroup.map m q)
    (homeomorphism_on_loops e q)
  exact ⟨f.trans (torus_fundamental_group (e q).1 (e q).2)⟩

end Shapes

/-!
## 12. Free groups and the index of a subgroup

A based loop class on the product torus is determined by two integers. The
group we meet next also records order. In a word, adjacent inverse
letters cancel. A letter cannot jump past a different letter to find its
inverse. This simple rule leads to the geometry of paths in a graph.

A free group on a set of letters consists of reduced words in letters and
their inverses. Multiplication concatenates and cancels neighboring inverse
pairs. Any choice of images for the letters determines a unique homomorphism.
A free basis is a choice of letters giving this description of a group.
A right coset of H is the set of all products hg for fixed g and h in H.
The index counts these cosets. Lean's natural-valued index is zero if there
are infinitely many. Inversion sends Hg to the left coset of the inverse
of g and is a bijection between the two coset sets. This lets us count
right cosets while Lean defines index using left cosets.

Theorem. Every subgroup H of a free group is free.

Proof. Form a graph with one vertex per right coset. Each letter gives an
oriented edge from a coset to the coset obtained by multiplying by the
letter on the right. This is well defined since replacing g by hg also
replaces ga by hga. Reverse travel reads an inverse letter. Each word
traces a unique walk from any chosen vertex. At H a walk closes
exactly when its word lies in H. Reducing a word cancels consecutive
oppositely traversed copies of an edge. Every vertex Hg is reachable
by reading a word for g.

Unlike the simple graphs of Chapter 6, this graph can have loops and
several edges between two vertices. Temporarily forget orientation, drop
loops and merge parallel edges. Connectivity survives. Take a spanning
tree of the resulting simple graph, rooted at H, and choose one original
edge for each tree edge. Retain all other edges, including the loops, as
edges outside the tree.

For each positive letter edge outside the tree, go from the root to its
start along the tree, cross it and return along the tree. Every closed
walk is a product of these loops and their inverses. Insert a tree
return and its reverse at each intermediate vertex. Tree edges contribute
nothing because each resulting excursion in a tree reduces to a pause.
Conversely, reading only the traversals of edges outside the tree
respects cancellation and recovers each proposed generator as one
distinct symbol. A reduced nonempty word in these symbols therefore
cannot represent the identity. Generation and absence of relations give
freeness. Mathlib implements the argument with a groupoid, in which
arrows can be composed at matching endpoints and every arrow is invertible.
-/

section Free

universe u

variable {G : Type u} [Group G]

theorem subgroup_of_free_is_free [IsFreeGroup G] (H : Subgroup G) : IsFreeGroup H :=
  H.isFreeGroupOfIsFreeGroup

/-!
Lemma. Each subgroup of a free group admits a free basis, even when the
generating alphabet of the original group is infinite.

Proof. A group is free when it admits a basis with the universal property
of free generators. Apply the theorem and unpack this property. The proof
chose a tree but never required a finite number of vertices or edges.
-/

theorem subgroup_has_free_basis [IsFreeGroup G] (H : Subgroup G) :
    ∃ ι : Type u, Nonempty (FreeGroupBasis ι H) :=
  (subgroup_of_free_is_free H).nonempty_basis

/-!
Lemma. A subgroup of finite index k in a group generated by d elements
has a finite generating set of at most kd elements. Here a set generates
a group if products of its elements and their inverses give every element.
In Lean the subgroup generated by a set is called its closure, and the
symbol ⊤ denotes the whole group.

Proof. Pick a representative r for each right coset, choosing one for
H itself to be the identity. For every generator a and representative r
form ra times the inverse of the representative of Hra. This belongs to
H. For a word representing an element of H, insert the inverse of the
representative of each successive prefix followed by that representative.
Each resulting factor is one of the proposed elements or the inverse of
one from the reverse step. The first and last representatives are the
identity. There are at most kd choices of a pair consisting of a
representative and a generator.
-/

theorem schreier_generators (H : Subgroup G) [H.FiniteIndex] (S : Finset G)
    (hS : Subgroup.closure (S : Set G) = ⊤) :
    ∃ T : Finset H, T.card ≤ H.index * S.card ∧ Subgroup.closure (T : Set H) = ⊤ :=
  H.exists_finset_card_le_mul hS

/-!
Theorem. A finite-index subgroup of a finitely generated group is
finitely generated.

Proof. Choose a finite generating set in the ambient group. The preceding
construction supplies a finite generating set inside the subgroup.
-/

theorem finite_index_subgroup_is_finitely_generated (H : Subgroup G)
    [Group.FG G] [H.FiniteIndex] : Group.FG H :=
  H.fg_of_index_ne_zero

/-!
Lemma. Write rank for the smallest size of a finite generating set.
For a finite-index subgroup of a finitely generated group, the subgroup
rank is at most the index times the ambient rank.

Proof. Choose an ambient generating set of minimum size. The constructed
set in the subgroup has at most the stated size, and the minimum inside
the subgroup can only be smaller or equal.
-/

theorem finite_index_subgroup_rank_bound (H : Subgroup G)
    [Group.FG G] [H.FiniteIndex] : Group.rank H ≤ H.index * Group.rank G :=
  H.rank_le_index_mul_rank

/-!
Exercise. In a group generated by two elements, how many generators
suffice for a subgroup of index three? Do we need the group to be free?

Hint. Use the specified generating set even if it is redundant.

Solution. Each of the three representatives combines with either of two
generators. The resulting six elements generate, possibly with repetitions
or identity elements. Thus at most six suffice. Only the group laws and
the two finite counts entered the bound.
-/

theorem six_generators_suffice (H : Subgroup G) [H.FiniteIndex] (hk : H.index = 3)
    (S : Finset G) (hd : S.card = 2) (hS : Subgroup.closure (S : Set G) = ⊤) :
    ∃ T : Finset H, T.card ≤ 6 ∧ Subgroup.closure (T : Set H) = ⊤ := by
  obtain ⟨T, ht, hg⟩ := schreier_generators H S hS
  exact ⟨T, by simpa [hk, hd] using ht, hg⟩

/-!
Workshop. In the free group on two letters, construct a quotient that
erases the first letter and sends the second to the generator of the
one-letter free group. Verify that the quotient has a section. In Lean,
false and true label the two letters and () labels the single letter.

Hint. Use the universal property with a one-letter target.

Solution. Send the first letter to the identity and the second to the
unique generator of the one-letter free group. Map this generator back
to the second letter. The composite fixes the unique generator and hence
every reduced word. In particular the projection is onto.
-/

theorem erase_first_letter :
    ∃ π : FreeGroup Bool →* FreeGroup Unit, π (FreeGroup.of false) = 1 ∧
      π (FreeGroup.of true) = FreeGroup.of () ∧
      ∃ s : FreeGroup Unit →* FreeGroup Bool, π.comp s = MonoidHom.id _ := by
  let π : FreeGroup Bool →* FreeGroup Unit :=
    FreeGroup.lift fun b ↦ if b then FreeGroup.of () else 1
  let s : FreeGroup Unit →* FreeGroup Bool := FreeGroup.lift fun _ ↦ FreeGroup.of true
  refine ⟨π, by simp [π], by simp [π], s, ?_⟩
  apply FreeGroup.ext_hom
  intro a
  cases a
  simp [π, s]

/-!
Exercise. Prove that the projection detects every integer power of the
second letter, including negative exponents.

Hint. Identify the one-letter free group with the integers.

Solution. Write b for the second letter. Under the projection, b to the
power n maps to the n-th power of the one remaining generator. The
inverse of the integer-coordinate isomorphism sends an integer n to
precisely that power. Its injectivity shows that equality of projected
powers forces equality of the exponents. Equal exponents plainly give
equal images.
-/

theorem second_letter_powers (π : FreeGroup Bool →* FreeGroup Unit)
    (hb : π (FreeGroup.of true) = FreeGroup.of ()) (m n : ℤ) :
    π (FreeGroup.of true ^ m) = π (FreeGroup.of true ^ n) ↔ m = n := by
  rw [map_zpow, map_zpow, hb]
  let e : FreeGroup Unit ≃* Multiplicative ℤ := FreeGroup.mulEquivIntOfUnique
  change e.symm (Multiplicative.ofAdd m) = e.symm (Multiplicative.ofAdd n) ↔ m = n
  exact e.symm.injective.eq_iff

/-!
Exercise. In this two-letter group prove that the subgroup generated by
the first letter has infinite index.

Hint. Compare the images of representatives of a single right coset
under the projection just constructed.

Solution. The subgroup maps to the identity because every product of
the first letter and its inverse does. Each right coset therefore has
only one image. Powers of the second letter have pairwise distinct
images by the preceding exercise, forcing infinitely many distinct
cosets. Lean expresses this through divisibility
of indices under a surjection. The image subgroup has index zero in the
natural-valued convention, and only zero is divisible by zero.

Scope. Freeness holds without an index restriction. The numerical bound
uses finite index and finite generation. It is an upper bound and does
not assert the exact finite-index rank formula.
-/

theorem first_generator_has_infinite_index :
    (Subgroup.closure {FreeGroup.of false}).index = 0 := by
  obtain ⟨π, hπ, _, s, hs⟩ := erase_first_letter
  have hsurj : Function.Surjective π := fun x ↦ ⟨s x, DFunLike.congr_fun hs x⟩
  let H : Subgroup (FreeGroup Bool) := Subgroup.closure {FreeGroup.of false}
  have hmap : H.map π = ⊥ := by
    apply le_antisymm _ bot_le
    rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
    simp [hπ]
  have : Infinite (FreeGroup Unit) :=
    Infinite.of_injective _ FreeGroup.mulEquivIntOfUnique.symm.injective
  have hd := H.index_map_dvd hsurj
  rw [hmap, Subgroup.index_bot, Nat.card_eq_zero_of_infinite, zero_dvd_iff] at hd
  exact hd

end Free

end MathBooks.Loops
