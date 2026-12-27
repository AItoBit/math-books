-- Adapted and extended Lean proofs from AItoBit/mathematics, 4th year/Algebraic Topology.
-- Source revision 18864285e68a6fa27bd9a294659cf79518f14324 (Apache-2.0).
module

public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Homotopy.HomotopyGroup

@[expose] public section

namespace MathBooks.TopologySeminar

/-!
# Algebraic Topology · proof seminar

[Open the book](books/TopologySeminar.pdf#page=1)

If you travel out along a path and come back along its reverse, you have moved. In the
fundamental group you have done nothing. This distinction between an object and its class
is the thread of the seminar. It will let us cancel a journey, erase a face from a chain
and eventually reverse the order of two higher loops.

Reading routes. For a first reading, work through the five chapters in order. A geometry
seminar can take Chapters 1, 2 and 5. For an algebra seminar, take Chapters 1, 3 and 4.
Try each exercise before reading the hint. A workshop combines several earlier ideas.
The last chapter returns to the cover.

Prerequisites. We use sets, functions, integers and elementary group operations. A topology
specifies open subsets, including the empty and whole sets, closed under arbitrary unions
and finite intersections. A map is continuous when inverse images of open sets are open.
Finite products use open rectangles as a basis. A subspace inherits intersections with open sets.
These conventions explain the continuity checks in the first two chapters.

Notation. Read g ∘ f and f ≫ g as f first, then g. Write C(X,Y) for continuous maps.
The symbol ≃ between maps denotes homotopy in the prose. In Lean, ≃ pairs inverse
functions, ≃ₕ records a homotopy equivalence of spaces, and ≃+ also preserves addition.
Each proof can be read before opening its Lean block.
-/

/-!
## 1. Deformations and retracts

[Read chapter 1](books/TopologySeminar.pdf#page=3)

When can a detour through a larger space be erased? There are two useful answers.
A retraction returns every starting point exactly. A homotopy inverse only promises
a continuous way to return. We will need to know which promise we have.

Definition. Write I for the closed interval from 0 to 1. A homotopy from f to g is a
continuous H on I × X with H(0,x) = f(x) and H(1,x) = g(x) for every x. Write f ≃ g
when such an H exists. A map is nullhomotopic if it is homotopic to a constant with
a specified value in the target. A space is contractible if its identity is nullhomotopic.

Definition. A homotopy equivalence from X to Y consists of maps u from X to Y and v
from Y to X with v ∘ u ≃ id on X and u ∘ v ≃ id on Y. A chosen deformation contains
more information than the assertion that one exists. Lean calls the former Homotopy
and the latter Homotopic.

Lemma. Homotopy is an equivalence relation on C(X,Y).

Proof. Hold f fixed for reflexivity and replace t by 1 − t for symmetry. Given H from
f to g and K from g to h, use H(2t,x) up to time 1/2 and K(2t−1,x) thereafter. Both
formulas give g(x) at the seam. The preimage of a closed set is closed on each closed
half, hence is the union of two closed subsets of the product. This proves continuity.
The endpoints are f and h.

Theorem. If u has homotopy inverse v and f ≃ u, then v is also a homotopy inverse of f.

Proof. Postcompose the deformation with v to obtain v ∘ f ≃ v ∘ u, then continue to
the identity of X. Precompose it with v to get f ∘ v ≃ u ∘ v, then continue to the
identity of Y. Both manipulations preserve continuity by composition.
-/

section Deformations

open ContinuousMap
open scoped unitInterval

universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

theorem homotopic_equivalence : Equivalence (Homotopic (X := X) (Y := Y)) :=
  ⟨Homotopic.refl, fun h ↦ h.symm, fun h k ↦ h.trans k⟩

def replaceByHomotopic (e : X ≃ₕ Y) {f : C(X, Y)} (h : f.Homotopic e.toFun) : X ≃ₕ Y where
  toFun := f
  invFun := e.invFun
  left_inv := ((Homotopic.refl e.invFun).comp h).trans e.left_inv
  right_inv := (h.comp (Homotopic.refl e.invFun)).trans e.right_inv

/-!
Example. Suppose the identity of X deforms to f. Every final point lies in a subspace A
and each point starting in A stays in A at every time. The inclusion of A in X is then
a homotopy equivalence. Points of A may move.

Proof. Regard f as a map r into A. This is continuous because the inverse image of
A intersected with an open U is the inverse image of U under f. Write i for inclusion.
On X, i ∘ r is f and the reversed deformation ends at the identity. On A restrict
H to I × A. The second hypothesis makes this restriction A-valued even at intermediate
times. It runs from the identity to r ∘ i. Reverse it to get the second inverse law.
-/

def weakDeformationEquiv (A : Set X) {f : C(X, X)}
    (H : (ContinuousMap.id X).Homotopy f)
    (hend : ∀ x, f x ∈ A) (hstay : ∀ (t : I) (a : A), H (t, a.val) ∈ A) :
    A ≃ₕ X where
  toFun := ⟨Subtype.val, continuous_subtype_val⟩
  invFun := ⟨fun x ↦ ⟨f x, hend x⟩, f.continuous.subtype_mk _⟩
  left_inv := ⟨({
    toFun := fun p ↦ ⟨H (p.1, p.2.val), hstay p.1 p.2⟩
    continuous_toFun := (H.continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    map_zero_left := fun a ↦ Subtype.ext (H.apply_zero a.val)
    map_one_left := fun a ↦ Subtype.ext (H.apply_one a.val)
  } : (ContinuousMap.id A).Homotopy
    ((⟨fun x ↦ ⟨f x, hend x⟩, f.continuous.subtype_mk _⟩ : C(X, A)).comp
      ⟨Subtype.val, continuous_subtype_val⟩)).symm⟩
  right_inv := ⟨H.symm⟩

/-!
Definition. A retraction onto Y is a continuous map r from X to Y with a continuous
section i from Y to X satisfying r ∘ i = id on Y. The section embeds the smaller
space as a copy inside X. Indeed r restricted to the image is its continuous inverse.

Lemma. In such a pair, i is injective and r is surjective.

Proof. If i(y) = i(z), apply r and use the equation twice to get y = z. For any y
the point i(y) is a preimage under r.

Theorem. A retract of a contractible space is contractible.

Proof. If H contracts X to p, the formula r(H(t,i(y))) contracts Y to r(p). At time zero
use the retraction equation. At time one the result is independent of y. Each operation is
continuous.
-/

theorem retract_maps (i : C(Y, X)) (r : C(X, Y)) (h : r.comp i = ContinuousMap.id Y) :
    Function.Injective i ∧ Function.Surjective r := by
  have hr (y : Y) : r (i y) = y := DFunLike.congr_fun h y
  constructor
  · intro y z hyz
    exact (hr y).symm.trans ((congrArg r hyz).trans (hr z))
  · exact fun y ↦ ⟨i y, hr y⟩

theorem retract_contractible [ContractibleSpace X] (i : C(Y, X)) (r : C(X, Y))
    (h : r.comp i = ContinuousMap.id Y) : ContractibleSpace Y := by
  rw [contractible_iff_id_nullhomotopic, ← h]
  exact ((id_nullhomotopic X).comp_left i).comp_right r

/-!
Exercise. Characterize contractibility by testing whether every map out of X is
nullhomotopic. Repeat with all maps into X. It suffices to test spaces in the same
universe, or size level, as X.

Hint. Which map belongs to both families?

Solution. If X contracts to p, following the contraction by f gives a deformation to
the constant f(p). Starting with a map into X and then contracting gives a deformation
to the constant p. Conversely, in either test choose X itself and its identity map.
The resulting contraction is exactly the required one.
-/

theorem contractible_iff_outgoing_null :
    ContractibleSpace X ↔ ∀ (Z : Type u) [TopologicalSpace Z] (f : C(X, Z)), f.Nullhomotopic := by
  constructor
  · intro h Z _ f
    exact (id_nullhomotopic X).comp_right f
  · intro h
    exact (contractible_iff_id_nullhomotopic X).mpr (h X (ContinuousMap.id X))

theorem contractible_iff_incoming_null :
    ContractibleSpace X ↔ ∀ (Z : Type u) [TopologicalSpace Z] (f : C(Z, X)), f.Nullhomotopic := by
  constructor
  · intro h Z _ f
    exact (id_nullhomotopic X).comp_left f
  · intro h
    exact (contractible_iff_id_nullhomotopic X).mpr (h X (ContinuousMap.id X))

/-!
Exercise. Does the empty space pass the identity test? Give a second obstruction to
contractibility using a retraction onto a space known to be noncontractible.

Hint. A nullhomotopy must name a target value. For the second part argue by contradiction.

Solution. A contraction of an empty space would supply a point of that space, which is
impossible. In the second problem a contraction of X would contract its retract Y by
the theorem above, contradicting the hypothesis on Y.
-/

theorem empty_not_contractible [IsEmpty X] : ¬ ContractibleSpace X := by
  intro hc
  obtain ⟨x, _⟩ := (contractible_iff_id_nullhomotopic X).mp hc
  exact isEmptyElim x

theorem retract_obstruction (i : C(Y, X)) (r : C(X, Y))
    (h : r.comp i = ContinuousMap.id Y) (hy : ¬ ContractibleSpace Y) :
    ¬ ContractibleSpace X := by
  intro hx
  exact hy (retract_contractible i r h)

/-!
Workshop. Let f map X to Y. Suppose f has a right inverse g up to homotopy and a possibly different left
inverse h up to homotopy. Can one choose a single inverse? What if the two composites are
themselves homotopy equivalences?

Hint. Start with g = id on X composed with g, then replace that identity by h ∘ f.

Solution. We have g ≃ h ∘ f ∘ g ≃ h, using the left inverse first and the right inverse
second. Hence g ∘ f ≃ h ∘ f ≃ id. This proves both inverse laws for g. In the second
problem, compose g on the right with an inverse of f ∘ g and h on the left with an inverse
of h ∘ f. Call the two inverses u and v, respectively.
Then f ∘ (g ∘ u) ≃ id on Y and (v ∘ h) ∘ f ≃ id on X. The first argument applies to
these adjusted maps.

Scope. These are unbased homotopies of continuous maps between arbitrary topological
spaces. The inverse maps are specified. The inverse laws assert existence of homotopies.
-/

def equivOfTwoInverses (f : C(X, Y)) (g h : C(Y, X))
    (hr : (f.comp g).Homotopic (ContinuousMap.id Y))
    (hl : (h.comp f).Homotopic (ContinuousMap.id X)) : X ≃ₕ Y where
  toFun := f
  invFun := g
  left_inv := by
    have hgh : g.Homotopic h :=
      (hl.comp (Homotopic.refl g)).symm.trans ((Homotopic.refl h).comp hr)
    exact (hgh.comp (Homotopic.refl f)).trans hl
  right_inv := hr

def equivOfEquivComposites (f : C(X, Y)) (g h : C(Y, X))
    (eR : Y ≃ₕ Y) (eL : X ≃ₕ X)
    (hr : eR.toFun = f.comp g) (hl : eL.toFun = h.comp f) : X ≃ₕ Y :=
  equivOfTwoInverses f (g.comp eR.invFun) (eL.invFun.comp h)
    (by simpa only [hr, ContinuousMap.comp_assoc] using eR.right_inv)
    (by simpa only [hl, ContinuousMap.comp_assoc] using eL.left_inv)

end Deformations

/-!
## 2. Path classes and the fundamental group

[Read chapter 2](books/TopologySeminar.pdf#page=8)

A walk may finish where it began without being deformable to a pause. The difference
between these statements is what the fundamental group measures.

Definition. A path p from x to y is a continuous map from I with p(0) = x and p(1) = y.
A homotopy of paths keeps both endpoints fixed throughout. Denote the class by P.
Concatenation p then q uses the two halves of I. The endpoint of p must be the start
of q. Pasting endpoint-preserving homotopies on the same halves shows that the resulting
class depends only on P and Q.

Lemma. Path classes form a groupoid. This means we can compose compatible arrows
associatively, every point has an identity arrow, and each arrow has an inverse.

Proof. Concatenating three paths in either order merely changes the lengths of the
three time slots. For a fixed walk w and two endpoint-preserving changes of speed u,v,
evaluate w at (1−s)u(t) + sv(t). This continuous interpolation keeps endpoints fixed.
It proves associativity and permits an initial or final pause to shrink away.
For a path followed by its reverse, evaluate p at (1−s) times the smaller of 2t and
2−2t. As s goes from zero to one the turning point retreats to the start.
Apply the same argument to the reversed path for the other inverse law.

Definition. The arrows from x to x form the fundamental group at x. Path connected
means the space is nonempty and every two points are joined by a path. Simply connected
means it is path connected with just one path class for each ordered pair of endpoints.

Lemma. Suppose p₀ followed by q₀ is homotopic to p₁ followed by q₁. If the q paths are
homotopic, so are the p paths. The corresponding left cancellation also holds.

Proof. Pass to classes. Replace the equal final classes by Q and append its inverse.
Associativity turns the left side into P₀ followed by the identity. The right side
reduces to P₁. For left cancellation prepend the inverse initial class instead.
Equality in the quotient means precisely endpoint-preserving homotopy. The Lean proof
uses the fundamental groupoid from Mathlib. Its right and left cancellation rules
appear as cancel mono and cancel epi.
-/

section Paths

open CategoryTheory

variable {X : Type*} [TopologicalSpace X]

attribute [local instance] Path.Homotopic.setoid

theorem path_cancel_right {x y z : X} {p₀ p₁ : Path x y} {q₀ q₁ : Path y z}
    (hpq : (p₀.trans q₀).Homotopic (p₁.trans q₁)) (hq : q₀.Homotopic q₁) :
    p₀.Homotopic p₁ := by
  let a := FundamentalGroupoid.mk x
  let b := FundamentalGroupoid.mk y
  let c := FundamentalGroupoid.mk z
  let P₀ : a ⟶ b := ⟦p₀⟧
  let P₁ : a ⟶ b := ⟦p₁⟧
  let Q₀ : b ⟶ c := ⟦q₀⟧
  let Q₁ : b ⟶ c := ⟦q₁⟧
  have he : P₀ ≫ Q₀ = P₁ ≫ Q₁ := by
    change (⟦p₀.trans q₀⟧ : Path.Homotopic.Quotient x z) = ⟦p₁.trans q₁⟧
    exact Quotient.sound hpq
  rw [show Q₀ = Q₁ from Quotient.sound hq] at he
  exact Quotient.exact ((cancel_mono Q₁).mp he)

theorem path_cancel_left {x y z : X} {p₀ p₁ : Path x y} {q₀ q₁ : Path y z}
    (hpq : (p₀.trans q₀).Homotopic (p₁.trans q₁)) (hp : p₀.Homotopic p₁) :
    q₀.Homotopic q₁ := by
  let a := FundamentalGroupoid.mk x
  let b := FundamentalGroupoid.mk y
  let c := FundamentalGroupoid.mk z
  let P₀ : a ⟶ b := ⟦p₀⟧
  let P₁ : a ⟶ b := ⟦p₁⟧
  let Q₀ : b ⟶ c := ⟦q₀⟧
  let Q₁ : b ⟶ c := ⟦q₁⟧
  have he : P₀ ≫ Q₀ = P₁ ≫ Q₁ := by
    change (⟦p₀.trans q₀⟧ : Path.Homotopic.Quotient x z) = ⟦p₁.trans q₁⟧
    exact Quotient.sound hpq
  rw [show P₀ = P₁ from Quotient.sound hp] at he
  exact Quotient.exact ((cancel_epi P₁).mp he)

/-!
Exercise. Write the two parenthesizations of a journey through four points as paths
and prove they are homotopic. Can we remove a round trip at the start of the journey?

Hint. Use the groupoid laws on classes. Recover a homotopy only at the end.

Solution. Both parenthesizations give the composite of the same three arrows. By
associativity they are equal in the quotient. A path and its reverse deform to the constant path by shortening the trip.
Keep the following path fixed during this deformation. Removing its initial pause
then gives the desired homotopy.
-/

theorem path_assoc {w x y z : X} (p : Path w x) (q : Path x y) (r : Path y z) :
    ((p.trans q).trans r).Homotopic (p.trans (q.trans r)) := by
  let P : FundamentalGroupoid.mk w ⟶ FundamentalGroupoid.mk x := ⟦p⟧
  let Q : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y := ⟦q⟧
  let R : FundamentalGroupoid.mk y ⟶ FundamentalGroupoid.mk z := ⟦r⟧
  exact Quotient.exact (Category.assoc P Q R)

theorem erase_round_trip {x y z : X} (p : Path x y) (q : Path x z) :
    ((p.trans p.symm).trans q).Homotopic q := by
  exact ((Path.Homotopic.trans_symm p).hcomp (Path.Homotopic.refl q)).trans
    (Path.Homotopic.refl_trans q)

/-!
Example. A path from x to y transports loops at x to loops at y. Travel from y to x along
the reversed path, execute the loop and return to y. The transport is a group isomorphism
and homotopic paths yield the same isomorphism.

Proof. In a product of two transported loops, the middle trip cancels with its reverse.
Transport along the reversed path undoes the original operation. Both formulas use only the
class of the transporting path, so replacing its representative changes nothing. In a
path-connected space choose any connecting path to exhibit an isomorphism.

Reading note. A choice of connecting path may matter. Here we assume the two paths are homotopic. Path connectedness alone supplies some isomorphism,
without singling out a preferred one.
-/

theorem basepoint_change_homotopic {x y : X} {p q : Path x y} (h : p.Homotopic q) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath p =
      FundamentalGroup.fundamentalGroupMulEquivOfPath q := by
  exact congrArg (fun k : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y ↦
    ((Groupoid.isoEquivHom ..).symm k).conj) (Quotient.sound h)

noncomputable def changeBasepoint [PathConnectedSpace X] (x y : X) :
    FundamentalGroup X x ≃* FundamentalGroup X y :=
  FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x y

/-!
Exercise. In a simply connected space show that every based loop is contractible through based
loops. Is the test for loops at every point sufficient if one assumes path connectedness?

Hint. Compare paths with a common return trip.

Solution. Apply uniqueness to a loop and the stationary path. Conversely, for p and q from
x to y append the reverse of q to both. The resulting loops at x are each homotopic to the
stationary loop by the test. They are homotopic to each other by transitivity. Cancel the
common return trip by the lemma.

Workshop. Two walks start at x and end at y. They return to x by different routes.
Suppose the two round trips are homotopic and the return routes are homotopic. Can the
outbound walks be deformed into one another even if the round trips wind around a hole?

Hint. The groupoid cancellation argument does not require either round trip to be trivial.

Solution. Replace both return routes by their common class R. Write P and Q for the outbound
classes. The round-trip hypothesis equates P followed by R to Q followed by R. Append the
inverse of R to both sides to recover P = Q. This is the right cancellation lemma above.

Scope. Path connectedness is an independent hypothesis in the converse. The comparison
never allows the endpoints of a path to move.
-/

theorem loop_homotopic_constant [SimplyConnectedSpace X] {x : X} (p : Path x x) :
    p.Homotopic (Path.refl x) :=
  SimplyConnectedSpace.paths_homotopic _ _

theorem simply_connected_of_based_loops [PathConnectedSpace X]
    (h : ∀ (x : X) (p : Path x x), p.Homotopic (Path.refl x)) :
    SimplyConnectedSpace X := by
  refine simply_connected_iff_paths_homotopic'.mpr ⟨inferInstance, ?_⟩
  intro x y p q
  apply path_cancel_right (q₀ := q.symm) (q₁ := q.symm)
  · exact (h x (p.trans q.symm)).trans (h x (q.trans q.symm)).symm
  · exact Path.Homotopic.refl _

/-!
Exercise. Assume every loop in a path-connected space is homotopic to the constant
loop at its own basepoint. Prove that any two routes between the same endpoints
induce the same transport of fundamental groups.

Hint. Combine the preceding converse with the basepoint example.

Solution. The loop test implies simple connectedness. Hence both routes represent
the same path class. Replacing one by the other preserves the transport, as proved
above. This explains exactly where the extra hypothesis enters.
-/

theorem transport_unique_of_loop_test [PathConnectedSpace X]
    (h : ∀ (x : X) (p : Path x x), p.Homotopic (Path.refl x))
    {x y : X} (p q : Path x y) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath p =
      FundamentalGroup.fundamentalGroupMulEquivOfPath q := by
  let _ := simply_connected_of_based_loops h
  exact basepoint_change_homotopic (SimplyConnectedSpace.paths_homotopic p q)

end Paths

/-!
## 3. Boundaries, cycles and exact sequences

[Read chapter 3](books/TopologySeminar.pdf#page=13)

We now replace a journey by a formal sum. The order of travel disappears, but each
oriented edge keeps an integer coefficient. Which changes of coefficients should be
invisible? A single filled triangle gives a complete test case.

Definition. In an additive group the neutral element is written 0. An abelian group
also satisfies a+b = b+a. An additive map preserves zero and sums. Its kernel consists
of inputs sent to zero. Its image consists of values attained. A chain complex of
abelian groups has boundary maps ∂ lowering degree by one, with ∂ ∘ ∂ = 0. A cycle lies
in the kernel of ∂. A boundary comes from one degree higher and is automatically a cycle.
Homology identifies cycles differing by a boundary.

Example. Identify the three vertices of a filled triangle, leaving its three edges
distinct. In our chain model the groups in degrees 2, 1 and 0 are ℤ, ℤ³ and ℤ.
Each edge is a loop, so its final vertex minus initial vertex is zero. Every triple
is a cycle. Order the edges 01, 02, 12. Traversing 01, then 12, then 20 runs backward
along 02. Thus the face boundary is 12 − 02 + 01. Multiplicity n gives (n,−n,n).

Lemma. The top boundary is injective. Two triples give the same one-dimensional
class exactly when their pairs (a+b,c−a) agree.

Proof. Read n from the first coordinate, proving injectivity. Adding (n,−n,n)
changes a+b by n−n and c−a by n−n. Conversely, if (a,b,c) and (d,e,f) have equal
pairs, put n = a−d. Then b−e = −n and c−f = n. Their difference is the required
boundary.
-/

theorem parachute_boundary_injective :
    Function.Injective (fun n : ℤ ↦ (n, -n, n)) :=
  fun _ _ h ↦ congrArg Prod.fst h

theorem parachute_one_class {p q : ℤ × ℤ × ℤ} :
    (∃ n : ℤ, p - q = (n, -n, n)) ↔
      (p.1 + p.2.1, p.2.2 - p.1) = (q.1 + q.2.1, q.2.2 - q.1) := by
  rcases p with ⟨a, b, c⟩
  rcases q with ⟨d, e, f⟩
  change (∃ n : ℤ, (a - d, b - e, c - f) = (n, -n, n)) ↔
    (a + b, c - a) = (d + e, f - d)
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨n, h₁, h₂, h₃⟩
    omega
  · rintro ⟨h₁, h₂⟩
    exact ⟨a - d, rfl, by omega, by omega⟩

/-!
Exercise. Find a unique representative with first coordinate zero. Compute it for (3,−1,4).

Hint. Subtract the boundary determined by the first coordinate.

Solution. Subtract (a,−a,a) to get (0,a+b,c−a), hence (0,2,1) in the example. Two such
representatives differing by a boundary force its first coordinate to vanish, so they
coincide. In particular the normalized representative is unique for every triple.
Each pair (u,v) occurs at (0,u,v). The proof packages the boundary relation as a
setoid, or equivalence relation, and the two inverse coordinate maps as an equivalence of
types.

Proof. To check that this quotient makes sense, observe that equality of coordinate
pairs is reflexive, symmetric and transitive. The lemma transfers each property to
the boundary relation. The inverse sends (u,v) to the class of (0,u,v). Applying
the coordinate rule to it recovers (u,v). In the other direction normalization
changes the original triple by a boundary, so it recovers its class.
-/

theorem parachute_invariants_surjective :
    Function.Surjective (fun p : ℤ × ℤ × ℤ ↦ (p.1 + p.2.1, p.2.2 - p.1)) := by
  rintro ⟨a, b⟩
  exact ⟨(0, a, b), by simp⟩

def parachuteBoundaries : Setoid (ℤ × ℤ × ℤ) where
  r p q := ∃ n : ℤ, p - q = (n, -n, n)
  iseqv := by
    constructor
    · intro p
      exact parachute_one_class.mpr rfl
    · intro p q h
      exact parachute_one_class.mpr (parachute_one_class.mp h).symm
    · intro p q r h k
      exact parachute_one_class.mpr ((parachute_one_class.mp h).trans
        (parachute_one_class.mp k))

def parachuteOneCoordinates : Quotient parachuteBoundaries ≃ ℤ × ℤ where
  toFun := Quotient.lift (fun p ↦ (p.1 + p.2.1, p.2.2 - p.1))
    (fun _ _ h ↦ parachute_one_class.mp h)
  invFun := fun p ↦ Quotient.mk _ (0, p.1, p.2)
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ p =>
      apply Quotient.sound
      apply parachute_one_class.mpr
      simp
  right_inv := by
    rintro ⟨a, b⟩
    change (0 + a, b - 0) = (a, b)
    simp

theorem unique_normal_form (p : ℤ × ℤ × ℤ) :
    ∃! q : ℤ × ℤ × ℤ, q.1 = 0 ∧ ∃ n : ℤ, p - q = (n, -n, n) := by
  rcases p with ⟨a, b, c⟩
  refine ⟨(0, a + b, c - a), ⟨rfl, parachute_one_class.mpr ?_⟩, ?_⟩
  · simp
  · rintro ⟨d, e, f⟩ ⟨hd, h⟩
    change d = 0 at hd
    subst d
    have hc := parachute_one_class.mp h
    change (a + b, c - a) = (0 + e, f - 0) at hc
    simpa using congrArg (fun t : ℤ × ℤ ↦ ((0 : ℤ), t)) hc.symm

theorem face_example :
    ∃ n : ℤ, ((3, -1, 4) : ℤ × ℤ × ℤ) - (0, 2, 1) = (n, -n, n) := by
  apply parachute_one_class.mpr
  decide

/-!
Exercise. Does the pair (2,1) also describe (4,−2,5)? Could it describe (4,−2,4)?
Show that the coordinate rule respects addition of triples.

Hint. Compare the second coordinate of the invariant before searching for a boundary.

Solution. The two pairs are (2,1) and (2,0), respectively. Only the first agrees with
the class of (3,−1,4). For the sum of two triples, regroup the first two coordinates
and distribute the subtraction in the third. The resulting pair is the componentwise
sum. Thus the coordinate map on triples is additive and its zero fiber consists of
the boundaries. This computation takes place in our displayed model.
-/

theorem face_comparison :
    (∃ n : ℤ, ((4, -2, 5) : ℤ × ℤ × ℤ) - (0, 2, 1) = (n, -n, n)) ∧
    ¬ (∃ n : ℤ, ((4, -2, 4) : ℤ × ℤ × ℤ) - (0, 2, 1) = (n, -n, n)) := by
  rw [parachute_one_class, parachute_one_class]
  decide

def faceCoordinates : (ℤ × ℤ × ℤ) →+ (ℤ × ℤ) where
  toFun p := (p.1 + p.2.1, p.2.2 - p.1)
  map_zero' := by simp
  map_add' := by
    rintro ⟨a, b, c⟩ ⟨d, e, f⟩
    change (a + d + (b + e), c + f - (a + d)) =
      (a + b + (d + e), c - a + (f - d))
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)

theorem face_kernel (p : ℤ × ℤ × ℤ) :
    faceCoordinates p = 0 ↔ ∃ n : ℤ, p = (n, -n, n) := by
  simpa [faceCoordinates] using (parachute_one_class (p := p) (q := 0)).symm

/-!
Workshop. In a sequence A → B → C → D → E write f, g, h, k for the additive maps
in order. We only need group axioms here. A group vanishes when all its elements are zero. Exactness
at a group means that the image entering it equals the kernel leaving it. Assuming
exactness at B, C and D, prove that C vanishes exactly when f is onto and k is injective.

Hint. Trace an element of C first toward D and then backward to B.

Solution. If C vanishes, g kills all of B and h has zero image. By exactness the image of f
is B and the kernel of k is zero, so equality of k-values forces the difference of inputs
to vanish. Indeed k(d) = k(e) gives k(d−e) = 0, so d−e is in the image of h.
That image contains only zero, hence d = e. Conversely, for any c we have k(h(c)) = 0 by exactness at D. Injectivity forces
h(c) = 0. Exactness at C supplies b with g(b) = c. Surjectivity writes b as f(a), and
exactness at B gives c = 0.
-/

theorem exact_five_middle_zero {A B C D E : Type*}
    [AddGroup A] [AddGroup B] [AddGroup C] [AddGroup D] [AddGroup E]
    (f : A →+ B) (g : B →+ C) (h : C →+ D) (k : D →+ E)
    (hfg : ∀ b, g b = 0 ↔ ∃ a, f a = b)
    (hgh : ∀ c, h c = 0 ↔ ∃ b, g b = c) (hhk : ∀ d, k d = 0 ↔ ∃ c, h c = d) :
    Subsingleton C ↔ Function.Surjective f ∧ Function.Injective k := by
  constructor
  · intro hc
    refine ⟨fun b ↦ (hfg b).mp (Subsingleton.elim _ _), ?_⟩
    intro d₁ d₂ hd
    have hz : k (d₁ - d₂) = 0 := by rw [map_sub, hd, sub_self]
    obtain ⟨c, hc'⟩ := (hhk (d₁ - d₂)).mp hz
    have he : c = 0 := Subsingleton.elim _ _
    rw [he, map_zero] at hc'
    exact sub_eq_zero.mp hc'.symm
  · rintro ⟨hf, hk⟩
    have hg (b : B) : g b = 0 := (hfg b).mpr (hf b)
    refine ⟨fun c₁ c₂ ↦ ?_⟩
    have all_zero (c : C) : c = 0 := by
      have hz : k (h c) = 0 := (hhk (h c)).mpr ⟨c, rfl⟩
      have hzero : h c = 0 := hk (hz.trans k.map_zero.symm)
      obtain ⟨b, rfl⟩ := (hgh c).mp hzero
      exact hg b
    exact (all_zero c₁).trans (all_zero c₂).symm

/-!
Definition. A chain map is a degree-preserving family of additive maps commuting with the
boundaries. A chain homotopy s raises degree by one and satisfies f − g = ∂s + s∂.
Keep the two boundaries distinct. The left ∂ acts in the target, the right ∂ acts
in the source.

Theorem. Chain homotopy is an equivalence relation. Chain homotopic maps induce
equal maps on homology in each degree where both homology objects exist.

Proof. Use zero for reflexivity, negate s to reverse the equation, and add two
homotopies to compose them. If z is a cycle, then (f−g)(z) = ∂s(z) since ∂z = 0.
The two images represent the same class. The next exercise isolates this calculation.

Exercise. Let d be the source boundary and b the target boundary from one degree
higher. Assume d, b, f, g, s and t are additive. If f(x) − g(x) = b(s(x)) + t(d(x)), exhibit a preimage under b of the
difference on a cycle z.

Hint. A homomorphism sends zero to zero.

Solution. Substitute d(z) = 0. The second summand becomes t(0) = 0, leaving
b(s(z)). The required preimage is s(z).
-/

theorem cycle_difference {A B C D : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    (d : A →+ B) (b : C →+ D) (f g : A →+ D) (s : A →+ C) (t : B →+ D)
    (h : ∀ x, f x - g x = b (s x) + t (d x)) (z : A) (hz : d z = 0) :
    ∃ w, f z - g z = b w := by
  exact ⟨s z, by rw [h, hz, map_zero, add_zero]⟩

/-!
Reading note. The general theorem uses a preadditive category. Arrows with fixed
source and target form an abelian group, and composition distributes over addition.
A complex shape specifies which indices can be joined by a differential. In the
abstract proof restrict the homotopy identity to the cycles arrow. Its composite
with the outgoing boundary is zero, killing the second term. The first factors
through the incoming boundary, so its composite with projection to homology is
zero. This gives equal maps after projection from cycles. That projection is an
epimorphism, meaning it can be cancelled on the left. Mathlib supplies this
argument through the homology map equality for a homotopy.

Definition. In singular chains the generators in degree n are continuous maps
from the standard n-simplex to a space. The simplex consists of n+1 nonnegative
real coordinates summing to one. In degree zero the boundary is zero. In positive
degrees the boundary of a generator is the alternating sum
of its restrictions obtained by setting one coordinate at a time to zero.

Theorem. A retraction of spaces gives a retraction in singular homology in every
nonnegative degree. The coefficient category is preadditive, has homology and
admits the small coproducts used to collect the simplex generators.

Proof. A map acts by postcomposing each simplex. This commutes with restriction
to a face. It preserves composition and identities, and so does the induced map
on homology. Such an assignment is called a functor. Apply it to r ∘ i = id to
obtain H(r) ∘ H(i) = id. No choice of cycle representatives enters this step.

Scope. The triangle quotient has a bijection with integer pairs. Its comparison
with singular homology would require a separate theorem. The retraction uses functoriality.
-/

section Homology

open CategoryTheory

theorem chain_homotopy_equivalence {V : Type*} [Category V] [Preadditive V]
    {ι : Type*} {c : ComplexShape ι} (K L : HomologicalComplex V c) :
    Equivalence (fun f g : K ⟶ L ↦ Nonempty (Homotopy f g)) :=
  ⟨fun f ↦ ⟨Homotopy.refl f⟩, fun ⟨h⟩ ↦ ⟨h.symm⟩, fun ⟨h⟩ ⟨k⟩ ↦ ⟨h.trans k⟩⟩

theorem chain_homotopy_induces_equal {V : Type*} [Category V] [Preadditive V]
    {ι : Type*} {c : ComplexShape ι} {K L : HomologicalComplex V c} {f g : K ⟶ L}
    (h : Homotopy f g) (i : ι) [K.HasHomology i] [L.HasHomology i] :
    HomologicalComplex.homologyMap f i = HomologicalComplex.homologyMap g i := by
  classical
  exact h.homologyMap_eq i

theorem singular_retract_split {V : Type*} [Category V] [Preadditive V]
    [Limits.HasCoproducts.{0} V] [CategoryWithHomology V] (R : V) (n : ℕ)
    {A X : TopCat.{0}} (i : A ⟶ X) (r : X ⟶ A) (hr : i ≫ r = CategoryStruct.id A) :
    let H := (_root_.AlgebraicTopology.singularHomologyFunctor V n).obj R
    H.map i ≫ H.map r = CategoryStruct.id (H.obj A) := by
  dsimp only
  rw [← Functor.map_comp, hr]
  exact ((_root_.AlgebraicTopology.singularHomologyFunctor V n).obj R).map_id A

end Homology

/-!
## 4. Testing chains with cochains

[Read chapter 4](books/TopologySeminar.pdf#page=20)

Suppose a measuring device assigns an element of an abelian group G to each chain,
and the reading on a sum is the sum of the readings. When does the device measure
a homology class, independently of the chain chosen to represent it?

Definition. A cochain is an additive map φ from a chain group A to G. For a boundary
d from B to A, the coboundary δφ is the map on B given by φ ∘ d. A cocycle has
zero coboundary. Cohomology identifies two cocycles if their difference is a coboundary.
Pullback along f means precomposition by f.

Lemma. Taking coboundary twice gives zero. Pullback reverses composition and
commutes with coboundary for maps respecting the boundary.

Proof. The double coboundary on x is φ(∂∂x) = φ(0) = 0. Pulling back along g ∘ f
evaluates as φ(g(f(x))), which pulls back along g first and f second. For the last
claim take boundaries dX from B to A and dY from D to C, with maps f₁ from B to D
and f₀ from A to C. If f₀ ∘ dX = dY ∘ f₁, applying φ to both sides gives the
required equality on every chain in B.
-/

section Cochains

variable {A B C G : Type*} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup C] [AddCommGroup G]

def coboundary (d : B →+ A) (φ : A →+ G) : B →+ G := φ.comp d

theorem coboundary_squared (d₁ : B →+ A) (d₂ : C →+ B) (h : d₁.comp d₂ = 0)
    (φ : A →+ G) : coboundary d₂ (coboundary d₁ φ) = 0 := by
  ext x
  have hz : d₁ (d₂ x) = 0 := DFunLike.congr_fun h x
  change φ (d₁ (d₂ x)) = 0
  rw [hz, map_zero]

theorem pullback_comp (f : A →+ B) (g : B →+ C) (φ : C →+ G) :
    φ.comp (g.comp f) = (φ.comp g).comp f := rfl

theorem pullback_coboundary {D : Type*} [AddCommGroup D]
    (dX : B →+ A) (dY : D →+ C) (f₀ : A →+ C) (f₁ : B →+ D)
    (h : f₀.comp dX = dY.comp f₁) (φ : C →+ G) :
    coboundary dX (φ.comp f₀) = (coboundary dY φ).comp f₁ := by
  change φ.comp (f₀.comp dX) = φ.comp (dY.comp f₁)
  rw [h]

/-!
Exercise. Prove that a cochain has zero coboundary exactly when it gives equal
readings on every two chains whose difference is a boundary. Why do cohomologous
cochains agree on cycles?

Hint. For the converse compare a boundary with zero. For the second claim evaluate
the difference of the two cochains.

Solution. Write x−y = d(z). Then φ(x)−φ(y) = φ(d(z)), which vanishes for a cocycle.
Conversely take x = d(z) and y = 0. Equality of readings forces φ(d(z)) = 0 for
each z. Finally, write d′ for the outgoing boundary. If φ−ψ = u ∘ d′ and d′(z) = 0,
the difference at z is u(0) = 0.
These two checks allow both representatives in a pairing to change independently.
-/

theorem cocycle_test (d : B →+ A) (φ : A →+ G) :
    coboundary d φ = 0 ↔
      ∀ x y, (∃ z, x - y = d z) → φ x = φ y := by
  constructor
  · rintro h x y ⟨z, hz⟩
    apply sub_eq_zero.mp
    rw [← map_sub, hz]
    exact DFunLike.congr_fun h z
  · intro h
    ext z
    have hz := h (d z) 0 ⟨z, sub_zero _⟩
    change φ (d z) = 0
    exact hz.trans φ.map_zero

theorem same_value_on_cycles (d : B →+ A) (φ ψ : B →+ G) (u : A →+ G)
    (h : ∀ b, φ b - ψ b = u (d b)) (z : B) (hz : d z = 0) : φ z = ψ z := by
  apply sub_eq_zero.mp
  rw [h, hz, map_zero]

/-!
Reading note. Chapter 1 produced a section and a retraction. In abelian groups
a section does even more. It separates the coordinates detected by the projection
from those it loses.

Example. If an additive map p from B to A has an additive section s with p ∘ s = id, then B
is additively equivalent to A times the kernel of p.

Proof. Send b to (p(b), b − s(p(b))). Applying p to the second coordinate
gives p(b) − p(s(p(b))) = p(b) − p(b) = 0. The
reverse formula takes (a,k) to s(a) + k. Its image under p is a, so recovering the kernel
coordinate gives k. Starting with b, the terms involving s cancel. Additivity follows by
distributing p and s over sums and commuting the summands.
-/

def splitting (p : B →+ A) (s : A →+ B) (hs : ∀ a, p (s a) = a) :
    B ≃+ A × p.ker where
  toFun b := (p b, ⟨b - s (p b), by
    change p (b - s (p b)) = 0
    rw [map_sub, hs, sub_self]⟩)
  invFun q := s q.1 + q.2.val
  left_inv b := by
    change s (p b) + (b - s (p b)) = b
    abel
  right_inv := by
    rintro ⟨a, ⟨b, hb⟩⟩
    have hb' : p b = 0 := hb
    have hp : p (s a + b) = a := by rw [map_add, hs, hb', add_zero]
    apply Prod.ext hp
    exact Subtype.ext (show s a + b - s (p (s a + b)) = b by rw [hp]; abel)
  map_add' b c := by
    apply Prod.ext (p.map_add b c)
    apply Subtype.ext
    change b + c - s (p (b + c)) = (b - s (p b)) + (c - s (p c))
    rw [map_add, map_add]
    abel

/-!
Example. Let p send (m,n) to m and choose the diagonal section s(m) = (m,m).
Then the invisible part is (0,n−m). For (3,8) the new coordinates are 3 and 5.

Proof. Subtraction gives (m,n) − (m,m) = (0,n−m). The two coordinates (m,n−m)
recover (m,n) by sending (a,b) to (a,a+b). The reverse composite also cancels
the added a. Each coordinate is additive by regrouping integer sums.
-/

def diagonalCoordinates : (ℤ × ℤ) ≃+ (ℤ × ℤ) where
  toFun p := (p.1, p.2 - p.1)
  invFun q := (q.1, q.1 + q.2)
  left_inv := by
    rintro ⟨m, n⟩
    exact Prod.ext rfl (show m + (n - m) = n by omega)
  right_inv := by
    rintro ⟨a, b⟩
    exact Prod.ext rfl (show a + b - a = b by omega)
  map_add' := by
    rintro ⟨m, n⟩ ⟨a, b⟩
    exact Prod.ext rfl (show n + b - (m + a) = n - m + (b - a) by omega)

theorem diagonal_sample : diagonalCoordinates (3, 8) = (3, 5) := by
  decide

/-!
Exercise. In a sequence infinite in both directions, repeat multiplication by two on the integers modulo four.
Compute each value using residues 0, 1, 2 and 3, reducing every result modulo four. Is this sequence exact?
What happens after applying additive maps to the integers modulo two?

Hint. List the images of the four residues and then evaluate φ(2x).

Solution. The images are 0, 2, 0, 2 in order. The kernel and image are both the even
residues. For any additive φ into the integers modulo two, φ(2x) = φ(x) + φ(x) = 0. Thus
the dual differentials all vanish. The reduction from residues modulo four to residues
modulo two is well defined since 2 divides 4. It sends one to one. It lies in the entire kernel but outside the zero image,
so exactness fails after dualizing.
-/

theorem zmod_four_periodic_exact (x : ZMod 4) :
    (2 : ZMod 4) * x = 0 ↔ ∃ y : ZMod 4, 2 * y = x := by
  revert x
  decide

theorem zmod_four_resolution_dual_zero (φ : ZMod 4 →+ ZMod 2) (x : ZMod 4) :
    φ (2 * x) = 0 := by
  rw [two_mul, map_add]
  have h : ∀ a : ZMod 2, a + a = 0 := by decide
  exact h _

theorem zmod_four_dual_not_exact :
    ∃ φ : ZMod 4 →+ ZMod 2, (∀ x, φ (2 * x) = 0) ∧
      ¬ ∃ ψ : ZMod 4 →+ ZMod 2, ∀ x, ψ (2 * x) = φ x := by
  let r : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
  refine ⟨r.toAddMonoidHom, zmod_four_resolution_dual_zero _, ?_⟩
  rintro ⟨ψ, hψ⟩
  have h : (0 : ZMod 2) = 1 := calc
    0 = ψ (2 * 1) := (zmod_four_resolution_dual_zero ψ 1).symm
    _ = r 1 := hψ 1
    _ = 1 := map_one r
  exact zero_ne_one h

/-!
Workshop. A path cochain assigns a value in G to every path. Suppose concatenation adds
values and paths with the same endpoints have equal values. On a path-connected space, find
a potential u such that the value of every path from a to b is u(b) − u(a).

Hint. Choose the same starting point for all measurements.

Solution. Fix a basepoint and choose a path q(a) from it to each a. Set u(a) equal to the
value on q(a). Following q(a) by p ends where q(b) ends. Endpoint independence says their
values agree, and additivity rewrites that equality as u(a) + φ(p) = u(b). Subtract u(a). The potential is a function on points, with no continuity requirement.

Scope. This last result constructs a potential under the two explicit path hypotheses. It
makes no claim that every cocycle has endpoint-independent values.
-/

variable {X : Type*} [TopologicalSpace X]
variable (φ : ∀ {a b : X}, Path a b → G)
variable (hadd : ∀ {a b c : X} (p : Path a b) (q : Path b c),
  φ (p.trans q) = φ p + φ q)

include hadd in
theorem endpoint_cochain_is_coboundary [PathConnectedSpace X] (base : X)
    (hendpoint : ∀ {a b : X} (p q : Path a b), φ p = φ q) :
    ∃ u : X → G, ∀ {a b : X} (p : Path a b), φ p = u b - u a := by
  let q (a : X) := PathConnectedSpace.somePath base a
  refine ⟨fun a ↦ φ (q a), ?_⟩
  intro a b p
  have h := hendpoint ((q a).trans p) (q b)
  rw [hadd] at h
  rw [eq_sub_iff_add_eq, add_comm]
  exact h

/-!
Exercise. On a path-connected space, if two potentials u and v give the same reading
on every path, how much
freedom remains? Conversely, prove that a constant shift preserves all readings.

Hint. Compare the values at one basepoint and at the end of a path from it.

Solution. Choose a path from the basepoint o to an arbitrary b. The equations
u(b)−u(o) = v(b)−v(o) imply v(b) = u(b) + (v(o)−u(o)). The shift is independent
of b. Conversely, in (u(b)+c)−(u(a)+c) the two copies of c cancel.
-/

theorem potential_unique [PathConnectedSpace X] (base : X) (u v : X → G)
    (h : ∀ {a b : X}, Path a b → u b - u a = v b - v a) :
    ∃ c : G, ∀ b, v b = u b + c := by
  refine ⟨v base - u base, fun b ↦ ?_⟩
  have he := h (PathConnectedSpace.somePath base b)
  calc
    v b = (v b - v base) + v base := (sub_add_cancel _ _).symm
    _ = (u b - u base) + v base := by rw [he]
    _ = u b + (v base - u base) := by abel

theorem shift_reading {T : Type*} (u : T → G) (c : G) (a b : T) :
    (u b + c) - (u a + c) = u b - u a := by abel

end Cochains

/-!
## 5. Two ways to join a cube

[Read chapter 5](books/TopologySeminar.pdf#page=26)

Return to the two arrays on the cover. Read the rows and then the columns. Why can a
change of reading order force a group to be commutative? The square has a second
direction of travel, and its edges carry a common value.

Definition. Fix a point x. A based n-loop is a continuous map from the unit n-cube
to X carrying the entire boundary to x. The boundary consists of tuples with at
least one coordinate equal to zero or one. Deform a cube while fixing these boundary
values. Its class belongs to the nth homotopy set. Lean also permits an arbitrary
index type N in place of the finite set of n coordinates.

Construction. In direction i, place the first cube on the half with coordinate at
most 1/2, replacing t by 2t. On the other half use the second cube at 2t−1.
Both maps give x on the joining plane. Pasting works as in Chapter 1. The same
formula applied at each time to two homotopies descends to an operation on classes.

Example. Put a, b above c, d in a square. Let H join each row along i and V stack
the rows along j. The interchange law says V(H(a,b),H(c,d)) = H(V(a,c),V(b,d))
for distinct i and j.

Proof. In the first half of each coordinate the two evaluations use a, rescaled
at both coordinates. Switching only i to its second half selects b, switching only
j selects c, and switching both selects d. The rescalings commute because i and j
are different. On a seam every applicable face gives x. Thus the raw cubes agree
pointwise, before any homotopy is taken.
-/

section Cubes

open ContinuousMap
open scoped Topology.Homotopy Topology

variable {N X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {x : X}

theorem interchange [DecidableEq N] {i j : N} (h : i ≠ j)
    (a b c d : Ω^ N X x) :
    GenLoop.transAt j (GenLoop.transAt i a b) (GenLoop.transAt i c d) =
      GenLoop.transAt i (GenLoop.transAt j a c) (GenLoop.transAt j b d) :=
  GenLoop.transAt_distrib h.symm a b c d

/-!
Theorem. On any set, two binary operations with a common two-sided unit and the interchange law
coincide and are commutative.

Proof. Write H for joining a row and V for stacking rows. Put a and b on the main diagonal
and the unit e elsewhere. Combining rows first gives V(a,b). Combining columns first gives
H(a,b). Now place a at top right and b at bottom left, filling the other corners with e.
Combining rows gives V(a,b) again, while columns give H(b,a). The previous equality
identifies the products and the new equality proves commutativity.
The two arrays give two applications of the law. Each application keeps its array fixed.
-/

theorem two_products {T : Type*} (H V : T → T → T) (e : T)
    (hl : ∀ a, H e a = a) (hr : ∀ a, H a e = a)
    (vl : ∀ a, V e a = a) (vr : ∀ a, V a e = a)
    (swap : ∀ a b c d, V (H a b) (H c d) = H (V a c) (V b d))
    (a b : T) : V a b = H a b ∧ H a b = H b a := by
  have diag := swap a e e b
  rw [hr, hl, vr, vl] at diag
  have anti := swap e a b e
  rw [hl, hr, vl, vr] at anti
  exact ⟨diag, diag.symm.trans anti⟩

/-!
Exercise. Must either operation be assumed associative? Derive associativity of H
using the hypotheses of the theorem.

Hint. Put e in the bottom left corner and replace every V by H.

Solution. The interchange law on rows (a,b) and (e,c) gives V(H(a,b),c) =
H(a,V(b,c)). The preceding theorem identifies both occurrences of V with H.
No associativity was used to obtain that theorem.
-/

theorem associative_of_interchange {T : Type*} (H V : T → T → T) (e : T)
    (hl : ∀ a, H e a = a) (hr : ∀ a, H a e = a)
    (vl : ∀ a, V e a = a) (vr : ∀ a, V a e = a)
    (swap : ∀ a b c d, V (H a b) (H c d) = H (V a c) (V b d))
    (a b c : T) : H (H a b) c = H a (H b c) := by
  have eq (s t : T) := (two_products H V e hl hr vl vr swap s t).1
  have h := swap a b e c
  rw [hl, vr, eq, eq] at h
  exact h

/-!
Exercise. Apply the two-product argument to higher homotopy groups. Which part
requires dimension at least two?

Hint. Decide at which stage the class of a constant half-cube is a genuine identity.
Then write down the order of multiplication before passing to representatives.

Solution. With a pause on the left, the active coordinate follows the function max(0,2t−1). Interpolate this
function linearly to t as in Chapter 2. A pause on the right uses min(2t,1).
Each interpolation fixes the endpoints and leaves the other coordinates alone,
so the boundary stays fixed. The constant class is therefore a two-sided unit.
The class of a join is independent of the chosen axis. This is the axis theorem
from Mathlib, which compares the group structures obtained from different directions.

Notation. In Lean the product of classes P and Q is represented by joining q first,
then p. Thus the product (A B)(C D) uses the array with rows (d,c) and (b,a).
Joining columns first gives (A C)(B D). The next proof descends the interchange
law to products in precisely that order. Apply the two-product theorem with both
operations equal to this multiplication to obtain commutativity. In dimension
n+2 use axes 0 and 1. Dimension one supplies no second axis, so the argument
gives no conclusion there.
-/

theorem axes_homotopic [DecidableEq N] (i j : N) (a b : Ω^ N X x) :
    GenLoop.Homotopic (GenLoop.transAt i a b) (GenLoop.transAt j a b) :=
  Quotient.exact (HomotopyGroup.transAt_indep j a b)

theorem product_interchange [DecidableEq N] [Nonempty N] {i j : N} (h : i ≠ j)
    (a b c d : HomotopyGroup N X x) : (a * b) * (c * d) = (a * c) * (b * d) := by
  induction a using Quotient.inductionOn with
  | _ a =>
    induction b using Quotient.inductionOn with
    | _ b =>
      induction c using Quotient.inductionOn with
      | _ c =>
        induction d using Quotient.inductionOn with
        | _ d =>
          let mul : HomotopyGroup N X x → HomotopyGroup N X x →
              HomotopyGroup N X x := (· * ·)
          have block (u v : N) (p q r s : Ω^ N X x) :
              mul (mul ⟦p⟧ ⟦q⟧) (mul ⟦r⟧ ⟦s⟧) =
                ⟦GenLoop.transAt v (GenLoop.transAt u s r) (GenLoop.transAt u q p)⟧ :=
            (congrArg₂ mul (HomotopyGroup.mul_spec (i := u) (p := p) (q := q))
              (HomotopyGroup.mul_spec (i := u) (p := r) (q := s))).trans
                (HomotopyGroup.mul_spec (i := v))
          have he := congrArg (Quotient.mk (GenLoop.Homotopic.setoid N x))
            (interchange h d c b a)
          exact (block i j a b c d).trans (he.trans (block j i a c b d).symm)

theorem higher_homotopy_comm (n : ℕ) (a b : π_ (n + 2) X x) : a * b = b * a := by
  let i : Fin (n + 2) := ⟨0, by omega⟩
  let j : Fin (n + 2) := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro he
    have hf : (0 : ℕ) = 1 := congrArg Fin.val he
    contradiction
  exact (two_products (· * ·) (· * ·) 1 one_mul mul_one one_mul mul_one
    (product_interchange hij) a b).2

/-!
Workshop. A continuous map f sends x to f(x). Construct its action on based cube classes
and check the laws for composition and identity.

Hint. Separate the boundary check from independence of the representative.

Solution. Follow the cube by f. Boundary values become f(x). Following a relative homotopy
by f gives a relative homotopy, so the operation is well defined on classes. On a
representative p the two ways of composing maps both evaluate to g(f(p(t))). The identity
leaves each value unchanged. Quotient induction extends these computations to all classes.

Example. In dimension zero the cube consists of one point and has empty boundary. A map
selects a point of X and a homotopy between such maps is a path. Thus the set of classes is
the set of path components. The map evaluates at the unique empty tuple. Its inverse
uses a constant map. Evaluation and reconstruction agree on the nose for points and
on classes for the two quotients.

Scope. The induced maps preserve multiplication when a coordinate is available. The final
equivalence in degree zero concerns sets. The commutative group statement starts in degree
two.
-/

def postcomposeLoop (f : C(X, Y)) (p : Ω^ N X x) : Ω^ N Y (f x) :=
  ⟨f.comp p.val, fun t ht ↦ congrArg f (GenLoop.boundary p t ht)⟩

def induced (f : C(X, Y)) : HomotopyGroup N X x → HomotopyGroup N Y (f x) :=
  Quotient.map (postcomposeLoop f) (fun _ _ h ↦ ContinuousMap.HomotopicRel.comp_continuousMap h f)

theorem induced_comp (f : C(X, Y)) (g : C(Y, Z)) (p : HomotopyGroup N X x) :
    induced (g.comp f) p = induced g (induced f p) := by
  induction p using Quotient.inductionOn
  rfl

theorem induced_id (p : HomotopyGroup N X x) : induced (ContinuousMap.id X) p = p := by
  induction p using Quotient.inductionOn
  rfl

def pathComponents (x : X) : π_ 0 X x ≃ ZerothHomotopy X :=
  HomotopyGroup.pi0EquivZerothHomotopy

/-!
Exercise. Check the missing group law for the induced map. Prove that postcomposition
preserves the product whenever at least one coordinate is available.

Hint. Test on representatives. Does f affect which half of the interval is used?

Solution. Choose a coordinate i. In either half, applying f after selecting the
rescaled cube gives exactly the value of the corresponding postcomposed cube.
The same is true on the seam since the common value x goes to f(x).
Take quotients and use the reversed order of the two representatives on both sides.
-/

theorem induced_mul [DecidableEq N] [Nonempty N] (f : C(X, Y))
    (a b : HomotopyGroup N X x) :
    induced f (a * b) = induced f a * induced f b := by
  let i := Classical.arbitrary N
  induction a using Quotient.inductionOn with
  | _ p =>
    induction b using Quotient.inductionOn with
    | _ q =>
      have he : postcomposeLoop f (GenLoop.transAt i q p) =
          GenLoop.transAt i (postcomposeLoop f q) (postcomposeLoop f p) := by
        apply Subtype.ext
        ext t
        change f ((GenLoop.transAt i q p) t) =
          (GenLoop.transAt i (postcomposeLoop f q) (postcomposeLoop f p)) t
        simp only [GenLoop.transAt, GenLoop.coe_copy]
        split <;> rfl
      have hq := congrArg (Quotient.mk (GenLoop.Homotopic.setoid N (f x))) he
      exact (congrArg (induced f)
        (HomotopyGroup.mul_spec (i := i) (p := p) (q := q))).trans
          (hq.trans (HomotopyGroup.mul_spec (i := i)
            (p := postcomposeLoop f p) (q := postcomposeLoop f q)).symm)

end Cubes

/-!
[Check the declaration index](books/TopologySeminar.pdf#page=32)

-/

end MathBooks.TopologySeminar
