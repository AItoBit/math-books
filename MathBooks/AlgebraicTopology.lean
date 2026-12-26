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

namespace MathBooks.AlgebraicTopology

/-!
# Algebraic Topology

[Open the book](books/AlgebraicTopology.pdf#page=1)

A path remembers every turn of a walk. Its homotopy class remembers which obstacles the
walk can pass. How can we calculate with that smaller amount of information? Each chapter
constructs an invariant, identifies the choices it forgets and tests the result on a
concrete problem.

Reading routes. For geometry, follow Chapters 1, 2 and 5 from deformations to commuting
products of higher loops. For the algebra of holes, read Chapters 1, 3 and 4, keeping the
retraction identity from Chapter 1 in view. In a workshop, try to specify the domain and
codomain of each arrow before uncovering its proof.

Conventions. A map of spaces is continuous. A composite g ∘ f acts by f first. In the
categorical notation used by Lean, f ≫ g denotes the same composite. An equivalence of
types gives mutually inverse functions. For an additive equivalence we must also verify
preservation of sums.
-/

/-!
## 1. Deformations and retracts

[Read chapter 1](books/AlgebraicTopology.pdf#page=3)

A homotopy from f to g is a continuous map H on the product of the closed unit interval and
the domain, with H(0,x) = f(x) and H(1,x) = g(x). Write f ≃ g. A nullhomotopic map can be
deformed to a constant. A space is contractible when its identity is nullhomotopic.

Lemma. Homotopy is an equivalence relation. Replacing the forward map of a homotopy
equivalence by a homotopic map leaves the same inverse available.

Proof. Hold a map fixed in time for reflexivity. Substitute 1 − t to reverse a deformation.
For transitivity run the first deformation at twice its speed up to t = 1/2, then the
second at twice its speed. The two formulas coincide along the seam, so the closed-set
pasting lemma gives continuity. Composing a homotopy with fixed maps at either end
preserves these endpoint equations. Compose the proposed replacement with the old inverse
on each side and append the original homotopies to the two identities.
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
Example. Suppose the identity of X deforms to f with all final points in A. During the
motion every point that starts in A stays there. Then the inclusion of A into X is a
homotopy equivalence.

Proof. Regard f as a map r into A, using the final-point condition. Including after r gives
f, homotopic to the identity by reversal. For the other composite restrict the same
homotopy to A throughout the interval. The stay-in-A hypothesis is exactly what makes this
restriction A-valued. Points in A may move.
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
Theorem. A retract of a contractible space is contractible. Here a retraction r and
inclusion i satisfy r ∘ i = id on the smaller space Y.

Proof. If H contracts X to p, the formula r(H(t,i(y))) contracts Y to r(p). At time zero
use the retraction equation. At time one the result is independent of y. Each operation is
continuous.

Exercise. Characterize contractibility by testing all maps out of X. Then test all maps
into X.

Hint. One map belongs to both families.

Solution. A contraction of X can be followed by any map out of X or preceded by any map
into X. In either case it gives a homotopy to a constant. Conversely each test includes the
identity on X. Its nullhomotopy is a contraction. Lean only needs test spaces in the same
universe as X for either converse.
-/

theorem retract_contractible [ContractibleSpace X] (i : C(Y, X)) (r : C(X, Y))
    (h : r.comp i = ContinuousMap.id Y) : ContractibleSpace Y := by
  rw [contractible_iff_id_nullhomotopic, ← h]
  exact ((id_nullhomotopic X).comp_left i).comp_right r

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
Workshop. Suppose f has a right inverse g up to homotopy and a possibly different left
inverse h up to homotopy. Can one choose a single inverse? What if the two composites are
themselves homotopy equivalences?

Hint. Start with g = id on X composed with g, then replace that identity by h ∘ f.

Solution. We have g ≃ h ∘ f ∘ g ≃ h, using the left inverse first and the right inverse
second. Hence g ∘ f ≃ h ∘ f ≃ id. This proves both inverse laws for g. In the second
problem, compose g on the right with an inverse of f ∘ g and h on the left with an inverse
of h ∘ f. The adjusted maps satisfy the first problem.

Scope. These are unbased homotopies of continuous maps between arbitrary topological
spaces. The constructions supply the actual inverse maps and their homotopy witnesses.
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

section Paths

open CategoryTheory

variable {X : Type*} [TopologicalSpace X]

attribute [local instance] Path.Homotopic.setoid

/-!
## 2. Path classes and the fundamental group

[Read chapter 2](books/AlgebraicTopology.pdf#page=6)

A path p from x to y is a continuous map of the unit interval with those prescribed
endpoints. A homotopy of paths keeps both endpoints fixed throughout. Concatenation p then
q uses the two halves of the interval. On homotopy classes one may change the speed, so
associativity holds and constant paths are units. Reversal gives an inverse, since a round
trip can be shortened continuously to a stationary path.

The classes form a groupoid, a category in which every arrow has an inverse. At one fixed
point x the arrows from x to itself form the fundamental group.

Lemma. Suppose p₀ followed by q₀ is homotopic to p₁ followed by q₁. If the q paths are
homotopic, so are the p paths. The corresponding left cancellation also holds.

Proof. Pass to path classes. Replace the equal final classes by Q and compose both sides on
the right with its inverse. Associativity cancels the detour. For left cancellation compose
on the left with the inverse initial class. Equality in the quotient means precisely
endpoint-preserving homotopy.
-/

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
Example. A path from x to y transports loops at x to loops at y. Travel from y to x along
the reversed path, execute the loop and return to y. The transport is a group isomorphism
and homotopic paths yield the same isomorphism.

Proof. In a product of two transported loops, the middle trip cancels with its reverse.
Transport along the reversed path undoes the original operation. Both formulas use only the
class of the transporting path, so replacing its representative changes nothing. In a
path-connected space choose any connecting path to exhibit an isomorphism.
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
Exercise. A simply connected space is path connected and admits just one homotopy class of
paths between any two points. Show that every based loop is contractible through based
loops. Is this test sufficient if one assumes path connectedness?

Hint. Compare paths with a common return trip.

Solution. Apply uniqueness to a loop and the stationary path. Conversely, for p and q from
x to y append the reverse of q to both. The resulting loops at x are each homotopic to the
stationary loop by the test. They are homotopic to each other by transitivity. Cancel the
common return trip by the lemma.

Workshop. A pair of walks start at x and end at y. They return to x by different routes.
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
  let a := FundamentalGroupoid.mk x
  let b := FundamentalGroupoid.mk y
  let P : a ⟶ b := ⟦p⟧
  let Q : a ⟶ b := ⟦q⟧
  let R : b ⟶ a := ⟦q.symm⟧
  have he : P ≫ R = Q ≫ R := by
    change (⟦p.trans q.symm⟧ : Path.Homotopic.Quotient x x) = ⟦q.trans q.symm⟧
    exact Quotient.sound ((h x (p.trans q.symm)).trans (h x (q.trans q.symm)).symm)
  exact Quotient.exact ((cancel_mono R).mp he)

end Paths

/-!
## 3. Boundaries, cycles and exact sequences

[Read chapter 3](books/AlgebraicTopology.pdf#page=9)

A chain complex consists of abelian groups in successive degrees with maps ∂ lowering
degree by one and satisfying ∂ ∘ ∂ = 0. A cycle lies in the kernel of ∂. A boundary comes
from one degree higher and is automatically a cycle. Homology identifies cycles differing
by a boundary.

Example. Take an oriented triangle and identify all three vertices, leaving its three edges
distinct. All edges are now loops, so every integer triple is a one-cycle. Order the edges
01, 02, 12. The oriented face has boundary 12 − 02 + 01. Thus the top boundary sends n to
(n,−n,n).

Lemma. This boundary is injective. Two triples give the same one-dimensional homology class
exactly when their pairs (a+b,c−a) agree.

Proof. Read n from the first coordinate, proving injectivity. Adding (n,−n,n) leaves both
sums unchanged. Conversely, if (a,b,c) and (d,e,f) have equal pairs, put n = a−d. Equality
of the first entries gives b−e = −n and equality of the second gives c−f = n. Their
difference is the required boundary.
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
coincide. Each pair (u,v) occurs at (0,u,v). The proof packages the boundary relation as a
setoid, or equivalence relation, and the two inverse coordinate maps as an equivalence of
types.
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

theorem face_example :
    ∃ n : ℤ, ((3, -1, 4) : ℤ × ℤ × ℤ) - (0, 2, 1) = (n, -n, n) := by
  apply parachute_one_class.mpr
  decide

/-!
Workshop. In a sequence A → B → C → D → E write f, g, h, k for the maps in order. Exactness
at a group means that the image entering it equals the kernel leaving it. Assuming
exactness at B, C and D, prove that C vanishes exactly when f is onto and k is injective.

Hint. Trace an element of C first toward D and then backward to B.

Solution. If C vanishes, g kills all of B and h has zero image. By exactness the image of f
is B and the kernel of k is zero, so equality of k-values forces the difference of inputs
to vanish. Conversely, for any c we have k(h(c)) = 0 by exactness at D. Injectivity forces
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
A chain map is a degree-preserving family of additive maps commuting with the boundaries.
For singular chains the generators in degree n are continuous maps from the standard
n-simplex to the space. The simplex consists of n+1 nonnegative real coordinates summing
to one. The boundary of a generator is the alternating sum of its restrictions to faces,
obtained by setting one coordinate at a time to zero.

Theorem. Chain homotopy is an equivalence relation. Chain homotopic maps give the same map
on homology. Also, a retraction of spaces gives a retraction in singular homology.

Proof. A chain homotopy s raises degree by one and satisfies f − g = ∂s + s∂. The zero
homotopy, negation and addition give the three equivalence laws. Evaluating at a cycle
kills s∂, so the two images differ by the boundary ∂s. In singular homology a map acts by
postcomposing each continuous simplex. Postcomposition preserves identities and
compositions, hence sends the equation r ∘ i = id to the same equation for the induced
maps.

Scope. The triangle calculation uses its displayed chain complex and gives a bijection on
classes. The final two results use Mathlib's general homology construction and singular
homology functor, respectively.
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
    {A X : TopCat.{0}} (i : A ⟶ X) (r : X ⟶ A) (hr : i ≫ r = 𝟙 A) :
    let H := (_root_.AlgebraicTopology.singularHomologyFunctor V n).obj R
    H.map i ≫ H.map r = 𝟙 (H.obj A) := by
  dsimp only
  rw [← Functor.map_comp, hr]
  exact ((_root_.AlgebraicTopology.singularHomologyFunctor V n).obj R).map_id A

end Homology

section Cochains

variable {A B C G : Type*} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup C] [AddCommGroup G]

/-!
## 4. Testing chains with cochains

[Read chapter 4](books/AlgebraicTopology.pdf#page=13)

Fix an abelian coefficient group G. A cochain is an additive map φ from a chain group to G.
Its coboundary δφ evaluates a higher chain by first taking its boundary. A cocycle has zero
coboundary. Cohomology identifies two cocycles if their difference is a coboundary.

Lemma. Taking coboundary twice gives zero. Pullback by precomposition reverses the order of
maps and commutes with coboundary whenever the maps respect boundaries.

Proof. On any chain x the double coboundary has value φ(∂∂x) = φ(0) = 0. Pulling back along
g ∘ f evaluates as φ(g(f(x))), the same value obtained by pulling back along g and then f.
In the commuting square the two evaluations are φ(f₀(∂x)) and φ(∂(f₁(x))). The square
equates their arguments.
-/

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
Example. If an additive map p from B to A has an additive section s with p ∘ s = id, then B
is additively equivalent to A times the kernel of p.

Proof. Send b to (p(b), b − s(p(b))). Applying p to the second coordinate gives zero. The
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
Exercise. Repeat multiplication by two on the integers modulo four. Is this sequence exact?
What happens after applying additive maps to the integers modulo two?

Hint. List the images of the four residues and then evaluate φ(2x).

Solution. The images are 0, 2, 0, 2 in order. The kernel and image are both the even
residues. For any additive φ into the integers modulo two, φ(2x) = φ(x) + φ(x) = 0. Thus
the dual differentials all vanish. The reduction from residues modulo four to residues
modulo two sends one to one. It lies in the entire kernel but outside the zero image,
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
values agree, and additivity rewrites that equality as u(a) + φ(p) = u(b). Subtract u(a).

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

end Cochains

/-!
## 5. Two ways to join a cube

[Read chapter 5](books/AlgebraicTopology.pdf#page=16)

A based n-loop is a continuous map from the unit n-cube to X carrying the whole boundary to
x. Deform it while keeping those boundary values fixed. Its class belongs to the nth
homotopy set. For n positive we concatenate along a coordinate by fitting two maps into the
two half-cubes. The constant cube represents the unit.

Example. Put a, b above c, d in a square. First join the entries in each row, then the
rows. Alternatively join each column, then the columns. For distinct coordinates these
operations rescale independent variables and give exactly the same value in each quadrant.
Along a seam the maps all give x. This is the interchange law.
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
Theorem. Two binary operations with a common two-sided unit and the interchange law
coincide and are commutative.

Proof. Write H for joining a row and V for stacking rows. Put a and b on the main diagonal
and the unit e elsewhere. Combining rows first gives V(a,b). Combining columns first gives
H(a,b). Now place a at top right and b at bottom left, filling the other corners with e.
Combining rows gives V(a,b) again, while columns give H(b,a). The previous equality
identifies the products and the new equality proves commutativity.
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
Exercise. Apply the two-product argument to higher homotopy groups. Why is the lower bound
two?

Hint. Decide at which stage a constant half-cube is a genuine identity.

Solution. On classes a stationary half can be shrunk to zero width by reparametrizing time
continuously in the chosen coordinate. Both products now have the constant class as unit.
Interchange descends from representatives. The theorem applies to any distinct pair of
coordinates, so the axis is immaterial and multiplication commutes in dimensions n + 2. In
dimension one a second independent axis is unavailable.
-/

theorem axes_homotopic [DecidableEq N] (i j : N) (a b : Ω^ N X x) :
    GenLoop.Homotopic (GenLoop.transAt i a b) (GenLoop.transAt j a b) :=
  Quotient.exact (HomotopyGroup.transAt_indep j a b)

theorem higher_homotopy_comm (n : ℕ) (a b : π_ (n + 2) X x) : a * b = b * a :=
  mul_comm _ _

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
the set of path components.

Scope. The induced operations here are functions on based homotopy classes. The final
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

end Cubes

/-!
[Check the declaration index](books/AlgebraicTopology.pdf#page=19)

-/

end MathBooks.AlgebraicTopology
