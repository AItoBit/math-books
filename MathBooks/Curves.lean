-- Adapted and extended proofs from AItoBit/mathematics, third year, differential geometry.
-- Source revision 18864285e68a6fa27bd9a294659cf79518f14324 (Apache-2.0).
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace MathBooks.Curves

open scoped InnerProductSpace Matrix

/-!
# Differential Geometry · Curves and surfaces

A bead slides along a wire. The speedometer reads one throughout the trip.
Is the wire straight? A straight wire and a circular hoop can give the same
reading. To distinguish them, watch the direction of the velocity. Now
imagine setting the bead on a surface. Part of the turning may be forced
by the surface itself. Separating these two kinds of turning is the main
question of this book.

Reading routes. For a first reading, follow the chapters in order. For a
course on curves, read 1, 6, 14 and 15. Start with a moving point, measure
its path, change the clock and recover a line or circle from its turning.
For surfaces, follow 2, 7, 8, 13, 9 and 10. Ask each time whether a bad
coordinate is hiding a smooth object. For curvature, read 3, 4, 5, 11,
12, 16 and 17 after the surface route. Finish by comparing a sphere
and a torus.

Prerequisites. We use single and multivariable calculus and elementary
linear algebra. In particular we use the product and chain rules, the
mean value theorem, the fundamental theorem of calculus, the local inverse
and implicit function theorems, and compactness of closed bounded real
intervals. Each application identifies the data that make it work.

Notation. A prime means differentiation in the displayed parameter.
A dot between vectors is the Euclidean inner product. The associated
length is the square root of the dot product of a vector with itself.
Orthogonality means the dot product vanishes. A chart assigns a point
to two parameters. Its differential is the linear map giving the
first order change in the point. Its two columns are the partial
derivatives. Their dot products form the metric matrix.

Conventions. Work out each problem before opening its hint. A proof
in English precedes the corresponding Lean block. After a theorem name and its
parameters, a colon introduces the conclusion. A term of
type HasDerivAt f v t witnesses both differentiability and the value v
at t. For a vector derivative the analogous linear map is recorded by
HasFDerivAt. Read the chapter scope for the exact regularity and domain.

Reading note. Coordinate triples in the code are functions on three
indices beginning at zero. We use explicit dot products on triples.
The default norm of a product in Lean can differ from Euclidean length.
Whenever this matters, the formula for Euclidean speed or area is
written out. A formula containing division needs its stated hypotheses
even though division is a total operation in Lean.
-/

/-!
## 1. Speed and bending

A speedometer measures how fast a particle moves. It cannot tell us whether
the particle is turning. To separate these effects, think of a vector as
having a length and, when nonzero, a direction. Our first question is how to
recognize a change of direction alone.

Definition. A curve γ assigns a position to each real time t. Its velocity is
γ′ and its speed is ‖γ′‖. If velocity is differentiable, acceleration is γ″. A
regular curve has nonzero velocity everywhere. At unit speed, γ′ itself is the
unit tangent and the curvature is ‖γ″‖.

Lemma. Let V be a differentiable vector field on the real line. The length of
V(t) equals the length of V(0) for every t exactly when V(t) is perpendicular
to V′(t) for every t.

Proof. Squaring the length lets us differentiate even where V vanishes. Put
q(t) = ⟪V(t), V(t)⟫. By the product rule, q′ is the sum of ⟪V′, V⟫ and ⟪V,
V′⟫. Symmetry gives q′ = 2⟪V, V′⟫. If the length is constant, q′ vanishes,
proving perpendicularity.

Conversely, perpendicularity gives q′ = 0. For any t distinct from zero the
mean value theorem expresses q(t) − q(0) as t times a derivative at some point
between 0 and t. This difference is zero. Taking nonnegative square roots
gives the required equality of lengths.
-/

section Motion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem constant_norm_iff {V : ℝ → E} (hV : Differentiable ℝ V) :
    (∀ t, ‖V t‖ = ‖V 0‖) ↔ ∀ t, ⟪V t, deriv V t⟫_ℝ = 0 := by
  constructor
  · intro h t
    have hd := (hV t).hasDerivAt.norm_sq.deriv
    simp_rw [h] at hd
    simp at hd
    linarith
  · intro h t
    have hd (x : ℝ) : HasDerivAt (fun s ↦ ‖V s‖ ^ 2) 0 x := by
      simpa [h x] using (hV x).hasDerivAt.norm_sq
    have he := is_const_of_deriv_eq_zero (fun x ↦ (hd x).differentiableAt)
      (fun x ↦ (hd x).deriv) t 0
    nlinarith [norm_nonneg (V t), norm_nonneg (V 0)]

/-!
Theorem. Suppose γ and its velocity are differentiable on the real line. If
the speed is a constant c, velocity and acceleration are perpendicular at
every instant.

Proof. Set V = γ′ in the lemma. Both ‖V(t)‖ and ‖V(0)‖ equal c, hence ⟪γ′(t),
γ″(t)⟫ = 0. We never divide by c, so the argument also covers a particle at
rest.
-/

theorem acceleration_orthogonal {γ : ℝ → E} (_hγ : Differentiable ℝ γ)
    (hd : Differentiable ℝ (deriv γ))
    {c : ℝ} (h : ∀ t, ‖deriv γ t‖ = c) (t : ℝ) :
    ⟪deriv γ t, deriv (deriv γ) t⟫_ℝ = 0 :=
  (constant_norm_iff hd).mp (fun s ↦ (h s).trans (h 0).symm) t

/-!
Example. Fix a vector n and suppose γ is differentiable with ⟪γ′(t), n⟫ = 0
for all t. Then the coordinate ⟪γ(t), n⟫ remains at its initial value. For a
unit vector n in three dimensions this coordinate is signed height above the
plane through the origin perpendicular to n.

Proof. Differentiating the pairing gives ⟪γ′(t), n⟫ + ⟪γ(t), 0⟫ because n is
fixed. Both terms vanish. The mean value theorem applied between 0 and t now
gives ⟪γ(t), n⟫ = ⟪γ(0), n⟫.
-/

theorem fixed_height {γ : ℝ → E} (hγ : Differentiable ℝ γ)
    (n : E) (h : ∀ t, ⟪deriv γ t, n⟫_ℝ = 0) (t : ℝ) :
    ⟪γ t, n⟫_ℝ = ⟪γ 0, n⟫_ℝ := by
  have hd (x : ℝ) : HasDerivAt (fun s ↦ ⟪γ s, n⟫_ℝ) 0 x := by
    simpa [h x] using HasDerivAt.inner ℝ (hγ x).hasDerivAt (hasDerivAt_const x n)
  exact is_const_of_deriv_eq_zero (fun x ↦ (hd x).differentiableAt)
    (fun x ↦ (hd x).deriv) t 0

/-!
Exercise. Suppose a regular differentiable curve has position perpendicular to
velocity at all times. Prove that its image lies on a sphere centered at the
origin with strictly positive radius.

Hint. Apply the lemma to position itself. Where is regularity needed?

Solution. Taking V = γ gives ‖γ(t)‖ = ‖γ(0)‖. Set r = ‖γ(0)‖. If r were zero,
every position would have zero norm, so γ would be identically zero. Its
velocity at zero would then be zero, contradicting regularity. Thus r is
positive.
-/

theorem positive_radius {γ : ℝ → E} (hγ : Differentiable ℝ γ)
    (hr : ∀ t, deriv γ t ≠ 0) (h : ∀ t, ⟪γ t, deriv γ t⟫_ℝ = 0) :
    ∃ r > 0, ∀ t, ‖γ t‖ = r := by
  have hc := (constant_norm_iff hγ).mpr h
  refine ⟨‖γ 0‖, norm_pos_iff.mpr ?_, hc⟩
  intro hz
  have he : γ = fun _ ↦ 0 := by
    funext t
    exact norm_eq_zero.mp (by simpa [hz] using hc t)
  exact hr 0 (by rw [he, deriv_const])

/-!
Workshop. A particle has differentiable position and velocity. Its
acceleration is zero at all times. Recover its position from its initial
position and velocity.

Hint. First fix the velocity. Then look for a correction to position whose
derivative cancels that velocity.

Solution. Write v = γ′(0). Since γ″ vanishes, γ′ is constantly v. For a vector
field with zero derivative, this constancy follows by pairing with any fixed
vector and applying the scalar mean value theorem. In particular we may pair
with the difference of two field values, forcing its squared norm to vanish.

Now the derivative of γ(t) − tv is v − v = 0. This second constant field has
value γ(0) at zero. Adding tv gives γ(t) = γ(0) + tγ′(0). A change in
direction at fixed positive speed therefore requires some nonzero
acceleration.

Scope. All parameters range over the real line. A zero derivative forces a
single constant on each interval. Separate intervals may carry different
constants.
-/

theorem zero_acceleration {γ : ℝ → E} (hγ : Differentiable ℝ γ)
    (hv : Differentiable ℝ (deriv γ)) (ha : ∀ t, deriv (deriv γ) t = 0) (t : ℝ) :
    γ t = γ 0 + t • deriv γ 0 := by
  have hc (x : ℝ) := is_const_of_deriv_eq_zero hv ha x 0
  have hd (x : ℝ) : HasDerivAt (fun s ↦ γ s - s • deriv γ 0) 0 x := by
    simpa [hc x] using! (hγ x).hasDerivAt.sub ((hasDerivAt_id x).smul_const (deriv γ 0))
  have h := is_const_of_deriv_eq_zero (fun x ↦ (hd x).differentiableAt)
    (fun x ↦ (hd x).deriv) t 0
  simpa [add_comm] using sub_eq_iff_eq_add.mp (by simpa using h : γ t - t • deriv γ 0 = γ 0)

end Motion

/-!
## 2. Measuring a surface patch

The motion of a pen on a map is described by two coordinate speeds. How much
ground do those speeds represent on a hillside? A grid on the hill may stretch
one direction more than another, and its coordinate lines may meet obliquely.

Definition. A surface patch assigns a point in three-dimensional space to each
pair of parameters in an open region. At a differentiable point let u and v be
the two partial derivative vectors. Its differential sends (a,b) to au + bv.
The patch is regular there when these columns are independent.

Notation. For triples use the Euclidean dot product, the sum of products of
matching components. Thus the squared length of u is u · u. Write E = u · u, F
= u · v and G = v · v.

Theorem. The squared length of au + bv is Ea² + 2Fab + Gb². This quadratic
form in the coordinate speeds is the first fundamental form.

Proof. Expand (au + bv) · (au + bv) in both slots. The terms with equal
columns contribute a²E and b²G. The two remaining terms are ab times u · v and
ab times v · u. Symmetry combines them into 2Fab. The mixed term records how
the two directions interact.
-/

abbrev Triple := Fin 3 → ℝ

theorem metric_value (u v : Triple) (a b : ℝ) :
    (a • u + b • v) ⬝ᵥ (a • u + b • v) =
      (u ⬝ᵥ u) * a ^ 2 + 2 * (u ⬝ᵥ v) * a * b + (v ⬝ᵥ v) * b ^ 2 := by
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_comm v u]
  ring

/-!
Definition. The Gram matrix has rows (E,F) and (F,G). Its determinant D = EG −
F² measures squared area. For triples, the cross product u × v has first
component u₂v₃ − u₃v₂ and the next two components follow by cyclic permutation
of the indices 1, 2, 3. Lean labels those three positions 0, 1, 2.

Lemma. D equals (u × v) · (u × v).

Proof. In EG, each squared component of u multiplies every squared component
of v. Subtracting F² first removes the products with matching indices. For a
pair of different indices i and j the remaining contribution is uᵢ²vⱼ² +
uⱼ²vᵢ² − 2uᵢvᵢuⱼvⱼ. This is the square of uᵢvⱼ − uⱼvᵢ. The three pairs give
exactly the three squares in the dot product.
-/

def gram (u v : Triple) : ℝ := (u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) ^ 2

theorem gram_cross (u v : Triple) : gram u v = (u ⨯₃ v) ⬝ᵥ (u ⨯₃ v) := by
  rw [gram, cross_dot_cross, dotProduct_comm v u, pow_two]

/-!
Theorem. A pair of columns u,v is linearly independent exactly when D is
strictly positive.

Proof. By the lemma, D is a sum of squares. Its vanishing means every two by
two minor of the columns vanishes. If u is zero, the columns are dependent.
Otherwise choose i with uᵢ nonzero. For every j the minor identity uᵢvⱼ = uⱼvᵢ
gives vⱼ = (vᵢ/uᵢ)uⱼ. Thus v is a multiple of u.

Conversely, dependent columns have a zero column or one is a multiple of the
other. In either case all minors vanish. Since D is always nonnegative,
excluding dependence is precisely the condition D > 0.
-/

theorem regular_iff_positive (u v : Triple) :
    0 < gram u v ↔ LinearIndependent ℝ ![u, v] := by
  rw [gram_cross, ← crossProduct_ne_zero_iff_linearIndependent]
  have hn : 0 ≤ (u ⨯₃ v) ⬝ᵥ (u ⨯₃ v) :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((u ⨯₃ v) i)
  have he : ((u ⨯₃ v) ⬝ᵥ (u ⨯₃ v)) = 0 ↔ u ⨯₃ v = 0 := by
    unfold dotProduct
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_self_nonneg ((u ⨯₃ v) i))]
    simp [funext_iff]
  exact (lt_iff_le_and_ne.trans (and_iff_right hn)).trans (not_congr (eq_comm.trans he))

/-!
Exercise. A graph has height f(x,y) and partial derivatives p and q at a
chosen point. Compute the squared area density D there.

Hint. Moving the first coordinate alone changes the horizontal coordinates by
(1,0) per unit change. What vertical change accompanies it?

Solution. Differentiating (x,y,f(x,y)) gives columns (1,0,p) and (0,1,q). Thus
E = 1 + p², F = pq and G = 1 + q². Expanding D = (1 + p²)(1 + q²) − p²q² gives
1 + p² + q².
-/

theorem graph_gram (p q : ℝ) : gram ![1, 0, p] ![0, 1, q] = 1 + p ^ 2 + q ^ 2 := by
  simp only [gram, Matrix.vec3_dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-!
Workshop. Can arbitrarily steep finite slopes cause a graph patch to lose
rank?

Hint. Find a lower bound for D independent of both slopes.

Solution. Both squares in the last formula are nonnegative, so D is at least
one. The independence criterion gives rank two for any real p and q.
Horizontal projection explains this result geometrically. The two tangent
vectors still project to the two independent coordinate vectors of the base.

Scope. The inputs here are tangent columns at a point. The formulas alone do
not construct a patch with specified tangent columns throughout a region.
-/

theorem graph_regular (p q : ℝ) : LinearIndependent ℝ ![(![1, 0, p] : Triple), ![0, 1, q]] := by
  rw [← regular_iff_positive, graph_gram]
  nlinarith [sq_nonneg p, sq_nonneg q]

/-!
## 3. Reading curvature from the normal

The metric tells us how long a step is. To see which way the surface bends,
watch a chosen normal as the step is taken. For an oriented surface in
three-dimensional space a differentiable choice of perpendicular unit vector N
gives its Gauss map into the unit sphere.

Definition. Along a surface curve, the change in this normal per unit
parameter is N′. The shape operator assigns to the tangent velocity the vector
−N′. This sign convention will determine the sign of mean curvature in
Chapter 11.

Lemma. Suppose ‖N(s)‖ = 1 for every s and N has derivative w at t. Then w is
perpendicular to N(t).

Proof. The derivative of ‖N‖² at t is 2⟪N(t), w⟫ by the computation of
Chapter 1. Its value must be zero since ‖N‖² is constantly one. Hence w has no normal
component, so for a surface in three dimensions it is tangent.
-/

section Normal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem normal_tangent {N : ℝ → E} {t : ℝ} {w : E}
    (hN : HasDerivAt N w t) (hunit : ∀ s, ‖N s‖ = 1) : ⟪N t, w⟫_ℝ = 0 := by
  have h := hN.norm_sq.deriv
  simp_rw [hunit] at h
  simp at h
  linarith

/-!
Theorem. Let N and V be perpendicular at every parameter. If their derivatives
at t are w and v respectively, then −⟪w, V(t)⟫ = ⟪N(t), v⟫.

Proof. The function s ↦ ⟪N(s), V(s)⟫ is identically zero. Its derivative at t
is ⟪w, V(t)⟫ + ⟪N(t), v⟫. Subtracting the first term gives the identity.
Orthogonality only at one time would give a value of the function without
determining its derivative.
-/

theorem normal_pairing {N V : ℝ → E} {t : ℝ} {w v : E}
    (hN : HasDerivAt N w t) (hV : HasDerivAt V v t)
    (ho : ∀ s, ⟪N s, V s⟫_ℝ = 0) :
    -⟪w, V t⟫_ℝ = ⟪N t, v⟫_ℝ := by
  have hd := (HasDerivAt.inner ℝ hN hV).deriv
  simp_rw [ho] at hd
  simp at hd
  linarith

/-!
Example. Suppose the velocity γ′ is perpendicular to N everywhere. Write a for
its derivative and w for the derivative of N at the chosen time t. Then −⟪w,
γ′(t)⟫ = ⟪N(t), a⟫.

Proof. Take V = γ′ in the theorem. With a unit normal the right side measures
the signed normal component of acceleration. For a unit-speed surface curve
this is the normal curvature in its direction of travel.
-/

theorem acceleration_pairing {γ N : ℝ → E} {t : ℝ} {a w : E}
    (ha : HasDerivAt (deriv γ) a t) (hN : HasDerivAt N w t)
    (ho : ∀ s, ⟪N s, deriv γ s⟫_ℝ = 0) :
    -⟪w, deriv γ t⟫_ℝ = ⟪N t, a⟫_ℝ :=
  normal_pairing hN ha ho

end Normal

/-!
Definition. Principal directions are unit eigenvectors of the shape operator,
and their eigenvalues are principal curvatures. Choose an orthonormal pair of
principal directions with curvatures k₁ and k₂. At angle θ the unit tangent
has coordinates (cos θ, sin θ). Its image under the operator has coordinates
(k₁ cos θ, k₂ sin θ). Pairing these two vectors gives the directional
curvature B(θ) = k₁ cos² θ + k₂ sin² θ.

Exercise. If k₁ ≤ k₂, prove that k₁ ≤ B(θ) ≤ k₂ for every θ.

Hint. Replace the single k₁ in B(θ) − k₁ by k₁ times the sum of the two
squared trigonometric functions.

Solution. Since cos² θ + sin² θ = 1, subtraction gives B(θ) − k₁ = (k₂ − k₁)
sin² θ. The opposite difference is k₂ − B(θ) = (k₂ − k₁) cos² θ. Each product
is nonnegative, giving both inequalities, including the case of equal
curvatures.
-/

noncomputable def bending (k₁ k₂ θ : ℝ) : ℝ :=
  k₁ * Real.cos θ ^ 2 + k₂ * Real.sin θ ^ 2

theorem bending_bounds {k₁ k₂ : ℝ} (h : k₁ ≤ k₂) (θ : ℝ) :
    k₁ ≤ bending k₁ k₂ θ ∧ bending k₁ k₂ θ ≤ k₂ := by
  unfold bending
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (Real.sin θ)),
      congrArg (fun x ↦ k₁ * x) (Real.sin_sq_add_cos_sq θ)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (Real.cos θ)),
      congrArg (fun x ↦ k₂ * x) (Real.sin_sq_add_cos_sq θ)]

/-!
Definition. The mean curvature H is (k₁ + k₂)/2 and the Gaussian curvature K
is k₁k₂. Chapter 11 computes both using a coordinate basis whose vectors need
not be principal directions.

Workshop. Suppose one can measure normal curvature in two perpendicular unit
directions, without locating the principal directions. How can one recover
twice the mean curvature?

Hint. Compute B(θ + π/2) using B(θ) as a guide.

Solution. A quarter turn takes (cos θ, sin θ) to (−sin θ, cos θ). Thus B(θ +
π/2) = k₁ sin² θ + k₂ cos² θ. Adding B(θ) gives k₁ + k₂ = 2H, independent of
the chosen starting angle. Reversing either direction leaves its squared
coordinates unchanged.

Scope. The angular formulas assume a chosen orthonormal principal frame. The
differential identities along a curve only need the stated pairings and
derivatives at the specified time.
-/

theorem perpendicular_sum (k₁ k₂ θ : ℝ) :
    bending k₁ k₂ θ + bending k₁ k₂ (θ + Real.pi / 2) = k₁ + k₂ := by
  simp only [bending, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, neg_sq]
  nlinarith [congrArg (fun x ↦ (k₁ + k₂) * x) (Real.sin_sq_add_cos_sq θ)]

/-!
## 4. Geometry measured within the surface

Imagine rolling a sheet into a cylinder without stretching it. Two marks can
move closer in space even though their separation measured along the sheet
stays fixed. What can we infer from the lengths of tangent vectors alone?

Definition. A linear isometry preserves every vector length. The tangential
derivative of a field along a surface curve is the projection of its ordinary
derivative onto the tangent plane. A tangent field is parallel when this
tangential derivative vanishes. A geodesic is a curve whose velocity is
parallel in this sense.

Theorem. A linear map A between real inner product spaces preserves all inner
products exactly when it preserves all lengths.

Proof. If A preserves pairings, set both inputs equal to x. Then ‖Ax‖² = ‖x‖²
and nonnegativity gives equality of lengths. Conversely, expand ‖x + y‖² as
‖x‖² + 2⟪x, y⟫ + ‖y‖². The same expansion for Ax and Ay contains the same
three squared lengths because Ax + Ay = A(x + y). Subtracting the two
identities gives equality of the pairings.
-/

section Transport

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem lengths_and_angles (A : E →ₗ[ℝ] F) :
    (∀ x y, ⟪A x, A y⟫_ℝ = ⟪x, y⟫_ℝ) ↔ ∀ x, ‖A x‖ = ‖x‖ := by
  constructor
  · intro h x
    have hs := h x x
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hs
    nlinarith [norm_nonneg (A x), norm_nonneg x]
  · intro h x y
    have hs := norm_add_sq_real x y
    have ht := norm_add_sq_real (A x) (A y)
    rw [← map_add, h (x + y), h x, h y] at ht
    linarith

/-!
Lemma. At time t let fields v,w have derivatives a,b. Suppose A,B are vectors
such that a − A is perpendicular to w(t) and b − B is perpendicular to v(t).
The derivative of the pairing is then ⟪A, w(t)⟫ + ⟪v(t), B⟫.

Proof. The ordinary product rule gives ⟪a, w(t)⟫ + ⟪v(t), b⟫. In the first
term expand a as A + (a − A). The second summand contributes zero by the first
hypothesis. Do the same with b using the second hypothesis. For tangent fields
we can take A,B to be the tangential derivatives, since each discarded
component is normal.
-/

theorem tangent_product_rule {v w : ℝ → E} {t : ℝ} {a b A B : E}
    (hv : HasDerivAt v a t) (hw : HasDerivAt w b t)
    (h₁ : ⟪a - A, w t⟫_ℝ = 0) (h₂ : ⟪v t, b - B⟫_ℝ = 0) :
    HasDerivAt (fun s ↦ ⟪v s, w s⟫_ℝ) (⟪A, w t⟫_ℝ + ⟪v t, B⟫_ℝ) t := by
  simp only [inner_sub_left, inner_sub_right, sub_eq_zero] at h₁ h₂
  simpa only [h₁, h₂, add_comm] using HasDerivAt.inner ℝ hv hw

/-!
Theorem. Let v and w be differentiable fields along the real line. If each
derivative is everywhere perpendicular to the other field, then ⟪v(t), w(t)⟫ =
⟪v(s), w(s)⟫ for any s and t. Parallel tangent fields satisfy these
hypotheses.

Proof. Take A = B = 0 in the lemma at each time. The pairing has derivative
zero, so the mean value theorem gives the same value at both ends of every
interval. A parallel tangent field has normal derivative, which pairs to zero
with every tangent vector at that time.
-/

theorem parallel_pairing {v w : ℝ → E} (hv : Differentiable ℝ v) (hw : Differentiable ℝ w)
    (h₁ : ∀ t, ⟪deriv v t, w t⟫_ℝ = 0) (h₂ : ∀ t, ⟪v t, deriv w t⟫_ℝ = 0) (t s : ℝ) :
    ⟪v t, w t⟫_ℝ = ⟪v s, w s⟫_ℝ := by
  have hd (x : ℝ) : HasDerivAt (fun y ↦ ⟪v y, w y⟫_ℝ) 0 x := by
    simpa [h₁ x, h₂ x] using HasDerivAt.inner ℝ (hv x).hasDerivAt (hw x).hasDerivAt
  exact is_const_of_deriv_eq_zero (fun x ↦ (hd x).differentiableAt)
    (fun x ↦ (hd x).deriv) t s

/-!
Exercise. At one instant a geodesic has acceleration a along a unit normal n.
It is also asymptotic there, meaning that its normal acceleration vanishes.
Show that a = 0.

Hint. Write a = kn. How can one extract k from this equation?

Solution. Pairing with n gives ⟪n, a⟫ = k‖n‖² = k. The asymptotic condition
makes the left side zero. Thus k = 0 and a = 0. This computation uses only the
two component conditions at the given instant.
-/

theorem two_components_zero (a n : E) (k : ℝ)
    (hn : ‖n‖ = 1) (hg : a = k • n) (ha : ⟪n, a⟫_ℝ = 0) : a = 0 := by
  rw [hg, real_inner_smul_right, real_inner_self_eq_norm_sq, hn] at ha
  simp [hg, show k = 0 by simpa using ha]

/-!
Workshop. Classify a twice differentiable curve whose acceleration is at once
a multiple of N(t) and perpendicular to N(t) for every t, where N(t) is a
possibly changing unit vector.

Hint. Apply the previous calculation pointwise before attempting to
differentiate any of the data.

Solution. The exercise gives γ″(t) = 0 at each time. The workshop of Chapter 1
now yields γ(t) = γ(0) + tγ′(0). For nonzero initial velocity this is a
straight line traversed at constant speed. With zero initial velocity the
particle stays at its starting point.

Scope. These results use explicit inner product conditions. No
differentiability of the chosen unit vector field is needed in the workshop.
Existence of parallel transport on arbitrary surfaces is a separate question.
-/

theorem straight_geodesic {γ N : ℝ → E} {k : ℝ → ℝ} (hγ : Differentiable ℝ γ)
    (hv : Differentiable ℝ (deriv γ)) (hn : ∀ t, ‖N t‖ = 1)
    (hg : ∀ t, deriv (deriv γ) t = k t • N t)
    (ha : ∀ t, ⟪N t, deriv (deriv γ) t⟫_ℝ = 0) (t : ℝ) :
    γ t = γ 0 + t • deriv γ 0 :=
  zero_acceleration hγ hv (fun s ↦ two_components_zero _ _ _ (hn s) (hg s) (ha s)) t

end Transport

/-!
## 5. Focusing in the scalar Jacobi equation

Send two geodesics from the same point in slightly different directions. To
first order, how quickly do they spread apart? In a moving unit direction
tangent to the surface, perpendicular to the path and parallel along it, a
signed transverse separation is described by the scalar Jacobi equation.

Definition. For a real function K on the real line, a solution u and its first
derivative must be differentiable everywhere and satisfy u″ + Ku = 0. In the
surface model K represents the Gaussian curvature along a unit-speed geodesic.
Normalized initial data u(0) = 0 and u′(0) = 1 mean a common starting point
and unit initial spread. A later zero is a focusing time in this model.

Theorem. If u and v solve the equation for the same K, their Wronskian W = uv′
− u′v is constant on the real line.

Proof. Differentiating gives W′ = u′v′ + uv″ − u″v − u′v′. The first and last
terms cancel. Substituting v″ = −Kv and u″ = −Ku gives −uKv + Kuv = 0. The
mean value theorem now gives W(s) = W(t) for all s and t. The cancellation
uses the common coefficient without differentiating it.
-/

def Jacobi (K u : ℝ → ℝ) : Prop :=
  Differentiable ℝ u ∧ Differentiable ℝ (deriv u) ∧
    ∀ s, deriv (deriv u) s + K s * u s = 0

theorem wronskian_constant {K u v : ℝ → ℝ} (hu : Jacobi K u) (hv : Jacobi K v) (s t : ℝ) :
    u s * deriv v s - deriv u s * v s = u t * deriv v t - deriv u t * v t := by
  have hd (x : ℝ) : HasDerivAt (fun r ↦ u r * deriv v r - deriv u r * v r) 0 x := by
    convert (((hu.1 x).hasDerivAt.mul (hv.2.1 x).hasDerivAt).sub
      ((hu.2.1 x).hasDerivAt.mul (hv.1 x).hasDerivAt)) using 1
    have h₁ : deriv (deriv u) x = -(K x * u x) := by linarith [hu.2.2 x]
    have h₂ : deriv (deriv v) x = -(K x * v x) := by linarith [hv.2.2 x]
    rw [h₁, h₂]
    ring
  exact is_const_of_deriv_eq_zero (fun x ↦ (hd x).differentiableAt) (fun x ↦ (hd x).deriv) s t

/-!
Example. When K is zero, u(s) = s is a normalized solution whose only zero is
the origin.

Proof. Its derivative is identically one and its second derivative is zero.
Thus u″ + Ku = 0 and evaluation at zero gives the required initial data. The
equality u(t) = 0 says exactly t = 0, excluding any later focus.
-/

theorem flat_model :
    Jacobi (fun _ ↦ 0) id ∧ id (0 : ℝ) = 0 ∧ deriv id (0 : ℝ) = 1 ∧
      ∀ t : ℝ, id t = 0 → t = 0 := by
  simp [Jacobi, differentiable_id]

/-!
Lemma. For nonzero k the derivative of s ↦ sin(ks)/k is cos(ks).

Proof. The chain rule gives k cos(ks) for the numerator. The denominator is
fixed, so the factor k cancels. Dividing by k has scaled the initial slope to
one.
-/

noncomputable def spherical (k s : ℝ) : ℝ := Real.sin (k * s) / k

theorem spherical_derivative {k : ℝ} (hk : k ≠ 0) (s : ℝ) :
    HasDerivAt (spherical k) (Real.cos (k * s)) s := by
  convert! (((hasDerivAt_id s).const_mul k).sin).div_const k using 1
  simp only [id_eq, mul_one]
  field_simp

/-!
Theorem. For k > 0, the function u(s) = sin(ks)/k solves the normalized
equation at constant curvature k².

Proof. The lemma gives u′(s) = cos(ks), a differentiable function.
Differentiating again yields −k sin(ks). Multiplying u by k² produces k
sin(ks), so u″ + k²u = 0. At zero the sine vanishes and the cosine equals one.
-/

theorem spherical_model {k : ℝ} (hk : 0 < k) :
    Jacobi (fun _ ↦ k ^ 2) (spherical k) ∧
      spherical k 0 = 0 ∧ deriv (spherical k) 0 = 1 := by
  have hd : deriv (spherical k) = fun s ↦ Real.cos (k * s) :=
    funext fun s ↦ (spherical_derivative hk.ne' s).deriv
  refine ⟨⟨fun s ↦ (spherical_derivative hk.ne' s).differentiableAt, ?_, ?_⟩, ?_, ?_⟩
  · rw [hd]
    exact fun s ↦ (((hasDerivAt_id s).const_mul k).cos).differentiableAt
  · intro s
    have he := (((hasDerivAt_id s).const_mul k).cos).deriv
    simp only [id_eq, mul_one] at he
    rw [hd, he]
    simp only [spherical]
    field_simp
    ring
  · simp [spherical]
  · simp [hd]

/-!
Exercise. Find the first positive focusing time for this solution. Show that
the separation is strictly positive until that time.

Hint. Locate ks on the first positive half-wave of sine.

Solution. The proposed time T = π/k is positive. Since kT = π, u(T) = 0. At
any earlier positive time s we have 0 < ks < π, because multiplication by
positive k preserves both inequalities. The numerator and denominator of u(s)
are then positive. This excludes every earlier positive zero.
-/

theorem spherical_first_zero {k : ℝ} (hk : 0 < k) :
    0 < Real.pi / k ∧ spherical k (Real.pi / k) = 0 ∧
      ∀ s ∈ Set.Ioo 0 (Real.pi / k), 0 < spherical k s := by
  refine ⟨div_pos Real.pi_pos hk, ?_, ?_⟩
  · have he : k * (Real.pi / k) = Real.pi := by field_simp
    simp [spherical, he]
  · rintro s ⟨hs, ht⟩
    refine div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos hk hs) ?_) hk
    rwa [mul_comm, ← lt_div_iff₀ hk]

/-!
Workshop. Replace positive curvature by −k², with k positive. Construct a
normalized solution and decide whether it has a positive zero.

Hint. Seek a function whose second derivative reproduces the function with a
positive factor. Which hyperbolic function vanishes at zero and has derivative
one there?

Solution. Put u(s) = sinh(ks)/k. Differentiating gives u′(s) = cosh(ks) and
u″(s) = k sinh(ks), so u″ − k²u = 0. At the origin, sinh 0 = 0 and cosh 0 = 1.
For s > 0 we have ks > 0. The formula sinh x = (exp x − exp(−x))/2 shows why
the numerator is positive there. Thus the solution remains positive throughout
the positive half-line.

Scope. We assume the scalar separation model. The Wronskian argument works
with variable K for given solutions. The three explicit solutions concern
constant K. A zero of the linearized separation alone does not establish that
two particular tracks meet.
-/

noncomputable def hyperbolic (k s : ℝ) : ℝ := Real.sinh (k * s) / k

theorem hyperbolic_model {k : ℝ} (hk : 0 < k) :
    Jacobi (fun _ ↦ -(k ^ 2)) (hyperbolic k) ∧
      hyperbolic k 0 = 0 ∧ deriv (hyperbolic k) 0 = 1 ∧
      ∀ t > 0, 0 < hyperbolic k t := by
  have hh (s : ℝ) : HasDerivAt (hyperbolic k) (Real.cosh (k * s)) s := by
    convert! ((((hasDerivAt_id s).const_mul k).sinh).div_const k) using 1
    simp only [id_eq, mul_one]
    field_simp
  have hd : deriv (hyperbolic k) = fun s ↦ Real.cosh (k * s) :=
    funext fun s ↦ (hh s).deriv
  refine ⟨⟨fun s ↦ (hh s).differentiableAt, ?_, ?_⟩, by simp [hyperbolic], by simp [hd], ?_⟩
  · rw [hd]
    exact fun s ↦ (((hasDerivAt_id s).const_mul k).cosh).differentiableAt
  · intro s
    have he := (((hasDerivAt_id s).const_mul k).cosh).deriv
    simp only [id_eq, mul_one] at he
    rw [hd, he]
    simp only [hyperbolic]
    field_simp
    ring
  · intro t ht
    exact div_pos (Real.sinh_pos_iff.mpr (mul_pos hk ht)) hk

/-!
## 6. A point on a rolling rim

Mark a point on the rim of a wheel. During one revolution the center moves by
a circumference. Does the mark travel that same distance? To find out, we
first need a way to accumulate speed over time.

Definition. For a differentiable curve α with integrable speed, signed arc
length from a to b is the integral of ‖α′(t)‖ from a to b. It equals ordinary
length when a ≤ b and changes sign if one swaps the endpoints. In plane
coordinates we compute Euclidean speed explicitly as the square root of the
sum of the squared velocity components.

Theorem. When the velocity is continuous, the derivative of signed length with
respect to the upper endpoint b equals ‖α′(b)‖. At unit speed the signed
length is b − a.

Proof. Continuity of the velocity gives continuity of its norm. This makes the
integrand integrable on each compact interval, so the fundamental theorem of
calculus gives the stated derivative. For the second claim replace the
integrand everywhere by one. Integrating gives b − a with either endpoint
order.
-/

open MeasureTheory Set
open scoped Interval

section Length

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def arcLength (α : ℝ → E) (a b : ℝ) : ℝ :=
  ∫ t in a..b, ‖deriv α t‖

theorem hasDerivAt_arcLength {α : ℝ → E} (h : Continuous (deriv α)) (a b : ℝ) :
    HasDerivAt (arcLength α a) ‖deriv α b‖ b :=
  intervalIntegral.integral_hasDerivAt_right (h.norm.intervalIntegrable a b)
    h.norm.aestronglyMeasurable.stronglyMeasurableAtFilter h.norm.continuousAt

theorem unit_speed_length {α : ℝ → E} (h : ∀ t, ‖deriv α t‖ = 1) (a b : ℝ) :
    arcLength α a b = b - a := by simp [arcLength, h]

/-!
Exercise. At time t a curve α has derivative v and squared distance from the
origin has a local minimum. Show that the position vector is perpendicular to
v.

Hint. Squaring the distance leaves the location of a minimum unchanged and
gives a function differentiable even at the origin.

Solution. At an interior minimum a differentiable scalar function has
derivative zero. For squared distance the product rule gives derivative
2⟪α(t), v⟫. Equating the two values and cancelling two proves the assertion.
This argument allows the velocity or the radius to vanish.
-/

theorem closest_point_orthogonal {α : ℝ → E} {t : ℝ} {v : E}
    (hv : HasDerivAt α v t) (hmin : IsLocalMin (fun s => ‖α s‖ ^ 2) t) :
    ⟪α t, v⟫_ℝ = 0 := by
  have h := hv.norm_sq.deriv
  rw [hmin.deriv_eq_zero] at h
  linarith

end Length

/-!
Exercise. Parametrize the whole unit circle clockwise starting at its highest
point. Verify the trace, velocity and orientation.

Hint. Exchange the coordinates of the usual angular parametrization. To
recover a parameter from a point, identify the complex number whose argument
is that parameter.

Solution. Take (sin t, cos t). Its squared radius is sin² t + cos² t = 1 and
differentiating gives (cos t, −sin t). Conversely, given x² + y² = 1, the
complex number y + ix has modulus one. Its argument t therefore satisfies cos
t = y and sin t = x, giving the required point.

At t = 0 the position is (0,1). With position and velocity as the two columns,
the determinant is −sin² t − cos² t = −1. Its negative sign indicates
clockwise motion at every parameter.
-/

theorem clockwise_unit_circle (t : ℝ) :
    Real.sin t ^ 2 + Real.cos t ^ 2 = 1 ∧
    HasDerivAt (fun s => (Real.sin s, Real.cos s)) (Real.cos t, -Real.sin t) t :=
  ⟨Real.sin_sq_add_cos_sq t, (Real.hasDerivAt_sin t).prodMk (Real.hasDerivAt_cos t)⟩

theorem clockwise_circle_trace (x y : ℝ) :
    (∃ t : ℝ, (Real.sin t, Real.cos t) = (x, y)) ↔ x ^ 2 + y ^ 2 = 1 := by
  constructor
  · rintro ⟨t, ht⟩
    have hx := congrArg Prod.fst ht
    have hy := congrArg Prod.snd ht
    change Real.sin t = x at hx
    change Real.cos t = y at hy
    rw [← hx, ← hy]
    exact Real.sin_sq_add_cos_sq t
  · intro h
    let z : ℂ := ⟨y, x⟩
    have hn : ‖z‖ = 1 := by
      have hs : ‖z‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq]
        change y * y + x * x = 1
        nlinarith
      nlinarith [norm_nonneg z]
    have hz : z ≠ 0 := by
      intro he
      simp [he] at hn
    refine ⟨Complex.arg z, Prod.ext ?_ ?_⟩
    · rw [Complex.sin_arg, hn, div_one]
    · rw [Complex.cos_arg hz, hn, div_one]

theorem clockwise_orientation (t : ℝ) :
    (Real.sin 0, Real.cos 0) = (0, 1) ∧
    Real.sin t * (-Real.sin t) - Real.cos t * Real.cos t = -1 := by
  exact ⟨by simp, by nlinarith [Real.sin_sq_add_cos_sq t]⟩

/-!
Workshop. A unit wheel rolls without slipping to the right along a horizontal
line. Mark the initial contact point. Find the path of the mark, every
parameter at which its velocity is zero and its travel distance during the
first turn.

Hint. Add the center's translation to a rotating radius. To simplify the
square root in the speed, introduce the half-angle.

Solution. After a clockwise rotation through t radians the center is at (t,1),
because the unit rim unrolls a length t. The downward radius is the negative
of the vector in the circle exercise. Adding it gives the cycloid (t − sin t,
1 − cos t).

Differentiation gives (1 − cos t, sin t). For this to vanish we need cos t =
1, which holds exactly at the integer multiples of 2π. At each such parameter
sin² t = 1 − cos² t = 0, so both components vanish. These stops correspond to
contact with the ground.
-/

noncomputable def cycloid (t : ℝ) : ℝ × ℝ := (t - Real.sin t, 1 - Real.cos t)

theorem cycloid_velocity (t : ℝ) :
    HasDerivAt cycloid (1 - Real.cos t, Real.sin t) t := by
  simpa using!
    ((hasDerivAt_id t).sub (Real.hasDerivAt_sin t)).prodMk
      ((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t))

theorem cycloid_singular_iff (t : ℝ) :
    deriv cycloid t = 0 ↔ ∃ k : ℤ, (k : ℝ) * (2 * Real.pi) = t := by
  rw [(cycloid_velocity t).deriv, ← Real.cos_eq_one_iff]
  constructor
  · intro h
    have h' := congrArg Prod.fst h
    change 1 - Real.cos t = 0 at h'
    linarith
  · intro h
    have hs : Real.sin t = 0 := by nlinarith [Real.sin_sq_add_cos_sq t]
    exact Prod.ext (by simp [h]) (by simp [hs])

/-!
Theorem. At every real t the Euclidean speed of the mark is 2|sin(t/2)|.
During the first turn the mark travels a distance of eight.

Proof. The squared speed is (1 − cos t)² + sin² t = 2 − 2 cos t = 4 sin²(t/2).
Taking its nonnegative square root requires the absolute value. During the
first turn, t ranges from 0 to 2π, so t/2 lies between 0 and π and the sine is
nonnegative.

Substitution of s = t/2 gives four times the integral of sin s from 0 to π.
Its antiderivative −cos s increases from −1 to 1, yielding 4 times 2, or
eight. The isolated instants of zero speed cause no difficulty for this
integral.
-/

noncomputable def cycloidSpeed (t : ℝ) : ℝ :=
  Real.sqrt ((deriv cycloid t).1 ^ 2 + (deriv cycloid t).2 ^ 2)

theorem cycloid_speed (t : ℝ) :
    cycloidSpeed t = 2 * |Real.sin (t / 2)| := by
  rw [cycloidSpeed, (cycloid_velocity t).deriv]
  have hc := Real.cos_two_mul' (t / 2)
  have he : 2 * (t / 2) = t := by ring
  rw [he] at hc
  have hs := Real.sin_sq_add_cos_sq t
  have h : (1 - Real.cos t) ^ 2 + Real.sin t ^ 2 = (2 * Real.sin (t / 2)) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq (t / 2)]
  rw [h, Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]

theorem cycloid_length_one_turn :
    (∫ t in (0 : ℝ)..2 * Real.pi, cycloidSpeed t) = 8 := by
  have he : (∫ t in (0 : ℝ)..2 * Real.pi, cycloidSpeed t) =
      ∫ t in (0 : ℝ)..2 * Real.pi, 2 * Real.sin (t / 2) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by positivity)] at ht
    rw [cycloid_speed, abs_of_nonneg]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])
  rw [he, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div
    Real.sin (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num [integral_sin]

/-!
Exercise. Let a continuous curve in a normed space escape to infinity in both
time directions, meaning its norm tends to infinity at both ends of the real
line. Prove that a closest point to the origin exists. Would escape in the
positive direction alone suffice?

Hint. Compare all distances with the distance at time zero. For the second
question try motion along a positive ray.

Solution. The two limits provide a closed bounded interval containing zero
outside which the norm exceeds its value at zero. The norm is continuous on
this compact interval and attains a minimum there. That minimum is at most the
value at zero, so no time outside the interval can improve it.

For one-sided escape take the real curve t ↦ exp t. It is positive and its
norm tends to infinity as t tends to positive infinity. For every candidate
time t, the earlier time t − 1 has strictly smaller norm. Thus there is no
minimizing time.
-/

theorem closest_point_exists {E : Type*} [NormedAddCommGroup E] {α : ℝ → E}
    (hα : Continuous α)
    (hp : Filter.Tendsto (fun t => ‖α t‖) Filter.atTop Filter.atTop)
    (hm : Filter.Tendsto (fun t => ‖α t‖) Filter.atBot Filter.atTop) :
    ∃ x, ∀ y, ‖α x‖ ≤ ‖α y‖ := by
  apply hα.norm.exists_forall_le
  rw [cocompact_eq_atBot_atTop]
  exact hm.sup hp

theorem one_sided_escape_counterexample :
    Filter.Tendsto (fun t => ‖Real.exp t‖) Filter.atTop Filter.atTop ∧
      ¬ ∃ x : ℝ, ∀ y, ‖Real.exp x‖ ≤ ‖Real.exp y‖ := by
  simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine ⟨Real.tendsto_exp_atTop, ?_⟩
  rintro ⟨x, hx⟩
  exact (not_lt_of_ge (hx (x - 1))) (Real.exp_lt_exp.mpr (by linarith))

/-!
Scope. The endpoint formula assumes continuity of the derivative function. For
the cycloid the Euclidean speed is defined directly from the two components.
Existence of a closest point uses continuity and both escape conditions.
Perpendicularity at a minimum also requires differentiability there.
-/

/-!
## 7. A normal vector with a chosen sign

A plane has two choices of unit normal. An ordered pair of independent tangent
directions lets us choose consistently. Fix the usual order of the three
coordinate axes. An ordered basis is positive when the determinant of its
coordinate matrix is positive.

Definition. The cross product u × v from Chapter 2 satisfies w · (u × v) =
det(w,u,v), with w,u,v used as rows. This scalar triple product identity
determines the three components by taking w successively equal to the three
coordinate vectors.

Lemma. Interchanging u and v negates their cross product. The product is
linear in each argument and perpendicular to both. It is nonzero exactly when
the two vectors are independent.

Proof. Expand the determinant along its first row. The three coefficients of w
are exactly the signed minors in the cross product, proving the scalar
identity. Swapping the last two rows reverses its sign. Replacing either of
those rows by a linear combination produces the same combination of
determinants. Testing against each coordinate vector transfers these two rules
to the cross product itself.

Now put w = u or w = v. Two rows coincide, so both dot products vanish.
Finally, the result of Chapter 2 identifies its squared length with the Gram
determinant, which is positive exactly for independent columns.
-/

theorem scalar_triple_product (u v w : Triple) :
    u ⬝ᵥ (v ⨯₃ w) = Matrix.det ![u, v, w] :=
  triple_product_eq_det u v w

theorem reverse_cross (u v : Triple) : v ⨯₃ u = -(u ⨯₃ v) :=
  (cross_anticomm u v).symm

theorem combine_cross (u v w : Triple) (a b : ℝ) :
    (a • u + b • v) ⨯₃ w = a • (u ⨯₃ w) + b • (v ⨯₃ w) ∧
    w ⨯₃ (a • u + b • v) = a • (w ⨯₃ u) + b • (w ⨯₃ v) := by
  constructor <;> ext i <;> fin_cases i <;> simp [cross_apply] <;> ring

theorem cross_perpendicular (u v : Triple) :
    u ⬝ᵥ (u ⨯₃ v) = 0 ∧ v ⬝ᵥ (u ⨯₃ v) = 0 :=
  ⟨dot_self_cross u v, dot_cross_self u v⟩

theorem regular_columns_iff_cross_ne_zero (u v : Triple) :
    LinearIndependent ℝ ![u, v] ↔ u ⨯₃ v ≠ 0 :=
  crossProduct_ne_zero_iff_linearIndependent.symm

/-!
Lemma. For four triples the dot product (u × v) · (x × y) equals (u · x)(v ·
y) − (u · y)(v · x). For three triples the iterated cross product (u × v) × w
equals (u · w)v − (v · w)u.

Proof. For the first identity expand both products of sums on the right. Terms
with matching indices cancel. Group the remaining terms by unordered pairs
i,j. Each contributes (uᵢvⱼ − uⱼvᵢ)(xᵢyⱼ − xⱼyᵢ). Summing these three products
of minors gives the stated dot product.

For the second identity, the first component expands to v₁(u₂w₂ + u₃w₃) −
u₁(v₂w₂ + v₃w₃). Add and subtract u₁v₁w₁ to complete the two dot products. The
result is v₁(u · w) − u₁(v · w). Cycling the three indices gives the other two
components.
-/

theorem paired_cross (u v x y : Triple) :
    (u ⨯₃ v) ⬝ᵥ (x ⨯₃ y) = (u ⬝ᵥ x) * (v ⬝ᵥ y) - (u ⬝ᵥ y) * (v ⬝ᵥ x) :=
  cross_dot_cross u v x y

theorem iterated_cross (u v w : Triple) :
    (u ⨯₃ v) ⨯₃ w = (u ⬝ᵥ w) • v - (v ⬝ᵥ w) • u :=
  cross_cross_eq_smul_sub_smul u v w

/-!
Exercise. Decide the orientation of the plane basis (1,3), (4,2) and the space
basis (1,3,5), (2,3,7), (4,8,3).

Hint. Using rows or columns gives the same determinant. Track the alternating
signs in a cofactor expansion.

Solution. The plane determinant is 1 times 2 minus 3 times 4, giving −10. In
space the first-row expansion is (9 − 56) − 3(6 − 28) + 5(16 − 12) = −47 + 66
+ 20 = 39. The plane basis is negatively oriented and the space basis
positively oriented.
-/

theorem exercise_plane_basis_orientation :
    Matrix.det (!![1, 3; 4, 2] : Matrix (Fin 2) (Fin 2) ℝ) = -10 := by
  norm_num [Matrix.det_fin_two]

theorem exercise_space_basis_orientation :
    Matrix.det (!![1, 3, 5; 2, 3, 7; 4, 8, 3] : Matrix (Fin 3) (Fin 3) ℝ) = 39 := by
  rw [Matrix.det_fin_three]
  change (1 : ℝ) * 3 * 3 - 1 * 7 * 8 - 3 * 2 * 3 + 3 * 7 * 4 + 5 * 2 * 8 - 5 * 3 * 4 = 39
  norm_num

/-!
Exercise. Find a normal to the plane v · p + d = 0 for nonzero v. Exhibit a
point of smallest distance to the origin and prove minimality.

Hint. First search among multiples of v. Then apply the Cauchy–Schwarz
inequality to an arbitrary point of the plane.

Solution. For any two points p and q on the plane, subtraction gives v · (p −
q) = 0, so v is a normal. A candidate p = λv satisfies the plane equation if
λ‖v‖² = −d. Since v is nonzero, take λ = −d/‖v‖². The length of p is |λ|‖v‖ =
|d|/‖v‖.

Every point q on the plane satisfies |d| = |⟪v, q⟫| ≤ ‖v‖ ‖q‖. Division by ‖v‖
gives ‖p‖ ≤ ‖q‖. This second argument holds for a hyperplane in any real inner
product space.
-/

theorem plane_normal (v p q : Triple) (d : ℝ)
    (hp : v ⬝ᵥ p + d = 0) (hq : v ⬝ᵥ q + d = 0) :
    v ⬝ᵥ (p - q) = 0 := by
  rw [dotProduct_sub]
  linarith

section Projection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem plane_distance (v : E) (d : ℝ) (hv : v ≠ 0) :
    ∃ p : E, ⟪v, p⟫_ℝ + d = 0 ∧ ‖p‖ = |d| / ‖v‖ ∧
      ∀ q : E, ⟪v, q⟫_ℝ + d = 0 → ‖p‖ ≤ ‖q‖ := by
  have hn := norm_pos_iff.mpr hv
  let p : E := (-d / ‖v‖ ^ 2) • v
  have hp : ⟪v, p⟫_ℝ + d = 0 := by
    rw [show p = (-d / ‖v‖ ^ 2) • v from rfl, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    field_simp
    ring
  have hd : ‖p‖ = |d| / ‖v‖ := by
    dsimp [p]
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (sq_nonneg ‖v‖)]
    field_simp
  refine ⟨p, hp, hd, fun q hq => ?_⟩
  rw [hd, div_le_iff₀ hn, mul_comm]
  have he : ⟪v, q⟫_ℝ = -d := by linarith
  simpa only [he, abs_neg] using abs_real_inner_le_norm v q

end Projection

/-!
Workshop. Two planes have a common point p and independent normals u,v.
Describe every common point by one parameter.

Hint. Check that the proposed line lies in both planes. To prove the reverse
inclusion, use the iterated cross product twice.

Solution. Set n = u × v. Its perpendicularity to both normals gives u · (p +
tn) = u · p and v · (p + tn) = v · p, so every point p + tn belongs to both
planes.

Conversely, if q belongs to both planes, w = q − p is perpendicular to u and
v. By reversing the outer cross product and applying the lemma, w × n = (w ·
v)u − (w · u)v = 0. Hence n × (w × n) = 0. Expanding once more gives (n · n)w
= (n · w)n. The coefficient n · n is positive by independence, so w = tn with
t = (n · w)/(n · n). This supplies the missing inclusion.
-/

theorem plane_intersection_param (u v p : Triple) (t : ℝ) :
    u ⬝ᵥ (p + t • (u ⨯₃ v)) = u ⬝ᵥ p ∧
    v ⬝ᵥ (p + t • (u ⨯₃ v)) = v ⬝ᵥ p := by
  simp [dotProduct_add, dotProduct_smul, dot_self_cross, dot_cross_self]

theorem intersection_exact (u v p q : Triple) (h : LinearIndependent ℝ ![u,v]) :
    (u ⬝ᵥ q = u ⬝ᵥ p ∧ v ⬝ᵥ q = v ⬝ᵥ p) ↔
      ∃ t : ℝ, q = p + t • (u ⨯₃ v) := by
  constructor
  · rintro ⟨hu, hv⟩
    let n := u ⨯₃ v
    let w := q - p
    have hn : 0 < n ⬝ᵥ n := by
      change 0 < (u ⨯₃ v) ⬝ᵥ (u ⨯₃ v)
      rw [← gram_cross]
      exact (regular_iff_positive u v).mpr h
    have hw : w ⨯₃ n = 0 := by
      unfold n w
      rw [cross_cross_eq_smul_sub_smul', dotProduct_comm (q - p) v,
        dotProduct_sub, dotProduct_sub, hu, hv]
      simp
    have he := cross_cross_eq_smul_sub_smul' n w n
    rw [hw, dotProduct_comm w n] at he
    have hc : (n ⬝ᵥ n) • w = (n ⬝ᵥ w) • n := sub_eq_zero.mp (by
      rw [← he]
      exact map_zero _)
    refine ⟨(n ⬝ᵥ w) / (n ⬝ᵥ n), ?_⟩
    have hw' : w = ((n ⬝ᵥ w) / (n ⬝ᵥ n)) • n := by
      rw [div_eq_inv_mul, mul_smul, ← hc, inv_smul_smul₀ hn.ne']
    exact (show q = p + w by dsimp [w]; abel).trans (congrArg (p + ·) hw')
  · rintro ⟨t, rfl⟩
    exact plane_intersection_param u v p t

/-!
Exercise. Call the line p + tu parallel to the plane v · q + d = 0 when it
lies in the plane or is disjoint from it. Find a necessary and sufficient test
in terms of u and v.

Hint. Consider the plane equation as an affine function of t.

Solution. Substituting the line gives v · p + d + t(v · u). If v · u = 0 the
expression is constant, so either every parameter is a root or none is.
Conversely, for nonzero slope the value t = −(v · p + d)/(v · u) is a root.
Increasing this t by one gives the nonzero slope as the new value. The line
then satisfies neither alternative. Thus parallelism is equivalent to v · u
= 0.
-/

theorem line_plane_parallel (p u v : Triple) (d : ℝ) :
    ((∀ t : ℝ, v ⬝ᵥ (p + t • u) + d = 0) ∨
      (∀ t : ℝ, v ⬝ᵥ (p + t • u) + d ≠ 0)) ↔ v ⬝ᵥ u = 0 := by
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
  constructor
  · rintro (ha | hn)
    · linarith [ha 0, ha 1]
    · by_contra h
      apply hn (-(v ⬝ᵥ p + d) / (v ⬝ᵥ u))
      rw [div_mul_cancel₀ _ h]
      ring
  · intro h
    by_cases he : v ⬝ᵥ p + d = 0
    · left
      simp [h, he]
    · right
      simp [h, he]

/-!
Scope. The intersection formula assumes a common point and independent
normals. The distance formula needs a nonzero normal. The last algebraic test
remains valid for a zero direction, although that parametrization describes a
point.
-/

/-!
## 8. When a defining equation hides a smooth surface

A surface may be easy to draw as a graph and difficult to recognize from an
equation. We will compare two descriptions of the very same plane. First we
need to see what horizontal projection tells us about tangent vectors.

Definition. A homeomorphism is a continuous bijection with continuous inverse.
A graph map sends x to (x,f(x)). When the domain is open, a smooth
parametrization that is a homeomorphism onto its image and has injective
differential gives a regular surface chart in two base dimensions.

Theorem. Let f be continuous on a real normed space X. Its graph over any
subset U is homeomorphic to U. If f has derivative L at x in X, the derivative
of the full graph map there sends v to (v,Lv) and is injective.

Proof. On the graph, projecting (x,f(x)) onto x recovers the base point.
Conversely, a pair (x,z) in the graph satisfies z = f(x), so projecting and
rebuilding it recovers the pair. Both operations are continuous on the
respective subsets. For the derivative, differentiate the identity map and f
componentwise. If (v,Lv) = (w,Lw), comparison of first components gives v = w.
-/

section Graphs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def graphChart (f : X → ℝ) (hf : Continuous f) (U : Set X) :
    U ≃ₜ {p : X × ℝ | p.1 ∈ U ∧ p.2 = f p.1} where
  toFun x := ⟨(x, f x), x.property, rfl⟩
  invFun p := ⟨p.val.1, p.property.1⟩
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext rfl p.property.2.symm)
  continuous_toFun := (continuous_subtype_val.prodMk (hf.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := (continuous_fst.comp continuous_subtype_val).subtype_mk _

theorem graph_derivative {f : X → ℝ} {L : X →L[ℝ] ℝ} {x : X}
    (hf : HasFDerivAt f L x) :
    HasFDerivAt (fun y => (y, f y)) ((ContinuousLinearMap.id ℝ X).prod L) x ∧
      Function.Injective ((ContinuousLinearMap.id ℝ X).prod L) := by
  refine ⟨(hasFDerivAt_id x).prodMk hf, ?_⟩
  intro y z h
  exact congrArg Prod.fst h

/-!
Exercise. Find the affine tangent plane to a graph at (x,f(x)) in terms of the
derivative L of f at x.

Hint. Translate the image of the differential to the point on the graph. Use
the first component to recover a possible input.

Solution. A point (y,z) is in this translate exactly when (y,z) = (x + v,f(x)
+ Lv) for some v. The first equation forces v = y − x, giving z = f(x) + L(y −
x). Conversely, if this scalar equation holds then v = y − x realizes both
components. The equivalence is algebraic once L is supplied.
-/

theorem tangent_graph_equation (f : X → ℝ) (L : X →L[ℝ] ℝ) (x y : X) (z : ℝ) :
    (∃ v : X, (y, z) = (x + v, f x + L v)) ↔ z = f x + L (y - x) := by
  constructor
  · rintro ⟨v, h⟩
    have hy : y = x + v := congrArg Prod.fst h
    have hz : z = f x + L v := congrArg Prod.snd h
    rw [hy, add_sub_cancel_left]
    exact hz
  · intro h
    exact ⟨y - x, Prod.ext (by change y = x + (y - x); rw [add_comm x, sub_add_cancel]) h⟩

/-!
Definition. A level set of f consists of the points where f takes one
prescribed value c. The kernel of a linear map L consists of the vectors v for
which Lv = 0.

Lemma. Let γ be a curve in such a level set, with velocity v at time t. If f
has derivative L at γ(t), then v belongs to the kernel of L.

Proof. The composition s ↦ f(γ(s)) is constantly c, so its derivative is zero.
The chain rule gives the same derivative as Lv. Comparing the two values
proves the assertion. Chapter 13 asks when every vector in the kernel can be
obtained this way.
-/

theorem level_tangent_in_kernel {f : X → ℝ} {L : X →L[ℝ] ℝ}
    {γ : ℝ → X} {t : ℝ} {v : X} {c : ℝ}
    (hf : HasFDerivAt f L (γ t)) (hγ : HasDerivAt γ v t)
    (hc : ∀ s, f (γ s) = c) : L v = 0 := by
  have hd := (hf.comp_hasDerivAt t hγ).deriv
  have he : f ∘ γ = fun _ => c := funext hc
  simpa [he] using hd.symm

end Graphs

/-!
Exercise. A value is critical for a real-valued differentiable function if the
derivative vanishes at some point of its level. Can the zero level of squared
height be a regular surface even though zero is a critical value?

Hint. Examine separately the derivative of the defining function and the
differential of a parametrization.

Solution. The equation z² = 0 is equivalent to z = 0. The derivative of
squaring at such a z is 2z = 0. Composing squaring with projection onto height
therefore gives the zero differential at every point on this level. In
particular zero is critical.

Yet the level is the graph of the constant function zero. Its parametrization
x ↦ (x,0) is smooth and has inverse given by projection on its image. Its
derivative v ↦ (v,0) is injective. The plane is regular even though the
derivative of this defining function annihilates every vector, including
vertical ones.
-/

theorem squared_height_zero (p : Triple) : p 2 ^ 2 = 0 ↔ p 2 = 0 :=
  sq_eq_zero_iff

theorem squared_height_derivative_zero {z : ℝ} (hz : z ^ 2 = 0) :
    HasDerivAt (fun x : ℝ => x ^ 2) 0 z := by
  have h := (hasDerivAt_id z).pow 2
  have hz' := sq_eq_zero_iff.mp hz
  simpa [hz'] using! h

theorem critical_height {p : (ℝ × ℝ) × ℝ} (h : p.2 ^ 2 = 0) :
    HasFDerivAt (𝕜 := ℝ) (fun x : (ℝ × ℝ) × ℝ => x.2 ^ 2) 0 p := by
  simpa using! (squared_height_derivative_zero h).comp_hasFDerivAt p
    (hasFDerivAt_snd (𝕜 := ℝ) (p := p))

theorem flat_chart (p : ℝ × ℝ) :
    HasFDerivAt (fun x : ℝ × ℝ => (x, (0 : ℝ)))
      ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod (0 : (ℝ × ℝ) →L[ℝ] ℝ)) p ∧
    Function.Injective ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod (0 : (ℝ × ℝ) →L[ℝ] ℝ)) :=
  graph_derivative (hasFDerivAt_const (0 : ℝ) p)

theorem flat_smooth : ContDiff ℝ ⊤ (fun x : ℝ × ℝ => (x, (0 : ℝ))) := by
  fun_prop

/-!
Exercise. Find a smooth bijection with smooth inverse between the plane and
the bowl of height x² + y².

Hint. Vertical projection never has to choose between two sheets of this bowl.

Solution. Map (x,y) to ((x,y),x² + y²). Projection onto the first pair undoes
this map. In the opposite order, a point on the bowl has precisely the height
restored by the formula. Thus both compositions are identities on the
indicated sets. The graph map and the ambient projection are polynomial, hence
smooth. Restricting the projection to the bowl supplies the inverse.
-/

theorem paraboloid_smooth :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ => (p, p.1 ^ 2 + p.2 ^ 2)) ∧
    ContDiff ℝ ⊤ (Prod.fst : (ℝ × ℝ) × ℝ → ℝ × ℝ) := by
  constructor <;> fun_prop

def paraboloidHomeomorph :
    (ℝ × ℝ) ≃ₜ {p : (ℝ × ℝ) × ℝ | p.2 = p.1.1 ^ 2 + p.1.2 ^ 2} where
  toFun p := ⟨(p, p.1 ^ 2 + p.2 ^ 2), rfl⟩
  invFun p := p.val.1
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext rfl p.property.symm)
  continuous_toFun := paraboloid_smooth.1.continuous.subtype_mk _
  continuous_invFun := paraboloid_smooth.2.continuous.comp continuous_subtype_val

/-!
Workshop. Compute the differential of squared distance from a fixed point p₀,
including at the point p₀ itself. How does it act along a curve?

Hint. Translate by −p₀ before using the squared-norm calculation of Chapter 1.

Solution. The translation has identity derivative. Applying the product rule
to ⟪p − p₀, p − p₀⟫ gives the linear functional w ↦ 2⟪p − p₀, w⟫ at p. If γ
has velocity w at t, the chain rule gives the ordinary derivative 2⟪γ(t) − p₀,
w⟫. In particular this measures the change in any direction realized by a
surface curve. At p = p₀ the functional vanishes without division by distance.
-/

theorem squared_distance_differential {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p p₀ : E) :
    HasFDerivAt (fun x : E => ‖x - p₀‖ ^ 2) (2 • innerSL ℝ (p - p₀)) p := by
  simpa only [ContinuousLinearMap.comp_id] using
    (hasFDerivAt_sub_const (𝕜 := ℝ) (x := p) p₀).norm_sq

theorem squared_distance_derivative {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ → E} {t : ℝ} {w : E} (hγ : HasDerivAt γ w t) (p₀ : E) :
    HasDerivAt (fun s => ‖γ s - p₀‖ ^ 2) (2 * ⟪γ t - p₀, w⟫_ℝ) t := by
  simpa using (hγ.sub (hasDerivAt_const t p₀)).norm_sq

/-!
Scope. Continuity suffices for the graph homeomorphism. The tangent
calculation requires differentiability. For the bowl we give smooth ambient
formulas together with inverse maps on the indicated subsets. The kernel
condition alone is only necessary for a general level set.
-/

/-!
## 9. Area and the spherical grid

Imagine drawing a small square on a map and transferring its sides to the
surface. The two sides of the resulting tangent parallelogram are the partial
derivatives u and v. The differential may change both the lengths and the
angle.

Definition. With E = u · u, F = u · v and G = v · v, the area density is the
nonnegative square root of D = EG − F². This is the area of the tangent
parallelogram spanned by u and v.

Exercise. Prove that the differential with columns u,v is one-to-one precisely
when their cross product is nonzero.

Hint. What would a nonzero vector in the kernel mean?

Solution. Equal images of (a,b) and (c,d) yield (a − c)u + (b − d)v = 0.
Independence forces a = c and b = d. Conversely, a nontrivial relation gives
the same image as the zero pair, violating injectivity. Thus one-to-one means
independent columns, equivalent by Chapter 7 to u × v being nonzero.
-/

theorem regular_differential_iff (u v : Triple) :
    Function.Injective (Fintype.linearCombination ℝ ![u, v]) ↔ u ⨯₃ v ≠ 0 := by
  rw [← linearIndependent_iff_injective_fintypeLinearCombination]
  exact regular_columns_iff_cross_ne_zero u v

def firstE (u : Triple) : ℝ := u ⬝ᵥ u
def firstF (u v : Triple) : ℝ := u ⬝ᵥ v
def firstG (v : Triple) : ℝ := v ⬝ᵥ v

noncomputable def areaDensity (u v : Triple) : ℝ := Real.sqrt (gram u v)

/-!
Exercise. Express the area of a graph over a region Q as an integral in the
base coordinates. Use the integral of the density as the definition of
parametrized area when the density is integrable.

Hint. The graph uses the base coordinates themselves as parameters.

Solution. Denote the two partial derivatives by p and q, now functions of the
base point. The columns are (1,0,p) and (0,1,q). Chapter 2 gives D = 1 + p² +
q². The density is therefore the square root of 1 + p² + q². Integrating this
expression over Q gives the same integral as the original density because they
agree point by point. This last equality works for any supplied functions p
and q.
-/

theorem graph_area_density (fx fy : ℝ) :
    areaDensity ![1, 0, fx] ![0, 1, fy] = Real.sqrt (1 + fx ^ 2 + fy ^ 2) := by
  rw [areaDensity, graph_gram]

theorem graph_area_integral (Q : Set (ℝ × ℝ)) (fx fy : ℝ × ℝ → ℝ) :
    (∫ p in Q, areaDensity ![1, 0, fx p] ![0, 1, fy p]) =
      ∫ p in Q, Real.sqrt (1 + fx p ^ 2 + fy p ^ 2) := by
  simp only [graph_area_density]

/-!
Exercise. Prove that the antipodal map of the unit sphere is a diffeomorphism,
meaning a smooth bijection with smooth inverse.

Hint. Try the same formula in both directions.

Solution. Negation preserves squared length since (−p) · (−p) = p · p. Hence
it maps the unit sphere into itself. Applying it twice restores p, so it is a
bijection with itself as inverse. The same linear formula is smooth on the
whole ambient space. It supplies smooth extensions of both maps and a
homeomorphism on the sphere.
-/

theorem antipodal_preserves_sphere (p : Triple) : firstE (-p) = firstE p := by
  simp [firstE]

theorem antipodal_involution : Function.Involutive (fun p : Triple => -p) :=
  neg_neg

theorem antipodal_smooth : ContDiff ℝ ⊤ (fun p : Triple => -p) := by fun_prop

def sphereAntipodal : {p : Triple | firstE p = 1} ≃ₜ {p : Triple | firstE p = 1} where
  toFun p := ⟨-p.val, (antipodal_preserves_sphere p.val).trans p.property⟩
  invFun p := ⟨-p.val, (antipodal_preserves_sphere p.val).trans p.property⟩
  left_inv p := Subtype.ext (neg_neg p.val)
  right_inv p := Subtype.ext (neg_neg p.val)
  continuous_toFun := continuous_subtype_val.neg.subtype_mk _
  continuous_invFun := continuous_subtype_val.neg.subtype_mk _

/-!
Example. Let u be polar angle measured from the positive vertical axis and v
be longitude. The spherical grid has position (sin u cos v, sin u sin v, cos
u). Its metric coefficients are E = 1, F = 0 and G = sin² u.

Proof. Differentiating with v fixed gives U = (cos u cos v, cos u sin v, −sin
u). With u fixed we get V = (−sin u sin v, sin u cos v, 0). In U · V the first
two terms cancel and the third is zero. In U · U the first two squares sum to
cos² u because cos² v + sin² v = 1. Adding sin² u gives one. In V · V the same
longitude identity leaves sin² u. Thus the coordinate lines meet at right
angles wherever both vectors are nonzero.
-/

noncomputable def spherePoint (u v : ℝ) : Triple :=
  ![Real.sin u * Real.cos v, Real.sin u * Real.sin v, Real.cos u]

noncomputable def sphereU (u v : ℝ) : Triple :=
  ![Real.cos u * Real.cos v, Real.cos u * Real.sin v, -Real.sin u]

noncomputable def sphereV (u v : ℝ) : Triple :=
  ![-Real.sin u * Real.sin v, Real.sin u * Real.cos v, 0]

theorem sphere_partial_u (u v : ℝ) : HasDerivAt (fun s => spherePoint s v) (sphereU u v) u := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact (Real.hasDerivAt_sin u).mul_const (Real.cos v)
  · exact (Real.hasDerivAt_sin u).mul_const (Real.sin v)
  · exact Real.hasDerivAt_cos u

theorem sphere_partial_v (u v : ℝ) : HasDerivAt (spherePoint u) (sphereV u v) v := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [sphereV, mul_neg, neg_mul] using! (Real.hasDerivAt_cos v).const_mul (Real.sin u)
  · exact (Real.hasDerivAt_sin v).const_mul (Real.sin u)
  · exact hasDerivAt_const v (Real.cos u)

theorem sphere_metric (u v : ℝ) :
    firstE (sphereU u v) = 1 ∧ firstF (sphereU u v) (sphereV u v) = 0 ∧
      firstG (sphereV u v) = Real.sin u ^ 2 := by
  simp only [firstE, firstF, firstG, sphereU, sphereV, Matrix.vec3_dotProduct,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination Real.cos u ^ 2 * Real.sin_sq_add_cos_sq v + Real.sin_sq_add_cos_sq u
  · ring
  · linear_combination Real.sin u ^ 2 * Real.sin_sq_add_cos_sq v

/-!
Workshop. For a velocity with coefficients a,b in this grid, compute its
squared length. Locate all singular parameters and determine the area density.

Hint. Orthogonality eliminates the mixed term, but the longitude vector may
have length less than one.

Solution. The first fundamental form gives the squared length of aU + bV as a²
+ b² sin² u. The determinant is sin² u, so the grid has rank two exactly when
sin u is nonzero. Its area density is |sin u|. At u = 0 or π the longitude
vector vanishes. Changing longitude there keeps the point fixed, explaining
the loss of rank at the poles.
-/

theorem sphere_velocity (a b u v : ℝ) :
    (a • sphereU u v + b • sphereV u v) ⬝ᵥ (a • sphereU u v + b • sphereV u v) =
      a ^ 2 + b ^ 2 * Real.sin u ^ 2 := by
  obtain ⟨he,hf,hg⟩ := sphere_metric u v
  unfold firstE at he
  unfold firstF at hf
  unfold firstG at hg
  rw [metric_value, he, hf, hg]
  ring

theorem sphere_rank_area (u v : ℝ) :
    (LinearIndependent ℝ ![sphereU u v, sphereV u v] ↔ Real.sin u ≠ 0) ∧
    areaDensity (sphereU u v) (sphereV u v) = |Real.sin u| := by
  obtain ⟨he,hf,hg⟩ := sphere_metric u v
  unfold firstE at he
  unfold firstF at hf
  unfold firstG at hg
  rw [← regular_iff_positive, areaDensity, gram, he, hf, hg]
  simp [Real.sqrt_sq_eq_abs, sq_pos_iff]

/-!
Scope. The graph identity compares two integrals of pointwise equal densities.
A finite geometric area requires integrability. The spherical formulas
describe the coordinate grid locally. Zero density detects a collapsed
parameter direction in this grid.
-/

/-!
## 10. Four quadrics and a polar plane

The spherical grid separated the height and horizontal radius from the angular
motion. Keep this separation, allow different horizontal scales a and b, and
replace circular motion by hyperbolic motion in one example. We can now
compute four metrics with one differentiation.

Workshop. For each of the following parametrizations compute E,F,G. Use
coordinates (a r(u) C(v), b r(u) S(v), h(u)). Interpret the geometric names
with positive scales a,b,c. The coefficient identities themselves allow
arbitrary real scales.

1. Ellipsoid. Take r = sin, h = c cos, C = cos, S = sin.
2. Elliptic paraboloid. Take r(u) = u, h(u) = u², C = cos, S = sin.
3. Hyperbolic paraboloid. Take r(u) = u, h(u) = u², C = cosh, S = sinh.
4. Two-sheeted hyperboloid. Take r = sinh, h = c cosh, C = cos, S = sin.

Hint. Write C′ = σS and S′ = C. Which sign of σ is needed in each example?

Solution. Suppress the arguments and put R = r′(u), H = h′(u). Use σ = −1 for
the circular pair and σ = 1 for the hyperbolic pair. Holding v fixed gives the
column U = (aRC,bRS,H). Holding u fixed gives V = (arσS,brC,0). Squaring and
pairing gives

* E = R²(a²C² + b²S²) + H²,
* F = (σa² + b²)rRCS,
* G = r²(a²S² + b²C²).

In F, the two nonzero contributions are σa²rRCS and b²rRSC. In G, the factor
σ² equals one. This explains why the sign change appears explicitly only in F.
The assertion ChartMetric records both derivatives together with their three
dot products, even if a column vanishes.
-/

def ChartMetric (x : ℝ → ℝ → Triple) (u v e f g : ℝ) : Prop :=
  ∃ U V : Triple, HasDerivAt (fun s => x s v) U u ∧ HasDerivAt (x u) V v ∧
    firstE U = e ∧ firstF U V = f ∧ firstG V = g

noncomputable def profile (a b : ℝ) (r h C S : ℝ → ℝ) (u v : ℝ) : Triple :=
  ![a * (r u * C v), b * (r u * S v), h u]

theorem profile_metric (a b : ℝ) {r h C S : ℝ → ℝ} {u v R H σ : ℝ}
    (hr : HasDerivAt r R u) (hh : HasDerivAt h H u)
    (hc : HasDerivAt C (σ * S v) v) (hs : HasDerivAt S (C v) v) (hσ : σ ^ 2 = 1) :
    ChartMetric (profile a b r h C S) u v
      (R ^ 2 * (a ^ 2 * C v ^ 2 + b ^ 2 * S v ^ 2) + H ^ 2)
      ((σ * a ^ 2 + b ^ 2) * r u * R * C v * S v)
      (r u ^ 2 * (a ^ 2 * S v ^ 2 + b ^ 2 * C v ^ 2)) := by
  refine ⟨![a * (R * C v), b * (R * S v), H],
    ![a * (r u * (σ * S v)), b * (r u * C v), 0], ?_, ?_, ?_, ?_, ?_⟩
  · apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact (hr.mul_const (C v)).const_mul a
    · exact (hr.mul_const (S v)).const_mul b
    · exact hh
  · apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact (hc.const_mul (r u)).const_mul a
    · exact (hs.const_mul (r u)).const_mul b
    · exact hasDerivAt_const v (h u)
  · simp [firstE]
    ring
  · simp [firstF]
    ring
  · simp only [firstG, Matrix.vec3_dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination a ^ 2 * r u ^ 2 * S v ^ 2 * hσ

/-!
For the ellipsoid, r = sin u gives R = cos u and the height gives H = −c sin
u. Thus H² contributes c² sin² u to E and rR contributes sin u cos u to F. The
factor in F is b² − a² and G carries sin² u.

For the elliptic paraboloid, R = 1 and H = 2u. The height term becomes 4u²,
the mixed coefficient is (b² − a²)u cos v sin v and G carries u².

For the hyperbolic paraboloid the same R and H occur. Substituting cosh v and
sinh v in the squares gives the new E and G. Now σ = 1, so the mixed
coefficient is (a² + b²)u cosh v sinh v.

For the hyperboloid, R = cosh u and H = c sinh u. The angular pair is
circular. Thus E gains c² sinh² u, the mixed coefficient is (b² − a²)sinh u
cosh u cos v sin v and G carries sinh² u.
-/

theorem ellipsoid_metric (a b c u v : ℝ) :
    ChartMetric (profile a b Real.sin (fun s => c * Real.cos s) Real.cos Real.sin) u v
      (Real.cos u ^ 2 * (a ^ 2 * Real.cos v ^ 2 + b ^ 2 * Real.sin v ^ 2) +
        (c * -Real.sin u) ^ 2)
      ((-1 * a ^ 2 + b ^ 2) * Real.sin u * Real.cos u * Real.cos v * Real.sin v)
      (Real.sin u ^ 2 * (a ^ 2 * Real.sin v ^ 2 + b ^ 2 * Real.cos v ^ 2)) := by
  exact profile_metric a b (σ := -1) (Real.hasDerivAt_sin u)
    ((Real.hasDerivAt_cos u).const_mul c)
    (by simpa using Real.hasDerivAt_cos v) (Real.hasDerivAt_sin v) (by norm_num)

theorem elliptic_paraboloid_metric (a b u v : ℝ) :
    ChartMetric (profile a b id (fun s => s ^ 2) Real.cos Real.sin) u v
      (1 ^ 2 * (a ^ 2 * Real.cos v ^ 2 + b ^ 2 * Real.sin v ^ 2) + (2 * u) ^ 2)
      ((-1 * a ^ 2 + b ^ 2) * u * 1 * Real.cos v * Real.sin v)
      (u ^ 2 * (a ^ 2 * Real.sin v ^ 2 + b ^ 2 * Real.cos v ^ 2)) := by
  exact profile_metric a b (σ := -1) (H := 2 * u) (hasDerivAt_id u)
    (by simpa using! (hasDerivAt_id u).pow 2)
    (by simpa using Real.hasDerivAt_cos v) (Real.hasDerivAt_sin v) (by norm_num)

theorem hyperbolic_paraboloid_metric (a b u v : ℝ) :
    ChartMetric (profile a b id (fun s => s ^ 2) Real.cosh Real.sinh) u v
      (1 ^ 2 * (a ^ 2 * Real.cosh v ^ 2 + b ^ 2 * Real.sinh v ^ 2) + (2 * u) ^ 2)
      ((1 * a ^ 2 + b ^ 2) * u * 1 * Real.cosh v * Real.sinh v)
      (u ^ 2 * (a ^ 2 * Real.sinh v ^ 2 + b ^ 2 * Real.cosh v ^ 2)) := by
  exact profile_metric a b (σ := 1) (H := 2 * u) (hasDerivAt_id u)
    (by simpa using! (hasDerivAt_id u).pow 2)
    (by simpa using Real.hasDerivAt_cosh v) (Real.hasDerivAt_sinh v) (by norm_num)

theorem hyperboloid_metric (a b c u v : ℝ) :
    ChartMetric (profile a b Real.sinh (fun s => c * Real.cosh s) Real.cos Real.sin) u v
      (Real.cosh u ^ 2 * (a ^ 2 * Real.cos v ^ 2 + b ^ 2 * Real.sin v ^ 2) +
        (c * Real.sinh u) ^ 2)
      ((-1 * a ^ 2 + b ^ 2) * Real.sinh u * Real.cosh u * Real.cos v * Real.sin v)
      (Real.sinh u ^ 2 * (a ^ 2 * Real.sin v ^ 2 + b ^ 2 * Real.cos v ^ 2)) := by
  exact profile_metric a b (σ := -1) (Real.hasDerivAt_sinh u)
    ((Real.hasDerivAt_cosh u).const_mul c)
    (by simpa using Real.hasDerivAt_cos v) (Real.hasDerivAt_sin v) (by norm_num)

/-!
Exercise. Compute the plane metric in coordinates of positive radius ρ and
angle θ with height zero. What does the expression give at ρ = 0?

Hint. Use the identity for the radial function, both horizontal scales equal
to one and the circular angular pair.

Solution. The height derivative is zero and the radial derivative is one, so E
= cos² θ + sin² θ = 1. The factor −1 + 1 in F makes it vanish. The same
trigonometric sum gives G = ρ². The metric is dρ² + ρ² dθ². At ρ = 0 the
angular coefficient vanishes, as one expects when every angle specifies the
origin.
-/

theorem polar_metric (ρ θ : ℝ) :
    ChartMetric (profile 1 1 id (fun _ => 0) Real.cos Real.sin) ρ θ 1 0 (ρ ^ 2) := by
  simpa [show Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 by linarith [Real.sin_sq_add_cos_sq θ],
    Real.sin_sq_add_cos_sq] using
    profile_metric 1 1 (σ := -1) (C := Real.cos) (S := Real.sin)
      (hasDerivAt_id ρ) (hasDerivAt_const ρ (0 : ℝ))
      (by simpa using Real.hasDerivAt_cos θ) (Real.hasDerivAt_sin θ) (by norm_num)

/-!
Scope. These are pointwise coefficient formulas. They define a surface metric
where the differential has rank two. The saddle parametrization has height u²
and therefore misses the region of negative height. For positive c the
hyperboloid parametrization reaches only the upper sheet. Neither formula is a
global chart for the entire named surface.
-/

/-!
## 11. Two measurements of curvature

The metric measures the size of a tangent displacement. To measure bending, we
also need the part of its change pointing out of the tangent plane. Consider a
regular twice continuously differentiable patch with a differentiable unit
normal N.

Definition. Write I for the first form matrix with rows (E,F), (F,G). Pair N
with the second derivatives of the parametrization in the order uu, uv, vv to
obtain e,f,g. The second fundamental form II has rows (e,f), (f,g). The shape
matrix S in the coordinate basis satisfies I S = II.

To see the matrix order, let U,V be the two coordinate vectors.
Differentiating N · U = 0 in the u direction gives U · (−Nᵤ) = e.
Differentiating N · V = 0 in the same direction gives V · (−Nᵤ) = f. The two
pairings form the first column of II. Pairing the coordinate expansion of −Nᵤ
with U and V gives the first column of I S. The other column follows by
differentiating in v and using equality of mixed partials.

Theorem. Put D = EG − F². When D is nonzero, the matrix obtained by
multiplying the inverse of I by II solves the shape equation. Its determinant
K is (eg − f²)/D, and half its trace H is (Ge − 2Ff + Eg)/(2D). In a principal
basis these are exactly the product and arithmetic mean of Chapter 3.

Proof. The inverse of I has diagonal entries G/D and E/D, with both
off-diagonal entries −F/D. Multiplication by II gives the first column ((Ge −
Ff)/D,(Ef − Fe)/D) and the second ((Gf − Fg)/D,(Eg − Ff)/D). Multiplying these
columns by I returns (e,f) and (f,g). For instance, the top entry of the first
column becomes (EGe − EFf + FEf − F²e)/D = e.

Taking determinants in I S = II gives D det S = eg − f². Divide by D. Adding
the two diagonal entries of S and halving gives the claimed H.
-/

noncomputable def shapeMatrix (E F G e f g : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(G * e - F * f) / (E * G - F ^ 2), (G * f - F * g) / (E * G - F ^ 2);
     (E * f - F * e) / (E * G - F ^ 2), (E * g - F * f) / (E * G - F ^ 2)]

noncomputable def gaussian (E F G e f g : ℝ) : ℝ :=
  (e * g - f ^ 2) / (E * G - F ^ 2)

noncomputable def mean (E F G e f g : ℝ) : ℝ :=
  (G * e - 2 * F * f + E * g) / (2 * (E * G - F ^ 2))

theorem metric_mul_shape (E F G e f g : ℝ) (h : E * G - F ^ 2 ≠ 0) :
    !![E, F; F, G] * shapeMatrix E F G e f g = !![e, f; f, g] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, shapeMatrix] <;>
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff h] <;> ring

theorem shape_determinant (E F G e f g : ℝ) (h : E * G - F ^ 2 ≠ 0) :
    (shapeMatrix E F G e f g).det = gaussian E F G e f g := by
  have hm := congrArg Matrix.det (metric_mul_shape E F G e f g h)
  rw [Matrix.det_mul, Matrix.det_fin_two_of, Matrix.det_fin_two_of, ← pow_two, ← pow_two] at hm
  rw [gaussian, eq_div_iff h, mul_comm]
  exact hm

theorem shape_trace (E F G e f g : ℝ) :
    (shapeMatrix E F G e f g).trace / 2 = mean E F G e f g := by
  simp only [shapeMatrix, mean, Matrix.trace_fin_two_of, ← add_div, div_div]
  rw [mul_comm (E * G - F ^ 2) (2 : ℝ)]
  congr 1
  ring

/-!
Exercise. How do K and H change when the normal is reversed? Simplify H in
orthogonal coordinates of equal scale E = G = λ, F = 0.

Hint. Check separately which coefficients of each fundamental form use the
normal.

Solution. The first form is unchanged. The three entries e,f,g in the second
form reverse sign together. The numerator eg − f² keeps its value, so K is
unchanged. The numerator of H is linear in e,f,g and reverses sign, giving −H.
In the equal-scale case that numerator is λ(e + g) and the denominator is 2λ².
Since a regular metric has λ > 0, cancellation gives H = (e + g)/(2λ).

The formal identity for equal scales also checks λ = 0 using Lean's convention
that division by zero returns zero. A degenerate metric has no geometric
curvature assigned by this computation.
-/

theorem gaussian_orientation_reversal (E F G e f g : ℝ) :
    gaussian E F G (-e) (-f) (-g) = gaussian E F G e f g := by
  unfold gaussian
  ring

theorem mean_orientation_reversal (E F G e f g : ℝ) :
    mean E F G (-e) (-f) (-g) = -mean E F G e f g := by
  unfold mean
  ring

theorem isothermal_mean (l e f g : ℝ) :
    mean l 0 l e f g = (e + g) / (2 * l) := by
  by_cases h : l = 0
  · simp [h, mean]
  · unfold mean
    field_simp
    ring

/-!
Exercise. At the origin of the graph z = axy, compute both curvatures.

Hint. Evaluate the slopes before attempting to normalize the graph normal.

Solution. Differentiating in x gives ay and differentiating in y gives ax.
Both vanish at the origin. Thus the two coordinate vectors there are
horizontal unit vectors meeting at a right angle, and we take the upward
vertical normal.

Differentiating ay in x or ax in y gives zero. Differentiating ay in y gives
a. Hence I is the identity and II has zero diagonal with off-diagonal entries
a. The curvature formulas give K = −a² and H = 0.
-/

theorem saddle_slopes (a x y : ℝ) :
    HasDerivAt (fun s => a * s * y) (a * y) x ∧
    HasDerivAt (fun s => a * x * s) (a * x) y ∧
    HasDerivAt (fun t => a * t) a y := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using! ((hasDerivAt_id x).const_mul a).mul_const y
  · simpa using! (hasDerivAt_id y).const_mul (a * x)
  · simpa using! (hasDerivAt_id y).const_mul a

theorem saddle_origin_curvatures (a : ℝ) :
    gaussian 1 0 1 0 a 0 = -a ^ 2 ∧ mean 1 0 1 0 a 0 = 0 := by
  norm_num [gaussian, mean]

/-!
Workshop. Average the normal curvature over a half turn beginning at any angle
α from a principal direction. Show that the average is H. Then find two
perpendicular asymptotic directions whenever H = 0. An asymptotic direction is
a nonzero direction of zero normal curvature.

Hint. Integrate the two squared trigonometric factors separately. In the
second part use directions with equal squared coordinates.

Solution. The average is the integral of B(θ + α) from 0 to π divided by π.
Translate to the interval from α to α + π. Antiderivatives of cos² θ and sin²
θ are (θ + sin θ cos θ)/2 and (θ − sin θ cos θ)/2, respectively. Their product
terms cancel between the endpoints because both sine and cosine reverse sign.
Each square therefore integrates to π/2. With weights k₁ and k₂ the average
becomes (k₁ + k₂)/2 = H.

When H = 0, both (1,1) and (1,−1) give second-form value k₁ + k₂ = 0 in the
principal orthonormal basis. They are nonzero and their dot product is 1 − 1
= 0. Dividing by their lengths preserves the zero second-form values and gives
perpendicular unit directions.
-/

theorem mean_angular_average_shifted (k₁ k₂ α : ℝ) :
    (∫ θ in (0 : ℝ)..Real.pi, bending k₁ k₂ (θ + α)) / Real.pi =
      (k₁ + k₂) / 2 := by
  rw [intervalIntegral.integral_comp_add_right]
  unfold bending
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_sq, integral_sin_sq]
  · simp only [zero_add, add_comm Real.pi α, Real.cos_add_pi, Real.sin_add_pi, neg_mul,
      mul_neg, neg_neg]
    field_simp [Real.pi_ne_zero]
    ring
  · exact (by fun_prop : Continuous (fun θ => k₁ * Real.cos θ ^ 2)).intervalIntegrable _ _
  · exact (by fun_prop : Continuous (fun θ => k₂ * Real.sin θ ^ 2)).intervalIntegrable _ _

theorem minimal_asymptotic_directions (k₁ k₂ : ℝ) (h : k₁ + k₂ = 0) :
    k₁ * (1 : ℝ) ^ 2 + k₂ * (1 : ℝ) ^ 2 = 0 ∧
    k₁ * (1 : ℝ) ^ 2 + k₂ * (-1 : ℝ) ^ 2 = 0 ∧
    (![1, 1] : Fin 2 → ℝ) ⬝ᵥ ![1, -1] = 0 := by
  constructor
  · simpa using! h
  · constructor
    · simpa using! h
    · norm_num [dotProduct, Fin.sum_univ_two]

/-!
Scope. We compute with supplied first and second form data and, for the
angular formulas, a principal orthonormal basis. The algebraic identities do
not assert that every array of coefficients comes from a surface.
-/

/-!
## 12. The plane in moving coordinates

Even on a flat sheet, the radial and angular directions turn as we move. How
do we distinguish this change of coordinates from curvature? Chapter 11 used
the normal parts of second derivatives. This chapter keeps the tangential
parts.

Definition. In a regular twice continuously differentiable patch let U,V
denote the coordinate vectors. For each of uu, uv and vv, the two coefficients
x,y of the tangential component xU + yV of the corresponding second derivative
are called its Christoffel symbols. Pairing the second derivative with U,V
gives numbers p,q. Its normal component drops out of both pairings.

Lemma. If D = EG − F² is nonzero, the system Ex + Fy = p and Fx + Gy = q has
one solution, given by x = (Gp − Fq)/D and y = (Eq − Fp)/D.

Proof. Multiply the first equation by G and subtract F times the second to get
Dx = Gp − Fq. Multiplying the second equation by E and subtracting F times the
first gives Dy = Eq − Fp. Thus any solution must be the one displayed.
Substitution gives numerators Dp and Dq in the two equations, proving
existence as well.

To find the right sides, differentiate E = U · U and G = V · V. For uu the
first pairing is Eᵤ/2, and for vv the second is Gᵥ/2. Since Uᵥ = Vᵤ, the mixed
derivative has pairings Eᵥ/2 and Gᵤ/2. Finally F = U · V gives Fᵤ = Uᵤ · V + U
· Vᵤ and Fᵥ = Uᵥ · V + U · Vᵥ. Hence the missing uu pairing is Fᵤ − Eᵥ/2 and
the missing vv pairing is Fᵥ − Gᵤ/2. These are the data in the three
definitions below.
-/

noncomputable def christoffelPair (E F G p q : ℝ) : ℝ × ℝ :=
  ((G * p - F * q) / (E * G - F ^ 2), (E * q - F * p) / (E * G - F ^ 2))

noncomputable def christoffel11 (E F G Eu Ev Fu : ℝ) :=
  christoffelPair E F G (Eu / 2) (Fu - Ev / 2)

noncomputable def christoffel12 (E F G Ev Gu : ℝ) :=
  christoffelPair E F G (Ev / 2) (Gu / 2)

noncomputable def christoffel22 (E F G Gu Fv Gv : ℝ) :=
  christoffelPair E F G (Fv - Gu / 2) (Gv / 2)

theorem christoffel_metric_system (E F G p q : ℝ) (h : E * G - F ^ 2 ≠ 0) :
    let c := christoffelPair E F G p q
    E * c.1 + F * c.2 = p ∧ F * c.1 + G * c.2 = q := by
  dsimp [christoffelPair]
  constructor <;> rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff h] <;> ring

theorem christoffel_unique (E F G p q x y : ℝ) (h : E * G - F ^ 2 ≠ 0)
    (hx : E * x + F * y = p) (hy : F * x + G * y = q) :
    christoffelPair E F G p q = (x, y) := by
  apply Prod.ext
  · change (G * p - F * q) / (E * G - F ^ 2) = x
    apply (div_eq_iff h).mpr
    rw [← hx, ← hy]
    ring
  · change (E * q - F * p) / (E * G - F ^ 2) = y
    apply (div_eq_iff h).mpr
    rw [← hx, ← hy]
    ring

/-!
Example. Suppose E = G = λ and F = 0 throughout a region, with λ nonzero. The
three pairs for uu, uv and vv have numerators (λᵤ,−λᵥ), (λᵥ,λᵤ) and (−λᵤ,λᵥ),
each divided by 2λ.

Proof. The derivatives of F are zero. Substituting E = G = λ into the
preceding pairings gives half of each stated numerator. The system reduces to
λx = p and λy = q. Dividing by λ gives all three formulas. Equality of the
metric coefficients throughout the region is what allows us to equate their
derivatives.
-/

theorem isothermal_christoffel (l lu lv : ℝ) (hl : l ≠ 0) :
    christoffel11 l 0 l lu lv 0 = (lu / (2 * l), -lv / (2 * l)) ∧
    christoffel12 l 0 l lv lu = (lv / (2 * l), lu / (2 * l)) ∧
    christoffel22 l 0 l lu 0 lv = (-lu / (2 * l), lv / (2 * l)) := by
  simp [christoffel11, christoffel12, christoffel22, christoffelPair]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> field_simp <;> ring

/-!
Workshop. Compute the Christoffel symbols and the intrinsic curvature of the
plane in Cartesian and polar coordinates.

Hint. Chapter 10 gives the polar metric. Track both the derivative of a symbol
and the change of the basis vector it multiplies.

Solution. The Cartesian metric has E = G = 1 and F = 0. All its derivatives
vanish. Each system has right side (0,0), so all three pairs vanish. In polar
coordinates use u = r > 0 and v equal to the angle. Only G = r² varies, with
Gᵤ = 2r. The three right sides become (0,0), (0,r), (−r,0). Dividing their
second components by r² gives (0,0), (0,1/r), (−r,0).
-/

theorem cartesian_christoffel : christoffelPair 1 0 1 0 0 = (0, 0) := by
  norm_num [christoffelPair]

theorem polar_christoffel (r : ℝ) (hr : r ≠ 0) :
    christoffelPair 1 0 (r ^ 2) 0 0 = (0, 0) ∧
    christoffelPair 1 0 (r ^ 2) 0 r = (0, 1 / r) ∧
    christoffelPair 1 0 (r ^ 2) (-r) 0 = (-r, 0) := by
  refine ⟨by simp [christoffelPair], ?_, ?_⟩
  · apply christoffel_unique _ _ _ _ _ _ _ (by simpa using! pow_ne_zero 2 hr)
    · ring
    · field_simp; ring
  · apply christoffel_unique _ _ _ _ _ _ _ (by simpa using! pow_ne_zero 2 hr)
    · ring
    · ring

/-!
To finish the workshop, use a metric du² + r(u)²dv² with r nonzero. Write Dᵤ
and Dᵥ for tangential differentiation in the two coordinate directions. As in
the polar calculation, now with Gᵤ = 2rr′, we get DᵤU = 0, DᵤV = DᵥU = (r′/r)V
and DᵥV = −rr′U.

Take the U component of Dᵤ(DᵥV) − Dᵥ(DᵤV) and divide by the squared area r².
This is the coordinate expression for sectional curvature in this metric, with
our sign convention. In the first term, differentiating −rr′ gives −(r′² +
rr″), and DᵤU contributes zero. In the second term r′/r is independent of v,
so the component is (−rr′)(r′/r).

Theorem. For any supplied values of r, r′ and r″ with r nonzero, this scalar
expression simplifies to −r″/r.

Proof. The second term is −r′². Subtracting it leaves −rr″, and division by r²
gives −r″/r. The Cartesian scale r = 1 and polar scale r(u) = u both have zero
second derivative. Both coordinate systems therefore give zero curvature,
despite their different symbols.

Example. The metric of Chapter 9 has r(u) = sin u. Its derivatives are cos u
and −sin u. Where sin u is nonzero the same formula gives curvature one.
-/

noncomputable def warpedCurvature (r dr ddr : ℝ) : ℝ :=
  (-(dr ^ 2 + r * ddr) - (-r * dr) * (dr / r)) / r ^ 2

theorem warped_curvature_formula (r dr ddr : ℝ) (hr : r ≠ 0) :
    warpedCurvature r dr ddr = -ddr / r := by
  unfold warpedCurvature
  field_simp
  ring

theorem cartesian_plane_flat : warpedCurvature 1 0 0 = 0 := by
  norm_num [warpedCurvature]

theorem polar_plane_flat (r : ℝ) (hr : r ≠ 0) :
    warpedCurvature r 1 0 = 0 := by simp [warped_curvature_formula r 1 0 hr]

theorem sphere_warped_curvature (u : ℝ) (hu : Real.sin u ≠ 0) :
    warpedCurvature (Real.sin u) (Real.cos u) (-Real.sin u) = 1 := by
  rw [warped_curvature_formula _ _ _ hu, neg_neg, div_self hu]

/-!
Exercise. In geodesic polar coordinates the metric is dρ² + G dθ². Derive the
two scalar equations for a geodesic where G > 0. Allow G to depend on both
coordinates.

Hint. Differentiate ρ′U + θ′V along the curve. Why does the mixed pair occur
twice?

Solution. Denote the two partial derivatives of G by Gρ and Gθ. The three
pairs from the metric system are (0,0), (0,Gρ/(2G)) and (−Gρ/2,Gθ/(2G)).
Differentiating the velocity gives (ρ″,θ″) plus these pairs weighted by ρ′²,
2ρ′θ′ and θ′². The mixed contributions come once from changing U and once from
changing V.

For a geodesic this tangential acceleration vanishes. Equating the first
component to zero yields ρ″ − Gρ θ′²/2 = 0. Equating the second gives θ″ +
(Gρ/G)ρ′θ′ + Gθ θ′²/(2G) = 0. Substitution of the same symbol values also
recovers the original coordinate equations from the scalar pair.
-/

theorem polar_geodesic_equations (G Gr Gθ r' θ' r'' θ'' : ℝ) (hG : G ≠ 0) :
    (r'' + (christoffelPair 1 0 G (-Gr / 2) (Gθ / 2)).1 * θ' ^ 2 = 0 ∧
      θ'' + 2 * (christoffelPair 1 0 G 0 (Gr / 2)).2 * r' * θ' +
        (christoffelPair 1 0 G (-Gr / 2) (Gθ / 2)).2 * θ' ^ 2 = 0) ↔
    (r'' - Gr / 2 * θ' ^ 2 = 0 ∧ θ'' + Gr / G * r' * θ' + Gθ / (2 * G) * θ' ^ 2 = 0) := by
  have h₁ : christoffelPair 1 0 G (-Gr / 2) (Gθ / 2) =
      (-Gr / 2, Gθ / (2 * G)) := by
    apply christoffel_unique _ _ _ _ _ _ _ (by simpa using! hG)
    · ring
    · field_simp; ring
  have h₂ : christoffelPair 1 0 G 0 (Gr / 2) = (0, Gr / (2 * G)) := by
    apply christoffel_unique _ _ _ _ _ _ _ (by simpa using! hG)
    · ring
    · field_simp; ring
  rw [h₁, h₂]
  simp only [neg_div]
  have h₃ : 2 * (Gr / (2 * G)) = Gr / G := by ring
  simp only [sub_eq_add_neg, neg_mul]
  rw [h₃]

/-!
Scope. The formal results solve the metric systems and simplify the stated
pointwise curvature and geodesic expressions. The geometric derivation
supplies their inputs. At the polar origin the metric matrix is singular and
one must change coordinates.
-/

/-!
## 13. Turning every kernel vector into a velocity

In Chapter 8 we proved that a velocity on a level set must be annihilated by
the derivative. The squared-height example showed how this test can admit too
many vectors. Here we give a sufficient condition under which it is exact.

Definition. Let f take real values on a complete real normed space X. A strict
derivative L at p is a continuous linear map such that |f(x) − f(y) − L(x −
y)| / ‖x − y‖ tends to zero as distinct x and y both approach p. Assume L is
onto the real line. Write K for its kernel, the space of vectors w with Lw
= 0.

Theorem. Near p, the level f(x) = f(p) has a parametrization Φ by vectors in
K. It sends zero to p and its derivative at zero is the inclusion of K in X.
For every sufficiently small k in K we have f(Φ(k)) = f(p). Conversely every
sufficiently close point x on the level is recovered by applying Φ to its
kernel coordinate.

Proof. Use the implicit function theorem in its local coordinate form. Strict
differentiability, completeness and surjectivity give local coordinates x ↦
(f(x),P(x − p)), where P is a continuous linear projection onto K. Such a
projection is available because we may choose e with Le = 1 and use w ↦ w −
(Lw)e. Write Ψ for the local inverse. Define Φ(k) = Ψ(f(p),k). The coordinates
of p are (f(p),0), so Φ(0) = p.

The first component of the coordinate map applied to Φ(k) is f(p) for small k.
Conversely a nearby point x of the level has coordinates (f(p),k), where k is
its second coordinate, so applying Ψ returns x. Finally, the derivative of the
coordinate map on a vector w in K sends it to (0,w). Its inverse derivative
sends (0,w) back to w. This gives the asserted derivative of Φ.
-/

section LevelCharts

open Filter
open scoped Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem level_chart_preserves_value [CompleteSpace X]
    {f : X → ℝ} {L : X →L[ℝ] ℝ} {p : X}
    (hf : HasStrictFDerivAt f L p) (hr : L.toLinearMap.range = ⊤) :
    ∀ᶠ k : L.toLinearMap.ker in 𝓝 0,
      f (hf.implicitFunction f L hr (f p) k) = f p := by
  have h : Tendsto (fun k : L.toLinearMap.ker => (f p, k)) (𝓝 0) (𝓝 (f p, 0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact h.eventually (hf.map_implicitFunction_eq hr)

theorem level_chart_recovers_nearby_points [CompleteSpace X]
    {f : X → ℝ} {L : X →L[ℝ] ℝ} {p : X}
    (hf : HasStrictFDerivAt f L p) (hr : L.toLinearMap.range = ⊤) :
    ∀ᶠ x in 𝓝 p, f x = f p →
      hf.implicitFunction f L hr (f p) (hf.implicitToOpenPartialHomeomorph f L hr x).2 = x := by
  filter_upwards [hf.eq_implicitFunction hr] with x hx he
  rwa [he] at hx

/-!
Exercise. Characterize every possible velocity at p of a curve lying locally
in this level. Express the resulting affine tangent plane in three dimensions.

Hint. The straight line p + tw need not itself stay on the level. Which
straight line can you draw in the parameter space K?

Solution. Suppose γ(0) = p, γ′(0) = w and f(γ(t)) = f(p) for all sufficiently
small t. The composition is constant near zero, so its derivative there is
zero. Strict differentiability implies ordinary differentiability at p. The
chain rule now gives Lw = 0.

Conversely, if Lw = 0, the line t ↦ tw is a curve in K. It passes through zero
with derivative w and stays in the parameter neighborhood for small t by
continuity. Set γ(t) = Φ(tw). Then γ(0) = p and f(γ(t)) = f(p) near zero. The
derivative of Φ acts by inclusion, so γ′(0) = w.

The possible velocities thus form K. Translating by p gives the affine tangent
plane L(q − p) = 0. In three coordinates this means that the sum of the three
coordinate differences weighted by the corresponding partial derivatives is
zero.
-/

theorem regular_level_velocities [CompleteSpace X] {f : X → ℝ} {L : X →L[ℝ] ℝ} {p w : X}
    (hf : HasStrictFDerivAt f L p) (hr : L.toLinearMap.range = ⊤) :
    (∃ γ : ℝ → X, γ 0 = p ∧ HasDerivAt γ w 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), f (γ t) = f p) ↔ L w = 0 := by
  constructor
  · rintro ⟨γ, h0, hγ, he⟩
    have hc : f ∘ γ =ᶠ[𝓝 (0 : ℝ)] (fun _ => f p) := he
    have hd := (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ h0.symm).deriv
    rw [hc.deriv_eq, deriv_const] at hd
    exact hd.symm
  · intro hw
    let v : L.toLinearMap.ker := ⟨w, hw⟩
    let line : ℝ → L.toLinearMap.ker := fun t => t • v
    have h0 : line 0 = 0 := zero_smul ℝ v
    have hl : HasDerivAt line v 0 := by
      simpa using! (hasDerivAt_id (0 : ℝ)).smul_const v
    refine ⟨hf.implicitFunction f L hr (f p) ∘ line, ?_, ?_, ?_⟩
    · rw [Function.comp_apply, h0, hf.implicitFunction_apply_image hr]
    · exact (hf.to_implicitFunction hr).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl h0.symm
    · have ht : Tendsto line (𝓝 0) (𝓝 0) := by
        simpa only [h0] using hl.continuousAt.tendsto
      exact ht.eventually (level_chart_preserves_value hf hr)



/-!
Workshop. Determine the tangent planes of the hyperboloid x² + y² − z² = 1 at
points of height zero. Prove that each is parallel to the vertical axis.

Hint. Differentiate the three coordinate squares before setting the height
equal to zero. Check surjectivity before using the level theorem.

Solution. At p = (a,b,0) we have a² + b² = 1. Each coordinate projection is
linear, and the strict derivative of squaring at a number multiplies by twice
that number. Thus the strict derivative at p sends (h,k,l) to 2ah + 2bk. The
vector (a/2,b/2,0) maps to one. Multiplying this vector by any real number
gives a preimage of that number, proving surjectivity.

For q = (x,y,z), the displacement q − p is therefore a possible velocity
exactly when 2a(x − a) + 2b(y − b) = 0. Dividing by two and using a² + b² = 1
gives ax + by = 1. The height is unrestricted. In particular (0,0,1) lies in
the kernel and the plane is parallel to the vertical axis.
-/

theorem waist_plane (a b x y : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    (2 * a * (x - a) + 2 * b * (y - b) = 0 ↔ a * x + b * y = 1) ∧
    2 * a * (a / 2) + 2 * b * (b / 2) = 1 ∧
    2 * a * 0 + 2 * b * 0 = 0 := by
  exact ⟨by constructor <;> intro he <;> nlinarith, by nlinarith, by ring⟩

noncomputable def waistFunctional (a b : ℝ) : Triple →L[ℝ] ℝ :=
  (2 * a) • (ContinuousLinearMap.proj 0 : Triple →L[ℝ] ℝ) +
    (2 * b) • (ContinuousLinearMap.proj 1 : Triple →L[ℝ] ℝ)

def waistQuadratic (q : Triple) : ℝ := q 0 ^ 2 + q 1 ^ 2 - q 2 ^ 2

theorem waist_strict_derivative (a b : ℝ) :
    HasStrictFDerivAt waistQuadratic (waistFunctional a b) ![a,b,0] := by
  let p : Triple := ![a,b,0]
  have h (i : Fin 3) := (hasStrictFDerivAt_apply (𝕜 := ℝ) i p).pow 2
  simpa [p, waistFunctional, two_smul, two_mul] using! ((h 0).add (h 1)).sub (h 2)

theorem waist_tangent (a b : ℝ) (q : Triple) (h : a ^ 2 + b ^ 2 = 1) :
    (∃ γ : ℝ → Triple, γ 0 = ![a,b,0] ∧ HasDerivAt γ (q - ![a,b,0]) 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), waistQuadratic (γ t) = 1) ↔ a * q 0 + b * q 1 = 1 := by
  have hr : (waistFunctional a b).toLinearMap.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro t
    refine ⟨![t * (a / 2), t * (b / 2), 0], ?_⟩
    change waistFunctional a b ![t * (a / 2), t * (b / 2), 0] = t
    simp [waistFunctional]
    linear_combination t * h
  have he := regular_level_velocities (w := q - ![a,b,0]) (waist_strict_derivative a b) hr
  have hp : waistQuadratic ![a,b,0] = 1 := by simp [waistQuadratic, h]
  rw [hp] at he
  rw [he]
  exact (waist_plane a b (q 0) (q 1) h).1

end LevelCharts

/-!
Scope. Strict differentiability and surjectivity are assumed at the base point
itself. The curve in the velocity theorem only has to stay on the level near
time zero. The hyperboloid calculation verifies both hypotheses at every point
of the waist.
-/

/-!
## 14. Distance as a parameter

A timing error can double the recorded speed of a runner without
changing the track. Can we recover the same description of the track
from either clock? Chapter 6 defined signed length. Fix a starting
time a and write S(t) for the integral of speed from a to t. The
new label s = S(t) records how far the runner has gone, including
any repeated laps. Our first task is to recover t from s.

Lemma. If velocity is continuous then the signed length from a to b
plus the signed length from b to c equals that from a to c. No
ordering of these three parameters is required.

Proof. Speed is continuous as the norm of velocity, so it is integrable
on both compact intervals. Add the integrals at their common endpoint.
Oppositely traversed pieces cancel by the sign convention.
-/

section DistanceClock

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {γ : ℝ → E}

theorem length_join (hc : Continuous (deriv γ)) (a b c : ℝ) :
    arcLength γ a b + arcLength γ b c = arcLength γ a c :=
  intervalIntegral.integral_add_adjacent_intervals
    (hc.norm.intervalIntegrable a b) (hc.norm.intervalIntegrable b c)

/-!
Theorem. Assume that velocity is continuous and never vanishes. For
each a the function S is strictly increasing. Its inverse τ on the
range of S satisfies τ(S(t)) = t for every t.

Proof. By Chapter 6 the derivative of S at each t is the speed there.
The norm of a nonzero vector is positive. For b below c the
mean value theorem gives S(c) − S(b) as c − b times a positive speed.
Strict increase implies injectivity. Thus t is the unique preimage
of S(t), which proves the inverse identity.
-/

theorem length_clock_strict (hc : Continuous (deriv γ))
    (hr : ∀ t, deriv γ t ≠ 0) (a : ℝ) : StrictMono (arcLength γ a) := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(hasDerivAt_arcLength hc a t).deriv]
  exact norm_pos_iff.mpr (hr t)

noncomputable def timeAtDistance (γ : ℝ → E) (a : ℝ) : ℝ → ℝ :=
  Function.invFun (arcLength γ a)

theorem time_at_length (hc : Continuous (deriv γ))
    (hr : ∀ t, deriv γ t ≠ 0) (a t : ℝ) :
    timeAtDistance γ a (arcLength γ a t) = t :=
  Function.leftInverse_invFun (length_clock_strict hc hr a).injective t

/-!
Lemma. At s = S(t) the derivative of τ equals the reciprocal of the
speed at t.

Proof. The fundamental theorem of calculus here gives a strict
derivative. Indeed, the slope of S between any two distinct parameters
approaching t is an average speed between them. Continuity forces that
average to approach the speed at t. This number is nonzero. Apply
the inverse function theorem to S at t. The local inverse agrees
with τ near S(t) by the inverse identity, so its derivative is also
the derivative of τ.
-/

theorem time_at_length_derivative (hc : Continuous (deriv γ))
    (hr : ∀ t, deriv γ t ≠ 0) (a t : ℝ) :
    HasDerivAt (timeAtDistance γ a) ‖deriv γ t‖⁻¹ (arcLength γ a t) := by
  have hd : HasStrictDerivAt (arcLength γ a) ‖deriv γ t‖ t :=
    hc.norm.integral_hasStrictDerivAt a t
  have hn := norm_ne_zero_iff.mpr (hr t)
  exact (hd.to_local_left_inverse hn
    (Filter.Eventually.of_forall (time_at_length hc hr a))).hasDerivAt

/-!
Theorem. Let γ be differentiable, with continuous nonzero velocity.
At every attained distance s = S(t), the curve β = γ ∘ τ passes
through γ(t). Its velocity is γ′(t) divided by the speed at t,
and its speed is one.

Proof. Substitute τ(S(t)) = t for the position. The chain rule
multiplies the velocity of γ at t by the derivative of τ just
computed. In the norm this positive scalar factors out. Multiplying
the reciprocal speed by the speed gives one.
-/

theorem unit_distance_parameter (hγ : Differentiable ℝ γ)
    (hc : Continuous (deriv γ)) (hr : ∀ t, deriv γ t ≠ 0) (a t : ℝ) :
    (γ ∘ timeAtDistance γ a) (arcLength γ a t) = γ t ∧
    HasDerivAt (γ ∘ timeAtDistance γ a) (‖deriv γ t‖⁻¹ • deriv γ t)
      (arcLength γ a t) ∧
    ‖deriv (γ ∘ timeAtDistance γ a) (arcLength γ a t)‖ = 1 := by
  have h := time_at_length hc hr a t
  have hd := (hγ t).hasDerivAt.scomp_of_eq _ (time_at_length_derivative hc hr a t) h.symm
  refine ⟨congrArg γ h, hd, ?_⟩
  rw [hd.deriv, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hr t))

/-!
Example. A point moving on a line at constant velocity v has signed
length (b − a)‖v‖. This formula even allows a stationary point.

Proof. Differentiate the vector function t ↦ tv to obtain v. Its
speed is constant, so the integral is the interval width times ‖v‖.
-/

theorem line_distance (v : E) (a b : ℝ) :
    arcLength (fun t : ℝ => t • v) a b = (b - a) * ‖v‖ := by
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => s • v) v t := by
    simpa using! (hasDerivAt_id t).smul_const v
  simp [arcLength, fun t => (hd t).deriv]

/-!
Exercise. A second observer uses a differentiable clock φ. Prove that
the speed of γ ∘ φ at u equals the speed of γ at φ(u) multiplied by
the absolute value of φ′(u). Deduce an exact test for the new velocity
to vanish, assuming γ differentiable at φ(u).

Hint. Retain the sign until after taking the norm.

Solution. The chain rule gives the scalar multiple φ′(u)γ′(φ(u)).
The norm of a scalar multiple is the absolute scalar times the norm.
A product of real numbers vanishes precisely when one factor does,
so either the new clock stops or the original velocity vanishes.
-/

theorem clock_speed {φ : ℝ → ℝ} {u : ℝ} (hγ : DifferentiableAt ℝ γ (φ u))
    (hφ : DifferentiableAt ℝ φ u) :
    ‖deriv (γ ∘ φ) u‖ = |deriv φ u| * ‖deriv γ (φ u)‖ ∧
    (deriv (γ ∘ φ) u = 0 ↔ deriv φ u = 0 ∨ deriv γ (φ u) = 0) := by
  have hd := (hγ.hasDerivAt.scomp u hφ.hasDerivAt).deriv
  rw [hd, norm_smul, Real.norm_eq_abs, smul_eq_zero]
  exact ⟨rfl, Iff.rfl⟩

/-!
Workshop. Suppose γ and φ are differentiable with continuous
derivatives. Show that any clock with nonnegative derivative preserves
signed length between corresponding times. Then run the clock backward
by setting φ(u) = −u. Determine the signed length between u and v.

Hint. Compare functions of the upper endpoint. Treat the backward
clock separately because its derivative is negative.

Solution. For a forward clock, differentiate S(φ(v)), now taking
a = φ(u). The chain rule gives φ′(v) times the old speed at φ(v).
Since φ′ is nonnegative, the exercise identifies this with the new
speed. Integrating a continuous derivative gives the endpoint
difference, whose initial term vanishes. For the backward clock
differentiate −S(−v), starting at −u. The two minus signs cancel,
so once again the derivative is the new speed. The result is the
negative of the old signed length from −u to −v.
-/

theorem forward_length {φ : ℝ → ℝ} (hγ : Differentiable ℝ γ)
    (hc : Continuous (deriv γ)) (hp : Differentiable ℝ φ)
    (hpc : Continuous (deriv φ)) (hf : ∀ t, 0 ≤ deriv φ t) (u v : ℝ) :
    arcLength (γ ∘ φ) u v = arcLength γ (φ u) (φ v) := by
  have hd (t : ℝ) : HasDerivAt (arcLength γ (φ u) ∘ φ)
      ‖deriv (γ ∘ φ) t‖ t := by
    rw [(clock_speed (hγ _) (hp t)).1, abs_of_nonneg (hf t), mul_comm]
    exact (hasDerivAt_arcLength hc (φ u) (φ t)).comp t (hp t).hasDerivAt
  have hi : Continuous (fun t => ‖deriv (γ ∘ φ) t‖) := by
    simp_rw [fun t => (clock_speed (hγ _) (hp t)).1]
    exact hpc.abs.mul (hc.norm.comp hp.continuous)
  simpa [arcLength] using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) (hi.intervalIntegrable u v)

theorem backward_length (hγ : Differentiable ℝ γ)
    (hc : Continuous (deriv γ)) (u v : ℝ) :
    arcLength (γ ∘ fun t => -t) u v = -arcLength γ (-u) (-v) := by
  have hn (t : ℝ) : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).neg
  have hs (t : ℝ) : ‖deriv (γ ∘ fun s => -s) t‖ = ‖deriv γ (-t)‖ := by
    rw [(clock_speed (hγ _) (hn t).differentiableAt).1, (hn t).deriv]
    simp
  have hd (t : ℝ) : HasDerivAt (fun s => -arcLength γ (-u) (-s))
      ‖deriv γ (-t)‖ t := by
    simpa using! ((hasDerivAt_arcLength hc (-u) (-t)).comp t (hn t)).neg
  have hi : Continuous (fun t => ‖deriv γ (-t)‖) := hc.norm.comp continuous_neg
  simpa [arcLength, hs] using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) (hi.intervalIntegrable u v)

end DistanceClock

/-!
Scope. The inverse clock is used only at distances in the image of S.
No assumption says that every real distance occurs. Strict increase
is needed for inversion. The forward length formula allows pauses.
-/

/-!
## 15. The turning of a plane curve

Imagine walking along an oriented path with the distance clock of
Chapter 14. Which way are you turning, and how quickly? Write x and y
for the coordinates of the path, and u = x′ and v = y′ for those
of its tangent T. We calculate in ordinary Euclidean coordinates, so
unit speed means u² + v² = 1. Rotate T through a positive right angle
to obtain its left normal N = (−v,u). This fixes the meaning of left
even when the path is straight.

Definition. The signed curvature k of a unit speed plane curve is
the determinant of T and T′ in that order. In coordinates it is
uv′ − vu′. A positive value means that the acceleration points left.

Lemma. At any unit vector (u,v), the left normal also has unit length,
is perpendicular to the vector, and forms a positively oriented pair
with it. If (a,b) is perpendicular to (u,v), its coordinates are
−kv and ku, where k = ub − va.

Proof. The squared length of N and the determinant of T and N are
both u² + v². Their dot product is −uv + vu. For the last claim
expand a(u² + v²). Replace au by −bv in the first term to obtain
−bvu + av² = −kv. Expanding b(u² + v²) and substituting bv = −au
gives bu² − auv = ku. This avoids dividing by either component of T.
-/

section PlaneTurning

noncomputable def signedTurn (u v : ℝ → ℝ) (s : ℝ) : ℝ :=
  u s * deriv v s - v s * deriv u s

theorem left_frame {u v : ℝ} (h : u ^ 2 + v ^ 2 = 1) :
    (-v) ^ 2 + u ^ 2 = 1 ∧ u * (-v) + v * u = 0 ∧ u * u - v * (-v) = 1 := by
  exact ⟨by nlinarith, by ring, by nlinarith⟩

theorem normal_resolution {u v a b : ℝ} (h : u ^ 2 + v ^ 2 = 1)
    (hp : u * a + v * b = 0) :
    a = -(u * b - v * a) * v ∧ b = (u * b - v * a) * u := by
  constructor
  · linear_combination u * hp - a * h
  · linear_combination v * hp - b * h

/-!
Theorem. If u and v are differentiable and u² + v² = 1 everywhere,
then T′ = kN and N′ = −kT. These are the plane Frenet equations.

Proof. Differentiate u² + v² = 1. The derivative of the left side
is twice uu′ + twice vv′, and the derivative of the right side is
zero. Thus (u′,v′) is perpendicular to T. The resolution lemma gives
u′ = −kv and v′ = ku. Differentiate the two entries of (−v,u)
and substitute these velocities to find (−ku,−kv).
-/

theorem plane_frenet {u v : ℝ → ℝ} (hu : Differentiable ℝ u)
    (hv : Differentiable ℝ v) (h : ∀ s, u s ^ 2 + v s ^ 2 = 1) (s : ℝ) :
    (deriv u s = -signedTurn u v s * v s ∧ deriv v s = signedTurn u v s * u s) ∧
    HasDerivAt (fun t => (-v t, u t))
      (-signedTurn u v s * u s, -signedTurn u v s * v s) s := by
  have hd := (((hu s).hasDerivAt.pow 2).add ((hv s).hasDerivAt.pow 2)).deriv
  have he : (fun t => u t ^ 2 + v t ^ 2) = fun _ => (1 : ℝ) := funext h
  change deriv (fun t => u t ^ 2 + v t ^ 2) s = _ at hd
  rw [he, deriv_const] at hd
  norm_num at hd
  have hp : u s * deriv u s + v s * deriv v s = 0 := by linarith
  have hf : deriv u s = -signedTurn u v s * v s ∧
      deriv v s = signedTurn u v s * u s := normal_resolution (h s) hp
  refine ⟨hf, ?_⟩
  have hn := (hv s).hasDerivAt.neg.prodMk (hu s).hasDerivAt
  rw [hf.2, hf.1, ← neg_mul] at hn
  exact hn

/-!
Corollary. The squared length of T′ is the square of signed curvature.

Proof. Squaring the two tangent equations gives k²v² and k²u².
Their sum is k² by the unit speed identity. Thus length alone loses
the sign that distinguishes left from right.
-/

theorem turn_magnitude {u v : ℝ → ℝ} (hu : Differentiable ℝ u)
    (hv : Differentiable ℝ v) (h : ∀ s, u s ^ 2 + v s ^ 2 = 1) (s : ℝ) :
    deriv u s ^ 2 + deriv v s ^ 2 = signedTurn u v s ^ 2 := by
  obtain ⟨⟨ha, hb⟩, _⟩ := plane_frenet hu hv h s
  rw [ha, hb]
  linear_combination (signedTurn u v s) ^ 2 * h s

/-!
Example. Traverse the unit circle counterclockwise by taking
x(s) = cos s and y(s) = sin s. Its signed curvature is one.

Proof. The tangent (−sin s,cos s) is a unit vector. Its derivative
is (−cos s,−sin s), pointing toward the center. The determinant
is sin² s + cos² s = 1, as expected for a left turn.
-/

theorem circle_turn (s : ℝ) :
    HasDerivAt (fun t => (Real.cos t, Real.sin t)) (-Real.sin s, Real.cos s) s ∧
    (-Real.sin s) ^ 2 + Real.cos s ^ 2 = 1 ∧
    signedTurn (fun t => -Real.sin t) Real.cos s = 1 := by
  refine ⟨(Real.hasDerivAt_cos s).prodMk (Real.hasDerivAt_sin s), ?_, ?_⟩
  · rw [neg_sq, Real.sin_sq_add_cos_sq]
  · unfold signedTurn
    have hsin : HasDerivAt (fun t => -Real.sin t) (-Real.cos s) s :=
      (Real.hasDerivAt_sin s).neg
    rw [(Real.hasDerivAt_cos s).deriv, hsin.deriv]
    nlinarith [Real.sin_sq_add_cos_sq s]

/-!
Exercise. Reverse the direction of travel by replacing s with −s.
Find the new tangent and the new signed curvature.

Hint. Differentiate the reversed position first. The chain rule
contributes a second minus sign when the new tangent is differentiated.

Solution. Each component x(−s) has derivative −x′(−s). Thus the new
tangent is −T(−s), and negating both entries preserves its squared
length. Its derivative is T′(−s) because the signs cancel. Exactly
one column of the determinant changes sign, so k becomes −k(−s).
-/

theorem reverse_coordinate {x : ℝ → ℝ} (hx : Differentiable ℝ x) (s : ℝ) :
    HasDerivAt (fun t => x (-t)) (-deriv x (-s)) s := by
  simpa using! (hx (-s)).hasDerivAt.comp s (hasDerivAt_id s).neg

theorem reverse_turn {u v : ℝ → ℝ} (hu : Differentiable ℝ u)
    (hv : Differentiable ℝ v) (h : ∀ s, u s ^ 2 + v s ^ 2 = 1) (s : ℝ) :
    (-u (-s)) ^ 2 + (-v (-s)) ^ 2 = 1 ∧
    signedTurn (fun t => -u (-t)) (fun t => -v (-t)) s = -signedTurn u v (-s) := by
  refine ⟨by simpa only [neg_sq] using h (-s), ?_⟩
  unfold signedTurn
  have hau : HasDerivAt (fun t => -u (-t)) (- -deriv u (-s)) s :=
    (reverse_coordinate hu s).neg
  have hav : HasDerivAt (fun t => -v (-t)) (- -deriv v (-s)) s :=
    (reverse_coordinate hv s).neg
  rw [hau.deriv, hav.deriv]
  ring


/-!
Exercise. Prove that a unit speed plane curve whose signed curvature
vanishes everywhere is a straight line. Find both coordinates in
terms of the initial position and tangent.

Hint. First decide what the tangent can do, then integrate the
position equations. A scalar function with zero derivative on the
real line is constant by the mean value theorem.

Solution. Both tangent derivatives vanish by the Frenet equations.
Thus u and v have constant values u(0) and v(0). Now x(s) − su(0)
has derivative zero, so it equals x(0). Apply the same argument to y.
The following scalar lemma packages both steps for one coordinate.
-/

theorem affine_coordinate {x u : ℝ → ℝ} (hx : ∀ t, HasDerivAt x (u t) t)
    (hu : Differentiable ℝ u) (hz : ∀ t, deriv u t = 0) (s : ℝ) :
    x s = x 0 + s * u 0 := by
  have hc (t : ℝ) := is_const_of_deriv_eq_zero hu hz t 0
  have hd (t : ℝ) : HasDerivAt (fun r => x r - r * u 0) 0 t := by
    simpa [hc t] using! (hx t).sub ((hasDerivAt_id t).mul_const (u 0))
  have he := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) s 0
  simp only [zero_mul, sub_zero] at he
  exact sub_eq_iff_eq_add.mp he

theorem zero_turn_line {x y u v : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (u t) t) (hy : ∀ t, HasDerivAt y (v t) t)
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (h : ∀ t, u t ^ 2 + v t ^ 2 = 1) (hk : ∀ t, signedTurn u v t = 0) (s : ℝ) :
    x s = x 0 + s * u 0 ∧ y s = y 0 + s * v 0 := by
  constructor
  · apply affine_coordinate hx hu _ s
    intro t
    rw [(plane_frenet hu hv h t).1.1, hk t, neg_zero, zero_mul]
  · apply affine_coordinate hy hv _ s
    intro t
    rw [(plane_frenet hu hv h t).1.2, hk t, zero_mul]

/-!
Workshop. A unit speed curve has constant signed curvature k distinct
from zero. Locate a fixed center and show that the curve lies on the
circle of radius 1 divided by the absolute value of k about that point.

Hint. The derivative of the left normal is −kT. Add a multiple of
that normal to the position so that their derivatives cancel.

Solution. The candidate center is (x − v/k, y + u/k). Its first
coordinate has derivative u − ku/k = 0, and the second has derivative
v − kv/k = 0. Both are constant on the real line. Take their values
at zero as A and B. Subtracting the center from the position gives
(v/k,−u/k). The squared distance to the center is therefore
(v² + u²)/k² = 1/k². The same calculation works for either sign of k.
A negative sign places the center to the right of the motion.
-/

theorem constant_turn_center {x y u v : ℝ → ℝ} {k : ℝ} (hn : k ≠ 0)
    (hx : ∀ t, HasDerivAt x (u t) t) (hy : ∀ t, HasDerivAt y (v t) t)
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (h : ∀ t, u t ^ 2 + v t ^ 2 = 1) (hk : ∀ t, signedTurn u v t = k) (s : ℝ) :
    x s - v s / k = x 0 - v 0 / k ∧ y s + u s / k = y 0 + u 0 / k := by
  have ha (t : ℝ) : HasDerivAt (fun r => x r - v r / k) 0 t := by
    have hd := (hx t).sub ((hv t).hasDerivAt.div_const k)
    rw [(plane_frenet hu hv h t).1.2, hk t, mul_div_cancel_left₀ _ hn, sub_self] at hd
    exact hd
  have hb (t : ℝ) : HasDerivAt (fun r => y r + u r / k) 0 t := by
    have hd := (hy t).add ((hu t).hasDerivAt.div_const k)
    rw [(plane_frenet hu hv h t).1.1, hk t, neg_mul, neg_div,
      mul_div_cancel_left₀ _ hn, add_neg_cancel] at hd
    exact hd
  exact ⟨is_const_of_deriv_eq_zero (fun t => (ha t).differentiableAt)
      (fun t => (ha t).deriv) s 0,
    is_const_of_deriv_eq_zero (fun t => (hb t).differentiableAt)
      (fun t => (hb t).deriv) s 0⟩

theorem constant_turn_circle {x y u v : ℝ → ℝ} {k : ℝ} (hn : k ≠ 0)
    (hx : ∀ t, HasDerivAt x (u t) t) (hy : ∀ t, HasDerivAt y (v t) t)
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (h : ∀ t, u t ^ 2 + v t ^ 2 = 1) (hk : ∀ t, signedTurn u v t = k) :
    ∃ A B : ℝ, ∀ s, (x s - A) ^ 2 + (y s - B) ^ 2 = (1 / |k|) ^ 2 := by
  refine ⟨x 0 - v 0 / k, y 0 + u 0 / k, ?_⟩
  intro s
  obtain ⟨ha, hb⟩ := constant_turn_center hn hx hy hu hv h hk s
  rw [← ha, ← hb, sub_sub_cancel, sub_add_eq_sub_sub, sub_self, zero_sub, neg_sq]
  rw [div_pow, div_pow, div_pow, ← add_div, add_comm, h s, one_pow, sq_abs]

end PlaneTurning

/-!
Scope. The frame equations use a differentiable unit tangent.
No choice of tangent angle is required. The circle result establishes
containment and a constant center. It does not assert how many times
the trajectory winds around that center.
-/

/-!
## 16. How close can a geodesic come to the axis?

A thread lies taut on a surface of revolution. Start it almost along a
parallel. Can it reach a part of the surface where the parallels are much
shorter? A conserved quantity answers the question without solving for the
thread.

Definition. Write the metric as du² + G(u) dv². Here u measures distance
along a meridian and v is longitude in radians. At time t write p = u′, q = v′,
g = G(u) and d = G′(u). A prime on a time signal means a time derivative.
The chain rule gives g′ = dp. The equations of Chapter 12 with no longitude
dependence become 2p′ = dq² and gq′ + dpq = 0. We work with these equations
for an affinely parametrized geodesic. In particular g is positive.

Lemma. At any positive g these equations are equivalent to the two
Christoffel equations of Chapter 12 with longitude derivative zero.

Proof. Substitute zero for the longitude derivative. Multiply the first
reduced equation by two and the second by g. Both multipliers are nonzero,
so each operation is reversible.
-/

section Conservation

theorem rotational_equations (g d p q a b : ℝ) (hg : 0 < g) :
    (a + (christoffelPair 1 0 g (-d / 2) 0).1 * q ^ 2 = 0 ∧
      b + 2 * (christoffelPair 1 0 g 0 (d / 2)).2 * p * q +
        (christoffelPair 1 0 g (-d / 2) 0).2 * q ^ 2 = 0) ↔
      (2 * a = d * q ^ 2 ∧ g * b + d * p * q = 0) := by
  have H := polar_geodesic_equations g d 0 p q a b hg.ne'
  simp only [zero_div, zero_mul, add_zero] at H
  rw [H]
  constructor
  · rintro ⟨h, k⟩
    field_simp at k
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h, k⟩
    refine ⟨by linarith, ?_⟩
    field_simp
    linarith

/-!
Theorem. At a time where the three derivative identities and the two
equations hold, the derivatives of L = gq and E = p² + gq² vanish.
L is the angular momentum and E is the squared speed.

Proof. The product rule gives L′ = dpq + gq′, precisely the second
equation. Now collect terms in E′ = 2pp′ + dpq² + 2gqq′. Subtract
2qL′ and the remainder is p times the first equation written with
zero on the right. This calculation never divides by a velocity.
-/

theorem momentum_energy_at {g p q : ℝ → ℝ} {t d a b : ℝ}
    (hg : HasDerivAt g (d * p t) t) (hp : HasDerivAt p a t)
    (hq : HasDerivAt q b t) (ha : 2 * a = d * q t ^ 2)
    (hb : g t * b + d * p t * q t = 0) :
    HasDerivAt (fun s => g s * q s) 0 t ∧
    HasDerivAt (fun s => p s ^ 2 + g s * q s ^ 2) 0 t := by
  constructor
  · convert hg.mul hq using 1
    linear_combination -hb
  · convert (hp.pow 2).add (hg.mul (hq.pow 2)) using 1
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    linear_combination -p t * ha - 2 * q t * hb

/-!
Corollary. If the identities hold for every real time, any two times
have the same L and the same E.

Proof. Apply the previous theorem at each time, using the actual
derivatives of p and q for a and b. The mean value theorem applied to
each scalar signal gives equality at the two times. The pointwise
calculation remains available for curves defined in a smaller chart.
-/

theorem two_first_integrals {g p q d : ℝ → ℝ}
    (hg : ∀ t, HasDerivAt g (d t * p t) t)
    (hp : Differentiable ℝ p) (hq : Differentiable ℝ q)
    (ha : ∀ t, 2 * deriv p t = d t * q t ^ 2)
    (hb : ∀ t, g t * deriv q t + d t * p t * q t = 0) (s t : ℝ) :
    g s * q s = g t * q t ∧
    p s ^ 2 + g s * q s ^ 2 = p t ^ 2 + g t * q t ^ 2 := by
  have H (x : ℝ) := momentum_energy_at (hg x) (hp x).hasDerivAt
    (hq x).hasDerivAt (ha x) (hb x)
  exact ⟨is_const_of_deriv_eq_zero (fun x => (H x).1.differentiableAt)
      (fun x => (H x).1.deriv) s t,
    is_const_of_deriv_eq_zero (fun x => (H x).2.differentiableAt)
      (fun x => (H x).2.deriv) s t⟩

/-!
Exercise. Prove the turning criterion for a unit speed path. Show that
L² ≤ g and identify equality. On a surface of revolution the distance to
the axis is the square root of g, so a nonzero momentum excludes a tube
about the axis.

Hint. Multiply the speed equation by g before substituting L.

Solution. The difference g − L² is gp². Since g is positive the difference
is nonnegative and vanishes exactly when p does. At equality the tangent
is along a parallel. This conclusion by itself does not say that the
meridional velocity changes sign.
-/

theorem turning_criterion {g p q L : ℝ} (hg : 0 < g)
    (he : p ^ 2 + g * q ^ 2 = 1) (hl : g * q = L) :
    L ^ 2 ≤ g ∧ (L ^ 2 = g ↔ p = 0) := by
  subst L
  have h : g - (g * q) ^ 2 = g * p ^ 2 := by linear_combination -g * he
  refine ⟨by nlinarith [mul_nonneg hg.le (sq_nonneg p)], ?_⟩
  rw [eq_comm, ← sub_eq_zero, h, mul_eq_zero]
  simp [hg.ne']

/-!
Example. Consider a regular point of the unit sphere with speed one
and angular momentum one half. No point with sin² u below one quarter
can occur while the two first integrals retain these values.

Proof. At colatitude u the metric coefficient is sin² u by Chapter 9.
The turning criterion bounds it below by the square of one half.
-/

theorem excluded_cap (u p q : ℝ) (hu : Real.sin u ≠ 0)
    (he : p ^ 2 + Real.sin u ^ 2 * q ^ 2 = 1)
    (hl : Real.sin u ^ 2 * q = 1 / 2) : 1 / 4 ≤ Real.sin u ^ 2 := by
  have h := (turning_criterion (sq_pos_of_ne_zero hu) he hl).1
  norm_num at h
  exact h

/-!
Workshop. Does conservation recover both geodesic equations? First
assume p is nonzero and the derivatives of L and E vanish. Then test
a path that stays on the parallel of radius one in the plane.

Hint. Reuse E′ − 2qL′. In plane polar coordinates G(u) = u², so d = 2
at radius one.

Solution. The identity gives p times the radial equation. Cancel p
when it is nonzero. On the unit circle at angular speed one, p, p′ and
q′ are all zero. Both conserved quantities have zero derivative, yet the
radial equation would assert that zero equals two. A first integral can
lose information precisely at the step that cancels a velocity.
-/

theorem recover_radial {g d p q a b : ℝ} (hp : p ≠ 0)
    (hl : d * p * q + g * b = 0)
    (he : 2 * p * a + d * p * q ^ 2 + 2 * g * q * b = 0) :
    2 * a = d * q ^ 2 := by
  apply mul_left_cancel₀ hp
  linear_combination he - 2 * q * hl

theorem circular_obstruction :
    ∃ g d p q a b : ℝ, g = 1 ∧ d = 2 ∧ p = 0 ∧ q = 1 ∧ a = 0 ∧ b = 0 ∧
      d * p * q + g * b = 0 ∧
      2 * p * a + d * p * q ^ 2 + 2 * g * q * b = 0 ∧ 2 * a ≠ d * q ^ 2 := by
  exact ⟨1, 2, 0, 1, 0, 0, by norm_num⟩

end Conservation

/-!
Scope. The global constancy theorem assumes differentiable time signals
on the real line. Its algebra works even when g vanishes. The metric
interpretation and turning criterion require positive g. The last two
results concern instantaneous equations, with no existence assertion for
a prescribed trajectory.
-/

/-!
## 17. Total curvature on a sphere and a ring torus

The outside of a doughnut bulges like a sphere. On the inside it bends
like a saddle. Which part wins if we add the curvatures, weighting each
by its area? The answer depends on the weight. Integrating a list of
pointwise curvatures with equal weights would measure a different quantity.

Definition. In the metric du² + r(u)² dv² with r positive, the two
orthogonal coordinate vectors have lengths one and r. The area weight is
therefore r. Integrate first in the angular coordinate over a full turn.
For a density h depending only on u, write the resulting integral as
2π times the integral of h from a to b. Endpoints are oriented.

Lemma. The curvature density Kr is −r″ at every regular point.

Proof. Multiply the formula of Chapter 12 by r. The denominator cancels
because r is positive. The result also tells us what continuous extension
to try at a collapsed parallel, if r″ extends there.
-/

section CurvatureIntegral

open Real Set

noncomputable def fullTurnIntegral (h : ℝ → ℝ) (a b : ℝ) : ℝ :=
  2 * π * ∫ u in a..b, h u

theorem curvature_weight (r dr ddr : ℝ) (hr : 0 < r) :
    warpedCurvature r dr ddr * r = -ddr := by
  rw [warped_curvature_formula r dr ddr hr.ne', div_mul_cancel₀ _ hr.ne']

/-!
Example. Compute the unit sphere integral using colatitude from zero to
π. The weighted curvature is sin u everywhere in the integral, even
though the coordinates fail at the endpoints.

Proof. At an interior point the curvature is one. At any zero of sine,
multiplication by the zero weight gives zero regardless of the value
assigned to the quotient. Thus the product equals sine in both cases.
The integral of sine is the change in negative cosine, equal to two.
Multiplying by the longitude range gives 4π. The second calculation
integrates the actual area factor of Chapter 9 over the same range.
-/

theorem sphere_weight_all (u : ℝ) :
    warpedCurvature (sin u) (cos u) (-sin u) * sin u = sin u := by
  by_cases h : sin u = 0
  · rw [h, mul_zero]
  · rw [sphere_warped_curvature u h, one_mul]

theorem sphere_total :
    fullTurnIntegral (fun u => warpedCurvature (sin u) (cos u) (-sin u) * sin u)
      0 π = 4 * π := by
  unfold fullTurnIntegral
  simp_rw [sphere_weight_all]
  rw [integral_sin, cos_zero, cos_pi]
  ring

theorem sphere_grid_area (v : ℝ) :
    fullTurnIntegral (fun u => areaDensity (sphereU u v) (sphereV u v))
      0 π = 4 * π := by
  have he : (∫ u in (0 : ℝ)..π, areaDensity (sphereU u v) (sphereV u v)) =
      ∫ u in (0 : ℝ)..π, sin u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le pi_pos.le] at hu
    change areaDensity (sphereU u v) (sphereV u v) = sin u
    rw [(sphere_rank_area u v).2, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hu.1 hu.2)]
  rw [fullTurnIntegral, he, integral_sin, cos_zero, cos_pi]
  ring

/-!
Now revolve a unit circle whose center lies at distance R greater than
one from the axis. The radius is R + cos u and the height is sin u.
The angle u measures arc length along the generating circle. Longitude
v runs around the axis.

Proposition. The metric coefficients are 1, 0 and (R + cos u)². The
radius stays positive for all u. Its first two derivatives are −sin u
and −cos u.

Proof. Apply the profile calculation of Chapter 10 with both horizontal
scales equal to one. The meridian squared speed is sin² u + cos² u.
The cross term vanishes because the radial and angular directions are
perpendicular. The longitude squared speed is the squared radius.
The smallest possible cosine is −1. Differentiating the radius leaves
the derivative of cosine, and differentiating once more gives −cos u.
-/

theorem ring_metric (R u v : ℝ) :
    ChartMetric (profile 1 1 (fun x => R + cos x) sin cos sin) u v
      1 0 ((R + cos u) ^ 2) := by
  have hc : HasDerivAt cos (-1 * sin v) v := by
    simpa using hasDerivAt_cos v
  have h := profile_metric 1 1 ((hasDerivAt_cos u).const_add R) (hasDerivAt_sin u)
    hc (hasDerivAt_sin v) (by norm_num)
  simpa only [one_pow, one_mul, cos_sq_add_sin_sq, sin_sq_add_cos_sq,
    neg_sq, mul_one, neg_add_cancel, zero_mul] using h

theorem ring_positive {R : ℝ} (hR : 1 < R) (u : ℝ) : 0 < R + cos u := by
  linarith [neg_one_le_cos u]

theorem ring_derivatives (R u : ℝ) :
    HasDerivAt (fun x => R + cos x) (-sin u) u ∧
    HasDerivAt (fun x => -sin x) (-cos u) u :=
  ⟨(hasDerivAt_cos u).const_add R, (hasDerivAt_sin u).neg⟩

noncomputable def ringK (R u : ℝ) : ℝ :=
  warpedCurvature (R + cos u) (-sin u) (-cos u)

/-!
Exercise. Find the signs of the curvature at the outside and inside
equators. Where does it vanish?

Hint. Keep R greater than one throughout. Separate the sign of the
numerator from the size of the denominator.

Solution. The curvature is cos u divided by R + cos u. Its denominator
is strictly positive. The numerator is one at zero and negative one at π.
The zero set consists exactly of the parameters where cosine vanishes.
-/

theorem ring_formula {R : ℝ} (hR : 1 < R) (u : ℝ) :
    ringK R u = cos u / (R + cos u) := by
  rw [ringK, warped_curvature_formula _ _ _ (ring_positive hR u).ne', neg_neg]

theorem ring_signs {R : ℝ} (hR : 1 < R) :
    0 < ringK R 0 ∧ ringK R π < 0 ∧ ∀ u, ringK R u = 0 ↔ cos u = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ring_formula hR]
    exact div_pos (by rw [cos_zero]; norm_num) (ring_positive hR _)
  · rw [ring_formula hR]
    exact div_neg_of_neg_of_pos (by rw [cos_pi]; norm_num) (ring_positive hR _)
  · intro u
    rw [ring_formula hR, div_eq_zero_iff]
    simp [(ring_positive hR u).ne']

/-!
Workshop. Evaluate the signed curvature integral of any band from a to b.
Deduce the result for a full torus and compare with the sphere.

Hint. Combine the curvature with the weight before integrating.

Solution. The product Kr is cos u. The integral of cosine is the change
in sine, so a band contributes 2π times the difference sin b − sin a.
The two boundary terms agree for zero and 2π. Thus the full torus gives
zero, while the sphere gave 4π. Cancellation leaves plenty of room for
nonzero curvature at individual points.
-/

theorem ring_band {R : ℝ} (hR : 1 < R) (a b : ℝ) :
    fullTurnIntegral (fun u => ringK R u * (R + cos u)) a b =
      2 * π * (sin b - sin a) := by
  have hw (u : ℝ) : ringK R u * (R + cos u) = cos u := by
    rw [ringK, curvature_weight _ _ _ (ring_positive hR u), neg_neg]
  unfold fullTurnIntegral
  simp_rw [hw]
  rw [integral_cos]

theorem ring_total {R : ℝ} (hR : 1 < R) :
    fullTurnIntegral (fun u => ringK R u * (R + cos u)) 0 (2 * π) = 0 := by
  rw [ring_band hR, sin_two_pi, sin_zero]
  ring

end CurvatureIntegral

/-!
Scope. These are signed parameter integrals for two explicit metrics.
The radius at a sphere pole is zero. Only the weighted expression there
is used. The spherical area computation fixes an arbitrary longitude
because the density is independent of it. The calculations do not prove
a global change of variables theorem or the general Gauss–Bonnet theorem.
-/

end MathBooks.Curves
