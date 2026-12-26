module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Geometry.Manifold.WhitneyEmbedding
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Module.Alternating.Basic
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.MetricSpace.HausdorffDimension

@[expose] public section

namespace MathBooks.SmoothManifolds

/-!
# Smooth Manifolds

[Open the book](books/SmoothManifolds.pdf#page=1)

How can a curve have a velocity before we have chosen coordinates for the space it lives in?
Start with a change of coordinates, follow a velocity through that change and then ask which
quantities remain unchanged. Our running example is a family of parabolas in the plane.

The first route follows coordinates through chapters 1 to 6, then fields and flows in 8 and 9.
For integration, follow 3 with 10 to 18. For symmetries, connect 7 and 9 with 19 to 22.
The assumed background is linear algebra, multivariable calculus and point-set topology.

We use real scalars. A differential is a linear map between tangent spaces. A one-form
eats one tangent vector at a specified point. In Lean, I and J specify the local models,
∞ denotes smoothness of every finite order and mfderiv takes the manifold derivative.
The cases below spell out all extra conditions used in each argument.
-/

open Function Set MeasureTheory
open scoped Manifold ContDiff

/-!
## 1. Coordinates that agree on overlaps

[Read chapter 1](books/SmoothManifolds.pdf#page=4)

A smooth manifold is a Hausdorff space with a countable base, covered by charts onto
open Euclidean sets. A chart is a homeomorphism on its domain. On overlaps the coordinate
changes must be smooth in both directions. The collection of charts is called an atlas.

Lemma. Suppose a point lies in the domains of charts a and b. Changing from a-coordinates
to b-coordinates and back recovers its a-coordinates.

Proof. The first inverse chart takes the coordinate value back to the original point.
The second inverse does the same because this point also lies in the domain of b.
Applying a to that point finishes the calculation.

Exercise. If two points in the source of a have the same coordinates, prove equality of
the points. Hint. Apply the inverse chart to the common value. Solution. The source
hypotheses let us cancel the two inverse evaluations separately.

Scope. Both arguments require just the local inverse laws. Lean works here with general
open partial homeomorphisms, so the calculations also apply to charts with boundary.
-/

section Charts

variable {M E : Type*} [TopologicalSpace M] [TopologicalSpace E]

theorem chart_round_trip (a b : OpenPartialHomeomorph M E) {p : M}
    (ha : p ∈ a.source) (hb : p ∈ b.source) :
    a (b.symm (b (a.symm (a p)))) = a p := by
  rw [a.left_inv ha, b.left_inv hb]

theorem coordinates_determine_point (a : OpenPartialHomeomorph M E) {p q : M}
    (hp : p ∈ a.source) (hq : q ∈ a.source) (h : a p = a q) : p = q := by
  calc
    p = a.symm (a p) := (a.left_inv hp).symm
    _ = a.symm (a q) := congrArg a.symm h
    _ = q := a.left_inv hq

end Charts

/-!
## 2. Smooth maps and observations

[Read chapter 2](books/SmoothManifolds.pdf#page=5)

A map is smooth if its expressions in local coordinates have continuous derivatives of
all orders. We choose charts around the input and its image, shrinking the input domain
until the map lands inside the output chart.

Theorem. A composite of smooth maps is smooth. Proof. Use the same intermediate chart
for the output of the first map and the input of the second. Its inverse cancels on the
overlap. The resulting expression is a composite of smooth maps of Euclidean variables,
so the ordinary chain rule at each order applies. Mathlib packages this as ContMDiff.comp.

Exercise. A sensor measures a smooth real function on the target. Is its reading along
a smooth input continuous? Hint. First keep every order of differentiability. Solution.
Composition gives a smooth real function on the input. Its order-zero condition gives
continuity, and the coordinate changes are homeomorphisms.

Scope. The statements work for arbitrary charted spaces with the indicated models.
Smoothness is an explicit hypothesis on the maps.
-/

section Differential

variable {E H M F K N G L P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  [TopologicalSpace N] [ChartedSpace K N]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace L]
  [TopologicalSpace P] [ChartedSpace L P]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {Q : ModelWithCorners ℝ G L}

theorem smooth_composition {f : M → N} {g : N → P}
    (hf : ContMDiff I J ∞ f) (hg : ContMDiff J Q ∞ g) :
    ContMDiff I Q ∞ (g ∘ f) :=
  hg.comp hf

theorem continuous_reading {f : M → N} {u : N → ℝ}
    (hf : ContMDiff I J ∞ f) (hu : ContMDiff J 𝓘(ℝ, ℝ) ∞ u) :
    Continuous (u ∘ f) :=
  (smooth_composition hf hu).continuous

/-!
## 3. Tangent vectors and the chain rule

[Read chapter 3](books/SmoothManifolds.pdf#page=6)

On a manifold without boundary, think of a tangent vector at x as a velocity.
Two curves through x represent the same
velocity when their coordinate derivatives agree. A change of coordinates acts on
velocities by its derivative. Since this action is linear, the velocities form a vector
space at x, denoted by TangentSpace I x.

Theorem. For differentiable maps f and g, the differential of their composite sends v
first through the differential of f at x and then through that of g at f(x).

Proof. Write both coordinate maps as a constant term, a linear part and a remainder
of smaller order than the increment. The first map changes a small increment by at
most a constant times its size. The second remainder is therefore still of smaller
order in the original increment. The remaining linear part is the composite in the
stated order. The manifold chain rule performs this calculation in matching charts.

Exercise. If f kills a velocity, can g restore it? Hint. Inspect the intermediate
vector. Solution. The intermediate vector is zero, and linear maps send zero to zero.

Scope. The two maps need only be differentiable at the two points in question.
-/

theorem differential_chain {f : M → N} {g : N → P} {x : M}
    (hf : MDifferentiableAt I J f x) (hg : MDifferentiableAt J Q g (f x))
    (v : TangentSpace I x) :
    mfderiv I Q (g ∘ f) x v = mfderiv J Q g (f x) (mfderiv I J f x v) :=
  mfderiv_comp_apply x hg hf v

theorem killed_velocity {f : M → N} {g : N → P} {x : M}
    (hf : MDifferentiableAt I J f x) (hg : MDifferentiableAt J Q g (f x))
    (v : TangentSpace I x) (h : mfderiv I J f x v = 0) :
    mfderiv I Q (g ∘ f) x v = 0 := by
  rw [differential_chain hf hg, h, map_zero]

end Differential

/-!
## 4. Immersions, submersions and split differentials

[Read chapter 4](books/SmoothManifolds.pdf#page=7)

In finite dimensions a smooth map is an immersion if each differential is injective.
A submersion has surjective differentials. An embedding is an immersion that is also
a homeomorphism onto its image in the subspace topology.

Theorem. Suppose a linear map A has a linear left inverse B. Then A is injective and B
is surjective. Proof. Apply B to an equality of two outputs of A and cancel both
composites. For any requested output v of B, the vector A(v) is a preimage.

Workshop. Check the inclusion of the horizontal axis and projection onto that axis.
Hint. Track the first coordinate throughout. Solution. Projection maps the pair
formed by v and zero back to v. These maps model the tangent maps of a section
and its projection.

Compact embedding theorem. Every compact Hausdorff smooth manifold with
finite-dimensional model admits a smooth closed embedding into some Euclidean space.
Proof. Cover the manifold by finitely many chart regions equipped with smooth cutoff
functions, each supported in its chart and equal to one on a smaller region, with the
smaller regions still covering. Record each cutoff value together with the local
coordinates multiplied by it, extending by zero outside its chart. At any point choose
a region where the cutoff is locally one. This block recovers the chart coordinates
and has injective differential. Any other point with the same record has cutoff one
there too, hence agrees in that chart. Compactness makes the continuous injection a
closed embedding. Lean invokes the library construction of this finite cover and map.

Scope. The splitting test is linear. The global theorem uses compactness and gives
existence without specifying an optimal target dimension.
-/

theorem split_differentials {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (A : V →ₗ[ℝ] W) (B : W →ₗ[ℝ] V)
    (h : ∀ v, B (A v) = v) : Injective A ∧ Surjective B := by
  constructor
  · intro v w e
    exact (h v).symm.trans ((congrArg B e).trans (h w))
  · exact fun v ↦ ⟨A v, h v⟩

theorem horizontal_splitting (v : ℝ) :
    (LinearMap.fst ℝ ℝ ℝ) ((LinearMap.inl ℝ ℝ ℝ) v) = v := rfl

section CompactEmbedding

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [CompactSpace M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]

theorem compact_manifold_embedding :
    ∃ (n : ℕ) (e : M → EuclideanSpace ℝ (Fin n)),
      ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ e ∧ Topology.IsClosedEmbedding e ∧
        ∀ x : M, Injective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) e x) :=
  exists_embedding_euclidean_of_compact (I := I)

end CompactEmbedding

/-!
## 5. Straightening a graph

[Read chapter 5](books/SmoothManifolds.pdf#page=9)

A subset is an embedded submanifold when suitable ambient coordinates identify it
locally with a coordinate slice. For the graph of a smooth real function f, keep the
first coordinate x and replace y by its height above the graph, y minus f(x).

Proposition. This change has inverse given by adding f(x) to the second coordinate.
A point lies on the graph exactly when its new height is zero. Proof. Both orders of
composition leave x unchanged and cancel opposite translations in y. Subtracting two
numbers gives zero exactly when they are equal.

Exercise. Check smoothness when f is smooth. Hint. Combine the two coordinate projections.
Solution. Both projections are smooth. Composing f with the first projection and adding
or subtracting the result from the second produces smooth second components.

Scope. This is a global chart of the plane for graphs. It applies, for instance, to the
parabolas used in chapter 19 whenever their graphing function is supplied as smooth.
-/

theorem graph_coordinates (f : ℝ → ℝ) (x y : ℝ) :
    (y - f x) + f x = y ∧ (y + f x) - f x = y ∧ (y - f x = 0 ↔ y = f x) :=
  ⟨sub_add_cancel _ _, add_sub_cancel_right _ _, sub_eq_zero⟩

theorem graph_coordinates_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (p.1, p.2 - f p.1)) ∧
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (p.1, p.2 + f p.1)) :=
  ⟨contDiff_fst.prodMk (contDiff_snd.sub (hf.comp contDiff_fst)),
    contDiff_fst.prodMk (contDiff_snd.add (hf.comp contDiff_fst))⟩

/-!
## 6. Why a smooth curve misses most of space

[Read chapter 6](books/SmoothManifolds.pdf#page=10)

A critical point has a differential that fails to be onto. A critical value is the
image of such a point. Consider the case when every source tangent space has smaller
dimension than the target. Then every image point is a critical value.

Theorem. A continuously differentiable map from a smaller finite-dimensional real normed
space to a larger one has dense image complement and zero Hausdorff measure in the
target dimension, for the Borel measurable structure.

Proof. The dimension estimate used below bounds the Hausdorff dimension of the image
by the source dimension. Its mechanism is local Lipschitz control. On a sufficiently
small ball the derivative is bounded, so the map expands diameters by a fixed factor.
In a cover by small sets this multiplies the sum of their n-th powers by at most
the n-th power of that factor. A countable cover by these balls suffices. The strict
dimension gap makes the n-dimensional measure vanish. An open ball in the target has
full dimension, so no such ball lies in the range. Every open ball meets its complement.

Exercise. Convert the conclusion to ordinary volume in Cartesian coordinates.
Hint. Compute the dimensions using the number of coordinates. Solution. The function
spaces on finite index sets have dimensions m and n. In the coordinate norm the
normalized Hausdorff measure used here agrees with volume in dimension n.

Scope. These are lower-dimensional cases of the critical value problem. The
equal-dimensional case requires a different argument.
-/

section ImageBounds
open Module
open scoped ENNReal NNReal
section Chapter06

section LowerDimensionalImages

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
theorem dense_complement_of_smooth_range {f : E → F} (hf : ContDiff ℝ 1 f)
    (hd : finrank ℝ E < finrank ℝ F) : Dense (range f)ᶜ :=
  (hf.differentiable (by simp)).dense_compl_range_of_finrank_lt_finrank hd

omit [FiniteDimensional ℝ F] in
theorem hausdorffMeasure_range_eq_zero [MeasurableSpace F] [BorelSpace F] {f : E → F}
    (hf : ContDiff ℝ 1 f) (hd : finrank ℝ E < finrank ℝ F) :
    μH[(finrank ℝ F : ℝ≥0)] (range f) = 0 :=
  hausdorffMeasure_of_dimH_lt
    ((hf.differentiable (by simp)).dimH_range_le.trans_lt (by exact_mod_cast hd))

theorem volume_range_eq_zero {m n : ℕ} (hd : m < n)
    {f : (Fin m → ℝ) → (Fin n → ℝ)} (hf : ContDiff ℝ 1 f) :
    volume (range f) = 0 := by
  have hdim : finrank ℝ (Fin m → ℝ) < finrank ℝ (Fin n → ℝ) := by
    simpa using hd
  have hz := hausdorffMeasure_range_eq_zero hf hdim
  rw [← hausdorffMeasure_pi_real (ι := Fin n)]
  simpa using hz

end LowerDimensionalImages

end Chapter06
end ImageBounds

/-!
## 7. Translation in a Lie group

[Read chapter 7](books/SmoothManifolds.pdf#page=12)

A Lie group is a manifold with a group structure whose multiplication and inversion
are smooth. Left translation by a fixed element a sends x to ax.

Theorem. Left translation is a diffeomorphism, meaning a smooth bijection whose inverse
is smooth. Proof. Freeze the first input of smooth multiplication at a to obtain the
forward map. Freeze it at the inverse of a to obtain the backward map. Associativity
and the inverse identities show that each composite is the identity.

Exercise. Find the unique group element that transports p to q by left translation.
Hint. Decide on which side p must cancel. Solution. Multiply the equation on the right
by the inverse of p. The candidate is q times that inverse. Substitution gives q, and
any solution must equal this candidate by the same cancellation.

Scope. The smooth statement uses Lie group hypotheses. The transport calculation works
in any group, including noncommutative ones.
-/

theorem translations_smooth {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [Group G] [TopologicalSpace G] [ChartedSpace H G]
    (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G] (a : G) :
    ContMDiff I I ∞ (fun x : G ↦ a * x) ∧
    ContMDiff I I ∞ (fun x : G ↦ a⁻¹ * x) ∧
    (∀ x : G, a⁻¹ * (a * x) = x) ∧ (∀ x : G, a * (a⁻¹ * x) = x) :=
  ⟨contMDiff_mul_left, contMDiff_mul_left, fun x ↦ inv_mul_cancel_left a x,
    fun x ↦ mul_inv_cancel_left a x⟩

theorem unique_translation {G : Type*} [Group G] (p q : G) :
    ∃! a : G, a * p = q := by
  refine ⟨q * p⁻¹, by simp [mul_assoc], ?_⟩
  intro b hb
  rw [← hb, mul_assoc, mul_inv_cancel, mul_one]

/-!
## 8. Vector fields as derivations

[Read chapter 8](books/SmoothManifolds.pdf#page=13)

A smooth vector field chooses a tangent vector at every point, smoothly in local
coordinates. Acting on a real function it takes the directional derivative at each
point. This operator is linear and satisfies the product rule. Call any such operator
on an algebra of functions a derivation.

Theorem. The commutator of two derivations X and Y is a derivation. It sends a
function f to X applied to Y(f), minus Y applied to X(f).

Proof. Linearity is inherited from composition and subtraction. Apply the product
rule twice in each order. The mixed products X(f)Y(g) and Y(f)X(g) both occur
once in each expansion, so subtraction removes both. The remaining terms are the
commutator on f times g and f times the commutator on g.

Exercise. Reverse the order of the two operators. Hint. Watch the sign of the
difference. Solution. Both compositions exchange places, so the commutator changes
sign. In particular a field commutes with itself by direct subtraction.

Scope. This proves the operator identities over a real commutative algebra. The
geometric interpretation uses the algebra of smooth functions.
-/

section Derivations

variable {A : Type*} [CommRing A] [Algebra ℝ A]

def bracket (X Y : A →ₗ[ℝ] A) : A →ₗ[ℝ] A :=
  X.comp Y - Y.comp X

theorem bracket_leibniz (X Y : A →ₗ[ℝ] A)
    (hx : ∀ f g, X (f * g) = X f * g + f * X g)
    (hy : ∀ f g, Y (f * g) = Y f * g + f * Y g) (f g : A) :
    bracket X Y (f * g) = bracket X Y f * g + f * bracket X Y g := by
  change X (Y (f * g)) - Y (X (f * g)) =
    (X (Y f) - Y (X f)) * g + f * (X (Y g) - Y (X g))
  rw [hy, hx, map_add, map_add, hx, hx, hy, hy]
  ring

theorem bracket_swap (X Y : A →ₗ[ℝ] A) : bracket Y X = -bracket X Y := by
  unfold bracket
  rw [neg_sub]

theorem bracket_self (X : A →ₗ[ℝ] A) : bracket X X = 0 := sub_self (X.comp X)

end Derivations

/-!
## 9. A flow with curved orbits

[Read chapter 9](books/SmoothManifolds.pdf#page=14)

An integral curve has velocity equal to the field at its current position. A flow
assigns to time t the motion along these curves for t units of time.

Theorem. On a Hausdorff manifold without boundary, a continuously differentiable
field admits a global integral curve from every point if the same positive local
existence time works at every point. Every global integral curve is either periodic
with a positive period or injective, exclusively.

Proof. Restart at a time halfway to the end of the common local interval. Uniqueness
makes the new solution agree on the overlap. Repeating in both directions covers the
real line. If two distinct times give the same point, shift the curve by their positive
difference. The shifted curve solves the same autonomous equation and agrees at one
time, hence agrees everywhere by uniqueness. A positive period precludes injectivity.
The first two Lean proofs invoke the library versions of these continuation and
uniqueness arguments.

Workshop. Solve the planar system with first velocity y and second velocity one.
Hint. Integrate the second coordinate first. Solution. Starting at (x,y), the second
coordinate becomes y+t. Integrating once more gives x+ty+t²/2 in the first position.
At time zero this is the starting pair. Two successive time steps contribute the
cross term st that turns the two squares into a single square. Differentiating gives
the current second coordinate and one, as required.

Scope. The existence theorem assumes a uniform positive time. The explicit polynomial
flow has no time restriction. Its formulas are checked for every real s and t.
-/

section Chapter09

section Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I 1 M] [T2Space M]
  [BoundarylessManifold I M]
  {v : (x : M) → TangentSpace I x}

theorem global_integral_curve_of_uniform_time
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    {ε : ℝ} (hε : 0 < ε)
    (h : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurveOn γ v (Ioo (-ε) ε))
    (x : M) : ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v :=
  exists_isMIntegralCurve_of_isMIntegralCurveOn hv hε h x

theorem global_integral_curve_periodic_xor_injective {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ v)
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) :
    Xor (∃ T > 0, Periodic γ T) (Injective γ) :=
  hγ.periodic_xor_injective hv

end Manifold

end Chapter09

noncomputable def shearFlow (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + t * p.2 + t ^ 2 / 2, p.2 + t)

theorem shearFlow_zero (p : ℝ × ℝ) : shearFlow 0 p = p := by
  simp [shearFlow]

theorem shearFlow_add (s t : ℝ) (p : ℝ × ℝ) :
    shearFlow (s + t) p = shearFlow s (shearFlow t p) := by
  apply Prod.ext <;> dsimp [shearFlow] <;> ring

theorem shearFlow_hasDerivAt (t : ℝ) (p : ℝ × ℝ) :
    HasDerivAt (fun s ↦ shearFlow s p) ((shearFlow t p).2, 1) t := by
  have hfirst := (hasDerivAt_const t p.1).add ((hasDerivAt_id t).mul_const p.2)
  have hsquare := ((hasDerivAt_id t).pow 2).div_const 2
  have hsecond := (hasDerivAt_const t p.2).add (hasDerivAt_id t)
  have h := HasDerivAt.prodMk (hfirst.add hsquare) hsecond
  convert h using 1
  · rfl
  · apply Prod.ext <;> simp [shearFlow, id]

/-!
## 10. Changing frames in a vector bundle

[Read chapter 10](books/SmoothManifolds.pdf#page=16)

A vector bundle looks locally like a product of a base region and a vector space.
A frame gives linear coordinates in each fiber. At a fixed base point, let a, b and c
be three linear identifications of its fiber with the same coordinate space.

Theorem. Changing fiber coordinates from a to b and then to c agrees with changing
directly from a to c. Proof. Decode the starting vector with the inverse of a. After
encoding in frame b, the next change immediately decodes with the inverse of b.
These middle operations cancel and c encodes the original vector.

Exercise. Can a nonzero fiber vector acquire zero coordinates? Hint. Decode the
coordinates. Solution. The linear map sends zero to zero, and injectivity forces any
vector with that output to be the zero vector.

Scope. These are fiberwise compatibility conditions for linear trivializations.
Smooth variation of frames is extra structure over the base.
-/

section Frames

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

theorem frame_cocycle (a b c : V ≃ₗ[ℝ] W) (v : W) :
    c (b.symm (b (a.symm v))) = c (a.symm v) := by
  rw [b.symm_apply_apply]

theorem zero_coordinates (a : V ≃ₗ[ℝ] W) (v : V) :
    a v = 0 ↔ v = 0 := by
  rw [← a.map_zero, a.injective.eq_iff]

end Frames

/-!
## 11. Pulling back a covector

[Read chapter 11](books/SmoothManifolds.pdf#page=17)

A covector at x is a linear real-valued measurement on the tangent space at x. To pull a
covector field back along f, push each test vector forward by the differential of f
and measure the result at f(x).

Theorem. For differentiable maps f and u, pulling back the differential of the scalar
function u along f yields the differential of u composed with f. Two successive
pullbacks along differentiable maps act in reverse map order.

Proof. Test both sides at a fixed point and vector. The first claim reads as the chain
rule for u after f. For the second, the differential of the composite sends the vector
through both differentials in order. Applying the final measurement then agrees with
pulling it through the outer map followed by the inner one.

Exercise. Reproduce the second argument for three vector spaces without derivatives.
Hint. Write a dual map as precomposition. Solution. Both evaluations feed the input
through the first linear map, then the second, then the covector. The two linear maps
on the dual side agree by definition.

Scope. Fields here assign a continuous linear functional independently at each point.
The differentiability hypotheses concern just the maps actually differentiated.
-/

section Chapter11

variable {E H M E' H' N E'' H'' P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace N] [ChartedSpace H' N]
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  [TopologicalSpace P] [ChartedSpace H'' P]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {K : ModelWithCorners ℝ E'' H''}

abbrev CovectorField (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] :=
  (x : M) → TangentSpace I x →L[ℝ] ℝ

noncomputable def pullCovector (f : M → N) (φ : CovectorField J N) : CovectorField I M :=
  fun x ↦ (φ (f x)).comp (mfderiv I J f x)

theorem pullCovector_differential {f : M → N} {u : N → ℝ}
    (hf : MDifferentiable I J f) (hu : MDifferentiable J 𝓘(ℝ, ℝ) u) :
    pullCovector (I := I) (J := J) f (mvfderiv J u) = mvfderiv I (u ∘ f) := by
  funext x
  exact (mvfderiv_comp x (hu (f x)) (hf x)).symm

theorem pullCovector_comp {f : M → N} {g : N → P}
    (hf : MDifferentiable I J f) (hg : MDifferentiable J K g)
    (φ : CovectorField K P) :
    pullCovector (I := I) (J := K) (g ∘ f) φ =
      pullCovector (I := I) (J := J) f (pullCovector (I := J) (J := K) g φ) := by
  funext x
  ext v
  change φ (g (f x)) (mfderiv I K (g ∘ f) x v) =
    φ (g (f x)) (mfderiv J K g (f x) (mfderiv I J f x v))
  rw [mfderiv_comp_apply x (hg (f x)) (hf x)]

theorem dual_comp {A B C : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup C] [Module ℝ C]
    (f : A →ₗ[ℝ] B) (g : B →ₗ[ℝ] C) (φ : C →ₗ[ℝ] ℝ) :
    φ.comp (g.comp f) = (φ.comp g).comp f := rfl

end Chapter11

/-!
## 12. Recovering a symmetric tensor from diagonal data

[Read chapter 12](books/SmoothManifolds.pdf#page=19)

A covariant tensor of order two is a bilinear real-valued form B on a tangent space.
It is symmetric if swapping arguments leaves its value unchanged. Put q(v) equal
to B(v,v).

Lemma. For a symmetric form, twice B(u,v) equals q(u+v) minus q(u) minus q(v).
Proof. Expand in the first argument and then in the second. The diagonal terms cancel
and the two mixed terms agree by symmetry.

Exercise. Prove that two symmetric tensors with equal diagonal values are equal.
Hint. Apply the lemma to each form at the same pair of arguments. Solution. Substitution
gives equal doubles of both mixed values. Cancel the nonzero factor two, then apply
extensionality in each argument.

Scope. These are pointwise statements over the reals. The cancellation step explains
the role of the scalar field.
-/

section Polarization

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem polarize (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hs : ∀ u v, B u v = B v u) (u v : V) :
    2 * B u v = B (u + v) (u + v) - B u u - B v v := by
  simp only [map_add, LinearMap.add_apply]
  rw [hs v u]
  ring

theorem tensor_determined_by_diagonal (B C : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hb : ∀ u v, B u v = B v u) (hc : ∀ u v, C u v = C v u)
    (h : ∀ u, B u u = C u u) : B = C := by
  ext u v
  have e := polarize B hb u v
  rw [h (u + v), h u, h v, ← polarize C hc u v] at e
  linarith

end Polarization

/-!
## 13. Positive metrics and steepest ascent

[Read chapter 13](books/SmoothManifolds.pdf#page=20)

A Riemannian metric assigns a positive definite symmetric bilinear form smoothly
to each tangent space. Pulling it back means applying a differential to both input
vectors before measuring them.

Theorem. A positive definite form stays positive definite under pullback exactly
when the linear map is injective. Proof. A nonzero kernel vector would have zero
squared length after pullback. Conversely, an injective map takes every nonzero
vector to a nonzero vector, so its squared length remains positive. Apply this at
each point to the differential of a map to obtain the tangent-space criterion.

Workshop. A gradient g represents directional derivatives by inner products.
Find a unit direction maximizing this measurement when g is nonzero.
Hint. Identify the equality case of Cauchy–Schwarz. Solution. Divide g by its
positive norm. This produces a unit vector whose inner product with g equals that
norm. Every other unit vector gives at most that value by Cauchy–Schwarz.

Scope. The positivity test also works for nonsymmetric bilinear forms positive on
the diagonal. The maximum calculation assumes the gradient vector is already given.
-/

section MetricCalculations
open scoped RealInnerProductSpace
section Chapter13

section Pullback

variable {E F : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]

theorem pullback_positive_iff_injective (A : E →ₗ[ℝ] F) (g : F →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (hg : ∀ v : F, v ≠ 0 → 0 < g v v) :
    (∀ v : E, v ≠ 0 → 0 < g (A v) (A v)) ↔ Injective A := by
  constructor
  · intro h
    apply (LinearMap.ker_eq_bot (f := A)).mp
    rw [Submodule.eq_bot_iff]
    intro v hv
    by_contra hn
    have hz : A v = 0 := hv
    simpa [hz] using h v hn
  · intro h v hv
    exact hg (A v) (fun hz ↦ hv (h (hz.trans A.map_zero.symm)))

end Pullback

section Manifold

variable {E F H K M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace K N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}

theorem manifold_pullback_positive_iff (f : M → N)
    (g : (y : N) → TangentSpace J y →ₗ[ℝ] TangentSpace J y →ₗ[ℝ] ℝ)
    (hg : ∀ y (w : TangentSpace J y), w ≠ 0 → 0 < g y w w) :
    (∀ x (v : TangentSpace I x), v ≠ 0 →
      0 < g (f x) (mfderiv I J f x v) (mfderiv I J f x v)) ↔
    (∀ x, Injective (mfderiv I J f x)) := by
  exact forall_congr' fun x ↦
    pullback_positive_iff_injective (mfderiv I J f x).toLinearMap (g (f x)) (hg (f x))

end Manifold

theorem gradient_maximizes_unit_direction {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {g : V} (hg : g ≠ 0) :
    ∃ u : V, ‖u‖ = 1 ∧ ⟪u, g⟫ = ‖g‖ ∧
      ∀ v : V, ‖v‖ = 1 → ⟪v, g⟫ ≤ ⟪u, g⟫ := by
  have hn : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  let u := ‖g‖⁻¹ • g
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg g)),
      inv_mul_cancel₀ hn]
  have he : ⟪u, g⟫ = ‖g‖ := by
    dsimp [u]
    rw [real_inner_smul_left, real_inner_self_eq_norm_mul_norm, ← mul_assoc,
      inv_mul_cancel₀ hn, one_mul]
  exact ⟨u, hu, he, fun v hv ↦ by simpa [hv, he] using real_inner_le_norm v g⟩

end Chapter13
end MetricCalculations

/-!
## 14. Differential forms and loss of information

[Read chapter 14](books/SmoothManifolds.pdf#page=22)

An alternating k-form at a point is a multilinear function of k tangent vectors
which vanishes whenever two inputs agree. Pullback sends the entire list of inputs
through the differential before evaluating the form.

Theorem. Pullback by the identity fixes a form. For differentiable maps, pullback
reverses composition. Pullback is linear in the form.
Proof. The identity differential fixes each slot.
The differential of a composite acts in each slot by the chain rule. Addition and
scalar multiplication of forms act on their values, so both commute with evaluation
on the transformed list.

Exercise. Suppose a map hits every point and its differential is onto at every point.
Can two different forms have the same pullback? Hint. Lift both the base point and the
list of test vectors. Solution. For an arbitrary target point choose a preimage x.
Choose an antecedent in the tangent space at x for each vector in the list. Equality
of the pulled-back evaluations there gives equality on the original list. Varying
the list and the point yields equality of the two forms.

Scope. These are identities for fields of continuous alternating maps, with no
smoothness constraint on the dependence of the field on its base point.
-/

section Chapter14

variable {E H M F K N G L P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  [TopologicalSpace N] [ChartedSpace K N]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace L]
  [TopologicalSpace P] [ChartedSpace L P]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {Q : ModelWithCorners ℝ G L} {k : ℕ}

abbrev FormField (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] (k : ℕ) :=
  (x : M) → ContinuousAlternatingMap ℝ (TangentSpace I x) ℝ (Fin k)

noncomputable def pullForm (f : M → N) (φ : FormField J N k) : FormField I M k :=
  fun x ↦ (φ (f x)).compContinuousLinearMap (mfderiv I J f x)

theorem pullForm_id (φ : FormField I M k) :
    pullForm (I := I) (J := I) id φ = φ := by
  funext x
  ext v
  simp [pullForm, ContinuousAlternatingMap.compContinuousLinearMap_apply]

theorem pullForm_comp {f : M → N} {g : N → P}
    (hf : MDifferentiable I J f) (hg : MDifferentiable J Q g)
    (φ : FormField Q P k) :
    pullForm (I := I) (J := Q) (g ∘ f) φ =
      pullForm (I := I) (J := J) f (pullForm (I := J) (J := Q) g φ) := by
  funext x
  ext v
  change φ (g (f x)) (fun i ↦ mfderiv I Q (g ∘ f) x (v i)) =
    φ (g (f x)) (fun i ↦ mfderiv J Q g (f x) (mfderiv I J f x (v i)))
  exact congrArg (φ (g (f x))) (funext fun i ↦ mfderiv_comp_apply x (hg (f x)) (hf x) (v i))

noncomputable def pullFormLinear (f : M → N) :
    FormField J N k →ₗ[ℝ] FormField I M k where
  toFun := pullForm (I := I) (J := J) f
  map_add' φ η := by
    funext x
    ext v
    rfl
  map_smul' c φ := by
    funext x
    ext v
    rfl

theorem pullForm_injective {f : M → N} (hf : Surjective f)
    (hd : ∀ x, Surjective (mfderiv I J f x)) :
    Injective (pullForm (I := I) (J := J) (k := k) f) := by
  intro φ η h
  funext y
  obtain ⟨x, rfl⟩ := hf y
  ext v
  let w := fun i ↦ Classical.choose (hd x (v i))
  have hw : ∀ i, mfderiv I J f x (w i) = v i := fun i ↦ Classical.choose_spec (hd x (v i))
  have hval := congrArg (fun a : FormField I M k ↦ a x w) h
  change φ (f x) (fun i ↦ mfderiv I J f x (w i)) = η (f x) (fun i ↦ mfderiv I J f x (w i)) at hval
  rwa [show (fun i ↦ mfderiv I J f x (w i)) = v from funext hw] at hval

end Chapter14

/-!
## 15. Orientation and signed area

[Read chapter 15](books/SmoothManifolds.pdf#page=24)

An orientation of a real plane chooses one of the two signs for ordered bases.
Use the determinant of two vectors as their signed area in a fixed oriented frame.
A change of coordinates preserves orientation when its determinant is positive.

Theorem. Applying the linear transformation with rows (a,b) and (c,d) to both
vectors multiplies signed area by ad minus bc. Proof. Expand the two products in
the transformed area. The terms involving the two first coordinates cancel, as do
those involving both second coordinates. The mixed products factor as claimed.

Exercise. Show that swapping the two coordinate axes reverses signed area and that
a positive determinant preserves a positive area. Hint. Swap the entries of each
vector, then use the product formula for the second question. Solution. Swapping
interchanges the two subtracted terms. In the positive case the two factors in the
formula are positive, so their product is positive.

Scope. All three calculations are for a fixed two-dimensional tangent space.
-/

noncomputable def signedArea (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

noncomputable def planeMap (a b c d : ℝ) (u : ℝ × ℝ) : ℝ × ℝ :=
  (a * u.1 + b * u.2, c * u.1 + d * u.2)

theorem signed_area_transform (a b c d : ℝ) (u v : ℝ × ℝ) :
    signedArea (planeMap a b c d u) (planeMap a b c d v) =
      (a * d - b * c) * signedArea u v := by
  dsimp [signedArea, planeMap]
  ring

theorem swap_area (u v : ℝ × ℝ) :
    signedArea (u.2, u.1) (v.2, v.1) = -signedArea u v := by
  dsimp [signedArea]
  ring

theorem positive_orientation {a b c d : ℝ} (h : 0 < a * d - b * c)
    {u v : ℝ × ℝ} (huv : 0 < signedArea u v) :
    0 < signedArea (planeMap a b c d u) (planeMap a b c d v) := by
  rw [signed_area_transform]
  exact mul_pos h huv

/-!
## 16. Integrating an exact one-form

[Read chapter 16](books/SmoothManifolds.pdf#page=25)

A one-form is exact if it is the differential of a globally defined real function u.
To integrate it along a path, pull the form back to the parameter line, evaluate at
the unit velocity and integrate the resulting scalar function over the oriented interval.

Theorem. For a differentiable path and potential, if the resulting function is
interval integrable, the integral is the final potential minus the initial potential.

Proof. Chapter 11 identifies the pulled-back one-form with the differential of the
composite potential along the path. On the real line its value at one is the ordinary
derivative. Apply the fundamental theorem of calculus with the stated integrability
hypothesis. This also handles parameters in decreasing order.

Exercise. Evaluate the integral around a loop. Hint. Compare the endpoints before
trying to integrate. Solution. The two values of the potential are equal, so the
difference vanishes even if the path crosses itself.

Scope. This proves an endpoint formula for exact one-forms. Higher-dimensional
integration and general Stokes theory require additional constructions.
-/

section Integrals

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}

noncomputable def unitVelocity (t : ℝ) : TangentSpace 𝓘(ℝ, ℝ) t :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1

theorem integral_exact_covector {γ : ℝ → M} {u : M → ℝ} (a b : ℝ)
    (hγ : MDifferentiable 𝓘(ℝ, ℝ) I γ) (hu : MDifferentiable I 𝓘(ℝ, ℝ) u)
    (hint : IntervalIntegrable
      (fun t ↦ pullCovector (I := 𝓘(ℝ, ℝ)) (J := I) γ (mvfderiv I u) t (unitVelocity t)) volume a b) :
    (∫ t in a..b, pullCovector (I := 𝓘(ℝ, ℝ)) (J := I) γ (mvfderiv I u) t (unitVelocity t)) = u (γ b) - u (γ a) := by
  rw [pullCovector_differential hγ hu] at hint ⊢
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := u ∘ γ) (fun t _ ↦ ?_) hint
  rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply]
  change HasDerivAt (u ∘ γ)
    (fderiv ℝ (u ∘ γ) t (NormedSpace.fromTangentSpace (𝕜 := ℝ) t (unitVelocity t))) t
  rw [unitVelocity, ContinuousLinearEquiv.apply_symm_apply]
  exact ((hu (γ t)).comp t (hγ t)).differentiableAt.hasFDerivAt.hasDerivAt

theorem exact_loop_integral {γ : ℝ → M} {u : M → ℝ} (a b : ℝ)
    (hγ : MDifferentiable 𝓘(ℝ, ℝ) I γ) (hu : MDifferentiable I 𝓘(ℝ, ℝ) u)
    (hint : IntervalIntegrable
      (fun t ↦ pullCovector (I := 𝓘(ℝ, ℝ)) (J := I) γ (mvfderiv I u) t (unitVelocity t))
      volume a b) (loop : γ b = γ a) :
    (∫ t in a..b, pullCovector (I := 𝓘(ℝ, ℝ)) (J := I) γ
      (mvfderiv I u) t (unitVelocity t)) = 0 := by
  rw [integral_exact_covector a b hγ hu hint, loop, sub_self]

end Integrals

/-!
## 17. Closed forms modulo exact forms

[Read chapter 17](books/SmoothManifolds.pdf#page=27)

Place three consecutive spaces of forms in a row with linear differentials d₀ and d₁.
A form in the middle space is closed when d₁ kills it and exact when it comes from
d₀. For a cochain complex d₁ after d₀ is zero, so every exact form is closed.
Cohomology identifies two closed forms when their difference is exact.

Theorem. The class of a closed form vanishes exactly when the form is exact.
Proof. Take the kernel of d₁ as the space of closed forms. Inside this space the
boundaries are the preimage of the range of d₀ under the natural inclusion. In the
quotient by that subspace, a representative belongs to the zero coset exactly when
it belongs to the subspace. Membership provides the required preimage under d₀.

Exercise. Show that maps on closed forms preserving boundaries and differing by an
exact form at every input induce the same cohomology map. Hint. Test on a class with
a chosen representative. Solution. Preservation makes the induced maps well defined.
Their difference on that class is the class of the difference by linearity. The first
result makes that class zero, and every class has a representative.

Scope. Taking a preimage builds the intersection with the closed forms automatically.
For arbitrary pairs of maps this intersection still yields the stated quotient laws.
-/

section Chapter17

open LinearMap

variable {A B C D E F : Type*}
  [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
  [AddCommGroup C] [Module ℝ C] [AddCommGroup D] [Module ℝ D]
  [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

def boundaries (d₀ : A →ₗ[ℝ] B) (d₁ : B →ₗ[ℝ] C) : Submodule ℝ (ker d₁) :=
  (LinearMap.range d₀).comap (ker d₁).subtype

abbrev Cohomology (d₀ : A →ₗ[ℝ] B) (d₁ : B →ₗ[ℝ] C) :=
  ker d₁ ⧸ boundaries d₀ d₁

theorem class_eq_zero_iff_exact (d₀ : A →ₗ[ℝ] B) (d₁ : B →ₗ[ℝ] C)
    (b : ker d₁) :
    (boundaries d₀ d₁).mkQ b = 0 ↔ ∃ a, d₀ a = b.val :=
  Submodule.Quotient.mk_eq_zero _

def induced {d₀ : A →ₗ[ℝ] B} {d₁ : B →ₗ[ℝ] C}
    {e₀ : D →ₗ[ℝ] E} {e₁ : E →ₗ[ℝ] F}
    (f : ker d₁ →ₗ[ℝ] ker e₁) (hf : ∀ z ∈ boundaries d₀ d₁, f z ∈ boundaries e₀ e₁) :
    Cohomology d₀ d₁ →ₗ[ℝ] Cohomology e₀ e₁ :=
  (boundaries d₀ d₁).mapQ (boundaries e₀ e₁) f hf

theorem induced_eq_of_exact_difference
    {d₀ : A →ₗ[ℝ] B} {d₁ : B →ₗ[ℝ] C}
    {e₀ : D →ₗ[ℝ] E} {e₁ : E →ₗ[ℝ] F}
    (f g : ker d₁ →ₗ[ℝ] ker e₁)
    (hf : ∀ z ∈ boundaries d₀ d₁, f z ∈ boundaries e₀ e₁)
    (hg : ∀ z ∈ boundaries d₀ d₁, g z ∈ boundaries e₀ e₁)
    (h : ∀ z : ker d₁, ∃ a, e₀ a = (f z).val - (g z).val) :
    induced f hf = induced g hg := by
  apply (boundaries d₀ d₁).quot_hom_ext
  intro z
  change (boundaries e₀ e₁).mkQ (f z) = (boundaries e₀ e₁).mkQ (g z)
  apply sub_eq_zero.mp
  rw [← map_sub, class_eq_zero_iff_exact]
  exact h z

end Chapter17

/-!
## 18. Periods and the comparison map

[Read chapter 18](books/SmoothManifolds.pdf#page=29)

A period is the integral of a closed form over a cycle. A cycle has zero boundary.
A boundary is a cycle obtained as the boundary of a chain in the next dimension.
Homology records cycles up to addition of boundaries.

Lemma. Assume evaluating a form on a boundary gives the same answer as evaluating its
exterior derivative on the original chain. A closed form then evaluates to zero on all
boundaries. Proof. Apply the assumed identity to a chain representing the boundary.
The derivative evaluates to zero by closedness. Thus the functional kills the subspace
being quotiented out. The quotient lift evaluates a class using any representative.

Workshop. Given a linear comparison isomorphism from cohomology to the dual of
homology, show that periods on a spanning family detect a zero class.
Hint. Put the family inside a kernel. Solution. If every period vanishes, the kernel
of the comparison functional contains the family and hence its entire span. Thus the
functional is zero. Injectivity forces the original class to vanish. Conversely a
linear comparison sends zero to the zero functional.

Scope. Stokes compatibility and the comparison isomorphism are explicit hypotheses.
This proves descent and detection given those inputs.
-/

section Chapter18

section IntegrationPairing

variable {C D : Type*} [AddCommGroup C] [Module ℝ C]
  [AddCommGroup D] [Module ℝ D]

theorem closed_vanishes_on_boundaries (boundary : D →ₗ[ℝ] C)
    (evaluate : C →ₗ[ℝ] ℝ) (evaluateDerivative : D →ₗ[ℝ] ℝ)
    (stokes : evaluate.comp boundary = evaluateDerivative)
    (closed : evaluateDerivative = 0) :
    LinearMap.range boundary ≤ LinearMap.ker evaluate := by
  rintro _ ⟨d, rfl⟩
  change evaluate (boundary d) = 0
  have h := LinearMap.congr_fun stokes d
  simpa [closed] using h

def homologyEvaluation (boundaries : Submodule ℝ C) (evaluate : C →ₗ[ℝ] ℝ)
    (h : boundaries ≤ LinearMap.ker evaluate) : (C ⧸ boundaries) →ₗ[ℝ] ℝ :=
  boundaries.liftQ evaluate h

theorem homologyEvaluation_mk (boundaries : Submodule ℝ C) (evaluate : C →ₗ[ℝ] ℝ)
    (h : boundaries ≤ LinearMap.ker evaluate) (z : C) :
    homologyEvaluation boundaries evaluate h (boundaries.mkQ z) = evaluate z :=
  rfl

end IntegrationPairing

theorem class_eq_zero_iff_periods_eq_zero {H K ι : Type*}
    [AddCommGroup H] [Module ℝ H] [AddCommGroup K] [Module ℝ K]
    (compare : K ≃ₗ[ℝ] (H →ₗ[ℝ] ℝ)) (cycles : ι → H)
    (hspan : Submodule.span ℝ (Set.range cycles) = ⊤) (φ : K) :
    φ = 0 ↔ ∀ i, compare φ (cycles i) = 0 := by
  constructor
  · rintro rfl i
    simp
  · intro h
    have hker : Submodule.span ℝ (Set.range cycles) ≤ LinearMap.ker (compare φ) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact h i
    apply compare.injective
    rw [map_zero]
    ext z
    exact hker (show z ∈ Submodule.span ℝ (Set.range cycles) by rw [hspan]; trivial)

end Chapter18

/-!
## 19. A foliation by trajectories

[Read chapter 19](books/SmoothManifolds.pdf#page=31)

A line distribution assigns a one-dimensional direction to each point. We use the
direction spanned by (y,1) at (x,y). We seek a foliation, a partition into smooth
curves that look like parallel lines in suitable local coordinates.

Theorem. Let the label of (x,y) be twice x minus y². Each trajectory of the flow
from chapter 9 stays on its initial label, and two points have the same label
exactly when one is reached from the other by the flow.

Proof. Substitute the flow formula in the label. The terms linear and quadratic in
time cancel. Conversely, to reach q from p choose the time equal to the difference
of their second coordinates. This gives the desired second coordinate, and equality
of labels then forces the first coordinate as well.

Exercise. Find coordinates that straighten these trajectories. Hint. Use the label
and the second coordinate. Solution. From a label c and height y recover the point
whose first coordinate is half of c plus half of y². Substitution both ways gives
inverse maps, and both are smooth since their components are polynomials. Thus the
trajectories become the lines of constant first coordinate. Their velocities agree
with the field by chapter 9.

Scope. This constructs a single global foliation of the plane by parabolas.
-/

noncomputable def leafLabel (p : ℝ × ℝ) : ℝ := 2 * p.1 - p.2 ^ 2

theorem flow_preserves_label (t : ℝ) (p : ℝ × ℝ) :
    leafLabel (shearFlow t p) = leafLabel p := by
  dsimp [leafLabel, shearFlow]
  ring

theorem same_leaf_iff (p q : ℝ × ℝ) :
    leafLabel p = leafLabel q ↔ ∃ t : ℝ, shearFlow t p = q := by
  constructor
  · intro h
    refine ⟨q.2 - p.2, ?_⟩
    dsimp [leafLabel] at h
    apply Prod.ext <;> dsimp [shearFlow] <;> linarith
  · rintro ⟨t, rfl⟩
    exact (flow_preserves_label t p).symm

noncomputable def leafChart (p : ℝ × ℝ) : ℝ × ℝ := (leafLabel p, p.2)

noncomputable def leafInverse (p : ℝ × ℝ) : ℝ × ℝ := ((p.1 + p.2 ^ 2) / 2, p.2)

theorem straighten_leaves (p : ℝ × ℝ) :
    leafChart (leafInverse p) = p ∧ leafInverse (leafChart p) = p := by
  constructor <;> apply Prod.ext <;> dsimp [leafChart, leafInverse, leafLabel] <;> ring

theorem leaf_charts_smooth :
    ContDiff ℝ ∞ leafChart ∧ ContDiff ℝ ∞ leafInverse := by
  unfold leafChart leafInverse leafLabel
  constructor <;> fun_prop

/-!
## 20. The exponential map and a missing matrix

[Read chapter 20](books/SmoothManifolds.pdf#page=33)

For a real matrix B the exponential is the sum of its powers divided by their
factorials, beginning with the identity. For commuting inputs the exponential of a
sum is the product of exponentials. Indeed the binomial expansion in each degree
gives exactly the Cauchy product of the two absolutely convergent series. For diagonal
matrices, powers act on each diagonal entry separately, so the exponential does too.

Lemma. Every exponential of a real two-by-two matrix has a real matrix square root.
Proof. Exponentiate half the matrix. Adding this generator to itself recovers B.
Since it commutes with itself, the exponential of the sum is the desired square.

Workshop. Decide whether the diagonal matrix with entries −2 and −1/2 is a real
matrix exponential. Hint. A matrix commutes with its own square. Solution. If C
squared were the indicated diagonal matrix, compare the top right entries of their
two products. The distinct diagonal entries force the top right entry of C to be
zero. Now the top left entry of the square is a real square, which cannot equal −2.
The square-root lemma rules out an exponential representation.

Scope. The product formula needs only a complete normed algebra over the rationals
and commuting inputs. This includes real Banach algebras by restricting scalars.
The counterexample excludes all real two-by-two generators.
-/

section MatrixFlows
open NormedSpace
open scoped Matrix
section Chapter20

theorem exp_add_commuting {A : Type*} [NormedRing A] [NormedAlgebra ℚ A]
    [CompleteSpace A] {X Y : A} (h : Commute X Y) :
    exp (X + Y) = exp X * exp Y :=
  exp_add_of_commute h

theorem exp_diagonal_generator {n : ℕ} (t : ℝ) (a : Fin n → ℝ) :
    exp (Matrix.diagonal fun i ↦ t * a i) =
      Matrix.diagonal (fun i ↦ exp (t * a i)) :=
  by
    rw [Matrix.exp_diagonal]
    rw [Pi.exp_def]

theorem exp_square_root (B : Matrix (Fin 2) (Fin 2) ℝ) :
    exp ((1 / 2 : ℝ) • B) ^ 2 = exp B := by
  have h : (2 : ℕ) • ((1 / 2 : ℝ) • B) = B := by
    rw [two_nsmul, ← add_smul]
    norm_num
  exact (Matrix.exp_nsmul 2 ((1 / 2 : ℝ) • B)).symm.trans (congrArg exp h)

theorem diagonal_no_square_root (C : Matrix (Fin 2) (Fin 2) ℝ) :
    C ^ 2 ≠ !![-2, 0; 0, -(1 / 2)] := by
  intro h
  have hc : C * !![-2, 0; 0, -(1 / 2)] = !![-2, 0; 0, -(1 / 2)] * C := by
    rw [← h, pow_two, Matrix.mul_assoc]
  have h01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X 0 1) hc
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hz : C 0 1 = 0 := by linarith
  have h00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X 0 0) h
  simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, hz] at h00
  nlinarith [sq_nonneg (C 0 0)]

theorem diagonal_not_exponential (B : Matrix (Fin 2) (Fin 2) ℝ) :
    exp B ≠ !![-2, 0; 0, -(1 / 2)] :=
  fun h ↦ diagonal_no_square_root _ ((exp_square_root B).trans h)

end Chapter20
end MatrixFlows

/-!
## 21. Orbit spaces and discrete symmetry

[Read chapter 21](books/SmoothManifolds.pdf#page=35)

A group action partitions a space into orbits. Give the set of orbits the quotient
topology, in which a set is open exactly when its preimage is open.

Theorem. If each fixed group element acts continuously, the projection to the orbit
space is an open quotient map. It carries second countability to the quotient.
Proof. Each action map has a continuous inverse given by the inverse element. The
preimage of the projection of an open set is a union of translates of that set, hence
open. Projecting a countable base therefore gives open sets. Given a point in a
quotient neighborhood, lift it and take a basic neighborhood contained in the
preimage. Its projection proves the basis property.

Exercise. In a connected topological group, show that a discrete normal subgroup is
central. Hint. Fix a subgroup element and vary the conjugating element continuously.
Solution. Normality keeps the conjugates in the subgroup. Its discrete topology forces
the continuous image of a connected space to be a singleton. Evaluating at the
identity identifies that singleton, so conjugation fixes the element. Multiplying
on the right gives commutation.

Scope. These are topological properties of orbit spaces and groups. Existence of
smooth quotient charts needs further hypotheses on the action.
-/

section Chapter21

theorem orbit_projection_open_quotient {G X : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] [ContinuousConstSMul G X] :
    IsOpenQuotientMap (Quotient.mk (MulAction.orbitRel G X)) :=
  MulAction.isOpenQuotientMap_quotientMk

theorem orbit_second_countable {G X : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] [ContinuousConstSMul G X] [SecondCountableTopology X] :
    SecondCountableTopology (Quotient (MulAction.orbitRel G X)) :=
  ContinuousConstSMul.secondCountableTopology

theorem discrete_normal_commutes {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [PreconnectedSpace G] (H : Subgroup G)
    [H.Normal] [DiscreteTopology H] (n : H) (g : G) :
    g * n.val = n.val * g := by
  let f : G → H := fun x ↦ ⟨x * n.val * x⁻¹, (inferInstance : H.Normal).conj_mem _ n.property x⟩
  have hc : Continuous f :=
    ((continuous_id.mul continuous_const).mul continuous_inv).subtype_mk _
  have he : f g = f 1 := hc.isConst_of_preconnectedSpace g 1
  have he' : g * n.val * g⁻¹ = n.val := by simpa [f] using congrArg Subtype.val he
  calc
    g * n.val = (g * n.val * g⁻¹) * g := by simp [mul_assoc]
    _ = n.val * g := by rw [he']

end Chapter21

/-!
## 22. Nondegeneracy and symplectic geometry

[Read chapter 22](books/SmoothManifolds.pdf#page=37)

A symplectic form is a closed two-form whose pairing is nondegenerate at every point.
Nondegeneracy means that a vector pairing to zero with every test vector must itself
vanish. A subspace is isotropic when all pairs of its vectors have pairing zero.

Lemma. Isotropy is equivalent to vanishing of the restricted form. Proof. Two elements
of the subspace carry their membership proofs. Conversely, package any two ambient
vectors satisfying membership as subspace elements and evaluate the restriction.

Theorem. If a form pulled back by a linear map A is nondegenerate, then A is injective.
Proof. A kernel vector maps to zero, so bilinearity makes every pulled-back pairing
with it zero. Nondegeneracy kills that vector. A trivial kernel gives injectivity.
Apply this argument separately to each differential for the manifold statement.

Workshop. Express preservation of the standard symplectic form as a matrix identity.
Hint. Put all position coordinates first, then all momentum coordinates. Solution.
With J the standard pairing matrix, transforming both vectors by Z replaces J with
the product of the transpose of Z, J and Z. Equality with J is the symplectic group
criterion. In the plane the same test reduces to preservation of signed area for
determinant one by chapter 15.

Scope. These results test pointwise nondegeneracy and linear preservation.
Closedness plays no role in the injectivity argument.
-/

section Symplectic
open scoped Matrix
section Chapter22

section Linear

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

theorem isotropic_iff_restriction_zero (φ : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (S : Submodule ℝ V) :
    (∀ u ∈ S, ∀ v ∈ S, φ u v = 0) ↔
      ∀ u v : S, φ u.val v.val = 0 := by
  constructor
  · intro h u v
    exact h u u.property v v.property
  · intro h u hu v hv
    exact h ⟨u, hu⟩ ⟨v, hv⟩

theorem injective_of_nondegenerate_pullback (A : V →ₗ[ℝ] W) (φ : W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (h : ∀ v : V, (∀ w : V, φ (A v) (A w) = 0) → v = 0) :
    Injective A := by
  apply (LinearMap.ker_eq_bot (f := A)).mp
  rw [Submodule.eq_bot_iff]
  intro v hv
  have hz : A v = 0 := hv
  exact h v (fun w ↦ by simp [hz])

end Linear

theorem mem_symplectic_group_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Z : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
    Z ∈ Matrix.symplecticGroup ι ℝ ↔ Zᵀ * Matrix.J ι ℝ * Z = Matrix.J ι ℝ :=
  SymplecticGroup.mem_iff'

section Manifold

variable {E F H K M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace K N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}

theorem manifold_differential_injective (f : M → N)
    (φ : (y : N) → TangentSpace J y →ₗ[ℝ] TangentSpace J y →ₗ[ℝ] ℝ)
    (h : ∀ x (v : TangentSpace I x),
      (∀ w : TangentSpace I x, φ (f x) (mfderiv I J f x v) (mfderiv I J f x w) = 0) →
        v = 0) :
    ∀ x, Injective (mfderiv I J f x) :=
  fun x ↦ injective_of_nondegenerate_pullback (mfderiv I J f x).toLinearMap (φ (f x)) (h x)

end Manifold

end Chapter22

theorem area_preserved_of_det_one {a b c d : ℝ} (h : a * d - b * c = 1)
    (u v : ℝ × ℝ) :
    signedArea (planeMap a b c d u) (planeMap a b c d v) = signedArea u v := by
  rw [signed_area_transform, h, one_mul]

end Symplectic

/-!
[Check the declaration index](books/SmoothManifolds.pdf#page=39)

-/

end MathBooks.SmoothManifolds
