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
public import Mathlib.Tactic.Abel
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

Reading routes. For a first pass, read chapters 1 to 5, then 8, 9 and 19. Follow
the parameter in the cover drawing through chapters 2 and 3. In chapter 5 switch the
axes. By chapter 19 a single coordinate change turns a family of orbits into lines.

For integration, read 1 to 4, then 10 to 18. For symmetry, read 1 to 4, 7 to 9, 15
and 19 to 22. Chapter 6 is an excursion into dimension and measure. In a workshop,
cover the hint and solution until you can name the first calculation to try.

Prerequisites. We use linear algebra, multivariable calculus and point-set topology.
The existence theorems use results about smooth cutoffs, dimension and differential
equations. Each use is identified where it occurs.

We use real scalars. A differential is a linear map between tangent spaces. A one-form
assigns a number to a tangent vector at a specified point. In Lean, I and J specify the local models,
∞ denotes smoothness of every finite order and mfderiv takes the manifold derivative.
The cases below spell out all extra conditions used in each argument.

Notation. For a map f from M to N, read mfderiv I J f x as a continuous linear map
from the tangent space at x to the tangent space at f(x). The next argument is a
vector at x. Read an arrow as a function type, and ∀ as “for every”. In the code,
a name in braces is an input that Lean can often infer from its use.

Exercise. Projection sends (u,v) to u. What is its kernel? What happens if we
double its output? Hint. Solve for a zero reading. Solution. The kernel consists of
the pairs (0,v). Doubling leaves this kernel unchanged since twice a real number
can vanish only if the number is zero. Chapter 4 returns to this example.
-/

open Function Set MeasureTheory
open scoped Manifold ContDiff

/-!
## 1. Coordinates that agree on overlaps

[Read chapter 1](books/SmoothManifolds.pdf#page=4)

A smooth manifold is a Hausdorff space with a countable base, covered by charts onto
open Euclidean sets. A chart is a homeomorphism on its domain. On overlaps the coordinate
changes must be smooth in both directions. The collection of charts is called an atlas.
Hausdorff means that distinct points have disjoint neighborhoods. A countable base
is a countable family of open sets from which all open sets arise by unions.

If a has domain U and b has domain V, the transition b ∘ a⁻¹ goes from a(U ∩ V)
to b(U ∩ V). On that source a⁻¹ lands in V, so applying b is legitimate. In Lean
an open partial homeomorphism carries functions on the whole ambient types. Its
inverse identities are guaranteed only on the specified source and target.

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

/-!
Workshop. A map of a street may give the same corner three different addresses.
Let p belong to the domains of three charts a, b and c. Starting at a(p), change to
b and then to c. Does this give the same answer as going straight to c?

Hint. Keep each inverse next to the map it cancels. The source of a transition is the
image under the first chart of the common domain, not its entire coordinate space.

Solution. The inverse of a takes a(p) to p. Thus the middle chart receives a point in
its source and its inverse recovers p from b(p). The final address is c(p), which is
also the direct answer. This is the cocycle identity on a triple overlap. Membership
in the source of c gives meaning to the final address. The cancellation itself needs
only membership for a and b, which is why the equality below has two hypotheses.

Example. Suppose the first address is x, the second is 2x+1 and the third is 3x−4.
The middle address u decodes to (u−1)/2. Substitution in the third address gives
3((2x+1−1)/2)−4 = 3x−4. Notice that the subtraction precedes the division.
-/

theorem transition_cocycle (a b c : OpenPartialHomeomorph M E) {p : M}
    (ha : p ∈ a.source) (hb : p ∈ b.source) :
    c (b.symm (b (a.symm (a p)))) = c (a.symm (a p)) := by
  rw [a.left_inv ha, b.left_inv hb]

theorem affine_addresses (x : ℝ) :
    3 * ((2 * x + 1 - 1) / 2) - 4 = 3 * x - 4 := by ring

end Charts

/-!
## 2. Smooth maps and observations

[Read chapter 2](books/SmoothManifolds.pdf#page=6)

A map is smooth if its expressions in local coordinates have continuous derivatives of
all orders. We choose charts around the input and its image, shrinking the input domain
until the map lands inside the output chart.

Theorem. A composite of smooth maps is smooth. Proof. Use the same intermediate chart
for the output of the first map and the input of the second. Its inverse cancels on the
overlap. More precisely, for charts a, b and c at x, f(x) and g(f(x)), compose
b ∘ f ∘ a⁻¹ with c ∘ g ∘ b⁻¹, in that order. On the common neighborhood b⁻¹ ∘ b
is the identity. The resulting expression is a composite of smooth maps of Euclidean variables,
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
Example. A camera follows the point (t,t²). What does a sensor measuring height see?
A map to a product is smooth when its two components are smooth. Here the first
component is the identity. Multiplying it by itself gives the second. Projection
onto height therefore yields the smooth function t ↦ t². This argument works at
the vertex too, where describing the horizontal coordinate by a square root would
force a choice of branch.

Exercise. Can height recover the parameter? Hint. Compare opposite times.
Solution. The heights at 1 and −1 are both 1, but the first coordinates differ.
Thus the sensor loses information even though the path keeps the parameter.
-/

noncomputable def parabola (t : ℝ) : ℝ × ℝ := (t, t ^ 2)

theorem parabola_smooth : ContDiff ℝ ∞ parabola := by
  unfold parabola
  fun_prop

theorem height_reading : ContDiff ℝ ∞ (fun t : ℝ ↦ (parabola t).2) := by
  exact contDiff_snd.comp parabola_smooth

theorem height_loses_time :
    (parabola 1).2 = (parabola (-1)).2 ∧ parabola 1 ≠ parabola (-1) := by
  norm_num [parabola]

/-!
## 3. Tangent vectors and the chain rule

[Read chapter 3](books/SmoothManifolds.pdf#page=8)

On a manifold without boundary, think of a tangent vector at x as a velocity.
Two curves through x represent the same
velocity when their coordinate derivatives agree. A change of coordinates acts on
velocities by its derivative. Since this action is linear, the velocities form a vector
space at x, denoted by TangentSpace I x. Indeed, the ordinary chain rule sends
equal velocities to equal velocities in a new chart. Applying the same argument
to the inverse transition proves the converse. Vector addition and scaling are
therefore independent of the chosen chart.

Theorem. For differentiable maps f and g, the differential of their composite sends v
first through the differential of f at x and then through that of g at f(x).

Proof. Write both coordinate maps as a constant term, a linear part and a remainder
of smaller order than the increment. In symbols, k = Ah + r(h), where the ratio of
the norm of r(h) to the norm of h tends to zero. Thus for small h we have
‖k‖ ≤ (‖A‖+1)‖h‖. Given ε positive, the second remainder at k has norm at most
ε‖k‖ near zero. This also holds at k = 0 since that remainder is zero there.
Substitution bounds it by ε(‖A‖+1)‖h‖. The remaining linear part is the composite in the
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

/-!
Workshop. Recover the tangent line on the cover without trusting the drawing.
At time t the displacement in time h is (h,2th+h²). After removing the linear
part h(1,2t), the error has size h². Dividing by the absolute value of h for
nonzero h gives a quantity tending to zero. This proves that the velocity is
(1,2t). At t = 1 the tangent has height 1+2(x−1) = 2x−1.

Exercise. On which side of that line does the curve lie? Hint. Complete the square.
Solution. Subtract the tangent height from x². The result is (x−1)², nonnegative
for every real x and zero precisely when x = 1. This is a global property of this
parabola. A derivative on its own describes only first-order behavior near a point.
-/

theorem parabola_velocity (t : ℝ) :
    HasDerivAt parabola (1, 2 * t) t := by
  have h := (hasDerivAt_id t).prodMk ((hasDerivAt_id t).pow 2)
  change HasDerivAt (fun x : ℝ ↦ (x, x ^ 2)) (1, 2 * t) t
  simpa [id] using h

theorem cover_velocity : HasDerivAt parabola (1, 2) 1 := by
  simpa using parabola_velocity 1

theorem tangent_gap (x : ℝ) :
    x ^ 2 - (2 * x - 1) = (x - 1) ^ 2 ∧
    2 * x - 1 ≤ x ^ 2 ∧ (x ^ 2 = 2 * x - 1 ↔ x = 1) := by
  have e : x ^ 2 - (2 * x - 1) = (x - 1) ^ 2 := by ring
  refine ⟨e, sub_nonneg.mp (e.symm ▸ sq_nonneg (x - 1)), ?_⟩
  rw [← sub_eq_zero, e, sq_eq_zero_iff, sub_eq_zero]

end Differential

/-!
## 4. Immersions, submersions and split differentials

[Read chapter 4](books/SmoothManifolds.pdf#page=10)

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

Definition. The support of a real function is the closure of the set where it
is nonzero. We use the smooth cutoff lemma in its local form. Inside a chart
around a point one can choose a smooth function with support contained in that
chart, identically one on a smaller neighborhood of the point. In Euclidean
coordinates one uses a bump on nested balls, restricting to the model when
necessary. Outside the support the function vanishes on a neighborhood.

Compact embedding theorem. Every compact Hausdorff smooth manifold with
finite-dimensional model admits a smooth closed embedding into some Euclidean space.
Proof. Cover the manifold by finitely many chart regions equipped with smooth cutoff
functions, each supported in its chart and equal to one on a smaller region, with the
smaller regions still covering. Record each cutoff value together with the local
coordinates multiplied by it, extending by zero outside its chart. Each block (ρ,ρψ) is smooth there because
every point outside the chart has a neighborhood disjoint from the support of ρ. At any point choose
a region where the cutoff is locally one. This block recovers the chart coordinates
and has injective differential. Any other point with the same record has cutoff one
there too, hence agrees in that chart. Compactness makes the continuous injection a
closed embedding. Indeed, every closed subset of the source is compact, so its
image is compact and hence closed in the Hausdorff target. Lean invokes the library construction of this finite cover and map.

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
Workshop. What is lost under a projection? For a splitting BA = id, write each
w as A(v)+k with B(k)=0. The kernel of B is the set of vectors sent to zero.
Try first with the horizontal inclusion and the projection. The vector (3,5)
splits into (3,0) and (0,5). The second term is invisible to the projection.

Hint. Apply B before solving for the unknowns.

Solution. Any proposed decomposition forces B(w)=B(A(v))+B(k)=v. Subtracting
A(B(w)) then forces k. Conversely B sends the difference w−A(B(w)) to zero,
so both candidates work. This proves existence and uniqueness. In particular
A followed by B preserves every input, while B followed by A can throw away
an entire direction. The two maps play different roles in the embedding theorem.
-/

theorem scaled_projection_kernel (p : ℝ × ℝ) :
    (2 * p.1 = 0 ↔ p.1 = 0) := by simp

theorem split_decomposition {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (A : V →ₗ[ℝ] W) (B : W →ₗ[ℝ] V)
    (h : ∀ v, B (A v) = v) (w : W) :
    ∃! z : V × W, w = A z.1 + z.2 ∧ B z.2 = 0 := by
  refine ⟨(B w, w - A (B w)), ?_, ?_⟩
  · simp [map_sub, h]
  · rintro ⟨v, k⟩ ⟨e, hk⟩
    change w = A v + k at e
    change B k = 0 at hk
    subst w
    simp [map_add, h, hk]

/-!
## 5. Straightening a graph

[Read chapter 5](books/SmoothManifolds.pdf#page=13)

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

Scope. This is a global chart of the plane for graphs. For chapter 19, first
swap the axes and write x as a smooth function of y.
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
Example. Apply the chart to the point (2,5) and the graph y=x². The new
coordinates are (2,1). A height of one measures vertical displacement, which
need not be the shortest distance to the graph.

Workshop. In chapter 19 the level equation is 2x−y²=c. Here y is the free
variable. Swap the roles of the axes and take f(y)=(c+y²)/2. Then
2(x−f(y)) equals 2x−y²−c by expansion. Hence the level c is exactly the zero
slice in the swapped graph chart. This also explains the factor two in the
label used later.

Exercise. Can the whole level be a graph of y over x? Hint. Try the heights
1 and −1. Solution. Both give x=(c+1)/2, yet their heights differ. A single
function of x would have to assign both values to this same input.
-/

theorem sample_height : (5 : ℝ) - 2 ^ 2 = 1 := by norm_num

theorem swapped_height (x y c : ℝ) :
    2 * (x - (c + y ^ 2) / 2) = 2 * x - y ^ 2 - c := by ring

theorem swapped_graph_iff (x y c : ℝ) :
    2 * x - y ^ 2 = c ↔ x = (c + y ^ 2) / 2 := by
  constructor <;> intro h <;> linarith

theorem two_heights (c : ℝ) :
    ∃ x y z : ℝ, 2 * x - y ^ 2 = c ∧ 2 * x - z ^ 2 = c ∧ y ≠ z := by
  refine ⟨(c + 1) / 2, 1, -1, ?_, ?_, ?_⟩ <;> norm_num <;> ring

/-!
## 6. Why a smooth curve misses most of space

[Read chapter 6](books/SmoothManifolds.pdf#page=15)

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

/-!
Workshop. Could a continuously differentiable path fill a plane? An open set
is a set that contains a ball around each of its points. A set is dense if
every nonempty open set meets it. In the dimension bound above, the complement
meets every nonempty open target set. In particular it meets the whole target,
which contains zero. A point in that intersection has no preimage. This proves
failure of surjectivity, even if the image itself happens to be dense.

Exercise. Is the strict inequality essential? Hint. Keep source and target
equal. Solution. The identity on the real line is smooth and every real number
is its own preimage. The equality case therefore cannot be included just by
changing the dimension inequality. The next two statements separate the
general obstruction from this example.
-/

omit [FiniteDimensional ℝ F] in
theorem lower_dimension_not_onto {f : E → F} (hf : ContDiff ℝ 1 f)
    (hd : finrank ℝ E < finrank ℝ F) : ¬ Surjective f := by
  intro h
  obtain ⟨y, hy⟩ := (dense_complement_of_smooth_range hf hd).nonempty
  exact hy (h y)

theorem equal_dimension_example :
    ContDiff ℝ ∞ (fun x : ℝ ↦ x) ∧ Surjective (fun x : ℝ ↦ x) :=
  ⟨contDiff_id, fun x ↦ ⟨x, rfl⟩⟩

end LowerDimensionalImages

end Chapter06
end ImageBounds

/-!
## 7. Translation in a Lie group

[Read chapter 7](books/SmoothManifolds.pdf#page=18)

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
Workshop. Move from p to q and then from q to r. Write T(p,q)=qp⁻¹ for the
transporter. Which product of transporters takes p to r?

Hint. The first map acts closest to p.

Solution. Acting on the left gives T(q,r)T(p,q) = (rq⁻¹)(qp⁻¹).
Associativity places q⁻¹ next to q, leaving rp⁻¹. No two factors exchange
places. A useful check is to set r=p. The composite must be the identity,
even when the elements fail to commute.
-/

theorem transport_composition {G : Type*} [Group G] (p q r : G) :
    (r * q⁻¹) * (q * p⁻¹) = r * p⁻¹ := by simp [mul_assoc]

theorem transport_return {G : Type*} [Group G] (p q : G) :
    (p * q⁻¹) * (q * p⁻¹) = 1 := by
  rw [transport_composition, mul_inv_cancel]

/-!
## 8. Vector fields as derivations

[Read chapter 8](books/SmoothManifolds.pdf#page=20)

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

/-!
Workshop. Test the Jacobi identity on an arbitrary function f. Add the three
brackets of X with the bracket of Y and Z, cycling X, Y, Z in that order.
Why does every term disappear?

Hint. Expand from the outer bracket and use linearity on each difference.

Solution. The first summand gives XYZf−XZYf−YZXf+ZYXf, with composition read
from right to left. Cycling produces YZXf−YXZf−ZXYf+XZYf and then
ZXYf−ZYXf−XYZf+YXZf. The six words each occur once with either sign.
Because f was arbitrary the operator sum is zero. Only linearity was used.
The product rule was needed earlier to stay inside the class of derivations.
-/

theorem bracket_jacobi (X Y Z : A →ₗ[ℝ] A) :
    bracket X (bracket Y Z) + bracket Y (bracket Z X) +
      bracket Z (bracket X Y) = 0 := by
  ext f
  simp only [bracket, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, map_sub, LinearMap.zero_apply]
  abel

end Derivations

/-!
## 9. A flow with curved orbits

[Read chapter 9](books/SmoothManifolds.pdf#page=22)

An integral curve has velocity equal to the field at its current position. A flow
assigns to time t the motion along these curves for t units of time.

Theorem. On a Hausdorff manifold without boundary, a continuously differentiable
field admits a global integral curve from every point if the same positive local
existence time works at every point.

Theorem. For the same regularity of the field and the same manifold assumptions,
take any integral curve already defined on the real line. It is either periodic
with a positive period or injective, exclusively. This second statement does
not require a uniform time for other initial points.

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

Scope. Only the existence theorem assumes a uniform positive time. The explicit polynomial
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
Exercise. Can the polynomial flow return to its starting point at a later time?
Can we undo a time step? Hint. Read the second coordinate before the first.

Solution. At times s and t the second coordinates are y+s and y+t.
If these agree, cancellation gives s=t. Thus every orbit is injectively
parametrized. To undo a step t, apply the step −t. The addition law combines
the two steps into one of length zero, which fixes the starting point.
Changing t to −t gives the inverse in the other order as well.

Example. Starting at (0,0) and running for two units gives (2,2).
Running backward from there brings the point to (0,0). The horizontal motion
depends on the evolving height, so using the initial velocity for the whole
two units would miss the horizontal displacement.
-/

theorem shear_time_injective (p : ℝ × ℝ) :
    Injective (fun t : ℝ ↦ shearFlow t p) := by
  intro s t e
  have h : p.2 + s = p.2 + t := congrArg Prod.snd e
  exact add_left_cancel h

theorem shear_reverse (p : ℝ × ℝ) (t : ℝ) :
    shearFlow (-t) (shearFlow t p) = p ∧ shearFlow t (shearFlow (-t) p) = p := by
  rw [← shearFlow_add, ← shearFlow_add, neg_add_cancel, add_neg_cancel, shearFlow_zero]
  exact ⟨rfl, rfl⟩

theorem shear_two : shearFlow 2 (0, 0) = (2, 2) := by
  norm_num [shearFlow]

/-!
## 10. Changing frames in a vector bundle

[Read chapter 10](books/SmoothManifolds.pdf#page=25)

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

/-!
Workshop. Two frames report different coordinate vectors. How can an instrument
return the same reading? Use an intrinsic linear functional φ on the fiber V.
If a encodes vectors in W, its instrument on W must be φ after the inverse of a.

Hint. Change both the instrument and its input.

Solution. Start with coordinates w in frame a. The new vector in frame b is
b(a⁻¹(w)). The new instrument decodes with b⁻¹ before applying φ. Cancelling
the middle pair leaves φ(a⁻¹(w)), exactly the original reading. This calculation
explains why the direction of a change on the dual space reverses. It will
become the definition of a pullback in the next chapter.
-/

theorem frame_reading (a b : V ≃ₗ[ℝ] W) (φ : V →ₗ[ℝ] ℝ) (w : W) :
    (φ.comp b.symm.toLinearMap) (b (a.symm w)) =
      (φ.comp a.symm.toLinearMap) w := by
  change φ (b.symm (b (a.symm w))) = φ (a.symm w)
  rw [b.symm_apply_apply]

end Frames

/-!
## 11. Pulling back a covector

[Read chapter 11](books/SmoothManifolds.pdf#page=27)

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

/-!
Workshop. Suppose a velocity v lies in the kernel of the differential of f at x.
Show that every measurement pulled back along f reads zero on v. Conversely,
if even one pulled-back measurement reads a nonzero number, what can we say?

Hint. Evaluate the definition before using a chain rule.

Solution. The reading is φ at f(x) applied to the pushed velocity. By assumption
this input is zero and the functional is linear, so its value is zero. A nonzero
reading contradicts that conclusion, hence the pushed velocity must be nonzero.
No smooth variation of the instrument from point to point was used. We assume
differentiability at x to give the differential its geometric meaning.
-/

theorem pullback_on_kernel {f : M → N} {x : M}
    (_hf : MDifferentiableAt I J f x) (φ : CovectorField J N)
    (v : TangentSpace I x) (h : mfderiv I J f x v = 0) :
    pullCovector (I := I) (J := J) f φ x v = 0 := by
  change φ (f x) (mfderiv I J f x v) = 0
  rw [h, map_zero]

theorem detected_velocity {f : M → N} {x : M}
    (hf : MDifferentiableAt I J f x) (φ : CovectorField J N)
    (v : TangentSpace I x) (h : pullCovector (I := I) (J := J) f φ x v ≠ 0) :
    mfderiv I J f x v ≠ 0 :=
  fun e ↦ h (pullback_on_kernel hf φ v e)

end Chapter11

/-!
## 12. Recovering a symmetric tensor from diagonal data

[Read chapter 12](books/SmoothManifolds.pdf#page=30)

A covariant tensor of order two is a bilinear real-valued form B on a tangent space.
It is symmetric if swapping arguments leaves its value unchanged. Put q(v) equal
to B(v,v). A tensor field provides one such B at each base point. Here we
fix the point throughout and vary just the tangent vectors.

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

/-!
Counterexample. What disappears if we drop symmetry? On the plane let A(u,v)
equal the first coordinate of u times the second of v, minus the second of u
times the first of v. Each term is linear in either slot for fixed other input.

Proof. The diagonal is zero by commutativity of multiplication. Yet A on the
ordered coordinate vectors is one. Thus A and the zero tensor have identical
diagonals but are different tensors. In chapter 15 this hidden quantity returns
as signed area.
-/

noncomputable def skewTensor : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.fst ℝ ℝ ℝ).smulRight (LinearMap.snd ℝ ℝ ℝ) -
    (LinearMap.snd ℝ ℝ ℝ).smulRight (LinearMap.fst ℝ ℝ ℝ)

theorem diagonal_loses_skew_part :
    (∀ v, skewTensor v v = 0) ∧ skewTensor ≠ 0 := by
  constructor
  · intro v
    change v.1 * v.2 - v.2 * v.1 = 0
    ring
  · intro h
    have e := congrArg (fun B : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) →ₗ[ℝ] ℝ ↦
      B (1, 0) (0, 1)) h
    change (1 : ℝ) * 1 - 0 * 0 = 0 at e
    norm_num at e

end Polarization

/-!
## 13. Positive metrics and steepest ascent

[Read chapter 13](books/SmoothManifolds.pdf#page=32)

A Riemannian metric assigns a positive definite symmetric bilinear form smoothly
to each tangent space. Pulling it back means applying a differential to both input
vectors before measuring them. Positive definiteness means that the pairing
of each nonzero vector with itself is strictly positive. The kernel of a
linear map consists of the vectors that it sends to zero.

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

Scope. The positivity test uses only diagonal positivity and the pointwise linear
maps supplied by mfderiv. Smooth variation and symmetry are separate assumptions
for a metric. The optimization starts with a given gradient.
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

/-!
Exercise. Could two distinct unit vectors attain the maximum for nonzero g?
At g equal to zero, what readings do all directions give?

Hint. Measure the squared distance to the normalized gradient.

Solution. Write w for g divided by its norm. Its norm is one. A maximizing
unit vector v has inner product with g equal to the norm of g, hence inner
product one with w. Expanding the squared distance gives 1 − 2 + 1 = 0.
A vector of norm zero vanishes, so v equals w. For the zero gradient every
inner product is zero. This last assertion needs no unit vector to exist.
-/

theorem unique_steepest_direction {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {g v : V} (hg : g ≠ 0) (hv : ‖v‖ = 1) (hm : ⟪v, g⟫ = ‖g‖) :
    v = ‖g‖⁻¹ • g := by
  have hn := norm_ne_zero_iff.mpr hg
  have hw : ‖‖g‖⁻¹ • g‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg g)),
      inv_mul_cancel₀ hn]
  have h : ‖v - ‖g‖⁻¹ • g‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hv, hw, real_inner_smul_right, hm, inv_mul_cancel₀ hn]
    norm_num
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h))

theorem zero_gradient_reading {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (v : V) :
    ⟪v, (0 : V)⟫ = 0 := inner_zero_right _

end Chapter13
end MetricCalculations

/-!
## 14. Differential forms and loss of information

[Read chapter 14](books/SmoothManifolds.pdf#page=35)

An alternating k-form at a point is a multilinear function of k tangent vectors
which vanishes whenever two inputs agree. Pullback sends the entire list of inputs
through the differential before evaluating the form. A field in this chapter
assigns one such continuous map to each base point. Its continuity concerns
the vector arguments. To obtain a smooth differential form one must also
require that the coefficients in local coordinates vary smoothly.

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

/-!
Workshop. Suppose a differentiable map f has a differentiable section s,
meaning that f after s is the identity on the target. Recover a target
form from its pullback by f using only these two maps.

Hint. Pull back twice and keep track of the order.

Solution. Pull the observed form back along s. The composition law replaces
the two pullbacks by one along f after s, and the identity law returns the
original field. Consequently equal observations force equal fields.
For a projection and a section this says to test on the selected slice.
-/

theorem section_recovers_form {f : M → N} {s : N → M}
    (hf : MDifferentiable I J f) (hs : MDifferentiable J I s)
    (h : f ∘ s = id) (φ : FormField J N k) :
    pullForm (I := J) (J := I) s (pullForm (I := I) (J := J) f φ) = φ := by
  rw [← pullForm_comp hs hf, h, pullForm_id]

theorem section_pullback_injective {f : M → N} {s : N → M}
    (hf : MDifferentiable I J f) (hs : MDifferentiable J I s)
    (h : f ∘ s = id) :
    Injective (pullForm (I := I) (J := J) (k := k) f) := by
  intro φ η e
  exact (section_recovers_form hf hs h φ).symm.trans
    ((congrArg (pullForm (I := J) (J := I) s) e).trans
      (section_recovers_form hf hs h η))

end Chapter14

/-!
## 15. Orientation and signed area

[Read chapter 15](books/SmoothManifolds.pdf#page=38)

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

Scope. These are pointwise tests in one oriented plane. A global orientation
requires compatible choices across coordinate neighborhoods.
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
Exercise. Give a test on just one pair of vectors for the collapse of every
signed area. Why must the tested pair have nonzero area?

Hint. Try the ordered coordinate vectors, then try two zero vectors.

Solution. Their areas before transformation are one and zero respectively.
The first test reads off the determinant itself. If this vanishes, the
transformation law gives zero on every pair. The second test always gives
zero, so it cannot distinguish a singular map from the identity. More
generally, the transformation law multiplies any initial area of zero
by the determinant and still gives zero.
-/

theorem area_basis_test (a b c d : ℝ) :
    signedArea (planeMap a b c d (1, 0)) (planeMap a b c d (0, 1)) = 0 ↔
      ∀ u v, signedArea (planeMap a b c d u) (planeMap a b c d v) = 0 := by
  constructor
  · intro h u v
    rw [signed_area_transform] at h ⊢
    simp [signedArea] at h
    rw [h, zero_mul]
  · exact fun h ↦ h (1, 0) (0, 1)

theorem zero_area_stays_zero (a b c d : ℝ) {u v : ℝ × ℝ} (h : signedArea u v = 0) :
    signedArea (planeMap a b c d u) (planeMap a b c d v) = 0 := by
  rw [signed_area_transform, h, mul_zero]

theorem zero_pair_test (a b c d : ℝ) :
    signedArea (planeMap a b c d (0, 0)) (planeMap a b c d (0, 0)) = 0 := by
  exact zero_area_stays_zero a b c d (by simp [signedArea])

/-!
## 16. Integrating an exact one-form

[Read chapter 16](books/SmoothManifolds.pdf#page=41)

A one-form is exact if it is the differential of a globally defined real function u.
To integrate it along a path, pull the form back to the parameter line, evaluate at
the unit velocity and integrate the resulting scalar function over the oriented interval.

Theorem. For a differentiable path and potential, if the resulting function is
interval integrable, the integral is the final potential minus the initial potential.

Proof. Chapter 11 identifies the pulled-back one-form with the differential of the
composite potential along the path. On the real line its value at one is the ordinary
derivative. Apply the fundamental theorem of calculus with the stated integrability
hypothesis. This also handles parameters in decreasing order. In the formal
statement the paths and the potential are differentiable on their full
domains. Integrability is required only on the indicated interval.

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

/-!
Workshop. Two paths need not have the same speed, image or parameter
interval. What forces their integrals of a common exact one-form to agree?

Hint. Match the starting points and the finishing points separately.

Solution. Apply the endpoint formula twice, once on each interval. Replacing
the endpoints of the first path by the matched endpoints of the second gives
the same difference of potential values. No reparametrization is needed.
Each path must satisfy its own integrability hypothesis.
-/

theorem exact_path_independence {γ η : ℝ → M} {u : M → ℝ} (a b c d : ℝ)
    (hγ : MDifferentiable 𝓘(ℝ, ℝ) I γ) (hη : MDifferentiable 𝓘(ℝ, ℝ) I η)
    (hu : MDifferentiable I 𝓘(ℝ, ℝ) u)
    (h₁ : IntervalIntegrable
      (fun t ↦ pullCovector (I := 𝓘(ℝ, ℝ)) (J := I) γ (mvfderiv I u) t (unitVelocity t))
      volume a b)
    (h₂ : IntervalIntegrable
      (fun t ↦ pullCovector (I := 𝓘(ℝ, ℝ)) (J := I) η (mvfderiv I u) t (unitVelocity t))
      volume c d)
    (hstart : γ a = η c) (hfinish : γ b = η d) :
    (∫ t in a..b, pullCovector (I := 𝓘(ℝ, ℝ)) (J := I) γ
      (mvfderiv I u) t (unitVelocity t)) =
    (∫ t in c..d, pullCovector (I := 𝓘(ℝ, ℝ)) (J := I) η
      (mvfderiv I u) t (unitVelocity t)) := by
  rw [integral_exact_covector a b hγ hu h₁, integral_exact_covector c d hη hu h₂,
    hstart, hfinish]

end Integrals

/-!
## 17. Closed forms modulo exact forms

[Read chapter 17](books/SmoothManifolds.pdf#page=44)

Place three consecutive spaces of forms in a row with linear differentials d₀ and d₁.
A form in the middle space is closed when d₁ kills it and exact when it comes from
d₀. For a cochain complex d₁ after d₀ is zero, so every exact form is closed.
Cohomology identifies two closed forms when their difference is exact.
A class is the set of all representatives related by this rule. The zero
class consists of the exact forms that are closed. For a general pair of
linear maps the intersection of range and kernel is still a subspace, even
if the entire range fails to lie in the kernel. We quotient by this
intersection. Only for a complex do we call this the usual cohomology.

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

Scope. All quotient calculations are linear algebra. The cochain condition
is tested separately. The construction of an exterior derivative is outside
these calculations.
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

/-!
Proposition. The composite differential vanishes exactly when the range of
the first map lies in the kernel of the second. For any two closed vectors,
their classes agree exactly when their difference is exact.

Proof. Test the composite on a vector a. The result is zero precisely when
its intermediate value belongs to the kernel. These intermediate values
exhaust the range. For equality of classes subtract the representatives.
The quotient map is linear, so the zero-class criterion applies.

Example. Send a real number t to (t,0) and take the next map to be zero.
Every pair is closed. Two pairs (x,y) and (u,v) represent the same class
precisely when y equals v. Indeed, the second coordinate of an exact
difference must be zero. Conversely when y equals v, the first coordinate
difference x − u gives a preimage. Thus the quotient remembers the height.
-/

theorem cochain_condition (d₀ : A →ₗ[ℝ] B) (d₁ : B →ₗ[ℝ] C) :
    d₁.comp d₀ = 0 ↔ LinearMap.range d₀ ≤ ker d₁ := by
  constructor
  · intro h
    rintro _ ⟨a, rfl⟩
    exact LinearMap.congr_fun h a
  · intro h
    ext a
    exact h (show d₀ a ∈ LinearMap.range d₀ from ⟨a, rfl⟩)

theorem classes_equal_iff (d₀ : A →ₗ[ℝ] B) (d₁ : B →ₗ[ℝ] C) (z w : ker d₁) :
    (boundaries d₀ d₁).mkQ z = (boundaries d₀ d₁).mkQ w ↔
      ∃ a, d₀ a = z.val - w.val := by
  rw [← sub_eq_zero, ← map_sub, class_eq_zero_iff_exact]
  rfl

theorem classes_in_plane (x y u v : ℝ) :
    let d₀ := LinearMap.inl ℝ ℝ ℝ
    let d₁ : (ℝ × ℝ) →ₗ[ℝ] ℝ := 0
    (boundaries d₀ d₁).mkQ ⟨(x, y), by simp [d₁]⟩ =
      (boundaries d₀ d₁).mkQ ⟨(u, v), by simp [d₁]⟩ ↔ y = v := by
  dsimp only
  rw [classes_equal_iff]
  change (∃ a : ℝ, (a, (0 : ℝ)) = (x - u, y - v)) ↔ y = v
  constructor
  · rintro ⟨a, h⟩
    exact sub_eq_zero.mp (congrArg Prod.snd h).symm
  · intro h
    exact ⟨x - u, by rw [h, sub_self]⟩

end Chapter17

/-!
## 18. Periods and the comparison map

[Read chapter 18](books/SmoothManifolds.pdf#page=47)

A period is the integral of a closed form over a cycle. A cycle has zero boundary.
A boundary is a cycle obtained as the boundary of a chain in the next dimension.
Homology records cycles up to addition of boundaries. A chain here is a
formal linear combination of geometric pieces, with the boundary operation
extended linearly. In the descent argument C denotes the cycle space, D the
space of chains one degree higher and evaluate a linear functional on C.
The dual of a vector space is the space of all real linear functionals on it.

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

Scope. Descent assumes the Stokes identity. Detection assumes a comparison
isomorphism or, in the final test, a linear injection. Constructing these
geometric inputs is a separate problem.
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

/-!
Counterexample. On a two-dimensional cycle space let a functional read the
second coordinate. It gives zero on every horizontal cycle but gives one on
the vertical unit cycle. Vanishing on a family without the spanning condition
can therefore hide a nonzero functional.

Exercise. Can we compare two classes without knowing that every functional
is realized by a class?

Hint. Apply the kernel argument to the difference of the two functionals.

Solution. If the readings agree on each cycle in a spanning family, the
difference vanishes on the span, hence everywhere. The two functionals
are equal. Injectivity alone now identifies their classes. The reverse
implication follows by substitution. The test only needs a linear injection.
-/

theorem horizontal_cycles_miss_height :
    (∀ x : ℝ, (LinearMap.snd ℝ ℝ ℝ) (x, 0) = 0) ∧
      (LinearMap.snd ℝ ℝ ℝ) (0, 1) = 1 :=
  ⟨fun _ ↦ rfl, rfl⟩

theorem periods_determine_class {H K ι : Type*}
    [AddCommGroup H] [Module ℝ H] [AddCommGroup K] [Module ℝ K]
    (periods : K →ₗ[ℝ] (H →ₗ[ℝ] ℝ)) (hinj : Injective periods)
    (cycles : ι → H) (hspan : Submodule.span ℝ (Set.range cycles) = ⊤)
    (φ ψ : K) :
    φ = ψ ↔ ∀ i, periods φ (cycles i) = periods ψ (cycles i) := by
  constructor
  · rintro rfl i
    rfl
  · intro h
    have hk : Submodule.span ℝ (Set.range cycles) ≤
        LinearMap.ker (periods φ - periods ψ) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact sub_eq_zero.mpr (h i)
    apply hinj
    ext z
    apply sub_eq_zero.mp
    exact hk (show z ∈ Submodule.span ℝ (Set.range cycles) by rw [hspan]; trivial)

end Chapter18

/-!
## 19. A foliation by trajectories

[Read chapter 19](books/SmoothManifolds.pdf#page=50)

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

Scope. A single global coordinate change straightens this particular planar
field. General distributions may require several charts.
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
Workshop. Relate the chart here to the graph coordinates of chapter 5.
What is the motion in the new coordinates? Can two times take p to the
same point q?

Hint. Swap the roles of the axes. Use y as the parameter and x as the
height. Compare x with the function sending y to half its square.

Solution. Twice the height above that graph is the label. The leaf of
label c is the graph x = (c + y²)/2 over the y-axis. The flow leaves c
unchanged and adds time to y, hence it becomes translation. If the labels
agree, the same-leaf criterion gives a time, and the equation q₂ = p₂ + t
forces t = q₂ − p₂. This also proves uniqueness.

Example. From (1,0) travel for two units of time. The image is (3,2).
Both points have label two, and the flow in chart coordinates sends (2,0)
to (2,2).
-/

theorem label_as_graph_height (x y : ℝ) :
    leafLabel (x, y) = 2 * (x - y ^ 2 / 2) := by
  dsimp [leafLabel]
  ring

theorem flow_in_leaf_chart (t : ℝ) (p : ℝ × ℝ) :
    leafChart (shearFlow t p) = (leafLabel p, p.2 + t) := by
  unfold leafChart
  rw [flow_preserves_label]
  rfl

theorem unique_travel_time (p q : ℝ × ℝ) (h : leafLabel p = leafLabel q) :
    ∃! t : ℝ, shearFlow t p = q := by
  obtain ⟨t, ht⟩ := (same_leaf_iff p q).mp h
  refine ⟨t, ht, ?_⟩
  intro s hs
  have he := congrArg Prod.snd (hs.trans ht.symm)
  exact add_left_cancel (show p.2 + s = p.2 + t from he)

theorem travel_from_vertex :
    shearFlow 2 (1, 0) = (3, 2) ∧ leafChart (1, 0) = (2, 0) ∧
      leafChart (3, 2) = (2, 2) := by
  norm_num [shearFlow, leafChart, leafLabel]

/-!
## 20. The exponential map and a missing matrix

[Read chapter 20](books/SmoothManifolds.pdf#page=53)

For a real matrix B the exponential is the sum of its powers divided by their
factorials, beginning with the identity. A matrix square root of M is a
matrix C satisfying C² = M. Its entries need not be roots of individual
entries of M. For commuting inputs the exponential of a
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

/-!
Exercise. How much of the obstruction survives for a general diagonal
matrix with entries a and d? What goes wrong if the entries agree?

Hint. Factor the equation for the upper right entry rather than dividing
before checking which numbers can be zero.

Solution. Assume a is negative and differs from d. A hypothetical square
root C commutes with the diagonal matrix. Hence its upper right entry
times d − a vanishes. The second factor is nonzero, so the upper right
entry vanishes. The first diagonal entry of the square must now be a
nonnegative square, contradicting a being negative. For equal entries
the cancellation fails. In fact a quarter turn squares to the negative
identity. This example tests the square-root obstruction alone.
-/

theorem negative_distinct_no_root {a d : ℝ} (ha : a < 0) (hne : a ≠ d)
    (C : Matrix (Fin 2) (Fin 2) ℝ) : C ^ 2 ≠ !![a, 0; 0, d] := by
  intro h
  have hc : C * !![a, 0; 0, d] = !![a, 0; 0, d] * C := by
    rw [← h, pow_two, Matrix.mul_assoc]
  have h01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X 0 1) hc
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hz : C 0 1 = 0 := by
    have hp : C 0 1 * (d - a) = 0 := by linarith
    exact (mul_eq_zero.mp hp).resolve_right (sub_ne_zero.mpr hne.symm)
  have h00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X 0 0) h
  simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, hz] at h00
  nlinarith [sq_nonneg (C 0 0)]

theorem negative_distinct_not_exponential {a d : ℝ} (ha : a < 0) (hne : a ≠ d)
    (B : Matrix (Fin 2) (Fin 2) ℝ) : exp B ≠ !![a, 0; 0, d] :=
  fun h ↦ negative_distinct_no_root ha hne _ ((exp_square_root B).trans h)

theorem quarter_turn_square :
    (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 = !![-1, 0; 0, -1] := by
  apply Matrix.ext
  simp [Fin.forall_fin_two, pow_two, Matrix.mul_apply, Fin.sum_univ_two]

end Chapter20
end MatrixFlows

/-!
## 21. Orbit spaces and discrete symmetry

[Read chapter 21](books/SmoothManifolds.pdf#page=56)

A group action partitions a space into orbits. Give the set of orbits the quotient
topology, in which a set is open exactly when its preimage is open. An orbit
consists of all translates of one point. The projection takes each point
to its orbit. A space is second countable if some countable collection of
open sets forms a base, meaning every open set is a union of those sets.

Theorem. If each fixed group element acts continuously, the projection to the orbit
space is an open quotient map. It carries second countability to the quotient.
Proof. Each action map has a continuous inverse given by the inverse element. The
preimage of the projection of an open set is a union of translates of that set, hence
open. Projecting a countable base therefore gives open sets. Given a point in a
quotient neighborhood, lift it and take a basic neighborhood contained in the
preimage. Its projection proves the basis property.

Exercise. In a connected topological group, show that a discrete normal subgroup is
central. Here normality means closure under conjugation by group elements,
discreteness means every singleton is open in the subgroup, and centrality
means that each subgroup element commutes with the whole group.

Hint. Fix a subgroup element and vary the conjugating element continuously.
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

/-!
Workshop. How can we test equality of two points in the orbit space
without constructing a fundamental domain? Apply the test to a group
acting on itself by left multiplication.

Hint. Write down a group element carrying the second point to the first.

Solution. Two classes coincide precisely when their representatives are
related. Here this means that the first representative is a translate of
the second. For group elements x and y the multiplier x times the inverse
of y sends y to x. Every pair of representatives therefore gives the same
class. The quotient has one point, represented by the identity.
-/

theorem orbit_classes_equal {G X : Type*} [Group G] [MulAction G X] (x y : X) :
    Quotient.mk (MulAction.orbitRel G X) x = Quotient.mk (MulAction.orbitRel G X) y ↔
      ∃ g : G, g • y = x := by
  constructor
  · intro h
    exact MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact h))
  · intro h
    exact Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr h))

theorem left_translation_quotient {G : Type*} [Group G] (x y : G) :
    Quotient.mk (MulAction.orbitRel G G) x = Quotient.mk (MulAction.orbitRel G G) y := by
  apply (orbit_classes_equal (G := G) x y).mpr
  refine ⟨x * y⁻¹, ?_⟩
  change x * y⁻¹ * y = x
  rw [mul_assoc, inv_mul_cancel, mul_one]

end Chapter21

/-!
## 22. Nondegeneracy and symplectic geometry

[Read chapter 22](books/SmoothManifolds.pdf#page=58)

A symplectic form is a closed two-form whose pairing is nondegenerate at every point.
Nondegeneracy means that a vector pairing to zero with every test vector must itself
vanish. A subspace is isotropic when all pairs of its vectors have pairing zero.
Closedness means that the exterior derivative of the form vanishes, as in
chapter 17. To test nondegeneracy we can fix a base point and work entirely
in one tangent space.

Lemma. Isotropy is equivalent to vanishing of the restricted form. Proof. Two elements
of the subspace carry their membership proofs. Conversely, package any two ambient
vectors satisfying membership as subspace elements and evaluate the restriction.

Theorem. If a form pulled back by a linear map A is nondegenerate, then A is injective.
Proof. A kernel vector maps to zero, so bilinearity makes every pulled-back pairing
with it zero. Nondegeneracy kills that vector. A trivial kernel gives injectivity.
Apply this argument separately to each differential for the manifold statement.

Workshop. Express preservation of the standard symplectic form as a matrix identity.
Hint. Put all position coordinates first, then all momentum coordinates. Solution.
Mathlib puts the negative identity in the upper right block of J and the
identity in the lower left. Thus the pairing of (q,p) with (r,s) is the
dot product of p and r minus that of q and s. Transforming both vectors by
Z replaces J with the product of the transpose of Z, J and Z. Equality
with J is the symplectic group criterion. In the plane the pairing is the
negative of the signed area of chapter 15. Changing the sign of J negates
both sides of the test, leaving the same preserving matrices.

Scope. These results test pointwise nondegeneracy and linear preservation.
Closedness plays no role in the injectivity argument. The matrix membership
criterion uses the library definition of the symplectic group.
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

theorem alternate_symplectic_sign {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Z : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
    Z ∈ Matrix.symplecticGroup ι ℝ ↔ Zᵀ * (-Matrix.J ι ℝ) * Z = -Matrix.J ι ℝ := by
  rw [mem_symplectic_group_iff, mul_neg, neg_mul, neg_inj]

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

/-!
Counterexample. In chapter 13 injectivity was sufficient to preserve
positivity. Does it suffice here to preserve nondegeneracy?

Hint. Test the horizontal inclusion of the real line into the plane.

Solution. The plane pairing is nondegenerate. Pairing (x,y) first with
(0,1) and then with (1,0) reads off x and −y. But the horizontal inclusion
is injective and every pair in its image has zero signed area. In
particular, the image of the nonzero input one pairs to zero with every
image vector. The restriction is degenerate.

Exercise. Complete the planar test for preservation of signed area.
If every area is preserved, apply the rule to the two coordinate vectors.
Their area is one, so the determinant equals one. The converse is the
transformation law proved above.
-/

theorem plane_area_nondegenerate (u : ℝ × ℝ)
    (h : ∀ v, signedArea u v = 0) : u = 0 := by
  apply Prod.ext
  · simpa [signedArea] using h (0, 1)
  · simpa [signedArea] using h (1, 0)

theorem horizontal_area_zero (x y : ℝ) :
    signedArea ((LinearMap.inl ℝ ℝ ℝ) x) ((LinearMap.inl ℝ ℝ ℝ) y) = 0 := by
  change signedArea (x, 0) (y, 0) = 0
  simp [signedArea]

theorem horizontal_degeneracy :
    Injective (LinearMap.inl ℝ ℝ ℝ) ∧
      (∃ x : ℝ, x ≠ 0 ∧ ∀ y : ℝ,
        signedArea ((LinearMap.inl ℝ ℝ ℝ) x) ((LinearMap.inl ℝ ℝ ℝ) y) = 0) := by
  constructor
  · exact (split_differentials (LinearMap.inl ℝ ℝ ℝ)
      (LinearMap.fst ℝ ℝ ℝ) horizontal_splitting).1
  · exact ⟨1, one_ne_zero, horizontal_area_zero 1⟩

theorem plane_area_preservation_iff (a b c d : ℝ) :
    (∀ u v, signedArea (planeMap a b c d u) (planeMap a b c d v) = signedArea u v) ↔
      a * d - b * c = 1 := by
  constructor
  · intro h
    have e := h (1, 0) (0, 1)
    rw [signed_area_transform] at e
    simpa [signedArea] using e
  · exact area_preserved_of_det_one

end Symplectic

/-!
[Check the declaration index](books/SmoothManifolds.pdf#page=62)

-/

end MathBooks.SmoothManifolds
