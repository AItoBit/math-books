-- Adapted and extended Lean proofs from AItoBit/mathematics, 4th year/Complex Analysis.
-- Source revision 18864285e68a6fa27bd9a294659cf79518f14324 (Apache-2.0).
module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.PSeriesComplex
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Complex.Periodic
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace MathBooks.ComplexAnalysis

/-!
# Complex Analysis

[Open the book](books/ComplexAnalysis.pdf#page=1)

How much of a function survives if we keep only its values on a circle? The answer
depends on the class of functions. A calculation in Chapter 1 gives two
different functions with the same boundary values. Chapter 4 shows that a holomorphic
function cannot hide its interior that way. By Chapter 11 we can recover every derivative.

Reading routes. For a first pass read Chapters 1 to 4, then 9 to 11. For rigidity read
4, 6, 7, 8, 12 and 13. For series read 2, 4, 5, 8 and 11. Each workshop has a hint and
a complete solution. Cover the solution until you can name the hypothesis you will use.

Prerequisites. We use single-variable calculus, elementary linear algebra, real
sequences and the integral of a continuous function. Read a complex integral by
integrating its two real components. Chapter 3 introduces the topology we need.

Notation. Write z = x + iy with i² = −1. Its conjugate is x − iy and its modulus
‖z‖ is the square root of x² + y². A disc B(c,R) means ‖z−c‖ less than R.
The closed disc includes equality. A neighbourhood contains an open disc about its
point. A set is open when it is a neighbourhood of each of its points.

Reading note. Each displayed Lean declaration gives the precise assumptions of the
adjacent argument. In Lean, division by zero returns zero. In ordinary calculations
we exclude poles before cancelling factors. The last pages index the declarations and subjects.

Reading note. To read a limit in Lean, locate the function first, then the source
and target filters. The symbol 𝓝 means a neighbourhood filter. The decoration ≠
removes its centre. The expression ∀ᶠ means eventually, while ∃ᶠ means frequently.
In a sequence these mean, respectively, beyond some index and beyond every
index at least once.

Reading note. A theorem proves a statement. A definition introduces an object
such as the cross ratio. When a proof invokes a result from Mathlib, read the
English argument first, then compare the hypotheses in the declaration with the
conditions used in the argument. Each chapter ends with a scope note.
-/

/-!
## 1. Squared distance and conjugation

[Read chapter 1](books/ComplexAnalysis.pdf#page=4)

On the unit circle, is the distance from the origin enough to distinguish a point
from its negative? The squaring map on the cover gives a more striking failure.
It identifies the points themselves.

Write N(z) = x² + y² for the squared modulus. This is the real number represented by z
times its conjugate. Computing with N avoids choosing square roots.

Lemma. N(zw) = N(z)N(w). The squared lengths of the diagonals z+w and z−w add to twice the
sum of the squared side lengths.

Proof. Conjugation preserves products, so pair each factor in zw with its own conjugate.
For the diagonals write w = u + iv and expand the two squared lengths. Their cross terms
are 2(xu+yv) and −2(xu+yv), which cancel.
-/

section Modulus

open Complex
open scoped ComplexConjugate

theorem squared_modulus_product (z w : ℂ) :
    normSq (z * w) = normSq z * normSq w :=
  normSq_mul z w

theorem squared_modulus_parallelogram (z w : ℂ) :
    normSq (z + w) + normSq (z - w) = 2 * (normSq z + normSq w) := by
  rw [normSq_add, normSq_sub]
  ring

/-!
Example. Squaring identifies z with −z and squares its length. Both assertions follow
by multiplying two copies of the input. On the unit circle N and the constant one
agree, since N is squared length. At zero their values are zero and one. These two
real-valued functions show why boundary data need an extra hypothesis.
-/

theorem opposite_squares (z : ℂ) : (-z) ^ 2 = z ^ 2 ∧ ‖z ^ 2‖ = ‖z‖ ^ 2 :=
  ⟨by ring, norm_pow z 2⟩

theorem boundary_data_alone :
    (∀ z : ℂ, ‖z‖ = 1 → normSq z = 1) ∧ normSq (0 : ℂ) ≠ 1 := by
  constructor
  · intro z hz
    rw [← Complex.sq_norm, hz, one_pow]
  · simp

/-!
Example. The reciprocal of z has components x/N(z) and −y/N(z). For z nonzero multiply
numerator and denominator by the conjugate of z. Lean sets the inverse of zero to zero, so
both component equations also hold there. Conjugating (z−1)/(z+1) conjugates only the
variable, because conjugation fixes real constants and respects division. As a rational
map this excludes −1. Lean also verifies the equality at −1 under its division convention.
-/

theorem reciprocal_components (z : ℂ) :
    (z⁻¹).re = z.re / normSq z ∧ (z⁻¹).im = -z.im / normSq z :=
  ⟨inv_re z, inv_im z⟩

theorem conjugate_cayley (z : ℂ) :
    conj ((z - 1) / (z + 1)) = (conj z - 1) / (conj z + 1) := by
  simp

/-!
Exercise. Solve az + b conjugate(z) + c = 0 assuming N(a) and N(b) differ. Show that the
solution is unique.

Hint. Conjugate the equation. Eliminate the conjugated unknown without dividing by either
coefficient.

Solution. Multiply the original equation by conjugate(a) and subtract b times its
conjugate. The result is Dz = b conjugate(c) − conjugate(a)c where D = N(a) − N(b). Thus
there is at most one answer. Divide the right side by D. Since D is real, substitution of
this candidate and its conjugate cancels the terms involving conjugate(c), leaving −Dc/D +
c = 0. This verifies existence too.
-/

theorem solve_conjugate_linear {a b c : ℂ} (h : normSq a ≠ normSq b) :
    ∃! z : ℂ, a * z + b * conj z + c = 0 := by
  let D : ℂ := (normSq a : ℂ) - normSq b
  have hD : D ≠ 0 := by
    exact sub_ne_zero.mpr (fun he ↦ h (ofReal_injective he))
  have hd : a * conj a - b * conj b = D := by rw [mul_conj, mul_conj]
  let z := (b * conj c - conj a * c) / D
  have hcd : conj D = D := by simp [D]
  refine ⟨z, ?_, ?_⟩
  · change a * ((b * conj c - conj a * c) / D) +
      b * conj ((b * conj c - conj a * c) / D) + c = 0
    simp only [map_div₀, map_sub, map_mul, conj_conj, hcd]
    field_simp
    linear_combination c * hd.symm
  · intro w hw
    have hwc := congrArg (fun x : ℂ ↦ conj x) hw
    simp only [map_add, map_mul, map_zero, conj_conj] at hwc
    have hz : D * w = b * conj c - conj a * c := by
      linear_combination conj a * hw - b * hwc - w * hd
    exact (eq_div_iff hD).2 (by simpa [mul_comm] using hz)

/-!
Workshop. Find a point on the unit sphere whose line to the north pole passes through
(x,y,0). Then compute the real part of a tripled angle on the unit circle.

Hint. Use the line (tx,ty,1−t). For the angle, add θ to 2θ.

Solution. The sphere equation reduces to t((1+N(z))t−2) = 0. Discard the north pole at t =
0 and use t = 2/(1+N(z)). The squared coordinates now sum to one as verified below. For the
angle, expand cos(2θ+θ) using the addition formulas. Replacing cos(2θ) by cos²θ−sin²θ and
sin(2θ) by 2 sin θ cos θ gives cos³θ−3 cos θ sin²θ.

Scope. The sphere proof checks the coordinates for finite z. The conjugate-linear problem
treats exactly the case D ≠ 0.
-/

theorem stereographic_inverse_on_sphere (z : ℂ) :
    (2 * z.re / (1 + normSq z)) ^ 2 +
      (2 * z.im / (1 + normSq z)) ^ 2 +
      ((normSq z - 1) / (1 + normSq z)) ^ 2 = 1 := by
  have hn : 1 + normSq z ≠ 0 := by linarith [normSq_nonneg z]
  field_simp
  rw [normSq_apply]
  ring

theorem stereographic_line (z : ℂ) :
    ∃ t : ℝ, 0 < t ∧
      (t * z.re) ^ 2 + (t * z.im) ^ 2 + (1 - t) ^ 2 = 1 := by
  have hp : 0 < 1 + normSq z := by linarith [normSq_nonneg z]
  refine ⟨2 / (1 + normSq z), div_pos (by norm_num) hp, ?_⟩
  have hn := hp.ne'
  field_simp
  rw [normSq_apply]
  ring

theorem cosine_triple (θ : ℝ) :
    Real.cos (3 * θ) = Real.cos θ ^ 3 - 3 * Real.cos θ * Real.sin θ ^ 2 := by
  rw [show 3 * θ = (θ + θ) + θ by ring, Real.cos_add, Real.cos_add, Real.sin_add]
  ring

end Modulus

open Filter Set
open scoped Topology

/-!
## 2. Analytic functions and geometric decay

[Read chapter 2](books/ComplexAnalysis.pdf#page=7)

Definition. The derivative of f at a is the limit of (f(a+h)−f(a))/h as nonzero
complex h tends to zero through all directions. Differentiability at every point
of an open set is called holomorphy. An entire function is holomorphic on the plane.
Analyticity at a means agreement on some disc with a convergent power series in z−a.
Chapter 4 will show why the two local descriptions agree on open sets.

Example. The quotient for squaring is 2a+h, obtained by cancellation. Its error from
2a has modulus ‖h‖. The following identity is the algebraic step, followed by the
derivative in Lean.
-/

theorem square_quotient (a h : ℂ) (hh : h ≠ 0) :
    ((a + h) ^ 2 - a ^ 2) / h = 2 * a + h := by
  apply (div_eq_iff hh).mpr
  ring

theorem square_derivative (a : ℂ) :
    HasDerivAt (fun z : ℂ ↦ z ^ 2) (2 * a) a := by
  exact ((hasDerivAt_id' a).fun_pow 2).congr_deriv (by norm_num)

/-!
A sequence tends to w if each neighbourhood of w eventually contains every term. The
expression Tendsto in Lean specifies both the source filter, here the tail of the natural
numbers, and the target neighbourhood filter.

Lemma. A converging complex sequence is bounded. An analytic function followed by a
function analytic at its image is analytic at the original point.

Proof. A tail is within distance one of the limit. Enlarge the radius to contain the finite
initial segment. For composition, expand the outer function at the image point. On a
sufficiently small disc the sum of the absolute values of the nonconstant terms of the
inner expansion is smaller than the outer radius of convergence. Indeed, the majorant
series in the radius is continuous inside its interval of convergence and vanishes at
radius zero. The resulting absolutely
convergent double expansion can be collected by degree.
-/

theorem convergent_sequence_bounded {z : ℕ → ℂ} {w : ℂ}
    (h : Tendsto z atTop (𝓝 w)) : Bornology.IsBounded (range z) :=
  Metric.isBounded_range_of_tendsto z h

theorem analytic_composition {f g : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g (f z)) :
    AnalyticAt ℂ (g ∘ f) z :=
  hg.comp hf

/-!
Exercise. For modulus of z less than one, determine the limit of z raised to n and the sum
of all these powers starting at n = 0.

Hint. Multiply a finite sum by 1−z before taking its limit.

Solution. Norms of the powers are powers of the nonnegative number ‖z‖ less than one, hence
tend to zero. The first n terms multiplied by 1−z telescope to 1−zⁿ. Division is legitimate
since z cannot equal one. The series converges absolutely by the real geometric series.
This also gives Lean's HasSum, which controls sums over arbitrary finite subsets.
-/

theorem powers_converge_inside_unit_disc {z : ℂ} (hz : ‖z‖ < 1) :
    Tendsto (fun n : ℕ ↦ z ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_norm_lt_one hz

theorem geometric_series {z : ℂ} (h : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ z ^ n) (1 - z)⁻¹ :=
  hasSum_geometric_of_norm_lt_one h

/-!
Theorem. The exponential is analytic everywhere, turns sums into products and never
vanishes.

Proof. The series with terms zⁿ/n! converges absolutely on every bounded disc by the ratio
test. Translation to any centre uses the multiplication law. To prove that law, multiply
the two absolutely convergent series and group terms of total degree n. By the
binomial theorem this gives (z+w)ⁿ/n!. Taking w = −z shows the product is one, so neither factor can
vanish.
-/

theorem exp_analytic (z : ℂ) : AnalyticAt ℂ Complex.exp z :=
  analyticAt_cexp

theorem exp_add (z w : ℂ) :
    Complex.exp (z + w) = Complex.exp z * Complex.exp w :=
  Complex.exp_add z w

theorem exp_nonzero (z : ℂ) : Complex.exp z ≠ 0 := by
  intro h
  have inv := (exp_add z (-z)).symm
  rw [h, zero_mul, add_neg_cancel, Complex.exp_zero] at inv
  exact zero_ne_one inv

/-!
Definition. For real y put cosh y = (exp y + exp(−y))/2 and
sinh y = (exp y − exp(−y))/2. At a complex argument the familiar sine and cosine
can have modulus larger than one. The next calculation explains the role of y.

Workshop. Separate the real and imaginary parts of sine and cosine at x+iy.

Hint. Use exp(iz) and exp(−iz). Pair the real exponentials in y before collecting terms.

Solution. The definitions are sin z = (exp(iz)−exp(−iz))/(2i) and cos z =
(exp(iz)+exp(−iz))/2. In the first exponential the real weight is exp(−y), in the second it
is exp(y). Their mean is cosh y and half the second minus half the first is sinh y. The
resulting sine components are sin x cosh y and cos x sinh y. The cosine components are cos
x cosh y and −sin x sinh y.

Scope. The geometric estimates concern the open unit disc. The exponential and
trigonometric identities hold on the entire plane.
-/

theorem sine_components (x y : ℝ) :
    (Complex.sin (x + y * Complex.I)).re = Real.sin x * Real.cosh y ∧
    (Complex.sin (x + y * Complex.I)).im = Real.cos x * Real.sinh y := by
  rw [Complex.sin_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
    ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    -Complex.ofReal_sin, -Complex.ofReal_cos, -Complex.ofReal_sinh]

theorem cosine_components (x y : ℝ) :
    (Complex.cos (x + y * Complex.I)).re = Real.cos x * Real.cosh y ∧
    (Complex.cos (x + y * Complex.I)).im = -(Real.sin x * Real.sinh y) := by
  rw [Complex.cos_add_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sin, ← Complex.ofReal_sinh, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    -Complex.ofReal_sin, -Complex.ofReal_cos, -Complex.ofReal_sinh]

/-!
## 3. Conformal maps and the cross ratio

[Read chapter 3](books/ComplexAnalysis.pdf#page=10)

Definition. The closure of S consists of points every neighbourhood of which meets S.
Its boundary, or frontier, consists of points every neighbourhood of which meets both
S and its complement. Relative openness means intersection with an open set of the
ambient space. A homeomorphism is a continuous bijection with continuous inverse.

A connected set is nonempty and cannot be separated into two relatively open nonempty
pieces. Compactness means every open cover has a finite subcover. A Hausdorff space
separates distinct points by disjoint neighbourhoods.

Lemma. The closure of a connected set is connected. A continuous injection from a compact
space into a Hausdorff space gives a homeomorphism onto its image.

Proof. Each nonempty relatively open piece of a proposed separation of the closure meets
the original dense subset. Restriction would separate that subset. For the second claim,
restrict the codomain to the image to get a bijection. A closed subset of the compact
domain is compact, so its image is compact and hence closed in the Hausdorff range. This
proves continuity of the inverse.
-/

theorem connected_closure {X : Type*} [TopologicalSpace X] {S : Set X}
    (h : IsConnected S) : IsConnected (closure S) :=
  h.closure

noncomputable def compact_embedding_homeomorph {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
    (f : X → Y) (hc : Continuous f) (hi : Function.Injective f) :
    X ≃ₜ range f :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective f hi) (hc.subtype_mk _)

theorem compact_embedding_apply {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
    (f : X → Y) (hc : Continuous f) (hi : Function.Injective f) (x : X) :
    (compact_embedding_homeomorph f hc hi x).val = f x :=
  rfl

/-!
Theorem. An analytic function with nonzero derivative is conformal at the point, meaning
that its real differential preserves angles and scales lengths by a positive common factor.

Proof. The linear part is multiplication by f′(z). Its polar form is rotation by its
argument followed by scaling by its modulus. The derivative assumption makes the factor
positive.
-/

theorem analytic_conformal {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hd : deriv f z ≠ 0) : ConformalAt f z :=
  hf.differentiableAt.conformalAt hd

/-!
Exercise. Write T(z) = (az+b)/(cz+d) and Δ = ad−bc. Assume Δ is nonzero and none
of x, y, z, w is a pole. Require x ≠ w and y ≠ z. Find T(x)−T(y). Use this to prove
invariance of the cross ratio (x−z)(y−w) divided by (x−w)(y−z).

Hint. Count the occurrences of each denominator in both halves of the transformed ratio.

Solution. Clearing the two denominators cancels the quadratic and constant terms, leaving
Δ(x−y). Thus each transformed difference contributes one Δ in the numerator and one
denominator for each endpoint. In the cross ratio these factors cancel in pairs. We require
nonzero Δ, finite images and nonzero original denominator to justify division.
-/

noncomputable def crossRatio (x y z w : ℂ) : ℂ :=
  ((x - z) * (y - w)) / ((x - w) * (y - z))

noncomputable def mobius (a b c d z : ℂ) : ℂ :=
  (a * z + b) / (c * z + d)

theorem mobius_sub {a b c d x y : ℂ}
    (hx : c * x + d ≠ 0) (hy : c * y + d ≠ 0) :
    mobius a b c d x - mobius a b c d y =
      (a * d - b * c) * (x - y) / ((c * x + d) * (c * y + d)) := by
  unfold mobius
  rw [div_sub_div _ _ hx hy]
  congr 1
  ring

theorem crossRatio_mobius {a b c d x y z w : ℂ}
    (hdet : a * d - b * c ≠ 0)
    (hx : c * x + d ≠ 0) (hy : c * y + d ≠ 0)
    (hz : c * z + d ≠ 0) (hw : c * w + d ≠ 0)
    (hxw : x ≠ w) (hyz : y ≠ z) :
    crossRatio (mobius a b c d x) (mobius a b c d y)
        (mobius a b c d z) (mobius a b c d w) = crossRatio x y z w := by
  unfold crossRatio
  rw [mobius_sub hx hz, mobius_sub hy hw, mobius_sub hx hw, mobius_sub hy hz]
  field_simp [hdet, hx, hy, hz, hw, sub_ne_zero.mpr hxw, sub_ne_zero.mpr hyz]

/-!
Exercise. Can two distinct finite inputs away from the pole have the same image
when the determinant is nonzero?

Hint. Examine the numerator in the difference formula.

Solution. If the images agree, their difference vanishes. The two denominator
factors are nonzero, so Δ(x−y) vanishes. Cancelling Δ gives x = y.
-/

theorem mobius_injective_away {a b c d x y : ℂ}
    (hdet : a * d - b * c ≠ 0) (hx : c * x + d ≠ 0) (hy : c * y + d ≠ 0)
    (he : mobius a b c d x = mobius a b c d y) : x = y := by
  by_contra h
  have hn := div_ne_zero (mul_ne_zero hdet (sub_ne_zero.mpr h)) (mul_ne_zero hx hy)
  exact hn ((mobius_sub hx hy).symm.trans (sub_eq_zero.mpr he))

/-!
Workshop. Find a fractional linear map taking 0, i and −i to 1, −1 and 0 respectively.

Hint. Normalize d = 1. The value at zero then determines b.

Solution. Take b = 1. The zero at −i forces a = −i. At i the numerator is 2, so the
denominator must be −2. This gives c = 3i. The three denominators are 1, −2 and 4, and the
determinant is −4i. All required divisions are valid.

Scope. Cross ratios use finite coordinates. The point at infinity would require another
coordinate chart.
-/

theorem normalize_three_points :
    ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧
      c * 0 + d ≠ 0 ∧ c * Complex.I + d ≠ 0 ∧ c * (-Complex.I) + d ≠ 0 ∧
      mobius a b c d 0 = 1 ∧ mobius a b c d Complex.I = -1 ∧
      mobius a b c d (-Complex.I) = 0 := by
  refine ⟨-Complex.I, 1, 3 * Complex.I, 1, ?_⟩
  have h : Complex.I * Complex.I = -1 := Complex.I_mul_I
  constructor
  · intro he
    have hi := congrArg Complex.im he
    norm_num [Complex.mul_im, Complex.sub_im] at hi
  · have hp : 3 * Complex.I * Complex.I + 1 = -2 := by
      rw [mul_assoc, h]; norm_num
    have hm : -(3 * Complex.I * Complex.I) + 1 = 4 := by
      rw [mul_assoc, h]; norm_num
    simp [mobius, hp, hm, h]; norm_num

open Metric
open scoped Real

section Contours

open Complex

/-!
## 4. What a circular contour detects

[Read chapter 4](books/ComplexAnalysis.pdf#page=13)

Parametrize the positively oriented circle by c + R exp(it), with t from 0 to 2π and R
positive. A contour integral is the ordinary integral of the function along this path
multiplied by its velocity.

Theorem. The circular integral vanishes if f is holomorphic inside and continuous
on the closed disc. In particular this holds under differentiability within the
closed disc. For an interior w the integral of f(z)/(z−w) equals 2πi f(w).

Proof. Start with a triangle inside the open disc, of perimeter P and diameter D.
Joining midpoints gives four similar triangles. The interior sides cancel with reverse
orientation. If the original integral has modulus A, some child has integral of modulus
at least A/4. Repetition produces nested triangles of diameters D/2ⁿ with a common
point a. On the nth triangle subtract f(a)+f′(a)(z−a), whose integral is zero because
it has a polynomial primitive. For any positive ε the remaining integrand is bounded
by εD/2ⁿ for all large n, by differentiability at a. Thus A/4ⁿ ≤ εDP/4ⁿ and A = 0.

A single exceptional point of continuity suffices if the function is differentiable
everywhere else. Split any triangle containing the point into triangles with that
vertex, cut off small similar triangles there and triangulate the remainders. The
removed integrals tend to zero since their perimeters shrink and the function is bounded.

Integrate from the centre to a variable endpoint along a straight segment. The triangle
identity makes an increment the integral along the short joining segment. Dividing by
the increment averages f on that segment, tending to the endpoint value. This gives
a primitive. Its change around every inner circle is zero. Uniform continuity on the
closed disc lets the radius tend to R, including the boundary. Radius zero gives zero
velocity directly.

Apply the same argument to (f(z)−f(w))/(z−w), assigning f′(w) at w. For the remaining
kernel expand 1/(z−w) as the sum of (w−c)ⁿ/(z−c)ⁿ⁺¹ for n starting at zero.
The ratio has constant modulus ‖w−c‖/R below one. Uniform convergence permits integration
since the integral error is at most the circumference times the uniform error. Only
the first term survives by the monomial calculation below. It contributes 2πi.
The factor f(w) gives the result.
-/

theorem circle_zero_continuous_boundary {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hf : DiffContOnCl ℂ f (ball c R)) :
    (∮ z in C(c, R), f z) = 0 :=
  hf.circleIntegral_eq_zero hR

theorem circle_integral_zero {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hf : DifferentiableOn ℂ f (closedBall c R)) :
    (∮ z in C(c, R), f z) = 0 := by
  exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable
    hR countable_empty hf.continuousOn
    (fun z hz ↦ hf.differentiableAt (closedBall_mem_nhds_of_mem hz.1))

theorem cauchy_disc {f : ℂ → ℂ} {c w : ℂ} {R : ℝ}
    (hf : DiffContOnCl ℂ f (ball c R)) (hw : w ∈ ball c R) :
    (∮ z in C(c, R), f z / (z - w)) = 2 * π * I * f w := by
  simpa only [div_eq_inv_mul, smul_eq_mul] using hf.circleIntegral_sub_inv_smul hw

/-!
Exercise. Evaluate the integral of 1/z on the unit circle and compare it with the integral
of (z−c)ⁿ on a circle about c for any other integer exponent n.

Hint. Look for an integer power whose derivative is the integrand.

Solution. On the unit circle parametrization the factors exp(it) cancel, leaving i and
giving 2πi. For n different from −1 a primitive away from c is the power with exponent n+1
divided by n+1. Its endpoint values agree. A negative radius just shifts the starting angle
by π. At radius zero the velocity is zero in Lean's totalized integral.
-/

theorem unit_circle_integral_reciprocal :
    (∮ z in C((0 : ℂ), (1 : ℝ)), 1 / z) = 2 * π * I := by
  simpa using circleIntegral.integral_sub_center_inv (0 : ℂ) (R := 1) one_ne_zero

theorem circle_integral_laurent_monomial {n : ℤ} (hn : n ≠ -1) (c : ℂ) (R : ℝ) :
    (∮ z in C(c, R), (z - c) ^ n) = 0 :=
  circleIntegral.integral_sub_zpow_of_ne hn c c R

/-!
Theorem. On an open set U, holomorphy is equivalent to analyticity at every point.

Proof. Choose a closed disc about a contained in U. Insert the geometric expansion
from the preceding proof into Cauchy's formula. For each smaller radius r the tail
after degree n is bounded in modulus by M times (r/R)ⁿ⁺¹ divided by 1−r/R,
where M bounds f on the circle. Thus the integrated series really equals f near a.
Conversely a convergent power series differentiates term by term inside its disc.
For radii r less than s strictly inside the disc, the numbers ‖aₙ‖sⁿ are bounded
since the series converges at s. The derivative terms on the smaller disc are bounded
by a constant times n(r/s)ⁿ⁻¹. Their uniform convergence justifies differentiation
by integrating the derivative sums along segments and taking limits.
-/

theorem holomorphic_iff_analytic {U : Set ℂ} (hU : IsOpen U) (f : ℂ → ℂ) :
    DifferentiableOn ℂ f U ↔ AnalyticOnNhd ℂ f U :=
  ⟨fun h ↦ h.analyticOnNhd hU,
    fun h z hz ↦ (h z hz).differentiableAt.differentiableWithinAt⟩

/-!
Workshop. Suppose ‖f‖ ≤ M on the closed disc of radius R about zero, with f complex
differentiable there. Bound the derivative at w inside it. Deduce why an entire bounded
function must be constant.

Hint. Find a disc centred at w inside the original one.

Solution. Take radius r = R−‖w‖. The triangle inequality gives the inclusion.
Differentiating Cauchy's formula at the centre puts the squared denominator under the
integral. Indeed the kernel difference quotient is 1/((z−w−h)(z−w)), uniformly
within 2‖h‖/r³ of 1/(z−w)² once ‖h‖ is below r/2. The length 2πr and integrand bound M/r², divided by 2π, give M/r. For an entire
bounded function take arbitrarily large R with the same M. Every derivative vanishes, and
integration along each segment shows the function is constant. This is Liouville's theorem.
-/

theorem cauchy_first_derivative_bound {f : ℂ → ℂ} {R M : ℝ} {w : ℂ}
    (hw : ‖w‖ < R) (hf : DifferentiableOn ℂ f (closedBall 0 R))
    (hM : ∀ z ∈ closedBall (0 : ℂ) R, ‖f z‖ ≤ M) :
    ‖deriv f w‖ ≤ M / (R - ‖w‖) := by
  have hsub : closedBall w (R - ‖w‖) ⊆ closedBall (0 : ℂ) R := by
    intro z hz
    rw [mem_closedBall, dist_zero_right]
    have hd := mem_closedBall.mp hz
    calc
      ‖z‖ = dist z 0 := (dist_zero_right z).symm
      _ ≤ dist z w + dist w 0 := dist_triangle _ _ _
      _ ≤ R := by rw [dist_zero_right]; linarith
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (sub_pos.mpr hw)
    ((hf.mono (closure_ball_subset_closedBall.trans hsub)).diffContOnCl)
    (fun z hz ↦ hM z (hsub (sphere_subset_closedBall hz)))

theorem liouville {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hb : Bornology.IsBounded (range f)) : ∃ a, ∀ z, f z = a :=
  hf.exists_const_forall_eq_of_bounded hb

/-!
Theorem. On a connected open set a holomorphic function attaining its largest
modulus at a point c is constant.

Proof. At the centre of any small circle Cauchy's formula gives the angular average
of the boundary values, since the velocity cancels the denominator up to i.
If the maximum M is zero the claim follows. Otherwise rotate the values so the
value at c is M. Each real part is at most M and their average is M. A strict deficit
anywhere would persist on an arc by continuity. Thus every real part is M, and
the modulus bound forces the imaginary part to vanish. Varying the radius proves
local constancy. The set where f equals f(c) is closed by continuity and open by
the same argument at each of its points. Connectedness finishes the proof.
-/

theorem interior_maximum {f : ℂ → ℂ} {U : Set ℂ} {c : ℂ}
    (hU : IsPreconnected U) (ho : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hc : c ∈ U) (hm : IsMaxOn (norm ∘ f) U c) :
    EqOn f (Function.const ℂ (f c)) U :=
  Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hU ho hf hc hm

/-!
Lemma. A holomorphic self-map f of the unit disc fixing zero satisfies ‖f(z)‖ ≤ ‖z‖ there.

Proof. The quotient f(z)/z extends at zero with value f′(0). Its power series
is obtained by deleting the zero constant term and shifting indices. On the circle of radius r less
than one its norm is at most 1/r. The maximum modulus principle transfers that bound
inside, since on the compact closed disc a larger value would force an interior
maximum and hence constancy. Fix z and let r increase to one. Multiply by ‖z‖ and use the fixed point condition
at zero.
-/

theorem schwarz_disc {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1))
    (hm : MapsTo f (ball 0 1) (ball 0 1)) (h0 : f 0 = 0) (hz : ‖z‖ < 1) :
    ‖f z‖ ≤ ‖z‖ :=
  Complex.norm_le_norm_of_mapsTo_ball hf (fun _ hw ↦ ball_subset_closedBall (hm hw)) h0 hz

/-!
Exercise. Bound the derivative of the same map at zero. What happens if the filled
quotient has modulus one at even a single point of the open unit disc?

Hint. Keep the quotient from the proof of Schwarz's lemma. Include its value at zero
when taking a maximum.

Solution. The bound 1/r passes to one at every point, including zero. Thus
‖f′(0)‖ ≤ 1. If equality holds anywhere for the filled quotient, it attains its
maximum in the disc. By the interior maximum theorem it is a constant u with
modulus one. Thus f(z) = zu, a rotation. In Lean the divided difference dslope f 0
has value f′(0) at zero and equals f(z)/z elsewhere when f(0) = 0. Chapter 10
explores this construction further.

Scope. The circular formulas require boundary control. Schwarz's inequalities and
the equality case concern a holomorphic map of the open unit disc fixing zero.
-/

theorem schwarz_at_origin {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1))
    (hm : MapsTo f (ball 0 1) (ball 0 1)) (h0 : f 0 = 0) : ‖deriv f 0‖ ≤ 1 := by
  have hb : MapsTo f (ball 0 1) (closedBall (f 0) 1) := by
    rw [h0]
    exact fun _ hw ↦ ball_subset_closedBall (hm hw)
  exact Complex.norm_deriv_le_one_of_mapsTo_ball hf hb zero_lt_one

theorem schwarz_rotation {f : ℂ → ℂ} {a : ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1))
    (hm : MapsTo f (ball 0 1) (ball 0 1)) (h0 : f 0 = 0)
    (ha : a ∈ ball (0 : ℂ) 1) (he : ‖dslope f 0 a‖ = 1) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z ∈ ball (0 : ℂ) 1, f z = z * u := by
  have hb : MapsTo f (ball 0 1) (closedBall (f 0) 1) := by
    rw [h0]
    exact fun _ hw ↦ ball_subset_closedBall (hm hw)
  have h := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hf hb ha
    (by simpa only [div_one] using he)
  refine ⟨dslope f 0 a, he, fun z hz ↦ ?_⟩
  simpa only [h0, sub_zero, zero_add, smul_eq_mul] using h hz

end Contours

/-!
## 5. Infinite products and locally uniform limits

[Read chapter 5](books/ComplexAnalysis.pdf#page=18)

Uniform convergence on a set means that one tail bound works at every point. Locally
uniform convergence gives such control on a neighbourhood of each point. On a compact
subset, extract a finite cover by these neighbourhoods and use the largest of the finitely
many starting indices.

Theorem. A locally uniform limit of holomorphic functions on an open set is analytic there.

Proof. About any point choose a closed disc inside the set. On the boundary we have uniform
convergence. In Cauchy's formula the kernel stays bounded for each fixed argument inside
the disc, so the integral passes to the limit. On each smaller concentric disc expand the
kernel as a geometric series, uniformly on the contour. Integrating term by term gives a
local power series for the limit.
-/

theorem analytic_locally_uniform_limit {U : Set ℂ} {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hF : ∀ n, DifferentiableOn ℂ (F n) U)
    (h : TendstoLocallyUniformlyOn F f atTop U) : AnalyticOnNhd ℂ f U :=
  (h.differentiableOn (Eventually.of_forall hF) hU).analyticOnNhd hU

/-!
Exercise. Multiply the first n factors 1+z, 1+z², 1+z⁴ and so on. What limit appears for
‖z‖ less than one?

Hint. Keep the factor 1−z outside the product until the end.

Solution. The empty product is one. Multiplying 1−z by the first factor gives 1−z². At each
step the difference of squares doubles the exponent, so the scaled product is 1 minus z
raised to 2ⁿ. This finite identity holds even at z = 1. Inside the disc the powers tend to
zero along the subsequence 2ⁿ. Since 1−z is nonzero, division gives the same reciprocal as
the geometric series in Chapter 2.
-/

theorem binary_product (z : ℂ) (n : ℕ) :
    (1 - z) * (∏ k ∈ Finset.range n, (1 + z ^ (2 ^ k))) = 1 - z ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, pow_succ 2 n, pow_mul]
    ring

theorem binary_product_limit {z : ℂ} (hz : ‖z‖ < 1) :
    Tendsto (fun n : ℕ ↦ ∏ k ∈ Finset.range n, (1 + z ^ (2 ^ k))) atTop
      (𝓝 (1 - z)⁻¹) := by
  have hne : 1 - z ≠ 0 := by
    intro h
    have he := sub_eq_zero.mp h
    rw [← he, norm_one] at hz
    exact (lt_irrefl (1 : ℝ)) hz
  have hpow : Tendsto (fun n : ℕ ↦ (2 : ℕ) ^ n) atTop atTop := by
    exact tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2)
  have hzero := (powers_converge_inside_unit_disc hz).comp hpow
  have heq (n : ℕ) :
      (∏ k ∈ Finset.range n, (1 + z ^ (2 ^ k))) =
        (1 - z)⁻¹ * (1 - z ^ (2 ^ n)) := by
    calc
      _ = (1 - z)⁻¹ * ((1 - z) * ∏ k ∈ Finset.range n, (1 + z ^ (2 ^ k))) := by
        rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      _ = _ := by rw [binary_product]
  simp only [heq]
  simpa using (tendsto_const_nhds (x := (1 - z)⁻¹)).mul
    ((tendsto_const_nhds (x := (1 : ℂ))).sub hzero)

/-!
Lemma. A converging product in the sense of HasProd keeps its value under any permutation
of the indices.

Proof. HasProd means that products over finite subsets approach the claimed value as the
subsets grow by inclusion. A permutation matches finite subsets bijectively and preserves
inclusion in both directions. Pull back any finite threshold set by that permutation to get
a threshold for the reordered product.
-/

theorem product_reindex {f : ℕ → ℂ} {p : ℂ} (e : ℕ ≃ ℕ) (h : HasProd f p) :
    HasProd (fun n ↦ f (e n)) p :=
  e.hasProd_iff.mpr h

/-!
Workshop. The zeta function is the analytic continuation of the series of reciprocal powers
of positive integers. Find its series on the half-plane Re(s) greater than one and
determine the limit of (s−1)ζ(s) at one.

Hint. Compare each term with the integral of the same power over the next unit interval.

Solution. For σ = Re(s) greater than one, the absolute values are the convergent real
series of reciprocal σ powers. Indexing the positive integers by n+1 gives the displayed
sum. Subtract the integral from one to infinity, equal to 1/(s−1). On the interval from k
to k+1 the difference between the kth term and the integral has norm at most ‖s‖ divided by
k raised to σ+1, by integrating the derivative. On each compact set with σ ≥ δ greater than zero and ‖s‖ ≤ B this is bounded by
B/k¹⁺δ, independent of s. Comparison gives locally uniform convergence on Re(s) positive. It therefore supplies a holomorphic remainder near one.
Multiplication by s−1 leaves limit one. The formal proof uses Mathlib's zeta continuation
and residue theorems.

Scope. The binary product limit is ordered. The reindexing lemma assumes the stronger
finite-subset convergence. The zeta limit is punctured and uses the continued function.
-/

theorem zeta_dirichlet_series {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = ∑' n : ℕ, 1 / (n + 1 : ℂ) ^ s :=
  zeta_eq_tsum_one_div_nat_add_one_cpow hs

theorem zeta_has_sum {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ ↦ 1 / (n + 1 : ℂ) ^ s) (riemannZeta s) := by
  have h : Summable (fun n : ℕ ↦ 1 / (n : ℂ) ^ s) :=
    Complex.summable_one_div_nat_cpow.mpr hs
  have h' : Summable (fun n : ℕ ↦ 1 / (n + 1 : ℂ) ^ s) := by
    simpa only [Function.comp_def, Nat.cast_succ] using h.comp_injective Nat.succ_injective
  rw [zeta_dirichlet_series hs]
  exact h'.hasSum

theorem zeta_residue :
    Tendsto (fun s ↦ (s - 1) * riemannZeta s) (𝓝[≠] (1 : ℂ)) (𝓝 1) :=
  riemannZeta_residue_one

/-!
## 6. Disc maps and the submean inequality

[Read chapter 6](books/ComplexAnalysis.pdf#page=21)

Example. The Cayley map sends the right half-plane into the unit disc. For z = x+iy compare
the squared lengths of z+1 and z−1. Their difference is 4x, strictly positive by
hypothesis. Thus the denominator has positive norm and the ratio of norms is less than one.

Exercise. Let f and g be holomorphic self-maps of the unit disc fixing zero. Assume that g
undoes f throughout the disc. Must f preserve the distance to the origin?

Hint. Apply Schwarz's lemma twice, with different inputs.

Solution. We have ‖f(z)‖ ≤ ‖z‖. Since f(z) is still inside the disc, ‖g(f(z))‖ ≤ ‖f(z)‖.
The left side is ‖z‖. Antisymmetry now gives equality.
-/

theorem cayley_mem_unit_disc {z : ℂ} (hz : 0 < z.re) :
    (z - 1) / (z + 1) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, Complex.norm_div]
  have hs : ‖z - 1‖ ^ 2 < ‖z + 1‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
      Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, add_zero, sub_zero]
    nlinarith
  have hlt : ‖z - 1‖ < ‖z + 1‖ := by
    by_contra! h
    nlinarith [norm_nonneg (z - 1), norm_nonneg (z + 1)]
  exact (div_lt_one (lt_of_le_of_lt (norm_nonneg _) hlt)).mpr hlt

theorem disk_inverse_preserves_norm {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hg : DifferentiableOn ℂ g (ball 0 1))
    (fm : MapsTo f (ball 0 1) (ball 0 1)) (gm : MapsTo g (ball 0 1) (ball 0 1))
    (f0 : f 0 = 0) (g0 : g 0 = 0) (hgf : LeftInvOn g f (ball 0 1))
    (hz : z ∈ ball (0 : ℂ) 1) : ‖f z‖ = ‖z‖ := by
  apply le_antisymm (schwarz_disc hf fm f0 (mem_ball_zero_iff.mp hz))
  have h := schwarz_disc hg gm g0 (mem_ball_zero_iff.mp (fm hz))
  rwa [hgf hz] at h

/-!
Definition. A real-valued function satisfies the submean inequality on U when, for every
closed disc contained in U with positive radius, the centre value is at most the average of
its boundary values over the angle. Multiplying through by 2π avoids division. Such
inequalities are useful when constructing a harmonic function with prescribed boundary
values, the Dirichlet problem.

Lemma. Sums and pointwise maxima preserve this property for functions continuous
on the whole plane. Continuity supplies integrability separately from the inequality.

Proof. Continuity gives integrability on each circle. Add the two inequalities and use
linearity of the integral for the sum. For the maximum choose the function giving the
larger value at the centre. Its boundary integral is no greater than the integral of the
maximum by pointwise comparison. Use its submean inequality to finish.
-/

def SubmeanOn (v : ℂ → ℝ) (U : Set ℂ) : Prop :=
  ∀ z r, 0 < r → closedBall z r ⊆ U →
    (2 * π) * v z ≤ ∫ θ in (0 : ℝ)..(2 * π), v (circleMap z r θ)

theorem submean_add {u v : ℂ → ℝ} {U : Set ℂ} (hu : SubmeanOn u U)
    (hv : SubmeanOn v U) (cu : Continuous u) (cv : Continuous v) :
    SubmeanOn (fun z ↦ u z + v z) U := by
  intro z r hr hU
  dsimp only
  rw [mul_add]
  rw [show (∫ θ in (0 : ℝ)..(2 * π), u (circleMap z r θ) + v (circleMap z r θ)) = _ from intervalIntegral.integral_add
    ((cu.comp (continuous_circleMap z r)).intervalIntegrable _ _)
    ((cv.comp (continuous_circleMap z r)).intervalIntegrable _ _)]
  exact add_le_add (hu z r hr hU) (hv z r hr hU)

theorem submean_max {u v : ℂ → ℝ} {U : Set ℂ} (hu : SubmeanOn u U)
    (hv : SubmeanOn v U) (cu : Continuous u) (cv : Continuous v) :
    SubmeanOn (fun z ↦ max (u z) (v z)) U := by
  intro z r hr hU
  dsimp only
  have hπ : 0 ≤ 2 * π := by positivity
  have hi := ((cu.max cv).comp (continuous_circleMap z r)).intervalIntegrable
    (μ := MeasureTheory.volume) 0 (2 * π)
  rcases le_total (u z) (v z) with h | h
  · rw [max_eq_right h]
    exact (hv z r hr hU).trans (intervalIntegral.integral_mono_on hπ
      ((cv.comp (continuous_circleMap z r)).intervalIntegrable _ _) hi
      (fun _ _ ↦ le_max_right _ _))
  · rw [max_eq_left h]
    exact (hu z r hr hU).trans (intervalIntegral.integral_mono_on hπ
      ((cu.comp (continuous_circleMap z r)).intervalIntegrable _ _) hi
      (fun _ _ ↦ le_max_left _ _))

/-!
Workshop. Suppose functions continuous on the plane with the submean property on U
converge uniformly on U to a function v continuous on the plane. Prove the same inequality for v.

Hint. The error appears both at the centre and on the circumference.

Solution. Fix an admissible disc and write B = 2π. Suppose B times the central value of v
exceeds its boundary integral by d greater than zero. Choose a term uniformly within ε =
d/(4B) of v. Its scaled central value is within Bε of the target and its boundary integral
is at most the target integral plus Bε. Applying its submean property forces d ≤ 2Bε = d/2,
a contradiction.

Scope. The functions in the closure lemmas are continuous on the whole plane, while the
convergence and disc tests are restricted to U. These results establish closure properties
of comparison functions.
-/

theorem submean_uniform_limit {U : Set ℂ} {v : ℂ → ℝ} {F : ℕ → ℂ → ℝ}
    (h : TendstoUniformlyOn F v Filter.atTop U) (hv : Continuous v)
    (hc : ∀ n, Continuous (F n)) (hs : ∀ n, SubmeanOn (F n) U) :
    SubmeanOn v U := by
  intro z r hr hU
  let B : ℝ := 2 * π
  have hB : 0 < B := by dsimp [B]; positivity
  change B * v z ≤ ∫ θ in (0 : ℝ)..B, v (circleMap z r θ)
  by_contra! hbad
  let A := ∫ θ in (0 : ℝ)..B, v (circleMap z r θ)
  let ε := (B * v z - A) / (4 * B)
  have he : 0 < ε := div_pos (sub_pos.mpr hbad) (by positivity)
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp h ε he).exists
  have hz := abs_sub_lt_iff.mp (by simpa [Real.dist_eq] using (hn z (hU (mem_closedBall_self hr.le))) : |v z - F n z| < ε)
  have hvI := (hv.comp (continuous_circleMap z r)).intervalIntegrable
    (μ := MeasureTheory.volume) 0 B
  have hconst : IntervalIntegrable (fun _ : ℝ ↦ ε) MeasureTheory.volume 0 B :=
    continuous_const.intervalIntegrable _ _
  have hI : (∫ θ in (0 : ℝ)..B, F n (circleMap z r θ)) ≤ A + B * ε := by
    calc
      _ ≤ ∫ θ in (0 : ℝ)..B, v (circleMap z r θ) + ε := by
        apply intervalIntegral.integral_mono_on hB.le
          (((hc n).comp (continuous_circleMap z r)).intervalIntegrable _ _)
          (hvI.add hconst)
        intro θ _
        have ht : circleMap z r θ ∈ closedBall z r := by
          apply sphere_subset_closedBall
          simp [abs_of_pos hr]
        have hθ := abs_sub_lt_iff.mp (by simpa [Real.dist_eq] using (hn _ (hU ht)) : |v (circleMap z r θ) - F n (circleMap z r θ)| < ε)
        change F n (circleMap z r θ) ≤ v (circleMap z r θ) + ε
        linarith [hθ.2]
      _ = _ := by
        rw [show (∫ θ in (0 : ℝ)..B, v (circleMap z r θ) + ε) = _ from
          intervalIntegral.integral_add hvI hconst]
        simp [A, smul_eq_mul]
  have hl := (hs n z r hr hU).trans hI
  have hh := mul_le_mul_of_nonneg_left hz.1.le hB.le
  have heq : ε * (4 * B) = B * v z - A :=
    (div_mul_cancel₀ _ (by positivity))
  change B * F n z ≤ A + B * ε at hl
  nlinarith [mul_pos hB he]

section Periods

open Function
open scoped Matrix

/-!
## 7. Periods, lattices and compactness

[Read chapter 7](books/ComplexAnalysis.pdf#page=25)

A period ω of f satisfies f(z+ω) = f(z) for every z. The periods form an additive subgroup.
Two real-linearly independent periods generate a lattice, the set of their integer
combinations.

Lemma. A function with nonzero real period h factors through q(z) = exp(2πiz/h). Integer
linear combinations of two periods are periods.

Proof. Zero is a period since adding zero leaves the input unchanged. Repeating a translation gives positive multiples. Replacing z by z−ω proves
invariance under −ω, giving negative multiples too. Compose the translations for sums. For
q nonzero, choose a logarithm and set g(q) equal to f evaluated at h log(q)/(2πi). Any two
logarithms have equal real parts from the modulus, and their angles differ by whole
turns from equality of sine and cosine. Thus the arguments of f differ by an integer
multiple of h. The value at zero is immaterial because the exponential never vanishes.
No regularity of g is assumed or deduced. Chapter 9 develops the choice of logarithm.
-/

theorem factors_through_exponential {f : ℂ → ℂ} {h : ℝ} (hh : h ≠ 0)
    (hf : Periodic f (h : ℂ)) :
    ∃ g : ℂ → ℂ, ∀ z, g (Periodic.qParam h z) = f z :=
  ⟨Periodic.cuspFunction h f, Periodic.eq_cuspFunction hh hf⟩

theorem period_int_combination {f : ℂ → ℂ} {ω₁ ω₂ : ℂ}
    (h₁ : Periodic f ω₁) (h₂ : Periodic f ω₂) (m n : ℤ) :
    Periodic f (m • ω₁ + n • ω₂) :=
  (h₁.zsmul m).add_period (h₂.zsmul n)

/-!
Exercise. An entire function has periods ω₁ and ω₂ spanning the complex plane over the
reals. Prove that it is constant.

Hint. Find a compact set on which every value is attained. A half-open parallelogram will
not supply compactness.

Solution. Write z = xω₁ + yω₂ with real x and y. Subtract their integer parts times the
corresponding periods, leaving coefficients between zero and one. The value is unchanged by
the lemma. The closed unit square is compact and its image under the linear parametrization
followed by f is compact by continuity. The full range is contained in this bounded image.
Apply Liouville's theorem from Chapter 4.
-/

theorem entire_doubly_periodic_constant {f : ℂ → ℂ} {ω₁ ω₂ : ℂ}
    (hf : Differentiable ℂ f) (h₁ : Periodic f ω₁) (h₂ : Periodic f ω₂)
    (hspan : ∀ z : ℂ, ∃ x y : ℝ, z = x • ω₁ + y • ω₂) :
    ∃ a : ℂ, ∀ z, f z = a := by
  let K : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
  let p : ℝ × ℝ → ℂ := fun xy ↦ xy.1 • ω₁ + xy.2 • ω₂
  have hp : Continuous p :=
    (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
  have hk : IsCompact ((f ∘ p) '' K) :=
    (isCompact_Icc.prod isCompact_Icc).image (hf.continuous.comp hp)
  apply liouville hf
  apply hk.isBounded.subset
  rintro _ ⟨z, rfl⟩
  obtain ⟨x, y, he⟩ := hspan z
  refine ⟨(Int.fract x, Int.fract y),
    ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩, ?_⟩
  have hz : p (Int.fract x, Int.fract y) + (⌊x⌋ • ω₁ + ⌊y⌋ • ω₂) = z := by
    rw [he]
    change (x - (⌊x⌋ : ℝ)) • ω₁ + (y - (⌊y⌋ : ℝ)) • ω₂ +
      (⌊x⌋ • ω₁ + ⌊y⌋ • ω₂) = x • ω₁ + y • ω₂
    rw [sub_smul, sub_smul, ← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ]
    abel
  exact ((period_int_combination h₁ h₂ ⌊x⌋ ⌊y⌋ (p (Int.fract x, Int.fract y))).symm.trans
    (congrArg f hz))

/-!
Workshop. Take three pairs of complex coordinates. Suppose y₂−y₁ = m(x₂−x₁)
and y₃−y₁ = m(x₃−x₁), allowing coincident points. Show that the determinant with rows (x,y,1) vanishes.
This calculation occurs when expressing collinearity in elliptic addition formulas.

Hint. Subtract the first row from the others.

Solution. The last entries of the new rows are zero. Expand along that column. The
remaining determinant has second column equal to m times the first by the two secant
equations, so it vanishes. No division by a coordinate difference is needed.

Scope. The constancy argument assumes an entire function, excluding poles. The determinant
argument treats the explicit secant equations, including coincident points.
-/

theorem addition_determinant_of_secants {x₁ x₂ x₃ y₁ y₂ y₃ m : ℂ}
    (h₂ : y₂ - y₁ = m * (x₂ - x₁))
    (h₃ : y₃ - y₁ = m * (x₃ - x₁)) :
    Matrix.det !![x₁, y₁, 1; x₂, y₂, 1; x₃, y₃, 1] = 0 := by
  simp [Matrix.det_fin_three]

  linear_combination (x₃ - x₁) * h₂.symm + (x₂ - x₁) * h₃

end Periods

/-!
## 8. Analytic uniqueness and a formal differential equation

[Read chapter 8](books/ComplexAnalysis.pdf#page=28)

Theorem. Suppose f and g are analytic in a neighbourhood of every point of a connected set
U. If they agree arbitrarily close to a point of U at points distinct from that point, then
they agree throughout U. The nearby agreement points may lie outside U. Analyticity
in a neighbourhood lets us use them even when the accumulation point is on the boundary.

Proof. Expand f−g about the accumulation point. A first nonzero coefficient would allow us
to factor out a finite power of the displacement, leaving a continuous factor nonzero near
the centre. This would exclude nearby distinct zeros. Thus the difference vanishes locally.
The set of points of U with this property is relatively open, and the same argument at any
new limit point makes it relatively closed. Connectedness propagates the equality.

Example. This gives uniqueness on a connected overlap for analytic continuations agreeing
on a small open patch. In Lean the punctured neighbourhood condition is expressed with the
frequently quantifier.
-/

theorem analytic_continuation_unique {U : Set ℂ} {f g : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (hU : IsPreconnected U) (hz : z₀ ∈ U)
    (he : ∃ᶠ z in 𝓝[≠] z₀, f z = g z) : EqOn f g U :=
  hf.eqOn_of_preconnected_of_frequently_eq hg hU hz he

/-!
Exercise. Work with a formal power series w whose nth coefficient is a(n). Solve w″ = zw by
coefficient comparison, prescribing a(0) and a(1).

Hint. Isolate the constant term before shifting the index.

Solution. The constant term on the left is 2a(2) and the right has none, hence a(2) = 0.
For the coefficient of degree n+1 we get (n+3)(n+2)a(n+3) = a(n). Neither factor vanishes
for a natural index. Starting from the first three values, divide to define the subsequent
ones, separately along the three residue classes modulo three. Substitution cancels the two
factors and verifies the recurrence.
-/

def AiryRecurrence (a : ℕ → ℂ) : Prop :=
  a 2 = 0 ∧ ∀ n : ℕ, ((n : ℂ) + 3) * ((n : ℂ) + 2) * a (n + 3) = a n

noncomputable def airyCoefficients (a₀ a₁ : ℂ) : ℕ → ℂ
  | 0 => a₀
  | 1 => a₁
  | 2 => 0
  | n + 3 => airyCoefficients a₀ a₁ n / (((n : ℂ) + 3) * ((n : ℂ) + 2))

theorem airy_coefficients_recurrence (a₀ a₁ : ℂ) :
    AiryRecurrence (airyCoefficients a₀ a₁) := by
  refine ⟨rfl, fun n ↦ ?_⟩
  have h₃ : (n : ℂ) + 3 ≠ 0 := by norm_cast
  have h₂ : (n : ℂ) + 2 ≠ 0 := by norm_cast
  rw [airyCoefficients]
  field_simp

/-!
Workshop. Prove uniqueness of the coefficient sequence and independence of the two
sequences with initial pairs (1,0) and (0,1).

Hint. Use strong induction for uniqueness and inspect only two coordinates for
independence.

Solution. At indices zero and one the prescribed values agree. At index two both
coefficients vanish. At index n+3 solve the recurrence by division and use equality at
index n. This proves equality at all indices. In a vanishing linear combination, the
coefficient at index zero is precisely its first scalar and the coefficient at index one is
its second scalar. Both must be zero.

Scope. The identity theorem concerns analytic functions. The formal equation is solved coefficient by coefficient.
No assertion about convergence of the Airy series is needed.
-/

theorem airy_coefficients_unique {a : ℕ → ℂ} (ha : AiryRecurrence a) :
    a = airyCoefficients (a 0) (a 1) := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | 2 => exact ha.1
    | n + 3 =>
      have h₃ : (n : ℂ) + 3 ≠ 0 := by norm_cast
      have h₂ : (n : ℂ) + 2 ≠ 0 := by norm_cast
      rw [airyCoefficients, ← ih n (by omega)]
      apply (eq_div_iff (mul_ne_zero h₃ h₂)).mpr
      simpa only [mul_comm (a (n + 3))] using ha.2 n

theorem airy_standard_independent (c d : ℂ)
    (h : ∀ n, c * airyCoefficients 1 0 n + d * airyCoefficients 0 1 n = 0) :
    c = 0 ∧ d = 0 := by
  exact ⟨by simpa [airyCoefficients] using h 0, by simpa [airyCoefficients] using h 1⟩

/-!
Definition. Regard a formal series as its coefficient sequence. Differentiation D
shifts left and multiplies the new coefficient at n by n+1. Multiplication X by
the variable inserts a zero at the front. Equality means equality at every index.

Theorem. The equation D(Da) = Xa is equivalent to the recurrence above. Each pair of
initial coefficients determines exactly one formal solution.

Proof. At index zero equality says 2a₂ = 0. At index n+1 it says
(n+2)(n+3)aₙ₊₃ = aₙ. These cases exhaust the indices in both directions. The
recursive sequence supplies a solution with the prescribed initial pair. Any other
solution satisfies the same recurrence, so the uniqueness proof applies.
-/

noncomputable def formalD (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  ((n : ℂ) + 1) * a (n + 1)

noncomputable def formalX (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => a n

theorem airy_equation_iff (a : ℕ → ℂ) :
    formalD (formalD a) = formalX a ↔ AiryRecurrence a := by
  have step (n : ℕ) : formalD (formalD a) (n + 1) =
      ((n : ℂ) + 3) * ((n : ℂ) + 2) * a (n + 3) := by
    simp only [formalD, Nat.cast_add, Nat.cast_one]
    ring
  constructor
  · intro h
    refine ⟨?_, fun n ↦ ?_⟩
    · have h0 := congrFun h 0
      simpa [formalD, formalX, mul_eq_zero] using h0
    · exact (step n).symm.trans (congrFun h (n + 1))
  · intro h
    funext n
    cases n with
    | zero => simp [formalD, formalX, h.1]
    | succ n => exact (step n).trans (h.2 n)

theorem airy_formal_solution (u v : ℂ) :
    ∃! a : ℕ → ℂ, a 0 = u ∧ a 1 = v ∧ formalD (formalD a) = formalX a := by
  refine ⟨airyCoefficients u v, ⟨rfl, rfl, (airy_equation_iff _).mpr
    (airy_coefficients_recurrence u v)⟩, ?_⟩
  rintro a ⟨hu, hv, he⟩
  simpa only [hu, hv] using airy_coefficients_unique ((airy_equation_iff a).mp he)

section Branches

open Complex

/-!
## 9. Choosing a logarithm

[Read chapter 9](books/ComplexAnalysis.pdf#page=31)

The factorization in Chapter 7 used one logarithm of each nonzero value. Which one
can we choose continuously? Walk around the unit circle from angle zero to angle 2π.
The input returns to one while the running angle has increased by a full turn.

Definition. Write a nonzero z as r exp(iθ) with r positive. Its principal argument is
the unique angle greater than −π and at most π giving this representation. The principal logarithm is
Log z = log r + iθ. A branch on an open set is a holomorphic choice of logarithm there.

Lemma. Exponentiating Log z gives z. Conversely Log(exp w) = w whenever the imaginary
part of w is greater than −π and at most π. Two inputs have the same exponential precisely when they
differ by an integer multiple of 2πi.

Proof. In exp(x+iy) = exp(x)(cos y + i sin y), the modulus determines x uniquely.
Equality of the two unit vectors means the difference of the angles has cosine one
and sine zero, hence is a multiple of 2π. Conversely that change leaves both
coordinates unchanged. Choosing the unique representative in the stated interval
gives both inverse identities.
-/

theorem principal_right_inverse {z : ℂ} (hz : z ≠ 0) : exp (log z) = z :=
  Complex.exp_log hz

theorem principal_strip {w : ℂ} (hl : -π < w.im) (hr : w.im ≤ π) :
    log (exp w) = w :=
  Complex.log_exp hl hr

theorem exponential_fibres (x y : ℂ) :
    exp x = exp y ↔ ∃ k : ℤ, x = y + k * (2 * π * I) :=
  Complex.exp_eq_exp_iff_exists_int

/-!
Theorem. On the slit plane, obtained by deleting the nonpositive real axis, Log has
derivative 1/z.

Proof. Near a point off the cut the polar angle varies continuously. Indeed for a
nearby point z+h the ratio (z+h)/z has positive real part, so its angle is the
arctangent of its imaginary part divided by its real part. This correction tends to
zero and stays inside the available margin to the cut. Put u = Log(z+h)−Log z.
Then u tends to zero, and exp u = 1+h/z. For h nonzero, u is nonzero and
u/h = (1/z) u/(exp u−1). The exponential series gives the last ratio limit one.
-/

theorem logarithm_derivative {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt log z⁻¹ z :=
  Complex.hasDerivAt_log hz

/-!
Exercise. Exactly when does Log(xy) = Log x + Log y for nonzero x and y?

Hint. Add the angles before choosing a representative.

Solution. The real parts add by multiplicativity of modulus. The sum of the two
angles is an argument of the product. It is the chosen one precisely when it exceeds −π
and is at most π. In particular the left endpoint is excluded.

Example. The two factors −1 each have principal logarithm πi. Their product is one,
whose logarithm is zero. The discrepancy is exactly 2πi.
-/

theorem principal_product {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    log (x * y) = log x + log y ↔ arg x + arg y ∈ Ioc (-π) π :=
  Complex.log_mul_eq_add_log_iff hx hy

theorem two_negative_factors :
    log ((-1 : ℂ) * (-1)) = 0 ∧ log (-1) + log (-1) = 2 * π * I := by
  constructor
  · rw [neg_mul_neg, one_mul, Complex.log_one]
  · rw [Complex.log_neg_one]
    ring

/-!
Workshop. Give a correction rule when the sum of the arguments is outside the
principal interval. Then show that Log(exp w) differs from w by an integer multiple of 2πi.

Hint. A sum of two principal angles lies above −2π and at most 2π.

Solution. Subtract 2πi above the upper endpoint and add 2πi at or below the lower
endpoint. In either case the corrected angle is the unique representative.
For arbitrary w the exponential of Log(exp w) equals exp w, so the fibre lemma
supplies the required integer. The integer can depend on w.

Scope. Inverse identities use nonzero inputs or a specified strip. Differentiability
uses the open slit plane. The value on the negative axis is a convention.
-/

theorem wrap_above {x y : ℂ} (h : π < arg x + arg y) :
    log (x * y) = log x + log y - 2 * π * I :=
  Complex.log_mul_eq_add_log_sub_two_pi_mul_I_iff.mpr h

theorem wrap_below {x y : ℂ} (h : arg x + arg y ≤ -π) :
    log (x * y) = log x + log y + 2 * π * I :=
  Complex.log_mul_eq_add_log_add_two_pi_mul_I_iff.mpr h

theorem logarithm_turns (w : ℂ) :
    ∃ k : ℤ, log (exp w) = w + k * (2 * π * I) :=
  (exponential_fibres _ _).mp (principal_right_inverse (exp_nonzero w))

end Branches

/-!
## 10. Filling a puncture

[Read chapter 10](books/ComplexAnalysis.pdf#page=34)

For a fixed centre a, the expression (f(z)−f(a))/(z−a) seems to fail at exactly
the point where it is most useful. We will recover a value there in two ways.

Definition. A punctured neighbourhood of a contains every point sufficiently near a
except possibly a itself. An isolated singularity is removable if the function
admits a holomorphic extension across that point. Lean treats a function as already
defined everywhere. Updating its value at a replaces any arbitrary old value.

Theorem. If f is continuous at a and complex differentiable throughout some
punctured neighbourhood of a, it is analytic at a.

Proof. Choose a closed disc so small that the assumptions hold on it. The
exceptional-point triangle argument of Chapter 4 applies. Its segment integral gives
a primitive F with F′ = f everywhere in the open disc, including at a. Thus F is
holomorphic and has a power series. Differentiating that series proves the claim.
-/

theorem continuous_puncture {f : ℂ → ℂ} {a : ℂ}
    (hd : ∀ᶠ z in 𝓝[≠] a, DifferentiableAt ℂ f z) (hc : ContinuousAt f a) :
    AnalyticAt ℂ f a :=
  Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hd hc

/-!
Exercise. Let U contain a neighbourhood of a. Show that differentiability on U is
equivalent to differentiability there of the divided difference, filled at a with f′(a).

Hint. To recover f, multiply the filled quotient by z−a and add f(a).

Solution. In the forward direction the quotient is differentiable away from a.
At a the definition of derivative gives continuity, so the puncture theorem
applies. Conversely the reconstruction identity holds everywhere, including at a.
Sums and products preserve differentiability, including within U at its boundary.
Lean writes the filled quotient as dslope.
-/

theorem filled_quotient {f : ℂ → ℂ} {U : Set ℂ} {a : ℂ} (hU : U ∈ 𝓝 a) :
    DifferentiableOn ℂ (dslope f a) U ↔ DifferentiableOn ℂ f U :=
  Complex.differentiableOn_dslope hU

/-!
Example. For the square at a, the missing value is 2a. Away from a factor the
difference of squares, giving z+a. Evaluating z+a at z = a gives 2a, the derivative
of the square at a computed in Chapter 2.
-/

theorem square_filling {z a : ℂ} (h : z ≠ a) :
    (z ^ 2 - a ^ 2) / (z - a) = z + a := by
  apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
  ring

/-!
Workshop. Suppose U contains a neighbourhood of a. A function is differentiable on
U with a removed and bounded in modulus there. Show how to repair the missing value
even when no limit has been supplied.

Hint. Use two powers of z−a so that differentiability at a can be tested directly.

Solution. Define g(z) = (z−a)²f(z), setting g(a) = 0. If M bounds the modulus
of f then the difference quotient of g at a has norm at most M‖z−a‖. Hence
g′(a) = 0. The power series of g starts in degree at least two. Remove two factors
of z−a to get an analytic function agreeing with f nearby off a. Its constant term
is the punctured limit. Updating f with this limit preserves differentiability at
every other point because the functions agree locally there.

Scope. The last theorem uses boundedness on the specified punctured set. For a
local extension choose that set to be a sufficiently small disc.
-/

theorem repair_bounded_puncture {f : ℂ → ℂ} {U : Set ℂ} {a : ℂ}
    (hU : U ∈ 𝓝 a) (hd : DifferentiableOn ℂ f (U \ {a}))
    (hb : BddAbove ((norm ∘ f) '' (U \ {a}))) :
    DifferentiableOn ℂ (Function.update f a (limUnder (𝓝[≠] a) f)) U :=
  Complex.differentiableOn_update_limUnder_of_bddAbove hU hd hb

section Coefficients

open Complex

/-!
## 11. Residues and higher derivatives

[Read chapter 11](books/ComplexAnalysis.pdf#page=36)

Definition. In an expansion in integer powers of z−w the residue is the coefficient
of (z−w)⁻¹. A pole of order m has a nonzero leading term of degree −m and no lower
terms. Our integrands are quotients of a holomorphic numerator by a positive power
of z−w. A zero of the numerator may lower the order or remove the singularity.

Theorem. Suppose f is holomorphic inside a disc and continuous on its closure.
For w strictly inside, integrate f(z)/(z−w)ⁿ⁺¹ around its positive boundary.
The answer is 2πi times f⁽ⁿ⁾(w)/n!, for every natural n including zero.

Proof. Write the Cauchy formula for f(w+h). Expand its kernel in powers of h.
On the original circle the distance to w is at least d = R−‖w−c‖, positive.
For ‖h‖ at most d/2 the kernel terms have norms bounded by 2⁻ⁿ/d, so one may
integrate term by term. The coefficient of hⁿ is the desired integral divided by
2πi. Differentiating the resulting series n times at zero multiplies this coefficient
by n! and annihilates all other terms there. This is also the residue computation,
since division by the prescribed power shifts the Taylor coefficients down by n+1.
-/

theorem cauchy_coefficients {f : ℂ → ℂ} {c w : ℂ} {R : ℝ} (n : ℕ)
    (hf : DiffContOnCl ℂ f (ball c R)) (hw : w ∈ ball c R) :
    (∮ z in C(c, R), (1 / (z - w) ^ (n + 1)) • f z) =
      (2 * π * I / n.factorial : ℂ) • iteratedDeriv n f w :=
  hf.circleIntegral_one_div_sub_pow_smul n hw

/-!
Exercise. Evaluate the same integral for a squared denominator at the centre.
What is the answer when the numerator is the exponential and the centre is zero?

Hint. The coefficient at degree one is the derivative. The first two terms of the
exponential are 1 and z.

Solution. With n = 1 the factorial disappears and the formula gives 2πi f′(c).
At zero the exponential has derivative one, giving 2πi. The double pole still
contributes through its term of degree −1.
-/

theorem double_pole {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DiffContOnCl ℂ f (ball c R)) :
    (∮ z in C(c, R), (1 / (z - c) ^ 2) • f z) = (2 * π * I : ℂ) • deriv f c :=
  hf.deriv_eq_smul_circleIntegral hR

theorem exponential_double_pole {R : ℝ} (hR : 0 < R) :
    (∮ z in C((0 : ℂ), R), (1 / (z - 0) ^ 2 : ℂ) • exp z) = 2 * π * I := by
  have hd : DiffContOnCl ℂ exp (ball (0 : ℂ) R) :=
    Complex.differentiable_exp.diffContOnCl
  rw [double_pole hR hd, Complex.deriv_exp, Complex.exp_zero, smul_eq_mul, mul_one]

/-!
Workshop. Keep the holomorphy and continuity assumptions on a disc of radius R
greater than zero. Suppose the modulus of f on the circle is bounded by M. Bound the nth
derivative at the centre. Explain the dependence on the radius by working out n = 2.

Hint. The path length cancels one factor in the denominator.

Solution. The norm of the integral is at most 2πR times M/Rⁿ⁺¹. Multiply by n!
and divide by 2π. The result is n!M/Rⁿ. For n = 2 this gives 2M/R². Although
the argument estimates derivatives inside the disc, only the boundary values need
a numerical bound.

Scope. These are single-centre residue calculations with a holomorphic numerator.
The contour is a circle. The evaluation point may differ from its centre in the first formula.
-/

theorem cauchy_estimates {f : ℂ → ℂ} {c : ℂ} {R M : ℝ} (n : ℕ) (hR : 0 < R)
    (hf : DiffContOnCl ℂ f (ball c R)) (hM : ∀ z ∈ sphere c R, ‖f z‖ ≤ M) :
    ‖iteratedDeriv n f c‖ ≤ n.factorial * M / R ^ n :=
  Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR hf hM

theorem second_derivative_estimate {f : ℂ → ℂ} {c : ℂ} {R M : ℝ} (hR : 0 < R)
    (hf : DiffContOnCl ℂ f (ball c R)) (hM : ∀ z ∈ sphere c R, ‖f z‖ ≤ M) :
    ‖iteratedDeriv 2 f c‖ ≤ 2 * M / R ^ 2 := by
  simpa [Nat.factorial] using cauchy_estimates 2 hR hf hM

end Coefficients

/-!
## 12. Boundary values and open images

[Read chapter 12](books/ComplexAnalysis.pdf#page=38)

Return to the first example. Knowing the boundary values of an arbitrary continuous
function leaves room for changes inside. For two holomorphic functions, a bound
on their difference along the boundary controls the error throughout the domain.

Theorem. Let U be a bounded open set. Suppose f is holomorphic there and continuous
on its closure. If ‖f‖ ≤ M on the boundary, the same bound holds on the closure.
The formal version also permits arbitrary bounded sets, using differentiability within U.

Proof. The empty case is vacuous. Otherwise the continuous modulus has a maximum on
the compact closure. If its value exceeds M, the maximum occurs in the interior.
On the connected component there, Chapter 4 forces f to be constant. That component
has a boundary point because it is nonempty and bounded. Its boundary lies on the
boundary of U, since a disc about any interior point meeting the component would
join it. By continuity the same excessive modulus is attained on the boundary,
a contradiction. For a general set use its interior in this argument. Every point
of the closure outside the interior already lies on the frontier.
-/

theorem boundary_bound {U : Set ℂ} {f : ℂ → ℂ} {M : ℝ} {w : ℂ}
    (hU : Bornology.IsBounded U) (hf : DiffContOnCl ℂ f U)
    (hM : ∀ z ∈ frontier U, ‖f z‖ ≤ M) (hw : w ∈ closure U) : ‖f w‖ ≤ M :=
  Complex.norm_le_of_forall_mem_frontier_norm_le hU hf hM hw

/-!
Exercise. Under the same assumptions on two functions f and g, suppose the error
‖f−g‖ is at most ε on the boundary. Give the best universal bound in the closure.
Deduce uniqueness when the boundary values agree.

Hint. Subtraction preserves both regularity assumptions. Test a constant error.

Solution. Apply the theorem to f−g to obtain the bound ε at each point. For any
nonnegative ε the constant functions ε and zero have error ε everywhere, so there is
no smaller universal bound on a nonempty closure. Taking zero forces equality.
-/

theorem boundary_stability {U : Set ℂ} {f g : ℂ → ℂ} {ε : ℝ} {w : ℂ}
    (hU : Bornology.IsBounded U) (hf : DiffContOnCl ℂ f U) (hg : DiffContOnCl ℂ g U)
    (he : ∀ z ∈ frontier U, ‖f z - g z‖ ≤ ε) (hw : w ∈ closure U) :
    ‖f w - g w‖ ≤ ε :=
  boundary_bound (f := f - g) (w := w) hU (hf.sub hg) he hw

theorem sharp_constant_error (U : Set ℂ) (ε : ℝ) (he : 0 ≤ ε) :
    ∃ f g : ℂ → ℂ, DiffContOnCl ℂ f U ∧ DiffContOnCl ℂ g U ∧
      (∀ z ∈ frontier U, ‖f z - g z‖ ≤ ε) ∧ (∀ z ∈ closure U, ‖f z - g z‖ = ε) := by
  have eq : ‖(ε : ℂ) - 0‖ = ε := by
    rw [sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg he]
  exact ⟨fun _ ↦ ε, fun _ ↦ 0, diffContOnCl_const, diffContOnCl_const,
    fun _ _ ↦ eq.le, fun _ _ ↦ eq⟩

theorem boundary_uniqueness {U : Set ℂ} {f g : ℂ → ℂ}
    (hU : Bornology.IsBounded U) (hf : DiffContOnCl ℂ f U) (hg : DiffContOnCl ℂ g U)
    (he : EqOn f g (frontier U)) : EqOn f g (closure U) :=
  Complex.eqOn_closure_of_eqOn_frontier hU hf hg he

/-!
Lemma. If a function is holomorphic near a local minimum of its modulus, it is
locally constant there or its value is zero.

Proof. A nonzero value stays nonzero on a small disc by continuity. The reciprocal
then attains its largest modulus at the centre, so it is constant on that disc.
Taking reciprocals again proves the assertion.
-/

theorem local_minimum {f : ℂ → ℂ} {c : ℂ}
    (hf : ∀ᶠ z in 𝓝 c, DifferentiableAt ℂ f z) (hc : IsLocalMin (norm ∘ f) c) :
    (∀ᶠ z in 𝓝 c, f z = f c) ∨ f c = 0 :=
  Complex.eventually_eq_or_eq_zero_of_isLocalMin_norm hf hc

/-!
Theorem. If f is analytic near each point of a connected set U, either it is constant
on U or it sends every open subset of U that is open in the plane to an open set.

Proof. Assume f is nonconstant. Around a point a of such an open subset take a small
closed disc inside it. Shrink the disc until f(z)−f(a) has no other zero there.
This is possible by Chapter 8. Its modulus on the boundary has a positive minimum m.
For ‖w−f(a)‖ less than m/2 the modulus of f−w on the boundary exceeds m/2, but
at a it is below m/2. Its minimum on the closed disc is attained inside. The lemma
forces a zero, since local constancy would propagate to U. The image therefore contains
an open disc about f(a).
-/

theorem open_image_alternative {U : Set ℂ} {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hU : IsPreconnected U) :
    (∃ w, ∀ z ∈ U, f z = w) ∨ ∀ S ⊆ U, IsOpen S → IsOpen (f '' S) :=
  hf.is_constant_or_isOpen hU

/-!
Workshop. Let U be open and connected. If the real part of an analytic function
is constant throughout U, what freedom remains in the imaginary part?

Hint. Draw the image inside a vertical line and try to fit a disc into it.

Solution. No positive disc lies in that line, since a small horizontal displacement
leaves it. The image of the nonempty domain cannot be open. The constant alternative
therefore holds and both coordinates are fixed.
-/

theorem fixed_real_part {U : Set ℂ} {f : ℂ → ℂ} {b : ℝ}
    (hf : AnalyticOnNhd ℂ f U) (hr : ∀ z ∈ U, (f z).re = b)
    (ho : IsOpen U) (hc : IsConnected U) : ∃ w, ∀ z ∈ U, f z = w :=
  hf.eq_const_of_re_eq_const hr ho hc

/-!
Exercise. Holomorphic f and g have equal real parts on a connected open set U.
Describe f−g. Does equality of the functions at one point suffice for equality on U?

Hint. Apply the workshop to the difference.

Solution. The real part of f−g is zero. By the workshop this analytic difference
is a constant, necessarily of the form ti with t real. Agreement at one point
forces this constant to vanish, giving equality on U.

Scope. Boundary control uses boundedness. The open mapping alternative uses ambient
open subsets, including when U itself is not open.
-/

theorem imaginary_ambiguity {U : Set ℂ} {f g : ℂ → ℂ}
    (ho : IsOpen U) (hc : IsConnected U)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hr : ∀ z ∈ U, (f z).re = (g z).re) :
    ∃ t : ℝ, ∀ z ∈ U, f z - g z = t * Complex.I := by
  have hd : AnalyticOnNhd ℂ (fun z ↦ f z - g z) U :=
    fun z hz ↦ (hf.analyticOnNhd ho z hz).sub (hg.analyticOnNhd ho z hz)
  have he : ∀ z ∈ U, (f z - g z).re = 0 :=
    fun z hz ↦ by rw [Complex.sub_re, hr z hz, sub_self]
  obtain ⟨t, ht⟩ := hd.eq_re_add_const_mul_I_of_re_eq_const he ho hc
  exact ⟨t, fun z hz ↦ by simpa only [Complex.ofReal_zero, zero_add] using ht z hz⟩

theorem recover_from_real_part {U : Set ℂ} {f g : ℂ → ℂ} {a : ℂ}
    (ho : IsOpen U) (hc : IsConnected U)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hr : ∀ z ∈ U, (f z).re = (g z).re) (ha : a ∈ U) (he : f a = g a) :
    EqOn f g U := by
  obtain ⟨t, ht⟩ := imaginary_ambiguity ho hc hf hg hr
  intro z hz
  exact sub_eq_zero.mp ((ht z hz).trans ((ht a ha).symm.trans (sub_eq_zero.mpr he)))

open Asymptotics Bornology

/-!
## 13. Growth at infinity and polynomial roots

[Read chapter 13](books/ComplexAnalysis.pdf#page=41)

An entire function has a power series at each point. How can we tell when the
series at zero stops? Chapter 11 lets us use circles of arbitrarily large radius.

Definition. Write f = O(zⁿ) at infinity when there are constants C and R such that
‖f(z)‖ ≤ C‖z‖ⁿ whenever ‖z‖ exceeds R. The constants are chosen once for the whole
exterior region. Lean uses the filter cobounded for this condition.

Theorem. An entire f has growth O(zⁿ) if and only if it equals a polynomial of
degree at most n, allowing the zero polynomial.

Proof. For k greater than n apply the kth derivative estimate at zero on a circle
of radius r greater than R. It gives k! C rⁿ/rᵏ, which tends to zero as r grows.
Thus every coefficient above degree n vanishes. The resulting polynomial agrees
with f near zero and hence on the connected plane by Chapter 8. Conversely, when
‖z‖ ≥ 1, each power up to n is bounded in modulus by ‖z‖ⁿ. Sum the absolute values
of the coefficients to obtain C.
-/

theorem polynomial_growth {n : ℕ} {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    f =O[cobounded ℂ] (· ^ n) ↔ ∃ p : Polynomial ℂ, p.natDegree ≤ n ∧ f = p.eval :=
  hf.isBigO_pow_iff_exists_eq_polynomial_eval

/-!
Exercise. Suppose an entire function has a finite limit L at infinity. Determine
its value at any given point x.

Hint. Separate a compact central region from its complement.

Solution. Outside a compact set the values are within one of L, hence bounded.
On the compact set continuity supplies a bound. Liouville gives a constant, and
uniqueness of the limit identifies that constant as L. The filter cocompact means
outside successive compact sets.
-/

theorem entire_finite_limit {f : ℂ → ℂ} {L : ℂ} (hf : Differentiable ℂ f)
    (hl : Tendsto f (cocompact ℂ) (𝓝 L)) (x : ℂ) : f x = L :=
  hf.apply_eq_of_tendsto_cocompact x hl

/-!
Theorem. Every complex polynomial of positive degree has a complex root.

Proof. Let the leading term be a zⁿ with a nonzero and n positive. Dividing by zⁿ
makes every lower power tend to zero at infinity. Eventually the modulus of the
quotient is at least ‖a‖/2. Thus the modulus of the polynomial tends to infinity.
If it had no root, its reciprocal would be entire and tend to zero. The exercise
would force the reciprocal to be zero everywhere, impossible for the reciprocal
of a nonzero complex number.
-/

theorem polynomial_root {p : Polynomial ℂ} (hp : 0 < p.degree) :
    ∃ z : ℂ, p.IsRoot z :=
  Complex.exists_root hp

/-!
Workshop. The existence theorem does not tell us how many different roots occur.
Classify the roots of z² + 1 and compare them with the roots of (z−i)².

Hint. Factor the first polynomial using i² = −1. A product vanishes in a field if
and only if a factor does.

Solution. The first factors as (z−i)(z+i), so its roots are i and −i. These differ
because their imaginary parts are one and minus one. The second has the same factor
twice. Its only root is i. The opening squaring diagram and this example both trace
the loss of a sign when we square a number.

Scope. The fundamental theorem here gives existence of a root. The two quadratics
are solved explicitly. No general numerical root-finding procedure is assumed.
-/

theorem quadratic_roots (z : ℂ) :
    z ^ 2 + 1 = 0 ↔ z = Complex.I ∨ z = -Complex.I := by
  have fac : z ^ 2 + 1 = (z - Complex.I) * (z + Complex.I) := by
    linear_combination Complex.I_sq
  rw [fac, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

theorem distinct_imaginary_roots : Complex.I ≠ -Complex.I := by
  intro h
  have hi := congrArg Complex.im h
  norm_num at hi

theorem repeated_root (z : ℂ) : (z - Complex.I) ^ 2 = 0 ↔ z = Complex.I := by
  rw [pow_two, mul_eq_zero, or_self, sub_eq_zero]

/-!
[Check the declaration index](books/ComplexAnalysis.pdf#page=43)

-/

end MathBooks.ComplexAnalysis
