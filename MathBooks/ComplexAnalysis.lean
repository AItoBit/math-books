-- Adapted and extended Lean proofs from AItoBit/mathematics, 4th year/Complex Analysis.
-- Source revision 18864285e68a6fa27bd9a294659cf79518f14324 (Apache-2.0).
module

public import Mathlib.Analysis.Analytic.IsolatedZeros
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

A complex function can look like a distortion of a grid, a convergent power series or an
integrand on a curve. This course moves between those descriptions. In each workshop
identify the step that would break at a pole, on a boundary or with insufficient
convergence.

Reading routes. For geometry follow Chapters 1, 3, 4, 6 and 7. For series follow Chapters
1, 2, 4, 5 and 8. The full route uses all eight chapters in order. A background in
single-variable calculus, limits and linear algebra will help.

Notation. Write i² = −1, z = x + iy and conjugate z by changing the sign of y. A disc is
open unless its boundary is explicitly included. A function is holomorphic on an open set
if its complex difference quotient has a limit at each point. It is analytic there if
locally given by convergent power series. In one complex variable the two conditions are
equivalent, as reflected by the library results used below.
-/

/-!
## 1. Squared distance and conjugation

[Read chapter 1](books/ComplexAnalysis.pdf#page=3)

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
Example. The reciprocal of z has components x/N(z) and −y/N(z). For z nonzero multiply
numerator and denominator by the conjugate of z. Lean sets the inverse of zero to zero, so
both component equations also hold there. Conjugating (z−1)/(z+1) conjugates only the
variable, because conjugation fixes real constants and respects division.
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

theorem cosine_triple (θ : ℝ) :
    Real.cos (3 * θ) = Real.cos θ ^ 3 - 3 * Real.cos θ * Real.sin θ ^ 2 := by
  rw [show 3 * θ = (θ + θ) + θ by ring, Real.cos_add, Real.cos_add, Real.sin_add]
  ring

end Modulus

open Filter Set
open scoped Topology

/-!
## 2. Analytic functions and geometric decay

[Read chapter 2](books/ComplexAnalysis.pdf#page=6)

A sequence tends to w if each neighbourhood of w eventually contains every term. The
expression Tendsto in Lean specifies both the source filter, here the tail of the natural
numbers, and the target neighbourhood filter.

Lemma. A converging complex sequence is bounded. An analytic function followed by a
function analytic at its image is analytic at the original point.

Proof. A tail is within distance one of the limit. Enlarge the radius to contain the finite
initial segment. For composition, expand the outer function at the image point. On a
sufficiently small disc the sum of the absolute values of the nonconstant terms of the
inner expansion is smaller than the outer radius of convergence. The resulting absolutely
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

[Read chapter 3](books/ComplexAnalysis.pdf#page=9)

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
Exercise. Write T(z) = (az+b)/(cz+d) and Δ = ad−bc. Find T(x)−T(y). Use this to prove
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

[Read chapter 4](books/ComplexAnalysis.pdf#page=12)

Parametrize the positively oriented circle by c + R exp(it), with t from 0 to 2π and R
positive. A contour integral is the ordinary integral of the function along this path
multiplied by its velocity.

Theorem. For a function complex differentiable on the closed disc, its circular integral is
zero. If f is holomorphic inside and continuous on the closure, the integral of f(z)/(z−w)
for interior w is 2πi f(w).

Proof. The disc case of Cauchy's theorem follows by using a primitive on the open disc and
letting concentric inner circles approach the boundary by continuity. To see the primitive
construction, fix the centre and integrate along a segment to the argument. Cauchy's
triangle theorem makes a small increment the integral along the joining segment, whose
quotient by the increment tends to the integrand. For the second formula remove the value
f(w) in the numerator. The difference quotient extends analytically at w and integrates to
zero. The remaining reciprocal winds once: shrink the contour to a small positive circle
about w inside the disc, then the parametrized integrand times its velocity is i. Lean
invokes the disc theorems from Mathlib.
-/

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
Workshop. Suppose ‖f‖ ≤ M on the closed disc of radius R about zero, with f complex
differentiable there. Bound the derivative at w inside it. Deduce why an entire bounded
function must be constant.

Hint. Find a disc centred at w inside the original one.

Solution. Take radius r = R−‖w‖. The triangle inequality gives the inclusion.
Differentiating Cauchy's formula at the centre puts the squared denominator under the
integral. The length 2πr and integrand bound M/r², divided by 2π, give M/r. For an entire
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
Lemma. A holomorphic self-map f of the unit disc fixing zero satisfies ‖f(z)‖ ≤ ‖z‖ there.

Proof. The quotient f(z)/z extends at zero with value f′(0). On the circle of radius r less
than one its norm is at most 1/r. The maximum modulus principle transfers that bound
inside. Fix z and let r increase to one. Multiply by ‖z‖ and use the fixed point condition
at zero.

Scope. The contour formulas concern circles. The derivative estimate uses an interior point
and a closed-disc bound. The last statement is the inequality in Schwarz's lemma.
-/

theorem schwarz_disc {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1))
    (hm : MapsTo f (ball 0 1) (ball 0 1)) (h0 : f 0 = 0) (hz : ‖z‖ < 1) :
    ‖f z‖ ≤ ‖z‖ :=
  Complex.norm_le_norm_of_mapsTo_ball hf (fun _ hw ↦ ball_subset_closedBall (hm hw)) h0 hz

end Contours

/-!
## 5. Infinite products and locally uniform limits

[Read chapter 5](books/ComplexAnalysis.pdf#page=15)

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
k raised to σ+1, by integrating the derivative. This difference series is locally uniformly
convergent on Re(s) positive. It therefore supplies a holomorphic remainder near one.
Multiplication by s−1 leaves limit one. The formal proof uses Mathlib's zeta continuation
and residue theorems.

Scope. The binary product limit is ordered. The reindexing lemma assumes the stronger
finite-subset convergence. The zeta limit is punctured and uses the continued function.
-/

theorem zeta_dirichlet_series {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = ∑' n : ℕ, 1 / (n + 1 : ℂ) ^ s :=
  zeta_eq_tsum_one_div_nat_add_one_cpow hs

theorem zeta_residue :
    Tendsto (fun s ↦ (s - 1) * riemannZeta s) (𝓝[≠] (1 : ℂ)) (𝓝 1) :=
  riemannZeta_residue_one

/-!
## 6. Disc maps and the submean inequality

[Read chapter 6](books/ComplexAnalysis.pdf#page=18)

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

Lemma. Sums and pointwise maxima preserve this property for continuous functions.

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
Workshop. Suppose continuous functions with the submean property converge uniformly on U to
a continuous function v. Prove the same inequality for v.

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

[Read chapter 7](books/ComplexAnalysis.pdf#page=22)

A period ω of f satisfies f(z+ω) = f(z) for every z. The periods form an additive subgroup.
Two real-linearly independent periods generate a lattice, the set of their integer
combinations.

Lemma. A function with nonzero real period h factors through q(z) = exp(2πiz/h). Integer
linear combinations of two periods are periods.

Proof. Repeating a translation gives positive multiples. Replacing z by z−ω proves
invariance under −ω, giving negative multiples too. Compose the translations for sums. For
q nonzero, choose a logarithm and set g(q) equal to f evaluated at h log(q)/(2πi). Any two
logarithms differ by 2πi times an integer, so the arguments of f differ by an integer
multiple of h. The value at zero is immaterial because the exponential never vanishes.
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
Workshop. In the plane of coordinates (x,y), suppose two secants from the first of three
points have the same finite slope m. Show that the determinant with rows (x,y,1) vanishes.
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

[Read chapter 8](books/ComplexAnalysis.pdf#page=24)

Theorem. Suppose f and g are analytic in a neighbourhood of every point of a connected set
U. If they agree arbitrarily close to a point of U at points distinct from that point, then
they agree throughout U.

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

Scope. The identity theorem concerns analytic functions. The differential equation exercise
proves existence and uniqueness of formal coefficients and their independence. Turning them
into analytic solutions would also require convergence and termwise differentiation.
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
[Check the declaration index](books/ComplexAnalysis.pdf#page=26)

-/

end MathBooks.ComplexAnalysis
