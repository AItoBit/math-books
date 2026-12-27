-- Adapted and extended Lean proofs from AItoBit/mathematics, third year.
-- Source revision 18864285e68a6fa27bd9a294659cf79518f14324 (Apache-2.0).
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.LinearCombination

namespace MathBooks.Fourier

open Filter MeasureTheory
open scoped Topology Real FourierTransform InnerProductSpace

/-!
# Fourier analysis

A string vibrates while its endpoints stay fixed. A microphone samples a note
at finitely many times. Which frequencies can explain the signal, and what
does it mean to reconstruct it? Our answers depend on the domain and on
whether error is measured pointwise, uniformly or in mean square.

Reading routes. To predict which overtones disappear from a plucked
string, read Chapters 1–3, 10 and 13. For inversion and Gaussian sampling,
follow Chapters 2, 3, 5, 6, 11, 14 and 15. For finite records and arithmetic,
read Chapters 2, 4, 7, 12 and 8. Chapter 9 develops the complex arithmetic
needed throughout. Read it first if phase or absolute convergence is
unfamiliar. For error estimates and averaging, continue from Chapters 3
and 10 to Chapters 16 and 17. To recover a noisy recording, go from
Chapters 7 and 12 to Chapters 18–20. Each workshop has a hint and a
solution. Try solving it on paper before opening either one.

Prerequisites. We assume calculus, linear algebra and the basic convergence
theorems for integrals. We write i for the imaginary unit. The number
exp(iθ) has modulus one and angle θ in radians. A full turn adds 2π to θ.
Multiplication adds angles. An integral of a complex function integrates
its real and imaginary parts separately.

Conventions. Frequency is measured in cycles. Analysis uses the negative
phase and synthesis the positive phase. A positive integer frequency
describes that many cycles per period. Lean writes scalar multiplication
as •, the natural numbers starting at zero as ℕ and the integers as ℤ.

Notation. For an infinite family, HasSum means that sums over finite
subsets approach the stated value as more indices are included. Summable
asserts that such a value exists. The symbol ∑' denotes it when it exists
and defaults to zero otherwise. We justify convergence before using a
series as an ordinary sum. Tendsto expresses a limit and atTop on natural
numbers means that the index grows without bound.
-/

/-!
## 1. Waves and reflection

Imagine reflecting a string across each fixed endpoint. To study a candidate
displacement, define u at position x and time t as the average of f at x + t
and x − t, plus half the difference of G at these two points. This is
d'Alembert's expression for unit speed. The profiles are (f + G)/2
traveling left and (f − G)/2 traveling right. To see the direction
of the first one, keep x + t constant as t increases. The function f is
the initial shape. Chapter 13 checks why we choose G as a primitive
of the prescribed velocity.

Scope. We check the initial displacement and the boundary conditions directly.
We then prove the differential equation for a general sum of twice
differentiable traveling profiles. The reflection identities are algebraic
and allow every real value of L, including the degenerate value zero.
-/

noncomputable def dAlembert (f G : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (f (x + t) + f (x - t) + (G (x + t) - G (x - t))) / 2

/-!
Example. At time zero the candidate displacement recovers f.

Proof. Both arguments equal x. The G terms cancel, leaving twice f at x
divided by two.
-/

theorem initial_displacement (f G : ℝ → ℝ) (x : ℝ) : dAlembert f G x 0 = f x := by
  simp [dAlembert]

/-!
Lemma. An odd function invariant under shifting by 2L takes opposite values
at L + t and L − t.

Proof. Reflect L − t about zero and shift the result by 2L to obtain L + t.
Reflection changes the sign, and the shift leaves the value unchanged.
-/

theorem odd_periodic_reflection (f : ℝ → ℝ) (L t : ℝ)
    (ho : ∀ x, f (-x) = -f x) (hp : ∀ x, f (x + 2 * L) = f x) :
    f (L + t) = -f (L - t) := by
  rw [show L + t = -(L - t) + 2 * L by ring, hp, ho]

/-!
Exercise. Suppose G is even and G(x + 2L) = G(x) for all real x.
How are the values at L + t and L − t related?

Hint. Write L + t using the negative of L − t.

Solution. Since L + t = −(L − t) + 2L, shift invariance gives
G(L + t) = G(−(L − t)). Evenness changes the right side to G(L − t).
-/

theorem even_periodic_reflection (G : ℝ → ℝ) (L t : ℝ)
    (he : ∀ x, G (-x) = G x) (hp : ∀ x, G (x + 2 * L) = G x) :
    G (L + t) = G (L - t) := by
  rw [show L + t = -(L - t) + 2 * L by ring, hp, he]

/-!
Theorem. If f is odd and G even, both invariant under shifting by 2L,
the candidate displacement vanishes at both endpoints zero and L at every time.

Proof. At zero, oddness cancels the f terms and evenness cancels the G terms.
At L, apply the preceding two reflection rules to the corresponding sums
and differences.
-/

theorem fixed_endpoints (f G : ℝ → ℝ) (L t : ℝ)
    (hfo : ∀ x, f (-x) = -f x) (hfp : ∀ x, f (x + 2 * L) = f x)
    (hGe : ∀ x, G (-x) = G x) (hGp : ∀ x, G (x + 2 * L) = G x) :
    dAlembert f G 0 t = 0 ∧ dAlembert f G L t = 0 := by
  constructor
  · simp [dAlembert, hfo, hGe]
  · rw [dAlembert, odd_periodic_reflection f L t hfo hfp,
      even_periodic_reflection G L t hGe hGp]
    ring

/-!
Lemma. Now F and G denote arbitrary traveling profiles. Suppose they
have derivatives a at x + t and b at x − t, respectively. Then the time
derivative of F(x + t) + G(x − t) is a − b.

Proof. Hold position fixed. The inner maps have derivatives one and negative
one. Apply the chain rule to each term and add.
-/

theorem traveling_time_derivative (F G : ℝ → ℝ) (x t a b : ℝ)
    (hF : HasDerivAt F a (x + t)) (hG : HasDerivAt G b (x - t)) :
    HasDerivAt (fun s => F (x + s) + G (x - s)) (a - b) t := by
  have hplus := (hasDerivAt_id t).const_add x
  have hminus := (hasDerivAt_id t).const_sub x
  have h := (hF.comp t hplus).add (hG.comp t hminus)
  simpa [Function.comp_def, id, sub_eq_add_neg] using! h

/-!
Lemma. Under the same differentiability assumptions the position
derivative of F(x + t) + G(x − t) is a + b.

Proof. Hold time fixed. Now both inner maps have derivative one. The chain
rule contributes the same sign to both terms.
-/

theorem traveling_space_derivative (F G : ℝ → ℝ) (x t a b : ℝ)
    (hF : HasDerivAt F a (x + t)) (hG : HasDerivAt G b (x - t)) :
    HasDerivAt (fun s => F (s + t) + G (s - t)) (a + b) x := by
  have hplus := (hasDerivAt_id x).add_const t
  have hminus := (hasDerivAt_id x).sub_const t
  have h := (hF.comp x hplus).add (hG.comp x hminus)
  simpa [Function.comp_def, id] using! h

/-!
Workshop. Show that the second time derivative equals the second space
derivative for twice differentiable profiles F and G.

Hint. Keep both signs from differentiating G with respect to time.

Solution. The first time derivative contains the negative of the derivative
of G. On differentiating in time again the inner map gives a second minus,
so the two second derivatives add. Two differentiations in space also give
the same quantity F″(x + t) + G″(x − t). Both second derivatives
of the displacement therefore agree, which is the unit-speed wave equation.
-/

theorem traveling_wave_equation (F G F₁ G₁ F₂ G₂ : ℝ → ℝ)
    (hF : ∀ s, HasDerivAt F (F₁ s) s) (hG : ∀ s, HasDerivAt G (G₁ s) s)
    (hF₁ : ∀ s, HasDerivAt F₁ (F₂ s) s) (hG₁ : ∀ s, HasDerivAt G₁ (G₂ s) s)
    (x t : ℝ) :
    deriv (fun s => deriv (fun v => F (x + v) + G (x - v)) s) t =
      deriv (fun s => deriv (fun v => F (v + t) + G (v - t)) s) x := by
  have ht : (fun s => deriv (fun v => F (x + v) + G (x - v)) s) =
      fun s => F₁ (x + s) - G₁ (x - s) := by
    funext s
    exact (traveling_time_derivative F G x s _ _ (hF _) (hG _)).deriv
  have hx : (fun s => deriv (fun v => F (v + t) + G (v - t)) s) =
      fun s => F₁ (s + t) + G₁ (s - t) := by
    funext s
    exact (traveling_space_derivative F G s t _ _ (hF _) (hG _)).deriv
  have hp := (hF₁ (x + t)).comp t ((hasDerivAt_id t).const_add x)
  have hm := (hG₁ (x - t)).comp t ((hasDerivAt_id t).const_sub x)
  have htime : HasDerivAt (fun s => F₁ (x + s) - G₁ (x - s))
      (F₂ (x + t) + G₂ (x - t)) t := by
    simpa [Function.comp_def, id, sub_eq_add_neg] using! hp.sub hm
  rw [ht, hx, htime.deriv,
    (traveling_space_derivative F₁ G₁ x t _ _ (hF₁ _) (hG₁ _)).deriv]

/-!
## 2. Periodic signals and kernels

The circle of period T identifies real numbers differing by an integer
multiple of T. Integrals on it use normalized length, ordinary integration
over one period divided by T. The mode eₙ at x is exp(2πinx/T).
The coefficient at n of a continuous signal f is the integral of f times e₋ₙ.
A finite synthesis adds the chosen modes multiplied by these coefficients.
Its kernel is the sum of the same modes with coefficients one. Think of
each coefficient as the mean after multiplying by the reverse phase.
A matching mode becomes constant, while a different one still oscillates.

Scope. We first use finite sums and continuous functions on a positive-period
circle. The centered sum is also studied as an algebraic expression. Division
by zero in Lean returns zero, so we distinguish the formula's values from its
interpretation as a kernel.
-/

noncomputable def finiteKernel {T : ℝ} (s : Finset ℤ) (x : AddCircle T) : ℂ :=
  ∑ n ∈ s, fourier n x

/-!
Theorem. Finite synthesis at x equals the integral of f at y times the
kernel at x − y, using the normalized measure. This operation is
convolution. The kernel can change sign or take complex values.

Proof. The integrands are continuous on a compact circle, so integrate the
finite sum term by term. The mode at x − y factors into eₙ at x times e₋ₙ
at y. Pull out the first factor. The remaining integral is the nth
coefficient. Adding recovers the synthesis formula.
-/

theorem finite_partial_sum_convolution {T : ℝ} [Fact (0 < T)]
    (f : C(AddCircle T, ℂ)) (s : Finset ℤ) (x : AddCircle T) :
    (∑ n ∈ s, fourierCoeff f n * fourier n x) =
      ∫ y : AddCircle T, f y * finiteKernel s (x - y) ∂AddCircle.haarAddCircle := by
  unfold finiteKernel
  simp_rw [Finset.mul_sum]
  have hint (n : ℤ) :
      Integrable (fun y : AddCircle T => f y * fourier n (x - y)) AddCircle.haarAddCircle := by
    have hc : Continuous (fun y : AddCircle T => f y * fourier n (x - y)) :=
      f.continuous.mul ((fourier n).continuous.comp (continuous_const.sub continuous_id))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum s (fun n _ => hint n)]
  apply Finset.sum_congr rfl
  intro n _
  have hchar (y : AddCircle T) : fourier n (x - y) = fourier n x * fourier (-n) y := by
    simp only [fourier_apply, sub_eq_add_neg, zsmul_add, neg_smul, zsmul_neg, AddCircle.toCircle_add, Circle.coe_mul]
  simp_rw [hchar, show ∀ y : AddCircle T, f y * (fourier n x * fourier (-n) y) =
    fourier n x * (fourier (-n) y * f y) from fun y => by ring]
  rw [integral_const_mul, fourierCoeff]
  simp only [smul_eq_mul]
  ring

/-!
Take all modes from −N through N. With z = exp(2πix/T), multiply
the kernel by z raised to N. The lowest exponent becomes zero and the
highest becomes 2N, giving an ordinary geometric sum. Dividing back
gives the centered Dirichlet expression. For N = 1 the three terms
are 1/z, 1 and z. We study this expression over an arbitrary field.
-/

def dirichletLaurent {K : Type*} [Field K] (N : ℕ) (z : K) : K :=
  (∑ j ∈ Finset.range (2 * N + 1), z ^ j) / z ^ N

/-!
Lemma. For z different from one the centered expression is the difference
between z raised to 2N + 1 and one divided by the product of z − 1 and z
raised to N.

Proof. Multiplying the ordinary geometric sum by z − 1 cancels all
intermediate powers. Divide by the nonzero factor and combine the two
divisions. If z is zero and N positive both displayed quotients use Lean's
zero convention.
-/

theorem dirichlet_geometric_form {K : Type*} [Field K] (N : ℕ) (z : K) (hz : z ≠ 1) :
    dirichletLaurent N z = (z ^ (2 * N + 1) - 1) / ((z - 1) * z ^ N) := by
  unfold dirichletLaurent
  rw [geom_sum_eq hz, div_div]

/-!
Example. Evaluate the centered expression at z = 1.

Proof. The original sum contains 2N + 1 copies of one and the denominator
equals one. This calculation avoids the singular geometric quotient.
-/

theorem dirichlet_value_at_one {K : Type*} [Field K] (N : ℕ) :
    dirichletLaurent N (1 : K) = (2 * N + 1 : ℕ) := by
  simp [dirichletLaurent]

/-!
Averaging the first N centered kernels, starting with the constant
one, gives the Fejér kernel. Here x denotes an angle in radians. Away
from multiples of 2π its sine formula is sin²(Nx/2) divided by N sin²(x/2).
The next two calculations concern the quotient alone. At x = 0 and
N positive, the actual average of the first N odd numbers is N. The
raw quotient at zero uses Lean's division convention and has value zero.
-/

noncomputable def fejerClosed (N : ℕ) (x : ℝ) : ℝ :=
  Real.sin ((N : ℝ) * x / 2) ^ 2 / ((N : ℝ) * Real.sin (x / 2) ^ 2)

/-!
Exercise. Prove nonnegativity of the sine quotient.

Hint. Check the signs of both factors in the denominator.

Solution. Both squares and the natural number N are nonnegative. Their
quotient is nonnegative, including at the zero denominator under Lean's
division convention.
-/

theorem fejer_closed_nonnegative (N : ℕ) (x : ℝ) : 0 ≤ fejerClosed N x := by
  unfold fejerClosed
  positivity

/-!
Workshop. Suppose sin²(x/2) is bounded below by a positive constant c and
N is positive. Bound the quotient by a quantity independent of x.

Hint. Use the other trigonometric square to bound the numerator.

Solution. The sine and cosine squares sum to one, so the numerator is at
most one. The denominator is at least Nc, strictly positive. Dividing and
reversing the denominator comparison gives the bound 1/(Nc).
-/

theorem fejer_closed_bound {N : ℕ} {x c : ℝ} (hN : 0 < N) (hc : 0 < c)
    (hx : c ≤ Real.sin (x / 2) ^ 2) : fejerClosed N x ≤ 1 / ((N : ℝ) * c) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hm : Real.sin ((N : ℝ) * x / 2) ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq ((N : ℝ) * x / 2)]
  unfold fejerClosed
  exact (div_le_div_of_nonneg_right hm (by positivity)).trans
    (one_div_le_one_div_of_le (mul_pos hn hc) (mul_le_mul_of_nonneg_left hx hn.le))

/-!
## 3. Reconstruction in mean square

A single changed sample can matter in a digital record. In an integral
a single point carries zero length. Accordingly, L² on our circle consists
of square-integrable complex functions identified when equal almost
everywhere, that is, outside a set of measure zero. Its inner product integrates the conjugate of
the first function times the second. Its squared norm is the integral of
squared modulus. Thus small norm of the error means small mean square error.

Scope. We use Mathlib's theorem that the integer modes form a Hilbert
basis on a circle of positive period. Each has norm one and distinct
modes are orthogonal, since their inner product averages a nonconstant
mode over complete turns. Completeness of this system means that for
any signal and any positive error tolerance there is a finite linear
combination within that tolerance in L². Our sums are symmetric in frequency. Convergence in this
chapter concerns L² classes and gives no pointwise error guarantee.
-/

section Reconstruction

variable {T : ℝ} [Fact (0 < T)]

noncomputable abbrev CircleL2 (T : ℝ) [Fact (0 < T)] :=
  Lp ℂ 2 (AddCircle.haarAddCircle (T := T))

def frequencies (N : ℕ) : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)

noncomputable def partialSum (f : CircleL2 T) (N : ℕ) : CircleL2 T :=
  ∑ n ∈ frequencies N, fourierCoeff f n • fourierLp 2 n

/-!
Lemma. Every fixed finite set of frequencies is eventually included in
the windows from −N through N. Lean expresses this as convergence to atTop
in the order of finite sets by inclusion.

Proof. Take the maximum of the absolute frequencies, or zero for the empty
set. Every larger window contains each member by the two inequalities
defining absolute value.
-/

theorem frequencies_cofinal : Tendsto frequencies atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro s
  refine ⟨s.sup Int.natAbs, fun N hN n hn => ?_⟩
  have h : n.natAbs ≤ N := (Finset.le_sup (f := Int.natAbs) hn).trans hN
  simp only [frequencies, Finset.mem_Icc]
  omega

/-!
Lemma. The inner product of the nth basis mode with f equals its nth
Fourier coefficient.

Proof. The conjugate of eₙ is e₋ₙ. Substitution in the inner product gives
the coefficient integral, which is the coordinate in this Hilbert basis.
-/

theorem inner_fourier (f : CircleL2 T) (n : ℤ) :
    @inner ℂ _ _ (fourierLp 2 n) f = fourierCoeff f n := by
  rw [← fourierBasis_repr, HilbertBasis.repr_apply_apply, coe_fourierBasis]

/-!
Example. For any finite choice of modes the sum of their squared coefficient
magnitudes is at most the squared norm of f.

Proof. Let S be the synthesis on the chosen set. Pairing S with
a retained mode in the first slot picks out exactly the corresponding
coefficient of f. Thus f − S is orthogonal to every retained mode
and hence to S. Expanding the squared norm of S + (f − S) now gives
‖f‖² = ‖S‖² + ‖f − S‖². Orthogonality eliminates the mixed terms in
‖S‖² as well, leaving the sum of squared coefficient lengths. Dropping
the nonnegative error proves Bessel's inequality.
-/

theorem bessel (f : CircleL2 T) (s : Finset ℤ) :
    (∑ n ∈ s, ‖fourierCoeff f n‖ ^ 2) ≤ ‖f‖ ^ 2 := by
  simpa only [inner_fourier] using
    (orthonormal_fourier (T := T)).sum_inner_products_le (s := s) (x := f)

/-!
Theorem. Symmetric Fourier sums converge to f in L².

Proof. By density choose a finite combination approximating f within any
positive tolerance. Every sufficiently large window contains its frequencies.
The residual of the orthogonal projection is perpendicular to every
combination in that window. If p is the approximation and S the
projection, then f − p = (f − S) + (S − p) is an orthogonal sum.
Pythagoras gives ‖f − S‖ ≤ ‖f − p‖, below the chosen tolerance.
-/

theorem partialSum_tendsto (f : CircleL2 T) :
    Tendsto (partialSum f) atTop (𝓝 f) :=
  (hasSum_fourier_series_L2 f).comp frequencies_cofinal

/-!
Exercise. Show that the mean square error of symmetric reconstruction
tends to zero.

Hint. Regard subtraction, the norm and squaring as consecutive maps.

Solution. Subtract the converging partial sums from the fixed vector f.
The difference tends to zero. Continuity of the norm and of squaring carries
this limit to zero.
-/

theorem mean_square_error_tendsto_zero (f : CircleL2 T) :
    Tendsto (fun N => ‖f - partialSum f N‖ ^ 2) atTop (𝓝 0) := by
  simpa using ((tendsto_const_nhds (x := f)).sub (partialSum_tendsto f)).norm.pow 2

/-!
Workshop. Account for all the energy of f using only its coefficient
magnitudes.

Hint. The finite energy identity in the example has a residual term.

Solution. In each symmetric window the coefficient energy equals total
energy minus squared error. The latter tends to zero. As every finite
frequency set eventually lies in these windows and every summand is
nonnegative, every finite subsum is bounded by the window limit.
The reverse inequality follows because the windows are themselves
finite. Their limit is therefore the supremum of all finite subsums,
so the series converges and equals the integral of squared modulus.
This is Parseval's identity.
-/

theorem parseval (f : CircleL2 T) :
    (∑' n : ℤ, ‖fourierCoeff f n‖ ^ 2) =
      ∫ t : AddCircle T, ‖f t‖ ^ 2 ∂AddCircle.haarAddCircle :=
  tsum_sq_fourierCoeff f

end Reconstruction

/-!
## 4. Irrational rotations

Advance a point on the unit circle by γ turns at each step. The kth mode
is multiplied at each step by the phase exp(2πikγ). Starting at zero, the
mode readings are the successive powers of this phase. A step of
half a turn illustrates the danger. For k = 2 every reading is one,
even though the mode has zero average on the full circle. We ask when
the orbit avoids this persistent alignment.

Scope. We prove cancellation of each nonconstant mode for an irrational step.
A real number is irrational if it differs from every ratio of two integers
with nonzero denominator. We average the first N readings, beginning at
exponent zero. The initial N = 0 convention cannot affect a limit at
infinity. The frequency is held fixed as N grows. Passing from one mode
to arbitrary continuous signals would require an approximation argument.
-/

noncomputable def phase (k : ℤ) (γ : ℝ) : ℂ :=
  Complex.exp ((k : ℂ) * (γ : ℂ) * (2 * Real.pi * Complex.I))

/-!
Example. The one-step phase has modulus one for every frequency and step.

Proof. Its exponent is purely imaginary, so the modulus is the exponential
of zero, namely one.
-/

theorem norm_phase (k : ℤ) (γ : ℝ) : ‖phase k γ‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

/-!
Exercise. For an irrational step and a nonzero integer frequency show that
the one-step phase differs from one.

Hint. Determine when a purely imaginary exponential equals one.

Solution. If the phase equaled one, its exponent would be 2πi times some
integer m. Cancel 2πi to obtain kγ = m. Dividing by the nonzero k expresses
γ as a rational number, a contradiction.
-/

theorem phase_ne_one {k : ℤ} (hk : k ≠ 0) {γ : ℝ} (hγ : Irrational γ) :
    phase k γ ≠ 1 := by
  intro h
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h
  have hπ : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have he : (k : ℂ) * (γ : ℂ) = (m : ℂ) := mul_right_cancel₀ hπ hm
  have hr : (k : ℝ) * γ = (m : ℝ) := by exact_mod_cast he
  apply (irrational_iff_ne_rational γ).mp hγ m k hk
  exact (eq_div_iff (by exact_mod_cast hk : (k : ℝ) ≠ 0)).mpr ((mul_comm _ _).trans hr)

/-!
Theorem. For a complex number of modulus one different from one, the
averages of successive powers tend to zero.

Proof. Multiplying the sum by z − 1 cancels all intermediate terms,
leaving the Nth power of z minus one. Its modulus is at most two by
the triangle inequality. Divide by N‖z − 1‖ for N positive. The bound
2/(N‖z − 1‖) tends to zero because z is fixed and distinct from one.
The nonnegative norm therefore tends to zero by squeezing.
-/

theorem geometric_average_tendsto_zero {z : ℂ} (hz : z ≠ 1) (hn : ‖z‖ = 1) :
    Tendsto (fun N : ℕ => (∑ j ∈ Finset.range N, z ^ j) / (N : ℂ)) atTop (𝓝 0) := by
  have hb (N : ℕ) : ‖(∑ j ∈ Finset.range N, z ^ j) / (N : ℂ)‖ ≤
      (2 / ‖z - 1‖ : ℝ) / (N : ℝ) := by
    rw [geom_sum_eq hz, norm_div, norm_div, Complex.norm_natCast]
    gcongr
    simpa [norm_pow, hn, one_add_one_eq_two] using norm_sub_le (z ^ N) (1 : ℂ)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) hb
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)

/-!
Workshop. Compute the limiting average of a nonzero mode sampled along
the irrational rotation starting at zero.

Hint. Combine the two facts about the single step.

Solution. The one-step phase has modulus one and differs from one. The
readings are its powers. The preceding theorem therefore gives zero for
the limiting average.
-/

theorem irrational_rotation_mode_average {k : ℤ} (hk : k ≠ 0) {γ : ℝ}
    (hγ : Irrational γ) :
    Tendsto (fun N : ℕ => (∑ j ∈ Finset.range N, phase k γ ^ j) / (N : ℂ)) atTop (𝓝 0) :=
  geometric_average_tendsto_zero (phase_ne_one hk hγ) (norm_phase k γ)

/-!
## 5. From a line to a circle

On the line there is no preferred period and ξ may be any real
frequency. For an integrable signal f its Fourier transform at ξ is
the integral of f times exp(−2πixξ) against ordinary length. The inverse uses a
positive phase. A Schwartz function is smooth and every derivative, multiplied
by any nonnegative integer power of the argument, remains bounded. In
particular its tails decay faster than any fixed inverse power.

Scope. We use the preservation of Schwartz functions under the
transform, explained in Chapter 11. We also use the Gaussian integral.
To see the normalization, square the integral of exp(−πx²), use Tonelli
to integrate on the plane and pass to polar coordinates. The radial
integrand 2πr exp(−πr²) integrates from zero to infinity to one by the
substitution u = πr². The original integral is positive, hence one.
Lean uses zero for a nonintegrable integral. The formula giving the
transform's definition still holds with that convention.
-/

section Line

/-!
Lemma. The real Fourier integral is the ordinary integral with the negative
exponential phase specified above.

Proof. Expand the Fourier character of the line at x against frequency ξ.
The pairing is multiplication xξ and the character acts on a complex
value by complex multiplication. Substituting these into the integral
gives the stated formula.
-/

theorem transform_formula (f : ℝ → ℂ) (ξ : ℝ) :
    𝓕 f ξ = ∫ x : ℝ, Complex.exp (↑(-2 * π * x * ξ) * Complex.I) * f x := by
  simpa only [smul_eq_mul] using Real.fourier_real_eq_integral_exp_smul f ξ

/-!
Theorem. If f and x times f are integrable, differentiating its transform
amounts to transforming −2πix times f.

Proof. For fixed x differentiate the exponential in ξ. Its derivative
is the same exponential multiplied by −2πix. The difference quotients
are bounded in modulus by 2π times the modulus of x times f, by integrating
the derivative along the real frequency interval. This majorant is integrable.
Dominated convergence moves the derivative inside the integral.
-/

theorem derivative_transform (f : ℝ → ℂ) (hf : Integrable f)
    (hi : Integrable (fun x : ℝ => x • f x)) (ξ : ℝ) :
    HasDerivAt (𝓕 f) (𝓕 (fun x : ℝ => (-2 * π * Complex.I * x) * f x) ξ) ξ := by
  simpa only [smul_eq_mul] using Real.hasDerivAt_fourier hf hi ξ

/-!
Example. The Fourier transform of exp(−πx²) is the same Gaussian.

Proof. Write g for this Gaussian and H for its transform. By the preceding theorem
and the derivative of g, H′ is i times the transform of g′.
Integration by parts gives the transform of g′ as 2πiξH, since the boundary
term vanishes by Gaussian decay. All required integrals converge by
exponential decay. Thus H′ = −2πξH. The derivative of exp(πξ²)H vanishes
and its value at zero is the Gaussian integral one. Solve for H.
-/

theorem gaussian_fixed :
    (𝓕 fun x : ℝ => Complex.exp (-π * (x : ℂ) ^ 2)) =
      fun x : ℝ => Complex.exp (-π * (x : ℂ) ^ 2) := by
  simpa using fourier_gaussian_pi (b := 1) (by simp)

/-!
Exercise. Periodize a Schwartz function by summing its integer translates.
Show that the resulting function equals the synthesis of the integer
samples of the Fourier transform.

Hint. Identify the Fourier coefficients first. Integrate over one period
and translate each piece to the real line.

Solution. For 0 ≤ x ≤ 1 and |n| ≥ 2 we have |x + n| ≥ |n|/2.
A bound C on |t²f(t)| gives |f(x + n)| ≤ 4C/n². The series therefore
converges uniformly on this interval. Reindexing by one shows that the
endpoint values match and the continuous sum is periodic. Integrate
term by term against the negative mode of integer frequency k.
With t = x + n, the phase picks up exp(2πikn) = 1. The intervals from
n to n + 1 tile the real line, giving the transform at k. The transform is Schwartz, so its sampled
values are absolutely summable. Their synthesis converges uniformly by the
unit modulus bound. It agrees in mean square with the periodized function by
Chapter 3. Two continuous functions equal almost everywhere here agree
everywhere because every nonempty open arc has positive length.
-/

theorem poisson_periodization (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    (∑' n : ℤ, f (x + n)) =
      ∑' n : ℤ, 𝓕 (f : ℝ → ℂ) n * fourier n (x : UnitAddCircle) :=
  f.tsum_eq_tsum_fourier x

/-!
Workshop. Show that the sum of the values of a Schwartz function on the
integers equals the sum of its transform on the integers.

Hint. Choose the simplest evaluation point for the periodic synthesis.

Solution. Evaluate the preceding identity at zero. Every mode takes the
value one there. The translates on the left are precisely the integer
samples, leaving the two requested sums.
-/

theorem poisson_summation (f : SchwartzMap ℝ ℂ) :
    (∑' n : ℤ, f n) = ∑' n : ℤ, 𝓕 (f : ℝ → ℂ) n := by
  simpa [fourier_eval_zero] using poisson_periodization f 0

end Line

/-!
## 6. Directions and rotations

Let V be a finite-dimensional real inner product space with Euclidean volume.
Replace the product xξ in the one-dimensional transform by the inner product
of x and ξ. A linear isometry here is an invertible linear map preserving
lengths, hence inner products by polarization. In particular, twice
the inner product of x and ξ equals ‖x + ξ‖² − ‖x‖² − ‖ξ‖². This
formula lets us move a change of coordinates through the phase.

Scope. We study modulation and coordinate changes, including reflections.
As on the line, identities of integrals use Lean's zero convention when a
function is not integrable. Multiplication by a unit phase preserves
absolute integrability, and an isometry preserves Euclidean volume.
-/

section Euclidean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-!
Lemma. The Euclidean transform uses the exponential of −2πi times the
inner product as its integration factor.

Proof. In the definition, substitute the inner product for the real pairing
with a frequency vector. Evaluate the character and write its scalar action
as multiplication by the displayed complex exponential.
-/

theorem euclidean_formula (f : V → ℂ) (ξ : V) :
    𝓕 f ξ = ∫ x : V, Complex.exp (↑(-2 * π * ⟪x, ξ⟫_ℝ) * Complex.I) * f x := by
  simpa only [smul_eq_mul] using Real.fourier_eq' f ξ

/-!
Example. Multiplying the signal by the negative phase of a vector h
gives at ξ the old transform evaluated at ξ + h.

Proof. The two exponential factors multiply by adding exponents. Linearity
in the second argument combines the two inner products into the pairing
with ξ + h. The integrands are identical.
-/

theorem modulation (f : V → ℂ) (h ξ : V) :
    𝓕 (fun x => Complex.exp (↑(-2 * π * ⟪x, h⟫_ℝ) * Complex.I) * f x) ξ =
      𝓕 f (ξ + h) := by
  rw [euclidean_formula, euclidean_formula]
  congr 1
  funext x
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [inner_add_right]
  push_cast
  ring

/-!
Exercise. For a linear isometry A compute the transform of f composed
with A at the frequency ξ.

Hint. Substitute y = Ax and move the inverse isometry across the inner product.

Solution. The substitution preserves volume since an orthogonal matrix
has determinant of modulus one. In the pairing of the inverse image
of y with ξ, apply A to both inputs. This leaves the value unchanged
and produces the pairing of y with Aξ. Thus the result is the transform of f
at Aξ. The same change of variables preserves nonintegrability as well.
-/

theorem transform_isometry (A : V ≃ₗᵢ[ℝ] V) (f : V → ℂ) (ξ : V) :
    𝓕 (f ∘ A) ξ = 𝓕 f (A ξ) :=
  Real.fourier_comp_linearIsometry A f ξ

/-!
Workshop. If f is unchanged by every linear isometry of V onto itself,
prove the same invariance for its transform.

Hint. Evaluate the claimed equality at an arbitrary frequency vector.

Solution. The transformed function at Aξ equals the transform of f composed
with A at ξ by the preceding calculation. The original invariance replaces
the composite with f, so this value equals the transform at ξ.
-/

theorem transform_preserves_orthogonal_invariance (f : V → ℂ)
    (hf : ∀ A : V ≃ₗᵢ[ℝ] V, f ∘ A = f) (A : V ≃ₗᵢ[ℝ] V) :
    (𝓕 f) ∘ A = 𝓕 f := by
  funext ξ
  change 𝓕 f (A ξ) = 𝓕 f ξ
  rw [← transform_isometry A f ξ, hf A]

end Euclidean

/-!
## 7. A finite record

A record of N complex samples is a function on the integers modulo N, written
ZMod N. We require N positive. The basic character sends j to exp(2πij/N).
Its value depends only on the residue because adding N changes the angle by
one full turn. Our coefficient at k is the average of the samples multiplied
by the basic character at −jk. In a two-sample record with entries
u and v, the weights for k = 0 are both one, while k = 1 uses one
and minus one. The two coefficients are (u + v)/2 and (u − v)/2.
Their sum recovers u and their difference recovers v.

Scope. Mathlib's discrete Fourier transform uses an unnormalized sum on the
forward pass. We divide by N in the coefficient definition and therefore
reconstruct by an unweighted sum. All sums here are finite.
-/

section Records

open Finset

variable {N : ℕ} [NeZero N]

noncomputable def cyclicCoeff (f : ZMod N → ℂ) (k : ZMod N) : ℂ :=
  (N : ℂ)⁻¹ * ZMod.dft f k

/-!
Example. The coefficient at frequency zero is the arithmetic mean.

Proof. Every exponent at zero frequency is zero, so every character value
is one. Only the sum of the samples and the factor 1/N remain.
-/

theorem dc_coefficient (f : ZMod N → ℂ) :
    cyclicCoeff f 0 = (N : ℂ)⁻¹ * ∑ j, f j := by
  unfold cyclicCoeff
  rw [ZMod.dft_apply_zero]

/-!
Exercise. Find the kth coefficient after adding two records sample by sample.

Hint. Distribute the common complex weight at each sample.

Solution. Multiplication by the phase distributes over addition. Split the
finite sum into two sums and distribute the common factor 1/N. The result
is the sum of the two kth coefficients.
-/

theorem superpose (f g : ZMod N → ℂ) (k : ZMod N) :
    cyclicCoeff (f + g) k = cyclicCoeff f k + cyclicCoeff g k := by
  simp only [cyclicCoeff, map_add, Pi.add_apply, mul_add]

/-!
Theorem. A record is recovered at x by summing over k its coefficient
times the positive character at xk.

Proof. Insert the coefficient formula and exchange the finite sums. The
multiplier of the sample at j is the average over k of the character at
(x − j)k. For x = j every term is one. Otherwise the ratio is different
from one and its Nth power is one, so the geometric sum vanishes. Only
the sample at x remains.
-/

theorem cyclic_inversion (f : ZMod N → ℂ) (x : ZMod N) :
    (∑ k : ZMod N, ZMod.stdAddChar (x * k) * cyclicCoeff f k) = f x := by
  have h := congrFun ((ZMod.dft (N := N) (E := ℂ)).symm_apply_apply f) x
  rw [ZMod.invDFT_apply] at h
  simp only [cyclicCoeff, mul_left_comm (ZMod.stdAddChar _), ← mul_sum]
  simpa only [smul_eq_mul, mul_comm x] using h

/-!
Workshop. Suppose two finite recordings give identical coefficients at every
frequency. Can the two sample lists differ? The conclusion should
concern the recorded samples alone. Different continuous waves may
have produced them.

Hint. Compare their reconstructions at one sample index.

Solution. Fix x. Replace the first sample by its synthesis, substitute the
given equality at each frequency, then invert the second synthesis. The two
samples agree at every x, proving equality of the records.
-/

theorem same_record {f g : ZMod N → ℂ}
    (h : ∀ k, cyclicCoeff f k = cyclicCoeff g k) : f = g := by
  funext x
  calc
    f x = ∑ k : ZMod N, ZMod.stdAddChar (x * k) * cyclicCoeff f k :=
      (cyclic_inversion f x).symm
    _ = ∑ k : ZMod N, ZMod.stdAddChar (x * k) * cyclicCoeff g k := by simp_rw [h]
    _ = g x := cyclic_inversion g x

end Records

/-!
## 8. Characters and arithmetic progressions

The invertible residues modulo a positive integer q form a finite group
under multiplication. A Dirichlet character is a multiplicative homomorphism
on this group into the nonzero complex numbers, extended by zero to other
residues. Its value at one is one. The principal character is one on units.
The number of units is Euler's totient φ(q). Compare the additive
characters of Chapter 7. There, translating the input multiplies
a mode by a fixed phase. Here, multiplication by a unit plays the
role of translation. Averaging over characters will isolate exactly
one invertible residue.

Scope. We use finite character duality, including that the characters
separate distinct units and number φ(q). For the prime application we use
Mathlib's theorem on infinitely many primes in a unit class. The
analytic input, taken as given, is divergence of the sum of log(p)/p
over primes in that class. Character orthogonality isolates the class.
The divergence requires additional analysis. Lean invokes the infinitude
theorem, translates it to congruences and obtains arbitrarily large primes.
-/

section Arithmetic

variable {q : ℕ} [NeZero q]

/-!
Lemma. A nonprincipal character sums to zero over the residues.

Proof. Choose a unit where the value differs from one. Multiplying the
argument by that unit permutes the residues, so the sum stays unchanged.
By multiplicativity it is also multiplied by a scalar different from one.
The only possibility is zero.
-/

theorem nontrivial_character_sum (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    (∑ a : ZMod q, χ a) = 0 :=
  MulChar.sum_eq_zero_of_ne_one hχ

/-!
Theorem. Fix a unit a and any residue b. Sum over the characters the
product of their values at the inverse of a and at b. The result is φ(q)
if a equals b, and zero otherwise.

Proof. For a nonunit b each summand vanishes. At b = a each product is
one. Otherwise b is a distinct unit. Choose a character separating the
two units. Multiplying the character index by this character permutes all
indices and multiplies the sum by the ratio of two distinct nonzero values.
As in the lemma the sum must vanish. Thus dividing the sum by φ(q)
gives the indicator of the residue a, the arithmetic counterpart of
the multiplier in cyclic inversion.
-/

theorem character_orthogonality {a : ZMod q} (ha : IsUnit a) (b : ZMod q) :
    (∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * χ b) = if a = b then (q.totient : ℂ) else 0 :=
  DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha b

/-!
Theorem. For coprime natural numbers a and q with q positive, infinitely
many primes lie in the residue class of a modulo q.

Proof. Coprimality makes the residue of a invertible. If only finitely
many primes occurred there, the prime-weighted series in the scope note
would have finite support and hence converge. This contradicts the analytic
divergence theorem for that unit class.
-/

theorem dirichlet_primes (a : ℕ) (ha : a.Coprime q) :
    {p : ℕ | p.Prime ∧ p ≡ a [MOD q]}.Infinite := by
  simpa only [ZMod.natCast_eq_natCast_iff] using
    Nat.infinite_setOfPred_prime_and_eq_mod ((ZMod.isUnit_iff_coprime a q).2 ha)

/-!
Exercise. Given any natural cutoff B, prove that such a progression contains
a prime larger than B.

Hint. How many natural numbers lie at or below B?

Solution. That initial segment has B + 1 members. It cannot contain an
infinite set. Apply the theorem to obtain a prime outside it.
-/

theorem prime_above_in_progression (a : ℕ) (ha : a.Coprime q) (B : ℕ) :
    ∃ p > B, p.Prime ∧ p ≡ a [MOD q] := by
  obtain ⟨p, hp, hb⟩ := Set.infinite_iff_exists_gt.mp (dirichlet_primes a ha) B
  exact ⟨p, hb, hp⟩

/-!
Workshop. Beyond any cutoff find an increasing pair of primes, the first
congruent to one modulo four and the second congruent to three modulo four.

Hint. Use the first prime as the next cutoff.

Solution. One and three are both coprime to four. Apply the preceding
exercise first to the class of one above the given cutoff and then to the
class of three above the first prime. This ensures strict order without
imposing a gap size. The primes need not be consecutive.
-/

theorem successive_classes (B : ℕ) :
    ∃ p r : ℕ, B < p ∧ p < r ∧ p.Prime ∧ r.Prime ∧ p ≡ 1 [MOD 4] ∧ r ≡ 3 [MOD 4] := by
  obtain ⟨p, hB, hp, h₁⟩ := prime_above_in_progression (q := 4) 1 (by decide) B
  obtain ⟨r, hr, hq, h₃⟩ := prime_above_in_progression (q := 4) 3 (by decide) p
  exact ⟨p, r, hB, hr, hp, hq, h₁, h₃⟩

end Arithmetic

/-!
## 9. Complex amplitudes and phase

Two coordinates suffice to store the strengths of a cosine and a sine.
Draw the first along a horizontal axis and the second along a vertical
axis. The length of the resulting arrow gives the new amplitude. Its
direction specifies how far to shift the cosine.

Scope. We work with complex scalars, then complex sequences indexed
from zero. We treat zero amplitude separately when taking ratios.

Exercise. Find the modulus of z = x + iy in terms of its real
coordinates and interpret the answer as a distance.

Hint. Join the origin to the point (x,y) and drop a perpendicular
to the real axis.

Solution. The two legs of the resulting right triangle have lengths
|x| and |y|. Pythagoras gives √(x² + y²) for the hypotenuse. This
is the modulus of z and its Euclidean distance from zero.
-/

open scoped ComplexConjugate

theorem modulus_distance (z : ℂ) :
    ‖z‖ = Real.sqrt (z.re ^ 2 + z.im ^ 2) ∧ ‖z‖ = dist z 0 :=
  ⟨Complex.norm_eq_sqrt_sq_add_sq z, (dist_zero_right z).symm⟩

/-!
Lemma. A complex number has modulus zero exactly when it is zero.

Proof. The squares x² and y² are nonnegative. Their sum vanishes if
and only if both vanish, or equivalently x = y = 0.
-/

theorem modulus_zero (z : ℂ) : ‖z‖ = 0 ↔ z = 0 := norm_eq_zero

/-!
Lemma. Multiplication by a real number a multiplies the modulus by |a|.

Proof. The new coordinates are ax and ay. Their squared lengths add to
a²(x² + y²). Taking the nonnegative square root gives |a| times the old
length, including when a is negative.
-/

theorem modulus_dilation (a : ℝ) (z : ℂ) : ‖(a : ℂ) * z‖ = |a| * ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]

/-!
Theorem. The modulus of a product is the product of the moduli.
The modulus of a sum is at most the sum of the moduli.

Proof. For z = x + iy and w = u + iv, the product has coordinates
xu − yv and xv + yu. Squaring and adding cancels the mixed terms,
leaving (x² + y²)(u² + v²). In the sum, the mixed contribution is
2(xu + yv), at most 2‖z‖‖w‖ by Cauchy–Schwarz. Thus the squared
length of the sum is at most (‖z‖ + ‖w‖)². Take square roots in
both calculations.
-/

theorem modulus_product_sum (z w : ℂ) :
    ‖z * w‖ = ‖z‖ * ‖w‖ ∧ ‖z + w‖ ≤ ‖z‖ + ‖w‖ :=
  ⟨norm_mul _ _, norm_add_le _ _⟩

/-!
Lemma. The modulus of 1/z equals 1/‖z‖ under Lean's convention
for division by zero.

Proof. For z nonzero apply the product law to z times 1/z. Its modulus
is one, and division by the positive modulus of z gives the result.
For z = 0 both quotients have value zero by convention.
-/

theorem modulus_reciprocal (z : ℂ) : ‖1 / z‖ = 1 / ‖z‖ := by
  rw [norm_div, norm_one]

/-!
Exercise. Describe conjugation as a motion of the plane.

Hint. Compare x + iy with x − iy.

Solution. Conjugation keeps the horizontal coordinate x and negates
the vertical coordinate y. This is reflection in the real axis.
-/

theorem conjugate_reflects (z : ℂ) :
    (conj z).re = z.re ∧ (conj z).im = -z.im := by simp

/-!
Lemma. Multiplying z by its conjugate gives the real number ‖z‖².

Proof. The product (x + iy)(x − iy) is x² − (iy)² = x² + y²,
which equals the squared modulus by the distance formula.
-/

theorem conjugate_product (z : ℂ) : z * conj z = (‖z‖ : ℂ) ^ 2 :=
  Complex.mul_conj' z

/-!
Corollary. On the unit circle the reciprocal equals the conjugate.

Proof. If ‖z‖ = 1, the preceding product is one. Thus the conjugate
is the multiplicative inverse of z.
-/

theorem unit_circle_inverse (z : ℂ) (h : ‖z‖ = 1) : 1 / z = conj z := by
  rw [one_div]
  apply inv_eq_of_mul_eq_one_right
  rw [conjugate_product, h]
  simp

/-!
Workshop. A complex sequence converges to w when its distances from
w tend to zero. Can one sequence converge to two different points?

Hint. Use the same late term for both distance estimates.

Solution. If limits a and b are at a positive distance d, take a term
lying within d/3 of both. The triangle inequality gives d < 2d/3,
a contradiction. The limits coincide.
-/

theorem complex_limit_unique {u : ℕ → ℂ} {a b : ℂ}
    (ha : Tendsto u atTop (𝓝 a)) (hb : Tendsto u atTop (𝓝 b)) : a = b :=
  tendsto_nhds_unique ha hb

/-!
Theorem. A complex sequence converges if and only if it is Cauchy,
meaning all pairs of sufficiently late terms are arbitrarily close.

Proof. If the sequence converges, take a tail whose terms are within
ε/2 of the limit. They are within ε of each other by the triangle
inequality. Conversely, each coordinate difference is bounded by the
complex distance. Both coordinates of a Cauchy sequence are therefore
real Cauchy sequences and converge by completeness of the real line.
The distance formula combines their limits into a complex limit.
-/

theorem complex_cauchy (u : ℕ → ℂ) :
    (∃ z, Tendsto u atTop (𝓝 z)) ↔ CauchySeq u := by
  constructor
  · rintro ⟨z, hz⟩
    exact hz.cauchySeq
  · exact cauchySeq_tendsto_of_complete

/-!
Theorem. If a summable family of real numbers bounds the moduli
of the terms of a complex series, the complex series is summable.

Proof. For ε positive choose a finite set outside which the majorant
has sum below ε. Compare any two finite sums containing this set.
Cancel the common terms. The modulus of what remains is bounded by the
majorant on the unused indices, hence is below ε. These finite sums
are Cauchy. Completeness gives their limit independently of order.
-/

theorem complex_series_comparison {z : ℕ → ℂ} {a : ℕ → ℝ}
    (ha : Summable a) (hz : ∀ n, ‖z n‖ ≤ a n) : Summable z :=
  Summable.of_norm_bounded ha hz

/-!
Exercise. Combine a cosine of angular frequency c weighted by a and
a sine of the same frequency weighted by b into one shifted cosine.
Determine both trigonometric coordinates of its phase.

Hint. Regard a and b as the Cartesian coordinates of one complex point.

Solution. Take the phase φ to be its argument and A to be its length.
The horizontal and vertical projections are A cos φ = a and A sin φ = b.
Divide by A to obtain the phase coordinates whenever A is nonzero.
Expanding the cosine of ct − φ and multiplying through by A produces
the required sum. If A is zero both coefficients vanish and the identity
survives with any choice of phase.
-/

theorem amplitude_phase (a b c : ℝ) :
    let A := Real.sqrt (a ^ 2 + b ^ 2)
    ∃ φ : ℝ, (A ≠ 0 → Real.cos φ = a / A ∧ Real.sin φ = b / A) ∧
      ∀ t : ℝ, a * Real.cos (c * t) + b * Real.sin (c * t) =
        A * Real.cos (c * t - φ) := by
  let z : ℂ := a + b * Complex.I
  let A := Real.sqrt (a ^ 2 + b ^ 2)
  have hc : A * Real.cos z.arg = a := by
    simpa [z, A, Complex.norm_add_mul_I] using Complex.norm_mul_cos_arg z
  have hs : A * Real.sin z.arg = b := by
    simpa [z, A, Complex.norm_add_mul_I] using Complex.norm_mul_sin_arg z
  refine ⟨z.arg, fun h => ⟨(eq_div_iff h).mpr ((mul_comm _ _).trans hc),
    (eq_div_iff h).mpr ((mul_comm _ _).trans hs)⟩, ?_⟩
  intro t
  change _ = A * Real.cos (c * t - z.arg)
  rw [Real.cos_sub]
  calc
    _ = (A * Real.cos z.arg) * Real.cos (c * t) +
        (A * Real.sin z.arg) * Real.sin (c * t) := by rw [hc, hs]
    _ = _ := by ring

/-!
## 10. The price of changing a coefficient

Which choice of coefficients gives the least error when the recording
can store only finitely many modes? First we need to distinguish a
uniform guarantee from the mean square guarantee of Chapter 3.

Scope. Use the circle of positive period T with total measure one. We return to
the notation of Chapter 3. Elements of L² are classes of functions equal
almost everywhere. Only the continuous statements make pointwise claims.

Theorem. A continuous function with absolutely summable coefficients is
the uniform sum of its Fourier series. Here uniform means that one
finite set of frequencies suffices to make the error small at every
point, even if further terms are included. For complex coefficients
indexed by ℤ, Lean's Summable denotes unordered summability, equivalent
to absolute summability in this finite-dimensional scalar space.

Proof. Each character has length one, so the supremum norm of any finite
tail is bounded by the sum of the coefficient lengths in that tail.
Completeness gives a continuous uniform limit. Uniform convergence implies
convergence in L² since the total measure is one. The L² expansion from
Chapter 3 identifies the limit almost everywhere. If two continuous
representatives differed at a point, continuity would keep the difference
away from zero on an open arc of positive measure, a contradiction.
-/

theorem uniform_fourier_of_summable {T : ℝ} [Fact (0 < T)]
    (f : C(AddCircle T, ℂ)) (hf : Summable (fourierCoeff f)) :
    HasSum (fun n : ℤ => fourierCoeff f n • fourier n) f :=
  hasSum_fourier_series_of_summable hf

/-!
Example. Suppose a continuous recording has zero response at every
integer frequency. Does it vanish at every point?

Proof. Its coefficient sequence is identically zero, hence summable.
The series of zero functions has sum zero in the uniform norm. Uniqueness
of this limit forces the recording itself to vanish.
-/

theorem continuous_zero_of_coefficients_zero {T : ℝ} [Fact (0 < T)]
    (f : C(AddCircle T, ℂ)) (h : ∀ n : ℤ, fourierCoeff f n = 0) :
    f = 0 := by
  have hz : Summable (fourierCoeff f) := by
    simp only [show fourierCoeff f = fun _ => 0 from funext h, summable_zero]
  have hs := hasSum_fourier_series_of_summable hz
  simp only [h, zero_smul] at hs
  exact hs.unique (hasSum_zero : HasSum (fun _ : ℤ => (0 : C(AddCircle T, ℂ))) 0)

/-!
Lemma. Write S for the partial sum through frequency N. For any
polynomial p supported on the same frequency band, the squared error
of p is the squared error of S plus the squared distance between S and p.

Proof. The inner product of each retained mode with f − S vanishes.
Indeed the coefficient contribution from f is canceled by that from S
because distinct modes are orthogonal. In the first slot a scalar
comes out conjugated. It still multiplies zero, so every trigonometric
polynomial in the band is orthogonal to the residual. In particular
S − p is.
Now expand f − p as the sum of f − S and S − p. The two cross terms
vanish in the squared norm.
-/

section Approximation

variable {T : ℝ} [Fact (0 < T)]

theorem best_approximation_identity (f : CircleL2 T) (N : ℕ) (c : ℤ → ℂ) :
    let p : CircleL2 T := ∑ n ∈ frequencies N, c n • fourierLp 2 n
    ‖f - p‖ ^ 2 = ‖f - partialSum f N‖ ^ 2 + ‖partialSum f N - p‖ ^ 2 := by
  let p : CircleL2 T := ∑ n ∈ frequencies N, c n • fourierLp 2 n
  change ‖f - p‖ ^ 2 = _
  have hz (n : ℤ) (hn : n ∈ frequencies N) :
      @inner ℂ _ _ (fourierLp 2 n) (f - partialSum f N) = 0 := by
    rw [inner_sub_right, inner_fourier, partialSum,
      (orthonormal_fourier (T := T)).inner_right_sum _ hn, sub_self]
  have ha (a : ℤ → ℂ) :
      @inner ℂ _ _ (∑ n ∈ frequencies N, a n • fourierLp 2 n) (f - partialSum f N) = 0 := by
    rw [sum_inner]
    exact Finset.sum_eq_zero fun n hn => by rw [inner_smul_left, hz n hn, mul_zero]
  have ho : @inner ℂ _ _ (partialSum f N - p) (f - partialSum f N) = 0 := by
    rw [inner_sub_left]
    exact sub_eq_zero.mpr ((ha (fourierCoeff f)).trans (ha c).symm)
  have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (partialSum f N - p) (f - partialSum f N) ho
  rw [show partialSum f N - p + (f - partialSum f N) = f - p by abel, add_comm] at hp
  simpa only [pow_two] using hp

/-!
Workshop. Among all trigonometric polynomials on that band find
the smallest possible L² error.

Hint. Look for a nonnegative term that can be made zero.

Solution. The identity gives ‖f − p‖² ≥ ‖f − S‖² because the extra
term ‖S − p‖² is nonnegative. Taking square roots preserves the order.
The choice p = S attains the bound, so the minimum is ‖f − S‖.
-/

theorem best_approximation (f : CircleL2 T) (N : ℕ) (c : ℤ → ℂ) :
    ‖f - partialSum f N‖ ≤
      ‖f - ∑ n ∈ frequencies N, c n • fourierLp 2 n‖ := by
  have h := best_approximation_identity f N c
  dsimp only at h
  nlinarith [sq_nonneg ‖partialSum f N - ∑ n ∈ frequencies N, c n • fourierLp 2 n‖,
    norm_nonneg (f - ∑ n ∈ frequencies N, c n • fourierLp 2 n)]

/-!
Theorem. A coefficient list minimizes the error if and only if it
agrees with the Fourier coefficients on the retained band.

Proof. Equality of errors forces ‖S − p‖² = 0 by the identity. Thus
p = S in L². Taking inner products with each retained mode recovers
the corresponding coefficient. Conversely, agreement on these indices
gives identical finite sums. Values outside the band have no effect.
-/

theorem best_approximation_eq_iff (f : CircleL2 T) (N : ℕ) (c : ℤ → ℂ) :
    ‖f - partialSum f N‖ =
      ‖f - ∑ n ∈ frequencies N, c n • fourierLp 2 n‖ ↔
    ∀ n ∈ frequencies N, c n = fourierCoeff f n := by
  constructor
  · intro he
    have h := best_approximation_identity f N c
    dsimp only at h
    rw [← he, left_eq_add, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h
    intro n hn
    have hi := congrArg (fun g : CircleL2 T => @inner ℂ _ _ (fourierLp 2 n) g) h
    change @inner ℂ _ _ (fourierLp 2 n) (∑ j ∈ frequencies N, fourierCoeff f j • fourierLp 2 j) =
      @inner ℂ _ _ (fourierLp 2 n) (∑ j ∈ frequencies N, c j • fourierLp 2 j) at hi
    rw [(orthonormal_fourier (T := T)).inner_right_sum _ hn,
      (orthonormal_fourier (T := T)).inner_right_sum _ hn] at hi
    exact hi.symm
  · intro hc
    congr 2
    exact Finset.sum_congr rfl fun n hn => by rw [hc n hn]

/-!
Theorem. The coefficients of a square integrable function tend to
zero as the absolute frequency tends to infinity.

Proof. Bessel bounds all finite sums of squared coefficient lengths by
the same number. For any positive ε there can be only finitely many
coefficients of length at least ε. Otherwise the partial sum over k
such indices would exceed the bound once k times ε² is large enough.
Excluding these finitely many indices works in both directions.
-/

theorem fourierCoeff_tendsto_zero (f : CircleL2 T) :
    Tendsto (fourierCoeff f) cofinite (𝓝 0) := by
  have hs : Summable (fun n : ℤ => ‖fourierCoeff f n‖ ^ 2) := by
    simpa only [inner_fourier] using (orthonormal_fourier (T := T)).inner_products_summable f
  have h := hs.tendsto_cofinite_zero
  rw [Metric.tendsto_nhds] at h ⊢
  intro ε hε
  filter_upwards [h (ε ^ 2) (sq_pos_of_pos hε)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg (‖fourierCoeff f n‖))] at hn
  rw [dist_zero_right]
  nlinarith [norm_nonneg (fourierCoeff f n)]

/-!
Theorem. The inner product of two signals is the sum of the products
of their matching coefficients, conjugating the first coefficient.

Proof. Expand the first input in a complete orthonormal basis. Pairing
with the second input is continuous, so one can pass to the limit of the
finite sums. Conjugate linearity in the first variable puts a conjugation
on its coefficients. Cauchy–Schwarz bounds the sum of absolute products
by the product of the two L² norms, using Parseval for each input.
-/

theorem mixed_parseval (f g : CircleL2 T) :
    HasSum (fun n : ℤ => conj (fourierCoeff f n) * fourierCoeff g n)
      (@inner ℂ _ _ f g) := by
  have h := (fourierBasis (T := T)).hasSum_inner_mul_inner f g
  simp only [coe_fourierBasis] at h
  convert h using 1
  funext n
  rw [← inner_conj_symm, inner_fourier, inner_fourier]

end Approximation

/-!
Definition. A record b indexed by ℤ belongs to ℓ² if the sum of
‖b(n)‖² is finite. Its norm is the square root of that sum. This is
the space in which the Fourier coefficients of Chapter 3 live.

Exercise. Show that every Cauchy sequence of records in ℓ² has a limit
in that space.

Hint. First pass to a limit on each fixed finite set of indices.

Solution. Each coordinate difference is bounded by the norm of the
difference. Thus every coordinate is Cauchy and converges by Chapter 9.
Call the resulting record b. Choose a tail on which pairwise distances
are below ε. Fix one record in the tail and any finite set of indices.
Pass the other record to the coordinatewise limit in the finite sum of
squared differences. The resulting sum is at most ε². Taking the supremum
over finite sets shows the difference from b is square summable with
norm at most ε. Adding back the fixed record puts b in the space.
Arbitrarily small choices of ε now give convergence in norm.
-/

theorem square_complete (u : ℕ → lp (fun _ : ℤ ↦ ℂ) 2) (hu : CauchySeq u) :
    ∃ b, Tendsto u atTop (𝓝 b) :=
  cauchySeq_tendsto_of_complete hu

/-!
## 11. Rapid decay and the inverse transform

Scope. A Schwartz function on the real line is infinitely differentiable.
Every derivative, including the function itself, remains bounded after
multiplication by any nonnegative integer power of the variable. In
particular each such weighted derivative is integrable, by using two
additional powers to bound the tails. The forward transform has phase
−2πxξ and the inverse has the opposite phase.

Theorem. Transforming a Schwartz function gives another Schwartz function.

Proof. Differentiate under the integral k times. The resulting integrand
has acquired a constant times x to the power k and is still integrable.
To multiply this derivative by ξ to the power m, integrate by parts m
times. Boundary terms vanish by rapid decay. What remains is the transform
of an integrable derivative of a polynomial times the original function,
up to a fixed factor. Its absolute value is bounded by a constant times
the integral of that derivative's absolute value, uniformly in ξ.
-/

theorem schwartz_image (f : SchwartzMap ℝ ℂ) :
    ∃ g : SchwartzMap ℝ ℂ, (g : ℝ → ℂ) = 𝓕 (f : ℝ → ℂ) :=
  ⟨𝓕 f, rfl⟩

/-!
Exercise. Transfer the Fourier transform from one factor of an
integrated product to the other without conjugating either input.

Hint. The kernel is symmetric in position and frequency.

Solution. Insert the integral defining the first transform. The absolute
value of the double integrand is the product of the two input lengths,
whose double integral is finite by integrability of each factor. Fubini
allows the integrals to be exchanged. The inner integral is now the
second transform because xξ = ξx.
-/

theorem transform_transfer (f g : SchwartzMap ℝ ℂ) :
    (∫ ξ, 𝓕 f ξ * g ξ) = ∫ x, f x * 𝓕 g x :=
  SchwartzMap.integral_fourier_mul_eq f g

/-!
Theorem. Applying the inverse transform to the transformed signal
recovers it everywhere.

Proof. Multiply the inverse integrand by exp(−πδξ²) for δ positive.
Expand the forward transform. The absolute double integral is finite
since it separates into integrals of |f| and the Gaussian. Fubini
lets us integrate in ξ first. At a spatial sample y, substituting
u = √δ ξ and applying Chapter 5 gives exp(−π(x − y)²/δ)/√δ.
Now set y = x − √δ t. The answer is the average of f(x − √δ t)
against the density exp(−πt²).
This density integrates to one. The integrand tends pointwise to the
constant value f(x) times the density and is bounded by the supremum
norm of f times the density. Dominated convergence therefore gives f(x).
On the frequency side the integrable magnitude of the transformed
signal dominates the regularized integrands. Their limit is the desired
inverse integral.
-/

theorem schwartz_inversion (f : SchwartzMap ℝ ℂ) :
    𝓕⁻ (𝓕 (f : ℝ → ℂ)) = (f : ℝ → ℂ) :=
  f.continuous.fourierInv_fourier_eq f.integrable (𝓕 f).integrable

/-!
Workshop. Prove that the Fourier transform is a bijection from
the Schwartz space onto itself.

Hint. Reflecting the argument reverses the sign of the kernel.

Solution. Write F for the forward transform and R for reflection,
so that (Rf)(x) = f(−x). Reflection preserves the Schwartz bounds.
Changing variables from x to −x shows FR = RF. The inverse integral
defines RF, which therefore commutes with F. Inversion gives (RF)F
equal to the identity, so F(RF) is the identity as well. A two-sided
inverse proves bijectivity.
-/

theorem schwartz_bijection :
    Function.Bijective (fun f : SchwartzMap ℝ ℂ ↦ 𝓕 f) :=
  (FourierTransform.fourierEquiv ℂ (SchwartzMap ℝ ℂ)).bijective

/-!
Theorem. For a Schwartz function the Fourier transform preserves
the integral of the squared modulus.

Proof. Apply the transfer identity with the conjugate of the transform
as the second input. This is Schwartz because conjugation preserves the
defining bounds. Its transform is the conjugate of the inverse integral
of the original transform, hence the conjugate of f by inversion.
Both integrated products are now a number times its conjugate.
Taking real parts yields the equality of squared magnitudes integrated
over frequency and position.
-/

theorem schwartz_energy (f : SchwartzMap ℝ ℂ) :
    (∫ ξ, ‖𝓕 f ξ‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 :=
  SchwartzMap.integral_norm_sq_fourier f

/-!
## 12. Frequencies on a finite abelian group

Scope. Write the group operation as addition and the identity as zero.
A character is a complex function sending zero to one and sums to
products. Its values are roots of unity because repeated addition of
any element eventually gives zero. Consequently evaluating at the
negative element gives the complex conjugate. We average over the
group and sum over its characters without a normalizing factor.

Definition. The coefficient at a character χ is the average of the
signal times the conjugate of χ. Write the pairing as the mean of
f times the conjugate of g. This places conjugation on the second
input, reversing the convention in Chapter 3. In Lean, AddChar uses
additive notation for pointwise multiplication of characters, so zero
denotes the character whose value is always one.
-/

section FiniteSignals

open Finset Module
open scoped Classical

variable {G : Type*} [AddCommGroup G] [Fintype G]

noncomputable def coefficient (f : G → ℂ) (χ : AddChar G ℂ) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ x, f x * χ (-x)

/-!
Lemma. A nonconstant character sums to zero over the group.

Proof. Choose an element where its value differs from one. Translating
the sum by this element preserves the sum because translation is a
permutation. It also multiplies the sum by the chosen value. Subtraction
therefore forces the sum to vanish.
-/

theorem additive_character_sum {χ : AddChar G ℂ} (h : χ ≠ 0) :
    ∑ x, χ x = 0 :=
  AddChar.sum_eq_zero_iff_ne_zero.mpr h

/-!
Lemma. The mean of χ times the conjugate of ψ is one for equal
characters and zero for distinct characters.

Proof. The integrand is their quotient, since ψ has modulus one.
For equal characters every summand is one. For distinct characters
the quotient is a nonconstant character and the preceding lemma
gives zero. This proves orthonormality.
-/

theorem additive_orthogonality (χ ψ : AddChar G ℂ) :
    (Fintype.card G : ℂ)⁻¹ * ∑ x, χ x * ψ (-x) = if χ = ψ then 1 else 0 := by
  classical
  have h := AddChar.expect_eq_ite (χ - ψ)
  simpa [Fintype.expect_eq_sum_div_card, div_eq_mul_inv, mul_comm ((Fintype.card G : ℂ)⁻¹), smul_eq_mul, AddChar.sub_apply, sub_eq_zero] using h

/-!
Theorem. The characters form a basis for all complex signals on G.

Proof. Orthogonality gives linear independence. To see spanning, let
translation by x take a signal v to the signal y ↦ v(y + x). These
operators are unitary permutations of the samples and commute. By
the finite-dimensional spectral theorem we can diagonalize them in
turn. Each later translation and its inverse preserve the earlier
eigenspaces, so their restrictions are still unitary. This produces a
joint eigenbasis. For a joint eigenvector v, evaluation at zero gives
v(x) = λ(x)v(0), where λ(x) is its eigenvalue for translation by x.
Thus v(0) is nonzero. Composing translations shows that λ is a
character. Every vector of the joint eigenbasis is therefore a scalar
multiple of a character.
-/

theorem characters_basis :
    ∃ B : Basis (AddChar G ℂ) ℂ (G → ℂ), ∀ χ x, B χ x = χ x :=
  ⟨AddChar.complexBasis G, fun χ x => congrFun (AddChar.complexBasis_apply χ) x⟩

/-!
Lemma. The sum D of all characters is the group size at zero and
is zero elsewhere.

Proof. A basis has as many members as the dimension of the signal
space, which equals the group size. Each character contributes one at zero.
At any other point x some character differs from one, since otherwise
every linear combination would take the same value at x and at zero,
contrary to spanning. Multiplication by this character permutes the
characters and multiplies their sum at x by a factor different from one.
The sum must vanish there.
-/

theorem character_kernel [DecidableEq G] (x : G) :
    (∑ χ : AddChar G ℂ, χ x) = if x = 0 then (Fintype.card G : ℂ) else 0 := by
  classical exact AddChar.sum_apply_eq_ite x

/-!
Theorem. Summing all the characters weighted by the signal's
coefficients reconstructs the signal at every point.

Proof. Expand the coefficients and interchange the two finite sums.
For each observation y the multiplier at x is D(x − y) divided by
the size of the group. It is zero unless y = x, when it is one.
-/

theorem abelian_inversion (f : G → ℂ) (x : G) :
    (∑ χ : AddChar G ℂ, coefficient f χ * χ x) = f x := by
  classical
  have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  calc
    _ = (Fintype.card G : ℂ)⁻¹ * ∑ χ : AddChar G ℂ, ∑ y, f y * χ (-y + x) := by
      simp only [coefficient, mul_assoc, sum_mul, ← AddChar.map_add_eq_mul, mul_sum]
    _ = (Fintype.card G : ℂ)⁻¹ * (f x * (Fintype.card G : ℂ)) := by
      congr 1
      rw [sum_comm]
      simp only [← mul_sum, character_kernel, neg_add_eq_zero, mul_ite, mul_zero]
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy
        simp [hy]
      · simp
    _ = _ := by field_simp

/-!
Theorem. The average product of one signal with the conjugate of
a second is the sum of the analogous coefficient products.

Proof. Expand only the first coefficient in each product. Interchange
the character and sample sums. At a fixed sample the character sum left
beside the first signal is the conjugate of the reconstruction of the
second. Inversion identifies it with the conjugated second signal.
The remaining average is precisely the claimed pairing.
-/

theorem abelian_parseval (f g : G → ℂ) :
    (∑ χ : AddChar G ℂ, coefficient f χ * conj (coefficient g χ)) =
      (Fintype.card G : ℂ)⁻¹ * ∑ x, f x * conj (g x) := by
  classical
  have h (x : G) :
      (∑ χ : AddChar G ℂ, χ (-x) * conj (coefficient g χ)) = conj (g x) := by
    rw [← abelian_inversion g x, map_sum]
    apply Finset.sum_congr rfl
    intro χ _
    rw [map_mul, AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj, mul_comm]
  have hf (χ : AddChar G ℂ) :
      coefficient f χ * conj (coefficient g χ) =
        (Fintype.card G : ℂ)⁻¹ * ∑ x, f x * (χ (-x) * conj (coefficient g χ)) := by
    simp only [coefficient, mul_assoc, sum_mul]
  -- Expand only the first coefficient.
  simp_rw [hf]
  rw [← mul_sum, sum_comm]
  simp_rw [← mul_sum, h]

/-!
Corollary. The sum of squared coefficient lengths equals the mean
squared signal length.

Proof. Take both inputs equal in the preceding identity. Every product
becomes a complex number times its conjugate, hence a real square.
Taking real parts gives the asserted equality.
-/

theorem abelian_plancherel (f : G → ℂ) :
    (∑ χ : AddChar G ℂ, ‖coefficient f χ‖ ^ 2) =
      (Fintype.card G : ℝ)⁻¹ * ∑ x, ‖f x‖ ^ 2 := by
  apply Complex.ofReal_injective
  simpa only [Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast, Complex.ofReal_sum, Complex.ofReal_pow] using abelian_parseval f f

/-!
Workshop. Define the convolution at x by averaging f(y)g(x − y)
over y. Compute its coefficient at a given character χ.

Hint. For fixed y the change of variable x = t + y permutes G.

Solution. Exchange the averages over x and y. After substitution the
integrand becomes f(y)χ(−y) times g(t)χ(−t), because the character
takes a sum to a product. The two independent averages give exactly
the product of the coefficients at χ. Both normalization factors
are needed, one for each average.
-/

noncomputable def convolution (f g : G → ℂ) (x : G) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ y, f y * g (x - y)

theorem coefficient_convolution (f g : G → ℂ) (χ : AddChar G ℂ) :
    coefficient (convolution f g) χ = coefficient f χ * coefficient g χ := by
  classical
  unfold coefficient convolution
  simp only [mul_assoc, sum_mul, ← mul_sum]
  congr 1
  rw [sum_comm]
  simp only [mul_sum]
  apply sum_congr rfl
  intro y _
  have h := Fintype.sum_equiv (Equiv.addRight y)
    (fun x : G => g ((x + y) - y) * χ (-(x + y)))
    (fun x : G => g (x - y) * χ (-x)) (fun _ => rfl)
  simp only [add_sub_cancel_right, neg_add, AddChar.map_add_eq_mul, ← mul_assoc, ← sum_mul] at h
  calc
    _ = ((Fintype.card G : ℂ)⁻¹ * f y) * ∑ x : G, g (x - y) * χ (-x) := by
      simp only [mul_sum, mul_assoc]
    _ = (f y * χ (-y) * (Fintype.card G : ℂ)⁻¹) * ∑ x : G, g x * χ (-x) := by
      rw [← h]
      ring
    _ = _ := by simp only [mul_sum, mul_assoc]

/-!
Lemma. The average of the character kernel D is one.

Proof. The character kernel vanishes away from zero. At zero its value
is the size of G. Dividing this one contribution by the group size
gives one, including for the trivial group.
-/

theorem character_kernel_mass :
    ((Fintype.card G : ℂ)⁻¹ * ∑ x : G, ∑ χ : AddChar G ℂ, χ x) = 1 := by
  classical
  have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [character_kernel, hc]

/-!
Lemma. Convolving a signal f with D reproduces f at every point.

Proof. In the average of f(y)D(x − y), every summand vanishes except
possibly the one at y = x. There the factor D(0) cancels the averaging
factor and leaves f(x).
-/

theorem delta_convolution (f : G → ℂ) (x : G) :
    (Fintype.card G : ℂ)⁻¹ * ∑ y : G, f y * (∑ χ : AddChar G ℂ, χ (x - y)) = f x := by
  classical
  have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [character_kernel, sub_eq_zero, mul_ite, mul_zero]
  rw [Finset.sum_eq_single x]
  · field_simp
    simp
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

/-!
Theorem. Synthesis using all characters equals convolution with D.

Proof. Inversion identifies the synthesis sum at x with f(x).
The preceding lemma identifies the convolution with that same value.
This is the finite group version of the kernel formula in Chapter 2.
-/

theorem synthesis_as_convolution (f : G → ℂ) (x : G) :
    (∑ χ : AddChar G ℂ, coefficient f χ * χ x) =
      convolution f (fun y ↦ ∑ χ : AddChar G ℂ, χ y) x :=
  (abelian_inversion f x).trans (delta_convolution f x).symm

/-!
Exercise. For N positive, find the value at x of the cyclic
character with frequency k modulo N.

Hint. Start with the value at the residue of one.

Solution. Set the value at one to exp(2πik/N). Repeated addition
forces the value at x to be exp(2πikx/N), the basic character at kx.
Changing either representative by N leaves the exponential unchanged.
Multiplying two such characters adds the frequency parameters.
-/

variable {N : ℕ} [NeZero N]

noncomputable def cyclicDual : ZMod N ≃+ AddChar (ZMod N) ℂ := AddChar.zmodAddEquiv

theorem cyclicDual_apply (k x : ZMod N) :
    cyclicDual k x = ZMod.stdAddChar (k * x) := rfl

/-!
Theorem. Every character on the residues modulo N has a unique
frequency parameter k modulo N.

Proof. Its value at one raised to the Nth power is one, since adding
one N times gives zero. The N distinct numbers exp(2πik/N) with
0 ≤ k < N exhaust the roots of this degree N equation. The value at
one thus determines k uniquely. The preceding calculation then fixes
the character at every residue. Lean uses the additive equivalence
cyclicDual to recover k by its inverse.
-/

theorem cyclic_character_unique (χ : AddChar (ZMod N) ℂ) :
    ∃! k : ZMod N, (cyclicDual (N := N)) k = χ :=
  ⟨cyclicDual.symm χ, cyclicDual.apply_symm_apply χ,
    fun _ hk => cyclicDual.injective (hk.trans (cyclicDual.apply_symm_apply χ).symm)⟩

/-!
Example. For a record of length N the coefficient of Chapter 7 at k
is the group coefficient at the corresponding cyclic character.

Proof. In both formulas the normalization is 1/N. The negative phase
of the discrete transform at x is the value of the character of
frequency k at −x, since k(−x) = −(xk). Thus all summands agree.
-/

theorem cyclicCoeff_eq_coefficient (f : ZMod N → ℂ) (k : ZMod N) :
    cyclicCoeff f k = coefficient f (cyclicDual k) := by
  simp only [cyclicCoeff, coefficient, ZMod.card, ZMod.dft_apply, cyclicDual_apply, smul_eq_mul]
  congr 1
  apply sum_congr rfl
  intro x _
  rw [mul_comm (f x), mul_neg, mul_comm k x]

/-!
Corollary. The sum of squared cyclic coefficient lengths equals
the mean sample energy.

Proof. Reindex the group energy identity by the bijection between
frequencies and characters. Substitute the coefficient equality above
and use that the residue group has exactly N members.
-/

theorem cyclic_plancherel (f : ZMod N → ℂ) :
    (∑ k : ZMod N, ‖cyclicCoeff f k‖ ^ 2) = (N : ℝ)⁻¹ * ∑ x, ‖f x‖ ^ 2 := by
  classical
  simp_rw [cyclicCoeff_eq_coefficient]
  rw [Fintype.sum_equiv cyclicDual.toEquiv
    (fun k => ‖coefficient f (cyclicDual k)‖ ^ 2)
    (fun χ => ‖coefficient f χ‖ ^ 2) (fun _ => rfl), abelian_plancherel, ZMod.card]

/-!
Exercise. Decide exactly when a finite additive group is isomorphic
to the additive group of residues modulo some natural number.

Hint. Track the image of the residue of one under an isomorphism.

Solution. Any such image generates the entire group because every
residue is an integer multiple of one. Conversely, for a generator g
send an integer k to kg. This surjection has kernel the multiples of
the order of g, which equals the size of the group. Passing to residues
therefore gives an additive bijection. Lean permits modulus zero
in the existential quantifier. This gives the integers, which cannot
be isomorphic to a finite group.
-/

end FiniteSignals

noncomputable def cyclicClassification (G : Type*) [AddGroup G] (h : IsAddCyclic G) :
    ZMod (Nat.card G) ≃+ G := zmodAddCyclicAddEquiv h

theorem cyclic_iff_zmod (G : Type*) [AddGroup G] [Finite G] :
    IsAddCyclic G ↔ ∃ n : ℕ, Nonempty (ZMod n ≃+ G) := by
  constructor
  · intro h
    exact ⟨Nat.card G, ⟨cyclicClassification G h⟩⟩
  · rintro ⟨n, ⟨e⟩⟩
    exact isAddCyclic_of_surjective e.toAddMonoidHom e.surjective

/-!
## 13. The overtones of a plucked string

Scope. A string of length π is lifted to height h at p, with 0 < p < π,
and released from rest. We determine its initial sine coefficients. The
profile has unequal one-sided slopes at p when h is nonzero. When
h = 0 it is identically zero. The last calculation on initial velocity
applies at differentiability points of the data in Chapter 1.

Definition. The displacement rises linearly from zero to h and then
returns linearly to zero. The normalized sine coefficient of a profile
at positive integer m is 2/π times the integral of the profile multiplied
by sin(mx) over the string.
-/

noncomputable def tent (h p x : ℝ) : ℝ :=
  if x ≤ p then h / p * x + 0 else -h / (π - p) * x + h * π / (π - p)

noncomputable def sineCoefficient (f : ℝ → ℝ) (m : ℕ) : ℝ :=
  2 / π * ∫ x in (0 : ℝ)..π, f x * Real.sin ((m : ℝ) * x)

/-!
Lemma. The two affine formulas agree at the plucking point p.

Proof. The slopes are h/p and −h/(π − p). Substituting p in the first
formula gives h. The second gives h(π − p)/(π − p) with the same value.
Both divisions are valid since p and π − p are positive.
-/

theorem tent_join (h p : ℝ) (hp : 0 < p) (hq : p < π) :
    h / p * p + 0 = -h / (π - p) * p + h * π / (π - p) := by
  have h₁ := hp.ne'
  have h₂ := (sub_pos.mpr hq).ne'
  field_simp
  ring

/-!
Lemma. The piecewise affine profile is continuous on the real line.

Proof. Each affine expression is continuous. The one-sided limits at
p are therefore their respective values there. These agree by the
preceding computation and equal the assigned value.
-/

theorem tent_continuous (h p : ℝ) (hp : 0 < p) (hq : p < π) :
    Continuous (tent h p) := by
  unfold tent
  refine continuous_if_le continuous_id continuous_const ?_ ?_ ?_
  · fun_prop
  · fun_prop
  · intro x hx
    change x = p at hx
    subst x
    exact tent_join h p hp hq

/-!
Lemma. The profile has height h at p and vanishes at both ends.

Proof. On the first branch set x = 0 and x = p to obtain 0 and h.
On the second branch set x = π. The terms −hπ/(π − p) and hπ/(π − p)
cancel.
-/

theorem tent_values (h p : ℝ) (hp : 0 < p) (hq : p < π) :
    tent h p 0 = 0 ∧ tent h p p = h ∧ tent h p π = 0 := by
  refine ⟨by simp [tent, hp.le], by simp [tent, hp.ne'], ?_⟩
  rw [tent, ite_eq_right hq.not_ge]
  ring

/-!
Lemma. For an affine function ax + b and nonzero frequency w, a
primitive of its product with sin(wx) is the sum of two terms. The
first is −(ax + b) cos(wx)/w and the second is a sin(wx)/w².

Proof. The first derivative contributes the desired product and an
extra term −a cos(wx)/w. The derivative of the second term cancels the
extra term. The integrand is continuous, so subtracting the endpoint
values computes its integral over any oriented interval.
-/

noncomputable def sinePrimitive (a b w x : ℝ) : ℝ :=
  -((a * x + b) * Real.cos (w * x)) / w + a * Real.sin (w * x) / w ^ 2

theorem affine_sine_integral (a b w l r : ℝ) (hw : w ≠ 0) :
    (∫ x in l..r, (a * x + b) * Real.sin (w * x)) =
      sinePrimitive a b w r - sinePrimitive a b w l := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x _
    have hl := ((hasDerivAt_id' x).const_mul a).add_const b
    have hu := (hasDerivAt_id' x).const_mul w
    have hd := (((hl.mul hu.cos).neg).div_const w).add
      ((hu.sin.const_mul a).div_const (w ^ 2))
    unfold sinePrimitive
    convert hd using 1
    field_simp
    ring
  · exact Continuous.intervalIntegrable (by fun_prop) l r

/-!
Workshop. Compute the sine coefficient of the tent at each
positive integer frequency m.

Hint. Split the integral at the corner. Keep the two endpoint terms
involving cos(mp) together.

Solution. The outer endpoints yield zero because the profile vanishes
and sin(mπ) = sin(0) = 0. At p the two terms in cos(mp) cancel since
the height agrees. The remaining difference equals the drop in slope,
h/p + h/(π − p), multiplied by sin(mp)/m². Combining the fractions
gives hπ divided by p(π − p) for the slope drop. Multiplication by
2/π gives the coefficient 2h sin(mp) divided by m²p(π − p).
-/

noncomputable def pluckedCoefficient (h p : ℝ) (m : ℕ) : ℝ :=
  2 * h * Real.sin ((m : ℝ) * p) / ((m : ℝ) ^ 2 * p * (Real.pi - p))

theorem tent_spectrum (h p : ℝ) (hp : 0 < p) (hq : p < π)
    (m : ℕ) (hm : 0 < m) :
    sineCoefficient (tent h p) m = pluckedCoefficient h p m := by
  have hc : Continuous (fun x ↦ tent h p x * Real.sin ((m : ℝ) * x)) :=
    (tent_continuous h p hp hq).mul (by fun_prop)
  have hl : (∫ x in (0 : ℝ)..p, tent h p x * Real.sin ((m : ℝ) * x)) =
      ∫ x in (0 : ℝ)..p, (h / p * x + 0) * Real.sin ((m : ℝ) * x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hp.le] at hx
    simp only [tent, ite_eq_left hx.2]
  have hr : (∫ x in p..π, tent h p x * Real.sin ((m : ℝ) * x)) =
      ∫ x in p..π, (-h / (π - p) * x + h * π / (π - p)) * Real.sin ((m : ℝ) * x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hq.le] at hx
    rcases hx.1.eq_or_lt with he | he
    · subst x
      simp only [tent, ite_eq_left le_rfl, tent_join h p hp hq]
    · simp only [tent, ite_eq_right he.not_ge]
  have hw : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have h₁ := hp.ne'
  have h₂ := (sub_pos.mpr hq).ne'
  have h₃ := Real.pi_ne_zero
  rw [sineCoefficient, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 p) (hc.intervalIntegrable p π), hl, hr,
    affine_sine_integral _ _ _ _ _ hw, affine_sine_integral _ _ _ _ _ hw]
  simp only [sinePrimitive, pluckedCoefficient, Real.sin_nat_mul_pi, mul_zero, Real.sin_zero]
  field_simp
  ring

/-!
Theorem. For a nonzero lift a positive mode m is missing exactly
when p = jπ/m for some integer j with 0 < j < m.

Proof. The denominator of the coefficient is positive and 2h is
nonzero. Thus the coefficient vanishes precisely when sin(mp) = 0.
The zeros of sine are the integer multiples jπ of π. Since
0 < mp < mπ, division by π gives the required bounds on j.
Conversely any such position makes the sine vanish.
-/

theorem missing_mode_iff {h p : ℝ} (hh : h ≠ 0) (hp : 0 < p) (hq : p < π)
    (m : ℕ) (hm : 0 < m) :
    pluckedCoefficient h p m = 0 ↔
      ∃ j : ℤ, 0 < j ∧ j < (m : ℤ) ∧ (j : ℝ) * π = (m : ℝ) * p := by
  have hw : (m : ℝ) > 0 := by exact_mod_cast hm
  have hd : (m : ℝ) ^ 2 * p * (π - p) ≠ 0 :=
    (mul_pos (mul_pos (pow_pos hw 2) hp) (sub_pos.mpr hq)).ne'
  rw [pluckedCoefficient, div_eq_zero_iff, or_iff_left hd, mul_eq_zero,
    or_iff_right (mul_ne_zero two_ne_zero hh), Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨j, hj⟩
    have hl : (0 : ℝ) < j := (mul_pos_iff_of_pos_right Real.pi_pos).mp
      (hj.symm ▸ mul_pos hw hp)
    have hu : (j : ℝ) < m := (mul_lt_mul_iff_left₀ Real.pi_pos).mp
      (hj.symm ▸ mul_lt_mul_of_pos_left hq hw)
    exact ⟨j, by exact_mod_cast hl, by exact_mod_cast hu, hj⟩
  · rintro ⟨j, _, _, hj⟩
    exact ⟨j, hj⟩

/-!
Lemma. If mp = jπ for an integer j, the coefficient formula
vanishes at mk for every natural k.

Proof. Multiplying by k gives (mk)p = (kj)π. The sine vanishes
because kj is an integer. This calculation uses no restriction on
the lift. It includes k = 0 under Lean's division convention, although
our integral calculation used only positive modes.
-/

theorem missing_multiples (h p : ℝ) (m : ℕ) (j : ℤ)
    (he : (j : ℝ) * π = (m : ℝ) * p) (k : ℕ) :
    pluckedCoefficient h p (m * k) = 0 := by
  have hz : Real.sin ((↑(m * k) : ℝ) * p) = 0 := by
    apply Real.sin_eq_zero_iff.mpr
    refine ⟨(k : ℤ) * j, ?_⟩
    push_cast
    rw [mul_assoc, he]
    ring
  rw [pluckedCoefficient, hz, mul_zero, zero_div]

/-!
Theorem. For a nonzero lift all even modes are suppressed if and
only if the string is plucked at its midpoint.

Proof. Test mode 2. The only integer strictly between zero and two
is one, so 2p = π. In the other direction, at p = π/2 the lemma on
multiples suppresses every frequency 2k.
-/

theorem even_suppression {h p : ℝ} (hh : h ≠ 0) (hp : 0 < p) (hq : p < π) :
    (∀ k : ℕ, pluckedCoefficient h p (2 * k) = 0) ↔ p = π / 2 := by
  constructor
  · intro hm
    obtain ⟨j, hj, hj', he⟩ := (missing_mode_iff hh hp hq 2 (by decide)).mp
      (by simpa using hm 1)
    have hj₁ : j = 1 := by omega
    rw [hj₁] at he
    norm_num at he
    linarith
  · intro he
    exact missing_multiples h p 2 1 (by norm_num; linarith)

/-!
Theorem. For a nonzero lift all multiples of three disappear exactly
at the two trisection points.

Proof. Mode 3 must vanish, so 3p is either π or 2π. Both positions
p = π/3 and p = 2π/3 lie inside the string. At either one, multiplying
the phase by any natural k proves that every mode 3k disappears.
-/

theorem thirds_suppression {h p : ℝ} (hh : h ≠ 0) (hp : 0 < p) (hq : p < π) :
    (∀ k : ℕ, pluckedCoefficient h p (3 * k) = 0) ↔ p = π / 3 ∨ p = 2 * π / 3 := by
  constructor
  · intro hm
    obtain ⟨j, hj, hj', he⟩ := (missing_mode_iff hh hp hq 3 (by decide)).mp
      (by simpa using hm 1)
    have hj₁ : j = 1 ∨ j = 2 := by omega
    rcases hj₁ with rfl | rfl
    · left
      norm_num at he
      linarith
    · right
      norm_num at he
      linarith
  · rintro (he | he)
    · exact missing_multiples h p 3 1 (by norm_num; linarith)
    · exact missing_multiples h p 3 2 (by norm_num; linarith)

/-!
Exercise. For the displacement formula of Chapter 1, suppose f and
the primitive G are differentiable at x. Verify that the initial
velocity at x is the derivative of G there.

Hint. Group the terms of the displacement by direction of travel.

Solution. Write the displacement as (f + G)/2 at x + t plus
(f − G)/2 at x − t. At t = 0 both arguments equal x. If the derivatives
of f and G there are a and g, the chain rule gives (a + g)/2 for
the first term and −(a − g)/2 for the second. Their sum is g.
-/

theorem initial_velocity (f G : ℝ → ℝ) (x df g : ℝ)
    (hf : HasDerivAt f df x) (hG : HasDerivAt G g x) :
    HasDerivAt (dAlembert f G x) g 0 := by
  have hp : HasDerivAt (fun y => (f y + G y) / 2) ((df + g) / 2) (x + 0) := by
    simpa [Pi.add_apply] using (hf.add hG).div_const 2
  have hm : HasDerivAt (fun y => (f y - G y) / 2) ((df - g) / 2) (x - 0) := by
    simpa [Pi.sub_apply] using (hf.sub hG).div_const 2
  have he : (fun s => (f (x + s) + G (x + s)) / 2 + (f (x - s) - G (x - s)) / 2) =
      dAlembert f G x := by
    funext s
    unfold dAlembert
    ring
  have h := traveling_time_derivative _ _ x 0 _ _ hp hm
  rw [he, show (df + g) / 2 - (df - g) / 2 = g by ring] at h
  exact h

/-!
## 14. Euclidean waves and rotation of the data

Scope. Work on a finite-dimensional real inner product space with its
usual volume. Chapter 6 gives invariance under orthogonal changes of
coordinates. The last identity concerns individual wave modes, with
no differentiability needed for their complex amplitudes.

Exercise. Let a signal be radial, meaning its value depends only on
distance to the origin. Prove that its Fourier transform is radial.

Hint. For two vectors of equal length reflect across the hyperplane
perpendicular to their difference.

Solution. If the two vectors agree the conclusion holds immediately.
Otherwise their midpoint is orthogonal to the difference because the
two squared lengths agree. Reflection therefore exchanges the two
vectors. Since the signal is unchanged by every linear isometry, so is
its transform by Chapter 6. Evaluating at the two vectors gives equality.
-/

section EuclideanReconstruction

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem transform_radial (f : V → ℂ)
    (hf : ∀ x y, ‖x‖ = ‖y‖ → f x = f y) {x y : V} (hxy : ‖x‖ = ‖y‖) :
    𝓕 f x = 𝓕 f y := by
  let A : V ≃ₗᵢ[ℝ] V := Submodule.reflection (ℝ ∙ (x - y))ᗮ
  have hinv (B : V ≃ₗᵢ[ℝ] V) : f ∘ B = f :=
    funext fun z => hf (B z) z (B.norm_map z)
  have h := congrFun (transform_preserves_orthogonal_invariance f hinv A) x
  change 𝓕 f (A x) = 𝓕 f x at h
  have ha : A x = y := Submodule.reflection_sub hxy
  rwa [ha, eq_comm] at h

/-!
Example. The Gaussian exp(−π‖x‖²) is fixed by the transform in
every finite dimension.

Proof. Choose orthonormal coordinates. The squared norm is the sum
of their squares and the inner product is a sum of coordinate products.
Both the Gaussian and the phase thus factor. Fubini gives a product
of one-dimensional Gaussian integrals, each transformed into the same
one-dimensional Gaussian by Chapter 5. Their product has the stated
radial form.
-/

theorem euclidean_gaussian_fixed (ξ : V) :
    𝓕 (fun x : V => Complex.exp (-π * (‖x‖ : ℂ) ^ 2)) ξ =
      Complex.exp (-π * (‖ξ‖ : ℂ) ^ 2) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h := fourier_gaussian_innerProductSpace (b := (π : ℂ))
    (by simpa using Real.pi_pos) ξ
  rw [div_self hπ, Complex.one_cpow, one_mul] at h
  convert h using 2
  field_simp

/-!
Theorem. The transform of a Schwartz function on Euclidean space
is again Schwartz. Here the defining bounds require that every partial
derivative remain bounded after multiplication by any monomial.

Proof. For differentiation in one frequency coordinate, insert the
corresponding position coordinate times −2πi in the integral. Repeated
differentiation is legitimate by rapid decay. To multiply by a frequency
coordinate, integrate by parts in the corresponding position coordinate.
All boundary terms vanish. Repeated integration by parts bounds any
monomial times any transformed derivative by an integral of an absolute
value of a rapidly decreasing function.
-/

theorem euclidean_schwartz_image (f : SchwartzMap V ℂ) :
    ∃ g : SchwartzMap V ℂ, (g : V → ℂ) = 𝓕 (f : V → ℂ) :=
  ⟨𝓕 f, rfl⟩

/-!
Theorem. The inverse integral with the positive phase reconstructs
each Euclidean Schwartz function at every point.

Proof. In dimension d, insert the cutoff exp(−πδ‖ξ‖²) with δ positive
and expand the forward transform. Fubini applies since both f and the
cutoff are integrable. Rescale frequency by √δ and use the Gaussian
identity. The kernel at x − z is exp(−π‖x − z‖²/δ) divided by the dth
power of √δ. Substituting z = x − √δ y cancels that factor. We obtain
the integral of f(x − √δ y) against the unit Gaussian density in y.
As δ decreases to zero, continuity and boundedness of f give the limit
f(x) by dominated convergence. On the frequency side the integrable
modulus of the transform dominates the integrand, so removing the
cutoff gives the desired inverse integral.
-/

theorem euclidean_inversion (f : SchwartzMap V ℂ) (x : V) :
    f x = ∫ ξ : V, Complex.exp (↑(2 * π * ⟪ξ, x⟫_ℝ) * Complex.I) * 𝓕 (f : V → ℂ) ξ := by
  have he : 𝓕⁻ (𝓕 (f : V → ℂ)) = (f : V → ℂ) :=
    f.continuous.fourierInv_fourier_eq f.integrable (𝓕 f).integrable
  simpa only [Real.fourierInv_eq', smul_eq_mul] using (congrFun he x).symm

/-!
Theorem. The Euclidean transform of a Schwartz function preserves
the integral of its squared modulus.

Proof. Write the squared modulus of the transform as the product of
the transform and its conjugate. Expand the first factor and exchange
the integrations. Fubini applies because the absolute integrand is
the product of the integrable magnitudes of f and its transform.
The frequency integral is the conjugate of the positive-phase inverse
integral, hence the conjugate of f by inversion. Multiplication by f
and taking real parts gives the asserted equality.
-/

theorem euclidean_plancherel (f : SchwartzMap V ℂ) :
    (∫ ξ : V, ‖𝓕 (f : V → ℂ) ξ‖ ^ 2) = ∫ x : V, ‖f x‖ ^ 2 :=
  SchwartzMap.integral_norm_sq_fourier f

end EuclideanReconstruction

/-!
Workshop. One oscillation rotates a pair of complex amplitudes a,b
to a cos θ + b sin θ and −a sin θ + b cos θ. Show that the sum of the
two squared magnitudes is unchanged.

Hint. Treat real and imaginary parts as two separate planar rotations.

Solution. Expand the two real coordinate squares. Their mixed terms
have opposite signs and cancel. The coefficient of each original square
is cos² θ + sin² θ = 1. Repeat this computation for the imaginary
coordinates. Adding gives exactly the sum of the two squared complex
magnitudes, which Lean denotes by the sum of the two normSq values.
-/

theorem wave_mode_energy (a b : ℂ) (θ : ℝ) :
    Complex.normSq (a * Real.cos θ + b * Real.sin θ) +
      Complex.normSq (-a * Real.sin θ + b * Real.cos θ) =
        Complex.normSq a + Complex.normSq b := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
    mul_zero, sub_zero]
  linear_combination ((a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2)) *
    Real.sin_sq_add_cos_sq θ

/-!
## 15. Gaussian scale and a series identity

Scope. Use the normalization of Chapter 5. The Gaussian width parameter
δ is positive. Positivity, mass and the discrete identity below concern
the real Gaussian. The transform identity also allows a complex parameter
with positive real part.

Definition. Set Kδ(x) equal to exp(−πx²/δ) divided by √δ. This normalizes
the total area as the scale changes.
-/

noncomputable def gaussianKernel (δ x : ℝ) : ℝ :=
  (Real.sqrt δ)⁻¹ * Real.exp (-(π / δ) * x ^ 2)

/-!
Exercise. Show that Kδ is strictly positive for every real x when
δ is positive.

Hint. Check the two factors separately.

Solution. A positive δ has a positive square root and hence a positive
reciprocal square root. The exponential of any real number is positive.
Their product is strictly positive.
-/

theorem gaussianKernel_pos {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    0 < gaussianKernel δ x :=
  mul_pos (inv_pos.mpr (Real.sqrt_pos.2 hδ)) (Real.exp_pos _)

/-!
Lemma. The integral of Kδ over the line is one for every δ > 0.

Proof. Substitute x = √δ y. The factor √δ from the differential cancels
the normalizing denominator. The remaining integral of exp(−πy²) is
one by the Gaussian integral in Chapter 5.
-/

theorem gaussianKernel_mass {δ : ℝ} (hδ : 0 < δ) :
    (∫ x : ℝ, gaussianKernel δ x) = 1 := by
  unfold gaussianKernel
  rw [integral_const_mul, integral_gaussian, div_div_eq_mul_div,
    mul_div_cancel_left₀ _ Real.pi_ne_zero, inv_mul_cancel₀ (Real.sqrt_pos.2 hδ).ne']

/-!
Lemma. For b with positive real part, the transform of exp(−πb x²)
is exp(−πξ²/b) divided by the principal square root of b.

Proof. For positive real b substitute y = √b x and apply the fixed
Gaussian identity to the frequency ξ/√b. Both expressions are analytic
in b on the right half-plane. Indeed on a compact subset the integrands
and their parameter derivatives are dominated by a polynomial times a
Gaussian with fixed positive decay rate. The principal square root
is analytic on this half-plane as well. The two analytic functions
agree on a set with a limit point inside their connected domain, for
instance at b = 1. The identity theorem extends equality throughout it.
-/

theorem gaussian_transform {b : ℂ} (hb : 0 < b.re) :
    (𝓕 fun x : ℝ => Complex.exp (-π * b * x ^ 2)) =
      fun ξ : ℝ => 1 / b ^ (1 / 2 : ℂ) * Complex.exp (-π / b * ξ ^ 2) :=
  fourier_gaussian_pi hb

/-!
Workshop. Sum exp(−πs n²) over all integers for a positive scale s.
How is this sum related to the sum at the reciprocal scale?

Hint. Sample both sides of the preceding transform identity at integer
frequencies, then use Poisson summation.

Solution. A Gaussian and every derivative decay faster than every power,
so Poisson summation identifies the two sampled sums. The frequency side
contributes a common factor 1/√s and the terms exp(−πn²/s). Both series
converge absolutely because n² ≥ |n| for integers n, so the positive
and negative tails are each bounded by geometric series. Thus multiplying
the sum at the reciprocal scale by 1/√s gives the sum at s.
-/

theorem theta_transformation {s : ℝ} (hs : 0 < s) :
    (∑' n : ℤ, Real.exp (-π * s * (n : ℝ) ^ 2)) =
      1 / s ^ (1 / 2 : ℝ) * (∑' n : ℤ, Real.exp (-π / s * (n : ℝ) ^ 2)) :=
  Real.tsum_exp_neg_mul_int_sq hs

/-!
## 16. What changes when the band grows?

A receiver keeps frequencies from −M to M. A second receiver keeps
everything up to N, with M ≤ N. Is the difference between their outputs
useful information or a new source of error? We can account for every
unit of squared error without knowing the coefficients outside the larger
window.

Scope. We return to the probability measure on the circle of period T > 0.
Write Sₙ for the symmetric partial sum from Chapter 3. Equalities of
signals are in L², so a change at a single point cannot be detected here.
Window zero keeps the constant mode.
-/

section NestedBands

variable {T : ℝ} [Fact (0 < T)]

/-!
Lemma. For M ≤ N, every integer in the smaller window lies in the larger.

Proof. From −M ≤ k ≤ M and M ≤ N we obtain −N ≤ −M ≤ k ≤ M ≤ N.
The two outer inequalities are exactly membership in the new window.
-/

theorem band_inclusion {M N : ℕ} (h : M ≤ N) : frequencies M ⊆ frequencies N := by
  intro k hk
  simp only [frequencies, Finset.mem_Icc] at hk ⊢
  omega

/-!
Theorem. The coefficient of Sₙ f at any retained frequency k is the
original coefficient of f at k.

Proof. Take the inner product with the kth mode in the first slot.
Distribute it over the finite expansion. Orthogonality kills each term
except k. The surviving mode has squared norm one, leaving its multiplier.
-/

theorem retained_coefficient (f : CircleL2 T) {N : ℕ} {k : ℤ}
    (hk : k ∈ frequencies N) :
    fourierCoeff (partialSum f N) k = fourierCoeff f k := by
  rw [← inner_fourier, partialSum, (orthonormal_fourier (T := T)).inner_right_sum _ hk]

/-!
Exercise. Test the residual f − Sₙ f against a mode inside the window.

Hint. Keep the test mode in the first slot of the inner product.

Solution. Subtract the coefficient of Sₙ f from that of f. They agree by
the theorem, so this inner product is zero. The test only sees coordinates
already fitted.
-/

theorem residual_orthogonal (f : CircleL2 T) {N : ℕ} {k : ℤ}
    (hk : k ∈ frequencies N) :
    @inner ℂ _ _ (fourierLp 2 k) (f - partialSum f N) = 0 := by
  rw [inner_sub_right, inner_fourier, inner_fourier, retained_coefficient f hk, sub_self]

/-!
Theorem. Keeping a large window first and then a smaller one gives exactly
the smaller reconstruction of the original signal.

Proof. Expand the outer partial sum. Every index it uses was retained in
the first pass by band inclusion. Replace each coefficient by its original
value. The resulting finite sum is Sₘ f.
-/

theorem nested_projection (f : CircleL2 T) {M N : ℕ} (h : M ≤ N) :
    partialSum (partialSum f N) M = partialSum f M := by
  unfold partialSum
  apply Finset.sum_congr rfl
  intro k hk
  exact congrArg (fun z : ℂ => z • (fourierLp (T := T) 2 k))
    (retained_coefficient f (band_inclusion h hk))

/-!
Example. A second pass with the same cutoff leaves the output unchanged.

Proof. Choose M = N in the nested projection theorem. The inclusion needed
there becomes reflexivity. This property is called idempotence.
-/

theorem repeat_projection (f : CircleL2 T) (N : ℕ) :
    partialSum (partialSum f N) N = partialSum f N :=
  nested_projection f le_rfl

/-!
Workshop. Prove that the decrease in squared error on enlarging the window
is exactly the squared norm of the change in output.

Hint. Represent the smaller sum in the larger window by inserting zeros.
Then use the best approximation identity of Chapter 10.

Solution. Assign the original coefficient to each index of the small band
and zero to each remaining index. The larger sum with these weights is
Sₘ f, since every additional term is zero. Apply the identity with this
competitor. It splits f − Sₘ f into the orthogonal vectors f − Sₙ f and
Sₙ f − Sₘ f. Thus measuring the difference of the two reconstructions
already tells us how much squared error was removed.
-/

theorem band_error_identity (f : CircleL2 T) {M N : ℕ} (h : M ≤ N) :
    ‖f - partialSum f M‖ ^ 2 =
      ‖f - partialSum f N‖ ^ 2 + ‖partialSum f N - partialSum f M‖ ^ 2 := by
  let c : ℤ → ℂ := fun k => if k ∈ frequencies M then fourierCoeff f k else 0
  have hp : (∑ k ∈ frequencies N, c k • fourierLp (T := T) 2 k) = partialSum f M := by
    calc
      _ = ∑ k ∈ frequencies M, c k • fourierLp (T := T) 2 k := by
        symm
        apply Finset.sum_subset (band_inclusion h)
        intro k _ hk
        simp [c, hk]
      _ = partialSum f M := by
        unfold partialSum
        apply Finset.sum_congr rfl
        intro k hk
        simp [c, hk]
  have hid := best_approximation_identity f N c
  dsimp only at hid
  rw [hp] at hid
  exact hid

/-!
Exercise. Characterize exactly when a larger window gives no improvement
in squared error.

Hint. Isolate the last square in the workshop.

Solution. Equality holds precisely when that square is zero. A real square
vanishes only at zero, and zero norm means equality of the L² vectors.
Conversely identical reconstructions have identical errors.
-/

theorem band_plateau_iff (f : CircleL2 T) {M N : ℕ} (h : M ≤ N) :
    ‖f - partialSum f M‖ ^ 2 = ‖f - partialSum f N‖ ^ 2 ↔
      partialSum f N = partialSum f M := by
  rw [band_error_identity f h, add_eq_left, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

end NestedBands

/-!
## 17. Averaging the reconstructions

A sharp cutoff changes abruptly when a new mode enters the window. An
alternative is to store every partial sum from S₀ through Sₙ₋₁ and take
their arithmetic mean. This gives early modes a greater weight because
they occur more often. We will also see how to update the mean without
storing the earlier sums.

Scope. These are Cesàro means of L² vectors. Their convergence below
comes from norm convergence of the partial sums. It supplies neither a
pointwise convergence theorem nor a claim about uniform convergence for
arbitrary continuous inputs. We define the empty mean to be zero.
-/

section MeanReconstruction

variable {T : ℝ} [Fact (0 < T)]

noncomputable def spectralMean (f : CircleL2 T) (N : ℕ) : CircleL2 T :=
  (N : ℝ)⁻¹ • ∑ j ∈ Finset.range N, partialSum f j

/-!
Example. The first nonempty mean keeps the constant mode alone.

Proof. The range below one contains only zero. The scalar is one and
the single summand is S₀ f, whose frequency window runs from zero to zero.
-/

theorem spectralMean_one (f : CircleL2 T) : spectralMean f 1 = partialSum f 0 := by
  simp [spectralMean]

/-!
Lemma. Multiplying the Nth mean by N recovers the sum of its inputs,
including for N = 0.

Proof. When N is positive, multiply N by its reciprocal to get one.
For N = 0 the left side is zero by scalar multiplication and the right
side is the sum over the empty set.
-/

theorem mean_total (f : CircleL2 T) (N : ℕ) :
    (N : ℝ) • spectralMean f N = ∑ j ∈ Finset.range N, partialSum f j := by
  by_cases h : N = 0
  · simp [h]
  · have hn : (N : ℝ) ≠ 0 := by exact_mod_cast h
    rw [spectralMean, smul_smul, mul_inv_cancel₀ hn, one_smul]

/-!
Exercise. Express the next mean using just the current mean, its count
and the incoming partial sum.

Hint. Recover the old total before appending the new vector.

Solution. The total through Sₙ is the total through Sₙ₋₁ plus Sₙ.
Replace the earlier total by N times the current mean and divide the
result by N + 1. This also starts the recursion from the empty mean.
-/

theorem mean_update (f : CircleL2 T) (N : ℕ) :
    spectralMean f (N + 1) =
      ((N : ℝ) + 1)⁻¹ • ((N : ℝ) • spectralMean f N + partialSum f N) := by
  rw [mean_total, spectralMean, Nat.cast_add, Nat.cast_one, Finset.sum_range_succ]

/-!
Theorem. The means converge to the original signal in L².

Proof. Fix ε > 0. Take J so that every partial sum from J onward is
within ε/2 of f. In the average of the differences, the triangle
inequality bounds the contribution from those late terms by ε/2.
The finitely many earlier norms have a fixed sum C, contributing C/N.
For N larger than both J and 2C/ε their combined contribution is below
ε. This is the normed-space Cesàro lemma applied to Chapter 3.
-/

theorem spectralMean_tendsto (f : CircleL2 T) :
    Tendsto (spectralMean f) atTop (𝓝 f) :=
  (partialSum_tendsto f).cesaro_smul

/-!
Workshop. Given a tolerance ε > 0, find a single threshold beyond which
both the sharp cutoff and the averaged reconstruction have norm error
below ε.

Hint. Each convergence statement supplies a whole tail of good indices.

Solution. Obtain one threshold from each limit. Taking their maximum
gives a tail contained in both good tails. In the metric on L² the
distance between vectors is the norm of their difference. Symmetry of
distance lets us put f first in each subtraction.
-/

theorem common_cutoff (f : CircleL2 T) {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℕ, ∀ N ≥ J, ‖f - partialSum f N‖ < ε ∧ ‖f - spectralMean f N‖ < ε := by
  apply eventually_atTop.1
  filter_upwards [Metric.tendsto_nhds.mp (partialSum_tendsto f) ε hε,
    Metric.tendsto_nhds.mp (spectralMean_tendsto f) ε hε] with N hp hm
  rw [← dist_eq_norm, ← dist_eq_norm, dist_comm f, dist_comm f (spectralMean f N)]
  exact ⟨hp, hm⟩

end MeanReconstruction

/-!
## 18. Can a filter be undone?

Suppose a recording has been blurred by convolution with a known kernel.
Two engineers suggest different ways to repair the recording. First we
must decide whether the data even determine the original signal. A lost
frequency would make this impossible.

Scope. Work on a finite abelian group G as in Chapter 12. Convolution
averages over G. A response means a coefficient of the convolution
kernel. All divisions below are exact complex arithmetic. Uniqueness
alone gives no guarantee of stability in the presence of rounding errors.
-/

section FilterRecovery

open scoped Classical

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-!
Lemma. Two signals are equal if every character gives the same coefficient
for both.

Proof. Fix a sample x and write both inversion formulas. The summands
match character by character, so the two sums and hence the samples agree.
Function extensionality turns these pointwise equalities into equality.
-/

theorem coefficients_determine {f g : G → ℂ}
    (h : ∀ χ, coefficient f χ = coefficient g χ) : f = g := by
  funext x
  calc
    f x = ∑ χ : AddChar G ℂ, coefficient f χ * χ x := (abelian_inversion f x).symm
    _ = ∑ χ : AddChar G ℂ, coefficient g χ * χ x := by simp_rw [h]
    _ = g x := abelian_inversion g x

/-!
Exercise. Does swapping the signal and kernel change their convolution?

Hint. Test the two outputs against a single character.

Solution. The convolution theorem converts the two coefficients to the
same pair of factors in opposite orders. Multiplication in ℂ commutes.
The lemma now gives equality of the entire signals.
-/

theorem convolution_swap (f g : G → ℂ) : convolution f g = convolution g f := by
  apply coefficients_determine
  intro χ
  rw [coefficient_convolution, coefficient_convolution, mul_comm]

/-!
Theorem. Two successive filters may be combined by convolving their
kernels first.

Proof. At each character the two procedures multiply the input coefficient
by the two responses. The only difference is the grouping of the three
factors. Associativity and the preceding uniqueness lemma finish the proof.
-/

theorem convolution_cascade (f g h : G → ℂ) :
    convolution (convolution f g) h = convolution f (convolution g h) := by
  apply coefficients_determine
  intro χ
  simp only [coefficient_convolution, mul_assoc]

/-!
Example. At a character with nonzero response, recover the original
coefficient by dividing the observed coefficient by that response.

Proof. The observation is the product of the unknown coefficient and
the response. Cancellation is legal precisely because this response is
nonzero. No condition on other characters is needed for this step.
-/

theorem undo_one_mode (f h : G → ℂ) (χ : AddChar G ℂ) (hh : coefficient h χ ≠ 0) :
    coefficient (convolution f h) χ / coefficient h χ = coefficient f χ := by
  rw [coefficient_convolution, mul_div_cancel_right₀ _ hh]

/-!
Lemma. Filtering a pure character multiplies it by its response.

Proof. Swap the factors so the character is evaluated at x − y.
Its value there is the value at −y times the value at x. The latter is
constant in the averaging variable and can be pulled out. The remaining
average is exactly the coefficient of the kernel.
-/

theorem character_response (χ : AddChar G ℂ) (h : G → ℂ) (x : G) :
    convolution (fun y => χ y) h x = coefficient h χ * χ x := by
  rw [convolution_swap]
  simp only [convolution, coefficient, sub_eq_neg_add, AddChar.map_add_eq_mul,
    mul_assoc, Finset.sum_mul]

/-!
Workshop. Prove that convolution by h is injective exactly when none of
its responses vanish.

Hint. For necessity compare a character at a missing frequency with
the zero signal. At which sample can you distinguish these inputs?

Solution. If a response vanishes, the character lemma makes its output
identically zero, as is the output for the zero input. Yet the character
takes value one at the identity. This contradicts injectivity. Conversely
equal outputs yield equal observed coefficients. Divide at each frequency
and use the uniqueness lemma to recover equality of the inputs.
-/

theorem filter_injective_iff (h : G → ℂ) :
    Function.Injective (fun f : G → ℂ => convolution f h) ↔
      ∀ χ : AddChar G ℂ, coefficient h χ ≠ 0 := by
  constructor
  · intro hinj χ hz
    have same : convolution (fun y => χ y) h = convolution (fun _ => 0) h := by
      funext x
      rw [character_response, hz, zero_mul]
      simp [convolution]
    have atZero := congrFun (hinj same) 0
    simp at atZero
  · intro hh f g he
    change convolution f h = convolution g h at he
    apply coefficients_determine
    intro χ
    exact (undo_one_mode f h χ (hh χ)).symm.trans
      ((congrArg (fun u => coefficient u χ / coefficient h χ) he).trans
        (undo_one_mode g h χ (hh χ)))

end FilterRecovery

/-!
## 19. What the samples cannot tell us

Imagine observing one period at four equally spaced times. A tone making
one turn and a tone making five turns differ by one extra full turn
between successive observations. They therefore produce exactly the same
record. We now determine all such coincidences.

Scope. N is a positive sample count. A pure complex tone of frequency a
has unit amplitude, initial phase zero and a whole number of turns per
period. At the jth sample its value is exp(2πiaj/N). Choosing nonnegative
frequencies gives a convenient set of representatives. This is a finite
aliasing problem, with no interpolation assumption between sample times.
-/

section Sampling

variable {N : ℕ} [NeZero N]

noncomputable def sampledTone (N : ℕ) [NeZero N] (a : ℕ) : ZMod N → ℂ :=
  fun x => cyclicDual (a : ZMod N) x

/-!
Lemma. Two sampled tones are equal if and only if their frequencies are
congruent modulo N.

Proof. Equality at every sample is equality of the two characters.
The character parametrization from Chapter 12 is injective, so their
residue parameters agree. Equality in the residue ring means congruence.
Conversely congruent parameters define the very same character.
-/

theorem tone_alias_iff (a b : ℕ) :
    sampledTone N a = sampledTone N b ↔ a ≡ b [MOD N] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  constructor
  · intro h
    apply (cyclicDual (N := N)).injective
    apply AddChar.ext
    intro x
    exact congrFun h x
  · intro h
    unfold sampledTone
    rw [h]

/-!
Example. With four samples the tones at one and five turns are identical.

Proof. Division by four leaves remainder one for both numbers. Apply the
aliasing criterion. These distinct frequencies give a concrete failure
of uniqueness when the admissible frequency range is unrestricted.
-/

theorem four_sample_collision : sampledTone 4 1 = sampledTone 4 5 :=
  (tone_alias_iff (N := 4) 1 5).2 (by decide)

/-!
Exercise. Show that the ambiguity persists for any positive sample count
by adding N turns to any input frequency.

Hint. Work in the residue ring before evaluating the character.

Solution. The residue of N is zero. Adding it leaves the parameter
unchanged, and thus preserves every value in the record.
-/

theorem tone_alias_shift (a : ℕ) :
    sampledTone N (a + N) = sampledTone N a := by
  unfold sampledTone
  rw [Nat.cast_add, ZMod.natCast_self, add_zero]

/-!
Theorem. On the frequency range from zero through N − 1 the samples
uniquely determine a single tone's frequency.

Proof. The criterion makes the two remainders equal. Each number is
strictly below N, so taking the remainder leaves it unchanged. The strict
upper bound excludes the collision between zero and N.
-/

theorem tone_unique_below {a b : ℕ} (ha : a < N) (hb : b < N)
    (h : sampledTone N a = sampledTone N b) : a = b := by
  have he : a % N = b % N := (tone_alias_iff a b).1 h
  simpa only [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using he

/-!
Workshop. Compute the entire discrete spectrum of a sampled tone, even
when its physical frequency exceeds the number of samples.

Hint. Express the normalized discrete coefficient as an average against
a character. Which character is being tested?

Solution. The tone is the character with parameter a reduced modulo N.
At bin k the transform averages its product with the conjugate of the
character of parameter k. Character orthogonality gives one if the
parameters match and zero otherwise. Injectivity of the parametrization
translates this back into equality of residues. Thus the spectrum displays
a single bin, however many full turns the sampler missed.
-/

theorem tone_spectrum (a : ℕ) (k : ZMod N) :
    cyclicCoeff (sampledTone N a) k = if (a : ZMod N) = k then 1 else 0 := by
  classical
  rw [cyclicCoeff_eq_coefficient]
  simpa only [sampledTone, coefficient, EmbeddingLike.apply_eq_iff_eq] using
    (additive_orthogonality (cyclicDual (a : ZMod N)) (cyclicDual k))

end Sampling

/-!
## 20. Recovering a noisy signal

Chapter 18 decided uniqueness. A more practical question remains. If the
instrument records a slightly perturbed signal, how much can the recovered
spectrum change? We will build a reconstruction formula and track the size
of a perturbation using a positive lower bound for all response magnitudes.

Scope. Use the same finite group and normalization as in Chapter 18.
The input to the reconstruction is an observed signal. The bound is
deterministic and applies to an additive error with arbitrary phase.
We measure its energy by the group average of squared moduli.
-/

section Stability

open scoped Classical

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-!
Definition. Divide each observed coefficient by its corresponding kernel
response, then synthesize using all the characters. We use this operator
for recovery only when every response is nonzero.
-/

noncomputable def restoreSignal (h y : G → ℂ) (x : G) : ℂ :=
  ∑ χ : AddChar G ℂ, (coefficient y χ / coefficient h χ) * χ x

/-!
Theorem. For a kernel with no missing frequency, applying this formula
to the exact observation recovers the input.

Proof. At a fixed x replace every quotient by the original coefficient
using the cancellation in Chapter 18. The resulting sum is exactly the
inversion formula of Chapter 12. It holds at every x.
-/

theorem restore_exact (f h : G → ℂ) (hh : ∀ χ, coefficient h χ ≠ 0) :
    restoreSignal h (convolution f h) = f := by
  funext x
  unfold restoreSignal
  simp_rw [fun χ => undo_one_mode f h χ (hh χ)]
  exact abelian_inversion f x

/-!
Exercise. Show that the coefficient of a sum of two records is the sum
of their coefficients.

Hint. Keep the character fixed as you distribute the summand.

Solution. At each sample the same character value multiplies the two
amplitudes. Distribute this factor, split the finite sum and distribute
the common factor given by the reciprocal group size.
-/

theorem coefficient_addition (f g : G → ℂ) (χ : AddChar G ℂ) :
    coefficient (f + g) χ = coefficient f χ + coefficient g χ := by
  simp only [coefficient, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

/-!
Lemma. Suppose the observation is the exact filtered signal plus an
error e. After division at a frequency with nonzero response, the
coefficient error is the error coefficient divided by the response.

Proof. Split the coefficient of the observation into two terms and
distribute division. The exact quotient recovers the original amplitude.
Subtracting this amplitude leaves the error quotient alone.
-/

theorem restored_error (f h e : G → ℂ) (χ : AddChar G ℂ)
    (hh : coefficient h χ ≠ 0) :
    coefficient (convolution f h + e) χ / coefficient h χ - coefficient f χ =
      coefficient e χ / coefficient h χ := by
  rw [coefficient_addition, add_div, undo_one_mode f h χ hh]
  abel

/-!
Example. A response of modulus one preserves the size of the error in
the divided coefficient.

Proof. The modulus of the quotient is the quotient of moduli. With
denominator one its value is the modulus of the numerator. The phase
may still change.
-/

theorem unit_response_noise (h e : G → ℂ) (χ : AddChar G ℂ)
    (hh : ‖coefficient h χ‖ = 1) :
    ‖coefficient e χ / coefficient h χ‖ = ‖coefficient e χ‖ := by
  rw [norm_div, hh, div_one]

/-!
Workshop. Suppose every response has modulus at least δ > 0. Bound
the sum of the squared errors in all divided coefficients by the mean
sample energy of the noise divided by δ².

Hint. Estimate the modulus before squaring. Keep the denominator δ²
outside the sum and apply the finite energy identity to the noise.

Solution. Each response is nonzero because its modulus is positive.
The lemma identifies the difference at every bin. The magnitude of
this quotient is at most the magnitude of the noise coefficient divided
by δ. Both sides are nonnegative, so squaring preserves the inequality.
Sum over the characters and factor out the common divisor δ². Plancherel
converts the numerator into the mean squared noise in the samples.
Small positive responses allow a large error even when exact inversion
is possible.
-/

theorem spectral_noise_bound (f h e : G → ℂ) {δ : ℝ} (hd : 0 < δ)
    (hh : ∀ χ, δ ≤ ‖coefficient h χ‖) :
    (∑ χ : AddChar G ℂ,
      ‖coefficient (convolution f h + e) χ / coefficient h χ - coefficient f χ‖ ^ 2)
      ≤ ((Fintype.card G : ℝ)⁻¹ * ∑ x, ‖e x‖ ^ 2) / δ ^ 2 := by
  rw [← abelian_plancherel e, Finset.sum_div]
  apply Finset.sum_le_sum
  intro χ _
  have hn := norm_pos_iff.mp (hd.trans_le (hh χ))
  rw [restored_error f h e χ hn, norm_div, ← div_pow]
  exact pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_left (norm_nonneg _) hd (hh χ)) 2

end Stability

end MathBooks.Fourier
