module

public import Mathlib.Topology.UniformSpace.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathBooks.SignalProcessing

noncomputable section

/-!
# Signal Processing · Discrete Models and Reconstruction

December 2026 · AItoBit Mathematics Series · Undergraduate

Signal processing represents measurements as functions, applies operators
to them, and interprets what survives. This book develops discrete real
signals, exact finite transforms, and algebraic reconstruction
certificates. It assumes elementary linear algebra, sequences, and
complex-number arithmetic at the conceptual level. Lean proofs use the
arithmetic structures stated in each result.

Chapters 1–5 develop the operator viewpoint. Chapters 6–10 examine
localization, multiscale representation and sparse reconstruction. The
examples are exact models so that their assumptions can be seen in full.
-/

abbrev Signal := Int → ℝ

def delay (s : Signal) (n : Int) : Signal := fun t => s (t-n)

def twoTap (a b : ℝ) (s : Signal) : Signal := fun t => a*s t+b*s (t-1)

/-!
## 1. Linear time-invariant systems

A linear operator preserves mixtures of input signals. Time invariance
means that delaying an input and then filtering produces the same result
as filtering and delaying the output. The two-tap filter uses the current
sample and the previous one. Integer indices let us write this rule
without choosing a boundary convention for a finite recording.
-/
theorem twoTap_superposition (a b x y : ℝ) (s r : Signal) (t : Int) :
    twoTap a b (fun n => x*s n+y*r n) t =
      x*twoTap a b s t+y*twoTap a b r t := by
  unfold twoTap
  ring

/-!
**Exercise 1A.** Verify that a delay commutes with the filter.
Solution. The second sample is read at t−1−n in one order and
t−n−1 in the other. The index arithmetic makes them equal.
-/
theorem twoTap_commutes_delay (a b : ℝ) (s : Signal) (n t : Int) :
    twoTap a b (delay s n) t=delay (twoTap a b s) n t := by
  unfold twoTap delay
  rw [show t-1-n=t-n-1 by omega]

/-!
**Exercise 1B.** Compute the output on a constant input of amplitude v.
Solution. Both input samples equal v, so the output is (a+b)v.
This sum is the gain of the filter on constant signals.
-/
theorem constant_signal_gain (a b v : ℝ) (t : Int) :
    twoTap a b (fun _ => v) t=(a+b)*v := by
  unfold twoTap
  ring

/-!
## 2. Sampling and ambiguity

Sampling keeps some observations and discards others. Without restrictions
on the signal class, reconstruction may be impossible even with exact
measurements. Keeping the samples at even indices makes the all-zero
signal and the odd pulse train indistinguishable. A band-limited model
introduces a separate restriction that can make reconstruction possible.
-/
def evenSamples (s : Signal) : Signal := fun k => s (2*k)

def oddPulseTrain : Signal := fun t => if t%2=0 then 0 else 1

theorem equal_even_samples : evenSamples oddPulseTrain=evenSamples (fun _ => 0) := by
  funext k
  unfold evenSamples oddPulseTrain
  have even : (2*k)%2=0 := by omega
  simp [even]

/-!
**Exercise 2A.** Witness the difference between the signals.
Solution. At index one the odd pulse train equals one and the zero
signal equals zero.
-/
theorem oddPulseTrain_ne_zero : oddPulseTrain ≠ (fun _ => 0) := by
  intro same
  have h := congrFun same 1
  norm_num [oddPulseTrain] at h

/-!
**Exercise 2B.** Find the even samples of the affine signal a t+b.
Solution. Substitute t=2k. Regrouping gives coefficient 2a for k
and the same intercept b.
-/
theorem affine_sampling (a b : ℝ) (k : Int) :
    evenSamples (fun t => a*(t:ℝ)+b) k=(2*a)*(k:ℝ)+b := by
  simp [evenSamples]
  ring

/-!
## 3. Fourier splitting

The Fourier transform evaluates a polynomial with the signal samples
as coefficients at equally spaced points on the unit circle. A
radix-two recombination separates contributions from the even and odd
coefficients. The algebra of that separation holds whether the scalar
ring consists of real or complex numbers.

For a polynomial with four coefficients, evaluating at z and −z
reveals the two contributions. Even powers are unchanged when negated.
Odd powers change sign. The same even and odd aggregates thus
serve both output nodes.
-/
theorem four_site_split {R : Type} [CommRing R] (a b c d z : R) :
    a+b*z+c*z^2+d*z^3=(a+c*z^2)+z*(b+d*z^2) := by ring

/-!
**Exercise 3A.** Change z to −z in the same polynomial.
Solution. The even aggregate is preserved and the odd aggregate
is multiplied by −z.
-/
theorem paired_four_site {R : Type} [CommRing R] (a b c d z : R) :
    a+b*(-z)+c*(-z)^2+d*(-z)^3=(a+c*z^2)-z*(b+d*z^2) := by ring

/-!
**Exercise 3B.** Recover the two inputs from their length-two Fourier
outputs S=x+y and D=x−y. Solution. The half-sum of S and D is x,
and the half-difference is y.
-/
theorem inverse_two_bin (x y : ℝ) : ((x+y+x-y)/2, (x+y-(x-y))/2)=(x,y) := by
  congr 1 <;> ring

/-!
## 4. Filter cascades

Cascading a filter with weights (a,b) after one with weights (c,d)
extends the dependence to three adjacent samples. The t coefficient
is ac, the t−1 coefficient is ad+bc, and the t−2 coefficient is bd.
Expansion and alignment of the sample indices prove the identity.
-/
theorem cascade_coefficients (a b c d : ℝ) (s : Signal) (t : Int) :
    twoTap a b (twoTap c d s) t =
      (a*c)*s t+(a*d+b*c)*s (t-1)+(b*d)*s (t-2) := by
  unfold twoTap
  rw [show t-1-1=t-2 by omega]
  ring

/-!
**Exercise 4A.** Apply the first difference to a constant input.
Solution. Its weights are 1 and −1, so the two equal contributions
cancel. This filter removes a constant offset.
-/
theorem first_difference_constant (v : ℝ) (t : Int) :
    twoTap 1 (-1) (fun _ => v) t=0 := by
  unfold twoTap
  ring

/-!
**Exercise 4B.** Apply the first difference twice to an affine input.
Solution. One difference gives the constant slope. The second
difference of that constant is zero.
-/
theorem second_difference_affine (a b : ℝ) (t : Int) :
    twoTap 1 (-1) (twoTap 1 (-1) (fun n => a*(n:ℝ)+b)) t=0 := by
  rw [cascade_coefficients]
  push_cast
  ring

/-!
## 5. The z-transform as a polynomial model

For a finite impulse response, write w=z⁻¹ to encode one unit of
delay by multiplication by w. The filter with coefficients (a,b)
has polynomial a+bw. A cascade multiplies the polynomials, recovering
the same coefficients as the time-domain expansion. For an infinite
system, convergence of the series and the region of convergence
require additional analytic conditions.
-/
theorem cascade_transfer (a b c d w : ℝ) :
    (a+b*w)*(c+d*w)=a*c+(a*d+b*c)*w+(b*d)*w^2 := by ring

/-!
**Exercise 5A.** Evaluate the first-difference transfer function at
w=1. Solution. The filter has transfer polynomial 1−w, which
vanishes at one, the value corresponding to a constant input.
-/
theorem difference_dc_zero : (1:ℝ)-1=0 := by norm_num

/-!
**Exercise 5B.** Find the two-tap averaging filter's response at
w=−1. Solution. Its response is (1+w)/2, so the alternating
mode cancels.
-/
theorem average_alternating_zero : (1+(-1:ℝ))/2=0 := by norm_num

/-!
## 6. Localization in time and frequency

A one-sample spike is highly localized in time. Its two-bin
Fourier transform spreads energy equally between both bins. The
constant pair behaves in the opposite way: it occupies a single
frequency bin and is supported at both time sites. These finite
examples illustrate the trade-off that uncertainty principles
quantify in more general settings.
-/
def twoBin (x y : ℝ) : ℝ × ℝ := (x+y, x-y)

theorem two_bin_energy (x y : ℝ) :
    (twoBin x y).1^2+(twoBin x y).2^2=2*(x^2+y^2) := by
  unfold twoBin
  dsimp
  ring

/-!
**Exercise 6A.** Transform the spike (1,0). Solution. The sum and
difference are both one, so neither bin is zero.
-/
theorem spike_spreads : twoBin 1 0=(1,1) := by norm_num [twoBin]

/-!
**Exercise 6B.** Transform a constant pair (c,c). Solution. Its
sum is 2c and its difference is zero.
-/
theorem constant_one_bin (c : ℝ) : twoBin c c=(2*c,0) := by
  unfold twoBin
  congr 1 <;> ring

/-!
## 7. A Haar analysis and synthesis step

A multiscale transform splits a signal into coarse averages and
details. For two inputs define the average A=(x+y)/2 and the
detail D=(x−y)/2. The pair is recovered by x=A+D and y=A−D.
Applying the same construction at the next scale to successive
averages yields the elementary Haar decomposition.
-/
def haar (x y : ℝ) : ℝ × ℝ := ((x+y)/2,(x-y)/2)

theorem haar_inverse (x y : ℝ) :
    ((haar x y).1+(haar x y).2,(haar x y).1-(haar x y).2)=(x,y) := by
  unfold haar
  congr 1 <;> ring

/-!
**Exercise 7A.** Remove the detail and reconstruct the pair.
Solution. Both reconstructed samples equal the average, and the
squared reconstruction error is twice the original detail squared.
-/
theorem discard_haar_detail (x y : ℝ) :
    (x-(haar x y).1)^2+(y-(haar x y).1)^2=2*((haar x y).2)^2 := by
  unfold haar
  dsimp
  ring

/-!
**Exercise 7B.** Show that the detail is zero precisely for constant
pairs. Solution. Multiplying the zero detail equation by two gives
x−y=0. Conversely equal samples have zero difference.
-/
theorem zero_haar_detail (x y : ℝ) : (haar x y).2=0 ↔ x=y := by
  unfold haar
  constructor <;> intro h <;> linarith

/-!
## 8. Image stencils

An image can be processed using a local stencil, a weighted function of
neighboring pixel values. Centered differences detect changes in a
chosen direction. A discrete Laplacian compares the center to the
mean of its four axial neighbors. In a patch with all four neighbors
equal to the center, the Laplacian is zero. For a quadratic patch its
response measures the trace of the quadratic coefficients.
-/
def laplaceCross (center east west north south : ℝ) : ℝ :=
  east+west+north+south-4*center

theorem flat_cross (c : ℝ) : laplaceCross c c c c c=0 := by
  unfold laplaceCross
  ring

/-!
**Exercise 8A.** Show that adding a constant brightness offset does
not change the Laplacian. Solution. The four added neighbor offsets
cancel four times the center offset.
-/
theorem laplace_offset (c e w n s k : ℝ) :
    laplaceCross (c+k) (e+k) (w+k) (n+k) (s+k)=laplaceCross c e w n s := by
  unfold laplaceCross
  ring

/-!
**Exercise 8B.** Sample f(x,y)=ax²+by² at the origin and at
horizontal and vertical displacements of magnitude h. Solution.
The center is zero, the horizontal entries are ah² and the vertical
entries are bh². The cross gives 2(a+b)h².
-/
theorem laplace_quadratic (a b h : ℝ) :
    laplaceCross 0 (a*h^2) (a*h^2) (b*h^2) (b*h^2)=2*(a+b)*h^2 := by
  unfold laplaceCross
  ring

/-!
## 9. Sparse approximations

In an orthogonal coordinate system, squared approximation error is
the sum of squared discarded coefficients. With two coefficients and
a budget of one retained coefficient, discarding the smaller magnitude
minimizes the error. This fact motivates hard thresholding in an
orthogonal basis. In a redundant dictionary the same argument cannot
be applied directly because interactions between atoms contribute.
-/
theorem keep_larger_coefficient (x y : ℝ) (ordered : |y|≤|x|) :
    y^2≤x^2 := by
  have h := mul_le_mul ordered ordered (abs_nonneg _) ((abs_nonneg y).trans ordered)
  simpa [← pow_two, sq_abs] using h

/-!
**Exercise 9A.** Calculate the squared error when retaining only x
in the pair (x,y). Solution. The first coordinate error is zero and
the second is y, whose square is the total error.
-/
theorem first_atom_error (x y : ℝ) : (x-x)^2+(y-0)^2=y^2 := by ring

/-!
**Exercise 9B.** Compare retaining the first and the second when their
magnitudes agree. Solution. The discarded squares are equal,
so both choices attain the same error.
-/
theorem threshold_tie (x y : ℝ) (tie : |x|=|y|) : x^2=y^2 := by
  exact le_antisymm (keep_larger_coefficient y x tie.le) (keep_larger_coefficient x y tie.ge)

/-!
## 10. Sparse reconstruction and measurements

An underdetermined measurement map can become injective on a
restricted class. With a pair (x,y) having at most one nonzero entry,
the first measurement s=x+y gives the amplitude and the second
measurement d=x−y identifies the position unless the amplitude is zero.
A single sum cannot identify the position because (x,0) and (0,x) agree.

In larger problems, one asks whether the measurement map is injective
on differences of allowed inputs. The following two-dimensional example
shows both a collision and an exact recovery certificate.
-/
theorem sum_sparse_collision (x : ℝ) : x+0=0+x := by ring

/-!
**Exercise 10A.** Show both coordinates are determined by the sum and
difference. Solution. If two pairs give the same measurements, add
and subtract their two equalities. Divide by two in each coordinate.
-/
theorem two_measurement_injective (x y u v : ℝ) (sum : x+y=u+v) (diff : x-y=u-v) :
    x=u ∧ y=v := by constructor <;> linarith

/-!
**Exercise 10B.** For a one-sparse pair with nonzero amplitude, prove
that the sum equals the difference exactly when the second coordinate
vanishes. Solution. Subtract the equations to obtain 2y=0;
the converse follows by substitution. The equality itself also holds
for a zero input.
-/
theorem sparse_second_zero (x y : ℝ) : x+y=x-y ↔ y=0 := by
  constructor
  · intro h
    linarith
  · rintro rfl
    simp

/-!
## References and further study

- Alan V. Oppenheim and Ronald W. Schafer, *Discrete-Time Signal Processing*,
  third edition. See the treatment of discrete systems and Fourier analysis.
- Stéphane Mallat, *A Wavelet Tour of Signal Processing*, third edition.
  See multiresolution analysis and sparse approximation.

The checked chapter models do not establish the continuous sampling theorem,
general uncertainty principles, or high-dimensional compressed sensing
guarantees. They provide verifiable examples and algebraic identities used
when studying those results.
-/

end
end MathBooks.SignalProcessing
