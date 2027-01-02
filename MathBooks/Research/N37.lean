import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

open Filter Topology
open scoped BigOperators
noncomputable section
namespace N37

/-!
# Pointwise Convergence and Time-Frequency Analysis

A study edition on finite cyclic signals · 2026

Time-frequency analysis studies changes of a signal under
translations and modulations. On a finite cyclic group these
operations have exact algebraic identities. This draft proves
the commutation law and the effect of modulation on Fourier
coordinates. The discrete limit results concern a fixed finite cycle of positive
length N. We also give two results on Fourier integrals, where
domination replaces finiteness. The final chapters return to the
cycle and use a movable window to see where a frequency occurs.
-/

/-!
# 1. Cyclic signals

A signal assigns a complex value to each residue. Translating
by a residue changes the time origin. Translation composes by
addition of the shifts.

Exercise 1. Prove the translation law.

Solution. At x, translation by zero returns f(x). Applying shifts by b and then a returns f((x−a)−b). Since (x−a)−b = x−(a+b), the two signals agree at every coordinate.
-/
abbrev Signal (N : ℕ) := ZMod N → ℂ

def shift {N : ℕ} (a : ZMod N) (f : Signal N) : Signal N :=
  fun x => f (x-a)

theorem shift_zero {N : ℕ} (f : Signal N) : shift 0 f = f := by
  funext x
  simp [shift]

theorem shift_shift {N : ℕ} (a b : ZMod N) (f : Signal N) :
    shift a (shift b f) = shift (a+b) f := by
  funext x
  unfold shift
  congr 1
  abel

/-!
# 2. Modulation

A modulation multiplies each sample by a value of an additive
character. The character converts addition of arguments into
multiplication of phases.

Exercise 2. Prove the modulation law.

Solution. Write χ for the character. The multiplier at x is χ(ax)χ(bx) = χ((a+b)x). At zero frequency the multiplier is χ(0) = 1, so the signal is unchanged.
-/
def modulate {N : ℕ} [NeZero N] (b : ZMod N) (f : Signal N) : Signal N :=
  fun x => ZMod.stdAddChar (b*x) * f x

theorem modulate_zero {N : ℕ} [NeZero N] (f : Signal N) :
    modulate 0 f = f := by
  funext x
  simp [modulate]

theorem modulate_modulate {N : ℕ} [NeZero N] (a b : ZMod N) (f : Signal N) :
    modulate a (modulate b f) = modulate (a+b) f := by
  funext x
  simp only [modulate, add_mul, AddChar.map_add_eq_mul, mul_assoc]

/-!
# 3. The commutation factor

Translation and modulation generally fail to commute. Their
commutator is a scalar phase depending on the two shifts.
The following identity fixes the sign convention used here.

Exercise 3. Calculate the phase in the commutation law.

Solution. Translation after modulation gives phase χ(b(x−a)), whereas modulation after translation gives χ(bx). Multiply the former by χ(ba) and use ba+b(x−a) = bx. This argument also applies at a zero of the signal, where division would be invalid.
-/
theorem modulation_translation {N : ℕ} [NeZero N]
    (a b : ZMod N) (f : Signal N) (x : ZMod N) :
    modulate b (shift a f) x =
      ZMod.stdAddChar (b*a) * shift a (modulate b f) x := by
  have he : b*x = b*a + b*(x-a) := by ring
  unfold modulate shift
  rw [he, AddChar.map_add_eq_mul]
  ring

/-!
# 4. Inverse operations

A negative shift reverses a translation. A negative modulation
reverses modulation because their phases multiply to one.

Exercise 4. Establish the inverse laws.

Solution. Combine the two translation parameters as a+(−a) and the two frequencies as b+(−b). Both vanish. Now apply the zero-parameter identities from Exercises 1 and 2.
-/
theorem shift_inverse {N : ℕ} (a : ZMod N) (f : Signal N) :
    shift a (shift (-a) f) = f := by
  rw [shift_shift, add_neg_cancel, shift_zero]

theorem modulate_inverse {N : ℕ} [NeZero N] (b : ZMod N) (f : Signal N) :
    modulate b (modulate (-b) f) = f := by
  rw [modulate_modulate, add_neg_cancel, modulate_zero]

/-!
# 5. Fourier coordinates

The discrete Fourier transform pairs a signal with negative
frequencies. Multiplication by a character shifts those
frequencies. We use the counting-measure convention of the
bundled cyclic transform.

Exercise 5. Derive the Fourier modulation formula.

Solution. At index j, multiply the Fourier phase χ(−jk) by the modulation phase χ(bj). Their product equals χ(−j(k−b)). Every summand is now the one at frequency k−b in the original transform, with no change of normalization.
-/
theorem fourier_modulate {N : ℕ} [NeZero N] (b k : ZMod N) (f : Signal N) :
    ZMod.dft (modulate b f) k = ZMod.dft f (k-b) := by
  simp only [ZMod.dft_apply, smul_eq_mul, modulate]
  apply Finset.sum_congr rfl
  intro j _
  have he : -(j*k) + b*j = -(j*(k-b)) := by ring
  rw [← mul_assoc, ← AddChar.map_add_eq_mul, he]

/-!
# 6. Repeated frequency shifts

Each modulation translates the Fourier coordinate by its
frequency. Applying two modulations gives the same shift as
their sum.

Exercise 6. Compare the two orders of the shifts.

Solution. Twice applying Exercise 5 gives the coordinate (k−a)−b. Reversing the modulations gives (k−b)−a. Both equal k−(a+b), by commutativity of addition. This concerns two modulations. Interchanging a translation and a modulation introduces the phase found in Exercise 3.
-/
theorem fourier_twice {N : ℕ} [NeZero N] (a b k : ZMod N) (f : Signal N) :
    ZMod.dft (modulate a (modulate b f)) k = ZMod.dft f (k-(a+b)) := by
  have he : k - a - b = k - (a+b) := by abel
  rw [fourier_modulate, fourier_modulate, he]

/-!
# 7. Linearity in the signal

Both translation and modulation are linear on signals.
This permits superposition of components in a time-frequency
representation.

Exercise 7. Verify additivity and scalar linearity.

Solution. Translation simply evaluates each summand or scalar multiple at x−a. Modulation multiplies the value at x by χ(bx). Distribute this factor across a sum, or commute it past a complex scalar. Equality at each x gives equality of the signals.
-/
theorem shift_add {N : ℕ} (a : ZMod N) (f g : Signal N) :
    shift a (f+g) = shift a f + shift a g := by
  rfl

theorem shift_smul {N : ℕ} (a : ZMod N) (c : ℂ) (f : Signal N) :
    shift a (c • f) = c • shift a f := by
  rfl

theorem modulate_add {N : ℕ} [NeZero N] (b : ZMod N) (f g : Signal N) :
    modulate b (f+g) = modulate b f + modulate b g := by
  funext x
  simp [modulate, mul_add]

theorem modulate_smul {N : ℕ} [NeZero N] (b : ZMod N) (c : ℂ) (f : Signal N) :
    modulate b (c • f) = c • modulate b f := by
  funext x
  simp only [modulate, Pi.smul_apply, smul_eq_mul]
  ring

/-!
# 8. The zero Fourier coefficient

The zero-frequency coefficient is the sum of the signal
values. After modulation it becomes the coefficient at the
opposite frequency.

Exercise 8. Evaluate the zero coefficient.

Solution. At k = 0 every Fourier phase is one, so the coefficient sums the samples. For the modulated signal, Exercise 5 identifies this sum with the original coefficient at 0−b = −b.
-/
theorem modulated_sum {N : ℕ} [NeZero N] (b : ZMod N) (f : Signal N) :
    ZMod.dft (modulate b f) 0 = ZMod.dft f (-b) := by
  simpa using fourier_modulate b 0 f

/-!
# 9. Pointwise limits

For a fixed finite group, pointwise convergence implies
pointwise convergence of the Fourier transforms. The sum in
each coefficient is finite, so limits pass through it.

Exercise 9. Prove continuity of each Fourier coefficient.

Solution. Fix k. At each residue j, multiplication by the fixed phase χ(−jk) preserves convergence. Add these limits over the cycle. Formally, the empty sum is constantly zero, and adjoining a new index uses the sum rule for two limits. This proves the finite sum rule needed here.
-/
theorem finite_sum_tendsto {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℕ → ℂ) (g : ι → ℂ)
    (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n => s.sum (fun i => f i n)) atTop (𝓝 (s.sum g)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.sum_insert ha] using h1.add h2

theorem fourier_tendsto {N : ℕ} [NeZero N] (f : ℕ → Signal N) (g : Signal N)
    (h : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) (k : ZMod N) :
    Tendsto (fun n => ZMod.dft (f n) k) atTop (𝓝 (ZMod.dft g k)) := by
  simp only [ZMod.dft_apply, smul_eq_mul]
  exact finite_sum_tendsto Finset.univ
    (fun j n => ZMod.stdAddChar (-(j*k)) * f n j)
    (fun j => ZMod.stdAddChar (-(j*k)) * g j)
    (fun j _ => tendsto_const_nhds.mul (h j))

/-!
# 10. Limits under a fixed modulation

A fixed phase is a constant multiplier. Pointwise convergence
therefore survives modulation. This statement makes no claim
about a modulation frequency that varies with the sequence.

Exercise 10. Pass a limit through a fixed phase.

Solution. Fix x and multiply the convergent sequence of values at x by the constant χ(bx). The limit is χ(bx) times the limiting value at x, which is exactly the modulation of the limiting signal.
-/
theorem modulate_tendsto {N : ℕ} [NeZero N] (b : ZMod N)
    (f : ℕ → Signal N) (g : Signal N)
    (h : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) (x : ZMod N) :
    Tendsto (fun n => modulate b (f n) x) atTop (𝓝 (modulate b g x)) := by
  exact tendsto_const_nhds.mul (h x)

/-!
# 11. Translation of a convergent sequence

A shift selects a different coordinate of each signal. If the shift is
fixed, the coordinatewise limit is obtained by evaluating the limit
signal at that same coordinate. No estimate uniform in the shift is
needed. For example, on a four-point cycle, shifting by one moves the
value at residue zero to residue one.

Exercise 11. Show that translation preserves pointwise convergence.

Solution. Fix an output coordinate x. The input coordinate x−a is constant along the sequence, so apply the given convergence there. Its limit is the shifted limiting signal evaluated at x.
-/
theorem shift_tendsto {N : ℕ} (a : ZMod N)
    (f : ℕ → Signal N) (g : Signal N)
    (h : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) (x : ZMod N) :
    Tendsto (fun n => shift a (f n) x) atTop (𝓝 (shift a g x)) := by
  exact h (x-a)

/-!
# 12. Superposition of limits

For two convergent signals, their sum converges to the sum of their
limits. The argument applies independently at each residue. This is
useful when a signal is represented as a sum of components.

Exercise 12. Prove the limit law for addition of signals.

Solution. At each x take the two scalar convergence hypotheses at that same x. The addition rule gives the limit of their sum, which is the value of the sum of the limiting signals at x.
-/
theorem signal_add_tendsto {N : ℕ}
    (f h : ℕ → Signal N) (g k : Signal N)
    (hf : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hh : ∀ x, Tendsto (fun n => h n x) atTop (𝓝 (k x))) (x : ZMod N) :
    Tendsto (fun n => (f n + h n) x) atTop (𝓝 ((g+k) x)) := by
  exact (hf x).add (hh x)

/-!
# 13. Scaling a convergent signal

Multiplication by a fixed complex number changes the amplitude and
phase of every sample. The limiting signal is scaled by the same
number. A sequence of changing scalars can also be handled by the
product law for limits.

Exercise 13. Establish the fixed-scalar case.

Solution. Regard c as a constant sequence converging to c. At each residue use the product limit law with the convergent sequence of samples. The result is c times the limiting sample, even when c is zero.
-/
theorem signal_smul_tendsto {N : ℕ} (c : ℂ)
    (f : ℕ → Signal N) (g : Signal N)
    (h : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) (x : ZMod N) :
    Tendsto (fun n => (c • f n) x) atTop (𝓝 ((c • g) x)) := by
  exact tendsto_const_nhds.mul (h x)

/-!
# 14. Modulating before taking a Fourier transform

A fixed modulation shifts the frequency at which a Fourier
coefficient is evaluated. Combining the coefficient limit with this
identity gives a second way to compute the limit of modulated data.

Exercise 14. Identify the limit at a frequency after modulation.

Solution. Use Exercise 5 on each signal to replace the modulated coefficient at k by the original coefficient at k−b. Exercise 9 applies at that fixed coordinate. Another use of Exercise 5 identifies the resulting limit.
-/
theorem modulated_fourier_tendsto {N : ℕ} [NeZero N]
    (b k : ZMod N) (f : ℕ → Signal N) (g : Signal N)
    (h : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ZMod.dft (modulate b (f n)) k) atTop
      (𝓝 (ZMod.dft (modulate b g) k)) := by
  simpa only [fourier_modulate] using fourier_tendsto f g h (k-b)

/-!
# 15. Two successive modulations in the limit

Two fixed modulations have the same effect as one modulation with
the sum of the frequencies. The coefficient limit therefore samples
the original transform at the translated frequency.

Exercise 15. Derive the limit formula for two modulations.

Solution. Collapse the two modulations using Exercise 6. The coefficient is evaluated at k−(a+b) throughout the sequence. Apply Exercise 9 there and rewrite the limiting coefficient using the same two-modulation identity.
-/
theorem twice_modulated_fourier_tendsto {N : ℕ} [NeZero N]
    (a b k : ZMod N) (f : ℕ → Signal N) (g : Signal N)
    (h : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ZMod.dft (modulate a (modulate b (f n))) k) atTop
      (𝓝 (ZMod.dft (modulate a (modulate b g)) k)) := by
  simpa only [fourier_twice] using fourier_tendsto f g h (k-(a+b))

/-!
# 16. Fourier coefficients of linear combinations

The Fourier transform preserves superposition. This follows by distributing
the character over addition and then splitting the finite sum. For a scalar
multiple the scalar can be taken outside the sum.

Exercise 16. Prove both identities using the defining sum.

Solution. Distribute the character over f(j)+g(j), then use the finite sum addition law. For scalar multiplication, commute the scalar past the character and factor it out of the sum.
-/
theorem fourier_add {N : ℕ} [NeZero N] (f g : Signal N) (k : ZMod N) :
    ZMod.dft (f + g) k = ZMod.dft f k + ZMod.dft g k := by
  simp only [ZMod.dft_apply, smul_eq_mul, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem fourier_smul {N : ℕ} [NeZero N] (c : ℂ) (f : Signal N) (k : ZMod N) :
    ZMod.dft (c • f) k = c * ZMod.dft f k := by
  simp only [ZMod.dft_apply, smul_eq_mul, Pi.smul_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-!
# 17. Fourier limits of superpositions

Pointwise addition is continuous. Apply the finite Fourier convergence
result to the resulting sequence of sums.

Exercise 17. Establish the Fourier limit for two convergent signals.

Solution. The pointwise limit of the sum follows from the addition law
for limits. Each Fourier coefficient is a finite sum of constant
character weights times these samples, so its limit is the corresponding
coefficient of the sum.
-/
theorem fourier_sum_tendsto {N : ℕ} [NeZero N]
    (f g : ℕ → Signal N) (u v : Signal N)
    (hf : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (u x)))
    (hg : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (v x))) (k : ZMod N) :
    Tendsto (fun n => ZMod.dft (f n + g n) k) atTop (𝓝 (ZMod.dft (u + v) k)) := by
  exact fourier_tendsto _ _ (signal_add_tendsto f g u v hf hg) k

/-!
# 18. Fourier integrals and dominated convergence

On a measure space, multiplication by a unit complex phase preserves
norms. Suppose the signals converge almost everywhere and their norms
are bounded by one integrable function. For a fixed frequency the
weighted signals obey the same bound, so dominated convergence passes
the limit through the Fourier integral. The measurability hypothesis
below is on the weighted signals.

Exercise 18. Prove convergence at a fixed frequency.

Solution. Apply dominated convergence to the integrands. The circle
action preserves the norm, and continuity of scalar multiplication
gives the pointwise limit.
-/
open MeasureTheory

theorem fourier_integral_tendsto
    {K V W E : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    [MeasurableSpace V] [AddCommGroup W] [Module K W]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (e : AddChar K Circle) (μ : Measure V) (L : V →ₗ[K] W →ₗ[K] K)
    (F : ℕ → V → E) (f : V → E) (g : V → ℝ) (w : W)
    (hm : ∀ n, AEStronglyMeasurable (fun v => e (-L v w) • F n v) μ)
    (hg : Integrable g μ)
    (hb : ∀ n, ∀ᵐ v ∂μ, ‖F n v‖ ≤ g v)
    (hl : ∀ᵐ v ∂μ, Tendsto (fun n => F n v) atTop (𝓝 (f v))) :
    Tendsto (fun n => VectorFourier.fourierIntegral e μ L (F n) w)
      atTop (𝓝 (VectorFourier.fourierIntegral e μ L f w)) := by
  unfold VectorFourier.fourierIntegral
  apply tendsto_integral_of_dominated_convergence g hm hg
  · intro n
    filter_upwards [hb n] with v hv
    simpa only [Circle.norm_smul] using hv
  · filter_upwards [hl] with v hv
    exact tendsto_const_nhds.smul hv

/-!
# 19. A uniform bound in frequency

The norm of the Fourier integral is bounded by the integral of the
signal norm, independently of frequency. This follows from the norm
inequality for integrals and the unit norm of the character.

Exercise 19. Establish the frequency-independent estimate.

Solution. Apply the integral norm inequality and simplify the norm
of the circle action.
-/
theorem fourier_integral_bound
    {K V W E : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    [MeasurableSpace V] [AddCommGroup W] [Module K W]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (e : AddChar K Circle) (μ : Measure V) (L : V →ₗ[K] W →ₗ[K] K)
    (f : V → E) (w : W) :
    ‖VectorFourier.fourierIntegral e μ L f w‖ ≤ ∫ v, ‖f v‖ ∂μ := by
  exact VectorFourier.norm_fourierIntegral_le_integral_norm e μ L f w

/-!
# 20. Translation in frequency coordinates

Changing variables in the finite Fourier sum shows that translating
a signal multiplies each coefficient by a phase. The phase has a negative argument
because the transform uses the negative character. For a point mass
at the origin the formula predicts the character of the shift.

Exercise 20. Derive the translation formula by reindexing the sum.

Solution. Put j = i + a in the defining sum. The map i ↦ i + a
is a permutation of the residues, and the character at −(i+a)k
splits into the product of the characters at −ik and −ak.
Factor the second term out of the sum.
-/
theorem fourier_shift {N : ℕ} [NeZero N] (a k : ZMod N) (f : Signal N) :
    ZMod.dft (shift a f) k = ZMod.stdAddChar (-(a*k)) * ZMod.dft f k := by
  simp only [ZMod.dft_apply, smul_eq_mul, shift]
  rw [Finset.mul_sum]
  symm
  apply Fintype.sum_equiv (Equiv.addRight a)
  intro j
  change _ = ZMod.stdAddChar (-((j+a)*k)) * f ((j+a)-a)
  rw [add_sub_cancel_right]
  have he : -((j+a)*k) = -(a*k) + -(j*k) := by ring
  rw [he, AddChar.map_add_eq_mul]
  ring

/-!
# 21. Limits under translation in frequency

A fixed translation multiplies the coefficient by a fixed phase.
The coefficient limit follows from continuity of multiplication.
The same reasoning applies to a sequence of scalars with a limit.

Exercise 21. Prove convergence of the translated coefficient.

Solution. Apply the product limit law to the constant phase and
the convergent Fourier coefficient. Rewrite both the sequence and
its proposed limit using the translation formula.
-/
theorem shifted_fourier_tendsto {N : ℕ} [NeZero N]
    (a k : ZMod N) (f : ℕ → Signal N) (g : Signal N)
    (h : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ZMod.dft (shift a (f n)) k) atTop
      (𝓝 (ZMod.dft (shift a g) k)) := by
  simpa only [fourier_shift] using
    (tendsto_const_nhds.mul (fourier_tendsto f g h k) :
      Tendsto (fun n => ZMod.stdAddChar (-(a*k)) * ZMod.dft (f n) k)
        atTop (𝓝 (ZMod.stdAddChar (-(a*k)) * ZMod.dft g k)))

/-!
# 22. The short-time Fourier transform

A window selects a neighborhood of a time coordinate. For a finite
cyclic signal, multiply the signal by the conjugate of the translated
window and take its discrete Fourier coefficient. The convention here
uses counting measure and an unnormalized transform.

Exercise 22. Show that the transform is additive in the signal.

Solution. At x, write the summand as the product of the Fourier phase,
the signal sample and the conjugate window value. Only the signal
sample changes when f is replaced by f+h. Distributivity splits this
term into the summands for f and h. Add over x to obtain the identity.
-/

def stft {N : ℕ} [NeZero N] (f g : Signal N) (a k : ZMod N) : ℂ :=
  ∑ x, ZMod.stdAddChar (-(x*k)) * f x * star (g (x-a))

theorem stft_add {N : ℕ} [NeZero N] (f h g : Signal N) (a k : ZMod N) :
    stft (f+h) g a k = stft f g a k + stft h g a k := by
  simp only [stft, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

/-!
# 23. Scaling a signal

Scaling the signal scales every time-frequency coefficient by the
same complex number.

Exercise 23. Prove linearity under scalar multiplication.

Solution. In every summand replace the signal sample by c times that
sample. Commute c past the phase. It is independent of x, so collecting
it outside the sum leaves c times the original coefficient. In particular
a purely imaginary scalar keeps its sign in this slot.
-/
theorem stft_smul {N : ℕ} [NeZero N] (c : ℂ) (f g : Signal N) (a k : ZMod N) :
    stft (c • f) g a k = c * stft f g a k := by
  simp only [stft, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  ring

/-!
# 24. Modulation and frequency localization

Modulating the signal shifts the frequency coordinate of its
short-time transform. The time coordinate and the window stay fixed.

Exercise 24. Prove the modulation formula.

Solution. Combine the two additive characters and simplify their
arguments using −xk+bx = −x(k−b). The conjugate window has no
frequency parameter, so the same window and time position remain in
every term. A positive modulation moves a peak at zero to b.
-/
theorem stft_modulate {N : ℕ} [NeZero N] (b : ZMod N) (f g : Signal N) (a k : ZMod N) :
    stft (modulate b f) g a k = stft f g a (k-b) := by
  unfold stft modulate
  apply Finset.sum_congr rfl
  intro x hx
  have he : -(x*k) + b*x = -(x*(k-b)) := by ring
  rw [← mul_assoc (ZMod.stdAddChar (-(x*k))) (ZMod.stdAddChar (b*x)),
    ← AddChar.map_add_eq_mul, he]

/-!
# 25. The zero window

A zero window gives zero at every time-frequency coordinate.

Exercise 25. Evaluate the transform with a zero window.

Solution. At every residue the conjugate of the shifted window is the
conjugate of zero. Every summand is zero. Thus knowledge of all
coefficients alone cannot identify the signal for an arbitrary window.
-/
theorem stft_zero_window {N : ℕ} [NeZero N] (f : Signal N) (a k : ZMod N) :
    stft f 0 a k = 0 := by
  simp [stft]

/-!
# 26. Scaling a window

The conjugation in the definition makes the transform conjugate
linear in the window. In particular, scaling the window by c scales
the coefficient by the conjugate of c.

Exercise 26. Prove the window scaling law.

Solution. Conjugate the product, commute the conjugate scalar to
the front, and factor it out of the sum. Taking c equal to the imaginary
unit multiplies the coefficient by its negative, in contrast to signal
scaling. For additivity use conjugation of a sum term by term.
-/
theorem stft_window_add {N : ℕ} [NeZero N] (f g h : Signal N) (a k : ZMod N) :
    stft f (g+h) a k = stft f g a k + stft f h a k := by
  simp only [stft, Pi.add_apply, star_add, mul_add, Finset.sum_add_distrib]

theorem stft_window_smul {N : ℕ} [NeZero N] (c : ℂ) (f g : Signal N) (a k : ZMod N) :
    stft f (c • g) a k = star c * stft f g a k := by
  simp only [stft, Pi.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  ring

/-!
# 27. Composing frequency shifts

The order of two fixed shifts does not affect the resulting frequency
coordinate on a cyclic group.

Exercise 27. Verify the coordinate identity used in the two-modulation
formula.

Solution. Expand subtraction as addition of negatives and use
associativity and commutativity. Applying Exercise 24 twice
gives the frequency (k−a)−b, so the identity turns the two
modulations into one shift by a+b without moving the window.
-/
theorem frequency_shift_compose {N : ℕ} (k a b : ZMod N) :
    k - a - b = k - (a+b) := by
  abel

theorem stft_twice {N : ℕ} [NeZero N] (a b t k : ZMod N) (f g : Signal N) :
    stft (modulate a (modulate b f)) g t k = stft f g t (k-(a+b)) := by
  rw [stft_modulate, stft_modulate, frequency_shift_compose]

/-!
# 28. Translating a windowed signal

A translated signal moves through a fixed window. Its transform has
both a change of time coordinate and a phase. The safest way to find
their signs is to translate the entire windowed product.

Exercise 28. Express the transform of a signal translated by b in
terms of its original coefficients. Check the formula at frequency zero.

Solution. Write the coefficient as a discrete Fourier transform of
the signal multiplied by the conjugate translated window. Evaluating
that product with window position a−b at x−b uses the window sample
at (x−b)−(a−b) = x−a. The product is therefore exactly the one for
the translated signal at position a. Exercise 20 contributes the phase
χ(−bk). At zero frequency this phase is one, leaving only the change
from a to a−b.

Exercise 28.1. Translate the signal and the window by the same
amount c. Does this change the time coordinate? What happens if
one also modulates the translated signal at frequency d?

Solution. Exercise 28 applied with the shifted window gives the
phase χ(−ck) and the position a−c. At x that window samples the
original window at (x−(a−c))−c = x−a. Thus the original time
position a reappears. Another way to see the cancellation is to
put y = x−c in the sum. The window then sees y−a, and the extra
factor χ(−ck) comes entirely from the Fourier character.

When modulation follows translation, first apply Exercise 24 to the
outer modulation. The coefficient is now read at k−d, so the phase
is χ(−c(k−d)). Using χ(−ck) instead would incorrectly treat
the order of operations as immaterial. At k = d the phase is one,
which also follows by cancelling the modulation with the Fourier
phase in each summand.
-/
theorem stft_dft {N : ℕ} [NeZero N] (f g : Signal N) (a k : ZMod N) :
    stft f g a k = ZMod.dft (fun x => f x * star (g (x-a))) k := by
  simp only [stft, ZMod.dft_apply, smul_eq_mul, mul_assoc]

theorem stft_shift {N : ℕ} [NeZero N] (b : ZMod N) (f g : Signal N) (a k : ZMod N) :
    stft (shift b f) g a k = ZMod.stdAddChar (-(b*k)) * stft f g (a-b) k := by
  have move : (fun x => shift b f x * star (g (x-a))) =
      shift b (fun x => f x * star (g (x-(a-b)))) := by
    funext x
    simp only [shift, show x - b - (a-b) = x-a by abel]
  rw [stft_dft, stft_dft, move, fourier_shift]

theorem stft_joint_shift {N : ℕ} [NeZero N] (c : ZMod N)
    (f g : Signal N) (a k : ZMod N) :
    stft (shift c f) (shift c g) a k =
      ZMod.stdAddChar (-(c*k)) * stft f g a k := by
  rw [stft_shift]
  have hw : stft f (shift c g) (a-c) k = stft f g a k := by
    unfold stft
    apply Finset.sum_congr rfl
    intro x _
    simp only [shift, show x-(a-c)-c = x-a by abel]
  rw [hw]

theorem stft_modulate_joint_shift {N : ℕ} [NeZero N] (c d : ZMod N)
    (f g : Signal N) (a k : ZMod N) :
    stft (modulate d (shift c f)) (shift c g) a k =
      ZMod.stdAddChar (-(c*(k-d))) * stft f g a (k-d) := by
  rw [stft_modulate, stft_joint_shift]

/-!
# 29. Limits with a fixed window

At a fixed time position the window is a list of multipliers. This
lets us pass from sample convergence to convergence of the local
Fourier coefficients using just the finite sum argument of Chapter 9.

Exercise 29. For a pointwise convergent sequence of signals prove
convergence of each coefficient with a fixed window and time position.

Solution. At x multiply the convergent sequence of signal values by
the constant conjugate window sample at x−a. The resulting windowed
signals converge pointwise. Take their Fourier coefficient at k by the rule
from Exercise 9. The product identity of Exercise 28 gives the desired
short-time coefficients on both sides.
-/
theorem stft_tendsto {N : ℕ} [NeZero N] (f : ℕ → Signal N) (u g : Signal N)
    (h : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (u x))) (a k : ZMod N) :
    Tendsto (fun n => stft (f n) g a k) atTop (𝓝 (stft u g a k)) := by
  simp only [stft_dft]
  exact fourier_tendsto (fun n x => f n x * star (g (x-a)))
    (fun x => u x * star (g (x-a))) (fun x => (h x).mul tendsto_const_nhds) k

/-!
# 30. Scope and further questions

The discrete proofs work at fixed cycle length. The integral chapters
use dominated convergence and unit-norm phases on measure spaces.
Bounds uniform over changing scales and convergence of infinite
Fourier series require further arguments.

Exercise 30. Explain the fixed frequency in Exercise 14. What goes
wrong if a convergent sequence is observed at alternating frequencies?

Solution. Exercise 14 always selects the same coefficient k−b. On
the two-point cycle take the constant signal with value one at both
points, repeated at every stage. Its coefficient at zero is two.
At one the two phases are opposite and the coefficient vanishes.
Reading first one and then the other alternately produces a sequence
with two distinct subsequential limits. The underlying signal itself
has never changed.
-/


theorem two_point_coefficients :
    ZMod.dft (fun _ : ZMod 2 => (1 : ℂ)) 0 = 2 ∧
    ZMod.dft (fun _ : ZMod 2 => (1 : ℂ)) 1 = 0 := by
  have delta : ZMod.dft (fun j : ZMod 2 => if j = 0 then (1 : ℂ) else 0) =
      fun _ => (1 : ℂ) := by
    funext k
    simp [ZMod.dft_apply, smul_eq_mul, mul_ite]
  rw [← delta, ZMod.dft_dft]
  simp

theorem alternating_frequency (z : ℂ) :
    ¬ Tendsto (fun n : ℕ =>
        ZMod.dft (fun _ : ZMod 2 => (1 : ℂ)) (if n % 2 = 0 then 0 else 1))
      atTop (𝓝 z) := by
  intro h
  have even : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
  have odd : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n+1 by omega) tendsto_id
  have he : Tendsto (fun _ : ℕ => (2 : ℂ)) atTop (𝓝 z) := by
    simpa only [Function.comp_def, show ∀ n : ℕ, 2*n % 2 = 0 by intro n; omega,
      ite_true, two_point_coefficients.1] using h.comp even
  have ho : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 z) := by
    simpa only [Function.comp_def, show ∀ n : ℕ, (2*n+1) % 2 ≠ 0 by intro n; omega,
      ite_false, two_point_coefficients.2] using h.comp odd
  have h2 : (2 : ℂ) = z := tendsto_nhds_unique tendsto_const_nhds he
  have h0 : (0 : ℂ) = z := tendsto_nhds_unique tendsto_const_nhds ho
  exact (by norm_num : (2 : ℂ) ≠ 0) (h2.trans h0.symm)

/-!
# 31. A uniform finite-cycle bound

The short-time Fourier transform is a finite sum of products. The
triangle inequality therefore gives a bound independent of the
frequency and time coordinates. This is the basic estimate used when
one later studies families of windows or changing cycle lengths.

Exercise 31. Bound the magnitude of a coefficient by the sum of the
pointwise products of the signal and window magnitudes.

Solution. Apply the triangle inequality to the defining sum. The
standard additive character has norm one, and conjugation preserves
the complex norm, so each summand has norm
`‖f x‖ * ‖g (x-a)‖`. Summing these identities gives the estimate.
-/
theorem stft_norm_bound {N : ℕ} [NeZero N] (f g : Signal N) (a k : ZMod N) :
    ‖stft f g a k‖ ≤ ∑ x, ‖f x‖ * ‖g (x-a)‖ := by
  calc
    ‖stft f g a k‖ =
        ‖∑ x, ZMod.stdAddChar (-(x*k)) * f x * star (g (x-a))‖ := by
          rfl
    _ ≤ ∑ x, ‖ZMod.stdAddChar (-(x*k)) * f x * star (g (x-a))‖ :=
      norm_sum_le _ _
    _ = ∑ x, ‖f x‖ * ‖g (x-a)‖ := by
      apply Finset.sum_congr rfl
      intro x hx
      simp [norm_mul, norm_star]



/-!
# 32. The zero signal

The short-time Fourier transform is linear in its signal argument.
As a boundary case, the zero signal has no time-frequency content:
every coefficient is zero, independently of the window, time, and
frequency.

Exercise 32. Prove the zero-signal identity directly from the finite
sum defining the STFT.

Solution. Each summand contains the zero sample of the signal, so
the product is zero. The finite sum of zero terms is zero.
-/
theorem stft_zero_signal {N : ℕ} [NeZero N] (g : Signal N) (a k : ZMod N) :
    stft 0 g a k = 0 := by
  simp [stft]


/-!
# 33. The norm of the zero signal

The zero-signal identity also gives an exact norm computation.  This
small consequence is useful when checking boundary cases of estimates:
there is no residual time-frequency mass to bound.

Exercise 33. Deduce the norm identity for the STFT of the zero signal
from Chapter 32.

Solution. Rewrite the transform by `stft_zero_signal`; the norm
of zero is zero.
-/
theorem stft_zero_signal_norm {N : ℕ} [NeZero N] (g : Signal N) (a k : ZMod N) :
    ‖stft 0 g a k‖ = 0 := by
  rw [stft_zero_signal]
  simp

/-!
# 34. The norm of the zero window

The zero-window identity has the dual boundary interpretation:
regardless of the signal, a zero analysis window produces no
time-frequency coefficient. Taking norms makes the vanishing
quantitative and provides a useful endpoint for window estimates.

Exercise 34. Deduce the norm identity from the zero-window theorem.

Solution. Rewrite the coefficient with stft_zero_window. The
remaining expression is the norm of zero, which simplifies to zero.
-/
theorem stft_zero_window_norm {N : ℕ} [NeZero N] (f : Signal N) (a k : ZMod N) :
    ‖stft f 0 a k‖ = 0 := by
  rw [stft_zero_window]
  simp

/-!
# 35. A bound for superposed signals

The finite-cycle estimate is stable under adding two signals.
Applying the triangle inequality to the additive STFT law gives a
bound by the sum of the two individual amplitude estimates.

Exercise 35. Bound the coefficient of a sum of signals by the sum of
their pointwise windowed amplitude bounds.

Solution. First use additivity of the STFT, then the norm triangle
inequality. Apply the uniform finite-cycle bound from Chapter 31 to
each summand and add the two inequalities.
-/
theorem stft_norm_add_bound {N : ℕ} [NeZero N] (f h g : Signal N) (a k : ZMod N) :
    ‖stft (f+h) g a k‖ ≤
      (∑ x, ‖f x‖ * ‖g (x-a)‖) + (∑ x, ‖h x‖ * ‖g (x-a)‖) := by
  calc
    ‖stft (f+h) g a k‖ =
        ‖stft f g a k + stft h g a k‖ := by rw [stft_add]
    _ ≤ ‖stft f g a k‖ + ‖stft h g a k‖ := norm_add_le _ _
    _ ≤ (∑ x, ‖f x‖ * ‖g (x-a)‖) + (∑ x, ‖h x‖ * ‖g (x-a)‖) :=
      add_le_add (stft_norm_bound f g a k) (stft_norm_bound h g a k)

/-!
# 36. A bound for superposed windows

The finite-cycle estimate is also stable when the analysis window is
written as a sum. Applying window additivity and the triangle
inequality gives a bound by the two individual windowed amplitude
estimates.

Exercise 36. Bound the coefficient of a signal against a sum of two
windows by the sum of the corresponding pointwise amplitude bounds.

Solution. Rewrite the coefficient using window additivity, apply the
norm triangle inequality, and then use the finite-cycle estimate for
each window.
-/
theorem stft_norm_window_add_bound {N : ℕ} [NeZero N] (f g h : Signal N) (a k : ZMod N) :
    ‖stft f (g+h) a k‖ ≤
      (∑ x, ‖f x‖ * ‖g (x-a)‖) + (∑ x, ‖f x‖ * ‖h (x-a)‖) := by
  calc
    ‖stft f (g+h) a k‖ =
        ‖stft f g a k + stft f h a k‖ := by rw [stft_window_add]
    _ ≤ ‖stft f g a k‖ + ‖stft f h a k‖ := norm_add_le _ _
    _ ≤ (∑ x, ‖f x‖ * ‖g (x-a)‖) + (∑ x, ‖f x‖ * ‖h (x-a)‖) :=
      add_le_add (stft_norm_bound f g a k) (stft_norm_bound f h a k)



/-!
# 37. Scaling the signal norm

The STFT is linear in the signal, so scaling the signal scales the
coefficient. Taking norms gives an exact amplitude law. This identity
is a useful companion to the triangle bounds above: it records how a
known signal gain propagates through every time-frequency coordinate.

Exercise 37. Show that scaling the signal by a complex number scales
the STFT norm by the modulus of that number.

Solution. Apply the signal-scaling identity from Chapter 23. The norm
of a product is the product of the norms, so the resulting coefficient
has norm `‖c‖ * ‖stft f g a k‖`. The argument also covers c = 0.
-/
theorem stft_norm_smul_signal {N : ℕ} [NeZero N] (c : ℂ)
    (f g : Signal N) (a k : ZMod N) :
    ‖stft (c • f) g a k‖ = ‖c‖ * ‖stft f g a k‖ := by
  rw [stft_smul]
  simp [norm_mul]

/-!
# 38. Scaled-signal STFT bound

The exact scaling law from Chapter 37 combines with the finite-cycle
estimate from Chapter 31. The result isolates the effect of a signal
gain: the coefficient is bounded by the gain norm times the original
windowed amplitude sum.

Exercise 38. Prove the scaled-signal bound.

Solution. Rewrite the coefficient norm using the exact scaling law.
Because the scalar norm is nonnegative, multiply the Chapter 31
estimate by it.
-/
theorem stft_norm_smul_bound {N : ℕ} [NeZero N] (c : ℂ)
    (f g : Signal N) (a k : ZMod N) :
    ‖stft (c • f) g a k‖ ≤ ‖c‖ * (∑ x, ‖f x‖ * ‖g (x-a)‖) := by
  calc
    ‖stft (c • f) g a k‖ = ‖c‖ * ‖stft f g a k‖ :=
      stft_norm_smul_signal c f g a k
    _ ≤ ‖c‖ * (∑ x, ‖f x‖ * ‖g (x-a)‖) :=
      mul_le_mul_of_nonneg_left (stft_norm_bound f g a k) (norm_nonneg c)

/-!
# 39. Scaling the analysis window

The STFT is also linear in its analysis window.  A complex gain on
the window therefore has the same exact norm law as a gain on the
signal.  This is the dual bookkeeping identity needed when a window
is normalized or rescaled before estimating a coefficient.

Exercise 39. Show that scaling the window by a complex number scales
the STFT norm by the modulus of that number.

Solution. Apply the window-scaling identity from Chapter 27.  Taking
norms turns the product into the product of norms, so the coefficient
has norm `‖c‖ * ‖stft f g a k‖`, including the zero-gain case.
-/
theorem stft_norm_smul_window {N : ℕ} [NeZero N] (c : ℂ)
    (f g : Signal N) (a k : ZMod N) :
    ‖stft f (c • g) a k‖ = ‖c‖ * ‖stft f g a k‖ := by
  rw [stft_window_smul]
  simp [norm_mul]

/-!
# 40. Scaled-window STFT bound

Combining the exact window-scaling law with the finite-cycle bound
gives a second gain-aware estimate.  It is useful when the window is
chosen from a normalized family and the normalization is kept explicit.

Exercise 40. Bound the coefficient against a scaled analysis window.

Solution. Rewrite by the exact norm law from Chapter 39 and multiply
the Chapter 31 estimate by the nonnegative gain norm.
-/
theorem stft_norm_window_smul_bound {N : ℕ} [NeZero N] (c : ℂ)
    (f g : Signal N) (a k : ZMod N) :
    ‖stft f (c • g) a k‖ ≤ ‖c‖ * (∑ x, ‖f x‖ * ‖g (x-a)‖) := by
  calc
    ‖stft f (c • g) a k‖ = ‖c‖ * ‖stft f g a k‖ :=
      stft_norm_smul_window c f g a k
    _ ≤ ‖c‖ * (∑ x, ‖f x‖ * ‖g (x-a)‖) :=
      mul_le_mul_of_nonneg_left (stft_norm_bound f g a k) (norm_nonneg c)

/-!
# 41. A bound for three superposed signals

The finite-cycle STFT estimate extends from two summands to three.
We first group two signals, apply the two-signal estimate, and then
use the triangle inequality for the third summand. This gives a
reusable bound for a short finite superposition without introducing
any uniform-in-scale claim.

Exercise 41. Bound the coefficient of a sum of three signals by the
sum of the three pointwise windowed amplitude bounds.

Solution. Apply the additive STFT identity once, use the triangle
inequality, and invoke the two-signal bound for the grouped pair and
the single-signal bound for the remaining term. The displayed sum
is already left-associated, so no additional algebraic rearrangement
is required.
-/
theorem stft_norm_add_three_bound {N : ℕ} [NeZero N] (f h q g : Signal N) (a k : ZMod N) :
    ‖stft (f+h+q) g a k‖ ≤
      (∑ x, ‖f x‖ * ‖g (x-a)‖) + (∑ x, ‖h x‖ * ‖g (x-a)‖) +
        (∑ x, ‖q x‖ * ‖g (x-a)‖) := by
  calc
    ‖stft (f+h+q) g a k‖ =
        ‖stft (f+h) g a k + stft q g a k‖ := by rw [stft_add]
    _ ≤ ‖stft (f+h) g a k‖ + ‖stft q g a k‖ := norm_add_le _ _
    _ ≤ (∑ x, ‖f x‖ * ‖g (x-a)‖) + (∑ x, ‖h x‖ * ‖g (x-a)‖) +
        (∑ x, ‖q x‖ * ‖g (x-a)‖) :=
      add_le_add (stft_norm_add_bound f h g a k) (stft_norm_bound q g a k)

end N37
