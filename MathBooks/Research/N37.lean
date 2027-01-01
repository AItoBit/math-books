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
coordinates. The limit results below concern a fixed finite cycle.
-/

/-!
# 1. Cyclic signals

A signal assigns a complex value to each residue. Translating
by a residue changes the time origin. Translation composes by
addition of the shifts.

Exercise 1. Prove the translation law.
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
-/
theorem shift_add {N : ℕ} (a : ZMod N) (f g : Signal N) :
    shift a (f+g) = shift a f + shift a g := by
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

Exercise 11. Prove both identities using the defining sum.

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
# 22. The cyclic short-time Fourier transform

A window selects a neighborhood of the signal through a translated
weight. The short-time Fourier transform takes the Fourier transform
of the product with the conjugated window. Here the time and frequency
indices belong to the same fixed finite cyclic group.

Exercise 22. Show that modulation shifts the frequency coordinate.

Solution. Move the character outside the product with the window,
then apply the Fourier modulation identity.
-/
def stft {N : ℕ} (w f : Signal N) (a : ZMod N) [NeZero N]
    (b : ZMod N) : ℂ :=
  ZMod.dft (fun x => f x * star (shift a w x)) b

theorem stft_modulate {N : ℕ} [NeZero N] (w f : Signal N)
    (a b c : ZMod N) :
    stft w (modulate c f) a b = stft w f a (b-c) := by
  unfold stft
  have he : (fun x => modulate c f x * star (shift a w x)) =
      modulate c (fun x => f x * star (shift a w x)) := by
    funext x
    simp only [modulate, mul_assoc]
  rw [he, fourier_modulate]

/-!
# 23. Superposition and convergence with a fixed window

For a fixed window and time position, the transform is linear in
the signal. Pointwise convergence of signals on the finite cycle
therefore gives convergence at each time-frequency pair.

Exercise 23. Prove superposition and the limit statement.

Solution. Distribute the window weight across the sum. For the
limit, each weighted sample converges by continuity of multiplication,
and the finite Fourier convergence theorem applies.
-/
theorem stft_add {N : ℕ} [NeZero N] (w f g : Signal N)
    (a b : ZMod N) :
    stft w (f+g) a b = stft w f a b + stft w g a b := by
  unfold stft
  have he : (fun x => (f+g) x * star (shift a w x)) =
      (fun x => f x * star (shift a w x)) +
      (fun x => g x * star (shift a w x)) := by
    funext x
    exact add_mul _ _ _
  rw [he, fourier_add]

theorem stft_tendsto {N : ℕ} [NeZero N] (w : Signal N)
    (f : ℕ → Signal N) (g : Signal N)
    (h : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (a b : ZMod N) :
    Tendsto (fun n => stft w (f n) a b) atTop (𝓝 (stft w g a b)) := by
  unfold stft
  exact fourier_tendsto _ _ (fun x => (h x).mul tendsto_const_nhds) b

/-!
# 24. Joint translation covariance

Translating the signal and its window by the same amount translates the
windowed product. The time coordinate is therefore unchanged, while the
Fourier coefficient acquires the usual character phase.

Exercise 24. Prove the joint translation covariance of the STFT.

Solution. Rewrite the product of the two translated signals as the
translation of the original windowed product. Then apply the Fourier
translation identity from Chapter 20.
-/
theorem stft_joint_shift {N : ℕ} [NeZero N] (c : ZMod N)
    (w f : Signal N) (a b : ZMod N) :
    stft (shift c w) (shift c f) a b =
      ZMod.stdAddChar (-(c*b)) * stft w f a b := by
  unfold stft
  have hprod :
      (fun x => shift c f x * star (shift a (shift c w) x)) =
        shift c (fun x => f x * star (shift a w x)) := by
    funext x
    simp only [shift]
    rw [show (x-a)-c = (x-c)-a by abel]
  rw [hprod, fourier_shift]

/-!
# 25. Scope and further questions

The finite-cycle chapters use sums to pass limits. The integral chapters
use dominated convergence and unit-norm phases on measure spaces.
Time-frequency analysis also studies windows, localization and estimates
uniform in scale. These require additional hypotheses and remain pending.

Exercise 16. Explain why the frequency shift in Exercise 14 is fixed
throughout the limit. The proof uses the same coordinate k-b for
every term of the sequence.
-/

end N37
