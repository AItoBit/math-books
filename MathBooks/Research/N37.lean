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
coordinates. Infinite-dimensional convergence theorems remain open
in this edition.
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
  | empty => simpa using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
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
# 11. Scope of the finite model

The finite identities establish exact translations of Fourier
coordinates and stability of each coefficient under pointwise
limits. Euclidean time-frequency analysis adds windows, norms,
localization and estimates uniform in scale. Those issues
require further development.
-/

end N37
