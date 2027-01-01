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

Solution. At sample x the two shifts give f((x-a)-b). Associativity of addition makes this f(x-(a+b)). Equality at every sample proves equality of signals.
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

Solution. At x the product of phases is chi(ax) chi(bx). The character law and distributivity identify it with chi((a+b)x).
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

Solution. Write bx = ba + b(x-a). The character law separates the factor chi(ba), leaving exactly the translated modulated signal.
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

Solution. Compose the shifts or modulations using their respective addition laws. The sum of a parameter and its negative is zero, whose operator is the identity.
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

Solution. In the coefficient at k, the summand is chi(-jk) chi(bj) f(j). Combining characters gives chi(-j(k-b)) f(j). Summation yields the coefficient at k-b.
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

Solution. Two modulations combine to modulation by a+b. Applying the single-modulation formula gives the stated coefficient.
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

Solution. Evaluate at x. Translation evaluates both summands at x-a. Modulation distributes over addition, and commutativity of complex multiplication moves a scalar outside the phase.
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

Solution. Set k=0 in the modulation formula. Since 0-b=-b, the transformed zero coefficient is the original coefficient at -b.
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

Solution. For the finite sum, induct on the index set. The empty sum is constant zero. For an insertion, use the limit of a sum of two convergent sequences and the induction hypothesis. Apply this to each character-weighted sample.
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

Solution. For fixed b and x the character factor is constant in n. Multiply its constant convergent sequence by the convergent sequence of samples.
-/
theorem modulate_tendsto {N : ℕ} [NeZero N] (b : ZMod N)
    (f : ℕ → Signal N) (g : Signal N)
    (h : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) (x : ZMod N) :
    Tendsto (fun n => modulate b (f n) x) atTop (𝓝 (modulate b g x)) := by
  exact tendsto_const_nhds.mul (h x)

/-!
# 15. Scope of the finite model

The finite identities establish exact translations of Fourier
coordinates and stability of each coefficient under pointwise
limits. Euclidean time-frequency analysis adds windows, norms,
localization and estimates uniform in scale. Those issues
require further development.
-/

/-!
# 11. Fourier coefficients of linear combinations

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
# 12. Limits of superpositions

Suppose two sequences converge at each sample. Addition of complex
numbers is continuous, so their sum converges to the sum of the limits.
Applying the Fourier transform then gives convergence at each frequency.

Exercise 12. Establish the pointwise and Fourier limit statements.

Solution. At each sample apply continuity of addition. The finite Fourier limit theorem then applies to the sequence of sums.
-/
theorem sum_tendsto {N : ℕ} (f g : ℕ → Signal N) (u v : Signal N)
    (hf : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (u x)))
    (hg : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (v x))) (x : ZMod N) :
    Tendsto (fun n => (f n + g n) x) atTop (𝓝 ((u + v) x)) := by
  exact (hf x).add (hg x)

theorem fourier_sum_tendsto {N : ℕ} [NeZero N]
    (f g : ℕ → Signal N) (u v : Signal N)
    (hf : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (u x)))
    (hg : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (v x))) (k : ZMod N) :
    Tendsto (fun n => ZMod.dft (f n + g n) k) atTop (𝓝 (ZMod.dft (u + v) k)) := by
  exact fourier_tendsto _ _ (sum_tendsto f g u v hf hg) k

/-!
# 13. Modulation and limits together

A fixed modulation shifts the Fourier index. Thus the convergence of
one coefficient can be read from the unmodulated sequence at another
index. The frequency is held fixed throughout this argument.

Exercise 13. Prove convergence after modulation in the frequency domain.

Solution. Rewrite both Fourier coefficients by the modulation identity. The result is the original Fourier limit theorem at frequency k-b.
-/
theorem modulated_fourier_tendsto {N : ℕ} [NeZero N]
    (b k : ZMod N) (f : ℕ → Signal N) (g : Signal N)
    (h : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ZMod.dft (modulate b (f n)) k) atTop
      (𝓝 (ZMod.dft (modulate b g) k)) := by
  simp only [fourier_modulate]
  exact fourier_tendsto f g h (k-b)

/-!
# 14. Translation of a convergent sequence

A fixed translation merely reindexes samples. No uniform estimate is
needed for pointwise convergence, since each translated sample has a
fixed original index.

Exercise 14. Show that translation preserves pointwise convergence.

Solution. At x the translated sequence is the original sequence at x-a. The hypothesis at this fixed index is precisely the required convergence.
-/
theorem shift_tendsto {N : ℕ} (a : ZMod N)
    (f : ℕ → Signal N) (g : Signal N)
    (h : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) (x : ZMod N) :
    Tendsto (fun n => shift a (f n) x) atTop (𝓝 (shift a g x)) := by
  exact h (x-a)

end N37
