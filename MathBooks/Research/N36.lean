import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

open scoped BigOperators
noncomputable section
namespace N36

/-!
# Restriction, Kakeya and Decoupling

A study edition on finite Fourier bands · 2026

Restriction and decoupling study how frequency pieces contribute
to a function. On a finite cyclic group the Fourier transform is
an invertible linear map. We use its exact inverse to construct
frequency projections and prove their partition identities.
Euclidean restriction estimates, Kakeya bounds and analytic
decoupling inequalities remain outside the scope of this draft.
-/

/-!
# 1. Fourier coordinates

The discrete transform uses counting measure. The inverse carries
the normalizing factor implicit in the bundled linear equivalence.
For a nonempty cyclic group the transform and inverse undo each
other.

Exercise 1. Verify both inverse identities.
-/
abbrev Signal (N : ℕ) := ZMod N → ℂ

theorem inverse_forward (N : ℕ) [NeZero N] (f : Signal N) :
    (ZMod.dft (N := N) (E := ℂ)).symm (ZMod.dft f) = f := by
  exact (ZMod.dft (N := N) (E := ℂ)).symm_apply_apply f

theorem forward_inverse (N : ℕ) [NeZero N] (g : Signal N) :
    ZMod.dft ((ZMod.dft (N := N) (E := ℂ)).symm g) = g := by
  exact (ZMod.dft (N := N) (E := ℂ)).apply_symm_apply g

/-!
# 2. Restricting frequencies

A frequency band is a finite set of residues. Restriction keeps
the coefficients in that set and sets all others to zero.
Reconstruction gives a signal with those Fourier coefficients.

Exercise 2. Check the coefficient formula.
-/
def mask {N : ℕ} (S : Finset (ZMod N)) (g : Signal N) : Signal N :=
  fun k => if k ∈ S then g k else 0

def band {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (f : Signal N) : Signal N :=
  (ZMod.dft (N := N) (E := ℂ)).symm (mask S (ZMod.dft f))

theorem band_coefficient {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (f : Signal N) (k : ZMod N) :
    ZMod.dft (band S f) k = if k ∈ S then ZMod.dft f k else 0 := by
  unfold band
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-!
# 3. Empty and full bands

The empty band reconstructs the zero signal. The full band
reconstructs the original signal, since every coefficient survives.

Exercise 3. Prove these two endpoint cases.
-/
theorem band_empty {N : ℕ} [NeZero N] (f : Signal N) :
    band ∅ f = 0 := by
  apply (ZMod.dft (N := N) (E := ℂ)).injective
  funext k
  simp [band_coefficient]

theorem band_full {N : ℕ} [NeZero N] (f : Signal N) :
    band Finset.univ f = f := by
  apply (ZMod.dft (N := N) (E := ℂ)).injective
  funext k
  simp [band_coefficient]

/-!
# 4. Idempotence

Restricting to the same band twice has the effect of restricting
once. This is the projection identity. It follows coefficient by
coefficient from the definition of the mask.

Exercise 4. Prove idempotence.
-/
theorem band_idempotent {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (f : Signal N) : band S (band S f) = band S f := by
  apply (ZMod.dft (N := N) (E := ℂ)).injective
  funext k
  by_cases hk : k ∈ S
  · simp [band_coefficient, hk]
  · simp [band_coefficient, hk]

/-!
# 5. Disjoint bands

If two bands are disjoint, restricting first to one and then
to the other leaves no coefficients. This property is useful
when decomposing a signal into independent frequency pieces.

Exercise 5. Prove that the composition vanishes.
-/
theorem band_disjoint {N : ℕ} [NeZero N] (S T : Finset (ZMod N))
    (h : Disjoint S T) (f : Signal N) : band S (band T f) = 0 := by
  apply (ZMod.dft (N := N) (E := ℂ)).injective
  funext k
  by_cases hs : k ∈ S
  · have ht : k ∉ T := fun ht => Finset.disjoint_left.mp h hs ht
    simp [band_coefficient, hs, ht]
  · simp [band_coefficient, hs]

/-!
# 6. Partition into a band and its complement

Every frequency belongs to exactly one of a band and its
complement. Adding the corresponding signals recovers the input.

Exercise 6. Reconstruct the signal from the two pieces.
-/
theorem band_partition {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (f : Signal N) : band S f + band (Finset.univ \ S) f = f := by
  apply (ZMod.dft (N := N) (E := ℂ)).injective
  funext k
  by_cases hk : k ∈ S
  · simp [map_add, band_coefficient, hk]
  · simp [map_add, band_coefficient, hk]

/-!
# 7. Linearity of band projection

The Fourier transform is linear and a fixed mask is linear.
Consequently band projection respects addition and scalar
multiplication.

Exercise 7. Check the two linearity identities.
-/
theorem band_add {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (f g : Signal N) : band S (f+g) = band S f + band S g := by
  apply (ZMod.dft (N := N) (E := ℂ)).injective
  funext k
  by_cases hk : k ∈ S
  · simp [map_add, band_coefficient, hk]
  · simp [map_add, band_coefficient, hk]

theorem band_smul {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (c : ℂ) (f : Signal N) : band S (c • f) = c • band S f := by
  apply (ZMod.dft (N := N) (E := ℂ)).injective
  funext k
  by_cases hk : k ∈ S
  · simp [map_smul, band_coefficient, hk]
  · simp [map_smul, band_coefficient, hk]

/-!
# 8. Frequency support

A signal is supported in a band when all coefficients outside
it vanish. Projection preserves such a signal. Conversely, every
projected signal has this support property.

Exercise 8. Prove the characterization.
-/
def Supported {N : ℕ} [NeZero N] (S : Finset (ZMod N)) (f : Signal N) : Prop :=
  ∀ k, k ∉ S → ZMod.dft f k = 0

theorem band_supported {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (f : Signal N) : Supported S (band S f) := by
  intro k hk
  simp [band_coefficient, hk]

theorem band_of_supported {N : ℕ} [NeZero N] (S : Finset (ZMod N))
    (f : Signal N) (hf : Supported S f) : band S f = f := by
  apply (ZMod.dft (N := N) (E := ℂ)).injective
  funext k
  by_cases hk : k ∈ S
  · simp [band_coefficient, hk]
  · simp [band_coefficient, hk, hf k hk]

/-!
# 9. Nested bands

If one band lies inside another, projecting to the larger band
first leaves the smaller projection unchanged. The reverse order
has the same result.

Exercise 9. Prove the two nesting identities.
-/
theorem band_nested {N : ℕ} [NeZero N] (S T : Finset (ZMod N))
    (h : S ⊆ T) (f : Signal N) : band S (band T f) = band S f := by
  apply (ZMod.dft (N := N) (E := ℂ)).injective
  funext k
  by_cases hk : k ∈ S
  · have ht := h hk
    simp [band_coefficient, hk, ht]
  · simp [band_coefficient, hk]

theorem band_nested_reverse {N : ℕ} [NeZero N] (S T : Finset (ZMod N))
    (h : S ⊆ T) (f : Signal N) : band T (band S f) = band S f := by
  apply band_of_supported
  intro k hk
  have hs : k ∉ S := fun hs => hk (h hs)
  simp [band_coefficient, hs]

/-!
# 10. Fourier inversion and a single coefficient

A signal whose transform has only one possible nonzero
coefficient is preserved by the corresponding singleton band.
The statement isolates one frequency for reconstruction.

Exercise 10. Apply the support criterion.
-/
theorem singleton_band {N : ℕ} [NeZero N] (f : Signal N) (k : ZMod N)
    (h : ∀ j, j ≠ k → ZMod.dft f j = 0) : band {k} f = f := by
  apply band_of_supported
  intro j hj
  apply h j
  simpa using hj

/-!
# 11. Scope of finite restriction

These identities describe exact frequency decomposition on a
finite group. Estimates on Euclidean space require norms,
geometry of frequency sets and quantitative bounds. Kakeya
geometry concerns tubes in many directions. Neither the finite
projection identities nor their proofs establish those estimates.
-/

end N36
