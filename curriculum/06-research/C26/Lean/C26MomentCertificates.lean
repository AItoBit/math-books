import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

namespace C26.MomentCertificates

/-!
# Spectral masses and one-node quadrature

Lemma 53.1 and Exercise 53.4 use finite spectral measures.
For two equally weighted nodes the integral of a function is
the average of its two values. These calculations are exact
over the rationals and extend to any ordered field of
characteristic zero.
-/

/-!
## Two spectral masses

For a diagonal operator with entries a and b, the squared
coordinates are the masses at the two eigenvalues.
-/
def mass (a b x y : ℚ) : ℚ := a*x^2 + b*y^2

theorem repeated_mass (a x y : ℚ) :
    mass a a x y = a*(x^2+y^2) := by
  unfold mass
  ring

theorem diagonal_form (a b x y : ℚ) :
    mass a b x y = x*(a*x) + y*(b*y) := by
  unfold mass
  ring

theorem swapped_mass (a b x y : ℚ) :
    mass a b x y = mass b a y x := by
  unfold mass
  ring

/-!
## Equal-weight moments

The symmetric pair at radius r has mean zero and second
moment r squared. A single node matching the mean is forced
to be zero. It cannot match the second moment at a nonzero radius.
-/
def pairMean (f : ℚ → ℚ) (r : ℚ) : ℚ := (f (-r) + f r)/2

theorem pair_constant (c r : ℚ) :
    pairMean (fun _ => c) r = c := by
  unfold pairMean
  ring

theorem pair_linear (r : ℚ) :
    pairMean (fun x => x) r = 0 := by
  unfold pairMean
  ring

theorem pair_square (r : ℚ) :
    pairMean (fun x => x^2) r = r^2 := by
  unfold pairMean
  ring

theorem pair_affine (a b r : ℚ) :
    pairMean (fun x => a*x+b) r = b := by
  unfold pairMean
  ring

theorem matching_linear_forces_zero (z r : ℚ)
    (h : z = pairMean (fun x => x) r) : z = 0 := by
  rw [pair_linear] at h
  exact h

theorem no_single_node (r : ℚ) (hr : r ≠ 0) :
    ¬ ∃ z : ℚ, z = pairMean (fun x => x) r ∧
      z^2 = pairMean (fun x => x^2) r := by
  rintro ⟨z, hz, hz2⟩
  have he := matching_linear_forces_zero z r hz
  rw [he, zero_pow (by decide : 2 ≠ 0), pair_square] at hz2
  exact (pow_ne_zero 2 hr) hz2.symm

theorem matching_first_different_second :
    pairMean (fun x => x) 1 = pairMean (fun x => x) 3 ∧
    pairMean (fun x => x^2) 1 ≠ pairMean (fun x => x^2) 3 := by
  norm_num [pairMean]

theorem same_affine (a b : ℚ) :
    pairMean (fun x => a*x+b) 1 =
      pairMean (fun x => a*x+b) 3 := by
  rw [pair_affine, pair_affine]

/-!
## Interpretation

The two symmetric measures agree on all affine functions.
They disagree on the quadratic x². Hence a one-node rule
that knows only the first moment has insufficient information
to integrate arbitrary quadratics for both measures.
-/

end C26.MomentCertificates
