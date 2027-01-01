import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

namespace C26.DeflationCensus

/-!
# Coordinate deflation and basis dependence

Exercises 58.3 and 58.4 compare estimators for a four-dimensional
matrix of the form I + uuᵀ. Each sign is independently uniform.
The finite averages below include every outcome and use population
variance. The fourth sign does not enter the inner product with
u = (3,2,1,0). Simultaneously reversing all signs preserves its
square, so fixing the first sign leaves eight equally weighted
triples in the original census.
-/

def sign (i : Fin 2) : ℚ := if i = 0 then 1 else -1

theorem sign_sq (i : Fin 2) : sign i ^ 2 = 1 := by
  fin_cases i <;> norm_num [sign]

def mean2 (f : Fin 2 → Fin 2 → ℚ) : ℚ :=
  (f 0 0 + f 0 1 + f 1 0 + f 1 1) / 4

def mean3 (f : Fin 2 → Fin 2 → Fin 2 → ℚ) : ℚ :=
  (mean2 (f 0) + mean2 (f 1)) / 2

def original (i j k : Fin 2) : ℚ :=
  4 + (3*sign i + 2*sign j + sign k)^2

def afterCoordinate (j k : Fin 2) : ℚ :=
  13 + (2*sign j + sign k)^2

theorem coordinate_expansion (s t : ℚ)
    (hs : s^2 = 1) (ht : t^2 = 1) :
    13 + (2*s+t)^2 = 18 + 4*s*t := by
  linear_combination 4 * hs + ht

theorem coordinate_formula (j k : Fin 2) :
    afterCoordinate j k = 18 + 4*sign j*sign k :=
  coordinate_expansion _ _ (sign_sq j) (sign_sq k)

theorem coordinate_values :
    afterCoordinate 0 0 = 22 ∧ afterCoordinate 0 1 = 14 ∧
    afterCoordinate 1 0 = 14 ∧ afterCoordinate 1 1 = 22 := by
  norm_num [afterCoordinate, sign]

theorem coordinate_mean : mean2 afterCoordinate = 18 := by
  norm_num [mean2, afterCoordinate, sign]

theorem coordinate_variance :
    mean2 (fun j k => (afterCoordinate j k - 18)^2) = 16 := by
  norm_num [mean2, afterCoordinate, sign]

theorem original_mean : mean3 original = 18 := by
  norm_num [mean3, mean2, original, sign]

theorem original_variance :
    mean3 (fun i j k => (original i j k - 18)^2) = 196 := by
  norm_num [mean3, mean2, original, sign]

theorem variance_ratio :
    mean3 (fun i j k => (original i j k - 18)^2) /
      mean2 (fun j k => (afterCoordinate j k - 18)^2) = 49/4 := by
  rw [original_variance, coordinate_variance]
  norm_num

/-!
## A diagonal operator

For u equal to the first coordinate vector the matrix is
diagonal with entries 2,1,1,1. Every sign probe has value 5.
The coordinate probe multiplies the sampled diagonal entry
by four to give an unbiased estimate of the trace.
-/

def diagonalSign (i j k l : Fin 2) : ℚ :=
  2*sign i^2 + sign j^2 + sign k^2 + sign l^2

theorem diagonal_sign_constant (i j k l : Fin 2) :
    diagonalSign i j k l = 5 := by
  unfold diagonalSign
  rw [sign_sq, sign_sq, sign_sq, sign_sq]
  norm_num

def diagonalCoordinate (i : Fin 4) : ℚ := if i = 0 then 8 else 4

def mean4 (f : Fin 4 → ℚ) : ℚ :=
  (f 0 + f 1 + f 2 + f 3) / 4

theorem diagonal_coordinate_mean : mean4 diagonalCoordinate = 5 := by
  norm_num [mean4, diagonalCoordinate]

theorem diagonal_coordinate_variance :
    mean4 (fun i => (diagonalCoordinate i - 5)^2) = 3 := by
  norm_num [mean4, diagonalCoordinate]

end C26.DeflationCensus
