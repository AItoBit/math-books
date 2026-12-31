import Std

namespace MathBooks.DataAnalysis

/-!
# Data Analysis · Least squares and validation

Undergraduate, year three. December 2026 study edition for Lean 4.36.0.
The chapters use exact rational data so every scalar calculation can
be inspected. We derive a least-squares estimator and compare two
ways to aggregate errors from disjoint validation batches.
-/

/-!
## 1. Estimating a constant

Given observations y₁ and y₂, fit a constant x by minimizing the sum
of their squared residuals. Define squared error and its two-observation
sum. The average m = (y₁ + y₂)/2 will turn out to be the unique minimum.
-/
def squaredError (prediction observed : Rat) : Rat :=
  (prediction - observed) * (prediction - observed)

def loss (x y₁ y₂ : Rat) : Rat := squaredError x y₁ + squaredError x y₂

/-!
**C5.1.1. Centered decomposition.** If 2m = y₁ + y₂, write each
residual as (x − m) + (m − yᵢ). Expanding the squares creates a cross
term proportional to (m − y₁) + (m − y₂), which is zero. What
remains is the loss at m plus twice (x − m)².
-/
theorem centered_loss (x m y₁ y₂ : Rat) (mean : 2 * m = y₁ + y₂) :
    loss x y₁ y₂ = loss m y₁ y₂ + 2 * squaredError x m := by
  unfold loss squaredError
  have last : y₂ = 2 * m - y₁ := by grind
  rw [last]
  grind

/-!
**C5.1.2. Uniqueness.** Equal loss forces twice the squared distance
from m to vanish. The zero-product property gives x = m. Conversely
equality of the fitted constants makes the losses equal by substitution.
-/
theorem same_loss_iff_mean (x m y₁ y₂ : Rat) (mean : 2 * m = y₁ + y₂) :
    loss x y₁ y₂ = loss m y₁ y₂ ↔ x = m := by
  constructor
  · intro equal
    have decomposition := centered_loss x m y₁ y₂ mean
    unfold squaredError at decomposition
    grind
  · intro equal
    rw [equal]

/-!
**Exercise C5.1.E1.** Compute the fitted constant for observations 2
and 8. Hint. Check 2m = 10. Solution. Take m = 5. The decomposition
shows 18 plus twice the squared distance from 5 for any prediction x.
-/
theorem two_observations (x : Rat) :
    loss x 2 8 = 18 + 2 * squaredError x 5 := by
  rw [centered_loss x 5 2 8 (by grind)]
  unfold loss squaredError
  grind

/-!
## 2. Pooling validation errors

For a fixed fitted model, a batch can be summarized by its sample
count and mean loss, assuming the batch is nonempty. The corresponding
total loss is count times mean. The pooled mean divides the sum of
these totals by the sum of the sample counts.
-/
def pooledMean (countA countB meanA meanB : Rat) : Rat :=
  (countA * meanA + countB * meanB) / (countA + countB)

/-!
**C5.2.1. Order independence.** Exchanging the batches preserves the
sum of losses and the total sample count by commutativity of addition.
This is a property of the aggregation rule for already computed losses.
-/
theorem pooledMean_swap (a b x y : Rat) :
    pooledMean a b x y = pooledMean b a y x := by
  unfold pooledMean
  rw [Rat.add_comm a b, Rat.add_comm (a * x) (b * y)]

/-!
**Exercise C5.2.E1.** A batch of one observation has loss two.
A second batch of three observations has mean loss zero. Compute the
pooled loss. Solution. Add the losses and divide by four, giving 1/2.
The unweighted mean of the two batch means would give one.
-/
theorem unequal_batches :
    pooledMean 1 3 2 0 = (1 : Rat) / 2 := by
  unfold pooledMean
  grind

end MathBooks.DataAnalysis
