import Std

namespace MathBooks.NumericalLinearAlgebraCertificates

/-!
# Numerical Linear Algebra · Residual and factorization certificates

Undergraduate, year three. December 2026 study edition for Lean 4.36.0.
These chapters complement the existing course with exact rational
calculations for two-dimensional systems. A residual measures the
failure to satisfy the equations. Converting its size into a solution
error requires further information about the coefficient matrix.
-/

/-!
## 1. The residual identity

For Ax = b, define the residual of an approximation x̂ to be b − Ax̂.
The solution error is x − x̂. We illustrate their relation for a single
row with coefficients a and c.
-/
def rowValue (a c x y : Rat) : Rat := a * x + c * y

/-!
**C3.1.1. The row applied to the error equals the residual.** Substitute
the value of b obtained from the exact solution and collect the two
terms with coefficient a and the two terms with coefficient c.
-/
theorem row_residual (a c x y approxX approxY b : Rat) (solution : rowValue a c x y = b) :
    rowValue a c (x - approxX) (y - approxY) = b - rowValue a c approxX approxY := by
  rw [← solution]
  unfold rowValue
  grind

/-!
**Exercise C3.1.E1.** For a diagonal row with positive diagonal entry d,
derive a bound on the signed error from an upper residual bound. If
d ≥ lower > 0 and the error is nonnegative, lower times the error is
at most d times the error. Combine that with the residual bound.
-/
theorem diagonal_error_upper (d lower error budget : Rat)
    (diagonal : lower ≤ d) (nonnegative : 0 ≤ error) (residual : d * error ≤ budget) :
    lower * error ≤ budget := by
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right diagonal nonnegative) residual

/-!
## 2. Elimination and exact factorization

A first pivot produces a lower triangular factor and an upper triangular
factor. Use multiplier l in the lower factor and remaining pivot s
in the upper factor. The scalar identities la = c and s + lb = d
are exactly the equalities needed to reconstruct the second row of
the original matrix.
-/

/-!
**C3.2.1. Factorization certificate.** First act by the upper factor,
obtaining (ax + by, sy). Acting by the lower factor gives first
component ax + by and second component l(ax + by) + sy. Distribute l,
substitute la = c, and regroup (s + lb)y as dy.
-/
theorem lu_certificate (a b c d l s x y : Rat)
    (eliminated : l * a = c) (remaining : s + l * b = d) :
    (a * x + b * y, l * (a * x + b * y) + s * y) =
      (rowValue a b x y, rowValue c d x y) := by
  unfold rowValue
  congr 1
  rw [← eliminated, ← remaining]
  grind

/-!
**Exercise C3.2.E1.** Check the second-row calculation for a = 2,
b = 1, l = 3 and s = 4. Solution. The second row is (6, 7).
Multiplying the two factors gives 3(2x + y) + 4y = 6x + 7y
for every x and y.
-/
theorem lu_example (x y : Rat) : 3 * (2 * x + y) + 4 * y = 6 * x + 7 * y := by
  grind

end MathBooks.NumericalLinearAlgebraCertificates
