module

public import Mathlib.Topology.UniformSpace.Real
public import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathBooks.NumericalLinearAlgebraCertificates

noncomputable section

/-!
# Numerical Linear Algebra · Computation and Error Certificates

December 2026 · AItoBit Mathematics Series · Undergraduate

How much can we trust the output of a matrix calculation? We answer by
checking one link at a time: an error bound, a factorization identity, a
norm decrease, or an invariant of an iteration. Small real vector spaces
make the bookkeeping explicit while leaving the underlying arguments
visible. The written calculations and solved exercises are accompanied by
Lean statements checked in the repository's pinned toolchain.

**Prerequisites.** Linear systems, inner products, orthogonality, and
elementary calculus. Chapters 1–5 develop the language for Chapters 6–8.
Read Chapters 9–13 in order for stationary methods and Krylov subspaces.
For the difference between mathematical error and rounding error, first
read the rounding chapter of Numerical Analysis.

Write a vector in two dimensions as a pair. The dot product is the sum
of the component products. Squared Euclidean length is the dot product
of a vector with itself, which lets us compare lengths without square
roots. For square matrices, a multiplication will act on column vectors
on the left. The later Krylov examples explicitly specify whether they
model one step or an entire recurrence.
-/

abbrev Vec := ℝ × ℝ

def dot (u v : Vec) : ℝ := u.1 * v.1 + u.2 * v.2

def lengthSq (u : Vec) : ℝ := dot u u

def minus (u v : Vec) : Vec := (u.1 - v.1, u.2 - v.2)

def scale (a : ℝ) (u : Vec) : Vec := (a * u.1, a * u.2)

def plus (u v : Vec) : Vec := (u.1 + v.1, u.2 + v.2)

/-!
## 1. Norms and conditioning

For a fixed matrix, conditioning describes how a change in the data
can affect the exact solution. An operator bound limits the error at the
output for every input error, whereas a single observed error tells us
about only one direction. For a two-dimensional row, the maximum absolute
entry of the input is a convenient scale. Multiply that scale by the
sum of the absolute row entries to obtain a bound.

**Row estimate.** Apply the triangle inequality to ax + by, replace each
product's absolute value by the product of absolute values, and bound
both input terms by the common scale R.
-/
theorem row_max_bound (a b x y R : ℝ) (hx : |x| ≤ R) (hy : |y| ≤ R) :
    |a * x + b * y| ≤ (|a| + |b|) * R := by
  calc
    |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
    _ = |a| * |x| + |b| * |y| := by rw [abs_mul, abs_mul]
    _ ≤ |a| * R + |b| * R := add_le_add
      (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
    _ = (|a| + |b|) * R := by ring

/-!
**Exercise 1A.** Compute the exact norm identity for scaling a vector.
Solution. Both terms in the dot product acquire the same factor a².
Factor it out. Zero and negative scale factors are allowed.
-/
theorem squared_scale (a : ℝ) (u : Vec) : lengthSq (scale a u) = a ^ 2 * lengthSq u := by
  simp only [lengthSq, scale, dot]
  ring

/-!
**Exercise 1B.** The equation d x = b has d positive. Prove that the
squared error of an approximate solution u is the squared residual
divided by d². Solution. The residual is d(x − u). Square and cancel
the nonzero d². Thus the same residual can certify different error sizes
for different operators.
-/
theorem diagonal_condition (d x u b : ℝ) (nonzero : d ≠ 0) (equation : d * x = b) :
    (x - u) ^ 2 = (b - d * u) ^ 2 / d ^ 2 := by
  rw [← equation, ← mul_sub, mul_pow]
  field_simp

/-!
## 2. Residuals and backward stability

For the equation Ax = b, the residual of u is b − Au. Add the negative
residual to b and u becomes the exact solution of the modified equation.
This is a backward-error statement about perturbing the right-hand side.
A forward-error statement requires information about the inverse action
of A. A stability analysis connects these two statements through
conditioning.

The following result works for any exact linear row represented by a
pair of coefficients. Its residual identity is independent of the way
the trial approximation was computed.
-/
def rowValue (a c x y : ℝ) : ℝ := a * x + c * y

theorem row_residual (a c x y approxX approxY b : ℝ) (solution : rowValue a c x y = b) :
    rowValue a c (x - approxX) (y - approxY) = b - rowValue a c approxX approxY := by
  rw [← solution]
  unfold rowValue
  ring

/-!
**Exercise 2A.** Identify the perturbation to b making u an exact
solution of a row equation. Solution. Subtract the residual from b,
leaving the computed row value by cancellation.
-/
theorem change_rhs (a c u v b : ℝ) :
    b - (b - rowValue a c u v) = rowValue a c u v := by
  ring

/-!
**Exercise 2B.** Show that an arbitrarily small positive diagonal
coefficient allows a unit forward error to produce an equally small
residual. Solution. Let the exact solution be 1 and take the trial
value 0. The right-hand side equals the small diagonal coefficient.
-/
theorem small_backward_unit_forward (d : ℝ) (nonnegative : 0 ≤ d) :
    |d * (1 : ℝ) - d * 0| = d ∧ |(1 : ℝ) - 0| = 1 := by
  simp [abs_of_nonneg nonnegative]

/-!
## 3. LU, pivoting, and positive definite factors

An LU factorization represents a system through two triangular factors.
In two dimensions one elimination multiplier l and one second pivot s
suffice. If la = c and s + lb = d, multiplication of the factors recovers
the two original rows. A zero first pivot can prevent this formula from
being instantiated even when the matrix is invertible. A row permutation
can provide a usable pivot.

**LU certificate.** Apply the upper triangular factor, then the lower.
The first component is already the first row. Expanding the second
component gives la times x and (s + lb) times y. Substitute the two
factorization relations.
-/
theorem lu_certificate (a b c d l s x y : ℝ)
    (eliminated : l * a = c) (remaining : s + l * b = d) :
    (a * x + b * y, l * (a * x + b * y) + s * y) =
      (rowValue a b x y, rowValue c d x y) := by
  unfold rowValue
  congr 1
  rw [← eliminated, ← remaining]
  ring

/-!
**Exercise 3A.** In elimination with row one equal to (2,1) and first
entry 6 in row two, find the multiplier and the second entry left after
elimination when the original second entry is 7. Solution. Divide by the
pivot to get 3. Subtract three times the second entry of the first row
from 7 to get 4. Multiplication recovers the original row.
-/
theorem lu_example (x y : ℝ) : 3 * (2 * x + y) + 4 * y = 6 * x + 7 * y := by
  ring

/-!
**Exercise 3B.** For a lower triangular factor with entries a, b and c,
compute the determinant of its product with its transpose. Solution.
The product entries are a², ab and b² + c². The b² terms cancel in the
determinant, leaving a²c². For positive a and c the determinant is positive.
-/
theorem cholesky_determinant (a b c : ℝ) :
    a ^ 2 * (b ^ 2 + c ^ 2) - (a * b) ^ 2 = (a * c) ^ 2 := by
  ring

/-!
## 4. QR factorization and least squares

An orthogonal change of coordinates preserves length. QR writes the
design matrix as an orthogonal factor followed by a triangular factor.
For a one-column least-squares problem, the geometric mechanism is
orthogonal projection. Given a unit direction q, the scalar coefficient
with the smallest residual length is the dot product of q with the data.

**Projection error.** If the residual at a coefficient t is orthogonal
to the column, changing t by α changes the squared error by α² times
the column's squared length. Expand the two sums of squares and cancel
the mixed term by orthogonality.
-/
theorem projected_residual (u q : Vec) (α : ℝ) (orthogonal : dot u q = 0) :
    lengthSq (minus u (scale α q)) = lengthSq u + α ^ 2 * lengthSq q := by
  simp only [lengthSq, minus, scale, dot] at *
  linear_combination -2 * α * orthogonal

/-!
**Exercise 4A.** Find the coefficient of a vector x along a unit
direction q. Solution. Subtract dot(x,q)q and take its dot product
with q. The second term is dot(x,q) because the squared length of q
is one, making the result zero.
-/
theorem unit_projection_orthogonal (x q : Vec) (unit : lengthSq q = 1) :
    dot (minus x (scale (dot x q) q)) q = 0 := by
  simp only [lengthSq, dot, minus, scale] at *
  linear_combination -(x.1 * q.1 + x.2 * q.2) * unit

/-!
**Exercise 4B.** Show that increasing or decreasing the trial
coefficient cannot improve a perpendicular residual. Solution.
The squared-length increase is a product of nonnegative quantities,
by the projection identity.
-/
theorem perpendicular_is_best (u q : Vec) (α : ℝ) (orthogonal : dot u q = 0) :
    lengthSq u ≤ lengthSq (minus u (scale α q)) := by
  rw [projected_residual u q α orthogonal]
  have positive : 0 ≤ lengthSq q := by
    unfold lengthSq dot
    nlinarith [sq_nonneg q.1, sq_nonneg q.2]
  linarith [mul_nonneg (sq_nonneg α) positive]

/-!
## 5. Singular directions and gain

A singular value gives the stretching factor in an orthogonal input
direction. A diagonal map already displays its singular directions.
For a diagonal map with nonnegative factors s and t, with t ≤ s,
every vector is stretched by at most s. The first coordinate vector
attains that bound, so the estimate is sharp. Treating a general matrix
requires an orthonormal choice of such input and output directions.

**Maximum gain in a diagonal model.** Expand the squared output length.
Replace t² by the larger s² in its contribution. The resulting squared
length is s² times the original length.
-/
def diagonal (s t : ℝ) (u : Vec) : Vec := (s * u.1, t * u.2)

theorem diagonal_gain (s t : ℝ) (u : Vec) (small : 0 ≤ t) (ordered : t ≤ s) :
    lengthSq (diagonal s t u) ≤ s ^ 2 * lengthSq u := by
  have squares : t ^ 2 ≤ s ^ 2 := by nlinarith
  have component := mul_le_mul_of_nonneg_right squares (sq_nonneg u.2)
  simp only [lengthSq, diagonal, dot]
  nlinarith only [component]

/-!
**Exercise 5A.** Show that the upper bound is attained by the first
coordinate direction. Solution. Its output is (s,0), of squared length s².
-/
theorem diagonal_gain_attained (s t : ℝ) : lengthSq (diagonal s t (1, 0)) = s ^ 2 := by
  simp [lengthSq, diagonal, dot, pow_two]

/-!
**Exercise 5B.** Replace the smaller singular factor t by zero.
Compute the squared output error for an arbitrary vector u.
Solution. The first component cancels exactly. The second becomes t times
the second input component, so the squared norm equals t² times that
component squared.
-/
theorem diagonal_rank_one_error (s t : ℝ) (u : Vec) :
    lengthSq (minus (diagonal s t u) (diagonal s 0 u)) = t ^ 2 * u.2 ^ 2 := by
  simp only [lengthSq, diagonal, dot, minus]
  ring

/-!
## 6. Eigenvalue perturbations

An approximate eigenpair (u, θ) has residual Au − θu. In a diagonal
model, its components are (s − θ)u₁ and (t − θ)u₂. If one input
component has substantial magnitude, its residual bounds the distance
between θ and the corresponding diagonal entry. This directly shows
how a residual can constrain a spectral approximation.

**Component certificate.** If the first component has magnitude at
least m > 0, the distance from θ to s is at most the first residual
component divided by m. Write its magnitude as the product of two
magnitudes and use the lower bound on the component.
-/
theorem eigenvalue_component_bound (s θ u m : ℝ) (positive : 0 < m)
    (nontrivial : m ≤ |u|) : |s - θ| ≤ |s * u - θ * u| / m := by
  rw [le_div_iff₀ positive, ← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left nontrivial (abs_nonneg _)

/-!
**Exercise 6A.** Shift both diagonal entries by a scalar σ. What
happens to the residual when θ is shifted by the same amount?
Solution. Expand. The two terms involving σ cancel, preserving the
residual in each component.
-/
theorem shift_residual (s θ shift u : ℝ) :
    (s - shift) * u - (θ - shift) * u = s * u - θ * u := by
  ring

/-!
**Exercise 6B.** Show that an exact eigenvector with both components
nonzero can occur for a diagonal matrix only if its two entries agree.
Solution. Both residual components vanish. Divide each zero product
by the corresponding nonzero component to identify both entries with θ.
-/
theorem two_nonzero_eigen_components (s t θ x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0)
    (first : s * x = θ * x) (second : t * y = θ * y) : s = t := by
  exact (mul_right_cancel₀ hx first).trans (mul_right_cancel₀ hy second).symm

/-!
## 7. QR iteration as similarity

One QR step factors A as QR and replaces it by RQ. If Q is invertible,
the two matrices are similar. The transformed coordinates of an
eigenvector carry the same eigenvalue. In this chapter we isolate the
algebraic invariants of a step, which remain meaningful even when the
algorithm's convergence has to be proved by other means.

**Eigenvector transfer.** In a module, let Q and R be linear maps.
If Q(Rv) = θv, apply R to both sides. Linearity gives
R(Q(Rv)) = θRv. For a meaningful eigenvector after transfer,
Rv must be nonzero. The equality itself holds without that condition.
-/
theorem qr_eigen_transfer {V : Type} [AddCommGroup V] [Module ℝ V]
    (Q R : V →ₗ[ℝ] V) (v : V) (θ : ℝ) (eigen : Q (R v) = θ • v) :
    R (Q (R v)) = θ • R v := by
  rw [eigen, map_smul]

/-!
**Exercise 7A.** For scalar entries of two two-by-two matrices, compute
the trace of QR and RQ. Solution. Write each trace as the sum of the
two diagonal dot products. The four products agree after commuting
the scalar factors and regrouping.
-/
theorem trace_qr_rq (a b c d e f g h : ℝ) :
    (a * e + b * g) + (c * f + d * h) =
    (e * a + f * c) + (g * b + h * d) := by
  ring

/-!
**Exercise 7B.** For a factorization with R equal to a scalar multiple of
the identity, what changes under reversal? Solution. Each of the four
entries is multiplied by the same scalar in either order. The matrices
before and after the step therefore coincide.
-/
theorem scalar_factor_reversal (s a b c d : ℝ) :
    (a * s, b * s, c * s, d * s) = (s * a, s * b, s * c, s * d) := by
  simp [mul_comm]

/-!
## 8. Sparse matrices and elimination fill

A sparse matrix stores a small subset of possible entries. Elimination
can create a new entry at a location that was initially zero. This
phenomenon, called fill, depends on both sparsity and ordering.
For a first pivot p, eliminating a first-column entry c changes a
remaining entry d to d − (c/p)b. Even if d is zero, a nonzero pair of
off-diagonal links through the pivot contributes a new term.

**Fill certificate.** If b, c and the pivot are all nonzero, the
contribution at a previously zero entry cannot vanish in exact
arithmetic. Each factor in the product is nonzero.
-/
theorem fill_at_zero (p b c : ℝ) (hp : p ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    0 - (c / p) * b ≠ 0 := by
  simpa only [zero_sub, neg_ne_zero] using mul_ne_zero (div_ne_zero hc hp) hb

/-!
**Exercise 8A.** Eliminate a pivot of value 2 from the zero entry
whose neighboring coefficients are 3 and 4. Solution. Subtract
(3/2)4 from zero. The new entry is −6.
-/
theorem concrete_fill : (0 : ℝ) - (3 / 2) * 4 = -6 := by norm_num

/-!
**Exercise 8B.** Check that eliminating through a structurally zero
connection leaves the selected entry unchanged. Solution. If b is zero,
the candidate correction is zero for every multiplier.
-/
theorem structural_zero_preserved (m d : ℝ) : d - m * 0 = d := by simp

/-!
## 9. Stationary iteration

A stationary update reuses the same transformation at every step.
On a diagonal linear system, Richardson's update adds ω times the
residual to the current iterate. Comparing to the fixed point identifies
the scalar multiplier 1 − ωd on each error component. This relation
guides the choice of damping ω and shows why a parameter that works for
one range of diagonal values can fail for another.

**Error multiplier.** Subtract the exact solution r from the trial
value plus the residual correction ω(dr − dx). Factoring gives the stated
multiplier on x − r.
-/
theorem richardson_error (x r d ω : ℝ) :
    (x + ω * (d * r - d * x)) - r = (1 - ω * d) * (x - r) := by ring

/-!
**Exercise 9A.** For a positive scalar entry d, choose a parameter that
makes the next error exactly zero. Solution. Use the reciprocal of d
as the step weight and cancel. The exercise only needs d ≠ 0.
-/
theorem richardson_diagonal_exact (x r d : ℝ) (hd : d ≠ 0) :
    x + (1 / d) * (d * r - d * x) = r := by
  field_simp
  ring

/-!
**Exercise 9B.** Determine when the scalar error multiplier has
magnitude at most one. Solution. Rewrite the absolute value constraint
as two inequalities. Moving the common constant to the other side
gives 0 ≤ ωd ≤ 2.
-/
theorem richardson_real_stability (z : ℝ) : |1 - z| ≤ 1 ↔ 0 ≤ z ∧ z ≤ 2 := by
  rw [abs_le]
  constructor <;> intro h <;> exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩

/-!
## 10. Arnoldi and Lanczos orthogonalization

Krylov methods use vectors obtained by successive matrix applications.
Arnoldi subtracts the components along the basis vectors already
constructed. In one orthogonalization step, subtracting a projection
takes a trial vector perpendicular to one unit direction. If a direction
has already been eliminated, subtracting a vector perpendicular to it
does not reintroduce that component in exact arithmetic.

For a symmetric operator, adjacent inner products can be moved through
the operator. Combined with orthogonality, this is the mechanism that
reduces the Arnoldi projection to the more economical Lanczos recurrence.
The exercises below establish the projection identities used in both.
-/
theorem removed_component (q w : Vec) (unit : lengthSq q = 1) :
    dot (minus w (scale (dot w q) q)) q = 0 :=
  unit_projection_orthogonal w q unit

/-!
**Exercise 10A.** If q is perpendicular to p, subtracting a multiple
of q from w preserves the component along p. Solution. Expand the dot
product as dot(w,p) − α dot(q,p). The second term is zero.
-/
theorem preserve_other_orthogonal_component (w p q : Vec) (α : ℝ) (h : dot q p = 0) :
    dot (minus w (scale α q)) p = dot w p := by
  simp only [dot, minus, scale] at *
  linear_combination -α * h

/-!
**Exercise 10B.** Diagonal multiplication is symmetric with respect to
the dot product. Solution. Move the diagonal factors from one vector
to the other by commutativity of scalar multiplication.
-/
theorem diagonal_adjoint (s t : ℝ) (u v : Vec) :
    dot (diagonal s t u) v = dot u (diagonal s t v) := by
  simp only [dot, diagonal]
  ring

/-!
## 11. GMRES and residual minimization

In GMRES, trial solutions are the initial guess plus a vector from
a chosen Krylov space. The residual is the initial residual minus
the matrix image of that correction. The coefficients are chosen to
minimize its Euclidean length. In the first step, the correction is a
scalar times the starting search direction. This reduces the problem to
minimizing the distance from a vector to a line.

If w is the image of the search direction and w ≠ 0, the minimizing
coefficient is dot(r,w)/dot(w,w). The residual at this coefficient is
perpendicular to w. Consequently every other choice increases the
squared residual by a nonnegative amount.
-/
theorem gmres_line_orthogonal (r w : Vec) (nonzero : lengthSq w ≠ 0) :
    dot (minus r (scale (dot r w / lengthSq w) w)) w = 0 := by
  have identity (α : ℝ) :
      dot (minus r (scale α w)) w = dot r w - α * lengthSq w := by
    simp only [dot, minus, scale, lengthSq]
    ring
  rw [identity, div_mul_cancel₀ _ nonzero, sub_self]

/-!
**Exercise 11A.** What happens when the residual is already perpendicular
to the direction's image? Solution. The numerator is zero. If the image
has positive squared length, the computed coefficient is zero,
so this search direction changes nothing.
-/
theorem gmres_stationary_coefficient (r w : Vec) (perpendicular : dot r w = 0) :
    dot r w / lengthSq w = 0 := by rw [perpendicular, zero_div]

/-!
**Exercise 11B.** Prove that the residual at the first optimal
coefficient cannot increase if its only competitor is the zero update.
Solution. The optimal residual is perpendicular to w. The residual
before the step differs from it by a scalar multiple of w.
Use the projection estimate from Chapter 4.
-/
theorem gmres_first_no_increase (r w : Vec) (nonzero : lengthSq w ≠ 0) :
    lengthSq (minus r (scale (dot r w / lengthSq w) w)) ≤ lengthSq r := by
  let α := dot r w / lengthSq w
  have compare := perpendicular_is_best (minus r (scale α w)) w (-α)
    (gmres_line_orthogonal r w nonzero)
  have cancels : minus (minus r (scale α w)) (scale (-α) w) = r := by
    apply Prod.ext <;> simp only [minus, scale] <;> ring
  exact compare.trans_eq (congrArg lengthSq cancels)

/-!
## 12. Conjugate gradients and energy decrease

For a symmetric positive definite system, the quadratic energy is a
useful measure of progress. Along a search direction, its restriction
is a one-variable quadratic. A positive directional curvature gives
a unique minimizer along that line. Conjugate gradients selects a sequence
of directions that are orthogonal with respect to the matrix's energy
inner product. We verify the exact line minimization step and the
two-direction cancellation that motivates this choice.

**Energy difference.** For a quadratic with positive coefficient a,
the coefficient-dependent energy after subtracting its value at its
minimum is a times a squared distance. Expanding proves the identity.
-/
theorem line_energy_gap (a b t : ℝ) (nonzero : a ≠ 0) :
    (a * t ^ 2 - 2 * b * t) + b ^ 2 / a =
      a * (t - b / a) ^ 2 := by
  field_simp
  ring

/-!
**Exercise 12A.** Show that the energy difference is nonnegative when a
is positive. Solution. Use the identity and the nonnegativity of the
square. Multiplying by a positive coefficient preserves the inequality.
-/
theorem exact_line_minimum (a b t : ℝ) (positive : 0 < a) :
    0 ≤ (a * t ^ 2 - 2 * b * t) + b ^ 2 / a := by
  rw [line_energy_gap a b t (ne_of_gt positive)]
  exact mul_nonneg positive.le (sq_nonneg _)

/-!
**Exercise 12B.** Explain why two energy-orthogonal search directions
do not interact in the quadratic part. Solution. The mixed term is
twice the product of their step lengths and their energy inner product.
When this product of directions is zero, only the two pure squares remain.
-/
theorem conjugate_energy_separates (a c mixed x y : ℝ) (orthogonal : mixed = 0) :
    a * x ^ 2 + 2 * mixed * x * y + c * y ^ 2 = a * x ^ 2 + c * y ^ 2 := by
  simp [orthogonal]

/-!
## 13. Preconditioning

A preconditioner changes the representation of the problem to improve
its numerical behavior. For positive diagonal entries, left multiplication
by their reciprocals makes the coefficient matrix the identity. More
useful preconditioners approximate this action while remaining cheap
to apply. We analyze the exact diagonal example and show that the
transformed residual is the original residual multiplied by the
same preconditioner.

**Residual transformation.** With scalar left scaling c, the new
right-hand side is cb and the new coefficient is cd. The new residual
is cb − cdx = c(b − dx). Thus error and stopping criteria must be
interpreted in light of which residual has been measured.
-/
theorem left_preconditioned_residual (c d x b : ℝ) :
    c * b - (c * d) * x = c * (b - d * x) := by ring

/-!
**Exercise 13A.** For nonzero d, use its reciprocal as a left
preconditioner and simplify the transformed residual.
Solution. Distribute division or cancel d in the scaled coefficient.
The result is b/d − x.
-/
theorem exact_diagonal_precondition (d x b : ℝ) (nonzero : d ≠ 0) :
    (b - d * x) / d = b / d - x := by
  field_simp

/-!
**Exercise 13B.** A positive diagonal scaling c multiplies residual
magnitudes by c. If the scaled magnitude is at most τ, derive a bound
on the original magnitude. Solution. Rewrite the scaled magnitude
as c times the original. Divide by the positive scale factor.
-/
theorem recover_residual_bound (c residual τ : ℝ) (positive : 0 < c)
    (bound : |c * residual| ≤ τ) : |residual| ≤ τ / c := by
  rw [abs_mul, abs_of_pos positive, mul_comm c] at bound
  exact (le_div_iff₀ positive).mpr bound

/-!
## References and further study

- Lloyd N. Trefethen and David Bau III, *Numerical Linear Algebra*.
  See the lectures on QR, SVD, conditioning, and Krylov methods.
- Nicholas J. Higham, *Accuracy and Stability of Numerical Algorithms*,
  second edition. See the analysis of matrix factorizations.
- Yousef Saad, *Iterative Methods for Sparse Linear Systems*, second
  edition. See its coverage of sparse elimination and preconditioning.

The checked models range from exact two-dimensional factorization
certificates to scalar and one-step analyses of iterative methods.
General factorizations, full Krylov convergence, backward stability
theorems, and high-dimensional sparse performance require additional
developments beyond these models.
-/

end
end MathBooks.NumericalLinearAlgebraCertificates
