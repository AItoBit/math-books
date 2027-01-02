import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

noncomputable section
namespace N38

/-!
# Painlevé Equations and Riemann–Hilbert Problems

A study edition on an explicit Painlevé II solution and scalar
jump problems, 2026

The Painlevé equations describe nonlinear second-order differential
equations. Riemann–Hilbert problems ask for functions on regions of
the complex plane whose boundary values obey a prescribed jump.
This study develops one rational solution and a finite-dimensional
model of a jump problem. The general correspondence between the
two subjects requires substantially more analytic machinery.
-/

/-!
# 1. Differential equations as local assertions

At a point x, a proposed solution y with proposed velocity v
satisfies Painlevé II with parameter alpha when y has derivative
v and v has derivative 2y cubed plus xy plus alpha. Specifying
both derivatives makes the assertion meaningful on a punctured
domain. A solution on a domain satisfies it at every point there.

Exercise 1. Write down the equation at a point.
-/
def PIIat (y v : ℝ → ℝ) (α x : ℝ) : Prop :=
  HasDerivAt y (v x) x ∧ HasDerivAt v (2 * (y x)^3 + x * y x + α) x

/-!
# 2. A constant solution

For alpha zero, the identically zero function has zero velocity
and acceleration. Both derivative statements follow from the
constant derivative rule.

Exercise 2. Verify the zero solution.
-/
theorem zero_solution (x : ℝ) : PIIat (fun _ => 0) (fun _ => 0) 0 x := by
  constructor
  · exact hasDerivAt_const x 0
  · simpa using (hasDerivAt_const x (0 : ℝ))

/-!
# 3. A rational candidate

For alpha one consider y(x) = -1/x on the punctured line.
The candidate velocity is 1/x squared. The exclusion of zero
is essential for the following differentiation identities.

Exercise 3. Define the candidate and verify its first derivative.
-/
def candidate (x : ℝ) : ℝ := -(x⁻¹)
def velocity (x : ℝ) : ℝ := (x^2)⁻¹

theorem candidate_deriv (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt candidate (velocity x) x := by
  have hd : DifferentiableAt ℝ candidate x := by
    unfold candidate
    fun_prop
  have he : deriv candidate x = velocity x := by
    change deriv (-(fun y : ℝ => y⁻¹)) x = _
    rw [deriv.neg, deriv_inv]
    simp [velocity]
  rw [← he]
  exact hd.hasDerivAt

/-!
# 4. Differentiating the velocity

The power rule followed by the reciprocal rule gives minus
2 divided by x cubed. Clearing denominators is justified by
the nonzero hypothesis.

Exercise 4. Verify the velocity derivative.
-/
theorem velocity_deriv (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt velocity (-2 / x^3) x := by
  have hp : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by
    simpa using (HasDerivAt.fun_pow (hasDerivAt_id x) 2)
  have h : HasDerivAt (fun y : ℝ => (y^2)⁻¹) (-(2*x) / (x^2)^2) x :=
    HasDerivAt.fun_inv hp (pow_ne_zero 2 hx)
  have he : -( (2 : ℝ) * x) / (x^2)^2 = -2 / x^3 := by
    field_simp [hx]
  rw [← he]
  exact h

/-!
# 5. Checking the nonlinear equation

Substitution gives a cubic term minus 2 over x cubed.
The term xy equals minus one, so it cancels alpha one.
The derivative identities from the previous sections now
establish the local equation.

Exercise 5. Complete the substitution.
-/
theorem candidate_rhs (x : ℝ) (hx : x ≠ 0) :
    2 * (candidate x)^3 + x * candidate x + 1 = -2 / x^3 := by
  unfold candidate
  field_simp [hx] <;> ring

theorem rational_solution (x : ℝ) (hx : x ≠ 0) :
    PIIat candidate velocity 1 x := by
  refine ⟨candidate_deriv x hx, ?_⟩
  rw [candidate_rhs x hx]
  exact velocity_deriv x hx

/-!
# 6. The domain of the solution

The equation is satisfied at every nonzero real point. The
pointwise result can be assembled into a statement on any
set contained in the punctured line.

Exercise 6. Restrict the solution to a chosen domain.
-/
theorem solution_on (D : Set ℝ) (hD : 0 ∉ D) :
    ∀ x ∈ D, PIIat candidate velocity 1 x := by
  intro x hx
  apply rational_solution
  intro he
  subst x
  exact hD hx

/-!
# 7. A first-order formulation

Introducing velocity turns the second-order equation into a
pair of first-order equations. The vector field below records
the derivatives of position and velocity in that order.
This formulation is useful when comparing with numerical ODEs.

Exercise 7. Evaluate the vector field at a point.
-/
def vectorField (α x : ℝ) (u : ℝ × ℝ) : ℝ × ℝ :=
  (u.2, 2 * u.1^3 + x * u.1 + α)

theorem field_position (α x y v : ℝ) :
    (vectorField α x (y,v)).1 = v := rfl

theorem field_velocity (α x y v : ℝ) :
    (vectorField α x (y,v)).2 = 2*y^3 + x*y + α := rfl

theorem candidate_field (x : ℝ) (hx : x ≠ 0) :
    vectorField 1 x (candidate x, velocity x) =
      (velocity x, -2 / x^3) := by
  apply Prod.ext
  · rfl
  · exact candidate_rhs x hx

/-!
# 8. Boundary values and jumps

A scalar jump relation compares two functions on a contour.
For the additive model used here, the inside value minus the
outside value equals the prescribed jump. The relation alone
does not impose holomorphicity or specify a contour.

Exercise 8. Express the jump relation and its basic operations.
-/
def Jump {X : Type*} (inside outside data : X → ℂ) : Prop :=
  ∀ z, inside z - outside z = data z

theorem jump_add {X : Type*} {a b c d f g : X → ℂ}
    (h : Jump a b f) (k : Jump c d g) :
    Jump (fun z => a z + c z) (fun z => b z + d z)
      (fun z => f z + g z) := by
  intro z
  dsimp
  rw [← h z, ← k z]
  ring

theorem jump_scale {X : Type*} (t : ℂ) {a b f : X → ℂ}
    (h : Jump a b f) :
    Jump (fun z => t * a z) (fun z => t * b z)
      (fun z => t * f z) := by
  intro z
  dsimp
  rw [← h z]
  ring

/-!
# 9. Two Laurent modes

For a nonzero complex variable, prescribe the jump az + b/z.
Assign the positive mode to the inside and the negative mode
with opposite sign to the outside. On the unit circle this
gives the algebraic boundary relation. The formula also holds
at every nonzero point.

Exercise 9. Verify the split.
-/
def inside (a : ℂ) (z : ℂ) : ℂ := a*z
def outside (b : ℂ) (z : ℂ) : ℂ := -(b/z)
def jumpData (a b z : ℂ) : ℂ := a*z + b/z

theorem laurent_jump (a b z : ℂ) :
    inside a z - outside b z = jumpData a b z := by
  unfold inside outside jumpData
  ring

/-!
# 10. Normalization and holomorphic pieces

The outside term tends to zero at infinity. Its formula is
holomorphic away from zero, while the inside term is entire.
Here we verify complex differentiability of the formulas at
the points where they are used.

Exercise 10. Verify holomorphicity of both pieces.
-/
theorem inside_holomorphic (a z : ℂ) : DifferentiableAt ℂ (inside a) z := by
  unfold inside
  fun_prop

theorem outside_holomorphic (b z : ℂ) (hz : z ≠ 0) :
    DifferentiableAt ℂ (outside b) z := by
  unfold outside
  fun_prop

/-!
# 11. Uniqueness up to a common term

If two pairs have the same jump, their difference has zero
jump. Algebra alone identifies the common difference. Analytic
uniqueness additionally requires a normalization and a theorem
such as Liouville's theorem.

Exercise 11. Compare two solutions of the same jump relation.
-/
theorem common_difference {X : Type*} {a b c d f : X → ℂ}
    (h : Jump a b f) (k : Jump c d f) (z : X) :
    a z - c z = b z - d z := by
  have h1 := h z
  have h2 := k z
  linear_combination h1 - h2

/-!
# 12. A worked boundary example

With a and b equal to one, the jump at z = 1 is two. At
z = -1 it is minus two. These checks illustrate how the
boundary data depend on the chosen point.

Exercise 12. Evaluate the two boundary values.
-/
theorem jump_at_one : jumpData 1 1 1 = 2 := by
  norm_num [jumpData]

theorem jump_at_neg_one : jumpData 1 1 (-1) = -2 := by
  norm_num [jumpData]

/-!
# 13. Rescaling the jump problem

The additive jump is linear. In particular a pair can be rescaled
without introducing new boundary data. Conversely, if the outside
value is fixed, the jump determines the inside value point by point.

Exercise 13. Recover the inside value from the outside and the jump.

Solution. Add the outside value to both sides of the jump equation.
The same calculation works on any index set.
-/
theorem inside_recovered {X : Type*} {a b f : X → ℂ}
    (h : Jump a b f) (z : X) : a z = f z + b z := by
  have hz := h z
  linear_combination hz

/-!
# 14. Uniqueness with fixed outside values

Two solutions with equal outside values have equal inside values.
This is a pointwise algebraic uniqueness statement.

Exercise 14. Prove uniqueness under the fixed-outside hypothesis.

Solution. Both inside values equal the prescribed jump plus the
common outside value.
-/
theorem inside_unique {X : Type*} {a b c d f : X → ℂ}
    (h : Jump a b f) (k : Jump c d f) (he : b = d) : a = c := by
  funext z
  rw [inside_recovered h z, inside_recovered k z, he]

/-!
# 15. Superposition of scalar jumps

Linear combinations of two solutions solve the corresponding linear
combination of jumps. This property follows from distributivity and
holds independently of any analytic assumptions.

Exercise 15. Combine two jumps with independent coefficients.

Solution. Scale each solution by its coefficient and add the two
resulting jump relations.
-/
theorem jump_linear {X : Type*} {a b c d f g : X → ℂ}
    (h : Jump a b f) (k : Jump c d g) (u v : ℂ) :
    Jump (fun z => u*a z + v*c z) (fun z => u*b z + v*d z)
      (fun z => u*f z + v*g z) := by
  exact jump_add (jump_scale u h) (jump_scale v k)

/-!
# 16. Symmetry of the Painlevé II vector field

Changing the signs of position, velocity and parameter changes the
sign of the vector field. This symmetry relates the equations with
parameters alpha and minus alpha.

Exercise 16. Verify the symmetry in coordinates.

Solution. Expand the two coordinates. The cubic term is odd and the
linear term changes sign with the position.
-/
theorem field_neg (α x y v : ℝ) :
    vectorField (-α) x (-y,-v) =
      (-(vectorField α x (y,v)).1, -(vectorField α x (y,v)).2) := by
  apply Prod.ext
  · rfl
  · dsimp [vectorField]
    ring

/-!
# 17. Further problems

The rational solution establishes one special parameter value.
General solutions require initial-value theory and singularity
analysis. For a Riemann–Hilbert problem one must specify the
contour, domains of holomorphy, boundary regularity and
normalization. A matrix jump introduces noncommutativity.
The isomonodromy connection and asymptotic analysis remain
open sections of this study edition.

Exercise 17. Check the zero-data case.
-/
theorem zero_jump (z : ℂ) : jumpData 0 0 z = 0 := by
  simp [jumpData]

/-!
# 18. Reflection of the acceleration

Negating position and parameter negates the polynomial defining
the acceleration. This algebraic identity is the acceleration
component of the vector-field symmetry.

Exercise 18. Expand the reflected acceleration.

Solution. The cubic is odd, and both remaining terms change sign.
-/
theorem acceleration_reflection (α x y : ℝ) :
    2 * (-y)^3 + x * (-y) + (-α) = -(2 * y^3 + x*y + α) := by
  ring

/-!
# 19. Reflection of the rational candidate

For the parameter minus one, the positive reciprocal is the
reflected rational candidate. Its acceleration satisfies the
polynomial equation away from zero.

Exercise 19. Verify the reflected right-hand side.

Solution. Apply the acceleration reflection identity to the
candidate and substitute its previously computed acceleration.
-/
theorem reflected_candidate_rhs (x : ℝ) (hx : x ≠ 0) :
    2 * (-(candidate x))^3 + x * (-(candidate x)) + (-1) = 2 / x^3 := by
  rw [acceleration_reflection, candidate_rhs x hx]
  ring

/-!
# 20. Reflection of Painlevé II solutions

Negating both position and velocity changes the sign of the
parameter. The cubic term is odd in the position, and the
derivative of a negative function is the negative derivative.
This gives a solution at parameter minus one from the rational
solution at parameter one.

Exercise 20. Prove the reflection law at a point.

Solution. The derivative of the negated position equals the
negated velocity. Negating the second derivative identity negates
its entire right side. Section 18 identifies the result with the
acceleration for the reflected position and parameter. Together
these are precisely the two derivative conditions at x.
-/
theorem reflect_solution (y v : ℝ → ℝ) (α x : ℝ)
    (h : PIIat y v α x) :
    PIIat (fun t => -y t) (fun t => -v t) (-α) x := by
  obtain ⟨hy, hv⟩ := h
  constructor
  · exact hy.neg
  · convert hv.neg using 1 <;> ring

/-!
# 21. Reflected rational solution

Reflection applies at every nonzero point of the rational
solution. The excluded point remains excluded after reflection.

Exercise 21. Construct the parameter minus one solution.

Solution. At any nonzero x the original position is −1/x and
the velocity is 1/x². The preceding theorem sends these to 1/x
and −1/x². It changes the parameter from 1 to −1 and leaves the
excluded point unchanged. In particular this verifies both
derivatives, beyond the polynomial identity of Section 19.
-/
theorem reflected_rational (x : ℝ) (hx : x ≠ 0) :
    PIIat (fun t => -candidate t) (fun t => -velocity t) (-1) x := by
  exact reflect_solution candidate velocity 1 x (rational_solution x hx)

/-!
# 22. Subtracting jump data

The difference of two additive jump relations gives the
difference of their prescribed data. This operation is useful
when comparing a proposed solution to a known one.

Exercise 22. Prove linearity under subtraction.

Solution. At each boundary point subtract the two jump
equations. Regroup the inside terms and the outside terms. When
the data agree, the new jump vanishes, so both differences have
the same boundary value. This alone gives no interior continuation.
-/
theorem jump_sub {X : Type*} {a b c d f g : X → ℂ}
    (h : Jump a b f) (k : Jump c d g) :
    Jump (fun z => a z - c z) (fun z => b z - d z)
      (fun z => f z - g z) := by
  intro z
  dsimp
  have h1 := h z
  have h2 := k z
  linear_combination h1 - h2

/-!
# 23. Reflection is an involution

Applying the Painlevé II reflection twice returns the original
solution and parameter. This packages the sign symmetry into an
involution and provides a consistency check for the reflected
rational solution.

Exercise 23. Reflect a pointwise solution twice.

Solution. Apply the reflection theorem once to change the parameter
from α to −α, then apply it again to change −α back to α. Simplify
the two nested negations in the functions and in the parameter.
-/
theorem reflect_solution_twice (y v : ℝ → ℝ) (α x : ℝ)
    (h : PIIat y v α x) :
    PIIat (fun t => -(-y t)) (fun t => -(-v t)) α x := by
  have h' := reflect_solution y v α x h
  have h'' := reflect_solution (fun t => -y t) (fun t => -v t) (-α) x h'
  simpa only [neg_neg] using h''


end N38
