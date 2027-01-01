module

public import Mathlib.Topology.UniformSpace.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathBooks.ConvexOptimization

noncomputable section

/-!
# Optimization · Models, Algorithms, and Certificates

December 2026 · AItoBit Mathematics Series · Undergraduate

Optimization asks whether a candidate is feasible, how to find a better
one, and when its quality can be certified. This course develops these
questions through scalar and low-dimensional models. Exact inequalities
give certificates that can be checked independently of the algorithm
that produced them.

Prerequisites are inequalities, linear algebra, and elementary
differentiation. The first five chapters treat convexity and certificates.
Chapters 6–10 analyze algorithmic steps, and the final chapters examine
noise and nonconvexity. Every exercise has a written solution and a
Lean verification. The formal scope is the models specified in each chapter.
-/

/-!
## 1. Convex sets and separation

A set is convex if the segment joining any two of its points lies inside
the set. An affine inequality defines a half-space, one side of the
boundary at which equality holds. In one dimension its use as a
separating certificate is transparent: find an inequality satisfied by
the target set but violated by the proposed point.

**Preservation under mixing.** If ax ≤ b and ay ≤ b, multiply these
inequalities by t and 1 − t respectively with 0 ≤ t ≤ 1 and add.
The right-hand sides sum to b, while the left becomes the affine
functional applied to the combined point.
-/
theorem affine_halfspace_mix (a b x y t : ℝ) (hx : a*x ≤ b) (hy : a*y ≤ b)
    (lo : 0 ≤ t) (hi : t ≤ 1) : a*(t*x+(1-t)*y) ≤ b := by
  have p := mul_le_mul_of_nonneg_left hx lo
  have q := mul_le_mul_of_nonneg_left hy (show 0 ≤ 1-t by linarith)
  nlinarith only [p, q]

/-!
**Exercise 1A.** Show that intersecting two half-spaces preserves the
segment property. Solution. Apply the previous result to the two
inequalities independently.
-/
theorem two_halfspaces (a b c d x y t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1)
    (hx : a*x ≤ b ∧ c*x ≤ d) (hy : a*y ≤ b ∧ c*y ≤ d) :
    a*(t*x+(1-t)*y) ≤ b ∧ c*(t*x+(1-t)*y) ≤ d :=
  ⟨affine_halfspace_mix a b x y t hx.1 hy.1 lo hi,
   affine_halfspace_mix c d x y t hx.2 hy.2 lo hi⟩

/-!
**Exercise 1B.** Certify that any point strictly above u lies outside
the closed interval from l to u. Solution. Use the upper half-space,
which every feasible point satisfies. For the proposed point this
inequality is contradicted by x > u.
-/
theorem outside_closed_interval (l u x : ℝ) (above : u < x) :
    ¬ (l ≤ x ∧ x ≤ u) := fun h => (not_le_of_gt above) h.2

/-!
## 2. Convex functions and the square

A convex function evaluated at a mixture of two points is bounded
above by the same mixture of its endpoint values. The difference
between these quantities is the convexity gap. For the square,
this gap is an exact product with factors t, 1 − t, and (x − y)².
It is positive when the points are distinct and the mixture is interior.
-/
theorem square_gap (t x y : ℚ) :
    t * (x * x) + (1 - t) * (y * y) -
        (t * x + (1 - t) * y) * (t * x + (1 - t) * y) =
      t * (1 - t) * ((x - y) * (x - y)) := by ring

/-!
**Exercise 2A.** Derive convexity on rational arguments.
Solution. Rewrite the gap and use nonnegativity of the product.
A nonnegative difference is equivalent to the desired comparison.
-/
theorem square_convex (t x y : ℚ) (lower : 0 ≤ t) (upper : t ≤ 1) :
    (t * x + (1 - t) * y) * (t * x + (1 - t) * y) ≤
      t * (x * x) + (1 - t) * (y * y) := by
  have square : 0 ≤ (x-y)*(x-y) := by nlinarith [sq_nonneg (x-y)]
  have h := mul_nonneg (mul_nonneg lower (sub_nonneg.mpr upper)) square
  rw [← square_gap] at h
  exact sub_nonneg.mp h

/-!
**Exercise 2B.** Evaluate the gap at the left endpoint t = 0.
Solution. The weighted point is y and the weighted sum is y².
Equivalently, set t to zero in the factored identity.
-/
theorem square_gap_endpoint (x y : ℚ) :
    0 * (x * x) + (1 - 0) * (y * y) -
        (0 * x + (1 - 0) * y) * (0 * x + (1 - 0) * y) = 0 := by ring

/-!
## 3. Optimality and supporting slopes

A number g supports f at x₀ if the affine line f(x₀)+g(x−x₀)
lies below f(x) everywhere in the domain. For a differentiable convex
function the derivative supplies a supporting slope. If the slope is
zero, the supporting line is horizontal and proves that x₀ is a global
minimizer. At a constrained boundary a nonzero slope can suffice,
provided it has the right sign for all feasible displacements.
-/
theorem support_certifies_minimum {f : ℝ → ℝ} (candidate g x : ℝ)
    (support : f candidate + g*(x-candidate) ≤ f x)
    (direction : 0 ≤ g*(x-candidate)) : f candidate ≤ f x := by linarith

/-!
**Exercise 3A.** Exhibit a supporting slope for f(x) = x² at a.
Solution. Expand x² − a² − 2a(x−a). The result (x−a)²
is nonnegative, so 2a is a supporting slope.
-/
theorem square_support (a x : ℝ) : a^2 + 2*a*(x-a) ≤ x^2 := by
  nlinarith [sq_nonneg (x-a)]

/-!
**Exercise 3B.** Minimize x² on x ≥ a when a ≥ 0. Solution. At
a, the supporting slope 2a and every feasible displacement
are nonnegative. Apply the supporting-slope certificate.
-/
theorem constrained_square (a x : ℝ) (ha : 0 ≤ a) (hx : a ≤ x) : a^2 ≤ x^2 := by
  exact support_certifies_minimum (f := fun z => z^2) a (2*a) x (square_support a x)
    (mul_nonneg (by positivity) (sub_nonneg.mpr hx))

/-!
## 4. Lagrange duality and complementary slackness

For a minimization problem with constraint g(x) ≤ 0, the Lagrangian is
f(x) + λg(x). A nonnegative λ makes this value no greater than f(x)
at any feasible point. Therefore any lower bound on the Lagrangian
over the full search domain is a valid lower bound on feasible
objectives. A matching lower bound and feasible value certify optimality.
-/
theorem minimum_from_multiplier {X : Type} (f g : X → ℚ) (candidate : X)
    (multiplier : ℚ) (nonnegative : 0 ≤ multiplier)
    (minimum : ∀ x, f candidate + multiplier * g candidate ≤ f x + multiplier * g x)
    (complementary : multiplier * g candidate = 0) (x : X) (feasible : g x ≤ 0) :
    f candidate ≤ f x := by
  have product := mul_nonpos_of_nonneg_of_nonpos nonnegative feasible
  linarith [minimum x]

/-!
**Exercise 4A.** For the problem of minimizing x when x ≥ 2, give a
multiplier certificate. Solution. Write g(x) = 2 − x and use λ = 1.
The augmented objective is constantly 2 and the constraint is active
at candidate 2.
-/
theorem affine_constraint_example (x : ℚ) (h : 2 - x ≤ 0) : 2 ≤ x := by
  exact minimum_from_multiplier id (fun y => 2-y) 2 1 (by norm_num)
    (fun y => by dsimp [id]; linarith) (by norm_num) x h

/-!
**Exercise 4B.** Suppose a complementary multiplier is positive.
Show that the associated constraint is active. Solution. In
λg(x) = 0 the first factor is nonzero, so the second is zero.
-/
theorem positive_multiplier_activity (lambda value : ℝ) (positive : 0 < lambda)
    (complementary : lambda*value = 0) : value = 0 :=
  (mul_eq_zero.mp complementary).resolve_left (ne_of_gt positive)

/-!
## 5. Linear programming and pivot algebra

A linear program can be certified optimal by combining resource
inequalities so that their left-hand side is the objective. For example,
if x + y ≤ 4 and x ≤ 2, a nonnegative combination gives an upper
bound on 3x + 2y. A feasible point attaining that bound is optimal. A
simplex pivot changes the representation of the active equations
without changing their solution set, so row equivalence matters.
-/
theorem resource_certificate (x y : ℝ) (total : x+y ≤ 4) (single : x ≤ 2) :
    3*x+2*y ≤ 10 := by linarith

/-!
**Exercise 5A.** Produce a feasible point attaining the bound, with
x and y nonnegative. Solution. Take x = 2 and y = 2. Both resource
constraints are tight and the objective is 10.
-/
theorem resource_attainment :
    ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ 4 ∧ x ≤ 2 ∧ 3*x+2*y = 10 := by
  refine ⟨2, 2, ?_⟩
  norm_num

/-!
**Exercise 5B.** Show that scaling a pivot equation by a nonzero
constant preserves its solutions. Solution. One direction substitutes
the equality. The other cancels the nonzero factor.
-/
theorem pivot_scale_equivalence (lhs rhs p : ℝ) (nonzero : p ≠ 0) :
    p*lhs = p*rhs ↔ lhs = rhs := by
  exact ⟨mul_left_cancel₀ nonzero, fun h => congrArg (p * ·) h⟩

/-!
## 6. Gradient descent on a quadratic

On f(x) = a(x−r)²/2 the derivative is a(x−r). A gradient step x − h
times that derivative gives an error multiplier 1 − ha. This exact
formula associates descent with a bound on the absolute multiplier.
The step size controls the trade-off between slow progress and
overshooting.

**One-step error.** Subtract the minimizer r from the step and factor
the common difference x−r.
-/
theorem gradient_error (a h x r : ℝ) :
    (x - h*(a*(x-r))) - r = (1-h*a)*(x-r) := by ring

/-!
**Exercise 6A.** Compute the next squared error. Solution. Square
the one-step factorization. The squared error is multiplied by
(1−ha)².
-/
theorem gradient_squared_error (a h x r : ℝ) :
    ((x - h*(a*(x-r))) - r)^2 = (1-h*a)^2*(x-r)^2 := by
  rw [gradient_error, mul_pow]

/-!
**Exercise 6B.** Find the step length that reaches r in one step
when a ≠ 0. Solution. Use h = 1/a. The multiplier vanishes after
cancelling the curvature.
-/
theorem gradient_reaches_quadratic_minimum (a x r : ℝ) (nonzero : a ≠ 0) :
    x - (1/a)*(a*(x-r)) = r := by
  field_simp
  ring

/-!
## 7. Extrapolated gradients and momentum

An extrapolated gradient method uses a previous iterate as well as
the current one. Given current x, previous y and parameter β, first
form x + β(x−y), then take a gradient step there. On a quadratic
the error becomes a second-order recurrence. Two coefficients now
govern the motion, which is why the gradient's one-step multiplier
alone cannot establish acceleration or stability.
-/
theorem extrapolated_error (a h β x y r : ℝ) :
    let z := x + β*(x-y)
    (z-h*(a*(z-r)))-r = (1-h*a)*((1+β)*(x-r)-β*(y-r)) := by
  dsimp
  ring

/-!
**Exercise 7A.** What update remains when β is zero? Solution.
The look-ahead point is the current point, giving the ordinary
gradient step.
-/
theorem zero_extrapolation (x y : ℝ) : x + 0*(x-y) = x := by simp

/-!
**Exercise 7B.** Suppose the current and previous iterates coincide.
Show that extrapolation has no effect for any β. Solution. The
displacement is zero, so the extrapolated point equals the common point.
-/
theorem equal_iterates_extrapolation (x β : ℝ) : x + β*(x-x) = x := by simp

/-!
## 8. Newton and secant models

Newton's optimization method replaces the objective locally by
a quadratic built from its first and second derivatives. If that model
has positive curvature, solving its first-order equation gives the
quadratic's minimizer. An exact secant slope for a linear derivative
also recovers the curvature, motivating a scalar version of
quasi-Newton updating.
-/
theorem secant_linear_gradient (a b x y : ℝ) (distinct : x ≠ y) :
    ((a*x+b)-(a*y+b))/(x-y) = a := by
  have denom := sub_ne_zero.mpr distinct
  rw [show (a*x+b)-(a*y+b)=a*(x-y) by ring, mul_div_cancel_right₀ _ denom]

/-!
**Exercise 8A.** For quadratic gradient ax+b with a ≠ 0, compute
the Newton update. Solution. Divide that gradient by a and subtract
it from x. The terms in x cancel, leaving −b/a.
-/
theorem newton_affine_gradient (a b x : ℝ) (nonzero : a ≠ 0) :
    x-(a*x+b)/a = -b/a := by
  field_simp
  ring

/-!
**Exercise 8B.** Check that the scalar Newton point has zero gradient.
Solution. Substitute −b/a into ax+b, cancel a, and add b to its
opposite.
-/
theorem newton_affine_stationary (a b : ℝ) (nonzero : a ≠ 0) :
    a*(-b/a)+b = 0 := by
  field_simp
  ring

/-!
## 9. Interior points and perturbed complementarity

In a primal-dual interior method, each inequality uses a positive slack
s and positive multiplier λ. Rather than enforcing their product to be
zero immediately, the path model enforces λs = μ for a positive
parameter μ that is driven toward zero. At fixed μ, larger multipliers
correspond to smaller slacks. The model motivates an interior path.
Global convergence depends on other parts of the algorithm as well.
-/
theorem central_slack (s lambda μ : ℝ) (nonzero : lambda ≠ 0) (central : lambda*s = μ) :
    s = μ/lambda := by
  rw [eq_div_iff nonzero, mul_comm, central]

/-!
**Exercise 9A.** Keep μ fixed and positive. Prove that increasing
a positive multiplier decreases its associated slack. Solution.
Write the slacks as μ/λ and compare the quotients by multiplying
with their positive denominators.
-/
theorem central_slack_decreases (μ a b : ℝ) (mu : 0 ≤ μ) (ha : 0 < a) (ordered : a ≤ b) :
    μ/b ≤ μ/a := by
  have hb := ha.trans_le ordered
  exact (div_le_div_iff₀ hb ha).mpr (mul_le_mul_of_nonneg_left ordered mu)

/-!
**Exercise 9B.** Count the sum of two multiplier-slack products
on the same path. Solution. Each product equals μ, so their sum is 2μ.
-/
theorem two_central_gaps (s t lambda κ μ : ℝ) (first : lambda*s=μ) (second : κ*t=μ) :
    lambda*s+κ*t=2*μ := by rw [first, second]; ring

/-!
## 10. Proximal methods

A proximal step minimizes an objective plus a squared distance from
the current input. For the quadratic penalty a y²/2 and distance
term (y−x)²/(2τ), the objective remains quadratic. Its minimizing
argument is x/(1+aτ), assuming a ≥ 0 and τ > 0. The calculation
gives both a shrinkage interpretation and a direct optimality check.
-/
theorem proximal_quadratic_equation (a τ x : ℝ) (nonzero : 1+a*τ ≠ 0) :
    (1+a*τ)*(x/(1+a*τ))=x := by
  rw [mul_comm, div_mul_cancel₀ _ nonzero]

/-!
**Exercise 10A.** Show the proximal shrinkage does not increase
absolute value. Solution. The denominator is at least one.
Divide by the positive denominator and use that inequality.
-/
theorem proximal_nonexpansive_scalar (a τ x : ℝ) (ha : 0 ≤ a) (hτ : 0 ≤ τ) :
    |x/(1+a*τ)| ≤ |x| := by
  have product := mul_nonneg ha hτ
  have positive : 0 < 1+a*τ := by linarith
  rw [abs_div, abs_of_pos positive, div_le_iff₀ positive]
  nlinarith only [mul_nonneg (abs_nonneg x) product]

/-!
**Exercise 10B.** Check the first-order equation for the stated
proximal point. Solution. Multiply the equation by τ and gather
the terms involving y. This gives (1+aτ)y = x.
-/
theorem proximal_stationary (a τ x : ℝ) (hτ : τ ≠ 0) (h : 1+a*τ ≠ 0) :
    a*(x/(1+a*τ))+(x/(1+a*τ)-x)/τ=0 := by
  field_simp
  ring

/-!
## 11. Stochastic perturbations

An unbiased gradient estimate has correct expectation, even though
one observed gradient can be inaccurate. Model two equally probable
errors by δ and −δ. They cancel in the mean, but their squares add.
This elementary model shows why second-moment estimates appear in
expected descent bounds.
-/
theorem two_point_gradient_mean (g δ : ℝ) : ((g+δ)+(g-δ))/2=g := by ring

/-!
**Exercise 11A.** Compute the mean squared gradient estimate in the
two-point model. Solution. Expand both squares. The mixed terms cancel
and the squared noise δ² survives.
-/
theorem two_point_gradient_second_moment (g δ : ℝ) :
    ((g+δ)^2+(g-δ)^2)/2=g^2+δ^2 := by ring

/-!
**Exercise 11B.** For the objective square and an unbiased step
with error ±hδ, compare the expected objective to the square at the
mean iterate. Solution. Use the second-moment identity with noise hδ.
The difference is exactly (hδ)² and is nonnegative.
-/
theorem noise_raises_square (m h δ : ℝ) :
    m^2 ≤ ((m+h*δ)^2+(m-h*δ)^2)/2 := by
  rw [two_point_gradient_second_moment]
  linarith [sq_nonneg (h*δ)]

/-!
## 12. Nonconvexity and the limits of stationarity

A derivative of zero supplies a candidate for an unconstrained
extremum. It does not distinguish minima, maxima and other stationary
points. Consider f(x) = x⁴ − 2x². Its derivative polynomial
4x³ − 4x vanishes at zero and at ±1. The value at each of the latter
points is one unit lower than at zero. Completing the square also
certifies that the two lower values are global minima.
-/
def doubleWell (x : ℝ) : ℝ := x^4-2*x^2

theorem double_well_gap (x : ℝ) : doubleWell x+1=(x^2-1)^2 := by
  unfold doubleWell
  ring

/-!
**Exercise 12A.** Verify that zero is stationary in the model and
has higher objective value than one. Solution. Substitution gives
zero for the derivative polynomial at zero. The values of the
objective at zero and one are zero and −1.
-/
theorem stationary_counterexample :
    4*(0:ℝ)^3-4*0=0 ∧ doubleWell 1<doubleWell 0 := by
  norm_num [doubleWell]

/-!
**Exercise 12B.** Show that the two values at ±1 are global minima.
Solution. The square identity proves f(x) ≥ −1 for every x.
Substituting either candidate yields −1.
-/
theorem double_well_minima (x : ℝ) : doubleWell (-1)=doubleWell 1 ∧ doubleWell 1≤doubleWell x := by
  constructor
  · norm_num [doubleWell]
  · have identity := double_well_gap x
    have nonnegative := sq_nonneg (x^2-1)
    norm_num [doubleWell]
    linarith

/-!
## References and further study

- Stephen Boyd and Lieven Vandenberghe, *Convex Optimization*. See its
  chapters on convexity, duality and interior-point methods.
- Jorge Nocedal and Stephen J. Wright, *Numerical Optimization*,
  second edition. See line-search, quasi-Newton and constrained methods.

The checked examples establish small-model certificates. General KKT
necessity, complexity of accelerated methods, full interior-point
convergence and general stochastic convergence are further developments.
-/

end
end MathBooks.ConvexOptimization
