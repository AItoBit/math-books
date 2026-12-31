import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option doc.verso true
set_option warningAsError true
set_option doc.verso.suggestions false

namespace MathBooks.MultivariableCalculusCompanion


/-!
# Multivariable Calculus
## A proof companion

This short companion studies paths in the plane and the quadratic expressions that arise when differentiating along them. It assumes one-variable differentiation and elementary linear algebra. The scope is a selection of results. Inverse and implicit functions, multiple integration and the integral theorems of vector calculus require further development.

The motivating source is Duc-Tam Nguyen, *Math 3.0, Volume N2: Multivariable Calculus*, version 0.1.93 (2026), licensed CC BY-NC-SA 4.0. This independently written adaptation is distributed under the same license.
-/

/-!
# Squared distance

For a point $`(x,y)`, squared distance from the origin is $`x^2+y^2`. Both summands are nonnegative.

**Proof.** Each square is nonnegative, so their sum is nonnegative. The declaration is `stationary_radius`.

**Exercise.** Compute the squared distance of $`(3,4)`.

**Solution.** The value is $`9+16=25`, and the distance is five.
-/

theorem stationary_radius (x y : ℝ) : 0 ≤ x^2+y^2 :=
  add_nonneg (sq_nonneg x) (sq_nonneg y)

/-!
# The origin

The squared distance vanishes precisely at the origin.

**Proof.** If the sum of two nonnegative squares is zero, each square is zero. A real number with square zero is zero. The formal result is `radius_zero`.

**Exercise.** Can a point with first coordinate one have zero squared distance?

**Solution.** Its squared distance is at least one, so it cannot.
-/

theorem radius_zero {x y : ℝ} (h : x^2+y^2=0) : x=0 ∧ y=0 := by
  have hx : x^2=0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  have hy : y^2=0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  exact ⟨sq_eq_zero_iff.mp hx, sq_eq_zero_iff.mp hy⟩

/-!
# Differentiating a product

For differentiable scalar functions along a path, the derivative of their product is the sum of the two terms obtained by differentiating one factor at a time.

**Proof.** Split the difference quotient by adding and subtracting the cross term. The continuity of each factor supplies its limiting value. The declaration `product_derivative` uses the derivative product rule.

**Exercise.** Differentiate $`t\cdot t^2`.

**Solution.** The product rule gives $`t^2+2t^2=3t^2`.
-/

theorem product_derivative {u v : ℝ → ℝ} {a b t : ℝ}
    (hu : HasDerivAt u a t) (hv : HasDerivAt v b t) :
    HasDerivAt (fun s => u s * v s) (a * v t + u t * b) t :=
  hu.mul hv

/-!
# Differentiating squared distance

Let $`u` and $`v` be differentiable at $`t`, with derivatives $`a` and $`b`. The derivative of $`u^2+v^2` at that point is $`2u(t)a+2v(t)b`.

**Proof.** Apply the power rule to each coordinate and add. The statement `radius_derivative` records the hypotheses on both coordinates.

**Exercise.** If $`u(t)=t` and $`v(t)=2t`, find the derivative of the squared distance at three.

**Solution.** The squared distance is $`5t^2`, so the derivative at three is thirty.
-/

theorem radius_derivative {u v : ℝ → ℝ} {a b t : ℝ}
    (hu : HasDerivAt u a t) (hv : HasDerivAt v b t) :
    HasDerivAt (fun s => u s ^ 2 + v s ^ 2) (2*u t*a + 2*v t*b) t := by
  convert (hu.pow 2).add (hv.pow 2) using 1
  norm_num

/-!
# Straight paths

A straight path from a point with coordinates $`(x,y)` and velocity $`(v,w)` has coordinates $`(x+tv,y+tw)`.

**Proof.** Differentiate each affine coordinate. The derivatives are $`v` and $`w`. Applying the product rule to the coordinates yields the formula in `affine_path_derivative`.

**Exercise.** For $`(x,y)=(1,2)` and $`(v,w)=(3,-1)`, differentiate the product of the coordinates at zero.

**Solution.** The derivative is $`3\cdot2+1\cdot(-1)=5`.
-/

theorem affine_path_derivative (x y v w t : ℝ) :
    HasDerivAt (fun s : ℝ => (x+s*v)*(y+s*w))
      (v*(y+t*w)+(x+t*v)*w) t := by
  have hx : HasDerivAt (fun s : ℝ => x+s*v) v t := by
    simpa using ((hasDerivAt_id t).mul_const v).const_add x
  have hy : HasDerivAt (fun s : ℝ => y+s*w) w t := by
    simpa using ((hasDerivAt_id t).mul_const w).const_add y
  exact hx.mul hy

/-!
# Distance along a straight path

The derivative of the squared distance along a straight path is twice the dot product of position and velocity.

**Proof.** Substitute the affine coordinates into the squared-distance rule. The checked result is `quadratic_path_derivative`.

**Exercise.** For the path $`(1+t,2-t)`, find the derivative of squared distance at zero.

**Solution.** It is $`2(1)-2(2)=-2`. The path initially moves toward the origin in squared distance.
-/

theorem quadratic_path_derivative (x y v w t : ℝ) :
    HasDerivAt (fun s : ℝ => (x+s*v)^2 + (y+s*w)^2)
      (2*(x+t*v)*v + 2*(y+t*w)*w) t := by
  have hx : HasDerivAt (fun s : ℝ => x+s*v) v t := by
    simpa using ((hasDerivAt_id t).mul_const v).const_add x
  have hy : HasDerivAt (fun s : ℝ => y+s*w) w t := by
    simpa using ((hasDerivAt_id t).mul_const w).const_add y
  exact radius_derivative hx hy

/-!
# Exact expansion

The squared distance along a straight path is a quadratic polynomial in time. Its linear coefficient is the directional change at the starting point.

**Proof.** Expand both coordinate squares and collect the constant, linear and quadratic terms. The identity `quadratic_expansion` holds for all real times.

**Exercise.** Expand $`(1+2t)^2+(3-t)^2`.

**Solution.** The result is $`10-2t+5t^2`.
-/

theorem quadratic_expansion (x y v w t : ℝ) :
    (x+t*v)^2+(y+t*w)^2 =
      (x^2+y^2)+t*(2*x*v+2*y*w)+t^2*(v^2+w^2) := by ring

/-!
# Products along a path

The product of two affine coordinates also has degree at most two.

**Proof.** Distribute each factor. The coefficient of $`t` is $`vy+xw` and that of $`t^2` is $`vw`. This is `product_expansion`.

**Exercise.** Expand $`(2+t)(1-3t)`.

**Solution.** The constant is two, the linear coefficient is negative five and the quadratic coefficient is negative three.
-/

theorem product_expansion (x y v w t : ℝ) :
    (x+t*v)*(y+t*w) = x*y+t*(v*y+x*w)+t^2*v*w := by ring

/-!
# A bound on directional change

The square of a dot product is bounded by the product of squared lengths.

**Proof.** Subtract $`(xv+yw)^2` from $`(x^2+y^2)(v^2+w^2)`. The difference is $`(xw-yv)^2`, which is nonnegative. The declaration is `dot_bound`.

**Exercise.** Check equality for parallel vectors $`(1,2)` and $`(2,4)`.

**Solution.** The dot product is ten and the product of squared lengths is $`5\cdot20=100`, so equality holds.
-/

theorem dot_bound (x y v w : ℝ) :
    (x*v+y*w)^2 ≤ (x^2+y^2)*(v^2+w^2) := by
  nlinarith [sq_nonneg (x*w-y*v)]

/-!
# Tangent directions

At a point on a circle centered at the origin, a differentiable path that stays on the circle has velocity perpendicular to its position.

**Proof idea.** The squared distance is constant. Its derivative is zero, and the squared-distance formula therefore gives a zero dot product. The checked algebraic specialization is `lagrange_tangent`, which transfers the dot-product equation to equal coordinates.

**Exercise.** At $`(1,0)`, which velocities are tangent to the unit circle?

**Solution.** A tangent velocity has first coordinate zero. Every vector $`(0,w)` satisfies the dot-product equation.
-/

theorem lagrange_tangent (a b x y v w : ℝ)
    (ht : a*v+b*w=0) (hl : x=a ∧ y=b) : x*v+y*w=0 := by
  rw [hl.1, hl.2]
  exact ht

/-!
# Formal scope

The executable source contains ten checked declarations. The derivative results concern real-valued coordinates along a real parameter. Full multivariable differentiation, local inversion and integration on surfaces remain outside this edition.

**Reference.** Duc-Tam Nguyen, *Math 3.0, Volume N2: Multivariable Calculus*, version 0.1.93, 2026, CC BY-NC-SA 4.0.
-/

end MathBooks.MultivariableCalculusCompanion
