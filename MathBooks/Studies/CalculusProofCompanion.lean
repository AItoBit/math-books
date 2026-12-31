import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option doc.verso true
set_option warningAsError true
set_option doc.verso.suggestions false

open Filter Set
open scoped Topology
namespace MathBooks.CalculusProofCompanion







/-!
# Calculus
## A proof companion

This short study edition explores how derivative rules, algebraic estimates and interval integrals work together. It assumes familiarity with real numbers, functions and limits. It develops selected examples in full. It does not cover the entire calculus syllabus or formalize every result in the source volume.

The motivating source is Duc-Tam Nguyen, *Math 3.0, Volume N1: Calculus*, version 0.1.90 (2026), licensed CC BY-NC-SA 4.0. This independently written adaptation is distributed under the same license.
-/

/-!
# The square function

A derivative measures the limiting ratio of an output change to an input change. For the square function, the difference quotient at $`x` is $`2x+h` whenever $`h\ne0`. Taking $`h` to zero gives $`2x`.

**Proof.** Expand $`(x+h)^2` and subtract $`x^2`. Divide by $`h` to obtain $`2x+h`. Its limit is $`2x`. The Lean declaration `square_derivative` uses the power rule.

**Exercise.** Find the derivative at $`x=3`.

**Solution.** Substitution gives $`6`.
-/

theorem square_derivative (x : ℝ) :
    HasDerivAt (fun t : ℝ => t^2) (2*x) x := by
  convert (hasDerivAt_id x).pow 2 using 1
  · funext t
    rfl
  · norm_num

/-!
# Quadratic polynomials

For $`f(t)=at^2+bt+c`, the derivative at $`x` is $`2ax+b`. The constant term shifts the graph vertically and leaves its slope unchanged.

**Proof.** Differentiate the three summands. The power rule gives $`2ax`, the linear term contributes $`b`, and the derivative of the constant is zero. The formal declaration is `quadratic_derivative`.

**Exercise.** Differentiate $`3t^2-4t+7` at $`t=2`.

**Solution.** The derivative is $`6t-4`, so the value is $`8`.
-/

theorem quadratic_derivative (a b c x : ℝ) :
    HasDerivAt (fun t : ℝ => a*t^2+b*t+c) (2*a*x+b) x := by
  have h := ((((hasDerivAt_const x a).mul (square_derivative x)).add
    ((hasDerivAt_const x b).mul (hasDerivAt_id x))).add_const c)
  convert h using 1
  · funext t
    dsimp
  · dsimp
    ring

/-!
# A changing population

The function $`f(t)=rt(1-t)` models a growth term that vanishes at both zero and one. Its slope changes sign at $`t=1/2` when $`r>0`.

**Proof.** The product rule gives $`r(1-t)-rt=r(1-2t)`. The formal result is `logistic_derivative`.

**Exercise.** What is the derivative at $`t=1/2`?

**Solution.** It is zero for every real $`r`. For positive $`r` the point is a maximum because $`t(1-t)=1/4-(t-1/2)^2`.
-/

theorem logistic_derivative (r x : ℝ) :
    HasDerivAt (fun t : ℝ => r*t*(1-t)) (r*(1-2*x)) x := by
  have hi : HasDerivAt (fun t : ℝ => 1-t) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  have h := ((hasDerivAt_const x r).mul (hasDerivAt_id x)).mul hi
  convert h using 1
  · funext t
    dsimp
  · dsimp
    ring

/-!
# Squared oscillations

The function $`\sin^2 x` has period $`\pi`. Its derivative can be expressed using both sine and cosine.

**Proof.** The chain rule gives $`2\sin x\cos x`. The declaration `sine_derivative` checks the power rule applied to the sine derivative.

**Exercise.** Find the derivative at zero.

**Solution.** Since $`\sin 0=0`, the derivative is zero.
-/

theorem sine_derivative (x : ℝ) : HasDerivAt (fun t : ℝ => Real.sin t ^ 2)
    (2 * Real.sin x * Real.cos x) x := by
  convert (Real.hasDerivAt_sin x).pow 2 using 1
  norm_num

/-!
# Exponential and linear growth

Adding a linear trend to the exponential changes its derivative by a constant. For $`f(x)=e^x+x`, the derivative is $`e^x+1`.

**Proof.** The exponential is its own derivative and the identity has derivative one. Add the two derivatives. The formal result is `exponential_derivative`.

**Exercise.** Differentiate $`e^x-x`.

**Solution.** Subtract the derivative of the identity to obtain $`e^x-1`.
-/

theorem exponential_derivative (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp t + t) (Real.exp x + 1) x :=
  (Real.hasDerivAt_exp x).add (hasDerivAt_id x)

/-!
# Exact remainder

The first-order approximation to a square is $`x^2+2xh`. The error is exactly $`h^2`.

**Proof.** Expand the square and cancel the constant and linear terms. This identity is checked by `quadratic_remainder`. Dividing the error by $`|h|` shows why it is negligible relative to the increment.

**Exercise.** Approximate $`(3+0.1)^2` using the linear term.

**Solution.** The approximation is $`9+0.6=9.6`. The exact value is $`9.61`, leaving error $`0.01`.
-/

theorem quadratic_remainder (x h : ℝ) :
    (x+h)^2-x^2-2*x*h = h^2 := by ring

/-!
# Secants and local bounds

A secant slope compares values at two distinct points. For a square, the factorization $`y^2-x^2=(y-x)(y+x)` identifies the slope immediately.

**Proof.** Expand the product and cancel the cross terms. The identity `secant_quadratic` has no distinctness hypothesis. Division by $`y-x` does require $`x\ne y`.

**Exercise.** Compute the secant slope between two and five.

**Solution.** It equals $`2+5=7`.
-/

theorem secant_quadratic (x y : ℝ) :
    y^2-x^2 = (y-x)*(y+x) := by ring

/-!
# Controlling a change

If $`|x|\leq M` and $`|y|\leq M`, then $`|y^2-x^2|\leq 2M|y-x|`. The bound makes the sensitivity of the square explicit on a bounded interval.

**Proof.** Factor the difference and use $`|y+x|\leq |y|+|x|\leq 2M`. Multiply by the nonnegative factor $`|y-x|`. The declaration is `slope_bound`.

**Exercise.** On $`[-3,3]`, give a Lipschitz bound for the square.

**Solution.** Take $`M=3`. The bound is $`6|y-x|`.
-/

theorem slope_bound (x y M : ℝ) (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |y^2-x^2| ≤ 2*M*|y-x| := by
  rw [secant_quadratic, abs_mul]
  have h : |y+x| ≤ 2*M := (abs_add_le y x).trans (by linarith)
  calc
    |y-x| * |y+x| ≤ |y-x| * (2*M) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = _ := by ring

/-!
# Integrating a sum

An interval integral measures signed accumulation. Addition of integrable functions adds their accumulated values.

**Proof.** For integrable functions, linearity of the integral gives the identity. The declaration `interval_integral_sum` states the result for interval-integrable real functions.

**Exercise.** If the two integrals over $`[0,1]` are two and three, what is the integral of the sum?

**Solution.** It is five.
-/

theorem interval_integral_sum {a b : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f MeasureTheory.volume a b)
    (hg : IntervalIntegrable g MeasureTheory.volume a b) :
    (∫ x in a..b, f x + g x) = (∫ x in a..b, f x) + ∫ x in a..b, g x :=
  intervalIntegral.integral_add hf hg

/-!
# Constant accumulation

For a constant $`c`, the signed integral from $`a` to $`b` is $`(b-a)c`. The sign of the interval length handles reversed endpoints.

**Proof.** The area of a rectangle is width times height when $`a\leq b`. The oriented integral extends this formula to all endpoints. Lean checks the identity as `interval_integral_constant`.

**Exercise.** Compute the integral of three from five to two.

**Solution.** The value is $`(2-5)3=-9`.
-/

theorem interval_integral_constant (a b c : ℝ) :
    (∫ _ in a..b, c) = (b-a)*c := by
  simp [smul_eq_mul]

/-!
# Reversing endpoints

An oriented interval integral changes sign when its endpoints are exchanged.

**Proof.** For increasing endpoints the reversed integral is defined with a negative sign. The same relation for either ordering follows from negating twice. The formal declaration is `interval_integral_reverse`.

**Exercise.** If the integral from zero to one is four, find the integral from one to zero.

**Solution.** It is negative four.
-/

theorem interval_integral_reverse (a b : ℝ) (f : ℝ → ℝ) :
    (∫ x in b..a, f x) = -(∫ x in a..b, f x) :=
  intervalIntegral.integral_symm a b

/-!
# Formal scope

The executable source contains the 12 declarations used in this companion. The repository pins Lean and Mathlib versions. Each proof is checked with those versions. A full treatment of convergence, the mean value theorem, Taylor expansions and the fundamental theorem of calculus requires further chapters and formal statements.

**Reference.** Duc-Tam Nguyen, *Math 3.0, Volume N1: Calculus*, version 0.1.90, 2026, CC BY-NC-SA 4.0.
-/

end MathBooks.CalculusProofCompanion
