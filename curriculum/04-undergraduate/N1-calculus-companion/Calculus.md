# Calculus
## A proof companion

This short study edition explores how derivative rules, algebraic estimates and interval integrals work together. It assumes familiarity with real numbers, functions and limits. It develops selected examples in full. It does not cover the entire calculus syllabus or formalize every result in the source volume.

The motivating source is Duc-Tam Nguyen, *Math 3.0, Volume N1: Calculus*, version 0.1.90 (2026), licensed CC BY-NC-SA 4.0. This independently written adaptation is distributed under the same license.

# The square function

A derivative measures the limiting ratio of an output change to an input change. For the square function, the difference quotient at $x$ is $2x+h$ whenever $h\ne0$. Taking $h$ to zero gives $2x$.

**Proof.** Expand $(x+h)^2$ and subtract $x^2$. Divide by $h$ to obtain $2x+h$. Its limit is $2x$. The Lean declaration `square_derivative` uses the power rule.

**Exercise.** Find the derivative at $x=3$.

**Solution.** Substitution gives $6$.

# Quadratic polynomials

For $f(t)=at^2+bt+c$, the derivative at $x$ is $2ax+b$. The constant term shifts the graph vertically and leaves its slope unchanged.

**Proof.** Differentiate the three summands. The power rule gives $2ax$, the linear term contributes $b$, and the derivative of the constant is zero. The formal declaration is `quadratic_derivative`.

**Exercise.** Differentiate $3t^2-4t+7$ at $t=2$.

**Solution.** The derivative is $6t-4$, so the value is $8$.

# A changing population

The function $f(t)=rt(1-t)$ models a growth term that vanishes at both zero and one. Its slope changes sign at $t=1/2$ when $r>0$.

**Proof.** The product rule gives $r(1-t)-rt=r(1-2t)$. The formal result is `logistic_derivative`.

**Exercise.** What is the derivative at $t=1/2$?

**Solution.** It is zero for every real $r$. For positive $r$ the point is a maximum because $t(1-t)=1/4-(t-1/2)^2$.

# Squared oscillations

The function $\sin^2 x$ has period $\pi$. Its derivative can be expressed using both sine and cosine.

**Proof.** The chain rule gives $2\sin x\cos x$. The declaration `sine_derivative` checks the power rule applied to the sine derivative.

**Exercise.** Find the derivative at zero.

**Solution.** Since $\sin 0=0$, the derivative is zero.

# Exponential and linear growth

Adding a linear trend to the exponential changes its derivative by a constant. For $f(x)=e^x+x$, the derivative is $e^x+1$.

**Proof.** The exponential is its own derivative and the identity has derivative one. Add the two derivatives. The formal result is `exponential_derivative`.

**Exercise.** Differentiate $e^x-x$.

**Solution.** Subtract the derivative of the identity to obtain $e^x-1$.

# Exact remainder

The first-order approximation to a square is $x^2+2xh$. The error is exactly $h^2$.

**Proof.** Expand the square and cancel the constant and linear terms. This identity is checked by `quadratic_remainder`. Dividing the error by $|h|$ shows why it is negligible relative to the increment.

**Exercise.** Approximate $(3+0.1)^2$ using the linear term.

**Solution.** The approximation is $9+0.6=9.6$. The exact value is $9.61$, leaving error $0.01$.

# Secants and local bounds

A secant slope compares values at two distinct points. For a square, the factorization $y^2-x^2=(y-x)(y+x)$ identifies the slope immediately.

**Proof.** Expand the product and cancel the cross terms. The identity `secant_quadratic` has no distinctness hypothesis. Division by $y-x$ does require $x\ne y$.

**Exercise.** Compute the secant slope between two and five.

**Solution.** It equals $2+5=7$.

# Controlling a change

If $|x|\leq M$ and $|y|\leq M$, then $|y^2-x^2|\leq 2M|y-x|$. The bound makes the sensitivity of the square explicit on a bounded interval.

**Proof.** Factor the difference and use $|y+x|\leq |y|+|x|\leq 2M$. Multiply by the nonnegative factor $|y-x|$. The declaration is `slope_bound`.

**Exercise.** On $[-3,3]$, give a Lipschitz bound for the square.

**Solution.** Take $M=3$. The bound is $6|y-x|$.

# Integrating a sum

An interval integral measures signed accumulation. Addition of integrable functions adds their accumulated values.

**Proof.** For integrable functions, linearity of the integral gives the identity. The declaration `interval_integral_sum` states the result for interval-integrable real functions.

**Exercise.** If the two integrals over $[0,1]$ are two and three, what is the integral of the sum?

**Solution.** It is five.

# Constant accumulation

For a constant $c$, the signed integral from $a$ to $b$ is $(b-a)c$. The sign of the interval length handles reversed endpoints.

**Proof.** The area of a rectangle is width times height when $a\leq b$. The oriented integral extends this formula to all endpoints. Lean checks the identity as `interval_integral_constant`.

**Exercise.** Compute the integral of three from five to two.

**Solution.** The value is $(2-5)3=-9$.

# Reversing endpoints

An oriented interval integral changes sign when its endpoints are exchanged.

**Proof.** For increasing endpoints the reversed integral is defined with a negative sign. The same relation for either ordering follows from negating twice. The formal declaration is `interval_integral_reverse`.

**Exercise.** If the integral from zero to one is four, find the integral from one to zero.

**Solution.** It is negative four.

# Formal scope

The introductory examples use eleven Lean declarations. The four Newton lessons include their own checked definitions, proofs and exercise solutions. The repository pins Lean and Mathlib versions. Each proof is checked with those versions. A full treatment of convergence, the mean value theorem, Taylor expansions and the fundamental theorem of calculus requires further chapters and formal statements.

**Reference.** Duc-Tam Nguyen, *Math 3.0, Volume N1: Calculus*, version 0.1.90, 2026, CC BY-NC-SA 4.0.

# Appendix: checked Lean declarations

## square_derivative

~~~lean
theorem square_derivative (x : ℝ) :
    HasDerivAt (fun t : ℝ => t^2) (2*x) x := by
  convert (hasDerivAt_id x).pow 2 using 1
  · funext t
    rfl
  · norm_num
~~~

## quadratic_derivative

~~~lean
theorem quadratic_derivative (a b c x : ℝ) :
    HasDerivAt (fun t : ℝ => a*t^2+b*t+c) (2*a*x+b) x := by
  have h := ((((hasDerivAt_const x a).mul (square_derivative x)).add
    ((hasDerivAt_const x b).mul (hasDerivAt_id x))).add_const c)
  convert h using 1
  · funext t
    dsimp
  · dsimp
    ring
~~~

## logistic_derivative

~~~lean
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
~~~

## sine_derivative

~~~lean
theorem sine_derivative (x : ℝ) : HasDerivAt (fun t : ℝ => Real.sin t ^ 2)
    (2 * Real.sin x * Real.cos x) x := by
  convert (Real.hasDerivAt_sin x).pow 2 using 1
  norm_num
~~~

## exponential_derivative

~~~lean
theorem exponential_derivative (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp t + t) (Real.exp x + 1) x :=
  (Real.hasDerivAt_exp x).add (hasDerivAt_id x)
~~~

## quadratic_remainder

~~~lean
theorem quadratic_remainder (x h : ℝ) :
    (x+h)^2-x^2-2*x*h = h^2 := by ring
~~~

## secant_quadratic

~~~lean
theorem secant_quadratic (x y : ℝ) :
    y^2-x^2 = (y-x)*(y+x) := by ring
~~~

## slope_bound

~~~lean
theorem slope_bound (x y M : ℝ) (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |y^2-x^2| ≤ 2*M*|y-x| := by
  rw [secant_quadratic, abs_mul]
  have h : |y+x| ≤ 2*M := (abs_add_le y x).trans (by linarith)
  calc
    |y-x| * |y+x| ≤ |y-x| * (2*M) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = _ := by ring
~~~

## interval_integral_sum

~~~lean
theorem interval_integral_sum {a b : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f MeasureTheory.volume a b)
    (hg : IntervalIntegrable g MeasureTheory.volume a b) :
    (∫ x in a..b, f x + g x) = (∫ x in a..b, f x) + ∫ x in a..b, g x :=
  intervalIntegral.integral_add hf hg
~~~

## interval_integral_constant

~~~lean
theorem interval_integral_constant (a b c : ℝ) :
    (∫ _ in a..b, c) = (b-a)*c := by
  simp [smul_eq_mul]
~~~

## interval_integral_reverse

~~~lean
theorem interval_integral_reverse (a b : ℝ) (f : ℝ → ℝ) :
    (∫ x in b..a, f x) = -(∫ x in a..b, f x) :=
  intervalIntegral.integral_symm a b
~~~

<!-- Newton lessons are generated below. -->

# A tangent step with an exact error

**Prerequisites.** The power rule for the derivative of a square, the tangent line, and the order rules for multiplication and division by positive numbers.

Given a target \(a>0\), how much does a tangent step improve an estimate for its square root? By the power rule the derivative of \(t\mapsto t^2\) at \(x\) is \(2x\). Subtracting a constant leaves the slope unchanged. Thus the derivative of \(t\mapsto t^2-a\) is \(2x\) too (**N1-NT-01**). Its tangent at \(x\), evaluated at \(t\), is
\[
T_{a,x}(t)=x^2-a+2x(t-x).
\]
The tangent passes through the graph at \(x\) and has slope \(2x\). This is the affine function used throughout the lesson (**N1-NT-02**).

**Lean 4 · N1-NT-01**

~~~lean
theorem shifted_square_derivative (a x : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ 2 - a) (2 * x) x := by
  have hs : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    convert (hasDerivAt_id x).pow 2 using 1
    · funext t
      rfl
    · norm_num
  exact hs.sub_const a
~~~

**Lean 4 · N1-NT-02**

~~~lean
noncomputable def quadTangent (a x t : ℝ) : ℝ := x ^ 2 - a + 2 * x * (t - x)
~~~

## Where the tangent crosses the axis {#newton-square-root-where-the-tangent-crosses-the-axis}

**N1-NT-03 · The update.** For \(x\ne0\), define \(N_a(x)=(x+a/x)/2\). The algebraic definition is total in Lean because Lean defines real division by zero to be zero. Here the update represents a tangent-axis crossing only under the nonzero hypothesis.

**Lean 4 · N1-NT-03**

~~~lean
noncomputable def step (a x : ℝ) : ℝ := (x + a / x) / 2
~~~

**N1-NT-04 · Existence.** Substitute the update. The term \(2x(N_a(x)-x)\) is \(x(a/x-x)=a-x^2\), using \(x\ne0\). Adding \(x^2-a\) yields zero.

**Lean 4 · N1-NT-04**

~~~lean
theorem tangent_zero (a x : ℝ) (hx : x ≠ 0) :
    x ^ 2 - a + 2 * x * (step a x - x) = 0 := by
  unfold step
  field_simp [hx]
  ring
~~~

**N1-NT-05 · Uniqueness.** Suppose \(T_{a,x}(t)=0\). Subtract \(T_{a,x}(N_a(x))=0\). The constant terms cancel and the difference is \(2x(t-N_a(x))\). Since \(2x\ne0\), the second factor vanishes, giving \(t=N_a(x)\). Conversely, substitution yields zero by N1-NT-04. Lean cancels the slope using the zero-product law after explicitly calculating the difference of the tangent heights.

**Lean 4 · N1-NT-05**

~~~lean
theorem tangent_zero_iff (a x t : ℝ) (hx : x ≠ 0) :
    quadTangent a x t = 0 ↔ t = step a x := by
  have hs : quadTangent a x (step a x) = 0 := tangent_zero a x hx
  constructor
  · intro ht
    have hprod : 2 * x * (t - step a x) = 0 := by
      calc
        _ = quadTangent a x t - quadTangent a x (step a x) := by
          unfold quadTangent
          ring
        _ = 0 := by rw [ht, hs, sub_self]
    have hcoef : 2 * x ≠ 0 := mul_ne_zero (by norm_num) hx
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hcoef)
  · rintro rfl
    exact hs
~~~

**N1-NT-06 · Flat tangent.** Setting \(x=0\) gives the constant function \(T_{a,0}(t)=-a\). **N1-NT-07 · Boundary cases.** Its value is zero at a given \(t\) exactly when \(a=0\). For a positive target the tangent has no axis crossing at zero. For target zero every \(t\) lies on the horizontal tangent and on the axis. This shows why tangency alone does not guarantee a unique Newton update.

**Lean 4 · N1-NT-06**

~~~lean
theorem tangent_at_zero (a t : ℝ) : quadTangent a 0 t = -a := by
  simp [quadTangent]
~~~

**Lean 4 · N1-NT-07**

~~~lean
theorem tangent_at_zero_zero_iff (a t : ℝ) : quadTangent a 0 t = 0 ↔ a = 0 := by
  rw [tangent_at_zero, neg_eq_zero]
~~~

## Where the error goes {#newton-square-root-where-the-error-goes}

**N1-NT-08 · Exact error.** Write \(a=r^2\), with \(r>0\). For \(x\ne0\), subtract \(r\) from the average and put all three terms over the common denominator \(2x\). The numerator is \(x^2+r^2-2xr=(x-r)^2\). Hence
\[
N_{r^2}(x)-r=\frac{(x-r)^2}{2x}.
\]
**N1-NT-09 · First upper estimate.** When \(x>0\), the denominator is positive and the square is nonnegative. It follows that \(N_{r^2}(x)\ge r\), even if the input is below the root.

**Lean 4 · N1-NT-08**

~~~lean
theorem error_identity (r x : ℝ) (hx : x ≠ 0) :
    step (r ^ 2) x - r = (x - r) ^ 2 / (2 * x) := by
  unfold step
  field_simp [hx]
  ring
~~~

**Lean 4 · N1-NT-09**

~~~lean
theorem step_above_root (r x : ℝ) (hx : 0 < x) :
    r ≤ step (r ^ 2) x := by
  apply sub_nonneg.mp
  rw [error_identity r x (ne_of_gt hx)]
  exact div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) hx.le)
~~~

**N1-NT-10 · The upper error at least halves.** If \(x\ge r>0\), set \(e=x-r\). Then \(0\le e\le x\), hence \(e^2\le xe\) by multiplication by \(e\). Dividing by \(2x>0\) gives \(N_{r^2}(x)-r\le e/2\). This estimate uses the unknown root. The [next lesson](#guaranteed-accuracy-from-two-newton-endpoints) derives an analogous bound from two endpoints that the reader can compute.

**Lean 4 · N1-NT-10**

~~~lean
theorem step_halves_upper_error (r x : ℝ) (hr : 0 < r) (hrx : r ≤ x) :
    step (r ^ 2) x - r ≤ (x - r) / 2 := by
  have hx : 0 < x := lt_of_lt_of_le hr hrx
  rw [error_identity r x (ne_of_gt hx)]
  apply (div_le_iff₀ (show 0 < 2 * x by linarith)).2
  have h := mul_nonneg (sub_nonneg.mpr hrx) hr.le
  nlinarith only [h]
~~~

**N1-NT-11 · Negative fixed point.** At target \(4\) and input \(-2\), the numerator of the average is \(-2+4/(-2)=-4\), giving \(N_4(-2)=-2\). This input is nonzero and the tangent crossing exists, but it stays at the negative root. The positivity condition is essential for N1-NT-09.

**Lean 4 · N1-NT-11**

~~~lean
theorem negative_fixed_point : step 4 (-2) = -2 := by
  norm_num [step]
~~~

## Problems {#newton-square-root-problems}

**N1-NT-E1 · ★ Fixed point.** With \(r>0\), show that a step leaves the positive root of target \(r^2\) fixed. See [Solution E1](#newton-square-root-solution-e1).

- Hint 1. Use the error formula at \(x=r\).
- Hint 2. Evaluate the square in the numerator.

**N1-NT-E2 · ★★ Two steps for \(\sqrt{2}\).** Starting at \(3/2\), compute two steps and prove the second is an upper estimate less than \(1/1000\) above the positive root. See [Solution E2](#newton-square-root-solution-e2).

- Hint 1. The first average combines \(3/2\) and \(4/3\).
- Hint 2. After the second step, compute the difference of the squares and factor it.

## Solutions {#newton-square-root-solutions}

### Solution E1 {#newton-square-root-solution-e1}

For [N1-NT-E1](#newton-square-root-problems), the error identity gives \(N_{r^2}(r)-r=0/(2r)=0\). The denominator is positive because \(r>0\). Thus \(N_{r^2}(r)=r\).

**Lean 4 · N1-NT-E1**

~~~lean
theorem positive_fixed_point (r : ℝ) (hr : 0 < r) : step (r ^ 2) r = r := by
  apply sub_eq_zero.mp
  rw [error_identity r r (ne_of_gt hr)]
  simp
~~~

### Solution E2 {#newton-square-root-solution-e2}

For [N1-NT-E2](#newton-square-root-problems), the first step is the average of \(3/2\) and \(4/3\), giving \(17/12\). The second step is the average of \(17/12\) and \(24/17\). Their sum has numerator \(17^2+2\cdot12^2=577\) over \(12\cdot17=204\), so the average is \(y=577/408\). These are the intermediate and final values registered in the formal solution.

For \(r>0\) with \(r^2=2\), we have \(y^2-r^2=(577^2-2\cdot408^2)/408^2=1/166464>0\). Write the left side as \((y-r)(y+r)\). Because \(y>1\) and \(r>0\), the sum \(y+r\) is greater than one. Dividing by it gives \(0<y-r<1/166464<1/1000\), as required.

**Lean 4 · N1-NT-E2**

~~~lean
theorem two_steps_first : step 2 (3 / 2) = 17 / 12 := by
  norm_num [step]
~~~

~~~lean
theorem two_steps : step 2 (step 2 (3 / 2)) = 577 / 408 := by
  rw [two_steps_first]
  norm_num [step]
~~~

~~~lean
theorem two_steps_certificate (r : ℝ) (hr : 0 < r) (hs : r ^ 2 = 2) :
    r < step 2 (step 2 (3 / 2)) ∧ step 2 (step 2 (3 / 2)) - r < 1 / 1000 := by
  rw [two_steps]
  have hsquare : ((577 / 408 : ℝ) - r) * (577 / 408 + r) = 1 / 166464 := by
    nlinarith only [hs]
  have hsum : (1 : ℝ) < 577 / 408 + r := by linarith
  have hpos : (0 : ℝ) < (577 / 408 - r) * (577 / 408 + r) := by
    rw [hsquare]
    norm_num
  have hdiff : 0 < (577 / 408 : ℝ) - r :=
    (lt_of_not_ge (fun h => (not_lt_of_ge
      (mul_nonpos_of_nonpos_of_nonneg h (by linarith))) hpos))
  have hsmall := mul_pos hdiff (sub_pos.mpr hsum)
  constructor
  · exact sub_pos.mp hdiff
  · nlinarith only [hsquare, hsmall]
~~~

# Guaranteed accuracy from two Newton endpoints

How can a calculator prove it is finished when it does not know the root it is approximating? In the [previous lesson](#a-tangent-step-with-an-exact-error) we measured a Newton step against the unknown root. Here both endpoints can be computed without knowing it. The distance between them gives an error certificate.

**Prerequisites.** Positive division, the tangent-step identity from the previous lesson, and induction on the natural numbers. Fix a positive target \(a\) and its positive square root \(r\), so \(r^2=a\). An *upper estimate* \(u\) satisfies \(u\ge r\); in particular \(u>0\). In the algorithm \(r\) occurs only in the proof. The input supplies \(a\) and a positive starting value.

**Objectives.** Construct a bracket, prove that repeated steps nest the brackets, derive a finite error budget, and return a midpoint with a certified absolute error.

## Construct the missing endpoint {#newton-enclosures-construct-the-missing-endpoint}

**N1-NE-01 · Lower endpoint.** Define \(L_a(u)=a/u\) for \(u>0\). The definition is totalized in Lean, as is ordinary division on reals in Mathlib. Every interval argument below uses a positive divisor.

**Lean 4 · N1-NE-01**

~~~lean
noncomputable def lower (a u : ℝ) : ℝ := a / u
~~~

**N1-NE-02 · Why it is a lower estimate.** If \(r\le u\), multiply by \(r>0\) to obtain \(r^2\le ru\), then divide by \(u>0\) to get \(L_a(u)\le r\). Thus a single positive upper endpoint yields a lower endpoint through one division. The two endpoints now enclose \(r\).

**Lean 4 · N1-NE-02**

~~~lean
theorem lower_le_root (r u : ℝ) (hr : 0 < r) (hru : r ≤ u) :
    lower (r ^ 2) u ≤ r := by
  have hu := lt_of_lt_of_le hr hru
  unfold lower
  apply (div_le_iff₀ hu).2
  calc
    r ^ 2 = r * r := by ring
    _ ≤ r * u := mul_le_mul_of_nonneg_left hru hr.le
~~~

**N1-NE-03 · Where the new upper endpoint lies.** Put \(v=N_a(u)\). The previous lesson's square-over-positive-denominator identity gives \(r\le v\). The definition of the step gives \(v=(u+L_a(u))/2\), and \(L_a(u)\le r\le u\) gives \(v\le u\). Therefore the midpoint of the old interval is itself an upper estimate. The key distinction is between the midpoint used as a *Newton update* and a midpoint returned as a final answer with a known absolute error.

**Lean 4 · N1-NE-03**

~~~lean
theorem upper_step (r u : ℝ) (hr : 0 < r) (hru : r ≤ u) :
    r ≤ step (r ^ 2) u ∧ step (r ^ 2) u ≤ u := by
  have hu := lt_of_lt_of_le hr hru
  have hl := (lower_le_root r u hr hru).trans hru
  change r ^ 2 / u ≤ u at hl
  refine ⟨step_above_root r u hu, ?_⟩
  unfold step
  linarith only [hl]
~~~

**N1-NE-04 · Why the lower endpoint rises.** For \(a\ge0\) and \(0<v\le u\), multiply \(v\le u\) by the nonnegative number \(a/u\). This gives \((a/u)v\le(a/u)u=a\). Divide by \(v>0\) to get \(L_a(u)\le L_a(v)\).

**Lean 4 · N1-NE-04**

~~~lean
theorem lower_mono_as_upper_decreases (a v u : ℝ) (ha : 0 ≤ a)
    (hv : 0 < v) (hvu : v ≤ u) :
    lower a u ≤ lower a v := by
  have hu := lt_of_lt_of_le hv hvu
  unfold lower
  apply (le_div_iff₀ hv).2
  calc
    a / u * v ≤ a / u * u :=
      mul_le_mul_of_nonneg_left hvu (div_nonneg ha hu.le)
    _ = a := by field_simp [ne_of_gt hu]
~~~

**N1-NE-05 · Nested interval theorem.** When \(r\le u\), the previous two results give \(0<v\le u\), since \(v\ge r>0\). Apply the reciprocal comparison to \(v,u\), and the lower-estimate proof to \(v\). The combined inequalities are
\[
L_a(u)\le L_a(v)\le r\le v\le u .
\]
This certifies containment of the new interval in the old one. Figure N1-NE-F1 shows the order schematically. Adjacent labels can coincide.

**Lean 4 · N1-NE-05**

~~~lean
theorem bracket_step (r u : ℝ) (hr : 0 < r) (hru : r ≤ u) :
    lower (r ^ 2) u ≤ lower (r ^ 2) (step (r ^ 2) u) ∧
    lower (r ^ 2) (step (r ^ 2) u) ≤ r ∧
    r ≤ step (r ^ 2) u ∧ step (r ^ 2) u ≤ u := by
  obtain ⟨hrv, hvu⟩ := upper_step r u hr hru
  exact ⟨lower_mono_as_upper_decreases (r ^ 2) _ _ (sq_nonneg r)
    (lt_of_lt_of_le hr hrv) hvu, lower_le_root r _ hr hrv, hrv, hvu⟩
~~~

![Schematic order on a line from left to right: the old lower endpoint, the new lower endpoint, the root, the new upper endpoint, and the old upper endpoint.](newton-enclosures.svg)

**Figure N1-NE-F1.** The new interval lies inside the old one. The diagram encodes order, and its horizontal spacing has no numerical meaning.

## Budget the error without knowing the root {#newton-enclosures-budget-the-error-without-knowing-the-root}

**N1-NE-06 · One-step width bound.** The new lower endpoint moves right, so
\[
v-L_a(v)\le v-L_a(u)
=\frac{u+L_a(u)}2-L_a(u)
=\frac{u-L_a(u)}2.
\]
Only the movement of the lower endpoint and the midpoint formula enter this calculation. A reader who proves only that the upper error decreases has yet to obtain a computable stopping criterion.

**Lean 4 · N1-NE-06**

~~~lean
theorem width_halves (r u : ℝ) (hr : 0 < r) (hru : r ≤ u) :
    step (r ^ 2) u - lower (r ^ 2) (step (r ^ 2) u) ≤
      (u - lower (r ^ 2) u) / 2 := by
  have hl := (bracket_step r u hr hru).1
  calc
    step (r ^ 2) u - lower (r ^ 2) (step (r ^ 2) u) ≤
        step (r ^ 2) u - lower (r ^ 2) u := sub_le_sub_left hl _
    _ = (u - lower (r ^ 2) u) / 2 := by unfold step lower; ring
~~~

**N1-NE-07 · Repeated updates.** For \(u_0=u\), define \(u_{n+1}=N_a(u_n)\) for natural numbers \(n\), with lower endpoint \(L_a(u_n)\) at stage \(n\). Here and below \(u_0\ge r\).

**Lean 4 · N1-NE-07**

~~~lean
noncomputable def iterates (a u : ℝ) : ℕ → ℝ
  | 0 => u
  | n + 1 => step a (iterates a u n)
~~~

**N1-NE-08 · The enclosure survives iteration.** At stage zero the lower-estimate lemma and the initial upper bound give \(L_a(u_0)\le r\le u_0\). If the stage-\(n\) upper endpoint bounds \(r\), N1-NE-05 supplies both inequalities at stage \(n+1\). This proves \(L_a(u_n)\le r\le u_n\) by induction and ensures that every denominator \(u_n\) is positive.

**Lean 4 · N1-NE-08**

~~~lean
theorem iterates_enclose (r u : ℝ) (hr : 0 < r) (hru : r ≤ u) (n : ℕ) :
    lower (r ^ 2) (iterates (r ^ 2) u n) ≤ r ∧
      r ≤ iterates (r ^ 2) u n := by
  induction n with
  | zero => exact ⟨lower_le_root r u hr hru, hru⟩
  | succ n ih =>
      have h := (bracket_step r (iterates (r ^ 2) u n) hr ih.2).2
      exact ⟨h.1, h.2.1⟩
~~~

**N1-NE-09 · Finite budget.** At every stage,
\[
u_n-L_a(u_n)\le (1/2)^n\bigl(u_0-L_a(u_0)\bigr).
\]
At \(n=0\) both sides are the same. In the induction step the new width is at most half the preceding width by N1-NE-06. Dividing the induction hypothesis by two preserves its direction and changes the factor \((1/2)^n\) to \((1/2)^{n+1}\). The Lean proof uses separate declarations for the invariant and the width so the hypothesis needed by each step stays visible.

**Lean 4 · N1-NE-09**

~~~lean
theorem iterates_width (r u : ℝ) (hr : 0 < r) (hru : r ≤ u) (n : ℕ) :
    iterates (r ^ 2) u n - lower (r ^ 2) (iterates (r ^ 2) u n) ≤
      (1 / 2 : ℝ) ^ n * (u - lower (r ^ 2) u) := by
  induction n with
  | zero => simp [iterates]
  | succ n ih =>
      let v := iterates (r ^ 2) u n
      have hrv : r ≤ v := (iterates_enclose r u hr hru n).2
      change step (r ^ 2) v - lower (r ^ 2) (step (r ^ 2) v) ≤
        (1 / 2 : ℝ) ^ (n + 1) * (u - lower (r ^ 2) u)
      calc
        _ ≤ (v - lower (r ^ 2) v) / 2 := width_halves r v hr hrv
        _ ≤ ((1 / 2 : ℝ) ^ n * (u - lower (r ^ 2) u)) / 2 :=
          div_le_div_of_nonneg_right ih (by norm_num)
        _ = _ := by rw [pow_succ]; ring
~~~

**N1-NE-10 · The midpoint certificate.** If \(l\le r\le u\) and \(m=(l+u)/2\), then \(|m-r|\le(u-l)/2\). Indeed, \(r\le u\) gives \(m-r\ge m-u=-(u-l)/2\), and \(l\le r\) gives \(m-r\le m-l=(u-l)/2\). These inequalities are the two sides of the absolute-value bound.

**Lean 4 · N1-NE-10**

~~~lean
theorem midpoint_error (l r u : ℝ) (hl : l ≤ r) (hu : r ≤ u) :
    |(l + u) / 2 - r| ≤ (u - l) / 2 := by
  apply abs_le.mpr
  constructor
  · linarith only [hu]
  · linarith only [hl]
~~~

**N1-NE-11 · Stopping test.** Given a tolerance \(\tau>0\), test \(u-l\le2\tau\) using only the computed endpoints. When the test succeeds, N1-NE-10 and division of the test inequality by two give \(|m-r|\le\tau\). For a planned iteration budget, N1-NE-09 supplies a sufficient bound on the width before the iteration runs. The proof here concerns exact arithmetic. A floating-point implementation needs independently justified bounds for the rounded endpoints.

**Lean 4 · N1-NE-11**

~~~lean
theorem stop_with_midpoint (l r u tolerance : ℝ) (hl : l ≤ r) (hu : r ≤ u)
    (hwidth : u - l ≤ 2 * tolerance) :
    |(l + u) / 2 - r| ≤ tolerance := by
  calc
    _ ≤ (u - l) / 2 := midpoint_error l r u hl hu
    _ ≤ tolerance := by linarith only [hwidth]
~~~

## Worked example and exercises {#newton-enclosures-worked-example-and-exercises}

**N1-NE-12 · Worked example.** For the target \(7\), begin at \(x=3\). The one-step upper-bound lemma applies to any positive input, so it suffices to compute \(N_7(3)=(3+7/3)/2=8/3\). Then \(L_7(8/3)=7/(8/3)=21/8\). The lower-estimate proof gives \(21/8\le\sqrt7\le8/3\). These rational endpoints are useful even when we decline to round the answer to decimals.

**Lean 4 · N1-NE-12**

~~~lean
theorem seven_first_bracket (r : ℝ) (hr : 0 < r) (hs : r ^ 2 = 7) :
    step 7 3 = 8 / 3 ∧ lower 7 (8 / 3) = 21 / 8 ∧
    (21 / 8 : ℝ) ≤ r ∧ r ≤ 8 / 3 := by
  have hu := step_above_root r 3 (by norm_num)
  rw [hs] at hu
  have hstep : step 7 3 = 8 / 3 := by norm_num [step]
  rw [hstep] at hu
  have hl := lower_le_root r (8 / 3) hr hu
  rw [hs] at hl
  have hv : lower 7 (8 / 3) = 21 / 8 := by norm_num [lower]
  rw [hv] at hl
  exact ⟨hstep, hv, hl, hu⟩
~~~

### Problems {#newton-enclosures-problems}

**N1-NE-E1 · ★ Exact input.** Suppose the first upper endpoint equals \(r\). Find both endpoints after one step. See [Solution E1](#newton-enclosures-solution-e1).

- Hint 1. Substitute \(u=r\) into the reciprocal endpoint.
- Hint 2. Use \(r>0\) to cancel a factor of \(r\), then use the fixed-point result.

**N1-NE-E2 · ★★ Start below the root.** Assume \(0<x<r\). Prove that \(N_a(x)>r\). See [Solution E2](#newton-enclosures-solution-e2).

- Hint 1. Use the exact error identity from the previous lesson.
- Hint 2. The numerator is a square of a nonzero number. Check the denominator separately.

**N1-NE-E3 · ★★★ Choose an output for \(\sqrt7\).** Continue the worked example for one step. Give a rational midpoint with absolute error strictly less than \(1/10000\), using no decimal approximations to the root. See [Solution E3](#newton-enclosures-solution-e3).

- Hint 1. Average \(8/3\) and \(21/8\) first, then divide \(7\) by the resulting upper endpoint.
- Hint 2. Use a common denominator for the width. Compare half that width with \(1/10000\) by cross-multiplication.

### Solutions {#newton-enclosures-solutions}

#### Solution E1 {#newton-enclosures-solution-e1}

For [N1-NE-E1](#newton-enclosures-problems), \(L_a(r)=r^2/r=r\) because \(r>0\). The fixed-point property gives \(N_a(r)=r\); hence the newly paired lower endpoint is again \(L_a(r)=r\). Both endpoints coincide. This is the zero-width boundary case.

**Lean 4 · N1-NE-E1**

~~~lean
theorem bracket_at_root (r : ℝ) (hr : 0 < r) :
    lower (r ^ 2) r = r ∧ step (r ^ 2) r = r := by
  refine ⟨?_, positive_fixed_point r hr⟩
  unfold lower
  field_simp [ne_of_gt hr]
~~~

#### Solution E2 {#newton-enclosures-solution-e2}

For [N1-NE-E2](#newton-enclosures-problems), \(x-r<0\), so its square is strictly positive. The denominator \(2x\) is strictly positive because \(x>0\). The exact identity gives \(N_a(x)-r=(x-r)^2/(2x)>0\). Thus the first step from a positive underestimate produces a strict upper estimate and supplies a valid starting point for the interval construction.

**Lean 4 · N1-NE-E2**

~~~lean
theorem first_step_from_below (r x : ℝ) (hx : 0 < x)
    (hxr : x < r) : r < step (r ^ 2) x := by
  have hdiff : x - r ≠ 0 := sub_ne_zero.mpr (ne_of_lt hxr)
  have he : 0 < step (r ^ 2) x - r := by
    rw [error_identity r x (ne_of_gt hx)]
    have hsquare : 0 < (x - r) ^ 2 := by
      rcases lt_or_gt_of_ne hdiff with hneg | hpos
      · have hprod := mul_pos_of_neg_of_neg hneg hneg
        simpa only [pow_two] using hprod
      · exact pow_pos hpos 2
    exact div_pos hsquare (mul_pos (by norm_num) hx)
  exact sub_pos.mp he
~~~

#### Solution E3 {#newton-enclosures-solution-e3}

For [N1-NE-E3](#newton-enclosures-problems), the next upper endpoint is \((8/3+21/8)/2=127/48\), and its reciprocal lower endpoint is \(7/(127/48)=336/127\). The nested interval theorem encloses \(r\) between them. The width is
\[
\frac{127}{48}-\frac{336}{127}
=\frac{127^2-48\cdot336}{48\cdot127}
=\frac{1}{6096}.
\]
Return \(m=(336/127+127/48)/2\). Its error is at most \(1/12192<1/10000\) by the midpoint certificate. The strict comparison follows by cross-multiplying the positive denominators. A comparison of consecutive upper iterates alone would omit the step that turns the numbers into a bound on the unknown root.

**Lean 4 · N1-NE-E3**

~~~lean
theorem seven_two_step_stop (r : ℝ) (hr : 0 < r) (hs : r ^ 2 = 7) :
    step 7 (8 / 3) = 127 / 48 ∧ lower 7 (127 / 48) = 336 / 127 ∧
    |((336 / 127 + 127 / 48) / 2 : ℝ) - r| < 1 / 10000 := by
  have hu := (seven_first_bracket r hr hs).2.2.2
  have h := bracket_step r (8 / 3) hr hu
  rw [hs] at h
  have hv : step 7 (8 / 3) = 127 / 48 := by norm_num [step]
  rw [hv] at h
  have hl : lower 7 (127 / 48) = 336 / 127 := by norm_num [lower]
  rw [hl] at h
  refine ⟨hv, hl, lt_of_le_of_lt (midpoint_error _ r _ h.2.1 h.2.2.1) ?_⟩
  norm_num
~~~

# Quadratic width and relative accuracy

A bracket of width \(10^{-3}\) is narrow on a metre scale and wide on a micrometre scale. This lesson develops two ways to decide what an interval means for an answer. One predicts the width of the **next** interval from the current computations. The other turns the width of the **current** interval into an error bound measured as a fraction of the root.

**Prerequisites and objectives.** Use the [tangent update](#a-tangent-step-with-an-exact-error) and [bracket construction](#guaranteed-accuracy-from-two-newton-endpoints). Given a positive target \(a=r^2\), a positive root \(r\), and an upper estimate \(u\ge r\), set \(l=L_a(u)=a/u\) and \(v=N_a(u)=(u+l)/2\). The new lower endpoint is \(l'=L_a(v)\). By N1-NE-05, \(l\le l'\le r\le v\le u\). The endpoints in Figure N1-NE-F1 of the previous lesson have this order. The goals are to derive the next width from the arithmetic mean, choose an error tolerance relative to \(r\), and verify that the tolerance test is independent of the unit of measurement.

## The width contracts quadratically {#newton-relative-accuracy-the-width-contracts-quadratically}

**N1-NC-01 · Exact width identity.** For \(a\ge0\) and \(u>0\), define \(l=a/u\) and \(v=(u+l)/2\) as above. Then
\[
v-\frac{a}{v}=\frac{(u-l)^2}{4v}.
\]
The identity holds even when the input \(u\) is below the positive root. It describes the width of the bracket formed from \(v\), which is already an upper estimate by N1-NT-09 for a positive target.

*Proof.* Because \(u>0\) and \(a\ge0\), we have \(l\ge0\) and hence \(v>0\). The old pair satisfies \(ul=a\). Completing the square gives
\[
v^2-a=\left(\frac{u+l}{2}\right)^2-ul
=\frac{u^2+2ul+l^2-4ul}{4}=\frac{(u-l)^2}{4}.
\]
Since \(v>0\), dividing by \(v\) gives the claimed equality. In Lean, the intermediate equality for \(v^2-a\) separates the square completion from the division. For an upper estimate, the numerator uses the old bracket width and the left side is the new width.

**Lean 4 · N1-NC-01**

~~~lean
theorem enclosure_width_exact (a u : ℝ) (ha : 0 ≤ a) (hu : 0 < u) :
    step a u - lower a (step a u) = (u - lower a u) ^ 2 / (4 * step a u) := by
  let v := step a u
  have hv : 0 < v := by
    exact div_pos (add_pos_of_pos_of_nonneg hu (div_nonneg ha hu.le)) (by norm_num)
  have hul : u * lower a u = a := by
    unfold lower
    field_simp [ne_of_gt hu]
  have hvform : v = (u + lower a u) / 2 := rfl
  have hsquare : v ^ 2 - a = (u - lower a u) ^ 2 / 4 := by
    calc
      _ = ((u + lower a u) / 2) ^ 2 - u * lower a u := by rw [hul, hvform]
      _ = _ := by ring
  change v - a / v = (u - lower a u) ^ 2 / (4 * v)
  calc
    _ = (v ^ 2 - a) / v := by field_simp [ne_of_gt hv]
    _ = _ := by rw [hsquare]; field_simp [ne_of_gt hv]
~~~

**N1-NC-02 · A bound before computing the next update.** For \(r>0\) and \(u\ge r\),
\[
v-l'\le \frac{(u-l)^2}{4l}.
\]
*Proof.* Now \(l=r^2/u>0\). The nested bracket gives \(l\le r\le v\). Since \((u-l)^2\ge0\), replacing its positive denominator \(4v\) by the smaller positive number \(4l\) gives a weakly larger fraction. Apply N1-NC-01. The cross multiplication in Lean uses positivity of both denominators. The inequality is useful when the old width is small compared with the lower endpoint. The halving bound N1-NE-06 also applies and requires no assessment of that ratio.

**Lean 4 · N1-NC-02**

~~~lean
theorem enclosure_width_budget (r u : ℝ) (hr : 0 < r) (hru : r ≤ u) :
    step (r ^ 2) u - lower (r ^ 2) (step (r ^ 2) u) ≤
      (u - lower (r ^ 2) u) ^ 2 / (4 * lower (r ^ 2) u) := by
  have hu := lt_of_lt_of_le hr hru
  have hl : 0 < lower (r ^ 2) u := div_pos (pow_pos hr _) hu
  have hrv := (upper_step r u hr hru).1
  have hv := lt_of_lt_of_le hr hrv
  have hlv := (lower_le_root r u hr hru).trans hrv
  have hfour : (0 : ℝ) < 4 := by norm_num
  rw [enclosure_width_exact _ _ (sq_nonneg r) hu]
  apply (div_le_div_iff₀ (mul_pos hfour hv) (mul_pos hfour hl)).2
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hlv hfour.le) (sq_nonneg _)
~~~

**N1-NC-03 · Worked example.** For target \(10\), take \(u=4\). The width identity takes any positive input, so it applies to this choice. The lower endpoint is \(10/4=5/2\) and \(v=(4+5/2)/2=13/4\). The old width is \(3/2\). By the exact identity, the new width is \((3/2)^2/(4\cdot13/4)=9/52\). Direct subtraction gives \(13/4-40/13=(169-160)/52\), the same width. This calculation certifies the size of the interval without a decimal approximation to the root.

**Lean 4 · N1-NC-03**

~~~lean
theorem ten_next_width :
    lower 10 4 = 5 / 2 ∧ step 10 4 = 13 / 4 ∧
      step 10 4 - lower 10 (step 10 4) = 9 / 52 := by
  have hl : lower 10 4 = 5 / 2 := by norm_num [lower]
  have hv : step 10 4 = 13 / 4 := by norm_num [step]
  refine ⟨hl, hv, ?_⟩
  rw [enclosure_width_exact 10 4 (by norm_num) (by norm_num), hl, hv]
  norm_num
~~~

~~~lean
theorem ten_next_width_direct :
    lower 10 (13 / 4) = 40 / 13 ∧ (13 / 4 : ℝ) - 40 / 13 = 9 / 52 := by
  norm_num [lower]
~~~

## Decide accuracy relative to the root {#newton-relative-accuracy-decide-accuracy-relative-to-the-root}

If \(0<l\le r\le u\) and \(m=(l+u)/2\), the **relative error** of \(m\) is \(|m-r|/r\). The denominator is the exact root, so a stopping test needs a computable upper bound for this ratio.

**N1-NC-04 · Relative midpoint error.** Under the stated hypotheses,
\[
\frac{|m-r|}{r}\le \frac{u-l}{2l}.
\]
*Proof.* The midpoint certificate N1-NE-10 gives \(|m-r|\le(u-l)/2\). Divide by \(r>0\). Then use \(0<l\le r\) and nonnegativity of \((u-l)/2\) to replace \(r\) in the denominator by \(l\). These two inequality steps correspond to the first two lines of the Lean calculation. This argument needs a positive lower endpoint even though the absolute certificate only needs ordering.

**Lean 4 · N1-NC-04**

~~~lean
theorem midpoint_relative_error (l r u : ℝ) (hl : 0 < l) (hlr : l ≤ r) (hru : r ≤ u) :
    |(l + u) / 2 - r| / r ≤ (u - l) / (2 * l) := by
  have hr := lt_of_lt_of_le hl hlr
  have hw : 0 ≤ (u - l) / 2 := by linarith only [hlr, hru]
  calc
    _ ≤ ((u - l) / 2) / r :=
      div_le_div_of_nonneg_right (midpoint_error l r u hlr hru) hr.le
    _ ≤ ((u - l) / 2) / l := by
      apply (div_le_div_iff₀ hr hl).2
      exact mul_le_mul_of_nonneg_left hlr hw
    _ = _ := by field_simp [ne_of_gt hl]
~~~

**N1-NC-05 · Relative stopping rule.** For a tolerance \(\tau\ge0\), test \(u-l\le 2l\tau\). If the test succeeds, the returned midpoint has relative error at most \(\tau\). Indeed, divide the test inequality by \(2l>0\) and apply N1-NC-04. The check is valid in exact arithmetic. A floating-point implementation would first have to justify that its stored endpoints enclose the root.

**Lean 4 · N1-NC-05**

~~~lean
theorem stop_with_relative_midpoint (l r u tolerance : ℝ) (hl : 0 < l)
    (hlr : l ≤ r) (hru : r ≤ u) (hwidth : u - l ≤ 2 * l * tolerance) :
    |(l + u) / 2 - r| / r ≤ tolerance := by
  have htwo : 0 < 2 * l := mul_pos (by norm_num) hl
  exact (midpoint_relative_error l r u hl hlr hru).trans
    ((div_le_iff₀ htwo).2 (hwidth.trans_eq (mul_comm (2 * l) tolerance)))
~~~

**N1-NC-06 · Why an absolute test cannot certify the same numerical relative tolerance.** Take \(l=1/10\), \(r=1/5\), and \(u=3/5\). These are positive and in order. The half-width is \(1/4\), so the absolute certificate passes for tolerance \(1/4\). The midpoint is \(7/20\), so the absolute error is \(3/20\) and the relative error is \((3/20)/(1/5)=3/4>1/4\). This counterexample uses a genuine enclosure. It applies to the general midpoint rule and does not require the interval to come from Newton updates.

**Lean 4 · N1-NC-06**

~~~lean
theorem absolute_width_relative_counterexample :
    (0 : ℝ) < 1 / 10 ∧ (1 / 10 : ℝ) ≤ 1 / 5 ∧ (1 / 5 : ℝ) ≤ 3 / 5 ∧
      ((3 / 5 : ℝ) - 1 / 10) / 2 ≤ 1 / 4 ∧
      1 / 4 < |((1 / 10 + 3 / 5) / 2 : ℝ) - 1 / 5| / (1 / 5) := by
  norm_num
~~~

## Problems {#newton-relative-accuracy-problems}

**N1-NC-E1 · ★ Collapsed interval.** For \(l=r=u>0\), calculate the relative error of the midpoint. This checks the case of zero width. See [Solution E1](#newton-relative-accuracy-solution-e1).

- Hint 1. Substitute \(r\) for both endpoints in the midpoint.
- Hint 2. Keep the positive denominator when dividing the final error.

**N1-NC-E2 · ★★ Change units.** Let \(c>0\) and \(l>0\). Prove that the certificate \((u-l)/(2l)\) is unchanged when the endpoints are replaced by \(cl,cu\). See [Solution E2](#newton-relative-accuracy-solution-e2).

- Hint 1. Factor the common scale out of the new width.
- Hint 2. Justify cancellation by checking \(c\ne0\) and \(l\ne0\).

**N1-NC-E3 · ★★★ Certify a fraction of the target length.** Use the two-step bracket from N1-NE-E3 to show that its midpoint has relative error below \(1/30000\) for \(\sqrt7\). See [Solution E3](#newton-relative-accuracy-solution-e3).

- Hint 1. The exact lower endpoint \(336/127\) is positive, which is needed for N1-NC-04.
- Hint 2. Divide the previously computed width \(1/6096\) by twice that lower endpoint. Cancel the common factor \(127\) before comparing fractions.

## Solutions {#newton-relative-accuracy-solutions}

### Solution E1 {#newton-relative-accuracy-solution-e1}

For [N1-NC-E1](#newton-relative-accuracy-problems), the midpoint is \((r+r)/2=r\). The relative error is \(|r-r|/r=0/r=0\). No limiting argument is needed.

**Lean 4 · N1-NC-E1**

~~~lean
theorem zero_width_relative_error (r : ℝ) (_hr : 0 < r) :
    |(r + r) / 2 - r| / r = 0 := by
  have hm : (r + r) / 2 = r := by ring
  rw [hm, sub_self, abs_zero, zero_div]
~~~

### Solution E2 {#newton-relative-accuracy-solution-e2}

For [N1-NC-E2](#newton-relative-accuracy-problems), the new numerator is \(cu-cl=c(u-l)\) and the new denominator is \(2cl=c(2l)\). Both \(c\) and \(2l\) are nonzero. After cancellation the ratio is exactly \((u-l)/(2l)\). The numerical certificate therefore compares lengths in the same units even if the endpoints themselves change.

**Lean 4 · N1-NC-E2**

~~~lean
theorem relative_budget_scale (c l u : ℝ) (hc : 0 < c) (hl : 0 < l) :
    (c * u - c * l) / (2 * (c * l)) = (u - l) / (2 * l) := by
  field_simp [ne_of_gt hc, ne_of_gt hl]
~~~

### Solution E3 {#newton-relative-accuracy-solution-e3}

For [N1-NC-E3](#newton-relative-accuracy-problems), start with N1-NE-12 and apply the nesting theorem once. The endpoint calculations in N1-NE-E3 give \(l=336/127\) and \(u=127/48\), with \(u-l=1/6096\). The ordered bracket and \(l>0\) justify the application of N1-NC-04. Its bound is
\[
\frac{1/6096}{2(336/127)}
=\frac{1}{48\cdot672}
=\frac{1}{32256}
<\frac{1}{30000}.
\]
The cancellation uses \(6096=48\cdot127\), and the last comparison reverses the positive denominators. The bound also explains why the earlier absolute stopping test and the new relative test have different conclusions for the same rational midpoint.

**Lean 4 · N1-NC-E3**

~~~lean
theorem seven_two_step_relative (r : ℝ) (hr : 0 < r) (hs : r ^ 2 = 7) :
    |((336 / 127 + 127 / 48) / 2 : ℝ) - r| / r < 1 / 30000 := by
  have hu := (seven_first_bracket r hr hs).2.2.2
  have h := bracket_step r (8 / 3) hr hu
  rw [hs] at h
  obtain ⟨hv, hl, _⟩ := seven_two_step_stop r hr hs
  rw [hv, hl] at h
  calc
    _ ≤ ((127 / 48 - 336 / 127) / (2 * (336 / 127)) : ℝ) :=
      midpoint_relative_error _ r _ (by norm_num) h.2.1 h.2.2.1
    _ < _ := by norm_num
~~~

# When a Newton computation is guaranteed to stop

A stopping test can tell us that a computed answer is accurate. A termination proof tells us that the test will eventually succeed. We now prove termination for both the absolute and relative midpoint tests, using only the widths and endpoint estimates developed in the preceding lessons.

**Prerequisites.** Positive division, induction, the Archimedean property of the real numbers, and [the enclosure](#guaranteed-accuracy-from-two-newton-endpoints) and [relative accuracy](#quadratic-width-and-relative-accuracy) lessons. Fix \(r>0\), \(a=r^2\), and an initial upper estimate \(u_0\ge r\). Use N1-NE-07 for \(u_n\), N1-NE-01 for \(l_n=L_a(u_n)\), and let \(w_n=u_n-l_n\) denote their difference. These widths are nonnegative by N1-NE-08. A positive starting value below the root can be converted to an upper estimate by a single Newton step (N1-NT-09), before indexing this lesson's brackets. The [nested-endpoints diagram](#guaranteed-accuracy-from-two-newton-endpoints) shows the ordering behind the proof.

**Objectives.** Find an advance bound on the number of updates, derive simultaneous absolute and relative stopping guarantees, and explain when the quadratic estimate improves the global halving estimate. The termination argument uses exact real arithmetic. It provides the mathematical test that a finite-precision implementation would have to certify with its own rounding analysis.

## From halving to a finite budget {#newton-stopping-from-halving-to-a-finite-budget}

**N1-NS-01 · A dyadic comparison.** For each natural number \(n\),
\[
2^{-n}(n+1)\le1,\qquad 2^{-n}=(1/2)^n.
\]
At \(n=0\) the product is \(1\). Suppose it is at most \(1\) at \(n\). Because \(n\ge0\), \((n+2)/2\le n+1\). Multiply by the positive number \(2^{-n}\) and use the induction hypothesis to obtain \(2^{-(n+1)}(n+2)\le2^{-n}(n+1)\le1\). The Lean induction follows the same comparison of successive products. \(\square\)

**Lean 4 · N1-NS-01**

~~~lean
theorem dyadic_linear_budget (n : ℕ) :
    (1 / 2 : ℝ) ^ n * ((n : ℝ) + 1) ≤ 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hfactor : ((n : ℝ) + 1 + 1) / 2 ≤ (n : ℝ) + 1 := by
        linarith only [hn]
      rw [Nat.cast_succ, pow_succ]
      calc
        _ = (1 / 2 : ℝ) ^ n * (((n : ℝ) + 1 + 1) / 2) := by ring
        _ ≤ (1 / 2 : ℝ) ^ n * ((n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hfactor (pow_nonneg (by norm_num) n)
        _ ≤ 1 := ih
~~~

**N1-NS-02 · A sufficient number of steps.** Let \(g\ge0\) be a requested width. If \(w_0\le(n+1)g\), then \(w_n\le g\). Indeed, N1-NE-09 gives \(w_n\le2^{-n}w_0\), and multiplication of the proposed initial bound by \(2^{-n}>0\) gives
\[
w_n\le2^{-n}w_0\le 2^{-n}(n+1)g\le g.
\]
The last comparison uses N1-NS-01 and the nonnegativity of \(g\). This estimate uses a linear condition on the step count to make the existence argument simple. For a numerical budget, use the sharper \(2^{-n}w_0\) directly. \(\square\)

**Lean 4 · N1-NS-02**

~~~lean
theorem iterates_width_at_budget (r u goal : ℝ) (hr : 0 < r) (hru : r ≤ u)
    (hgoal : 0 ≤ goal) (n : ℕ)
    (hbudget : u - lower (r ^ 2) u ≤ ((n : ℝ) + 1) * goal) :
    iterates (r ^ 2) u n - lower (r ^ 2) (iterates (r ^ 2) u n) ≤ goal := by
  calc
    _ ≤ (1 / 2 : ℝ) ^ n * (u - lower (r ^ 2) u) := iterates_width r u hr hru n
    _ ≤ (1 / 2 : ℝ) ^ n * (((n : ℝ) + 1) * goal) :=
      mul_le_mul_of_nonneg_left hbudget (pow_nonneg (by norm_num) n)
    _ = ((1 / 2 : ℝ) ^ n * ((n : ℝ) + 1)) * goal := by rw [mul_assoc]
    _ ≤ 1 * goal := mul_le_mul_of_nonneg_right (dyadic_linear_budget n) hgoal
    _ = goal := one_mul _
~~~

**N1-NS-03 · Attainment of a positive width.** For \(g>0\), there is a natural number \(N\) such that \(w_n\le g\) for every \(n\ge N\). By the Archimedean property, choose \(N>w_0/g\). Then \(w_0/g<n+1\) for every \(n\ge N\). Multiply by the positive \(g\) and apply N1-NS-02. Lean uses Mathlib's Archimedean property for this choice and the separately proved dyadic bound for the convergence estimate. The positivity assumption belongs to the division and witness selection and will be examined in [Exercise N1-NS-E3](#newton-stopping-exercise-n1-ns-e3). \(\square\)

**Lean 4 · N1-NS-03**

~~~lean
theorem eventually_iterates_width (r u goal : ℝ) (hr : 0 < r) (hru : r ≤ u)
    (hgoal : 0 < goal) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      iterates (r ^ 2) u n - lower (r ^ 2) (iterates (r ^ 2) u n) ≤ goal := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((u - lower (r ^ 2) u) / goal)
  refine ⟨N, fun n hn => iterates_width_at_budget r u goal hr hru hgoal.le n ?_⟩
  have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  apply (div_le_iff₀ hgoal).1
  linarith only [hN, hn']
~~~

## One bracket for two error tolerances {#newton-stopping-one-bracket-for-two-error-tolerances}

**N1-NS-04 · A fixed positive lower bound.** For every \(n\), \(l_n\ge l_0\). At \(n=0\) this is equality. For the induction step, N1-NE-05 gives \(l_n\le l_{n+1}\) and transitivity proves \(l_0\le l_{n+1}\). The initial bound is positive because \(a=r^2>0\) and \(u_0\ge r>0\). Thus later lower endpoints never approach zero. \(\square\)

**Lean 4 · N1-NS-04**

~~~lean
theorem iterates_lower_ge_initial (r u : ℝ) (hr : 0 < r) (hru : r ≤ u) (n : ℕ) :
    lower (r ^ 2) u ≤ lower (r ^ 2) (iterates (r ^ 2) u n) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
      let v := iterates (r ^ 2) u n
      have hrv : r ≤ v := (iterates_enclose r u hr hru n).2
      exact ih.trans (bracket_step r v hr hrv).1
~~~

**N1-NS-05 · Simultaneous stopping.** Given positive absolute tolerance \(\varepsilon\) and positive relative tolerance \(\delta\), there is a natural number \(N\) such that every \(n\ge N\) returns a midpoint \(m_n=(l_n+u_n)/2\) satisfying
\[
|m_n-r|\le\varepsilon,\qquad \frac{|m_n-r|}{r}\le\delta.
\]

*Proof.* The absolute stopping test needs \(w_n\le2\varepsilon\). The relative test needs \(w_n\le 2l_n\delta\). Use the initial lower endpoint to pick a single positive width goal
\[
g=\min(2\varepsilon,\,2l_0\delta).
\]
Its two arguments are positive, so N1-NS-03 supplies an index \(N\) from which \(w_n\le g\). By the minimum property, \(w_n\le 2\varepsilon\) and \(w_n\le2l_0\delta\). Multiplication of \(l_0\le l_n\) by \(2\delta>0\) gives \(2l_0\delta\le2l_n\delta\), and \(l_n\ge l_0>0\). Apply N1-NE-11 and N1-NC-05 with the enclosure \(l_n\le r\le u_n\). In Lean, the witnesses and both comparisons appear before the separate calls to the stopping lemmas. \(\square\)

For computation, keep applying the update until the two certificate inequalities hold. The proof guarantees that this first passing index exists. The coefficients in the width goal use only the positive target and initial estimate. The true root is used in the correctness proof and need not be supplied to the stopping test.

**Lean 4 · N1-NS-05**

~~~lean
theorem eventually_newton_midpoint (r u absolute relative : ℝ)
    (hr : 0 < r) (hru : r ≤ u) (habs : 0 < absolute) (hrel : 0 < relative) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      let v := iterates (r ^ 2) u n
      let l := lower (r ^ 2) v
      |(l + v) / 2 - r| ≤ absolute ∧ |(l + v) / 2 - r| / r ≤ relative := by
  have hu := lt_of_lt_of_le hr hru
  have hinit : 0 < lower (r ^ 2) u := div_pos (pow_pos hr 2) hu
  have htwo : (0 : ℝ) < 2 := by norm_num
  let goal := min (2 * absolute) (2 * lower (r ^ 2) u * relative)
  have hgoal : 0 < goal := lt_min (mul_pos htwo habs) (mul_pos (mul_pos htwo hinit) hrel)
  obtain ⟨N, hN⟩ := eventually_iterates_width r u goal hr hru hgoal
  refine ⟨N, ?_⟩
  intro n hn
  dsimp only
  let v := iterates (r ^ 2) u n
  let l := lower (r ^ 2) v
  have hold : lower (r ^ 2) u ≤ l := iterates_lower_ge_initial r u hr hru n
  have hw : v - l ≤ goal := hN n hn
  obtain ⟨hl, hv⟩ := iterates_enclose r u hr hru n
  have ha : v - l ≤ 2 * absolute := hw.trans (min_le_left _ _)
  have hbase : 2 * lower (r ^ 2) u * relative ≤ 2 * l * relative :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hold htwo.le) hrel.le
  have hb : v - l ≤ 2 * l * relative := (hw.trans (min_le_right _ _)).trans hbase
  exact ⟨stop_with_midpoint l r v absolute hl hv ha,
    stop_with_relative_midpoint l r v relative (hinit.trans_le hold) hl hv hb⟩
~~~

## What the quadratic bound improves {#newton-stopping-what-the-quadratic-bound-improves}

**N1-NS-06 · A narrow bracket gains a factor of four.** If the current width \(w=u-l\) satisfies \(w\le l\), then the next width is at most \(w/4\). To see this, multiply \(w\le l\) by \(w\ge0\) to get \(w^2\le wl\). The bound N1-NC-02 gives \(w_{\mathrm{next}}\le w^2/(4l)\le wl/(4l)=w/4\), using \(l>0\) to divide and cancel. The proof applies to a collapsed bracket as well. If the width is still large compared to the lower endpoint, the earlier halving estimate supplies the global guarantee. [Exercise N1-NS-E2](#newton-stopping-exercise-n1-ns-e2) establishes that the narrow-bracket hypothesis persists. \(\square\)

**Lean 4 · N1-NS-06**

~~~lean
theorem width_quarters_of_narrow (r u : ℝ) (hr : 0 < r) (hru : r ≤ u)
    (hnarrow : u - lower (r ^ 2) u ≤ lower (r ^ 2) u) :
    step (r ^ 2) u - lower (r ^ 2) (step (r ^ 2) u) ≤
      (u - lower (r ^ 2) u) / 4 := by
  let l := lower (r ^ 2) u
  let w := u - l
  have hl : 0 < l := div_pos (pow_pos hr 2) (hr.trans_le hru)
  have hw : 0 ≤ w := sub_nonneg.mpr ((lower_le_root r u hr hru).trans hru)
  have hfour : 0 < 4 * l := mul_pos (by norm_num) hl
  have hsquare : w ^ 2 ≤ w * l := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left hnarrow hw
  calc
    _ ≤ w ^ 2 / (4 * l) := enclosure_width_budget r u hr hru
    _ ≤ w / 4 := (div_le_iff₀ hfour).2 (by nlinarith only [hsquare])
~~~

**N1-NS-07 · Worked example with two accuracy requirements.** Certify an approximation of the positive root of \(2\) with \(\varepsilon=1/400\) and \(\delta=1/560\), starting from \(u_0=3/2\). If the root exceeded \(3/2\), both \(r-3/2\) and \(r+3/2\) would be positive. Their product equals \(r^2-9/4=-1/4\), a contradiction. Hence \(u_0\ge r\). Here are the exact endpoints.

| Step | Lower endpoint | Upper endpoint | Width |
| --- | ---: | ---: | ---: |
| 0 | \(2/(3/2)=4/3\) | \(3/2\) | \(1/6\) |
| 1 | \(2/(17/12)=24/17\) | \((3/2+4/3)/2=17/12\) | \(1/204\) |

Enclosure follows from N1-NE-05. The midpoint of the second row has absolute certificate \(w_1/2=1/408\le1/400\), and relative certificate \(w_1/(2l_1)=1/576\le1/560\). The exact comparisons can all be made by positive cross multiplication. The code checks the endpoint calculations and applies the two previously proved stopping lemmas. The first row shows a useful distinction: it supplies an enclosure, while its width alone is too large to certify the requested midpoint accuracy by these tests. A failed certificate leaves the actual error undecided. \(\square\)

**Lean 4 · N1-NS-07**

~~~lean
theorem two_one_step_both_certificates (r : ℝ) (hr : 0 < r) (hs : r ^ 2 = 2) :
    (3 / 2 : ℝ) - lower 2 (3 / 2) = 1 / 6 ∧
    lower 2 (17 / 12) = 24 / 17 ∧
    (17 / 12 : ℝ) - 24 / 17 = 1 / 204 ∧
    (1 / 204 : ℝ) / 2 = 1 / 408 ∧
    (1 / 204 : ℝ) / (2 * (24 / 17)) = 1 / 576 ∧
    (2 * (1 / 400) : ℝ) < 1 / 6 ∧
    (2 * (4 / 3) * (1 / 560) : ℝ) < 1 / 6 ∧
    |((24 / 17 + 17 / 12) / 2 : ℝ) - r| ≤ 1 / 400 ∧
    |((24 / 17 + 17 / 12) / 2 : ℝ) - r| / r ≤ 1 / 560 := by
  have hu : r ≤ (3 / 2 : ℝ) := by
    by_contra h
    have hlt : (3 / 2 : ℝ) < r := lt_of_not_ge h
    have hp := mul_pos (sub_pos.mpr hlt)
      (show 0 < r + 3 / 2 by linarith only [hr])
    nlinarith only [hp, hs]
  have hb := bracket_step r (3 / 2) hr hu
  rw [hs, two_steps_first] at hb
  have hl : lower 2 (17 / 12) = 24 / 17 := by norm_num [lower]
  rw [hl] at hb
  refine ⟨by norm_num [lower], hl, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, ?_⟩
  · exact stop_with_midpoint _ r _ _ hb.2.1 hb.2.2.1 (by norm_num)
  · exact stop_with_relative_midpoint _ r _ _ (by norm_num) hb.2.1 hb.2.2.1 (by norm_num)
~~~

## Exercises {#newton-stopping-exercises}

### Exercise N1-NS-E1 {#newton-stopping-exercise-n1-ns-e1}

★ · Boundary case. If the initial upper estimate equals \(r>0\), prove that the step-zero midpoint has absolute and relative errors both equal to zero. Use N1-NE-E1 rather than running an update.

*Hint 1.* Find the lower endpoint at step zero.

*Hint 2.* Substitute both endpoints before evaluating the absolute value.

[Solution N1-NS-E1](#newton-stopping-solution-n1-ns-e1)

### Exercise N1-NS-E2 {#newton-stopping-exercise-n1-ns-e2}

★★ · Invariant. Prove that if an upper bracket for \(r>0\) has width at most its lower endpoint, its next bracket also has width at most its own lower endpoint.

*Hint 1.* The next width is at most a quarter of the current width by N1-NS-06.

*Hint 2.* Use N1-NE-05 to compare the lower endpoints.

[Solution N1-NS-E2](#newton-stopping-solution-n1-ns-e2)

### Exercise N1-NS-E3 {#newton-stopping-exercise-n1-ns-e3}

★★★ · Necessity of a hypothesis. Starting with \(u_0>r>0\), prove by induction that \(u_n>r\) at every finite index. Deduce \(w_n>0\) for every \(n\) and explain why a zero width goal cannot be promised by N1-NS-03.

*Hint 1.* Use the exact upper error formula N1-NT-08. When is its numerator strictly positive?

*Hint 2.* Combine strict upper comparison with the weak lower comparison in N1-NE-08.

[Solution N1-NS-E3](#newton-stopping-solution-n1-ns-e3)

## Solutions {#newton-stopping-solutions}

### Solution N1-NS-E1 {#newton-stopping-solution-n1-ns-e1}

The upper endpoint is \(r\) because \(u_0\) is the initial estimate. The lower endpoint is \(r\) by N1-NE-E1. Their midpoint is \((r+r)/2=r\), giving absolute error \(0\). The relative error is \(0/r=0\), with nonzero denominator because \(r>0\). Thus the first certificate is already exact. \(\square\)

[Back to Exercise N1-NS-E1](#newton-stopping-exercise-n1-ns-e1)

**Lean 4 · N1-NS-E1**

~~~lean
theorem initial_exact_root_midpoint (r : ℝ) (hr : 0 < r) :
    |(lower (r ^ 2) (iterates (r ^ 2) r 0) + iterates (r ^ 2) r 0) / 2 - r| = 0 ∧
    |(lower (r ^ 2) (iterates (r ^ 2) r 0) + iterates (r ^ 2) r 0) / 2 - r| / r = 0 := by
  have hl := (bracket_at_root r hr).1
  change |(lower (r ^ 2) r + r) / 2 - r| = 0 ∧
    |(lower (r ^ 2) r + r) / 2 - r| / r = 0
  rw [hl]
  have hm : (r + r) / 2 = r := by ring
  simp [hm]
~~~

### Solution N1-NS-E2 {#newton-stopping-solution-n1-ns-e2}

Write \(w,l\) for the old width and lower endpoint and \(w',l'\) for the new ones. Since \(w\ge0\), the estimate in N1-NS-06 gives \(w'\le w/4\le w\). The hypothesis gives \(w\le l\) and the enclosure nesting gives \(l\le l'\). Consequently \(w'\le l'\). This shows that the condition can be used again after taking the next step. \(\square\)

[Back to Exercise N1-NS-E2](#newton-stopping-exercise-n1-ns-e2)

**Lean 4 · N1-NS-E2**

~~~lean
theorem narrow_bracket_persists (r u : ℝ) (hr : 0 < r) (hru : r ≤ u)
    (hnarrow : u - lower (r ^ 2) u ≤ lower (r ^ 2) u) :
    step (r ^ 2) u - lower (r ^ 2) (step (r ^ 2) u) ≤
      lower (r ^ 2) (step (r ^ 2) u) := by
  have hbox := bracket_step r u hr hru
  have hw := width_quarters_of_narrow r u hr hru hnarrow
  have hle : lower (r ^ 2) u ≤ u := (lower_le_root r u hr hru).trans hru
  linarith only [hbox.1, hw, hle, hnarrow]
~~~

### Solution N1-NS-E3 {#newton-stopping-solution-n1-ns-e3}

The initial strict comparison is assumed. Suppose \(u_n>r>0\). The difference \(u_n-r\) is positive, so its square is positive. Since \(2u_n>0\), N1-NT-08 gives \(u_{n+1}-r=(u_n-r)^2/(2u_n)>0\). This proves \(u_n>r\) at all finite indices by induction. The weak comparison \(l_n\le r\) now gives \(l_n\le r<u_n\), hence \(w_n=u_n-l_n>0\). Therefore a width-based test with zero goal need not succeed at any finite step, even though arbitrarily small positive width goals are attainable. \(\square\)

[Back to Exercise N1-NS-E3](#newton-stopping-exercise-n1-ns-e3)

**Lean 4 · N1-NS-E3**

~~~lean
theorem strict_upper_iterate (r u : ℝ) (hr : 0 < r) (hru : r < u) (n : ℕ) :
    r < iterates (r ^ 2) u n := by
  induction n with
  | zero => exact hru
  | succ n ih =>
      let v := iterates (r ^ 2) u n
      have hv : 0 < v := hr.trans ih
      change r < step (r ^ 2) v
      apply sub_pos.mp
      rw [error_identity r v (ne_of_gt hv)]
      exact div_pos (pow_pos (sub_pos.mpr ih) 2) (mul_pos (by norm_num) hv)
~~~

~~~lean
theorem strictly_positive_iterate_width (r u : ℝ) (hr : 0 < r) (hru : r < u) (n : ℕ) :
    0 < iterates (r ^ 2) u n - lower (r ^ 2) (iterates (r ^ 2) u n) := by
  have hlow := (iterates_enclose r u hr hru.le n).1
  exact sub_pos.mpr (hlow.trans_lt (strict_upper_iterate r u hr hru n))
~~~
