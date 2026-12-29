import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option doc.verso true
set_option doc.verso.suggestions false

open Finset

namespace UncertaintyQuantification

/-!
# Uncertainty Quantification

**Propagation, sensitivity and posterior error**

A surrogate solver may be accurate on average and unreliable for the particular quantity driving a decision. This volume tracks where an error enters a calculation and which numerical summaries survive its propagation.

## A route through the proofs

The catalogue preparation is C10, C13. Read each argument first with the formulas alone. Then match its hypotheses with the variables in the Lean declaration. The symbol ℝ means the real numbers. The term Fintype records a finite indexing type. A proof beginning with intro names inputs and assumptions. The tactic rw applies an equality, and simp simplifies with a collection of rules. The lines following by belong to the proof.

This working edition checks the named results at their stated scope. Questions in the research discussion are invitations to investigate. Cited papers supply context for further study.

# 1. An uncertain input and a deterministic calculation

## A small model of a large computation

A field engineer has several plausible conductivity fields for a component. A numerical solver maps each field to a temperature. The engineer needs the mean temperature, the chance of crossing a critical threshold and the likely change in these answers after observing a sensor. One decision can therefore involve three kinds of approximation. A finite collection of fields describes uncertain inputs. A mesh or reduced model approximates the governing equation. An integration rule turns the outputs into a report.

Begin with the input law held fixed. Let $`X` be an arbitrary finite set of scenarios, let $`w_x` be their weights, and let $`f_x` be a scalar output. The linear functional used throughout the book is

$$`M_w(f)=\sum_{x\in X}w_xf_x.`
-/

noncomputable def mean {X : Type*} [Fintype X] (w f : X → ℝ) : ℝ :=
  ∑ x, w x * f x

/-!
A probability law has $`w_x\ge0` and $`\sum_x w_x=1`. A quadrature rule may use negative weights. Several identities below apply to both kinds of rule. We mark exactly where a sign or normalization is used. In particular the finite law can be the model itself, or a discretization of another law. In the latter interpretation an additional discretization estimate is needed to return to the original model.

## The algebra behind propagation

When weights sum to one, integrating a constant leaves it unchanged. Pull the constant through the sum and multiply by the total weight. A code that reports a different value for a constant has a normalization or scaling problem.
-/

theorem constant_mean {X : Type*} [Fintype X] (w : X → ℝ) (c : ℝ)
    (h : ∑ x, w x = 1) : mean w (fun _ => c) = c := by
  unfold mean
  rw [← sum_mul, h, one_mul]

/-!
Integration respects addition. Distribute each weight across the two summands and regroup. A surrogate plus a correction can therefore be integrated in two separate calculations, provided both use the same linear functional.
-/

theorem mean_add {X : Type*} [Fintype X] (w f g : X → ℝ) :
    mean w (fun x => f x + g x) = mean w f + mean w g := by
  simp only [mean, mul_add, sum_add_distrib]

/-!
It also respects subtraction. The proof is termwise distribution followed by subtraction of the two sums. This will let us treat an error in a reported mean as a mean of errors.
-/

theorem mean_sub {X : Type*} [Fintype X] (w f g : X → ℝ) :
    mean w (fun x => f x - g x) = mean w f - mean w g := by
  simp only [mean, mul_sub, sum_sub_distrib]

/-!
Scaling all outputs by a common real factor scales the integral by the same factor. Commute the scalar with each scenario weight and then pull it outside the sum. These three linearity rules require neither positivity nor normalization.
-/

theorem mean_scale {X : Type*} [Fintype X] (w f : X → ℝ) (c : ℝ) :
    mean w (fun x => c * f x) = c * mean w f := by
  unfold mean
  rw [mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

/-!
## The missing ingredient in a certificate

If $`f_x\le g_x` at every scenario and the weights are nonnegative, then $`M_w(f)\le M_w(g)`. Multiplication by each weight preserves the inequality. Adding the products gives the claim. A rule with a negative coefficient can reverse an inequality localized at that coefficient, so the sign hypothesis is substantive.
-/

theorem mean_le {X : Type*} [Fintype X] (w f g : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (h : ∀ x, f x ≤ g x) : mean w f ≤ mean w g := by
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)

/-!
In particular, the mean of a nonnegative function under nonnegative weights is nonnegative. Every product being summed is nonnegative. This elementary observation will carry squared residuals and conditional variances through several layers of computation.
-/

theorem mean_nonneg {X : Type*} [Fintype X] (w f : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hf : ∀ x, 0 ≤ f x) : 0 ≤ mean w f := by
  exact sum_nonneg fun i _ => mul_nonneg (hw i) (hf i)

/-!
For the absolute error, apply the finite triangle inequality to the weighted sum. Each term satisfies $`|w_x f_x|=w_x|f_x|` by the sign condition. Consequently

$$`|M_w(f)|\le M_w(|f|).`
-/

theorem mean_abs {X : Type*} [Fintype X] (w f : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) : |mean w f| ≤ mean w (fun x => |f x|) := by
  unfold mean
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [abs_mul, abs_of_nonneg (hw i)]

/-!
## Why signed quadrature needs a different estimate

**Exercise.** Is positivity really necessary for order preservation? Take a two-point integration rule with weights $`-1,2`. They sum to one. Place unit response on the negative-weight point and zero elsewhere. This response dominates zero pointwise but its reported mean is negative.
-/

theorem signed_counterexample :
    let w := fun b : Bool => if b then (-1 : ℝ) else 2
    let f := fun b : Bool => if b then (1 : ℝ) else 0
    (∑ i, w i) = 1 ∧ (∀ i, 0 ≤ f i) ∧ mean w f < 0 := by
  norm_num [mean, Fintype.sum_bool, Bool.forall_bool]

/-!
For signed weights one can still certify a discrepancy. Combine the means by subtraction, apply the finite triangle inequality, and take absolute values of both factors in each term. If $`r_i` bounds each pointwise error, the resulting certificate is $`\sum_i|w_i|r_i`.
-/

theorem signed_propagation {X : Type*} [Fintype X] (w f g r : X → ℝ)
    (h : ∀ i, |f i - g i| ≤ r i) :
    |mean w f - mean w g| ≤ mean (fun i => |w i|) r := by
  rw [← mean_sub]
  unfold mean
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

/-!
## Solved problem on local error estimates

Suppose the solver returns $`g_x` and certifies $`|f_x-g_x|\le r_x` separately for every scenario. Must the engineer report the largest of all radii? The preceding three arguments give the more discriminating certificate

$$`|M_w(f)-M_w(g)|\le M_w(r).`

First combine the two means by subtraction. Move the absolute value inside as an upper bound and invoke order preservation. A large radius at a scenario with tiny weight now contributes only in proportion to that weight. The certificate measures solver error relative to this fixed scenario law.
-/

theorem propagate {X : Type*} [Fintype X] (w f g r : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hr : ∀ x, |f x - g x| ≤ r x) :
    |mean w f - mean w g| ≤ mean w r := by
  rw [← mean_sub]
  exact (mean_abs _ _ hw).trans (mean_le _ _ _ hw hr)

/-!
# 2. Variance, prediction and the range of a response

## A constant prediction is a decision

Imagine replacing every expensive temperature solve by one reported number $`c`. The expected squared discrepancy of this decision is

$$`R(c)=M_w((f-c)^2).`
-/

noncomputable def risk {X : Type*} [Fintype X] (w f : X → ℝ) (c : ℝ) : ℝ :=
  mean w fun x => (f x - c)^2

/-!
Variance uses the mean as the predictor. Denote it by $`V_w(f)=R(M_w(f))`. This definition is well suited to nonnegativity and error analysis. A second description in terms of raw moments will be convenient for algebra.
-/

noncomputable def variance {X : Type*} [Fintype X] (w f : X → ℝ) : ℝ :=
  risk w f (mean w f)

/-!
Assume the weights sum to one. Expand the square at each scenario and use linearity and the constant rule to obtain

$$`R(c)=M_w(f^2)-2cM_w(f)+c^2.`

The final term would contain the total weight without normalization. This is why one should normalize a collection of simulation weights before using familiar moment identities.
-/

theorem risk_expansion {X : Type*} [Fintype X] (w f : X → ℝ) (c : ℝ)
    (h : ∑ x, w x = 1) :
    risk w f c = mean w (fun x => (f x)^2) - 2*c*mean w f + c^2 := by
  calc
    _ = mean w (fun x => (f x)^2 - (2*c) * f x + c^2) := by
      unfold risk mean
      apply sum_congr rfl
      intro i _
      dsimp only
      ring
    _ = _ := by rw [mean_add, mean_sub, mean_scale, constant_mean w _ h]

/-!
Putting $`c=M_w(f)` cancels one of the two copies of the squared mean, giving $`V_w(f)=M_w(f^2)-M_w(f)^2`. The two terms on the right can be close. For finite precision calculations it can be preferable to work directly with centered differences.
-/

theorem variance_moment {X : Type*} [Fintype X] (w f : X → ℝ)
    (h : ∑ x, w x = 1) :
    variance w f = mean w (fun x => (f x)^2) - (mean w f)^2 := by
  unfold variance
  rw [risk_expansion w f _ h]
  ring

/-!
## What is lost by shifting the center?

Subtract the raw moment formula for the variance from the formula for $`R(c)`. The remaining polynomial is a square.

$$`R(c)=V_w(f)+(M_w(f)-c)^2.`
-/

theorem bias_variance {X : Type*} [Fintype X] (w f : X → ℝ) (c : ℝ)
    (h : ∑ x, w x = 1) :
    risk w f c = variance w f + (mean w f - c)^2 := by
  rw [risk_expansion _ _ _ h, variance_moment _ _ h]
  ring

/-!
If $`c` differs from the mean, the square is strictly positive. Thus the mean uniquely minimizes risk among constant predictions. This conclusion is algebraic and uses only the normalization condition.
-/

theorem best_constant {X : Type*} [Fintype X] (w f : X → ℝ) (c : ℝ)
    (h : ∑ x, w x = 1) (hc : c ≠ mean w f) :
    variance w f < risk w f c := by
  rw [bias_variance _ _ _ h]
  exact lt_add_of_pos_right _ (sq_pos_of_ne_zero (sub_ne_zero.mpr hc.symm))

/-!
For nonnegative weights the variance itself is nonnegative, since its defining integrand is a square. This separate assertion requires positivity of the integration rule. It provides a quick diagnostic for variance calculations based on general quadrature formulas.
-/

theorem variance_nonneg {X : Type*} [Fintype X] (w f : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) : 0 ≤ variance w f := by
  exact mean_nonneg w _ hw (fun _ => sq_nonneg _)

/-!
## Solved problem with only a range certificate

Suppose physical constraints guarantee $`a\le f_x\le b` in all scenarios. How large can the variance be? Predict the midpoint $`m=(a+b)/2`. At each scenario the squared error is at most $`(b-a)^2/4`. To check this, subtract the square from the proposed bound. The difference factors as $`(f_x-a)(b-f_x)`, which is nonnegative.

Average the pointwise inequality using nonnegative normalized weights. The midpoint risk is at most $`(b-a)^2/4`, and the variance is at most the midpoint risk by the square decomposition. This gives a certificate before running any simulation. It may be loose when most scenarios cluster tightly.
-/

theorem range_variance {X : Type*} [Fintype X] (w f : X → ℝ) (a b : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1)
    (h : ∀ i, a ≤ f i ∧ f i ≤ b) :
    variance w f ≤ (b-a)^2/4 := by
  have hb : risk w f ((a+b)/2) ≤ (b-a)^2/4 := by
    apply le_trans _ (constant_mean w ((b-a)^2/4) hs).le
    apply mean_le w _ _ hw
    intro i
    linarith [mul_nonneg (sub_nonneg.mpr (h i).1) (sub_nonneg.mpr (h i).2)]
  rw [bias_variance _ _ _ hs] at hb
  linarith [sq_nonneg (mean w f - (a+b)/2)]

/-!
## An extremal distribution

**Exercise.** Can a smaller universal factor replace the quarter in the range bound? Assign equal masses to the two endpoints. The mean is their midpoint and both squared deviations equal the proposed bound. In particular a strict improvement fails whenever the endpoints differ.
-/

theorem range_attained (a b : ℝ) :
    variance (fun _ : Bool => (1/2 : ℝ)) (fun i => if i then a else b) =
      (b-a)^2/4 := by
  simp only [variance, risk, mean, Fintype.sum_bool, Bool.false_eq_true,
    ↓reduceIte]
  ring

/-!
# 3. Thresholds turn small errors into large changes

## An event is an integrated indicator

A mean is a smooth summary of the scenario outputs. A threshold event asks a different question. Fix a predicate $`P` on scenarios and define its mass as the integral of the indicator taking value one when $`P` holds and zero otherwise. Write this mass as $`P_w(P)`. The definition uses classical case distinction, so it supplies a mathematical object even when a predicate is difficult to decide computationally.
-/

noncomputable def event {X : Type*} [Fintype X] (w : X → ℝ) (P : X → Prop) : ℝ :=
  by classical exact mean w (fun i => if P i then 1 else 0)

/-!
For a nonnegative output and threshold $`r>0`, the event of reaching $`r` has mass at most $`M_w(f)/r`. Pointwise, the threshold times the indicator is either zero, in which case nonnegativity suffices, or $`r`, in which case membership supplies the inequality. Integrate and divide by the positive threshold. This is the finite form of Markov's inequality.
-/

theorem markov {X : Type*} [Fintype X] (w f : X → ℝ) (r : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hf : ∀ x, 0 ≤ f x) (hr : 0 < r) :
    event w (fun x => r ≤ f x) ≤ mean w f / r := by
  rw [le_div_iff₀ hr, mul_comm]
  unfold event
  rw [← mean_scale]
  apply mean_le w _ _ hw
  intro x
  dsimp only
  split
  · simpa using (by assumption : r ≤ f x)
  · simpa using hf x

/-!
Apply that inequality to the nonnegative squared deviation $`(f-M_w(f))^2` with threshold $`r^2`. Since $`r>0`, comparing absolute deviation with $`r` is equivalent to comparing the squared deviation with $`r^2`. The mean of the squared deviation is the variance. We obtain the two-sided Chebyshev bound

$$`P_w(|f-M_w(f)|\ge r)\le V_w(f)/r^2.`
-/

theorem chebyshev {X : Type*} [Fintype X] (w f : X → ℝ) (r : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hr : 0 < r) :
    event w (fun x => r ≤ |f x - mean w f|) ≤ variance w f / r^2 := by
  have he : (fun x => r ≤ |f x - mean w f|) =
      (fun x => r^2 ≤ (f x - mean w f)^2) := by
    funext i
    apply propext
    rw [← sq_abs (f i - mean w f), sq_le_sq₀ hr.le (abs_nonneg _)]
  rw [he]
  exact markov w _ _ hw (fun _ => sq_nonneg _) (sq_pos_of_pos hr)

/-!
## A bracket computed from the surrogate

Suppose the solver produces $`g` with $`|f_x-g_x|\le\varepsilon` in every scenario. For a safety threshold $`s`, a surrogate response at least $`s+\varepsilon` certifies that the truth reaches $`s`. Conversely, any actual crossing forces the surrogate to reach at least $`s-\varepsilon`. These are inclusions of events. Order the indicators and integrate with nonnegative weights to obtain

$$`P_w(g\ge s+\varepsilon)\le P_w(f\ge s)\le P_w(g\ge s-\varepsilon).`
-/

theorem crossing_bracket {X : Type*} [Fintype X] (w f g : X → ℝ) (s ε : ℝ)
    (hw : ∀ i, 0 ≤ w i) (h : ∀ i, |f i - g i| ≤ ε) :
    event w (fun i => s+ε ≤ g i) ≤ event w (fun i => s ≤ f i) ∧
    event w (fun i => s ≤ f i) ≤ event w (fun i => s-ε ≤ g i) := by
  constructor <;> unfold event <;> apply mean_le w _ _ hw <;> intro i <;>
    dsimp only <;> split <;> split <;>
    linarith [(abs_le.mp (h i)).1, (abs_le.mp (h i)).2]

/-!
This bracket is implementable without a density assumption. It suggests a refinement rule. Spend expensive solves near the threshold, where the two indicators disagree. A large error allowance far from the threshold can be harmless to a particular decision.

## Solved problem on discontinuity

Can a small uniform output error alone guarantee that the estimated and actual crossing probabilities are close? Use a single scenario of unit weight, threshold zero and any $`\varepsilon>0`. Let the true response be $`\varepsilon/2` and the surrogate be $`-\varepsilon/2`. The difference has magnitude $`\varepsilon`, but the two indicators disagree. Every bit of probability mass can switch sides even at arbitrarily small error. The formal witness checks the distance and both sign conditions.
-/

theorem rare_crossing (ε : ℝ) (h : 0 < ε) :
    |ε/2 - (-ε/2)| ≤ ε ∧ 0 ≤ ε/2 ∧ ¬ 0 ≤ -ε/2 := by
  rw [abs_of_pos (by linarith : 0 < ε/2 - (-ε/2))]
  exact ⟨by linarith, by linarith, by linarith⟩

/-!
The preceding sign calculation also yields the full probability statement. Give the single scenario mass one. The true event contains the entire space and the surrogate event is empty, so their probabilities differ by one.
-/

theorem crossing_discontinuity (ε : ℝ) (he : 0 < ε) :
    event (fun _ : Unit => 1) (fun _ => 0 ≤ ε/2) -
      event (fun _ : Unit => 1) (fun _ => 0 ≤ -ε/2) = 1 := by
  have h := rare_crossing ε he
  simp [event, mean, h.2.1, h.2.2]

/-!
## A certificate from mean square alone

A uniform bound may be expensive to establish. Fix a margin $`r>0`. At a scenario where $`|g-s|>r` and $`|f-g|<r`, both outputs must fall on the same side of the threshold. Consequently the difference of the two indicators in absolute value is bounded by the sum of two indicators. The first records the band $`|g-s|\le r`. The second records $`|f-g|\ge r`. The strict inequalities in the complement keep all ties safe.
-/

theorem pointwise_crossing (x y s r : ℝ) :
    |(if s ≤ x then (1 : ℝ) else 0) - (if s ≤ y then 1 else 0)| ≤
      (if |y-s| ≤ r then 1 else 0) + (if r ≤ |x-y| then 1 else 0) := by
  by_cases hb : |y-s| ≤ r
  · simp only [ite_eq_left hb]
    split_ifs <;> norm_num
  by_cases he : r ≤ |x-y|
  · simp only [ite_eq_right hb, ite_eq_left he]
    split_ifs <;> norm_num
  obtain ⟨hl, hu⟩ := abs_lt.mp (lt_of_not_ge he)
  have hi : s ≤ x ↔ s ≤ y := by
    constructor
    · intro h
      by_contra hn
      exact hb (abs_le.mpr ⟨by linarith, by linarith⟩)
    · intro h
      by_contra hn
      exact hb (abs_le.mpr ⟨by linarith, by linarith⟩)
  simp [hb, he, hi]

/-!
Move the absolute value inside the mean and integrate that pointwise inequality. The large-error event is the event that the squared error reaches $`r^2`. Applying Markov's inequality bounds its mass by the mean squared error divided by $`r^2`. The first term uses only the surrogate and can be recomputed for different choices of the margin.
-/

theorem crossing_mse {X : Type*} [Fintype X] (w f g : X → ℝ) (s r : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hr : 0 < r) :
    |event w (fun i => s ≤ f i) - event w (fun i => s ≤ g i)| ≤
      event w (fun i => |g i - s| ≤ r) + mean w (fun i => (f i-g i)^2)/r^2 := by
  have he : (fun i => r ≤ |f i-g i|) = (fun i => r^2 ≤ (f i-g i)^2) := by
    funext i
    apply propext
    rw [← sq_abs (f i - g i), sq_le_sq₀ hr.le (abs_nonneg _)]
  have h : event w (fun i => r ≤ |f i-g i|) ≤
      mean w (fun i => (f i-g i)^2)/r^2 := by
    rw [he]
    exact markov w _ _ hw (fun _ => sq_nonneg _) (sq_pos_of_pos hr)
  apply le_trans _ (add_le_add le_rfl h)
  unfold event
  rw [← mean_sub, ← mean_add]
  apply (mean_abs _ _ hw).trans
  apply mean_le _ _ _ hw
  intro i
  exact pointwise_crossing (f i) (g i) s r

/-!
# 4. Certifying a forward solver

## A variational equation in one scenario

Fix one uncertain input. The forward problem asks for a state $`u` such that $`A(u,t)=F(t)` for every test state $`t`. For example, in a discretized elliptic problem $`A(u,t)` may be the test vector paired with the stiffness matrix times the state, while $`F(t)` pairs it with the load. Let $`v` be an approximate state. Its residual is the functional

$$`R_v(t)=F(t)-A(v,t).`
-/

noncomputable def residual {V : Type*} (A : V → V → ℝ) (F : V → ℝ)
    (v t : V) : ℝ := F t - A v t

/-!
For the error $`e=u-v`, assume $`A` respects subtraction in its first argument. Substituting the exact equation into the residual gives $`R_v(t)=A(e,t)`. This identity lets us infer something about the unknown error by evaluating a known residual. The abstract proof needs only a subtraction operation on states and the displayed identities. A Hilbert-space construction of a solution is a separate task.
-/

theorem residual_error {V : Type*} [Sub V] (A : V → V → ℝ) (F : V → ℝ)
    (u v t : V) (hu : ∀ w, A u w = F w)
    (ha : ∀ i j k, A (i-j) k = A i k - A j k) :
    residual A F v t = A (u-v) t := by
  rw [ha, hu]
  rfl

/-!
## The zero case cannot be divided away

Suppose a nonnegative number $`d` satisfies $`\alpha d^2\le rd`, with $`\alpha>0` and $`r\ge0`. If $`d=0`, the estimate $`d\le r/\alpha` follows by nonnegativity of the right side. Otherwise $`d>0` and we may cancel it before dividing by $`\alpha`. This small case split prevents an invalid cancellation precisely when the computed solution is exact.
-/

theorem divide_energy (α r d : ℝ) (ha : 0 < α) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (h : α * d^2 ≤ r*d) : d ≤ r/α := by
  rcases hd.eq_or_lt with he | he
  · rw [← he]
    exact div_nonneg hr ha.le
  · rw [le_div_iff₀ ha]
    apply le_of_mul_le_mul_right _ he
    linarith

/-!
## An a posteriori certificate

Use a nonnegative size functional $`g`, typically a chosen norm. Assume a coercivity certificate $`\alpha g(t)^2\le A(t,t)` and a residual bound $`|R_v(t)|\le r g(t)` for every test state. These conditions must be established for the numerical model under study.

Take $`t=e`. Coercivity bounds $`\alpha g(e)^2` by $`A(e,e)`. Replace this by $`R_v(e)`, then bound it by its absolute value and use the residual certificate. This gives $`\alpha g(e)^2\le r g(e)`. Applying the zero-aware scalar argument proves $`g(u-v)\le r/\alpha`.
-/

theorem state_error {V : Type*} [Sub V] (A : V → V → ℝ) (F g : V → ℝ)
    (u v : V) (α r : ℝ) (hα : 0 < α) (hr : 0 ≤ r)
    (hg : ∀ i, 0 ≤ g i) (hu : ∀ i, A u i = F i)
    (ha : ∀ i j k, A (i-j) k = A i k - A j k)
    (hc : ∀ i, α * (g i)^2 ≤ A i i)
    (hb : ∀ i, |residual A F v i| ≤ r * g i) :
    g (u-v) ≤ r/α := by
  apply divide_energy α r _ hα hr (hg _)
  apply (hc _).trans
  rw [← residual_error A F u v _ hu ha]
  exact (le_abs_self _).trans (hb _)

/-!
A lower bound for coercivity and an upper bound for the residual act in opposite directions in the ratio. A point estimate for either can spoil a certificate. For uncertain inputs both quantities may vary strongly across scenarios.

## Solved problem on weak stability

A scalar equation has stiffness $`1/1000` and load one. The exact solution is $`1000` and the solver returns $`999`. The residual magnitude is $`1/1000`, yet the state error equals one. The ratio with the stiffness is exactly the observed error. An apparently small residual can therefore conceal a substantial state discrepancy.
-/

theorem weak_stability :
    |(1:ℝ) - (1/1000)*999| = 1/1000 ∧ |(1000:ℝ) - 999| = 1 := by
  norm_num

/-!
# 5. Dual correction and a quantity of interest

## Why the target changes the algorithm

A thermal model may have a million state variables while the report uses one scalar output $`Q(u)`. Rather than demand a uniformly tiny state error, choose a test state $`z` and correct the reported output by the residual evaluated at $`z`.

$$`C(v,z)=Q(v)+R_v(z).`
-/

noncomputable def corrected {V : Type*} (A : V → V → ℝ) (F Q : V → ℝ)
    (v z : V) : ℝ := Q v + residual A F v z

/-!
Assume $`Q` respects subtraction. Subtract the correction from $`Q(u)` and use the residual identity. The error becomes

$$`Q(u)-C(v,z)=Q(u-v)-A(u-v,z).`
-/

theorem output_identity {V : Type*} [Sub V] (A : V → V → ℝ) (F Q : V → ℝ)
    (u v z : V) (hu : ∀ i, A u i = F i)
    (ha : ∀ i j k, A (i-j) k = A i k - A j k)
    (hq : ∀ i j, Q (i-j) = Q i - Q j) :
    Q u - corrected A F Q v z = Q (u-v) - A (u-v) z := by
  unfold corrected
  rw [residual_error A F u v z hu ha, hq]
  ring

/-!
The right side evaluates a new functional at the state error. Its smallness can reflect both an accurate state and a good test state. This observation motivates a dual solve targeting the particular output.

## A product bound

Assume the previous coercivity and residual estimates, together with a dual residual certificate $`|Q(t)-A(t,z)|\le s g(t)` for all $`t`, where $`s\ge0`. Evaluating at $`u-v` and applying the state bound gives

$$`|Q(u)-C(v,z)|\le s g(u-v)\le rs/\alpha.`

The two factors reward simultaneous improvement of the primal and dual approximations. No symmetry of the form has been used. The argument order in $`A(t,z)` is essential when the underlying matrix is nonsymmetric.
-/

theorem goal_error {V : Type*} [Sub V] (A : V → V → ℝ) (F Q g : V → ℝ)
    (u v z : V) (α r s : ℝ) (hα : 0 < α) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hg : ∀ i, 0 ≤ g i) (hu : ∀ i, A u i = F i)
    (ha : ∀ i j k, A (i-j) k = A i k - A j k)
    (hq : ∀ i j, Q (i-j) = Q i - Q j)
    (hc : ∀ i, α * (g i)^2 ≤ A i i)
    (hb : ∀ i, |residual A F v i| ≤ r * g i)
    (hd : ∀ i, |Q i - A i z| ≤ s * g i) :
    |Q u - corrected A F Q v z| ≤ r*s/α := by
  rw [output_identity _ _ _ _ _ _ hu ha hq]
  apply (hd _).trans
  rw [mul_comm r s, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (state_error A F g u v α r hα hr hg hu ha hc hb) hs

/-!
If $`z` is an exact adjoint, $`A(t,z)=Q(t)` for every $`t`. In the output identity the two terms cancel, so the corrected output equals $`Q(u)` even if $`v` is poor. This cancellation needs no coercivity bound once the exact state and adjoint equations are supplied.
-/

theorem exact_adjoint {V : Type*} [Sub V] (A : V → V → ℝ) (F Q : V → ℝ)
    (u v z : V) (hu : ∀ i, A u i = F i)
    (ha : ∀ i j k, A (i-j) k = A i k - A j k)
    (hq : ∀ i j, Q (i-j) = Q i - Q j)
    (hz : ∀ i, A i z = Q i) : corrected A F Q v z = Q u := by
  have h := output_identity A F Q u v z hu ha hq
  rw [hz, sub_self] at h
  exact (sub_eq_zero.mp h).symm

/-!
## Solved problem on a scalar primal and dual pair

Take $`A(x,y)=2xy`, $`F(y)=6y` and $`Q(y)=5y`. Use $`v=2.9` and $`z=2.4`, with exact state three. The raw output misses by one half. The primal residual coefficient is $`6-2v=1/5` and the dual residual coefficient is $`5-2z=1/5`. The correction adds $`0.48`. The remaining error equals $`(1/5)(1/5)/2`, the product bound itself.
-/

theorem dual_example :
    let A := fun x y : ℝ => 2*x*y
    let F := fun y : ℝ => 6*y
    let Q := fun y : ℝ => 5*y
    Q 3 - Q (29/10) = 1/2 ∧
    Q 3 - corrected A F Q (29/10) (12/5) = (1/5)*(1/5)/2 := by
  norm_num [corrected, residual]

/-!
The preceding arithmetic used two residual coefficients. Their magnitudes can be certified on every real test state. Subtract the approximate primal equation from the load to obtain $`y/5`. Subtract the adjoint contribution from the output to obtain the same linear expression. Finally $`A(y,y)=2|y|^2` supplies the coercivity constant.
-/

theorem scalar_residuals (y : ℝ) :
    let A := fun u v : ℝ => 2*u*v
    let F := fun v : ℝ => 6*v
    let Q := fun v : ℝ => 5*v
    A 3 y = F y ∧ A y y = 2*|y|^2 ∧
      |residual A F (29/10) y| = (1/5)*|y| ∧
      |Q y - A y (12/5)| = (1/5)*|y| := by
  dsimp only [residual]
  rw [sq_abs, show 6*y - 2*(29/10)*y = 1/5*y by ring,
    show 5*y - 2*y*(12/5) = 1/5*y by ring, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/5)]
  exact ⟨by ring, by ring, rfl, rfl⟩

/-!
## Returning to the ensemble

Let $`f_i` be the exact output and $`g_i` its corrected approximation in scenario $`i`. Separate solver runs may certify different primal residuals $`r_i`, dual residuals $`s_i` and coercivity constants $`\alpha_i`. Once the local product bounds have been established, the first chapter's propagation estimate gives

$$`|M_w(f)-M_w(g)|\le M_w(rs/\alpha).`
-/

theorem output_ensemble {X : Type*} [Fintype X] (w f g r s α : X → ℝ)
    (hw : ∀ i, 0 ≤ w i) (h : ∀ i, |f i - g i| ≤ r i * s i / α i) :
    |mean w f - mean w g| ≤ mean w (fun i => r i * s i / α i) := by
  exact propagate w f g _ hw h

/-!
**Solved problem.** Why keep the two residual factors paired? On equiprobable scenarios use the same residual sequence $`(0,2)` twice and take the stability constant to be one. The mean product is two, but the product of means is one. Replacing one by the other would understate this certificate by half.
-/

theorem residual_dependence :
    let w := fun _ : Bool => (1/2 : ℝ)
    let r := fun i : Bool => if i then (2 : ℝ) else 0
    mean w (fun i => r i*r i) = 2 ∧ mean w r * mean w r = 1 := by
  norm_num [mean, Fintype.sum_bool]

/-!
The right side keeps all three quantities paired at each scenario. Replacing the mean of products by a product of means would require extra justification. If the hardest scenarios have simultaneously large residuals and small stability constants, that shortcut can conceal precisely the configurations of interest.

# 6. Sensitivity through conditional variance

## A nested experiment

Separate material parameters $`x` from environmental conditions $`y`. Let the first layer have masses $`w_x` and, conditional on $`x`, let the second have normalized masses $`v_{xy}`. Write $`f_{xy}` for the response and $`m_x` for the conditional mean of that response over $`y`. The inner law can depend on $`x`. This allows environmental and material inputs to be statistically associated.

Consider predicting the response by a fixed number $`c`. Applying the earlier risk identity separately in each row gives

$$`M_w(R_x(c))=M_w(V_x)+M_w((m-c)^2).`

Indeed, the conditional risk in row $`x` is its within-row variance $`V_x` plus $`(m_x-c)^2`. Integrating over $`x` and distributing the sum finishes the proof. Only the inner laws need normalization for this algebraic step.
-/

theorem nested_risk {X Y : Type*} [Fintype X] [Fintype Y]
    (w : X → ℝ) (v f : X → Y → ℝ) (c : ℝ)
    (hv : ∀ x, ∑ y, v x y = 1) :
    mean w (fun x => risk (v x) (f x) c) =
      mean w (fun x => variance (v x) (f x)) +
      risk w (fun x => mean (v x) (f x)) c := by
  unfold risk
  rw [← mean_add]
  apply congrArg (mean w)
  funext x
  exact bias_variance _ _ _ (hv x)

/-!
## A partition of total uncertainty

Use the overall mean $`M_w(m)` in place of $`c`. The resulting nested risk is the total variance for the two-stage experiment with normalized laws.
-/

noncomputable def totalVar {X Y : Type*} [Fintype X] [Fintype Y]
    (w : X → ℝ) (v f : X → Y → ℝ) : ℝ :=
  mean w (fun x => risk (v x) (f x)
    (mean w (fun i => mean (v i) (f i))))

/-!
Applying the previous identity with this particular predictor gives the variance partition

$$`V_{\rm total}=M_w(V_x)+V_w(m).`

The first component measures variation left after learning $`x`. The second measures variation among the conditional predictions. Adding them accounts for the entire squared deviation around the overall mean.
-/

theorem partition_variance {X Y : Type*} [Fintype X] [Fintype Y]
    (w : X → ℝ) (v f : X → Y → ℝ) (hv : ∀ x, ∑ y, v x y = 1) :
    totalVar w v f = mean w (fun x => variance (v x) (f x)) +
      variance w (fun x => mean (v x) (f x)) := by
  exact nested_risk w v f _ hv

/-!
The fraction explained by observing $`x` is the second component divided by total variance. Under a product input law this is the first-order variance index associated with the first group of inputs. With dependent inputs, conditioning on a group can also convey information about the others. An interpretation as the isolated physical effect of that group then requires care.
-/

noncomputable def explained {X Y : Type*} [Fintype X] [Fintype Y]
    (w : X → ℝ) (v f : X → Y → ℝ) : ℝ :=
  variance w (fun x => mean (v x) (f x)) / totalVar w v f

/-!
Assume each conditional row is normalized, all weights are nonnegative and the total variance is positive. The numerator is nonnegative by the variance theorem. Every within-row variance is also nonnegative, and taking its outer mean preserves the sign. The partition therefore bounds the numerator by the denominator. Division proves that the explained fraction lies in $`[0,1]`.
-/

theorem explained_fraction {X Y : Type*} [Fintype X] [Fintype Y]
    (w : X → ℝ) (v f : X → Y → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hv : ∀ x, ∑ y, v x y = 1) (hn : ∀ x y, 0 ≤ v x y)
    (ht : 0 < totalVar w v f) :
    0 ≤ explained w v f ∧ explained w v f ≤ 1 := by
  unfold explained
  refine ⟨div_nonneg (variance_nonneg w _ hw) ht.le, (div_le_one ht).mpr ?_⟩
  rw [partition_variance _ _ _ hv]
  exact le_add_of_nonneg_left (mean_nonneg _ _ hw
    (fun i => variance_nonneg _ _ (hn i)))

/-!
## Solved problem on hidden interaction

Two independent fair switches determine an output. Equal switch settings return one and unequal settings return negative one. Does the first switch matter? With either value fixed, the conditional outputs are equally split between the two signs. The conditional mean is zero in both rows, and the total variance is one. The explained fraction is zero, although changing the first switch while holding the second fixed flips the output.
-/

theorem interaction :
    let w := fun _ : Bool => (1/2 : ℝ)
    let f := fun x y : Bool => if x = y then (1 : ℝ) else -1
    totalVar w (fun _ => w) f = 1 ∧ explained w (fun _ => w) f = 0 := by
  norm_num [totalVar, explained, variance, risk, mean, Fintype.sum_bool]

/-!
To inspect the interaction directly, fix the first switch and average over the second. Enumerating the two equally likely possibilities gives zero. Then hold the second switch fixed and toggle the first. The output changes to its negative in all four configurations.
-/

theorem switch_interaction :
    let w := fun _ : Bool => (1/2 : ℝ)
    let f := fun x y : Bool => if x = y then (1 : ℝ) else -1
    (∀ x, mean w (f x) = 0) ∧ (∀ x y, f (!x) y = -f x y) := by
  norm_num [mean, Fintype.sum_bool, Bool.forall_bool]

/-!
This example distinguishes prediction from intervention. Observing one switch is useless for predicting a mean before the other switch is known. Changing that same switch at a fixed value of its partner is decisive. A sensitivity report based on conditional means alone can miss interactions of this kind.

# 7. Designing dependence to lower variance

## Covariance is a design variable

Two simulations can be run on separate random inputs or deliberately coupled on the same scenario space. Their marginal means may be fixed while their joint behavior changes. Define covariance by integrating the product of centered values.

$$`C_w(f,g)=M_w((f-M_w(f))(g-M_w(g))).`
-/

noncomputable def cov {X : Type*} [Fintype X] (w f g : X → ℝ) : ℝ :=
  mean w fun i => (f i - mean w f) * (g i - mean w g)

/-!
For any real $`a,b`, linearity gives the mean of $`af+bg`. Subtract it inside the variance and expand the square of the resulting sum of centered terms. Integrate the two squares and the cross term separately. This gives

$$`V_w(af+bg)=a^2V_w(f)+b^2V_w(g)+2abC_w(f,g).`
-/

theorem combine_variance {X : Type*} [Fintype X] (w f g : X → ℝ) (a b : ℝ) :
    variance w (fun i => a*f i + b*g i) =
    a^2 * variance w f + b^2 * variance w g + 2*a*b * cov w f g := by
  unfold variance risk cov
  rw [mean_add w (fun i => a*f i) (fun i => b*g i), mean_scale, mean_scale]
  rw [← mean_scale w _ (a^2), ← mean_scale w _ (b^2),
    ← mean_scale w _ (2*a*b), ← mean_add, ← mean_add]
  apply congrArg (mean w)
  funext i
  ring

/-!
For two outputs of equal variance and nonpositive covariance, set $`a=b=1/2`. Their average has variance at most half the original variance. This is the principle of antithetic simulation. To preserve a common target, one also needs the two outputs to have the appropriate means. The variance comparison alone imposes no such condition.
-/

theorem antithetic {X : Type*} [Fintype X] (w f g : X → ℝ)
    (he : variance w f = variance w g) (hc : cov w f g ≤ 0) :
    variance w (fun i => (1/2)*f i + (1/2)*g i) ≤ variance w f / 2 := by
  rw [combine_variance]
  linarith

/-!
## A control with a known mean

Suppose $`g` is a cheap control with known zero mean. Use $`f-tg` in place of $`f`, where $`t` is fixed before the experiment. For $`V_w(g)>0` the variance formula can be completed to a square. Abbreviate the covariance by $`C` and control variance by $`V_g`. Then

$$`V_w(f-tg)=V_w(f)-C^2/V_g+V_g(t-C/V_g)^2.`

Expanding the final square cancels the term $`C^2/V_g` and recovers the cross term $`-2tC` and the quadratic term $`t^2V_g`. The formal version writes the control as a sum with coefficient $`-t` so that the preceding theorem applies directly.
-/

theorem optimal_control {X : Type*} [Fintype X] (w f g : X → ℝ) (t : ℝ)
    (hg : 0 < variance w g) :
    variance w (fun i => 1*f i + (-t)*g i) =
      variance w f - (cov w f g)^2 / variance w g +
        variance w g * (t - cov w f g / variance w g)^2 := by
  rw [combine_variance]
  field_simp
  ring

/-!
At $`t=C/V_g` the last square vanishes. Every other choice incurs a nonnegative extra term. Thus the coefficient produced by the covariance ratio is at least as good as any other fixed coefficient for this variance criterion.
-/

theorem control_dominates {X : Type*} [Fintype X] (w f g : X → ℝ) (t : ℝ)
    (hg : 0 < variance w g) :
    let β := cov w f g / variance w g
    variance w (fun i => 1*f i + (-β)*g i) ≤
      variance w (fun i => 1*f i + (-t)*g i) := by
  dsimp only
  rw [optimal_control _ _ _ _ hg, optimal_control _ _ _ t hg,
    sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
  exact le_add_of_nonneg_right (mul_nonneg hg.le (sq_nonneg _))

/-!
Why is a zero mean important? The controlled mean is $`M_w(f)-tM_w(g)` by linearity. If the second mean vanishes, the target is unchanged. A control with a known nonzero mean can be centered first. Estimating the coefficient from the same data changes the analysis, since it may then depend on the scenario.
-/

theorem mean_control {X : Type*} [Fintype X] (w f g : X → ℝ) (t : ℝ)
    (hg : mean w g = 0) :
    mean w (fun i => 1*f i + (-t)*g i) = mean w f := by
  rw [mean_add, mean_scale, mean_scale, hg, mul_zero, one_mul, add_zero]

/-!
For a control of arbitrary known mean, subtract its mean before fitting the coefficient. Normalization makes this centered predictor integrate to zero. The preceding theorem then proves unbiasedness of the corrected rule for every fixed coefficient.
-/

theorem center_control {X : Type*} [Fintype X] (w f g : X → ℝ) (t : ℝ)
    (hs : ∑ i, w i = 1) :
    mean w (fun i => 1*f i + (-t)*(g i - mean w g)) = mean w f := by
  apply mean_control w f (fun i => g i - mean w g) t
  rw [mean_sub, constant_mean w _ hs, sub_self]

/-!
## Solved problem on excessive correction

Let $`f=g` take the values one and negative one with equal probability. A control is perfectly correlated with the output. Is every positive coefficient helpful? Taking $`t=3` returns $`-2f`, whose variance is four while the original variance is one. The correct direction of correction alone is insufficient.
-/

theorem control_overshoot :
    let w := fun _ : Bool => (1/2 : ℝ)
    let f := fun i : Bool => if i then (1 : ℝ) else -1
    variance w (fun i => 1*f i + (-3)*f i) = 4 ∧ variance w f = 1 := by
  norm_num [variance, risk, mean, Fintype.sum_bool]

/-!
# 8. What Monte Carlo averaging proves

## Two index sets with different meanings

Let $`X` index possible outcomes of a complete simulation experiment. An element $`x` records enough randomness to generate all its draws. Let $`I` index the individual draws within that experiment. Write $`f_i(x)` for the centered error of draw $`i`. Then a sum over $`i` runs through one experimental record, while a mean over $`x` describes variation across records. Confusing these roles can turn an assumption about repetitions into an apparent observation from one run.

Integration and the finite draw sum commute. Multiply the draw sum by the scenario weight, distribute it, and interchange the two finite summations. This proves

$$`M_w\left(\sum_i f_i\right)=\sum_i M_w(f_i).`
-/

theorem mean_sum {X I : Type*} [Fintype X] [Fintype I]
    (w : X → ℝ) (f : I → X → ℝ) :
    mean w (fun x => ∑ i, f i x) = ∑ i, mean w (f i) := by
  simp only [mean, mul_sum]
  rw [sum_comm]

/-!
## Which cross terms disappear?

Assume $`M_w(f_i f_j)=0` whenever $`i\ne j`. This pairwise orthogonality condition is the precise input to the next calculation. Expand the square of the draw sum as a sum over ordered pairs. Commute both finite sums past the mean. For each outer index, every inner entry except the diagonal is zero by hypothesis. What remains is

$$`M_w\left(\left(\sum_i f_i\right)^2\right)=\sum_i M_w(f_i^2).`
-/

theorem orthogonal_risk {X I : Type*} [Fintype X] [Fintype I]
    (w : X → ℝ) (f : I → X → ℝ)
    (h : ∀ i j, i ≠ j → mean w (fun x => f i x * f j x) = 0) :
    mean w (fun x => (∑ i, f i x)^2) =
      ∑ i, mean w (fun x => (f i x)^2) := by
  classical
  simp only [pow_two, sum_mul, mul_sum]
  rw [mean_sum w (fun i x => ∑ j, f j x * f i x)]
  apply sum_congr rfl
  intro i _
  rw [mean_sum w (fun j x => f j x * f i x), sum_eq_single i]
  · intro j _ hji
    exact h j i hji
  · simp

/-!
Suppose each draw has second moment $`v` and $`n` is the positive number of draws. Pull the factor $`1/n^2` out of the mean square of their average. The diagonal sum has $`n` equal entries, so the result is $`nv/n^2=v/n`. This is an exact finite relation. The hypothesis excludes repeated identical errors of positive second moment.
-/

theorem monte_carlo {X I : Type*} [Fintype X] [Fintype I]
    (w : X → ℝ) (f : I → X → ℝ) (v : ℝ)
    (h : ∀ i j, i ≠ j → mean w (fun x => f i x * f j x) = 0)
    (hv : ∀ i, mean w (fun x => (f i x)^2) = v)
    (hn : (Fintype.card I : ℝ) ≠ 0) :
    mean w (fun x => ((∑ i, f i x) / (Fintype.card I : ℝ))^2) =
      v / (Fintype.card I : ℝ) := by
  calc
    _ = mean w (fun x => (1/(Fintype.card I : ℝ)^2) * (∑ i, f i x)^2) := by
      apply congrArg (mean w)
      funext i
      ring
    _ = _ := by
      rw [mean_scale, orthogonal_risk w f h]
      simp only [hv, sum_const, card_univ, nsmul_eq_mul]
      field_simp

/-!
## A probability guarantee for the full average

Check how a statement about mean square turns into a statement about accuracy. Let each variable denote the error of one draw about a common target. With pairwise orthogonal errors, common second moment $`v`, and $`n` draws, what fraction of complete experiments has absolute average error at least $`r>0`?

Replace the absolute threshold by its squared counterpart, apply Markov's inequality to the square of the average, and substitute the exact Monte Carlo identity. This bounds the event mass by $`(v/n)/r^2`. With normalized scenario weights that mass is the probability of the event. The proof has no asymptotic step.
-/

theorem monte_carlo_tail {X I : Type*} [Fintype X] [Fintype I]
    (w : X → ℝ) (f : I → X → ℝ) (v r : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hr : 0 < r)
    (h : ∀ i j, i ≠ j → mean w (fun x => f i x * f j x) = 0)
    (hv : ∀ i, mean w (fun x => (f i x)^2) = v)
    (hn : (Fintype.card I : ℝ) ≠ 0) :
    event w (fun x => r ≤ |(∑ i, f i x) / (Fintype.card I : ℝ)|) ≤
      (v / (Fintype.card I : ℝ)) / r^2 := by
  let g := fun x => (∑ i, f i x) / (Fintype.card I : ℝ)
  have he : (fun x => r ≤ |g x|) = (fun x => r^2 ≤ (g x)^2) := by
    funext x
    apply propext
    rw [← sq_abs (g x), sq_le_sq₀ hr.le (abs_nonneg _)]
  change event w (fun x => r ≤ |g x|) ≤ _
  rw [he, ← monte_carlo w f v h hv hn]
  exact markov w (fun x => (g x)^2) _ hw (fun _ => sq_nonneg _) (sq_pos_of_pos hr)

/-!
## Solved problem on an error floor

A Monte Carlo estimator targets a discretized quantity, while the engineering report asks for a continuum quantity $`c`. Suppose the estimator $`f` has variance at most $`v/n` and its mean differs from $`c` by at most $`b`. The mean squared error about $`c` is at most

$$`v/n+b^2.`

Use the risk identity from the second chapter. Bound the variance by its sampling certificate and square the absolute bias bound. Adding these inequalities proves the statement. Increasing the sample size affects the first term. A mesh error bound in the second term requires an improvement to the forward approximation.
-/

theorem sampling_bias {X : Type*} [Fintype X] (w f : X → ℝ) (c v b n : ℝ)
    (hs : ∑ i, w i = 1) (hv : variance w f ≤ v/n)
    (hb : |mean w f - c| ≤ b) :
    risk w f c ≤ v/n + b^2 := by
  rw [bias_variance _ _ _ hs]
  apply add_le_add hv
  rw [← sq_abs (mean w f - c)]
  exact pow_le_pow_left₀ (abs_nonneg _) hb _

/-!
The inequality supplies an upper bound on the total error. A small measured change under mesh refinement is evidence that may motivate a new bound. Turning that evidence into a certificate needs control of the remaining discretization error.

# 9. A hierarchy of meshes and its work budget

## Telescoping changes the random variable

Let $`m_j` be the expected output at mesh level $`j`, starting with a very cheap approximation. A fine expectation can be decomposed into

$$`m_k=m_0+\sum_{j=0}^{k-1}(m_{j+1}-m_j).`

At level zero the sum is empty. Advancing the endpoint adds exactly $`m_{k+1}-m_k`, replacing the previous total $`m_k` by $`m_{k+1}`. This induction holds for any sequence. In multilevel Monte Carlo one estimates the differences with coupled coarse and fine solves so that nearby responses can cancel within a draw.
-/

theorem telescoping (m : ℕ → ℝ) (k : ℕ) :
    m 0 + (∑ j ∈ range k, (m (j+1) - m j)) = m k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    linarith

/-!
The method needs a separate justification that the simulated corrections have the intended means. Linear combinations of simulations with those means can then use the telescoping identity. The variance of a coupled difference is governed by its covariance, as in the preceding chapter.

## A lower bound on work times variance

Index the terms by a finite set of levels. Let $`V_i` be the variance of one correction, $`C_i` its cost, and $`N_i>0` the allocated number of samples. Under the uncorrelated sampling model, use the variance budget $`S=\sum_i V_i/N_i` and work budget $`W=\sum_i C_iN_i`. Allow positive real allocations first to separate the design problem from integer rounding.

Choose $`r_i` with $`r_i^2=V_i C_i`, ordinarily the nonnegative square root. The finite Cauchy inequality gives

$$`\left(\sum_i r_i\right)^2\le SW.`

Indeed the two nonnegative arrays $`V_i/N_i` and $`C_iN_i` have entrywise product $`r_i^2`. Apply the squared finite sum inequality to those arrays. The resulting lower bound is independent of the allocation.
-/

theorem allocation_bound {I : Type*} [Fintype I] (V C N r : I → ℝ)
    (hv : ∀ i, 0 ≤ V i) (hc : ∀ i, 0 ≤ C i) (hn : ∀ i, 0 < N i)
    (hr : ∀ i, (r i)^2 = V i * C i) :
    (∑ i, r i)^2 ≤ (∑ i, V i / N i) * (∑ i, C i * N i) := by
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
    _ (fun i _ => div_nonneg (hv i) (hn i).le)
      (fun i _ => mul_nonneg (hc i) (hn i).le)
  intro i _
  rw [hr]
  have hi := hn i
  exact le_of_eq (by field_simp)

/-!
## An equality certificate for allocation

Suppose one can choose a common scale $`k>0` such that $`V_i/N_i=r_i/k` and $`C_iN_i=kr_i` simultaneously at every level. Factor $`1/k` from the first sum and $`k` from the second. They cancel in the product, giving exactly the lower bound. This provides a way to verify a candidate optimum without solving a constrained calculus problem. If a level has zero cost or zero variance, the certificate equations must be checked separately.
-/

theorem allocation_attained {I : Type*} [Fintype I] (V C N r : I → ℝ)
    (k : ℝ) (hk : 0 < k) (h₁ : ∀ i, V i / N i = r i / k)
    (h₂ : ∀ i, C i * N i = k * r i) :
    (∑ i, V i / N i) * (∑ i, C i * N i) = (∑ i, r i)^2 := by
  simp only [h₁, h₂]
  simp only [div_eq_mul_inv, ← sum_mul, ← mul_sum]
  field_simp

/-!
## Solved problem with an integer design

A coarse correction has variance four and costs one unit. The finer correction has variance one quarter and costs four units. Compare an allocation of eight coarse draws and one fine draw with four coarse and two fine draws. Both cost twelve. The first variance budget is three quarters, so its product with work is nine. The second variance budget is nine eighths and its product is $`27/2`. The two square-root products are two and one. Hence the first allocation meets the lower bound exactly, even with integer counts.
-/

theorem allocation_example :
    ((4:ℝ)/8 + (1/4)/1) * (1*8 + 4*1) = 9 ∧
    ((4:ℝ)/4 + (1/4)/2) * (1*4 + 4*2) = 27/2 := by
  norm_num

/-!
**Exercise.** Prove optimality against every positive real allocation with the same work budget, including allocations with fractional sample counts.

**Solution.** For positive counts $`u,v` the product of work and variance exceeds nine by $`(u-8v)^2/(4uv)`. The denominator is positive, and the numerator vanishes precisely when $`u=8v`. Imposing $`u+4v=12` forces the pair $`(8,1)`. Thus the integer solution already minimizes the relaxed problem.
-/

theorem unique_allocation (u v : ℝ) (hu : 0 < u) (hv : 0 < v)
    (hw : u + 4*v = 12) :
    9 ≤ (4/u + (1/4)/v)*(u+4*v) ∧
      ((4/u + (1/4)/v)*(u+4*v) = 9 ↔ u = 8 ∧ v = 1) := by
  have hd : 0 < 4*u*v := mul_pos (mul_pos (by norm_num) hu) hv
  have he : (4/u + (1/4)/v)*(u+4*v) - 9 = (u-8*v)^2 / (4*u*v) := by
    field_simp
    ring
  constructor
  · rw [← sub_nonneg, he]
    exact div_nonneg (sq_nonneg _) hd.le
  · constructor
    · intro h
      rw [h, sub_self, eq_comm, div_eq_zero_iff, or_iff_left hd.ne',
        sq_eq_zero_iff] at he
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨rfl, rfl⟩
      norm_num

/-!
The lower bound is a design tool given the costs and variances. Estimating them with a pilot run, allocating samples adaptively, or allowing heterogeneous machine costs introduces new sources of uncertainty. A useful research question is how much the product grows when pilot variances are only known within factors.

# 10. Conditioning a finite model on observations

## What the sensor changes

The conductivity scenarios now have prior masses $`w_i`. A sensor produces a reading, and the likelihood assigned to that reading under scenario $`i` is $`L_i`. For this section the reading is fixed. Put $`Z_L=M_w(L)`, the evidence. Assuming $`Z_L>0`, define the posterior expectation of a scalar output by

$$`B_L(f)=\frac{M_w(Lf)}{Z_L}.`
-/

noncomputable def post {X : Type*} [Fintype X] (w L f : X → ℝ) : ℝ :=
  mean w (fun i => L i * f i) / mean w L

/-!
All likelihoods and prior masses have nonnegative values for a probabilistic interpretation. The evidence condition must be checked. An observed event incompatible with every positive-mass scenario cannot be handled by assigning a numerical value to division by zero.

## Three basic tests

First, the posterior expectation of the constant one equals one. The numerator becomes $`M_w(L)`, which cancels with its positive denominator. This is the normalization test for an implementation.
-/

theorem posterior_unit {X : Type*} [Fintype X] (w L : X → ℝ)
    (h : 0 < mean w L) : post w L (fun _ => 1) = 1 := by
  simp only [post, mul_one, div_self h.ne']

/-!
Second, if every $`f_i` belongs to $`[0,1]`, the posterior expectation also lies in that interval. Nonnegative likelihoods give $`0\le L_i f_i\le L_i`. Apply the order property of the prior mean to both inequalities. Dividing by positive evidence gives the stated range. An indicator is a useful special case.
-/

theorem posterior_range {X : Type*} [Fintype X] (w L f : X → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hl : ∀ i, 0 ≤ L i)
    (h : 0 < mean w L) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    0 ≤ post w L f ∧ post w L f ≤ 1 := by
  unfold post
  constructor
  · exact div_nonneg (mean_nonneg w _ hw
      (fun i => mul_nonneg (hl i) (hf i).1)) h.le
  · apply (div_le_one h).mpr
    exact mean_le _ _ _ hw (fun i => mul_le_of_le_one_right (hl i) (hf i).2)

/-!
Third, multiplying the entire likelihood by a common positive $`c` changes neither the posterior expectation nor its interpretation. The same factor appears in the numerator and denominator by linearity and cancels. This is useful when a sensor model has an unknown overall normalization that is constant across scenarios.
-/

theorem scale_free {X : Type*} [Fintype X] (w L f : X → ℝ)
    (c : ℝ) (hc : 0 < c) (h : 0 < mean w L) :
    post w (fun i => c*L i) f = post w L f := by
  unfold post
  simp only [mul_assoc c]
  rw [mean_scale w _ c, mean_scale w _ c]
  field_simp

/-!
## A centered perturbation identity

Suppose the likelihood $`K` comes from an approximate forward solver. Let $`B_K(f)` be its posterior expectation and assume both evidences are positive. The change in the posterior has an exact form.

$$`Z_L(B_L(f)-B_K(f))=M_w((L-K)(f-B_K(f))).`

Expand the right side to get the difference of the likelihood-weighted response means minus $`B_K(f)` times the evidence difference. The two terms involving $`K` cancel by the definition of $`B_K(f)`. The remaining terms are $`Z_L B_L(f)-Z_L B_K(f)`. This proof puts all the sensitivity to normalization in a single explicit denominator.
-/

theorem post_identity {X : Type*} [Fintype X] (w L K f : X → ℝ)
    (hl : 0 < mean w L) (hk : 0 < mean w K) :
    mean w L * (post w L f - post w K f) =
      mean w (fun i => (L i - K i) * (f i - post w K f)) := by
  calc
    _ = mean w (fun i => L i * f i) - mean w (fun i => K i * f i) -
        post w K f * (mean w L - mean w K) := by
      unfold post
      field_simp
      ring
    _ = _ := by
      rw [← mean_sub, ← mean_sub w L K, ← mean_scale, ← mean_sub]
      apply congrArg (mean w)
      funext i
      ring

/-!
A likelihood discrepancy matters especially where the response is far from its posterior average. The formula also explains why the two likelihoods can differ pointwise while a particular posterior functional barely changes. Opposite contributions to the signed mean can cancel.

# 11. Stable and unstable Bayesian updates

## An absolute error budget

Assume $`0\le f_i\le1` and nonnegative weights and approximate likelihoods. The posterior range theorem puts $`B_K(f)` in the same interval, so $`|f_i-B_K(f)|\le1`. In the centered perturbation identity take absolute values, apply the integral triangle bound and use this pointwise estimate. Division by $`Z_L>0` yields

$$`|B_L(f)-B_K(f)|\le M_w(|L-K|)/Z_L.`
-/

theorem post_stability {X : Type*} [Fintype X] (w L K f : X → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hl : 0 < mean w L) (hk : 0 < mean w K)
    (kn : ∀ i, 0 ≤ K i) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    |post w L f - post w K f| ≤ mean w (fun i => |L i - K i|) / mean w L := by
  rw [le_div_iff₀ hl, mul_comm, ← abs_of_pos hl]
  rw [← abs_mul, post_identity _ _ _ _ hl hk]
  apply (mean_abs _ _ hw).trans
  apply mean_le w _ _ hw
  intro i
  rw [abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  have hp := posterior_range w K f hw kn hk hf
  have hi := hf i
  rw [abs_le]
  constructor <;> linarith

/-!
The right side is computable given a prior average likelihood error certificate and a positive lower bound for exact evidence. For an event indicator, the bound concerns the event probability under the two normalized laws.

## Relative approximation changes the denominator problem

Suppose a stronger pointwise estimate is available, $`|L_i-K_i|\le\varepsilon L_i`. Order preservation bounds the mean absolute discrepancy by $`\varepsilon Z_L`. Substitution into the preceding result cancels the evidence entirely, giving posterior error at most $`\varepsilon`. The price is that the two likelihoods must agree wherever the exact likelihood vanishes.
-/

theorem relative_posterior {X : Type*} [Fintype X] (w L K f : X → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hl : 0 < mean w L) (hk : 0 < mean w K)
    (kn : ∀ i, 0 ≤ K i) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (ε : ℝ) (he : ∀ i, |L i - K i| ≤ ε * L i) :
    |post w L f - post w K f| ≤ ε := by
  apply (post_stability w L K f hw hl hk kn hf).trans
  rw [div_le_iff₀ hl, ← mean_scale]
  exact mean_le _ _ _ hw he

/-!
## Absolute errors, rare evidence and the support of an update

The relative hypothesis forces agreement on a zero of the reference likelihood. Substitution there gives an absolute discrepancy at most zero, which makes the two likelihood values equal.
-/

theorem relative_zeros (l k ε : ℝ) (he : |l-k| ≤ ε*l) (hl : l = 0) :
    k = 0 := by
  simpa [hl] using he

/-!
A relative tolerance below one also protects the approximate evidence from vanishing. The pointwise discrepancy gives $`(1-\varepsilon)L_i\le K_i\le(1+\varepsilon)L_i`. Integrate both bounds and use linearity to move the two constants through the mean.
-/

theorem evidence_interval {X : Type*} [Fintype X] (w L K : X → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ε : ℝ) (he : ∀ i, |L i-K i| ≤ ε * L i) :
    (1-ε) * mean w L ≤ mean w K ∧ mean w K ≤ (1+ε) * mean w L := by
  rw [← mean_scale, ← mean_scale]
  constructor
  · apply mean_le _ _ _ hw
    intro i
    linarith [(abs_le.mp (he i)).2]
  · apply mean_le _ _ _ hw
    intro i
    linarith [(abs_le.mp (he i)).1]

/-!
When $`Z_L>0` and $`\varepsilon<1`, the lower evidence bound is positive. The same pointwise lower bound guarantees nonnegativity of $`K` if $`L` is nonnegative. These facts remove two separate assumptions from the posterior perturbation theorem.
-/

theorem relative_update {X : Type*} [Fintype X] (w L K f : X → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hl : 0 < mean w L)
    (hn : ∀ i, 0 ≤ L i) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (ε : ℝ) (hs : ε < 1) (he : ∀ i, |L i-K i| ≤ ε * L i) :
    0 < mean w K ∧ |post w L f - post w K f| ≤ ε := by
  have hk := (mul_pos (sub_pos.mpr hs) hl).trans_le
    (evidence_interval w L K hw ε he).1
  refine ⟨hk, relative_posterior w L K f hw hl hk ?_ hf ε he⟩
  intro i
  linarith [mul_nonneg (sub_nonneg.mpr hs.le) (hn i), (abs_le.mp (he i)).2]

/-!
## Solved problem on a rare observation

Two equally weighted scenarios have likelihoods $`(\eta,0)` and $`(0,\eta)` under two competing calculations, with $`\eta>0`. Report the posterior probability of the first scenario. The average absolute likelihood error is $`\eta`. Under the first calculation the posterior probability is one, under the second it is zero. Making $`\eta` arbitrarily small does nothing to the posterior discrepancy.
-/

theorem rare_evidence (ε : ℝ) (he : 0 < ε) :
    let w := fun _ : Bool => (1/2 : ℝ)
    let f := fun i : Bool => if i then (1 : ℝ) else 0
    let L := fun i : Bool => if i then ε else 0
    let K := fun i : Bool => if i then 0 else ε
    mean w (fun i => |L i - K i|) = ε ∧ post w L f = 1 ∧ post w K f = 0 := by
  simp [mean, post, abs_of_pos he]
  field_simp
  norm_num [he.ne']

/-!
The example isolates the denominator problem without simulation noise. Each calculation assigns all the evidence to a different scenario. A model assessment conducted only on the prior scale might miss the complete disagreement of posterior decisions.

## Two approximations in one report

Often the solver approximates both the likelihood and the quantity of interest. First hold the likelihood fixed and assume $`|f_i-g_i|\le\delta`. Subtract the two posterior expectations over their common positive denominator. The numerator is the prior mean of $`L(f-g)` in absolute value, bounded by $`\delta Z_L` because the likelihood is nonnegative. Divide through to get a bound of $`\delta`.
-/

theorem posterior_surrogate {X : Type*} [Fintype X] (w L f g : X → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hl : 0 < mean w L) (hn : ∀ i, 0 ≤ L i)
    (δ : ℝ) (he : ∀ i, |f i - g i| ≤ δ) :
    |post w L f - post w L g| ≤ δ := by
  unfold post
  rw [← sub_div, abs_div, abs_of_pos hl, div_le_iff₀ hl, ← mean_scale]
  apply propagate _ _ _ _ hw
  intro i
  rw [← mul_sub, abs_mul, abs_of_nonneg (hn i), mul_comm δ]
  exact mul_le_mul_of_nonneg_left (he i) (hn i)

/-!
Now use the relative likelihood error condition from above and compare $`B_L(f)` with $`B_K(g)`. Insert $`B_K(f)` as an intermediate quantity. The triangle inequality splits the change into one likelihood perturbation bounded by $`\varepsilon` and one output perturbation bounded by $`\delta`. Thus

$$`|B_L(f)-B_K(g)|\le\varepsilon+\delta.`
-/

theorem combined_update {X : Type*} [Fintype X] (w L K f g : X → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hl : 0 < mean w L) (hk : 0 < mean w K)
    (kn : ∀ i, 0 ≤ K i) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (ε δ : ℝ) (he : ∀ i, |L i - K i| ≤ ε * L i)
    (hd : ∀ i, |f i - g i| ≤ δ) :
    |post w L f - post w K g| ≤ ε + δ := by
  apply (abs_sub_le _ (post w K f) _).trans
  exact add_le_add (relative_posterior w L K f hw hl hk kn hf ε he)
    (posterior_surrogate w K f g hw hk kn δ hd)

/-!
This last estimate connects the solver and the inference problem. A local adjoint certificate can supply an output error bound. A separate analysis of how the data model responds to the solver error is needed for the relative likelihood premise. If an observation is rare, the two-scenario example explains why verifying this second step can be the decisive part of an uncertainty calculation.

## Research seminar and further reading

To study the role of random surrogate error read [Random forward models and log-likelihoods in Bayesian inverse problems](https://arxiv.org/abs/1712.05717). Identify the measure under which each error is averaged. Translation of a finite estimate to an infinite-dimensional prior requires additional analysis.
-/

end UncertaintyQuantification
