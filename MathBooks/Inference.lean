import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace MathBooks.Inference

/-!
# Statistical Inference

A sensor reports a fault. The device detects nine faults out of ten, yet most
alarms in the first example are false. Which probability would you need before
deciding whether to stop the line? The denominator you choose here will matter
again when you estimate a rate, set a rejection threshold and interpret a
confidence interval.

Reading routes. Read Chapters 1–5 in order for the probability foundations.
For estimation, follow 2, 3, 5, 6, 7 and 10. For tests and confidence, take 1,
3, 5, 8 and 9. For least squares, carry the quadratic identity from 2 into
the laboratory comparison in 11 and the line fit in 12. On a first reading,
cover each proof, compute a small case and predict the missing step.

Prerequisites. We use algebra over the real numbers, inequalities, finite sums
and induction. A sum over an empty list is zero. To establish a statement for
every natural number, prove it at zero, then prove it at the next number using
the current case. This is how we will pass from a pair of trials to a sequence.

Notation. A model assigns a probability law to each possible value of a
parameter p. In our binary experiments p ranges from zero to one. A record
is an observed outcome. A statistic is a function of the record that can be
computed without knowing p. Fix p and vary the record to study the sampling
law. Fix the record and vary p to study its likelihood.

Conventions. The Lean symbol ℝ denotes real numbers and ℕ includes zero.
An arrow means that evidence for the left side gives evidence for the right.
A double arrow requires both directions. A conjunction needs both claims.
The command ring checks polynomial identities. Field simplification needs
justification for cancelling a denominator, so look for a positivity or
nonzero assumption whenever a proof conditions on an event.

The chapter notes distinguish identities valid on all real inputs from their
statistical readings. After each exercise, read the hint only if stuck, then
compare the written solution with the formal argument. Each declaration in
the index names a precise claim, including the assumptions used to prove it.
-/

/-!
## 1. From events to a diagnostic test

A finite sample space lists mutually exclusive outcomes. Assign each a
nonnegative mass, with total one. An event is a set of outcomes and its
probability is the sum of their masses. Disjoint events have additive
probabilities because no mass occurs twice. Given an event B of positive
probability, condition on B by discarding outcomes outside B and dividing
the remaining masses by the probability of B.

A patient has a condition D with probability p. A test returns positive
with probability a among patients with D and with probability b among
those without D. Call a the sensitivity and b the false positive rate.
These two rates specify how to split each group, even when one group has
zero population mass. The four outcomes have masses pa, p(1 − a),
(1 − p)b and (1 − p)(1 − b). Write the rate of positive reports as a
function of the three inputs. We will also use this weighted average
for other pairs of real numbers.
-/

noncomputable def weightedPair (p x y : ℝ) : ℝ := (1 - p) * x + p * y

/-!
Lemma. When p, a and b are in the unit interval the four masses are
nonnegative and the positive and negative report rates add to one.

Proof. Each factor is nonnegative. The positive rate is the sum of the
first and third masses, so it is d = (1 − p)b + pa.
The negative rate is the analogous average of their complements. Adding
the rates first within each group leaves p and 1 − p.
-/

theorem test_partition {p a b : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    0 ≤ p * a ∧ 0 ≤ p * (1 - a) ∧ 0 ≤ (1 - p) * b ∧
    0 ≤ (1 - p) * (1 - b) ∧ weightedPair p b a + weightedPair p (1-b) (1-a) = 1 := by
  refine ⟨mul_nonneg hp ha, mul_nonneg hp (sub_nonneg.mpr ha'),
    mul_nonneg (sub_nonneg.mpr hp') hb,
    mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hb'), ?_⟩
  unfold weightedPair
  ring

/-!
Theorem. Suppose the positive report rate d is strictly positive.
The conditional probability of D given a positive report is pa/d.
It is the unique real number q satisfying qd = pa.

Proof. Both ways of assigning mass to the outcome with D and a positive
report must agree. Splitting first by disease status gives pa. Splitting
first by the report gives dq. Division by d is reversible, proving both
the formula and uniqueness. This equivalence uses only d > 0. To check
that the answer is a probability we also need the signs of both masses.
-/

theorem test_posterior {p a b : ℝ} (hd : 0 < weightedPair p b a) (q : ℝ) :
    q * weightedPair p b a = p * a ↔ q = p * a / weightedPair p b a :=
  (eq_div_iff hd.ne').symm

/-!
Lemma. For a valid prevalence and nonnegative rates, if d is positive
then the posterior lies between zero and one, inclusive.

Proof. The numerator pa is nonnegative. It is at most d because the
other contribution (1 − p)b is nonnegative. Dividing by d preserves
these two bounds. This argument also works if a or b is zero.
-/

theorem posterior_bounds {p a b : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < weightedPair p b a) :
    0 ≤ p*a / weightedPair p b a ∧ p*a / weightedPair p b a ≤ 1 := by
  refine ⟨div_nonneg (mul_nonneg hp ha) hd.le, (div_le_iff₀ hd).mpr ?_⟩
  rw [one_mul]
  exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hu) hb)

/-!
Example. At a prevalence of one percent, a test with sensitivity 90 percent
and false positive rate ten percent gives a posterior probability of one
twelfth after a positive result.

Proof. In units of one thousandth the two positive masses are 9 and 99.
The positive rate is 108 thousandths, and 9 divided by 108 is one twelfth.
-/

theorem rare_condition :
    weightedPair (1/100) (1/10) (9/10) = 108/1000 ∧
      (1/100) * (9/10) / weightedPair (1/100) (1/10) (9/10) = 1/12 := by
  norm_num [weightedPair]

/-!
Theorem. Suppose both groups have positive mass and d is positive.
A positive report raises the probability of D above its prior p exactly
when the sensitivity exceeds the false positive rate.

Proof. Compare pa/d with p. After multiplication by d the difference
is pa − pd = p(1 − p)(a − b). The first two factors are positive,
so only a − b determines the sign. In the example the probability
rises from one percent to one twelfth. It still falls short of a majority.
-/

theorem posterior_increases {p a b : ℝ} (hp : 0 < p) (hu : p < 1)
    (hd : 0 < weightedPair p b a) :
    p < p*a / weightedPair p b a ↔ b < a := by
  have hw := mul_pos hp (sub_pos.mpr hu)
  have he : p*a - p * weightedPair p b a = p*(1-p)*(a-b) := by
    unfold weightedPair
    ring
  rw [lt_div_iff₀ hd, ← sub_pos, he, mul_pos_iff_of_pos_left hw, sub_pos]

/-!
Exercise. For a test with positive report rate greater than zero, when
does a positive result make D more likely than its complement?

Hint. Compare the masses of the two kinds of positive result before
conditioning.

Solution. The posterior must exceed one half. Multiply by twice the
positive report rate. The resulting comparison puts twice the true
positive mass above the sum of both positive masses. Subtract one copy
of the true positive mass. Every step preserves the equivalence.
-/

theorem posterior_majority {p a b : ℝ} (hd : 0 < weightedPair p b a) :
    1 / 2 < p * a / weightedPair p b a ↔ (1 - p) * b < p * a := by
  rw [lt_div_iff₀ hd]
  unfold weightedPair
  constructor <;> intro h <;> linarith

/-!
Workshop. The report rate d is known exactly. Recover p from d when
a differs from b. What happens when the two rates coincide?

Hint. Regard the report rate as an affine function of p. Identify its
slope before dividing.

Solution. Expand the positive rate as b + (a − b)p. Subtract b and
divide by the nonzero slope. Conversely this value of p reproduces d.
For equal rates the slope vanishes and every p gives the same rate b.

Scope. Inversion identifies a population proportion only if the answer
lies in the unit interval. The formulas take a and b as known. Sampling
error in an observed frequency is a separate issue.
-/

theorem recover_prevalence {a b : ℝ} (h : a ≠ b) (p d : ℝ) :
    weightedPair p b a = d ↔ p = (d - b) / (a - b) := by
  rw [eq_div_iff (sub_ne_zero.mpr h)]
  unfold weightedPair
  constructor <;> intro he <;> linarith

theorem uninformative_rate (p b : ℝ) : weightedPair p b b = b := by
  unfold weightedPair
  ring

/-!
## 2. Expectation and squared loss

The diagnostic model mixed two rates to predict a report. Suppose
instead that the two groups incur different costs. What single budget
would make a good prediction before we know the group?

A random variable assigns a numerical value to each outcome. Its expectation
is the sum of its values weighted by their masses. Let X take values x and
y with probabilities 1 − p and p, where 0 ≤ p ≤ 1. Its mean m is the
weighted average of x and y. To predict X by a constant t we charge the
square of the error. The risk is the expected charge. The variance of X
is its risk at the mean.
-/

noncomputable def pairRisk (p x y t : ℝ) : ℝ :=
  weightedPair p ((x - t)^2) ((y - t)^2)

/-!
Lemma. Changing the unit of measurement by a factor c and then adding
a constant d changes the mean by the same rule.

Proof. Expand the two weighted terms. Collect the terms containing c.
The two coefficients of d sum to one.
-/

theorem mean_affine (p x y c d : ℝ) :
    weightedPair p (c*x + d) (c*y + d) = c * weightedPair p x y + d := by
  unfold weightedPair
  ring

/-!
Theorem. The risk at t is the sum of p(1 − p)(y − x)² and (t − m)².
In particular the first term is the variance.

Proof. Write X − t as (X − m) + (m − t) and square. The cross term
has expectation zero since X − m has mean zero. The two centered
values are −p(y − x) and (1 − p)(y − x). Weighting their squares
gives the common factor p(1 − p)(y − x)² times p + (1 − p).
Taking t equal to m removes the second term.
-/

theorem pair_risk_split (p x y t : ℝ) :
    pairRisk p x y t = p * (1-p) * (y-x)^2 + (t - weightedPair p x y)^2 := by
  unfold pairRisk weightedPair
  ring

theorem pair_variance (p x y : ℝ) :
    pairRisk p x y (weightedPair p x y) = p * (1-p) * (y-x)^2 := by
  rw [pair_risk_split]
  simp

/-!
Theorem. Consider any finite table of values x(i) with weights w(i)
summing to one. Write m for the sum of w(i)x(i). For any prediction t,
the weighted squared error at t equals the weighted squared error
at m plus (m − t)².

Proof. For row i expand w(i)(x(i) − t)² as the sum of w(i)(x(i) − m)²,
2(m − t)w(i)x(i) and (t² − m²)w(i). Sum each column. The last two
columns contribute 2(m − t)m + t² − m² = (m − t)². This identity
uses only the total weight and mean. For an expected loss the weights
must also be nonnegative.
-/

theorem finite_risk_split {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (m t : ℝ) (hw : (∑ i ∈ s, w i) = 1) (hm : (∑ i ∈ s, w i * x i) = m) :
    (∑ i ∈ s, w i * (x i - t)^2) =
      (∑ i ∈ s, w i * (x i - m)^2) + (m-t)^2 := by
  calc
    _ = ∑ i ∈ s, (w i * (x i - m)^2 +
        2*(m-t) * (w i * x i) + (t^2-m^2) * w i) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw, hm]
      ring

/-!
Example. A parcel costs 2 to ship on the standard route and 8 on a
detour. The detour probability is one third. The expected cost is 4.
A budget of 5 has squared error risk 9.

Proof. The weighted costs are four thirds and eight thirds. Both possible
costs are three units away from the proposed budget, so either route
incurs squared error 9.
-/

theorem parcel_budget :
    weightedPair (1/3) 2 8 = 4 ∧ pairRisk (1/3) 2 8 5 = 9 := by
  norm_num [pairRisk, weightedPair]

/-!
Example. Under the parcel law, budgeting the mean costs 8 in expected
squared error. Raising that budget to 5 adds exactly one unit of risk.

Proof. The squared errors at 4 are 4 and 16. Their weighted sum is
8/3 + 16/3 = 8. Subtract this from the risk of 9 computed above.
-/

theorem parcel_excess :
    pairRisk (1/3) 2 8 4 = 8 ∧
    pairRisk (1/3) 2 8 5 - pairRisk (1/3) 2 8 4 = 1 := by
  norm_num [pairRisk, weightedPair]

/-!
Exercise. Prove that the mean uniquely minimizes squared error risk,
including when one possible outcome has probability zero.

Hint. Compare both risks with the same variance term.

Solution. Subtracting the risk at the mean leaves a square. Thus no
prediction has smaller risk. Equality holds precisely when the difference
between the prediction and the mean vanishes. No step divides by either
outcome probability.
-/

theorem best_pair_prediction (p x y t : ℝ) :
    pairRisk p x y (weightedPair p x y) ≤ pairRisk p x y t ∧
    (pairRisk p x y t = pairRisk p x y (weightedPair p x y) ↔
      t = weightedPair p x y) := by
  rw [pair_variance, pair_risk_split]
  refine ⟨le_add_of_nonneg_right (sq_nonneg _), ?_⟩
  constructor
  · intro h
    have hz : (t - weightedPair p x y)^2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
  · intro h
    rw [h]
    simp

/-!
Workshop. Keep the two costs fixed but vary the detour probability.
Find a sharp upper bound for the variance and prove that equal route
probabilities attain it.

Hint. Complete the square in p(1 − p).

Solution. Subtract the variance from one quarter of the squared cost gap.
The difference is the square of (p − 1/2)(y − x). This is nonnegative
and vanishes at p = 1/2, even if the costs coincide.

Scope. We optimize over constant predictions of one draw. The algebraic
identities hold for all real p. The probability interpretation requires
p between zero and one.
-/

theorem largest_pair_variance (p x y : ℝ) :
    pairRisk p x y (weightedPair p x y) ≤ (y-x)^2 / 4 ∧
    pairRisk (1/2) x y (weightedPair (1/2) x y) = (y-x)^2 / 4 := by
  rw [pair_variance, pair_variance]
  constructor
  · linarith [sq_nonneg ((p - 1/2) * (y-x))]
  · ring

/-!
## 3. Bernoulli and binomial families

How many successes should we expect in repeated trials? A single bit
may represent a defect, a positive report or a detour. The meaning of
success depends on the experiment.

A family of distributions gives one probability law for each admissible
parameter. A Bernoulli trial records one for success and zero for failure.
Its parameter p is the probability of success. For now suppose two trials
use the same p and each ordered pair has probability equal to the product
of its individual probabilities. Chapter 4 studies this independence
assumption.

Lemma. The mean of a Bernoulli trial is p and its variance is p(1 − p).

Proof. Only a success contributes to the mean. The two possible values
differ by one, so the two-point variance formula gives the second claim.
-/

theorem bernoulli_moments (p : ℝ) :
    weightedPair p 0 1 = p ∧ pairRisk p 0 1 (weightedPair p 0 1) = p * (1-p) := by
  rw [pair_variance]
  simp [weightedPair]

/-!
A binomial variable counts successes in a fixed number of independent
Bernoulli trials with a common probability of success. For two trials,
let a, b and c denote the probabilities of zero, one and two successes
in that order. The middle outcome can arise in two orders, each with
mass p(1 − p).
-/

def BinomialPair (p a b c : ℝ) : Prop :=
  a = (1-p)^2 ∧ b = 2*p*(1-p) ∧ c = p^2

/-!
Theorem. For p in the unit interval the three binomial masses are
nonnegative and have sum one. The count has mean 2p and variance
2p(1 − p).

Proof. The outer masses are squares. The middle one is twice the
product of two nonnegative factors. Their sum expands to the square
of (1 − p) + p. The mean is b + 2c, which simplifies to 2p.
For the variance weight the squared distances of zero, one and two
from 2p. Factoring out 2p(1 − p) leaves the sum of 4p(1 − p)
and (1 − 2p)², which is one.
-/

theorem binomial_pair_moments {p a b c : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1)
    (h : BinomialPair p a b c) :
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a+b+c = 1 ∧ b+2*c = 2*p ∧
      a*(0-2*p)^2 + b*(1-2*p)^2 + c*(2-2*p)^2 = 2*p*(1-p) := by
  obtain ⟨rfl, rfl, rfl⟩ := h
  refine ⟨sq_nonneg _, mul_nonneg (by positivity) (sub_nonneg.mpr hu),
    sq_nonneg _, ?_, ?_, ?_⟩ <;> ring

/-!
Example. Two independent inspections each detect a fault with probability
one quarter. The chance of exactly one detection is six times the chance
of two detections.

Proof. The probabilities of zero, one and two detections are 9/16,
6/16 and 1/16. The factor of two for the middle count matters here.
-/

theorem inspection_count :
    BinomialPair (1/4) (9/16) (6/16) (1/16) ∧
      (6/16 : ℝ) = 6 * (1/16) := by
  norm_num [BinomialPair]

/-!
Definition. To handle any number of trials, start with a running count x.
If no trials remain, pay f(x). Otherwise the next trial leaves x unchanged
with weight 1 − p or raises it by one with weight p. Average the two
continuation values using those weights. Starting at zero gives the
expectation of f of the final count. This recursion encodes independence
by using the same p after every history.
-/

noncomputable def coinAverage (p : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => f x
  | n+1, x => weightedPair p (coinAverage p f n x) (coinAverage p f n (x+1))

/-!
Lemma. A constant payment of one has expectation one for every number
of trials. Starting at x, the expected final count after n trials is x + np.

Proof. At zero trials the payments are one and x. If the claims hold
for n trials, both branches still pay one on average for the constant
payment. The two conditional means of the count are x + np and
x + 1 + np. Their weighted average adds p to the first, as required.
-/

theorem coin_average_mean (p : ℝ) (n : ℕ) (x : ℝ) :
    coinAverage p (fun _ => 1) n x = 1 ∧
    coinAverage p (fun k => k) n x = x + (n : ℝ)*p := by
  induction n generalizing x with
  | zero => simp [coinAverage]
  | succ n ih =>
    simp only [coinAverage, (ih x).1, (ih x).2,
      (ih (x+1)).1, (ih (x+1)).2, Nat.cast_succ, weightedPair]
    constructor <;> ring

/-!
Theorem. Starting at x, the expected squared distance of the final
count from t is np(1 − p) + (x + np − t)².

Proof. With no trials the distance is deterministic. Assume the formula
for n trials and consider one extra trial first. Both branches share
the term np(1 − p). Their predicted counts differ by one. By the
two-point risk formula their weighted squared distances add p(1 − p)
to the squared distance between x + (n + 1)p and t. This gives
the stated formula for n + 1.
-/

theorem coin_average_risk (p t : ℝ) (n : ℕ) (x : ℝ) :
    coinAverage p (fun k => (k-t)^2) n x =
      (n : ℝ)*p*(1-p) + (x + (n : ℝ)*p - t)^2 := by
  induction n generalizing x with
  | zero => simp [coinAverage]
  | succ n ih =>
    rw [coinAverage, ih x, ih (x+1), Nat.cast_succ]
    unfold weightedPair
    ring

/-!
Corollary. The mean and variance of the count of successes in n trials
are np and np(1 − p), including the empty experiment.

Proof. Start at zero and set the target t equal to the mean np.
The final square in the risk formula then vanishes.
-/

theorem coin_count_moments (p : ℝ) (n : ℕ) :
    coinAverage p (fun k => k) n 0 = (n : ℝ)*p ∧
    coinAverage p (fun k => (k - (n : ℝ)*p)^2) n 0 = (n : ℝ)*p*(1-p) := by
  rw [(coin_average_mean p n 0).2, coin_average_risk]
  simp

/-!
Exercise. Among the two-trial binomial laws find when the probability
of exactly one success is as large as possible.

Hint. Compare 2p(1 − p) with one half.

Solution. The deficit from one half is twice the square of p − 1/2.
This expression is nonnegative and vanishes precisely at p = 1/2.
That value is admissible and gives the desired maximum.
-/

theorem one_success_peak {p a b c : ℝ} (h : BinomialPair p a b c) :
    b ≤ 1/2 ∧ (b = 1/2 ↔ p = 1/2) := by
  have he : 1/2 - b = 2*(p-1/2)^2 := by rw [h.2.1]; ring
  refine ⟨by linarith [sq_nonneg (p-1/2)], ?_⟩
  constructor
  · intro hb
    have hz : (p-1/2)^2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
  · intro hp
    rw [h.2.1, hp]
    norm_num

/-!
Workshop. Given three nonnegative masses a, b and c of sum one, how
can we tell whether they are the count law of two independent trials
with the same success probability? Recover the parameter when possible.

Hint. The expected count determines p. Compare the square of the middle
mass with four times the product of the outer masses.

Solution. The formulas imply b² = 4ac. Conversely put p = c + b/2.
This number and its complement a + b/2 are nonnegative. Expanding p²
gives c² + cb + ac, which equals c by normalization. Thus 2p(1 − p)
equals 2p − 2c, or b. The remaining mass is forced by the sum. The
parameter is unique since the expected count is twice p.

Scope. This test recognizes a distribution of counts. The count alone
does not say how the probability of exactly one success is split
between the two possible orders of observation.
-/

theorem recognize_binomial_pair {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hs : a+b+c = 1) :
    b^2 = 4*a*c ↔ ∃! p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ BinomialPair p a b c := by
  constructor
  · intro h
    let p := c + b/2
    have hp : 0 ≤ p := by unfold p; linarith
    have hu : p ≤ 1 := by unfold p; linarith
    have he : c = p^2 := by
      unfold p
      have hsc : (a+b+c)*c = 1*c := congrArg (fun x : ℝ ↦ x*c) hs
      linarith
    have hm : b = 2*p*(1-p) := by
      have hp' : 2*p = 2*c+b := by unfold p; ring
      linarith
    have hz : a = (1-p)^2 := by linarith
    refine ⟨p, ⟨hp, hu, hz, hm, he⟩, ?_⟩
    rintro q ⟨hq, hq', hq''⟩
    have hmean := (binomial_pair_moments hq hq' hq'').2.2.2.2.1
    unfold p
    linarith
  · rintro ⟨p, ⟨_, _, h⟩, _⟩
    rw [h.1, h.2.1, h.2.2]
    ring

/-!
## 4. Joint laws and independence

Knowing the two individual success rates does not tell us how often
the successes coincide. To find the missing information, start with
one cell of a table and try to fill in the other three.

A joint law assigns a probability to each ordered pair of observations.
The marginal law of either observation is obtained by adding over all
values of the other. For zero-one variables X and Y, write p and q for
their respective probabilities of success and r for the probability of
two successes. Subtract the common mass r from each success probability
to obtain the two single-success masses. Subtract all three from one
to get the mass of two failures.

Lemma. The four entries r, p − r, q − r and 1 − p − q + r sum to one
and have success marginals p and q. They are nonnegative exactly when
r lies between the larger of zero and p + q − 1 and the smaller of p
and q.

Proof. The sums cancel the extra copies of r. Each of the four signs
gives one bound. The first and last give the two lower bounds and the
middle entries give the upper bounds. Taking their maximum and minimum
respectively combines the four tests.
-/

theorem binary_table (p q r : ℝ) :
    r + (p-r) + (q-r) + (1-p-q+r) = 1 ∧ r + (p-r) = p ∧ r + (q-r) = q ∧
      ((0 ≤ r ∧ 0 ≤ p-r ∧ 0 ≤ q-r ∧ 0 ≤ 1-p-q+r) ↔
        max 0 (p+q-1) ≤ r ∧ r ≤ min p q) := by
  refine ⟨by ring, by ring, by ring, ?_⟩
  rw [max_le_iff, le_min_iff]
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨⟨h₁, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
    exact ⟨h₁, by linarith, by linarith, by linarith⟩

/-!
Two finite observations are independent when each joint mass is the
product of its two marginal masses. The covariance of X and Y is the
expectation of their product minus the product of their expectations.
Here XY is one precisely on the double success, so covariance is r − pq.
-/

def IndependentBits (p q r : ℝ) : Prop :=
  r = p*q ∧ p-r = p*(1-q) ∧ q-r = (1-p)*q ∧ 1-p-q+r = (1-p)*(1-q)

/-!
Theorem. For binary observations independence is equivalent to zero
covariance. Equivalently, the determinant of their joint table vanishes.

Proof. Independence at the double success forces r = pq. Substituting
that one equality factors the remaining three cells. For the determinant
subtract the product of the two single-success masses from the product
of the other two. Expansion cancels the terms in pr, qr and r², leaving
exactly the covariance.
-/

theorem binary_independence (p q r : ℝ) :
    (IndependentBits p q r ↔ r - p*q = 0) ∧
      r*(1-p-q+r) - (p-r)*(q-r) = r - p*q := by
  refine ⟨⟨fun h ↦ sub_eq_zero.mpr h.1, ?_⟩, by ring⟩
  intro h
  have he := sub_eq_zero.mp h
  unfold IndependentBits
  rw [he]
  exact ⟨rfl, by ring, by ring, by ring⟩

/-!
Example. Two fair indicators can never agree if one records heads and
the other tails on the same toss. Their covariance is negative one
quarter, so they are dependent.

Proof. Both marginal success probabilities are one half. Double success
and double failure each have mass zero. The product of the marginals
is one quarter and the joint success mass is zero.
-/

theorem opposite_indicators :
    (1 - 1/2 - 1/2 + 0 : ℝ) = 0 ∧ (0 - (1/2)*(1/2) : ℝ) = -1/4 ∧
      ¬ IndependentBits (1/2) (1/2) 0 := by
  norm_num [IndependentBits]

/-!
Example. Outside the binary case, Y can be a nonconstant function of X
even with zero covariance. Give X probabilities 1/4, 1/2 and 1/4 at −1, 0
and 1, respectively. Set Y = X². The covariance vanishes, yet the joint
probability of X = 1 and Y = 1 differs from the product of those two
event probabilities.

Proof. The outer contributions to the mean of X cancel, as do the
contributions to the mean of XY. The mean of Y is 1/2. When X is
one, Y is certainly one, so the joint probability is 1/4. Multiplication
of the marginal probabilities gives only 1/8.
-/

theorem square_dependence :
    let avg := fun f : ℝ → ℝ => f (-1)/4 + f 0/2 + f 1/4
    avg (fun x => x * x^2) - avg (fun x => x) * avg (fun x => x^2) = 0 ∧
    avg (fun x => if x = 1 ∧ x^2 = 1 then 1 else 0) ≠
      avg (fun x => if x = 1 then 1 else 0) *
        avg (fun x => if x^2 = 1 then 1 else 0) := by
  norm_num

/-!
Exercise. Suppose X has positive success probability. Show that learning
X succeeded leaves the probability of success for Y unchanged exactly
when the two indicators are independent.

Hint. What fraction of the successful X observations also have Y equal
to one?

Solution. The conditional probability is r/p. Multiplying its equality
with q by the positive p gives r = pq. The theorem turns this one cell
comparison into independence of the whole table.
-/

theorem unchanged_after_success {p : ℝ} (hp : 0 < p) (q r : ℝ) :
    r / p = q ↔ IndependentBits p q r := by
  rw [div_eq_iff hp.ne', (binary_independence p q r).1, sub_eq_zero, mul_comm q p]

/-!
Workshop. A recorder keeps only the total X + Y. Calculate its variance
in terms of p, q and r. Determine precisely when the variance equals
the sum of the two individual variances.

Hint. Double success contributes two to the count and four to its square.

Solution. The single-success probability is p + q − 2r and the double
success probability is r. The mean is therefore p + q. Weight the
squared distances from this mean by the three count probabilities.
Expansion gives p(1 − p) + q(1 − q) + 2(r − pq). The extra term
vanishes exactly when the two indicators are independent.

Scope. The covariance formula for a sum extends beyond indicators.
The converse from zero covariance to independence here uses the fact
that a binary table with fixed marginals has just one free entry.
-/

noncomputable def countRisk (p q r : ℝ) : ℝ :=
  (1-p-q+r)*(0-(p+q))^2 + (p+q-2*r)*(1-(p+q))^2 + r*(2-(p+q))^2

theorem count_variance (p q r : ℝ) :
    (p+q-2*r) + 2*r = p+q ∧
    countRisk p q r = p*(1-p) + q*(1-q) + 2*(r-p*q) ∧
    (countRisk p q r = p*(1-p) + q*(1-q) ↔ IndependentBits p q r) := by
  have hv : countRisk p q r = p*(1-p) + q*(1-q) + 2*(r-p*q) := by
    unfold countRisk
    ring
  refine ⟨by ring, hv, ?_⟩
  rw [hv, (binary_independence p q r).1]
  constructor <;> intro h <;> linarith

/-!
## 5. Sampling in pairs

A laboratory tests two items from a production line. Write 1 for a defective
item and 0 for a sound one. A random sample here means two independent
observations with the same probability p of a defect. We assume 0 ≤ p ≤ 1.
Independence makes the probability of an ordered pair the product of its
two individual probabilities. In Lean true represents 1 and false represents 0.

A statistic assigns a number to each possible record. List its four values
a, b, c and d in the order 00, 01, 10 and 11. Its expectation is the sum
of each value times the probability of the corresponding record. We call
this operation pairAverage. An indicator takes value one on an event and
zero elsewhere, so its expectation is the probability of that event.
-/

noncomputable def pairMass (p : ℝ) (x y : Bool) : ℝ :=
  (if x then p else 1 - p) * (if y then p else 1 - p)

noncomputable def pairAverage (p a b c d : ℝ) : ℝ :=
  (1 - p)^2 * a + (1 - p)*p * b + p*(1 - p) * c + p^2 * d

/-!
Lemma. Each ordered record has nonnegative mass. The four masses sum to one.

Proof. Each factor is either p or 1 − p, both nonnegative. Grouping by the
first observation gives the sum (1 − p)((1 − p) + p) + p((1 − p) + p).
Both parentheses equal one and the remaining terms add to one.
-/

theorem pair_probability {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) :
    (∀ x y : Bool, 0 ≤ pairMass p x y) ∧
    pairMass p false false + pairMass p false true +
      pairMass p true false + pairMass p true true = 1 := by
  constructor
  · intro x y
    unfold pairMass
    apply mul_nonneg <;> split <;> linarith
  · norm_num [pairMass]
    ring

/-!
Lemma. Averaging over the four individual record masses gives exactly
the formula for pairAverage. For a payment based on the total count,
the two-trial recursion from Chapter 3 gives that same average.

Proof. Substitute each pair of bits into the product law. The two
equal records contribute squared factors, and the two mixed records
contribute equal products. To compare with the recursion, split first
on the initial bit and then on the second. The four final counts are
0, 1, 1 and 2, so the middle payment occurs twice.
-/

theorem pair_average_masses (p a b c d : ℝ) :
    pairAverage p a b c d =
      pairMass p false false * a + pairMass p false true * b +
      pairMass p true false * c + pairMass p true true * d := by
  norm_num [pairMass, pairAverage]
  ring

theorem pair_average_count (p : ℝ) (f : ℝ → ℝ) :
    coinAverage p f 2 0 = pairAverage p (f 0) (f 1) (f 1) (f 2) := by
  norm_num [coinAverage, weightedPair, pairAverage]
  ring

/-!
Example. At a defect rate of one fifth, the probability of seeing exactly
one defect is eight twenty-fifths.

Proof. The indicator has values 0, 1, 1 and 0. Both middle records have
mass four twenty-fifths. Add their masses.
-/

theorem one_defect_probability : pairAverage (1 / 5) 0 1 1 0 = 8 / 25 := by
  norm_num [pairAverage]

/-!
The sample mean is the total number of defects divided by two. Its four
values are 0, 1/2, 1/2 and 1. The variance of a statistic is the expected
square of its difference from its own expectation.

Theorem. The sample mean has expectation p and variance p(1 − p)/2.

Proof. The two middle records together contribute p(1 − p) to the mean.
Adding the final contribution p² gives p. For the second moment square
each value first. This halves the middle contribution and leaves p²
unchanged. Expanding the square of the centered mean subtracts p² from
that second moment because the mean has expectation p. This leaves
p(1 − p)/2.
-/

theorem pair_mean_moments (p : ℝ) :
    pairAverage p 0 (1/2) (1/2) 1 = p ∧
    pairAverage p ((0-p)^2) ((1/2-p)^2) ((1/2-p)^2) ((1-p)^2) =
      p * (1-p) / 2 := by
  unfold pairAverage
  constructor <;> ring

/-!
Exercise. The sample variance adds the squared distances of each observation
from the sample mean and divides by the sample size minus one. For a pair,
compute its expectation and compare it with the variance of one observation.

Hint. Equal observations contribute zero. What does each observation
contribute on a mixed record?

Solution. On a mixed record both squared distances are one quarter and
the divisor is one. The two mixed records together have probability
2p(1 − p), giving expectation p(1 − p). A single observation has mean p
and takes values zero and one with probabilities 1 − p and p. Its
variance is (1 − p)p² + p(1 − p)², the same number.
-/

theorem pair_sample_variance (p : ℝ) :
    pairAverage p 0 (1/2) (1/2) 0 = p * (1-p) ∧
    (1-p) * (0-p)^2 + p * (1-p)^2 = p * (1-p) := by
  unfold pairAverage
  constructor <;> ring

/-!
Exercise. What if the technician simply copies the first reading into
the second field? Compare the variance of the reported mean with the
variance for independent observations when 0 < p < 1.

Hint. List the only two records that remain possible.

Solution. The records 00 and 11 have masses 1 − p and p. The recorded
mean is the first bit, so its variance is p(1 − p). This is twice
the independent variance. The gap is strictly positive in the interior
because both factors are positive.
-/

theorem duplicate_reading {p : ℝ} (hp : 0 < p) (hu : p < 1) :
    pairRisk p 0 1 p = p*(1-p) ∧
    pairAverage p ((0-p)^2) ((1/2-p)^2) ((1/2-p)^2) ((1-p)^2) <
      pairRisk p 0 1 p := by
  have hv : pairRisk p 0 1 p = p*(1-p) := by
    unfold pairRisk weightedPair
    ring
  refine ⟨hv, ?_⟩
  rw [hv, (pair_mean_moments p).2]
  linarith [mul_pos hp (sub_pos.mpr hu)]

/-!
Workshop. Find the largest possible variance of the sample mean and
determine exactly when it occurs.

Hint. Complete the square in p.

Solution. The difference between one eighth and the variance equals
(p − 1/2)² divided by two. This is nonnegative. It vanishes precisely
when p is one half, an admissible probability.

Scope. These are exact calculations for two independent observations.
Sampling the same item twice would generally invalidate the product law.
The polynomial identities remain valid for arbitrary real inputs.
-/

theorem pair_variance_maximum (p : ℝ) :
    p * (1-p) / 2 ≤ 1/8 ∧ (p * (1-p) / 2 = 1/8 ↔ p = 1/2) := by
  constructor
  · nlinarith [sq_nonneg (p - 1/2)]
  · constructor
    · intro h
      have hz : (p - 1/2)^2 = 0 := by nlinarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
    · intro h
      rw [h]
      norm_num

/-!
## 6. How much data must we retain?

Suppose the laboratory transmits only the count of defects. For each
possible count, could a reader who knows no value of p reconstruct the
conditional distribution of the original record? A statistic is sufficient
when, for every value with positive probability, the conditional law of
the record given that value can be chosen independently of the parameter.

The likelihood of an observed record is its probability viewed as a
function of p. For the count we group records and add their likelihoods.
-/

def defectCount (x y : Bool) : ℕ :=
  (if x then 1 else 0) + (if y then 1 else 0)

noncomputable def countMass (p : ℝ) : ℕ → ℝ
  | 0 => (1-p)^2
  | 1 => 2*p*(1-p)
  | 2 => p^2
  | _ => 0

noncomputable def orderWeight (x y : Bool) : ℝ := if x = y then 1 else 1/2

/-!
Lemma. A statistic taking values a, b and c at counts zero, one and two
has the same expectation under the grouped law as under the ordered law.

Proof. The records 00 and 11 each give a count attained by a single
record. The remaining records both give b and have equal probability,
so their contributions combine into 2p(1 − p)b.
-/

theorem count_regroup (p a b c : ℝ) :
    pairAverage p a b b c =
      countMass p 0 * a + countMass p 1 * b + countMass p 2 * c := by
  simp only [pairAverage, countMass]
  ring

/-!
Example. With p equal to one third, record 01 has probability two ninths.
The probability of its count is four ninths.

Proof. The ordered probability multiplies two thirds by one third. Count
one includes the reversed record of exactly the same probability.
-/

theorem mixed_record_mass :
    pairMass (1/3) false true = 2/9 ∧ countMass (1/3) 1 = 4/9 := by
  norm_num [pairMass, countMass]

/-!
Theorem. Each record likelihood factors into the probability of its count
and a weight independent of p. The weight is one for equal observations
and one half for a mixed pair.

Proof. At count zero the only record has probability (1 − p)². At count
two it has probability p². At count one the two orders each have mass
p(1 − p), half the mass of that count. These cases exhaust the records.
-/

theorem pair_count_factorization (p : ℝ) (x y : Bool) :
    pairMass p x y = countMass p (defectCount x y) * orderWeight x y := by
  cases x <;> cases y <;>
    norm_num [pairMass, defectCount, countMass, orderWeight] <;> ring

/-!
Exercise. Prove sufficiency by computing the conditional probability of
each record given its count whenever that count has positive probability.

Hint. The event that the record occurs already implies its own count.

Solution. The conditional probability is the record mass divided by its
count mass. Substitute the factorization and cancel the positive count
mass. The remaining weight contains no p. It assigns all mass to a unique
order or splits it equally between two orders.
-/

theorem pair_conditional_order (p : ℝ) (x y : Bool)
    (h : 0 < countMass p (defectCount x y)) :
    pairMass p x y / countMass p (defectCount x y) = orderWeight x y := by
  rw [pair_count_factorization, div_eq_iff h.ne']
  ring

/-!
Theorem. Fix a count k with positive mass. Every compatible record
has its order weight as conditional probability. Every incompatible
record has conditional probability zero.

Proof. A record and its count can occur together only when the count
equals k. In that case divide the record mass by the count mass and
apply the preceding exercise. In the other case the intersection is
empty, contributing zero before and after division.
-/

theorem order_given_count (p : ℝ) (x y : Bool) (k : ℕ)
    (hk : 0 < countMass p k) :
    (if defectCount x y = k then pairMass p x y else 0) / countMass p k =
      if defectCount x y = k then orderWeight x y else 0 := by
  by_cases h : defectCount x y = k
  · rw [if_pos h, if_pos h]
    subst k
    exact pair_conditional_order p x y hk
  · rw [if_neg h, if_neg h, zero_div]

/-!
Definition. A maximum likelihood estimate chooses an admissible
parameter at which the observed record has greatest probability.
For an ordered pair, try the fraction of defects as an estimate.
Distinguish the two roles of p. Before the experiment p is fixed
and records vary. After observing the record we vary p to compare
the proposed models.
-/

noncomputable def pairFit (x y : Bool) : ℝ := (defectCount x y : ℝ) / 2

/-!
Theorem. For every ordered pair the observed fraction is admissible
and uniquely maximizes its likelihood over the closed unit interval.

Proof. For 00 the likelihood is (1 − p)². It reaches one only at zero
since the deficit p(2 − p) is at least p. For 11 the likelihood p²
has deficit (1 − p)(1 + p), at least 1 − p. For either mixed pair the
likelihood is p(1 − p), which falls short of a quarter by (p − 1/2)².
Thus each maximum is attained only at its corresponding sample fraction.
This gives a second reason to store the count.
-/

theorem pair_mle (x y : Bool) {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) :
    0 ≤ pairFit x y ∧ pairFit x y ≤ 1 ∧
    pairMass p x y ≤ pairMass (pairFit x y) x y ∧
    (pairMass p x y = pairMass (pairFit x y) x y ↔ p = pairFit x y) := by
  have h := mul_nonneg hp (sub_nonneg.mpr hu)
  have hm : p*(1-p) ≤ 1/4 ∧ (p*(1-p) = 1/4 ↔ p = 1/2) := by
    refine ⟨by linarith [sq_nonneg (p-1/2)], ?_⟩
    constructor
    · intro he
      have hz : (p-1/2)^2 = 0 := by linarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
    · intro he
      rw [he]
      norm_num
  cases x <;> cases y <;> norm_num [pairFit, defectCount, pairMass]
  · refine ⟨by linarith, ?_⟩
    constructor
    · intro he
      linarith
    · intro he
      rw [he]
      norm_num
  · rw [mul_comm (1-p)]
    exact hm
  · exact hm
  · refine ⟨by linarith, ?_⟩
    constructor
    · intro he
      linarith
    · intro he
      rw [he]
      norm_num

/-!
Workshop. Would retaining only the first observation also be sufficient?
Use defect rates one quarter and three quarters.

Hint. Condition on a sound first item and inspect the chance of record 01.

Solution. The conditioning event has mass 1 − p, positive at both rates.
The mass of 01 is (1 − p)p, so the conditional probability is p.
At the two rates the required weights differ. No single weight can
reconstruct this conditional law.

Scope. The count calculation includes the boundary models p equal to zero
or one through the unconditional factorization. We divide only when the
conditioning event has strictly positive mass. Maximizing likelihood
asks which model fits an observed record. Chapter 7 compares estimates
by their average error over all records at a fixed parameter.
-/

theorem first_observation_insufficient :
    ¬ ∃ w : ℝ, pairMass (1/4) false true / (1 - 1/4) = w ∧
      pairMass (3/4) false true / (1 - 3/4) = w := by
  rintro ⟨w, h, k⟩
  norm_num [pairMass] at h k
  linarith

/-!
## 7. Point estimates and squared loss

In Chapter 6 the count retained all information about p. Suppose someone
offers different estimates on the records 01 and 10. Could the order of
the two reports still help? We need a way to measure the cost of guessing.

An estimator is a statistic used to guess an unknown parameter. Its value
on the observed record is a point estimate. The bias at p is the expected
estimate minus p. An estimator with zero bias for every p is unbiased.
Under squared loss an estimate t incurs cost (t − p)². Its expected cost,
called risk, lets us compare procedures before seeing the record.
Throughout this chapter a, b, c and d denote the estimates on 00, 01,
10 and 11. The true defect rate p ranges over the closed unit interval.
-/

noncomputable def sampleRisk (p a b c d : ℝ) : ℝ :=
  pairAverage p ((a-p)^2) ((b-p)^2) ((c-p)^2) ((d-p)^2)

/-!
Lemma. Risk equals the variance of the estimator plus squared bias.

Proof. Call the expected estimate m. Write t − p as (t − m) + (m − p)
and square. The first square averages to the variance. The second is
constant, so its average is the same square. The cross term averages
to zero because the average of t − m is zero.
-/

theorem pair_risk_decomposition (p a b c d : ℝ) :
    let m := pairAverage p a b c d
    sampleRisk p a b c d =
      pairAverage p ((a-m)^2) ((b-m)^2) ((c-m)^2) ((d-m)^2) + (m-p)^2 := by
  have expansion (m : ℝ) :
      sampleRisk p a b c d =
        pairAverage p ((a-m)^2) ((b-m)^2) ((c-m)^2) ((d-m)^2) + (m-p)^2 +
          2*(m-p)*(pairAverage p a b c d - m) := by
    unfold sampleRisk pairAverage
    ring
  simpa only [sub_self, mul_zero, add_zero] using expansion (pairAverage p a b c d)

/-!
Example. Estimate p by the first observation. Its risk is twice the risk
of the sample mean.

Proof. The first observation takes values 0, 0, 1 and 1, hence its risk
is (1 − p)p² + p(1 − p)² = p(1 − p). The sample mean is unbiased by
Chapter 5, so its risk equals its variance p(1 − p)/2.
-/

theorem first_observation_risk (p : ℝ) :
    sampleRisk p 0 0 1 1 = 2 * sampleRisk p 0 (1/2) (1/2) 1 := by
  unfold sampleRisk pairAverage
  ring

/-!
Theorem. Replace the two estimates b and c on mixed records by their
average. The risk falls by exactly p(1 − p)(b − c)²/2.

Proof. The equal records contribute the same loss before and after the
change. The mixed records have the same weight p(1 − p). Write their
original values as the average plus and minus half the difference.
When their squared errors are added the two cross terms cancel. The
remaining excess consists of two squared half-differences. Multiply by
the common weight.
-/

theorem pair_pooling_gain (p a b c d : ℝ) :
    sampleRisk p a b c d - sampleRisk p a ((b+c)/2) ((b+c)/2) d =
      p * (1-p) * (b-c)^2 / 2 := by
  unfold sampleRisk pairAverage
  ring

/-!
Exercise. Prove strict improvement whenever the original estimates
distinguish the two orders and both observations have a positive chance
of being defective and of being sound.

Hint. Which factors of the risk reduction could vanish?

Solution. Both p and 1 − p are positive. Since b differs from c, the
squared difference is strictly positive too. The displayed reduction is
positive, making the new risk strictly smaller.
-/

theorem strict_pooling_gain {p a b c d : ℝ} (hp : 0 < p) (hu : p < 1)
    (hne : b ≠ c) :
    sampleRisk p a ((b+c)/2) ((b+c)/2) d < sampleRisk p a b c d := by
  apply sub_pos.mp
  rw [pair_pooling_gain]
  have hq : 0 < 1-p := sub_pos.mpr hu
  have hs : 0 < (b-c)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  positivity

/-!
Workshop. A cautious estimator moves the sample mean halfway toward
one half. Find its worst risk over the unit interval. Does it improve
the worst risk of the sample mean?

Hint. Write the new estimates as 1/4, 1/2, 1/2 and 3/4. Look for an
upper bound attained at an endpoint.

Solution. The two middle estimates stay fixed. Substitution gives risk
1/16 − p(1 − p)/8. The subtracted term is nonnegative, and at p equal
to zero it vanishes. The worst risk is therefore one sixteenth, strictly
less than the one eighth found in Chapter 5. This comparison concerns
worst risk. At zero the sample mean itself has no error.
-/

theorem cautious_worst_risk {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) :
    sampleRisk p (1/4) (1/2) (1/2) (3/4) ≤ 1/16 ∧
    sampleRisk 0 (1/4) (1/2) (1/2) (3/4) = 1/16 ∧
    (1 : ℝ)/16 < 1/8 := by
  have h : sampleRisk p (1/4) (1/2) (1/2) (3/4) = 1/16 - p*(1-p)/8 := by
    unfold sampleRisk pairAverage
    ring
  rw [h]
  constructor
  · have hprod := mul_nonneg hp (sub_nonneg.mpr hu)
    linarith
  · norm_num [sampleRisk, pairAverage]

/-!
Definition. An estimator is minimax if its worst possible risk is as small
as any estimator can achieve. We will exhibit an estimator whose risk is
constant and show that every common upper bound for a competitor's risks
is at least this constant.

Lemma. Set t equal to half the difference between the square root of two
and one. Then t lies strictly between zero and one half and solves
4t² + 4t − 1 = 0.

Proof. The positive square root of two lies between one and two by
squaring. Substitute 2t + 1 for it in the equation for its square.
-/

theorem minimax_offset :
    let t := (Real.sqrt 2 - 1) / 2
    0 < t ∧ t < 1/2 ∧ 4*t^2 + 4*t - 1 = 0 := by
  dsimp only
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hn := Real.sqrt_nonneg (2 : ℝ)
  have h₁ : 1 < Real.sqrt 2 := by nlinarith
  have h₂ : Real.sqrt 2 < 2 := by nlinarith
  exact ⟨by linarith, by linarith, by nlinarith⟩

/-!
Theorem. Predict t on 00, one half on each mixed record and 1 − t on
11. This rule has risk t² at every p.

Proof. At p equal to zero the risk is t². Subtract this value from the
risk at p and collect the remaining powers of p. Their sum factors as
p(p − 1)(4t² + 4t − 1)/2. The last factor in parentheses vanishes by
our choice of t. This calculation explains how to find the offset.
-/

theorem minimax_constant_risk (p t : ℝ) (ht : 4*t^2 + 4*t - 1 = 0) :
    sampleRisk p t (1/2) (1/2) (1-t) = t^2 := by
  calc
    _ = t^2 + p*(p-1)*(4*t^2 + 4*t - 1)/2 := by
      unfold sampleRisk pairAverage
      ring
    _ = t^2 := by rw [ht]; ring

/-!
Theorem. No estimator has a strictly smaller worst risk.

Proof. Suppose R bounds the risk of a competing rule a, b, c, d at every
p. Average its risks at zero, one half and one with respective weights
t, 1 − 2t and t. The weights are nonnegative and sum to one, so this
average is at most R. We need a lower bound for the same average.

Collect the contributions of a. The endpoint contributes ta² and the
middle model contributes (1 − 2t)(a − 1/2)²/4. The coefficient of a² is
(1 + 2t)/4 and the linear coefficient is −(1 − 2t)/4. Completing the
square puts the center at t because 2t(1 + 2t) = 1 − 2t. Symmetry puts
the center for d at 1 − t. The mixed records arise only in the middle
model, so each of their squares is centered at one half. Dropping these
four nonnegative squares leaves the value at the proposed estimator.
That value is t² by constant risk. Thus R is at least t².

Scope. The minimax comparison allows arbitrary real estimates on all four
records of two independent Bernoulli trials. A smaller worst risk need
not give a smaller risk at each p. At p equal to zero the sample mean
already estimates p exactly.
-/

theorem minimax_pair_bound (a b c d R : ℝ)
    (bound : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → sampleRisk p a b c d ≤ R) :
    ((Real.sqrt 2 - 1) / 2)^2 ≤ R := by
  let t := (Real.sqrt 2 - 1) / 2
  have ht : 0 < t ∧ t < 1/2 ∧ 4*t^2 + 4*t - 1 = 0 := minimax_offset
  have hm : 0 ≤ 1-2*t := by linarith [ht.2.1]
  have h₀ := mul_le_mul_of_nonneg_left (bound 0 le_rfl zero_le_one) ht.1.le
  have h₁ := mul_le_mul_of_nonneg_left (bound 1 zero_le_one le_rfl) ht.1.le
  have hmid := mul_le_mul_of_nonneg_left (bound (1/2) (by norm_num) (by norm_num)) hm
  have hA := mul_nonneg (show 0 ≤ 1+2*t by linarith [ht.1])
    (add_nonneg (sq_nonneg (a-t)) (sq_nonneg (d-1+t)))
  have hB := mul_nonneg hm (add_nonneg (sq_nonneg (b-1/2)) (sq_nonneg (c-1/2)))
  have h : t * sampleRisk 0 a b c d + (1-2*t) * sampleRisk (1/2) a b c d +
      t * sampleRisk 1 a b c d =
      t^2 + (1+2*t)*((a-t)^2 + (d-1+t)^2)/4 +
      (1-2*t)*((b-1/2)^2 + (c-1/2)^2)/4 +
      (4*t^2+4*t-1)*(2*a-2*d-2*t+1)/8 := by
    unfold sampleRisk pairAverage
    ring
  rw [ht.2.2, zero_mul, zero_div, add_zero] at h
  have up := add_le_add (add_le_add h₀ hmid) h₁
  rw [h, show t*R + (1-2*t)*R + t*R = R by ring] at up
  change t^2 ≤ R
  have h₄ : (0 : ℝ) ≤ 4 := by norm_num
  exact le_trans (le_add_of_nonneg_right (div_nonneg hA h₄))
    (le_trans (le_add_of_nonneg_right (div_nonneg hB h₄)) up)

/-!
## 8. Testing with a size constraint

The laboratory must decide whether to flag the line. Compare a null
hypothesis p = 1/2 with an alternative p = 3/4. A randomized test lists
four rejection probabilities a, b, c and d in record order. At a record
with entry t, flag the line with probability t. Entries zero and one
give deterministic decisions. The size of this test is its probability
of rejection under the null. Its power is the probability of rejection
under the alternative. A false alarm is a rejection under the null,
and a miss is a failure to reject under the alternative.

The rejection budget α limits the size. Under the null each record costs
the same to reject. Under the alternative the record 11 is nine times
as likely as 00. This suggests spending the budget on 11 first, then on
the mixed records, then on 00. The following comparisons justify that
strategy even against competitors that randomize differently on 01 and 10.
-/

noncomputable def pairSize (a b c d : ℝ) : ℝ := pairAverage (1/2) a b c d

noncomputable def pairPower (a b c d : ℝ) : ℝ := pairAverage (3/4) a b c d

/-!
Example. Rejecting only after two defects has size one quarter and power
nine sixteenths.

Proof. The rejection event is record 11. Its probability is p² by
independence. Square the null and alternative rates separately.
-/

theorem two_defect_test :
    pairSize 0 0 0 1 = 1/4 ∧ pairPower 0 0 0 1 = 9/16 := by
  norm_num [pairSize, pairPower, pairAverage]

/-!
Lemma. Power equals three quarters of size plus (3d − a)/8.

Proof. Each record has null probability one quarter. The alternative
probabilities in sixteenths are 1, 3, 3 and 9. Subtracting three
quarters of the null probabilities leaves coefficients −2, 0, 0 and
6 in sixteenths. Multiply by the rejection entries and simplify.
-/

theorem pair_power_balance (a b c d : ℝ) :
    pairPower a b c d = 3/4 * pairSize a b c d + (3*d-a)/8 := by
  unfold pairPower pairSize pairAverage
  ring

/-!
Theorem. Every test of size at most α has power at most 3α/4 + 3/8.
To attain this bound the test must spend the entire size allowance,
never reject on 00 and always reject on 11. These conditions also suffice.

Proof. The balance formula yields three inequalities. Size cannot exceed
α, a cannot be negative and d cannot exceed one. The gap to the bound
is the sum of three quarters of the unused size, one eighth of a and
three eighths of 1 − d. These terms are nonnegative, so equality requires
each to vanish. Conversely substituting their zero values gives equality.
-/

theorem pair_power_ceiling {a b c d α : ℝ} (ha : 0 ≤ a) (hd : d ≤ 1)
    (hs : pairSize a b c d ≤ α) :
    pairPower a b c d ≤ 3*α/4 + 3/8 ∧
    (pairPower a b c d = 3*α/4 + 3/8 ↔
      pairSize a b c d = α ∧ a = 0 ∧ d = 1) := by
  rw [pair_power_balance]
  constructor
  · linarith
  · constructor
    · intro he
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h, k, l⟩
      linarith

/-!
Exercise. With size allowance three eighths, reject on 11, never on 00
and with probability one quarter on either mixed record. Compute size,
power and miss probability.

Hint. The null assigns probability one half to the two mixed records
together.

Solution. The certain rejection costs one quarter in size. The mixed
records cost another eighth, exhausting the allowance. The equality
criterion gives power 21/32. A miss is the complementary event under
the alternative, so its probability is 11/32.
-/

theorem quarter_randomization :
    pairSize 0 (1/4) (1/4) 1 = 3/8 ∧
    pairPower 0 (1/4) (1/4) 1 = 21/32 ∧
    1 - pairPower 0 (1/4) (1/4) 1 = 11/32 := by
  norm_num [pairSize, pairPower, pairAverage]

/-!
Workshop. Construct a most powerful test for each size allowance α
between one quarter and three quarters inclusive.

Hint. Keep the two extreme decisions from the exercise. Solve for a
common rejection probability on the mixed records.

Solution. Calling the common probability t gives size 1/4 + t/2.
Solving gives t = 2α − 1/2, which ranges from zero to one on the
given interval. This test exhausts the allowance and makes the required
extreme decisions. Its power attains the ceiling. Every competing test
with size at most α satisfies the ceiling, proving optimality.
-/

theorem most_powerful_pair {α : ℝ} (hlo : 1/4 ≤ α) (hhi : α ≤ 3/4) :
    let t := 2*α - 1/2
    0 ≤ t ∧ t ≤ 1 ∧ pairSize 0 t t 1 = α ∧
    pairPower 0 t t 1 = 3*α/4 + 3/8 ∧
    ∀ a b c d : ℝ, 0 ≤ a → d ≤ 1 → pairSize a b c d ≤ α →
      pairPower a b c d ≤ pairPower 0 t t 1 := by
  let t := 2*α - 1/2
  have hs : pairSize 0 t t 1 = α := by
    unfold pairSize pairAverage t
    ring
  have hp : pairPower 0 t t 1 = 3*α/4 + 3/8 := by
    rw [pair_power_balance, hs]
    ring
  have h₀ : 0 ≤ t := by unfold t; linarith
  have h₁ : t ≤ 1 := by unfold t; linarith
  refine ⟨h₀, h₁, hs, hp, ?_⟩
  intro a b c d ha hd h
  exact (pair_power_ceiling ha hd h).1.trans_eq hp.symm

/-!
Theorem. For a budget α between zero and one quarter the largest possible
power is 9α/4. Reject with probability 4α on 11 and never elsewhere.

Proof. The proposed entry lies between zero and one. Multiplying it by
the null and alternative masses gives size α and power 9α/4. For any
competing rule, subtract its power from nine quarters of its size.
The shortfall is (8a + 6b + 6c)/16, which is nonnegative. The size
constraint now yields the required upper bound.
-/

theorem test_small_budget {α : ℝ} (hlo : 0 ≤ α) (hhi : α ≤ 1/4) :
    0 ≤ 4*α ∧ 4*α ≤ 1 ∧ pairSize 0 0 0 (4*α) = α ∧
    pairPower 0 0 0 (4*α) = 9*α/4 ∧
    ∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → pairSize a b c d ≤ α →
      pairPower a b c d ≤ 9*α/4 := by
  unfold pairSize pairPower pairAverage
  refine ⟨by linarith, by linarith, by ring, by ring, ?_⟩
  intro a b c d ha hb hc hs
  linarith

/-!
Theorem. For α between three quarters and one the largest power is
3/4 + α/4. Always reject except on 00, where the rejection probability
is 4α − 3.

Proof. This entry increases from zero to one. The three certain rejections
use size 3/4, and the remaining entry uses exactly the unspent allowance.
Subtract one quarter of size from power. The remainder is
(2b + 2c + 8d)/16, at most 12/16. The proposed rule attains that
maximum and spends the full budget. Together the three formulas give a
continuous polygonal curve with slopes 9/4, 3/4 and 1/4. These are the
ratios of alternative mass to null mass in decreasing order.

Scope. The three constructions cover every size allowance for the two
specified hypotheses. Their comparisons assume only the entry constraints
used in each bound. In an actual randomized test all four entries must be
probabilities.
-/

theorem test_large_budget {α : ℝ} (hlo : 3/4 ≤ α) (hhi : α ≤ 1) :
    0 ≤ 4*α-3 ∧ 4*α-3 ≤ 1 ∧ pairSize (4*α-3) 1 1 1 = α ∧
    pairPower (4*α-3) 1 1 1 = 3/4 + α/4 ∧
    ∀ a b c d : ℝ, b ≤ 1 → c ≤ 1 → d ≤ 1 → pairSize a b c d ≤ α →
      pairPower a b c d ≤ 3/4 + α/4 := by
  unfold pairSize pairPower pairAverage
  refine ⟨by linarith, by linarith, by ring, by ring, ?_⟩
  intro a b c d hb hc hd hs
  linarith

/-!
## 9. Confidence from a single trial

A Bernoulli trial succeeds with probability p and fails with probability
1 − p. A confidence procedure reports an interval after seeing the outcome.
Its coverage at p is the probability, computed before sampling, that the
reported interval contains p. A confidence level of 1 − α requires coverage
at least 1 − α for every admissible p.

Fix a cut c between zero and one inclusive. After failure report the
closed interval from 0 to 1 − c. After success
report the closed interval from c to 1. Both intervals have length 1 − c.
For p between zero and one we can count the two outcomes separately.
-/

noncomputable def trialCoverage (p c : ℝ) : ℝ :=
  (if p ≤ 1 - c then 1 - p else 0) + (if c ≤ p then p else 0)

/-!
Theorem. Cutting off α at the appropriate end gives confidence level
1 − α whenever 0 ≤ α ≤ 1/2.

Proof. The intervals overlap because α ≤ 1 − α. Inside the overlap both
outcomes cover p. Below the overlap only failure covers p and its probability
1 − p exceeds 1 − α. Above the overlap only success covers p and its
probability p exceeds 1 − α. The closed endpoints belong to the overlap.
-/

theorem trial_confidence {p α : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (ha : 0 ≤ α) (ha1 : α ≤ 1 / 2) :
    1 - α ≤ trialCoverage p α ∧ trialCoverage p α ≤ 1 := by
  unfold trialCoverage
  split <;> split <;> constructor <;> linarith

/-!
Example. For a cut of one tenth, coverage at p = 1/20 is 19/20, but
at p = 1/10 it is one.

Proof. The first parameter lies below the success interval. The second
is its left endpoint, so the success probability now contributes as well.
-/

theorem trial_boundary :
    trialCoverage (1/20) (1/10) = 19/20 ∧ trialCoverage (1/10) (1/10) = 1 := by
  norm_num [trialCoverage]

/-!
Exercise. What happens to coverage at p = 1/2 if the cut exceeds 1/2?

Hint. Test the midpoint against each of the two closed intervals.

Solution. The failure interval ends strictly before the midpoint and
the success interval starts strictly after it. Neither outcome covers.
-/

theorem trial_gap {c : ℝ} (hc : 1/2 < c) : trialCoverage (1/2) c = 0 := by
  unfold trialCoverage
  rw [ite_eq_right (by linarith : ¬ (1 : ℝ)/2 ≤ 1 - c),
      ite_eq_right (by linarith : ¬ c ≤ (1 : ℝ)/2), add_zero]

/-!
Workshop. Keep the required level 1 − α. Show that any larger cut c
up to 1/2 breaks the guarantee somewhere. Produce the parameter explicitly.

Hint. Look in the strip between the old and new success endpoints.

Solution. Choose p = (α + c)/2. It lies strictly between α and c,
and c ≤ 1 − c. Only the failure interval covers p, giving probability
1 − p strictly below 1 − α. This exhibits a violation even for a very
small increase of the cut.
-/

theorem trial_larger_cut {α c : ℝ} (ha : 0 ≤ α) (hac : α < c) (hc : c ≤ 1/2) :
    0 ≤ (α+c)/2 ∧ (α+c)/2 ≤ 1 ∧ trialCoverage ((α+c)/2) c < 1 - α := by
  refine ⟨by linarith, by linarith, ?_⟩
  unfold trialCoverage
  rw [ite_eq_left (by linarith : (α+c)/2 ≤ 1-c), ite_eq_right (by linarith : ¬ c ≤ (α+c)/2)]
  linarith

/-!
Theorem. For an error allowance α between zero and one half, the required
coverage holds at every p exactly when the cut c does not exceed α.

Proof. If c is at most α, use the coverage theorem with c in place of
α. Its guarantee of 1 − c is at least 1 − α. Conversely, suppose c
exceeds α. For c at most one half, the parameter from the workshop
violates the guarantee. For larger c the midpoint has coverage zero,
while the required level is at least one half.

The same calculation can be read as a test. For a proposed value of p,
reject it if the observed interval misses it. Under that value, the
chance of rejection is one minus coverage. A level guarantee for every p
therefore controls the size of every one of these tests.

Scope. This comparison concerns the two closed intervals shortened by
equal amounts at opposite ends. Coverage describes the behavior of a
procedure over repeated samples. It assigns no distribution to p after
the observation has been made.
-/

theorem trial_cut_criterion {α c : ℝ} (ha : 0 ≤ α) (hu : α ≤ 1/2)
    (hc : 0 ≤ c) :
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 → 1 - α ≤ trialCoverage p c) ↔ c ≤ α := by
  constructor
  · intro h
    by_contra hbad
    have hac : α < c := lt_of_not_ge hbad
    by_cases hhalf : c ≤ 1/2
    · obtain ⟨h₁, h₂, h₃⟩ := trial_larger_cut ha hac hhalf
      exact (not_le_of_gt h₃) (h _ h₁ h₂)
    · have hmid := h (1/2) (by norm_num) (by norm_num)
      rw [trial_gap (lt_of_not_ge hhalf)] at hmid
      linarith
  · intro h p hp hp1
    exact (sub_le_sub_left h 1).trans (trial_confidence hp hp1 hc (h.trans hu)).1

/-!
## 10. From mean square error to consistency

A finite sampling distribution is a list of pairs (x,w). The estimate
is x and its probability is the magnitude of w. For a probability model
these masses sum to one. Repeated estimates are allowed. The expectation
of a function f is the sum of its values multiplied by their masses.
Taking f(x) = (x − p)² gives the mean square error at a target p.
-/

noncomputable def riskSum (f : ℝ → ℝ) : List (ℝ × ℝ) → ℝ
  | [] => 0
  | (x,w) :: xs => |w| * f x + riskSum f xs

/-!
Lemma. Multiply the probability of squared error at least b by b.
The product cannot exceed the mean square error.

Proof. On a row meeting the threshold, the squared error pays at least
b. On every other row it pays at least zero. Multiply each comparison
by the nonnegative mass and add. Formally the empty table contributes
zero and adjoining a row adds one more instance of the comparison.
-/

theorem risk_tail_bound (p b : ℝ) (rows : List (ℝ × ℝ)) :
    b * riskSum (fun x => if b ≤ (x-p)^2 then 1 else 0) rows ≤
      riskSum (fun x => (x-p)^2) rows := by
  induction rows with
  | nil => simp [riskSum]
  | cons row rows ih =>
    obtain ⟨x, w⟩ := row
    simp only [riskSum]
    rw [mul_add, mul_left_comm b |w|]
    refine add_le_add ?_ ih
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg w)
    split
    · rw [mul_one]
      assumption
    · rw [mul_zero]
      exact sq_nonneg _

/-!
Example. An estimator reports 0 and 1 with equal probability when the
target is 1/2. At threshold 1/4 the preceding bound is exact.

Proof. Both squared errors equal 1/4, so the tail probability equals
one. The two weighted losses are each 1/8.
-/

theorem risk_fair_coin :
    riskSum (fun x => if (1:ℝ)/4 ≤ (x-1/2)^2 then 1 else 0)
      [(0,1/2),(1,1/2)] = 1 ∧
    riskSum (fun x => (x-1/2)^2) [(0,1/2),(1,1/2)] = 1/4 := by
  norm_num [riskSum]

/-!
Exercise. Bound p(1 − p) uniformly and identify the parameter attaining
the largest value.

Hint. Complete a square centered at the fair coin.

Solution. Subtracting p(1 − p) from 1/4 leaves (p − 1/2)².
This square is nonnegative and vanishes at p = 1/2.
-/

theorem risk_coin_ceiling (p : ℝ) :
    p*(1-p) ≤ 1/4 ∧ (1/2 : ℝ)*(1-1/2) = 1/4 := by
  constructor
  · nlinarith [sq_nonneg (p-1/2)]
  · norm_num

/-!
Corollary. Only a fair coin attains this ceiling.

Proof. Equality forces the square in the preceding solution to vanish.
A real square vanishes exactly when its base does.
-/

theorem risk_coin_equality (p : ℝ) :
    p*(1-p) = 1/4 ↔ p = 1/2 := by
  constructor
  · intro h
    have hz : (p-1/2)^2 = 0 := by nlinarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
  · rintro rfl
    norm_num

/-!
Consistency in probability means that for every positive error tolerance ε
and probability tolerance δ, the probability of absolute error at least ε
is below δ for all sufficiently large sample sizes. We test this event by
comparing the squared error with ε².

Workshop. Suppose n times the mean square error is at most p(1 − p)
for each positive sample size n. Prove consistency with a cutoff independent
of the parameter.

Hint. Choose the cutoff strictly above 1 divided by 4δε².

Solution. Take a natural number N above that quotient. If n ≥ N then
nδε² exceeds 1/4. A tail probability at least δ would make n times the
mean square error at least nε²δ by the lemma. This contradicts the
uniform ceiling. We can choose N before seeing p or the sampling table.
-/

theorem risk_uniform_cutoff {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (p : ℝ) (rows : List (ℝ × ℝ)),
      (n : ℝ) * riskSum (fun x => (x-p)^2) rows ≤ p*(1-p) →
      riskSum (fun x => if ε^2 ≤ (x-p)^2 then 1 else 0) rows < δ := by
  have hpos : 0 < ε^2 * δ := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt ((1/4 : ℝ) / (ε^2 * δ))
  refine ⟨N, ?_⟩
  intro n hn p rows hr
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hcut := (div_lt_iff₀ hpos).mp (lt_of_lt_of_le hN hn')
  apply lt_of_not_ge
  intro h
  have lower := (mul_le_mul_of_nonneg_left h (sq_nonneg ε)).trans
    (risk_tail_bound p (ε^2) rows)
  have total := (mul_le_mul_of_nonneg_left lower (Nat.cast_nonneg n : (0 : ℝ) ≤ n)).trans
    (hr.trans (risk_coin_ceiling p).1)
  exact (not_le_of_gt hcut) total

/-!
The workshop gives a condition on an estimator. To use it, let us
actually build the distribution of a sample proportion for any sample
size and prove the required rate. We keep a separate row for each
history, even when two histories give the same count.

Definition. Start at count zero with mass one. For each new independent
trial replace every row of count x and weight w by two rows. Failure
keeps the count and multiplies the weight by 1 − p. Success raises the
count by one and multiplies the weight by p. The same split on every
history expresses the independence assumption.
-/

noncomputable def splitTrial (p : ℝ) : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => []
  | (x,w) :: xs => (x,w*(1-p)) :: (x+1,w*p) :: splitTrial p xs

noncomputable def trialTree (p : ℝ) : ℕ → List (ℝ × ℝ) → List (ℝ × ℝ)
  | 0, rows => rows
  | n+1, rows => trialTree p n (splitTrial p rows)

noncomputable def trialCounts (p : ℝ) (n : ℕ) : List (ℝ × ℝ) :=
  trialTree p n [(0,1)]

/-!
Lemma. To sum a payment f over a split table we can instead pay the
weighted average of f at x and x + 1 in each original row.

Proof. The children of a row have masses given by its old mass times
1 − p and p. Both factors are nonnegative, so taking the magnitude
of the weight preserves the factors. Pull out the common mass and
combine the two payments. Sum this identity over the original rows.
-/

theorem split_trial_average {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (f : ℝ → ℝ)
    (rows : List (ℝ × ℝ)) :
    riskSum f (splitTrial p rows) =
      riskSum (fun x => weightedPair p (f x) (f (x+1))) rows := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    obtain ⟨x, w⟩ := row
    simp only [splitTrial, riskSum, abs_mul, abs_of_nonneg hp,
      abs_of_nonneg (sub_nonneg.mpr hu), ih, weightedPair]
    ring

/-!
Theorem. The table construction agrees with the backward averaging
recursion of Chapter 3 for every payment and every starting table.

Proof. With no trials remaining both methods pay f immediately. For
n + 1 trials split the starting rows once. By induction the remaining
n trials pay the Chapter 3 average on each child. Combine those two
payments by the lemma. This is precisely the recursion for n + 1.
-/

theorem trial_tree_average {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (f : ℝ → ℝ)
    (n : ℕ) (rows : List (ℝ × ℝ)) :
    riskSum f (trialTree p n rows) = riskSum (coinAverage p f n) rows := by
  induction n generalizing rows with
  | zero =>
    have h : coinAverage p f 0 = f := by funext x; rw [coinAverage]
    rw [trialTree, h]
  | succ n ih =>
    rw [trialTree, ih, split_trial_average hp hu]
    have h : coinAverage p f (n+1) =
        fun x => weightedPair p (coinAverage p f n x) (coinAverage p f n (x+1)) := by
      funext x
      rw [coinAverage]
    rw [h]

/-!
Corollary. At size n the total mass is one and the mean squared
distance of the count from np is np(1 − p).

Proof. Start with one row of count zero and unit mass. Use the theorem
first with a constant payment of one and then with the squared distance
from np. Chapter 3 gives both averages.
-/

theorem trial_count_moments {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (n : ℕ) :
    riskSum (fun _ => 1) (trialCounts p n) = 1 ∧
    riskSum (fun x => (x-(n : ℝ)*p)^2) (trialCounts p n) = (n : ℝ)*p*(1-p) := by
  simp [trialCounts, trial_tree_average hp hu, riskSum,
    (coin_average_mean p n 0).1, (coin_count_moments p n).2]

/-!
Definition. At positive size n the sample proportion replaces each count
x by x/n and leaves its weight unchanged.
-/

noncomputable def proportions (n : ℕ) : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => []
  | (x,w) :: xs => (x/(n : ℝ),w) :: proportions n xs

/-!
Lemma. The transformation preserves total mass. Multiplying its mean
square error by n² recovers the count's second moment about np.

Proof. Each row keeps its weight. Since n is positive we have
n(x/n − p) = x − np. Square, multiply by the weight and add.
-/

theorem proportion_scale {n : ℕ} (hn : 0 < n) (p : ℝ) (rows : List (ℝ × ℝ)) :
    riskSum (fun _ => 1) (proportions n rows) = riskSum (fun _ => 1) rows ∧
    (n : ℝ)^2 * riskSum (fun x => (x-p)^2) (proportions n rows) =
      riskSum (fun x => (x-(n : ℝ)*p)^2) rows := by
  have hn' : (n : ℝ) ≠ 0 := (show (0 : ℝ) < n from Nat.cast_pos.mpr hn).ne'
  induction rows with
  | nil => simp [proportions, riskSum]
  | cons row rows ih =>
    obtain ⟨x, w⟩ := row
    constructor
    · simp only [proportions, riskSum, ih.1]
    · simp only [proportions, riskSum]
      rw [mul_add, ih.2]
      have h : (n : ℝ) * (x / (n : ℝ) - p) = x - (n : ℝ)*p := by
        rw [mul_sub, mul_div_cancel₀ _ hn']
      rw [mul_left_comm ((n : ℝ)^2) |w|, ← mul_pow, h]

/-!
Theorem. For n positive the sampling table of the proportion has mass
one. Its mean square error multiplied by n is exactly p(1 − p).

Proof. By the last two results, n² times the error is np(1 − p).
Cancel one factor of n. Mass is preserved in both constructions.
-/

theorem proportion_rate {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) :
    riskSum (fun _ => 1) (proportions n (trialCounts p n)) = 1 ∧
    (n : ℝ) * riskSum (fun x => (x-p)^2) (proportions n (trialCounts p n)) =
      p*(1-p) := by
  have h := proportion_scale hn p (trialCounts p n)
  have k := trial_count_moments hp hu n
  refine ⟨h.1.trans k.1, ?_⟩
  apply mul_left_cancel₀ (show (0 : ℝ) < n from Nat.cast_pos.mpr hn).ne'
  rw [← mul_assoc, ← pow_two, h.2, k.2, mul_assoc]

/-!
Theorem. The sample proportion is uniformly consistent over the entire
unit interval. For every ε and δ strictly positive there is a positive
cutoff N such that at every size n at least N, for every p, the
probability of absolute error at least ε is less than δ.

Proof. Raise the workshop cutoff to at least one, so the rate theorem
applies. The event used there is exactly the event we want. Squaring
preserves order on nonnegative numbers and the square of the absolute
error is the squared error. The same cutoff therefore works for every p,
including the boundary probabilities zero and one.

Scope. The sampling theorem concerns independent Bernoulli trials at a
common rate. The finite tail bound also applies to other estimators.
For those estimators a probability interpretation requires mass one, and
the rate assumption must be justified separately.
-/

theorem proportion_uniform_consistency {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      riskSum (fun x => if ε ≤ |x-p| then 1 else 0)
        (proportions n (trialCounts p n)) < δ := by
  obtain ⟨N, hN⟩ := risk_uniform_cutoff he hd
  refine ⟨N+1, Nat.succ_pos _, ?_⟩
  intro n hn p hp hu
  have hpos : 0 < n := lt_of_lt_of_le (Nat.succ_pos N) hn
  have h := hN n ((Nat.le_succ N).trans hn) p _ (proportion_rate hpos hp hu).2.le
  have event (x : ℝ) : ε ≤ |x-p| ↔ ε^2 ≤ (x-p)^2 := by
    rw [← sq_le_sq₀ he.le (abs_nonneg (x-p)), sq_abs]
  simpa only [event] using h

/-!
## 11. Variation within and between groups

Two laboratories measure the same specimen twice. Write a,b for the first
pair and c,d for the second. Analysis of variance separates disagreement
inside each laboratory from a difference between the two laboratory means.
We measure variation by sums of squared distances.

Lemma. The sum of squared distances of two readings from a common center
m equals half their squared difference plus twice the squared distance
from their mean to m.

Proof. The readings are their mean plus and minus half the difference.
Squaring the two distances and adding cancels the opposite cross terms.
The two copies of the squared half difference give the first term.
-/

theorem lab_pair_split (a b m : ℝ) :
    (a-m)^2 + (b-m)^2 = (a-b)^2 / 2 + 2*((a+b)/2-m)^2 := by
  ring

/-!
Definition. The within-group sum W uses each laboratory's own mean.
The pair identity reduces it to two squared differences. The between-group
sum B uses the two means, each counted twice, about the grand mean of
all four readings. Since the latter is halfway between the group means,
B is the square of their difference.
-/

noncomputable def labWithin (a b c d : ℝ) : ℝ :=
  (a-b)^2 / 2 + (c-d)^2 / 2

noncomputable def labBetween (a b c d : ℝ) : ℝ :=
  ((a+b)/2 - (c+d)/2)^2

/-!
Theorem. The total squared distance from the grand mean equals W + B.

Proof. Apply the pair identity to each laboratory with the grand mean
as center. Collect the first terms to obtain W. Each group mean differs
from the grand mean by half the difference of the group means in magnitude.
The four remaining squared half differences therefore add up to B.
-/

theorem lab_anova (a b c d : ℝ) :
    let m := (a+b+c+d)/4
    (a-m)^2 + (b-m)^2 + ((c-m)^2 + (d-m)^2) =
      labWithin a b c d + labBetween a b c d := by
  dsimp only
  rw [lab_pair_split, lab_pair_split c d]
  unfold labWithin labBetween
  ring

/-!
Example. The laboratories report (1,3) and (5,7). Of the total variation
20, the within-group term accounts for 4 and the between-group term for 16.

Proof. Each difference inside a pair has magnitude two and contributes
two. The means 2 and 6 differ by four. Squaring gives 16, and the total
follows by addition.
-/

theorem lab_readings :
    labWithin 1 3 5 7 = 4 ∧ labBetween 1 3 5 7 = 16 ∧
      labWithin 1 3 5 7 + labBetween 1 3 5 7 = 20 := by
  norm_num [labWithin, labBetween]

/-!
Exercise. Characterize exactly when the within-group sum vanishes.

Hint. Each summand is nonnegative.

Solution. If their sum is zero then each squared difference must be
zero, since the other cannot be negative. Thus the two readings agree
inside each laboratory. Conversely identical readings give zero in
both differences, even if the laboratories disagree with one another.
-/

theorem lab_repeatability (a b c d : ℝ) :
    labWithin a b c d = 0 ↔ a = b ∧ c = d := by
  unfold labWithin
  constructor
  · intro h
    have h₁ : (a-b)^2 = 0 := by linarith [sq_nonneg (a-b), sq_nonneg (c-d)]
    have h₂ : (c-d)^2 = 0 := by linarith [sq_nonneg (a-b), sq_nonneg (c-d)]
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp h₁), sub_eq_zero.mp (sq_eq_zero_iff.mp h₂)⟩
  · rintro ⟨rfl, rfl⟩
    ring

/-!
Workshop. A calibration correction t is added to both readings of the
second laboratory. Find a correction eliminating B, show that it is
unique and verify that it leaves W unchanged.

Hint. Track the second mean and the second difference separately.

Solution. The correction increases the second mean by t and cancels in
the second difference. Thus W is invariant. The new B vanishes exactly
when the second mean plus t equals the first mean, which uniquely
determines t as the first mean minus the second.
-/

theorem lab_calibration (a b c d t : ℝ) :
    labWithin a b (c+t) (d+t) = labWithin a b c d ∧
    (labBetween a b (c+t) (d+t) = 0 ↔ t = (a+b)/2 - (c+d)/2) := by
  unfold labWithin labBetween
  constructor
  · ring
  · rw [sq_eq_zero_iff]
    constructor <;> intro h <;> linarith

/-!
Theorem. Compare two prediction rules. The first uses a separate fitted
value for each laboratory. The second requires a single fitted value
for all four measurements. The least possible losses are W and W + B,
respectively. Requiring a common fit therefore costs exactly B.

Proof. Give the first laboratory any prediction x and the second any
prediction y. The pair identity writes the total loss as W plus twice
the sum of the squared distances of x and y from their respective means.
Those two squares vanish at the separate means. For a common prediction
z, write z as the grand mean plus a displacement. Expanding the four
squares cancels the linear terms because deviations from the grand mean
sum to zero. This leaves W + B plus four times the squared displacement.
The grand mean makes this last penalty vanish.

Scope. Each group has exactly two observations. The gain from fitting
the groups separately is descriptive. Testing whether the gain can be
explained by chance also requires a sampling model.
-/

noncomputable def labLoss (a b c d x y : ℝ) : ℝ :=
  (a-x)^2 + (b-x)^2 + ((c-y)^2 + (d-y)^2)

theorem lab_fit_cost (a b c d x y z : ℝ) :
    let m := (a+b+c+d)/4
    labWithin a b c d ≤ labLoss a b c d x y ∧
    labLoss a b c d ((a+b)/2) ((c+d)/2) = labWithin a b c d ∧
    labWithin a b c d + labBetween a b c d ≤ labLoss a b c d z z ∧
    labLoss a b c d m m = labWithin a b c d + labBetween a b c d := by
  dsimp only
  refine ⟨?_, ?_, ?_, lab_anova a b c d⟩
  · unfold labLoss labWithin
    rw [lab_pair_split, lab_pair_split c d]
    linarith [sq_nonneg ((a+b)/2-x), sq_nonneg ((c+d)/2-y)]
  · unfold labLoss labWithin
    ring
  · have h : labLoss a b c d z z = labWithin a b c d +
        labBetween a b c d + 4*(z-(a+b+c+d)/4)^2 := by
      unfold labLoss labWithin labBetween
      ring
    rw [h]
    linarith [sq_nonneg (z-(a+b+c+d)/4)]

/-!
## 12. Fitting a line at three design points

At inputs −1, 0 and 1 we observe responses u, v and w. A line with
intercept a and slope b predicts a − b, a and a + b. A residual is an
observed response minus its prediction. Least squares chooses a and b
to minimize the sum of the three squared residuals.
-/

noncomputable def lineLoss (u v w a b : ℝ) : ℝ :=
  (u - (a-b))^2 + (v-a)^2 + (w - (a+b))^2

/-!
Lemma. At intercept A = (u + v + w)/3 and slope B = (w − u)/2,
the residuals sum to zero and the two outside residuals are equal.

Proof. The sum is u + v + w − 3A because the slopes cancel. The last
residual minus the first is w − u − 2B. Our two choices set both
expressions to zero. These are the normal equations for this design.
-/

theorem line_normal_equations (u v w : ℝ) :
    let a := (u+v+w)/3
    let b := (w-u)/2
    (u-(a-b)) + (v-a) + (w-(a+b)) = 0 ∧ u-(a-b) = w-(a+b) := by
  constructor <;> ring

/-!
Theorem. The proposed line minimizes the loss. Moving its intercept by
h and its slope by k increases the loss by exactly 3h² + 2k².

Proof. The predictions change by h − k, h and h + k. In the expansion
of the new squared residuals, the terms linear in h sum to zero by the
first normal equation. The terms linear in k cancel by the second.
The sum of squared prediction changes is 3h² + 2k², which is nonnegative.
-/

theorem line_loss_increase (u v w h k : ℝ) :
    let a := (u+v+w)/3
    let b := (w-u)/2
    lineLoss u v w (a+h) (b+k) = lineLoss u v w a b + 3*h^2 + 2*k^2 ∧
    lineLoss u v w a b ≤ lineLoss u v w (a+h) (b+k) := by
  dsimp only
  constructor
  · unfold lineLoss
    ring
  · unfold lineLoss
    nlinarith [sq_nonneg h, sq_nonneg k]

/-!
Example. For responses 1, 2 and 6 the fitted line has intercept 3,
slope 5/2 and loss 3/2.

Proof. The response sum is nine and the endpoint difference is five.
The fitted responses are 1/2, 3 and 11/2. Squaring the residuals
1/2, −1 and 1/2 gives contributions 1/4, 1 and 1/4.
-/

theorem line_three_readings :
    (1+2+6 : ℝ)/3 = 3 ∧ (6-1 : ℝ)/2 = 5/2 ∧ lineLoss 1 2 6 3 (5/2) = 3/2 := by
  norm_num [lineLoss]

/-!
Example. Read the residual diagram with responses 0, 4 and 2. The line
has intercept two and slope one, with total loss six.

Proof. The sum of responses is six and the change between the endpoints
is two. The three fitted values are 1, 2 and 3. Subtracting these from
the observations gives residuals −1, 2 and −1. The outside residuals
agree and all three sum to zero. Their squares sum to 1 + 4 + 1.
-/

theorem line_diagram :
    (0+4+2 : ℝ)/3 = 2 ∧ (2-0 : ℝ)/2 = 1 ∧
    (0-(2-1) : ℝ) = -1 ∧ (4-2 : ℝ) = 2 ∧ (2-(2+1) : ℝ) = -1 ∧
    lineLoss 0 4 2 2 1 = 6 := by
  norm_num [lineLoss]

/-!
Exercise. Can a different line tie the least squares fit?

Hint. Apply the loss increase identity to the differences of coefficients.

Solution. Equality forces 3h² + 2k² to vanish. Both squares are
nonnegative and have positive coefficients, so both increments vanish.
Conversely zero increments leave the predictions unchanged.
-/

theorem line_unique_fit (u v w h k : ℝ) :
    let a := (u+v+w)/3
    let b := (w-u)/2
    lineLoss u v w (a+h) (b+k) = lineLoss u v w a b ↔ h = 0 ∧ k = 0 := by
  dsimp only
  rw [(line_loss_increase u v w h k).1]
  constructor
  · intro he
    have hh : h^2 = 0 := by linarith [sq_nonneg h, sq_nonneg k]
    have hk : k^2 = 0 := by linarith [sq_nonneg h, sq_nonneg k]
    exact ⟨sq_eq_zero_iff.mp hh, sq_eq_zero_iff.mp hk⟩
  · rintro ⟨rfl, rfl⟩
    ring

/-!
Workshop. A scientist wants to detect curvature using only the three
responses. Express the minimum loss in terms of the second difference
u − 2v + w and give an exact criterion for a perfect fit.

Hint. The outside residuals coincide. Determine either one from the
second difference, which is zero for any line.

Solution. If each outside residual is r, the center residual is −2r.
The second difference of the residuals is therefore 6r. Subtracting
the fitted line preserves the second difference, so r = (u − 2v + w)/6.
The minimum loss is 6r² and vanishes exactly when v is the average
of the outside responses.
-/

theorem line_second_difference (u v w : ℝ) :
    let loss := lineLoss u v w ((u+v+w)/3) ((w-u)/2)
    loss = (u-2*v+w)^2 / 6 ∧ (loss = 0 ↔ v = (u+w)/2) := by
  have he : lineLoss u v w ((u+v+w)/3) ((w-u)/2) = (u-2*v+w)^2 / 6 := by
    unfold lineLoss
    ring
  refine ⟨he, ?_⟩
  rw [he]
  constructor
  · intro h
    have hz : (u-2*v+w)^2 = 0 := by linarith
    linarith [sq_eq_zero_iff.mp hz]
  · intro h
    rw [show u-2*v+w = 0 by linarith]
    norm_num

/-!
Theorem. Suppose another line increases the fitted intercept by h and the
slope by k. At any input x its prediction differs by h + xk. The square
of that difference is at most the increase in loss times 1/3 + x²/2.
Equality holds exactly when 3xh = 2k.

Proof. Substitute 3h² + 2k² for the increase in loss. Multiply the
proposed bound out and subtract the squared prediction change. What
remains is (3xh − 2k)²/6. This is nonnegative, and vanishes exactly
under the stated condition. Thus a small loss increase constrains the
prediction most tightly at the center. Far from the observed inputs,
a change in slope can have a much larger effect.

Scope. This is a deterministic comparison of fitted lines. Neither the
prediction bound nor the observed second difference quantifies sampling
uncertainty without an additional error model.
-/

theorem line_prediction_bound (u v w h k x : ℝ) :
    let a := (u+v+w)/3
    let b := (w-u)/2
    let gain := lineLoss u v w (a+h) (b+k) - lineLoss u v w a b
    (h+x*k)^2 ≤ (1/3+x^2/2)*gain ∧
    ((h+x*k)^2 = (1/3+x^2/2)*gain ↔ 3*x*h = 2*k) := by
  dsimp only
  rw [(line_loss_increase u v w h k).1]
  have hid : (1/3+x^2/2)*(3*h^2+2*k^2) = (h+x*k)^2 + (3*x*h-2*k)^2/6 := by ring
  have heq (r : ℝ) : r + 3*h^2 + 2*k^2 - r = 3*h^2 + 2*k^2 := by ring
  rw [heq, hid]
  constructor
  · linarith [sq_nonneg (3*x*h-2*k)]
  · constructor
    · intro he
      have hz : (3*x*h-2*k)^2 = 0 := by linarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
    · intro he
      rw [sub_eq_zero.mpr he]
      ring

end MathBooks.Inference
