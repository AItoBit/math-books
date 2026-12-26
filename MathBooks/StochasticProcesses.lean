-- Adapted from AItoBit/mathematics (Apache 2.0). Changes include the exposition,
-- scoped chapter declarations and additional consequences of the earlier proofs.
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.Probability.StrongLaw
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace MathBooks.StochasticProcesses

/-!
# Stochastic Processes

[Open the book](books/StochasticProcesses.pdf#page=1)

Imagine a queue at a ticket counter. The arrival count, the number waiting and the delay of
the next customer are three different processes. Which observations describe the future, and
when do long averages hide short bursts of activity?

Reading routes. Follow Chapters 1–3, 7 and 9 for arrivals, queues and comparisons. Follow
Chapters 1 and 4–6 for transition rules and stopping. Chapter 8 treats Gaussian motion and
Chapter 10 returns to the accuracy of count models.

Conventions. A probability measure assigns total mass one, is nonnegative and adds over
countably many disjoint events. An event belongs to a σ-algebra, a collection containing the
whole space and closed under complements and countable unions. A random variable is a
measurable function of the outcome. Its law assigns each measurable set the probability that
the value lies there. Expectation means integration with respect to the probability measure.
Almost surely means except on an event of probability zero. A process is a family of random
variables indexed by time. Fixing an outcome gives a path.
-/

/-!
## 1. Conditioning, tails and moments

[Read chapter 1](books/StochasticProcesses.pdf#page=3)

For an event B of positive probability, conditioning on B restricts the sample space to B and
renormalizes by its probability. In Lean probabilities are extended nonnegative numbers. The
conditioning formulas below use Mathlib's convention that conditioning on a null event gives
the zero measure.
-/

section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped BigOperators Topology ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-!
Lemma. The probability of any countable union is at most the sum of the probabilities.

Proof. For measurable sets subtract the earlier sets from each new one. The disjoint pieces
have the same union and each piece has at most its original mass. For arbitrary sets choose
measurable supersets of equal outer measure. This proves the claimed bound for any measure.
-/

theorem boole (μ : Measure Ω) (A : ℕ → Set Ω) :
    μ (⋃ i, A i) ≤ ∑' i, μ (A i) := measure_iUnion_le A

/-!
Theorem. Split the probability of A into the two conditional probabilities given B and its
complement, weighted by the sizes of their conditioning events.

Proof. Each weighted term is the probability of its respective intersection with A. These
intersections partition A. Measurability of B gives this split even for outer measure of A.
-/

theorem total_probability (μ : Measure Ω) [IsProbabilityMeasure μ] {B : Set Ω}
    (hB : MeasurableSet B) (A : Set Ω) :
    μ[A|B] * μ B + μ[A|Bᶜ] * μ Bᶜ = μ A := cond_add_cond_compl_eq hB μ

/-!
Exercise. Express the conditional probability of A given B using the reverse conditional
probability.

Hint. Write the mass of the intersection in two orders.

Solution. The probability of B given A times the probability of A equals the intersection
probability. Multiply by the reciprocal of the probability of B. For null B the intersection
also has zero mass and the extended product is zero.
-/

theorem bayes (μ : Measure Ω) [IsProbabilityMeasure μ] {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    μ[A|B] = (μ B)⁻¹ * μ[B|A] * μ A :=
  cond_eq_inv_mul_cond_mul hB hA μ

/-!
Theorem. The mean of a nonnegative integrable variable equals the area under its upper tail.

Proof. At each outcome where X is nonnegative, the interval from zero up to X has length X.
Integrate its indicator first over heights, then interchange the order by Tonelli. The inner
probability at height t becomes the chance that X exceeds t.
-/

theorem mean_from_tail (μ : Measure Ω) {X : Ω → ℝ}
    (hX : Integrable X μ) (hn : 0 ≤ᵐ[μ] X) :
    (∫ ω, X ω ∂μ) = ∫ t in Ioi 0, μ.real {ω | t < X ω} :=
  hX.integral_eq_integral_meas_lt hn

/-!
Example. For rate r and elapsed times s and t, the exponential survival ratio at s + t
relative to s equals survival at t.

Proof. Split the exponential of the sum into a product. The common exponential is positive and
cancels. The algebraic identity also holds for arbitrary real arguments.
-/

theorem exponential_memoryless (r s t : ℝ) :
    Real.exp (-r * (s + t)) / Real.exp (-r * s) = Real.exp (-r * t) := by
  rw [mul_add, Real.exp_add, mul_comm, mul_div_cancel_right₀ _ (Real.exp_ne_zero _)]

/-!
Lemma. For positive u, the inequality −log u ≤ t is equivalent to u ≥ exp(−t).

Proof. Reverse the sign and apply the increasing exponential. Its inverse is the logarithm on
positive numbers.
-/

theorem neg_log_le_iff {u : ℝ} (hu : 0 < u) (t : ℝ) :
    -Real.log u ≤ t ↔ Real.exp (-t) ≤ u := by
  rw [← Real.log_le_log_iff (Real.exp_pos _) hu, Real.log_exp]
  constructor <;> intro h <;> linarith

/-!
Lemma. If a second moment q satisfies q ≤ am for mean m, then q − m² ≤ a²/4.

Proof. Replace q by am and complete the square. The difference between the proposed upper
bound and am − m² is the nonnegative square of m − a/2.
-/

theorem bounded_variance_from_moments (a m q : ℝ) (h : q ≤ a * m) :
    q - m ^ 2 ≤ a ^ 2 / 4 := by nlinarith [sq_nonneg (m - a / 2)]

/-!
Workshop. Bound the variance of a variable taking values between zero and a almost surely.

Hint. Multiply the upper bound by the nonnegative variable.

Solution. The pointwise inequality X² ≤ aX passes through expectation. Apply the moment lemma
with m the mean and q the second moment. This proves a²/4 as an upper bound.
-/

theorem bounded_variance (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {a : ℝ} (hi : Integrable X μ) (hq : Integrable (fun x => X x ^ 2) μ)
    (hX : ∀ᵐ x ∂μ, X x ∈ Icc 0 a) :
    (∫ x, X x ^ 2 ∂μ) - (∫ x, X x ∂μ) ^ 2 ≤ a ^ 2 / 4 := by
  apply bounded_variance_from_moments
  rw [← integral_const_mul]
  apply integral_mono_ae hq (hi.const_mul a)
  filter_upwards [hX] with x hx
  simpa only [pow_two] using mul_le_mul_of_nonneg_right hx.2 hx.1

/-!
Exercise. Solve the first-step equation a = p + (1 − p)a² when p differs from one.

Hint. One is always a root.

Solution. Move all terms to one side and factor as (a − 1)((1 − p)a − p). A zero product
forces a = 1 or a = p/(1 − p). Choosing the actual hitting probability may require additional
boundary information.
-/

theorem hitting_equation_roots (p a : ℝ) (hp : p ≠ 1)
    (ha : a = p + (1 - p) * a ^ 2) :
    a = 1 ∨ a = p / (1 - p) := by
  have hz : (a - 1) * ((1 - p) * a - p) = 0 := by nlinarith
  rcases mul_eq_zero.mp hz with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · right
    apply (eq_div_iff (sub_ne_zero.mpr (Ne.symm hp))).mpr
    linarith

/-!
Example. The quadratic x(k − x) satisfies the fair nearest-neighbor waiting-time recurrence.

Proof. The arithmetic mean of the values at x − 1 and x + 1 equals the value at x minus one by
expansion. Adding one step restores the value at x.
-/

theorem fair_ruin_time_recurrence (k x : ℝ) :
    x * (k - x) = 1 + ((x - 1) * (k - (x - 1)) + (x + 1) * (k - (x + 1))) / 2 := by
  ring

/-!
Theorem. For pairwise independent, identically distributed real variables with finite absolute
first moment, the sample averages converge to the mean almost surely.

Proof. For nonnegative variables truncate each at its own index, setting higher values to
zero. The tail integral gives a finite sum of alteration probabilities, so almost surely only
finitely many alterations occur. On geometrically growing sample sizes Chebyshev and pairwise
independence bound the sum of centered deviation probabilities by a constant times the sum
over positive i of the truncated second moment divided by i². For each value x the
corresponding bound is x² times the tail sum of reciprocal squares starting at the first
positive integer at least x, bounded by a constant times x. Integrate to obtain finiteness.
Along these sizes the centered averages therefore tend to zero almost surely. The means of the
truncated variables converge to the original mean. Trap intermediate partial sums between
neighboring ones and take a countable sequence of growth ratios decreasing to one. Apply the
result separately to the positive and negative parts.
-/

theorem strong_law (μ : Measure Ω) (X : ℕ → Ω → ℝ)
    (hi : Integrable (X 0) μ) (hd : Pairwise (fun i j => IndepFun (X i) (X j) μ))
    (hs : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, X i ω) / n)
      atTop (𝓝 (∫ ω, X 0 ω ∂μ)) :=
  strong_law_ae_real X hi hd hs

/-!
Scope. Conditioning uses events. The first-step calculations solve equations. The strong law
concerns actual random variables and uses Mathlib's pairwise-independent theorem.
-/

end

/-!
## 2. Poisson arrivals and splitting

[Read chapter 2](books/StochasticProcesses.pdf#page=7)

A homogeneous Poisson count process begins at zero, has independent increments on disjoint
time intervals and assigns a Poisson law of mean rate times duration to each increment. The
mass at n for mean r is exp(−r) times the nth power of r divided by n factorial. The
nonnegative parameter r may equal zero.
-/

section

open ProbabilityTheory MeasureTheory
open scoped BigOperators NNReal

noncomputable def poissonPMFReal (r : ℝ≥0) (n : ℕ) : ℝ :=
  Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)

/-!
Lemma. The formula above equals the singleton mass of Mathlib's Poisson probability measure.

Proof. Expand the weighted sum of point masses. Only the atom at n contributes.
-/

theorem poisson_mass_eq (r : ℝ≥0) (n : ℕ) :
    (poissonMeasure r).real {n} = poissonPMFReal r n :=
  poissonMeasure_real_singleton r n

/-!
Theorem. The Poisson masses sum to one.

Proof. Sum the exponential series at r and multiply by exp(−r). The two exponential factors
cancel.
-/

theorem poisson_normalized (r : ℝ≥0) : HasSum (poissonPMFReal r) 1 :=
  hasSum_one_poissonMeasure r

/-!
Example. The probability of no arrival is exp(−r).

Proof. Both the zeroth power and zero factorial are one. This includes a rate of zero.
-/

theorem no_arrival (r : ℝ≥0) : poissonPMFReal r 0 = Real.exp (-(r : ℝ)) := by
  simp [poissonPMFReal]

/-!
Exercise. Express the chance of no arrival over two successive intervals as a product of the
two shorter chances.

Hint. Add the expected counts.

Solution. Distribute the rate over the sum of the durations. Exponentiating the negative of
that sum gives a product by the exponential addition law.
-/

theorem no_arrival_add (r : ℝ≥0) (s t : ℝ≥0) :
    poissonPMFReal (r * (s + t)) 0 =
      poissonPMFReal (r * s) 0 * poissonPMFReal (r * t) 0 := by
  simp only [no_arrival, NNReal.coe_mul, NNReal.coe_add, mul_add, neg_add, Real.exp_add]

/-!
Lemma. Conditional on still waiting at time s, the probability of waiting an additional time t
is exp(−rt).

Proof. Divide the survival probability over the total interval by the positive survival
probability up to s. The common exponential factor cancels.
-/

theorem interarrival_survival_ratio (r s t : ℝ) :
    Real.exp (-(r * (s + t))) / Real.exp (-(r * s)) = Real.exp (-(r * t)) := by
  rw [mul_add, neg_add, Real.exp_add, mul_comm, mul_div_cancel_right₀ _ (Real.exp_ne_zero _)]

/-!
Lemma. For 0 ≤ k ≤ n, the product of masses for k arrivals of type A and n − k of type B
factors into a common exponential divided by n factorial, times the binomial coefficient and
the two powers of the rates.

Proof. Combine the two exponentials. Use that n choose k times k factorial times (n − k)
factorial is n factorial. All factorials are positive, so denominators can be cleared.
-/

theorem poisson_product (a b : ℝ≥0) {n k : ℕ} (hk : k ≤ n) :
    poissonPMFReal a k * poissonPMFReal b (n - k) =
      Real.exp (-((a : ℝ) + (b : ℝ))) / (n.factorial : ℝ) *
        ((a : ℝ) ^ k * (b : ℝ) ^ (n - k) * (n.choose k : ℝ)) := by
  have h : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  simp only [poissonPMFReal, neg_add, Real.exp_add]
  rw [← h]
  have hc : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  field_simp

/-!
Theorem. The convolution of two Poisson mass functions has mean parameter equal to the sum of
their parameters.

Proof. Group all ways to split n arrivals by the first count k. Apply the product lemma to
each summand. The common prefactor comes out and the binomial theorem gives the nth power of
the sum of the parameters.
-/

theorem poisson_superposition_mass (a b : ℝ≥0) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), poissonPMFReal a k * poissonPMFReal b (n - k)) =
      poissonPMFReal (a + b) n := by
  calc
    _ = Real.exp (-((a : ℝ) + (b : ℝ))) / (n.factorial : ℝ) *
        (∑ k ∈ Finset.range (n + 1), (a : ℝ) ^ k * (b : ℝ) ^ (n - k) *
          (n.choose k : ℝ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k hk => poisson_product a b (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    _ = _ := by rw [← add_pow]; simp only [poissonPMFReal, NNReal.coe_add]; ring

/-!
Workshop. Two independent counters have respective mean parameters a and b, with a + b
positive. Given a total n, find the probability that k came from the first counter.

Hint. Divide the joint mass by the total mass from convolution.

Solution. Cancel the common exponential and n factorial. Split the nth power of the total rate
into powers k and n − k. The resulting binomial expression has success parameter a/(a + b). At
the endpoints one of the powers may have exponent zero, which is why the calculation avoids
division by an individual rate.
-/

theorem poisson_conditioned_count (a b : ℝ≥0) (h : 0 < a + b) {n k : ℕ} (hk : k ≤ n) :
    poissonPMFReal a k * poissonPMFReal b (n - k) / poissonPMFReal (a + b) n =
      (n.choose k : ℝ) * ((a : ℝ) / (↑(a + b) : ℝ)) ^ k *
        ((b : ℝ) / (↑(a + b) : ℝ)) ^ (n - k) := by
  have hn : (↑(a + b) : ℝ) ≠ 0 := by exact_mod_cast h.ne'
  rw [poisson_product a b hk]
  simp only [poissonPMFReal, NNReal.coe_add, div_pow]
  have hp : ((a : ℝ) + (b : ℝ)) ^ n =
      ((a : ℝ) + (b : ℝ)) ^ k * ((a : ℝ) + (b : ℝ)) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  rw [hp]
  field_simp [show (a : ℝ) + (b : ℝ) ≠ 0 by exact hn, Real.exp_ne_zero]

/-!
Theorem. The generating function obtained by weighting the nth mass by the nth power of z sums
to exp(r(z − 1)) for every real z.

Proof. Absorb the power of z into the rate power. The series becomes the exponential series at
rz multiplied by exp(−r). Combine the exponentials.
-/

theorem poisson_pgf (r : ℝ≥0) (z : ℝ) :
    HasSum (fun n : ℕ => poissonPMFReal r n * z ^ n) (Real.exp ((r : ℝ) * (z - 1))) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * z)).mul_left
    (Real.exp (-(r : ℝ)))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add] at h
  convert h using 1
  · funext n
    simp only [poissonPMFReal, mul_pow, div_eq_mul_inv]
    ring
  · congr 1
    ring

/-!
Theorem. Adding two independent Poisson variables adds their rates.

Proof. Independence turns the law of the sum into the convolution of the laws. Its singleton
masses were calculated above. On the natural numbers these determine the entire probability law.
-/

theorem independent_counts {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {X Y : Ω → ℕ} {a b : ℝ≥0} (hi : IndepFun X Y P)
    (hx : HasLaw X (poissonMeasure a) P) (hy : HasLaw Y (poissonMeasure b) P) :
    HasLaw (X + Y) (poissonMeasure (a + b)) P :=
  hi.hasLaw_add_poissonMeasure hx hy

/-!
Scope. The distributional superposition theorem above uses independence. The conditional
calculation concerns ratios of masses and requires a positive total rate.
-/

end

/-!
## 3. Renewals viewed through their epochs

[Read chapter 3](books/StochasticProcesses.pdf#page=11)

Let X₀, X₁ and so on be successive nonnegative durations on a fixed path. Epoch Sₙ is the sum
of the first n durations, starting with the empty sum zero. A count N at time t records the
last epoch no later than t. The count exists whenever the sequence eventually exceeds t and
the starting epoch has occurred.
-/

section

open Filter
open scoped BigOperators Topology

noncomputable def epoch (X : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, X i

/-!
Lemma. The next epoch is the present epoch plus the next duration.

Proof. Split off the final summand in the finite sum defining Sₙ₊₁.
-/

theorem epoch_succ (X : ℕ → ℝ) (n : ℕ) :
    epoch X (n + 1) = epoch X n + X n := Finset.sum_range_succ X n

/-!
Lemma. Epochs are nondecreasing when each duration is nonnegative.

Proof. The last identity makes each adjacent difference nonnegative. Chain the adjacent
comparisons.
-/

theorem epoch_monotone (X : ℕ → ℝ) (hX : ∀ j, 0 ≤ X j) :
    Monotone (epoch X) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [epoch_succ]
  exact le_add_of_nonneg_right (hX n)

/-!
Exercise. Given S at N no later than t and the next epoch strictly later, characterize the
inequalities n ≤ N, N < n and the equality N = n in terms of epochs.

Hint. Keep equality on the completed side.

Solution. For n ≤ N, monotonicity gives Sₙ ≤ t. Otherwise n is at least N + 1, so Sₙ exceeds
t. Negating the first equivalence gives the second. Combining them at n and n + 1 gives the
exact-count bracket, even if some durations are zero.
-/

theorem count_epoch_equivalences (S : ℕ → ℝ) (hS : Monotone S)
    (N n : ℕ) (t : ℝ) (h₀ : S N ≤ t) (h₁ : t < S (N + 1)) :
    (n ≤ N ↔ S n ≤ t) ∧ (N < n ↔ t < S n) ∧
      (N = n ↔ S n ≤ t ∧ t < S (n + 1)) := by
  have h (j : ℕ) : j ≤ N ↔ S j ≤ t := by
    constructor
    · exact fun hj => (hS hj).trans h₀
    · intro hj
      by_contra! hj'
      exact (not_le_of_gt (h₁.trans_le (hS hj'))) hj
  refine ⟨h n, ?_, ?_⟩
  · simpa only [not_le] using not_congr (h n)
  · rw [← h n, ← not_le, ← h (n + 1)]
    omega

/-!
Example. Sum survival probabilities 1, p, p² and so on for a continuation chance p between
zero and one, excluding one.

Proof. The finite sum multiplied by 1 − p equals one minus the next power. That power tends to
zero, giving the reciprocal of 1 − p.
-/

theorem defective_renewal_tail_mean {p : ℝ} (hp : 0 ≤ p) (hq : p < 1) :
    (∑' n : ℕ, p ^ n) = 1 / (1 - p) := by
  rw [tsum_geometric_of_abs_lt_one (by simpa [abs_of_nonneg hp]), one_div]

/-!
Example. Sum the terms tⁿ/n! over positive integers n.

Proof. The exponential series converges for every real t. Its term at zero is one. Removing
this term leaves exp(t) − 1. In a model with uniform durations on the unit interval the
simplex interpretation of these terms applies only for times between zero and one.
-/

theorem uniform_renewal_sum (t : ℝ) :
    (∑' n : ℕ, t ^ (n + 1) / ((n + 1).factorial : ℝ)) = Real.exp t - 1 := by
  have h := NormedSpace.expSeries_div_hasSum_exp t
  rw [Real.exp_eq_exp_ℝ]
  have hs := h.summable
  have ht := hs.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at ht
  rw [h.tsum_eq] at ht
  linarith

/-!
Theorem. If average cycle duration tends to nonzero m, average reward tends to r and the count
tends to infinity, their ratio evaluated at the current count tends to r/m.

Proof. Compose each converging sequence with the count. The denominator tends to a nonzero
number, so continuity of division gives the claimed ratio.
-/

theorem renewal_reward_ratio (T R : ℕ → ℝ) (N : ℝ → ℕ) {m r : ℝ} (hm : m ≠ 0)
    (ht : Tendsto T atTop (𝓝 m)) (hr : Tendsto R atTop (𝓝 r))
    (hN : Tendsto N atTop atTop) :
    Tendsto (fun t => R (N t) / T (N t)) atTop (𝓝 (r / m)) :=
  (hr.comp hN).div (ht.comp hN) hm

/-!
Workshop. Deduce the long-run count per unit time from an epoch average tending to a positive
m, assuming the count diverges and satisfies the epoch bracket for nonnegative times.

Hint. Squeeze time divided by the count before taking reciprocals.

Solution. Eventually the count N is positive. Divide the epoch bracket by N. The lower bound
tends to m. The upper bound is the average duration to epoch N + 1 multiplied by 1 + 1/N and
also tends to m. Squeeze and take the reciprocal at the positive limit.
-/

theorem renewal_rate_from_epoch_limit (S : ℕ → ℝ) (N : ℝ → ℕ) {m : ℝ} (hm : 0 < m)
    (hS : Tendsto (fun n : ℕ => S n / (n : ℝ)) atTop (𝓝 m))
    (hN : Tendsto N atTop atTop)
    (hb : ∀ t, 0 ≤ t → S (N t) ≤ t ∧ t < S (N t + 1)) :
    Tendsto (fun t => (N t : ℝ) / t) atTop (𝓝 (1 / m)) := by
  have hp : ∀ᶠ t in (atTop : Filter ℝ), 0 < N t :=
    hN.eventually (eventually_gt_atTop 0)
  have hc : Tendsto (fun t => (N t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hi : Tendsto (fun t => (1 : ℝ) / (N t : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hc
  have hf : Tendsto (fun t => 1 + 1 / (N t : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hi
  have hUpper : Tendsto (fun t => S (N t + 1) / (N t : ℝ)) atTop (𝓝 m) := by
    have h := (hS.comp ((tendsto_add_atTop_nat 1).comp hN)).mul hf
    simp only [mul_one] at h
    apply h.congr'
    filter_upwards [hp] with t ht
    have hn : (N t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    field_simp
  have hmid : Tendsto (fun t => t / (N t : ℝ)) atTop (𝓝 m) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hS.comp hN) hUpper
    · filter_upwards [hp, eventually_ge_atTop (0 : ℝ)] with t _ ht
      exact div_le_div_of_nonneg_right (hb t ht).1 (by positivity)
    · filter_upwards [hp, eventually_ge_atTop (0 : ℝ)] with t _ ht
      exact div_le_div_of_nonneg_right (hb t ht).2.le (by positivity)
  simpa only [one_div, inv_div] using hmid.inv₀ hm.ne'

/-!
Scope. These limits concern individual paths satisfying the displayed hypotheses. The reward
ratio counts completed cycles and leaves any unfinished-cycle reward separate.
-/

end

/-!
## 4. Finite Markov chains and inventory

[Read chapter 4](books/StochasticProcesses.pdf#page=14)

A Markov chain updates its state using probabilities determined by the current state. On a
finite state set use a matrix P whose entry in row i and column j is the one-step probability
from i to j. A stochastic matrix has nonnegative entries and rows summing to one.
-/

section

open scoped BigOperators Matrix NNReal

variable {S : Type*} [Fintype S]

def RowStochastic (P : Matrix S S ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ ∀ i, ∑ j, P i j = 1

/-!
Lemma. The product of two stochastic matrices is stochastic.

Proof. Each entry is a sum of nonnegative products. In a row sum interchange the final and
intermediate states. Each row of the second matrix sums to one, leaving the row sum of the
first.
-/

theorem stochastic_mul {P Q : Matrix S S ℝ} (hP : RowStochastic P) (hQ : RowStochastic Q) :
    RowStochastic (P * Q) := by
  constructor
  · intro i j
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hP.1 i k) (hQ.1 k j)
  · intro i
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hQ.2, mul_one]
    exact hP.2 i

/-!
Theorem. Every natural power of a stochastic matrix is stochastic.

Proof. The identity matrix is stochastic because each row has a single one. Multiply by P for
the induction step and apply the product lemma.
-/

theorem stochastic_pow [DecidableEq S] {P : Matrix S S ℝ} (hP : RowStochastic P) (n : ℕ) :
    RowStochastic (P ^ n) := by
  induction n with
  | zero =>
    classical
    refine ⟨?_, fun i => by simp [Matrix.one_apply]⟩
    intro i j
    by_cases h : i = j <;> simp [h]
  | succ n ih => simpa only [pow_succ] using stochastic_mul ih hP

/-!
Theorem. A transition in m + n steps splits as a sum over possible intermediate states of the
products of the two transition probabilities.

Proof. The power at m + n factors as the product of the two powers. Matrix multiplication is
exactly the sum over intermediate states.
-/

theorem chapman_kolmogorov [DecidableEq S] (P : Matrix S S ℝ) (m n : ℕ) (i j : S) :
    (P ^ (m + n)) i j = ∑ k, (P ^ m) i k * (P ^ n) k j := by
  rw [pow_add, Matrix.mul_apply]

/-!
Exercise. Suppose weights π satisfy detailed balance, meaning the weighted transition from i
to j equals the reverse weighted transition. Show that multiplication by P preserves π.

Hint. Reverse each incoming term before summing.

Solution. The incoming mass at j becomes π(j) times the sum of row j, which equals π(j). This
calculation also holds for signed weights. To interpret them as a probability distribution
require nonnegativity and total mass one.
-/

theorem detailed_balance_stationary {P : Matrix S S ℝ} (hP : RowStochastic P) (π : S → ℝ)
    (h : ∀ i j, π i * P i j = π j * P j i) (j : S) :
    (∑ i, π i * P i j) = π j := by
  simp_rw [fun i => h i j]
  rw [← Finset.mul_sum, hP.2, mul_one]

/-!
Workshop. A store begins with x units. If x is below the reorder point s it fills to S. Daily
demand d then reduces stock, with excess demand lost. Natural number subtraction automatically
truncates at zero. Determine the entire transition rule.

Hint. Separate a stockout from a positive inventory.
-/

def stockAfterDemand (s S x d : ℕ) : ℕ := (if x < s then S else x) - d

/-!
Solution, stockout. The next stock is zero precisely when demand reaches or exceeds the
available supply. This follows directly from truncated subtraction.
-/

theorem inventory_zero_iff (s S x d : ℕ) :
    stockAfterDemand s S x d = 0 ↔ (if x < s then S else x) ≤ d :=
  Nat.sub_eq_zero_iff_le

/-!
Solution, positive inventory. For j positive, the next stock equals j precisely when d + j
equals the supply. Truncation cannot be active because the result is positive.
-/

theorem inventory_positive_state_iff (s S x d j : ℕ) (hj : 0 < j) :
    stockAfterDemand s S x d = j ↔ d + j = (if x < s then S else x) := by
  unfold stockAfterDemand
  omega

/-!
Definition. For a finite set D of possible demands, add the weights p(d) of exactly those
demands leading to j. When these weights form a probability distribution on D this gives a
transition probability.
-/

noncomputable def inventoryTransition (D : Finset ℕ) (p : ℕ → ℝ) (s S x j : ℕ) : ℝ :=
  ∑ d ∈ D, if stockAfterDemand s S x d = j then p d else 0

/-!
Example. The transition mass to zero is a demand tail.

Proof. Replace the event of zero inventory in each summand by the equivalent inequality proved
above. Every sufficiently large demand contributes its full mass.
-/

theorem inventory_transition_zero (D : Finset ℕ) (p : ℕ → ℝ) (s S x : ℕ) :
    inventoryTransition D p s S x 0 =
      ∑ d ∈ D, if (if x < s then S else x) ≤ d then p d else 0 := by
  simp only [inventoryTransition, inventory_zero_iff]

/-!
Theorem. For a positive target j no greater than supply, the transition mass is the weight of
the demand equal to supply minus j, or zero if it is absent from D.

Proof. The positive-inventory equation has a unique solution for demand. Summing over D keeps
precisely that term when available.
-/

theorem inventory_transition_positive (D : Finset ℕ) (p : ℕ → ℝ) (s S x j : ℕ)
    (hj : 0 < j) (h : j ≤ (if x < s then S else x)) :
    inventoryTransition D p s S x j =
      if (if x < s then S else x) - j ∈ D then p ((if x < s then S else x) - j) else 0 := by
  have he (d : ℕ) : stockAfterDemand s S x d = j ↔ d = (if x < s then S else x) - j := by
    rw [inventory_positive_state_iff _ _ _ _ _ hj]
    omega
  simp only [inventoryTransition, he, Finset.sum_ite_eq']

/-!
Scope. Matrix laws concern finite state sets. The inventory calculation accepts arbitrary
finite weights and identifies the additional assumptions giving a probability model.
-/

end

/-!
## 5. Continuous time and uniformization

[Read chapter 5](books/StochasticProcesses.pdf#page=17)

A finite-state generator Q records jump rates away from the diagonal. Each off-diagonal entry
is nonnegative. The diagonal is minus the total departure rate, making each row sum zero.
Choose a clock rate ν strictly positive and at least every departure rate. At a clock tick use
the transition matrix I + Q/ν. A diagonal transition means that the clock rang but the state
did not change.
-/

section

open scoped BigOperators Matrix NNReal

variable {S : Type*} [Fintype S]

def IsGenerator (Q : Matrix S S ℝ) : Prop :=
  (∀ i j, i ≠ j → 0 ≤ Q i j) ∧ ∀ i, ∑ j, Q i j = 0

noncomputable def uniformized [DecidableEq S] (Q : Matrix S S ℝ) (ν : ℝ) : Matrix S S ℝ :=
  fun i j => (if i = j then 1 else 0) + Q i j / ν

/-!
Theorem. The proposed transition matrix is stochastic.

Proof. Off the diagonal all rates are nonnegative and division by ν preserves the sign. On the
diagonal the bound on departure rates gives Q(i,i)/ν ≥ −1. Summing a row leaves one plus zero
divided by ν.
-/

theorem uniformized_stochastic [DecidableEq S] {Q : Matrix S S ℝ} (hQ : IsGenerator Q)
    {ν : ℝ} (hν : 0 < ν) (hd : ∀ i, -Q i i ≤ ν) :
    (∀ i j, 0 ≤ uniformized Q ν i j) ∧ ∀ i, ∑ j, uniformized Q ν i j = 1 := by
  constructor
  · intro i j
    by_cases h : i = j
    · subst j
      simp only [uniformized, ite_true]
      have hh := (le_div_iff₀ hν).2 (show (-1 : ℝ) * ν ≤ Q i i by linarith [hd i])
      linarith
    · simp [uniformized, h, div_nonneg (hQ.1 i j h) hν.le]
  · intro i
    simp only [uniformized, Finset.sum_add_distrib, ← Finset.sum_div, hQ.2, zero_div, add_zero]
    simp

/-!
Lemma. Pairwise balance for rates implies the weighted column sum at each state is zero.

Proof. Reverse every weighted incoming rate using pairwise balance. The result is the weight
of the state times its row sum, hence zero.
-/

theorem detailed_balance_global_balance {Q : Matrix S S ℝ} (hQ : IsGenerator Q)
    (π : S → ℝ) (h : ∀ i j, π i * Q i j = π j * Q j i) (j : S) :
    ∑ i, π i * Q i j = 0 := by
  simp_rw [fun i => h i j]
  rw [← Finset.mul_sum, hQ.2, mul_zero]

/-!
Exercise. Show that stationarity for the clock transition matrix is equivalent to global
balance for Q.

Hint. Pull out the identity contribution.

Solution. The incoming weight at j is the existing weight at j plus the weighted jth column
sum of Q divided by ν. Equality with the existing weight is equivalent to that sum vanishing
because ν is nonzero.
-/

theorem uniformized_balance_iff [DecidableEq S] (Q : Matrix S S ℝ) {ν : ℝ} (hν : ν ≠ 0)
    (π : S → ℝ) (j : S) :
    (∑ i, π i * uniformized Q ν i j) = π j ↔ (∑ i, π i * Q i j) = 0 := by
  simp only [uniformized, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← mul_div_assoc, ← Finset.sum_div]
  rw [add_eq_left, div_eq_zero_iff]
  simp [hν]

/-!
Definition. For a birth and death chain, form the weight at n by multiplying along the edges
from zero to n. Each edge contributes its forward birth rate divided by its backward death
rate. The empty product is one.
-/

noncomputable def birthDeathWeight (birth μ : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, birth i / μ (i + 1)

/-!
Lemma. Adjacent weights constructed in this way satisfy detailed balance across each edge with
nonzero return rate.

Proof. Separate the last factor of the longer product and multiply by the return rate. The
denominator cancels and leaves the previous weight times the forward rate.
-/

theorem birth_death_balance (birth μ : ℕ → ℝ) (n : ℕ) (h : μ (n + 1) ≠ 0) :
    birthDeathWeight birth μ (n + 1) * μ (n + 1) = birthDeathWeight birth μ n * birth n := by
  unfold birthDeathWeight
  rw [Finset.prod_range_succ, mul_assoc, div_mul_cancel₀ _ h]

/-!
Workshop. For three possible levels 0, 1, 2 with constant birth-to-death ratio ρ ≥ 0,
normalize the weights and check both neighboring balances.

Hint. Begin with a unit weight at zero.

Solution. The successive unnormalized weights are 1, ρ and ρ². Their sum Z is strictly
positive even when ρ is zero. Dividing by Z gives total mass one. Multiplying each of the
first two weights by ρ gives its successor.
-/

theorem capacity_two_balance (ρ : ℝ) (hρ : 0 ≤ ρ) :
    let Z := 1 + ρ + ρ ^ 2
    (1 / Z + ρ / Z + ρ ^ 2 / Z = 1) ∧
    ((1 / Z) * ρ = ρ / Z) ∧ ((ρ / Z) * ρ = ρ ^ 2 / Z) := by
  dsimp only
  have h : 1 + ρ + ρ ^ 2 ≠ 0 := by positivity
  exact ⟨by field_simp, by ring, by ring⟩

/-!
Example. For a nonnegative transition family obeying the composition law, return at time t + s
has probability at least the product of the two return probabilities.

Proof. Expand the transition through the intermediate state at t. Keep the term for the
initial state. Every discarded term is nonnegative.
-/

theorem return_supermultiplicative (P : ℝ≥0 → Matrix S S ℝ)
    (hP : ∀ t i j, 0 ≤ P t i j)
    (hCK : ∀ t s i j, P (t + s) i j = ∑ k, P t i k * P s k j)
    (i : S) (s t : ℝ≥0) :
    P t i i * P s i i ≤ P (t + s) i i := by
  classical
  rw [hCK]
  exact Finset.single_le_sum (fun k _ => mul_nonneg (hP t i k) (hP s k i)) (Finset.mem_univ i)

/-!
Lemma. Restrict a finite mass table to B and divide by its total. The weight assigned to i in
B is its original weight divided by the total on B.

Proof. Only the i term survives the indicator in the numerator. The algebraic equality holds
with the totalized quotient. A conditional probability interpretation needs positive
denominator.
-/

omit [Fintype S] in
theorem stationary_conditional_mass [DecidableEq S] (B : Finset S) (π : S → ℝ)
    (i : S) (hi : i ∈ B) :
    (∑ j ∈ B, if j = i then π j else 0) / (∑ j ∈ B, π j) =
      π i / (∑ j ∈ B, π j) := by simp [hi]

/-!
Scope. The chapter verifies the clock matrix, balance identities and a return bound under
composition. Constructing a continuous-time path process needs further arguments.
-/

end

/-!
## 6. Martingales and bounded stopping

[Read chapter 6](books/StochasticProcesses.pdf#page=20)

A filtration is an increasing sequence of σ-algebras describing information available at each
time. An adapted process uses only current information. Conditional expectation is a
measurable prediction preserving the integrals on every event known at the conditioning time.
A martingale is integrable and its later value conditional on earlier information equals the
earlier value almost surely. A submartingale allows the prediction to be larger.
-/

section

open MeasureTheory Filter
open scoped Topology ENNReal BigOperators

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  {𝓕 : Filtration ℕ m} {X : ℕ → Ω → ℝ}

/-!
Theorem. For an adapted integrable real process, checking the martingale identity just one
step ahead suffices.

Proof. Fix the earlier time and induct on the later time. Conditioning a quantity already
known leaves it unchanged. At the induction step condition first at the penultimate time, use
the one-step identity, then condition at the earlier time. The tower property justifies the
two-stage conditioning.
-/

theorem martingale_of_one_step [IsProbabilityMeasure μ]
    (ha : StronglyAdapted 𝓕 X) (hi : ∀ n, Integrable (X n) μ)
    (h : ∀ n, X n =ᵐ[μ] μ[X (n + 1)|𝓕 n]) : Martingale X 𝓕 μ :=
  martingale_nat ha hi h

/-!
Theorem. A stopping time announces whether it has occurred by n using only information
available by n. If two stopping times are ordered and the later one is bounded by a fixed
natural number, a martingale has the same expectation at both.

Proof. The difference of stopped values is the finite sum of increments multiplied by the
indicators that the earlier time has occurred but the later time has not. Each indicator is
known before its increment. Conditional means of the increments vanish. Equivalently, apply
the submartingale stopping inequality to the process and its negative, giving both
inequalities.
-/

theorem bounded_optional_sampling [IsProbabilityMeasure μ] [SigmaFiniteFiltration μ 𝓕]
    (hX : Martingale X 𝓕 μ) {τ σ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime 𝓕 τ) (hσ : IsStoppingTime 𝓕 σ) (hle : τ ≤ σ)
    {N : ℕ} (hN : ∀ ω, σ ω ≤ N) :
    (∫ ω, stoppedValue X τ ω ∂μ) = ∫ ω, stoppedValue X σ ω ∂μ := by
  apply le_antisymm (hX.submartingale.expected_stoppedValue_mono hτ hσ hle hN)
  have h := hX.neg.submartingale.expected_stoppedValue_mono hτ hσ hle hN
  simpa only [stoppedValue, Pi.neg_apply, integral_neg, neg_le_neg_iff] using h

/-!
Theorem. A submartingale whose absolute first moments have a finite common bound converges
almost surely to a finite limit.

Proof. The upcrossing inequality bounds the expected number of completed crossings of any
fixed rational interval by a constant depending on its endpoints and the moment bound. Hence
infinitely many crossings have probability zero. Taking the countable union over rational
intervals excludes differing lower and upper limits. Fatou's lemma for absolute values
excludes infinite limits. The formal proof uses Mathlib's convergence theorem.
-/

theorem submartingale_convergence [IsProbabilityMeasure μ]
    (hX : Submartingale X 𝓕 μ) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hb : ∀ n, eLpNorm (X n) 1 μ ≤ C) :
    ∃ Y : Ω → ℝ, ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω)) := by
  refine ⟨𝓕.limitProcess X μ, ?_⟩
  exact hX.ae_tendsto_limitProcess ((iSup_le hb).trans_lt (lt_top_iff_ne_top.mpr hC))

/-!
Exercise. Assume V starts at zero and grows by D at each step. Express V as a sum.

Hint. Peel off the last step.

Solution. The empty sum gives the initial value. Append D(n) to the sum through n − 1 and use
the recursion. This algebra applies once an orthogonal-increment variance recursion is known.
-/

theorem variance_increment_sum (V D : ℕ → ℝ) (h₀ : V 0 = 0)
    (hs : ∀ n, V (n + 1) = V n + D n) (n : ℕ) :
    V n = ∑ i ∈ Finset.range n, D i := by
  induction n with
  | zero => simpa using h₀
  | succ n ih => rw [hs, Finset.sum_range_succ, ih]

/-!
Example. Normalize a branching conditional mean y = mx at generation n + 1.

Proof. Divide by the next power of the nonzero factor m. Cancel a factor m to obtain x divided
by its nth power.
-/

theorem branching_normalized_step (m x y : ℝ) (hm : m ≠ 0) (n : ℕ)
    (h : y = m * x) : y / m ^ (n + 1) = x / m ^ n := by
  rw [h, pow_succ]
  field_simp

/-!
Workshop. For a nearest-neighbor walk with nonzero probabilities p and q summing to one, check
that the function (q/p) raised to the current integer position has unchanged one-step mean.

Hint. Factor out its value at the present position.

Solution. The upward term contributes that value times p(q/p) = q. The downward term
contributes it times q/(q/p) = p. Their sum returns the original value. Neither division uses
a zero probability.
-/

theorem random_walk_exponential_step (p q : ℝ) (hp : p ≠ 0) (hq : q ≠ 0)
    (h : p + q = 1) (x : ℤ) :
    p * (q / p) ^ (x + 1) + q * (q / p) ^ (x - 1) = (q / p) ^ x := by
  have hn : q / p ≠ 0 := div_ne_zero hq hp
  rw [zpow_add₀ hn, zpow_sub₀ hn]
  simp only [zpow_one]
  have ha : p * (q / p) = q := by field_simp
  have hb : q / (q / p) = p := by field_simp
  rw [show p * ((q / p) ^ x * (q / p)) = (q / p) ^ x * (p * (q / p)) by ring,
    show q * ((q / p) ^ x / (q / p)) = (q / p) ^ x * (q / (q / p)) by ring,
    ha, hb, ← mul_add, add_comm q p, h, mul_one]

/-!
Lemma. Evaluate the exponential bound exp(−θa + θ²V/2) at θ = a/V for V nonzero.

Proof. Substitute and combine the terms over 2V. The exponent is −a²/(2V). For positive V this
is also the minimizer's value by completing the square.
-/

theorem azuma_exponent (a V : ℝ) (hV : V ≠ 0) :
    Real.exp (-(a / V) * a + (a / V) ^ 2 * V / 2) =
      Real.exp (-(a ^ 2 / (2 * V))) := by
  congr 1
  field_simp
  ring

/-!
Scope. Optional sampling uses bounded stopping times. The final calculations verify the
displayed moment and exponent identities. They are separate from existence of a branching
model or a tail inequality.
-/

end

/-!
## 7. Walks, drift and a reflected queue

[Read chapter 7](books/StochasticProcesses.pdf#page=23)

The walk Sₙ is the sum of the first n real increments. A walk can go below zero. Workload
cannot, so a queue replaces each negative update by zero. The difference between the two
descriptions is recorded by the running minimum.
-/

section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology

noncomputable def walk (X : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, X i

/-!
Lemma. A walk advances by adding its next increment.

Proof. The sum through n splits into the sum over the previous n terms and the term at index
n.
-/

theorem walk_succ (X : ℕ → ℝ) (n : ℕ) :
    walk X (n + 1) = walk X n + X n := Finset.sum_range_succ X n

/-!
Exercise. Reverse the first n increments. What happens to the endpoint?

Hint. Reflect the finite index interval.

Solution. For n positive the map j ↦ n − 1 − j permutes the indices from zero through n − 1,
leaving the sum unchanged. For zero steps both sums are empty.
-/

theorem reverse_increment_sum (X : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, X (n - 1 - j)) = walk X n := by
  unfold walk
  exact Finset.sum_range_reflect X n

/-!
Theorem. A walk with integrable, pairwise independent, identically distributed increments of
strictly positive mean tends to positive infinity almost surely.

Proof. The strong law makes the sample average converge to the mean almost surely. On every
such path the average eventually exceeds half that mean. Multiplying by the positive step
count gives a lower bound increasing without limit.
-/

theorem walk_positive_drift {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (hi : Integrable (X 0) μ)
    (hd : Pairwise (fun i j => IndepFun (X i) (X j) μ))
    (hs : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hm : 0 < ∫ ω, X 0 ω ∂μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => walk (fun i => X i ω) n) atTop atTop := by
  filter_upwards [strong_law_ae_real X hi hd hs] with ω hω
  have hp : ∀ᶠ n : ℕ in atTop, (∫ ω, X 0 ω ∂μ) / 2 < walk (fun i => X i ω) n / n :=
    hω.eventually (lt_mem_nhds (half_lt_self hm))
  have hN : Tendsto (fun n : ℕ => ((∫ ω, X 0 ω ∂μ) / 2) * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (div_pos hm zero_lt_two)
  refine tendsto_atTop_mono' atTop ?_ hN
  filter_upwards [hp, eventually_gt_atTop (0 : ℕ)] with n hn hn'
  exact ((lt_div_iff₀ (by exact_mod_cast hn' : 0 < (n : ℝ))).mp hn).le

/-!
Example. A reservoir has level x and adds y up to capacity C before releasing a units, with
the result clipped at zero. Move the release inside the minimum.

Proof. If x + y is at most C, subtracting a preserves that comparison. Otherwise the capacity
term remains smaller after subtraction. Clip both sides at zero in either case.
-/

theorem dam_reflecting_update (x y a C : ℝ) :
    max 0 (min (x + y) C - a) = max 0 (min (x + (y - a)) (C - a)) := by
  congr 1
  rcases le_total (x + y) C with h | h
  · rw [min_eq_left h, min_eq_left (by linarith : x + (y - a) ≤ C - a)]
    ring
  · rw [min_eq_right h, min_eq_right (by linarith : C - a ≤ x + (y - a))]

/-!
Definition. Start the running minimum at zero. At each step compare it with the new endpoint.
Starting from zero workload, add the next increment and replace a negative result by zero.
-/

noncomputable def runningMin (X : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => min (runningMin X n) (walk X (n + 1))

noncomputable def delay (X : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => max 0 (delay X n + X n)

/-!
Workshop. Prove that the queue workload is the walk minus its running minimum at every step.

Hint. Separate a new record low from an ordinary step.

Solution. Initially both quantities vanish. Assume the formula before the next increment. The
provisional workload is the new endpoint minus the old minimum. If the endpoint is higher, the
minimum is unchanged and no clipping is needed. Otherwise the endpoint becomes the new
minimum, and both formulas give zero.
-/

theorem lindley_reflected_walk (X : ℕ → ℝ) (n : ℕ) :
    delay X n = walk X n - runningMin X n := by
  induction n with
  | zero => simp [delay, runningMin, walk]
  | succ n ih =>
    rw [delay, runningMin, ih, walk_succ]
    rcases le_total (runningMin X n) (walk X n + X n) with h | h
    · rw [min_eq_left h, max_eq_right (by linarith : 0 ≤ walk X n - runningMin X n + X n)]
      ring
    · rw [min_eq_right h, max_eq_left (by linarith : walk X n - runningMin X n + X n ≤ 0), sub_self]

/-!
Lemma. Suppose the mean m is negative, θ is nonzero and exp(θm) ≤ 1. Then θ is positive.

Proof. Monotonicity of the exponential gives θm ≤ 0. A negative θ would make the product
strictly positive, contradicting this inequality.
-/

theorem adjustment_root_positive (θ m : ℝ) (hθ : θ ≠ 0) (hm : m < 0)
    (hJensen : Real.exp (θ * m) ≤ 1) : 0 < θ := by
  rw [Real.exp_le_one_iff] at hJensen
  by_contra! h
  have hp := mul_pos_of_neg_of_neg (lt_of_le_of_ne h hθ) hm
  exact (not_lt_of_ge hJensen) hp

/-!
Scope. The queue identity holds for every real increment path. Only the drift result requires
distributional assumptions. The final lemma takes the exponential bound as a hypothesis.
-/

end

/-!
## 8. Brownian scaling and bridges

[Read chapter 8](books/StochasticProcesses.pdf#page=26)

Standard Brownian motion starts at zero, has continuous paths and independent centered
Gaussian increments whose variance equals elapsed time. Its covariance at s and t is the
earlier of the two times, since only the increment shared by both positions contributes. A
bridge subtracts a linear interpolation to the terminal value so that both endpoints are
pinned.
-/

section

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-!
Theorem. At positive time t the Gaussian transition density from x integrates to one.

Proof. Center the integration variable at x and divide by the square root of t. The Jacobian
cancels the scale factor in the density. The remaining standard Gaussian has integral one by
the Gaussian integral formula.
-/

theorem transition_density_mass (x : ℝ) {t : ℝ≥0} (ht : t ≠ 0) :
    (∫ y, gaussianPDFReal x t y) = 1 :=
  integral_gaussianPDFReal_eq_one x ht

/-!
Theorem. For a positive scale a, divide a centered Gaussian of variance a²t by a. Its law is
centered Gaussian of variance t.

Proof. Scalar multiplication of a Gaussian multiplies its mean by the scalar and its variance
by the scalar squared. Here the mean stays zero and the variance factor cancels. This
reasoning also covers the point mass at time zero.
-/

theorem scaled_marginal (a : ℝ) (ha : 0 < a) (t : ℝ≥0) :
    (gaussianReal 0 ((Real.toNNReal (a ^ 2)) * t)).map (fun y => a⁻¹ * y) =
      gaussianReal 0 t := by
  rw [gaussianReal_map_const_mul]
  congr 1
  · ring
  · apply NNReal.coe_injective
    change (a⁻¹) ^ 2 * ((↑(Real.toNNReal (a ^ 2)) : ℝ) * (t : ℝ)) = t
    rw [Real.coe_toNNReal _ (sq_nonneg a)]
    field_simp

/-!
Exercise. For t positive find the law of t times the Brownian position at time 1/t.

Hint. Scale the variance by t².

Solution. The mean is still zero, and t² multiplied by 1/t is t. Thus the transformed marginal
law agrees with that at time t.
-/

theorem inverted_marginal (t : ℝ≥0) (ht : t ≠ 0) :
    (gaussianReal 0 t⁻¹).map (fun y => (t : ℝ) * y) = gaussianReal 0 t := by
  rw [gaussianReal_map_const_mul]
  congr 1
  · ring
  · apply NNReal.coe_injective
    change (t : ℝ) ^ 2 * (t : ℝ)⁻¹ = t
    field_simp [show (t : ℝ) ≠ 0 by exact_mod_cast ht]

/-!
Lemma. The covariance formula for the time-inverted process reduces to the original minimum of
times.

Proof. When s ≤ t the smaller reciprocal is 1/t. Multiplying it by st gives s. In the other
order the smaller reciprocal is 1/s and the product is t.
-/

theorem time_inversion_covariance (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    s * t * min s⁻¹ t⁻¹ = min s t := by
  rcases le_total s t with h | h
  · rw [min_eq_right (inv_le_inv₀ ht hs |>.2 h), min_eq_left h]
    field_simp
  · rw [min_eq_left (inv_le_inv₀ hs ht |>.2 h), min_eq_right h]
    field_simp

/-!
Lemma. Replacing times by a² times their values and dividing the covariance by a² leaves the
kernel unchanged for nonzero a.

Proof. Positive multiplication preserves order. Factor a² out of the minimum and cancel it.
-/

theorem scaling_covariance (a s t : ℝ) (ha : a ≠ 0) :
    min (a ^ 2 * s) (a ^ 2 * t) / a ^ 2 = min s t := by
  rcases le_total s t with h | h
  · rw [min_eq_left (mul_le_mul_of_nonneg_left h (sq_nonneg a)), min_eq_left h]
    field_simp
  · rw [min_eq_right (mul_le_mul_of_nonneg_left h (sq_nonneg a)), min_eq_right h]
    field_simp

/-!
Example. Subtracting t times the terminal position at time one produces the covariance
min(s,t) − st for times between zero and one.

Proof. Expand the two differences by bilinearity. The two mixed terms each subtract st, since
pairing a position with the terminal position gives the earlier time. The terminal variance
term restores st.
-/

theorem bridge_covariance (s t : ℝ) (hs : s ≤ 1) (ht : t ≤ 1) :
    min s t - t * min s 1 - s * min 1 t + s * t = min s t - s * t := by
  rw [min_eq_left hs, min_eq_right ht]
  ring

/-!
Workshop. Evaluate the bridge covariance after the time change t ↦ t/(t + 1) and
multiplication of each position by its own factor t + 1.

Hint. First decide which transformed time is smaller.

Solution. Positive denominators permit cross multiplication, so the transformation preserves
the ordering of nonnegative times. For s ≤ t the transformed minimum is s/(s + 1). Subtracting
the product of the transformed times and multiplying by both scale factors leaves s. In the
other order it leaves t.
-/

theorem bridge_to_motion_covariance (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (s + 1) * (t + 1) *
      (min (s / (s + 1)) (t / (t + 1)) - s / (s + 1) * (t / (t + 1))) = min s t := by
  have hs' : 0 < s + 1 := by linarith
  have ht' : 0 < t + 1 := by linarith
  have he (x y : ℝ) (hx : 0 < x + 1) (hy : 0 < y + 1) (h : x ≤ y) :
      x / (x + 1) ≤ y / (y + 1) := by
    apply (div_le_div_iff₀ hx hy).2
    nlinarith
  rcases le_total s t with h | h
  · rw [min_eq_left (he s t hs' ht' h), min_eq_left h]
    field_simp
    ring
  · rw [min_eq_right (he t s ht' hs' h), min_eq_right h]
    field_simp
    ring

/-!
Example. For nonnegative a, evaluate the covariance at ordered times s ≤ t after sampling
Brownian motion at a exp(2t) and multiplying the position by exp(−t).

Proof. The earlier transformed time is a exp(2s). Combine both scaling exponentials with this
value. The resulting covariance is a exp(−(t − s)), depending only on the lag.
-/

theorem ou_covariance (a s t : ℝ) (ha : 0 ≤ a) (hst : s ≤ t) :
    Real.exp (-s) * Real.exp (-t) * min (a * Real.exp (2 * s)) (a * Real.exp (2 * t)) =
      a * Real.exp (-(t - s)) := by
  rw [min_eq_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) ha)]
  rw [show Real.exp (-s) * Real.exp (-t) * (a * Real.exp (2 * s)) =
    a * (Real.exp (-s) * Real.exp (-t) * Real.exp (2 * s)) by ring,
    ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

/-!
Scope. These are Gaussian marginal laws and identities for covariance kernels. They do not
construct continuous sample paths or deduce path-space equivalence from marginal laws.
-/

end

/-!
## 9. Ordering distributions by their tails

[Read chapter 9](books/StochasticProcesses.pdf#page=30)

Write X below Y in stochastic order if for every real threshold t the probability that X
exceeds t is at most the corresponding probability for Y. A coupling realizes two variables on
one probability space while preserving their respective laws. A pointwise comparison on that
space is often easier than comparing distributions directly.
-/

section

open MeasureTheory Set Filter
open scoped BigOperators

variable {Ω : Type*} [MeasurableSpace Ω]

def StochLE (μ : Measure Ω) (X Y : Ω → ℝ) : Prop :=
  ∀ t, μ {ω | t < X ω} ≤ μ {ω | t < Y ω}

/-!
Lemma. Stochastic order is transitive.

Proof. Fix a threshold and chain the two inequalities of tail masses. The argument works
simultaneously at every threshold.
-/

theorem stochastic_trans {μ : Measure Ω} {X Y Z : Ω → ℝ}
    (h₁ : StochLE μ X Y) (h₂ : StochLE μ Y Z) : StochLE μ X Z :=
  fun t => (h₁ t).trans (h₂ t)

/-!
Theorem. If X ≤ Y almost surely then X is below Y in stochastic order.

Proof. Outside the exceptional null set, crossing a threshold with X forces crossing it with
Y. Inclusion up to a null set suffices for the measure inequality.
-/

theorem stochastic_of_coupling {μ : Measure Ω} {X Y : Ω → ℝ}
    (h : X ≤ᵐ[μ] Y) : StochLE μ X Y := by
  intro t
  apply measure_mono_ae
  filter_upwards [h] with ω hω
  exact fun hx => lt_of_lt_of_le hx hω

/-!
Exercise. Under the same almost sure comparison, compare expectations after applying an
increasing function f. Assume both transformed variables integrable.

Hint. Keep the same exceptional set.

Solution. Outside that set monotonicity gives f(X) ≤ f(Y). Integrate this almost everywhere
inequality.
-/

theorem increasing_test_of_coupling {μ : Measure Ω} {X Y : Ω → ℝ}
    (h : X ≤ᵐ[μ] Y) {f : ℝ → ℝ} (hf : Monotone f)
    (hi : Integrable (f ∘ X) μ) (hj : Integrable (f ∘ Y) μ) :
    (∫ ω, f (X ω) ∂μ) ≤ ∫ ω, f (Y ω) ∂μ :=
  integral_mono_ae hi hj (h.mono fun _ hw => hf hw)

/-!
Theorem. On a finite measure space, stochastic ordering of integrable nonnegative variables
orders their means when the real tail functions are integrable over positive thresholds.

Proof. Express both means as tail integrals. Finiteness of the measure lets us pass from
extended masses to ordinary real values without losing the comparison. Integrating the ordered
tails proves the result.
-/

theorem mean_le_of_stochastic {μ : Measure Ω} [IsFiniteMeasure μ] {X Y : Ω → ℝ}
    (h : StochLE μ X Y) (hx : Integrable X μ) (hy : Integrable Y μ)
    (hx₀ : 0 ≤ᵐ[μ] X) (hy₀ : 0 ≤ᵐ[μ] Y)
    (hi : IntegrableOn (fun t => μ.real {ω | t < X ω}) (Ioi 0))
    (hj : IntegrableOn (fun t => μ.real {ω | t < Y ω}) (Ioi 0)) :
    (∫ ω, X ω ∂μ) ≤ ∫ ω, Y ω ∂μ := by
  rw [hx.integral_eq_integral_meas_lt hx₀, hy.integral_eq_integral_meas_lt hy₀]
  apply integral_mono hi hj
  exact fun t => ENNReal.toReal_mono (measure_ne_top _ _) (h t)

/-!
Workshop. Can identical marginal laws force the sums of two variables to have equal laws?

Hint. Use two equally likely outcomes and change how the second variable depends on the first.

Solution. Pair a fair bit with its opposite in one experiment and with itself in another.
Every coordinate has the same number of ones. The first sum is always one, whereas the second
is zero or two. At threshold zero the first tail is larger, and at threshold one it is
smaller. Lean counts outcomes exactly.
-/

theorem marginal_order_does_not_order_sums :
    let X₁ : Fin 2 → ℕ := fun i => i.val
    let X₂ : Fin 2 → ℕ := fun i => 1 - i.val
    let Y₁ := X₁
    let Y₂ := X₁
    ((Finset.univ.filter (fun i => X₁ i = 1)).card =
      (Finset.univ.filter (fun i => Y₁ i = 1)).card) ∧
    ((Finset.univ.filter (fun i => X₂ i = 1)).card =
      (Finset.univ.filter (fun i => Y₂ i = 1)).card) ∧
    ((Finset.univ.filter (fun i => 0 < X₁ i + X₂ i)).card >
      (Finset.univ.filter (fun i => 0 < Y₁ i + Y₂ i)).card) ∧
    ((Finset.univ.filter (fun i => 1 < X₁ i + X₂ i)).card <
      (Finset.univ.filter (fun i => 1 < Y₁ i + Y₂ i)).card) := by decide

/-!
Lemma. A finite sum of increasing hazard functions is increasing.

Proof. At any pair of ordered times each summand increases weakly. Add the comparisons. This
is the deterministic step in using an additive hazard formula.
-/

theorem sum_hazards_monotone {ι : Type*} (s : Finset ι)
    (h : ι → ℝ → ℝ) (hm : ∀ i ∈ s, Monotone (h i)) :
    Monotone (fun t => ∑ i ∈ s, h i t) := by
  intro x y hxy
  exact Finset.sum_le_sum fun i hi => hm i hi hxy

/-!
Example. Reuse a single sequence of inputs U for all thresholds. Count the indices among the
first n with input at most p. Independent uniform inputs would generate Bernoulli trials, but
the following pathwise comparisons require no distribution.
-/

noncomputable def successes (U : ℕ → ℝ) (p : ℝ) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, if U i ≤ p then 1 else 0

/-!
Lemma. Raising the threshold cannot decrease the count.

Proof. Every accepted index remains accepted at the larger threshold. A rejected index
contributes zero and can only increase its contribution.
-/

theorem successes_mono_parameter (U : ℕ → ℝ) (n : ℕ) :
    Monotone (fun p => successes U p n) := by
  intro p q hpq
  apply Finset.sum_le_sum
  intro i _
  by_cases h : U i ≤ p
  · simp [h, h.trans hpq]
  · simp [h]

/-!
Lemma. Increasing the number of trials cannot decrease the count.

Proof. Append the next indicator to the previous sum. Its value is either zero or one and
therefore nonnegative.
-/

theorem successes_mono_trials (U : ℕ → ℝ) (p : ℝ) :
    Monotone (successes U p) := by
  apply monotone_nat_of_le_succ
  intro n
  unfold successes
  rw [Finset.sum_range_succ]
  omega

/-!
Scope. The coupling statements assume an existing joint realization. The two-point count shows
exactly why separate marginal information cannot determine the law of a sum.
-/

end

/-!
## 10. How accurate is a rare-event approximation?

[Read chapter 10](books/StochasticProcesses.pdf#page=34)

Let g be a test function of a count. The Poisson distribution satisfies a shift identity
relating the count-weighted expectation of g to the expectation of g at the next integer. This
identity supplies a benchmark when the count has a different law. A separate calculation gives
a quantitative bound for the event of observing zero successes.
-/

section

open ProbabilityTheory MeasureTheory
open scoped BigOperators NNReal

/-!
Lemma. Multiplying the mass at n + 1 by n + 1 gives the rate times the mass at n.

Proof. Split the new factorial into n + 1 times n factorial. The factor n + 1 cancels, leaving
one extra power of the rate. The identity still holds at zero rate.
-/

theorem poisson_size_bias_mass (r : ℝ≥0) (n : ℕ) :
    (n + 1 : ℝ) * poissonPMFReal r (n + 1) = (r : ℝ) * poissonPMFReal r n := by
  simp only [poissonPMFReal, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp

/-!
Theorem. If the shifted weighted test series is summable, the expectation of the Poisson count
times g of that count equals the rate times the expectation of g at the count plus one.

Proof. The count-weighted term at zero vanishes. At the remaining indices use the mass
recurrence with n + 1 in place of the count. The resulting tail is a scalar multiple of the
given summable series, establishing summability before reindexing. Sum and take the rate
outside.
-/

theorem poisson_size_bias (r : ℝ≥0) (g : ℕ → ℝ)
    (h : Summable (fun n => poissonPMFReal r n * g (n + 1))) :
    (∑' n : ℕ, (n : ℝ) * poissonPMFReal r n * g n) =
      (r : ℝ) * ∑' n : ℕ, poissonPMFReal r n * g (n + 1) := by
  let f : ℕ → ℝ := fun n => (n : ℝ) * poissonPMFReal r n * g n
  have he (n : ℕ) : f (n + 1) = (r : ℝ) * (poissonPMFReal r n * g (n + 1)) := by
    dsimp [f]
    rw [Nat.cast_add, Nat.cast_one, poisson_size_bias_mass, mul_assoc]
  have hh : Summable f := by
    apply (summable_nat_add_iff 1).mp
    simpa only [he] using h.mul_left (r : ℝ)
  have hz : f 0 = 0 := by simp [f]
  have ht := hh.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, hz, zero_add, he, tsum_mul_left] at ht
  exact ht.symm

/-!
Exercise. Form a test statistic of mean zero from the two expectations.

Hint. Use the same function g in both sums.

Solution. Subtract the rate times the shifted expectation from the count-weighted expectation.
The preceding theorem identifies both terms, so their difference vanishes.
-/

theorem poisson_stein_identity (r : ℝ≥0) (g : ℕ → ℝ)
    (h : Summable (fun n => poissonPMFReal r n * g (n + 1))) :
    (∑' n : ℕ, (n : ℝ) * poissonPMFReal r n * g n) -
      (r : ℝ) * (∑' n : ℕ, poissonPMFReal r n * g (n + 1)) = 0 :=
  sub_eq_zero.mpr (poisson_size_bias r g h)

/-!
Workshop. For independent Bernoulli trials with individual success probabilities pᵢ, compare
the probability of zero successes with the Poisson zero-count mass of the same mean. Show that
the Poisson value is larger by at most the sum of the pᵢ².

Hint. Compare a single failure factor 1 − p with exp(−p). Then insert one trial at a time.

Solution. The tangent line inequality gives 1 − p ≤ exp(−p). For p in the unit interval the
exponential remainder estimate bounds their difference by p². For the empty family both
products are one. On inserting a trial, split the new error into the local error times the old
exponential product plus the new failure factor times the old error. All factors multiplying
errors lie between zero and one. The new error is therefore nonnegative and increases by at
most p². Induct over the finite family.
-/

theorem zero_count_error {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (h : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1) :
    0 ≤ Real.exp (-(∑ i ∈ s, p i)) - ∏ i ∈ s, (1 - p i) ∧
      Real.exp (-(∑ i ∈ s, p i)) - ∏ i ∈ s, (1 - p i) ≤ ∑ i ∈ s, p i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hp := h i (Finset.mem_insert_self i s)
    have hs : ∀ j ∈ s, 0 ≤ p j ∧ p j ≤ 1 :=
      fun j hj => h j (Finset.mem_insert_of_mem hj)
    have hp₁ : 0 ≤ Real.exp (-p i) - (1 - p i) := by
      linarith [Real.add_one_le_exp (-p i)]
    have hp₂ : Real.exp (-p i) - (1 - p i) ≤ p i ^ 2 := by
      have hb := Real.abs_exp_sub_one_sub_id_le
        (x := -p i) (by simpa [abs_of_nonneg hp.1] using hp.2)
      have hh := (abs_le.mp hb).2
      nlinarith
    have he₀ : 0 ≤ Real.exp (-(∑ j ∈ s, p j)) := (Real.exp_pos _).le
    have he₁ : Real.exp (-(∑ j ∈ s, p j)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun j hj => (hs j hj).1))
    obtain ⟨hl, hu⟩ := ih hs
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.sum_insert hi, neg_add, Real.exp_add]
    have he :
        Real.exp (-p i) * Real.exp (-(∑ j ∈ s, p j)) -
          (1 - p i) * (∏ j ∈ s, (1 - p j)) =
        (Real.exp (-p i) - (1 - p i)) * Real.exp (-(∑ j ∈ s, p j)) +
          (1 - p i) * (Real.exp (-(∑ j ∈ s, p j)) - ∏ j ∈ s, (1 - p j)) := by ring
    rw [he]
    exact ⟨add_nonneg (mul_nonneg hp₁ he₀) (mul_nonneg (by linarith) hl),
      add_le_add ((mul_le_mul_of_nonneg_left he₁ hp₁).trans (by simpa using hp₂))
        ((mul_le_mul_of_nonneg_right (show 1 - p i ≤ 1 by linarith) hl).trans
          (by simpa using hu))⟩

/-!
Scope. The estimate controls the single zero-count event. The shift identity requires the
stated summability hypothesis. No bound on total variation is asserted.
-/

end

/-!
[Check the declaration index](books/StochasticProcesses.pdf#page=37)

-/

end MathBooks.StochasticProcesses
