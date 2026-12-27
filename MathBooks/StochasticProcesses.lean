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

At noon a clerk has served twelve customers. Can we tell how long the thirteenth will wait?
The count omits when people came and how long service took. We will follow three records
of the same system, the arrivals, the gaps between them and the unfinished work. Changing
the record changes which questions we can answer.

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

Reading the proofs. Read each question and hint with the solution covered. Check the boundary
case before opening the proof. In a Lean statement, the arguments in parentheses, braces or brackets supply the
data and assumptions. The expression after the last binder gives the goal. The notation
∀ᵐ means almost everywhere, and 𝓝 m denotes the neighborhoods of m. The final index links
the names in the proofs to their pages.

A first pass through the notation. We write Ω for the set of possible outcomes and μ
for the probability measure. The symbol ω stands for one outcome. Think of X as a table
with one row for each outcome and one column for each time. Reading a column gives a
random variable. Reading across a row gives a path. Xₙ(ω) is a single entry.

Suppose two customers can each arrive early or late. Before observing either one,
the only events we can decide are the empty event and the whole space. Once we have
seen the first customer, the four outcomes split into two pairs. A σ-algebra is a
family of events containing the whole space and closed under complements and
countable unions. At this stage the observable events are exactly the unions of the
two pairs. We cannot yet select just the outcome “early, late.”

An indicator of an event takes value one inside the event and zero outside it. Thus an
expectation of an indicator reads off the probability of the event. In a finite table,
conditional expectation given a partition replaces each entry by the weighted average
within its cell, provided that cell has positive mass. These two observations explain the
tests used to define conditional expectation in Chapter 6.

Four questions to ask of a theorem

Which quantities are fixed? The duration of an observation window may be specified
before any experiment. The number of arrivals in it is random.

Which data are available? A rule using only observations so far can choose when to
stop. Choosing the time of the last arrival of the day generally requires looking ahead.

Which type of conclusion do we need? A comparison on every path survives any choice
of probabilities. Equality of two distributions leaves open how the variables are coupled.
The difference drives the examples in Chapters 7 and 9.

Where does the proof use a limit? A probability statement at each fixed time may
require an additional argument before it holds simultaneously at every time. In Chapter
8 we calculate Gaussian laws at specified times and algebraic identities for covariance
kernels. Continuity of whole paths is a separate question.

Background. We use sequences, series, finite matrices and integration. In the proofs
below an integrable variable has finite mean absolute value. An integral over a product
of spaces may be taken in either order for a nonnegative measurable integrand by
Tonelli's theorem. For limits of dominated functions we use dominated convergence,
which permits passage under the integral when a single integrable function bounds
the absolute values and convergence holds almost everywhere.
-/

/-!
## 1. Conditioning, tails and moments

[Read chapter 1](books/StochasticProcesses.pdf#page=5)

For an event B of positive probability, conditioning on B restricts the sample space to B and
renormalizes by its probability. In Lean probabilities are extended nonnegative numbers. The
conditioning formulas below use Mathlib's convention that conditioning on a null event gives
the zero measure.

For a finite model put a nonnegative weight on each outcome, with weights summing to one.
The probability of an event is the sum of its weights. Expectation multiplies each outcome's
weight by its value before summing. The variance is the mean squared distance from the mean.
Expanding the square gives the second moment minus the square of the mean.

A first distinction. Knowing that service has lasted ten minutes is an event. Knowing
everything observed up to minute ten is a collection of events. We start with the first
question and return to the second in Chapter 6.

With four equally likely tickets numbered 1 to 4, let A mean a number at most two
and B mean a number at least two. Only ticket 2 passes both tests. Among the three
tickets in B, one passes A. Among the two in A, one passes B. The two conditional
probabilities are different. Weight each by the size of its group and both give 1/4.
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
Exercise. For measurable events A and B, express the conditional probability of A given B
using the reverse conditional probability. Include null events under the convention above.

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
Example. A fair coin pays two units on heads and zero on tails. Compute the mean
from the masses and from the area under the strict upper tail.

Proof. The payouts contribute zero and one to the mean. For nonnegative heights
below two, only heads clears the threshold. At two the inequality is strict and
neither outcome clears it. The rectangle has width two and height one half, so
its area is one. An endpoint has zero length. This also explains why the integral
in the next result can exclude zero.
-/

theorem two_point_mean :
    (0 : ℝ) / 2 + 2 / 2 = 1 ∧ (2 - (0 : ℝ)) * (1 / 2) = 1 := by
  norm_num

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
Workshop. Suppose X and its square are integrable on a probability space and X lies between
zero and a almost surely. Show that its variance is at most a²/4.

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

Hint. One is always a root. Look for a linear factor after removing that root.

Solution. Move all terms to one side and factor as (a − 1)((1 − p)a − p). A zero product
forces a = 1 or a = p/(1 − p). Conversely, substituting either value makes the product zero. A
boundary condition may be needed to select the actual hitting probability.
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
Lemma. Both candidates solve the first-step equation for p different from one.

Proof. Substitution of one gives p + 1 − p. For the other candidate clear the nonzero
denominator 1 − p and collect terms.
-/

theorem hitting_equation_converse (p a : ℝ) (hp : p ≠ 1)
    (ha : a = 1 ∨ a = p / (1 - p)) : a = p + (1 - p) * a ^ 2 := by
  rcases ha with rfl | rfl
  · ring
  · have hd : 1 - p ≠ 0 := sub_ne_zero.mpr hp.symm
    field_simp; ring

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
zero. Number the observations from one. The sum of the probabilities that X exceeds
its index is bounded by the integral of the decreasing tail. The probability of any
alteration after index n is at most the tail of this series by the union bound. It tends
to zero, so almost surely only finitely many alterations occur. On geometrically growing sample sizes Chebyshev and pairwise
independence bound the sum of centered deviation probabilities by a constant times the sum
over positive i of the truncated second moment divided by i². For each value x the
corresponding bound is x² times the tail sum of reciprocal squares starting at the first
positive integer at least x, bounded by 2x. Indeed, for k the first such integer the tail is at most
1/k² + 1/k by integrating from k to infinity. Multiply by x² and use x ≤ k.
Integrate to obtain finiteness.
For clarity, fix a ratio b greater than one and use sample sizes equal to the integer
parts of successive powers of b. Each centered average has variance bounded by the
sum of the truncated second moments up to that size divided by the size squared,
because distinct centered terms have zero cross moment. The reciprocal squares of
the sample sizes at least i have a geometric tail bounded by a constant depending on b
times 1/i². This gives the preceding sum after exchanging nonnegative terms.

For each positive rational tolerance, the sum of the deviation probabilities is finite.
The union-bound argument just used eliminates infinitely many deviations. Take the
countable intersection over tolerances. The expectations of the truncated variables
tend to the original mean by dominated convergence, hence their averages do too.
The finitely many alterations vanish after division by the increasing sample size.

Between consecutive sample sizes, nonnegativity puts the partial sum between its
two neighboring values. Dividing by the opposite endpoints bounds the lower and upper
limits by the mean divided and multiplied by b, respectively. Take a countable sequence
of ratios decreasing to one. Finally apply the result separately to the positive and
negative parts and subtract their limits. Lean uses Mathlib's strong law in this form.
-/

theorem strong_law (μ : Measure Ω) (X : ℕ → Ω → ℝ)
    (hi : Integrable (X 0) μ) (hd : Pairwise (fun i j => IndepFun (X i) (X j) μ))
    (hs : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, X i ω) / n)
      atTop (𝓝 (∫ ω, X 0 ω ∂μ)) :=
  strong_law_ae_real X hi hd hs

/-!
Exercise. When is the variance estimate sharp? For real moments m and q with q ≤ am,
show that equality holds precisely when m = a/2 and q = am.

Hint. Recover both sources of slack in the proof.

Solution. The gap is (am − q) + (m − a/2)². Both terms are nonnegative, so a zero
gap forces both to vanish. Conversely those two equalities make the gap zero.
This tells us exactly where to look for extreme distributions before simulating them.

For a positive a, assign equal mass to zero and a. The first moment is a/2 and
the second is a²/2. Their combination gives variance a²/4, so a smaller universal
upper bound would fail even on a two-point space.
-/

theorem variance_bound_equality (a m q : ℝ) (h : q ≤ a * m) :
    q - m ^ 2 = a ^ 2 / 4 ↔ m = a / 2 ∧ q = a * m := by
  constructor
  · intro he
    have hz : (m - a / 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (m - a / 2)]
    have hm := sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
    refine ⟨hm, ?_⟩
    rw [hm] at he ⊢
    linarith
  · rintro ⟨hm, hq⟩
    rw [hq, hm]
    ring

/-!
Scope. The variance bound uses moments. The recurrence solves an equation. The strong law
uses Mathlib for pairwise independent random variables.
-/

end

/-!
## 2. Poisson arrivals and splitting

[Read chapter 2](books/StochasticProcesses.pdf#page=11)

A homogeneous Poisson count process begins at zero, has independent increments on disjoint
time intervals and assigns a Poisson law of mean rate times duration to each increment. The
mass at n for mean r is exp(−r) times the nth power of r divided by n factorial. The
nonnegative parameter r may equal zero.

Two variables are independent if each pair of measurable tests, one on each variable,
has joint probability equal to the product of the probabilities. For a count, testing
singletons isolates a mass. The probability generating function weights the mass at n by
z raised to n and sums. A convolution instead sums over all pairs with a prescribed total.

Read the cover as one observed path. A jump at the left endpoint is already in the old
count. A jump at the right endpoint is included in the new one. The difference counts the
arrivals in that half-open interval. A single observed path cannot test independence.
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
Example. A desk receives two requests per hour on average. Under the homogeneous
Poisson model, what is the chance of a quiet half hour?

Proof. Multiply the hourly rate by the duration in hours. The parameter is one,
so the probability is exp(−1). Measuring time in minutes gives the same parameter
because thirty times the rate 2/60 is still one.
-/

theorem quiet_half_hour :
    (2 : ℝ) * (1 / 2) = 1 ∧ 30 * ((2 : ℝ) / 60) = 1 ∧
      poissonPMFReal 1 0 = Real.exp (-1) := by
  norm_num [no_arrival]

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
Lemma. For nonnegative rate r and times s and t, conditional on still waiting at time s,
the chance of waiting another t is exp(−rt). A zero rate means no arrival at any finite
time. The ratio identity holds for all real inputs.

Proof. If T is the first arrival time, T > u means that the count at u is zero.
For nonnegative t, waiting past s + t implies waiting past s. The intersection
in the conditional probability therefore reduces to the longer wait.
Divide the survival probability over the total interval by the positive survival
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
Workshop. Two independent Poisson counters have respective means a and b with a + b
positive. Given a total n and 0 ≤ k ≤ n, find the chance that k came from the first.

Hint. Divide the joint mass by the total mass from convolution.

Solution. The event that the total is n and the first count is k forces the second
count to be n − k. Independence makes the joint mass a product. The total has positive
mass because the rate sum is positive. Cancel the common exponential and n factorial. Split the nth power of the total rate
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

Set z equal to one to recover total mass one. At zero, the zeroth power is one
and every higher power vanishes, leaving precisely the mass at zero.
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
Example. Two independent Poisson counters have means two and one. Given a total of three, what is the
conditional mass for exactly two arrivals at the first counter?

Proof. Three choices locate the single arrival at the second counter. Each choice
contributes two factors of two thirds and one of one third. Their sum is four ninths.
In the formal computation we evaluate the ratio proved in the workshop.
-/

theorem split_three_arrivals :
    poissonPMFReal 2 2 * poissonPMFReal 1 1 / poissonPMFReal (2 + 1) 3 = 4 / 9 := by
  rw [poisson_conditioned_count 2 1 (by norm_num) (n := 3) (k := 2) (by decide)]
  norm_num [Nat.choose]

/-!
Exercise. Can we divide by the total mass if the two rates vanish?

Hint. Separate a zero total from a positive total.

Solution. At rate zero the exponential is one. A positive power of zero vanishes
and the zeroth power equals one. Thus only a zero total has a positive denominator.
-/

theorem zero_rate_mass (n : ℕ) :
    poissonPMFReal 0 n = if n = 0 then 1 else 0 := by
  cases n <;> simp [poissonPMFReal]

/-!
Theorem. For independent Poisson variables X and Y, with rates a and b of positive sum,
condition on X + Y = n. For k ≤ n the chance of X = k is the binomial mass with n
trials and success probability a/(a + b). Assume X measurable.

Proof. The conditioning set intersected with X = k is exactly the intersection of
X = k and Y = n − k. Apply independence to these two singleton tests. Transfer all three
masses to their respective laws, using superposition for the denominator. The splitting
identity evaluates the remaining quotient.
-/

open scoped ProbabilityTheory

theorem conditioned_poisson_events {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℕ} {a b : ℝ≥0}
    (hi : IndepFun X Y P) (hx : HasLaw X (poissonMeasure a) P)
    (hy : HasLaw Y (poissonMeasure b) P) (hm : Measurable X)
    (h : 0 < a + b) {n k : ℕ} (hk : k ≤ n) :
    (P[X ⁻¹' {k} | (X + Y) ⁻¹' {n}]).toReal =
      (n.choose k : ℝ) * ((a : ℝ) / (↑(a + b) : ℝ)) ^ k *
        ((b : ℝ) / (↑(a + b) : ℝ)) ^ (n - k) := by
  have mass {Z : Ω → ℕ} {r : ℝ≥0} (hz : HasLaw Z (poissonMeasure r) P) (i : ℕ) :
      (P (Z ⁻¹' {i})).toReal = poissonPMFReal r i := by
    exact (hz.measureReal_eq (p := fun j => j = i)
      (measurableSet_singleton i)).trans (poisson_mass_eq r i)
  have he : (X + Y) ⁻¹' {n} ∩ X ⁻¹' {k} = X ⁻¹' {k} ∩ Y ⁻¹' {n - k} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Pi.add_apply]
    omega
  rw [cond_apply' (hm (measurableSet_singleton k)), he,
    hi.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton k)
      (measurableSet_singleton (n - k)), ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_mul, mass hx, mass hy, mass (independent_counts hi hx hy),
    mul_comm, ← div_eq_mul_inv]
  exact poisson_conditioned_count a b h hk

/-!
Scope. The conditional law uses independent Poisson variables, measurable X and positive
total rate. The zero-rate case is a separate mass calculation.
-/

end

/-!
## 3. Renewals viewed through their epochs

[Read chapter 3](books/StochasticProcesses.pdf#page=17)

Let X₀, X₁ and so on be successive nonnegative durations on a fixed path. Epoch Sₙ is the sum
of the first n durations, starting with the empty sum zero. A count N at time t records the
last epoch no later than t. The count exists whenever the sequence eventually exceeds t and
the starting epoch has occurred.

A renewal model usually takes independent durations with the same law. On a given
path we only need the order of the epochs. A limit at infinity means that every positive
tolerance holds from some index onward. A sequence tends to positive infinity if it
eventually exceeds each fixed bound. In the formal proofs atTop specifies this direction.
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
Example. Can a count skip a value? Take durations 2, 0 and 3. At time two
the count is already two.

Proof. The epochs are 0, 2, 2 and 5. The first and second completions coincide,
so the interval from the first to the second is empty. The next interval includes
its left endpoint. Thus the count jumps from zero to two.
-/

theorem simultaneous_completions :
    let a : ℝ := 2
    let b := a + 0
    let c := b + 3
    ¬ (a ≤ 2 ∧ 2 < b) ∧ (b ≤ 2 ∧ 2 < c) := by
  norm_num

/-!
Example. Sum survival probabilities 1, p, p² and so on for a continuation chance p between
zero and one, excluding one.

Proof. The finite sum multiplied by 1 − p equals one minus the next power. That power tends to
zero, giving the reciprocal of 1 − p.

If K counts continuations before failure, the chance of at least n continuations
is pⁿ. This sum begins with the certain event at n = 0. It counts the initial
trial too, giving the mean of K + 1. Subtract one to get p/(1 − p) for K.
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
Theorem. Let T and R be the average duration and average reward per cycle. If T tends to
nonzero m, R tends to r and N tends to infinity, then R(N)/T(N) tends to r/m. The denominator
here refers to completed cycles. Calendar time also includes a partly completed cycle.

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
Theorem. Suppose the epoch averages converge to a positive m, N(t) tends to infinity as t tends to
infinity and the counts bracket each nonnegative time. If C(n) is the cumulative reward at the
nth epoch and C(n)/n tends to r, then C(N(t))/t tends to r/m.

Proof. Eventually N(t) is positive. Multiply the average reward C(N(t))/N(t) by the
rate N(t)/t. The two factors converge to r and 1/m by composition and the preceding
workshop. Cancelling N(t) gives the calendar-time quotient. Rewards earned after the
last completed cycle are excluded from C.
-/

theorem completed_reward_rate (S C : ℕ → ℝ) (N : ℝ → ℕ) {m r : ℝ} (hm : 0 < m)
    (hS : Tendsto (fun n : ℕ => S n / (n : ℝ)) atTop (𝓝 m))
    (hC : Tendsto (fun n : ℕ => C n / (n : ℝ)) atTop (𝓝 r))
    (hN : Tendsto N atTop atTop)
    (hb : ∀ t, 0 ≤ t → S (N t) ≤ t ∧ t < S (N t + 1)) :
    Tendsto (fun t => C (N t) / t) atTop (𝓝 (r / m)) := by
  have h := (hC.comp hN).mul (renewal_rate_from_epoch_limit S N hm hS hN hb)
  rw [show r / m = r * (1 / m) by ring]
  apply h.congr'
  filter_upwards [hN.eventually (eventually_gt_atTop 0)] with t ht
  have hn : (N t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [Function.comp_apply]
  exact div_mul_div_cancel₀ hn

/-!
Exercise. Can two different counts bracket the same time if a duration is zero?

Hint. Apply the exact-count equivalence to the second candidate.

Solution. Monotonicity puts every earlier epoch on the completed side and every later
epoch beyond the observation time. The strict right inequality selects the last epoch,
including all simultaneous arrivals.
-/

theorem bracket_unique (S : ℕ → ℝ) (hs : Monotone S) {i j : ℕ} {t : ℝ}
    (hi : S i ≤ t ∧ t < S (i + 1)) (hj : S j ≤ t ∧ t < S (j + 1)) :
    i = j :=
  (count_epoch_equivalences S hs i j t hi.1 hi.2).2.2.mpr hj

/-!
Scope. These are pathwise limits. Completed reward per unit of clock time uses the
epoch bracket. A reward earned inside an unfinished cycle needs its own estimate.
-/

end

/-!
## 4. Finite Markov chains and inventory

[Read chapter 4](books/StochasticProcesses.pdf#page=22)

A Markov chain updates its state using probabilities determined by the current state. On a
finite state set use a matrix P whose entry in row i and column j is the one-step probability
from i to j. A stochastic matrix has nonnegative entries and rows summing to one.

Condition on the entire observed history up to a time. The Markov property says the
next-state probabilities depend only on the present state. We also take the same rule
at each time. If the present distribution is the row vector π, its next mass at j is
the sum over i of π(i)P(i,j). A distribution is stationary if these sums reproduce π.
A stationary chain can still move at every step.
-/

section

open scoped BigOperators Matrix NNReal

variable {S : Type*} [Fintype S]

def RowStochastic (P : Matrix S S ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ ∀ i, ∑ j, P i j = 1

/-!
Example. From state zero move to one with probability 1/4. From one return
to zero with probability 1/2. Starting at zero, what is the probability of being
at one after two steps? Which initial mixture stays the same?

Proof. Remaining at zero and then moving has probability 3/16. Moving first
and then staying at one has probability 1/8. The routes are disjoint, giving
5/16. For equilibrium the mass flowing each way must agree. Two parts at zero
for every one at one achieve this because the forward probability is half the
reverse probability. Dividing by three normalizes the weights.
-/

theorem two_state_routes :
    (3 : ℝ) / 4 * (1 / 4) + 1 / 4 * (1 / 2) = 5 / 16 ∧
    (2 : ℝ) / 3 * (1 / 4) = 1 / 3 * (1 / 2) ∧ (2 : ℝ) / 3 + 1 / 3 = 1 := by
  norm_num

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
Theorem. For a homogeneous chain, a transition in m + n steps splits as a sum over possible intermediate states of the
products of the two transition probabilities.

Proof. In zero steps the transition matrix is the identity. Conditioning on the first
intermediate state and applying the Markov property multiplies the current matrix by P
at each step. Induction therefore gives the nth power. The formal identity below splits
the power at m + n by matrix multiplication and holds for every square matrix.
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
Lemma. Write b for the supply after the reorder decision. A target j above b has
transition mass zero for every choice of weights.

Proof. Each demand leaves b minus d units, with the result clipped at zero. This
quantity never exceeds b, so every summand for j vanishes.
-/

theorem inventory_transition_above (D : Finset ℕ) (p : ℕ → ℝ) (s S x j : ℕ)
    (hj : (if x < s then S else x) < j) : inventoryTransition D p s S x j = 0 := by
  unfold inventoryTransition
  refine Finset.sum_eq_zero fun d _ => ite_eq_right ?_
  exact ne_of_lt (lt_of_le_of_lt (Nat.sub_le _ d) hj)

/-!
Lemma. Nonnegative demand weights on D give nonnegative transition masses at every
target, including zero.

Proof. For each demand the summand is either its nonnegative weight or zero. A finite
sum of such terms is nonnegative.
-/

theorem inventory_transition_nonneg (D : Finset ℕ) (p : ℕ → ℝ) (s S x j : ℕ)
    (hp : ∀ d ∈ D, 0 ≤ p d) : 0 ≤ inventoryTransition D p s S x j := by
  unfold inventoryTransition
  refine Finset.sum_nonneg fun d hd => ?_
  split
  · exact hp d hd
  · exact le_rfl

/-!
Theorem. If the demand weights sum to one on D, the transition masses from stock x
sum to one over the targets 0 through b, inclusive.

Proof. Expand the mass at each target as a sum over demands. Exchange the two finite
sums. For fixed demand d, its remaining stock is a natural number at most b. Exactly
one target therefore receives its weight p(d). This remains true when several large
demands all lead to zero, since each demand contributes once. Summing over d gives
one. Together with nonnegativity for a demand law and the zero mass above b, this
establishes that each row is a probability distribution.
-/

theorem inventory_transition_sum (D : Finset ℕ) (p : ℕ → ℝ) (s S x : ℕ)
    (ht : ∑ d ∈ D, p d = 1) :
    ∑ j ∈ Finset.range ((if x < s then S else x) + 1),
      inventoryTransition D p s S x j = 1 := by
  unfold inventoryTransition
  rw [Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl ?_) ht
  intro d _
  have hm : stockAfterDemand s S x d ∈
      Finset.range ((if x < s then S else x) + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ d))
  rw [Finset.sum_ite_eq, ite_eq_left hm]

/-!
Scope. The matrix identities are finite. The inventory row is a probability law for
nonnegative demand weights summing to one, with excess demand lost.
-/

end

/-!
## 5. Continuous time and uniformization

[Read chapter 5](books/StochasticProcesses.pdf#page=27)

A finite-state generator Q records jump rates away from the diagonal. Each off-diagonal entry
is nonnegative. The diagonal is minus the total departure rate, making each row sum zero.
Choose a clock rate ν strictly positive and at least every departure rate. At a clock tick use
the transition matrix I + Q/ν. A diagonal transition means that the clock rang but the state
did not change.

The word rate matters. A departure rate is probability per unit time in a short-time
limit. It can exceed one. The clock matrix converts rates into probabilities by dividing
by a large enough number and assigning unused probability to a self-transition. Chapters
4 and 5 use the same row convention. In continuous time global balance means πQ = 0.

To see the connection, expand the jth entry of π times the clock matrix.
The identity term contributes πⱼ and the rate term contributes (πQ)ⱼ/ν.
Thus a vanishing rate term leaves the distribution unchanged at every tick.
-/

section

open scoped BigOperators Matrix NNReal

variable {S : Type*} [Fintype S]

def IsGenerator (Q : Matrix S S ℝ) : Prop :=
  (∀ i j, i ≠ j → 0 ≤ Q i j) ∧ ∀ i, ∑ j, Q i j = 0

noncomputable def uniformized [DecidableEq S] (Q : Matrix S S ℝ) (ν : ℝ) : Matrix S S ℝ :=
  fun i j => (if i = j then 1 else 0) + Q i j / ν

/-!
Example. Consider a generator with rows (−2, 2) and (1, −1). What goes
wrong with a clock running at one tick per unit time?

Proof. The first diagonal entry would be 1 − 2 = −1. Doubling the rate gives
rows (0, 1) and (1/2, 1/2). One part at zero balances two parts at one. Starting
with weights (1/3, 2/3), half the mass at one moves back to zero. The remaining
mass at one joins all the mass from zero, restoring the initial weights.
-/

theorem two_state_clock :
    (1 : ℝ) - 2 / 1 < 0 ∧ (1 : ℝ) - 2 / 2 = 0 ∧
    (2 : ℝ) / 3 * (1 / 2) = 1 / 3 ∧
    (1 : ℝ) / 3 + 2 / 3 * (1 - 1 / 2) = 2 / 3 := by
  norm_num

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
Exercise. If the clock is set too slowly for a single state i, can the matrix still
describe a transition? Suppose ν is positive and less than the departure rate at i.

Hint. Inspect the probability of staying at i.

Solution. The diagonal entry is one plus Q(i,i)/ν. Since Q(i,i) is less than −ν,
this entry is negative. A stochastic matrix must have nonnegative entries in every row.
-/

theorem clock_too_slow [DecidableEq S] (Q : Matrix S S ℝ) (i : S)
    {ν : ℝ} (hν : 0 < ν) (hi : ν < -Q i i) :
    ¬ RowStochastic (uniformized Q ν) := by
  intro h
  have hd := h.1 i i
  simp only [uniformized, ite_true] at hd
  have hn : Q i i / ν < -1 := (div_lt_iff₀ hν).mpr (by linarith)
  linarith

/-!
Theorem. With a positive clock rate, a generator gives a stochastic clock matrix
exactly when the clock dominates all departure rates.

Proof. If a departure rate were larger, the preceding exercise would contradict
stochasticity. For the reverse implication apply the row and diagonal calculation
at the start of this chapter. Equality is permitted, giving zero chance of a fictitious
jump at a fastest state.
-/

theorem clock_rate_criterion [DecidableEq S] {Q : Matrix S S ℝ} (hQ : IsGenerator Q)
    {ν : ℝ} (hν : 0 < ν) :
    RowStochastic (uniformized Q ν) ↔ ∀ i, -Q i i ≤ ν := by
  constructor
  · intro hs i
    exact le_of_not_gt fun h => clock_too_slow Q i hν h hs
  · exact uniformized_stochastic hQ hν

/-!
Scope. The chapter verifies the clock matrix, balance identities and a return bound under
composition. Constructing a continuous-time path process needs further arguments.
-/

end

/-!
## 6. Martingales and bounded stopping

[Read chapter 6](books/StochasticProcesses.pdf#page=31)

A filtration is an increasing sequence of σ-algebras describing information available at each
time. An adapted process uses only current information. Conditional expectation is a
measurable prediction preserving the integrals on every event known at the conditioning time.
A martingale is integrable and its later value conditional on earlier information equals the
earlier value almost surely. A submartingale allows the prediction to be larger.

At time n the information is denoted by 𝓕 n. Knowing whether a random time has already
occurred is weaker than knowing its final value. A stopping time τ must make the event
τ ≤ n observable at time n for every n. A bound by N is uniform over all outcomes.
For conditional expectations the tower rule follows by testing both sides on each event
in the smaller σ-algebra. Both integrals agree there with that of the original variable.
-/

section

open MeasureTheory Filter
open scoped Topology ENNReal BigOperators

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  {𝓕 : Filtration ℕ m} {X : ℕ → Ω → ℝ}

/-!
Example. Start at zero and add one for heads or subtract one for tails on each
of two independent fair tosses. Predict the final value after the first toss.

Proof. After heads the two possible final values are two and zero, so their
average is one. After tails they are zero and minus two, averaging minus one.
Before the first toss these two predictions average to zero. The prediction at
each node is exactly the current position.
-/

theorem fair_walk_predictions :
    ((2 : ℝ) + 0) / 2 = 1 ∧ ((0 : ℝ) - 2) / 2 = -1 ∧
    ((1 : ℝ) + (-1)) / 2 = 0 := by
  norm_num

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
Theorem. If two stopping times are ordered and the later one is bounded by a fixed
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

The distinction between two modes of convergence is essential. On independent
fair tosses start with one unit, double on heads and lose everything on tails.
After n tosses the capital is 2ⁿ with probability 2⁻ⁿ and zero otherwise. At each
node the possible next fortunes are twice the current capital and zero, with
average equal to the current capital. Its mean stays one. The probability of
surviving forever is at most 2⁻ⁿ for every n, hence zero. Almost every path
therefore tends to zero, while the mean absolute distance to zero remains one.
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

Proof. Substitute and combine the terms over 2V. The exponent is −a²/(2V). The next exercise justifies the minimizing choice for positive V.
-/

theorem azuma_exponent (a V : ℝ) (hV : V ≠ 0) :
    Real.exp (-(a / V) * a + (a / V) ^ 2 * V / 2) =
      Real.exp (-(a ^ 2 / (2 * V))) := by
  congr 1
  field_simp
  ring

/-!
Exercise. Prove that the candidate parameter a/V gives a global minimum for the
exponential expression when V is positive. Is there another minimizer?

Hint. Compare exponents first and keep the remainder as a square.

Solution. Subtract the value at a/V from the exponent at θ. The difference is
V times (θ − a/V)² divided by two. This is nonnegative and vanishes exactly at
θ = a/V. Strict increase of the exponential preserves both conclusions.
-/

theorem exponent_minimum (a θ V : ℝ) (hv : 0 < V) :
    Real.exp (-(a ^ 2 / (2 * V))) ≤ Real.exp (-θ * a + θ ^ 2 * V / 2) ∧
    (Real.exp (-(a ^ 2 / (2 * V))) = Real.exp (-θ * a + θ ^ 2 * V / 2) ↔
      θ = a / V) := by
  have hd : -θ * a + θ ^ 2 * V / 2 - -(a ^ 2 / (2 * V)) =
      (V / 2) * (θ - a / V) ^ 2 := by
    field_simp
    ring
  rw [Real.exp_le_exp, Real.exp_eq_exp]
  constructor
  · rw [← sub_nonneg, hd]
    positivity
  · rw [eq_comm, ← sub_eq_zero, hd, mul_eq_zero,
      or_iff_right (by positivity : V / 2 ≠ 0), sq_eq_zero_iff, sub_eq_zero]

/-!
Scope. Stopping is bounded. The exponent is minimized for positive V. The calculation
does not supply the probabilistic hypotheses of a concentration inequality.
-/

end

/-!
## 7. Walks, drift and a reflected queue

[Read chapter 7](books/StochasticProcesses.pdf#page=36)

The walk Sₙ is the sum of the first n real increments. A walk can go below zero. Workload
cannot, so a queue replaces each negative update by zero. The difference between the two
descriptions is recorded by the running minimum.

For a single server, think of X as work brought by the current customer minus the time
until the next arrival. When the difference is negative the server may become idle.
A convenient comparison uses two queues with the same arrival times. We will ask what
a change of service requirements does to their delays, one arrival at a time.

Compare net inputs −2, 3 with 3, −2. Both walks end at one. Their minima,
including the starting zero, are −2 and zero respectively. Clipping after each
step leaves workloads three and one. Adding a third input of −3 to the first
walk takes it back to its earlier minimum, emptying the queue.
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
Example. Why does reflection remember order even when the endpoint does not?

Proof. In the first ordering an idle server cannot save the unused two units.
The queue starts afresh for the positive increment. In the second ordering that
same spare capacity removes two units of work already waiting.
-/

theorem clipping_depends_on_order :
    (-2 : ℝ) + 3 = 3 + (-2) ∧ max 0 (max 0 (-2 : ℝ) + 3) = 3 ∧
      max 0 (max 0 (3 : ℝ) - 2) = 1 ∧ max 0 ((3 : ℝ) - 3) = 0 := by
  norm_num [max_def]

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
count gives Sₙ ≥ nm/2 for all sufficiently large n, which tends to infinity.
The first index where the bound persists can depend on the path.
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
Exercise. Two empty queues see respective net inputs X and Y. Suppose X never exceeds
Y at the same step. Compare the delays after any number of steps.

Hint. Try to preserve the inequality under a single update, even if one server is idle.

Solution. Both delays start at zero. If the smaller queue has no more work before a step,
adding the ordered net inputs preserves the inequality. Taking the maximum with zero
preserves it again. Induction gives the comparison on the entire path.
-/

theorem delay_order {X Y : ℕ → ℝ} (h : ∀ i, X i ≤ Y i) (n : ℕ) :
    delay X n ≤ delay Y n := by
  induction n with
  | zero => simp [delay]
  | succ n ih =>
    rw [delay, delay]
    exact max_le_max le_rfl (add_le_add ih (h n))

/-!
Example. Let the successive net inputs be 2, −5 and 4. Compute the endpoint, the lowest
level and the workload after the third step.

Proof. The walk visits 0, 2, −3 and 1. Its minimum is −3. The second update empties the
queue, and the final one leaves four units. Subtracting the minimum from the endpoint
also gives four. The example uses no distributional assumptions.
-/

theorem three_customer_queue :
    let X : ℕ → ℝ := fun i => if i = 0 then 2 else if i = 1 then -5 else 4
    walk X 3 = 1 ∧ runningMin X 3 = -3 ∧ delay X 3 = 4 := by
  norm_num [runningMin, delay, walk, Finset.sum_range_succ, min_def, max_def]

/-!
Scope. The queue identity holds for every real increment path. Only the drift result requires
distributional assumptions. The final lemma takes the exponential bound as a hypothesis.
-/

end

/-!
## 8. Brownian scaling and bridges

[Read chapter 8](books/StochasticProcesses.pdf#page=40)

Standard Brownian motion starts at zero, has continuous paths and independent centered
Gaussian increments whose variance equals elapsed time. Its covariance at s and t is the
earlier of the two times, since only the increment shared by both positions contributes. A
bridge subtracts a linear interpolation to the terminal value so that both endpoints are
pinned.

A centered Gaussian of variance t has mean zero. When t is positive its density at
a displacement u is exp(−u²/(2t)) divided by the square root of 2πt. When t is zero,
all its mass is at zero. A marginal describes one time. Covariance is the expectation
of the product of the centered variables. The diagonal of the covariance kernel is the
variance. For s ≤ t, write the later value as the earlier value plus a centered independent
increment. Its product with the earlier value has zero mean for the increment term,
leaving the variance s. This is why a minimum appears throughout the chapter.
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
Exercise. Where is the bridge most variable? On the unit interval prove that the diagonal
of its covariance kernel lies between zero and one quarter. Find the equality case at the
upper end.

Hint. Compare the variance with the square of the distance from the midpoint.

Solution. Substituting s = t gives t − t². The product t(1 − t) is nonnegative. Subtracting
it from one quarter leaves (t − 1/2)², which vanishes exactly at the midpoint. The bridge
has no spread at the ends. Contrast this with the increasing variance of free motion.
-/

theorem bridge_variance_peak (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    0 ≤ min t t - t * t ∧ min t t - t * t ≤ 1 / 4 ∧
      (min t t - t * t = 1 / 4 ↔ t = 1 / 2) := by
  rw [min_self]
  have hid : 1 / 4 - (t - t * t) = (t - 1 / 2) ^ 2 := by ring
  refine ⟨by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)], ?_, ?_⟩
  · nlinarith [sq_nonneg (t - 1 / 2)]
  · rw [eq_comm, ← sub_eq_zero, hid, sq_eq_zero_iff, sub_eq_zero]

/-!
Example. Check both endpoints directly on the diagonal of the bridge kernel.

Proof. At zero both terms vanish. At one both terms equal one, so they cancel.
-/

theorem bridge_at_endpoints :
    (min (0 : ℝ) 0 - 0 * 0 = 0) ∧ (min (1 : ℝ) 1 - 1 * 1 = 0) := by
  norm_num

/-!
Example. Does knowing the law at each time determine how two observations
move together? Compare Brownian motion with the process that uses a single
standard normal Z and returns √t times Z at time t.

Proof. Both variables at time t are centered normal with variance t. For Brownian
motion the covariance at times one and four is the earlier time, one. The other
process uses Z and 2Z. Their covariance is twice the variance of Z, hence two.
The scalar calculation below isolates the obstruction. The marginal description
alone cannot determine the joint law.
-/

theorem covariance_contrast :
    min (1 : ℝ) 4 = 1 ∧ (1 : ℝ) * 2 * 1 = 2 ∧ min (1 : ℝ) 4 ≠ 1 * 2 * 1 := by
  norm_num [min_def]

/-!
Scope. These are Gaussian marginal laws and identities for covariance kernels. They do not
construct continuous sample paths or deduce path-space equivalence from marginal laws.
-/

end

/-!
## 9. Ordering distributions by their tails

[Read chapter 9](books/StochasticProcesses.pdf#page=45)

Write X below Y in stochastic order if for every real threshold t the probability that X
exceeds t is at most the corresponding probability for Y. A coupling realizes two variables on
one probability space while preserving their respective laws. A pointwise comparison on that
space is often easier than comparing distributions directly.

A strict upper tail excludes an atom exactly at the threshold. In the threshold experiment
later in the chapter a value equal to the threshold is counted as a success. The two
conventions agree by complementation. Keep track of which side gets the endpoint.

For a zero-one variable the strict tail is one below zero, the success probability
from zero up to but excluding one, and zero thereafter. Two such variables with
success chances 1/4 and 3/4 are ordered throughout. The only interval on which
the tails differ has length one.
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
Example. Feed the values 0.2, 0.8, 0.4 to two counters, one with threshold
0.4 and the other with threshold 0.8. How often do they accept?

Proof. The lower counter accepts the first and last values. Its successive totals
are 0, 1, 1, 2, starting with the empty prefix. The upper counter accepts all three.
Equality counts on both occasions, so its final total is three.
-/

theorem threshold_trace :
    let U : ℕ → ℝ := fun i => if i = 0 then 1 / 5 else if i = 1 then 4 / 5 else 2 / 5
    successes U (2 / 5) 3 = 2 ∧ successes U (4 / 5) 3 = 3 := by
  have three (f : ℕ → ℕ) :
      ∑ i ∈ Finset.range 3, f i = f 0 + f 1 + f 2 := by
    rw [Finset.sum_range_succ f 2, Finset.sum_range_succ f 1, Finset.sum_range_one]
  simp only [successes, three]
  norm_num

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
Exercise. With the same inputs, raise the threshold from p to q and increase the number
of trials from m to n. Can the old count exceed the new count? Can the new count exceed n?

Hint. Make one change at a time. Then bound each indicator.

Solution. At m trials use threshold monotonicity. At the new threshold use monotonicity
in the number of trials. Finally replace every indicator by one. Summing n ones yields n.
These comparisons hold even for tied inputs and for an empty initial sample.
-/

theorem coupled_count_bounds (U : ℕ → ℝ) {p q : ℝ} (hp : p ≤ q)
    {m n : ℕ} (hm : m ≤ n) :
    successes U p m ≤ successes U q n ∧ successes U q n ≤ n := by
  refine ⟨(successes_mono_parameter U m hp).trans (successes_mono_trials U q hm), ?_⟩
  unfold successes
  calc
    _ ≤ ∑ _i ∈ Finset.range n, (1 : ℕ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      split <;> simp
    _ = n := by simp

/-!
Scope. The coupling statements assume an existing joint realization. The two-point count shows
exactly why separate marginal information cannot determine the law of a sum.
-/

end

/-!
## 10. How accurate is a rare-event approximation?

[Read chapter 10](books/StochasticProcesses.pdf#page=50)

Let g be a test function of a count. The Poisson distribution satisfies a shift identity
relating the count-weighted expectation of g to the expectation of g at the next integer. This
identity supplies a benchmark when the count has a different law. A separate calculation gives
a quantitative bound for the event of observing zero successes.

A Bernoulli trial has outcomes zero and one. If the success probability is p, its mean
is p. Adding the means gives the parameter for the comparison Poisson law. Independence
enters when we multiply failure probabilities. The distinction matters for rare events
triggered by the same underlying cause.

Here is a test of the independence assumption. Toss two fair independent bits
and take their parity as a third bit. The four equally likely triples are 000,
011, 101 and 110. Each pair takes each possible pair of values once. Yet the
chance of three zeros is 1/4, twice the product of the three individual chances.
Pairwise independence is sufficient for the strong law in Chapter 1. Here we
will need mutual independence.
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
times g of that count satisfies E(N g(N)) = r E(g(N + 1)).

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
Example. Recover the mean of a Poisson count directly from its shift identity.

Proof. Choose g constantly one. The shifted series is the sum of the masses,
which converges to one by Chapter 2. Thus the right side equals r and the
left side is the mean. No division by the rate occurs, even at zero.
-/

theorem poisson_first_moment (r : ℝ≥0) :
    (∑' n : ℕ, (n : ℝ) * poissonPMFReal r n) = (r : ℝ) := by
  have h := poisson_size_bias r (fun _ => 1)
    (by simpa only [mul_one] using (poisson_normalized r).summable)
  simpa only [mul_one, (poisson_normalized r).tsum_eq] using h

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
the Poisson value is at least as large and differs by at most the sum of the pᵢ².

Hint. Compare a single failure factor 1 − p with exp(−p). Then insert one trial at a time.

Solution. The tangent line inequality gives 1 − p ≤ exp(−p). Applied at p it also gives
exp(−p) ≤ 1/(1 + p). Subtracting 1 − p gives p²/(1 + p) as an upper bound, hence at most
p². Lean uses the equivalent local estimate from the exponential remainder theorem. For the empty family both
products are one. On inserting a trial, split the new error into the local error times the old
exponential product plus the new failure factor times the old error. All factors multiplying
errors lie between zero and one. The new error is therefore nonnegative and increases by at
most p². Induct over the finite family.

For two independent trials of success probability 1/10, the failure product is
81/100. The Poisson mass at zero is exp(−1/5), about 0.81873. The excess is
about 0.00873, below the guaranteed bound 2/100. The sum of squares is useful
even when evaluating the exponential would be inconvenient.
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
Exercise. Let the events in a mutually independent family mark successes. For any
finite selection, express the probability of no successes as a product.

Hint. Ask which events the result of a single trial can distinguish.

Solution. The success count is zero exactly when every selected trial fails.
The σ-algebra generated by one success event contains its complement, the
failure event for that trial. Mutual independence
applies to these failure events, so the probability of their intersection is
the product of their probabilities. Each factor is one minus the success
probability. With no trials, the intersection is the whole sample space and
the empty product is one.
-/

theorem zero_success_probability {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ι → Set Ω)
    (hA : ∀ i, MeasurableSet (A i)) (hi : iIndepSet A μ) (s : Finset ι) :
    μ.real (⋂ i ∈ s, (A i)ᶜ) = ∏ i ∈ s, (1 - μ.real (A i)) := by
  have he : μ (⋂ i ∈ s, (A i)ᶜ) = ∏ i ∈ s, μ ((A i)ᶜ) := by
    apply (iIndepSet_iff A μ).mp hi s (f := fun i => (A i)ᶜ)
    intro i _
    exact (MeasurableSpace.measurableSet_generateFrom
      (Set.mem_singleton (A i))).compl
  rw [measureReal_def, he, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ => probReal_compl_eq_one_sub (hA i)

/-!
Theorem. For the same finite selection, put λ equal to the sum of its success
probabilities. Subtract the chance of no successes from the Poisson mass at
zero with mean λ. This difference lies between zero and the sum of the squared
success probabilities.

Proof. Substitute the product just proved. Each probability lies between zero and
one since each event is contained in the whole space. The product estimate now
applies, including when a trial succeeds with certainty.
-/

theorem independent_zero_count_error {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ι → Set Ω)
    (hA : ∀ i, MeasurableSet (A i)) (hi : iIndepSet A μ) (s : Finset ι) :
    0 ≤ Real.exp (-(∑ i ∈ s, μ.real (A i))) - μ.real (⋂ i ∈ s, (A i)ᶜ) ∧
      Real.exp (-(∑ i ∈ s, μ.real (A i))) - μ.real (⋂ i ∈ s, (A i)ᶜ) ≤
        ∑ i ∈ s, μ.real (A i) ^ 2 := by
  rw [zero_success_probability μ A hA hi s]
  apply zero_count_error s (fun i => μ.real (A i))
  intro i _
  refine ⟨measureReal_nonneg, ?_⟩
  simpa only [probReal_univ] using
    (measureReal_mono (μ := μ) (Set.subset_univ (A i)))

/-!
Return to the counter. Counts alone give no service times, so even an exact Poisson law
for arrivals cannot tell us the delay of the next customer. With a homogeneous Poisson
model the chance of no arrival during the next t units of time is exp(−rt), independently
of counts on earlier disjoint intervals. To predict waiting for service we must also
model the work brought by each arrival. Chapter 7 shows how the resulting net inputs
determine a workload path. The observation, the model and the prediction play different
roles in this answer.
-/

/-!
Scope. The bound concerns zero successes under mutual independence. The shift identity
assumes summability. A bound for every event would require another argument.
-/

end

/-!
[Check the declaration index](books/StochasticProcesses.pdf#page=55)

-/

end MathBooks.StochasticProcesses
