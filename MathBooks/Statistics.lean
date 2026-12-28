import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Probability.HasLaw
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option doc.verso.suggestions false

namespace MathBooks.Statistics

/-!
# Statistics with Lean 4

Year 1 · Semester 1 · 256 pages · [Open book](books/Statistics.pdf#page=1)

 * [Contents · 2](books/Statistics.pdf#page=2)
 * [How to study a statistical claim · 3](books/Statistics.pdf#page=3)
 * [Notation and the language of Lean · 4](books/Statistics.pdf#page=4)
 * [A guided proof · 5](books/Statistics.pdf#page=5)

What is the unit of observation? How did it enter the sample? What would have been different under another assignment? Return to these questions before choosing a formula. Try the linked practice problems before opening the worked solutions.

Scope. Each of the 282 numbered items has a statement, an English argument and a Lean declaration. The 142 exercises share the numbering of the print edition. A calculation with a supplied critical value checks the calculation. The distributional assumptions and the suitability of the study design require their own justification. Chapter 5 ends with the central limit theorem for the sample mean and its threshold probabilities. Section 7.4 derives the exact chi-square, Student and F laws for Gaussian samples.

[Proof index and build evidence](verification/Statistics/) · [Exercise directory](books/Statistics.pdf#page=245)
-/


/-!
## Before Chapter 1

[First reading route](books/Statistics.pdf#page=6)

### What does a proof certify?

A waiting-time record can settle a question about twelve completed jobs. It takes an argument about which jobs entered the record to extend that answer to next week. In this course each formal statement marks the precise claim that survives once its assumptions have been fixed.

### Choose a route through the data

Start with the guided proof or the laboratory waits in Section 1.1. The four laboratories after Chapter 17 follow denominators, sampling decisions, model predictions and resampling. For a first self-test, try Exercise 1.13 on rounding before starting the chapter review with Exercise 1.14.

### Three minutes for whom?

In Example 3.2 the individual changes are −4 and −2 minutes. Their mean is −3, yet neither possible assignment yields a contrast of −3. Keep that distinction in mind when reading estimates. For mathematical preparation, review limits before Section 5.2, derivatives of logarithms before Section 8.2 and matrix multiplication before Section 11.1.

### Before and after sampling

Before a test, X counts the passes and X/n is random. After 80 passes in 100 trials, its observed value is 0.80. The cumulative distribution function F(x) = P(X ≤ x) instead asks how often a count reaches at most x. In Lean, 2 − 5 equals 0 in Nat and −3 in Int. Choose a signed type for differences.

### An empty confidence set

Read pivotInterval in Theorem 6.1 with x = 4, s = 2 and z = −1. An absolute value cannot be at most −1. The endpoint test asks for 6 ≤ u ≤ 2, which also fails for every u. The equivalence survives because both conditions are false. A central confidence procedure uses a positive cutoff.
-/

namespace C01

open Finset

/-!
## 1. Distributions and measurement

[Read pages 7–19](books/Statistics.pdf#page=7) · [Practice](MathBooks/StatisticsPractice/?chapter=1)

 * [1.1 Reading a distribution from a graph · 8](books/Statistics.pdf#page=8)
 * [1.2 Center, spread and resistance · 11](books/Statistics.pdf#page=11)
 * [1.3 Density curves and the normal model · 15](books/Statistics.pdf#page=15)
 * [Chapter 1 exercises · 18](books/Statistics.pdf#page=18)

A laboratory promises to start a job within ten minutes. The manager reports a mean wait below eight minutes. A visitor remembers waiting twenty-six. Both reports can be accurate. To assess the promise, we need to know how waits vary and what fraction meet the deadline. The unit of observation matters too. A visitor who submits five jobs contributes five waiting times to a job-level study but only one visit to a visitor-level study.

This chapter follows twelve simulated jobs. We build a graph, choose competing numerical summaries and investigate what a smooth probability model would add. The observations stay fixed. The question we ask determines which features are worth preserving.
-/

/-!
### 1.1 · Reading a distribution from a graph

An individual is the unit described by one record. A variable records one characteristic of that unit. An instrument label such as 204 is categorical because averaging labels serves no purpose. Elapsed time in minutes is quantitative. Decide whether a wait ends at the first response or when work begins. Record unfinished waits explicitly. Dropping every unfinished job can erase the longest waits.

The distribution tells us which values occurred and how frequently. Here are the completed waits in ascending order, recorded in whole minutes.

$$`2,\ 3,\ 3,\ 4,\ 5,\ 5,\ 6,\ 7,\ 8,\ 9,\ 10,\ 26.`

A stem plot with tens as stems and units as leaves keeps all twelve values. Its first row reads $`0\mid 2334556789`. A bar chart for instrument labels uses separated bars. A histogram uses adjacent intervals along a quantitative axis. Assign each boundary to just one interval. With bins $`[0,5),[5,10),[10,15),[15,30)` the counts are $`4,6,1,1`. For a density histogram, the height for count $`c` in a bin of width $`w` is

$$`h=\frac{c}{nw}.`

The area measures the fraction of cases, and height has units of inverse minutes. Six jobs in five minutes and six in fifteen minutes would give different heights.

Read a plot for clusters, gaps, spread, symmetry and unusual values. Here the tail extends toward larger waits. Check the original log for the isolated 26 before deciding how to handle it. Sort by arrival time in a separate plot to detect trends. The sorted list alone cannot reveal whether the last shift slowed down.
-/

/-!
Theorem 1.1. Total area of a histogram

Let $`B` be a finite index set of bins with positive widths $`w_i`. Given counts $`c_i` with sum $`n>0`, show that the heights $`c_i/(nw_i)` give total area one. The identity also applies to real-valued frequency weights.

Proof. The area of bin $`i` is $`w_i c_i/(nw_i)=c_i/n`. Cancel the width before summing. The common factor $`1/n` then leaves the total count in the numerator. The positivity hypotheses justify both cancellations. Nonnegative counts are needed to interpret the result as a distribution, though the area identity alone needs only the given sum.
-/

theorem histogramArea {ι : Type} (B : Finset ι) (c w : ι → ℝ)
    (n : ℝ) (hn : 0 < n) (hw : ∀ i ∈ B, 0 < w i)
    (hc : ∑ i ∈ B, c i = n) :
    ∑ i ∈ B, w i * (c i / (n * w i)) = 1 := by
  calc
    _ = ∑ i ∈ B, c i * n⁻¹ := by
      refine sum_congr rfl ?_
      intro i hi
      have h := hw i hi
      field_simp
    _ = 1 := by rw [← sum_mul, hc, mul_inv_cancel₀ hn.ne']

/-!
Example 1.2. A deadline at a bin boundary

For the twelve jobs, calculate the fraction waiting strictly less than ten minutes and the fraction waiting at most ten minutes. Prove that the two empirical proportions differ by $`1/12`.

Solution. The first two bins account for $`4+6=10` jobs. The next bin contains exactly one job, which the raw list identifies as a ten-minute wait. Including it adds one success without changing the denominator. The inclusive fraction is $`11/12`, whereas the strict fraction is $`5/6`. The bin counts alone would not have located that eleventh job precisely.
-/

theorem deadline :
    ((4 + 6 : ℝ) / 12 = 5 / 6) ∧
    ((4 + 6 + 1 : ℝ) / 12 = 11 / 12) ∧
    ((11 : ℝ) / 12 - 5 / 6 = 1 / 12) := by
  norm_num

/-!
#### Separating a cycle from a trend

Suppose daily demand has the form $`y_t=m_t+s_t+e_t`, with a slowly moving baseline $`m_t`, a seven-day effect $`s_t` whose weekly sum is zero, and an irregular remainder $`e_t`. A seven-day moving average cancels the exact periodic component. It also blurs sudden changes, and adjacent averages share six observations. Smoothness of the resulting curve alone gives little evidence of a stable process.
-/

/-!
Reading note. Define the observation, unit and endpoint first. Use area to read a density histogram. Recover the original observations when a question cuts across a bin or depends on time order.
-/

/-!
Exercise 1.3. Combining unequal bins

Two adjacent bins have widths $`u,v>0` and heights $`a,b` with $`a\le b`. Show that their area-preserving merged height $`(ua+vb)/(u+v)` lies in $`[a,b]`.

Hint. Multiply each proposed bound by the total width and cancel the matching rectangle on both sides.

Solution. The merged rectangle has width $`u+v`. Multiplying the lower bound by this positive width leaves the requirement $`va\le vb`. The upper bound reduces to $`ua\le ub`. Both hold by multiplying the assumed order by a positive width. An unweighted average of the heights generally changes the area when the widths differ.
-/

theorem mergedHeight (u v a b : ℝ) (hu : 0 < u) (hv : 0 < v)
    (h : a ≤ b) :
    a ≤ (u*a + v*b) / (u+v) ∧ (u*a + v*b) / (u+v) ≤ b := by
  have hp := add_pos hu hv
  constructor
  · rw [le_div_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_left h hv.le]
  · rw [div_le_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_left h hu.le]

/-!
Exercise 1.4. A gap hidden by sorting

The time series $`(2,2,9,9)` and $`(2,9,2,9)` have the same histogram at every common set of bin boundaries. Compute the sum of absolute successive changes for each series.

Hint. Keep the original order and list the three jumps in each sequence before taking absolute values.

Solution. Each data set contains two copies of each value. The first path jumps only once, giving $`0+7+0=7`. The second path jumps at every step, giving $`7+7+7=21`. A process engineer trying to assess how often a machine switches states would lose the most important feature by retaining only frequencies.
-/

theorem temporalVariation :
    (|(2 : ℝ) - 2| + |9 - 2| + |9 - 9| = 7) ∧
    (|(9 : ℝ) - 2| + |2 - 9| + |9 - 2| = 21) := by
  norm_num


/-!
#### Two rectangles with the same area

One job lies in the five-minute bin starting at 10 and one in the fifteen-minute bin starting at 15. Their densities are 1/60 and 1/180 per minute. Multiplying each height by its width gives 1/12. At the other end of the plot, two jobs share a wait of 3 minutes and two share a wait of 5.

#### Read the queue from left to right

In bin order the widths are 5, 5, 5 and 15 minutes. The heights are 1/15, 1/10, 1/60 and 1/180 per minute. The last two stems each have a single leaf, 0 on stem 1 and 6 on stem 2. The denominator here is twelve completed jobs. A job still waiting after ten minutes already counts as a miss in a deadline study.

#### Recover the deadline from the log

Disjoint bins covering every job count each record exactly once. Nonnegative counts then give nonnegative areas summing to one. The first ten recorded waits fall below 10. The next is exactly 10 and the last is 26. Moving the boundary from “below” to “at most” therefore adds one job, the count used in the formal calculation.

#### What merging hides

Combining the two rightmost bins gives width 20 and area 2/12, hence height 1/120 per minute. The merged bar cannot locate the two waits. Sorting loses a different kind of information. The paths 2, 2, 9, 9 and 2, 9, 2, 9 each spend two observations at each level, yet one switches once and the other switches three times.
-/

/-!
### 1.2 · Center, spread and resistance

The mean $`\bar x=\sum_i x_i/n` balances signed deviations. It is the relevant center for forecasting a total from an average. The median is the central order statistic for odd $`n` and the average of the two central observations for even $`n`. We use medians of the lower and upper halves for $`Q_1,Q_3`, omitting the overall middle observation when $`n` is odd. Quantile conventions differ across software, especially in small samples.

The five-number summary gives the minimum, $`Q_1`, median, $`Q_3` and maximum. The interquartile range $`\mathrm{IQR}=Q_3-Q_1` measures the width of the central half. A modified boxplot extends whiskers to the most extreme observations inside the fences $`Q_1-1.5\,\mathrm{IQR}` and $`Q_3+1.5\,\mathrm{IQR}`. Plot points outside individually. A flag is a request to investigate.

The sample variance and standard deviation for $`n\ge2` are

$$`s^2=\frac{1}{n-1}\sum_{i=1}^{n}(x_i-\bar x)^2,\qquad s=\sqrt{s^2}.`

Once the mean is known, the first $`n-1` deviations determine the last. This constraint explains the loss of one degree of freedom. Under independent sampling from a common population with finite variance, the divisor $`n-1` makes $`s^2` unbiased for that variance. See [Theorem 7.30](books/Statistics.pdf#page=125). For a complete finite population described on its own terms, the mean squared deviation instead uses $`n`.

Use the median and IQR for a resistant description of skewed data. Pair the mean with the standard deviation for approximately symmetric data without extreme tails. For a change of units $`y_i=a+bx_i`, the mean becomes $`a+b\bar x` and the standard deviation becomes $`|b|s`. Translation disappears when we subtract the new mean.
-/

/-!
Lemma 1.5. Why deviations balance

For a nonempty finite set $`I` of records and real observations $`x_i`, prove that the sum of deviations from $`\bar x` is zero.

Proof. Distribute the sum across subtraction. The second sum contains one copy of the mean for each record, so it equals $`|I|\bar x=\sum_i x_i`. Their difference is zero. In Lean the set indexes records, allowing equal observed values to be counted multiple times. Its nonempty hypothesis makes the real-valued denominator positive.
-/

theorem balance {ι : Type} (I : Finset ι) (x : ι → ℝ)
    (h : I.Nonempty) :
    ∑ i ∈ I, (x i - (∑ j ∈ I, x j) / I.card) = 0 := by
  have hc : (0 : ℝ) < I.card := Nat.cast_pos.mpr (card_pos.mpr h)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul,
    mul_div_cancel₀ _ hc.ne', sub_self]

/-!
Theorem 1.6. The cost of choosing another center

Suppose $`m` balances the observations, so $`\sum_i(x_i-m)=0`. For any candidate center $`t`, show that its total squared loss is the loss at $`m` plus $`|I|(m-t)^2`.

Proof. Write each residual as $`(x_i-m)+(m-t)` and square. Summing the cross terms gives $`2(m-t)\sum_i(x_i-m)=0`. The final squared term is constant over the records. The resulting penalty is nonnegative, and for a nonempty sample it vanishes only at $`t=m`. Thus the preceding lemma identifies the mean as the unique least-squares center.
-/

theorem centerCost {ι : Type} (I : Finset ι) (x : ι → ℝ)
    (m t : ℝ) (h : ∑ i ∈ I, (x i - m) = 0) :
    ∑ i ∈ I, (x i - t)^2 =
      (∑ i ∈ I, (x i - m)^2) + I.card * (m-t)^2 := by
  calc
    _ = ∑ i ∈ I, ((x i - m)^2 +
        2*(m-t)*(x i - m) + (m-t)^2) := by
      refine sum_congr rfl ?_
      intro i _
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, h, mul_zero,
        add_zero, sum_const, nsmul_eq_mul]

/-!
Example 1.7. Checking the long wait

Use the middle pairs $`(3,4)`, $`(5,6)` and $`(8,9)` to calculate the quartiles and median of the twelve jobs. Find the upper fence and determine whether 26 exceeds it.

Solution. The lower six observations have middle values 3 and 4. The upper six have middle values 8 and 9. Hence $`Q_1=3.5` and $`Q_3=8.5`. The full sample has median $`5.5`. Add one and a half times the IQR of 5 to 8.5 to obtain 16. The wait of 26 is flagged. The upper whisker ends at 10.
-/

theorem queueFence :
    let q := (3 + 4 : ℝ) / 2
    let r := (8 + 9 : ℝ) / 2
    let u := r + 3/2*(r-q)
    q = 7/2 ∧ (5+6 : ℝ)/2 = 11/2 ∧ r = 17/2 ∧ u = 16 ∧ u < 26 := by
  norm_num

/-!
#### A fast formula with a numerical catch

Taking $`t=0` in the cost identity yields $`\sum_i(x_i-\bar x)^2=\sum_i x_i^2-n\bar x^2`. The right side saves work by hand. In floating-point arithmetic the subtraction may destroy precision when all observations have a large common offset. Centering first or using a stable streaming algorithm avoids subtracting two nearly equal large totals.
-/

/-!
Reading note. The mean minimizes squared error and responds to every observation. Rank-based summaries resist a few extreme replacements. Report the quantile convention, the units and the divisor used for spread.
-/

/-!
Exercise 1.8. A variance from summary totals

The job log has $`\sum x_i=88` and $`\sum x_i^2=1094`. Calculate the mean and sample variance from these totals.

Hint. Subtract twelve times the squared mean from the sum of squares before choosing the variance divisor.

Solution. Divide 88 by 12 to get $`22/3` minutes. The squared loss about the mean equals $`1094-12(22/3)^2=1346/3`. Eleven degrees of freedom give $`s^2=1346/33` square minutes. The standard deviation of about $`6.39` minutes is relatively large because the wait of 26 enters through a squared deviation.
-/

theorem queueVariance :
    (88 : ℝ)/12 = 22/3 ∧
    ((1094 : ℝ) - 12*(88/12)^2)/11 = 1346/33 := by
  norm_num

/-!
Exercise 1.9. Updating a running mean

A file of size $`n>0` has mean $`m`. A new record $`x` arrives. Prove that the updated mean is $`m+(x-m)/(n+1)`, and that it rises exactly when $`x>m`.

Hint. Write the old total as nm and subtract the old mean from the updated fraction.

Solution. The existing total is $`nm`. Write $`nm+x=(n+1)m+(x-m)`, then divide by the new count. The update has the sign of $`x-m` because $`n+1` is positive. This formula requires retaining only the count and mean. Rounding the mean after each arrival can nevertheless accumulate error.
-/

theorem updateMean (m x n : ℝ) (hn : 0 < n) :
    (n*m+x)/(n+1) = m + (x-m)/(n+1) ∧
    (m < (n*m+x)/(n+1) ↔ m < x) := by
  have hp : 0 < n+1 := by linarith
  constructor
  · field_simp
    ring
  · rw [lt_div_iff₀ hp]
    constructor <;> intro h <;> linarith


/-!
#### Two occurrences of the same wait

The two jobs lasting 3 minutes each contribute 3 − 22/3 to the sum of deviations. Indexing jobs preserves both contributions. For the complete list, divide squared loss by twelve to describe a uniformly chosen record. For a sample from a larger population, the pairwise argument in Section 7.1 explains how division by eleven removes bias under independent sampling with common mean and variance.

#### Uniqueness and the upper whisker

With at least one observation, every center t different from the mean m incurs an extra n(m − t)² > 0. Thus the mean uniquely minimizes squared loss. The boxplot answers a different question. Its upper fence is 16 minutes, as queueFence verifies. Scanning the original values shows that 10 is the largest one inside that fence, so the whisker ends there.

#### A thirteenth job

After a wait of 16 minutes, the total rises from 88 to 104 and the mean becomes 104/13 = 8. The update formula gives the same answer because the positive integer 12 is an admissible real weight. Rounding the old mean to 7.3 first would reconstruct a total of 87.6 and produce a new mean near 7.97.
-/

/-!
### 1.3 · Density curves and the normal model

A continuous density $`f` is nonnegative with total area one. Its cumulative distribution function is $`F(x)=\int_{-\infty}^x f(t)\,dt`. The probability of an interval from $`a` to $`b` is $`F(b)-F(a)`. An individual point has zero area, even where density is high. This differs from a table of rounded observations. A median divides area in half. The mean, when finite, is the balance point $`\int x f(x)\,dx`.

A normal model with location $`\mu` and standard deviation $`\sigma>0` has density

$$`f(x)=\frac{1}{\sigma\sqrt{2\pi}} \exp\!\left(-\frac{(x-\mu)^2}{2\sigma^2}\right).`

Standardize by $`z=(x-\mu)/\sigma` to use the standard normal cumulative function $`\Phi`. A left-tail table gives $`\Phi(z)`, an upper tail is $`1-\Phi(z)`, and the $`p` quantile is $`\mu+\sigma\Phi^{-1}(p)` for $`0<p<1`. Roughly $`68\%`, $`95\%` and $`99.7\%` of normal mass falls within one, two and three standard deviations of the mean. These rounded percentages are model calculations.

Check fit with a normal quantile plot. Place the ordered values $`x_{(i)}` on the vertical axis against $`\Phi^{-1}((i-1/2)/n)` on the horizontal axis. A roughly straight cloud is consistent with the model. A sharp upward bend on the right can indicate a long upper tail. In the queue example, a normal curve fitted to the sample mean and standard deviation would allocate appreciable mass to negative durations. A positive-support model may be more defensible.
-/

/-!
Theorem 1.10. Converting a threshold

For $`\sigma>0`, prove that $`(x-\mu)/\sigma\le z` if and only if $`x\le\mu+\sigma z`. Also verify that standardizing the latter cutoff returns $`z`.

Proof. Multiply the first inequality by the positive scale, preserving its direction. Move the location to the other side. For the inverse calculation, subtract $`\mu` from $`\mu+\sigma z` and divide the remaining product by $`\sigma`. These statements are purely algebraic. Their use with a normal table requires a separate distributional assumption.
-/

theorem convertThreshold (x μ σ z : ℝ) (h : 0 < σ) :
    ((x-μ)/σ ≤ z ↔ x ≤ μ + σ*z) ∧
    (μ + σ*z - μ)/σ = z := by
  constructor
  · rw [div_le_iff₀ h]
    constructor <;> intro ht <;> linarith
  · rw [div_eq_iff h.ne']
    ring

/-!
Example 1.11. An upper tail from a rounded table

Assume normally distributed calibration readings with mean 50 and standard deviation 4. Convert 56 to a standard score and compute the upper tail using the supplied table entry $`\Phi(1.50)\approx0.9332`.

Solution. The threshold is six units above the mean, so $`z=6/4=1.5`. Subtract the left-tail entry from one to obtain approximately $`0.0668`. Lean verifies the exact arithmetic on the rounded rational input. It does not evaluate the Gaussian integral. Equal masses at 46 and 54 give the same mean and standard deviation but zero probability above 56. The model matters.
-/

theorem calibrationTail :
    ((56 : ℝ)-50)/4 = 3/2 ∧ 1 - (9332 : ℝ)/10000 = 668/10000 := by
  norm_num

/-!
#### Estimating shape without a bell curve

A kernel density estimate places a small smooth density at each observation and averages them. For bandwidth $`h>0` and kernel $`K`, the estimate is $`\widehat f(x)=(nh)^{-1}\sum_i K((x-x_i)/h)`. Narrow kernels retain local detail and can exaggerate random bumps. Large bandwidths can hide distinct groups. A symmetric kernel placed at zero spreads mass outside the feasible range of a waiting time, so inspect boundaries explicitly.
-/

/-!
Reading note. Translate a threshold into standard units before looking up an area. Separate exact algebra, rounded numerical probabilities and the empirical judgment that the model is appropriate.
-/

/-!
Exercise 1.12. Locating the peak

Prove that the normal density divided by its value at $`\mu` is at most one, with equality precisely when $`x=\mu`. Use the ratio $`\exp(-((x-\mu)/\sigma)^2/2)` and $`\sigma>0`.

Hint. Compare the exponent with zero and identify when its squared term can vanish.

Solution. The square is nonnegative, so the exponent cannot be positive. The exponential function is increasing and equals one at zero. Equality forces the squared standard score to vanish. A nonzero scale then forces $`x-\mu=0`. Conversely the exponent at $`x=\mu` is zero, which gives the claimed equality.
-/

theorem normalPeak (x μ σ : ℝ) (h : 0 < σ) :
    Real.exp (-(((x-μ)/σ)^2)/2) ≤ 1 ∧
    (Real.exp (-(((x-μ)/σ)^2)/2) = 1 ↔ x = μ) := by
  constructor
  · rw [Real.exp_le_one_iff]
    linarith [sq_nonneg ((x-μ)/σ)]
  · rw [Real.exp_eq_one_iff]
    simp [div_eq_zero_iff, h.ne', sub_eq_zero]

/-!
Exercise 1.13. Two tails and rounding error

Assume a symmetric continuous model with left-tail value $`p` at a positive cutoff and $`1-p` at its negative. Suppose $`|p-0.975|\le0.0005`. Bound the discrepancy between the central probability and $`0.95`.

Hint. Subtract the lower cumulative probability from the upper one, then collect terms involving the rounding error.

Solution. Subtract the two cumulative probabilities to obtain $`2p-1`. Subtracting $`0.95` gives $`2(p-0.975)`. The absolute error is at most twice the tabulation error, hence at most $`0.001`. This bound concerns only rounding at the specified cutoff. It leaves uncertainty about the model itself untouched.
-/

theorem centralRounding (p : ℝ) (h : |p - 975/1000| ≤ 5/10000) :
    |(p - (1-p)) - 95/100| ≤ 1/1000 := by
  rw [abs_le] at h ⊢
  constructor <;> linarith


/-!
#### The left tail of a waiting-time model

For a uniform time on \[0, 10\], the rectangle of height 0.1 over \[2, 5\] has area 0.3. A curved density uses an integral to measure the same kind of area. A normal model fitted to the queue puts roughly Φ(−7.33/6.39), about 13%, below zero. This impossible region gives a reason to reconsider the model even before drawing a quantile plot.

#### Cancel the height at the peak

The normal density at its mean equals the common factor 1/(σ√(2π)), since the exponential there is one. Dividing by that height leaves the exponential in normalPeak. At a distance of 1.5 standard deviations the ratio is exp(−1.125), about 0.325. The area beyond the same upper cutoff is about 0.0668. A relative height and a tail area answer different questions.
-/

/-!
### Chapter review

Return to the choice of a summary. Squared deviations gave the mean a precise optimality property. Absolute deviations lead to a different center. The last exercise asks how much a sum of squares can tell us about the tails without fitting a probability density.
-/

/-!
Exercise 1.14. Why the middle observation works

Let $`a\le b\le c`. Show that replacing $`b` by any $`t` as the center of the three observations cannot reduce their total absolute deviation.

Hint. Bound the sum of the two outer distances using the triangle inequality before adding the middle distance.

Solution. At $`b`, the two outer distances add to $`c-a`, and the middle distance vanishes. At $`t`, the two outer distances alone sum to at least $`|c-a|` by the triangle inequality. Adding the nonnegative middle distance proves the comparison. The same pairing idea works for a longer ordered sample by pairing observations from opposite ends.
-/

theorem medianLoss (a b c t : ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
    |a-b| + |b-b| + |c-b| ≤ |a-t| + |b-t| + |c-t| := by
  have h := abs_sub_le a t c
  rw [abs_sub_comm t c, abs_of_nonpos (sub_nonpos.mpr (hab.trans hbc))]
    at h
  rw [abs_of_nonpos (sub_nonpos.mpr hab), sub_self, abs_zero,
    abs_of_nonneg (sub_nonneg.mpr hbc)]
  linarith [abs_nonneg (b-t)]

/-!
Exercise 1.15. A distribution-free tail bound

Let $`I` be a finite set of observations. Given $`d>0`, show that the number with $`|x_i-m|\ge d`, multiplied by $`d^2`, cannot exceed $`\sum_{i\in I}(x_i-m)^2`.

Hint. Restrict the sum to records beyond the threshold and bound each retained squared deviation from below.

Solution. Restrict the squared loss to records meeting the threshold. On each such record the loss is at least $`d^2`. Adding back the nonnegative losses from the omitted records only increases the sum. Thus the count is bounded by the total squared loss divided by $`d^2`. With $`m=\bar x` the numerator becomes $`(n-1)s^2` for a sample of size at least two.
-/

theorem tailBound {ι : Type} (I : Finset ι) (x : ι → ℝ)
    (m d : ℝ) (hd : 0 < d) :
    ((I.filter (fun i => d ≤ |x i-m|)).card : ℝ) * d^2 ≤
      ∑ i ∈ I, (x i-m)^2 := by
  let J := I.filter (fun i => d ≤ |x i-m|)
  calc
    _ = ∑ _i ∈ J, d^2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ J, (x i-m)^2 := by
      refine sum_le_sum ?_
      intro i hi
      rw [sq_le_sq, abs_of_pos hd]
      exact (mem_filter.mp hi).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ I)
      (by intros; exact sq_nonneg _)


/-!
#### The full set of medians

The tabulated range 0.9745 to 0.9755 gives central probabilities from 0.949 to 0.951. Either endpoint attains the stated error bound. For the absolute-loss problem, pair the smallest observation with the largest, then work inward. Each pair pays its minimum whenever the center lies between its endpoints. With an even sample these intervals intersect in the closed interval between the two middle observations.

#### Count first, then divide

For the queue, set m = 22/3 and d = 15 minutes. The squared loss is 1346/3, so at most 1346/675 < 2 observations can lie at least 15 minutes from the mean. The count is an integer and the wait of 26 minutes qualifies. Exactly one job does. Exercise 4.16 replaces equal record weights with probability weights.
-/

end C01

namespace C02

open Finset

/-!
## 2. Relationships between variables

[Read pages 20–40](books/Statistics.pdf#page=20) · [Practice](MathBooks/StatisticsPractice/?chapter=2)

 * [2.1 Scatterplots and local patterns · 21](books/Statistics.pdf#page=21)
 * [2.2 Correlation and its limits · 24](books/Statistics.pdf#page=24)
 * [2.3 Least squares and prediction · 27](books/Statistics.pdf#page=27)
 * [2.4 When a line misleads · 30](books/Statistics.pdf#page=30)
 * [2.5 Two-way tables and reversals · 33](books/Statistics.pdf#page=33)
 * [2.6 From association to a causal question · 36](books/Statistics.pdf#page=36)
 * [Chapter 2 exercises · 38](books/Statistics.pdf#page=38)

A team benchmarking a program records both the size of each batch and the seconds needed to process it. A plot of run times alone cannot tell the team how long the next batch will take. The pairing of sizes and times carries the information they need. The same issue arises when departments compare completion rates and discover that they receive quite different mixes of work.

We first look for patterns, then ask what a straight line explains and what it leaves behind. In the last two sections we study how rates change when groups are combined and why a comparison of observed groups may miss the effect of an intervention.
-/

/-!
### 2.1 · Scatterplots and local patterns

A scatterplot places one point $`(x_i,y_i)` for each record with both measurements present. Place the explanatory variable on the horizontal axis and the response on the vertical axis when a prediction question gives them distinct roles. Here are five simulated runs. Batch size $`x` is in hundreds of records, and time $`y` is in seconds.

$$`\begin{array}{c|rrrrr} x&1&2&3&4&5\\ y&4&5&9&8&14 \end{array}`

Keep pairs intact. Sorting the two columns independently would pair 8 with 3 and 9 with 4, erasing a real downward step. Label units, make repeated coordinates visible with counts or transparency, and distinguish unobserved values from genuine zeros.

Read direction, form and strength separately. A rising pattern can be curved. A straight trend can have widely different scatter at different sizes. These five times generally rise, yet size 4 ran faster than size 3. Five observations give little information about the variability at any single size. Randomizing the order of the next runs and repeating each size would help distinguish a size effect from a warm-up trend.

A categorical variable such as machine type can be shown by different plotting symbols. When the explanatory variable itself is categorical, use grouped dotplots or parallel boxplots. Placing categories at arbitrary numerical positions and fitting a slope can make the answer depend on the coding.

For a first smooth description, average responses over successive neighborhoods in sorted $`x`. A three-point mean places equal weight on the point and its immediate neighbors. With unequally spaced sizes even a straight line can shift under this choice of weights.
-/

/-!
Theorem 2.1. A smoother that preserves lines

Let $`y=a+bx`. Show that the mean response at $`u,v,w` differs from the response at $`v` by $`b(u+w-2v)/3`. Deduce the exact behavior when the three inputs are equally spaced.

Proof. The three intercepts average to $`a`. The slope multiplies the difference between the average input and $`v`, which simplifies to $`(u+w-2v)/3`. Equal spacing means $`u+w=2v`, so this difference vanishes. The calculation explains how nonuniform spacing can create apparent movement even in perfectly linear data.
-/

theorem localLine (a b u v w : ℝ) :
    let m := ((a+b*u)+(a+b*v)+(a+b*w))/3
    m - (a+b*v) = b*(u+w-2*v)/3 ∧
    (u+w = 2*v → m = a+b*v) := by
  dsimp
  constructor
  · ring
  · intro h
    linarith [congrArg (fun t : ℝ => b*t) h]

/-!
Example 2.2. Looking behind the upward trend

Find the three interior three-run averages for the benchmark and the observed change from size 3 to size 4.

Solution. At size 2 use the first three times to obtain $`18/3=6`. At size 3 the mean is $`22/3`. At size 4 it is $`31/3`. All three averages rise, but the raw change from size 3 to 4 is $`8-9=-1` second. A smooth curve can conceal a local reversal.
-/

theorem interiorMeans :
    (4+5+9 : ℝ)/3 = 6 ∧ (5+9+8 : ℝ)/3 = 22/3 ∧
    (9+8+14 : ℝ)/3 = 31/3 ∧ (8-9 : ℝ) = -1 := by
  norm_num

/-!
#### Local fitting at an endpoint

At the smallest batch size there is no observation to the left. A symmetric moving average is unavailable there. One remedy fits a line to nearby observations with more weight on those closer to the target. Another reports only the interior smooth. Check whether an apparent turn remains visible when the neighborhood width changes.
-/

/-!
Reading note. Keep paired measurements together. Describe direction, form, strength and unusual observations before summarizing a relationship numerically. A smoothed pattern depends on both the weights and the spacing of the inputs.
-/

/-!
Exercise 2.3. A diagnostic for curvature

For the curve $`f(x)=x^2`, prove that the three-point average at $`x-h,x,x+h` exceeds $`f(x)` by $`2h^2/3` whenever $`h\ne0`.

Hint. Expand the two outer squares together and track which terms change sign when h changes sign.

Solution. Expanding the outer squares gives opposite linear terms $`-2xh` and $`2xh`. The two terms in $`h^2` have the same sign and survive averaging. The positive excess doubles twice when the spacing doubles. Thus a wider neighborhood can increase systematic distortion even while reducing short-scale noise.
-/

theorem curvedSmooth (x h : ℝ) (hh : h ≠ 0) :
    let d := ((x-h)^2 + x^2 + (x+h)^2)/3 - x^2
    d = 2*h^2/3 ∧ 0 < d := by
  dsimp
  have he : ((x-h)^2 + x^2 + (x+h)^2)/3 - x^2 = 2*h^2/3 := by
    ring
  rw [he]
  exact ⟨rfl, by positivity⟩

/-!
Exercise 2.4. The cost of breaking pairs

Two records have $`x_1<x_2` and $`y_1<y_2`. Prove that the sum of cross-products for the original pairs is strictly larger than it is after exchanging their two responses.

Hint. Subtract the exchanged cross-products from the original sum and factor by the difference in inputs.

Solution. Subtract the sum for the exchanged pairing from the original sum. The result factors as $`(x_2-x_1)(y_2-y_1)`. Both factors are positive. Neither marginal list changes, yet the cross-product changes strictly. The next section uses this quantity after centering to measure linear association.
-/

theorem exchange (x₁ x₂ y₁ y₂ : ℝ) (hx : x₁ < x₂) (hy : y₁ < y₂) :
    x₁*y₂ + x₂*y₁ < x₁*y₁ + x₂*y₂ := by
  linarith [mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy)]


/-!
#### Read a residual in seconds

At 400 records the line predicts 1.1 + 2.3 × 4 = 10.3 seconds. Start at that height and move down to the observed 8 seconds. The signed movement is 8 − 10.3 = −2.3 seconds. A new run at the same size can give a different residual, even if the fitted line stays fixed.

#### A straight line shifted by smoothing

On the line y = x, take the three adjacent sampled inputs 1, 2 and 6. Their average response is 3, one unit above the response at the middle input. The right gap is four times the left gap. Replacing 6 by 3 equalizes the gaps and puts the average back at 2.

#### Two ways to see smoothing error

The three interior means 6, 22/3 and 31/3 rise even though the raw time falls from 9 to 8. The endpoints have no two-sided neighborhood. For the curve y = x² the excess at spacing 1 is 2/3. At spacing 2 it is 8/3, so doubling the spacing quadruples this distortion.
-/

/-!
### 2.2 · Correlation and its limits

Center each measurement within its own column. Write $`u_i=x_i-\bar x` and $`v_i=y_i-\bar y`, then define

$$`S_{xx}=\sum_i u_i^2,\qquad S_{yy}=\sum_i v_i^2,\qquad S_{xy}=\sum_i u_i v_i.`

The sample covariance is $`S_{xy}/(n-1)` for $`n>1`. Pairs above both means or below both means contribute positively to $`S_{xy}`. Pairs on opposite sides contribute negatively. The units of covariance here are hundreds of records times seconds, which complicates comparisons across measurement scales.

Pearson's correlation removes those units. When both columns have positive spread,

$$`r=\frac{S_{xy}}{\sqrt{S_{xx}S_{yy}}}.`

It is also the sample covariance divided by the product of the sample standard deviations. The factors $`n-1` cancel. Centering removes any translation. Positive rescaling of either column leaves $`r` unchanged. Reversing the direction of exactly one measurement reverses its sign. A constant column makes the statistical definition undefined, even in software where division by zero returns a value.

Think of the centered columns as vectors. Their normalized dot product is the cosine of the angle between them, so the extreme values describe columns pointing in the same or opposite directions. A correlation near zero means little net linear alignment. It can coexist with a deterministic nonlinear relation. Inspect the scatterplot for curvature and isolated points before interpreting a coefficient.
-/

/-!
Theorem 2.5. The correlation bound

For real vectors $`u,v` indexed by a finite set and with strictly positive sums of squares, show that the absolute value of their normalized cross-product is at most one.

Proof. Cauchy--Schwarz gives $`(\sum_i u_i v_i)^2\le(\sum_i u_i^2)(\sum_i v_i^2)`. One derivation expands the nonnegative sum $`\sum_i(v_i-tu_i)^2` at $`t=(\sum_i u_i v_i)/\sum_i u_i^2`. The positive square root of the product bounds the absolute numerator. Divide by that root. The formal proof uses Mathlib's finite Cauchy--Schwarz inequality.
-/

theorem correlationBound {ι : Type} (I : Finset ι) (u v : ι → ℝ)
    (hu : 0 < ∑ i ∈ I, (u i)^2) (hv : 0 < ∑ i ∈ I, (v i)^2) :
    |(∑ i ∈ I, u i * v i) /
      Real.sqrt ((∑ i ∈ I, (u i)^2) * ∑ i ∈ I, (v i)^2)| ≤ 1 := by
  have hp := mul_pos hu hv
  have hs := Real.sqrt_pos_of_pos hp
  rw [abs_div, abs_of_pos hs, div_le_iff₀ hs, one_mul]
  rw [← sq_le_sq₀ (abs_nonneg _) hs.le, sq_abs, Real.sq_sqrt hp.le]
  exact sum_mul_sq_le_sq_mul_sq I u v

/-!
Example 2.6. Five paired runs

The centered benchmark columns are $`(-2,-1,0,1,2)` and $`(-4,-3,1,0,6)`. Calculate the three sums and the squared correlation.

Solution. The first squared length is $`4+1+0+1+4=10`, the second is $`16+9+1+0+36=62`, and the cross-product is $`8+3+0+0+12=23`. The positive correlation is $`23/\sqrt{620}\approx0.924`. Squaring gives $`529/620`. No rounding is necessary for the squared value.
-/

theorem pairedRuns :
    let a := (-2 : ℝ)^2 + (-1)^2 + 0^2 + 1^2 + 2^2
    let b := (-4 : ℝ)^2 + (-3)^2 + 1^2 + 0^2 + 6^2
    let c := (-2 : ℝ)*(-4) + (-1)*(-3) + 0*1 + 1*0 + 2*6
    a = 10 ∧ b = 62 ∧ c = 23 ∧ (c/Real.sqrt (a*b))^2 = 529/620 := by
  dsimp
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-!
#### How to read a rank correlation

Replace each column by its ranks, using average ranks for tied observations, and calculate Pearson correlation on the transformed columns. The result is Spearman correlation. Strictly increasing transformations preserve the ordering. This statistic can reveal a curved monotone trend, but a symmetric U-shape can escape both rank and linear correlation.
-/

/-!
Reading note. Correlation normalizes a centered cross-product. Its magnitude is bounded by one, and its sign depends on the directions of the measurement scales. Always check that both spreads are positive.
-/

/-!
Exercise 2.7. A perfect rule with zero correlation

Take $`x=(-1,0,1)` and $`y=x^2` componentwise. Compute the centered cross-product and verify that the two sums of squares are positive.

Hint. Center the response column first, then compare the contributions from the two outer observations.

Solution. The means are 0 and $`2/3`. Centering gives $`v=(1/3,-2/3,1/3)`. Multiplying by the centered inputs gives cancelling outer terms and a zero middle term. The sums of squares are 2 and $`2/3`, so the denominator is positive and the correlation is zero even though every response is determined by the input.
-/

theorem nonlinearZero :
    let a := (-1 : ℝ)^2 + 0^2 + 1^2
    let b := (1-2/3 : ℝ)^2 + (0-2/3)^2 + (1-2/3)^2
    let c := (-1 : ℝ)*(1-2/3) + 0*(0-2/3) + 1*(1-2/3)
    c = 0 ∧ 0 < a ∧ 0 < b ∧ c / Real.sqrt (a*b) = 0 := by
  norm_num

/-!
Exercise 2.8. Changing a measurement scale

Let $`A,B>0` denote squared lengths and $`C` the cross-product. A positive scale factor $`k` applied to the first centered column replaces $`A,C` by $`k^2A,kC`. Prove that the correlation is unchanged.

Hint. Pull the square of the positive scale factor out of the denominator’s square root.

Solution. The new denominator is $`\sqrt{k^2AB}=k\sqrt{AB}` because $`k` is positive. Its factor $`k` cancels the one in the numerator. In contrast, the covariance retains the factor. For example, changing time from seconds to milliseconds multiplies covariance by one thousand without changing correlation.
-/

theorem positiveScale (A B C k : ℝ) (ha : 0 < A) (hb : 0 < B)
    (hk : 0 < k) :
    k*C / Real.sqrt (k^2*A*B) = C / Real.sqrt (A*B) := by
  have hs := Real.sqrt_pos_of_pos (mul_pos ha hb)
  rw [mul_assoc, Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk.le]
  field_simp


/-!
#### Why exchanging responses matters

Expanding the centered products gives Sxy = Σ(xy) − n times the product of the two column means. Exchanging two responses leaves both means fixed, so the change in Sxy equals the change in the raw cross-product sum. The benchmark gives Sxy = 23. Its sample covariance divides by 5 − 1 and equals 23/4.

#### When correlation reaches its bounds

Put t = Sxy/Sxx. The sum of the squared components of v − tu is Syy − Sxy²/Sxx, so Sxy² ≤ Sxx Syy. Equality forces every square to vanish. With positive spread in both columns, this means v = tu with a nonzero t. Its sign determines whether the correlation is 1 or −1.

#### A change of direction

For x equal to −1, 0 and 1, the responses 1, 0 and 1 give a U with zero centered cross-product. Changing all three responses to 1 instead makes the correlation undefined. When both spreads are positive, multiplying one column by k < 0 multiplies its standard deviation by the absolute value of k. The resulting correlation changes sign.
-/

/-!
### 2.3 · Least squares and prediction

Predict time from batch size with a line $`\widehat y=a+bx`. The residual $`e_i=y_i-\widehat y_i` is a signed vertical difference. Ordinary least squares chooses $`a,b` to minimize $`\mathrm{SSE}=\sum_i e_i^2`. Exchanging the axes would minimize errors in a different variable.

For fixed $`b`, use the mean of $`y_i-bx_i` as the best constant $`a`. This is precisely the squared-loss result of Chapter 1. Hence $`a=\bar y-b\bar x` and the fitted line passes through $`(\bar x,\bar y)`. Substituting leaves a one-variable problem with the centered columns $`u,v`.

$$`L(b)=\sum_i(v_i-bu_i)^2=S_{yy}-2bS_{xy}+b^2S_{xx}.`

For $`S_{xx}>0`, completing the square gives the unique minimizing slope $`\widehat b=S_{xy}/S_{xx}`. With positive response spread it also equals $`r s_y/s_x`. Its units are response units per input unit. The intercept predicts time at size zero, which lies outside the observed range and may lack an operational meaning.

If $`S_{yy}>0`, compare the fitted residual loss with the loss from predicting every time by the mean.

$$`R^2=1-\frac{\mathrm{SSE}}{S_{yy}}.`

For this one-predictor model with an intercept, $`R^2=r^2`. The reduction is measured on the data used to choose the line. To assess prediction for future runs, reserve untouched cases and compare errors there. A large training $`R^2` alone gives no guarantee under a new workload.
-/

/-!
Lemma 2.9. Expanding the residual sum

Prove the displayed expression for $`L(b)` for any finite real vectors $`u,v` and any slope $`b`.

Proof. Expand each square as $`v_i^2-2b u_i v_i+b^2u_i^2`. Sum each part separately and move the constant factors $`2b` and $`b^2` outside their respective sums. The algebra holds for arbitrary vectors. Centering is what connects this expression to a regression with a fitted intercept.
-/

theorem residualExpansion {ι : Type} (I : Finset ι) (u v : ι → ℝ)
    (b : ℝ) :
    ∑ i ∈ I, (v i - b*u i)^2 =
      (∑ i ∈ I, (v i)^2) - 2*b*(∑ i ∈ I, u i * v i) +
      b^2 * ∑ i ∈ I, (u i)^2 := by
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro i _
  ring

/-!
Theorem 2.10. The exact loss for a wrong slope

Write $`A=S_{xx}>0`, $`B=S_{yy}` and $`C=S_{xy}`. Show that the excess of $`B-2bC+b^2A` above $`B-C^2/A` is $`A(b-C/A)^2`. Prove this excess is strictly positive whenever $`b\ne C/A`.

Proof. Expand the proposed squared penalty. The cross term is $`-2bC` and the constant term is $`C^2/A`. This recovers the difference of the two losses. The factor $`A` is positive, and a nonzero deviation has positive square. Thus no other slope can achieve the minimum. The penalty grows quadratically with slope error.
-/

theorem slopePenalty (A B C b : ℝ) (ha : 0 < A) :
    let gap := B - 2*b*C + b^2*A - (B-C^2/A)
    gap = A*(b-C/A)^2 ∧ (b ≠ C/A → 0 < gap) := by
  have e : B - 2*b*C + b^2*A - (B-C^2/A) = A*(b-C/A)^2 := by
    field_simp
    ring
  exact ⟨e, fun h => e.symm ▸ mul_pos ha (sq_pos_of_ne_zero
    (sub_ne_zero.mpr h))⟩

/-!
Example 2.11. A fitted time and a residual

Fit the benchmark line using $`\bar x=3,\bar y=8,S_{xy}=23,S_{xx}=10`. Predict the time at size 4 and compute its residual given the observed time of 8 seconds.

Solution. The slope $`23/10` is 2.3 seconds per additional hundred records. The intercept is $`8-2.3(3)=1.1` seconds. The line gives $`1.1+2.3(4)=10.3` seconds, so the residual is $`8-10.3=-2.3` seconds. The negative sign means the run finished sooner than predicted.
-/

theorem fittedTime :
    let b := (23 : ℝ)/10
    let a := 8-b*3
    a = 11/10 ∧ a+b*4 = 103/10 ∧ 8-(a+b*4) = -23/10 := by
  norm_num

/-!
#### Changing the response variable

If variability grows with the fitted level and times are positive, a model for $`\log y` may fit better. In the line $`\widehat{\log y}=a+bx`, a one-unit input increase multiplies the back-transformed fitted value by $`\exp(b)`. Exponentiating a fitted mean of log times generally does not reproduce the arithmetic mean of times. Choose the prediction target before comparing errors across scales.
-/

/-!
Reading note. The best intercept centers the residuals. The best slope is a cross-product divided by input variation. Interpret its units and distinguish the training loss from prediction performance.
-/

/-!
Exercise 2.12. Explaining a fraction of variation

Assume $`A,B>0`. Prove that the fractional loss reduction from $`B` to $`B-C^2/A` is the squared correlation $`(C/\sqrt{AB})^2`.

Hint. Divide the absolute loss reduction by B before squaring the expression for correlation.

Solution. The absolute reduction is $`C^2/A`. Divide by $`B` to get $`C^2/(AB)`. Since $`AB` is positive, the square of its square root is $`AB`. The resulting fraction is the square of the normalized cross-product. For the benchmark it is $`529/620`, about $`85.3\%` of the total squared variation.
-/

theorem explainedShare (A B C : ℝ) (ha : 0 < A) (hb : 0 < B) :
    1 - (B-C^2/A)/B = (C / Real.sqrt (A*B))^2 := by
  rw [div_pow, Real.sq_sqrt (mul_pos ha hb).le]
  field_simp
  ring

/-!
Exercise 2.13. Reversing the axes

For $`A,B>0` and $`C^2<AB`, show that the product of the two slopes $`C/A` and $`C/B` is strictly less than one.

Hint. Put the product over one denominator and check its sign before comparing with one.

Solution. The product simplifies to $`C^2/(AB)`. The denominator is positive, so comparing with one is equivalent to the supplied strict inequality. Thus exchanging predictor and response does not give the inverse fitted line in this case. The two regressions minimize different sums of squared errors.
-/

theorem reversedFit (A B C : ℝ) (ha : 0 < A) (hb : 0 < B)
    (h : C^2 < A*B) : (C/A)*(C/B) < 1 := by
  rw [div_mul_div_comm, div_lt_iff₀ (mul_pos ha hb), one_mul, ← pow_two]
  exact h


/-!
#### Complete the square in the slope

For Sxx > 0, the loss equals Syy − Sxy²/Sxx + Sxx(b − Sxy/Sxx)². Only the last term changes with b, and it vanishes at exactly one slope. Theorem 1.6 already fixed the best intercept for each slope. If Syy is also positive, dividing the reduction Sxy²/Sxx by Syy recovers the squared correlation of Exercise 2.12.

#### How much does a round slope cost?

Suppose the team rounds the fitted slope to 2 seconds per hundred records and refits the intercept to keep the line through (3, 8). Its new intercept is 2. The total squared loss rises by 10(2 − 2.3)² = 0.9 square seconds. At size 4 the prediction falls to 10 seconds, so the residual there actually shrinks in magnitude.

#### Two regressions through one point

Time on size has slope 23/10. Size on time has slope 23/62. Their product is 529/620, below one, so solving the first fitted equation for size would give a different prediction from fitting the second regression. Theorem 2.5 supplies the bound C² ≤ AB that makes the algebraic fraction C²/(AB) a genuine share of variation.
-/

/-!
### 2.4 · When a line misleads

Make a second graph after fitting a line. Plot residuals against fitted values, then against run order and any important group labels. Look for an arc, a funnel, a run of signs or separate bands. An arc suggests a missing nonlinear term. A funnel suggests that a common error scale may be inadequate. A time pattern can arise from changing conditions. Residuals from a least-squares line with intercept sum to zero. A zero mean therefore supplies little evidence that the model is adequate.

An outlier in the response direction has an unusual vertical discrepancy. A high-leverage case has an unusual predictor position. In simple regression with an intercept, its leverage is $`h_i=1/n+(x_i-\bar x)^2/S_{xx}`. Influence measures what changes when a case is omitted. A point far from the other inputs can pull the fitted line toward itself, leaving a surprisingly small residual. Compare fits with and without such a case and document the reason for any exclusion.

For a new point at offsets $`d=x_*-\bar x` and $`q=y_*-\bar y`, updating both means gives

$$`S'_{xx}=S_{xx}+w d^2,\qquad S'_{xy}=S_{xy}+w d q,\qquad w=\frac{n}{n+1}.`

Indeed each old centered input shifts by $`-d/(n+1)` and the new centered input is $`nd/(n+1)`. The analogous response shifts and the zero sums of the old deviations give the cross-product formula.

Beware of selection. Restricting observations to a narrow input range can greatly reduce a correlation. Conversely, averaging responses within groups can hide substantial person-to-person variation. A lurking variable can affect both axes. Ask how the cases reached the graph.
-/

/-!
Theorem 2.14. A slope update in terms of prediction error

Given $`A=S_{xx}>0`, old slope $`b` and weight $`w>0`, show that the updated slope $`(Ab+wdq)/(A+wd^2)` differs from $`b` by $`wd(q-bd)/(A+wd^2)`.

Proof. The updated denominator is positive. Write $`b` over that denominator, then cancel $`Ab` and factor $`wd` from the remaining terms. The quantity $`q-bd` is the prediction error under the original fit. Either a zero prediction error or a predictor exactly at the old mean leaves the slope unchanged.
-/

theorem slopeUpdate (A b d q w : ℝ) (ha : 0 < A) (hw : 0 < w) :
    (A*b + w*d*q)/(A + w*d^2) - b =
      w*d*(q-b*d)/(A + w*d^2) := by
  have hp : 0 < A + w*d^2 := by positivity
  field_simp
  ring

/-!
Example 2.15. A sixth run changes the slope

Add the point $`(10,6)` to the five benchmark runs. Use $`d=7`, $`q=-2`, $`w=5/6` and the earlier centered sums to find the updated slope and compare it with $`23/10`.

Solution. The new input sum of squares is $`10+(5/6)49=305/6`. The cross-product becomes $`23+(5/6)7(-2)=34/3`. Their ratio is $`68/305`, less than one tenth of the old slope. A new computing regime or a recording error could both explain the discrepancy. The calculation does not decide which explanation is right.
-/

theorem sixthRun :
    let b := ((23 : ℝ)+(5/6)*7*(-2))/(10+(5/6)*7^2)
    b = 68/305 ∧ b < (23/10)/10 := by
  norm_num

/-!
#### Searching many relationships

A team that inspects hundreds of plots can easily find one that looks unusually regular. Record how many comparisons were tried, identify exploratory findings, and test the selected pattern on fresh observations. Reusing the same observations to choose a model and to certify its predictions tends to make the predictions look too good.
-/

/-!
Reading note. Check residual structure and predictor range. Distinguish leverage from influence and measure sensitivity to data selection. A well-fitted line can still mislead outside the conditions that produced it.
-/

/-!
Exercise 2.16. A forced residual property

Let $`\sum_i u_i=\sum_i v_i=0`. Show that $`\sum_i(v_i-bu_i)=0` for every slope $`b`. What does this tell us about the diagnostic value of a zero residual sum?

Hint. Split the sum into two centered totals and try a deliberately poor slope.

Solution. Pull the scalar $`b` outside the sum to get $`0-b\cdot0=0`. Even a deliberately poor slope has this property when the line passes through the pair of sample means. A residual plot asks the stronger empirical question of whether departures show structure across input values.
-/

theorem zeroSum {ι : Type} (I : Finset ι) (u v : ι → ℝ)
    (hu : ∑ i ∈ I, u i = 0) (hv : ∑ i ∈ I, v i = 0) (b : ℝ) :
    ∑ i ∈ I, (v i - b*u i) = 0 := by
  rw [sum_sub_distrib, ← mul_sum, hu, hv, mul_zero, sub_zero]

/-!
Exercise 2.17. The restricted range effect

In a signal-plus-noise model with unit slope, input variance $`V` and uncorrelated noise of variance $`D>0`, squared correlation equals $`V/(V+D)`. For $`0<U<V`, prove the ratio falls if the input variance changes from $`V` to $`U` with noise held fixed.

Hint. Cross-multiply using the positive denominators and cancel the common product of the two input variances.

Solution. The covariance of input and response equals the input variance, while the response variance is $`V+D`. This gives the stated model formula. Cross-multiplying the two ratios cancels $`UV`, leaving $`UD<VD`. The conclusion depends on the noise variance and lack of correlation being preserved under the restriction.
-/

theorem rangeEffect (U V D : ℝ) (hu : 0 < U) (hv : U < V)
    (hd : 0 < D) : U/(U+D) < V/(V+D) := by
  rw [div_lt_div_iff₀ (add_pos hu hd) (add_pos (hu.trans hv) hd)]
  linarith [mul_lt_mul_of_pos_right hv hd]


/-!
#### The cost of a new predictor position

At size 5 the leverage is 1/5 + 4/10 = 0.6. For a new point at offsets d and q, shifting all old coordinates adds ndq/(n + 1)² to the cross-product because both old centered sums vanish. The new point adds n²dq/(n + 1)². Together these terms give ndq/(n + 1), including its sign.

#### A point beyond the observed range

The old line predicts 24.1 seconds at size 10, placing the new observation 18.1 seconds below the prediction. The refitted slope falls to about 0.223 seconds per hundred records. For comparison, a horizontal line through the original mean gives residuals −4, −3, 1, 0 and 6. Their sum is zero despite the obvious trend.
-/

/-!
### 2.5 · Two-way tables and reversals

A two-way table counts observations by two categorical variables. Its cells must refer to the same units, each counted once for a conventional frequency table. Consider two automated systems asked to finish batches by a deadline. The simulated table records successes over total attempts, separating easy jobs from hard ones.

$$`\begin{array}{c|cc|c} &\text{Easy}&\text{Hard}&\text{All}\\ \hline A&9/10&18/90&27/100\\ B&72/90&1/10&73/100\\ \hline \text{All}&81/100&19/100&100/200 \end{array}`

To form a conventional table of system by success, subtract successes from totals for the failure column. The joint proportion using A and succeeding is $`27/200`. The marginal proportion using A is $`100/200`. The conditional success proportion among A jobs is the ratio $`(27/200)/(100/200)=27/100`. Keep the denominator visible when presenting percentages. Different denominators answer different questions.

Within each difficulty class A has the higher success rate. Yet B has the higher overall rate. This reversal, called Simpson's paradox, occurs because the two systems face different task mixes. A receives mostly hard work and B mostly easy work. The crude rates describe actual historical performance. To compare systems for a common future workload, standardize both to the same mix. Neither calculation on its own establishes a causal effect.

A useful graphic is a pair of segmented bars of equal length for each difficulty class, split into success and failure. Print group sizes beside them. A bar representing ten observations can have the same length as one representing ninety, but the smaller group's fraction changes much more after one outcome changes.
-/

/-!
Theorem 2.18. A common mix preserves ordering

Let $`a_1>b_1` and $`a_2>b_2` be two stratum-specific comparisons. Prove that for every common weight $`0\le w\le1`, the weighted success rate for A exceeds the corresponding rate for B.

Proof. Subtract B's rate from A's to get $`w(a_1-b_1)+(1-w)(a_2-b_2)`. Both terms are nonnegative. At least one weight must be positive, and each rate difference is positive. The comparison remains strict even at the endpoints. Thus different weights are essential to a reversal of these two strict inequalities.
-/

theorem commonMix (a₁ a₂ b₁ b₂ w : ℝ) (h₁ : b₁ < a₁)
    (h₂ : b₂ < a₂) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    w*b₁ + (1-w)*b₂ < w*a₁ + (1-w)*a₂ := by
  rcases hw.eq_or_lt with h | h
  · rw [← h]
    simpa using h₂
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h₁ h)
      (mul_le_mul_of_nonneg_left h₂.le (sub_nonneg.mpr hw'))

/-!
Example 2.19. A reversal with equal total sample sizes

Verify both stratum comparisons and the reversed overall comparison for systems A and B. Recalculate both rates for a workload split equally between easy and hard jobs.

Solution. Easy-job rates are $`0.9` and $`0.8`. Hard-job rates are $`0.2` and $`0.1`. The totals give $`0.27` and $`0.73`, reversing the order. Giving the two classes equal weight produces $`0.55` for A and $`0.45` for B. Equal overall sample sizes did not make the within-system task mixes equal.
-/

theorem taskReversal :
    (9 : ℝ)/10 > 72/90 ∧ (18 : ℝ)/90 > 1/10 ∧
    (9+18 : ℝ)/(10+90) < (72+1)/(90+10) ∧
    ((9 : ℝ)/10 + 18/90)/2 = 55/100 ∧
    ((72 : ℝ)/90 + 1/10)/2 = 45/100 := by
  norm_num

/-!
#### Choosing a standard population

A standardized rate depends on the target population. Use the expected workload of the deployment site when that is the policy question. If one system has never seen hard jobs, its hard-job success rate is unavailable. Reweighting cannot supply the missing evidence. Report the support problem or obtain additional observations.
-/

/-!
Reading note. Joint proportions use the full sample, conditional proportions use a subgroup, and standardized rates use a chosen common population. Compare the denominators before comparing the numbers.
-/

/-!
Exercise 2.20. An independence check without division

Consider a two-by-two count table with rows $`(a,b)` and $`(c,d)` of positive totals. Show that the first-column conditional proportions are equal exactly when $`ad=bc`.

Hint. Write the conditional rates using their row totals and expand both sides after cross-multiplication.

Solution. Multiply $`a/(a+b)=c/(c+d)` by the two positive row totals. Expanding yields $`ac+ad=ac+bc`. Cancel $`ac`. Every step is reversible. This checks exact equality in a finite table. Sampling variability means a population model of independence need not produce exact sample equality.
-/

theorem equalRates (a b c d : ℝ) (h : 0 < a+b) (k : 0 < c+d) :
    a/(a+b) = c/(c+d) ↔ a*d = b*c := by
  rw [div_eq_div_iff h.ne' k.ne']
  constructor <;> intro he <;> linarith

/-!
Exercise 2.21. Recovering a hidden workload

Suppose a system succeeds with probability $`0.9` on easy jobs and $`0.2` on hard jobs. Its mixture success probability is $`0.27`. Determine the only possible easy-job weight $`w`.

Hint. Express the mixture as the hard-job rate plus the easy-job share times the rate difference.

Solution. Write the mixture probability as $`0.9w+0.2(1-w)=0.2+0.7w`. Subtracting $`0.2` leaves $`0.7w=0.07`, hence $`w=0.1`. Substitution recovers $`0.27`. The two distinct class probabilities make the weight identifiable from this exact mixture equation.
-/

theorem inferWeight (w : ℝ) :
    (9/10)*w + (2/10)*(1-w) = 27/100 ↔ w = 1/10 := by
  constructor <;> intro h <;> linarith


/-!
#### Two ways to change a comparison

For Y = X + E with uncorrelated noise, Cov(X,Y) = V and Var(Y) = V + D. Hence squared correlation is V/(V + D) when V > 0. In the workload table, combining strata instead changes the weights. The success and failure counts are (27, 73) for A and (73, 27) for B. These totals discard the difficulty labels.

#### Keep the workload fixed

System A historically receives 10% easy jobs and B receives 90%. Under a common easy-job share w, their rates become 0.2 + 0.7w and 0.1 + 0.7w. The difference stays at 0.1 even at w = 0 or w = 1. At w = 0.5 the two rates are 0.55 and 0.45.

#### When a mixture cannot be recovered

The count table needs nonnegative entries and positive row totals. Cross-multiplication uses only the positivity of the totals. A second kind of division appears in the workload problem, where the difference between the two class rates is essential. If both were 0.27, every easy-job weight between zero and one would produce 0.27, leaving the workload unidentified.
-/

/-!
### 2.6 · From association to a causal question

Suppose each job could run on either system. Write $`Y_i(1)` for its completion time under A and $`Y_i(0)` under B. The individual effect is $`Y_i(1)-Y_i(0)`, so negative effects favor A for this outcome. The average effect in a finite target population is the mean of these differences. State the target, treatment versions and time horizon. Switching one job may slow other jobs through contention, violating a simple model in which each outcome depends only on its own assignment.

Let $`T_i` indicate which system was actually used. Under consistency, the observation is $`T_iY_i(1)+(1-T_i)Y_i(0)`. Only one potential outcome is seen for each job. Comparing the observed means can combine the effect of the system with baseline differences between the jobs assigned to each system.

Several explanations can produce the same association. A faster interface can directly reduce time. A workload spike can trigger both a routing change and longer queues, a common response to a third variable. A routing policy may choose A precisely for complex jobs, confounding the comparison. A change that follows the outcome in time cannot explain an earlier outcome as its cause.

Random assignment with a suitable implementation provides a design-based way to make treatment groups comparable in expectation. In an observational study, comparing within measured strata requires assumptions about unmeasured differences and sufficient observations of both choices in every relevant stratum. A variable measured after assignment can itself be part of the effect. Adjusting for it can change the question.
-/

/-!
Theorem 2.22. Separating the observed gap

For jobs assigned to A let $`m_{11}` and $`m_{10}` denote their mean potential times under A and B. For jobs assigned to B let $`m_{00}` be their mean under B. Decompose the observed gap into an effect for the A jobs and a baseline difference.

Proof. Add and subtract $`m_{10}`. The term $`m_{11}-m_{10}` compares the same jobs under the two systems. The term $`m_{10}-m_{00}` compares the groups under the same baseline. This algebra makes the missing information explicit. The observed data contain no direct measurement of $`m_{10}` in the A group.
-/

theorem observedGap (m₁₁ m₁₀ m₀₀ : ℝ) :
    m₁₁ - m₀₀ = (m₁₁ - m₁₀) + (m₁₀ - m₀₀) := by
  ring

/-!
Example 2.23. Identical observations and opposite effects

One job runs on A in 8 minutes. Another runs on B in 10 minutes. In one possible world their missing times are 12 on B and 6 on A. In another they are 4 on B and 14 on A. Compare the observed gap and the two average effects.

Solution. Both worlds give the observed contrast $`8-10=-2`. In the first world the effects are $`8-12` and $`6-10`, both $`-4`. In the second they are $`8-4` and $`14-10`, both $`+4`. The same observations are compatible with opposite signs of the causal effect. Extra design information or assumptions are essential.
-/

theorem oppositeEffects :
    (8-10 : ℝ) = -2 ∧ ((8-12 : ℝ)+(6-10))/2 = -4 ∧
    ((8-4 : ℝ)+(14-10))/2 = 4 := by
  norm_num

/-!
#### Evidence from several designs

A well-designed repeated experiment, a timing argument, a plausible mechanism and comparisons under different routing policies can reveal different failure modes. Agreement is more persuasive when the studies do not share the same source of bias. Write down what evidence would make you abandon a favored explanation.
-/

/-!
Reading note. A causal contrast compares potential outcomes for the same target units. Observed groups may also differ in what would have happened under a common baseline. Identify the design assumptions that connect the two comparisons.
-/

/-!
Exercise 2.24. Bounding the missing comparison

Return to the two observed times 8 and 10. Let the missing B time $`u` and the missing A time $`v` both lie in $`[0,20]`. Find sharp bounds on the average effect.

Hint. Write the effect as a function of both missing times and inspect the signs of their coefficients.

Solution. The effect is $`(8-u+v-10)/2`. It decreases with $`u` and increases with $`v`. The minimum occurs at $`(20,0)` and is $`-11`. The maximum occurs at $`(0,20)` and is 9. Both choices obey the constraints, so a tighter bound requires new information.
-/

theorem boundedEffects (u v : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 20)
    (hv : 0 ≤ v) (hv' : v ≤ 20) :
    let f := fun a b : ℝ => (8-a+b-10)/2
    (-11 ≤ f u v ∧ f u v ≤ 9) ∧ f 20 0 = -11 ∧ f 0 20 = 9 := by
  dsimp
  constructor
  · constructor <;> linarith
  · norm_num

/-!
Exercise 2.25. Sensitivity to selection

An observed mean gap is $`-3` minutes. If the magnitude of the baseline difference is at most 2 minutes, prove that the effect in the A group must be between $`-5` and $`-1` minutes.

Hint. Isolate the treatment effect by subtracting the baseline gap, then consider both extremes of that gap.

Solution. Let $`e` be the effect and $`s` the baseline gap. By the decomposition, $`e+s=-3`. The interval $`-2\le s\le2` implies $`-5\le -3-s\le-1`. The sign is robust to selection within this assumed bound. Whether the bound itself is credible requires knowledge of job assignment.
-/

theorem selectionSensitivity (e s : ℝ) (h : e+s = -3) (hs : |s| ≤ 2) :
    -5 ≤ e ∧ e ≤ -1 := by
  rw [abs_le] at hs
  constructor <;> linarith


/-!
#### Who is included in the causal effect?

Write T = 1 for a job routed to A. Among these jobs, m11 is the observed mean and m10 is the mean they would have had on B. Their difference describes the effect for jobs actually routed to A. Averaging over all jobs also requires the unobserved mean under A for those routed to B.

#### Watch the missing cells

Write each job’s times in the order (A, B). The first world gives (8, 12) and (6, 10). The second gives (8, 4) and (14, 10). Only the first entry for job one and the second entry for job two are observed. Setting the missing entries to 20 and 0 attains the lower bound −11. Reversing them attains 9.
-/

/-!
### Chapter review

Choose the comparison that answers the question. In regression, normal equations give a numerical way to verify a fit. In an observational comparison, even a perfectly accurate rate calculation can address the wrong population. The following problems test both kinds of reasoning.
-/

/-!
Exercise 2.26. Certifying a least-squares fit

Suppose a candidate line has residuals $`e_i` satisfying $`\sum_i e_i=0` and $`\sum_i x_i e_i=0`. Prove that changing its intercept by $`a` and slope by $`b` can never decrease the sum of squared residuals.

Hint. Expand the new residual squares and separate the terms involving the two given zero sums.

Solution. The new residual is $`e_i-(a+bx_i)`. Subtract the old squared loss from the new and sum. The cross terms give $`-2a\sum_i e_i-2b\sum_i x_i e_i`, both zero. What remains is $`\sum_i(a+bx_i)^2\ge0`. This proof even allows all input values to coincide, in which case uniqueness of the fitted coefficients can fail.
-/

theorem certifyLine {ι : Type} (I : Finset ι) (x e : ι → ℝ)
    (h : ∑ i ∈ I, e i = 0) (k : ∑ i ∈ I, x i * e i = 0)
    (a b : ℝ) :
    ∑ i ∈ I, (e i)^2 ≤ ∑ i ∈ I, (e i - (a+b*x i))^2 := by
  apply sub_nonneg.mp
  calc
    0 ≤ ∑ i ∈ I, (a+b*x i)^2 := sum_nonneg (fun _ _ => sq_nonneg _)
    _ = (∑ i ∈ I, (a+b*x i)^2) - 2*a*(∑ i ∈ I, e i)
          - 2*b*(∑ i ∈ I, x i * e i) := by rw [h, k]; ring
    _ = _ := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib,
        ← sum_sub_distrib]
      refine sum_congr rfl ?_
      intro i _
      ring

/-!
Exercise 2.27. How different must the workloads be?

Keep the rate pairs $`(0.9,0.2)` and $`(0.8,0.1)` from the two-system example. Let $`u` and $`v` be the proportions of easy work for A and B respectively. Find the precise condition for A's overall rate to be lower.

Hint. Express each overall rate as a linear function of its own easy-job share before comparing them.

Solution. The rates simplify to $`0.2+0.7u` and $`0.1+0.7v`. Rearranging the strict inequality gives $`v-u>1/7`. Equality produces a tie. The result quantifies how much imbalance is required to reverse a ten-percentage-point advantage within every difficulty class.
-/

theorem reversalThreshold (u v : ℝ) :
    (9/10)*u + (2/10)*(1-u) < (8/10)*v + (1/10)*(1-v) ↔
      1/7 < v-u := by
  constructor <;> intro h <;> linarith


/-!
#### Check both normal equations

The fitted residuals in size order are 0.6, −0.7, 1, −2.3 and 1.4 seconds. They add to zero. Weighting them by size gives 0.6 − 1.4 + 3 − 9.2 + 7 = 0. Equality after a coefficient change requires a + bx = 0 at every observed x. Two distinct sizes force b = 0 and then a = 0.

#### Draw the reversal region

Place A’s easy-job share u on the horizontal axis and B’s share v on the vertical axis of a unit square. The tie line runs from (0, 1/7) to (6/7, 1). Above it B leads. Below it A leads. The observed point (0.1, 0.9) lies above the line. Every equal-mix point lies below it.
-/

end C02

namespace C03

open Finset

/-!
## 3. Designing a study

[Read pages 41–55](books/Statistics.pdf#page=41) · [Practice](MathBooks/StatisticsPractice/?chapter=3)

 * [3.1 Experiments and random assignment · 42](books/Statistics.pdf#page=42)
 * [3.2 Samples and populations · 45](books/Statistics.pdf#page=45)
 * [3.3 What varies across samples · 48](books/Statistics.pdf#page=48)
 * [3.4 Ethics, consent and disclosure · 51](books/Statistics.pdf#page=51)
 * [Chapter 3 exercises · 54](books/Statistics.pdf#page=54)

A laboratory is considering a new interface. Its fastest assistants volunteer first, and the mean completion time in the pilot falls. A supervisor wants to know whether the interface saves time, whether other assistants can expect the same benefit, and whether individual records can be shared. These are three different questions. Random assignment, probability sampling and a responsible data policy address different parts of the problem.

We begin with a two-person experiment small enough to enumerate completely. We then study the sampling frame, estimation error and disclosure risk. The numerical examples are hypothetical. Their small size lets us see exactly where a design earns its conclusions.
-/

/-!
### 3.1 · Experiments and random assignment

An observational study records what occurs. An experiment deliberately assigns a condition, called a treatment, to an experimental unit. An anecdote may suggest a hypothesis. Existing logs can help plan a study, but they often lack information about why particular units received particular treatments. A survey can ask about user satisfaction. A randomized comparison can address the effect of using the interface on a specified task.

Name the unit before counting replicates. If a whole laboratory receives one software version, the laboratory is the assignment unit. Hundreds of jobs inside it do not create hundreds of independent assignments. Specify factors, levels and a primary response. For the interface, one factor has levels old and new. The response is elapsed minutes from opening a fixed request to a correctly filed result.

Use a comparison group under the same conditions. Replicate across independent units to estimate variability. Randomize with a recorded mechanism, such as a uniform shuffle of unique IDs followed by a predetermined split. Conceal the coming assignments from those recruiting participants. Blind outcome assessment where possible. If users can see the interface, documenting completion automatically can reduce assessor discretion.

Block on an important pretreatment variable by grouping similar units and randomizing separately within each group. Matched pairs are blocks of size two. Another paired design asks each assistant to try both versions in random order. Such a crossover can reduce person-to-person variation, but practice and carryover can change the second outcome.

For an exact thought experiment imagine the following fixed potential times. In a parallel trial only one entry per row would be observed.

$$`\begin{array}{c|cc} \text{Assistant}&\text{New}&\text{Old}\\ \hline A&10&14\\ B&20&22 \end{array}`
-/

/-!
Theorem 3.1. Random assignment in one matched pair

Let $`a_1,a_0` and $`b_1,b_0` be fixed potential outcomes under new and old. A fair coin assigns one person to new and the other to old. Show that the average of the two possible new-minus-old contrasts equals the mean of the individual effects.

Proof. If A receives new the contrast is $`a_1-b_0`. Otherwise it is $`b_1-a_0`. Each has weight one half. Rearranging the four terms pairs each person with their own alternative outcome. This is a statement about repeated random assignment, even though no individual effect is observed directly in a given parallel trial.
-/

theorem matchedExpectation (a₁ a₀ b₁ b₀ : ℝ) :
    ((a₁-b₀)+(b₁-a₀))/2 = ((a₁-a₀)+(b₁-b₀))/2 := by
  ring

/-!
Example 3.2. A harmful-looking estimate from a useful change

Enumerate the two assignment contrasts from the table and find their mean and variance under the fair randomization.

Solution. When A uses new the difference is $`10-22=-12`. Otherwise the contrast is $`20-14=6`. The average is $`-3`, matching the average of the effects $`-4` and $`-2`. Each possible estimate lies nine minutes from its mean, so the variance over assignments is 81 square minutes. One realized comparison can even have the wrong sign.
-/

theorem pilot :
    let d := (10-22 : ℝ)
    let e := (20-14 : ℝ)
    let m := (d+e)/2
    d = -12 ∧ e = 6 ∧ m = -3 ∧ ((d-m)^2 + (e-m)^2)/2 = 81 := by
  norm_num

/-!
#### What did the intervention actually change?

A new interface bundled with extra training estimates the effect of that package. To separate the components, consider four conditions crossing two interfaces with two training levels. Randomize across the combinations, provided that each is feasible and justified. The change in the interface effect across training levels is an interaction, a theme developed in Chapter 13.
-/

/-!
Reading note. Random assignment supplies a comparison distribution over allocations. Replication, blocking and careful measurement can improve precision. Report who was assigned, what was delivered and when the outcome was measured.
-/

/-!
Exercise 3.3. A biased coin

Let the two possible contrasts be $`d` and $`e`. If the first occurs with probability $`p`, show that the expected contrast differs from the fair-coin target by $`(p-1/2)(d-e)`. Compute the discrepancy for $`p=3/4`, $`d=-12` and $`e=6`.

Hint. Subtract the equally weighted average from the new expectation and group terms by contrast.

Solution. Subtract $`(d+e)/2` from $`pd+(1-p)e` and collect the two coefficients. In the pilot the discrepancy is $`(1/4)(-18)=-4.5` minutes. The unequal assignment overweights the more favorable contrast. A naive unweighted difference now misses the finite-pair target on average.
-/

theorem unequalCoin (p d e : ℝ) :
    p*d + (1-p)*e - (d+e)/2 = (p-1/2)*(d-e) ∧
    ((3/4 : ℝ)-1/2)*(-12-6) = -9/2 := by
  constructor <;> ring

/-!
Exercise 3.4. Why match similar units

Let $`d=a_1-b_0`, $`e=b_1-a_0` and $`m=(d+e)/2`. Express the randomization variance entirely in terms of the two assistants' average potential times.

Hint. Write both deviations from the midpoint using the difference between the two possible contrasts.

Solution. The deviations are $`(d-e)/2` and its negative. Their mean square is $`(d-e)^2/4`. Now $`d-e=(a_1+a_0)-(b_1+b_0)`. Thus the variance equals the squared difference between the two assistants' average potential times. Matching on predictive baseline measurements tries to make this unknown difference small.
-/

theorem matchPrecision (a₁ a₀ b₁ b₀ : ℝ) :
    let d := a₁-b₀
    let e := b₁-a₀
    let m := (d+e)/2
    ((d-m)^2+(e-m)^2)/2 = ((a₁+a₀)/2-(b₁+b₀)/2)^2 := by
  dsimp
  ring


/-!
#### A mean outside the set of outcomes

The volunteer pilot favors fast assistants before any treatment comparison begins. In the randomized pair, a fair coin instead puts probability 1/2 on −12 minutes and 1/2 on 6 minutes. Their midpoint −3 is the expected contrast. A single assignment has probability zero of producing that midpoint, even though the design is unbiased.

#### Trace a coin flip through the table

On heads we observe A’s new time 10 and B’s old time 22. On tails we observe B’s new time 20 and A’s old time 14. This reasoning treats the four times as fixed and assumes each assistant’s time is unaffected by the other’s assignment. In matchedExpectation the new outcome comes first for each person.

#### Which denominator belongs to this variance?

Both deviations from −3 have magnitude 9. The two possible assignments exhaust the randomization distribution, so each squared deviation receives weight 1/2. Estimating variance from two sampled observations would be a different task. With probability 3/4 on the first assignment the expected contrast instead becomes (3/4)(−12) + (1/4)6 = −7.5 minutes.
-/

/-!
### 3.2 · Samples and populations

A population is the collection of units about which we want a conclusion. A sampling frame is the operational list used to draw units. The sample is what the design selects. Respondents may be a smaller set. For all assistants employed during a quarter, a current email directory can omit recent departures and retain duplicate accounts. A probability sample drawn perfectly from that directory can still miss the target population.

A simple random sample of size $`n` from $`N` distinct units gives every subset of size $`n` probability $`1/\binom{N}{n}`. Label the units uniquely, shuffle uniformly and take the first $`n` without replacement. Equal inclusion probabilities alone do not ensure every subset is attainable. For four people, choosing either the first pair or the last pair by a fair coin gives each person probability $`1/2` but never selects a cross-pair.

Stratified sampling partitions a population and samples separately within each stratum. Suppose day and night shifts have $`N_D` and $`N_N` workers. For within-shift sample means $`\bar x_D,\bar x_N`, estimate the worker mean by

$$`\widehat\mu=\frac{N_D\bar x_D+N_N\bar x_N}{N_D+N_N}.`

Oversampling a small shift can improve its separate estimate. Restore its population weight when reporting the overall mean. In multistage sampling, choose facilities first and workers within facilities next. Account for clustering and unequal inclusion probabilities in the analysis.

Undercoverage, nonresponse, leading wording and interviewer effects can all introduce bias. Pilot a neutral question with an explicit reference period. Record contact attempts. A very large voluntary response sample can give a stable answer for a self-selected group while leaving the target mean poorly determined.
-/

/-!
Theorem 3.5. The effect of ignoring stratum weights

Let the population share of day workers be $`w`, their share among sampled workers be $`q`, and the two sample means be $`d,n`. Derive the difference between the naive sample mean and the population-weighted estimate.

Proof. Subtract $`wd+(1-w)n` from $`qd+(1-q)n`. The coefficient of $`d` is $`q-w` and that of $`n` is its negative. Thus the gap is $`(q-w)(d-n)`. Ignoring a weight matters most when both the composition mismatch and the stratum contrast are large. This is an exact difference of estimates for the observed sample.
-/

theorem compositionGap (w q d n : ℝ) :
    (q*d+(1-q)*n) - (w*d+(1-w)*n) = (q-w)*(d-n) := by
  ring

/-!
Example 3.6. An oversampled night shift

A frame lists 80 day and 20 night workers. Ten sampled from each shift have respective average task times of 12 and 22 minutes. Compute both estimates and their difference.

Solution. The worker-weighted estimate is $`(80\cdot12+20\cdot22)/100=14`. The sample contains equal numbers from each shift, so the raw average is $`(12+22)/2=17`. The three-minute overstatement relative to the weighted estimate comes from representing night workers at half of the sample instead of one fifth.
-/

theorem nightShift :
    let w := ((80 : ℝ)*12 + 20*22)/100
    let q := ((10 : ℝ)*12 + 10*22)/20
    w = 14 ∧ q = 17 ∧ q-w = 3 := by
  norm_num

/-!
#### Sampling with unequal probabilities

A unit with inclusion probability $`\pi_i>0` represents $`1/\pi_i` units in a Horvitz--Thompson estimate of a total. Very small probabilities produce large weights, making individual records influential. The chapter review proves the expectation identity for a finite set of possible samples without assuming independence between selections.
-/

/-!
Reading note. Distinguish the target population, sampling frame, selected sample and respondents. A probability design specifies how samples are drawn. A weighted estimator specifies how observed records contribute to a target.
-/

/-!
Exercise 3.7. Two stages of selection

One facility is selected with probability $`2/5`. Conditional on selecting it, three of its twelve workers are sampled uniformly without replacement. Find a given worker's overall inclusion probability and reciprocal weight.

Hint. Follow the path through facility selection and then through conditional worker selection before inverting its probability.

Solution. The conditional inclusion probability is $`3/12`. The worker cannot enter the sample through any other facility. Multiply $`2/5` by $`3/12` to obtain $`1/10`, then invert to obtain 10. The multiplication uses a conditional probability and requires no claim of independence between stages.
-/

theorem twoStages :
    let p := (2/5 : ℝ)*(3/12)
    p = 1/10 ∧ 1/p = 10 := by
  norm_num

/-!
Exercise 3.8. How much can nonresponse change a rate?

A census request goes to 100 workers. Of 80 respondents, 48 favor a change. With no assumptions about the 20 missing answers, bound the fraction in favor among all 100 and calculate the respondent-only rate.

Hint. Let the number of missing supporters vary from zero to twenty while keeping the workforce denominator fixed.

Solution. Let $`k` count the missing favorable answers. Then $`0\le k\le20`, and the full fraction is $`(48+k)/100`. Setting $`k` to either endpoint gives $`0.48` and $`0.68`. The respondents alone give $`0.60`. A majority among respondents therefore does not determine whether a majority exists in the frame.
-/

theorem missingVotes (k : ℝ) (hk : 0 ≤ k) (hk' : k ≤ 20) :
    (48 : ℝ)/80 = 3/5 ∧
    48/100 ≤ (48+k)/100 ∧ (48+k)/100 ≤ 68/100 := by
  constructor
  · norm_num
  · constructor <;> linarith


/-!
#### Equal chances for people and pairs

The average potential times are 12 and 21 minutes, giving a randomization variance of (12 − 21)² = 81. Now consider four people A, B, C and D. A simple random sample of two gives probability 1/6 to each of AB, AC, AD, BC, BD and CD. Choosing only AB or CD gives each person the same inclusion chance but rules out four pairs.

#### Two estimates from one sample

Day workers constitute 0.5 of the sample and 0.8 of the workforce. The day-minus-night mean gap is −10 minutes. Multiplying gives (0.5 − 0.8)(−10) = 3 minutes, exactly the difference between the raw estimate of 17 and the weighted estimate of 14. The true workforce mean remains unknown because most workers were never timed.

#### A majority among all workers

Each worker belongs to one facility, so inclusion follows a single path with probability (2/5)(3/12) = 1/10. In the census example, a majority requires at least 51 favorable votes. With 48 already recorded, three missing supporters suffice. The 21 possible integer counts of missing supporters yield rates from 0.48 to 0.68 in steps of 0.01.
-/

/-!
### 3.3 · What varies across samples

A parameter is a fixed feature of the population under study. A statistic is a function of the selected data. An estimator is a statistic used to learn about a parameter. Its observed value is an estimate. Hold the population fixed and repeat the sampling design conceptually. The probability distribution of the estimator over all possible draws is its sampling distribution.

For a finite set of possible samples $`s` with probabilities $`p_s` and estimates $`t_s`, write

$$`m=\sum_s p_s t_s,\quad \mathrm{Bias}=m-\theta,\quad \mathrm{Var}=\sum_s p_s(t_s-m)^2.`

Here $`\theta` is the target. An unbiased estimator has $`m=\theta`. Its standard error is the square root of the sampling variance. Sampling variability describes changes in estimates across draws. The spread of the original observations is a different quantity.

Mean squared error averages $`(t_s-\theta)^2` over the sampling distribution. It penalizes both systematic displacement and dispersion. Enlarging a probability sample usually reduces the dispersion of a mean. It does little to repair an absent stratum or a faulty measurement rule. Even an unbiased design can deliver a poor estimate on one draw.

For a simple random sample without replacement, write $`S^2` for the population sum of squared deviations divided by $`N-1`, with $`N>1`. The variance of the sample mean is $`(1-n/N)S^2/n`. The finite population correction $`1-n/N` approaches one as the sampling fraction tends to zero. A census removes this source of randomness, though measurement and processing errors can remain.
-/

/-!
Theorem 3.9. The bias and variance identity

For finite weights $`p_s` summing to one and $`m=\sum_s p_s t_s`, prove the decomposition of mean squared error into variance plus squared bias for any target $`\theta`.

Proof. Expand $`(t_s-\theta)^2` around $`m` and weight each term by $`p_s`. The weighted linear term vanishes because $`\sum_s p_s(t_s-m)=m-m=0`. The constant squared bias is multiplied by one. This identity is algebraic. Its statistical interpretation uses nonnegative probability weights.
-/

theorem mseIdentity {ι : Type} (S : Finset ι) (p t : ι → ℝ)
    (m θ : ℝ) (hp : ∑ s ∈ S, p s = 1)
    (hm : ∑ s ∈ S, p s * t s = m) :
    ∑ s ∈ S, p s * (t s - θ)^2 =
      (∑ s ∈ S, p s * (t s - m)^2) + (m-θ)^2 := by
  calc
    _ = ∑ s ∈ S, (p s * (t s-m)^2 +
        2*(m-θ)*(p s * t s - m*p s) + (m-θ)^2*p s) := by
      refine sum_congr rfl ?_
      intro i _
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum,
        sum_sub_distrib, ← mul_sum, ← mul_sum, hp, hm]
      ring

/-!
Example 3.10. Enumerating a sampling distribution

A population has task times $`4,8,12`. Take two distinct workers by simple random sampling. List the possible sample means and calculate their expectation and variance.

Solution. The equally likely pairs have means 6, 8 and 10. Averaging gives 8, the population mean. The squared deviations from 8 are 4, 0 and 4, giving sampling variance $`8/3`. The variance formula agrees because $`S^2=16` and $`(1-2/3)16/2=8/3`. The standard error is $`\sqrt{8/3}` minutes.
-/

theorem threePairs :
    let a := (4+8 : ℝ)/2
    let b := (4+12 : ℝ)/2
    let c := (8+12 : ℝ)/2
    a = 6 ∧ b = 8 ∧ c = 10 ∧ (a+b+c)/3 = 8 ∧
    ((a-8)^2+(b-8)^2+(c-8)^2)/3 = 8/3 ∧
    (1-(2 : ℝ)/3)*16/2 = 8/3 := by
  norm_num

/-!
#### An estimate from overlapping lists

Two field teams list active devices. If the first finds $`M`, the second finds $`n`, and $`k` appear on both lists, the rough capture--recapture estimate solves $`k/n=M/N` for $`N`. It assumes a stable population, reliable matching and a second capture process that does not favor previously listed devices. For small overlap, a one-record matching error can move the estimate substantially. Zero overlap gives no finite estimate by this formula.
-/

/-!
Reading note. State which outcomes vary under the design and which target stays fixed. Bias measures displacement of the sampling center. Variance measures dispersion around that center. Mean squared error includes both.
-/

/-!
Exercise 3.11. A biased rule can have smaller squared error

Estimator A is unbiased with variance 9. Estimator B has bias 2 and variance 3. Compare their mean squared errors and find the exact range of possible biases $`b` for which B would still win at variance 3.

Hint. Add the squared bias to the variance of each rule, then replace the second bias by a variable.

Solution. A has mean squared error 9. B has mean squared error $`3+2^2=7`. For arbitrary bias $`b`, the strict comparison requires $`3+b^2<9`, or $`b^2<6`. Equivalently $`|b|<\sqrt 6`. A choice based on squared error alone can favor a less variable but biased procedure.
-/

theorem biasTradeoff (b : ℝ) :
    (3+2^2 : ℝ) = 7 ∧ (7 : ℝ) < 9 ∧ (3+b^2 < 9 ↔ b^2 < 6) := by
  constructor
  · norm_num
  constructor
  · norm_num
  constructor <;> intro h <;> linarith

/-!
Exercise 3.12. The value of one correct match

For positive $`M,n,k` show that increasing the observed overlap from $`k` to $`k+1` reduces $`Mn/k` by $`Mn/(k(k+1))`. Verify the reduction is positive.

Hint. Factor out the product of the two list sizes before subtracting the reciprocal overlaps.

Solution. Use the common denominator $`k(k+1)` and subtract $`Mnk` from $`Mn(k+1)`. The numerator remaining is $`Mn`, positive by assumption. With $`M=40,n=30`, the reduction from overlap 2 to 3 is 200 devices. Matching accuracy matters most when few records link the lists.
-/

theorem overlapChange (M n k : ℝ) (hM : 0 < M) (hn : 0 < n)
    (hk : 0 < k) :
    M*n/k - M*n/(k+1) = M*n/(k*(k+1)) ∧ 0 < M*n/(k*(k+1)) := by
  have hp : 0 < k+1 := by positivity
  constructor
  · field_simp
    ring
  · positivity


/-!
#### Why sampling without replacement helps

Randomly order the N population values, where N > 1. Each draw has variance V = (N − 1)S²/N, and distinct draws share covariance c. The total is fixed, so its covariance with the first draw is V + (N − 1)c = 0. Thus c = −S²/N. For 1 ≤ n ≤ N, dividing nV + n(n − 1)c by n² gives (1 − n/N)S²/n.

#### Where the weights enter

The pairs (4, 8), (4, 12) and (8, 12) produce means 6, 8 and 10, each with weight 1/3. The weighted deviations from 8 cancel. This is the weighted version of Lemma 1.5 and explains the missing cross term in the error decomposition. Nonnegative weights ensure that the average of squared deviations really is nonnegative.

#### What one matched record changes

For lists of sizes 40 and 30, two shared records suggest 1200/2 = 600 devices. A third shared record changes the estimate to 1200/3 = 400. The comparison requires room for one more match in both lists. In the bias calculation, both endpoint biases ±√6 give squared error 9, so the strict improvement excludes both endpoints.
-/

/-!
### 3.4 · Ethics, consent and disclosure

The assistants are employees. A request from a supervisor may feel compulsory even when described as voluntary. Before recruiting, specify what is being studied, who can see individual records, whether declining affects work assignments and how a participant can withdraw. Separate recruitment from performance evaluation. Ask the appropriate independent review body to assess risks, potential benefits and safeguards before collecting data when review is applicable.

Informed consent is a process. Explain the tasks, expected burdens, foreseeable risks, alternatives, planned data uses and limits of confidentiality in language participants understand. Allow time for questions. In clinical research, weigh risks and possible benefits of each arm and plan safety oversight. In behavioral research, even a harmless-looking task can reveal sensitive information about a small group. If withholding details is scientifically important, seek appropriate review and consider how and when to debrief participants.

Confidentiality concerns who may use identifiable information. Removing names may leave enough detail for a colleague to recognize the only night worker on a rare instrument. Collect the minimum needed, separate contact details from measurements, restrict access, set a retention schedule and check all proposed releases together.

Consider publishing both the mean for a team and the mean for the same team excluding one named role. A reader who knows the group sizes can reconstruct the excluded value by subtraction. A mathematical demonstration of that risk can guide a release decision. It cannot determine whether consent was meaningful or whether the proposed study is justified.
-/

/-!
Theorem 3.13. Recovering a hidden observation

A group of size $`n>1` has total $`T`. After a particular value $`x` is removed, its total is $`T-x`. Prove that the two exact means and the group sizes recover $`x`.

Proof. Multiply the full mean by $`n` and the smaller mean by $`n-1`. Their difference is $`T-(T-x)=x`. Both denominators are nonzero. The attack depends only on aggregate releases and knowledge of membership. Suppressing a name in a detailed table would not block this reconstruction.
-/

theorem releaseDifference (n T x : ℝ) (h : 1 < n) :
    n*(T/n) - (n-1)*((T-x)/(n-1)) = x := by
  have hn : 0 < n := by linarith
  have hp : 0 < n-1 := by linarith
  rw [mul_div_cancel₀ _ hn.ne', mul_div_cancel₀ _ hp.ne']
  ring

/-!
Example 3.14. Two ordinary dashboard entries

A dashboard reports an exact mean time of 18 minutes for five workers and 16 minutes for the four remaining after one leaves. The same records for the remaining four enter both reports. Recover the omitted worker's time.

Solution. The totals are 90 and 64 minutes. Their difference identifies a 26-minute record. This conclusion requires the unchanged membership and measurements stipulated in the question. If the second dashboard used a new week, changes among the remaining workers could also explain the difference.
-/

theorem dashboard : (5 : ℝ)*18 - 4*16 = 26 := by
  norm_num

/-!
#### Review a release as a collection

A minimum group-size rule applied separately to each table can miss disclosures from overlapping groups. Maintain an inventory of related releases and test what a reader could infer by combining them. Review the purpose of each breakdown. A broader category or a different summary may answer the research question while exposing less detail.
-/

/-!
Reading note. Consent, appropriate review and confidentiality address distinct obligations. Test proposed releases in combination. A bound on numerical disclosure is one input to ethical judgment.
-/

/-!
Exercise 3.15. Rounding both means

In the dashboard example suppose the two reported means are rounded, with each absolute rounding error at most $`1/2` minute. Bound the absolute error of the reconstructed value relative to its true value.

Hint. Multiply each rounding error by its group size before applying the triangle inequality to their difference.

Solution. Write the rounding errors as $`e` and $`f`. The reconstructed value has error $`5e-4f`. The triangle inequality gives $`|5e-4f|\le5|e|+4|f|\le9/2` minutes. Rounding weakens exact reconstruction, yet an interval of possible times can still be revealing.
-/

theorem roundingRisk (e f : ℝ) (he : |e| ≤ 1/2) (hf : |f| ≤ 1/2) :
    |5*e - 4*f| ≤ 9/2 := by
  rw [abs_le] at he hf ⊢
  constructor <;> linarith

/-!
Exercise 3.16. Replacing a single bounded record

A release reports a mean for $`n>0` records. All records lie in $`[0,M]`. If one value $`x` changes to $`y` and the other records have total $`T`, bound the absolute change in the mean by $`M/n`.

Hint. Subtract the two means over a common denominator and locate the largest possible separation of the replaced values.

Solution. Subtract the two means to cancel $`T`. The remaining absolute change is $`|x-y|/n`. Since $`0\le x,y\le M`, the difference lies in $`[-M,M]`. Divide by the positive count. This bound measures sensitivity to replacement. It supplies no guarantee against identification from other information.
-/

theorem replaceSensitivity (n M T x y : ℝ) (hn : 0 < n)
    (hx : 0 ≤ x) (hx' : x ≤ M) (hy : 0 ≤ y) (hy' : y ≤ M) :
    |(T+x)/n - (T+y)/n| ≤ M/n := by
  rw [← sub_div, abs_div, abs_of_pos hn, div_le_div_iff_of_pos_right hn,
    abs_le]
  constructor <;> linarith


/-!
#### Decide what a release reveals

Before collecting times, separate the person inviting volunteers from the supervisor assigning shifts. Tell participants who can link a record to a worker and when that link will be removed. Before publishing, compare the proposed summary with every earlier release. A pair of exact means can reveal a single time when the retained people and their measurements are identical in both reports.

#### How large can a rounding error become?

Let e and f be the reported means minus their exact values for the groups of five and four. The reported difference of totals is 26 minutes and its error is 5e − 4f. With half-minute rounding errors the hidden time must lie between 21.5 and 30.5 minutes. This bound assigns no probability to positions within the interval.
-/

/-!
### Chapter review

A credible study links an estimand to a sampling or assignment mechanism and anticipates how the resulting records will be used. The first problem connects inclusion probabilities to a population total. The second asks how weighting the blocks of a randomized study changes the reported contrast.
-/

/-!
Exercise 3.17. Unbiased totals with unequal inclusion probabilities

Let $`S` index possible samples with probabilities $`p_s`, and $`I` index population units with values $`x_i`. Let $`z_{si}` indicate whether sample $`s` includes $`i` and suppose $`\sum_s p_s z_{si}=\pi_i>0` for each unit. Prove that $`\sum_i z_{si} x_i/\pi_i` has expectation $`\sum_i x_i`.

Hint. Exchange the finite sums so that the inclusion indicators for each fixed population unit appear together.

Solution. Multiply the estimated total for each sample by its probability, then interchange the two finite sums. The contribution for unit $`i` becomes $`(\sum_s p_s z_{si})x_i/\pi_i=x_i`. Adding over the population proves the claim without requiring independent inclusion. The formal identity works for any real weights satisfying the stated marginal equations, so it includes zero-one indicators.
-/

theorem weightedTotal {α β : Type} (S : Finset α) (I : Finset β)
    (p : α → ℝ) (z : α → β → ℝ) (π x : β → ℝ)
    (hp : ∀ i ∈ I, 0 < π i)
    (hm : ∀ i ∈ I, ∑ s ∈ S, p s * z s i = π i) :
    ∑ s ∈ S, p s * (∑ i ∈ I, z s i * (x i / π i)) =
      ∑ i ∈ I, x i := by
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i hi
  rw [← sum_mul, hm i hi, mul_div_cancel₀ _ (hp i hi).ne']

/-!
Exercise 3.18. Two blocks of unequal size

The new-minus-old contrasts for blocks of sizes 2 and 8 are $`a` and $`b`. Derive the difference between the equal-block average and the worker-weighted average. Find a sharp upper bound for its absolute value if $`|a-b|\le10`.

Hint. Put both averages over a denominator of ten and collect the coefficient of each block contrast.

Solution. The gap is $`(a+b)/2-(2a+8b)/10=3(a-b)/10`. Its absolute value is at most 3. Taking $`a=10,b=0` attains 3, so the bound is sharp. Treating each block as equally important and treating each worker as equally important correspond to different policy objectives.
-/

theorem blockWeights (a b : ℝ) (h : |a-b| ≤ 10) :
    let g := fun u v : ℝ => (u+v)/2 - (2*u+8*v)/10
    g a b = 3*(a-b)/10 ∧ |g a b| ≤ 3 ∧ g 10 0 = 3 := by
  dsimp
  constructor
  · ring
  constructor
  · rw [abs_le] at h ⊢
    constructor <;> linarith
  · norm_num


/-!
#### Two weights with different jobs

Replacing 0 by M attains the largest possible change M/n in the released mean. For unequal sampling, suppose exactly one of two workers is drawn, with probabilities 1/4 and 3/4. The estimated total is either 4x or 4y/3. Averaging over the draw gives x + y. Positive selection probabilities let both workers contribute despite their unequal chances.

#### A change of sign from weighting

Suppose the smaller block has a contrast of 6 minutes and the larger block a contrast of −2. Equal block weights give (6 − 2)/2 = 2 minutes. Equal worker weights give (2 × 6 − 8 × 2)/10 = −0.4 minutes. The resulting gap of 2.4 minutes lies below the sharp bound of 3.
-/

end C03

namespace C04

open Finset

/-!
## 4. Probability and random variation

[Read pages 56–69](books/Statistics.pdf#page=56) · [Practice](MathBooks/StatisticsPractice/?chapter=4)

 * [4.1 Randomness and repeated trials · 57](books/Statistics.pdf#page=57)
 * [4.2 Building a probability model · 59](books/Statistics.pdf#page=59)
 * [4.3 Random variables and their distributions · 61](books/Statistics.pdf#page=61)
 * [4.4 Expectation, variance and concentration · 63](books/Statistics.pdf#page=63)
 * [4.5 Conditioning, trees and Bayes' rule · 66](books/Statistics.pdf#page=66)
 * [Chapter 4 exercises · 68](books/Statistics.pdf#page=68)

A sensor flags a tiny fraction of parts. A technician asks how often a defective part triggers an alarm. The line manager asks how often an alarm actually means a defect. Both questions use the same four counts, yet the answers can differ by an order of magnitude.

We begin with a stream of observations and end by reversing a conditional probability. Along the way we build a finite probability model, turn outcomes into random variables, and prove a bound on the chance of an extreme outcome. The notation $`P` describes the model. Recorded frequencies describe the sample.
-/

/-!
### 4.1 · Randomness and repeated trials

Imagine testing parts in order. Write $`I_j=1` when part $`j` raises an alarm and $`I_j=0` otherwise. After $`n` parts the count is $`K_n=\sum_{j=1}^n I_j` and the relative frequency is $`f_n=K_n/n`. A plot of $`f_n` against $`n` differs from a plot of individual alarm times. In the first graph the same early parts contribute to every subsequent point. Its smoothness alone gives little evidence of independence.

A random experiment specifies the possible outcomes and a rule assigning probabilities to them. Randomness is compatible with long runs. In a model with independent trials and a constant alarm probability $`p`, knowledge of a run leaves the next probability at $`p`. A machine warming up can violate both conditions. To study this, keep the time order, compare shifts and examine the raw sequence as well as cumulative summaries.

For simulation, choose a model first. Generate independent numbers uniformly from $`[0,1]` and declare an alarm when the number falls below $`p`. Repeat the entire experiment to study the distribution of $`f_n`. Record the generator, seed and replicate count. A single simulation illustrates variability. Its outcome cannot certify the probability law.
-/

/-!
Lemma 4.1. Adding a block of observations

The first $`n>0` parts have alarm frequency $`m`. The next $`k\geq0` parts have frequency $`x`. Prove that the change after combining them is $`k(x-m)/(n+k)`. For an empty block, $`x` may be assigned any value.

Proof. The accumulated total of alarms is $`nm+kx`. Subtract $`m` from the updated frequency by giving both terms denominator $`n+k`. The numerator becomes $`nm+kx-(n+k)m=k(x-m)`. The shift therefore depends on the new block's share of the combined observations.
-/

theorem update (n k m x : ℝ) (hn : 0 < n) (hk : 0 ≤ k) :
    (n*m+k*x)/(n+k)-m = k*(x-m)/(n+k) := by
  have h : n+k ≠ 0 := by linarith
  field_simp
  ring

/-!
Example 4.2. A late alarm

Nine parts out of 99 raised alarms. Find the frequency just after the next part raises one, and its increase.

Solution. The denominator increases as well as the numerator. The new frequency is $`10/100=0.1`, whereas the old frequency was $`9/99=1/11`. The increase is $`1/110`, about $`0.91` percentage points.
-/

theorem lateAlarm :
    (9+1:ℚ)/(99+1) = 1/10 ∧ 10/100-(9:ℚ)/99 = 1/110 := by
  norm_num

/-!
#### An apparent trend from the denominator

A late observation changes an average very little even if the machine has begun to fail. For detection, consider a second graph of nonoverlapping blocks of equal length. The blocks will look noisier. They also reveal whether the latest hundred parts differ from the first hundred.
-/

/-!
Reading note. A frequency is an observed fraction. A probability belongs to a model for the observations. Keeping the time ordering helps reveal where the model could fail.
-/

/-!
Exercise 4.3. A deterministic bound

If $`m,x\in[0,1]` and $`n>0`, show that the absolute change in the mean is at most $`1/(n+1)`.

Hint. Use the single-observation update and bound the distance between two numbers in the unit interval.

Solution. The largest separation of two points of the unit interval is one. Apply the update identity and divide the inequality $`|x-m|\leq 1` by the positive denominator. This bound holds even when observations are dependent.
-/

theorem stepBound (n m x : ℝ) (hn : 0 < n)
    (hm : m ∈ Set.Icc (0:ℝ) 1) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    |(n*m+x)/(n+1)-m| ≤ 1/(n+1) := by
  have hu := update n 1 m x hn (by norm_num)
  simp only [one_mul] at hu
  rw [hu, abs_div, abs_of_pos (show 0 < n+1 by linarith)]
  apply div_le_div_of_nonneg_right _ (by linarith)
  rcases hm with ⟨a,b⟩
  rcases hx with ⟨c,d⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-!
Exercise 4.4. An ordered run

Under independent trials with alarm probability $`1/5`, compare the probabilities of the specific sequences AAQQ and AQAQ, where Q means quiet. Compute their common probability.

Hint. Write one factor per trial and count how often each probability appears in either product.

Solution. Multiply the four conditional probabilities along each path. Independence lets us use $`1/5` for A and $`4/5` for Q at every step. Reordering two factors leaves the product unchanged. An event allowing any order with two alarms would contain six such paths.
-/

theorem twoPatterns :
    (1/5:ℚ)^2*(4/5)^2 = 16/625 ∧
    (1/5:ℚ)*(4/5)*(1/5)*(4/5) = 16/625 := by norm_num


/-!
#### Two questions about the same ninety parts

Among 100 defective parts, 90 raise an alarm. Among 585 alarms, 90 identify a defective part. The first fraction is 0.90 and the second is about 0.154. Dividing the first by the second cancels the shared numerator, leaving 585/100 = 5.85. Only the second denominator describes what a technician encounters after hearing an alarm.

#### How a running fraction remembers the past

For alarms coded 1 and quiet checks coded 0, consider 1, 0, 0, 1. The successive fractions are 1, 1/2, 1/3 and 1/2. Every fraction contains the first alarm. Exercise 1.9 gives the update for one observation. For an empty block, the factor k = 0 makes the update vanish regardless of its placeholder frequency.

#### One path or six?

With one observation appended, a previous mean of 0 and a new observation of 1 attain the upper change bound 1/(n + 1). For four independent checks the two-alarm paths are AAQQ, AQAQ, AQQA, QAAQ, QAQA and QQAA. Each has probability 16/625. Allowing all six orders raises the probability to 96/625.
-/

/-!
### 4.2 · Building a probability model

A sample space $`\Omega` lists elementary outcomes at the resolution needed for a question. For two checks it may be $`\{00,01,10,11\}`. An event is a subset of this space. Assign a nonnegative weight $`w_i` to each outcome with total one. For an event $`A`, add the weights belonging to $`A`. Equal weights give the fraction of favorable outcomes. A count of alarms has three values, $`0,1,2`, which need not be equally likely even when the four strings are.

The empty event has probability zero. The complement $`A^c` has probability $`1-P(A)`. For disjoint events the probability of their union is the sum, because no outcome appears in both lists. In general,

$$`P(A\cup B)=P(A)+P(B)-P(A\cap B).`

To see exactly what gets counted, write $`a,b,c,d` for masses in both events, in $`A` alone, in $`B` alone and in neither. The four masses are a reusable representation of a two-way table.

Independence requires $`P(A\cap B)=P(A)P(B)`. It is a property of the joint model. Two disjoint events of positive probability cannot be independent, since their joint probability is zero and their product is positive.
-/

/-!
Theorem 4.5. Inclusion and exclusion on four cells

Using the four-cell notation, prove the addition rule and compute the union as the complement of the fourth cell.

Proof. Adding the margins counts cell $`a` twice and cells $`b,c` once. Removing one $`a` gives $`a+b+c`. Normalization then replaces this last sum by $`1-d`. Scope. A total of one suffices for the identities. Probabilities also require nonnegative weights.
-/

theorem unionCells (a b c d : ℝ) (h : a+b+c+d=1) :
    (a+b)+(a+c)-a = a+b+c ∧ a+b+c = 1-d := by
  exact ⟨by ring, by linarith⟩

/-!
Example 4.6. Two overlapping warnings

In a batch of 200, 30 parts have a scratch, 22 have a dent and 8 have both. For a uniform draw compute the probability of at least one flaw and of neither flaw.

Solution. The union contains $`30+22-8=44` parts. Its complement contains $`200-44=156`. Dividing the two counts by the same batch size gives $`0.22` and $`0.78`. The results apply to this batch.
-/

theorem warnings :
    (30+22-8:ℚ)/200 = 11/50 ∧ (200-(30+22-8):ℚ)/200 = 39/50 := by
  norm_num

/-!
#### A useful impossibility check

If reported margins sum to more than one, some overlap is forced. Subtract one from their sum to get a lower bound. Before fitting any model, check that the overlap also stays below the smaller margin.
-/

/-!
Reading note. Partition a space into disjoint cells before adding probabilities. The product rule for independent events needs a separate model assumption.
-/

/-!
Exercise 4.7. The smallest possible overlap

Suppose the margins are $`0.7` and $`0.6`. With nonnegative mass in neither event, prove that at least $`0.3` lies in both.

Hint. Compare the sum of the two margins with the largest possible union probability.

Solution. The union has mass $`1-d\leq1`. The sum of the two margins is $`1.3`. Their difference from the union equals the overlap, so the latter is $`0.3+d`. Taking $`d=0` gives the sharp boundary.
-/

theorem overlap (a b c d : ℝ) (ht : a+b+c+d=1) (hd : 0 ≤ d)
    (ha : a+b=7/10) (hb : a+c=6/10) : 3/10 ≤ a := by
  linarith

/-!
Exercise 4.8. Independence survives a complement

If the masses of $`A`, $`B` and their intersection are $`p,q,r` with $`r=pq`, prove $`P(A\cap B^c)=p(1-q)` by computing $`p-r`.

Hint. Partition A according to whether B occurs and substitute the independent intersection probability.

Solution. Split $`A` into the part shared with $`B` and the part outside $`B`. Subtraction gives $`p-r=p-pq`. Factor $`p`. This argument also works when either margin is zero, where a conditional probability might be undefined.
-/

theorem independentComplement (p q r : ℝ) (h : r=p*q) :
    p-r = p*(1-q) := by rw [h]; ring


/-!
#### Which cells overlap?

The scratch and dent counts give 8 parts with both flaws, 22 with only a scratch, 14 with only a dent and 156 with neither. On four equally likely binary strings, a first digit of 1 and a second digit of 1 are independent because their overlap has mass 1/4. A first digit of 1 and a first digit of 0 are disjoint.

#### The entire range of possible overlap

List masses in the order both, A alone, B alone, neither. The table (0.3, 0.4, 0.3, 0) attains the lower bound. At the other end the overlap cannot exceed the smaller margin 0.6, and (0.6, 0.1, 0, 0.3) attains it. Mixing these tables in any proportion preserves both margins and fills every intermediate value.
-/

/-!
### 4.3 · Random variables and their distributions

A random variable $`X` assigns a number to each outcome. Its distribution records how probability is transported to the number line. For a discrete variable, the mass at $`x` is the sum of the weights of all outcomes producing $`x`. Its cumulative distribution function (CDF) is $`F(x)=P(X\leq x)`. In particular $`P(a<X\leq b)=F(b)-F(a)` when $`a\leq b`. Using a strict inequality at the lower end matters at an atom.

A continuous density $`f` is nonnegative with integral one. Its area over an interval gives probability. A density can exceed one because the horizontal axis carries units. If a time is uniform on $`[0,0.2]` seconds, its density is five per second throughout that interval. Single points have probability zero in such a model. Rounding to the nearest millisecond creates discrete reported values.

A Normal variable has location $`\mu` and scale $`\sigma>0`. Its standardized value $`Z=(X-\mu)/\sigma` has the standard Normal distribution. With $`\Phi` the standard Normal CDF, the probability of $`(a,b]` is $`\Phi((b-\mu)/\sigma)-\Phi((a-\mu)/\sigma)`. These CDF values generally require numerical evaluation. The next algebraic result explains why standardizing endpoints is legitimate.
-/

/-!
Theorem 4.9. Transporting an interval

For $`s>0` prove that $`a<x\leq b` if and only if $`(a-\mu)/s<(x-\mu)/s\leq(b-\mu)/s`.

Proof. Subtracting $`\mu` preserves both the strict and the weak comparison. Dividing by $`s>0` does the same. Apply these equivalences separately to the two endpoints. The exact choice of strict endpoint matters if an atom occurs at $`a`.
-/

theorem threshold (a b x μ s : ℝ) (hs : 0 < s) :
    (a < x ∧ x ≤ b) ↔
      (a-μ)/s < (x-μ)/s ∧ (x-μ)/s ≤ (b-μ)/s := by
  rw [div_lt_div_iff_of_pos_right hs, div_le_div_iff_of_pos_right hs,
    sub_lt_sub_iff_right, sub_le_sub_iff_right]

/-!
Example 4.10. A flat density

For a uniform time on $`[0,0.2]` seconds, find the probability of a time between $`0.04` and $`0.11` seconds.

Solution. Both endpoints lie in the support. The area is width times height, $`(0.11-0.04)\cdot5=0.35`. Expressing the width in milliseconds would require the corresponding density of $`0.005` per millisecond.
-/

theorem flatArea : ((11/100:ℚ)-4/100)*5 = 7/20 := by norm_num

/-!
#### A distribution with two kinds of mass

A server answers immediately with probability $`p` and otherwise takes a positive continuous time with CDF $`G`. Then $`F(t)=p+(1-p)G(t)` for $`t\geq0`. The jump at zero cannot be drawn as an ordinary area under the continuous part of a density.
-/

/-!
Reading note. A mass belongs to an outcome or value. A density converts widths to probabilities by integration. A CDF handles continuous, discrete and mixed laws with the same interval formula.
-/

/-!
Exercise 4.11. Endpoints of a discrete interval

A count has probabilities $`0.4,0.5,0.1` at $`0,1,2`. Find $`P(0<X\leq2)` and $`P(0\leq X\leq2)`.

Hint. List the allowed counts for each event and underline the atom at the lower endpoint.

Solution. The strict lower endpoint discards the atom of mass $`0.4`. Thus the first probability is $`0.5+0.1=0.6`. The second includes all three atoms and sums to one.
-/

theorem discreteEnds :
    (5/10:ℚ)+1/10 = 3/5 ∧ (4/10:ℚ)+5/10+1/10 = 1 := by norm_num

/-!
Exercise 4.12. Immediate service

If $`p=1/4` of requests finish instantly and $`2/3` of the rest finish within one second, compute the probability of completion within one second.

Hint. Separate immediate completions from delayed ones and weight the conditional fraction by the delayed share.

Solution. The immediate path contributes $`1/4`. The delayed path is entered with probability $`3/4`, so it contributes $`(3/4)(2/3)=1/2`. Add these disjoint contributions to get $`3/4`.
-/

theorem immediate : (1/4:ℚ)+(1-1/4)*(2/3) = 3/4 := by norm_num


/-!
#### Four outcomes, three counts

The strings 00, 01, 10 and 11 produce counts 0, 1, 1 and 2. Equal weights on the strings give masses 1/4, 1/2 and 1/4 on the counts. For a ≤ b, subtracting F(a) from F(b) removes every outcome at or below a. A positive change of scale preserves exactly which endpoint is excluded.

#### Two ways a distribution can jump

For the count in Exercise 4.11, F is zero below 0, then jumps to 0.4 at 0, to 0.9 at 1 and to 1 at 2. For the server, F is also zero below 0 but jumps to 1/4 at 0. The remaining requests contribute (3/4)(2/3) by one second, giving F(1) = 3/4.
-/

/-!
### 4.4 · Expectation, variance and concentration

For values $`x_i` with weights $`w_i\geq0` summing to one, define

$$`\mu=E[X]=\sum_i w_ix_i,\qquad \operatorname{Var}(X)=\sum_i w_i(x_i-\mu)^2.`

A weight may repeat if two elementary outcomes have the same value. The standard deviation $`\sigma` is the nonnegative square root of the variance. The mean is a balance point and need not be an attainable value. For a density, replace each weighted sum by an integral against $`f(x)\,dx` when the relevant moments exist.

For two variables on one outcome space, expanding the weighted sum gives $`E[aX+bY]=aE[X]+bE[Y]`. The variance of $`X+Y` has an extra term $`2\operatorname{Cov}(X,Y)`, where covariance is the mean product of centered deviations. A positive covariance increases the variability of the sum and decreases that of the difference. Independence makes the covariance zero when the second moments exist. Zero covariance alone does not establish independence.

The weak law of large numbers makes a precise prediction about independent replications with a common distribution and finite variance. For fixed $`t>0`, the probability of missing the mean by at least $`t` approaches zero as $`n` increases. We develop its finite-sample bound below and in Chapter 5. The law leaves room for occasional long excursions in any finite record.
-/

/-!
Theorem 4.13. The second moment formula

For any finite set of indices $`s`, weights of total one and weighted mean $`m`, prove that the weighted sum of squared deviations is the weighted second moment minus $`m^2`.

Proof. Expand each term as $`w_i x_i^2-2m(w_i x_i)+m^2w_i`. Sum the three pieces separately. The second piece sums to $`-2m^2` by the definition of the mean and the third to $`m^2` by normalization. Scope. The algebra permits signed weights. Nonnegative weights are required for an interpretation as variance.
-/

theorem secondMoment (s : Finset ℕ) (w x : ℕ → ℝ) (m : ℝ)
    (hw : ∑ i ∈ s, w i = 1) (hm : ∑ i ∈ s, w i*x i = m) :
    ∑ i ∈ s, w i*(x i-m)^2 = (∑ i ∈ s, w i*x i^2)-m^2 := by
  calc
    _ = ∑ i ∈ s, (w i*x i^2 - 2*m*(w i*x i) + m^2*w i) := by
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hm, hw]
      ring

/-!
Example 4.14. Cost of a recheck

A recheck costs 12 units with probability $`1/4` and zero otherwise. Compute the mean and variance.

Solution. The zero cost contributes nothing to either raw moment. The mean is $`12/4=3`. The second moment is $`144/4=36`. Subtracting the squared mean leaves 27 in squared cost units. The standard deviation in cost units is $`\sqrt{27}`.
-/

theorem recheck : (12:ℚ)/4=3 ∧ (12:ℚ)^2/4-(12/4)^2=27 := by norm_num

/-!
#### An indicator turns a tail into an average

Let $`J_i` be one where $`|x_i-m|\geq t` and zero elsewhere. Then $`t^2J_i\leq(x_i-m)^2` for all $`i`. Averaging and dividing by $`t^2` gives Chebyshev's inequality. It is often conservative, but does not require the shape of the distribution.
-/

/-!
Reading note. Linearity applies even to dependent variables. For variance, retain the cross term until you can justify dropping it. Bounds on individual outcomes pass through nonnegative weighted averages.
-/

/-!
Exercise 4.15. A Bernoulli variance

For a zero-one variable with probability $`p` of one, reduce its weighted squared deviations to $`p(1-p)`.

Hint. Write the squared deviations at zero and one separately and multiply each by its probability.

Solution. Its mean is $`p`. At one the squared deviation is $`(1-p)^2` and at zero it is $`p^2`. Both weighted terms have factor $`p(1-p)`. The factors left over add to $`(1-p)+p=1`.
-/

theorem bernoulliVariance (p : ℝ) :
    p*(1-p)^2+(1-p)*(0-p)^2=p*(1-p) := by ring

/-!
Exercise 4.16. Prove the finite Chebyshev bound

Take $`t>0`, nonnegative weights $`w_i` and a center $`m`. Let $`J_i` indicate $`|x_i-m|\geq t`. Prove $`\sum w_iJ_i\leq\sum w_i(x_i-m)^2/t^2`.

Hint. Multiply by the positive squared threshold, then compare individual summands inside and outside the tail.

Solution. Multiply the desired inequality by $`t^2>0` and distribute through the sum. Outside the tail the left summand vanishes. Inside it, square the nonnegative inequality $`t\leq|x_i-m|` and multiply by $`w_i`. Sum the inequalities. Choosing weights of total one and the mean for $`m` gives the probability statement.
-/

theorem finiteChebyshev (s : Finset ℕ) (w x : ℕ → ℝ) (m t : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ht : 0 < t) :
    (∑ i ∈ s, w i * (if t ≤ |x i-m| then 1 else 0)) ≤
      (∑ i ∈ s, w i*(x i-m)^2)/t^2 := by
  rw [le_div_iff₀ (by positivity : 0 < t^2), sum_mul]
  apply sum_le_sum
  intro i hi
  split
  · rename_i h
    rw [mul_one]
    apply mul_le_mul_of_nonneg_left _ (hw i hi)
    simpa only [sq_abs] using pow_le_pow_left₀ ht.le h 2
  · rw [mul_zero, zero_mul]
    exact mul_nonneg (hw i hi) (sq_nonneg _)


/-!
#### Dependence without covariance

Expanding the product of centered variables gives Cov(X,Y) = E\[XY\] − E\[X\]E\[Y\]. Give equal probability to −1, 0 and 1 for X, and set Y = X². Both E\[X\] and E\[X³\] vanish, so the covariance is zero. Yet observing Y = 0 determines X exactly. The two outer outcomes both give Y = 1 and their weights add.

#### Check a variance two ways

A recheck costing 12 with probability 1/4 has mean 3. Averaging squared deviations gives (1/4)81 + (3/4)9 = 27, matching the raw-moment calculation 36 − 9. More generally, the Bernoulli polynomial identity holds for any real p. Interpreting its two coefficients as probabilities requires 0 ≤ p ≤ 1.
-/

/-!
### 4.5 · Conditioning, trees and Bayes' rule

Conditioning on $`B` restricts the sample space and rescales its mass. For $`P(B)>0` define $`P(A\mid B)=P(A\cap B)/P(B)`. Rearrangement gives a multiplication rule that remains useful for dependent events. In a tree, multiply along a path and add over disjoint paths. Every split out of the same node has conditional probabilities summing to one.

Let $`D` indicate a defect and $`A` an alarm. Denote the prevalence by $`p`, the sensitivity by $`s=P(A\mid D)` and the false-alarm probability by $`f=P(A\mid D^c)`. The two paths to an alarm have masses $`sp` and $`f(1-p)`. Thus for positive total alarm probability,

$$`P(D\mid A)=\frac{sp}{sp+f(1-p)}.`

The specificity is $`1-f`. If $`p=0` or $`1`, a branch has zero mass. Its rate can be supplied as a hypothetical mechanism but cannot be estimated from the absent branch.

For a partition $`B_1,\ldots,B_k` with positive probabilities, the denominator generalizes to $`\sum_j P(A\mid B_j)P(B_j)`. Use the actual deployment proportions. A validation set deliberately balanced between defective and sound parts changes the prevalence and usually changes the answer.
-/

/-!
Theorem 4.17. Reversing the conditioning

If the joint mass $`j=sp`, total alarm mass $`q=sp+f(1-p)>0` and the posterior $`r` satisfies $`rq=j`, derive Bayes' formula for $`r`.

Proof. Division by the total mass is legitimate since $`q>0`. Multiply the proposed identity by that mass, then replace $`rq` by $`j` and $`j` by $`sp`. This shows exactly where the conditional definition and the partition of the alarm event enter the calculation.
-/

theorem bayes (j p s f q r : ℝ) (hj : j=s*p)
    (hq : q=s*p+f*(1-p)) (hp : 0 < q) (hr : r*q=j) :
    r=s*p/(s*p+f*(1-p)) := by
  rw [← hq, eq_div_iff hp.ne', hr, hj]

/-!
Example 4.18. The sensor question

In a population of 10,000 parts, 100 are defective. The alarm flags 90 of those and 495 of the remaining parts. Find sensitivity and the fraction of alarms that identify defects.

Solution. Sensitivity uses the 100 defective parts as its denominator and equals $`0.9`. The second fraction uses all 585 alarms. It is $`90/585=2/13`, close to $`15.4\%`. Sound parts produce most alarms because they greatly outnumber defects.
-/

theorem sensor : (90:ℚ)/100=9/10 ∧ (90:ℚ)/(90+495)=2/13 := by
  norm_num

/-!
#### Repeating a measurement

Multiplying a sensitivity by itself requires independence of the two test outcomes conditional on defect status. A persistent scratch that triggers the same optical artifact on each pass would make that assumption doubtful.
-/

/-!
Reading note. Label every conditional denominator. Multiply conditional probabilities along branches, then normalize by the total probability of the evidence.
-/

/-!
Exercise 4.19. When does evidence raise the prior?

For $`0<p<1` and $`q=sp+f(1-p)>0`, prove that $`sp/q>p` exactly when $`s>f`.

Hint. Clear the alarm probability and substitute its two contributions before factoring the difference.

Solution. Multiply by $`q`. The difference $`sp-pq` factors as $`p(1-p)(s-f)`. Since $`p(1-p)` is strictly positive, the sign depends only on the contrast $`s-f`. The conclusion applies to every interior prevalence.
-/

theorem evidence (p s f q : ℝ) (hp : 0 < p) (hu : p < 1)
    (hq : q=s*p+f*(1-p)) (h : 0 < q) :
    p < s*p/q ↔ f < s := by
  have he : s*p-p*q=p*(1-p)*(s-f) := by rw [hq]; ring
  have ht : 0 < p*(1-p) := mul_pos hp (by linarith)
  rw [lt_div_iff₀ h, ← sub_pos, he, mul_pos_iff_of_pos_left ht, sub_pos]

/-!
Exercise 4.20. A quiet result

Using the sensor counts, find the fraction of unflagged parts that are defective.

Hint. Subtract alarms separately from defective and sound totals before forming the denominator for quiet parts.

Solution. Ten of the 100 defective parts escaped detection. Of 9,900 sound parts, 9,405 remained quiet. The conditional denominator is $`10+9405=9415`, giving $`10/9415=2/1883`. The low fraction can coexist with a substantial number of missed defects at high production volumes.
-/

theorem quiet : (100-90:ℚ)/((100-90)+(9900-495))=2/1883 := by
  norm_num


/-!
#### Follow the branches before reversing them

First split the parts by defect status, with probabilities 0.01 and 0.99. Splitting both branches again by alarm gives masses 0.009 and 0.001 for defective parts, then 0.0495 and 0.9405 for sound parts. A missing branch would have zero mass. A proposed alarm rate there could describe a hypothetical mechanism, though the observed conditional ratio would have denominator zero.

#### What a second alarm tells us

The false-alarm rate among sound parts is 495/9900 = 0.05. One alarm raises the defect probability from 0.01 to 2/13. Suppose both passes have the same rates and the alarms are independent conditional on defect status. Among defective parts the chance of two alarms is then 0.9². A persistent optical artifact could defeat that multiplication rule.
-/

/-!
### Chapter review

The same weighted sum can represent an event probability, a long-run cost or a squared error. The following problems combine conditional reasoning and dispersion. In each, identify the population over which you average before calculating.
-/

/-!
Exercise 4.21. The variance hidden by pooling

Two lines have weights $`p,1-p`, means $`a,b` and variances $`u,v`. Show that the pooled second moment minus the squared pooled mean equals $`pu+(1-p)v+p(1-p)(a-b)^2`.

Hint. Recover each line’s second moment from its variance and mean before averaging the two moments.

Solution. Line second moments are $`u+a^2` and $`v+b^2`. Weight these first. Subtract the square of $`pa+(1-p)b` and collect the coefficients of $`a^2,ab,b^2`. They are $`p(1-p),-2p(1-p),p(1-p)`. The resulting between-line term persists even if both within-line variances vanish.
-/

theorem totalVariance (p a b u v : ℝ) :
    p*(u+a^2)+(1-p)*(v+b^2)-(p*a+(1-p)*b)^2 =
      p*u+(1-p)*v+p*(1-p)*(a-b)^2 := by ring

/-!
Exercise 4.22. A decision after an alarm

Inspecting a flagged part costs 4 units and eliminates a possible loss of 30 for a defect. With conditional probability $`r` of a defect, derive the strict break-even inequality and decide for $`r=2/13`.

Hint. Write the expected cost of skipping inspection by weighting the loss by the posterior defect probability.

Solution. With no inspection the expected loss is $`30r`. Inspecting has smaller expected loss precisely when $`4<30r`, or $`r>2/15`. The posterior $`2/13` exceeds that threshold. The conclusion depends on the specified costs and on inspection removing all defect loss.
-/

theorem decision (r : ℝ) :
    (4 < 30*r ↔ 2/15 < r) ∧ (4:ℝ) < 30*(2/13) := by
  constructor
  · constructor <;> intro h <;> linarith
  · norm_num


/-!
#### Inspect or release?

Ten defective parts remain among 9,415 quiet parts. The fraction 10/9415 describes a quiet part, whereas 10/100 describes the chance of missing a defect. For a flagged part the expected saving from inspection is 30(2/13) − 4 = 8/13 cost units. At a posterior probability of 2/15, the two actions have equal expected cost.
-/

end C04

namespace C05

open Finset Filter Topology

/-!
## 5. Sampling distributions

[Read pages 70–81](books/Statistics.pdf#page=70) · [Practice](MathBooks/StatisticsPractice/?chapter=5)

 * [5.1 Counts and sample proportions · 71](books/Statistics.pdf#page=71)
 * [5.2 How a sample mean varies · 75](books/Statistics.pdf#page=75)
 * [Chapter 5 exercises · 78](books/Statistics.pdf#page=78)

Imagine running a line for one hundred parts, recording the number of alarms, then restarting the experiment with another hundred. A histogram of the hundred indicator values inside one run has only two bars. A histogram of the counts across runs can have many. A sampling distribution describes the second experiment.

Two statistics dominate this chapter. A count is built from indicators. A mean is built from measured values. Both examples show how sampling variability depends on sample size and why drawing one hundred records from a single cluster can differ sharply from drawing one record from each of a hundred independent clusters.
-/

/-!
### 5.1 · Counts and sample proportions

Suppose $`n` trials are independent, each has two outcomes, and each has success probability $`p`. A particular ordered string of $`k` successes has probability $`p^k(1-p)^{n-k}`. There are $`\binom nk` choices of their positions. Adding disjoint strings gives the binomial mass

$$`b_n(k)=\binom nk p^k(1-p)^{n-k},\qquad 0\leq k\leq n.`

At $`p=0` and $`p=1` the count is constant. An empty product equals one. With $`n>0` the sample proportion $`\hat p=K/n` takes values on a grid with spacing $`1/n`. The count has mean $`np` and variance $`np(1-p)`, so the proportion has mean $`p` and variance $`p(1-p)/n`. Below we derive the moments directly from the mass function.

Sampling without replacement from $`N` objects with $`M` successes changes the law. Each subset of size $`n` is equally likely in a simple random sample. Counting subsets gives the hypergeometric probability $`\binom{M}{k}\binom{N-M}{n-k}/\binom Nn`. The binomial approximation improves as the sampling fraction becomes small.

For a binomial count, a Normal approximation is most useful when both expected counts are large. To estimate $`P(K\leq k)`, use $`\Phi((k+0.5-np)/\sqrt{np(1-p)})`. The extra half unit assigns the entire bar at $`k` to the event. Exact sums are preferable in sparse or extreme tails.
-/

/-!
Theorem 5.1. Unit mass for every sample size

Prove $`\sum_{k=0}^n b_n(k)=1` for every natural $`n`. The polynomial identity holds for any real $`p`.

Proof. Expand $`(p+(1-p))^n` using the binomial theorem. Its term at index $`k` is exactly $`b_n(k)`. The base of the power is one, so even when $`n=0` the sum is one. Nonnegativity of the terms additionally requires the probability range.
-/

theorem mass (n : ℕ) (p : ℝ) :
    ∑ k ∈ range (n+1), p^k*(1-p)^(n-k)*n.choose k = 1 := by
  rw [← add_pow, show p+(1-p)=1 by ring, one_pow]

/-!
Lemma 5.2. Marking one success

For a function $`g` on counts, prove
$`\sum_{k=0}^{n+1} k b_{n+1}(k)g(k)=(n+1)p\sum_{j=0}^n b_n(j)g(j+1)`.

Proof. The zero term vanishes. Set $`k=j+1`. The factor $`k\binom{n+1}{k}` counts a set of $`k` successful positions with one success marked. Choose that mark first in $`n+1` ways, then choose $`j` other positions in $`\binom nj` ways. Pull out the marked factor $`p`. The proof uses the equivalent natural-number identity before casting to the reals.
-/

theorem marked (n : ℕ) (p : ℝ) (g : ℕ → ℝ) :
    (∑ k ∈ range (n+1+1),
      (k:ℝ)*(p^k*(1-p)^(n+1-k)*(n+1).choose k)*g k) =
    ((n:ℝ)+1)*p * ∑ j ∈ range (n+1),
      (p^j*(1-p)^(n-j)*n.choose j)*g (j+1) := by
  rw [sum_range_succ', mul_sum]
  simp only [Nat.cast_zero, zero_mul, add_zero]
  apply sum_congr rfl
  intro j _
  have h := congrArg (fun t : ℕ => (t:ℝ)) (Nat.add_one_mul_choose_eq n j)
  simp only [Nat.cast_mul, Nat.cast_add,
    Nat.cast_one] at h
  rw [Nat.add_sub_add_right, pow_succ, Nat.cast_add, Nat.cast_one]
  linear_combination -p^j*p*(1-p)^(n-j)*g (j+1) * h

/-!
Theorem 5.3. Binomial expectation

Evaluate $`\sum_{k=0}^{n}k b_n(k)` for all $`n`, including zero.

Proof. With zero trials the only possible count is zero. For a successor size, put $`g(k)=1` in the marking identity. The remaining sum is the total probability for one fewer trial and equals one. This leaves the number of trials times the success probability.
-/

theorem countMean (n : ℕ) (p : ℝ) :
    ∑ k ∈ range (n+1), (k:ℝ)*(p^k*(1-p)^(n-k)*n.choose k)
      = (n:ℝ)*p := by
  cases n with
  | zero => simp
  | succ n =>
    simpa only [mul_one, mass, Nat.cast_succ] using marked n p (fun _ => 1)

/-!
Theorem 5.4. Binomial variance from the raw moment

For $`N=n+1`, prove $`\sum_{k=0}^N k^2 b_N(k)-(Np)^2=Np(1-p)`.

Proof. Apply the marking lemma with $`g(k)=k`. The remaining average is the mean of a count from $`n` trials plus one. Thus $`E[K^2]=Np(np+1)`. Subtract $`N^2p^2` and use $`N=n+1`. This argument needs no division by $`p` or $`1-p`, so both deterministic endpoints survive.
-/

theorem countVariance (n : ℕ) (p : ℝ) :
    (∑ k ∈ range (n+1+1),
      (k:ℝ)^2*(p^k*(1-p)^(n+1-k)*(n+1).choose k)) -
      (((n:ℝ)+1)*p)^2 = ((n:ℝ)+1)*p*(1-p) := by
  have h := marked n p (fun j => (j:ℝ))
  have step (x y : ℝ) : x*y*x = x^2*y := by ring
  simp only [step, Nat.cast_add, Nat.cast_one, mul_add, mul_one] at h
  rw [sum_add_distrib] at h
  have comm (j : ℕ) :
      p^j*(1-p)^(n-j)*n.choose j*(j:ℝ) =
      (j:ℝ)*(p^j*(1-p)^(n-j)*n.choose j) := by ring
  simp_rw [comm] at h
  rw [countMean, mass] at h
  rw [h]
  ring

/-!
Example 5.5. Exactly two flags

If each of five independent checks flags with probability $`1/5`, find the probability of exactly two flags.

Solution. Ten pairs of positions are possible. Each pair requires two flags and three quiet checks. Multiply $`10` by $`(1/5)^2(4/5)^3` to obtain $`128/625=0.2048`. The most likely count need not equal the count in this question.
-/

theorem twoFlags :
    (Nat.choose 5 2:ℚ)*(1/5)^2*(4/5)^3=128/625 := by
  norm_num [Nat.choose]

/-!
#### Stable tail calculations

When computing a small upper tail numerically, adding its masses directly can preserve precision lost by subtracting a rounded CDF from one. For moderate $`n`, consecutive masses obey $`b_n(k+1)/b_n(k)=(n-k)p/((k+1)(1-p))` when $`0<p<1` and $`k<n`. This recurrence also locates where the bars stop increasing.
-/

/-!
Reading note. Check the design before choosing a count law. A sample proportion is a rescaled count. A half-unit continuity correction acts on the count scale.
-/

/-!
Exercise 5.6. A finite lot

A lot of ten contains two defective units. Draw three uniformly without replacement. Compute the probability of exactly one defective unit from the subset formula.

Hint. Choose the defective unit and the two sound units separately, then count all possible triples.

Solution. Choose one of the two defective units and two of the eight sound ones. There are $`2\cdot28=56` favorable subsets and $`\binom{10}{3}=120` subsets in total. The resulting probability is $`7/15`.
-/

theorem finiteLot :
    (Nat.choose 2 1:ℚ)*Nat.choose 8 2/Nat.choose 10 3=7/15 := by
  norm_num [Nat.choose]

/-!
Exercise 5.7. Choosing the corrected boundary

For 100 independent trials with $`p=0.2`, compute the corrected standardized boundary for $`P(K\leq23)`.

Hint. Locate the right edge of the bar centered at 23 before subtracting the expected count.

Solution. The mean is 20 and the variance is $`100(0.2)(0.8)=16`. The event ends at the right edge of the bar centered at 23. Subtract 20 from $`23.5` and divide by four. The answer $`0.875` is the argument to the Normal CDF, not the desired probability itself.
-/

theorem corrected :
    (23.5-100*0.2)/Real.sqrt (100*0.2*0.8)=0.875 := by
  have h : Real.sqrt (100*0.2*0.8) = 4 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr
    norm_num
  rw [h]
  norm_num


/-!
#### The vertical scale matters

For 100 independent checks with flag probability 0.2 the count has mean 20 and standard deviation 4. Each bar has width one, so its height equals its probability mass. The smooth curve is a density. To approximate the probability of at most 23 flags, take the area under that curve to the left of the bar edge at 23.5.

#### Count the feasible successes

From N objects containing M successes, a draw of n distinct objects needs k successes and n − k failures. These counts fit the inventory precisely when max(0, n − (N − M)) ≤ k ≤ min(n, M), with 0 ≤ M, n ≤ N. For a binomial count, standardizing by its deviation requires n > 0 and 0 < p < 1.

#### Mark one success first

With three positions and two successes there are three choices of the successful pair and two choices of the marked member. Choosing the mark first gives three choices, followed by two remaining positions for the other success. Both methods count six marked pairs. Removing the mark changes k to k − 1 only after the zero-success term has vanished.

#### Locate the tallest bar

Dividing consecutive binomial masses cancels the factorials except for (n − k)/(k + 1). The extra success and missing failure contribute p/(1 − p). With five checks and p = 1/5 the first two ratios are 5/4 and 1/2, and the ratios keep decreasing. One flag is the unique mode. With zero checks the count and its variance are both zero.

#### A boundary and its area

Starting with mass 0.8 raised to the hundredth power, multiply the mass at k by (100 − k)/(4(k + 1)) to obtain the next. Summing from 0 through 23 gives about 0.810913. The normal approximation Φ(0.875) gives about 0.809213. The boundary calculation is exact. The two displayed probabilities are rounded numerical evaluations.
-/

/-!
### 5.2 · How a sample mean varies

Let $`X_1,\ldots,X_n` have common mean $`\mu` and variance $`\sigma^2<\infty`. The mean $`\bar X=\sum_iX_i/n` has expectation $`\mu`. Its variance is

$$`\operatorname{Var}(\bar X)=\frac{n\sigma^2+ 2\sum_{i<j}\operatorname{Cov}(X_i,X_j)}{n^2}.`

To derive the numerator, square the sum of centered observations. Each diagonal term contributes $`\sigma^2`, and each unordered pair contributes twice its covariance. For independent observations only the diagonal remains. Thus the standard error is $`\sigma/\sqrt{n}`. This describes variation across repeated samples. It differs from the spread of the individual measurements.

With independent, identically distributed (iid) observations, $`0<\sigma^2<\infty`, the classical central limit theorem (CLT) gives

$$`P\left(\frac{\sqrt n(\bar X-\mu)}{\sigma}\leq z\right) \longrightarrow \Phi(z)`

for each fixed real $`z`. Theorems 5.15 and 5.16 below derive both distributional and threshold forms in Lean. Convergence of the unscaled mean by itself gives no Normal shape. For iid Normal observations the standardized mean is exactly Normal for every positive $`n`. Strong skewness, rare large observations or dependence can spoil a finite-sample approximation.

In applications, ask how many independently selected units there are. A thousand recordings of one machine on one day can share the same calibration offset. Averaging reduces the independent component of error, while the shared component remains.
-/

/-!
Theorem 5.8. Variance with a common covariance

Suppose each pair of distinct observations has covariance $`c`, the marginal variance is $`v` and $`n>0`. Simplify the variance of the mean to $`c+(v-c)/n`.

Proof. There are $`n(n-1)/2` unordered pairs. The factor of two in the expansion gives $`n(n-1)c`. Add the diagonal term $`nv`, then separate $`n^2c` from $`n(v-c)` and divide by $`n^2`. Lean simplifies the variance expression conditional on this covariance model.
-/

theorem sharedVariance (n v c : ℝ) (hn : 0 < n) :
    (n*v+n*(n-1)*c)/n^2=c+(v-c)/n := by
  field_simp
  ring

/-!
Example 5.9. Sixteen readings from one machine

With $`n=16`, $`v=25` and $`c=9`, compute the standard error and compare the variance with its value under independence.

Solution. The common component contributes 9 even after averaging. The remaining variance is $`16/16=1`. The variance is therefore 10 and the standard error is $`\sqrt{10}`. Treating the readings as independent would give variance $`25/16`, far too small. The formal equality for the square root uses this exact radicand.
-/

theorem repeated :
    Real.sqrt (9+(25-9)/16)=Real.sqrt 10 ∧ (25:ℝ)/16<10 := by
  constructor
  · congr 1
    norm_num
  · norm_num

/-!
#### Skewness and waiting times

A Weibull waiting time with positive scale $`\lambda` and shape $`k` has survival probability $`\exp(-(t/\lambda)^k)` for $`t\geq0`. The exponential model is the case $`k=1`. Even if the CLT makes a sample average approximately symmetric, the waiting time of the next customer can remain strongly right-skewed. Use the individual distribution for that prediction.
-/

/-!
Reading note. With equal finite variances, independence gives the square-root reduction in standard error. Concentration concerns the size of the error. The CLT describes its shape after rescaling.
-/

/-!
Exercise 5.10. A conservative design

Under independence with variance 25, Chebyshev gives $`P(|\bar X-\mu|\geq2)\leq25/(4n)`. Find the exact threshold on positive $`n` making the bound at most $`0.05`.

Hint. Replace the decimal target by a fraction and multiply through by the positive sample size.

Solution. Multiply by $`4n>0`. The condition becomes $`25\leq n/5`, so $`n\geq125`. This is a guarantee from one inequality. The actual probability can be smaller, so the design may be conservative.
-/

theorem design (n : ℝ) (hn : 0 < n) :
    25/(4*n) ≤ 1/20 ↔ 125 ≤ n := by
  rw [div_le_iff₀ (by positivity : 0 < 4*n)]
  constructor <;> intro h <;> linarith

/-!
Exercise 5.11. A concentration limit

Let $`e_n` be nonnegative and at most $`C/(n+1)` for every natural $`n`. Prove $`e_n\to0`. Apply this to a fixed-tolerance tail bound with $`C=\sigma^2/t^2`.

Hint. Compare the sequence with zero and a shifted reciprocal sequence, keeping the tolerance fixed.

Solution. The reciprocal sequence $`C/n` tends to zero at infinity. Shifting its index by one preserves the limit. The constant lower bound zero also tends to zero, so squeezing proves the claim. The Lean proof takes the Chebyshev bound as input. This gives convergence in probability without identifying a limiting shape.
-/

theorem concentration (e : ℕ → ℝ) (C : ℝ)
    (lo : ∀ n, 0 ≤ e n) (hi : ∀ n, e n ≤ C/((n:ℝ)+1)) :
    Tendsto e atTop (𝓝 0) := by
  apply squeeze_zero lo hi
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
    (tendsto_const_div_atTop_nhds_zero_nat C).comp
      (tendsto_add_atTop_nat 1)


/-!
#### When the normal law is exact

For independent normal observations, subtract the common mean and divide by the positive standard deviation. Each standardized observation has characteristic function exp(−t²/2). At t/√n the n factors multiply to exp(−t²/2) for every positive n. Uniqueness of characteristic functions therefore gives an exact standard normal law for the standardized mean. The central limit theorem reaches the same law asymptotically under weaker assumptions.

#### How much precision does a machine buy?

With sixteen readings the standard error is √10, about 3.16 units, compared with 5/4 = 1.25 under independence. In Exercise 5.10, suppose instead that independent readings share a common mean and variance 25. At 124 readings the bound 25/496 exceeds 0.05. At 125 it equals 0.05, establishing the first acceptable integer size.
-/

/-!
### Chapter review

Start from a sampling design, construct the statistic and only then approximate its distribution. The following comparisons show what changes when a count becomes a proportion or when observations have a shared source of variation.
-/

/-!
Exercise 5.12. The worst proportion variance

For a positive sample size $`n`, show $`p(1-p)/n\leq1/(4n)`, with equality precisely at $`p=1/2`.

Hint. Complete the square in the numerator and identify the value of p that eliminates the squared term.

Solution. Complete the square to get $`1/4-p(1-p)=(p-1/2)^2`. Division by $`n>0` preserves the bound. Equality forces the square to be zero, hence $`p=1/2`. This supplies a worst-case design value when the success probability is unknown.
-/

theorem worst (n p : ℝ) (hn : 0 < n) :
    p*(1-p)/n ≤ 1/(4*n) ∧ (p*(1-p)/n=1/(4*n) ↔ p=1/2) := by
  rw [show (1:ℝ)/(4*n)=1/4/n by field_simp, div_le_div_iff_of_pos_right hn,
    div_left_inj₀ hn.ne']
  constructor
  · nlinarith [sq_nonneg (p-1/2)]
  · constructor
    · intro h
      have hh : (p-1/2)^2=0 := by nlinarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hh)
    · intro h
      rw [h]
      norm_num

/-!
Exercise 5.13. The cost of ignoring clusters

For a block of $`n>0` readings with individual variance $`v>0` and common correlation $`\rho`, compute the ratio of the actual variance of their mean to the independent benchmark $`v/n`. Set $`c=\rho v`.

Hint. Count the ordered pairs of distinct readings, substitute the common covariance and factor out the marginal variance.

Solution. Insert $`\rho v` for the pair covariance. Factor $`nv` from the numerator of the variance formula. Dividing by $`v/n` cancels the scale and leaves $`1+(n-1)\rho`. For positive correlation this ratio grows with block size, explaining why new independent blocks can be more useful than more readings in one block.
-/

theorem designEffect (n v ρ : ℝ) (hn : 0 < n) (hv : 0 < v) :
    ((n*v+n*(n-1)*(ρ*v))/n^2)/(v/n) = 1+(n-1)*ρ := by
  field_simp

open MeasureTheory ProbabilityTheory
open scoped Real

/-!
#### From the law of a sum to the probability of a threshold

[Read the CLT proof in print](books/Statistics.pdf#page=79)

Lemma 5.14. Changing the normalization

Write s for the sum, m for the mean and d for the standard deviation. For n positive, centering the sample mean and multiplying by √n gives the same value as centering the sum and dividing by √n, with both expressions divided by d.

Proof. Substitute n = (√n)². Distribute the square root and cancel a factor in the first term. In Lean the identity also holds at zero by the convention for division by zero. No statistical meaning is attached to the empty sample.
-/

theorem normalizeMean (n s m d : ℝ) (hn : 0 ≤ n) :
    √n * (s/n - m) / d = (√n)⁻¹ * ((s - n*m)/d) := by
  calc
    _ = √n * (s/(√n)^2 - m) / d := by rw [Real.sq_sqrt hn]
    _ = (√n)⁻¹ * ((s - (√n)^2*m)/d) := by
      by_cases h : √n = 0
      · simp [h]
      by_cases hd : d = 0
      · simp [hd]
      field_simp
    _ = _ := by rw [Real.sq_sqrt hn]

/-!
Theorem 5.15. Central limit theorem for the standardized sample mean

Let the observations be independent and identically distributed real random variables with finite second moment and positive variance. Write m for their expectation and d for their standard deviation. The law of √n times the difference between the sample mean and m, divided by d, converges weakly to the standard Gaussian law.

Proof. Put Wᵢ = (Xᵢ − m)/d. Finite second moment implies integrability. Linearity of integration gives E W₀ = 0. Integrating the square gives Var(X₀)/d² = 1. Applying the same measurable function to each observation preserves independence and equality of laws.

The normalized sum of the Wᵢ converges in distribution to a standard Gaussian by the centered, unit-variance central limit theorem in Mathlib. Its characteristic-function argument uses the expansion at zero with quadratic term −t²/2. Independence raises the characteristic function at t/√n to the nth power, whose limit is exp(−t²/2). The continuity theorem identifies the limiting law. Summing the centered observations and applying Lemma 5.14 gives exactly the statistic in our claim.
-/

set_option maxHeartbeats 500000
theorem sampleMeanCLT {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (h₂ : MemLp (X 0) 2 P) (hv : 0 < Var[X 0; P])
    (hi : iIndepFun X P) (he : ∀ i, IdentDistrib (X i) (X 0) P P) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) *
        ((∑ k ∈ Finset.range n, X k ω) / n - P[X 0]) / √Var[X 0; P])
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) := by
  generalize hd : √Var[X 0; P] = d
  generalize hm : P[X 0] = m
  let W : ℕ → Ω → ℝ := fun k ω ↦ (X k ω - m) / d
  have hInt : Integrable (X 0) P :=
    memLp_one_iff_integrable.mp (h₂.mono_exponent (by simp))
  have hZero : P[W 0] = 0 := by
    dsimp [W]
    rw [← hm]
    rw [integral_div, integral_sub hInt (by simp)]
    simp
  have hOne : P[W 0 ^ 2] = 1 := by
    simp only [W, Pi.pow_apply, div_pow]
    rw [← hd, ← hm, integral_div, ← variance_eq_integral (he 0).aemeasurable_fst,
      Real.sq_sqrt hv.le, div_self hv.ne']
  have hInd : iIndepFun W P :=
    hi.comp (fun _ x ↦ (x - m) / d) (by fun_prop)
  have hLaw (k : ℕ) : IdentDistrib (W k) (W 0) P P :=
    (he k).comp (u := fun x ↦ (x - m) / d) (by fun_prop)
  have hG : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
    HasLaw.id
  have hEq : (fun (n : ℕ) ω ↦ √(n : ℝ) *
        ((∑ k ∈ Finset.range n, X k ω) / n - m) / d) =
      (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, W k ω) := by
    funext n ω
    simp only [W, ← Finset.sum_div, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact normalizeMean _ _ _ _ (by positivity)
  rw [hEq]
  exact tendstoInDistribution_inv_sqrt_mul_sum (X := W) hG hZero hOne hInd hLaw

/-!
Theorem 5.16. Central limit theorem at every real threshold

Under the hypotheses of Theorem 5.15, for every fixed real z the probability that the standardized sample mean is at most z tends to Φ(z), the standard Gaussian mass of the closed half-line ending at z.

Proof. The boundary of this half-line consists of the single point z. The standard Gaussian has a density, so the boundary has probability zero. The continuity-set implication of the portmanteau theorem now converts weak convergence into convergence of the probabilities. Evaluating a pushforward on the half-line gives precisely the event stated in the theorem. No continuity of the finite-sample distributions is required.
-/


theorem centralLimitTheorem {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (h₂ : MemLp (X 0) 2 P) (hv : 0 < Var[X 0; P])
    (hi : iIndepFun X P) (he : ∀ i, IdentDistrib (X i) (X 0) P P)
    (z : ℝ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | √(n : ℝ) *
        ((∑ k ∈ Finset.range n, X k ω) / n - P[X 0]) / √Var[X 0; P] ≤ z})
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Iic z))) := by
  let S : ℕ → Ω → ℝ := fun n ω ↦ √(n : ℝ) *
    ((∑ k ∈ Finset.range n, X k ω) / n - P[X 0]) / √Var[X 0; P]
  have hS : TendstoInDistribution S atTop (id : ℝ → ℝ)
      (fun _ ↦ P) (gaussianReal 0 1) := sampleMeanCLT h₂ hv hi he
  have hb : ((gaussianReal 0 1).map (id : ℝ → ℝ)) (frontier (Set.Iic z)) = 0 := by
    rw [Measure.map_id, frontier_Iic]
    exact (gaussianReal_absolutelyContinuous 0 one_ne_zero) (by simp)
  have lim := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    hS.tendsto (E := Set.Iic z) hb
  have lim' : Tendsto (fun n ↦ (P.map (S n)) (Set.Iic z)) atTop
      (𝓝 ((gaussianReal 0 1) (Set.Iic z))) := by
    simpa only [ProbabilityMeasure.coe_mk, Measure.map_id] using lim
  have event (n : ℕ) : (P.map (S n)) (Set.Iic z) = P {ω | S n ω ≤ z} :=
    Measure.map_apply_of_aemeasurable (hS.forall_aemeasurable n) measurableSet_Iic
  simp_rw [event] at lim'
  exact (ENNReal.tendsto_toReal (measure_ne_top (gaussianReal 0 1) (Set.Iic z))).comp lim'


/-!
#### From an error bound to a limit

Fix a tolerance t > 0. Let e(n) be the probability that the mean of n + 1 independent observations misses their common mean by at least t. With common variance σ², Chebyshev gives e(n) ≤ C/(n + 1), where C = σ²/t². For any ε > 0, taking n + 1 > C/ε makes e(n) < ε. This controls fixed errors without identifying the rescaled distribution.

#### Which correlations are possible?

For n ≥ 2, the variance of a sum cannot be negative, so 1 + (n − 1)ρ ≥ 0. The variance of a pairwise difference is 2v(1 − ρ) ≥ 0. Thus −1/(n − 1) ≤ ρ ≤ 1. The machine’s ρ = 9/25 gives a variance multiplier of 6.4 and precision equivalent to 16/6.4 = 2.5 independent readings. A single reading needs no pairwise correlation.
-/

end C05

namespace C06

/-!
## 6. Confidence, tests and decisions

[Read pages 82–95](books/Statistics.pdf#page=82) · [Practice](MathBooks/StatisticsPractice/?chapter=6)

 * [6.1 Estimating with confidence · 83](books/Statistics.pdf#page=83)
 * [6.2 Testing a proposed value · 86](books/Statistics.pdf#page=86)
 * [6.3 What a small p-value leaves unresolved · 89](books/Statistics.pdf#page=89)
 * [6.4 Power and the cost of a decision · 92](books/Statistics.pdf#page=92)
 * [Chapter 6 exercises · 94](books/Statistics.pdf#page=94)

A clock manufacturer calibrates a new production line. Positive errors mean that the clock runs ahead. On 100 independently sampled units the mean error after one hour is $`1.2` milliseconds. A long record of measurements suggests a standard deviation of $`4` milliseconds. Would another sample give exactly the same mean? Would a customer notice the difference? Should the company stop the line?

These questions require different calculations. We begin with the uncertainty of an estimate, invert that calculation to test a proposed value, then examine the consequences of searching for a small $`p`-value. Finally we choose between decisions by making the costs of errors explicit.
-/

/-!
### 6.1 · Estimating with confidence

Let $`\mu` be the population mean. Its estimator $`\bar X` varies from sample to sample. Under independent sampling from a normal population with known standard deviation $`\sigma>0`, the standard error is $`s_0=\sigma/\sqrt{n}` and the pivot $`Z=(\bar X-\mu)/s_0` has the standard normal law. A pivot has a distribution that does not depend on the unknown parameter. For iid observations with positive finite variance, Section 5.2 gives an asymptotic approximation. Its accuracy depends on the distribution and sample size.

Write $`\Phi` for the standard normal distribution function, and choose $`z` with $`\Phi(z)=1-\alpha/2`. Symmetry places probability $`\alpha/2` in each tail beyond $`\pm z`. The event $`|Z|\le z` therefore has probability $`1-\alpha`. Solving its two inequalities for $`\mu` gives the interval

$$`[\,\bar X-zs_0,\ \bar X+zs_0\,].`

Before sampling, the endpoints are random. After sampling, the reported interval either contains the fixed $`\mu` or misses it. Coverage describes the long-run success rate of the procedure, including the sampling design and any selection rules.

The margin of error is $`m=z\sigma/\sqrt n`. To achieve $`m\le d` for a desired $`d>0`, plan for at least $`(z\sigma/d)^2` units, rounding up. A narrower interval costs data. A larger confidence level costs width. Neither protects against a clock used as an incorrect reference standard.
-/

/-!
Theorem 6.1. From a pivot to an interval

For a realized mean $`x`, proposed value $`u`, standard error $`s>0` and cutoff $`z`, prove $`|(x-u)/s|\le z` exactly when $`x-zs\le u\le x+zs`.

Proof. Take the absolute value of the numerator and divide by $`s`, which is positive. Multiplication by $`s` preserves the inequality. The resulting bound $`|x-u|\le zs` is equivalent to $`-zs\le x-u\le zs`. Subtract $`x`, multiply by $`-1`, and put the endpoints in increasing order. Every step is reversible. This identity supplies the algebraic part of the coverage argument.
-/

theorem pivotInterval (x u s z : ℝ) (hs : 0 < s) :
    |(x - u) / s| ≤ z ↔ x - z * s ≤ u ∧ u ≤ x + z * s := by
  rw [abs_div, abs_of_pos hs, div_le_iff₀ hs, abs_le]
  constructor
  · rintro ⟨hl, hr⟩
    constructor <;> linarith
  · rintro ⟨hl, hr⟩
    constructor <;> linarith

/-!
Example 6.2. Clock calibration

Take the historical standard deviation as known. Use $`z=1.96` as a rounded $`95\%` cutoff. Compute both endpoints for the opening sample, in milliseconds.

Solution. The standard error is $`4/\sqrt{100}=0.4` ms, so the margin is $`1.96(0.4)=0.784` ms. Subtract and add it to $`1.2` to obtain $`[0.416,1.984]` ms. This bounds the mean error at the stated confidence level, subject to rounding and the model. Individual clocks can have errors far outside this interval.
-/

theorem clockInterval :
    (1.2 : ℝ) - 1.96 * (4 / Real.sqrt 100) = 0.416 ∧
    (1.2 : ℝ) + 1.96 * (4 / Real.sqrt 100) = 1.984 := by
  have h : Real.sqrt 100 = 10 := by
    exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2
      (by norm_num)
  rw [h]
  norm_num

/-!
#### What if the historical spread is uncertain?

If the only estimate of spread comes from the current sample, use the Student procedure in Chapter 7 under its assumptions. Chapter 16 uses the empirical distribution as a model for resampling. That approach can estimate sampling variability for statistics whose standard errors are awkward to derive. It also reproduces systematic omissions in the original sample.
-/

/-!
Reading note. Confidence attaches to a repeated procedure. The pivotal event determines the endpoints, and the sample size controls the margin through a square root.
-/

/-!
Exercise 6.3. A precision budget

For positive target $`d`, positive real sample size parameter $`n` and nonnegative product $`a=z\sigma`, prove that $`a/\sqrt n\le d` holds if and only if $`(a/d)^2\le n`.

Hint. Isolate the square root of the sample size and check that both sides are nonnegative before squaring.

Solution. Move $`\sqrt n` across the inequality and divide by $`d`. This gives $`a/d\le\sqrt n`. Both sides are nonnegative, so squaring preserves and reflects order. The right side squared is $`n`. Round the bound up and take at least one observation, even when the multiplier vanishes.
-/

theorem requiredSize (a d n : ℝ) (ha : 0 ≤ a)
    (hd : 0 < d) (hn : 0 < n) :
    a / Real.sqrt n ≤ d ↔ (a / d) ^ 2 ≤ n := by
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hn), mul_comm d]
  have h := sq_le_sq₀ (div_nonneg ha hd.le) (Real.sqrt_nonneg n)
  rw [Real.sq_sqrt hn.le, div_le_iff₀ hd] at h
  exact h.symm

/-!
Exercise 6.4. An integer boundary

The clock team wants a margin at most $`0.5` ms with the same $`z` and $`\sigma`. Prove that $`246` units achieve the goal and $`245` fail.

Hint. Compare the exact squared planning threshold with both candidate integers before rounding any standard errors.

Solution. The real lower bound is $`(1.96\cdot 4/0.5)^2=245.8624`. The previous equivalence gives both conclusions without rounding any square roots. Rounding the planning bound down would miss the promised precision even though a displayed margin rounded to a single decimal could look adequate.
-/

theorem clockBudget :
    1.96 * 4 / Real.sqrt 246 ≤ 0.5 ∧
    ¬ 1.96 * 4 / Real.sqrt 245 ≤ 0.5 := by
  rw [requiredSize _ _ _ (by norm_num) (by norm_num) (by norm_num),
      requiredSize _ _ _ (by norm_num) (by norm_num) (by norm_num)]
  norm_num


/-!
#### What the clock diagram assumes

The interval describes the mean error after one hour for a sample of 100 independent clocks. Its nominal 95% level treats the historical spread of 4 milliseconds as known and uses a normal sampling law. If the spread must be estimated from these same clocks, the reference distribution changes. Section 7.1 explains how the estimated denominator enters the calculation.

#### Hold the mean fixed

Imagine a true mean of 1 millisecond and repeated intervals with margin 0.784. Samples centered at 0.4 and 1.2 cover that mean, while a sample centered at 2.0 misses it. With 0 < α < 1 the normal pivot supplies the coverage probability. Theorem 6.1 converts its event into an interval. Under the iid assumptions in Section 5.2 that probability is approached as sample size grows.

#### How close is the rounded cutoff?

Under the exact standard normal law, symmetry gives coverage 2Φ(1.96) − 1, approximately 0.950004. The small departure from 0.95 comes from rounding the quantile. The observed interval \[0.416, 1.984\] milliseconds is one outcome of the procedure. Its half-width is 0.784 milliseconds, which is almost twice the standard error of the mean.
-/

/-!
### 6.2 · Testing a proposed value

Suppose the clock team asks whether the line has any systematic error. The null hypothesis is $`H_0:\mu=0` and the two-sided alternative is $`H_1:\mu\ne0`. For a general null value $`\mu_0`, the test statistic is $`z_{\rm obs}=(\bar x-\mu_0)/s_0`. Under the known-spread normal model, this statistic before observation has a standard normal distribution if $`H_0` holds.

A $`p`-value measures the probability, computed under the null model, of a statistic at least as unfavorable to the null as the observed one. In the two-sided case, distance from zero sets the ordering. For the upper-sided alternative $`\mu>\mu_0`, large positive values count instead. The two formulas are

$$`p_{\rm two}=2[1-\Phi(|z_{\rm obs}|)],\qquad p_{\rm upper}=1-\Phi(z_{\rm obs}).`

Choose the direction before seeing the sample. Otherwise the direction itself becomes a selection step.

A level $`\alpha` sets a long-run false rejection budget. A common rule rejects when $`p\le\alpha`. When discussing exact inversion of a closed interval we use strict rejection outside its endpoints, so equality stays in the interval. These conventions give equal rejection probabilities under a continuous null but can differ for discrete statistics. The observed $`p`-value conveys more detail than a binary decision. It supplies neither the probability of $`H_0` given these data nor the size of the discrepancy in physical units.
-/

/-!
Theorem 6.5. Inverting a two-sided test

For positive standard error $`s`, show that $`|(x-u)/s|>z` holds exactly when $`u` lies strictly outside $`[x-zs,x+zs]`.

Proof. Negate the acceptance equivalence proved in Section 6.1. Failure of the conjunction of two weak bounds means that the lower bound fails or the upper bound fails. These failures are precisely the two strict inequalities in the claim. Using the same standard error and cutoff on both sides is essential.
-/

theorem testInversion (x u s z : ℝ) (hs : 0 < s) :
    z < |(x - u) / s| ↔ u < x - z * s ∨ x + z * s < u := by
  rw [← not_le, pivotInterval x u s z hs]
  simp only [not_and_or, not_le]

/-!
Example 6.6. Two null values for one clock line

Calculate the absolute standardized discrepancies for $`\mu_0=0` and $`\mu_0=1` ms. Compare each to $`1.96` with the standard error $`0.4` ms.

Solution. The first discrepancy is $`1.2/0.4=3`. The second is $`0.2/0.4=0.5`. Only the first exceeds the cutoff. The same data are incompatible with exact centering at this level yet quite compatible with an offset of one millisecond. Both decisions agree with the reported interval.
-/

theorem clockTests :
    |((1.2 : ℝ) - 0) / 0.4| = 3 ∧ (1.96 : ℝ) < 3 ∧
    |((1.2 : ℝ) - 1) / 0.4| = 0.5 ∧ (0.5 : ℝ) < 1.96 := by
  norm_num

/-!
#### A discrete reference distribution

In a randomization test, a finite collection of assignments can supply a null distribution. Give each equally likely assignment its weight $`1/M` and count ties as extreme. A $`p`-value then lies on a grid. If the observed assignment is included, at least one assignment is as extreme as itself.
-/

/-!
Reading note. Select the null, direction and ordering of evidence before looking at the data. A closed confidence interval collects values retained by the matching strict two-sided test.
-/

/-!
Exercise 6.7. Direction can change a decision

For an observed positive statistic suppose the symmetric continuous null gives upper-tail probability $`0.032`. Determine the two-sided probability and both decisions at $`0.05`.

Hint. Reflect the observed statistic across zero and identify the disjoint tail of equal probability.

Solution. The opposite tail has the same probability and is disjoint from the first. Doubling yields $`0.064`. A prespecified upper-tail test rejects, while the two-sided test retains the null. The arithmetic uses the supplied tail probability, so it does not depend on numerical integration of a density.
-/

theorem directionChoice :
    (2 : ℝ) * 0.032 = 0.064 ∧
    (0.032 : ℝ) < 0.05 ∧ (0.05 : ℝ) < 0.064 := by
  norm_num

/-!
Exercise 6.8. Resolution of an exact test

There are $`M>0` equally probable assignments. If at least one assignment counts toward the tail and $`M<20`, prove that the tail proportion exceeds $`0.05`.

Hint. Start with the smallest possible positive tail count and compare its proportion with one twentieth.

Solution. Write the tail count as $`k\ge1`. Since $`0.05 M<1\le k`, dividing by $`M` gives the strict inequality. Thus even a uniquely most extreme observation does not suffice at this level. The proof covers all real weights satisfying the stated bounds, hence integer counts as well.
-/

theorem resolution (M k : ℝ) (hM : 0 < M) (hu : M < 20)
    (hk : 1 ≤ k) : 0.05 < k / M := by
  apply (lt_div_iff₀ hM).2
  linarith


/-!
#### Which tail contains the evidence?

The planning inequality gives 245 < 245.8624 < 246, so the first admissible integer is 246. To test a proposed mean, let z be the observed standardized difference. A lower alternative uses Φ(z), an upper alternative uses 1 − Φ(z), and a two-sided alternative doubles the smaller tail. Choose the alternative before calculating z.

#### Test a clock at the endpoint

At the lower endpoint 0.416, the standardized discrepancy is (1.2 − 0.416)/0.4 = 1.96. A rule requiring a strict excess retains this value. Negating the two simultaneous endpoint inequalities allows either endpoint to fail. For the proposed means 0 and 1 millisecond the approximate two-sided p-values are 0.0027 and 0.6171, respectively.

#### The first attainable 5% tail

An exact enumeration includes the observed assignment, so its integer tail count k satisfies 1 ≤ k ≤ M. The lower bound alone gives k/M ≥ 1/M. At M = 20 and k = 1 the p-value equals 0.05 exactly. A rule using p ≤ 0.05 rejects, while a rule using p < 0.05 retains the null.
-/

/-!
### 6.3 · What a small p-value leaves unresolved

The production team records timing at ten temperatures, looks at each separately and reports only the most significant result. Even if every null is true, the probability of some rejection can be much larger than the error rate of one test. For $`m` independent tests with exact false rejection probability $`\alpha`, multiply the probabilities of no rejection and take the complement to get $`1-(1-\alpha)^m`.

Independence is often implausible when the same clocks appear at many temperatures. The union bound gives a different route. Every outcome in the union of rejection events is counted at least once by the sum of their indicators. Averaging this pointwise inequality yields

$$`\Pr\!\left(\bigcup_{j=1}^{m} A_j\right)\le \sum_{j=1}^{m}\Pr(A_j).`

The Bonferroni rule budgets $`\alpha/m` for each of $`m` planned tests. Summing only over true nulls already bounds the probability of any false rejection by $`\alpha`.

Report the entire family, the choice of primary outcome and any exploratory analyses. An impressive statistic may come from an effect too small to matter. A large $`p`-value can come from poor precision. Compare an interval with a prespecified range of tolerable effects. If that interval spans meaningful harm and meaningful benefit, a decision of no detectable effect leaves both possibilities alive. Repeated observations from one clock also cannot substitute for random selection of many clocks.
-/

/-!
Theorem 6.9. A finite error budget

For a nonempty finite set $`J` of tests, suppose each assigned error probability $`p_j` is at most $`\alpha/|J|`. Prove $`\sum_{j\in J}p_j\le\alpha`.

Proof. Replace each summand by its common upper bound. The sum of that constant is the number of terms times the constant, or $`|J|(\alpha/|J|)`. Nonemptiness allows cancellation of $`|J|`. For $`t` true nulls among $`m>0` tests the union bound gives $`t\alpha/m\le\alpha`. If $`t=0` the union is empty. Lean checks the sum for nonempty sets.
-/

theorem finiteBudget {ι : Type} (J : Finset ι) (p : ι → ℝ)
    (a : ℝ) (hne : J.Nonempty)
    (h : ∀ j ∈ J, p j ≤ a / J.card) : ∑ j ∈ J, p j ≤ a := by
  have hc : (J.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hne).ne'
  calc
    _ ≤ ∑ _j ∈ J, a / (J.card : ℝ) := Finset.sum_le_sum h
    _ = a := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp

/-!
Example 6.10. Ten opportunities for a false alarm

Under the independent all-null model with $`5\%` size per test, bound the chance of at least one rejection between $`40\%` and $`41\%`.

Solution. Each null survives with probability $`0.95`. By independence the chance that all survive is $`0.95^{10}`. Subtract from one and compare the result with the proposed bounds using exact decimals. A claim of only a $`5\%` false alarm rate for the search would be misleading.
-/

theorem tenSearches :
    (0.4 : ℝ) < 1 - 0.95 ^ 10 ∧ (1 : ℝ) - 0.95 ^ 10 < 0.41 := by
  norm_num

/-!
#### Separating exploration from confirmation

Use exploratory units to choose hypotheses and a genuinely independent sample for the final test. Conditional on the initial choice, a valid test on untouched data can retain its planned size. Repeatedly examining the confirmation data to improve the hypothesis destroys that reasoning.
-/

/-!
Reading note. Multiplicity changes the question from a single rejection to a union of events. A scientific interpretation also needs an effect scale, a design and a complete account of the search.
-/

/-!
Exercise 6.11. Two dependent alarms

Two alarms have null probabilities $`a` and $`b`, and overlap probability $`c\ge0`. If $`a\le0.02` and $`b\le0.03`, bound the probability of their union.

Hint. Write the union as the sum of the two margins minus their overlap.

Solution. The union has probability $`a+b-c`, since outcomes in both alarms were counted twice. Subtracting a nonnegative amount can only decrease the sum. The two budgets add to $`0.05`. This calculation permits perfectly coincident alarms whenever their actual probabilities agree.
-/

theorem dependentPair (a b c : ℝ)
    (ha : a ≤ 0.02) (hb : b ≤ 0.03) (hc : 0 ≤ c) :
    a + b - c ≤ 0.05 := by
  linarith

/-!
Exercise 6.12. Significant yet within tolerance

For a mean offset estimate $`0.12` ms with margin $`0.03` ms, show that the full interval excludes zero and lies within the engineering tolerance $`[-0.2,0.2]`.

Hint. Check the lower endpoint against zero and the upper endpoint against the positive tolerance.

Solution. Any covered value is at least $`0.09` and at most $`0.15` ms. The lower bound is positive and the upper bound is below $`0.2`. Thus every value retained by this interval meets the specified mean tolerance. An individual-unit tolerance would require additional information about the spread.
-/

theorem tolerance (u : ℝ) (hl : 0.12 - 0.03 ≤ u)
    (hu : u ≤ 0.12 + 0.03) :
    0 < u ∧ -0.2 ≤ u ∧ u ≤ 0.2 := by
  constructor
  · linarith
  · constructor <;> linarith


/-!
#### Count false rejections one outcome at a time

For each outcome, let R count rejections of true nulls. The indicator of any false rejection is at most R, even when several tests reject together. Taking expectations bounds the chance of any false rejection by the sum of their probabilities. With ten tests and only six true nulls, a budget of 0.005 each bounds that chance by 0.03.

#### What dependence can change

Ten independent tests of size 0.05 under true nulls give a chance near 0.4013 of some rejection. Ten copies of the same rejection event give 0.05. The union bound of 0.50 covers both cases. For the two-alarm example, disjoint alarms of probabilities 0.02 and 0.03 attain 0.05, whereas two identical 0.02 alarms have union probability 0.02.
-/

/-!
### 6.4 · Power and the cost of a decision

Suppose the line stops when the measured mean is too high. A Type I error stops a correctly centered line. A Type II error misses a specified harmful offset $`\delta>0`. Write $`\alpha` for the rejection probability at zero and $`\beta(\delta)` for the miss probability at $`\delta`. The power at $`\delta` is $`1-\beta(\delta)`. Power depends on the alternative, so reporting a single number requires naming the effect used.

With known normal standard error $`s`, reject when $`\bar X>cs` for $`c=\Phi^{-1}(1-\alpha)`. At true offset $`\delta`, subtract $`\delta` from both sides and divide by $`s`. The probability of stopping is

$$`1-\Phi(c-\delta/s).`

A larger sample shrinks $`s` and raises power at a fixed positive offset. A stricter false alarm budget increases $`c` and reduces power, all else equal. For desired power at least $`1-\beta`, the normal planning inequality is $`\delta/s\ge c+\Phi^{-1}(1-\beta)` by symmetry and monotonicity.

To compare rules, suppose a fraction $`\pi` of lines have the target offset and all other lines are centered. Assign costs $`A` to false stops and $`B` to misses. With zero cost for correct decisions, expected cost per line is $`(1-\pi)A\alpha+\pi B\beta`. The mixing fraction is a planning input. The test alone does not estimate it.
-/

/-!
Theorem 6.13. Comparing rejection thresholds

At positive offset $`\delta` and fixed cutoff $`c`, show that $`0<s_1<s_2` implies $`c-\delta/s_1<c-\delta/s_2`.

Proof. Clear the two positive denominators when comparing the ratios. The inequality $`\delta s_1<\delta s_2` holds because $`\delta` is positive. Subtract the ordered ratios from $`c` to reverse the comparison. The strictly increasing normal distribution function then assigns a smaller miss probability to the more precise design.
-/

theorem powerOrder (d c s₁ s₂ : ℝ) (hd : 0 < d)
    (hs : 0 < s₁) (hlt : s₁ < s₂) :
    c - d / s₁ < c - d / s₂ := by
  apply sub_lt_sub_left
  exact (div_lt_div_iff₀ (hs.trans hlt) hs).2
    (mul_lt_mul_of_pos_left hlt hd)

/-!
Example 6.14. Expected mistakes across production lines

Of 1,000 lines, 900 are centered and 100 have the harmful offset. The rule has $`\alpha=0.02` and power $`0.9` there. Compute expected false stops and misses.

Solution. Multiply the number centered by the false stop probability to obtain $`900(0.02)=18`. The miss rate among offset lines is $`1-0.9=0.1`, so $`100(0.1)=10` misses are expected. These are averages across repeated applications. A single batch need not realize exactly either count.
-/

theorem expectedMistakes :
    (900 : ℝ) * 0.02 = 18 ∧ (100 : ℝ) * (1 - 0.9) = 10 := by
  norm_num

/-!
#### Different costs can reverse a ranking

A small reduction in misses can justify many additional false stops if a missed defect is very costly. If the mix of lines is unknown, compare costs across a range of $`\pi`. The cost difference is affine in $`\pi`, so its extrema on a closed interval occur at the endpoints.
-/

/-!
Reading note. Power describes detection at an explicit alternative. The operating point trades false alarms against misses, and the costs of both errors depend on the population mix.
-/

/-!
Exercise 6.15. Choosing a rule by expected cost

At prevalence $`0.1`, take false stop cost $`1` and miss cost $`10`. Compare rules with $`(\alpha,\beta)` equal to $`(0.02,0.10)` and $`(0.05,0.05)`.

Hint. Weight false stops by the centered share and misses by the shifted share before applying their respective costs.

Solution. The first rule costs $`0.9(0.02)+0.1(10)(0.10)=0.118` per line. The second costs $`0.9(0.05)+0.1(10)(0.05)=0.095`. The second rule costs less under these assumptions despite the larger false rejection probability. This ranking excludes any difference in measurement costs.
-/

theorem costComparison :
    (0.9 : ℝ) * 0.05 + 0.1 * 10 * 0.05 <
    0.9 * 0.02 + 0.1 * 10 * 0.10 := by
  norm_num

/-!
Exercise 6.16. Locating the crossover

With the same costs and rules, determine exactly when the second rule has lower expected cost as prevalence $`p` varies from zero to one.

Hint. Subtract the first rule’s cost from the second’s and collect the coefficient of prevalence.

Solution. Subtract the first cost from the second. The additional false stop cost is $`0.03(1-p)` and the savings on misses are $`0.5p`. The second rule wins when $`0.03<0.53p`, or $`p>3/53`. This algebraic equivalence holds for all real $`p`, with a frequency interpretation on the unit interval.
-/

theorem costThreshold (p : ℝ) :
    (1 - p) * 0.05 + p * 10 * 0.05 <
      (1 - p) * 0.02 + p * 10 * 0.10 ↔ 3 / 53 < p := by
  constructor <;> intro h <;> linarith


/-!
#### Decide when to stop the line

The interval \[0.09, 0.15\] excludes zero while lying wholly within the tolerance from −0.2 to 0.2 milliseconds. Suppose instead that stopping is required for a harmful positive offset δ. Under that alternative the sample mean is normal with mean δ and standard error s. Achieving the desired power requires Φ(c − δ/s) ≤ β. Increasing δ/s moves the threshold left and makes misses less likely.

#### Complete the expected outcomes

Among the 900 centered lines, expect 18 false stops and 882 correct continuations. Among the 100 shifted lines, expect 90 correct stops and 10 misses. For a fixed positive shift, greater precision lowers the standardized miss threshold. The standard normal density is positive on every interval of positive length, so lowering that threshold strictly reduces the miss probability.
-/

/-!
### Chapter review

Estimation, testing and decision rules share a sampling distribution but use it differently. For each of the following design problems, identify which uncertainty can be reduced by taking more observations and which constraint comes from the measurement process.
-/

/-!
Exercise 6.17. Allowing for a bounded calibration bias

Suppose the sampling error obeys $`|x-(u+b)|\le m`, where $`u` is the target and $`|b|\le B` is an unknown bias. Show that $`[x-(m+B),x+(m+B)]` contains $`u`.

Hint. Express the error relative to the target as the sum of sampling error and calibration bias.

Solution. The measurement estimates $`u+b`. Its lower and upper limits are $`x-m` and $`x+m`. Subtract $`b` from both, allowing the unfavorable sign at each endpoint. The lower limit can move down by at most $`B`, and the upper limit can move up by at most $`B`. Even as $`m` tends to zero, this guarantee retains uncertainty from the bias.
-/

theorem biasEnvelope (x u b m B : ℝ)
    (hm : |x - (u + b)| ≤ m) (hb : |b| ≤ B) :
    x - (m + B) ≤ u ∧ u ≤ x + (m + B) := by
  obtain ⟨hm₁, hm₂⟩ := abs_le.mp hm
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb
  constructor <;> linarith

/-!
Exercise 6.18. Meeting two planning requirements

For $`\sigma,d,\delta,n>0` and $`z,c,q\ge0`, prove that margin $`z\sigma/\sqrt n\le d` and power requirement $`(c+q)\sigma/\sqrt n\le\delta` hold together exactly when $`n` reaches the larger of the two sample size bounds.

Hint. Apply the precision equivalence separately to each requirement using the appropriate multiplier and target.

Solution. Use the precision equivalence first with multiplier $`z\sigma` and tolerance $`d`. Then use it with multiplier $`(c+q)\sigma` and tolerance $`\delta`. For an integer design, round the larger bound up and take at least one unit. If both multipliers vanish, every positive real size works and there is no least positive real size. For a one-sided normal test, $`q=\Phi^{-1}(1-\beta)` is nonnegative when the desired power $`1-\beta` is at least one half.
-/

theorem jointDesign (σ d δ n z c q : ℝ)
    (hs : 0 < σ) (hd : 0 < d) (he : 0 < δ) (hn : 0 < n)
    (hz : 0 ≤ z) (hc : 0 ≤ c) (hq : 0 ≤ q) :
    (z * σ / Real.sqrt n ≤ d ∧ (c + q) * σ / Real.sqrt n ≤ δ) ↔
      max ((z * σ / d) ^ 2) (((c + q) * σ / δ) ^ 2) ≤ n := by
  rw [requiredSize _ _ _ (mul_nonneg hz hs.le) hd hn,
      requiredSize _ _ _ (mul_nonneg (add_nonneg hc hq) hs.le) he hn,
      max_le_iff]


/-!
#### A crossing of two costs

At prevalence p the first rule costs 0.02 + 0.98p per line and the second costs 0.05 + 0.45p. Their difference, second minus first, is 0.03 − 0.53p. It vanishes at 3/53. At p = 0.1 the costs are 0.118 and 0.095, so the second rule saves an expected 23 cost units per thousand lines.

#### A limit to what more clocks can fix

Allow a calibration bias of up to 0.2 milliseconds in either direction. Starting at 1.2 with a sampling margin of 0.784 gives a total allowance of 0.984 and an interval \[0.216, 2.184\]. More clocks can shrink the sampling margin. Even a perfectly measured production average would leave the possible true mean between 1.0 and 1.4 if the measured average were 1.2.
-/

end C06

namespace C07

/-!
## 7. Comparing means and spreads

[Read pages 96–126](books/Statistics.pdf#page=96) · [Practice](MathBooks/StatisticsPractice/?chapter=7)

 * [7.1 One mean and matched pairs · 97](books/Statistics.pdf#page=97)
 * [7.2 Independent groups and the Welch procedure · 101](books/Statistics.pdf#page=101)
 * [7.3 Spread, robustness and planning · 104](books/Statistics.pdf#page=104)
 * [Chapter 7 exercises · 106](books/Statistics.pdf#page=106)
 * [7.4 Where the reference laws come from · 109](books/Statistics.pdf#page=109)
 * [7.5 Why the divisor is one less · 123](books/Statistics.pdf#page=123)

Five devices run the same task under an old scheduler and a new one. The reductions in running time, measured as old minus new, are $`1,2,2,3,2` milliseconds. Is there evidence of an improvement? A device may be slow under both schedulers. Pairing controls for a shared device effect. Estimate the variability of the five differences before deciding whether the design improved precision.

This chapter replaces a known population spread with a sample estimate. We work first with the five differences, then change the design to two independent groups. We finish by investigating spread itself and by asking how many measurements each group deserves.
-/

/-!
### 7.1 · One mean and matched pairs

For independent observations $`X_1,\ldots,X_n` with $`n\ge2`, estimate the variance using

$$`S^2=\frac{1}{n-1}\sum_{i=1}^{n}(X_i-\bar X)^2.`

The centered observations sum to zero. Once $`n-1` deviations are known, the last is determined. In the normal sampling model, the corresponding residual sum of squares divided by the population variance has a chi-square distribution with $`n-1` degrees of freedom, independent of $`\bar X`.

If the population is normal with positive variance, then $`T=(\bar X-\mu)/(S/\sqrt n)` has Student's $`t` distribution with $`\nu=n-1` degrees of freedom. This reference law describes a standard normal variable divided by the square root of an independent chi-square variable divided by its degrees of freedom. The extra randomness in the denominator produces heavier tails. Write $`t_{\nu,q}` for the $`q` quantile. The equal-tail confidence interval is

$$`\bar x\ \pm\ t_{\nu,1-\alpha/2}\frac{s}{\sqrt n}.`

Test $`H_0:\mu=\mu_0` by substituting $`\mu_0` in the statistic and comparing with the corresponding tails. Require $`s>0` for this calculation.

For matched pairs use $`D_i=X_i-Y_i` as one observation. The independence assumption concerns different pairs. The shape to inspect is that of the differences. With only five pairs, a severe outlier or selection bias can dominate the result. A comparison in a fixed order can also mix a scheduler effect with a warm cache. Randomizing order within each pair helps separate these effects.
-/

/-!
Theorem 7.1. Spread from all pairwise differences

Let $`I` be a finite index set and let $`u_i=x_i-\bar x` denote centered observations with $`\sum_i u_i=0`. Show that

$$`\sum_{i\in I}\sum_{j\in I}(u_i-u_j)^2 =2|I|\sum_{i\in I}u_i^2.`

Proof. Expand the square for a fixed $`i`. The inner sum of the cross terms is $`2u_i\sum_j u_j=0`. The inner sum reduces to $`|I|u_i^2+\sum_j u_j^2`. Summing this over $`i` gives two identical terms. Because $`u_i-u_j=x_i-x_j`, the identity recovers the sample variance directly from the ordered pairwise differences by dividing their squared sum by $`2n(n-1)` for $`n=|I|\ge2`.
-/

theorem pairwiseSpread {ι : Type} (I : Finset ι) (u : ι → ℝ)
    (h : ∑ i ∈ I, u i = 0) :
    (∑ i ∈ I, ∑ j ∈ I, (u i - u j) ^ 2) =
      2 * I.card * ∑ i ∈ I, (u i) ^ 2 := by
  calc
    _ = ∑ i ∈ I, (I.card * (u i) ^ 2 + ∑ j ∈ I, (u j) ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      calc
        _ = ∑ j ∈ I, ((u i) ^ 2 - 2 * u i * u j + (u j) ^ 2) := by
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
              ← Finset.mul_sum, h, Finset.sum_const, nsmul_eq_mul]
          ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          nsmul_eq_mul]
      ring

/-!
Example 7.2. Five paired runs

For the five reductions in the opening, find the sample mean and sample variance. Compute $`t^2` for the null of zero improvement and compare it with $`2.776^2`, using the rounded two-sided $`5\%` cutoff for four degrees of freedom.

Solution. The five values sum to $`10`, so their mean is $`2` ms. The deviations are $`-1,0,0,1,0`, with sum of squares $`2`. Dividing by $`4` gives $`s^2=0.5` in squared milliseconds. The squared statistic is $`2^2/(0.5/5)=40`, above the squared cutoff. This nominal rejection relies heavily on the assumed model for five pairs.
-/

theorem pairedRuns :
    ((1 : ℝ) + 2 + 2 + 3 + 2) / 5 = 2 ∧
    ((1 - 2 : ℝ) ^ 2 + 3 * (2 - 2) ^ 2 + (3 - 2) ^ 2) / 4 = 0.5 ∧
    (2 : ℝ) ^ 2 / (0.5 / 5) = 40 ∧ (2.776 : ℝ) ^ 2 < 40 := by
  norm_num

/-!
#### What the denominator estimates

For independent observations with common mean $`\mu` and variance $`\sigma^2`, each difference $`X_i-X_j` with $`i\ne j` has mean zero and variance $`2\sigma^2`. Thus each off-diagonal squared difference has expectation $`2\sigma^2`. The $`n` diagonal differences vanish. Taking expectations in the pairwise identity gives $`n(n-1)2\sigma^2` for the sum on the left. Dividing by $`2n(n-1)` gives $`E(S^2)=\sigma^2`. See [Theorem 7.30](books/Statistics.pdf#page=125) for a second proof under finite variance, without normality.
-/

/-!
Reading note. When spread is estimated, use the reference law appropriate to the denominator. In a paired design the sample size counts independent pairs and the variance belongs to the differences.
-/

/-!
Exercise 7.3. Why pairing can help

Let $`u_i,v_i` be the centered old and new times. Expand $`\sum_i(u_i-v_i)^2` into two sums of squares and a cross product. Prove the paired sum is strictly smaller than the sum of the two separate sums when $`\sum_i u_iv_i>0`.

Hint. Expand the squared difference observation by observation and inspect the sign of the summed cross term.

Solution. The square of each difference equals $`u_i^2+v_i^2-2u_iv_i`. Sum this identity and take the factor $`2` outside the final sum. A strictly positive cross product therefore lowers the result. Dividing by a common positive degrees-of-freedom factor preserves the comparison of spread estimates.
-/

theorem pairingGain {ι : Type} (I : Finset ι) (u v : ι → ℝ)
    (h : 0 < ∑ i ∈ I, u i * v i) :
    (∑ i ∈ I, (u i - v i) ^ 2) =
      (∑ i ∈ I, (u i) ^ 2) + (∑ i ∈ I, (v i) ^ 2) -
      2 * ∑ i ∈ I, u i * v i ∧
    (∑ i ∈ I, (u i - v i) ^ 2) <
      (∑ i ∈ I, (u i) ^ 2) + ∑ i ∈ I, (v i) ^ 2 := by
  have he : (∑ i ∈ I, (u i - v i) ^ 2) =
      (∑ i ∈ I, (u i) ^ 2) + (∑ i ∈ I, (v i) ^ 2) -
      2 * ∑ i ∈ I, u i * v i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  exact ⟨he, by linarith⟩

/-!
Exercise 7.4. Sensitivity to one extreme run

Replace the single reduction of $`3` by $`13`, keeping the other four. Compute the new mean, sample variance and squared statistic against zero. Is the statistic above the same squared cutoff?

Hint. Update the total first, then recompute every deviation about the changed mean before forming the statistic.

Solution. The sum increases by $`10`, taking the mean from $`2` to $`4`. The new squared deviations total $`9+3(4)+81=102`. Thus $`s^2=25.5` and $`t^2=16/(25.5/5)=160/51`, below $`2.776^2`. A larger observed mean now gives weaker standardized evidence. The extreme run calls for an investigation of the measurement process.
-/

theorem extremeRun :
    ((1 : ℝ) + 3 * 2 + 13) / 5 = 4 ∧
    ((1 - 4 : ℝ) ^ 2 + 3 * (2 - 4) ^ 2 + (13 - 4) ^ 2) / 4 = 25.5 ∧
    (4 : ℝ) ^ 2 / (25.5 / 5) = 160 / 51 ∧
    (160 : ℝ) / 51 < 2.776 ^ 2 := by
  norm_num


/-!
#### How to read one pair

Suppose the first device takes 13 milliseconds with the old scheduler and 12 with the new one. Its point would be at 1 millisecond, because a positive old-minus-new difference means improvement. A device taking 103 and 102 milliseconds gives the same difference. The five independent devices supply five observations for the comparison, each formed from two times.

#### Why the denominator has n − 1 degrees of freedom

For iid normal observations with positive variance, standardize the sample vector and choose the first axis along the vector of all ones. The joint density depends only on squared length, so the rotated coordinates remain independent standard normals. The first coordinate gives the standardized mean. The other n − 1 squared coordinates sum to the residual chi-square statistic. If all observed differences coincide, report the common value and the undefined t ratio.

#### Recover the sign after squaring

Among 1, 2, 2, 3 and 2, six unordered pairs have gap 1 and one has gap 2. Doubling for both orders gives 2(6 + 4) = 20. Dividing by 2 × 5 × 4 gives variance 0.5. The squared statistic is 40 and the mean reduction is positive, so the signed statistic is +√40, about 6.32.

#### Pairing can also increase variation

Take centered old times −1 and 1, with new times 1 and −1. The cross-product sum is −2. The two separate sums of squares add to 4, while the paired differences −2 and 2 have squared sum 8. A positive centered cross-product lowers the paired spread relative to the combined separate sums. Independence across pairs plays a separate role in estimating its sampling variance.
-/

/-!
### 7.2 · Independent groups and the Welch procedure

Suppose each device runs just one scheduler, assigned at random. Let $`\Delta=\mu_1-\mu_2`. With independent groups and observations, $`\bar X_1-\bar X_2` estimates $`\Delta` and has variance $`\sigma_1^2/n_1+\sigma_2^2/n_2`. If both variances are known and sampling is normal, use the standard normal reference after subtracting the null difference and dividing by the square root of this variance.

More commonly estimate the variance contributions by $`a=s_1^2/n_1` and $`b=s_2^2/n_2`. For $`n_1,n_2\ge2` and $`a+b>0`, the Welch statistic and its approximate degrees of freedom are

$$`t=\frac{\bar x_1-\bar x_2-\Delta_0}{\sqrt{a+b}}, \qquad \nu=\frac{(a+b)^2}{a^2/(n_1-1)+b^2/(n_2-1)}.`

Use the appropriate tails of the $`t_\nu` law for a test. For a two-sided interval, add and subtract $`t_{\nu,1-\alpha/2}\sqrt{a+b}` from the observed difference. Software can use the fractional $`\nu` directly.

If a common variance is justified by the design and both populations are normal, pool the two within-group sums of squares. Put $`r=n_1-1`, $`s=n_2-1`. The pooled variance $`s_p^2=(rs_1^2+ss_2^2)/(r+s)` leads to standard error $`s_p\sqrt{1/n_1+1/n_2}` and exact $`r+s` degrees of freedom. A preliminary nonsignificant variance test is weak grounds for assuming equality. Welch is a useful starting point, especially when the smaller group has larger spread.
-/

/-!
Theorem 7.5. An upper bound for Welch degrees of freedom

For $`r,s>0` and positive $`D=a^2/r+b^2/s`, prove $`(a+b)^2/D\le r+s`.

Proof. Multiply by $`D` and move the left side to the right. After clearing $`rs>0`, the difference becomes $`(sa-rb)^2`. This is nonnegative, giving the desired bound. Equality occurs when the two estimated variance contributions are proportional to the corresponding degrees of freedom.
-/

theorem welchUpper (a b r s : ℝ) (hr : 0 < r) (hs : 0 < s)
    (hD : 0 < a ^ 2 / r + b ^ 2 / s) :
    (a + b) ^ 2 / (a ^ 2 / r + b ^ 2 / s) ≤ r + s := by
  apply (div_le_iff₀ hD).2
  field_simp
  nlinarith [sq_nonneg (s * a - r * b)]

/-!
Example 7.6. Two laboratories

One laboratory has $`n_1=10`, mean time $`18` ms and variance $`20`. Another has $`n_2=17`, mean $`15` ms and variance $`17`. Find $`a,b,\nu` and $`t^2` for equal population means.

Solution. The two variance contributions are $`2` and $`1`. Thus the squared statistic is $`3^2/3=3`. The denominator of the degrees-of-freedom formula is $`4/9+1/16=73/144`, giving $`\nu=1296/73`, about $`17.75`. Pooling would instead use $`25` degrees of freedom and a different standard error.
-/

theorem laboratories :
    (20 : ℝ) / 10 = 2 ∧ (17 : ℝ) / 17 = 1 ∧
    (2 + 1 : ℝ) ^ 2 / (2 ^ 2 / 9 + 1 ^ 2 / 16) = 1296 / 73 ∧
    (18 - 15 : ℝ) ^ 2 / (2 + 1) = 3 := by
  norm_num

/-!
#### Small groups with long tails

The mean can be driven by rare long delays. Inspect both empirical distributions and their sample sizes before interpreting a Welch interval. A log transformation changes the estimand to a difference of expected logs. Exponentiating gives a ratio of geometric means. This may suit a multiplicative mechanism but answers a different question about run times.
-/

/-!
Reading note. Independent-group variances add. Welch keeps separate variance estimates and adjusts degrees of freedom. Pooling needs a defensible common-variance model.
-/

/-!
Exercise 7.7. A lower bound for Welch degrees of freedom

Assume $`0<r\le s`, $`a,b\ge0` and $`D=a^2/r+b^2/s>0`. Prove $`r\le(a+b)^2/D`.

Hint. Multiply D by the smaller degrees of freedom and use the fact that r/s ≤ 1.

Solution. Multiplying $`D` by $`r` gives $`a^2+(r/s)b^2\le a^2+b^2`. The nonnegative cross term $`2ab` shows that this last quantity is at most $`(a+b)^2`. Divide by the positive denominator. Swapping the groups shows that the smaller of the two individual degrees of freedom is always a lower bound.
-/

theorem welchLower (a b r s : ℝ) (hr : 0 < r) (hrs : r ≤ s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hD : 0 < a ^ 2 / r + b ^ 2 / s) :
    r ≤ (a + b) ^ 2 / (a ^ 2 / r + b ^ 2 / s) := by
  have hs := hr.trans_le hrs
  apply (le_div_iff₀ hD).2
  rw [mul_add, mul_div_cancel₀ _ hr.ne', ← mul_div_assoc]
  have h : r * b ^ 2 / s ≤ b ^ 2 := by
    apply (div_le_iff₀ hs).2
    rw [mul_comm (b ^ 2)]
    exact mul_le_mul_of_nonneg_right hrs (sq_nonneg b)
  nlinarith [mul_nonneg ha hb]

/-!
Exercise 7.8. Equal sizes and two standard errors

Both groups have the same size $`n>1` and sample variances $`u,v`. Prove that the pooled and Welch formulas give the same estimated variance of the difference.

Hint. Cancel the common degrees-of-freedom weight in the pooled variance before multiplying by the reciprocal sample sizes.

Solution. The common degrees-of-freedom weight is $`n-1`. It cancels from the pooled estimate, leaving $`(u+v)/2`. The multiplier on this estimate is $`2/n`, giving $`(u+v)/n=u/n+v/n`. Equal standard errors do not guarantee equal interval widths because the critical values may differ.
-/

theorem sameSize (u v n : ℝ) (hn : 1 < n) :
    ((n - 1) * u + (n - 1) * v) / (2 * (n - 1)) * (1 / n + 1 / n) =
    u / n + v / n := by
  have h : 0 < n - 1 := by linarith
  have hn' : 0 < n := by linarith
  field_simp
  ring


/-!
#### Why Welch uses fractional degrees of freedom

For normal samples, each estimated variance contribution has variance twice its squared population counterpart divided by its own degrees of freedom. Independence lets these variances add. A scaled chi-square variable with mean M and ν degrees of freedom has variance 2M²/ν. Matching these moments and inserting the sample contributions a and b gives ν = (a + b)²/(a²/r + b²/s).

#### Finish the laboratory comparison

The observed difference is 3 milliseconds and the estimated standard error is √3 milliseconds. Thus t ≈ 1.732. At ν ≈ 17.753 the 97.5th percentile is about 2.103, giving an approximate 95% interval \[−0.643, 6.643\] milliseconds. The upper bound on ν becomes equality exactly when sa = rb, because the squared remainder then vanishes.

#### Same error, different cutoffs

In the laboratory example, 9 ≤ 1296/73 ≤ 25 as the two bounds predict. For a balanced comparison with five observations per group and sample variances 1 and 4, either standard error is √((1 + 4)/5) = 1. Welch uses 100/17 degrees of freedom, while pooling uses 8. The two confidence intervals therefore use different multipliers.
-/

/-!
### 7.3 · Spread, robustness and planning

A scheduler can reduce average delay while making performance less predictable. To study spread, consider independent normal samples with positive variances. For testing $`H_0:\sigma_1^2/\sigma_2^2=\rho_0>0`, use

$$`F=\frac{s_1^2/s_2^2}{\rho_0}.`

Under the null, $`F` has an $`F` distribution with numerator and denominator degrees of freedom $`r=n_1-1` and $`s=n_2-1`. The reason is that each sample variance divided by its population variance has the law of a chi-square variable divided by its degrees of freedom. Independent sampling permits taking the ratio. If the observed denominator is zero, the ordinary procedure cannot be used.

For an equal-tail level-$`\alpha` test compare with the lower and upper quantiles $`L` and $`U` at probabilities $`\alpha/2` and $`1-\alpha/2`. Inverting the test gives limits for the ratio of population variances. The $`F` distribution is asymmetric. Swapping the groups takes reciprocals and exchanges degrees of freedom.

This test is sensitive to nonnormality. It depends on squared deviations, so a single unusual observation may strongly affect its conclusion. A diagnostic alternative compares absolute deviations from group medians. That approach needs its own reference calibration.

To plan a mean comparison, specify a meaningful gap $`\delta`. With spreads $`\sigma_1,\sigma_2`, a known-spread design uses signal $`\delta/\sqrt{\sigma_1^2/n_1+\sigma_2^2/n_2}`. Increasing this quantity improves one-sided normal power. A pooled normal-sample $`t` design instead uses a noncentral $`t` reference under the alternative with this signal as noncentrality when the spreads coincide.
-/

/-!
Theorem 7.9. Inverting the variance ratio

Let $`R` be the observed ratio, $`\rho>0` the proposed population ratio and $`L,U>0` the two critical values. Prove $`L\le R/\rho\le U` exactly when $`R/U\le\rho\le R/L`.

Proof. The upper test bound gives $`R\le U\rho`, hence $`R/U\le\rho`. The lower bound gives $`L\rho\le R`, hence $`\rho\le R/L`. Positive divisors ensure both steps can be reversed. The order of the two quantiles in the denominators is therefore the reverse of their order in the acceptance event.
-/

theorem ratioInversion (R ρ L U : ℝ)
    (hp : 0 < ρ) (hl : 0 < L) (hu : 0 < U) :
    (L ≤ R / ρ ∧ R / ρ ≤ U) ↔ (R / U ≤ ρ ∧ ρ ≤ R / L) := by
  rw [le_div_iff₀ hp, div_le_iff₀ hp, div_le_iff₀ hu, le_div_iff₀ hl,
      mul_comm L, mul_comm U, and_comm]

/-!
Example 7.10. Standard deviations and variances

Two samples have standard deviations $`6` and $`4` ms. For an illustrative acceptance region $`[0.4,2.5]` of the standardized ratio, compute the implied interval for the population variance ratio.

Solution. Square the standard deviation ratio $`1.5` to get the variance ratio $`6^2/4^2=2.25`. Divide $`2.25` by $`2.5` and by $`0.4` to get $`[0.9,5.625]`. This includes equal variances. The supplied cutoffs illustrate inversion only. Their coverage would depend on the degrees of freedom and the reference law.
-/

theorem varianceExample :
    (6 : ℝ) ^ 2 / 4 ^ 2 = 2.25 ∧
    (2.25 : ℝ) / 2.5 = 0.9 ∧ (2.25 : ℝ) / 0.4 = 5.625 := by
  norm_num

/-!
#### Replication versus balance

With equal per-unit costs, putting more observations in the higher-variance group can improve precision. The best continuous allocation is proportional to the standard deviations. Near this optimum, integer allocations can be checked directly by evaluating the variance for neighboring feasible sample sizes.
-/

/-!
Reading note. A ratio compares spreads on a multiplicative scale. Normality matters for the classical variance test. Planning a mean comparison also requires a credible model of spread in each group.
-/

/-!
Exercise 7.11. A common change of units

Suppose the two sample variances are $`u,v` with $`v>0`. Show their ratio is unchanged when both measurements are multiplied by a common nonzero factor $`k`.

Hint. Find how each centered deviation scales, then square the scale factor before comparing the two variances.

Solution. Multiplying all observations by $`k` multiplies centered deviations by $`k` and variances by $`k^2`. Cancel the shared positive factor from $`(k^2u)/(k^2v)`. Even a change reversing the direction of the measurement axis has no effect on a variance ratio.
-/

theorem scaleRatio (u v k : ℝ) (hv : 0 < v) (hk : k ≠ 0) :
    (k ^ 2 * u) / (k ^ 2 * v) = u / v := by
  field_simp

/-!
Exercise 7.12. An allocation experiment

The two anticipated standard deviations are $`6` and $`3` ms. With $`60` independent observations available, compare the variance of the estimated mean difference under allocations $`(30,30)` and $`(40,20)`.

Hint. Square the anticipated standard deviations before dividing each variance by its assigned sample size.

Solution. The balanced allocation gives $`36/30+9/30=1.5`. The second gives $`36/40+9/20=1.35`. Moving ten observations to the more variable group reduces variance by $`0.15`, or $`10\%`. Standard error falls by a smaller percentage since it is the square root of variance.
-/

theorem allocationExample :
    (36 : ℝ) / 30 + 9 / 30 = 1.5 ∧
    (36 : ℝ) / 40 + 9 / 20 = 1.35 ∧
    ((1.5 : ℝ) - 1.35) / 1.5 = 0.1 := by
  norm_num


/-!
#### Why reversing a ratio swaps the tails

Let U and V be independent chi-square variables with r and s degrees of freedom. The ratio (U/r)/(V/s) defines the F law with ordered degrees r and s. Its reciprocal exchanges those degrees and reverses the order of positive cutoffs. With sample sizes at least two, each group supplies at least one degree of freedom for this comparison.

#### Return to the original units

Taking square roots of \[0.9, 5.625\] yields approximately \[0.949, 2.372\] for the ratio of standard deviations. Both intervals include 1, the value for equal spreads. Swapping the groups gives the variance-ratio interval \[1/5.625, 1/0.9\]. These limits illustrate a transformation of the supplied cutoffs and carry no independently specified confidence level.
-/

/-!
### Chapter review

The choice of sampling unit determines which deviations enter a standard error. The following problems justify the allocation rule algebraically, then quantify the cost of analyzing correlated observations under an independence formula.
-/

/-!
Exercise 7.13. Optimal allocation by completing a square

For positive group sizes $`m,n` and spreads $`a,b`, prove

$$`\frac{a^2}{m}+\frac{b^2}{n}-\frac{(a+b)^2}{m+n} =\frac{(an-bm)^2}{mn(m+n)}\ge0.`

Hint. Clear the positive denominator and look for the middle term of a squared difference.

Solution. Multiply through by $`mn(m+n)`. The terms $`a^2mn` and $`b^2mn` cancel, leaving $`a^2n^2-2abmn+b^2m^2`. This is the claimed square. The denominator is positive. For fixed $`m+n` and positive spreads, equality is attained at $`m/n=a/b` when continuous sizes are allowed.
-/

theorem optimalAllocation (a b m n : ℝ) (hm : 0 < m) (hn : 0 < n) :
    a ^ 2 / m + b ^ 2 / n - (a + b) ^ 2 / (m + n) =
      (a * n - b * m) ^ 2 / (m * n * (m + n)) ∧
    0 ≤ (a * n - b * m) ^ 2 / (m * n * (m + n)) := by
  have hs := add_pos hm hn
  constructor
  · field_simp
    ring
  · positivity

/-!
Exercise 7.14. When ignoring pairs doubles the variance estimate

In a paired model let each marginal variance be $`v>0` and covariance $`v/2`. For $`n>0` independent pairs, compare the independence formula $`2v/n` with the paired variance $`(2v-2(v/2))/n`. Prove that the former is twice the latter and that the paired variance is positive.

Hint. Compute the variance of one within-pair difference before dividing by the number of independent pairs.

Solution. Subtract twice the covariance from the sum of the marginal variances. This gives $`2v-v=v`. Averaging across the independent pairs divides by $`n`, giving positive variance $`v/n`. Dropping the covariance term would report $`2v/n`, twice as much. The calculation requires a specified covariance. Marginal summaries alone cannot determine it.
-/

theorem covarianceCost (v n : ℝ) (hv : 0 < v) (hn : 0 < n) :
    2 * v / n = 2 * ((2 * v - 2 * (v / 2)) / n) ∧
    0 < (2 * v - 2 * (v / 2)) / n := by
  constructor
  · ring
  · exact div_pos (by linarith) hn


/-!
#### Where to put the extra observations

With a fixed total of 60 and positive spreads 6 and 3, the squared penalty vanishes exactly when 6n = 3m. Hence m = 2n and the optimum is (40, 20). Relative to equal allocation, variance falls by 10%. The reduction in standard error is 1 − √0.9, about 5.13%.

#### The sign of the covariance

With marginal variance 4, covariance 2 and eight independent pairs, the paired mean difference has variance 2(4 − 2)/8 = 0.5. Ignoring pairing gives 1. Its standard error is therefore inflated by a factor of √2. Changing the covariance to −2 gives the paired variance 1.5, and now the independence calculation understates uncertainty.
-/

/-!
### 7.4 · Where the reference laws come from

Why does a sample of six observations contribute only five degrees of freedom? Think of the observations as a point in six dimensions. Moving along the line of constant vectors changes the average and leaves every difference unchanged. Moving perpendicular to that line leaves the average fixed. A normal sample lets us turn this geometry into an exact statement about probabilities.

Write N = n + 1. For a vector x write A for its average, Q for its sum of squared deviations from A and Z for its sum divided by √N. All sums below run over the observed coordinates. Lean numbers them from 0. We first work in standard units.

Definition. The chi-square law with n degrees of freedom is the distribution of the sum of squares of n independent standard normals. For an independent standard normal G and chi-square variable U with n degrees of freedom, Student's t law is the distribution of G divided by √(U/n). For independent chi-square variables U and V with r and s degrees of freedom, the F law is the distribution of (U/r)/(V/s). These definitions specify measures on the real line. We will derive the sample statistics that have those laws.
-/

open MeasureTheory ProbabilityTheory WithLp
open scoped Real NNReal RealInnerProductSpace

set_option maxHeartbeats 800000

noncomputable def average {m : ℕ} (x : Fin m → ℝ) : ℝ :=
  (∑ i, x i) / m

noncomputable def residualSS {m : ℕ} (x : Fin m → ℝ) : ℝ :=
  ∑ i, (x i - average x)^2

noncomputable def zSum {m : ℕ} (x : Fin m → ℝ) : ℝ :=
  (∑ i, x i) / √(m : ℝ)

noncomputable def normals (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi (fun _ ↦ gaussianReal 0 1)

noncomputable def chiSq (n : ℕ) : Measure ℝ :=
  (normals n).map (fun x ↦ ∑ i, (x i)^2)

noncomputable def studentLaw (n : ℕ) : Measure ℝ :=
  ((gaussianReal 0 1).prod (chiSq n)).map
    (fun p ↦ p.1 / √(p.2 / n))

noncomputable def fisherLaw (r s : ℕ) : Measure ℝ :=
  ((chiSq r).prod (chiSq s)).map
    (fun p ↦ (p.1 / r) / (p.2 / s))

/-!
Lemma 7.15. A sum of squares splits in two

For a nonempty row, the total squared length equals the squared standardized sum plus the residual sum of squares.

Proof. Expand each squared deviation. The mixed terms sum to minus twice A times the total, and the constant terms sum to N times A squared. Since the total is NA, the net correction is minus N times A squared. This is exactly the negative of Z squared.
-/

theorem splitSS {m : ℕ} (x : Fin m → ℝ) (hm : 0 < m) :
    zSum x ^ 2 + residualSS x = ∑ i, x i ^ 2 := by
  have h : (m : ℝ) ≠ 0 := by positivity
  unfold residualSS average zSum
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
    Real.sq_sqrt (Nat.cast_nonneg m)]
  field_simp
  ring

/-!
Lemma 7.16. Put the average on the first axis

There is a linear isometry of N-dimensional space taking every row x to a row whose first coordinate is Z.

Proof. The constant vector u with entries 1/√N has squared length N/N = 1. The first coordinate vector e has the same length. Reflect across the hyperplane perpendicular to u minus e. This carries u to e, including the case u = e when the reflection is the identity. Preservation of inner products makes the new first coordinate equal to the inner product of u with x, namely Z.
-/

theorem meanAxis (n : ℕ) :
    ∃ R : EuclideanSpace ℝ (Fin (n+1)) ≃ₗᵢ[ℝ]
        EuclideanSpace ℝ (Fin (n+1)),
      ∀ x : Fin (n+1) → ℝ, (R (toLp 2 x)) 0 = zSum x := by
  let u : EuclideanSpace ℝ (Fin (n+1)) :=
    toLp 2 (fun _ ↦ (√((n+1 : ℕ) : ℝ))⁻¹)
  let e : EuclideanSpace ℝ (Fin (n+1)) :=
    EuclideanSpace.single 0 1
  have hu : ‖u‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    change (∑ _ : Fin (n+1), (√((n+1 : ℕ) : ℝ))⁻¹ ^ 2) = 1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, inv_pow, Real.sq_sqrt (by positivity)]
    exact mul_inv_cancel₀ (by positivity)
  have he : ‖e‖ = 1 := by simp [e, EuclideanSpace.single]
  have h : ‖u‖ = ‖e‖ := by
    rw [he, ← Real.sqrt_sq (norm_nonneg u), hu, Real.sqrt_one]
  let R := (Submodule.span ℝ {u - e}).orthogonal.reflection
  have hr : R u = e := Submodule.reflection_sub h
  refine ⟨R, fun x ↦ ?_⟩
  have hi := R.inner_map_map u (toLp 2 x)
  rw [hr] at hi
  unfold e at hi
  rw [EuclideanSpace.inner_single_left] at hi
  simpa [u, PiLp.inner_apply, zSum, div_eq_mul_inv,
    Finset.sum_mul, mul_comm] using hi

/-!
Lemma 7.17. Rotating a normal row preserves its law

An orthogonal change of coordinates of an independent standard normal row again gives an independent standard normal row.

Proof. The joint density is a constant times the exponential of minus half the squared length. An orthogonal map preserves that length and has absolute determinant one. Thus the change of variables preserves the density. In Lean we use the equivalent invariance of the standard Gaussian measure under a linear isometry, transporting the row into Euclidean space and back.
-/

theorem rotateNormals {m : ℕ}
    (R : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    HasLaw (fun x : Fin m → ℝ ↦ ofLp (R (toLp 2 x)))
      (normals m) (normals m) := by
  have ha : HasLaw (toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m))
      (stdGaussian _) (normals m) :=
    ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  have hb : HasLaw R (stdGaussian _) (stdGaussian _) :=
    ⟨by fun_prop, stdGaussian_map R⟩
  have hc : HasLaw (ofLp : EuclideanSpace ℝ (Fin m) → (Fin m → ℝ))
      (normals m) (stdGaussian _) := by
    refine ⟨by fun_prop, ?_⟩
    rw [← ha.map_eq, Measure.map_map (by fun_prop) (by fun_prop)]
    exact Measure.map_id
  exact hc.fun_comp (hb.fun_comp ha)

/-!
Lemma 7.18. The first coordinate and the remaining energy

In a standard normal row the first coordinate and the sum of squares of the other n coordinates have the product of a standard normal law and a chi-square law with n degrees of freedom.

Proof. Splitting a product of N probability measures after the first factor gives a normal variable independent of a row of length n. Sum the squares in that second row. This measurable transformation leaves the first factor alone. The second factor becomes the chi-square measure by its definition.
-/

theorem firstAndTail (n : ℕ) :
    HasLaw (fun x : Fin (n+1) → ℝ ↦
      (x 0, ∑ j : Fin n, x (j.succ) ^ 2))
      ((gaussianReal 0 1).prod (chiSq n)) (normals (n+1)) := by
  let q : (Fin n → ℝ) → ℝ := fun x ↦ ∑ i, x i ^ 2
  have hq : Measurable q := by unfold q; fun_prop
  have hs : HasLaw (fun x : Fin (n+1) → ℝ ↦
      (x 0, fun j : Fin n ↦ x j.succ))
      ((gaussianReal 0 1).prod (normals n)) (normals (n+1)) :=
    (measurePreserving_piFinSuccAbove
      (fun _ : Fin (n+1) ↦ gaussianReal 0 1) 0).hasLaw
  have hm : HasLaw (Prod.map (id : ℝ → ℝ) q)
      ((gaussianReal 0 1).prod (chiSq n))
      ((gaussianReal 0 1).prod (normals n)) := by
    refine ⟨(measurable_id.prodMap hq).aemeasurable, ?_⟩
    have : IsProbabilityMeasure (normals n) := by
      unfold normals
      infer_instance
    rw [← Measure.map_prod_map _ _ measurable_id hq, Measure.map_id]
    rfl
  exact hm.fun_comp hs

/-!
Theorem 7.19. A normal mean is independent of residual variation

For a standard normal sample of size n + 1 the pair (Z,Q) has the product of a standard normal law and a chi-square law with n degrees of freedom.

Proof. Use the rotation in Lemma 7.16. Its output has the original law by Lemma 7.17. The first squared coordinate is Z squared. Subtract it from the unchanged total squared length. Lemma 7.15 identifies the remainder as Q. Now apply Lemma 7.18. The product in the conclusion proves independence as well as identifying both distributions.
-/

theorem normalDecomposition (n : ℕ) :
    HasLaw (fun x : Fin (n+1) → ℝ ↦ (zSum x, residualSS x))
      ((gaussianReal 0 1).prod (chiSq n)) (normals (n+1)) := by
  obtain ⟨R,hR⟩ := meanAxis n
  apply ((firstAndTail n).fun_comp (rotateNormals R)).congr
  refine Filter.Eventually.of_forall fun x ↦ ?_
  apply Prod.ext
  · exact (hR x).symm
  · have h := congrArg (fun t : ℝ ↦ t^2) (R.norm_map (toLp 2 x))
    dsimp only at h
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_succ, hR x] at h
    exact add_left_cancel ((splitSS x (Nat.succ_pos n)).trans h.symm)

/-!
#### Back to measured data

Suppose now that the readings have common mean μ and standard deviation σ, with σ positive. A reading of 14 with μ = 10 and σ = 2 becomes 2 in standard units. The same change of units acts on every coordinate. We must track both the probability law and the algebra of the observed data.
-/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

/-!
Lemma 7.20. Standardizing the observations

Subtracting the common mean and dividing by the positive standard deviation turns independent Gaussian readings into a row of independent standard normals.

Proof. Translation subtracts μ from the mean and preserves the variance. Scaling by 1/σ divides the variance by σ squared, giving one. Each new coordinate depends measurably on its own original coordinate, so independence is preserved. Hence the joint law is the product of the marginal laws.
-/

theorem standardRow {m : ℕ} (X : Fin m → Ω → ℝ) (μ σ : ℝ)
    (hs : 0 < σ) (hi : iIndepFun X P)
    (hg : ∀ i, HasLaw (X i)
      (gaussianReal μ (NNReal.mk (σ^2) (sq_nonneg σ))) P) :
    HasLaw (fun ω i ↦ (X i ω - μ) / σ) (normals m) P := by
  have hv : NNReal.mk (σ^2) (sq_nonneg σ) ≠ 0 := by
    intro h
    have hh : σ^2 = 0 := congrArg (fun v : NNReal ↦ (v : ℝ)) h
    exact (pow_ne_zero 2 hs.ne') hh
  have h (i : Fin m) : HasLaw (fun ω ↦ (X i ω - μ) / σ)
      (gaussianReal 0 1) P := by
    simpa only [sub_self, zero_div, div_self hv] using
      gaussianReal_div_const (gaussianReal_sub_const (hg i) μ) σ
  exact (hi.comp (fun _ x ↦ (x - μ) / σ)
    (by fun_prop)).hasLaw_pi (μ := fun _ ↦ gaussianReal 0 1) h

/-!
Lemma 7.21. How centering and scaling change the two statistics

For a row of length m, standardization changes Z into √m times the difference of the original average and μ, divided by σ. It changes Q into the original Q divided by σ squared.

Proof. Summation subtracts m copies of μ and division by σ factors out. Lemma 5.14 puts the result in the required form. The average transforms by the same affine rule as each reading. Subtracting that average cancels μ, so each residual is divided by σ and every square by σ squared.
-/

theorem changeUnits {m : ℕ} (x : Fin m → ℝ) (μ σ : ℝ)
    (hm : 0 < m) (hs : 0 < σ) :
    (zSum (fun i ↦ (x i - μ) / σ),
      residualSS (fun i ↦ (x i - μ) / σ)) =
    (√(m : ℝ) * (average x - μ) / σ, residualSS x / σ^2) := by
  have h : (m : ℝ) ≠ 0 := by positivity
  have ha : average (fun i ↦ (x i - μ) / σ) =
      (average x - μ) / σ := by
    unfold average
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  apply Prod.ext
  · simp only
    unfold zSum average
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      C05.normalizeMean _ _ _ _ (Nat.cast_nonneg m)]
    exact div_eq_inv_mul _ _
  · simp only
    unfold residualSS
    rw [Finset.sum_div, ha]
    apply Finset.sum_congr rfl
    intro i _
    rw [← sub_div, sub_sub_sub_cancel_right, div_pow]

/-!
Theorem 7.22. The joint sampling law in the original units

Under independent Gaussian sampling, the standardized sample mean and the residual sum of squares divided by σ squared are independent, with standard normal and chi-square laws respectively. The latter has one fewer degree of freedom than the sample size.

Proof. Standardize all readings by Lemma 7.20. Apply the product law of Theorem 7.19 to that row. The two components agree pointwise with the stated statistics by Lemma 7.21. In particular, independence here follows from the normal model. An arbitrary sample with zero covariance between two statistics need not give this product law.
-/

theorem jointSampling {n : ℕ} (X : Fin (n+1) → Ω → ℝ) (μ σ : ℝ)
    (hs : 0 < σ) (hi : iIndepFun X P)
    (hg : ∀ i, HasLaw (X i)
      (gaussianReal μ (NNReal.mk (σ^2) (sq_nonneg σ))) P) :
    HasLaw (fun ω ↦
      (√((n+1 : ℕ) : ℝ) * (average (fun i ↦ X i ω) - μ) / σ,
        residualSS (fun i ↦ X i ω) / σ^2))
      ((gaussianReal 0 1).prod (chiSq n)) P := by
  apply ((normalDecomposition n).fun_comp
    (standardRow X μ σ hs hi hg)).congr
  exact Filter.Eventually.of_forall fun ω ↦
    (changeUnits (fun i ↦ X i ω) μ σ (Nat.succ_pos n) hs).symm

/-!
Theorem 7.23. The chi-square pivot for variance

In a normal sample of size n + 1, the residual sum of squares divided by the population variance has the chi-square law with n degrees of freedom. For n positive the numerator is n times the unbiased sample variance.

Proof. Project the product law of Theorem 7.22 onto its second coordinate. Integrating out the first coordinate contributes one, the total mass of the standard normal law. The remaining distribution is precisely the chi-square law.
-/

theorem variancePivot {n : ℕ} (X : Fin (n+1) → Ω → ℝ) (μ σ : ℝ)
    (hs : 0 < σ) (hi : iIndepFun X P)
    (hg : ∀ i, HasLaw (X i)
      (gaussianReal μ (NNReal.mk (σ^2) (sq_nonneg σ))) P) :
    HasLaw (fun ω ↦ residualSS (fun i ↦ X i ω) / σ^2)
      (chiSq n) P := by
  have : IsProbabilityMeasure (chiSq n) := by
    unfold chiSq normals
    infer_instance
  have hp : HasLaw Prod.snd (chiSq n)
      ((gaussianReal 0 1).prod (chiSq n)) :=
    measurePreserving_snd.hasLaw
  exact hp.fun_comp (jointSampling X μ σ hs hi hg)

/-!
Lemma 7.24. The denominator is positive almost surely

With at least one degree of freedom the chi-square distribution gives probability one to the positive half-line.

Proof. A sum of squares is at least the square of its first coordinate. A standard normal has a density, so that coordinate equals zero with probability zero. Outside this null event the first square is strictly positive. This justifies ordinary division in the sampling statements even though Lean defines division by zero.
-/

theorem positiveChi {n : ℕ} (hn : 0 < n) :
    ∀ᵐ u ∂chiSq n, 0 < u := by
  have : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal one_ne_zero
  let k : Fin n := ⟨0,hn⟩
  unfold chiSq normals
  have hq : Measurable (fun x : Fin n → ℝ ↦ ∑ i, x i ^ 2) := by
    fun_prop
  rw [ae_map_iff hq.aemeasurable measurableSet_Ioi]
  filter_upwards [Measure.ae_eval_ne
    (fun _ : Fin n ↦ gaussianReal 0 1) k 0] with x hx
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hx)
    (Finset.single_le_sum (f := fun i ↦ (x i)^2)
      (fun i _ ↦ sq_nonneg _) (Finset.mem_univ k))

/-!
Theorem 7.25. Student's exact one-sample law

For n + 1 independent normal observations with n positive, divide √(n + 1) times the difference of the sample mean and μ by the sample standard deviation. The result has Student's t law with n degrees of freedom.

Proof. Write S squared for Q/n. By Theorem 7.22 the standardized mean is independent of Q divided by σ squared. Divide the first component by the square root of the second component divided by n. The denominator equals S/σ because σ is positive. The two factors 1/σ cancel, leaving an observable statistic once the proposed mean is specified. Lemma 7.24 excludes a vanishing denominator almost surely.
-/

theorem studentPivot {n : ℕ} (hn : 0 < n)
    (X : Fin (n+1) → Ω → ℝ) (μ σ : ℝ)
    (hs : 0 < σ) (hi : iIndepFun X P)
    (hg : ∀ i, HasLaw (X i)
      (gaussianReal μ (NNReal.mk (σ^2) (sq_nonneg σ))) P) :
    HasLaw (fun ω ↦
      √((n+1 : ℕ) : ℝ) * (average (fun i ↦ X i ω) - μ) /
        √(residualSS (fun i ↦ X i ω) / n)) (studentLaw n) P := by
  have ht : HasLaw (fun p : ℝ × ℝ ↦ p.1 / √(p.2 / n))
      (studentLaw n) ((gaussianReal 0 1).prod (chiSq n)) :=
    hasLaw_map (by fun_prop)
  apply (ht.fun_comp (jointSampling X μ σ hs hi hg)).congr
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  dsimp only
  have hq : 0 ≤ residualSS (fun i ↦ X i ω) / n := by
    unfold residualSS
    exact div_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
      (Nat.cast_pos.mpr hn).le
  rw [div_right_comm (residualSS _) (σ^2), Real.sqrt_div hq,
    Real.sqrt_sq hs.le, div_div_div_cancel_right₀ hs.ne']

/-!
Theorem 7.26. Fisher's exact law for two independent samples

Take independent normal samples of sizes r + 1 and s + 1, each with positive population spread. Divide each unbiased sample variance by its own population variance. Their ratio has the F law with ordered degrees of freedom r and s. The order records which sample is in the numerator.

Proof. Apply Theorem 7.23 separately to each row. Each standardized residual energy uses only its own row, so independence of the rows gives a product of chi-square laws. Divide the two energies by r and s respectively and take their ratio. By definition this gives the F law. If the population variances are equal the common factor cancels. The result concerns exact normal sampling, while the Welch approximation in Section 7.2 answers a different question.
-/

theorem fisherPivot {r s : ℕ} (_hr : 0 < r) (_hs : 0 < s)
    (X : Fin (r+1) → Ω → ℝ) (Y : Fin (s+1) → Ω → ℝ)
    (a b u v : ℝ) (hu : 0 < u) (hv : 0 < v)
    (ix : iIndepFun X P) (iy : iIndepFun Y P)
    (gx : ∀ i, HasLaw (X i) (gaussianReal a ⟨u^2, sq_nonneg u⟩) P)
    (gy : ∀ i, HasLaw (Y i) (gaussianReal b ⟨v^2, sq_nonneg v⟩) P)
    (hxy : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω) P) :
    HasLaw (fun ω ↦ (residualSS (fun i ↦ X i ω) / u^2 / r) /
      (residualSS (fun i ↦ Y i ω) / v^2 / s)) (fisherLaw r s) P := by
  have mx : Measurable (fun x : Fin (r+1) → ℝ ↦ residualSS x / u^2) := by
    unfold residualSS average
    fun_prop
  have my : Measurable (fun y : Fin (s+1) → ℝ ↦ residualSS y / v^2) := by
    unfold residualSS average
    fun_prop
  have hp := (hxy.comp mx my).hasLaw_prod
    (variancePivot X a u hu ix gx) (variancePivot Y b v hv iy gy)
  have hf : HasLaw (fun p : ℝ × ℝ ↦ (p.1 / r) / (p.2 / s))
      (fisherLaw r s) ((chiSq r).prod (chiSq s)) :=
    hasLaw_map (by fun_prop)
  exact hf.fun_comp hp

/-!
Example 7.27. A two-reading check

Take the readings 2 and 6 with population mean 3 and standard deviation 2. Find the average, the residual energy and the square of the Student statistic.

Solution. Their average is 4 and the residual sum of squares is 8. The standardized mean is √2/2 and the standardized residual energy is 2. Their Student ratio is 1/2. In two dimensions the first axis is the diagonal and the other axis records the difference. Squaring removes the sign of that difference. This small example makes the single remaining degree of freedom visible.
-/

theorem twoReadings :
    let x : Fin 2 → ℝ := ![2,6]
    average x = 4 ∧ residualSS x = 8 ∧
      2 * (average x - 3)^2 / residualSS x = (1/2 : ℝ)^2 := by
  norm_num [residualSS, average, Fin.sum_univ_two]

/-!
### 7.5 · Why the divisor is one less than the sample size

Suppose a technician estimates the variability of a sensor. The true baseline is unknown, so she measures deviations from the observed average. Fitting the baseline makes the readings look closer together. How much variation does this remove on average?

We now drop the Gaussian assumption. In a row of m observations let μ be their common expectation and v their common variance. Assume finite second moments and independence within the row. Write T for the sum of the readings. We will compute the expected value of Q by subtracting the mean component of the total squared length. This also explains the pooled denominator used in Chapter 12.

Lemma 7.28. The second moment of the total

The expected square of T is m times the common variance plus the square of m times the common mean.

Proof. A finite sum of square-integrable observations is square-integrable. Each term is integrable, so linearity gives E(T) = mμ. Independence eliminates every covariance between distinct observations. Thus Var(T) = mv. Add the square of E(T) to the variance to recover the second moment. Only the variance step uses independence.
-/

theorem totalMoment {m : ℕ} (X : Fin m → Ω → ℝ) (μ v : ℝ)
    (h2 : ∀ i, MemLp (X i) 2 P) (hi : iIndepFun X P)
    (hm : ∀ i, P[X i] = μ) (hv : ∀ i, Var[X i; P] = v) :
    P[(∑ i, X i)^2] = m * v + (m * μ)^2 := by
  have ht : MemLp (∑ i, X i) 2 P :=
    memLp_finsetSum' _ (fun i _ ↦ h2 i)
  have htMean : P[∑ i, X i] = m * μ := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (f := X)
      (fun i _ ↦ (h2 i).integrable (by simp))]
    simp [hm]
  have htVar : Var[∑ i, X i; P] = m * v := by
    rw [IndepFun.variance_sum (fun i _ ↦ h2 i)
      (fun _ _ _ _ hij ↦ hi.indepFun hij)]
    simp [hv]
  rw [variance_eq_sub ht, htMean] at htVar
  exact sub_eq_iff_eq_add.mp htVar

/-!
Theorem 7.29. Expected residual variation

For a nonempty row, the residual sum of squares Q is integrable and has expectation (m − 1)v.

Proof. Each square has expectation v + μ², so the total squared length has expectation m(v + μ²). By Lemma 7.15 the fitted component has squared length T²/m. Lemma 7.28 gives its expectation as v + mμ². Both quantities are integrable by the second moment assumption, so we can subtract their expectations. The terms containing μ cancel, leaving (m − 1)v. In particular one observation leaves zero residual variation.
-/

theorem residualExpectation {m : ℕ} (h : 0 < m)
    (X : Fin m → Ω → ℝ) (μ v : ℝ) (h2 : ∀ i, MemLp (X i) 2 P)
    (hi : iIndepFun X P) (hm : ∀ i, P[X i] = μ)
    (hv : ∀ i, Var[X i; P] = v) :
    Integrable (fun ω ↦ residualSS (fun i ↦ X i ω)) P ∧
    (∫ ω, residualSS (fun i ↦ X i ω) ∂P) = (m - 1 : ℝ) * v := by
  have hn : (m : ℝ) ≠ 0 := by positivity
  have ht : MemLp (∑ i, X i) 2 P :=
    memLp_finsetSum' _ (fun i _ ↦ h2 i)
  have hs (i : Fin m) : Integrable (fun ω ↦ X i ω ^ 2) P :=
    (h2 i).integrable_sq
  have ht2 : Integrable (fun ω ↦ ((∑ i, X i) ω)^2 / m) P :=
    ht.integrable_sq.div_const _
  have he : (fun ω ↦ residualSS (fun i ↦ X i ω)) =
      fun ω ↦ (∑ i, (X i ω)^2) - ((∑ i, X i) ω)^2 / m := by
    funext ω
    have a := splitSS (fun i ↦ X i ω) h
    unfold zSum at a
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg m)] at a
    rw [Finset.sum_apply]
    linarith only [a]
  have hr (i : Fin m) : (∫ ω, (X i ω)^2 ∂P) = v + μ^2 := by
    have a := hv i
    rw [variance_eq_sub (h2 i), hm i] at a
    exact sub_eq_iff_eq_add.mp a
  have hb := integrable_finsetSum Finset.univ
    (f := fun i ω ↦ (X i ω)^2) (fun i _ ↦ hs i)
  rw [he]
  refine ⟨hb.sub ht2, ?_⟩
  rw [integral_sub hb ht2, integral_div,
    integral_finsetSum _ (f := fun i ω ↦ (X i ω)^2) (fun i _ ↦ hs i)]
  have ha := totalMoment X μ v h2 hi hm hv
  simp only [Pi.pow_apply] at ha
  simp only [hr, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ha]
  field_simp
  ring

/-!
Theorem 7.30. Unbiased sample variance

With at least two observations, dividing Q by m − 1 gives an estimator whose expectation is v.

Proof. The divisor is a fixed positive number. Pull it out of the integral. Theorem 7.29 evaluates the remaining expectation as (m − 1)v, so the factor cancels. Using m instead would multiply the target by (m − 1)/m. The distinction matters most for small samples.
-/

theorem unbiasedSampleVariance {m : ℕ} (h : 1 < m)
    (X : Fin m → Ω → ℝ) (μ v : ℝ) (h2 : ∀ i, MemLp (X i) 2 P)
    (hi : iIndepFun X P) (hm : ∀ i, P[X i] = μ)
    (hv : ∀ i, Var[X i; P] = v) :
    (∫ ω, residualSS (fun i ↦ X i ω) / (m - 1 : ℝ) ∂P) = v := by
  have hgt : (1 : ℝ) < m := by exact_mod_cast h
  have hn : (m : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hgt.ne'
  rw [integral_div,
    (residualExpectation (zero_lt_one.trans h) X μ v h2 hi hm hv).2]
  exact mul_div_cancel_left₀ v hn

/-!
Theorem 7.31. Pooling groups with different means

Suppose k nonempty groups have a common variance v and independently sampled observations within each group. Let N be the total number of observations and W the sum of the k residual sums of squares. Then E(W) = (N − k)v. The group means and group sizes may differ.

Proof. Apply Theorem 7.29 to each group separately. A group of size m contributes (m − 1)v in expectation, regardless of its mean. Summing these contributions subtracts exactly k fitted means from the total count. This addition of expectations does not require independence between groups. When N exceeds k, dividing by N − k therefore gives an unbiased pooled estimator. A distributional statement about an analysis-of-variance test requires further assumptions.
-/

theorem pooledExpectation {k : ℕ} (m : Fin k → ℕ)
    (h : ∀ j, 0 < m j) (X : (j : Fin k) → Fin (m j) → Ω → ℝ)
    (μ : Fin k → ℝ) (v : ℝ) (h2 : ∀ j i, MemLp (X j i) 2 P)
    (hi : ∀ j, iIndepFun (X j) P) (hm : ∀ j i, P[X j i] = μ j)
    (hv : ∀ j i, Var[X j i; P] = v) :
    (∫ ω, ∑ j, residualSS (fun i ↦ X j i ω) ∂P) =
      ((∑ j, (m j : ℝ)) - k) * v := by
  have hg (j : Fin k) :=
    residualExpectation (h j) (X j) (μ j) v (h2 j) (hi j) (hm j) (hv j)
  rw [integral_finsetSum _ (f := fun j ω ↦
    residualSS (fun i ↦ X j i ω)) (fun j _ ↦ (hg j).1)]
  simp only [fun j ↦ (hg j).2, ← Finset.sum_mul,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]

end C07

namespace C08

/-!
## 8. Estimating success rates

[Read pages 127–135](books/Statistics.pdf#page=127) · [Practice](MathBooks/StatisticsPractice/?chapter=8)

 * [8.1 One binary outcome · 128](books/Statistics.pdf#page=128)
 * [8.2 Absolute and relative differences · 131](books/Statistics.pdf#page=131)
 * [Chapter 8 exercises · 133](books/Statistics.pdf#page=133)

Two firmware versions face the same qualification test. Version A passes on $`80` of $`100` devices, version B on $`60` of $`100` different devices. Each device is classified once. The team wants an estimate of the pass probability under each version and of the improvement from switching versions.

A percentage alone conceals how much information supports it. Four passes in five attempts and eighty in a hundred have the same proportion. Their uncertainties are quite different. We will build intervals that respect this distinction and see why a test of equal proportions and an interval for their difference can legitimately use different standard errors.
-/

/-!
### 8.1 · One binary outcome

Code a pass as $`1` and a failure as $`0`. For $`n` independent trials with common pass probability $`p`, the pass count $`X` is binomial and $`\hat p=X/n` is a mean. Its expectation is $`p` and its variance is $`p(1-p)/n`. A large-sample Wald interval substitutes the observed proportion for the unknown one in the standard error. This gives

$$`\hat p\ \pm\ z\sqrt{\hat p(1-\hat p)/n}.`

Here $`z` is the standard normal critical value for the desired two-sided confidence level. Check the counts of both successes and failures. Requiring at least ten of each is a useful screening rule. Coverage can still depart from its nominal value. The Wald interval can extend past the unit interval or collapse to a point at a boundary.

For $`H_0:p=p_0` with $`0<p_0<1`, use the null standard error $`\sqrt{p_0(1-p_0)/n}`. The observed difference divided by this standard error gives the score statistic. Check expected counts under $`p_0` for the normal approximation. Inverting the two-sided score test yields the Wilson interval. Its endpoints solve a quadratic and their midpoint generally differs from $`\hat p`.

For a quick approximate $`95\%` interval, add two successes and two failures, then use the Wald formula with $`\tilde p=(X+2)/(n+4)` and denominator $`n+4`. For small counts, an exact binomial tail calculation is also possible. Its discreteness can make the resulting interval conservative.
-/

/-!
Theorem 8.1. The worst case for planning

For every real $`p`, prove $`p(1-p)\le1/4` and characterize equality. Explain how the bound helps when planning a survey without a preliminary estimate.

Proof. Apply Exercise 5.12 with a single trial. The variance bound is sharp only at $`p=1/2`. Consequently $`z/(2\sqrt n)` bounds the planned normal margin for any true proportion. This worst-case calculation protects the nominal margin, leaving sampling bias and the quality of the approximation as separate questions.
-/

theorem maxVariance (p : ℝ) :
    p * (1 - p) ≤ 1 / 4 ∧ (p * (1 - p) = 1 / 4 ↔ p = 1 / 2) := by
  constructor
  · nlinarith [sq_nonneg (p - 1 / 2)]
  · constructor
    · intro h
      have hz : (p - 1 / 2) ^ 2 = 0 := by nlinarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
    · intro h
      rw [h]
      norm_num

/-!
Example 8.2. Precision for version A

Use $`80` passes in $`100` trials and $`z=1.96`. Determine the estimated standard error and the Wald endpoints.

Solution. The observed rate is $`0.8`. Its estimated variance is $`0.8(0.2)/100=0.0016`, whose positive square root is $`0.04`. The margin is $`1.96(0.04)=0.0784`. The resulting interval $`[0.7216,0.8784]` concerns a probability under the same test protocol. A different workload may give a different probability.
-/

theorem firmwareA :
    (80 : ℝ) / 100 = 0.8 ∧
    Real.sqrt (0.8 * (1 - 0.8) / 100) = 0.04 ∧
    (0.8 : ℝ) - 1.96 * 0.04 = 0.7216 ∧
    (0.8 : ℝ) + 1.96 * 0.04 = 0.8784 := by
  refine ⟨by norm_num, ?_, by norm_num, by norm_num⟩
  exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2
    (by norm_num)

/-!
#### The center of a score interval

Write $`h=\hat p` and $`w=z^2`. The score acceptance inequality is $`n(h-p)^2\le w p(1-p)`. The quadratic in $`p` has center $`(nh+w/2)/(n+w)` and half-width

$$`\frac{\sqrt{w\{nh(1-h)+w/4\}}}{n+w}.`

For $`z=2` the center is exactly the plus-four estimate. The corresponding half-width still differs from a Wald half-width computed after the adjustment.
-/

/-!
Reading note. Use the hypothesized probability for a score test. Plan using the largest possible variance when the pass probability is unknown. Sparse data make the choice of interval especially consequential.
-/

/-!
Exercise 8.3. A boundary observation

All eight devices in a pilot pass. Show the unadjusted estimated variance is zero. Compute the plus-four proportion and its estimated variance.

Hint. Update both the pass count and the trial count before calculating the adjusted plug-in variance.

Solution. The original estimate is $`1`, with zero plug-in variance. After adding two passes and two failures, the rate is $`10/12=5/6`. Its adjusted plug-in variance is $`(5/6)(1/6)/12=5/432`. The adjusted method now gives a nonzero margin, although eight observations still warrant caution.
-/

theorem perfectPilot :
    (1 : ℝ) * (1 - 1) / 8 = 0 ∧
    ((8 : ℝ) + 2) / (8 + 4) = 5 / 6 ∧
    (5 / 6 : ℝ) * (1 - 5 / 6) / 12 = 5 / 432 := by
  norm_num

/-!
Exercise 8.4. Derive the Wilson calculation

Let $`n>0`, $`w\ge0`. Prove the score inequality $`n(h-p)^2\le w p(1-p)` is equivalent to

$$`[(n+w)p-(nh+w/2)]^2\le w[nh(1-h)+w/4].`

Hint. Subtract the proposed right side from the squared expression and factor out the positive quantity n + w.

Solution. Subtract the proposed right side from the square. Expand and collect equal powers of $`p`. The difference factors as $`(n+w)[n(h-p)^2-wp(1-p)]`. Its sign is the sign of the bracket because the first factor is positive. For $`0\le h\le1`, taking square roots of the nonnegative bound and dividing by $`n+w` now gives the stated center and half-width.
-/

theorem wilsonSquare (n w h p : ℝ) (hn : 0 < n) (hw : 0 ≤ w) :
    n * (h - p) ^ 2 ≤ w * p * (1 - p) ↔
      ((n + w) * p - (n * h + w / 2)) ^ 2 ≤
        w * (n * h * (1 - h) + w / 4) := by
  have hp := add_pos_of_pos_of_nonneg hn hw
  rw [← mul_le_mul_iff_right₀ hp]
  constructor <;> intro H <;> nlinarith


/-!
#### Equal percentages, different precision

At 4 passes in 5 tests the plug-in standard error is √(0.16/5), about 0.179. At 80 in 100 it is 0.04. A common observed percentage can hide more than a fourfold difference in estimated uncertainty. For firmware A and B the observed gap compares distinct groups. A causal interpretation also requires a credible assignment design.

#### Which proportion enters the denominator?

For a proposed rate p0 strictly between zero and one, the score statistic is the observed rate minus p0, divided by √(p0(1 − p0)/n). Under 100 trials with p0 = 0.98, only two failures are expected, even if twenty occurred. Inverting exact binomial tests retains the candidate rates whose tails pass the chosen test. Discrete counts can make the resulting coverage conservative.

#### Eight successes and no failures

With eight passes and z = 2, the score inequality becomes 8(1 − p)² ≤ 4p(1 − p). The endpoint p = 1 qualifies directly. For p < 1, cancellation gives p ≥ 2/3. The Wilson interval \[2/3, 1\] has midpoint 5/6 and half-width 1/6. The plus-four construction shares that midpoint but has half-width 2√(5/432).
-/

/-!
### 8.2 · Absolute and relative differences

Let two independent groups have true pass probabilities $`p_A,p_B`. The risk difference $`\Delta=p_A-p_B` is estimated by $`d=h_A-h_B`, where $`h_j=x_j/n_j`. Its estimated sampling variance for a large-sample interval is

$$`V_U=\frac{h_A(1-h_A)}{n_A}+\frac{h_B(1-h_B)}{n_B}.`

The interval is $`d\pm z\sqrt{V_U}`. The two group proportions estimate different parameters. For an adjusted approximate $`95\%` interval, one option is to add one pass and one failure to each group before applying this formula.

Under $`H_0:p_A=p_B`, both groups share an unknown probability. Estimate it by the pooled fraction $`h=(x_A+x_B)/(n_A+n_B)` and use

$$`V_P=h(1-h)(1/n_A+1/n_B),\qquad Z=d/\sqrt{V_P}.`

A two-sided test compares $`|Z|` with a standard normal cutoff. Check that the expected pass and fail counts in each group are large enough for the approximation. Positive denominators matter. A pooled rate of zero or one gives no observed variation.

For $`p_B>0`, the relative risk $`p_A/p_B` gives a multiplicative comparison. An increase from $`0.60` to $`0.80` is twenty percentage points and a relative gain of one third. Switching the outcome to failure changes both the direction and the magnitude of the relative comparison. If each device runs both versions, the two samples are dependent. In that case the pattern of discordant pairs matters.
-/

/-!
Theorem 8.5. Pooling at equal sample sizes

For two observed rates $`a,b` and equal group size $`n>0`, prove that the pooled variance estimate exceeds the unpooled estimate by $`(a-b)^2/(2n)`, allowing equality.

Proof. The pooled rate is $`(a+b)/2`. Substitute it into the pooled expression and subtract the unpooled variance. Multiplying the difference by $`2n` reduces it to $`a^2-2ab+b^2=(a-b)^2`. The denominator is positive, so this correction is nonnegative. Unequal group sizes require a different comparison.
-/

theorem poolingGap (a b n : ℝ) (hn : 0 < n) :
    (a + b) / 2 * (1 - (a + b) / 2) * (1 / n + 1 / n) -
      (a * (1 - a) / n + b * (1 - b) / n) =
        (a - b) ^ 2 / (2 * n) ∧
    0 ≤ (a - b) ^ 2 / (2 * n) := by
  constructor
  · ring
  · positivity

/-!
Example 8.6. Testing the firmware gap

Find the estimated difference, pooled proportion, unpooled variance, pooled variance and squared score statistic for A and B. Compare with the squared cutoff $`1.96^2`.

Solution. The difference is $`0.20` and the pooled estimate is $`140/200=0.70`. The unpooled contributions sum to $`0.0040`, while the pooled calculation gives $`0.0042`. Thus $`Z^2=0.04/0.0042=200/21>1.96^2`. Under the independent-binomial approximation, this is evidence against equal pass rates. The unpooled interval would use $`0.20\pm1.96\sqrt{0.0040}` instead.
-/

theorem firmwareGap :
    (80 : ℝ) / 100 - 60 / 100 = 0.2 ∧
    (80 + 60 : ℝ) / 200 = 0.7 ∧
    (0.8 : ℝ) * 0.2 / 100 + 0.6 * 0.4 / 100 = 0.004 ∧
    (0.7 : ℝ) * 0.3 * (1 / 100 + 1 / 100) = 0.0042 ∧
    (0.2 : ℝ) ^ 2 / 0.0042 = 200 / 21 ∧
    (1.96 : ℝ) ^ 2 < 200 / 21 := by
  norm_num

/-!
#### A confidence interval for relative risk

For positive pass counts and sufficiently large samples, a first-order approximation gives estimated variance $`1/x_A-1/n_A+1/x_B-1/n_B` for $`\log(h_A/h_B)`. This follows by linearizing $`\log h` with slope $`1/h` in each group. Form the normal interval on the log scale and exponentiate both endpoints. Zero counts make this recipe unusable.
-/

/-!
Reading note. Estimate separate rates when measuring uncertainty in their difference. Pool under a null of common rates. Name the event and the reference group before interpreting any ratio.
-/

/-!
Exercise 8.7. What changes when the event is reversed?

Use the firmware data to compute the pass ratio and the failure ratio, each with B in the denominator. Show that the signed differences are opposites and interpret their magnitudes.

Hint. Keep B as the reference group while replacing each pass rate by its complement.

Solution. For passes the ratio is $`0.8/0.6=4/3`. For failures it is $`0.2/0.4=1/2`. Thus the failure rate is halved in A, although the pass rate increases by one third. Subtracting complements reverses the sign of the difference while preserving its magnitude of $`0.2`.
-/

theorem reversedEvent :
    (0.8 : ℝ) / 0.6 = 4 / 3 ∧
    (1 - 0.8 : ℝ) / (1 - 0.6) = 1 / 2 ∧
    ((1 : ℝ) - 0.8) - (1 - 0.6) = -(0.8 - 0.6) := by
  norm_num

/-!
Exercise 8.8. The effect of a common adjustment

Suppose each group has size $`n>0` with counts $`x,y`. Show that adding one success and one failure to both groups multiplies the observed rate difference by $`n/(n+2)`, strictly between zero and one.

Hint. Subtract the two adjusted counts before dividing and compare the old and new denominators.

Solution. The adjusted difference has numerator $`(x+1)-(y+1)=x-y` over a common denominator of $`n+2`. Factor it as $`n/(n+2)` times the original difference $`(x-y)/n`. The factor is positive and less than one, so a nonzero difference shrinks toward zero without changing sign.
-/

theorem adjustedGap (x y n : ℝ) (hn : 0 < n) :
    (x + 1) / (n + 2) - (y + 1) / (n + 2) =
      n / (n + 2) * (x / n - y / n) ∧
    0 < n / (n + 2) ∧ n / (n + 2) < 1 := by
  have hp : 0 < n + 2 := by linarith
  refine ⟨?_, by positivity, (div_lt_iff₀ hp).2 (by linarith)⟩
  field_simp
  ring


/-!
#### From a square to two endpoints

For 0 ≤ h ≤ 1 and w ≥ 0, let D be the nonnegative square root of w(nh(1 − h) + w/4). The squared inequality places (n + w)p between nh + w/2 − D and nh + w/2 + D. Dividing by the positive n + w gives the two limits. The undivided inequality lets us test 0 and 1 without dividing by zero.

#### Report the size of the firmware gap

The unpooled 95% interval is 0.20 ± 1.96√0.004, approximately \[0.076, 0.324\]. Expressed in percentage points, the limits are 7.6 and 32.4. The score calculation adds (0.8 − 0.6)²/200 = 0.0002 to the variance used for that interval. At equal sample sizes this correction vanishes precisely when the observed rates agree.
-/

/-!
### Chapter review

The same observations support several effect scales, but the sampling design restricts their interpretation. These exercises connect planning under uncertainty to the way counts are divided across groups.
-/

/-!
Exercise 8.9. A guaranteed planning bound for two groups

Without preliminary estimates of the two success rates $`a,b`, prove that the variance of the difference for independent groups of equal size $`n>0` is at most $`1/(2n)`. Show equality at $`a=b=1/2`.

Hint. Apply the single-proportion variance bound to each independent group before adding the contributions.

Solution. Both Bernoulli variances are bounded by $`1/4`. Sum their bounds and divide by the common group size to get $`1/(2n)`. At the central probabilities both individual bounds are attained simultaneously, so no smaller uniform upper bound is possible under this design.
-/

theorem planTwo (a b n : ℝ) (hn : 0 < n) :
    a * (1 - a) / n + b * (1 - b) / n ≤ 1 / (2 * n) ∧
    (1 / 2) * (1 - 1 / 2) / n + (1 / 2) * (1 - 1 / 2) / n =
      1 / (2 * n) := by
  constructor
  · rw [← add_div, show 1 / (2 * n) = (1 / 2) / n by ring]
    exact div_le_div_of_nonneg_right
      (by linarith [(maxVariance a).1, (maxVariance b).1]) hn.le
  · ring

/-!
Exercise 8.10. The pooled rate is a weighted mean

For group sizes $`m,n>0` with observed rates $`a\le b`, prove that the pooled rate $`(ma+nb)/(m+n)` lies in $`[a,b]`. Identify exactly when it equals the simple average.

Hint. Subtract each endpoint from the pooled rate, then clear denominators in the comparison with the simple average.

Solution. Subtract $`a` from the pooled rate to get $`n(b-a)/(m+n)\ge0`. Subtract the pooled rate from $`b` to obtain $`m(b-a)/(m+n)\ge0`. For equality with $`(a+b)/2`, multiply by $`2(m+n)` and factor the result as $`(m-n)(a-b)=0`. Thus equal sizes or equal rates suffice and exhaust the possibilities.
-/

theorem pooledBetween (a b m n : ℝ) (hm : 0 < m) (hn : 0 < n)
    (hab : a ≤ b) :
    a ≤ (m * a + n * b) / (m + n) ∧
    (m * a + n * b) / (m + n) ≤ b ∧
    ((m * a + n * b) / (m + n) = (a + b) / 2 ↔ m = n ∨ a = b) := by
  have hp := add_pos hm hn
  refine ⟨(le_div_iff₀ hp).2 ?_, (div_le_iff₀ hp).2 ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hab hn.le]
  · nlinarith [mul_le_mul_of_nonneg_left hab hm.le]
  · rw [div_eq_div_iff hp.ne' (by norm_num : (2 : ℝ) ≠ 0)]
    rw [← sub_eq_zero (a := m) (b := n), ← sub_eq_zero (a := a) (b := b),
        ← mul_eq_zero]
    constructor <;> intro h <;> nlinarith


/-!
#### Which outcome is in the numerator?

With B as the reference group, the pass rates 0.8 and 0.6 give a ratio of 4/3. Reversing the groups would give 3/4. Reversing the outcome instead gives failure rates 0.2 and 0.4, hence a ratio of 1/2. Adding one pass and one failure to each sample changes the pass-rate difference from 0.20 to 20/102, about 0.1961.

#### Plan for two uncertain proportions

To keep the nominal 95% normal margin at most 0.05, require 1.96/√(2n) ≤ 0.05. Squaring gives n ≥ 768.32, so plan for 769 independent devices per group. When pooling unequal samples later, weight their rates by their sizes, just as merged histogram heights in Exercise 1.3 were weighted by bin widths.
-/

end C08

namespace C09

/-!
## 9. Counts, independence and fit

[Read pages 136–147](books/Statistics.pdf#page=136) · [Practice](MathBooks/StatisticsPractice/?chapter=9)

 * [9.1 Testing a relationship between categories · 137](books/Statistics.pdf#page=137)
 * [9.2 How the sampling model enters a table · 140](books/Statistics.pdf#page=140)
 * [9.3 Goodness of fit for a single distribution · 143](books/Statistics.pdf#page=143)
 * [Chapter 9 exercises · 146](books/Statistics.pdf#page=146)

The pass rates in Chapter 8 can be arranged in a table. Think of one row for each firmware version and one column for each outcome. The same layout can accommodate a third version or break failures down by cause. A single difference between proportions can no longer describe all the discrepancies.

We will compare observed counts with what a proposed model predicts. We first use independence to predict a two-way table. We then derive the symmetry connecting this calculation with a two-sample score test. Finally, we test an externally specified distribution for a single categorical variable.
-/

/-!
### 9.1 · Testing a relationship between categories

Record each independent unit in exactly one cell of an $`r` by $`c` table. Let $`O_{ij}` be the count in row $`i`, column $`j`, with row totals $`R_i`, column totals $`C_j` and grand total $`N`. Under independence the cell probability factors into a row probability times a column probability. Estimating both from the margins gives

$$`E_{ij}=N\frac{R_i}{N}\frac{C_j}{N}=\frac{R_i C_j}{N}, \qquad X^2=\sum_{i,j}\frac{(O_{ij}-E_{ij})^2}{E_{ij}}.`

Use counts at their original precision. The expected counts need not be integers. Remove unused categories with zero totals and investigate cells that are impossible by design before computing this statistic.

With sufficiently large expected counts and the usual independent sampling assumptions, Pearson's statistic has approximately a chi-square reference distribution with $`(r-1)(c-1)` degrees of freedom under independence. With fixed margins one can choose the top left $`(r-1)` by $`(c-1)` block before the remaining cells are forced. This explains the dimension. The approximation itself depends on the sampling law.

Large discrepancies in either direction increase the statistic. Report the upper-tail probability $`\Pr(\chi^2_{(r-1)(c-1)}\ge X^2_{\rm obs})`. Inspect the signed Pearson residuals $`(O_{ij}-E_{ij})/\sqrt{E_{ij}}` to learn the direction of departures. Small expected counts can distort the reference approximation. Exact conditional tests or a null simulation may be preferable when the table is sparse.
-/

/-!
Theorem 9.1. Fitted margins agree with observed margins

Suppose column totals $`C_j` over a finite set $`J` sum to $`N>0`. Prove that the fitted counts $`R C_j/N` sum to $`R` for every row total $`R`.

Proof. Factor $`R/N` outside the sum to obtain $`(R/N)\sum_j C_j`. Substitute $`N` for the column sum. Since $`N` is positive, cancellation gives $`R`. By exchanging row and column labels the same argument applies to the other margin. Each row of raw residuals therefore sums to zero.
-/

theorem fittedMargin {ι : Type} (J : Finset ι) (C : ι → ℝ)
    (R N : ℝ) (hp : 0 < N) (hs : ∑ j ∈ J, C j = N) :
    ∑ j ∈ J, R * C j / N = R := by
  calc
    _ = ∑ j ∈ J, (R / N) * C j := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = R := by rw [← Finset.mul_sum, hs, div_mul_cancel₀ _ hp.ne']

/-!
Example 9.2. One table, four discrepancies

For the firmware counts below, find the expected counts in either row and the value of $`X^2`.

$$`\begin{array}{c|rr|r} &\text{Pass}&\text{Fail}&\text{Total}\\ \hline A&80&20&100\\ B&60&40&100\\ \hline \text{Total}&140&60&200 \end{array}`

Solution. Each row has expected counts $`100(140)/200=70` and $`100(60)/200=30`. The four signed deviations are $`10,-10,-10,10`, in row order. Their squared contributions total $`2(100/70+100/30)=200/21`. The failure column contributes more because its expected counts are smaller. With one degree of freedom this exceeds the usual approximate $`5\%` cutoff of $`3.84`.
-/

theorem firmwareTable :
    (100 : ℝ) * 140 / 200 = 70 ∧ (100 : ℝ) * 60 / 200 = 30 ∧
    (80 - 70 : ℝ) ^ 2 / 70 + (20 - 30) ^ 2 / 30 +
      (60 - 70) ^ 2 / 70 + (40 - 30) ^ 2 / 30 = 200 / 21 ∧
    (3.84 : ℝ) < 200 / 21 := by
  norm_num

/-!
#### Several studies of one association

Before merging tables across laboratories, check whether their versions, workloads and sample compositions match. Compare the two site-specific differences as a sensitivity check before pooling.
-/

/-!
Reading note. Independence predicts a table from the margins. The chi-square statistic measures discrepancies relative to expected counts. Inspect signed residuals to identify where the model misses.
-/

/-!
Exercise 9.3. A cell contribution bounds its discrepancy

For observed $`O` and expected $`E>0`, show that $`(O-E)^2/E\le k` is equivalent to $`(O-E)^2\le kE`. For $`E=25` and $`k=4`, deduce $`15\le O\le35` from this bound.

Hint. Clear the positive expected count before taking square roots of the bound on squared deviation.

Solution. Multiply by the positive denominator to obtain the equivalent inequality. At the specified values, $`(O-25)^2\le100`. Thus $`|O-25|\le10` and adding $`25` to the corresponding signed bounds gives the desired interval. The resulting limit concerns one contribution, with no adjustment for examining multiple cells.
-/

theorem cellBound (O E k : ℝ) (he : 0 < E) :
    ((O - E) ^ 2 / E ≤ k ↔ (O - E) ^ 2 ≤ k * E) ∧
    ((O - 25) ^ 2 / 25 ≤ 4 → 15 ≤ O ∧ O ≤ 35) := by
  refine ⟨div_le_iff₀ he, ?_⟩
  intro h
  have ha : |O - 25| ≤ 10 :=
    abs_le_of_sq_le_sq (by linarith) (by norm_num)
  obtain ⟨hl, hu⟩ := abs_le.mp ha
  constructor <;> linarith

/-!
Exercise 9.4. Doubling every count

If both the observation $`O` and its fitted count $`E>0` are multiplied by $`t>0`, show that their Pearson contribution is multiplied by $`t`. What if the larger table simply duplicates the original records?

Hint. Track the scale factor separately in the squared numerator and denominator, then reconsider the number of independent units.

Solution. The new numerator is $`[t(O-E)]^2=t^2(O-E)^2`. Dividing by $`tE` leaves one factor $`t`. This calculation holds cell by cell. Duplicating records therefore doubles the computed statistic while adding no independent observations. Treating copies as new units would invalidate the reference calculation.
-/

theorem scaleCell (O E t : ℝ) (he : 0 < E) (ht : 0 < t) :
    (t * O - t * E) ^ 2 / (t * E) = t * ((O - E) ^ 2 / E) := by
  field_simp


/-!
#### One free contrast or two?

Relative to a common fitted pass rate of 0.70, the observed-minus-expected counts are +10 and −10 for A, then −10 and +10 for B. Once the margins are known, the first discrepancy fixes all three others. Adding a third firmware version leaves two independent numerical choices, since its pass discrepancy must cancel the sum of the first two.

#### What the margins force

With the firmware margins fixed, let x be the number of A passes. The other cells must be 100 − x, 140 − x and x − 40, so 40 ≤ x ≤ 100. Raw deviations within each row cancel. Dividing them by √70 and √30 generally breaks that cancellation. An impossible cell imposed by design would require a new count of free choices.

#### Recover a direction from a squared statistic

The uncorrected Pearson statistic 200/21 is also the square of the pooled score from Example 8.6. A chi-square reference with one degree of freedom gives an approximate upper-tail probability of 0.00203. Squaring removes the sign. Returning to the observed rates shows that A exceeds B by 20 percentage points, the effect whose uncertainty was estimated in Section 8.2.

#### Where the cutoff lands

With an expected count of 25, observations of 15 and 35 both contribute 100/25 = 4. Moving from 35 to 36 raises the contribution to 121/25. Duplicating the table with O = 35 and doubling its expected count also raises the contribution, to 8, even though we have learned nothing about a new unit.
-/

/-!
### 9.2 · How the sampling model enters a table

One design samples a single population and records two categories per unit. It tests independence of the variables. Another design fixes the row sample sizes and asks whether the conditional distribution of the response is the same in every row. It tests homogeneity. Both designs lead to the same fitted counts and, under their regularity conditions, the same large-sample chi-square reference law. Their populations and interpretations differ.

For a two-by-two table with positive row sizes $`m,n`, write the pass counts as $`x,y`. The corresponding conditional rates are $`x/m,y/n`, and the common fitted probability is $`p=(x+y)/(m+n)`. If $`0<p<1`, put $`d=x-mp`. The first row has raw residuals $`d,-d`, since its total is preserved. The other row has residuals $`-d,d`. Thus

$$`X^2=d^2\left(\frac1m+\frac1n\right) \left(\frac1p+\frac1{1-p}\right).`

The gap in observed rates equals $`d(1/m+1/n)`. These expressions connect the two analyses exactly, before appealing to any limiting distribution.

When both margins are conditioned on, the upper-left count determines the table. Under random allocation of a fixed total of passes among devices, that count has a hypergeometric distribution. Fisher's exact test sums probabilities of tables judged at least as extreme as the one observed. State the tail convention for a two-sided test. Several natural orderings exist in a discrete model.
-/

/-!
Theorem 9.5. The chi-square and score statistics agree

With row sizes $`m,n>0`, $`0<p<1`, and the four residuals just described, show that the sum of the four Pearson contributions equals

$$`\frac{[d(1/m+1/n)]^2}{p(1-p)(1/m+1/n)}.`

Proof. Each residual square is $`d^2`. Within each row, $`1/p+1/(1-p)=1/[p(1-p)]`. Summing the rows gives $`d^2(1/m+1/n)/[p(1-p)]`. Multiply numerator and denominator by the positive quantity $`1/m+1/n` to recognize the squared two-proportion score statistic. This equality uses uncorrected Pearson contributions.
-/

theorem pearsonScore (m n p d : ℝ) (hm : 0 < m) (hn : 0 < n)
    (hp : 0 < p) (hu : p < 1) :
    d ^ 2 / (m * p) + (-d) ^ 2 / (m * (1 - p)) +
      (-d) ^ 2 / (n * p) + d ^ 2 / (n * (1 - p)) =
    (d * (1 / m + 1 / n)) ^ 2 /
      (p * (1 - p) * (1 / m + 1 / n)) := by
  have hq : 0 < 1 - p := sub_pos.mpr hu
  have hs : 0 < 1 / m + 1 / n := by positivity
  apply (eq_div_iff (mul_pos (mul_pos hp hq) hs).ne').2
  field_simp
  ring

/-!
Example 9.6. Reading a fixed-margin table

Suppose $`12` of $`20` units pass. Row A contains $`8` units, including $`6` passes. Recover the remaining cells, the two conditional pass rates and their difference.

Solution. Row A contains $`8-6=2` failures. Row B must contain $`12-6=6` passes out of $`20-8=12` units, leaving $`6` failures. Its pass rate is $`1/2`, while A's is $`3/4`. The gap is $`1/4`. These fixed margins permit only one free cell.
-/

theorem fixedTable :
    (8 - 6 : ℝ) = 2 ∧ (12 - 6 : ℝ) = 6 ∧
    (20 - 8 : ℝ) - (12 - 6) = 6 ∧
    (6 : ℝ) / 8 = 3 / 4 ∧ (6 : ℝ) / 12 = 1 / 2 ∧
    (6 : ℝ) / 8 - 6 / 12 = 1 / 4 := by
  norm_num

/-!
#### A dimensionless summary

For a two-by-two table, $`\sqrt{X^2/N}` is the absolute value of the phi coefficient. Scaling every count by the same positive factor also scales $`X^2` by that factor. Their ratio stays fixed. This distinguishes the pattern of association from the sample size supporting it.
-/

/-!
Reading note. The sampling design determines what the rows mean. In a two-by-two table the uncorrected Pearson statistic is the squared pooled score statistic. Use the original signed gap to recover direction after squaring.
-/

/-!
Exercise 9.7. Residuals determine the observed gap

For $`m,n>0`, prove that the two pass residuals with fitted rate $`(x+y)/(m+n)` sum to zero. Derive the identity $`x/m-y/n=d(1/m+1/n)` with $`d=x-m(x+y)/(m+n)`.

Hint. Subtract the pooled rate from each observed proportion and express both differences using row residuals.

Solution. Adding the residuals gives $`x+y-(m+n)(x+y)/(m+n)=0`. Thus $`x=mp+d` and $`y=np-d`. Divide by the respective row sizes and subtract. The common rate cancels, leaving $`d/m+d/n`. This supplies the remaining algebraic step in the score comparison.
-/

theorem residualGap (x y m n : ℝ) (hm : 0 < m) (hn : 0 < n) :
    (x - m * ((x + y) / (m + n))) +
      (y - n * ((x + y) / (m + n))) = 0 ∧
    x / m - y / n =
      (x - m * ((x + y) / (m + n))) * (1 / m + 1 / n) := by
  have hs := add_pos hm hn
  constructor <;> field_simp <;> ring

/-!
Exercise 9.8. A signed risk difference from the table

In a table with rows $`(a,b)` and $`(c,d)` and positive row totals, express the first-column risk difference as a single fraction with numerator $`ad-bc`.

Hint. Multiply each numerator by the opposite row total and identify the product that cancels.

Solution. Use common denominator $`(a+b)(c+d)`. The numerator becomes $`a(c+d)-c(a+b)`. The terms $`ac` and $`ca` cancel, leaving $`ad-bc`. Since the denominator is positive, the sign of this cross-product difference tells which group has the higher first-column rate. The denominator converts that signed quantity to a signed difference in probability units.
-/

theorem riskDifference (a b c d : ℝ)
    (h₁ : 0 < a + b) (h₂ : 0 < c + d) :
    a / (a + b) - c / (c + d) = (a * d - b * c) / ((a + b) * (c + d)) := by
  field_simp
  ring


/-!
#### What did the experiment fix?

A single random sample fixes its size and tests independence. Separate row samples fix their sizes and test equality of response distributions. Conditioning on both margins leaves eight row-A positions to fill from twelve passing and eight failing devices. Under uniform allocation, the chance of j passes is C(12,j) C(8,8−j)/C(20,8) for j from 0 to 8, where C counts unordered selections.

#### A signed measure of association

The pooled rate is 3/5 and the first pass residual is 6 − 8(3/5) = 6/5. Exercise 9.7 recovers the gap 1/4, so the squared score is (1/4)² divided by (3/5)(2/5)(1/8 + 1/12), giving 5/4. Phi is the correlation of the row-A and pass indicators. Their covariance is 6/20 − (2/5)(3/5) = 3/50, and both variances equal 6/25. Thus phi is +1/4.

#### Reconstructing the sign

For the two rows (6,2) and (6,6), cross multiplication gives (36−12)/(8·12) = 1/4. Exchanging the rows reverses the numerator while leaving the denominator unchanged. Positive row totals justify the division in the formal identity. Nonnegative entries also ensure that each fraction being compared lies between zero and one.
-/

/-!
### 9.3 · Goodness of fit for a single distribution

A routing service claims to send requests to three regions with probabilities $`1/2,1/3,1/6`. Each request produces a single label. With independent requests and constant probabilities, the resulting vector of category counts follows a multinomial model. The total is fixed, so the category counts are dependent even when the requests are independent.

For $`k` disjoint and exhaustive categories, let $`q_j>0` denote the proposed probabilities, summing to one. For $`N` requests set $`E_j=Nq_j` and calculate

$$`X^2=\sum_{j=1}^k (O_j-E_j)^2/E_j.`

With all probabilities specified in advance and sufficiently large expected counts, the null reference is approximately chi-square with $`k-1` degrees of freedom. There are $`k` counts with one total constraint. Use the upper tail, then inspect contributions to understand which probabilities differ from the proposal.

If $`d` regular parameters are efficiently estimated from the same grouped counts, the usual reference dimension under standard identifiability conditions becomes $`k-1-d`. Fitting by a different method may require recalibration. A proposed zero probability needs special treatment. Observing an event declared impossible contradicts that model directly. Dividing by an expected count of zero is meaningless here.

Combine categories only when the scientific question permits it. A merger chosen after inspecting the deviations can alter the reference calculation. Even a prespecified merger can hide two large discrepancies that cancel, as the final exercise demonstrates.
-/

/-!
Theorem 9.9. A perfect fit is the only zero

Let $`I` be a finite index set and $`E_i>0` in every cell. Prove that $`\sum_{i\in I}(O_i-E_i)^2/E_i=0` if and only if $`O_i=E_i` throughout $`I`.

Proof. Every contribution is nonnegative. If their sum vanishes, each contribution is bounded above by zero as well. A fraction with positive denominator is zero only when its numerator vanishes. A square vanishes only at zero, so the corresponding residual is zero. Conversely, if every residual is zero, summing the zero contributions gives zero.
-/

theorem perfectFit {ι : Type} (I : Finset ι) (O E : ι → ℝ)
    (hp : ∀ i ∈ I, 0 < E i) :
    (∑ i ∈ I, (O i - E i) ^ 2 / E i) = 0 ↔
      ∀ i ∈ I, O i = E i := by
  have h : ∀ i ∈ I, 0 ≤ (O i - E i) ^ 2 / E i :=
    fun i hi => div_nonneg (sq_nonneg _) (hp i hi).le
  constructor
  · intro hs i hi
    have hz := le_antisymm ((Finset.single_le_sum h hi).trans_eq hs)
      (h i hi)
    have hsq := (div_eq_zero_iff.mp hz).resolve_right (hp i hi).ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro he
    apply Finset.sum_eq_zero
    intro i hi
    rw [he i hi]
    simp

/-!
Example 9.10. Routing by region

In $`120` requests the observed counts are $`66,30,24`. Calculate the expected counts and Pearson statistic for the advertised probabilities.

Solution. The expected counts are $`60,40,20`. The residuals are $`6,-10,4`. The contributions are $`36/60=0.6`, $`100/40=2.5` and $`16/20=0.8`. Their sum is $`3.9`. With two degrees of freedom this falls below the approximate $`5\%` cutoff $`5.991`. The second region accounts for most of the discrepancy.
-/

theorem routing :
    (120 : ℝ) / 2 = 60 ∧ (120 : ℝ) / 3 = 40 ∧
    (120 : ℝ) / 6 = 20 ∧
    (66 - 60 : ℝ) ^ 2 / 60 + (30 - 40) ^ 2 / 40 +
      (24 - 20) ^ 2 / 20 = 3.9 ∧ (3.9 : ℝ) < 5.991 := by
  norm_num

/-!
#### Checking an exact reference by enumeration

For a small total $`N`, enumerate nonnegative count vectors with sum $`N`. Under the fully specified null each has probability $`N!\prod_j (q_j^{O_j}/O_j!)`, where the factorial denominator is taken separately for each category. Sum the weights of vectors with statistic at least the observed one. This exact ordering avoids a large-sample approximation.
-/

/-!
Reading note. A goodness-of-fit test compares one count vector with prespecified or fitted expectations. The total constraint and any fitted parameters affect the reference dimension.
-/

/-!
Exercise 9.11. A shortcut for Pearson calculations

Prove that for $`E>0`, $`(O-E)^2/E=O^2/E-2O+E`. Explain the shortcut obtained when observed and expected totals both equal $`N`.

Hint. Expand the squared discrepancy before dividing, then collect the linear terms across all cells.

Solution. Expand the square and divide each term by $`E`. Positivity allows the cancellation in the last two terms. Summing the identity over cells then replaces $`-2\sum O+\sum E` by $`-N`. This leads to $`\sum O^2/E-N`, which can lose numerical precision when the fit is nearly exact.
-/

theorem pearsonShortcut (O E : ℝ) (he : 0 < E) :
    (O - E) ^ 2 / E = O ^ 2 / E - 2 * O + E := by
  field_simp
  ring

/-!
Exercise 9.12. A small exact tail

Two independent trials have equal probabilities of success and failure. For success counts $`0,1,2` show the Pearson statistics against equal probabilities are respectively $`2,0,2`. Compute the exact upper-tail probability for an observed count of zero.

Hint. List all four ordered outcomes and include every outcome tied with the observed Pearson statistic.

Solution. Each category has expected count $`1`. For success count $`x`, the two residuals are $`x-1` and $`1-x`. Adding their squares gives the three stated values. Two of the four equally probable ordered outcomes, two successes or two failures, have statistic at least $`2`. Their total weight is $`2/4=1/2`. Grouped by success count $`0,1,2`, the three binomial weights are $`1/4,2/4,1/4`. The formal sum includes exactly the terms whose statistic reaches $`2`.
-/

theorem twoTrials :
    (0 - 1 : ℝ) ^ 2 + (1 - 0) ^ 2 = 2 ∧
    (1 - 1 : ℝ) ^ 2 + (1 - 1) ^ 2 = 0 ∧
    (2 - 1 : ℝ) ^ 2 + (1 - 2) ^ 2 = 2 ∧
    (∑ x ∈ ({0, 1, 2} : Finset ℝ),
      if 2 ≤ (x - 1) ^ 2 + (1 - x) ^ 2 then
        (if x = 1 then 2 / 4 else 1 / 4 : ℝ) else 0) = 1 / 2 := by
  norm_num [Finset.sum_insert]


/-!
#### What fitting costs

Consider category probabilities q, q and 1−2q, with 0 < q < 1/2. For counts (2,1,1) the probability is 4!/(2! 1! 1!) times q³(1−2q). Once the first two counts are known the last is fixed by the total. Fitting the combined share of the first two categories gives 2q = 3/4. Only their split remains free, leaving one asymptotic reference degree of freedom.

#### Reading the routing discrepancy

A chi-square variable with two degrees of freedom has density exp(−x/2)/2 for x ≥ 0. Integrating from 3.9 to infinity gives exp(−1.95), about 0.142. This approximation agrees with the comparison to 5.991 in the critical-value table. The calculation in Lean treats the printed cutoff as an exact decimal input.

#### Two meanings of an extreme outcome

Write the equally likely ordered outcomes as FF, FS, SF and SS, where S denotes success. Their Pearson scores are 2, 0, 0 and 2. A lower tail through zero successes contains only FF, giving 1/4. An upper tail through score 2 contains both FF and SS, giving 1/2. The scientific question determines which ordering to use.
-/

/-!
### Chapter review

The arithmetic of cell discrepancies is shared across sampling designs. To decide what the arithmetic means, check how the totals were obtained and which categories were combined.
-/

/-!
Exercise 9.13. A global shortcut

For arbitrary finite tables with positive fitted counts and both totals equal to $`N`, prove the summed shortcut from the cell identity above.

Hint. Sum the cell identity over the table and substitute the two known totals separately.

Solution. Apply the cell identity within the sum. Split the three terms by linearity and pull the factor $`2` outside the observed sum. Substitute the two total constraints. The last two terms combine to $`-2N+N=-N`. Only positivity and the matching totals are needed.
-/

theorem globalShortcut {ι : Type} (I : Finset ι) (O E : ι → ℝ)
    (N : ℝ) (hp : ∀ i ∈ I, 0 < E i)
    (ho : ∑ i ∈ I, O i = N) (he : ∑ i ∈ I, E i = N) :
    (∑ i ∈ I, (O i - E i) ^ 2 / E i) =
      (∑ i ∈ I, O i ^ 2 / E i) - N := by
  calc
    _ = ∑ i ∈ I, (O i ^ 2 / E i - 2 * O i + E i) := by
      exact Finset.sum_congr rfl (fun i hi => pearsonShortcut _ _ (hp i hi))
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ho, he]
      ring

/-!
Exercise 9.14. What merging categories erases

Let $`u,v` be two raw residuals and $`a,b>0` their expected counts. Characterize when merging preserves the statistic and prove

$$`\frac{u^2}{a}+\frac{v^2}{b}-\frac{(u+v)^2}{a+b} =\frac{(bu-av)^2}{ab(a+b)}\ge0.`

Hint. Combine the three fractions over a positive common denominator and test when the squared numerator vanishes.

Solution. Subtract the merged contribution from the two individual contributions and clear $`ab(a+b)`. The numerator becomes $`b^2u^2-2abuv+a^2v^2`, the square displayed. Pooling thus cannot increase the statistic when fitted counts are also pooled. No discrepancy is lost exactly when the two residuals have equal ratios to their expected counts.
-/

theorem mergingLoss (u v a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    u ^ 2 / a + v ^ 2 / b - (u + v) ^ 2 / (a + b) =
      (b * u - a * v) ^ 2 / (a * b * (a + b)) ∧
    0 ≤ (b * u - a * v) ^ 2 / (a * b * (a + b)) ∧
    (u ^ 2 / a + v ^ 2 / b = (u + v) ^ 2 / (a + b) ↔ u / a = v / b) := by
  have hs := add_pos ha hb
  have he : u ^ 2 / a + v ^ 2 / b - (u + v) ^ 2 / (a + b) =
      (b * u - a * v) ^ 2 / (a * b * (a + b)) := by
    field_simp
    ring
  refine ⟨he, by positivity, ?_⟩
  have h : a * b * (a + b) ≠ 0 := by positivity
  rw [← sub_eq_zero, he, div_eq_zero_iff, or_iff_left h,
      sq_eq_zero_iff, sub_eq_zero, div_eq_div_iff ha.ne' hb.ne',
      mul_comm b, mul_comm a v]


/-!
#### Why the totals matter

The routing shortcut gives 66²/60 + 30²/40 + 24²/20 = 123.9. Subtracting the common total of 120 recovers 3.9. If the observed total is M and the fitted total is N, summing the cell identity gives a correction of N−2M. The two total hypotheses in the last rewrite are exactly what reduces this correction to −N.

#### What the pooled count hides

Take expected counts 10 and 10 and observations 14 and 6. The individual contributions total 16/10 + 16/10 = 3.2, yet the merged count matches its expectation exactly. Equal relative discrepancies, as in 12 and 12 against those same expectations, preserve the statistic. When categories merge, recompute the reference degrees of freedom before comparing tail probabilities.
-/

end C09

namespace C10

open Finset

/-!
## 10. Regression inference and prediction

[Read pages 148–157](books/Statistics.pdf#page=148) · [Practice](MathBooks/StatisticsPractice/?chapter=10)

 * [10.1 Fitting a line and quantifying uncertainty · 149](books/Statistics.pdf#page=149)
 * [10.2 Decomposing variation and testing a slope · 153](books/Statistics.pdf#page=153)
 * [Chapter 10 exercises · 156](books/Statistics.pdf#page=156)

A sensor sits on a test bench. Five settings of a dial give five readings. The technician wants a calibration line, the engineer wants a plausible range for tomorrow's reading, and a reviewer wants to know whether changing the setting makes any detectable difference. They can all use one fit. They cannot all use the same interval.

We will keep the observations visible throughout the calculation. First we will derive the weight of each reading in a prediction and quantify the uncertainty inherited from its data. Then we will locate a particular line by minimizing a quadratic. Finally we will connect three summaries of the evidence for a slope. Each step separates an algebraic identity from the sampling assumptions used to interpret it.
-/

/-!
### 10.1 · Fitting a line and quantifying uncertainty

A simple linear regression models the conditional mean of a response $`Y` at a numerical input $`x` by $`\beta_0+\beta_1x`. For the usual exact small-sample intervals, condition on the inputs and assume

$$`Y_i=\beta_0+\beta_1 x_i+\epsilon_i,\qquad \epsilon_i\ \text{independent with law }N(0,\sigma^2),\quad \sigma>0.`

The slope is the expected change per unit of input. The intercept has a physical interpretation only when zero is a meaningful setting. Examine the scatterplot for curvature before fitting. After fitting, plot residuals against fitted values and run order. A widening cloud challenges the common-variance assumption. Drift challenges independence.

Let $`S_{uv}=\sum_i(u_i-\bar u)(v_i-\bar v)`. The fitted intercept and slope minimize the sum of squared residuals. For a fixed slope $`b`, the best intercept is $`\bar y-b\bar x` because the residuals must average zero. Substitution leaves the quadratic $`S_{yy}-2bS_{xy}+b^2S_{xx}`. Provided $`S_{xx}>0`, use

$$`b_1=S_{xy}/S_{xx},\quad b_0=\bar y-b_1\bar x,\quad s^2=\frac{\sum_i(y_i-b_0-b_1x_i)^2}{n-2}.`

Two fitted coefficients consume two degrees of freedom. When $`n>2` and $`s>0`, the slope test for $`H_0:\beta_1=b_*` uses $`(b_1-b_*)/(s/\sqrt{S_{xx}})` with a Student $`t_{n-2}` reference law. For a two-sided confidence level $`1-\alpha`, take $`c=t_{n-2,1-\alpha/2}`. The slope interval is $`b_1\pm cs/\sqrt{S_{xx}}`.

At $`x_0`, let $`h=1/n+(x_0-\bar x)^2/S_{xx}`. Center both intervals at $`\hat y_0=b_0+b_1x_0`. Use $`cs\sqrt h` for the mean and $`cs\sqrt{1+h}` for an independent new reading. The extra variance accounts for fresh noise. Neither formula protects against extending a line beyond its usable range.
-/

/-!
Theorem 10.1. The variance factor for a fitted mean

Let $`I` be a nonempty finite set of $`n` observations, $`u_i=x_i-\bar x` with $`\sum u_i=0`, $`A=\sum u_i^2>0` and $`d=x_0-\bar x`. Show that the prediction weights $`w_i=1/n+du_i/A` satisfy

$$`\sum_i w_i^2=1/n+d^2/A.`

Proof. The least-squares line from Chapter 2 gives $`\hat y_0=\bar y+d\sum_i u_iy_i/A=\sum_i w_i y_i`. Squaring each weight gives a constant term $`1/n^2`, a term proportional to $`u_i` and a term $`(d/A)^2u_i^2`. The middle terms sum to zero. The other sums reduce to $`1/n` and $`d^2/A`. For independent errors of variance $`\sigma^2`, multiplying this sum of squared weights by $`\sigma^2` gives the variance of the fitted mean.
-/

theorem prediction_weights {ι : Type*} (I : Finset ι) (u : ι → ℝ)
    (n A d : ℝ) (hn : 0 < n) (hc : (I.card : ℝ) = n)
    (hu : ∑ i ∈ I, u i = 0)
    (hA : 0 < A) (hs : ∑ i ∈ I, (u i)^2 = A) :
    (∑ i ∈ I, (1/n+d*u i/A)^2) = 1/n+d^2/A := by
  have split : ∀ i, (1/n+d*u i/A)^2 =
      (1/n)^2 + u i*(2*d/(n*A)) + (u i)^2*(d/A)^2 := by
    intro i
    ring
  simp_rw [split]
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
    hc, ← sum_mul, ← sum_mul, hu, hs, zero_mul, add_zero]
  field_simp

/-!
Example 10.2. A calibration certificate

At settings $`0,1,2,3,4` the readings are $`11,11,14,15,19`. Express the entire residual sum of squares for a line $`a+bx` as a constant plus two nonnegative terms. Identify the best fit.

Solution. The means are $`2` and $`14`. Centering gives $`S_{xx}=10` and $`S_{xy}=20`, so $`b_1=2` and $`b_0=10`. The residuals $`1,-1,0,-1,1` sum to zero and their products with $`x` also sum to zero. Expanding around this fit therefore removes both cross terms. The result is $`4+5(a+2b-14)^2+10(b-2)^2`. The lower bound $`4` is attained precisely when $`b=2` and $`a=10`.
-/

theorem bench_loss (a b : ℝ) :
    (11-a)^2 + (11-a-b)^2 + (14-a-2*b)^2 +
      (15-a-3*b)^2 + (19-a-4*b)^2 =
      4 + 5*(a+2*b-14)^2 + 10*(b-2)^2 ∧
    (4 + 5*(a+2*b-14)^2 + 10*(b-2)^2 = 4 ↔
      a = 10 ∧ b = 2) := by
  constructor
  · ring
  constructor
  · intro h
    have hb : b = 2 := by
      by_contra hn
      nlinarith [sq_nonneg (a+2*b-14), sq_pos_of_ne_zero
        (sub_ne_zero.mpr hn)]
    subst b
    exact ⟨by nlinarith [sq_nonneg (a-10)], rfl⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

/-!
#### Curves with linear coefficients

If residuals bend, try $`\beta_0+\beta_1x+\beta_2x^2`. The columns $`1,x,x^2` are known once the settings are chosen, so least squares is still linear in the unknown coefficients. A response $`a(1-e^{-bx})` instead puts an unknown parameter inside an exponential. Fitting it typically requires numerical optimization. New predictions should respect the physical domain in either model.
-/

/-!
Reading note. Report slope units, residual spread and the range of observed inputs. Identify the prediction target before choosing a standard error.
-/

/-!
Exercise 10.3. Two intervals at one setting

For the bench fit at $`x_0=2`, compute the estimated variances for the fitted mean and a prediction error. Give each as an exact fraction.

Hint. Evaluate leverage at the central setting and identify the extra variance contributed by an independent future reading.

Solution. The residual variance estimate is $`4/3`. At the central setting the distance term vanishes, leaving $`h=1/5`. Multiplying $`4/3` by $`1/5` and $`6/5` gives $`4/15` and $`8/5`. The intervals are centered at $`14` and their half-widths are the square roots of these answers times the same critical value.
-/

theorem central_variances :
    (4/3 : ℝ) * (1/5 + (2-2)^2/10) = 4/15 ∧
    (4/3 : ℝ) * (1 + 1/5 + (2-2)^2/10) = 8/5 := by
  norm_num

/-!
Exercise 10.4. Where is the line most precise?

Let $`u` be the reciprocal sample size, $`m` the mean input and $`A>0` its centered sum of squares. Show that $`u+(x-m)^2/A` is at least $`u`, with equality exactly at $`x=m`.

Hint. Isolate the squared distance term and ask when dividing by a positive quantity can give zero.

Solution. A squared distance is nonnegative. Dividing by a positive constant preserves the inequality. Equality forces the quotient to vanish and hence its numerator to vanish. A squared distance can vanish only at the center. This argument also applies if the mean input lies between two settings that were actually measured.
-/

theorem minimum_leverage (x m A u : ℝ) (h : 0 < A) :
    u ≤ u + (x-m)^2/A ∧ (u + (x-m)^2/A = u ↔ x = m) := by
  refine ⟨le_add_of_nonneg_right (div_nonneg (sq_nonneg _) h.le), ?_⟩
  simp [div_eq_zero_iff, h.ne', sub_eq_zero]


/-!
#### Which prediction carries more noise?

In Figure 10.1 the fitted line is 10 + 2x, so at x = 2 both predictions equal 14. A new measurement adds fresh instrument noise to the uncertainty in the fitted mean. This gives the wider band. Pointwise coverage concerns a setting selected in advance. Covering the entire line in one experiment is a different requirement.

#### From squared loss to a slope test

Let u and v denote mean input and response. The intercept contributes n(a + bu − v)² to the loss because centered deviations sum to zero. Minimizing gives a = v − bu. For positive Sxx, weighting errors by centered inputs divided by Sxx gives slope variance σ²/Sxx. Under Gaussian sampling with n > 2, the residual sum of squares divided by σ² is chi-square with n−2 degrees and independent of the slope.

#### The missing covariance terms

The n constant terms sum to one. The remaining terms sum to zero because the inputs were centered. In the variance of the weighted sum every mixed covariance vanishes by independence, leaving σ² times the sum of squared weights computed in the theorem. A fresh observation has zero covariance with each old reading. Subtracting the fitted mean from it therefore adds σ² to the prediction variance.

#### Why every perturbation costs error

The fitted residuals are 1, −1, 0, −1 and 1. Their sum is zero, and their dot product with the centered settings is −2 + 1 + 0 − 1 + 2 = 0. Thus a change in height at x = 2 and a change in slope incur separate squared penalties. The height is a + 2b, so zero penalties force b = 2 and a = 10.

#### Putting the intervals in response units

For the central setting, the three-degree Student multiplier is about 3.182. Multiplying it by √(4/15) gives a margin of about 1.64 for the fitted mean. Multiplying it by √(8/5) gives about 4.03 for one future reading. The corresponding 95% intervals are \[12.36, 15.64\] and \[9.97, 18.03\], each centered at 14.
-/

/-!
### 10.2 · Decomposing variation and testing a slope

Compare the fitted line with a baseline that always predicts $`\bar y`. Write $`e_i=y_i-\hat y_i`. Squaring $`y_i-\bar y=(\hat y_i-\bar y)+e_i` and summing would usually leave a cross term. Here it vanishes. The fitted deviations are multiples of $`x_i-\bar x`, and the normal equations give $`\sum e_i=\sum x_i e_i=0`. Consequently

$$`\underbrace{S_{yy}}_{\text{total}} = \underbrace{b_1^2 S_{xx}}_{\text{regression}}+ \underbrace{\sum_i e_i^2}_{\text{error}}.`

An analysis of variance (ANOVA) table divides each sum of squares by its degrees of freedom. Regression has one degree of freedom, error has $`n-2`, and total has $`n-1`. The statistic $`F=b_1^2S_{xx}/s^2` compares the two mean squares. Under the Gaussian model with zero slope it follows $`F_{1,n-2}`. Its upper tail gives the same probability as the two-sided slope test because the statistic is $`t^2`. Squaring removes the direction, so a directional question still needs the signed estimate.

When $`S_{yy}>0`, the explained fraction $`R^2=b_1^2S_{xx}/S_{yy}` equals $`r^2`, where $`r=S_{xy}/\sqrt{S_{xx}S_{yy}}` is the sample correlation. With random independent pairs from a nonsingular bivariate Normal law, testing zero population correlation uses $`r\sqrt{(n-2)/(1-r^2)}`. With fixed experimental settings, the slope is usually the better scientific target. A high explained fraction alone says little about calibration error in the original units.
-/

/-!
Lemma 10.5. Why a cross term vanishes

Let $`E=\sum e_i` and $`P=\sum x_i e_i`. Show that the summed cross term $`2b(P-mE)` is zero under the normal equations $`E=P=0`, for any centering constant $`m`.

Proof. Distribute the multiplication in $`\sum_i 2b(x_i-m)e_i`. Its first part is $`2bP` and its second part is $`-2bmE`. Both vanish separately. This identifies the role played by the intercept. In a fit forced through zero the condition on $`E` can fail, so a decomposition around $`\bar y` needs separate justification.
-/

theorem cross_term (b m E P : ℝ) (hE : E = 0) (hP : P = 0) :
    2*b*(P-m*E) = 0 := by
  rw [hE, hP]
  ring

/-!
Example 10.6. From readings to the ANOVA table

For the sensor data, calculate $`S_{yy}`, the regression sum of squares, $`F` and $`R^2`. Use the centered responses themselves to check the total.

Solution. Subtract $`14` from each reading. Squaring and summing $`-3,-3,0,1,5` gives $`44`. Regression accounts for $`2^2\cdot10=40`, leaving $`4` for residuals. The ratio of mean squares is $`40/(4/3)=30`. The fraction explained is $`40/44=10/11`. The residual signs still merit inspection because five readings offer little evidence about the shape of the noise.
-/

theorem bench_table :
    ((11-14 : ℝ)^2 + (11-14)^2 + (14-14)^2 +
      (15-14)^2 + (19-14)^2 = 44) ∧
    (2 : ℝ)^2*10 = 40 ∧
    (40 : ℝ)/(4/3) = 30 ∧ (40 : ℝ)/44 = 10/11 := by
  norm_num

/-!
Reading note. A least-squares line with an intercept splits total variation into explained and residual parts. The slope test and regression ANOVA use the same information for a two-sided question.
-/

/-!
Exercise 10.7. Two tests in one

For a slope $`b`, residual scale $`s>0` and $`A=S_{xx}>0`, prove that the square of the slope statistic against zero is the regression $`F` statistic.

Hint. Replace the slope standard error by the residual scale divided by the square root of input variation.

Solution. Squaring $`b/(s/\sqrt A)` gives $`b^2/(s^2/A)`. Use $`(\sqrt A)^2=A` and cancel the two nested denominators to get $`b^2A/s^2`. The argument uses the scale itself, so it remains valid without first rounding a standard error.
-/

theorem slope_test_square (b s A : ℝ) (hs : 0 < s) (hA : 0 < A) :
    (b/(s/Real.sqrt A))^2 = b^2*A/s^2 := by
  rw [div_pow, div_pow, Real.sq_sqrt hA.le]
  field_simp

/-!
Exercise 10.8. Correlation from the table

Suppose $`q` is the explained fraction, $`T>0` is total variation and $`d>0` is the residual degrees of freedom. If $`0\le q<1`, express $`F` in terms of $`q` and $`d` only.

Hint. Write the explained and residual sums as complementary fractions of the same total before forming their ratio.

Solution. Regression accounts for $`qT` and residuals account for $`(1-q)T`. Divide the latter by $`d` before forming the ratio. Cancellation of $`T` leaves $`dq/(1-q)`. Substituting $`q=r^2` gives the square of the correlation statistic.
-/

theorem ratio_from_share (T d q : ℝ) (hT : 0 < T) (hd : 0 < d)
    (hq : q ∈ Set.Ico (0 : ℝ) 1) :
    q*T / ((1-q)*T/d) = d*q/(1-q) := by
  have hp := sub_pos.mpr hq.2
  field_simp


/-!
#### Deriving the two zero sums

Write each residual as centered response minus fitted slope b times centered input. Its sum vanishes. Multiplying by the centered input and summing gives Sxy − b Sxx = 0 by the slope formula. Restoring the input mean adds that mean times the zero residual sum. These two equations cancel the mixed term in the partition. A perfect fit has zero residual scale, so the usual finite t and F ratios require separate treatment.

#### Reading the sensor table

The regression row has sum of squares 40 on one degree of freedom, hence mean square 40. Error contributes 4 on three degrees, hence mean square 4/3. The total is 44 on four degrees. The ratio 30 exceeds the 5% cutoff 10.13 for (1,3) degrees. The signed slope statistic is +√30 because the fitted line rises.
-/

/-!
### Chapter review

The same observations support estimation, comparison and prediction. A useful audit changes the measurement scale or the design and asks which conclusions survive. Keep the distinction between an identifiable slope and a well-defined prediction at one observed setting.
-/

/-!
Exercise 10.9. Changing input units

Let $`x'=u+vx` with $`v\ne0`. Prove that transforming the intercept and slope to $`a-bu/v` and $`b/v` preserves each fitted value. Also show that the contribution $`b^2A` to explained variation is unchanged when the centered sum of squares becomes $`v^2 A`.

Hint. Substitute the transformed input into the new fitted line and track the scale of its centered deviations.

Solution. Solving the unit conversion gives $`x=(x'-u)/v`. Substitution in $`a+bx` produces the transformed line. Centering cancels the translation and leaves each centered input multiplied by $`v`. The squared scale factor on $`A` cancels the reciprocal square on the slope, even for a scale reversal.
-/

theorem input_units (x a b u v A : ℝ) (hv : v ≠ 0) :
    (a-b*u/v) + (b/v)*(u+v*x) = a+b*x ∧
    (b/v)^2*(v^2*A) = b^2*A := by
  constructor
  · field_simp
    ring
  · field_simp

/-!
Exercise 10.10. A dial that never moves

Suppose every observation is taken at setting $`m`. Construct a distinct slope giving exactly the same residual for every reading $`y`. Explain the obstacle to inference.

Hint. Increase the slope by one unit and adjust the intercept to keep the fitted height at m fixed.

Solution. Add a nonzero amount $`t` to the slope and subtract $`tm` from the intercept. The two changes cancel at $`m`. Thus every squared residual, and hence the whole objective, stays fixed. The design has $`S_{xx}=0` and the readings identify only a mean at the common setting. Repeating that setting cannot resolve the slope.
-/

theorem fixed_input (m a b t : ℝ) (ht : t ≠ 0) :
    b+t ≠ b ∧ ∀ y : ℝ, y-((a-t*m)+(b+t)*m) = y-(a+b*m) := by
  constructor
  · intro h
    exact ht (by linarith)
  · intro y
    ring

/-!
Theorem 10.11. Orthogonality cancels the entire cross term

On a finite set of observations suppose the residuals sum to zero and their products with the inputs also sum to zero. Then the sum of twice the product of each residual with the centered fitted value b times the difference between the input and m is zero, for every b and m.

Proof. Expand each term as a multiple of the input times the residual minus a multiple of the residual itself. Move each constant outside the sum and use the two normal equations. This supplies the summation step in Lemma 10.5.
-/

theorem centeredCross {ι : Type*} (I : Finset ι) (x e : ι → ℝ) (b m : ℝ)
    (h₀ : ∑ i ∈ I, e i = 0) (h₁ : ∑ i ∈ I, x i * e i = 0) :
    ∑ i ∈ I, 2*b*(x i-m)*e i = 0 := by
  calc
    _ = ∑ i ∈ I, (2*b*(x i*e i) - (2*b*m)*e i) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h₀, h₁]
      ring



/-!
#### Two lines that agree at one setting

Take m = 2. Both the line 10 + 2x and the line 8 + 3x predict 14 there, yet at x = 4 their predictions are 18 and 20. In general the shift in prediction is t(x−m). Observations confined to m can estimate the mean at m while leaving every prediction away from it dependent on the chosen slope.
-/

end C10

namespace C11

/-!
## 11. Multiple regression

[Read pages 158–166](books/Statistics.pdf#page=158) · [Practice](MathBooks/StatisticsPractice/?chapter=11)

 * [11.1 Partial slopes and model comparisons · 159](books/Statistics.pdf#page=159)
 * [11.2 A throughput experiment · 162](books/Statistics.pdf#page=162)
 * [Chapter 11 exercises · 164](books/Statistics.pdf#page=164)

A laboratory tests two switches on an instrument. Each switch can change throughput, and switching both together might do more than the sum of their individual changes. A table of pairwise correlations cannot answer every question about this design. We need to say what is being held fixed, what else enters the model, and what residual pattern would argue for a different model.

We begin with partial slopes and the geometry of adjustment. Then we fit nested models to eight throughput readings. The case makes an unusual feature of balanced experiments visible. Adding an important predictor can substantially reduce residual error without moving an existing slope at all.
-/

/-!
### 11.1 · Partial slopes and model comparisons

For $`n` observations and $`p` predictors, put a leading column of ones into a design matrix $`X`. Row $`i` holds the settings used for observation $`i`. The multiple linear regression model is

$$`Y=X\beta+\epsilon,\qquad \epsilon\mid X\sim N_n(0,\sigma^2 I_n).`

Here $`\beta` contains $`p+1` coefficients. With additive predictors, a slope describes the change in conditional mean for a one-unit increase in its predictor holding all the others fixed. Such comparisons may have little empirical support if predictors move together. Interactions change the interpretation further.

Least squares minimizes $`\|Y-Xb\|^2`. The normal equations $`X^\top(Y-Xb)=0` say that residuals are perpendicular to every design column. With full column rank the unique solution is $`\hat\beta=(X^\top X)^{-1}X^\top Y`. Numerical software generally solves a factorized system to avoid explicitly inverting this matrix. Writing $`d=n-p-1>0`, set $`s^2=\mathrm{SSE}/d`, with $`\mathrm{SSE}=\sum_i e_i^2`. The estimated covariance matrix is $`s^2(X^\top X)^{-1}`. Its $`j`th diagonal entry gives the squared standard error of $`\hat\beta_j`. Divide the estimate minus the null value by its positive standard error for a $`t_d` test. A two-sided interval adds and subtracts $`t_{d,1-\alpha/2}` times that error.

For a reduced model nested in a full one, impose $`q` independent restrictions. On the same observations compare their error sums by

$$`F=\frac{(\mathrm{SSE}_R-\mathrm{SSE}_F)/q}{\mathrm{SSE}_F/d}.`

Under the restrictions and the stated model, the reference law is $`F_{q,d}`, using the full model's $`d`. Comparing with an intercept alone tests all $`p` slopes together. For positive total variation $`T`, the fraction explained is $`1-\mathrm{SSE}/T`. It cannot decrease when predictors enter the model. This property alone cannot justify adding a predictor.
-/

/-!
Theorem 11.1. Adjusting for a second predictor

For centered predictors $`x,z`, write $`A=\sum x_i^2`, $`B=\sum x_i z_i`, $`C=\sum z_i^2`, $`U=\sum x_i y_i` and $`V=\sum z_i y_i`. Given $`Ab+Bc=U` and $`Bb+Cc=V` with $`AC-B^2>0`, recover both fitted slopes.

Proof. Multiply the first equation by $`C` and subtract $`B` times the second. The coefficient of $`c` cancels and the coefficient of $`b` becomes $`AC-B^2`. To find $`c`, multiply the second equation by $`A` and subtract $`B` times the first. The same positive determinant permits both divisions.
-/

theorem partial_slopes (A B C U V b c : ℝ)
    (hx : A*b+B*c = U) (hz : B*b+C*c = V)
    (hd : 0 < A*C-B^2) :
    b = (C*U-B*V)/(A*C-B^2) ∧ c = (A*V-B*U)/(A*C-B^2) := by
  rw [← hx, ← hz]
  constructor <;> apply (eq_div_iff hd.ne').mpr <;> ring

/-!
Example 11.2. Sign reversal after adjustment

Suppose $`A=C=10`, $`B=8`, $`U=3` and $`V=6`. Determine the sign of the slope on $`x` when used alone and find both slopes when the predictors enter together.

Solution. Alone, $`x` has slope $`3/10`. The determinant in the joint calculation is $`100-64=36`. The numerator for $`x` becomes $`30-48=-18`, producing $`-1/2`. For $`z` it is $`60-24=36`, producing $`1`. The positive marginal association partly reflects variation in $`z` that moves with $`x`.
-/

theorem adjusted_sign :
    (3 : ℝ)/10 > 0 ∧
    (10*3-8*6 : ℝ)/(10*10-8^2) = -1/2 ∧
    (10*6-8*3 : ℝ)/(10*10-8^2) = 1 := by
  norm_num

/-!
#### An indicator alongside a continuous variable

For a binary indicator $`g`, the model $`a+bx+cg` uses parallel lines separated by $`c`. Including $`dxg` changes the fitted slope to $`b+d` in group one. The fitted group difference becomes $`c+dx`, so it is worth centering $`x` at the setting where the comparison matters most.
-/

/-!
Reading note. A partial slope belongs to a specified model. Check the rank and the range of supported comparisons. Use a partial $`F` test for a block of restrictions.
-/

/-!
Exercise 11.3. Omitting a related variable

Suppose the first normal equation is $`Ab+Bc=U` with $`A>0`. Express the difference between the single-predictor slope $`U/A` and the adjusted slope $`b`. Under what condition is this difference positive?

Hint. Substitute the full normal equation for U and use positivity of A to determine the sign.

Solution. Subtract $`Ab` from $`U` before dividing by $`A`. The resulting gap is $`Bc/A`. Because $`A>0`, the gap is positive exactly when $`B` and $`c` have the same nonzero sign. Both a relation between the predictors and a contribution from the omitted predictor are needed for a shift.
-/

theorem slope_shift (A B U b c : ℝ) (hA : 0 < A)
    (h : A*b+B*c = U) :
    U/A - b = B*c/A ∧ (b < U/A ↔ 0 < B*c) := by
  rw [← h]
  constructor
  · field_simp
    ring
  · rw [lt_div_iff₀ hA]
    constructor <;> intro hx <;> nlinarith

/-!
Exercise 11.4. Which model has the larger adjusted score?

A full model has $`d>0` residual degrees of freedom and residual sum $`E>0`. Its reduced model has $`d+q` degrees and sum $`R`, with $`q>0`. Prove $`E/d<R/(d+q)` exactly when the partial $`F` statistic exceeds one.

Hint. Cross-multiply the two mean squares and group the reduction in residual sum on one side.

Solution. Since all denominators are positive, the first inequality becomes $`E(d+q)<Rd`. Rearrange it as $`Eq<(R-E)d`, then divide by $`dq`. This says the mean reduction per extra predictor exceeds the full residual mean square. For fixed $`n` and $`T>0`, adjusted $`R^2=1-(\mathrm{SSE}/d)/(T/(n-1))` therefore increases precisely at this threshold. One is generally a different threshold from a prespecified significance cutoff.
-/

theorem adjusted_score (E R d q : ℝ)
    (he : 0 < E) (hd : 0 < d) (hq : 0 < q) :
    E/d < R/(d+q) ↔ 1 < ((R-E)/q)/(E/d) := by
  rw [one_lt_div (div_pos he hd)]
  rw [div_lt_div_iff₀ hd (add_pos hd hq), div_lt_div_iff₀ hd hq]
  constructor <;> intro h <;> nlinarith


/-!
#### Reading the two switch effects

At z = −1 the mean throughput climbs from 16 to 20 batches per hour. At z = 1 it climbs from 18 to 26. The changes are 4 and 8. Two replicate runs contribute to each mean. At x = −1 both pairs include a reading of 17, so their small horizontal marks overlap in the figure.

#### What rank means in this experiment

Rows (1,−1,−1) and (1,1,1) encode two runs with their switches locked together. The last two columns agree, so moving a coefficient from one to the other preserves the fit. Full column rank rules out such changes. In the normal equations the transpose takes dot products of each column with the residual vector. The partial F comparison requires independent linear restrictions and a positive error mean square under the Gaussian model.

#### Accounting for the sign reversal

Here the single-predictor slope is 0.3 and the adjusted slope is −0.5. Their difference is 0.8, exactly the product of the fitted z slope, 1, and B/A = 8/10. The common movement of the two predictors accounts for the shift. A causal interpretation would also need a study design that supports changing x while holding z fixed.
-/

/-!
### 11.2 · A throughput experiment

The two instrument switches $`x` and $`z` use codes $`-1` and $`+1`. The laboratory runs each setting twice in randomized order and measures completed batches per hour. Assume each run begins from a reset instrument. Here are the readings grouped by setting.

$$`\begin{array}{rr|rr|r} x&z&\text{run 1}&\text{run 2}&\text{mean}\\ \hline -1&-1&15&17&16\\ -1& 1&17&19&18\\ 1&-1&19&21&20\\ 1& 1&25&27&26 \end{array}`

Start by averaging within each level of $`x`. The means are $`17` and $`23`, so the one-predictor slope is $`3` per code unit. The change between switch positions is twice that amount. Likewise the means for $`z` are $`18` and $`22`. Each switch is equally often paired with each level of the other. The sample covariance between the two codes is zero. In the additive model the slopes stay at $`3` and $`2` with intercept $`20`.

Now compare the four observed cell means with the additive predictions $`15,19,21,25`. Their residual means are $`1,-1,-1,1`. That checkerboard is exactly the product $`xz`, suggesting the expanded model

$$`\widehat y=20+3x+2z+xz.`

The two readings per cell let us separate departures from additivity from within-cell noise. Inspect individual residuals in original run order as well. If the second replicate was always taken later, a drift could imitate a systematic change.

A model for counts of successes out of a fixed number of trials may need a different link and variance function. Chapter 14 returns to the idea of partial effects on the log-odds scale.
-/

/-!
Lemma 11.5. Why the balanced columns work

Take any four numbers $`a,b,c,d`. Show that the sum of squared values $`a+bx+cz+dxz` over the four combinations $`x,z=\pm1` is $`4(a^2+b^2+c^2+d^2)`.

Proof. Each column $`1,x,z,xz` has four entries of squared value one. Products of distinct columns contain two plus signs and two minus signs, so every mixed term cancels. The inequality implicit in this formula is useful. Moving any coefficient away from a fit that already reproduces all four cell means costs a positive amount of squared error.
-/

theorem coded_norm (a b c d : ℝ) :
    (a-b-c+d)^2 + (a-b+c-d)^2 + (a+b-c-d)^2 +
      (a+b+c+d)^2 = 4*(a^2+b^2+c^2+d^2) := by
  ring

/-!
Example 11.6. Testing both switches

Compare the additive model with the intercept alone. Compute both residual sums from the data and the partial $`F` statistic.

Solution. The grand mean is $`20`, giving total variation $`120`. Relative to the additive predictions the residual pairs are $`(0,2)`, $`(-2,0)`, $`(-2,0)` and $`(0,2)`. Their squares total $`16`. Two slopes consume two extra degrees of freedom and the full additive model leaves $`8-3=5`. The statistic is $`((120-16)/2)/(16/5)=65/4`. The patterned residual means make the additive specification worth revisiting before using its reference law.
-/

theorem both_switches :
    (15-20 : ℝ)^2 + (17-20)^2 + (17-20)^2 + (19-20)^2 +
      (19-20)^2 + (21-20)^2 + (25-20)^2 + (27-20)^2 = 120 ∧
    (15-15 : ℝ)^2 + (17-15)^2 + (17-19)^2 + (19-19)^2 +
      (19-21)^2 + (21-21)^2 + (25-25)^2 + (27-25)^2 = 16 ∧
    ((120-16 : ℝ)/2)/(16/5) = 65/4 := by
  norm_num

/-!
Reading note. Pairwise summaries suggest candidate predictors. Residuals can reveal structure hidden by those summaries. In balanced coding, each switch change spans two code units.
-/

/-!
Exercise 11.7. The interaction test

Using the four fitted cell means, compute the residual sum of the expanded model and the partial $`F` statistic for adding $`xz` to the additive model.

Hint. Find the two deviations around each observed cell mean and count the additional fitted coefficients.

Solution. Each observation differs from its fitted cell mean by one in absolute value. Thus eight squared residuals contribute $`8`. The expanded model uses four coefficients and leaves four residual degrees of freedom. Adding the interaction removes $`8` units of error for a one-degree-of-freedom cost, giving $`F=8/(8/4)=4`.
-/

theorem interaction_test :
    4*((-1 : ℝ)^2+1^2) = 8 ∧
    ((16-8 : ℝ)/1)/(8/4) = 4 := by
  norm_num

/-!
Exercise 11.8. Decoding a conditional comparison

At an arbitrary $`z`, calculate the fitted change when $`x` moves from low to high under the expanded model. Evaluate it at both observed levels of $`z`.

Hint. Hold z fixed and collect the terms containing x before subtracting low from high.

Solution. Subtract the prediction at $`x=-1` from the one at $`x=1`. The common terms cancel and both the main slope and the interaction acquire a factor of two. The result $`6+2z` gives $`4` at low $`z` and $`8` at high $`z`. Quoting the marginal change of $`6` hides this variation.
-/

theorem switch_change (z : ℝ) :
    (20+3+2*z+z) - (20-3+2*z-z) = 6+2*z ∧
    (6+2*(-1) : ℝ) = 4 ∧ (6+2*1 : ℝ) = 8 := by
  exact ⟨by ring, by norm_num, by norm_num⟩


/-!
#### Recovering the balanced fit

In table order the product column reads 1, −1, −1, 1. Its dot product with the cell means is 16−18−20+26 = 4. Dividing by four gives the interaction coefficient 1. Applying the same operation to the columns for the intercept, x and z gives 20, 3 and 2. The grouped table preserves these calculations but loses chronological order, so drift requires the original run log.

#### Testing the additive model

In the order (1,x,z,xz), the four rows are (1,−1,−1,1), (1,−1,1,−1), (1,1,−1,−1) and (1,1,1,1). Repeating every row doubles the squared norm. The additive comparison tests whether both switch slopes vanish, with reference degrees of freedom (2,5) under the Gaussian additive model. A systematic xz pattern challenges that model and motivates the next comparison.
-/

/-!
### Chapter review

Adjustment can clarify a comparison, leave it unchanged, or make it impossible to estimate. The following problems contrast a deliberately balanced design with one in which the two switches are locked together.
-/

/-!
Exercise 11.9. Certifying the entire fitted surface

Suppose we perturb the fitted coefficients of $`1,x,z,xz` by $`a,b,c,d`. With residuals $`-1,1` at the original cell fits, show that the total squared error becomes $`8+8(a^2+b^2+c^2+d^2)`.

Hint. Pair the two opposite residuals within each cell before summing over the four switch combinations.

Solution. For any cell perturbation $`u`, the two residuals become $`-1-u,1-u`. Their squared sum is $`2+2u^2`. Sum this identity over four cells. The constant contributes $`8` and twice the balanced-column identity gives the rest. The result certifies that a change in one coefficient cannot be compensated by changing another.
-/

theorem throughput_loss (a b c d : ℝ) :
    let L := fun u : ℝ => (-1-u)^2+(1-u)^2
    L (a-b-c+d) + L (a-b+c-d) + L (a+b-c-d) + L (a+b+c+d) =
      8 + 8*(a^2+b^2+c^2+d^2) := by
  dsimp
  ring

/-!
Exercise 11.10. Locked switches

If every observed row has $`z=x`, construct a family of additive models with identical fitted values on those rows. Compute the difference between predictions from the shifted and original models at $`(x,z)=(1,-1)`.

Hint. Transfer an arbitrary amount from one slope to the other, then evaluate the change where the switches disagree.

Solution. Move $`t` units from the $`z` coefficient to the $`x` coefficient. The prediction changes by $`t(x-z)`, which vanishes on the measured rows and equals $`2t` at the unmeasured setting. Hence even a perfect in-sample fit cannot settle that prediction without information separating the switches.
-/

theorem locked (a b c t : ℝ) :
    (∀ x : ℝ, a+(b+t)*x+(c-t)*x = a+b*x+c*x) ∧
    (a+(b+t)-(c-t)) - (a+b-c) = 2*t := by
  constructor
  · intro x
    ring
  · ring


/-!
#### What four residual degrees can tell us

The interaction statistic 4 falls below the 5% cutoff 7.71 on (1,4) degrees of freedom. Only two runs per cell inform the error estimate, so considerable uncertainty remains about the difference between the two switch effects. The formula 6 + 2z is defined for all real z. The experimental switches support direct comparisons only at −1 and 1.

#### When a coefficient can move freely

In the balanced design, the increase in squared error is eight times a sum of four squares. Equality with the minimum forces every perturbation to vanish. In the locked design, increasing the x slope by one and decreasing the z slope by one preserves every observed prediction. At (1,−1) the two changes reinforce one another and increase predicted throughput by two.
-/

end C11

namespace C12

open Finset

/-!
## 12. One-way analysis of variance

[Read pages 167–175](books/Statistics.pdf#page=167) · [Practice](MathBooks/StatisticsPractice/?chapter=12)

 * [12.1 Separating group effects from noise · 168](books/Statistics.pdf#page=168)
 * [12.2 Contrasts and simultaneous comparisons · 171](books/Statistics.pdf#page=171)
 * [Chapter 12 exercises · 174](books/Statistics.pdf#page=174)

Nine test panels receive one of three protective coatings. Each panel is exposed to abrasion until its coating fails. The factory would like to know whether average lifetime differs among the products. The design engineer has a more specific question. Does the experimental coating outlast the average of the two established products?

There is one categorical explanatory variable, called a factor, with three levels. A single omnibus test can ask whether all the population means agree. A planned contrast can ask the engineer's narrower question in hours. We will derive the arithmetic that links the two and examine what changes when the questions are chosen after seeing the results.
-/

/-!
### 12.1 · Separating group effects from noise

Let group $`i` contain $`n_i` independent experimental units and let $`N=\sum_{i=1}^k n_i`. For the classical fixed-effects one-way model, use $`Y_{ij}=\mu_i+\epsilon_{ij}` with independent $`N(0,\sigma^2)` errors and $`\sigma>0`. The $`k\ge2` levels are the particular groups of interest. For inference take $`N>k` and every group nonempty. The null hypothesis is $`\mu_1=\cdots=\mu_k`. Its alternative allows even a single differing mean.

Estimate each $`\mu_i` by $`\bar y_i`. Under the null, estimate their common value by the grand mean $`g=\sum_i n_i\bar y_i/N`. A large group therefore influences the common estimate more than a small one. Compare squared errors under the two fits.

$$`T=\sum_{i,j}(y_{ij}-g)^2,\quad W=\sum_{i,j}(y_{ij}-\bar y_i)^2,\quad B=\sum_i n_i(\bar y_i-g)^2.`

We will show $`T=W+B`. Within-group variation $`W` estimates noise after fitting $`k` means. Between-group variation $`B` measures the gain from those extra $`k-1` parameters. With $`W>0` the table is

$$`\begin{array}{l|ccc} \text{source} &\text{sum of squares}&\text{degrees of freedom}&\text{mean square}\\ \hline \text{groups}& B&k-1&B/(k-1)\\ \text{error}& W&N-k&W/(N-k)\\ \text{total}& T&N-1& \end{array}`

The ratio of the first mean square to the second has the $`F_{k-1,N-k}` law under the null and the stated model. Larger ratios give stronger evidence against equality. The denominator $`s_p^2=W/(N-k)` pools variance across groups.

Plot individual responses within groups. Different spreads combined with very different sample sizes can distort classical inference. Welch's one-way procedure allows unequal variances. It still requires independent units. Several readings on a single panel do not create several panels.
-/

/-!
Theorem 12.1. The within-group identity

On any nonempty finite index set $`I`, let $`m` be the average of the observations $`y_i`. For any reference $`g`, prove

$$`\sum_{i\in I}(y_i-g)^2=\sum_{i\in I}(y_i-m)^2+|I|(m-g)^2.`

Proof. Write each difference as $`(y_i-m)+(m-g)` before squaring. The summed cross term is $`2(m-g)(\sum y_i-|I|m)`, and the factor in parentheses is zero by the definition of $`m`. The common squared shift occurs once per index. Applying this identity to each group with its own mean and adding the results gives the ANOVA partition.
-/

theorem group_partition {ι : Type*} (I : Finset ι) (y : ι → ℝ)
    (g m : ℝ) (hi : I.Nonempty) (hm : m = (∑ i ∈ I, y i)/I.card) :
    (∑ i ∈ I, (y i-g)^2) =
      (∑ i ∈ I, (y i-m)^2) + (I.card : ℝ)*(m-g)^2 := by
  have hn : (I.card : ℝ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr hi).ne'
  have hc : ∑ i ∈ I, (y i-m) = 0 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hm, mul_div_cancel₀ _ hn]
    exact sub_self _
  have split : ∀ i, (y i-g)^2 =
      (y i-m)^2 + (y i-m)*(2*(m-g)) + (m-g)^2 := by
    intro i
    ring
  simp_rw [split]
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, hc, zero_mul,
    add_zero, sum_const, nsmul_eq_mul]

/-!
Example 12.2. Coatings on nine panels

Times to failure in hours are $`7,8,9` for A, $`9,10,11` for B and $`14,15,16` for C. Find the grand mean, both component sums of squares and the $`F` statistic.

Solution. Each triple is centered at its middle observation, giving means $`8,10,15`. The equally weighted grand mean is $`11`. The group deviations are $`-3,-1,4`, so $`B=3(9+1+16)=78`. Each group contributes $`2` to $`W`, hence $`W=6`. The mean squares are $`39` and $`1`, producing $`F=39` on $`2` and $`6` degrees of freedom. This large ratio does not specify which pair differs.
-/

theorem coating_table :
    (7+8+9+9+10+11+14+15+16 : ℝ)/9 = 11 ∧
    3*((8-11 : ℝ)^2+(10-11)^2+(15-11)^2) = 78 ∧
    3*((-1 : ℝ)^2+0^2+1^2) = 6 ∧
    ((78 : ℝ)/2)/(6/6) = 39 := by
  norm_num

/-!
#### When two groups are enough

For two groups let $`n,m` be the sample sizes, $`a,b` their means and $`s_p^2` the pooled variance. Then $`B=nm(a-b)^2/(n+m)` and the numerator has one degree of freedom. Dividing by $`s_p^2` yields the square of the pooled two-sample $`t` statistic. Both methods rely on a common variance.
-/

/-!
Reading note. One-way ANOVA compares the extra fit from separate means with variation remaining within groups. The group sizes enter both the grand mean and the between-group sum of squares.
-/

/-!
Exercise 12.3. Two unequal group sizes

For $`n,m>0` and $`g=(na+mb)/(n+m)`, derive the formula for $`B` used in the two-group comparison.

Hint. Express each group mean minus the weighted grand mean as a multiple of the difference between group means.

Solution. Subtract $`g` from $`a` and $`b` with common denominator $`n+m`. This gives $`m(a-b)/(n+m)` and $`-n(a-b)/(n+m)`. Weighting the squares by $`n,m` leaves numerator $`nm(m+n)(a-b)^2`. Cancel one copy of the positive total size.
-/

theorem two_groups (n m a b : ℝ) (hn : 0 < n) (hm : 0 < m) :
    let g := (n*a+m*b)/(n+m)
    n*(a-g)^2 + m*(b-g)^2 = n*m*(a-b)^2/(n+m) := by
  dsimp
  field_simp
  ring

/-!
Exercise 12.4. The variance behind a pooled estimate

Two groups of sizes $`4` and $`10` have sample variances $`9` and $`1` in squared hours. Find the pooled estimate and compare it with the unweighted average of the variances.

Hint. Recover each within-group sum of squares by multiplying its variance by its own residual degrees of freedom.

Solution. The within-group sums are $`(4-1)9=27` and $`(10-1)1=9`. Dividing their sum by the total $`12` residual degrees of freedom gives $`3`. The unweighted average is $`5`. The larger, less variable group carries more weight here. A variance ratio of nine also warrants examining whether pooling is appropriate.
-/

theorem pooled_variance :
    ((4-1)*9+(10-1)*1 : ℝ)/(4+10-2) = 3 ∧
    (3 : ℝ) < (9+1)/2 := by
  norm_num


/-!
#### A question decided before seeing the plot

Call C the experimental coating and A and B the established products. Assume random assignment of three independent panels per coating and complete observation of every failure time. The means in hours are 8, 10 and 15, with grand mean 11. The engineer can specify C versus the average of A and B in advance. The omnibus test asks about any departure from equal means.

#### Why pooling estimates the noise

For m independent observations, expected squared error about their true mean totals mσ². Centering at the sample mean subtracts m times the variance of that mean, or σ². Summing leaves (N−k)σ² by [Theorem 7.31](books/Statistics.pdf#page=126). Under the Gaussian null the between-group and within-group projections are orthogonal. Their squared lengths divided by σ² are independent chi-square variables with k−1 and N−k degrees. Dividing each by its degrees and taking their ratio gives the F law.

#### From one group to the whole table

Apply the within-group identity at the grand mean. Group A contributes 2 + 3·9 = 29, B contributes 2 + 3·1 = 5, and C contributes 2 + 3·16 = 50. Summing recovers total variation 84 = 6 + 78. The observed F of 39 exceeds the 5% cutoff 5.14 for two numerator and six denominator degrees of freedom.

#### Why the larger group gets more weight

The two sample variances carry weights 3/12 and 9/12 because estimating each group mean costs one degree of freedom. Pooling gives (3/12)·9 + (9/12)·1 = 3 squared hours and a standard deviation of √3 hours. Equal weighting gives 5 squared hours. If a common variance is implausible, the Welch comparison in Section 7.2 keeps the group contributions separate.
-/

/-!
### 12.2 · Contrasts and simultaneous comparisons

A contrast is a linear combination $`L=\sum_i c_i\mu_i` with coefficients summing to zero. This condition makes the comparison independent of an arbitrary common origin for measurements. A pairwise difference uses weights $`1,-1` with zeros elsewhere. Comparing one product with the average of two others uses weights $`1,-1/2,-1/2` in the appropriate order.

For a fixed nonzero contrast under the preceding common-variance model, use

$$`\hat L=\sum_i c_i\bar y_i,\qquad \mathrm{SE}(\hat L)=s_p\sqrt{\sum_i c_i^2/n_i}.`

Independence removes the covariance terms, while averaging $`n_i` independent errors divides their variance by $`n_i`. For a test of $`L=L_0`, the statistic $`(\hat L-L_0)/\mathrm{SE}(\hat L)` uses $`t_{N-k}`. Invert the two-sided test to get an interval. Display it in hours or other response units alongside the tail probability.

A single prespecified contrast and the largest of many observed differences answer different questions. For $`m` planned comparisons, a Bonferroni procedure gives each two-sided interval tail area $`\alpha/(2m)` per tail. The probability of any missed target is bounded by the sum of the $`m` individual error probabilities, at most $`\alpha`. For every pair of means, Tukey's method uses the studentized range. For unequal group sizes, the Tukey--Kramer half-width for groups $`i,j` is

$$`q_{1-\alpha;k,N-k}\,s_p\sqrt{(1/n_i+1/n_j)/2}.`

Check the family, adjustment and ordering of factor levels when interpreting software output. None of these adjustments repairs confounding or pseudoreplication.
-/

/-!
Theorem 12.5. What zero-sum weights buy

For three coefficients $`u,v,w`, prove that the weighted sum is invariant under every common shift of the means exactly when $`u+v+w=0`.

Proof. Expanding the shifted sum gives the unshifted sum plus $`t(u+v+w)`. If the coefficients add to zero this term vanishes for every $`t`. Conversely, invariance for the single shift $`t=1` makes the sum of the coefficients zero. This explains why a change from one measurement origin to another leaves a contrast untouched.
-/

theorem contrast_origin (a b c u v w : ℝ) :
    (∀ t : ℝ, u*(a+t)+v*(b+t)+w*(c+t) = u*a+v*b+w*c) ↔
      u+v+w = 0 := by
  constructor
  · intro h
    linarith [h 1]
  · intro h t
    calc
      _ = u*a+v*b+w*c + t*(u+v+w) := by ring
      _ = _ := by rw [h, mul_zero, add_zero]

/-!
Example 12.6. A planned durability comparison

Compare C with the simple average of A and B. Calculate the estimated contrast, its estimated variance and the square of the statistic for a zero contrast.

Solution. Use weights $`(-1/2,-1/2,1)`. The estimated improvement is $`15-(8+10)/2=6` hours. Each mean has estimated variance $`1/3`. Weighting by squared coefficients gives $`(1/4+1/4+1)/3=1/2`. Consequently $`t^2=36/(1/2)=72`. With a positive sign the signed statistic is $`\sqrt{72}` on six error degrees of freedom.
-/

theorem durability_contrast :
    (15 : ℝ)-(8+10)/2 = 6 ∧
    ((-1/2 : ℝ)^2+(-1/2)^2+1^2)/3 = 1/2 ∧
    (6 : ℝ)^2/(1/2) = 72 := by
  norm_num

/-!
#### Planning for power

Fix an improvement worth detecting before choosing a sample size. Under equal allocation $`n` per group the true standard deviation of a contrast is $`\sigma\sqrt{\sum c_i^2/n}`. Doubling $`n` reduces this scale by a factor $`\sqrt 2`. For exact planning the noncentral $`t` parameter is the true departure from $`L_0` divided by this standard deviation. Include the intended multiplicity threshold in the power calculation.
-/

/-!
Reading note. Choose weights to express the scientific question. Keep the contrast in interpretable units. Control the probability of at least one error over the family actually examined.
-/

/-!
Exercise 12.7. Splitting an error budget

There are three pairwise comparisons and a two-sided family error budget of $`0.05`. What tail probability should each Bonferroni interval use? Verify that the six tails exhaust the budget.

Hint. Allocate the family budget equally across comparisons before dividing each allowance between its two tails.

Solution. There are six tails, each allocated $`(1/20)/6=1/120`. Summing these allocations gives $`1/20`. Since the events may overlap, the sum is an upper bound on the chance of any failure. No independence of pairwise comparisons is required.
-/

theorem six_tails :
    (1/20 : ℝ)/(2*3) = 1/120 ∧ 6*(1/120 : ℝ) = 1/20 := by
  norm_num

/-!
Exercise 12.8. Changing the contrast scale

If all weights are multiplied by $`k\ne0`, a contrast estimate $`L` becomes $`kL` and its estimated variance $`V>0` becomes $`k^2V`. Prove that the squared statistic against zero is unchanged.

Hint. Square the rescaled contrast before inserting the transformed variance into the denominator.

Solution. The numerator acquires the same factor $`k^2` as the variance. Cancellation gives $`L^2/V`. For example, the contrast with weights $`(-1,-1,2)` has the same two-sided test as the engineer's comparison. A negative multiplier reverses the signed comparison and would require care in a one-sided test.
-/

theorem rescale_contrast (k L V : ℝ) (hk : k ≠ 0) (hV : 0 < V) :
    (k*L)^2/(k^2*V) = L^2/V := by
  field_simp


/-!
#### A confidence interval for a family

Independent mean estimates have zero covariance, so each contributes its variance times the square of its contrast weight. Taking the square root after pooling gives the standard error. For positive pooled spread, subtract and add the appropriate Student quantile times this error. With m planned two-sided intervals, assigning α/(2m) per tail bounds the probability of any miss by the sum of all 2m tail probabilities, at most α.

#### Reporting the gain in hours

With six error degrees of freedom, the 95% interval for the single prespecified contrast is 6 ± 2.447/√2 hours, approximately \[4.27, 7.73\]. The signed t statistic is positive, while squaring it loses the direction of improvement. Extending the claim to all three pairwise comparisons changes the critical level. The six tail allocations in Exercise 12.7 sum to the family budget.
-/

/-!
### Chapter review

The omnibus test pools directions in the space of group means. Two independent directions suffice to describe the relative positions of three means. We can make that geometric statement explicit and use it to identify where the variation in the coating data lies.
-/

/-!
Exercise 12.9. Two contrasts span the between-group variation

For equally sized groups with means $`a,b,c`, common size $`n` and $`g=(a+b+c)/3`, show

$$`n\big[(a-g)^2+(b-g)^2+(c-g)^2\big] =\tfrac n2(b-a)^2+\tfrac{2n}3\big(c-(a+b)/2\big)^2.`

Hint. Center the first two means at their midpoint, then measure that midpoint’s distance from the grand mean.

Solution. Let $`m=(a+b)/2`. The first two squared distances add to $`(b-a)^2/2+2(m-g)^2`. Since $`g=(2m+c)/3`, the remaining expression $`2(m-g)^2+(c-g)^2` is $`2(c-m)^2/3`. Multiply by the common size. The two directions isolate the established products and the improvement over their average.
-/

theorem orthogonal_partition (a b c n : ℝ) :
    let g := (a+b+c)/3
    n*((a-g)^2+(b-g)^2+(c-g)^2) =
      n/2*(b-a)^2 + 2*n/3*(c-(a+b)/2)^2 := by
  dsimp
  ring

/-!
Exercise 12.10. Which comparison drives the result?

For the three coating means, find the two contributions in the preceding identity and the fraction of $`B` attributable to the comparison involving C.

Hint. Evaluate each squared contrast with its sample-size coefficient before dividing the second contribution by the between-group total.

Solution. The established products differ by two hours, contributing $`(3/2)2^2=6`. The new coating differs from their average by six hours, contributing $`2\cdot 6^2=72`. These sum to $`78`, of which $`72/78=12/13` is in the second direction. This is a partition of the observed group variation. It says nothing about the proportion of individual panels that benefit.
-/

theorem variation_share :
    (3/2 : ℝ)*(10-8)^2 = 6 ∧
    (2*3/3 : ℝ)*(15-(8+10)/2)^2 = 72 ∧
    (72 : ℝ)/(6+72) = 12/13 := by
  norm_num


/-!
#### What orthogonality buys

The coefficient vectors (−1,1,0) and (−1/2,−1/2,1) have dot product 1/2 − 1/2 + 0 = 0. With equal group sizes and independent group means of equal variance, the covariance of the two estimated contrasts is this dot product times their common mean variance. Joint normality then makes the estimates independent. Unequal group sizes change the covariance weights.

#### How the two contrasts recover the omnibus test

The contrast contributions are 6 and 72. Dividing their sum by two degrees of freedom and the error mean square of one gives 39. The fraction 72/78 = 12/13 describes how much of the observed variation between group means lies in the second direction. Each panel receives only one coating, so the data never show its lifetime under both treatments.
-/

end C12

namespace C13

/-!
## 13. Two-way analysis of variance

[Read pages 176–184](books/Statistics.pdf#page=176) · [Practice](MathBooks/StatisticsPractice/?chapter=13)

 * [13.1 Main effects and interactions · 177](books/Statistics.pdf#page=177)
 * [13.2 Inference in a replicated factorial design · 180](books/Statistics.pdf#page=180)
 * [Chapter 13 exercises · 183](books/Statistics.pdf#page=183)

A process engineer can change the material and the operating temperature. Testing each change separately would seem economical. Yet if a temperature increase benefits one material and hurts another, the average temperature effect can be zero while the choice matters for every run. A factorial experiment deliberately crosses the two factors so that each material is tested at both temperatures.

We will distinguish a cell mean from a marginal mean, turn an interaction plot into arithmetic, and construct the analysis of variance table. The design is small enough to derive the sums of squares in two ways. It will also show why independent replication matters even when the four cell means are known.
-/

/-!
### 13.1 · Main effects and interactions

A crossed design combines each of $`a` levels of factor A with each of $`b` levels of factor B. A cell is one such combination. In a balanced design, each cell contains the same number $`r` of independently assigned units. For fixed levels, consider the model

$$`Y_{ijk}=\mu+\alpha_i+\beta_j+\gamma_{ij}+\epsilon_{ijk}.`

Here $`\mu` is the equally weighted grand mean of population cell means. The main effect $`\alpha_i` is the difference of the $`i`th row mean from the grand mean. Define $`\beta_j` similarly for columns. The interaction $`\gamma_{ij}` is the departure of cell $`(i,j)` from the additive prediction $`\mu+\alpha_i+\beta_j`. This convention fixes the parameters uniquely. Main effects each sum to zero over their levels. Interactions sum to zero along every row and column.

For a concrete design let rows denote two materials A and B, and columns low and high temperature. Two independent runs per cell, eight runs in total, yield the following amounts of usable product per batch.

$$`\begin{array}{c|cc|c} &\text{low}&\text{high}&\text{row mean}\\ \hline \text{material A}&7,9&9,11&9\\ \text{material B}&13,15&11,13&13\\ \hline \text{column mean}&11&11&11 \end{array}`

To draw an interaction plot, join the two cell means for each material. The slopes measure simple temperature effects. Parallel lines correspond to additivity in a two-level design. Here the lines tilt in opposite directions even though they never cross within the plotted range. A crossing is unnecessary for interaction.

The material main effect averages across temperature. Such averaging answers a policy question only if the temperature weights match the intended application. A factory that always runs hot needs comparisons at the high setting.
-/

/-!
Theorem 13.1. A criterion for additivity

For four real cell means $`a,b,c,d` arranged row by row, show that equal changes $`b-a=d-c` are equivalent to an additive representation with baseline $`u`, row increment $`v` and column increment $`w`.

Proof. Start at $`a` and set $`v=c-a`, $`w=b-a`. The additive prediction for the final cell is $`a+(c-a)+(b-a)=c+(b-a)`, which equals $`d` by the hypothesis. Conversely, in an additive representation each within-row change is $`w`. The characterization holds for any measurement scale on which differences are meaningful.
-/

theorem additive_iff (a b c d : ℝ) :
    b-a = d-c ↔ ∃ u v w : ℝ,
      a = u ∧ b = u+w ∧ c = u+v ∧ d = u+v+w := by
  constructor
  · intro h
    exact ⟨a, c-a, b-a, rfl, by ring, by ring, by linarith⟩
  · rintro ⟨u, v, w, ha, hb, hc, hd⟩
    linarith

/-!
Example 13.2. A hidden temperature effect

Compute the within-material changes from low to high temperature, their difference in the order A minus B, and the difference between the two column means.

Solution. The cell means in row order are $`8,10,14,12`. Temperature increases yield by two units for the first material and decreases it by two for the second. The difference of these changes is four units. But both column means are $`11`. The zero average would be a poor reason to omit the temperature factor from a process specification.
-/

theorem temperature_gap :
    (10-8 : ℝ) = 2 ∧ (12-14 : ℝ) = -2 ∧
    (10-8 : ℝ)-(12-14) = 4 ∧
    (10+12 : ℝ)/2-(8+14)/2 = 0 := by
  norm_num

/-!
#### Scale matters

Responses that grow by a common factor may show different absolute changes. For positive means with $`b/a=d/c`, applying a logarithm to the four means makes those changes equal. Modeling the mean of logged observations is another question. Taking a logarithm before averaging typically changes the estimand.
-/

/-!
Reading note. State which factors are crossed, how levels are weighted, and which direction is used for each difference. Inspect simple effects when an average conceals different responses.
-/

/-!
Exercise 13.3. The interaction checkerboard

Suppose the four interaction terms $`p,q,r,s` sum to zero along each row and column. Show that $`q=r=-p`, $`s=p`, and that the difference of within-row changes is $`-4p`.

Hint. Use the first row and first column to express both neighbors of p before finding the opposite corner.

Solution. The first row forces $`q=-p`. The first column forces $`r=-p`. The second row then gives $`s=p`. Substitution into $`(q-p)-(s-r)` gives $`-4p`. Only one free number remains among the four interactions. The fourth constraint follows from the other three.
-/

theorem checkerboard (p q r s : ℝ)
    (h₁ : p+q = 0) (h₂ : p+r = 0) (h₃ : r+s = 0) :
    q = -p ∧ r = -p ∧ s = p ∧ (q-p)-(s-r) = -4*p := by
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-!
Exercise 13.4. Reweighting the production mix

If the share of material A is $`w` and the remaining share uses B at both temperatures, determine when the weighted change in yield is positive.

Hint. Weight the two within-material changes by their shares before solving the resulting linear inequality.

Solution. Weight the two changes $`2` and $`-2` by $`w` and $`1-w`. The weighted change is $`4w-2`. It vanishes at equal shares and is positive precisely above one half. This calculation changes the target population while keeping the fitted cell means fixed.
-/

theorem production_mix (w : ℝ) :
    w*2 + (1-w)*(-2) = 4*w-2 ∧
    (0 < w*2 + (1-w)*(-2) ↔ 1/2 < w) := by
  exact ⟨by ring, by constructor <;> intro h <;> linarith⟩


/-!
#### When opposing changes cancel

Both marginal temperature means are 11. Moving from low to high temperature changes the observed mean by +2 for A and −2 for B. The gap between materials shrinks from six units to two. The lines could remain separated throughout the tested range and still display interaction because it is the change in that gap that matters.

#### One interaction from eight runs

Two independent runs in each of four cells give eight observations. The sample cell means in row order are 8, 10, 14 and 12. At low temperature for material A, the additive estimate is the row mean plus the column mean minus the grand mean, or 9 + 11 − 11 = 9. The observed mean 8 therefore gives an estimated interaction of −1.

#### Changing the scale of additivity

Starting from the observed means 8, 10 and 14, equal temperature changes would predict a final mean of 14 + (10−8) = 16. The recorded mean is 12. In another experiment the four means 1, 2, 3 and 6 have increments 1 and 3. Taking logarithms of these means makes both increments log 2 because both ratios equal two.

#### Three constraints determine the fourth

Adding the two zero row sums gives a zero grand total. Subtracting the first column sum leaves the second column sum, which must also vanish. In the production mix, a share w represents a probability between zero and one and must apply at both temperatures to compare the same target population. At w = 3/4 the fitted change is 4(3/4) − 2 = 1.
-/

/-!
### 13.2 · Inference in a replicated factorial design

For exact classical tests assume independent $`N(0,\sigma^2)` errors with $`\sigma>0`. Let $`m_{ij}` be a sample cell mean, $`m_{i\cdot}` and $`m_{\cdot j}` the row and column means, and $`g` the grand mean. Estimate the interaction by $`h_{ij}=m_{ij}-m_{i\cdot}-m_{\cdot j}+g`. For $`a,b\ge2` levels and $`r\ge2` replicates, the balanced ANOVA table has the following form.

$$`\begin{array}{l|c|c} \text{source}&\text{sum of squares}&\text{degrees of freedom}\\ \hline A&br\sum_i(m_{i\cdot}-g)^2&a-1\\ B&ar\sum_j(m_{\cdot j}-g)^2&b-1\\ A\text{ by }B&r\sum_{ij} h_{ij}^2&(a-1)(b-1)\\ \text{error}&\sum_{ijk}(y_{ijk}-m_{ij})^2&ab(r-1) \end{array}`

The four sums add to total variation. Centered row effects and centered column effects have zero cross product. Interactions have zero row and column sums. Within-cell residuals sum to zero separately in each cell. These cancellations remove every mixed term.

Each mean square divides a row's sum of squares by its degrees of freedom. Divide a tested mean square by the positive error mean square and use the upper tail of the corresponding $`F` law. Under the null for the tested source, its reference degrees of freedom are the tested row's and the error row's. The interaction test concerns all $`\gamma_{ij}=0`. A main-effect test concerns equality of the corresponding marginal means.

Plan the comparisons before inspecting the table. If interaction is scientifically important, estimate specific simple effects and account for multiplicity. A small experiment may miss an interaction of practical importance. A nonsignificant result alone cannot establish additivity.
-/

/-!
Theorem 13.5. Accounting for every degree of freedom

For natural numbers $`a,b,r\ge2`, prove that the four degrees of freedom plus one equal the observation count $`abr`.

Proof. Expanding the interaction term gives $`ab-a-b+1`. Together the first three sources use $`ab-1` degrees of freedom. Each cell has lost one degree to its sample mean, leaving $`ab(r-1)` for error. Adding one for the grand mean recovers the full count. In Lean, splitting each natural number into its minimum and excess prevents truncated subtraction from changing the identity.
-/

theorem degrees (a b r : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hr : 2 ≤ r) :
    (a-1)+(b-1)+(a-1)*(b-1)+a*b*(r-1)+1 = a*b*r := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [show 2+i-1 = 1+i by omega, show 2+j-1 = 1+j by omega,
    show 2+k-1 = 1+k by omega]
  ring

/-!
Example 13.6. Filling the factorial table

For the material experiment, compute the sums of squares for material, temperature, interaction and error. Verify their sum against the eight raw observations.

Solution. Each row represents four observations. The deviations of row means are $`-2,2` and both column deviations vanish. The interaction estimates are $`-1,1,1,-1`, each representing two runs. Every within-cell deviation has magnitude one. These give $`32,0,8,8`. The raw squared deviations from $`11` add to $`48`, agreeing with the decomposition.
-/

theorem yield_table :
    4*((9-11 : ℝ)^2+(13-11)^2) = 32 ∧
    4*((11-11 : ℝ)^2+(11-11)^2) = 0 ∧
    2*((-1 : ℝ)^2+1^2+1^2+(-1)^2) = 8 ∧
    4*((-1 : ℝ)^2+1^2) = 8 ∧
    (7-11 : ℝ)^2 + (9-11)^2 + (9-11)^2 + (11-11)^2 +
      (13-11)^2 + (15-11)^2 + (11-11)^2 + (13-11)^2 =
      32+0+8+8 := by
  norm_num

/-!
#### One run per cell

When $`r=1` the full table leaves no error degrees of freedom. An additive model can use interaction deviations as residuals only by assuming away interaction. In unbalanced data the sums from sequential model comparisons can also depend on order. State the reduced and full models for each comparison and use a fitted linear model in place of balanced shortcut formulas.
-/

/-!
Reading note. Replication separates interaction from within-cell noise. Match each numerator to a specific null hypothesis, and check whether the error denominator describes independent variation.
-/

/-!
Exercise 13.7. Three ratios from one denominator

Find the three test statistics in the material experiment and identify their reference degrees of freedom.

Hint. Convert each effect sum of squares to a mean square and use the same residual denominator for all three.

Solution. Each tested source uses one degree of freedom. Error has $`2\cdot2(2-1)=4` and its mean square is $`8/4=2`. Divide $`32,0,8` by this value to get $`16,0,4`. For each test the corresponding null reference is $`F_{1,4}`. The material comparison is the strongest of the three on this scale.
-/

theorem yield_ratios :
    (2-1 : ℕ) = 1 ∧ (2-1 : ℕ)*(2-1) = 1 ∧
    2*2*(2-1 : ℕ) = 4 ∧
    (32 : ℝ)/(8/4) = 16 ∧ (0 : ℝ)/(8/4) = 0 ∧
    (8 : ℝ)/(8/4) = 4 := by
  norm_num

/-!
Exercise 13.8. A standard error for the difference of changes

With estimated residual variance $`2` and two independent runs per cell, compute the estimated variance of $`(m_{12}-m_{11})-(m_{22}-m_{21})`. Compare the squared statistic for zero interaction with the table.

Hint. First compute the variance of one cell mean and then square each coefficient in the interaction contrast.

Solution. Each cell mean has estimated variance $`2/2=1`. The contrast has four weights of magnitude one. Independence lets us add the four variances to obtain $`4`, corresponding to standard error $`2`. The estimated difference is $`4`, so the squared statistic is $`4^2/4=4`, agreeing with the interaction test.
-/

theorem difference_test :
    4*(2/2 : ℝ) = 4 ∧
    ((10-8 : ℝ)-(12-14))^2/(4*(2/2)) = 8/(8/4) := by
  norm_num


/-!
#### Why the components add

Write a response minus the grand mean as the sum of its row effect, column effect, interaction and within-cell residual. In a fixed row the mixed sum of row effect times interaction is that row effect times the sum of its interactions, hence zero. Column terms cancel in the same way. Each cell’s residuals sum to zero. The resulting total has abr−1 degrees of freedom.

#### Completing the factorial table

For material, temperature and interaction the sums of squares are 32, 0 and 8, each on one degree of freedom. Error contributes 8 on four degrees, giving the common divisor 2. The ratios are 16, 0 and 4. Only material exceeds 7.71, the 5% cutoff for an individual test. Simultaneous claims about the three effects require an explicit family error rule.
-/

/-!
### Chapter review

Factorial designs connect regression, contrasts and ANOVA. The last two problems isolate what special balance contributes. The first uses arbitrary cell means. The second asks how many observations are needed before the error row can be estimated separately.
-/

/-!
Exercise 13.9. An interaction sum from one contrast

In a balanced two-by-two design let $`D=(b-a)-(d-c)` for cell means in row order. Derive the entire interaction sum of squares as $`rD^2/4`.

Hint. Subtract both marginal means from each cell mean, add the grand mean back and compare the four remainders.

Solution. Subtract the row mean and column mean from each cell mean, then add back the grand mean. The four results are $`-D/4,D/4,D/4,-D/4`. Squaring and summing gives $`4D^2/16`. Multiplication by the common replication count yields the desired formula. It also explains why the sign convention for $`D` does not change the test.
-/

theorem interaction_ss (a b c d r : ℝ) :
    let g := (a+b+c+d)/4
    r*((a-(a+b)/2-(a+c)/2+g)^2 + (b-(a+b)/2-(b+d)/2+g)^2 +
      (c-(c+d)/2-(a+c)/2+g)^2 + (d-(c+d)/2-(b+d)/2+g)^2) =
      r*((b-a)-(d-c))^2/4 := by
  dsimp
  ring

/-!
Exercise 13.10. Budgeting for independent error

A balanced design has three materials and four temperatures. Find the least positive integer replication count that provides at least $`25` error degrees of freedom. Give the run count and verify minimality for all smaller counts.

Hint. Count the cells and express the residual degrees of freedom contributed by each in terms of replication.

Solution. There are twelve cells, so the error degrees of freedom are $`12(r-1)`. With three replicates the count is only $`24`. Four give $`36` and require $`48` independent runs. Solving the integer inequality shows every count below four misses the target, even though a single additional observation in an unbalanced design could change the budget.
-/

theorem run_budget (r : ℕ) :
    (25 ≤ 3*4*(r-1) ↔ 4 ≤ r) ∧ (3*4*4 : ℕ) = 48 := by
  constructor
  · omega
  · rfl


/-!
#### How uncertainty changes the conclusion

For the first cell, subtracting its row and column means and restoring the grand mean gives (a−b−c+d)/4 = −D/4. The other cells alternate signs, so two runs per cell and D = 4 give interaction sum 8. The signed statistic is 4/2 = 2. A 95% interval for the change contrast is 4 ± 2.776·2, spanning zero.

#### The price of keeping a design balanced

Twelve occupied cells use twelve parameters in the full cell-means model. Three runs per cell give 36−12 = 24 error degrees of freedom. Adding one independent run in one cell reaches 25 with 37 observations. Keeping all cell sizes equal requires 48 observations and gives 36 error degrees. With unequal cell sizes the fit must account for the different weights.
-/

end C13

namespace C14

/-!
## 14. Logistic regression

[Read pages 185–193](books/Statistics.pdf#page=185) · [Practice](MathBooks/StatisticsPractice/?chapter=14)

 * [14.1 From a binary outcome to a fitted probability · 186](books/Statistics.pdf#page=186)
 * [14.2 Inference and adjusted odds ratios · 189](books/Statistics.pdf#page=189)
 * [Chapter 14 exercises · 192](books/Statistics.pdf#page=192)

An inspector checks components on two production lines. On the original line 6 of 30 fail inspection. On the new line 12 of 24 fail. The manager hears that failure is four times as likely on the new line. That statement mixes up two measures. The observed probabilities have ratio $`2.5`, while the observed odds have ratio $`4`.

We will build a regression model whose coefficients act on the odds, recover the probabilities managers need, and examine the uncertainty behind the estimate. The key distinction throughout is between a fitted comparison conditional on specified predictors and the overall rate in a population with a particular mix of work.
-/

/-!
### 14.1 · From a binary outcome to a fitted probability

Code a failed inspection by $`Y=1` and a pass by $`Y=0`. Given predictors $`x`, let $`p=P(Y=1\mid x)`. For $`m` independent items at the same settings and with the same probability, the count $`K` follows a binomial law. Its likelihood for an observed $`k` is $`\binom{m}{k}p^k(1-p)^{m-k}`. Each trial must refer to the same event. Reversing the coding takes a reciprocal of the odds.

For $`0<p<1` the odds are $`o=p/(1-p)`, comparing failures with passes. The logit $`\log o` uses the natural logarithm. A logistic regression specifies

$$`\eta=\beta_0+\beta_1 x,\qquad \log\frac{p}{1-p}=\eta,\qquad p=\frac{\exp(\eta)}{1+\exp(\eta)}.`

Every finite linear predictor gives a probability strictly between zero and one. A unit increase in $`x` adds $`\beta_1` to the log odds, multiplying the odds by $`\exp(\beta_1)`. The change in probability depends on the starting point. With $`x=0` on the original line and $`x=1` on the new line, the intercept is the baseline log odds.

For several independent groups with sizes $`m_i` and failures $`k_i`, substitute the logistic probabilities into the binomial likelihood and add log likelihoods. Up to constants independent of the coefficients, the result is

$$`\ell(\beta)=\sum_i\big[k_i\eta_i-m_i\log(1+\exp\eta_i)\big].`

Maximize this quantity numerically in larger models. For a single binary predictor with an intercept and positive counts of both outcomes in each group, two free logits can reproduce both empirical proportions. The next results justify that fit.
-/

/-!
Theorem 14.1. The logistic map really inverts the logit

For every real $`\eta`, prove that $`p=e^\eta/(1+e^\eta)` lies strictly between zero and one, that $`p/(1-p)=e^\eta`, and that its logit equals $`\eta`.

Proof. Set $`t=e^\eta>0`. The denominator $`1+t` exceeds the positive numerator, giving the strict probability bounds. The complement is $`1/(1+t)`. Dividing the probability by its complement cancels their common denominator, giving odds $`t`. Taking the natural logarithm recovers $`\eta`.
-/

theorem inverse_logit (η : ℝ) :
    let p := Real.exp η/(1+Real.exp η)
    0 < p ∧ p < 1 ∧ p/(1-p) = Real.exp η ∧
      Real.log (p/(1-p)) = η := by
  let t := Real.exp η
  have ht : 0 < t := Real.exp_pos _
  have hp : t/(1+t) < 1 := by
    rw [div_lt_one (by positivity : 0 < 1+t)]
    linarith
  have ho : t/(1+t)/(1-t/(1+t)) = t := by
    rw [div_eq_iff (sub_pos.mpr hp).ne']
    field_simp
    ring
  exact ⟨div_pos ht (by positivity), hp, ho, ho ▸ Real.log_exp η⟩

/-!
Lemma 14.2. Why an empirical proportion maximizes likelihood

For $`0<q,p<1` prove

$$`q\log(p/q)+(1-q)\log\big((1-p)/(1-q)\big)\le0.`

When $`q=k/m` this is the per-item log likelihood at $`p` minus its value at $`q`.

Proof. Use the tangent inequality $`\log u\le u-1` for each positive ratio. Multiply the first bound by $`q` and the second by $`1-q`. Their right sides simplify to $`p-q` and $`q-p`, so the sum is zero. At $`p=q` both logarithms vanish. The proof certifies optimality without depending on the step size or convergence of a numerical routine.
-/

theorem likelihood_bound (p q : ℝ)
    (hp : 0 < p) (hp' : p < 1) (hq : 0 < q) (hq' : q < 1) :
    q*Real.log (p/q)+(1-q)*Real.log ((1-p)/(1-q)) ≤ 0 := by
  have hp1 := sub_pos.mpr hp'
  have hq1 := sub_pos.mpr hq'
  have h₁ := Real.log_le_sub_one_of_pos (div_pos hp hq)
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hp1 hq1)
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left h₁ hq.le)
    (mul_le_mul_of_nonneg_left h₂ hq1.le))
  rw [mul_sub, mul_sub (1-q), mul_div_cancel₀ _ hq.ne',
    mul_div_cancel₀ _ hq1.ne']
  linarith

/-!
Example 14.3. An odds ratio from two lines

For the inspection data compute the empirical proportions, their ratio and the ratio of the odds, always putting the new line in the numerator.

Solution. The proportions are $`6/30=1/5` and $`12/24=1/2`. The new-to-original ratio of risks is $`(1/2)/(1/5)=5/2`. The corresponding odds use the numbers passing as denominators, giving $`6/24=1/4` and $`12/12=1`. Their ratio is $`4`. The fitted intercept is $`\log(1/4)` and the slope is $`\log 4`.
-/

theorem inspection_ratios :
    (6 : ℝ)/30 = 1/5 ∧ (12 : ℝ)/24 = 1/2 ∧
    ((12 : ℝ)/24)/(6/30) = 5/2 ∧
    ((12 : ℝ)/(24-12))/(6/(30-6)) = 4 := by
  norm_num

/-!
#### Separation at a boundary

Suppose every item on one line fails and every item on the other passes. Moving the two fitted logits farther apart in the correct direction improves the likelihood indefinitely toward its supremum. Ordinary finite maximum likelihood estimates then fail to exist. An enormous coefficient and standard error can signal this problem. Examine the data pattern and consider a justified penalized method.
-/

/-!
Reading note. Check the event coding. Fit on the log-odds scale, exponentiate for an odds ratio, and transform fitted logits to probabilities for decisions about actual rates.
-/

/-!
Exercise 14.4. A change of several units

A linear predictor moves from $`\eta` to $`\eta+h\beta`. Prove that the odds ratio equals $`\exp(h\beta)` regardless of the initial predictor.

Hint. Express both odds as exponentials and subtract their exponents when taking the ratio.

Solution. The odds at a given predictor are its exponential. Apply the exponential addition rule to the numerator. The factor $`\exp\eta` is strictly positive and cancels. In particular a two-unit change squares the one-unit odds ratio in an additive logistic model without interactions.
-/

theorem odds_multiplier (η h β : ℝ) :
    Real.exp (η+h*β)/Real.exp η = Real.exp (h*β) := by
  rw [Real.exp_add]
  exact mul_div_cancel_left₀ _ (Real.exp_pos _).ne'

/-!
Exercise 14.5. Converting an odds multiplier back to risk

Suppose the baseline probability is $`p\in(0,1)` and the odds are multiplied by $`k>0`. Express the new probability directly in terms of $`p` and $`k` and evaluate it for $`p=1/10`, $`k=4`.

Hint. Multiply the original odds first, then recover probability by dividing the new odds by one plus those odds.

Solution. The new odds are $`kp/(1-p)`. Use $`o/(1+o)` to return to a probability and multiply numerator and denominator by $`1-p`. This gives $`kp/(1-p+kp)`. For the stated baseline the answer is $`4/13`, illustrating why multiplying the original risk by four would give the wrong forecast.
-/

theorem odds_to_risk (p k : ℝ) (hp : 0 < p) (hp' : p < 1) (hk : 0 < k) :
    (k*p/(1-p))/(1+k*p/(1-p)) = k*p/(1-p+k*p) ∧
    (4*(1/10) : ℝ)/(1-1/10+4*(1/10)) = 4/13 := by
  have h := sub_pos.mpr hp'
  constructor
  · field_simp
  · norm_num


/-!
#### Two denominators for the same event

On the original line 6 fail and 24 pass. On the new line 12 fail and 12 pass. The failure probability rises by 30 percentage points. Risks use all inspected units, giving a ratio of 2.5. Odds use passing units as the denominator, giving a ratio of 4. The two plotted log odds are −log 4 and 0.

#### The return trip from probability to log odds

Take 0 < p < 1 and set η = log(p/(1−p)). The odds are positive, so exp η = p/(1−p). Dividing this by 1 + p/(1−p) returns p. Equivalently, log p = η − log(1 + exp η) and log(1−p) = −log(1 + exp η). Weighting these by k failures and m−k passes gives the log likelihood up to a constant.

#### Why the maximizer is unique

For u > 0 the derivative of u−1−log u is 1−1/u, negative below one and positive above one. The minimum zero occurs only at one. Thus for 0 < p < 1 and 0 < q < 1 the bound in Lemma 14.2 is strict whenever p differs from q. Fitting each group at its observed fraction gives intercept −log 4 and slope 0 − (−log 4) = log 4.

#### A fixed odds multiplier at two starting risks

Starting at 1/10, multiplying the odds by four gives probability 4/13 and risk ratio 40/13. Starting at 1/5 gives probability 1/2 and risk ratio 5/2. In general the risk ratio is k/(1−p+kp). For k > 1 this fraction decreases as p increases, even though the multiplier on the odds remains fixed.
-/

/-!
### 14.2 · Inference and adjusted odds ratios

With independent observations, a correctly specified full-rank model and sufficient information away from separation, large-sample likelihood theory provides approximate standard errors. At the fitted values the information matrix is $`X^\top W X`, where $`W` has diagonal entries $`m_i\hat p_i(1-\hat p_i)`. A diagonal entry of its inverse estimates the corresponding coefficient variance. Sparse counts can make this approximation unreliable even in a study with many observations overall.

For a coefficient estimate $`b` with standard error $`s>0`, the Wald statistic $`(b-\beta_*)/s` uses an approximate standard Normal reference. A two-sided interval for the odds ratio per unit is

$$`\left[\exp(b-z_{1-\alpha/2}s),\ \exp(b+z_{1-\alpha/2}s)\right].`

The coefficient null $`0` corresponds to odds ratio $`1`. For independent groups with event and nonevent counts $`(a,b)` and $`(c,d)` all positive, the estimated log-odds-ratio variance is $`1/a+1/b+1/c+1/d`. The notation $`b` here denotes a count only in this four-cell formula.

For nested models the likelihood-ratio statistic $`2(\ell_F-\ell_R)` has an approximate chi-square law under regularity and the restricted null, with degrees of freedom equal to the number of independent restrictions. This can test several terms at once. In multiple logistic regression, write $`\eta=\beta_0+\beta_1 x+\beta_2 z`. Then $`\exp\beta_1` compares odds at the same $`z`. Adding $`\beta_3 xz` makes that comparison depend on $`z`.

After fitting, check predicted probabilities against observed rates in held-out data. Discrimination asks whether higher risks tend to rank above lower ones. Calibration asks whether probabilities agree with observed frequencies. A model can rank cases well while systematically exaggerating their risks.
-/

/-!
Theorem 14.6. An interval on two scales

For a coefficient estimate $`b` and margin $`m`, prove that $`1` belongs to the exponentiated interval exactly when $`0` belongs to the original interval.

Proof. The exponential function preserves order and sends zero to one. Thus $`\exp(b-m)\le1` means $`b-m\le0`, and $`1\le\exp(b+m)` means $`0\le b+m`. Taking the two comparisons together proves equivalence. The argument works for any nonnegative margin and also gives the same empty-interval convention if bounds are reversed.
-/

theorem interval_null (b m : ℝ) :
    (Real.exp (b-m) ≤ 1 ∧ 1 ≤ Real.exp (b+m)) ↔
      (b-m ≤ 0 ∧ 0 ≤ b+m) := by
  rw [← Real.exp_zero, Real.exp_le_exp, Real.exp_le_exp]

/-!
Example 14.7. Uncertainty in the line comparison

Compute the four-cell estimate of the log-odds-ratio variance for the inspection data. With multiplier $`1.96`, show that the squared Wald margin is less than $`(5/4)^2`.

Solution. There are $`6` failures and $`24` passes on the original line, and $`12` of each on the new line. The four reciprocals sum to $`9/24=3/8`. The squared margin is $`(49/25)^2(3/8)=7203/5000`, smaller than $`25/16`. This exact comparison avoids premature rounding of the standard error. The Normal calibration itself is an approximation.
-/

theorem wald_margin :
    (1/6 : ℝ)+1/24+1/12+1/12 = 3/8 ∧
    (49/25 : ℝ)^2*(3/8) = 7203/5000 ∧
    (7203/5000 : ℝ) < (5/4)^2 := by
  norm_num

/-!
#### Why adjustment can change an odds ratio

The odds ratio calculated from marginal risks can differ from the common within-stratum odds ratio, even with equal stratum weights. Average the risks first, then convert them to odds. The chapter review obtains $`13/7` this way although both conditional ratios are $`2`.
-/

/-!
Reading note. Translate the null and interval endpoints on the same scale. Treat Wald and likelihood-ratio calibrations as large-sample approximations. Specify the covariates held fixed and look for separation.
-/

/-!
Exercise 14.8. An interaction and a conditional effect

For $`\eta=a+bx+cz+dxz`, compute the odds ratio comparing $`x=1` with $`x=0` at a fixed value of $`z`.

Hint. Subtract the predictor at zero from the predictor at one while holding z fixed.

Solution. At $`x=0` the linear predictor is $`a+cz`. At $`x=1` it is $`a+b+cz+dz`. Subtracting cancels both common terms. The odds ratio is $`\exp(b+dz)`. The simple report $`\exp b` therefore applies at $`z=0`, or at every $`z` when the interaction vanishes.
-/

theorem adjusted_odds (a b c d z : ℝ) :
    Real.exp (a+b+c*z+d*z)/Real.exp (a+c*z) = Real.exp (b+d*z) := by
  rw [← Real.exp_sub]
  congr 1
  ring

/-!
Exercise 14.9. A joint test

A full model with six coefficients has maximized log likelihood $`-83.5`. A nested model with three coefficients has value $`-89.25`. Find the likelihood-ratio statistic and degrees of freedom for three independent restrictions.

Hint. Subtract the reduced log likelihood from the full one before applying the likelihood-ratio multiplier.

Solution. The log likelihood increases by $`5.75`. Double the increase to obtain $`11.5`. The difference in model dimensions is three, so the regular asymptotic reference law is chi-square with three degrees of freedom. This comparison presumes both models used the same observations and likelihood conventions.
-/

theorem nested_likelihood :
    2*((-83.5 : ℝ)-(-89.25)) = 11.5 ∧ (6-3 : ℕ) = 3 := by
  norm_num


/-!
#### Deriving the four-count approximation

For one group the derivative of logit at p is 1/\[p(1−p)\]. Multiplying its square by the binomial proportion variance p(1−p)/m gives the first-order variance approximation 1/\[mp(1−p)\]. With f failures and r passes, substitute m = f+r and p = f/m to obtain 1/f + 1/r for positive counts. The two independent groups contribute additively to the variance of their log-odds difference.

#### An interval for the odds multiplier

The fitted log odds ratio is log 4. Taking the exponential of log 4 ± 1.96√(3/8) gives an approximate 95% interval from 1.20 to 13.28. The lower endpoint excludes one, but the upper endpoint leaves considerable uncertainty about the size of the effect. Exercise 14.10 checks the sign of the lower log bound without rounding logarithms.
-/

/-!
### Chapter review

Return to the line comparison. A formal proof can certify which side of a threshold a computed endpoint occupies. It cannot validate independence of manufactured parts or the sample size needed for a reliable approximation. The second problem changes the mix of risks and illustrates the difference between conditional and population comparisons.
-/

/-!
Exercise 14.10. Certifying the lower endpoint without rounded logs

Prove that $`\exp(\log4-1.96\sqrt{3/8})>1`. Use $`\log t\le t-1` and the exact inequality $`(8/7)^{10}<4`.

Hint. Apply the logarithm bound to 7/8 and use the given tenth-power comparison to bound log 4 from below.

Solution. Apply the tangent bound to $`7/8`. It gives $`\log(8/7)\ge1/8` after reversing the sign. Thus $`\log4>10\log(8/7)\ge5/4`. The earlier squared-margin comparison puts the margin below $`5/4`. Subtraction leaves a positive number, so its exponential exceeds one. This proves exclusion of the null for this particular approximate interval.
-/

theorem lower_endpoint :
    1 < Real.exp (Real.log 4 - 1.96*Real.sqrt (3/8)) := by
  have ht := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 7/8)
  have hr : Real.log (7/8) = -Real.log (8/7) := by
    rw [show (7/8 : ℝ) = (8/7)⁻¹ by norm_num, Real.log_inv]
  rw [hr] at ht
  have hl := Real.strictMonoOn_log
    (show (8/7 : ℝ)^10 ∈ Set.Ioi 0 from by norm_num)
    (show (4 : ℝ) ∈ Set.Ioi 0 from by norm_num)
    (by norm_num)
  rw [Real.log_pow] at hl
  norm_num at hl
  have hm : 1.96*Real.sqrt (3/8) < 5/4 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3/8)]
  rw [← Real.exp_zero, Real.exp_lt_exp]
  linarith

/-!
Exercise 14.11. Equal conditional ratios and a different marginal ratio

Two equally common strata have baseline risks $`1/5,1/2`. The comparison group has risks $`1/3,2/3` with the same stratum weights. Compute both conditional odds ratios and the marginal odds ratio.

Hint. Compute odds separately inside each stratum, but average risks before converting to odds for the marginal comparison.

Solution. In the first stratum the odds rise from $`1/4` to $`1/2`, and in the second from $`1` to $`2`. Both ratios equal two. The averaged probabilities are $`7/20` and $`1/2`, hence the marginal odds are $`7/13` and $`1`. Their ratio is $`13/7` despite equal stratum weights. This phenomenon is called noncollapsibility.
-/

theorem marginal_odds :
    let odds := fun p : ℝ => p/(1-p)
    odds (1/3)/odds (1/5) = 2 ∧ odds (2/3)/odds (1/2) = 2 ∧
    odds ((1/3+2/3)/2)/odds ((1/5+1/2)/2) = 13/7 := by
  norm_num

/-!
Theorem 14.12. Returning from log odds to probability

For a probability strictly between zero and one, the logistic function evaluated at its log odds returns the original probability.

Proof. Both p and its complement are positive. Exponentiating the logarithm therefore restores their ratio. Adding one to the odds gives the reciprocal of the complement. Division by that reciprocal yields p. Together with Theorem 14.1 this proves both inverse identities.
-/

theorem logisticAfterLogit (p : ℝ) (hp : 0 < p) (hu : p < 1) :
    Real.exp (Real.log (p/(1-p))) / (1 + Real.exp (Real.log (p/(1-p)))) = p := by
  have hc : 0 < 1-p := sub_pos.mpr hu
  rw [Real.exp_log (div_pos hp hc)]
  apply (div_eq_iff (by positivity : 1 + p/(1-p) ≠ 0)).2
  field_simp
  ring



/-!
#### Two different threshold checks

For three restrictions the 5% chi-square cutoff is about 7.815, below the likelihood-ratio statistic 11.5. That calibration uses large-sample theory. For the odds interval, the tenth power of 8 is 1,073,741,824, less than four times the tenth power of 7, or 1,129,900,996. Together with Example 14.7 this certifies the endpoint comparison for the selected multiplier, independently of how accurately the interval covers its target.

#### Which operation comes first?

An equal-weight average of the two conditional odds ratios is (2+2)/2 = 2. For the population comparison, average the risks in each group first. Baseline risk (1/5 + 1/2)/2 = 7/20 gives odds 7/13. Comparison risk (1/3 + 2/3)/2 = 1/2 gives odds 1. Dividing gives 13/7. This difference persists even with identical stratum weights.
-/

end C14

namespace C15

open Finset

/-!
## 15. Rank-based tests

[Read pages 194–206](books/Statistics.pdf#page=194) · [Practice](MathBooks/StatisticsPractice/?chapter=15)

 * [15.1 The Wilcoxon rank sum test · 195](books/Statistics.pdf#page=195)
 * [15.2 The Wilcoxon signed rank test · 198](books/Statistics.pdf#page=198)
 * [15.3 The Kruskal–Wallis test · 201](books/Statistics.pdf#page=201)
 * [Chapter 15 exercises · 204](books/Statistics.pdf#page=204)

One service desk handles a complicated request that takes an hour. Every other request takes only minutes. The hour is real and matters to someone planning staff capacity. A second question, whether one desk tends to be faster than another, can be approached by comparing the order of the times. Moving the largest time still farther away has no effect on its rank.

We will build three tests from order information. For independent groups we exchange labels. For paired observations we change signs under a symmetry assumption. With several groups we compare mean ranks. Small examples let us enumerate exact reference distributions and see which assumptions make each enumeration meaningful.
-/

/-!
### 15.1 · The Wilcoxon rank sum test

Take independent random samples of sizes $`m,n` from two populations. Pool the $`N=m+n` observations and assign ranks $`1,\ldots,N` in increasing order. Give tied values their average rank. The Wilcoxon statistic $`W` is the sum of ranks in group A of size $`m`. Some software reports $`U=W-m(m+1)/2` instead. With this orientation, $`U` counts A--B pairs in which A is larger, with half credit for ties.

Under the null of identical distributions, observations are exchangeable across the two labels. Conditional on the pooled observations, each assignment of $`m` positions to A is equally likely. Equivalently a randomization test may use a uniform allocation mechanism under a sharp null of no treatment effect. Small $`W` favors smaller values in A. Count all assignments at least as extreme as the observed one in the chosen direction. Specify the convention for two-sided tails, especially when ties make the distribution asymmetric.

For distinct values, the null mean and variance are

$$`E(W)=m(N+1)/2,\qquad \operatorname{Var}(W)=mn(N+1)/12.`

At larger sample sizes with both groups well represented, a Normal approximation standardizes $`W` by these quantities. For an integer lower tail through $`w`, a continuity correction uses $`w+1/2`. Tied observations occupying ranks 2 and 3 both receive 2.5. A half-integer sum is now possible, so a unit-step correction needs justification. Permute the observed midranks to obtain the exact tail.

Ranks discard distances. A pooled or Welch $`t` procedure addresses a mean difference, while this test uses relative ordering. Interpreting it specifically as a test of equal locations requires additional structure such as distributions that differ only by a shift. Equal medians alone do not ensure exchangeability.
-/

/-!
Theorem 15.1. The cost of exact enumeration

For a finite set of distinct observation positions $`S`, prove that there are $`\binom{|S|}{m}` possible selections of the positions carrying label A. Evaluate the count for $`m=3` out of six.

Proof. Once the A positions are chosen, all remaining positions must carry B. Thus allocations correspond one-to-one with the $`m`-element subsets of $`S`. Counting ordered selections and dividing by $`m!` gives the binomial coefficient when $`m\le |S|`. For $`m>|S|` both counts are zero. With six positions there are $`6\cdot5\cdot4/(3\cdot2\cdot1)=20` choices.
-/

theorem label_count {ι : Type*} (S : Finset ι) (m : ℕ) :
    (S.powersetCard m).card = S.card.choose m ∧
      Nat.choose 6 3 = 20 := by
  exact ⟨card_powersetCard _ _, by decide⟩

/-!
Example 15.2. Six wait times and an exact tail

Desk A has waits $`2,3,6` minutes. Desk B has waits $`5,8,11` minutes. Find the rank sum for A, enumerate its null distribution, and count the assignments in the lower tail through the observation.

Solution. In increasing order the labels are A, A, B, A, B, B, giving $`W=1+2+4=7`. Choose three positions among the six and sum their ranks. The resulting frequency table is

$$`\begin{array}{c|rrrrrrrrrr} w&6&7&8&9&10&11&12&13&14&15\\ \hline \text{count}&1&1&2&3&3&3&3&2&1&1 \end{array}`

Only $`\{1,2,3\}` and $`\{1,2,4\}` have sums at most seven. Thus the exact one-sided probability is $`2/20=0.10`. Reflection gives the same count in the opposite tail, so the doubled result is $`0.20`.
-/

theorem wait_distribution :
    let a := ([1,2,3,4,5,6] : List ℕ).sublists.filter
      (fun s => s.length == 3)
    let w := a.map List.sum
    1+2+4 = 7 ∧ w.length = 20 ∧
    ([6,7,8,9,10,11,12,13,14,15] : List ℕ).map
      (fun k => w.count k) = [1,1,2,3,3,3,3,2,1,1] ∧
    (w.filter (· ≤ 7)).length = 2 := by
  decide

/-!
#### An exact calculation in Lean

The list of ranks is already sorted. Taking its sublists preserves that order, so no selection is counted again in a different order. Filtering to length three gives the assignments. Mapping the sum over that list gives the scores. The final proof uses decidability to check the finite counts. The statistical justification for weighting those counts equally comes from exchangeability.
-/

/-!
Reading note. Choose the reference allocations to match the design. Distinguish a rank sum from a pair count and decide which direction is favorable before counting tails.
-/

/-!
Exercise 15.3. A tie in the middle

Suppose A now has waits $`2,3,5` and B has $`5,8,11`. Compute the two rank sums, the corresponding $`U` for A, and the total of the ranks.

Hint. Assign each wait of five the average of its two occupied ranks before summing within groups.

Solution. The fives share ranks three and four, each receiving $`7/2`. A has sum $`1+2+7/2=13/2` and B has $`7/2+5+6=29/2`. Subtract $`6` from A's sum to get $`U=1/2`. Only the tied comparison contributes. The two sums still total $`21`. In a permutation calculation the two fives occupy distinct positions.
-/

theorem tied_waits :
    (1+2+7/2 : ℝ) = 13/2 ∧ (7/2+5+6 : ℝ) = 29/2 ∧
    (13/2 : ℝ)-3*4/2 = 1/2 ∧ (13/2 : ℝ)+29/2 = 21 := by
  norm_num

/-!
Exercise 15.4. The variance reduction from distinct draws

A uniform rank from $`1,\ldots,N` has variance $`V=(N^2-1)/12`. Two distinct draws without replacement have covariance $`-V/(N-1)`. For $`N>1`, simplify the variance $`mV-m(m-1)V/(N-1)` of their $`m`-draw sum.

Hint. Factor out mV and simplify the remaining fraction before inserting the formula for a uniform rank variance.

Solution. The covariance formula follows from exchangeability and the constant total rank sum. Taking its covariance with any one draw gives $`0=V+(N-1)\operatorname{Cov}`. In the variance of a sum there are $`m` diagonal terms and $`m(m-1)` ordered off-diagonal terms. Factor $`mV` and cancel $`N-1` against the factor in $`N^2-1`. The result is $`m(N-m)(N+1)/12`.
-/

theorem rank_variance (m N : ℝ) (hN : 1 < N) :
    let V := (N^2-1)/12
    m*V-m*(m-1)*V/(N-1) = m*(N-m)*(N+1)/12 := by
  have hn := sub_pos.mpr hN
  dsimp
  field_simp
  ring


/-!
#### Choosing the comparison before ranking

Independent queues permit label exchanges under the common-distribution null. Repeated visits by the same customers would require a paired analysis. The orange bars in Figure 15.1 represent two of twenty assignments. Replacing the longest wait of one hour by two hours leaves its rank unchanged, yet adds an hour of work to the staffing calculation.

#### Why subtract a triangular number?

For two nonempty groups, each A rank counts one plus all smaller values and half the other ties. Within A each unordered pair contributes exactly one point, even when tied. The m initial points and m(m−1)/2 pair contributions total m(m+1)/2. Subtracting them leaves the A–B comparison count, with half credit for each cross-group tie.

#### Reflecting the six ranks

Replace each selected rank r by 7−r. This bijection sends a three-rank sum W to 21−W, so the two selections with sums at most 7 correspond to two with sums at least 14. Counting both tails gives 4/20. With tied waits, keep the two observations of five minutes distinct when assigning labels, even though each receives rank 3.5.
-/

/-!
### 15.2 · The Wilcoxon signed rank test

For a paired design, first form one difference per independent pair. For instance, take waiting time before a change minus waiting time after it, so a positive value indicates an improvement. To test a specified location shift $`\delta_0`, subtract $`\delta_0` from each difference. In the convention used here, remove exact zeros, leaving $`n` nonzero centered differences. Rank their absolute values from smallest to largest, assigning midranks to ties. Let $`W_+` be the sum of ranks attached to positive signs and $`W_-` the corresponding negative-sign sum.

The signed rank null assumes independent differences symmetric about the hypothesized center. Conditional on the nonzero magnitudes, the signs are then independent fair choices. Each subset of ranks can be the positive subset, giving $`2^n` equally weighted patterns. A large $`W_+` favors a positive shift. Software may instead report $`\min(W_+,W_-)` for a two-sided test.

For fixed ranks $`r_i`, write $`W_+=\sum_i r_i I_i` with $`I_i` independent Bernoulli variables of parameter $`1/2`. The conditional mean is $`\sum_i r_i/2` and the variance is $`\sum_i r_i^2/4`. Without ties, these become

$$`E(W_+)=\frac{n(n+1)}4,\qquad \operatorname{Var}(W_+)=\frac{n(n+1)(2n+1)}{24}.`

A Normal approximation can be useful when no single rank dominates the sum. With ties recompute the squared-rank sum. With few nonzero differences use the exact sign distribution. A paired $`t` test focuses on the mean difference. If symmetry is implausible and the direction alone is meaningful, a sign test uses only the count of positive differences.
-/

/-!
Lemma 15.5. Why a sign reversal reflects the statistic

If the positive and negative sums satisfy $`P+M=T`, prove that reversing all signs reflects the score about $`T/2`. Show that the distance from the center is preserved in squared units.

Proof. Reversing signs exchanges $`P` and $`M`. Since $`M=T-P`, its deviation from $`T/2` is the negative of the old deviation. Squaring removes that sign. This pairing of sign assignments explains the symmetry of the reference distribution even when several distinct assignments lead to one score.
-/

theorem sign_reflection (P M T : ℝ) (h : P+M = T) :
    M-T/2 = -(P-T/2) ∧ (M-T/2)^2 = (P-T/2)^2 := by
  have he : M-T/2 = -(P-T/2) := by linarith
  exact ⟨he, by rw [he, neg_sq]⟩

/-!
Example 15.6. Five paired improvements

The changes in minutes are $`-1,2,3,4,5`. Test for improvement relative to zero by enumerating the positive-score tail. Also find the reflected tail.

Solution. The ranks are already in magnitude order. Only rank one is negative, so $`W_+=14` out of $`15`. There are $`32` sign assignments. To achieve at least $`14` one must omit either no ranks or only rank one. Exactly two assignments work. The lower tail through one also contains two. The one-sided probability is $`2/32=1/16`, and the symmetric two-sided probability is $`4/32=1/8`.
-/

theorem paired_tails :
    let scores := ([1,2,3,4,5] : List ℕ).sublists.map List.sum
    2+3+4+5 = 14 ∧ scores.length = 32 ∧
    (scores.filter (· ≥ 14)).length = 2 ∧
    (scores.filter (· ≤ 1)).length = 2 := by
  decide

/-!
Reading note. Pairing determines which observations may be exchanged. Rank absolute centered differences, restore their signs, and condition on the magnitudes only under the justified sign model.
-/

/-!
Exercise 15.7. Midranks and a discarded zero

The centered differences are $`0,-2,2,4`. Under the stated zero convention calculate $`W_+`, the null mean and the null variance.

Hint. Discard the zero before ranking magnitudes and assign both tied magnitudes their common midrank.

Solution. Remove the zero. The two absolute twos receive rank $`3/2` and the four receives rank $`3`. One of the tied observations and the four are positive, so $`W_+=9/2`. Half the rank sum is $`3`. A quarter of the squared-rank sum is $`(9/4+9/4+9)/4=27/8`. Using the untied formula would miss the variance reduction.
-/

theorem tied_signs :
    (3/2 : ℝ)+3 = 9/2 ∧ (3/2+3/2+3 : ℝ)/2 = 3 ∧
    ((3/2 : ℝ)^2+(3/2)^2+3^2)/4 = 27/8 := by
  norm_num

/-!
Exercise 15.8. A limit on attainable evidence

With five nonzero differences of distinct magnitudes, find the smallest possible two-sided exact probability under the doubled-tail convention. Can a test at $`5\%` reject without extra randomization?

Hint. Count all sign patterns and ask how many place every difference on the same specified side.

Solution. Only the all-positive and all-negative assignments attain the two endpoints. Their total mass is $`2/32=1/16`, which already exceeds $`1/20`. Every less extreme score adds more assignments to the tails. Thus no observation with five nonzero pairs can reach the conventional $`5\%` threshold in this test.
-/

theorem endpoint_mass :
    (([1,2,3,4,5] : List ℕ).sublists.map List.sum |>.filter
      (fun s => s == 0 || s == 15)).length = 2 ∧
    (1/20 : ℝ) < 2/32 := by
  exact ⟨by decide, by norm_num⟩


/-!
#### Why the variance falls without replacement

Permute N distinct ranks uniformly and take the first m, with 1 ≤ m ≤ N and N > 1. The covariance of one draw with the fixed total is zero, so every other draw contributes −V/(N−1). For N = 6 and m = 3 this gives 3(35/12) − 6(35/12)/5 = 21/4. Paired data instead begin with differences, such as 8−5 = 3 minutes saved.

#### Pairing the two tails

For independent differences symmetric about zero, conditioning on nonzero magnitudes leaves each sign equally likely. Reversing all five signs pairs a score of 14 with 1 and a score of 15 with 0. Each of these four scores occurs for one assignment, so the two-sided probability is 4/32. The arithmetic reflection alone would still hold under biased signs, but the weights would change.

#### Eight assignments and five scores

The ranks 1.5, 1.5 and 3 give sorted subset sums 0, 1.5, 1.5, 3, 3, 4.5, 4.5 and 6. At the center, doubling the smaller inclusive tail gives more than one, so cap the result at one. With six distinct nonzero pairs, the most extreme two assignments have combined mass 2/64 = 1/32, making a 5% rejection attainable.
-/

/-!
### 15.3 · The Kruskal--Wallis test

With $`k` independent groups, pool all $`N` observations and rank them once. Denote the group sizes by $`n_j`, the group rank totals by $`R_j` and the mean ranks by $`\bar r_j=R_j/n_j`. The grand mean rank is $`m=(N+1)/2`. The Kruskal--Wallis statistic without ties is a scaled between-group sum of squares.

$$`H=\frac{12}{N(N+1)}\sum_j n_j(\bar r_j-m)^2 =\frac{12}{N(N+1)}\sum_j\frac{R_j^2}{n_j}-3(N+1).`

Groups that repeatedly occupy different parts of the ordered sample produce larger $`H`. Under the null of identical distributions and independent sampling, assignments of the observed group sizes to the pooled ranks are exchangeable. A small-sample test can enumerate these assignments. With adequately large groups the approximate reference law is chi-square with $`k-1` degrees of freedom. Use the upper tail.

If values tie, assign midranks and divide $`H` by

$$`C=1-\frac{\sum_\ell(t_\ell^3-t_\ell)}{N^3-N},`

where $`t_\ell` is the size of each tie block. An all-tied sample has $`C=0` and contains no rank separation. Conditional permutation with observed midranks handles ties directly.

A rejection points to some difference in distributions. To speak specifically of location shifts, justify a common distributional shape. Show each group's original observations and report interpretable comparisons with an adjustment if many are examined.

Design note. If each of ten operators tries three tools, rank the three times within each operator. Under a randomized order with exchangeable responses under the null, permute the tool labels within each operator. This is the blocking principle behind the Friedman test.
-/

/-!
Theorem 15.9. From centered ranks to raw totals

For groups $`j` in a finite set $`I`, let $`n_j` be their sizes and $`r_j` their mean ranks. Assuming $`\sum n_j=N` and $`\sum n_j r_j=Nm`, prove

$$`\sum_j n_j(r_j-m)^2=\sum_j n_j r_j^2-Nm^2.`

Proof. Expand each square. The linear part sums to $`-2m\sum n_jr_j=-2Nm^2` and the constant part sums to $`m^2\sum n_j=Nm^2`. Combining these gives the stated subtraction. For ranks, $`n_jr_j^2=R_j^2/n_j` and the scale factor turns $`Nm^2` into $`3(N+1)`.
-/

theorem rank_partition {ι : Type*} (I : Finset ι) (n r : ι → ℝ)
    (N m : ℝ) (hN : ∑ j ∈ I, n j = N)
    (hm : ∑ j ∈ I, n j*r j = N*m) :
    (∑ j ∈ I, n j*(r j-m)^2) =
      (∑ j ∈ I, n j*(r j)^2) - N*m^2 := by
  have split : ∀ j, n j*(r j-m)^2 =
      n j*(r j)^2 - (n j*r j)*(2*m) + n j*m^2 := by
    intro j
    ring
  simp_rw [split]
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, hN, hm]
  ring

/-!
Example 15.10. Three independent queues

Three independent groups of waits are $`(2,3,4)`, $`(5,6,7)` and $`(8,9,10)` minutes. Compute $`H` both ways.

Solution. The mean ranks are $`2,5,8` and their common center is $`5`. The weighted squared deviations sum to $`54`. Scaling by $`12/(9\cdot10)` gives $`36/5`. For a second check use totals $`6,15,24` and subtract $`30` after scaling. They give the same answer. With only three observations per group, exact reference counts are preferable to an asymptotic calibration.
-/

theorem queue_scores :
    (12 : ℝ)/(9*10)*3*((2-5)^2+(5-5)^2+(8-5)^2) = 36/5 ∧
    (12 : ℝ)/(9*10)*(6^2/3+15^2/3+24^2/3)-3*10 = 36/5 := by
  norm_num

/-!
Reading note. Rank once across the pooled sample. Compare weighted mean ranks, account for ties, and calibrate the result using assignments allowed by the sampling design.
-/

/-!
Exercise 15.11. Counting the queue allocations

How many assignments put nine distinct ranks into three labeled groups of three each? Generalize the count to three labeled groups of equal size $`n` using a product of two choices.

Hint. Choose the first group’s ranks from the full set and the second group’s ranks from those remaining.

Solution. Select $`n` of the $`3n` ranks for the first group and $`n` of the remaining $`2n` for the second. The last group is determined. The product is $`\binom{3n}n\binom{2n}n`. At $`n=3` the factors are $`84` and $`20`, giving $`1680` assignments. There is no division by $`3!` because the three queues have distinct labels.
-/

theorem queue_allocations (n : ℕ) :
    ((range (3*n)).powersetCard n).card *
      ((range (2*n)).powersetCard n).card =
      (3*n).choose n * (2*n).choose n ∧
    Nat.choose 9 3 * Nat.choose 6 3 = 1680 := by
  exact ⟨by simp [card_powersetCard], by decide⟩

/-!
Exercise 15.12. A tie correction with two blocks

Three groups have midranks $`(1.5,1.5,3)`, $`(4,5,6)` and $`(8,8,8)`. Compute $`C` and the corrected statistic using their uncorrected value $`H=36/5`.

Hint. Identify the two tie block sizes and sum their cubic corrections before adjusting the statistic.

Solution. The group rank sums remain $`6,15,24`, giving the same uncorrected value as before. The two tie blocks contribute $`2^3-2=6` and $`3^3-3=24`. The denominator is $`9^3-9=720`, hence $`C=1-30/720=23/24`. Divide by that factor to obtain $`864/115`. This correction scales for the reduced spread of the assigned ranks.
-/

theorem tie_adjustment :
    (1 : ℝ)-((2^3-2)+(3^3-3))/(9^3-9) = 23/24 ∧
    (36/5 : ℝ)/(23/24) = 864/115 := by
  norm_num


/-!
#### Where the tie correction comes from

For two or more nonempty groups, replacing t consecutive ranks by their average removes their sum of squared deviations from that average. Translation leaves this loss unchanged, so use ranks 1 through t. Their square sum minus t times the squared mean is t(t+1)(2t+1)/6 − t(t+1)²/4 = (t³−t)/12. When every observation ties, all group means coincide and every assignment scores zero. Dividing by the zero correction is undefined.

#### Checking the two queue calculations

Each nonempty group contributes its squared rank total divided by its size to the raw sum. Here that sum is (36+225+576)/3 = 279. Subtracting nine times the squared grand mean gives 279−225 = 54. Scaling by 12/90 converts the subtraction into 30 and the centered sum into 36/5. Exercise 15.14 finds the exact tail for that value.
-/

/-!
### Chapter review

Choosing a rank statistic is only part of the analysis. The probabilities come from a reference experiment. The final problems use symmetry and a rank swap to show exactly which assignments occupy an extreme tail.
-/

/-!
Exercise 15.13. The gain from uncrossing two ranks

Two equal-sized groups have rank totals $`A\le B`. A rank in the first exceeds one in the second by $`d>0`. Prove that exchanging them strictly increases the sum of squared totals.

Hint. Decrease the smaller total by d and increase the larger by d before expanding both squares.

Solution. After exchange the totals are $`A-d` and $`B+d`. Subtracting the old sum of squares yields $`2d(B-A+d)`, positive even when $`A=B`. With equal group sizes, the raw-total version of $`H` therefore increases. This gives a way to identify the most extreme allocations without listing all the permutations.
-/

theorem swap_gain (A B d : ℝ) (h : A ≤ B) (hd : 0 < d) :
    (A-d)^2+(B+d)^2-(A^2+B^2) = 2*d*(B-A+d) ∧
    A^2+B^2 < (A-d)^2+(B+d)^2 := by
  have he : (A-d)^2+(B+d)^2-(A^2+B^2) = 2*d*(B-A+d) := by ring
  refine ⟨he, sub_pos.mp ?_⟩
  rw [he]
  exact mul_pos (by positivity) (by linarith)

/-!
Exercise 15.14. An exact upper tail with no approximation

For the three queues, show that only assignments of three consecutive rank blocks attain the maximum $`H`. Compute the exact upper-tail probability from the number of such assignments.

Hint. Order the groups by rank total and use the preceding exchange argument to rule out crossings at a maximum.

Solution. Order the three groups by increasing rank total. If any earlier group holds a larger rank than a later group, the preceding swap strictly increases $`H`. A maximizing allocation can have no such inversion. Its groups must therefore occupy ranks $`1`--$`3`, $`4`--$`6` and $`7`--$`9`. All six assignments of these blocks have identical scores, and the observed data are one of them. The exact probability is $`6/1680=1/280`. The code checks the full finite count by enumerating the first two disjoint groups and recovering the third total by subtraction.
-/

theorem extreme_queues :
    let ranks : List ℕ := [1,2,3,4,5,6,7,8,9]
    let scores := (ranks.sublistsLen 3).map fun a =>
      ((ranks.filter (fun i => !(a.contains i))).sublistsLen 3).map
        fun b => a.sum^2+b.sum^2+(45-a.sum-b.sum)^2
    (scores.map List.length).sum = 1680 ∧
    (scores.map fun s => (s.filter (· ≥ 6^2+15^2+24^2)).length).sum = 6 ∧
    (6 : ℝ)/1680 = 1/280 := by
  refine ⟨?_, ?_, by norm_num⟩ <;> decide

/-!
Example 15.15. Proving that the queue threshold is maximal

For three labeled groups of three distinct ranks each, allocated from one through nine, verify that no sum of squared rank totals exceeds the value from the three consecutive blocks.

Solution. Enumerate the first triple, then choose the second from the unused ranks. The third total is the remainder of 45. Compare every resulting score to the score of the blocks with totals 6, 15 and 24. This explains why all six allocations in the inclusive tail of Exercise 15.14 are ties at the maximum.
-/

theorem queueMaximum :
    let ranks : List ℕ := [1,2,3,4,5,6,7,8,9]
    (ranks.sublistsLen 3).all (fun a =>
      ((ranks.filter (fun i => !(a.contains i))).sublistsLen 3).all
        (fun b => decide (a.sum^2+b.sum^2+(45-a.sum-b.sum)^2 ≤ 6^2+15^2+24^2))) =
      true := by
  decide



/-!
#### Why the second choice has six positions

Suppose the first queue receives ranks 1, 4 and 9. Order the remaining ranks as 2, 3, 5, 6, 7 and 8. Choosing positions 1, 3 and 6 now assigns ranks 2, 5 and 8 to the second queue. This ordered relabeling gives a bijection for every first selection. The unchosen ranks determine the third queue, giving 84·20 labeled allocations.

#### Identifying all maximizers

For three groups of size three, H equals 12/(9·10·3) times the sum of squared rank totals, minus 30. The observed threshold is 6² + 15² + 24² = 837. A maximum exists because the allocation set is finite. Sorting groups by total and applying the swap inequality rules out every inversion, forcing three consecutive blocks. Their six labelings attain 837, so none can exceed it.
-/

end C15

namespace C16

/-!
## 16. Bootstrap and permutation methods

[Read pages 207–221](books/Statistics.pdf#page=207) · [Practice](MathBooks/StatisticsPractice/?chapter=16)

 * [16.1 Constructing a bootstrap distribution · 208](books/Statistics.pdf#page=208)
 * [16.2 Standard errors and studentization · 210](books/Statistics.pdf#page=210)
 * [16.3 Accuracy, small samples and extremes · 212](books/Statistics.pdf#page=212)
 * [16.4 From a resampling law to an interval · 214](books/Statistics.pdf#page=214)
 * [16.5 Permutation tests and exchangeability · 217](books/Statistics.pdf#page=217)
 * [Chapter 16 exercises · 219](books/Statistics.pdf#page=219)

Three jobs take 2, 4 and 9 minutes. If we could repeat the study, how much might the mean change? A bootstrap treats the empirical distribution as a temporary population. Each resample imitates the act of sampling from it. A permutation test asks a different question about what might have happened under a particular null hypothesis.

We can enumerate every resample of three jobs. That small experiment reveals how repeated observations get their weights, how simulation error differs from sampling error, and why some confidence intervals have surprisingly poor behavior near a boundary.
-/

/-!
### 16.1 · Constructing a bootstrap distribution

Let $`\hat F_n` put mass $`1/n` at each observation, adding the masses of equal values. For iid sampling, draw $`n` times independently from $`\hat F_n` with replacement. Calculate the same statistic $`T` on those draws to obtain $`T^*`. Conditional on the original data, this defines a distribution with $`n^n` ordered index sequences, all equally likely.

For the three job times, the original mean is five. The draw $`(2,2,9)` has mean $`13/3`, as do two other orderings. Giving each unordered multiset equal weight would distort the distribution. A draw with all entries equal has only one ordering. A draw containing each observation once has six. In general the multiplicity of counts $`c_1,\ldots,c_n` is $`n!/\prod_i c_i!` where $`\sum_i c_i=n`.

For larger samples, approximate this conditional law with $`B\ge 2` independent resamples. Estimate bias by $`\bar T^*-T` and standard error by the sample standard deviation of $`T^*_1,\ldots,T^*_B`. Increasing $`B` refines the numerical approximation. It leaves the original study size fixed. The star in $`E^*` or $`P^*` means that only the resampling is random.
-/

/-!
Theorem 16.1. The bootstrap mean for a two-point sample

For data $`a,b`, prove that the average of all four ordered resample means equals $`(a+b)/2`.

Proof. The four ordered pairs have means $`a,(a+b)/2,(b+a)/2,b`. Their sum is $`2(a+b)`. Divide by four. More generally, each draw from the empirical law has expectation equal to the original sample mean, so averaging such draws preserves this expectation.
-/

theorem unbiasedPair (a b : ℝ) :
    (a+(a+b)/2+(b+a)/2+b)/4=(a+b)/2 := by ring

/-!
Example 16.2. Enumerating the jobs

For the sample $`2,4,9`, enumerate ordered resamples and show that six of the 27 means equal five and the sum of all 27 resample totals is 405.

Solution. Each draw has three choices. A total of 15 requires one of each value, hence six orderings. Each of the three positions contains each value nine times, contributing $`9(2+4+9)=135` to the sum of totals. The grand sum is 405, so the mean of means is $`405/(3\cdot27)=5`. Lean enumerates indices by nested list traversals.
-/

theorem jobEnumeration :
    let a : List ℕ := [2,4,9]
    let t := a.flatMap fun i => a.flatMap fun j =>
      a.map fun k => i+j+k
    t.length=27 ∧ t.count 15=6 ∧ t.sum=405 := by decide

/-!
#### The unit of resampling

Resample whole devices when readings cluster by device. For paired data, resample entire pairs. Drawing the two columns separately destroys their association.
-/

/-!
Reading note. Each ordered sequence of indices carries equal mass. Resample the units that were sampled independently in the study, then recompute the full statistic.
-/

/-!
Exercise 16.3. A missing long job

Find the conditional probability that a resample omits the nine-minute observation entirely.

Hint. Find the probability of avoiding the long job in one draw and use independence across resampled positions.

Solution. At each draw two of the three indices avoid the long job. Because draws are independent, the probability of avoiding it three times is $`(2/3)^3=8/27`. Equivalently eight of the 27 index strings use only the other two observations.
-/

theorem omitted : (2/3:ℚ)^3=8/27 := by norm_num

/-!
Exercise 16.4. Exact resampling variance

For two data points $`a,b` compute the average squared deviation of the four resample means about the original mean.

Hint. List both mixed orders separately and compare their means with the midpoint of the two original observations.

Solution. Two resample means are the original mean. The other deviations are $`(a-b)/2` and its negative. Averaging the four squared deviations gives $`(a-b)^2/8`. This is a population variance of the conditional distribution, so the denominator is four.
-/

theorem resampleVar (a b : ℝ) :
    ((a-(a+b)/2)^2+0+0+(b-(a+b)/2)^2)/4=(a-b)^2/8 := by
  ring


/-!
#### Why two bars have different heights

The sample (2,2,9) has mean 13/3 and three distinct orderings. The sample (2,4,9) has mean 5 and six orderings. Each ordered triple has mass 1/27, so the second bar has twice the first bar’s mass. The C16 laboratory lists totals for all bars. The bar at 9 marks a hard boundary because no resample can contain a longer job.

#### Two observations can share one value

Suppose the jobs are 2, 2 and 9 minutes. Each index has probability 1/3, giving a two-minute result probability 2/3 on each draw. Among three draws there are eight index strings producing only twos. The bootstrap calculation conditions on the observed jobs. Averaging over all resampled means recovers the original mean even if the study systematically excluded slow jobs.

#### Counting a complete law or estimating it

Of the 27 equally likely job triples, eight omit the nine-minute job and nineteen retain it. These complementary events account for all the mass. Likewise, four ordered pairs define an entire two-draw distribution, so its variance averages four squared deviations. With B independent simulated replicates and B ≥ 2, estimating spread around the simulated mean instead uses divisor B−1.
-/

/-!
### 16.2 · Standard errors and studentization

For the sample mean the empirical variance of a single resampled draw is $`v_n=n^{-1}\sum_i(x_i-\bar x)^2`. Independent resampling gives $`\operatorname{Var}^*(\bar X^*)=v_n/n`. Since $`s^2=\sum_i(x_i-\bar x)^2/(n-1)`, the exact bootstrap variance of the mean is smaller than the conventional estimate $`s^2/n` by a factor $`(n-1)/n`. A small discrepancy between the two standard errors is therefore expected.

A quick symmetric interval uses $`T\pm z\,\widehat{\mathrm{SE}}^*` when bias is small and the sampling distribution is close to symmetric and Normal. A different construction estimates the law of the studentized statistic $`R^*=(T^*-T)/s^*`, with $`s^*` a standard error recomputed inside each resample. If its estimated quantiles are $`l,u`, invert $`l\leq(T-\theta)/s\leq u` using the original standard error $`s>0`.

For two independent samples, resample separately within each group and subtract in the same order every time. For paired observations, resample pairs or their differences. Studentization can fail when a resample has zero estimated spread. Record how often this happens and examine whether the method is defensible.
-/

/-!
Theorem 16.5. Inverting bootstrap quantiles

For $`s>0` prove that $`l\leq(t-\theta)/s\leq u` is equivalent to $`t-us\leq\theta\leq t-ls`.

Proof. Multiply the two inequalities by $`s`. The upper inequality supplies the lower endpoint for $`\theta`, since $`\theta` enters with a minus sign. The lower inequality supplies the upper endpoint. Rearrangement is reversible. No symmetry of the two quantiles is required.
-/

theorem studentized (t θ s l u : ℝ) (h : 0 < s) :
    (l ≤ (t-θ)/s ∧ (t-θ)/s ≤ u) ↔ t-u*s ≤ θ ∧ θ ≤ t-l*s := by
  rw [le_div_iff₀ h, div_le_iff₀ h]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

/-!
Example 16.6. Three observations again

Find the exact conditional variance of the bootstrap mean of $`2,4,9` minutes, using the independent-draw formula.

Solution. The deviations are $`-3,-1,4`, with squared sum 26. The empirical variance of one draw is $`26/3`. The variance of the average of three independent draws divides this once more by three, giving $`26/9` squared minutes.
-/

theorem jobVariance : (((2-5:ℚ)^2+(4-5)^2+(9-5)^2)/3)/3=26/9 := by
  norm_num

/-!
#### A nested computation

When no analytic $`s^*` is available, a second level of resampling within each first-level sample can estimate it. With $`B` outer and $`M` inner samples, the inner loop alone needs $`BM` statistic evaluations. In the three-job example all three draws agree in three of the 27 ordered resamples. The estimated standard error then vanishes with probability 1/9, so studentization fails on those draws.
-/

/-!
Reading note. A bootstrap standard error describes the spread of replicate statistics. A studentized interval needs a second scale estimate inside each replicate and reverses the order of its quantiles.
-/

/-!
Exercise 16.7. A skewed reference law

Use $`t=12`, $`s=2`, $`l=-1.4` and $`u=2.1` to compute the studentized interval.

Hint. Solve the standardized inequalities for the unknown target, watching which quantile determines the lower endpoint.

Solution. The lower endpoint is $`12-2.1(2)=7.8`. The upper endpoint is $`12-(-1.4)(2)=14.8`. The two endpoint distances from 12 differ because the pivot quantiles are asymmetric.
-/

theorem skewed :
    (12:ℚ)-(21/10)*2=39/5 ∧ (12:ℚ)-(-14/10)*2=74/5 := by
  norm_num

/-!
Exercise 16.8. How much smaller?

Let $`S` be the sum of squared deviations and $`n>1`. Show that $`(S/n)/n` is $`(n-1)/n` times $`(S/(n-1))/n`.

Hint. Multiply the usual variance estimate by the proposed factor and cancel the common positive divisor.

Solution. Insert the factor and cancel $`n-1`. The hypothesis guarantees that neither denominator vanishes. The equality also holds for a constant sample where $`S=0`, even though a ratio between the two variances would then be undefined.
-/

theorem varianceFactor (S n : ℝ) (hn : 1 < n) :
    S/n/n=(n-1)/n*(S/(n-1)/n) := by
  have h : n-1 ≠ 0 := by linarith
  have hp : 0 < n := by linarith
  field_simp


/-!
#### How often the pivot fails

For the jobs 2, 4 and 9, the constant triples (2,2,2), (4,4,4) and (9,9,9) each have zero sample spread. Dividing that spread by √3 gives a zero estimated standard error, leaving the studentized statistic undefined in 3/27 = 1/9 of all resamples. Silently dropping them would replace the original resampling distribution by one conditional on positive spread.

#### Comparing distances and scales

The studentized interval reaches 4.2 units below 12 and 2.8 above it. The upper pivot quantile sets the larger downward distance. For a sample mean with n > 1 the bootstrap variance factor (n−1)/n becomes √((n−1)/n) on the standard-error scale. A constant sample gives two zero standard errors, so a ratio of their values is undefined.
-/

/-!
### 16.3 · Accuracy, small samples and extremes

Two sources of error enter a simulation. The empirical distribution differs from the unknown population. A finite set of resamples then approximates the empirical resampling law. Only the second error can be reduced by repeatedly using the same data. To diagnose it, compare independent batches of replications and record the stability of endpoints.

For a fixed event of conditional probability $`q`, the estimated fraction in $`B` independent replicates has conditional variance $`q(1-q)/B`. Its standard error is at most $`1/(2\sqrt B)`. Estimating a quantile is more delicate. An error in probability corresponds to a larger horizontal error where the density is low. A discrete law can make an estimated endpoint jump by an entire gap between adjacent observations.

For a small sample, the behavior of a median depends on the central order statistics. An extreme statistic creates a different problem. Suppose the observed maximum is unique. In a resample of size $`n` the probability of seeing that maximum at least once is $`1-(1-1/n)^n`. A resampled maximum can never exceed the observed one, even when the true population extends far beyond it.
-/

/-!
Theorem 16.9. A simulation budget

For $`B>0`, show that $`q(1-q)/B\leq1/(4B)`. Deduce the bound $`1/40000` when $`B\geq10000`.

Proof. The square $`(q-1/2)^2` is nonnegative, so $`q(1-q)\leq1/4`. Divide through by $`B`. For the requested budget, $`4B\geq40000`, which gives the second bound. The corresponding standard error is at most $`0.005`.
-/

theorem simulation (q B : ℝ) (h : 0 < B) :
    q*(1-q)/B ≤ 1/(4*B) ∧ (10000 ≤ B → q*(1-q)/B ≤ 1/40000) := by
  have hq : q*(1-q) ≤ 1/4 := by nlinarith [sq_nonneg (q-1/2)]
  constructor
  · rw [show (1:ℝ)/(4*B)=1/4/B by field_simp]
    exact div_le_div_of_nonneg_right hq h.le
  · intro hb
    rw [div_le_iff₀ h]
    linarith

/-!
Example 16.10. A point mass at the maximum

For three distinct observations, find the probability that the bootstrap maximum is the original maximum.

Solution. The maximum is lost only when all three draws avoid its index. The complementary probability is $`1-(2/3)^3=19/27`. Thus more than two thirds of the bootstrap maxima are concentrated at one value.
-/

theorem maxAtom : 1-(2/3:ℚ)^3=19/27 := by norm_num

/-!
#### A failure that many simulations cannot fix

If all sampled indicators are zero, their empirical resamples are all zero. A zero-width percentile interval then overlooks positive population probabilities compatible with the sample. A binomial interval based on a sampling model can retain uncertainty at that boundary.
-/

/-!
Reading note. Count independent replicates to assess simulation error. Count original independent observations to assess information about the population. Check whether the statistic is sensitive to missing tails.
-/

/-!
Exercise 16.11. Median of three

In resampling three distinct ordered observations, compute the probability that the smallest becomes the median.

Hint. Count the resamples containing exactly two copies of the minimum separately from the all-minimum resample.

Solution. The smallest must appear at least twice. With exactly two copies there are three choices for the other position, and two possible larger values there. All three copies give one more string. Thus $`7` of $`27` strings qualify.
-/

theorem medianLow :
    (3:ℚ)*(1/3)^2*(2/3)+(1/3)^3=7/27 := by norm_num

/-!
Exercise 16.12. The middle mass

By symmetry the largest value also becomes the median with probability $`7/27`. Find the mass at the original middle value and check that all three masses sum to one.

Hint. Subtract the combined probability of the two extreme medians from the total probability.

Solution. Subtract both extreme masses from one. The result is $`13/27`, less than half. The three probabilities sum to one. The median of the bootstrap distribution is still the original middle observation, since its cumulative mass crosses one half there.
-/

theorem medianCenter :
    1-2*(7/27:ℚ)=13/27 ∧ (7+13+7:ℚ)/27=1 := by norm_num


/-!
#### What a larger simulation can settle

For a positive integer B and probability q, the event-frequency variance reaches 1/(4B) at q = 1/2. More resamples reduce that simulation error. A unique observed maximum, however, reappears with probability approaching 1−exp(−1), about 0.632, as the original sample size grows. No increase in B can produce a resampled value above the observed maximum.

#### A zero count can hide uncertainty

With zero successes in ten independent Bernoulli trials, the probability of the data is the tenth power of 1−p. Setting this equal to 0.05 gives the exact one-sided 95% upper limit 1−exp(log(0.05)/10), about 0.259. For the bootstrap median example, the cumulative mass instead jumps from 7/27 to 20/27 at the middle value. That jump determines the median despite an atom smaller than one half.
-/

/-!
### 16.4 · From a resampling law to an interval

Sort the $`B` replicates. For $`0<p\leq1` use the nearest-rank quantile $`Q_p=T^*_{(\lceil Bp\rceil)}`, counting from one. Other software may interpolate. With $`l=Q_{\alpha/2}` and $`u=Q_{1-\alpha/2}`, a percentile interval reports $`[l,u]`. A basic interval reflects the estimated errors $`T^*-T` to obtain $`[2T-u,2T-l]`. These intervals have equal width, but their centers differ when the bootstrap distribution is shifted.

A strictly increasing transformation preserves ranks, so the nearest-rank percentile endpoints transform with the data. A reflection about $`T` uses distances and generally changes under a nonlinear transformation. For a correlation coefficient, the percentile method respects the range $`[-1,1]` if every replicate is defined. Resamples with a constant column make correlation undefined and deserve an explicit diagnostic.

The bias-corrected and accelerated (BCa) method changes the quantile levels. Write $`z_0` for the standard Normal quantile corresponding to the fraction of replicates below $`T`. Estimate acceleration $`a` from the asymmetry of leave-one-out influences. The nominal probability $`p` becomes

$$`\Phi\left(z_0+\frac{z_0+\Phi^{-1}(p)} {1-a(z_0+\Phi^{-1}(p))}\right).`

Extreme $`z_0`, small denominators or very few distinct replicates call for caution. Higher-order accuracy statements require regularity conditions.
-/

/-!
Theorem 16.13. Reflecting an interval

For $`l\le u`, prove that reflection around $`t` preserves width and sends the midpoint $`m=(l+u)/2` to $`2t-m`.

Proof. Subtract the reflected lower endpoint from the upper endpoint. The two copies of $`2t` cancel, leaving $`u-l`. Averaging the reflected endpoints instead retains $`2t` and subtracts the old midpoint. The algebra of these equalities also holds for arbitrary real inputs.
-/

theorem reflection (l u t : ℝ) :
    (2*t-l)-(2*t-u)=u-l ∧
    ((2*t-u)+(2*t-l))/2=2*t-(l+u)/2 := by
  constructor <;> ring

/-!
Example 16.14. Endpoints that disagree

For $`T=5`, $`l=3` and $`u=9`, compute the basic interval and compare its midpoint with the percentile midpoint.

Solution. Reflecting nine gives one. Reflecting three gives seven. The basic midpoint is four and the percentile midpoint is six. They are equally far from the observed estimate, on opposite sides.
-/

theorem shifted :
    (2*5-9:ℚ)=1 ∧ (2*5-3:ℚ)=7 ∧
    (1+7:ℚ)/2=4 ∧ (3+9:ℚ)/2=6 := by norm_num

/-!
#### Acceleration from deleted observations

Let $`T_{(-i)}` omit observation $`i`, and put $`d_i` equal to the average of these deleted estimates minus $`T_{(-i)}`. A common acceleration estimate is $`\sum d_i^3/[6(\sum d_i^2)^{3/2}]`. If all deleted estimates coincide, this expression has zero denominator. Increasing $`B` cannot change the deleted estimates.
-/

/-!
Reading note. State a quantile convention. Compare percentile, basic and studentized endpoints on the scale meaningful for the question. Check for undefined replicates.
-/

/-!
Exercise 16.15. A support violation

For an observed correlation $`0.9` and bootstrap percentile endpoints $`0.6,0.98`, compute the basic endpoints and show that the upper one is unattainable.

Hint. Reflect the percentile limits around the observed correlation, reversing their order before checking feasibility.

Solution. The reflected lower endpoint is $`1.8-0.98=0.82`. The upper endpoint is $`1.8-0.6=1.2`, which exceeds the maximum correlation of one. Reflection has preserved length while leaving the parameter space.
-/

theorem correlationRange :
    2*(9/10:ℚ)-98/100=82/100 ∧
    2*(9/10:ℚ)-6/10=6/5 ∧ (1:ℚ)<6/5 := by norm_num

/-!
Exercise 16.16. No adjustment

When $`z_0=a=0`, simplify the BCa argument for any real Normal score $`z`.

Hint. Substitute the two zero adjustments into the denominator before simplifying the remaining Normal score.

Solution. The denominator is one, the numerator is $`z` and the external shift is zero. Applying the Normal CDF therefore recovers the original level for $`z=\Phi^{-1}(p)` and $`0<p<1`. Lean checks the simplification before the CDF is applied.
-/

theorem noAdjustment (z : ℝ) :
    0+(0+z)/(1-0*(0+z))=z := by ring


/-!
#### Which transformations preserve percentiles?

For 27 sorted replicates the nearest-rank 25th percentile uses position 7 because 27/4 = 6.75. Applying a strictly increasing function to each replicate statistic preserves that position. Transforming raw observations before taking a mean can change the statistic itself. In the BCa calculation, if all or none of the replicates fall below the estimate, the bias correction has no finite Normal quantile.

#### A jackknife calculation for the jobs

Deleting 2, 4 and 9 in turn gives means 6.5, 5.5 and 3. Their average is 5, so the signed differences are −1.5, −0.5 and 2. The cubes sum to 4.5 and the squares to 6.5, giving acceleration 4.5/(6·6.5√6.5), about 0.0453. In the correlation exercise, clipping the upper endpoint to one alters the width while retaining the same feasible correlations.
-/

/-!
### 16.5 · Permutation tests and exchangeability

An experiment assigns two of four jobs to interface A, leaving the other two on B. Under the sharp null that the assignment changes no job's outcome, the observed responses stay fixed as we enumerate the six equally likely assignments. For an observational two-sample problem the analogous argument requires exchangeability under the null. Equality of means alone need not make labels interchangeable.

Choose the statistic and direction before seeing the permutation distribution. For a two-sided test based on absolute differences, count assignments with $`|T_{\rm perm}|\geq |T_{\rm obs}|`, including ties. Divide by the total number of assignments. If randomized blocks were used, only permute inside blocks. For paired randomized treatments, interchange the two labels inside each pair according to the original assignment law.

For a Monte Carlo test, if the observed assignment and $`B` simulated assignments are exchangeable under the null and $`r` simulated statistics are at least as extreme, the inclusive rank fraction is $`(r+1)/(B+1)`. Counting the observed value rules out an estimated zero. It does not repair an incorrect permutation scheme. The full enumeration already includes the observed assignment.
-/

/-!
Lemma 16.17. Use a single group sum

For two groups of size two with pooled total $`s` and group A sum $`a`, prove that the difference of means is $`a-s/2`. Show that exchanging labels negates the difference.

Proof. Group B sums to $`s-a`. Subtract its mean from $`a/2` and collect terms. The reversed allocation replaces $`a` by $`s-a`, so the signed difference changes sign while the magnitude stays the same.
-/

theorem groupSum (s a : ℝ) :
    a/2-(s-a)/2=a-s/2 ∧ (s-a)-s/2=-(a-s/2) := by
  constructor <;> ring

/-!
Example 16.18. A complete randomization test

The times are $`1,2` on A and $`5,8` on B. Compute the six differences from all possible A pairs and count those of magnitude at least the observed five.

Solution. The pooled total is 16. The pairs $`(1,2),(1,5),(1,8),(2,5),(2,8),(5,8)` have sums $`3,6,9,7,10,13`. Subtract eight to get $`-5,-2,1,-1,2,5`. Two values qualify, so the exact two-sided probability is $`2/6=1/3`. The large observed gap has only six assignments against which to be judged.
-/

theorem allocations :
    let a : List ℤ := [1+2,1+5,1+8,2+5,2+8,5+8]
    let d := a.map fun x => x-8
    d=[-5,-2,1,-1,2,5] ∧
      (d.filter (fun x => decide (5 ≤ x.natAbs))).length=2 ∧
      (2:ℚ)/6=1/3 := by
  exact ⟨by decide, by decide, by norm_num⟩

/-!
#### Why permutation and bootstrap results differ

A bootstrap confidence interval estimates uncertainty around a fitted empirical model. A permutation test builds a reference distribution under a null symmetry. Resampling the pooled observations with replacement changes group composition and permits multiplicities that a fixed-size randomized experiment did not allow.
-/

/-!
Reading note. Match the assignment mechanism. Preserve block and pair restrictions. Choose a tail rule in advance, keep ties, and distinguish an exhaustive fraction from a simulated rank.
-/

/-!
Exercise 16.19. A one-sided alternative

For the six differences above, the prespecified alternative favors shorter times on A. Compute the lower-tail count and its exact probability at the observed value $`-5`.

Hint. Mark every assignment difference at or below the observed value, retaining ties and repeated outcomes.

Solution. Only one difference is at most $`-5`, including the observed assignment. The signed test has probability $`1/6`. Choosing the favorable direction after examining the data would change the procedure.
-/

theorem lowerTail :
    let d : List ℤ := [-5,-2,1,-1,2,5]
    (d.filter (fun x => decide (x ≤ -5))).length=1 ∧
      (1:ℚ)/d.length=1/6 := by
  exact ⟨by decide, by norm_num⟩

/-!
Exercise 16.20. Monte Carlo resolution

For $`B\geq0` and $`0\leq r\leq B`, prove $`0<(r+1)/(B+1)\leq1`.

Hint. Add one to all three parts of the count inequality before dividing by the positive denominator.

Solution. Both numerator and denominator are positive. Adding one to the upper bound $`r\leq B` supplies the upper inequality after division. The algebra even applies to nonnegative real weights satisfying the same order conditions.
-/

theorem rankRange (B r : ℝ) (hb : 0 ≤ B) (hr : 0 ≤ r) (hu : r ≤ B) :
    0 < (r+1)/(B+1) ∧ (r+1)/(B+1) ≤ 1 := by
  constructor
  · positivity
  · rw [div_le_iff₀ (by linarith : 0 < B+1)]
    linarith


/-!
#### Why the observed assignment counts

Choose the two jobs for A uniformly among six pairs and subtract the B mean from the A mean. Under the null, if the observed and B simulated statistics are exchangeable and distinct, the observed rank is uniform among B+1 positions. Counting tied values as equally extreme can only enlarge the inclusive tail. The smallest fraction is 1/(B+1). Exhaustive enumeration already includes the observed pair.

#### One set of allocations, two questions

The six signed differences arise in complementary pairs. Selecting (1,2) for A gives −5, while selecting (5,8) gives +5. The other complementary pairs give ±2 and ±1. The absolute tail includes both extremes and the prespecified lower tail includes only −5. Choosing the smaller tail after observing the sign would allow either extreme to count as favorable.
-/

/-!
### Chapter review

An exact enumeration can expose a limitation hidden in a large simulation. Use these problems to assess the resolution of both an interval and a test. Keep track of which source of randomness you condition on.
-/

/-!
Exercise 16.21. A percentile interval from all 27 resamples

Using nearest ranks for $`0.025` and $`0.975`, find the two endpoint ranks and the corresponding mean interval for $`2,4,9`. Check the rank inequalities and the means of the extreme strings.

Hint. Multiply each quantile level by 27 and round upward before identifying the corresponding ordered resample means.

Solution. The products $`27(0.025)` and $`27(0.975)` lie in $`(0,1]` and $`(26,27]`. Thus we need the first and last ordered means. Every draw is between two and nine, so the all-two and all-nine strings attain the extremes. This gives $`[2,9]`. The label of the nominal procedure does not guarantee its coverage for this tiny sample.
-/

theorem extremeRanks :
    (0:ℚ)<27/40 ∧ (27:ℚ)/40≤1 ∧
    (26:ℚ)<27*39/40 ∧ (27:ℚ)*39/40≤27 ∧
    (2+2+2:ℚ)/3=2 ∧ (9+9+9:ℚ)/3=9 := by norm_num

/-!
Exercise 16.22. Can a simulated test reach the target?

No simulated statistic exceeds or ties the observed statistic. Derive a necessary and sufficient condition on $`B\geq0` for the inclusive fraction to be at most $`0.001`.

Hint. Set the simulated tail count to zero and express the target as one thousandth before cross-multiplication.

Solution. With $`r=0` the fraction is $`1/(B+1)`. Multiplying by the positive denominator gives $`1000\leq B+1`, hence $`B\geq999`. This is a threshold for numerical resolution. Stable estimation near the cutoff may need many more replicates.
-/

theorem resolution (B : ℝ) (h : 0 ≤ B) :
    1/(B+1) ≤ 1/1000 ↔ 999 ≤ B := by
  rw [div_le_iff₀ (by linarith : 0 < B+1)]
  constructor <;> intro t <;> linarith

/-!
Example 16.23. Exhausting the bootstrap population

For three draws with replacement from 2, 4 and 9, check the number of ordered samples, the bounds on their totals and the frequency of mean five.

Solution. Loop over the three choices at each of the three positions. Each of the 27 totals lies between 6 and 27. Equality at the ends requires three copies of the corresponding endpoint. Total 15 occurs exactly six times, once for each permutation of the three different observations.
-/

theorem bootstrapPopulation :
    let xs : List ℕ := [2,4,9]
    let totals := xs.flatMap fun a => xs.flatMap fun b => xs.map fun c => a+b+c
    totals.length = 27 ∧ totals.count 6 = 1 ∧ totals.count 27 = 1 ∧
    totals.count 15 = 6 ∧ totals.all (fun s => decide (6 ≤ s ∧ s ≤ 27)) = true := by
  decide



/-!
#### Bounding all twenty-seven means

Every entry of an ordered triple belongs to the interval \[2,9\]. Its sum therefore lies between 6 and 27, so every mean lies between 2 and 9. The triples (2,2,2) and (9,9,9) attain the bounds. Since the nearest ranks are 1 and 27, these same bounds are the percentile endpoints. Their derivation needs no assumption about the unseen population range.

#### One extra tie changes the budget

With no simulated exceedance or tie, B = 998 gives 1/999, just above 0.001. At B = 999 the fraction reaches 0.001, but one tie raises it to 0.002. More generally, if r simulated statistics reach or exceed the observed value, multiplying by the positive denominator shows that the target is met exactly when B ≥ 1000(r+1)−1.
-/

end C16

namespace C17

/-!
## 17. Process control and capability

[Read pages 222–236](books/Statistics.pdf#page=222) · [Practice](MathBooks/StatisticsPractice/?chapter=17)

 * [17.1 Monitoring location and spread · 223](books/Statistics.pdf#page=223)
 * [17.2 Designing a chart and responding to signals · 226](books/Statistics.pdf#page=226)
 * [17.3 Capability relative to specifications · 229](books/Statistics.pdf#page=229)
 * [17.4 Charts for a proportion nonconforming · 232](books/Statistics.pdf#page=232)
 * [Chapter 17 exercises · 234](books/Statistics.pdf#page=234)

A machine cuts spacers for an instrument. The target length is $`50` mm, and the customer accepts individual lengths from $`42` to $`58` mm. A stable historical run had mean $`50` mm and individual standard deviation $`2` mm. Every hour an operator measures four consecutive spacers and records their mean and spread.

One hourly mean reaches $`54` mm. Every spacer in that subgroup could still meet the customer's specification. Should the operator investigate? We will separate evidence of a process change from the question of whether a stable process can meet specifications, then adapt the monitoring strategy to counts of nonconforming units.
-/

/-!
### 17.1 · Monitoring location and spread

Statistical control describes a process whose variation follows a stable pattern over time. Changes in material, tool wear or an altered measuring instrument can disturb that pattern. A control chart plots a statistic in time order against limits chosen from an earlier stable baseline. A signal initiates an investigation. It does not identify a cause.

A rational subgroup contains units produced under similar short-term conditions. Variation within such subgroups estimates short-term noise, while variation between them may reveal changes. Under independent observations with stable mean $`\mu_0` and standard deviation $`\sigma>0`, a subgroup of size $`n` has mean with standard error $`\sigma/\sqrt n`. The usual three-standard-error chart uses

$$`\mathrm{LCL}=\mu_0-3\sigma/\sqrt n,\qquad \mathrm{CL}=\mu_0,\qquad \mathrm{UCL}=\mu_0+3\sigma/\sqrt n.`

Use strict crossings for signals here. If subgroup means are normal with these known parameters, the two tails together have probability about $`0.0027` per subgroup. Heavy tails, serial dependence or estimated limits can change actual alarm behavior.

Monitor spread separately. For $`n\ge2` an $`s` chart plots each subgroup sample standard deviation. Under independent normal sampling, $`(n-1)S^2/\sigma^2` has the chi-square law with $`n-1` degrees of freedom. If $`q_L,q_U` are chosen quantiles, the corresponding limits for $`S` are $`\sigma\sqrt{q_L/(n-1)}` and $`\sigma\sqrt{q_U/(n-1)}`. Such limits are generally asymmetric about the mean of $`S`. An unstable spread undermines interpretation of a mean chart calibrated with a single $`\sigma`.
-/

/-!
Theorem 17.1. A signal in standardized units

For positive standard error $`s` show that a subgroup mean $`x` falls strictly outside the three-standard-error limits around $`m` exactly when $`|(x-m)/s|>3`.

Proof. Move the positive denominator outside the absolute value and multiply by $`s`. The two possibilities are $`x-m<-3s` and $`x-m>3s`. Add $`m` on each side to recover the chart limits. Keeping strict inequalities makes a point exactly on a limit a nonsignal under the stated convention.
-/

theorem chartSignal (x m s : ℝ) (hs : 0 < s) :
    (x < m - 3 * s ∨ m + 3 * s < x) ↔ 3 < |(x - m) / s| := by
  rw [abs_div, abs_of_pos hs, lt_div_iff₀ hs, lt_abs]
  constructor
  · rintro (h | h)
    · right
      linarith
    · left
      linarith
  · rintro (h | h)
    · right
      linarith
    · left
      linarith

/-!
Example 17.2. The first alarm on the spacer line

The twelve subgroup means are $`49,50.5,49.5,51,49,50.5,50,51,51.5,52,52.5,54` mm. Compute the limits and identify every observation outside them.

Solution. The historical standard error is $`2/\sqrt4=1` mm. The three-standard-error limits are $`47` and $`53` mm. The first eleven observations all lie between $`49` and $`52.5` mm. The final observation is $`54` mm, four standard errors above the center. Only the twelfth subgroup signals by this rule.
-/

theorem spacerAlarms :
    2 / Real.sqrt 4 = 1 ∧ (50 - 3 * 1 : ℝ) = 47 ∧
    (50 + 3 * 1 : ℝ) = 53 ∧
    ([49, 50.5, 49.5, 51, 49, 50.5, 50, 51, 51.5, 52, 52.5, 54] :
      List ℚ).filter (fun x => decide (x < 47 ∨ 53 < x)) = [54] ∧
    ((54 : ℝ) - 50) / 1 = 4 := by
  refine ⟨?_, by norm_num, by norm_num, ?_, by norm_num⟩
  · have h : Real.sqrt 4 = 2 := by
      exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2
        (by norm_num)
    rw [h]
    norm_num
  · norm_num [List.filter_cons]

/-!
#### Autocorrelation within a subgroup

For two consecutive measurements with common variance $`v` and covariance $`c`, the mean has variance $`(v+c)/2`. A positive covariance inflates the variance above $`v/2`. When all pairwise correlations in a subgroup of size $`n` are $`\rho`, the variance inflation factor relative to independence is $`1+(n-1)\rho`, obtained by counting the $`n(n-1)` off-diagonal covariance terms.
-/

/-!
Reading note. Monitor the subgroup mean and the within-subgroup spread together. The chart scale depends on the sampling unit and the stability assumptions behind the baseline.
-/

/-!
Exercise 17.3. A fourfold increase in subgroup size

Show that replacing subgroup size $`n>0` by $`4n` halves the distance from the center to either control limit at unchanged individual spread $`\sigma`.

Hint. Factor the square root of the new subgroup size before comparing the two margins.

Solution. Use $`\sqrt{4n}=2\sqrt n`. Dividing $`3\sigma` by the new denominator gives half its original value. A smaller persistent shift can now move a subgroup mean beyond a limit, but each subgroup requires four times as many measurements.
-/

theorem halfWidth (σ n : ℝ) (hn : 0 < n) :
    3 * σ / Real.sqrt (4 * n) = (3 * σ / Real.sqrt n) / 2 := by
  have hs : Real.sqrt 4 = 2 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  have hp := Real.sqrt_pos.mpr hn
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hs]
  field_simp

/-!
Exercise 17.4. What the mean conceals

Compare subgroups $`(49,49,51,51)` and $`(46,46,54,54)`. Verify their equal means and the ratio of their sample variances.

Hint. Center both groups at their common midpoint and compare the magnitudes of their deviations before squaring.

Solution. Both subgroups are symmetric about $`50` mm, so each mean is $`50`. In the first group the four squared deviations are $`1` each. In the second they are $`16` each. Dividing both totals by $`3` leaves a variance ratio of $`16`. A mean chart alone would plot both observations at its center.
-/

theorem hiddenSpread :
    ((49 : ℝ) + 49 + 51 + 51) / 4 = 50 ∧
    ((46 : ℝ) + 46 + 54 + 54) / 4 = 50 ∧
    ((2 * (46 - 50 : ℝ) ^ 2 + 2 * (54 - 50) ^ 2) / 3) /
      ((2 * (49 - 50) ^ 2 + 2 * (51 - 50) ^ 2) / 3) = 16 := by
  norm_num


/-!
#### A chart can signal when every unit passes

Four spacers measuring 53, 54, 54 and 55 mm all meet the customer limits of 42 and 58 mm. Their mean is 54 mm, above the chart’s dashed upper limit of 53 mm. The dashed lower limit is 47 mm. These lines monitor the behavior of subgroup means, while the customer evaluates single spacers.

#### Calibrating two different charts

A Normal mean chart with known parameters assigns probability 2(1−Φ(3)) ≈ 0.0027 to strict crossings. For a separate spread chart take four readings per subgroup, individual σ = 2 mm and 0.025 in each tail. The three-degree chi-square quantiles 0.216 and 9.348 give standard deviation limits near 0.54 and 3.53 mm. This spread chart has a different alarm rate by design.

#### Keeping the subgroup label

Subgroup 10 has mean 52 mm and subgroup 11 has mean 52.5 mm. Neither signals. Subgroup 12 reaches 54 mm and signals. A mean of exactly 53 mm would still be on the boundary under the strict rule. Recording both the subgroup number and value lets an investigator recover the production time even when several means coincide.
-/

/-!
### 17.2 · Designing a chart and responding to signals

During an initial study, record time, subgroup size, raw measurements and relevant operational changes. Review unusual groups with the production team. Remove data from baseline estimation only for a documented reason that separates an exceptional condition from intended future operation. Estimate parameters from the stable period, then freeze the monitoring rule for future observations.

For equal-sized small subgroups an $`R` chart uses the range $`R=\max X_i-\min X_i`. With a standard normal reference let $`d_2` and $`d_3` be the mean and standard deviation of the range of $`n` independent standard normal variables. Scaling gives $`E(R)=d_2\sigma` and $`\operatorname{SD}(R)=d_3\sigma`. Thus $`\bar R/d_2` estimates $`\sigma`. A conventional range chart centers at $`\bar R` with limits

$$`\max\{0,(1-3d_3/d_2)\bar R\},\qquad (1+3d_3/d_2)\bar R .`

The corresponding mean chart uses half-width $`3\bar R/(d_2\sqrt n)`. The constants depend on $`n`. These moment-based limits need not have exact normal tail areas.

A supplementary rule might flag six strictly increasing subgroup means in a row (five rises), or eight points on one side of the center. Each added rule changes the false alarm behavior. Specify the rules before monitoring begins. On a signal, verify the measurement, identify affected material, inspect likely changes and record the outcome. Recalculating limits after each surprising point can hide the very change the chart was meant to detect.
-/

/-!
Theorem 17.5. A finite-horizon false alarm bound

For independent subgroups with common false alarm probability $`p\in[0,1]`, the chance of any alarm in $`k` checks is $`1-(1-p)^k`. Prove this expression is at most $`kp` for every natural $`k`.

Proof. At zero checks both sides vanish. One additional check adds $`(1-p)^k p` to the previous alarm probability. Since $`0\le1-p\le1`, this increment is at most $`p`. Adding that bound to the induction hypothesis proves the next step. For dependent alarms the general union bound still gives the upper bound when each marginal probability is at most $`p`.
-/

theorem finiteAlarm (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) (k : ℕ) :
    1 - (1 - p) ^ k ≤ k * p := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : (1 - p) ^ k ≤ 1 := by
      exact pow_le_one₀ (by linarith) (by linarith)
    rw [pow_succ, Nat.cast_succ]
    nlinarith [mul_le_mul_of_nonneg_right h hp]

/-!
Example 17.6. A supplementary trend rule

Apply a rule that signals on six strictly increasing subgroup means to the final six spacer means. Verify whether the last signal also satisfies this rule.

Solution. From subgroup seven onward the means are $`50,51,51.5,52,52.5,54`. Each of the five consecutive changes is positive. Thus the last point completes a strictly increasing run of six points. The trend and the limit crossing use overlapping observations, so their evidence cannot be multiplied as independent probabilities.
-/

theorem risingRun :
    (50 : ℝ) < 51 ∧ (51 : ℝ) < 51.5 ∧ (51.5 : ℝ) < 52 ∧
    (52 : ℝ) < 52.5 ∧ (52.5 : ℝ) < 54 := by
  norm_num

/-!
#### Average run length

For independent checks with constant signal probability $`p>0`, the waiting time $`T` to the first alarm has $`\Pr(T>k)=(1-p)^k`. Its mean is $`1/p`, obtained by summing the geometric tail. For the approximate rate $`0.0027`, this gives about $`370` checks. Overlapping trend rules invalidate the independence argument for the combined signal.
-/

/-!
Reading note. Choose baseline data deliberately and fix a response plan before monitoring. Repeated opportunities and additional rules can make a rare per-check event common over a long run.
-/

/-!
Exercise 17.7. Four chances to stop the line

Assume independent alarms with probability $`0.01` per inspection. Compute the chance of at least one alarm in four inspections and compare with the union bound.

Hint. Calculate the probability of four quiet inspections first, then compare its complement with the sum of alarm probabilities.

Solution. The probability of four quiet inspections is $`0.99^4`. Its complement is $`0.03940399`. The union bound $`4(0.01)=0.04` is slightly larger because the sum of the four marginal probabilities counts some joint outcomes more than once.
-/

theorem fourChances :
    (1 : ℝ) - 0.99 ^ 4 = 0.03940399 ∧
    (0.03940399 : ℝ) < 4 * 0.01 := by
  norm_num

/-!
Exercise 17.8. A one-sided run in either direction

For eight independent continuous observations with common median $`m`, suppose each side has probability $`1/2`. Compute the probability that all eight fall on the same side.

Hint. Separate the all-above and all-below events and calculate the probability of one specified direction.

Solution. The all-above event has probability $`(1/2)^8` and so does the all-below event. They are disjoint, giving total $`2(1/2)^8=1/128`. This calculation concerns one prespecified block of eight. Successive overlapping blocks share seven observations and require a different waiting-time calculation.
-/

theorem sameSide :
    (1 / 2 : ℝ) ^ 8 + (1 / 2 : ℝ) ^ 8 = 1 / 128 := by
  norm_num


/-!
#### Six means require five rises

Read the subgroup means in chronological order from subgroup 7 through subgroup 12. The five successive differences are 1, 0.5, 0.5, 0.5 and 1.5 mm. Every difference is positive. Requiring six positive differences would need seven observations, and the preceding step from 50.5 down to 50 mm would break that longer run.

#### A hundred opportunities to signal

At a per-check probability of 0.0027, the probability of at least one false alarm in 100 independent checks is one minus the hundredth power of 0.9973, about 0.237. The union bound gives 100·0.0027 = 0.27. It remains valid for dependent checks if each marginal probability stays at most 0.0027, even when multiplying quiet-check probabilities would be unjustified.

#### Two overlapping windows

In nine independent fair signs, consider the first eight and the last eight. Each window has probability 1/128 of having all signs agree. Both windows qualify together exactly when all nine signs agree, with probability 2/512 = 1/256. Inclusion and exclusion give 2/128 − 1/256 = 3/256 for at least one signal. Multiplying the marginal probabilities would understate their overlap.
-/

/-!
### 17.3 · Capability relative to specifications

A stable process can consistently produce unacceptable units. An unstable process can temporarily produce units well within specification. The first question concerns the distribution over time, the second the location of that distribution relative to external requirements.

For lower and upper specification limits $`L<U`, process mean $`\mu` and positive individual standard deviation $`\sigma`, define

$$`C_p=\frac{U-L}{6\sigma},\qquad C_{pk}=\min\!\left\{\frac{U-\mu}{3\sigma}, \frac{\mu-L}{3\sigma}\right\}.`

The first compares the permitted width with a six-standard-deviation span. The second uses the nearer limit and can be negative when the mean falls outside the specification. If $`\mu` is the midpoint, the two indices agree. Moving the mean off center reduces $`C_{pk}` even when the variability is unchanged.

Under a stable normal model, the fraction outside specification is

$$`\Phi((L-\mu)/\sigma)+1-\Phi((U-\mu)/\sigma).`

The two tail areas can be very unequal. Without a credible tail model, capability indices alone do not determine the nonconforming fraction. Inspect the distribution and consider uncertainty in the estimated spread. A changing process may make any single long-run fraction misleading.

Use the spread of individual units for an individual specification. Substituting $`\sigma/\sqrt n` would make the process appear more capable merely by measuring larger subgroups. The customer still receives one spacer at a time.
-/

/-!
Theorem 17.9. The penalty for drifting off center

For $`\sigma>0`, prove that $`C_{pk}` equals $`C_p-|\mu-(L+U)/2|/(3\sigma)`.

Proof. If the mean is at or above the midpoint, the nearer upper limit has signed distance $`U-\mu`. This is half the specification width minus the positive displacement. Below the midpoint the nearer lower limit gives $`\mu-L` and the displacement changes sign. Divide both expressions by $`3\sigma` to get the same absolute-value formula.
-/

theorem capabilityPenalty (L U μ σ : ℝ) (hs : 0 < σ) :
    min ((U - μ) / (3 * σ)) ((μ - L) / (3 * σ)) =
      (U - L) / (6 * σ) - |μ - (L + U) / 2| / (3 * σ) := by
  have hd : 0 < 3 * σ := by positivity
  rcases le_total ((L + U) / 2) μ with h | h
  · rw [min_eq_left (div_le_div_of_nonneg_right (by linarith) hd.le),
        abs_of_nonneg (by linarith : 0 ≤ μ - (L + U) / 2)]
    ring
  · rw [min_eq_right (div_le_div_of_nonneg_right (by linarith) hd.le),
        abs_of_nonpos (by linarith : μ - (L + U) / 2 ≤ 0)]
    ring

/-!
Example 17.10. Baseline and a hypothetical new process

Calculate both capability indices for the stable historical spacer process. Suppose a later stable study establishes a new mean of $`54` mm at the same spread. Find the new $`C_{pk}`.

Solution. The permitted width is $`16` mm and $`6\sigma=12` mm, giving $`C_p=4/3`. With the old center the nearer distance was $`8` mm, so $`C_{pk}=8/6=4/3`. With the new center the upper distance is $`4` mm and $`C_{pk}=2/3`. The single high subgroup alone would be insufficient to establish this new stable baseline.
-/

theorem spacerCapability :
    (58 - 42 : ℝ) / (6 * 2) = 4 / 3 ∧
    min ((58 - 50 : ℝ) / 6) ((50 - 42) / 6) = 4 / 3 ∧
    min ((58 - 54 : ℝ) / 6) ((54 - 42) / 6) = 2 / 3 := by
  norm_num [min_def]

/-!
#### One-sided requirements

For a maximum permitted delay $`U`, only the upper distance $`(U-\mu)/(3\sigma)` may be relevant. Inventing a lower specification can obscure the intended criterion. Any numerical threshold for acceptability must come from the application and its tolerance for failures.
-/

/-!
Reading note. Capability compares individual variation with external limits. The midpoint maximizes $`C_{pk}` for a fixed spread, and displacement reduces capability by an explicit amount.
-/

/-!
Exercise 17.11. Centers meeting a capability target

For a target $`k` and $`\sigma>0`, prove that $`C_{pk}\ge k` exactly when $`L+3k\sigma\le\mu\le U-3k\sigma`.

Hint. Replace the lower bound on the minimum by two simultaneous inequalities and clear the positive scale.

Solution. A minimum reaches a target only if both of its arguments do. Multiplying both inequalities by $`3\sigma` preserves order. Moving the other terms to the appropriate side gives the two limits on the mean. If these limits cross, recentering alone cannot achieve the target.
-/

theorem allowedCenters (L U μ σ k : ℝ) (hs : 0 < σ) :
    k ≤ min ((U - μ) / (3 * σ)) ((μ - L) / (3 * σ)) ↔
      L + 3 * k * σ ≤ μ ∧ μ ≤ U - 3 * k * σ := by
  have hd : 0 < 3 * σ := by positivity
  rw [le_min_iff, le_div_iff₀ hd, le_div_iff₀ hd]
  constructor <;> rintro ⟨h, g⟩ <;> constructor <;> linarith

/-!
Exercise 17.12. Feasible centers on the spacer line

Find every mean meeting $`C_{pk}\ge1` for the spacer limits and $`\sigma=2` mm.

Hint. Insert the spacer specification limits into the two inequalities from the preceding exercise before solving for the mean.

Solution. Each specification must be at least $`3\sigma=6` mm from the mean. The lower restriction gives $`\mu\ge42+6=48`. The upper one gives $`\mu\le58-6=52`. Both endpoints are included because the capability requirement is weak.
-/

theorem spacerCenters (μ : ℝ) :
    1 ≤ min ((58 - μ) / (3 * 2)) ((μ - 42) / (3 * 2)) ↔
      48 ≤ μ ∧ μ ≤ 52 := by
  rw [allowedCenters _ _ _ _ _ (by norm_num)]
  norm_num


/-!
#### The nearer specification limit

With limits 42 and 58 mm, the midpoint 50 mm lies eight millimeters from either boundary. Moving to 54 leaves only four millimeters before the upper limit. Moving farther to 60 makes the signed upper margin −2 mm and Cpk negative. The capability interpretation requires ordered limits and a stable process whose individual spread can be estimated.

#### Can recentering alone succeed?

An acceptable center exists exactly when L + 3kσ ≤ U − 3kσ. Rearrangement gives 6kσ ≤ U−L, or k ≤ Cp. At σ = 2 mm and k = 1.5 the spacer limits require a mean at least 51 and at most 49 mm. There is no such mean. Reducing the spread to at most 16/9 mm restores feasibility.
-/

/-!
### 17.4 · Charts for a proportion nonconforming

For each inspection period $`i`, record the number of units examined $`n_i>0` and the number classified as nonconforming $`x_i`. A $`p` chart plots $`h_i=x_i/n_i`. Each unit receives one binary classification, even if it has several defects.

Under a stable binomial model with nonconforming probability $`p`, the standard deviation of $`h_i` is $`s_i=\sqrt{p(1-p)/n_i}`. For a fixed baseline rate $`p_0` use

$$`\mathrm{LCL}_i=\max(0,p_0-3s_i),\qquad \mathrm{UCL}_i=\min(1,p_0+3s_i),`

where $`s_i` is evaluated at $`p_0`. Varying sample sizes produce varying limits. To estimate a common baseline, pool the counts and divide by the total inspected. An unweighted average of period rates gives a small period the same influence as a large one.

The normal interpretation of three standard deviations can be poor for rare events. With small expected counts, compute the actual alarm probability from binomial tails. If the upper threshold is $`u`, strict crossing occurs at the first integer count greater than $`n_i u`. This makes small changes in the limit consequential near integer boundaries.

The binomial model assumes independent classifications at a common probability. Shared material lots, changing inspectors or clustered failures can inflate variability. Compare observed between-period scatter with the model before concluding that each excursion indicates a new special cause.
-/

/-!
Theorem 17.13. Clipping limits preserves decisions

For an observed rate $`x\in[0,1]` and raw limits $`l,u`, prove that strict crossing of either clipped limit occurs exactly when a raw limit is crossed.

Proof. The inequality $`x<\max(0,l)` means $`x<0` or $`x<l`. The first possibility is impossible. Similarly, $`\min(1,u)<x` means $`1<x` or $`u<x`, and the first possibility is again impossible. Thus clipping makes the plot respect the scale without changing the decision.
-/

theorem clippedLimits (x l u : ℝ) (hl : 0 ≤ x) (hu : x ≤ 1) :
    (x < max 0 l ∨ min 1 u < x) ↔ (x < l ∨ u < x) := by
  simp [not_lt.mpr hl, not_lt.mpr hu]

/-!
Example 17.14. A chart with an integer boundary

With baseline nonconforming rate $`0.1` and $`100` inspected units, find the standard deviation and control limits. Compare $`19` and $`20` nonconforming units.

Solution. The variance is $`0.1(0.9)/100=0.0009`, giving standard deviation $`0.03`. The limits are $`0.01` and $`0.19`. Exactly $`19` failures land on the upper boundary, so they do not trigger this strict rule. With $`20` failures the observed rate $`0.20` lies beyond that boundary.
-/

theorem rateChart :
    Real.sqrt (0.1 * 0.9 / 100) = 0.03 ∧
    (0.1 : ℝ) - 3 * 0.03 = 0.01 ∧ (0.1 : ℝ) + 3 * 0.03 = 0.19 ∧
    (19 : ℝ) / 100 = 0.19 ∧ (0.19 : ℝ) < 20 / 100 := by
  constructor
  · exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2
      (by norm_num)
  · norm_num

/-!
#### Overdispersion from changing rates

If the probability itself varies from period to period, the variance of a subgroup fraction can exceed the binomial prediction. For a random period rate $`P` with mean $`p` and variance $`v`, conditional independence within each period gives unconditional variance $`p(1-p)/n+(1-1/n)v`. Increasing the subgroup size cannot remove the second source of variability.
-/

/-!
Reading note. Pool counts when learning a common baseline, scale limits by subgroup size and state the boundary convention. Near the edges of the probability scale, examine the discrete tail probability directly.
-/

/-!
Exercise 17.15. The denominator matters

The first period has $`1` nonconforming unit among $`10`. The next has $`9` among $`190`. Compute the pooled rate and compare it with the unweighted average of the two rates.

Hint. Combine the two failure counts and both inspection totals separately before comparing with equal period weights.

Solution. The pooled rate is $`10/200=0.05`. Averaging the two fractions gives $`(1/10+9/190)/2=7/95`, which exceeds $`0.05`. The smaller period has the higher rate, so giving the two periods equal weight increases its influence.
-/

theorem unequalPeriods :
    ((1 : ℝ) + 9) / (10 + 190) = 0.05 ∧
    ((1 : ℝ) / 10 + 9 / 190) / 2 = 7 / 95 ∧
    (0.05 : ℝ) < 7 / 95 := by
  norm_num

/-!
Exercise 17.16. Computing the alarm from counts

Let $`n>0` and $`u` be an upper limit. Prove $`u<x/n` exactly when $`nu<x`. For $`u=0.073` and $`n=80`, verify that five failures remain below the limit and six cross it.

Hint. Clear the positive inspection count and locate the resulting threshold between consecutive whole failure counts.

Solution. Multiply the rate comparison by $`n` to get the count comparison. Here $`nu=5.84`, which lies between five and six. The smallest integer count that crosses is therefore six. This method avoids rounding the plotted rate before comparing it with the limit.
-/

theorem countAlarm (u x n : ℝ) (hn : 0 < n) :
    (u < x / n ↔ n * u < x) ∧
    (5 : ℝ) / 80 < 0.073 ∧ (0.073 : ℝ) < 6 / 80 := by
  rw [lt_div_iff₀ hn, mul_comm u]
  norm_num


/-!
#### Converting a rate limit to a count

For n inspected units and upper limit u, the first signaling count is floor(nu) + 1. Here floor(nu) is the largest integer no greater than nu. At u = 1 a signal would require n+1 failures, an impossible outcome. Estimating the baseline rate from earlier inspections adds uncertainty because a new baseline sample can change the limits.

#### Calculating the actual alarm probability

For 100 independent classifications with nonconforming probability 0.1, the strict limits signal at zero failures or at least twenty. Adding those two binomial probabilities gives approximately 0.002005. Clipping a negative lower limit to zero preserves a strict decision for every attainable count. With an inclusive rule the same change would create a new alarm at zero.
-/

/-!
### Chapter review

When a chart signals, ask whether the measurement system, subgroup structure or process itself has changed. A model of common variation determines both the limits and their interpretation. These final exercises examine two ways the design affects the operating characteristics of a chart.
-/

/-!
Exercise 17.17. A variance floor under changing conditions

Assume the conditional binomial model with a random period rate of mean $`p` and variance $`v`. Given $`E[P(1-P)]=p(1-p)-v`, prove that the sum of the expected conditional variance and the variance of the conditional mean equals $`p(1-p)/n+(1-1/n)v` for $`n>0`. Show it is at least $`v` when $`v\le p(1-p)`.

Hint. Divide the expected conditional Bernoulli variance by n, add the period variance and isolate the excess above v.

Solution. The two components in the variance decomposition are $`[p(1-p)-v]/n` and $`v`. Expanding and grouping the two terms containing $`v` proves the formula. The first component is nonnegative by the bound on $`v`, giving the lower bound. More observations within a period cannot compensate for uncontrolled changes between periods.
-/

theorem varianceFloor (p v n : ℝ) (hn : 0 < n) (hv : v ≤ p * (1 - p)) :
    (p * (1 - p) - v) / n + v =
      p * (1 - p) / n + (1 - 1 / n) * v ∧
    v ≤ (p * (1 - p) - v) / n + v := by
  constructor
  · ring
  · exact le_add_of_nonneg_left (div_nonneg (sub_nonneg.mpr hv) hn.le)

/-!
Exercise 17.18. Planning for a specified shift

Suppose the mean shifts upward by $`\delta>0`. Show that the new expected subgroup mean lies strictly above the old upper limit exactly when $`n>(3\sigma/\delta)^2` for $`\sigma,n>0`. Evaluate the bound for $`\delta=2` and $`\sigma=2` mm.

Hint. Subtract the old center from the shifted mean and the upper limit, then check positivity before squaring.

Solution. Cancel the old center. The remaining comparison $`3\sigma/\sqrt n<\delta` is equivalent to $`3\sigma/\delta<\sqrt n` because both denominators are positive. Square the positive sides. At the stated parameters the threshold is $`9`, so the smallest integer size is $`10`. This condition concerns the expected point. A random subgroup can still land inside the limits.
-/

theorem shiftPlanning (m δ σ n : ℝ)
    (hd : 0 < δ) (hs : 0 < σ) (hn : 0 < n) :
    (m + 3 * σ / Real.sqrt n < m + δ ↔ (3 * σ / δ) ^ 2 < n) ∧
    ((3 : ℝ) * 2 / 2) ^ 2 = 9 := by
  refine ⟨?_, by norm_num⟩
  have hp : 0 ≤ 3 * σ / δ := by positivity
  have h := sq_lt_sq₀ hp (Real.sqrt_nonneg n)
  rw [Real.sq_sqrt hn.le, div_lt_iff₀ hd, mul_comm _ δ] at h
  rw [add_lt_add_iff_left, div_lt_iff₀ (Real.sqrt_pos.mpr hn)]
  exact h.symm

/-!
Example 17.19. Keeping the time of an alarm

Which one-based index signals on the spacer line when the limits are 47 and 53 millimeters?

Solution. Double all observations and limits to use integer arithmetic. Pair each value with an index starting at one. Strict comparison leaves the pair consisting of 108 and 12, so the twelfth subgroup is the only signal. The index is retained even if a measurement occurs twice.
-/

theorem alarmLocation :
    let data : List ℕ := [98,101,99,102,98,101,100,102,103,104,105,108]
    (data.zipIdx 1).filter (fun u => decide (u.1 < 94 ∨ 106 < u.1)) =
      [(108,12)] := by
  decide

/-!
Lemma 17.20. The smallest feasible integer

In the shift design of Exercise 17.18 the strict lower bound nine gives smallest feasible subgroup size ten.

Proof. Ten exceeds nine. Every natural number strictly above nine is at least the successor of nine. Equality at nine is insufficient because the chart uses strict crossings.
-/

theorem smallestShiftGroup :
    9 < (10 : ℕ) ∧ ∀ n : ℕ, 9 < n → 10 ≤ n := by
  exact ⟨by decide, fun _ h => h⟩


/-!
#### Which population receives equal weight?

Selecting a unit uniformly from all 200 inspections gives weights 10/200 and 190/200 to the two periods. The weighted average (10/200)(1/10) + (190/200)(9/190) equals 0.05. Selecting a period uniformly first and a unit uniformly within it gives 7/95. Both values are valid for their respective selection rules.

#### What a crossing in expectation means

Since E(P²) = v + p², subtracting it from E(P) gives E\[P(1−P)\] = p(1−p)−v. With independent Normal readings and an upward mean shift δ, standardizing the old upper limit under the new mean gives upper alarm probability Φ(δ√n/σ−3). At δ = σ = 2, the smallest integer greater than nine is ten. The chance of signaling is then only about 0.564.
-/

end C17

/-!
## Further reading and reference

 * [Four data laboratories · 237](books/Statistics.pdf#page=237)
 * [Sampling and testing laboratory · 238](books/Statistics.pdf#page=238)
 * [Models laboratory · 239](books/Statistics.pdf#page=239)
 * [Resampling and monitoring laboratory · 240](books/Statistics.pdf#page=240)
 * [Choosing a procedure · 241](books/Statistics.pdf#page=241)
 * [Probability and critical-value tables · 242](books/Statistics.pdf#page=242)
 * [Student and chi-square quantiles · 243](books/Statistics.pdf#page=243)
 * [F quantiles · 244](books/Statistics.pdf#page=244)
 * [Exercise and solution directory · 245](books/Statistics.pdf#page=245)
 * [Subject index · 250](books/Statistics.pdf#page=250)
 * [Sources, data and verification · 252](books/Statistics.pdf#page=252)

### Field notes

[Field notes in print](books/Statistics.pdf#page=253)

#### Reproducing the deadline decision

In the laboratory source directory, run “python -m pip install -r requirements.txt” and then “python labs.py”. The first four cases use data/C01.csv through data/C04.csv. In the first file, compare the count strictly below ten with the count at most ten. The required 90% of twelve jobs rounds up to eleven. The single job at ten minutes changes whether the service meets its promise.

#### Checking the numerical reference law

For the binomial count, standardizing 23 and 23.5 gives (23−20)/4 = 0.75 and (23.5−20)/4 = 0.875. The Normal CDF at those inputs is about 0.773373 and 0.809213. For the firmware comparison the unrounded equality is X² = z² = 200/21. Squaring a standard Normal variable gives the one-degree chi-square law, explaining the matching two-sided and upper-tail calculations.

#### Changing the prediction target

At the central dial setting the common multiplier 3.182446 acts on standard errors √(4/15) for the mean and √(8/5) for one reading. Their ratio, future reading to mean, is √6. A different target also changes the material comparison. Weighting the two changes equally gives zero, while a production mix with 75% material A gives 0.75·2 + 0.25·(−2) = 1.

#### How large is the simulation discrepancy?

The default NumPy random generator with seed 216 draws 27,000 independent triples with replacement. The reported empirical variance uses divisor 27,000. The Monte Carlo standard error of their average mean is √((26/9)/27000) ≈ 0.0103, so the observed deviation of about 0.0245 is roughly 2.4 such errors. Reusing the seed reproduces this particular deviation. Independent seeds reveal its variation.

#### When the design changes the method

For adjustment, check the design matrix rank in Section 11.1. Interpret an interaction in Section 13.1 and test it with replication in Section 13.2. For ranks use Section 15.1 for two independent groups, 15.2 for pairs and 15.3 for several independent groups. Before choosing bootstrap endpoints in Section 16.4, identify the independent unit to resample.

#### Reading both tails from a single entry

At row 1.9 and column .06 the entry is 0.9750. Thus the upper tail at 1.96 and the lower tail at −1.96 are each about 0.0250. The central area between these two cutoffs is about 0.9500. For a very small upper tail, evaluate the survival function directly to avoid subtracting a rounded value from one.

#### Same row, different distributions

At three degrees of freedom the Student column .975 gives 3.182 for a central 95% interval, while the chi-square column .95 gives 7.815 for an upper 5% test. A Welch calculation can yield fractional degrees. For 7.5 degrees, evaluating the Student quantile at probability 0.975 in software gives approximately 2.333, between the entries for seven and eight.

#### Exchanging numerator and denominator

The coating test uses column 2 and row 6, giving 5.14 for the upper 5% cutoff. A two-sided 5% variance-ratio test needs the 0.025 and 0.975 quantiles. The reciprocal of an F variable exchanges its two degrees of freedom. Thus the lower cutoff is one divided by the 0.975 quantile with the degrees swapped. Obtain these quantiles separately with a numerical inverse CDF.

#### Finding a first exercise

Theorem 1.1 and Example 1.2 precede Exercise 1.3, so the first problem in the question-only Statistics practice booklet is numbered 1.3. Follow its directory entry to the worked solution. Before opening it, decide which histogram quantity should survive merging bins. The preserved quantity is their combined area, obtained by adding the two original areas.

#### A sequence of proof exercises

Start with Exercise 4.16 and isolate the terms whose squared deviation reaches the threshold. In Exercise 5.11 let the resulting upper bound shrink with sample size. Exercise 6.17 adds a bounded calibration bias that need not shrink. For a second route, prove the degrees-of-freedom bound in Exercise 7.7 and compare the two standard errors in Exercise 7.8.

#### Following a rate or a slope

Exercise 8.10 writes a pooled proportion as a weighted mean. Exercise 9.7 recovers the signed difference from one residual, and Exercise 9.8 recovers it from four counts. For a design challenge compare Exercises 10.10 and 11.10. A fixed input and two locked predictors each allow different coefficients to produce exactly the same observed fits.

#### Contrasts, intervals and exact tails

Exercises 12.9 and 13.9 express variation as weighted squared contrasts. In Exercise 14.10 the challenge is to certify an interval endpoint without rounding logarithms. Exercise 14.11 then distinguishes the common conditional odds ratio from the marginal one. Finish with Exercise 15.14, where finite enumeration and a rank-exchange argument explain the same extreme tail.

#### A capstone on attainable probabilities

Use Exercises 16.20 and 16.22 to find the smallest reported probability for a fixed simulation budget. Compare it with the chance of at least one alarm in Exercises 17.7 and 17.8. For a computational check, use laboratory C16 to recover the interval in Exercise 16.21 and C17 to locate the first alarm. Exercise 17.11 characterizes centers meeting a capability target.

#### From additivity to fixed margins

Additivity in Section 13.1 and degrees of freedom in Section 13.2 describe complementary aspects of a factorial fit. Calibration of probabilities appears in Section 14.2. The bias-corrected and accelerated interval, abbreviated BCa, appears in Section 16.4. For fixed margins and Fisher’s exact test see Section 9.2. Exchangeability connects the label assignments in Sections 15.1 and 16.5.

#### From matched pairs to zero differences

For matched pairs, Section 7.1 analyzes the mean difference and Section 15.2 uses signed ranks. Exercise 15.7 shows how removing a zero difference affects the ranks. For logistic regression, see separation in Section 14.1 and noncollapsibility in Exercise 14.11. The Tukey–Kramer comparison for unequal group sizes appears in Section 12.2.

#### Reading a verification record

At the repository root, run “lake build MathBooks.Statistics” using the pinned toolchain. Find the item in the proof index and compare its full hypotheses and conclusion with the printed argument. Section 7.4 derives the reference laws for independent Gaussian samples. Check the sampling assumptions before interpreting a tabulated cutoff.
-/

end MathBooks.Statistics
