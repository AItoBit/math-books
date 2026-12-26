import Std

namespace MathBooks.Statistics

/-!
# Statistics with Lean 4

Year 1 · Semester 1 · 200 pages · [Open book](books/Statistics.pdf#page=1)

 * [Contents · 2](books/Statistics.pdf#page=2)
 * [How to study a statistical claim · 3](books/Statistics.pdf#page=3)
 * [Notation and the language of Lean · 4](books/Statistics.pdf#page=4)
 * [A guided proof · 5](books/Statistics.pdf#page=5)
-/

/-!
## 1. Distributions and measurement

[Read pages 6–16](books/Statistics.pdf#page=6) · [Practice](MathBooks/StatisticsPractice/?chapter=1)

 * [1.1 Reading a distribution from a graph · 7](books/Statistics.pdf#page=7)
 * [1.2 Center, spread and resistance · 10](books/Statistics.pdf#page=10)
 * [1.3 Density curves and the normal model · 13](books/Statistics.pdf#page=13)
 * [Chapter 1 exercises · 15](books/Statistics.pdf#page=15)

The twelve waits on page 7 answer two different questions about the
laboratory. Count a wait of exactly ten minutes as meeting the promise,
then compare that count with the mean. The last two histogram bins each
contain one job. Spreading the same mass over fifteen minutes instead of
five divides the height by three while preserving the area.
-/

def waits : List Nat := [2, 3, 3, 4, 5, 5, 6, 7, 8, 9, 10, 26]

def waitDensity (lo hi : Nat) : Rat :=
  let jobs := waits.filter (fun t => lo ≤ t && t < hi)
  (jobs.length : Rat) / (waits.length * (hi - lo) : Nat)

theorem laboratorySummary :
    (waits.sum : Rat) / waits.length = 22 / 3 ∧
    (waits.filter (· ≤ 10)).length = 11 ∧
    waitDensity 10 15 = 3 * waitDensity 15 30 ∧
    waitDensity 15 30 * 15 = 1 / 12 := by
  decide +kernel

/-!
## 2. Relationships between variables

[Read pages 17–34](books/Statistics.pdf#page=17) · [Practice](MathBooks/StatisticsPractice/?chapter=2)

 * [2.1 Scatterplots and local patterns · 18](books/Statistics.pdf#page=18)
 * [2.2 Correlation and its limits · 20](books/Statistics.pdf#page=20)
 * [2.3 Least squares and prediction · 23](books/Statistics.pdf#page=23)
 * [2.4 When a line misleads · 26](books/Statistics.pdf#page=26)
 * [2.5 Two-way tables and reversals · 28](books/Statistics.pdf#page=28)
 * [2.6 From association to a causal question · 31](books/Statistics.pdf#page=31)
 * [Chapter 2 exercises · 33](books/Statistics.pdf#page=33)

Rebuild the fitted line in Example 2.11 on page 24 from the paired runs
on page 18. Center the batch sizes at three and the times at eight. The
slope divides the sum of cross products by the sum of squared deviations
in size. For four hundred records the observed time falls below the
prediction, so the signed residual is negative.
-/

def batchRuns : List (Rat × Rat) := [(1, 4), (2, 5), (3, 9), (4, 8), (5, 14)]

theorem benchmarkResidual :
    let xx : Rat := (batchRuns.map (fun p => (p.1 - 3) ^ 2)).sum
    let xy := (batchRuns.map (fun p => (p.1 - 3) * (p.2 - 8))).sum
    let slope := xy / xx
    let predict := fun x : Rat => 8 + slope * (x - 3)
    xx = 10 ∧ xy = 23 ∧ predict 4 = 103 / 10 ∧ 8 - predict 4 = -23 / 10 := by
  decide +kernel

/-!
## 3. Designing a study

[Read pages 35–47](books/Statistics.pdf#page=35) · [Practice](MathBooks/StatisticsPractice/?chapter=3)

 * [3.1 Experiments and random assignment · 36](books/Statistics.pdf#page=36)
 * [3.2 Samples and populations · 38](books/Statistics.pdf#page=38)
 * [3.3 What varies across samples · 41](books/Statistics.pdf#page=41)
 * [3.4 Ethics, consent and disclosure · 44](books/Statistics.pdf#page=44)
 * [Chapter 3 exercises · 46](books/Statistics.pdf#page=46)

Example 3.2 on page 37 assigns the new interface to one of two assistants
by a fair coin. Each possible observation contrasts different assistants.
Averaging over the two assignments puts each new time and each old time
into the calculation once. The identity works for any four rational
times, even if a single observed contrast suggests harm.
-/

theorem fairAssignment (oldA newA oldB newB : Rat) :
    ((newA - oldB) + (newB - oldA)) / 2 =
    ((newA - oldA) + (newB - oldB)) / 2 := by
  congr 1
  grind

theorem pilotContrasts :
    let a : Rat := 10 - 22
    let b : Rat := 20 - 14
    let effect := (a + b) / 2
    a < 0 ∧ 0 < b ∧ effect = -3 ∧
      ((a - effect) ^ 2 + (b - effect) ^ 2) / 2 = 81 := by
  decide +kernel

/-!
## 4. Probability and random variation

[Read pages 48–59](books/Statistics.pdf#page=48) · [Practice](MathBooks/StatisticsPractice/?chapter=4)

 * [4.1 Randomness and repeated trials · 49](books/Statistics.pdf#page=49)
 * [4.2 Building a probability model · 51](books/Statistics.pdf#page=51)
 * [4.3 Random variables and their distributions · 53](books/Statistics.pdf#page=53)
 * [4.4 Expectation, variance and concentration · 55](books/Statistics.pdf#page=55)
 * [4.5 Conditioning, trees and Bayes' rule · 57](books/Statistics.pdf#page=57)
 * [Chapter 4 exercises · 59](books/Statistics.pdf#page=59)

Example 4.18 on page 58 counts 90 detections among 100 defective parts.
For a technician deciding what an alarm means, the denominator includes
the 495 alarms from sound parts. Compute the alarm probability by weighting
the two conditional alarm rates by the prevalence of each kind of part.
Dividing the true alarm probability by this total recovers the fraction
of alarms that identify a defect.
-/

theorem sensorConditioning :
    let prevalence : Rat := 100 / 10000
    let sensitivity : Rat := 90 / 100
    let falseRate : Rat := 495 / 9900
    let alarm := prevalence * sensitivity + (1 - prevalence) * falseRate
    sensitivity = 9 / 10 ∧ alarm = 585 / 10000 ∧
      prevalence * sensitivity / alarm = 2 / 13 := by
  decide +kernel

/-!
## 5. Sampling distributions

[Read pages 60–68](books/Statistics.pdf#page=60) · [Practice](MathBooks/StatisticsPractice/?chapter=5)

 * [5.1 Counts and sample proportions · 61](books/Statistics.pdf#page=61)
 * [5.2 How a sample mean varies · 65](books/Statistics.pdf#page=65)
 * [Chapter 5 exercises · 67](books/Statistics.pdf#page=67)

In Example 5.9 on page 66 the sixteen readings share one machine.
The variance of their sum contains sixteen individual variances and
one covariance for each ordered pair of distinct readings. Dividing by
the squared sample size leaves all nine units of shared variance in
the average. Ignoring dependence would give a much smaller estimate.
-/

def meanVariance (n v c : Rat) : Rat :=
  (n * v + n * (n - 1) * c) / n ^ 2

theorem repeatedMachine :
    meanVariance 16 25 9 = 9 + (25 - 9) / 16 ∧
    meanVariance 16 25 9 = 10 ∧
    meanVariance 16 25 0 = 25 / 16 ∧
    meanVariance 16 25 0 < meanVariance 16 25 9 := by
  decide +kernel

/-!
## 6. Confidence, tests and decisions

[Read pages 69–80](books/Statistics.pdf#page=69) · [Practice](MathBooks/StatisticsPractice/?chapter=6)

 * [6.1 Estimating with confidence · 70](books/Statistics.pdf#page=70)
 * [6.2 Testing a proposed value · 72](books/Statistics.pdf#page=72)
 * [6.3 What a small p-value leaves unresolved · 75](books/Statistics.pdf#page=75)
 * [6.4 Power and the cost of a decision · 77](books/Statistics.pdf#page=77)
 * [Chapter 6 exercises · 79](books/Statistics.pdf#page=79)

The clock sample in Example 6.2 on page 71 has one hundred independent
observations. Its standard error is four tenths of a millisecond.
Keep the rounded critical value as an exact fraction and compute both
endpoints. Zero falls outside this interval for the mean. Whether the
estimated error matters to a customer requires a separate tolerance.
-/

theorem calibrationInterval :
    let estimate : Rat := 12 / 10
    let margin : Rat := (196 / 100) * (4 / 10)
    let lower := estimate - margin
    let upper := estimate + margin
    lower = 416 / 1000 ∧ upper = 1984 / 1000 ∧ 0 < lower ∧
      (lower + upper) / 2 = estimate := by
  decide +kernel

/-!
## 7. Comparing means and spreads

[Read pages 81–91](books/Statistics.pdf#page=81) · [Practice](MathBooks/StatisticsPractice/?chapter=7)

 * [7.1 One mean and matched pairs · 82](books/Statistics.pdf#page=82)
 * [7.2 Independent groups and the Welch procedure · 85](books/Statistics.pdf#page=85)
 * [7.3 Spread, robustness and planning · 88](books/Statistics.pdf#page=88)
 * [Chapter 7 exercises · 90](books/Statistics.pdf#page=90)

In Example 7.2 on page 83 the five devices provide five paired reductions.
Use the ordered pairs of reductions from Theorem 7.1 to reconstruct their
sample variance. Terms on the diagonal vanish, and every unordered pair
appears twice. The variance of the mean divides this estimate by five
once more before the comparison with the squared Student cutoff.
-/

def pairSpread (xs : List Int) : Int :=
  (xs.flatMap fun x => xs.map fun y => (x - y) ^ 2).sum

theorem schedulerComparison :
    let reductions : List Int := [1, 2, 2, 3, 2]
    let m : Rat := (reductions.sum : Rat) / reductions.length
    let variance : Rat := (pairSpread reductions : Rat) / (2 * 5 * 4)
    let squared := m ^ 2 / (variance / 5)
    m = 2 ∧ variance = 1 / 2 ∧ squared = 40 ∧
      (2776 / 1000 : Rat) ^ 2 < squared := by
  decide +kernel

/-!
## 8. Estimating success rates

[Read pages 92–98](books/Statistics.pdf#page=92) · [Practice](MathBooks/StatisticsPractice/?chapter=8)

 * [8.1 One binary outcome · 93](books/Statistics.pdf#page=93)
 * [8.2 Absolute and relative differences · 95](books/Statistics.pdf#page=95)
 * [Chapter 8 exercises · 97](books/Statistics.pdf#page=97)

Example 8.6 on page 96 compares two groups of one hundred devices.
For an interval, estimate each group's variance from its own pass rate.
A score test of equal rates instead uses the common rate fitted under
that hypothesis. The same observed gap of twenty percentage points
therefore enters two calculations with different denominators.
-/

def passVariance (p : Rat) : Rat := p * (1 - p) / 100

def firmwareScoreSquared : Rat :=
  let pooled : Rat := (80 + 60) / 200
  (80 / 100 - 60 / 100 : Rat) ^ 2 / (2 * passVariance pooled)

theorem firmwareComparison :
    passVariance (80 / 100) + passVariance (60 / 100) = 4 / 1000 ∧
    2 * passVariance (140 / 200) = 42 / 10000 ∧
    firmwareScoreSquared = 200 / 21 ∧ (196 / 100 : Rat) ^ 2 < firmwareScoreSquared := by
  decide +kernel

/-!
## 9. Counts, independence and fit

[Read pages 99–110](books/Statistics.pdf#page=99) · [Practice](MathBooks/StatisticsPractice/?chapter=9)

 * [9.1 Testing a relationship between categories · 100](books/Statistics.pdf#page=100)
 * [9.2 How the sampling model enters a table · 103](books/Statistics.pdf#page=103)
 * [9.3 Goodness of fit for a single distribution · 106](books/Statistics.pdf#page=106)
 * [Chapter 9 exercises · 109](books/Statistics.pdf#page=109)

Example 9.2 on page 101 puts the same firmware results into a contingency
table. Under independence each row expects seventy passes and thirty
failures. Each discrepancy has magnitude ten, so the smaller expected
count gives the failure column more weight. The four contributions
together reproduce the squared score statistic from Chapter 8.
-/

def pearsonCell (observed expected : Rat) : Rat :=
  (observed - expected) ^ 2 / expected

theorem firmwareTableAgreement :
    let passes := pearsonCell 80 70 + pearsonCell 60 70
    let failures := pearsonCell 20 30 + pearsonCell 40 30
    passes < failures ∧ passes + failures = 200 / 21 ∧
      passes + failures = firmwareScoreSquared := by
  decide +kernel

/-!
## 10. Regression inference and prediction

[Read pages 111–118](books/Statistics.pdf#page=111) · [Practice](MathBooks/StatisticsPractice/?chapter=10)

 * [10.1 Fitting a line and quantifying uncertainty · 112](books/Statistics.pdf#page=112)
 * [10.2 Decomposing variation and testing a slope · 116](books/Statistics.pdf#page=116)
 * [Chapter 10 exercises · 118](books/Statistics.pdf#page=118)

Example 10.2 on page 114 gives a calibration line for five readings.
Write a proposed fit in terms of its height at the central setting and
its slope. The identity separates a fixed residual cost of four from
two squared penalties. Setting the center height to fourteen and the
slope to two makes both penalties vanish.
-/

def benchError (height slope : Rat) : Rat :=
  (11 - (height - 2 * slope)) ^ 2 + (11 - (height - slope)) ^ 2 +
  (14 - height) ^ 2 + (15 - (height + slope)) ^ 2 +
  (19 - (height + 2 * slope)) ^ 2

theorem benchCosts (height slope : Rat) :
    benchError height slope =
      4 + 5 * (height - 14) ^ 2 + 10 * (slope - 2) ^ 2 := by
  unfold benchError
  grind

theorem benchMinimum (height slope : Rat) :
    benchError 14 2 ≤ benchError height slope := by
  rw [benchCosts, benchCosts]
  have h : 0 ≤ (height - 14) ^ 2 := Lean.Grind.OrderedRing.sq_nonneg
  have s : 0 ≤ (slope - 2) ^ 2 := Lean.Grind.OrderedRing.sq_nonneg
  grind

/-!
## 11. Multiple regression

[Read pages 119–125](books/Statistics.pdf#page=119) · [Practice](MathBooks/StatisticsPractice/?chapter=11)

 * [11.1 Partial slopes and model comparisons · 120](books/Statistics.pdf#page=120)
 * [11.2 A throughput experiment · 122](books/Statistics.pdf#page=122)
 * [Chapter 11 exercises · 124](books/Statistics.pdf#page=124)

In Example 11.6 on page 123, compare the eight observed throughputs with
the grand mean and then with predictions from the two switches. Adding
two slopes uses two degrees of freedom and leaves five for estimating
noise. The reduction in squared error per added slope is compared with
the residual mean square of the additive model.
-/

def switchRuns : List (Int × Int) :=
  [(15, 15), (17, 15), (17, 19), (19, 19), (19, 21), (21, 21), (25, 25), (27, 25)]

theorem switchImprovement :
    let constant : Int := (switchRuns.map (fun p => (p.1 - 20) ^ 2)).sum
    let additive : Int := (switchRuns.map (fun p => (p.1 - p.2) ^ 2)).sum
    let gain : Rat := ((constant - additive : Int) : Rat) / 2
    constant = 120 ∧ additive = 16 ∧ gain / ((additive : Rat) / 5) = 65 / 4 := by
  decide +kernel

/-!
## 12. One-way analysis of variance

[Read pages 126–133](books/Statistics.pdf#page=126) · [Practice](MathBooks/StatisticsPractice/?chapter=12)

 * [12.1 Separating group effects from noise · 127](books/Statistics.pdf#page=127)
 * [12.2 Contrasts and simultaneous comparisons · 130](books/Statistics.pdf#page=130)
 * [Chapter 12 exercises · 132](books/Statistics.pdf#page=132)

The nine lifetimes in Example 12.2 on page 128 form three groups of
equal size. Measure each lifetime from the grand mean, then repeat
around its own coating mean. The difference between those totals is
the variation explained by the coatings. Dividing each component by
its degrees of freedom yields the omnibus test statistic.
-/

def squaredDistances (xs : List Int) (center : Int) : Int :=
  (xs.map fun x => (x - center) ^ 2).sum

theorem coatingLifetimes :
    let panels : List (List Int) := [[7, 8, 9], [9, 10, 11], [14, 15, 16]]
    let total := squaredDistances panels.flatten 11
    let within := (panels.zipWith squaredDistances [8, 10, 15]).sum
    let between := total - within
    total = 84 ∧ within = 6 ∧ between = 78 ∧
      ((between : Rat) / 2) / ((within : Rat) / 6) = 39 := by
  decide +kernel

/-!
## 13. Two-way analysis of variance

[Read pages 134–141](books/Statistics.pdf#page=134) · [Practice](MathBooks/StatisticsPractice/?chapter=13)

 * [13.1 Main effects and interactions · 135](books/Statistics.pdf#page=135)
 * [13.2 Inference in a replicated factorial design · 138](books/Statistics.pdf#page=138)
 * [Chapter 13 exercises · 140](books/Statistics.pdf#page=140)

Example 13.2 on page 136 asks whether heating changes yield. Average
the two replicates for each combination of material and temperature
before comparing settings. Material A gains exactly what material B
loses. Equal weighting hides both changes in the marginal comparison,
while the difference of changes remains four units.
-/

theorem oppositeTemperatureResponses :
    let lowA : Rat := (7 + 9) / 2
    let highA : Rat := (9 + 11) / 2
    let lowB : Rat := (13 + 15) / 2
    let highB : Rat := (11 + 13) / 2
    let deltaA := highA - lowA
    let deltaB := highB - lowB
    deltaA = 2 ∧ deltaB = -2 ∧ deltaA - deltaB = 4 ∧
      (highA + highB) / 2 = (lowA + lowB) / 2 := by
  decide +kernel

/-!
## 14. Logistic regression

[Read pages 142–149](books/Statistics.pdf#page=142) · [Practice](MathBooks/StatisticsPractice/?chapter=14)

 * [14.1 From a binary outcome to a fitted probability · 143](books/Statistics.pdf#page=143)
 * [14.2 Inference and adjusted odds ratios · 146](books/Statistics.pdf#page=146)
 * [Chapter 14 exercises · 148](books/Statistics.pdf#page=148)

In Example 14.3 on page 144, use all inspected components as the
denominator for risk and only passing components as the denominator
for failure odds. Put the new production line in the numerator of both
comparisons. The fitted odds multiplier is four, whereas the observed
risk increased by a factor of two and a half.
-/

def failureOdds (failed inspected : Rat) : Rat :=
  failed / (inspected - failed)

theorem inspectionEffects :
    let relativeRisk : Rat := (12 / 24) / (6 / 30)
    let multiplier := failureOdds 12 24 / failureOdds 6 30
    relativeRisk = 5 / 2 ∧ multiplier = 4 ∧ relativeRisk < multiplier := by
  decide +kernel

/-!
## 15. Rank-based tests

[Read pages 150–159](books/Statistics.pdf#page=150) · [Practice](MathBooks/StatisticsPractice/?chapter=15)

 * [15.1 The Wilcoxon rank sum test · 151](books/Statistics.pdf#page=151)
 * [15.2 The Wilcoxon signed rank test · 153](books/Statistics.pdf#page=153)
 * [15.3 The Kruskal–Wallis test · 156](books/Statistics.pdf#page=156)
 * [Chapter 15 exercises · 158](books/Statistics.pdf#page=158)

Example 15.2 on page 152 allocates three of the six ranks to desk A.
Build the sums by considering each rank once, either skipping it or
assigning it to A. This counts each allocation once while retaining
repeated sums. Under exchangeable labels the two allocations through
the observed sum of seven have combined probability one tenth.
-/

def allocationSums : Nat → List Nat → List Nat
  | 0, _ => [0]
  | _ + 1, [] => []
  | k + 1, r :: rs =>
    allocationSums (k + 1) rs ++ (allocationSums k rs).map (r + ·)

theorem deskTail :
    let sums := allocationSums 3 [1, 2, 3, 4, 5, 6]
    let low := sums.filter (· ≤ 1 + 2 + 4)
    sums.length = 20 ∧ low.length = 2 ∧
      (low.length : Rat) / sums.length = 1 / 10 := by
  decide +kernel

/-!
## 16. Bootstrap and permutation methods

[Read pages 160–172](books/Statistics.pdf#page=160) · [Practice](MathBooks/StatisticsPractice/?chapter=16)

 * [16.1 Constructing a bootstrap distribution · 161](books/Statistics.pdf#page=161)
 * [16.2 Standard errors and studentization · 163](books/Statistics.pdf#page=163)
 * [16.3 Accuracy, small samples and extremes · 165](books/Statistics.pdf#page=165)
 * [16.4 From a resampling law to an interval · 167](books/Statistics.pdf#page=167)
 * [16.5 Permutation tests and exchangeability · 169](books/Statistics.pdf#page=169)
 * [Chapter 16 exercises · 171](books/Statistics.pdf#page=171)

Example 16.2 on page 161 resamples the three job times with replacement.
Start with a total of zero and extend each partial total once for every
possible next draw. Keep repeated totals because they represent different
draw sequences. Six totals correspond to a mean of five, which also
equals the average over the full distribution of resample means.
-/

def resampleTotals (jobs : List Nat) : Nat → List Nat
  | 0 => [0]
  | n + 1 => (resampleTotals jobs n).flatMap fun t => jobs.map (t + ·)

theorem resampledJobMeans :
    let totals := resampleTotals [2, 4, 9] 3
    totals.length = 27 ∧ totals.count (3 * 5) = 6 ∧
      totals.sum = 405 ∧ totals.sum = totals.length * 3 * 5 := by
  decide

/-!
## 17. Process control and capability

[Read pages 173–184](books/Statistics.pdf#page=173) · [Practice](MathBooks/StatisticsPractice/?chapter=17)

 * [17.1 Monitoring location and spread · 174](books/Statistics.pdf#page=174)
 * [17.2 Designing a chart and responding to signals · 176](books/Statistics.pdf#page=176)
 * [17.3 Capability relative to specifications · 179](books/Statistics.pdf#page=179)
 * [17.4 Charts for a proportion nonconforming · 181](books/Statistics.pdf#page=181)
 * [Chapter 17 exercises · 183](books/Statistics.pdf#page=183)

Example 17.2 on page 175 monitors twelve hourly means. Express lengths
in half millimeters so the chart can use integers throughout. The
historical standard error is one millimeter. The limits sit three standard
errors from the target. A strict crossing of either limit signals an investigation. The last mean signals even
though it lies inside the customer limits for individual spacers.
-/

def hourlyMeans : List Nat := [98, 101, 99, 102, 98, 101, 100, 102, 103, 104, 105, 108]

def signals (mean : Nat) : Bool :=
  mean < 2 * (50 - 3) || 2 * (50 + 3) < mean

theorem spacerSignal :
    (hourlyMeans.zipIdx.filter (fun row => signals row.1)).map
      (fun row => row.2 + 1) = [12] ∧
    signals (2 * 53) = false ∧ signals (2 * 54) = true ∧
    42 ≤ (54 : Nat) ∧ (54 : Nat) ≤ 58 := by
  decide

/-!
## Further reading and reference

 * [Four data laboratories · 185](books/Statistics.pdf#page=185)
 * [Sampling and testing laboratory · 186](books/Statistics.pdf#page=186)
 * [Models laboratory · 187](books/Statistics.pdf#page=187)
 * [Resampling and monitoring laboratory · 188](books/Statistics.pdf#page=188)
 * [Choosing a procedure · 189](books/Statistics.pdf#page=189)
 * [Probability and critical-value tables · 190](books/Statistics.pdf#page=190)
 * [Student and chi-square quantiles · 191](books/Statistics.pdf#page=191)
 * [F quantiles · 192](books/Statistics.pdf#page=192)
 * [Exercise and solution directory · 193](books/Statistics.pdf#page=193)
 * [Subject index · 198](books/Statistics.pdf#page=198)
 * [Sources, data and verification · 200](books/Statistics.pdf#page=200)
-/

end MathBooks.Statistics
