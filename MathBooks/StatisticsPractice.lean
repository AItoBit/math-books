import Std

namespace MathBooks.StatisticsPractice

/-!
# Statistics Practice

Year 1 · Semester 1 · 42 pages · [Open book](books/StatisticsPractice.pdf#page=1)
-/

/-!
## 1. Distributions and measurement

[Read pages 2–3](books/StatisticsPractice.pdf#page=2) · [Textbook](MathBooks/Statistics/?chapter=1)

Exercise 1.4 on page 2 asks what a histogram forgets. Walk along each sequence
and add up the distances between neighbors. The grouped series changes level once,
while the alternating series crosses the same gap three times. Sorting the second
series destroys exactly this information.
-/

def totalChange : List Nat → Nat
  | x :: y :: xs => (x - y) + (y - x) + totalChange (y :: xs)
  | _ => 0

theorem sameCountsDifferentChanges :
    totalChange [2, 2, 9, 9] = 7 ∧ totalChange [2, 9, 2, 9] = 21 := by
  decide

/-!
## 2. Relationships between variables

[Read pages 4–7](books/StatisticsPractice.pdf#page=4) · [Textbook](MathBooks/Statistics/?chapter=2)

Exercise 2.7 on page 4 pairs each input with its square. The two outer inputs
give the same response, so their contributions to the centered cross product
cancel. Both columns vary, which makes the correlation defined and exactly zero
despite the deterministic relationship.
-/

def centeredProduct (pairs : List (Rat × Rat)) : Rat :=
  let x := pairs.map Prod.fst
  let y := pairs.map Prod.snd
  (pairs.map (fun p => p.1 * p.2)).sum - x.sum * y.sum / pairs.length

theorem squareHasZeroCovariation :
    let x : List Rat := [-1, 0, 1]
    let y := x.map (fun t => t * t)
    centeredProduct (x.zip y) = 0 ∧ centeredProduct (x.zip x) = 2 ∧
      centeredProduct (y.zip y) = 2 / 3 := by
  decide +kernel

/-!
## 3. Designing a study

[Read pages 8–10](books/StatisticsPractice.pdf#page=8) · [Textbook](MathBooks/Statistics/?chapter=3)

Exercise 3.3 on page 8 changes the assignment coin while keeping the two
possible contrasts fixed. First compute the target under equal assignment.
Giving the negative contrast three quarters of the probability shifts the
expectation downward by four and a half time units. The final equality
attributes that shift to the change in probability times the contrast gap.
-/

def coinAverage (p d e : Rat) : Rat := p * d + (1 - p) * e

theorem assignmentBias :
    let fair := coinAverage (1 / 2) (-12) 6
    let biased := coinAverage (3 / 4) (-12) 6
    fair = -3 ∧ biased = -15 / 2 ∧ biased - fair = -9 / 2 ∧
      biased - fair = (3 / 4 - 1 / 2) * (-12 - 6) := by
  decide +kernel

/-!
## 4. Probability and random variation

[Read pages 11–13](books/StatisticsPractice.pdf#page=11) · [Textbook](MathBooks/Statistics/?chapter=4)

Exercise 4.4 on page 11 compares two particular alarm histories. Encode an
alarm as true and a quiet trial as false. Independence lets us multiply one
factor for each entry, in order. Each history has two alarms and two quiet
trials. A factor counting arrangements would answer a different question.
-/

def historyProbability (alarms : List Bool) : Rat :=
  (alarms.map (fun a => if a then (1 : Rat) / 5 else 4 / 5)).prod

theorem twoAlarmHistories :
    historyProbability [true, true, false, false] = 16 / 625 ∧
    historyProbability [true, false, true, false] = 16 / 625 := by
  decide +kernel

/-!
## 5. Sampling distributions

[Read pages 14–15](books/StatisticsPractice.pdf#page=14) · [Textbook](MathBooks/Statistics/?chapter=5)

In Exercise 5.10 on page 14, Chebyshev gives an upper bound of 25 divided
by four times the sample size. To guarantee a bound of at most one twentieth,
multiply through by both positive denominators. The equivalence below finds
every qualifying sample size, including the boundary where equality holds.
-/

theorem conservativeThreshold (n : Nat) :
    25 * 20 ≤ 4 * n ↔ 125 ≤ n := by
  omega

/-!
## 6. Confidence, tests and decisions

[Read pages 16–18](books/StatisticsPractice.pdf#page=16) · [Textbook](MathBooks/Statistics/?chapter=6)

Exercise 6.4 on page 16 asks how many units the clock team needs. In
hundredths of a millisecond the critical value times the spread is 784 and
the permitted margin is 50. Squaring both positive quantities removes the
square root of the sample size. The threshold proves that 245 fails and
246 succeeds without rounding a square root.
-/

theorem clockSampleSize (n : Nat) :
    784 ^ 2 ≤ 50 ^ 2 * n ↔ 246 ≤ n := by
  change 614656 ≤ 2500 * n ↔ 246 ≤ n
  omega

/-!
## 7. Comparing means and spreads

[Read pages 19–20](books/StatisticsPractice.pdf#page=19) · [Textbook](MathBooks/Statistics/?chapter=7)

In Exercise 7.4 on page 19 a single reduction increases from 3 to 13.
Recenter all five reductions around the new mean before estimating the
variance. The larger average comes with a much larger estimated variance.
Dividing the squared mean by the variance of the mean puts the squared
statistic below the original cutoff.
-/

def sampleVariance (xs : List Rat) : Rat :=
  let center := xs.sum / xs.length
  (xs.map (fun x => (x - center) ^ 2)).sum / (xs.length - 1 : Nat)

theorem oneRunChangesEvidence :
    let xs : List Rat := [1, 2, 2, 13, 2]
    let m := xs.sum / xs.length
    let v := sampleVariance xs
    let squared := m ^ 2 / (v / xs.length)
    m = 4 ∧ v = 51 / 2 ∧ squared = 160 / 51 ∧ squared < (2776 / 1000 : Rat) ^ 2 := by
  decide +kernel

/-!
## 8. Estimating success rates

[Read pages 21–22](books/StatisticsPractice.pdf#page=21) · [Textbook](MathBooks/Statistics/?chapter=8)

Exercise 8.3 on page 21 starts with eight successful devices in eight
trials. Substitution of the raw proportion gives zero estimated variance.
Add two successes and two failures, then use twelve in both the adjusted
proportion and its variance estimate. This gives a positive estimate of
uncertainty even though every tested device passed.
-/

def proportionVariance (successes trials : Rat) : Rat :=
  let p := successes / trials
  p * (1 - p) / trials

theorem pilotAdjustment :
    proportionVariance 8 8 = 0 ∧ (8 + 2 : Rat) / (8 + 4) = 5 / 6 ∧
    proportionVariance (8 + 2) (8 + 4) = 5 / 432 := by
  decide +kernel

/-!
## 9. Counts, independence and fit

[Read pages 23–24](books/StatisticsPractice.pdf#page=23) · [Textbook](MathBooks/Statistics/?chapter=9)

Exercise 9.12 on page 24 starts from two fair trials. Each category has
expected count one. List all four ordered outcomes by their success counts,
keeping the two ways to obtain a single success. The two extremes contribute
equally to the upper tail of the Pearson statistic, giving probability one half.
-/

def fairPairStatistic (k : Int) : Int :=
  (k - 1) ^ 2 + ((2 - k) - 1) ^ 2

theorem exactPearsonTail :
    let stats := [0, 1, 1, 2].map fairPairStatistic
    let tail := stats.filter (fun s => decide (fairPairStatistic 0 ≤ s))
    stats = [2, 0, 0, 2] ∧ (tail.length : Rat) / stats.length = 1 / 2 := by
  decide +kernel

/-!
## 10. Regression inference and prediction

[Read pages 25–26](books/StatisticsPractice.pdf#page=25) · [Textbook](MathBooks/Statistics/?chapter=10)

For Exercise 10.3 on page 25, subtract the fitted readings from the five
observations. The squared residuals total four, with three degrees of
freedom after fitting the intercept and slope. At the mean setting each
reading contributes equally. Predicting a fresh observation adds a full
residual variance to the uncertainty in the fitted mean.
-/

theorem predictionAtCenter :
    let readings : List Rat := [11, 11, 14, 15, 19]
    let fitted : List Rat := [0, 1, 2, 3, 4].map (fun x : Rat => 10 + 2 * x)
    let residuals := readings.zipWith (· - ·) fitted
    let variance : Rat := (residuals.map (· ^ 2)).sum / 3
    let meanError := variance / readings.length
    variance = 4 / 3 ∧ meanError = 4 / 15 ∧ meanError + variance = 8 / 5 := by
  decide +kernel

/-!
## 11. Multiple regression

[Read pages 27–28](books/StatisticsPractice.pdf#page=27) · [Textbook](MathBooks/Statistics/?chapter=11)

Exercise 11.7 on page 27 adds the product of the switch settings to the
additive model. The expanded fit reaches each cell mean, leaving a pair of
residuals of opposite signs per cell. Divide the decrease in residual sum
of squares by one added degree of freedom, then compare it with the error
mean square from the four remaining degrees of freedom.
-/

def cellError (m : Rat) : Rat :=
  ((m - 1) - m) ^ 2 + ((m + 1) - m) ^ 2

theorem interactionTest :
    let means : List Rat := [16, 18, 20, 26]
    let full := (means.map cellError).sum
    let partialF := ((16 - full) / 1) / (full / 4)
    full = 8 ∧ partialF = 4 := by
  decide +kernel

/-!
## 12. One-way analysis of variance

[Read pages 29–30](books/StatisticsPractice.pdf#page=29) · [Textbook](MathBooks/Statistics/?chapter=12)

Exercise 12.4 on page 29 gives the larger variance to the smaller group.
Reconstruct each within-group sum of squares by multiplying its variance
by its residual degrees of freedom. Pooling assigns three times as much
weight to the second group, reducing the estimate from five to three
squared hours compared with equal weighting.
-/

theorem unequalGroupPooling :
    let pooled : Rat := ((4 - 1) * 9 + (10 - 1) * 1) / ((4 - 1) + (10 - 1))
    let equalWeight : Rat := (9 + 1) / 2
    pooled = 3 ∧ equalWeight = 5 ∧ pooled < equalWeight := by
  decide +kernel

/-!
## 13. Two-way analysis of variance

[Read pages 31–32](books/StatisticsPractice.pdf#page=31) · [Textbook](MathBooks/Statistics/?chapter=13)

Exercise 13.3 on page 31 asks how many entries of a two by two interaction
table are free. Use the first row and first column to determine both
neighbors of the top left entry. The second row then fixes the final
entry. The unused column constraint follows, and the difference between
the row changes recovers four times the first entry with reversed sign.
-/

theorem interactionPattern (p q r s : Rat)
    (rowOne : p + q = 0) (rowTwo : r + s = 0) (colOne : p + r = 0) :
    q = -p ∧ r = -p ∧ s = p ∧ q + s = 0 ∧ (q - p) - (s - r) = -4 * p := by
  grind

/-!
## 14. Logistic regression

[Read pages 33–34](books/StatisticsPractice.pdf#page=33) · [Textbook](MathBooks/Statistics/?chapter=14)

Exercise 14.5 on page 33 starts with one event per ten trials. Translate
the baseline risk into one event per nine nonevents before applying the
multiplier. Four events per nine nonevents give four events in thirteen
trials. This is a smaller probability than multiplying the initial risk by four.
-/

def changeOdds (p k : Rat) : Rat :=
  let odds := k * (p / (1 - p))
  odds / (1 + odds)

theorem quadrupledOdds :
    let p : Rat := 1 / 10
    changeOdds p 4 = 4 / 13 ∧ changeOdds p 4 = 4 * p / (1 - p + 4 * p) ∧
      changeOdds p 4 < 4 * p := by
  decide +kernel

/-!
## 15. Rank-based tests

[Read pages 35–36](books/StatisticsPractice.pdf#page=35) · [Textbook](MathBooks/Statistics/?chapter=15)

Exercise 15.3 on page 35 puts a five-minute wait at each desk. Both
observations share positions three and four in the pooled order. Assign
their average to each desk and check the total against the sum of ranks
one through six. Subtract the smallest possible rank sum for three
distinct positions from the sum for desk A to obtain its pair score.
-/

def midrank (pool : List Nat) (x : Nat) : Rat :=
  let below := (pool.filter (· < x)).length
  (below : Rat) + ((pool.count x : Rat) + 1) / 2

theorem tiedWaits :
    let a := [2, 3, 5]
    let b := [5, 8, 11]
    let rank := midrank (a ++ b)
    let wa := (a.map rank).sum
    let wb := (b.map rank).sum
    wa = 13 / 2 ∧ wb = 29 / 2 ∧ wa - 6 = 1 / 2 ∧ wa + wb = 21 := by
  decide +kernel

/-!
## 16. Bootstrap and permutation methods

[Read pages 37–39](books/StatisticsPractice.pdf#page=37) · [Textbook](MathBooks/Statistics/?chapter=16)

Exercise 16.3 on page 37 asks how often a resample misses the longest
job. Generate all ordered triples, allowing each time to appear at each
draw. Exactly eight triples avoid nine. Their share measures uncertainty
under the empirical distribution conditional on these three observations.
-/

def jobTriples (jobs : List Nat) : List (List Nat) :=
  jobs.flatMap fun a => jobs.flatMap fun b => jobs.map fun c => [a, b, c]

theorem missingLongJob :
    let samples := jobTriples [2, 4, 9]
    let short := samples.filter (fun xs => !(xs.contains 9))
    samples.length = 27 ∧ short.length = 8 ∧
      (short.length : Rat) / samples.length = 8 / 27 := by
  decide +kernel

/-!
## 17. Process control and capability

[Read pages 40–42](books/StatisticsPractice.pdf#page=40) · [Textbook](MathBooks/Statistics/?chapter=17)

In Exercise 17.4 on page 40 each subgroup balances two short spacers with
two long ones. Compare their means before using the sample variance from
Chapter 7. The deviations grow by a factor of four while the degrees of
freedom stay fixed. A chart tracking only subgroup means would hide a
sixteenfold increase in variance.
-/

theorem equalCentersDifferentSpread :
    let first : List Rat := [49, 49, 51, 51]
    let second : List Rat := [46, 46, 54, 54]
    first.sum / first.length = 50 ∧ second.sum / second.length = 50 ∧
      sampleVariance first = 4 / 3 ∧ sampleVariance second / sampleVariance first = 16 := by
  decide +kernel

end MathBooks.StatisticsPractice
