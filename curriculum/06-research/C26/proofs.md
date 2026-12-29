# C26 · Randomized Numerical Linear Algebra

Working draft. The English statements below include the assumptions. The Lean signatures use the variables declared in the linked source. Each numbered result is followed by its proof or solution and its complete code. Local steps are checked within the enclosing declaration.

[PDF](C26.pdf) · [EPUB](C26.epub) · [Dependencies](axioms.txt)

## Lemma 1.1 · A minimax certificate.

The two losses sum to four plus twice the squared input, and at the origin each equals two.

Checked inline · 1. The row that decides a fit · PDF code p. 11 · EPUB c1.xhtml · [C26.cfLossPair](C26.lean#L85)

```lean
theorem cfLossPair (x : Int) :
    cfLoss x 1 + cfLoss x (-1) = 4+2*x^2 ∧
    cfLoss 0 1 = 2 ∧ cfLoss 0 (-1) = 2
```


## Proposition 1.2 · A necessary budget.

Success on nine tenths of all sign and position pairs forces inspection of at least four fifths of the candidate rows on the zero path for a deterministic algorithm.

Checked inline · 1. The row that decides a fit · PDF code p. 13 · EPUB c1.xhtml · [C26.cfBudget](C26.lean#L113)

```lean
theorem cfBudget (n h wins : Nat) (u : h ≤ n)
    (v : wins ≤ 2*h+(n-h)) (w : 18*n ≤ 10*wins) :
    4*n ≤ 5*h
```


## Exercise 1.3 · Achieve the bound.

For n equal to fifteen, find the smallest number of distinct requests that allows failure probability at most one tenth on every input. Describe the randomization explicitly.

Checked inline · 1. The row that decides a fit · PDF code p. 14 · EPUB c1.xhtml · [C26.cfFifteen](C26.lean#L125)

```lean
theorem cfFifteen :
    10*(15+12) = 9*(2*15) ∧
    10*(15+11) < 9*(2*15)
```


## Exercise 1.4 · An accounting test.

A preprocessing stage costs 800 units and makes each later fit cost 30 units. A direct fit costs 110 units each time. Determine the first number of fits at which the preprocessing plan is strictly cheaper.

Checked inline · 1. The row that decides a fit · PDF code p. 15 · EPUB c1.xhtml · [C26.cfAmortized](C26.lean#L148)

```lean
theorem cfAmortized (k : Nat) :
    800+30*k < 110*k ↔ 11 ≤ k
```


## Lemma 2.1 · The cross term.

If two plane vectors (a,b) and (u,v) have zero inner product then the squared length of their difference is the sum of the two squared lengths.

Checked inline · 2. The choice of a coordinate system · PDF code p. 17 · EPUB c2.xhtml · [C26.cfPythagoras](C26.lean#L176)

```lean
theorem cfPythagoras (a b u v : Int) (h : a*u+b*v = 0) :
    (a-u)^2+(b-v)^2 = a^2+b^2+(u^2+v^2)
```


## Proposition 2.2 · Clear every denominator.

Multiplying the two-row objective by twenty-five gives a square measuring the coefficient discrepancy plus a square independent of the choice of coefficient.

Checked inline · 2. The choice of a coordinate system · PDF code p. 18 · EPUB c2.xhtml · [C26.cfResolved](C26.lean#L195)

```lean
theorem cfResolved (x p q : Int) :
    25*cfTwo x p q =
    (25*x-3*p-4*q)^2 + (4*p-3*q)^2
```


## Exercise 2.3 · A residual with no coefficient error.

Take p equal to two and q equal to eleven. Find the optimum and the error at coefficient three. Which part of the objective remains after an exact solve?

Checked inline · 2. The choice of a coordinate system · PDF code p. 19 · EPUB c2.xhtml · [C26.cfUnavoidable](C26.lean#L208)

```lean
theorem cfUnavoidable :
    3*2+4*11 = 25*2 ∧ cfTwo 2 2 11 = 25 ∧
    cfTwo 3 2 11 = 50
```


## Exercise 2.4 · Two answers to a singular system.

Take the column (3,4) twice. With the same data as before show that any coefficient pair of sum two is optimal and determine the unique minimum length pair.

Checked inline · 2. The choice of a coordinate system · PDF code p. 19 · EPUB c2.xhtml · [C26.cfSingular](C26.lean#L223)

```lean
theorem cfSingular (x y : Int) (h : x+y = 2) :
    cfTwo (x+y) 2 11 = 25 ∧
    2*(x^2+y^2) = 4+(x-y)^2
```

- Checked inside [C26.cfSingular / e](C26.lean#L229) · `: 2*(x^2+y^2) = (x+y)^2+(x-y)^2`

## Lemma 3.1 · The missing lower bound.

If a squared prediction error P dominates a squared coefficient error E times a positive squared lower scale s, and P is at most t, then sE ≤ t. In particular P smaller than sk excludes E at least k.

Checked inline · 3. A small residual can hide a large coefficient · PDF code p. 21 · EPUB c3.xhtml · [C26.cfPredict](C26.lean#L250)

```lean
theorem cfPredict (P E s t k : Nat)
    (h : s*E ≤ P) (g : P ≤ t) (small : P < s*k) :
    s*E ≤ t ∧ E < k
```

- Checked inside [C26.cfPredict / a](C26.lean#L256) · `:= Nat.mul_le_mul_left s (Nat.le_of_not_gt w)`

## Exercise 3.2 · A visible input disappears.

On the grid with M equal to one hundred take t equal to one hundredth. Compute the exact Gram determinant and the determinant after rounding.

Checked inline · 3. A small residual can hide a large coefficient · PDF code p. 22 · EPUB c3.xhtml · [C26.cfRoundedGram](C26.lean#L271)

```lean
theorem cfRoundedGram :
    2*1 < 100 ∧
    10000*10001-10000*10000 = 10000 ∧
    10000*10000-10000*10000 = 0
```


## Proposition 3.3 · A determinant test for two columns.

The determinant of the Gram matrix of two plane columns equals the square of their signed area.

Checked inline · 3. A small residual can hide a large coefficient · PDF code p. 23 · EPUB c3.xhtml · [C26.cfArea](C26.lean#L286)

```lean
theorem cfArea (a b c d : Int) :
    (a^2+b^2)*(c^2+d^2)-(a*c+b*d)^2 =
      (a*d-b*c)^2
```


## Exercise 3.4 · What can be certified without rank?

Give two coefficients an arbitrarily large distance apart that make the same prediction for the row (1,1). Explain why comparing only losses cannot distinguish them.

Checked inline · 3. A small residual can hide a large coefficient · PDF code p. 23 · EPUB c3.xhtml · [C26.cfNull](C26.lean#L298)

```lean
theorem cfNull (k : Int) :
    k+(-k) = 0 ∧ k^2+(-k)^2 = 2*k^2
```


## Lemma 4.1 · An energy comparison.

For a list of squared singular values bounded by M, their sum is at most the length of the list times M.

Checked inline · 4. The scale on which to compare errors · PDF code p. 25 · EPUB c4.xhtml · [C26.cfEnergyBound](C26.lean#L325)

```lean
theorem cfEnergyBound (xs : List Nat) (M : Nat)
    (h : ∀ x ∈ xs, x ≤ M) :
    cfEnergy xs ≤ xs.length*M
```

- Checked inside [C26.cfEnergyBound / a](C26.lean#L331) · `:= h x (by simp)`
- Checked inside [C26.cfEnergyBound / b](C26.lean#L332) · `:= ih (by intro y hy exact h y (by simp [hy]))`

## Proposition 4.2 · Four probes in the plane.

For a row (a,b) and all four possible pairs of signs, the sum of the four squared dot products equals four times the squared row length.

Checked inline · 4. The scale on which to compare errors · PDF code p. 26 · EPUB c4.xhtml · [C26.cfPlaneProbe](C26.lean#L348)

```lean
theorem cfPlaneProbe (a b : Int) :
    (a+b)^2+(a-b)^2+(-a+b)^2+(-a-b)^2 =
      4*(a^2+b^2)
```


## Exercise 4.3 · Ranking two errors.

Compare the diagonal errors (3,0,0) and (2,2,2) in both norms. Which is preferred under mean squared probe loss? Which is preferred under the worst unit input?

Checked inline · 4. The scale on which to compare errors · PDF code p. 26 · EPUB c4.xhtml · [C26.cfPreference](C26.lean#L360)

```lean
theorem cfPreference :
    cfEnergy [9,0,0] < cfEnergy [4,4,4] ∧
    max 9 (max 0 0) > max 4 (max 4 4)
```


## Exercise 4.4 · Stable rank near one.

Consider one squared singular value 10000 and k further squared singular values equal to one. For which k is the stable rank at most 1.01? What is the largest possible exact rank in this family under that constraint?

Checked inline · 4. The scale on which to compare errors · PDF code p. 27 · EPUB c4.xhtml · [C26.cfTailCount](C26.lean#L377)

```lean
theorem cfTailCount (k : Nat) :
    100*(10000+k) ≤ 101*10000 ↔ k+1 ≤ 101
```


## Proposition 5.1 · One exception per axis.

On three coordinates each fixed axis is kept in exactly two of the three erasures. The axis indexed by the erased coordinate is never kept.

Checked inline · 5. A guarantee with the quantifiers in order · PDF code p. 29 · EPUB c5.xhtml · [C26.cfAdaptive](C26.lean#L407)

```lean
theorem cfAdaptive (i : Nat) (h : i < 3) :
    cfKeeps 0 i + cfKeeps 1 i + cfKeeps 2 i = 2 ∧
    cfKeeps i i = 0
```

- Checked inside [C26.cfAdaptive / u](C26.lean#L410) · `: i = 0 ∨ i = 1 ∨ i = 2`

## Exercise 5.2 · Translate a design requirement.

What is the largest allowed squared distortion if the displayed condition number estimate is required to be at most two? Check a rational distortion p/q with q positive and p below q.

Checked inline · 5. A guarantee with the quantifiers in order · PDF code p. 30 · EPUB c5.xhtml · [C26.cfCondition](C26.lean#L425)

```lean
theorem cfCondition (p q : Nat) (h : p < q) :
    q+p ≤ 4*(q-p) ↔ 5*p ≤ 3*q
```


## Lemma 5.3 · The polarization budget.

Suppose signed errors a and b of two squared norms are bounded in absolute value by p and q respectively. If p+q = 4e and a−b = 4h then h lies between −e and e.

Checked inline · 5. A guarantee with the quantifiers in order · PDF code p. 31 · EPUB c5.xhtml · [C26.cfPolar](C26.lean#L441)

```lean
theorem cfPolar (a b p q e h : Int)
    (ha : -p ≤ a ∧ a ≤ p) (hb : -q ≤ b ∧ b ≤ q)
    (sum : p+q = 4*e) (diff : a-b = 4*h) :
    -e ≤ h ∧ h ≤ e
```


## Exercise 5.4 · A test set too small.

Send both coordinate unit vectors of a plane to the scalar one. Verify that the lengths of those two vectors are preserved. Which vector detects a rank failure? Explain the role of a mixed term.

Checked inline · 5. A guarantee with the quantifiers in order · PDF code p. 31 · EPUB c5.xhtml · [C26.cfAxesOnly](C26.lean#L454)

```lean
theorem cfAxesOnly :
    (1+0 : Int)^2 = 1 ∧ (0+1 : Int)^2 = 1 ∧
    (1+(-1) : Int)^2 = 0 ∧ (1 : Int)^2+(-1)^2 = 2
```


## Theorem 6.1 · Exact solve transfer.

Suppose the original and compressed losses at two candidates satisfy their bands with distortion p/q, and the second compressed loss is at most the first. Then the second original loss times q−p is bounded by the first times q+p.

Checked inline · 6. Embed the residual family · PDF code p. 33 · EPUB c6.xhtml · [C26.cfTransfer](C26.lean#L487)

```lean
theorem cfTransfer (p q f g u v : Nat)
    (h : cfBand p q f g) (j : cfBand p q u v)
    (better : v ≤ g) : (q-p)*u ≤ (q+p)*f :=
  Nat.le_trans j.1 (Nat.le_trans (Nat.mul_le_mul_left q better) h.2)
```


## Exercise 6.2 · Buy a ten percent residual guarantee.

Find the largest embedding distortion that suffices in this comparison to bound the residual norm ratio by 11/10. Interpret the answer for a consistent system.

Checked inline · 6. Embed the residual family · PDF code p. 34 · EPUB c6.xhtml · [C26.cfTenPercent](C26.lean#L499)

```lean
theorem cfTenPercent (p q : Nat) (h : p < q) :
    100*(q+p) ≤ 121*(q-p) ↔ 221*p ≤ 21*q
```


## Example 6.3 · Arbitrarily large original loss.

On integer inputs the sketch in this example fixes the first axis and annihilates the residual at x equal to M. For any nonnegative integer budget K, setting M equal to K+1 gives original loss greater than K.

Checked inline · 6. Embed the residual family · PDF code p. 35 · EPUB c6.xhtml · [C26.cfBadResponse](C26.lean#L513)

```lean
theorem cfBadResponse (x : Int) (K : Nat) :
    x+(K : Int)*0 = x ∧
    ((K : Int)+1) + ((K : Int)+1)*(-1) = 0 ∧
    K < (K+1)^2+1
```


## Exercise 6.4 · Allocate an additive tolerance.

Take ε equal to one fifth and τ equal to zero. The optimum original loss is fifty. Find the largest integer η allowed by the displayed upper estimate if it must imply an original loss of at most eighty without any rounding.

Checked inline · 6. Embed the residual family · PDF code p. 35 · EPUB c6.xhtml · [C26.cfTolerance](C26.lean#L535)

```lean
theorem cfTolerance (eta : Nat) :
    6*50+5*eta ≤ 4*80 ↔ eta ≤ 4
```


## Theorem 7.1 · A second-order budget.

Write U for prediction error squared and E for optimal loss. Given q²U ≤ p²(U+E) with p ≤ q, the total loss U+E times q²−p² is at most q²E.

Checked inline · 7. The angle that improves the loss bound · PDF code p. 37 · EPUB c7.xhtml · [C26.cfAngle](C26.lean#L561)

```lean
theorem cfAngle (p q U E : Nat) (le : p ≤ q)
    (h : q^2*U ≤ p^2*(U+E)) :
    (q^2-p^2)*(U+E) ≤ q^2*E
```

- Checked inside [C26.cfAngle / t](C26.lean#L564) · `:= Nat.pow_le_pow_left le 2`
- Checked inside [C26.cfAngle / s](C26.lean#L565) · `:= Nat.mul_le_mul_right (U+E) t`

## Exercise 7.2 · Compare sketch sizes.

For a squared loss factor of 101/100, find the largest distortion allowed by the sharper result and by the comparison in Chapter 6. Compare dimensions for a sketch whose row bound is proportional to the inverse squared distortion.

Checked inline · 7. The angle that improves the loss bound · PDF code p. 37 · EPUB c7.xhtml · [C26.cfPrecision](C26.lean#L577)

```lean
theorem cfPrecision (p q : Nat) (le : p < q) :
    (100*q^2 ≤ 101*(q^2-p^2) ↔ 101*p^2 ≤ q^2) ∧
    (100*(q+p) ≤ 101*(q-p) ↔ 201*p ≤ q) ∧
    201^2 = 400*101+1
```

- Checked inside [C26.cfPrecision / a](C26.lean#L581) · `:= Nat.pow_le_pow_left (Nat.le_of_lt le) 2`

## Proposition 7.3 · An extremal metric.

The symmetric matrix with rows (−9,12) and (12,9) multiplies every squared length by 225.

Checked inline · 7. The angle that improves the loss bound · PDF code p. 38 · EPUB c7.xhtml · [C26.cfMetric](C26.lean#L596)

```lean
theorem cfMetric (x y : Int) :
    (-9*x+12*y)^2 + (12*x+9*y)^2 = 225*(x^2+y^2)
```


## Exercise 7.4 · Construct a family of equality cases.

Replace 3,4,5 by positive lengths a,b,c satisfying a²+b² = c². Guess a symmetric matrix which, divided by c², has eigenvalues 1 plus or minus a/c and produces coefficient a/b.

Checked inline · 7. The angle that improves the loss bound · PDF code p. 38 · EPUB c7.xhtml · [C26.cfTriple](C26.lean#L607)

```lean
theorem cfTriple (a b c x y : Int) (h : a^2+b^2 = c^2) :
    (-a^2*x+a*b*y)^2+(a*b*x+a^2*y)^2 =
    a^2*c^2*(x^2+y^2)
```


## Lemma 8.1 · Four places and two labels.

For a two-coordinate vector the sum of fourth powers over all sign choices is four times the sum of the two fourth powers and six mixed products.

Checked inline · 8. A sketch made of fair signs · PDF code p. 40 · EPUB c8.xhtml · [C26.cfFourth](C26.lean#L635)

```lean
theorem cfFourth (x y : Int) :
    2*(x+y)^4+2*(x-y)^4 = 4*(x^4+y^4+6*x^2*y^2)
```


## Exercise 8.2 · Check the variance failure.

Compute the second moment and the variance of the squared row output in the dependent experiment. Does the independent upper bound still hold?

Checked inline · 8. A sketch made of fair signs · PDF code p. 41 · EPUB c8.xhtml · [C26.cfDependent](C26.lean#L649)

```lean
theorem cfDependent :
    2*4^2 = 8*4 ∧ 2*4^4 = 8*64 ∧
    64-4^2 = 48 ∧ 2*4^2 < 48
```


## Proposition 8.3 · Averaging a variance bound.

Suppose the variance V of the sum is at most m times a common bound B, and the variance W of the average satisfies m²W = V. For positive m the inequality mW ≤ B follows.

Checked inline · 8. A sketch made of fair signs · PDF code p. 42 · EPUB c8.xhtml · [C26.cfAverage](C26.lean#L664)

```lean
theorem cfAverage (m V W B : Nat) (h : 0 < m)
    (s : V ≤ m*B) (g : m^2*W = V) : m*W ≤ B
```


## Exercise 8.4 · Reuse one row.

Let x have two unit entries. Use one sign row and copy it m times before scaling. For which m does the estimated squared norm lie within one half of its true value with positive probability?

Checked inline · 8. A sketch made of fair signs · PDF code p. 42 · EPUB c8.xhtml · [C26.cfRepeat](C26.lean#L677)

```lean
theorem cfRepeat (m : Nat) (h : 0 < m) :
    ¬ (m ≤ 0 ∧ 0 ≤ 3*m) ∧ ¬ (m ≤ 4*m ∧ 4*m ≤ 3*m)
```


## Lemma 9.1 · Count a costly event.

For nonnegative integer certificates in a list, the count at or above a threshold times that threshold is bounded by the total.

Checked inline · 9. Buying confidence with repetitions · PDF code p. 44 · EPUB c9.xhtml · [C26.cfMarkov](C26.lean#L706)

```lean
theorem cfMarkov (xs : List Nat) (q : Nat) :
    cfBad q xs*q ≤ xs.sum
```


## Exercise 9.2 · An explicit budget.

Use ε equal to one quarter and require failure at most one in 1024. Compare the direct second moment row count with the median construction using the displayed bound. Take the smallest odd k certified by that bound.

Checked inline · 9. Buying confidence with repetitions · PDF code p. 45 · EPUB c9.xhtml · [C26.cfRepeatBudget](C26.lean#L728)

```lean
theorem cfRepeatBudget :
    2*16*1024 = 32768 ∧ 17*256 = 4352 ∧
    2^17*1024 = 8^9 ∧ 2^15*1024 > 8^8
```


## Proposition 9.3 · Median robustness.

In a sorted list of 2h+1 values, if the median is below the target interval then at least h+1 values lie below the lower endpoint. If the median is above the interval, at least h+1 lie above the upper endpoint. In either case at most h values can be good.

Checked inline · 9. Buying confidence with repetitions · PDF code p. 46 · EPUB c9.xhtml · [C26.cfMedian](C26.lean#L740)

```lean
theorem cfMedian (h below above good : Nat)
    (count : below+above+good = 2*h+1)
    (bad : h+1 ≤ below ∨ h+1 ≤ above) : good ≤ h
```


## Exercise 9.4 · A failure of quadratic structure.

On a plane take the median of three readings x², y² and (x+y)². Show that this function cannot be ‖S(x,y)‖² for any fixed real linear S.

Checked inline · 9. Buying confidence with repetitions · PDF code p. 46 · EPUB c9.xhtml · [C26.cfNotLinear](C26.lean#L757)

```lean
theorem cfNotLinear :
    cfReading 1 1 + cfReading 1 (-1) ≠
      2*(cfReading 1 0 + cfReading 0 1)
```


## Lemma 10.1 · Two tilted precisions.

With ε = p/q, the upper tilt satisfies (1−2λ)(q+p) = q and the lower tilt satisfies (1−2λ)(q−p) = q. Both tilted precisions are positive.

Checked inline · 10. A Gaussian calculation with constants · PDF code p. 48 · EPUB c10.xhtml · [C26.cfTilts](C26.lean#L780)

```lean
theorem cfTilts (p q : Int) (h : 0 < p) (k : p < q) :
    (q+p)-p = q ∧ (q-p)-(-p) = q ∧
    0 < q+p ∧ 0 < q-p ∧ 0 < q
```


## Proposition 10.2 · A common integrand estimate.

For 0 ≤ t < 1 both integrands dominate t/2. In integer coordinates t = a/b this follows from a(b+a) ≤ 2ab and a(b−a) ≤ 2ab.

Checked inline · 10. A Gaussian calculation with constants · PDF code p. 49 · EPUB c10.xhtml · [C26.cfIntegrands](C26.lean#L799)

```lean
theorem cfIntegrands (a b : Int) (ha : 0 ≤ a) (h : a < b) :
    a*(b+a) ≤ a*(2*b) ∧ a*(b-a) ≤ a*(2*b)
```


## Exercise 10.3 · A confidence in bits.

Use the common exponent to guarantee failure at most 2 raised to −20 for one vector, with ε = 1/4. Give a sufficient integer row count using log 2 less than 7/10.

Checked inline · 10. A Gaussian calculation with constants · PDF code p. 49 · EPUB c10.xhtml · [C26.cfGaussianBudget](C26.lean#L811)

```lean
theorem cfGaussianBudget :
    6000+4200+1470+343 > 2*6000 ∧
    10*1881 < 128*21*7 ∧ 128*21*7 ≤ 10*1882
```


## Exercise 10.4 · Spend a factor of four.

If ε is halved, find a row multiplier that keeps the exponent unchanged. Does the same multiplier work for the direct variance bound of Chapter 9?

Checked inline · 10. A Gaussian calculation with constants · PDF code p. 50 · EPUB c10.xhtml · [C26.cfScaling](C26.lean#L832)

```lean
theorem cfScaling (m p q : Nat) :
    (4*m)*p^2*q^2 = m*(2*p)^2*q^2
```


## Proposition 10.5 · Tilt one normal square.

For every real t < 1/2, exp(tZ²) is integrable and its expectation is 1/√(1−2t).

Checked inline · 10. A Gaussian calculation with constants · PDF code p. 51 · EPUB c10.xhtml · [C26.cfSquareGaussian](C26.lean#L846)

```lean
theorem cfSquareGaussian (t : ℝ) (ht : t < 1/2) :
    Integrable (fun x : ℝ => Real.exp (t*x^2)) (gaussianReal 0 1) ∧
    mgf (fun x : ℝ => x^2) (gaussianReal 0 1) t =
      (Real.sqrt (1-2*t))⁻¹
```

- Checked inside [C26.cfSquareGaussian / hb](C26.lean#L850) · `: 0 < (1/2:ℝ)-t`
- Checked inside [C26.cfSquareGaussian / hv](C26.lean#L851) · `: (1 : NNReal) ≠ 0`
- Checked inside [C26.cfSquareGaussian / shape](C26.lean#L852) · `(x : ℝ) : gaussianPDFReal 0 1 x * Real.exp (t*x^2) = (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-((1/2:ℝ)-t)*x^2)`

## Proposition 10.6 · Multiply the tilted moments.

Let Z₁,…,Zₘ be independent measurable standard normal random variables on a common probability space, and let Y be the sum of their squares. For t < 1/2, exp(tY) is integrable and its expectation is (1/√(1−2t)) raised to the m-th power. An empty sum has Y=0 and gives expectation one.

Checked inline · 10. A Gaussian calculation with constants · PDF code p. 52 · EPUB c10.xhtml · [C26.cfIndependentSquares](C26.lean#L884)

```lean
theorem cfIndependentSquares {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m : Nat} (Z : Fin m → Ω → ℝ)
    (meas : ∀ i, Measurable (Z i))
    (independent : iIndepFun Z μ)
    (law : ∀ i, HasLaw (Z i) (gaussianReal 0 1) μ)
    (t : ℝ) (ht : t < 1/2) :
    let Y := ∑ i, (fun ω => (Z i ω)^2)
    Integrable (fun ω => Real.exp (t*Y ω)) μ ∧
      mgf Y μ t = ((Real.sqrt (1-2*t))⁻¹)^m
```

- Checked inside [C26.cfIndependentSquares / hX](C26.lean#L894) · `: iIndepFun X μ`
- Checked inside [C26.cfIndependentSquares / hmeas](C26.lean#L896) · `(i : Fin m) : Measurable (X i)`
- Checked inside [C26.cfIndependentSquares / hrow](C26.lean#L898) · `:= cfSquareGaussian t ht`
- Checked inside [C26.cfIndependentSquares / h](C26.lean#L905) · `(i : Fin m) : mgf (X i) μ t = (Real.sqrt (1-2*t))⁻¹`

## Lemma 10.7 · Lower bounds for the two rates.

If 0 ≤ ε < 1, then ε−log(1+ε) ≥ ε²/4 and −ε−log(1−ε) ≥ ε²/2.

Checked inline · 10. A Gaussian calculation with constants · PDF code p. 53 · EPUB c10.xhtml · [C26.cfGaussianRates](C26.lean#L922)

```lean
theorem cfGaussianRates (e : ℝ) (he : 0 ≤ e) (hlt : e < 1) :
    e^2/4 ≤ e-Real.log (1+e) ∧
    e^2/2 ≤ -e-Real.log (1-e)
```

- Checked inside [C26.cfGaussianRates / up](C26.lean#L925) · `(x : ℝ) (hx : x ∈ Set.uIcc 0 e) : 0 < 1+x`
- Checked inside [C26.cfGaussianRates / down](C26.lean#L928) · `(x : ℝ) (hx : x ∈ Set.uIcc 0 e) : 0 < 1-x`
- Checked inside [C26.cfGaussianRates / iup](C26.lean#L931) · `: IntervalIntegrable (fun x => x/(1+x)) volume 0 e`
- Checked inside [C26.cfGaussianRates / idown](C26.lean#L935) · `: IntervalIntegrable (fun x => x/(1-x)) volume 0 e`
- Checked inside [C26.cfGaussianRates / eu](C26.lean#L940) · `: (∫ x in 0..e, x/(1+x)) = e-Real.log (1+e)`
- Checked inside [C26.cfGaussianRates / h](C26.lean#L941) · `:= intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => x-Real.log (1+x)) (f' := fun x => x/(1+x)) (fun x hx => by have d := ((hasDerivAt_id x).const_add 1).log (up x hx).ne' convert (hasDerivAt_id x).sub d using 1 · rfl · simp only [id_eq] field_simp [(up x hx).ne'] ring) iup`
- Checked inside [C26.cfGaussianRates / d](C26.lean#L944) · `:= ((hasDerivAt_id x).const_add 1).log (up x hx).ne'`
- Checked inside [C26.cfGaussianRates / ed](C26.lean#L951) · `: (∫ x in 0..e, x/(1-x)) = -e-Real.log (1-e)`
- Checked inside [C26.cfGaussianRates / h](C26.lean#L952) · `:= intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -x-Real.log (1-x)) (f' := fun x => x/(1-x)) (fun x hx => by have d := ((hasDerivAt_id x).const_sub 1).log (down x hx).ne' convert (hasDerivAt_id x).neg.sub d using 1 · rfl · simp only [id_eq] field_simp [(down x hx).ne'] ring) idown`
- Checked inside [C26.cfGaussianRates / d](C26.lean#L955) · `:= ((hasDerivAt_id x).const_sub 1).log (down x hx).ne'`
- Checked inside [C26.cfGaussianRates / small](C26.lean#L964) · `:= intervalIntegral.integral_mono_on he ((continuous_id.div_const 2).intervalIntegrable 0 e) iup (fun x hx => by have hx' : x < 1 := hx.2.trans_lt hlt have hp : 0 < 1+x := by linarith [hx.1] apply (le_div_iff₀ hp).2 simp only [id_eq] nlinarith [mul_nonneg hx.1 (show 0 ≤ 1-x by linarith)])`
- Checked inside [C26.cfGaussianRates / hp](C26.lean#L968) · `: 0 < 1+x`
- Checked inside [C26.cfGaussianRates / small](C26.lean#L976) · `:= intervalIntegral.integral_mono_on he (continuous_id.intervalIntegrable 0 e) idown (fun x hx => by have hp : 0 < 1-x := by linarith [hx.2] apply (le_div_iff₀ hp).2 simp only [id_eq] nlinarith [sq_nonneg x])`
- Checked inside [C26.cfGaussianRates / hp](C26.lean#L979) · `: 0 < 1-x`

## Theorem 10.8 · Two tails for normalized Gaussian energy.

With the independent normals and Y from Proposition 10.6, assume m>0 and 0<ε<1. The probability of |Y/m−1| ≥ ε is at most 2 exp(−mε²/8).

Checked inline · 10. A Gaussian calculation with constants · PDF code p. 55 · EPUB c10.xhtml · [C26.cfGaussianTail](C26.lean#L994)

```lean
theorem cfGaussianTail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m : Nat} (hm : 0 < m)
    (Z : Fin m → Ω → ℝ) (meas : ∀ i, Measurable (Z i))
    (independent : iIndepFun Z μ)
    (law : ∀ i, HasLaw (Z i) (gaussianReal 0 1) μ)
    (e : ℝ) (he : 0 < e) (hlt : e < 1) :
    let Y := ∑ i, (fun ω => (Z i ω)^2)
    μ.real {ω | e ≤ |Y ω / (m:ℝ)-1|} ≤
      2*Real.exp (-(m:ℝ)*e^2/8)
```

- Checked inside [C26.cfGaussianTail / hp](C26.lean#L1006) · `: 0 < 1+e`
- Checked inside [C26.cfGaussianTail / hn](C26.lean#L1007) · `: 0 < 1-e`
- Checked inside [C26.cfGaussianTail / mass](C26.lean#L1008) · `: 0 < (m:ℝ)`
- Checked inside [C26.cfGaussianTail / up](C26.lean#L1010) · `: 1-2*u = (1+e)⁻¹`
- Checked inside [C26.cfGaussianTail / lo](C26.lean#L1014) · `: 1-2*l = (1-e)⁻¹`
- Checked inside [C26.cfGaussianTail / ut](C26.lean#L1018) · `: u < 1/2`
- Checked inside [C26.cfGaussianTail / pos](C26.lean#L1019) · `: 0 < (1+e)⁻¹`
- Checked inside [C26.cfGaussianTail / lt](C26.lean#L1021) · `: l < 1/2`
- Checked inside [C26.cfGaussianTail / pos](C26.lean#L1022) · `: 0 < (1-e)⁻¹`
- Checked inside [C26.cfGaussianTail / zu](C26.lean#L1024) · `: 0 ≤ u`
- Checked inside [C26.cfGaussianTail / zl](C26.lean#L1026) · `: l ≤ 0`
- Checked inside [C26.cfGaussianTail / hu](C26.lean#L1028) · `:= cfIndependentSquares Z meas independent law u ut`
- Checked inside [C26.cfGaussianTail / hl](C26.lean#L1029) · `:= cfIndependentSquares Z meas independent law l lt`
- Checked inside [C26.cfGaussianTail / rate](C26.lean#L1030) · `:= cfGaussianRates e he.le hlt`
- Checked inside [C26.cfGaussianTail / gu](C26.lean#L1031) · `: cgf Y μ u = (m:ℝ)/2 * Real.log (1+e)`
- Checked inside [C26.cfGaussianTail / gl](C26.lean#L1035) · `: cgf Y μ l = (m:ℝ)/2 * Real.log (1-e)`
- Checked inside [C26.cfGaussianTail / ux](C26.lean#L1039) · `: -u*((m:ℝ)*(1+e)) = -(m:ℝ)*e/2`
- Checked inside [C26.cfGaussianTail / lx](C26.lean#L1042) · `: -l*((m:ℝ)*(1-e)) = (m:ℝ)*e/2`
- Checked inside [C26.cfGaussianTail / upper](C26.lean#L1045) · `: μ.real {ω | (m:ℝ)*(1+e) ≤ Y ω} ≤ Real.exp (-(m:ℝ)*e^2/8)`
- Checked inside [C26.cfGaussianTail / h](C26.lean#L1047) · `:= measure_ge_le_exp_cgf ((m:ℝ)*(1+e)) zu hu.1`
- Checked inside [C26.cfGaussianTail / lower](C26.lean#L1051) · `: μ.real {ω | Y ω ≤ (m:ℝ)*(1-e)} ≤ Real.exp (-(m:ℝ)*e^2/8)`
- Checked inside [C26.cfGaussianTail / h](C26.lean#L1053) · `:= measure_le_le_exp_cgf ((m:ℝ)*(1-e)) zl hl.1`
- Checked inside [C26.cfGaussianTail / event](C26.lean#L1058) · `: {ω | e ≤ |Y ω/(m:ℝ)-1|} = {ω | (m:ℝ)*(1+e) ≤ Y ω} ∪ {ω | Y ω ≤ (m:ℝ)*(1-e)}`

## Corollary 10.9 · A fixed unit vector through a Gaussian sketch.

Let the m unscaled rows be independent measurable standard Gaussian vectors in d-dimensional Euclidean space. Let x be a fixed unit vector and form S by dividing every row by √m, where m>0. If 0<ε<1, the probability of |‖Sx‖²−1| ≥ ε is at most 2 exp(−mε²/8).

Checked inline · 10. A Gaussian calculation with constants · PDF code p. 58 · EPUB c10.xhtml · [C26.cfGaussianProjection](C26.lean#L1092)

```lean
theorem cfGaussianProjection {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m d : Nat} (hm : 0 < m)
    (x : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ = 1)
    (row : Fin m → Ω → EuclideanSpace ℝ (Fin d))
    (meas : ∀ i, Measurable (row i))
    (independent : iIndepFun row μ)
    (law : ∀ i, HasLaw (row i) (stdGaussian _) μ)
    (e : ℝ) (he : 0 < e) (hlt : e < 1) :
    μ.real {ω | e ≤
      |(∑ i, (innerSL ℝ x (row i ω))^2) / (m:ℝ)-1|} ≤
      2*Real.exp (-(m:ℝ)*e^2/8)
```

- Checked inside [C26.cfGaussianProjection / projected](C26.lean#L1105) · `: (stdGaussian _).map L = gaussianReal 0 1`
- Checked inside [C26.cfGaussianProjection / result](C26.lean#L1111) · `:= cfGaussianTail hm (fun i => L ∘ row i) (fun i => L.continuous.measurable.comp (meas i)) (independent.comp _ (fun _ => L.continuous.measurable)) (fun i => HasLaw.comp ⟨L.continuous.aemeasurable, projected⟩ (law i)) e he hlt`

## Proposition 11.1 · Count unordered pairs.

Index N locations from zero through N−1, keeping separate indices even for coincident locations. The list obtained by comparing each new location with each earlier one contains exactly the pairs (i,j) with i < j < N, without repetitions. If L is its length, then 2L+N=N². Thus the test budget before discarding zero or repeated directions is N(N−1)/2.

Checked inline · 11. How many lengths must survive? · PDF code p. 60 · EPUB c11.xhtml · [C26.cfPairsFormula](C26.lean#L1146)

```lean
theorem cfPairsFormula (n : Nat) :
    2*(cfPairs n).length+n = n^2 ∧
    (∀ i j, (i,j) ∈ cfPairs n ↔ i < j ∧ j < n) ∧
    (cfPairs n).Nodup
```

- Checked inside [C26.cfPairsFormula / newMember](C26.lean#L1155) · `(i j : Nat) : (i,j) ∈ (List.range n).map (fun v => (v,n)) ↔ i < n ∧ j = n`
- Checked inside [C26.cfPairsFormula / step](C26.lean#L1161) · `: (n+1)^2 = n^2+2*n+1`
- Checked inside [C26.cfPairsFormula / oldBound](C26.lean#L1176) · `:= ((members i j).mp hp).2`
- Checked inside [C26.cfPairsFormula / newIndex](C26.lean#L1177) · `:= ((newMember i j).mp hq).2`

## Exercise 11.2 · The vertices of a simplex.

Take one hundred and one locations, ε equal to one half and δ equal to 1/100. Bound the Gaussian row count by a multiple of log 2 using a nearby power of two. Would the result compress a simplex in one hundred dimensions?

Checked inline · 11. How many lengths must survive? · PDF code p. 61 · EPUB c11.xhtml · [C26.cfSimplex](C26.lean#L1187)

```lean
theorem cfSimplex :
    101*100*100 ≤ 2^20 ∧
    32*20*7 = 10*448 ∧ 100 < 448
```


## Lemma 11.3 · A margin preserves order.

Let f and g be original squared distances and u and v their sketched squared distances. Fix 0 ≤ ε < 1. Suppose u ≤ (1+ε)f, (1−ε)g ≤ v and (1+ε)f < (1−ε)g. Then u < v. For identifying a unique nearest candidate, use the smallest original squared distance for f and apply the lemma to each competing candidate as g.

Checked inline · 11. How many lengths must survive? · PDF code p. 63 · EPUB c11.xhtml · [C26.cfMargin](C26.lean#L1214)

```lean
theorem cfMargin {K : Type} [Lean.Grind.CommRing K]
     [LE K] [LT K]
    [Std.LawfulOrderLT K] [Std.IsLinearOrder K] (e f g u v : K)
    (_he : 0 ≤ e ∧ e < 1)
    (hu : u ≤ (1+e)*f) (hv : (1-e)*g ≤ v)
    (margin : (1+e)*f < (1-e)*g) : u < v
```


## Exercise 11.4 · Clear the projection.

Let d=k+3 for a natural number k. Multiply the projector by d to obtain the matrix dI−J, where J has every entry one. Write its first two columns as lists u and v. Compute their squared lengths, the squared length of u−v and the sum of each row. By permuting indices this suffices for any one column, any two distinct columns and any row. **Hint.** Set a=d−1. The remaining k+1 coordinates of both columns equal −1. Compare their tails before squaring.

Checked inline · 11. How many lengths must survive? · PDF code p. 65 · EPUB c11.xhtml · [C26.cfLostDirection](C26.lean#L1232)

```lean
theorem cfLostDirection (k : Nat) :
    let d : Int := (k : Int)+3
    let tail := List.replicate (k+1) (-1 : Int)
    let u := (d-1) :: (-1) :: tail
    let v := (-1) :: (d-1) :: tail
    let normSq := fun xs : List Int => (xs.map (fun x => x^2)).sum
    normSq u = d*(d-1) ∧ normSq v = d*(d-1) ∧
    normSq (List.zipWith (· - ·) u v) = 2*d^2 ∧ u.sum = 0
```


## Proposition 11.5 · A union bound for one shared draw.

For any finite list L of events on a common measure space, the measure of U(L) is at most the sum of the measures of the listed events. In the probability setting the same estimate applies even when every test uses the same random sketch.

Checked inline · 11. How many lengths must survive? · PDF code p. 67 · EPUB c11.xhtml · [C26.cfFailureUnion](C26.lean#L1263)

```lean
theorem cfFailureUnion {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (events : List (Set Ω)) :
    μ (events.foldr (· ∪ ·) ∅) ≤ (events.map μ).sum
```


## Corollary 11.6 · A uniform budget for different tests.

If each event in L has measure at most p, where p is an extended nonnegative real number, then μ(U(L)) ≤ |L|p. In particular, a finite test schedule whose per-test bound is p meets any allowed failure budget δ with |L|p ≤ δ.

Checked inline · 11. How many lengths must survive? · PDF code p. 67 · EPUB c11.xhtml · [C26.cfUniformFailure](C26.lean#L1283)

```lean
theorem cfUniformFailure {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (events : List (Set Ω))
    (p δ : ENNReal) (each : ∀ s ∈ events, μ s ≤ p) :
    μ (events.foldr (· ∪ ·) ∅) ≤ (events.length : ENNReal)*p ∧
    ((events.length : ENNReal)*p ≤ δ →
      μ (events.foldr (· ∪ ·) ∅) ≤ δ)
```

- Checked inside [C26.cfUniformFailure / totals](C26.lean#L1289) · `: (events.map μ).sum ≤ (events.length : ENNReal)*p`
- Checked inside [C26.cfUniformFailure / head](C26.lean#L1294) · `:= each event (by simp)`
- Checked inside [C26.cfUniformFailure / rest](C26.lean#L1295) · `:= ih fun s hs => each s (List.mem_cons_of_mem _ hs)`
- Checked inside [C26.cfUniformFailure / union](C26.lean#L1298) · `:= le_trans (cfFailureUnion μ events) totals`

## Proposition 11.7 · Apply the budget to unordered pairs.

For N labelled locations, assign an event Aᵢⱼ to each pair i < j < N. Suppose μ(Aᵢⱼ) ≤ 2p for every such pair. Then the measure of their union is at most N(N−1)p. A coincident pair may be assigned the empty event. The bound holds for N=0 and N=1, when the union is empty.

Checked inline · 11. How many lengths must survive? · PDF code p. 68 · EPUB c11.xhtml · [C26.cfPairFailure](C26.lean#L1308)

```lean
theorem cfPairFailure {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (n : Nat)
    (failure : Nat × Nat → Set Ω) (p : ENNReal)
    (bound : ∀ i j, i < j → j < n → μ (failure (i,j)) ≤ 2*p) :
    μ (((cfPairs n).map failure).foldr (· ∪ ·) ∅) ≤
      (↑(n*(n-1)) : ENNReal)*p
```

- Checked inside [C26.cfPairFailure / each](C26.lean#L1314) · `: ∀ s ∈ (cfPairs n).map failure, μ s ≤ 2*p`
- Checked inside [C26.cfPairFailure / pair](C26.lean#L1317) · `:= (cfPairsFormula n).2.1 i j`
- Checked inside [C26.cfPairFailure / budget](C26.lean#L1320) · `:= (cfUniformFailure μ _ (2*p) 0 each).1`
- Checked inside [C26.cfPairFailure / sq](C26.lean#L1322) · `: 2*(cfPairs n).length+n = n*n`
- Checked inside [C26.cfPairFailure / count](C26.lean#L1324) · `: n*(n-1) = 2*(cfPairs n).length`

## Lemma 11.8 · Remove the unit-length restriction.

Let the m unscaled rows be independent measurable standard Gaussian vectors and let m>0. For a fixed vector v, write E(v) for the sum of its squared row readings divided by m. If 0<ε<1, the probability of |E(v)−‖v‖²| > ε‖v‖² is at most 2 exp(−mε²/8).

Checked inline · 11. How many lengths must survive? · PDF code p. 70 · EPUB c11.xhtml · [C26.cfGaussianRelative](C26.lean#L1349)

```lean
theorem cfGaussianRelative {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m d : Nat} (hm : 0 < m)
    (row : Fin m → Ω → EuclideanSpace ℝ (Fin d))
    (meas : ∀ i, Measurable (row i))
    (independent : iIndepFun row μ)
    (law : ∀ i, HasLaw (row i) (stdGaussian _) μ)
    (v : EuclideanSpace ℝ (Fin d))
    (e : ℝ) (he : 0 < e) (hlt : e < 1) :
    μ {ω | e*‖v‖^2 < |cfSketchEnergy row v ω - ‖v‖^2|} ≤
      2*ENNReal.ofReal (Real.exp (-(m:ℝ)*e^2/8))
```

- Checked inside [C26.cfGaussianRelative / hu](C26.lean#L1363) · `: ‖u‖ = 1`
- Checked inside [C26.cfGaussianRelative / scale](C26.lean#L1364) · `: ‖v‖ • u = v`
- Checked inside [C26.cfGaussianRelative / energy](C26.lean#L1365) · `(ω : Ω) : cfSketchEnergy row v ω = ‖v‖^2*cfSketchEnergy row u ω`
- Checked inside [C26.cfGaussianRelative / sumEq](C26.lean#L1368) · `: (∑ i, (innerSL ℝ v (row i ω))^2) = ‖v‖^2 * (∑ i, (innerSL ℝ u (row i ω))^2)`
- Checked inside [C26.cfGaussianRelative / lin](C26.lean#L1373) · `: innerSL ℝ v (row i ω) = ‖v‖ * innerSL ℝ u (row i ω)`
- Checked inside [C26.cfGaussianRelative / cut](C26.lean#L1380) · `: {ω | e*‖v‖^2 < |cfSketchEnergy row v ω - ‖v‖^2|} ⊆ {ω | e ≤ |cfSketchEnergy row u ω - 1|}`
- Checked inside [C26.cfGaussianRelative / tail](C26.lean#L1391) · `:= cfGaussianProjection hm u hu row meas independent law e he hlt`

## Theorem 11.9 · Simultaneous preservation of a fixed data set.

Fix N labelled points before drawing the Gaussian sketch from Lemma 11.8. The probability that there exist two labels in the data set whose squared distance changes by more than ε times that distance is at most N(N−1) exp(−mε²/8). Here the relative error is measured against the original squared distance.

Checked inline · 11. How many lengths must survive? · PDF code p. 71 · EPUB c11.xhtml · [C26.cfGaussianPairs](C26.lean#L1406)

```lean
theorem cfGaussianPairs {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m d : Nat} (hm : 0 < m) (n : Nat)
    (row : Fin m → Ω → EuclideanSpace ℝ (Fin d))
    (meas : ∀ i, Measurable (row i))
    (independent : iIndepFun row μ)
    (law : ∀ i, HasLaw (row i) (stdGaussian _) μ)
    (x : Nat → EuclideanSpace ℝ (Fin d))
    (e : ℝ) (he : 0 < e) (hlt : e < 1) :
    μ {ω | ∃ i j, i < n ∧ j < n ∧ e*‖x i-x j‖^2 <
        |cfSketchEnergy row (x i-x j) ω - ‖x i-x j‖^2|} ≤
      (↑(n*(n-1)) : ENNReal) *
        ENNReal.ofReal (Real.exp (-(m:ℝ)*e^2/8))
```

- Checked inside [C26.cfGaussianPairs / unionMem](C26.lean#L1421) · `(ω : Ω) (pairs : List (Nat × Nat)) : ω ∈ (pairs.map fail).foldr (· ∪ ·) ∅ ↔ ∃ ij ∈ pairs, ω ∈ fail ij`
- Checked inside [C26.cfGaussianPairs / hset](C26.lean#L1427) · `: {ω | ∃ i j, i < n ∧ j < n ∧ e*‖x i-x j‖^2 < |cfSketchEnergy row (x i-x j) ω - ‖x i-x j‖^2|} = ((cfPairs n).map fail).foldr (· ∪ ·) ∅`
- Checked inside [C26.cfGaussianPairs / flip](C26.lean#L1438) · `: x i-x j = -(x j-x i)`
- Checked inside [C26.cfGaussianPairs / eneg](C26.lean#L1439) · `(v : EuclideanSpace ℝ (Fin d)) : cfSketchEnergy row (-v) ω = cfSketchEnergy row v ω`

## Corollary 11.10 · A sufficient row count at confidence 1−δ.

Assume N≥2 and δ>0. Under the previous hypotheses, if mε²/8 ≥ log(N(N−1)/δ), then the probability that any pair fails is at most δ. In the confidence interpretation take δ<1.

Checked inline · 11. How many lengths must survive? · PDF code p. 73 · EPUB c11.xhtml · [C26.cfGaussianPairBudget](C26.lean#L1461)

```lean
theorem cfGaussianPairBudget {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m d : Nat} (hm : 0 < m) (n : Nat)
    (hn : 2 ≤ n) (row : Fin m → Ω → EuclideanSpace ℝ (Fin d))
    (meas : ∀ i, Measurable (row i))
    (independent : iIndepFun row μ)
    (law : ∀ i, HasLaw (row i) (stdGaussian _) μ)
    (x : Nat → EuclideanSpace ℝ (Fin d))
    (e : ℝ) (he : 0 < e) (hlt : e < 1) (δ : ℝ) (hd : 0 < δ)
    (budget : Real.log ((↑(n*(n-1)) : ℝ)/δ) ≤ (m:ℝ)*e^2/8) :
    μ {ω | ∃ i j, i < n ∧ j < n ∧ e*‖x i-x j‖^2 <
        |cfSketchEnergy row (x i-x j) ω - ‖x i-x j‖^2|} ≤
      ENNReal.ofReal δ
```

- Checked inside [C26.cfGaussianPairBudget / h](C26.lean#L1473) · `:= cfGaussianPairs hm n row meas independent law x e he hlt`
- Checked inside [C26.cfGaussianPairBudget / hk](C26.lean#L1480) · `: 0 < k`
- Checked inside [C26.cfGaussianPairBudget / hpos](C26.lean#L1481) · `: 0 < n * (n-1)`
- Checked inside [C26.cfGaussianPairBudget / hratio](C26.lean#L1484) · `: k/δ ≤ Real.exp t`
- Checked inside [C26.cfGaussianPairBudget / expNeg](C26.lean#L1488) · `: -(m:ℝ)*e^2/8 = -t`

## Corollary 11.11 · A deterministic choice exists.

Under Corollary 11.10 with 0<δ<1, some realization of the sketch preserves every squared distance in the data set to relative error at most ε.

Checked inline · 11. How many lengths must survive? · PDF code p. 74 · EPUB c11.xhtml · [C26.cfGaussianPairsExist](C26.lean#L1506)

```lean
theorem cfGaussianPairsExist {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m d : Nat} (hm : 0 < m) (n : Nat)
    (hn : 2 ≤ n) (row : Fin m → Ω → EuclideanSpace ℝ (Fin d))
    (meas : ∀ i, Measurable (row i))
    (independent : iIndepFun row μ)
    (law : ∀ i, HasLaw (row i) (stdGaussian _) μ)
    (x : Nat → EuclideanSpace ℝ (Fin d))
    (e : ℝ) (he : 0 < e) (hlt : e < 1)
    (δ : ℝ) (hd : 0 < δ) (hd1 : δ < 1)
    (budget : Real.log ((↑(n*(n-1)) : ℝ)/δ) ≤ (m:ℝ)*e^2/8) :
    ∃ ω, ∀ i j, i < n → j < n →
      |cfSketchEnergy row (x i-x j) ω - ‖x i-x j‖^2| ≤
        e*‖x i-x j‖^2
```

- Checked inside [C26.cfGaussianPairsExist / hF](C26.lean#L1522) · `: μ F < 1`
- Checked inside [C26.cfGaussianPairsExist / every](C26.lean#L1526) · `(ω : Ω) : ω ∈ F`

## Proposition 12.1 · A net with integer radius ratio.

For ρ equal to one quarter the ratio of outer to inner radii is nine. If the volume argument yields k times t raised to r at most (9t) raised to r for a positive t, then k ≤ 9ʳ.

Checked inline · 12. From a finite net to an entire sphere · PDF code p. 76 · EPUB c12.xhtml · [C26.cfPacking](C26.lean#L1551)

```lean
theorem cfPacking (k t r : Nat) (ht : 0 < t)
    (h : k*t^r ≤ (9*t)^r) : k ≤ 9^r
```


## Lemma 12.2 · Absorb the unknown norm.

Let D be the unknown norm, α the bound on the tested values and E the desired bound. Express the net radius as ρ=a/b with b positive and 2a<b. If bD ≤ bα+2aD and bα ≤ (b−2a)E, then D ≤ E.

Checked inline · 12. From a finite net to an entire sphere · PDF code p. 77 · EPUB c12.xhtml · [C26.cfAbsorb](C26.lean#L1566)

```lean
theorem cfAbsorb {K : Type} [Lean.Grind.CommRing K]
     [LE K] [LT K]
    [Std.LawfulOrderLT K] [Std.IsLinearOrder K]
    [Lean.Grind.OrderedRing K]
    (a b D alpha E : K) (_hb : 0 < b) (gap : 2*a < b)
    (tested : b*D ≤ b*alpha+2*a*D)
    (budget : b*alpha ≤ (b-2*a)*E) : D ≤ E
```

- Checked inside [C26.cfAbsorb / absorbed](C26.lean#L1573) · `: (b-2*a)*D ≤ b*alpha`
- Checked inside [C26.cfAbsorb / combined](C26.lean#L1574) · `: (b-2*a)*D ≤ (b-2*a)*E`
- Checked inside [C26.cfAbsorb / other](C26.lean#L1578) · `:= Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left (show E < D by grind) (show 0 < b-2*a by grind)`

## Exercise 12.3 · Include the response.

A design has rank twelve. Its response is outside the column space. For ε equal to one half and δ equal to 1/64, give a sufficient row count by bounding 9 by 16 and log 2 by 7/10. Round up after the last multiplication.

Checked inline · 12. From a finite net to an entire sphere · PDF code p. 79 · EPUB c12.xhtml · [C26.cfAugmentedCount](C26.lean#L1600)

```lean
theorem cfAugmentedCount :
    9^13*128 ≤ 2^59 ∧
    10*5286 < 128*59*7 ∧ 128*59*7 ≤ 10*5287
```


## Exercise 12.4 · A tradeoff in net radius.

Compare ρ equal to one eighth with one quarter at fixed ε. Which gives the smaller coefficient of r in the sufficient Gaussian dimension, ignoring the confidence term?

Checked inline · 12. From a finite net to an entire sphere · PDF code p. 79 · EPUB c12.xhtml · [C26.cfNetChoice](C26.lean#L1612)

```lean
theorem cfNetChoice : 17^4 < 9^9 ∧ 16 < 4*9
```


## Proposition 12.5 · Volume bound for a separated set.

Let F be an r-dimensional real normed space. If ρ>0 and s is a finite set of unit vectors with d(x,y)>ρ for distinct members x and y, then |s|≤(1+2/ρ)ʳ.

Checked inline · 12. From a finite net to an entire sphere · PDF code p. 80 · EPUB c12.xhtml · [C26.cfVolumePacking](C26.lean#L1633)

```lean
theorem cfVolumePacking (s : Finset E) (ρ : ℝ) (hρ : 0 < ρ)
    (sphere : ∀ x ∈ s, ‖x‖ = 1)
    (separated : (s : Set E).Pairwise fun x y => ρ < dist x y) :
    (s.card : ℝ) ≤ (1 + 2/ρ) ^ finrank ℝ E
```

- Checked inside [C26.cfVolumePacking / ht](C26.lean#L1642) · `: 0 < t`
- Checked inside [C26.cfVolumePacking / hR](C26.lean#L1643) · `: 0 < R`
- Checked inside [C26.cfVolumePacking / disjoint](C26.lean#L1645) · `: Set.PairwiseDisjoint (s : Set E) fun x => ball x t`
- Checked inside [C26.cfVolumePacking / h](C26.lean#L1649) · `:= separated hx hy hxy`
- Checked inside [C26.cfVolumePacking / inside](C26.lean#L1653) · `: U ⊆ ball (0 : E) R`
- Checked inside [C26.cfVolumePacking / scaling](C26.lean#L1660) · `(x : E) (r : ℝ) (hr : 0 < r) : μ (ball x r) = ENNReal.ofReal (r^k) * μ (ball 0 1)`
- Checked inside [C26.cfVolumePacking / budget](C26.lean#L1663) · `: (s.card : ℝ≥0∞) * ENNReal.ofReal (t^k) * μ (ball 0 1) ≤ ENNReal.ofReal (R^k) * μ (ball 0 1)`
- Checked inside [C26.cfVolumePacking / canceled](C26.lean#L1674) · `:= (ENNReal.mul_le_mul_iff_left (measure_ball_pos μ (0 : E) zero_lt_one).ne' measure_ball_lt_top.ne).1 budget`
- Checked inside [C26.cfVolumePacking / realBudget](C26.lean#L1678) · `:= ENNReal.toReal_le_of_le_ofReal (pow_nonneg hR.le _) canceled`

## Proposition 12.6 · A quarter-net of controlled size.

The unit sphere of an r-dimensional real normed space has a finite subset s of size at most 9ʳ such that every unit vector is within distance 1/4 of some point of s.

Checked inline · 12. From a finite net to an entire sphere · PDF code p. 82 · EPUB c12.xhtml · [C26.cfQuarterNet](C26.lean#L1698)

```lean
theorem cfQuarterNet :
    ∃ s : Finset E, s.card ≤ 9 ^ finrank ℝ E ∧
      (∀ x ∈ s, ‖x‖ = 1) ∧
      ∀ x : E, ‖x‖ = 1 → ∃ y ∈ s, dist x y ≤ 1/4
```

- Checked inside [C26.cfQuarterNet / cap](C26.lean#L1707) · `(s : Finset E) (hs : onSphere s) (ha : apart s) : s.card ≤ N`
- Checked inside [C26.cfQuarterNet / h](C26.lean#L1709) · `:= cfVolumePacking s (1/4) (by norm_num) hs ha`
- Checked inside [C26.cfQuarterNet / ratio](C26.lean#L1710) · `: (1 + 2/(1/4:ℝ)) = 9`
- Checked inside [C26.cfQuarterNet / extend](C26.lean#L1713) · `(fuel : ℕ) : ∀ s : Finset E, onSphere s → apart s → N < s.card + fuel → ∃ t : Finset E, t.card ≤ N ∧ onSphere t ∧ ∀ x : E, ‖x‖ = 1 → ∃ y ∈ t, dist x y ≤ 1/4`
- Checked inside [C26.cfQuarterNet / fresh](C26.lean#L1727) · `: x ∉ s`
- Checked inside [C26.cfQuarterNet / bad](C26.lean#L1729) · `:= distance x mem`
- Checked inside [C26.cfQuarterNet / largerSphere](C26.lean#L1732) · `: onSphere (insert x s)`
- Checked inside [C26.cfQuarterNet / largerApart](C26.lean#L1737) · `: apart (insert x s)`

## Lemma 12.7 · Quarter-net controls the operator norm.

In a nonzero finite-dimensional real inner-product space let T be self-adjoint. If |q(y)|≤a for each point y of a quarter-net on the unit sphere, then ‖T‖≤2a.

Checked inline · 12. From a finite net to an entire sphere · PDF code p. 84 · EPUB c12.xhtml · [C26.cfQuarterCapture](C26.lean#L1779)

```lean
theorem cfQuarterCapture [Nontrivial F] (T : F →L[ℝ] F)
    (hT : IsSelfAdjoint T)
    (s : Finset F) (unit : ∀ y ∈ s, ‖y‖ = 1)
    (cover : ∀ x : F, ‖x‖ = 1 → ∃ y ∈ s, dist x y ≤ 1/4)
    (α : ℝ) (tested : ∀ y ∈ s, |⟪T y, y⟫_ℝ| ≤ α) : ‖T‖ ≤ 2*α
```

- Checked inside [C26.cfQuarterCapture / sphereNonempty](C26.lean#L1785) · `: (sphere (0:F) 1).Nonempty`
- Checked inside [C26.cfQuarterCapture / qcont](C26.lean#L1789) · `: Continuous q`
- Checked inside [C26.cfQuarterCapture / hx](C26.lean#L1793) · `: ‖x‖ = 1`
- Checked inside [C26.cfQuarterCapture / normAt](C26.lean#L1794) · `: ‖T‖ ≤ q x`
- Checked inside [C26.cfQuarterCapture / one](C26.lean#L1805) · `: ‖u‖ = 1`
- Checked inside [C26.cfQuarterCapture / hy1](C26.lean#L1810) · `:= unit y hy`
- Checked inside [C26.cfQuarterCapture / near](C26.lean#L1811) · `: ‖x-y‖ ≤ (4:ℝ)⁻¹`
- Checked inside [C26.cfQuarterCapture / first](C26.lean#L1813) · `: |⟪T (x-y), x⟫_ℝ| ≤ ‖T‖/4`
- Checked inside [C26.cfQuarterCapture / second](C26.lean#L1820) · `: |⟪T y, x-y⟫_ℝ| ≤ ‖T‖/4`
- Checked inside [C26.cfQuarterCapture / exactDifference](C26.lean#L1829) · `: ⟪T x,x⟫_ℝ = ⟪T y,y⟫_ℝ + ⟪T (x-y),x⟫_ℝ + ⟪T y,x-y⟫_ℝ`
- Checked inside [C26.cfQuarterCapture / expand](C26.lean#L1833) · `: q x ≤ q y + |⟪T (x-y),x⟫_ℝ| + |⟪T y,x-y⟫_ℝ|`
- Checked inside [C26.cfQuarterCapture / bound](C26.lean#L1837) · `: q y ≤ α`

## Lemma 12.8 · Self-adjointness of the error operator.

For any realized rows and a linear isometry Q, the operator T defined above is self-adjoint.

Checked inline · 12. From a finite net to an entire sphere · PDF code p. 86 · EPUB c12.xhtml · [C26.cfSubspaceSelfAdjoint](C26.lean#L1860)

```lean
theorem cfSubspaceSelfAdjoint (Q : F →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (row : Fin m → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    IsSelfAdjoint (cfSubspaceError Q row ω)
```


## Lemma 12.9 · Quadratic form of the error operator.

For every v in F, ⟨Tv,v⟩=E(Qv)−‖v‖².

Checked inline · 12. From a finite net to an entire sphere · PDF code p. 87 · EPUB c12.xhtml · [C26.cfSubspaceEnergy](C26.lean#L1874)

```lean
theorem cfSubspaceEnergy (Q : F →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (row : Fin m → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) (x : F) :
    ⟪cfSubspaceError Q row ω x, x⟫_ℝ =
      cfSketchEnergy row (Q x) ω - ‖x‖^2
```


## Lemma 12.10 · Measurability of uniform failure.

If every row is measurable, the event that some v in F has |E(Qv)−‖v‖²|>ε‖v‖² is measurable.

Checked inline · 12. From a finite net to an entire sphere · PDF code p. 88 · EPUB c12.xhtml · [C26.cfSubspaceFailureMeasurable](C26.lean#L1902)

```lean
theorem cfSubspaceFailureMeasurable
    (Q : F →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (row : Fin m → Ω → EuclideanSpace ℝ (Fin d))
    (meas : ∀ i, Measurable (row i)) (e : ℝ) :
    MeasurableSet {ω | ∃ v : F,
      e*‖v‖^2 < |cfSketchEnergy row (Q v) ω - ‖v‖^2|}
```

- Checked inside [C26.cfSubspaceFailureMeasurable / cont](C26.lean#L1912) · `(v) : Continuous (test v)`
- Checked inside [C26.cfSubspaceFailureMeasurable / openCut](C26.lean#L1915) · `(v) : IsOpen (cut v)`
- Checked inside [C26.cfSubspaceFailureMeasurable / openUnion](C26.lean#L1917) · `: IsOpen (⋃ v, cut v)`
- Checked inside [C26.cfSubspaceFailureMeasurable / measured](C26.lean#L1918) · `: Measurable (fun ω i => row i ω)`

## Theorem 12.11 · One draw for the whole subspace.

Let m>0 and 0<ε<1. Under the measurable independent standard Gaussian row model of Chapter 11, the probability of any v∈F for which |E(Qv)−‖v‖²|>ε‖v‖² is at most 2·9ʳ exp(−mε²/32).

Checked inline · 12. From a finite net to an entire sphere · PDF code p. 89 · EPUB c12.xhtml · [C26.cfGaussianSubspace](C26.lean#L1934)

```lean
theorem cfGaussianSubspace {μ : Measure Ω} (hm : 0 < m)
    (Q : F →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (row : Fin m → Ω → EuclideanSpace ℝ (Fin d))
    (meas : ∀ i, Measurable (row i))
    (independent : iIndepFun row μ)
    (law : ∀ i, HasLaw (row i) (stdGaussian _) μ)
    (e : ℝ) (he : 0 < e) (hlt : e < 1) :
    μ {ω | ∃ v : F, e*‖v‖^2 < |cfSketchEnergy row (Q v) ω - ‖v‖^2|} ≤
      2 * (↑(9 ^ finrank ℝ F : ℕ) : ENNReal) *
        ENNReal.ofReal (Real.exp (-(m:ℝ)*e^2/32))
```

- Checked inside [C26.cfGaussianSubspace / empty](C26.lean#L1946) · `: {ω | ∃ v : F, e*‖v‖^2 < |cfSketchEnergy row (Q v) ω - ‖v‖^2|} = (∅ : Set Ω)`
- Checked inside [C26.cfGaussianSubspace / containment](C26.lean#L1957) · `: {ω | ∃ v : F, e*‖v‖^2 < |cfSketchEnergy row (Q v) ω - ‖v‖^2|} ⊆ ⋃ y ∈ s, bad y`
- Checked inside [C26.cfGaussianSubspace / good](C26.lean#L1961) · `(y) (hy : y ∈ s) : |cfSketchEnergy row (Q y) ω - ‖Q y‖^2| ≤ (e/2)*‖Q y‖^2`
- Checked inside [C26.cfGaussianSubspace / tested](C26.lean#L1967) · `(y) (hy : y ∈ s) : |⟪T y, y⟫_ℝ| ≤ e/2`
- Checked inside [C26.cfGaussianSubspace / normLe](C26.lean#L1970) · `:= cfQuarterCapture T (cfSubspaceSelfAdjoint Q row ω) s unit cover (e/2) tested`
- Checked inside [C26.cfGaussianSubspace / check](C26.lean#L1974) · `: |cfSketchEnergy row (Q v) ω - ‖v‖^2| ≤ e*‖v‖^2`
- Checked inside [C26.cfGaussianSubspace / eventBound](C26.lean#L1986) · `(y : F) : μ (bad y) ≤ 2*p`
- Checked inside [C26.cfGaussianSubspace / tail](C26.lean#L1987) · `:= cfGaussianRelative hm row meas independent law (Q y) (e/2) (by positivity) (by linarith)`
- Checked inside [C26.cfGaussianSubspace / rate](C26.lean#L1989) · `: -(m:ℝ)*(e/2)^2/8 = -(m:ℝ)*e^2/32`

## Corollary 12.12 · A sufficient row threshold for a subspace.

Under Theorem 12.11, let δ>0. If mε²/32 ≥ r log 9 + log(2/δ), the probability of uniform failure is at most δ. For a confidence statement take δ<1.

Checked inline · 12. From a finite net to an entire sphere · PDF code p. 91 · EPUB c12.xhtml · [C26.cfGaussianSubspaceBudget](C26.lean#L2008)

```lean
theorem cfGaussianSubspaceBudget {μ : Measure Ω} (hm : 0 < m)
    (Q : F →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (row : Fin m → Ω → EuclideanSpace ℝ (Fin d))
    (meas : ∀ i, Measurable (row i))
    (independent : iIndepFun row μ)
    (law : ∀ i, HasLaw (row i) (stdGaussian _) μ)
    (e : ℝ) (he : 0 < e) (hlt : e < 1) (δ : ℝ) (hδ : 0 < δ)
    (budget : (finrank ℝ F : ℝ)*Real.log 9 + Real.log (2/δ) ≤
      (m:ℝ)*e^2/32) :
    μ {ω | ∃ v : F, e*‖v‖^2 < |cfSketchEnergy row (Q v) ω - ‖v‖^2|} ≤
      ENNReal.ofReal δ
```

- Checked inside [C26.cfGaussianSubspaceBudget / h](C26.lean#L2019) · `:= cfGaussianSubspace hm Q row meas independent law e he hlt`
- Checked inside [C26.cfGaussianSubspaceBudget / ratio](C26.lean#L2027) · `: (9:ℝ)^k*(2/δ) ≤ Real.exp t`
- Checked inside [C26.cfGaussianSubspaceBudget / expBudget](C26.lean#L2028) · `:= Real.exp_le_exp.mpr budget`
- Checked inside [C26.cfGaussianSubspaceBudget / opp](C26.lean#L2033) · `: -(m:ℝ)*e^2/32 = -t`

## Lemma 13.1 · The discarded odd factors.

The product of the positive even integers through 2k is no larger than the factorial of 2k.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 93 · EPUB c13.xhtml · [C26.cfCosh](C26.lean#L2072)

```lean
theorem cfCosh (k : Nat) : cfEvenProd k ≤ cfFact (2*k)
```


## Proposition 13.2 · Choose the lower tilt.

Six times the expression −λε+3λ²/2 is (3λ−ε)²−ε². The minimum at λ equal to ε/3 is therefore minus ε²/6 for positive ε.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 93 · EPUB c13.xhtml · [C26.cfLowerTilt](C26.lean#L2096)

```lean
theorem cfLowerTilt (l e : Int) :
    -6*l*e+9*l^2 = (3*l-e)^2-e^2
```


## Exercise 13.3 · The sparse input test.

For x a coordinate vector, compare the true lower-tail probability with the exponential estimate proved below. Which step in the derivation loses information even about a single row?

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 94 · EPUB c13.xhtml · [C26.cfMomentLoss](C26.lean#L2107)

```lean
theorem cfMomentLoss (l : Int) :
    (2-2*l+3*l^2)-(2-2*l+l^2) = 2*l^2
```


## Exercise 13.4 · Buy a subspace guarantee.

Use the net radius one quarter for a rank-eight design and no additional response direction. With ε equal to one half and δ equal to one sixteenth, certify a sufficient row count using 9 < 16 and log 2 < 7/10.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 94 · EPUB c13.xhtml · [C26.cfSignRows](C26.lean#L2118)

```lean
theorem cfSignRows :
    32*9^8 < 2^37 ∧
    3315*10 < 128*37*7 ∧ 128*37*7 ≤ 3316*10
```


## Proposition 13.5 · Integrating one sign.

For one fair sign S and real a,t, E exp(taS)=cosh(ta).

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 95 · EPUB c13.xhtml · [C26.cfFairSignMGF](C26.lean#L2145)

```lean
theorem cfFairSignMGF (S : Ω → ℝ)
    (h : HasLaw S (bernoulliMeasure 1 (-1) cfFairHalf) μ)
    (a t : ℝ) :
    mgf (fun ω => a*S ω) μ t = Real.cosh (t*a)
```

- Checked inside [C26.cfFairSignMGF / hg](C26.lean#L2150) · `: Continuous g`

## Proposition 13.6 · Multiplication of moments.

For the independent signs above, M(Z,t)=∏ cosh(txᵢ), and exp(tZ) is integrable.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 96 · EPUB c13.xhtml · [C26.cfSignLinearMGF](C26.lean#L2163)

```lean
theorem cfSignLinearMGF {n : ℕ} (S : Fin n → Ω → ℝ)
    (meas : ∀ i, Measurable (S i)) (ind : iIndepFun S μ)
    (law : ∀ i, HasLaw (S i) (bernoulliMeasure 1 (-1) cfFairHalf) μ)
    (x : Fin n → ℝ) (t : ℝ) :
    (mgf (fun ω => ∑ i, x i * S i ω) μ t =
      ∏ i, Real.cosh (t*x i)) ∧
    Integrable (fun ω => Real.exp (t*(∑ i, x i*S i ω))) μ
```

- Checked inside [C26.cfSignLinearMGF / wMeas](C26.lean#L2171) · `(i) : Measurable (W i)`
- Checked inside [C26.cfSignLinearMGF / wInd](C26.lean#L2172) · `: iIndepFun W μ`
- Checked inside [C26.cfSignLinearMGF / hprob](C26.lean#L2174) · `: IsProbabilityMeasure μ`
- Checked inside [C26.cfSignLinearMGF / expInt](C26.lean#L2175) · `(i : Fin n) : Integrable (fun ω => Real.exp (t*W i ω)) μ`
- Checked inside [C26.cfSignLinearMGF / applySum](C26.lean#L2180) · `(ω : Ω) : (∑ i, W i) ω = ∑ i, x i*S i ω`
- Checked inside [C26.cfSignLinearMGF / hInt](C26.lean#L2186) · `:= iIndepFun.integrable_exp_mul_sum (t := t) (X := W) wInd wMeas (s := Finset.univ) (fun i _ => expInt i)`

## Lemma 13.7 · A Gaussian bound on the product.

The product is at most exp(t² ∑ xᵢ²/2).

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 97 · EPUB c13.xhtml · [C26.cfSignCoshProduct](C26.lean#L2197)

```lean
theorem cfSignCoshProduct {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    (∏ i, Real.cosh (t*x i)) ≤ Real.exp (t^2*(∑ i, (x i)^2)/2)
```

- Checked inside [C26.cfSignCoshProduct / prod](C26.lean#L2200) · `(u : Finset (Fin n)) : (∏ i ∈ u, Real.cosh (t*x i)) ≤ ∏ i ∈ u, Real.exp ((t*x i)^2/2)`

## Corollary 13.8 · Two one-sided tails.

If ∑ xᵢ²=1 and a>0, then each of P(Z≥a) and P(Z≤−a) is at most exp(−a²/2).

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 97 · EPUB c13.xhtml · [C26.cfSignLinearTails](C26.lean#L2223)

```lean
theorem cfSignLinearTails {n : ℕ} (S : Fin n → Ω → ℝ)
    (meas : ∀ i, Measurable (S i)) (ind : iIndepFun S μ)
    (law : ∀ i, HasLaw (S i) (bernoulliMeasure 1 (-1) cfFairHalf) μ)
    (x : Fin n → ℝ) (unit : ∑ i, (x i)^2 = 1)
    (a : ℝ) (ha : 0 < a) :
    μ.real {ω | a ≤ ∑ i, x i*S i ω} ≤ Real.exp (-(a^2)/2) ∧
    μ.real {ω | (∑ i, x i*S i ω) ≤ -a} ≤ Real.exp (-(a^2)/2)
```

- Checked inside [C26.cfSignLinearTails / hprob](C26.lean#L2230) · `: IsProbabilityMeasure μ`
- Checked inside [C26.cfSignLinearTails / h](C26.lean#L2233) · `:= measure_ge_le_exp_mul_mgf a ha.le int`
- Checked inside [C26.cfSignLinearTails / bound](C26.lean#L2236) · `:= cfSignCoshProduct x a`
- Checked inside [C26.cfSignLinearTails / h](C26.lean#L2243) · `:= measure_le_le_exp_mul_mgf (-a) (neg_nonpos.mpr ha.le) int`
- Checked inside [C26.cfSignLinearTails / bound](C26.lean#L2246) · `:= cfSignCoshProduct x (-a)`

## Theorem 13.9 · Gaussian averaging.

Suppose Z is measurable and every real exponential tilt exp(tZ) is integrable, with E exp(tZ)≤exp(t²/2). For 0≤λ<1/2, the function exp(λZ²) is integrable and has expectation at most (1−2λ) raised to minus one half.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 99 · EPUB c13.xhtml · [C26.cfSquareFromLinear](C26.lean#L2263)

```lean
theorem cfSquareFromLinear [IsProbabilityMeasure μ] (Z : Ω → ℝ)
    (meas : Measurable Z)
    (int : ∀ t : ℝ, Integrable (fun ω => Real.exp (t*Z ω)) μ)
    (bounded : ∀ t : ℝ, mgf Z μ t ≤ Real.exp (t^2/2))
    (l : ℝ) (hl : 0 ≤ l) (hlt : l < 1/2) :
    Integrable (fun ω => Real.exp (l*(Z ω)^2)) μ ∧
      mgf (fun ω => (Z ω)^2) μ l ≤ (Real.sqrt (1-2*l))⁻¹
```

- Checked inside [C26.cfSquareFromLinear / aSq](C26.lean#L2273) · `: a^2 = 2*l`
- Checked inside [C26.cfSquareFromLinear / exponent](C26.lean#L2274) · `(z : ℝ) : (a*z)^2/2 = l*z^2`
- Checked inside [C26.cfSquareFromLinear / row](C26.lean#L2277) · `(ω : Ω) : (∫⁻ g, f ω g ∂ν) = ENNReal.ofReal (Real.exp (l*(Z ω)^2))`
- Checked inside [C26.cfSquareFromLinear / shape](C26.lean#L2279) · `(g : ℝ) : (a*g)*Z ω = (a*Z ω)*g`
- Checked inside [C26.cfSquareFromLinear / col](C26.lean#L2287) · `(g : ℝ) : (∫⁻ ω, f ω g ∂μ) ≤ ENNReal.ofReal (Real.exp (l*g^2))`
- Checked inside [C26.cfSquareFromLinear / square](C26.lean#L2295) · `:= cfSquareGaussian l hlt`
- Checked inside [C26.cfSquareFromLinear / swapped](C26.lean#L2296) · `: AEMeasurable (Function.uncurry f) (μ.prod ν)`
- Checked inside [C26.cfSquareFromLinear / hbound](C26.lean#L2300) · `: (∫⁻ ω, ENNReal.ofReal (Real.exp (l*(Z ω)^2)) ∂μ) ≤ ENNReal.ofReal ((Real.sqrt (1-2*l))⁻¹)`
- Checked inside [C26.cfSquareFromLinear / hIntegrable](C26.lean#L2312) · `: Integrable (fun ω => Real.exp (l*(Z ω)^2)) μ`

## Theorem 13.10 · Independent rows.

Let Z₁,…,Zₘ be independent measurable real row readings, each satisfying the integrability and linear moment hypotheses in the preceding theorem. Write Y=∑ Zᵢ². For 0<ε<1, P(Y≥m(1+ε))≤exp(−mε²/8).

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 100 · EPUB c13.xhtml · [C26.cfSquareSumUpper](C26.lean#L2328)

```lean
theorem cfSquareSumUpper {m : ℕ} (Z : Fin m → Ω → ℝ)
    (meas : ∀ i, Measurable (Z i)) (ind : iIndepFun Z μ)
    (int : ∀ i (t : ℝ), Integrable (fun ω => Real.exp (t*Z i ω)) μ)
    (bounded : ∀ i (t : ℝ), mgf (Z i) μ t ≤ Real.exp (t^2/2))
    (e : ℝ) (he : 0 < e) (hlt : e < 1) :
    μ.real {ω | (m:ℝ)*(1+e) ≤ ∑ i, (Z i ω)^2} ≤
      Real.exp (-(m:ℝ)*e^2/8)
```

- Checked inside [C26.cfSquareSumUpper / prob](C26.lean#L2339) · `: IsProbabilityMeasure μ`
- Checked inside [C26.cfSquareSumUpper / hX](C26.lean#L2340) · `(i) : Measurable (X i)`
- Checked inside [C26.cfSquareSumUpper / iX](C26.lean#L2341) · `: iIndepFun X μ`
- Checked inside [C26.cfSquareSumUpper / hp](C26.lean#L2343) · `: 0 < 1+e`
- Checked inside [C26.cfSquareSumUpper / up](C26.lean#L2344) · `: 1-2*u = (1+e)⁻¹`
- Checked inside [C26.cfSquareSumUpper / zu](C26.lean#L2348) · `: 0 ≤ u`
- Checked inside [C26.cfSquareSumUpper / ut](C26.lean#L2349) · `: u < 1/2`
- Checked inside [C26.cfSquareSumUpper / pos](C26.lean#L2350) · `: 0 < (1+e)⁻¹`
- Checked inside [C26.cfSquareSumUpper / ha](C26.lean#L2352) · `: 0 < a`
- Checked inside [C26.cfSquareSumUpper / rows](C26.lean#L2353) · `(i : Fin m)`
- Checked inside [C26.cfSquareSumUpper / total](C26.lean#L2355) · `: Integrable (fun ω => Real.exp (u*Y ω)) μ`
- Checked inside [C26.cfSquareSumUpper / eachNonneg](C26.lean#L2357) · `(i : Fin m) : 0 ≤ mgf (X i) μ u`
- Checked inside [C26.cfSquareSumUpper / prod](C26.lean#L2359) · `(s : Finset (Fin m)) : (∏ i ∈ s, mgf (X i) μ u) ≤ ∏ _ ∈ s, a`
- Checked inside [C26.cfSquareSumUpper / mgfLe](C26.lean#L2368) · `: mgf Y μ u ≤ a^m`
- Checked inside [C26.cfSquareSumUpper / aEq](C26.lean#L2372) · `: a^m = Real.exp ((m:ℝ)/2 * Real.log (1+e))`
- Checked inside [C26.cfSquareSumUpper / ux](C26.lean#L2378) · `: -u*((m:ℝ)*(1+e)) = -(m:ℝ)*e/2`
- Checked inside [C26.cfSquareSumUpper / evalY](C26.lean#L2381) · `(ω : Ω) : Y ω = ∑ i, (Z i ω)^2`
- Checked inside [C26.cfSquareSumUpper / t](C26.lean#L2384) · `:= measure_ge_le_exp_mul_mgf ((m:ℝ)*(1+e)) zu total`
- Checked inside [C26.cfSquareSumUpper / rate](C26.lean#L2396) · `:= (cfGaussianRates e he.le hlt).1`
- Checked inside [C26.cfSquareSumUpper / mass](C26.lean#L2397) · `: 0 ≤ (m:ℝ)`

## Corollary 13.11 · The actual fair-sign row law.

Fix a unit coefficient vector x. Within each row let entries be independent measurable fair signs. Suppose also that the row vectors are independent of one another. Then Y=∑ⱼ(∑ᵢ xᵢ Sⱼᵢ)² obeys the independent-row upper bound.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 102 · EPUB c13.xhtml · [C26.cfFairSignUpper](C26.lean#L2406)

```lean
theorem cfFairSignUpper {m n : ℕ} (S : Fin m → Ω → Fin n → ℝ)
    (meas : ∀ j i, Measurable (fun ω => S j ω i))
    (coord : ∀ j, iIndepFun (fun i ω => S j ω i) μ)
    (rows : iIndepFun S μ)
    (law : ∀ j i, HasLaw (fun ω => S j ω i)
      (bernoulliMeasure 1 (-1) cfFairHalf) μ)
    (x : Fin n → ℝ) (unit : ∑ i, (x i)^2 = 1)
    (e : ℝ) (he : 0 < e) (hlt : e < 1) :
    μ.real {ω | (m:ℝ)*(1+e) ≤ ∑ j, (∑ i, x i*S j ω i)^2} ≤
      Real.exp (-(m:ℝ)*e^2/8)
```

- Checked inside [C26.cfFairSignUpper / zMeas](C26.lean#L2417) · `(j) : Measurable (z j)`
- Checked inside [C26.cfFairSignUpper / zInd](C26.lean#L2420) · `: iIndepFun z μ`
- Checked inside [C26.cfFairSignUpper / zInt](C26.lean#L2422) · `(j) (t : ℝ) : Integrable (fun ω => Real.exp (t*z j ω)) μ`
- Checked inside [C26.cfFairSignUpper / zBound](C26.lean#L2426) · `(j) (t : ℝ) : mgf (z j) μ t ≤ Real.exp (t^2/2)`

## Proposition 13.12 · The law of one weighted sign.

If a real random variable S is a fair sign, then aS takes each of the values a and −a with mass one half, with both masses at the same point when a=0.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 104 · EPUB c13.xhtml · [C26.cfWeightedSignLaw](C26.lean#L2455)

```lean
theorem cfWeightedSignLaw (S : Ω → ℝ)
    (hs : HasLaw S (bernoulliMeasure 1 (-1) cfFairHalf) μ) (a : ℝ) :
    HasLaw (fun ω => a*S ω)
      (bernoulliMeasure a (-a) cfFairHalf) μ
```

- Checked inside [C26.cfWeightedSignLaw / scaleMeas](C26.lean#L2459) · `: Measurable (fun x : ℝ => a*x)`
- Checked inside [C26.cfWeightedSignLaw / ht](C26.lean#L2460) · `: (bernoulliMeasure (1:ℝ) (-1) cfFairHalf).map (fun x => a*x) = bernoulliMeasure a (-a) cfFairHalf`

## Proposition 13.13 · Adding an independent weighted sign.

Let U and V be independent measurable real variables on a probability space and suppose U has the fair law at a and −a. The law of U+V is the average of the laws of a+V and −a+V.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 105 · EPUB c13.xhtml · [C26.cfSignSumLaw](C26.lean#L2479)

```lean
theorem cfSignSumLaw [IsProbabilityMeasure μ] (U V : Ω → ℝ) (a : ℝ)
    (hs : HasLaw U (bernoulliMeasure a (-a) cfFairHalf) μ)
    (uMeas : Measurable U) (vMeas : Measurable V)
    (ind : IndepFun U V μ) :
    μ.map (fun ω => U ω + V ω) =
      (1/2:ℝ≥0) • μ.map (fun ω => a+V ω) +
        (1/2:ℝ≥0) • μ.map (fun ω => -a+V ω)
```

- Checked inside [C26.cfSignSumLaw / hp](C26.lean#L2489) · `: unitInterval.toNNReal cfFairHalf = (1/2:ℝ≥0)`
- Checked inside [C26.cfSignSumLaw / hn](C26.lean#L2493) · `: unitInterval.toNNReal (unitInterval.symm cfFairHalf) = (1/2:ℝ≥0)`
- Checked inside [C26.cfSignSumLaw / plus](C26.lean#L2503) · `: Measurable (fun t : ℝ => a+t)`
- Checked inside [C26.cfSignSumLaw / minus](C26.lean#L2504) · `: Measurable (fun t : ℝ => -a+t)`

## Corollary 13.14 · The expectation recurrence.

Under the preceding hypotheses, suppose f is measurable and both f(a+V) and f(−a+V) are integrable. Then f(U+V) is integrable and its expectation is the average of the two translated expectations.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 106 · EPUB c13.xhtml · [C26.cfSignExpectation](C26.lean#L2516)

```lean
theorem cfSignExpectation [IsProbabilityMeasure μ]
    (U V : Ω → ℝ) (a : ℝ)
    (hs : HasLaw U (bernoulliMeasure a (-a) cfFairHalf) μ)
    (uMeas : Measurable U) (vMeas : Measurable V)
    (ind : IndepFun U V μ)
    (f : ℝ → ℝ) (fMeas : Measurable f)
    (plus : Integrable (fun ω => f (a+V ω)) μ)
    (minus : Integrable (fun ω => f (-a+V ω)) μ) :
    Integrable (fun ω => f (U ω+V ω)) μ ∧
    (∫ ω, f (U ω+V ω) ∂μ) =
      ((∫ ω, f (a+V ω) ∂μ)+(∫ ω, f (-a+V ω) ∂μ))/2
```

- Checked inside [C26.cfSignExpectation / pMeas](C26.lean#L2530) · `: Measurable P`
- Checked inside [C26.cfSignExpectation / nMeas](C26.lean#L2531) · `: Measurable N`
- Checked inside [C26.cfSignExpectation / tMeas](C26.lean#L2532) · `: Measurable T`
- Checked inside [C26.cfSignExpectation / pInt](C26.lean#L2533) · `: Integrable f (μ.map P)`
- Checked inside [C26.cfSignExpectation / nInt](C26.lean#L2536) · `: Integrable f (μ.map N)`
- Checked inside [C26.cfSignExpectation / ht](C26.lean#L2539) · `: μ.map T = (1/2:ℝ≥0) • μ.map P + (1/2:ℝ≥0) • μ.map N`

## Lemma 13.15 · A partial row is measurable.

A finite sum of measurable weighted entries on the same probability space is measurable.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 107 · EPUB c13.xhtml · [C26.cfPartialRowMeas](C26.lean#L2581)

```lean
theorem cfPartialRowMeas (s : Finset (Fin n)) :
    Measurable (cfPartialRow U s)
```

- Checked inside [C26.cfPartialRowMeas / pointwise](C26.lean#L2583) · `(ω : Ω) : cfPartialRow U s ω = ∑ i ∈ s, U i ω`

## Lemma 13.16 · Integrability on a finite row.

Let Uᵢ be independent measurable weighted signs with the fair laws at xᵢ and −xᵢ. If V is their sum over a finite set and f is measurable and real-valued, then f(V) is integrable.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 108 · EPUB c13.xhtml · [C26.cfPartialRowIntegral](C26.lean#L2596)

```lean
theorem cfPartialRowIntegral (s : Finset (Fin n))
    (f : ℝ → ℝ) (hf : Measurable f) :
    Integrable (fun ω => f (cfPartialRow U s ω)) μ
```

- Checked inside [C26.cfPartialRowIntegral / prob](C26.lean#L2600) · `: IsProbabilityMeasure μ`
- Checked inside [C26.cfPartialRowIntegral / hmeas](C26.lean#L2605) · `:= cfPartialRowMeas U meas s`
- Checked inside [C26.cfPartialRowIntegral / hiDep](C26.lean#L2606) · `: IndepFun (U i) (cfPartialRow U s) μ`
- Checked inside [C26.cfPartialRowIntegral / p](C26.lean#L2608) · `:= ih (fun t => f (x i+t)) (hf.comp (measurable_const.add measurable_id))`
- Checked inside [C26.cfPartialRowIntegral / q](C26.lean#L2610) · `:= ih (fun t => f (-x i+t)) (hf.comp (measurable_const.add measurable_id))`
- Checked inside [C26.cfPartialRowIntegral / h](C26.lean#L2612) · `:= (cfSignExpectation (U i) (cfPartialRow U s) (x i) (law i) (meas i) hmeas hiDep f hf p q).1`

## Theorem 13.17 · Second and fourth moments of a sign row.

Under the preceding hypotheses, put H=∑ xᵢ² and K=∑ xᵢ⁴ over the partial row. Its sum V satisfies E V²=H and E V⁴=3H²−2K.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 109 · EPUB c13.xhtml · [C26.cfSignRowMoments](C26.lean#L2623)

```lean
theorem cfSignRowMoments (s : Finset (Fin n)) :
    (∫ ω, (cfPartialRow U s ω)^2 ∂μ) = ∑ i ∈ s, (x i)^2 ∧
    (∫ ω, (cfPartialRow U s ω)^4 ∂μ) =
      3*(∑ i ∈ s, (x i)^2)^2 - 2*(∑ i ∈ s, (x i)^4)
```

- Checked inside [C26.cfSignRowMoments / prob](C26.lean#L2628) · `: IsProbabilityMeasure μ`
- Checked inside [C26.cfSignRowMoments / hV](C26.lean#L2634) · `:= cfPartialRowMeas U meas s`
- Checked inside [C26.cfSignRowMoments / hInd](C26.lean#L2635) · `: IndepFun (U i) V μ`
- Checked inside [C26.cfSignRowMoments / ea](C26.lean#L2637) · `(k : ℕ) : (∫ ω, (U i ω+V ω)^k ∂μ) = ∫ ω, ((a+V ω)^k + (-a+V ω)^k)/2 ∂μ`
- Checked inside [C26.cfSignRowMoments / fp](C26.lean#L2640) · `: Measurable (fun t : ℝ => t^k)`
- Checked inside [C26.cfSignRowMoments / hplus](C26.lean#L2641) · `: Integrable (fun ω => (a+V ω)^k) μ`
- Checked inside [C26.cfSignRowMoments / hminus](C26.lean#L2644) · `: Integrable (fun ω => (-a+V ω)^k) μ`
- Checked inside [C26.cfSignRowMoments / p2](C26.lean#L2650) · `(ω : Ω) : ((a+V ω)^2 + (-a+V ω)^2)/2 = (V ω)^2+a^2`
- Checked inside [C26.cfSignRowMoments / p4](C26.lean#L2652) · `(ω : Ω) : ((a+V ω)^4 + (-a+V ω)^4)/2 = (V ω)^4 + 6*a^2*(V ω)^2 + a^4`
- Checked inside [C26.cfSignRowMoments / e2](C26.lean#L2654) · `: Integrable (fun ω => (V ω)^2) μ`
- Checked inside [C26.cfSignRowMoments / e4](C26.lean#L2657) · `: Integrable (fun ω => (V ω)^4) μ`
- Checked inside [C26.cfSignRowMoments / one](C26.lean#L2660) · `: μ.real Set.univ = 1`
- Checked inside [C26.cfSignRowMoments / mid](C26.lean#L2670) · `: Integrable (fun ω => 6*a^2*(V ω)^2) μ`
- Checked inside [C26.cfSignRowMoments / upper](C26.lean#L2672) · `: Integrable (fun ω => (V ω)^4 + 6*a^2*(V ω)^2) μ`

## Lemma 13.18 · A quadratic bound for a negative exponential.

For u≥0, exp(−u)≤1−u+u²/2.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 110 · EPUB c13.xhtml · [C26.cfNegativeExpQuadratic](C26.lean#L2694)

```lean
theorem cfNegativeExpQuadratic (u : ℝ) (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1-u+u^2/2
```

- Checked inside [C26.cfNegativeExpQuadratic / hp](C26.lean#L2696) · `: 0 ≤ 1-u+u^2/2`
- Checked inside [C26.cfNegativeExpQuadratic / h](C26.lean#L2697) · `:= mul_le_mul_of_nonneg_left (Real.quadratic_le_exp_of_nonneg hu) hp`
- Checked inside [C26.cfNegativeExpQuadratic / hprod](C26.lean#L2699) · `: (1-u+u^2/2)*(1+u+u^2/2) = 1+u^4/4`

## Proposition 13.19 · The negative square tilt.

Let Z be measurable on a probability space, with integrable second and fourth powers, E Z²=1 and E Z⁴≤3. For λ≥0, exp(−λZ²) is integrable and has expectation at most exp(−λ+3λ²/2).

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 111 · EPUB c13.xhtml · [C26.cfNegativeSquareTilt](C26.lean#L2711)

```lean
theorem cfNegativeSquareTilt [IsProbabilityMeasure μ] (Z : Ω → ℝ)
    (meas : Measurable Z) (moment2 : ∫ ω, (Z ω)^2 ∂μ = 1)
    (moment4 : ∫ ω, (Z ω)^4 ∂μ ≤ 3)
    (int2 : Integrable (fun ω => (Z ω)^2) μ)
    (int4 : Integrable (fun ω => (Z ω)^4) μ)
    (l : ℝ) (hl : 0 ≤ l) :
    Integrable (fun ω => Real.exp (-(l*(Z ω)^2))) μ ∧
      mgf (fun ω => (Z ω)^2) μ (-l) ≤ Real.exp (-l+3*l^2/2)
```

- Checked inside [C26.cfNegativeSquareTilt / bnd](C26.lean#L2721) · `(ω) : F ω ≤ 1`
- Checked inside [C26.cfNegativeSquareTilt / fInt](C26.lean#L2725) · `: Integrable F μ`
- Checked inside [C26.cfNegativeSquareTilt / gInt](C26.lean#L2730) · `: Integrable G μ`
- Checked inside [C26.cfNegativeSquareTilt / tangent](C26.lean#L2733) · `(ω) : F ω ≤ G ω`
- Checked inside [C26.cfNegativeSquareTilt / z](C26.lean#L2734) · `:= cfNegativeExpQuadratic (l*(Z ω)^2) (by positivity)`
- Checked inside [C26.cfNegativeSquareTilt / one](C26.lean#L2743) · `: μ.real Set.univ = 1`
- Checked inside [C26.cfNegativeSquareTilt / p2](C26.lean#L2744) · `: Integrable (fun ω => l*(Z ω)^2) μ`
- Checked inside [C26.cfNegativeSquareTilt / p4](C26.lean#L2745) · `: Integrable (fun ω => (l^2/2)*(Z ω)^4) μ`
- Checked inside [C26.cfNegativeSquareTilt / p](C26.lean#L2747) · `: Integrable (fun ω => 1-l*(Z ω)^2) μ`
- Checked inside [C26.cfNegativeSquareTilt / h](C26.lean#L2756) · `:= Real.add_one_le_exp (-l+3*l^2/2)`

## Theorem 13.20 · Independent readings with a negative tilt.

Suppose m independent measurable readings each satisfy the moment and integrability hypotheses of the preceding proposition. If Y is the sum of their squares and ε>0, then P(Y≤m(1−ε))≤exp(−mε²/6).

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 112 · EPUB c13.xhtml · [C26.cfIndependentSignLower](C26.lean#L2765)

```lean
theorem cfIndependentSignLower {m : ℕ} (Z : Fin m → Ω → ℝ)
    (meas : ∀ i, Measurable (Z i)) (ind : iIndepFun Z μ)
    (moment2 : ∀ i, ∫ ω, (Z i ω)^2 ∂μ = 1)
    (moment4 : ∀ i, ∫ ω, (Z i ω)^4 ∂μ ≤ 3)
    (int2 : ∀ i, Integrable (fun ω => (Z i ω)^2) μ)
    (int4 : ∀ i, Integrable (fun ω => (Z i ω)^4) μ)
    (e : ℝ) (he : 0 < e) :
    μ.real {ω | (∑ i, (Z i ω)^2) ≤ (m:ℝ)*(1-e)} ≤
      Real.exp (-(m:ℝ)*e^2/6)
```

- Checked inside [C26.cfIndependentSignLower / hl](C26.lean#L2778) · `: 0 ≤ l`
- Checked inside [C26.cfIndependentSignLower / prob](C26.lean#L2779) · `: IsProbabilityMeasure μ`
- Checked inside [C26.cfIndependentSignLower / hX](C26.lean#L2780) · `(i) : Measurable (X i)`
- Checked inside [C26.cfIndependentSignLower / iX](C26.lean#L2781) · `: iIndepFun X μ`
- Checked inside [C26.cfIndependentSignLower / tilted](C26.lean#L2783) · `(i : Fin m)`
- Checked inside [C26.cfIndependentSignLower / eInt](C26.lean#L2786) · `(i : Fin m) : Integrable (fun ω => Real.exp (-l*X i ω)) μ`
- Checked inside [C26.cfIndependentSignLower / total](C26.lean#L2789) · `: Integrable (fun ω => Real.exp (-l*Y ω)) μ`
- Checked inside [C26.cfIndependentSignLower / eachNonneg](C26.lean#L2791) · `(i : Fin m) : 0 ≤ mgf (X i) μ (-l)`
- Checked inside [C26.cfIndependentSignLower / prod](C26.lean#L2793) · `(s : Finset (Fin m)) : (∏ i ∈ s, mgf (X i) μ (-l)) ≤ ∏ _ ∈ s, Real.exp b`
- Checked inside [C26.cfIndependentSignLower / mgfLe](C26.lean#L2803) · `: mgf Y μ (-l) ≤ Real.exp ((m:ℝ)*b)`
- Checked inside [C26.cfIndependentSignLower / evalY](C26.lean#L2807) · `(ω : Ω) : Y ω = ∑ i, (Z i ω)^2`
- Checked inside [C26.cfIndependentSignLower / bound](C26.lean#L2810) · `:= measure_le_le_exp_mul_mgf ((m:ℝ)*(1-e)) (neg_nonpos.mpr hl) total`

## Corollary 13.21 · The lower tail for fair-sign rows.

Fix a unit coefficient vector x. Let signs be independent within each row, with fair marginal laws, and suppose the row vectors are independent of one another. If Y is the sum of the squared row readings and ε>0, then P(Y≤m(1−ε))≤exp(−mε²/6).

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 114 · EPUB c13.xhtml · [C26.cfFairSignLower](C26.lean#L2829)

```lean
theorem cfFairSignLower {m n : ℕ} (S : Fin m → Ω → Fin n → ℝ)
    (meas : ∀ j i, Measurable (fun ω => S j ω i))
    (coord : ∀ j, iIndepFun (fun i ω => S j ω i) μ)
    (rows : iIndepFun S μ)
    (law : ∀ j i, HasLaw (fun ω => S j ω i)
      (bernoulliMeasure 1 (-1) cfFairHalf) μ)
    (x : Fin n → ℝ) (unit : ∑ i, (x i)^2 = 1)
    (e : ℝ) (he : 0 < e) :
    μ.real {ω | (∑ j, (∑ i, x i*S j ω i)^2) ≤ (m:ℝ)*(1-e)} ≤
      Real.exp (-(m:ℝ)*e^2/6)
```

- Checked inside [C26.cfFairSignLower / wMeas](C26.lean#L2841) · `(j i) : Measurable (W j i)`
- Checked inside [C26.cfFairSignLower / wInd](C26.lean#L2842) · `(j) : iIndepFun (W j) μ`
- Checked inside [C26.cfFairSignLower / wLaw](C26.lean#L2844) · `(j i) : HasLaw (W j i) (bernoulliMeasure (x i) (-x i) cfFairHalf) μ`
- Checked inside [C26.cfFairSignLower / eZ](C26.lean#L2847) · `(j ω) : Z j ω = ∑ i, x i*S j ω i`
- Checked inside [C26.cfFairSignLower / zMeas](C26.lean#L2849) · `(j) : Measurable (Z j)`
- Checked inside [C26.cfFairSignLower / zInd](C26.lean#L2851) · `: iIndepFun Z μ`
- Checked inside [C26.cfFairSignLower / eq](C26.lean#L2852) · `: Z = (fun j ω => ∑ i, x i*S j ω i)`
- Checked inside [C26.cfFairSignLower / zInt](C26.lean#L2856) · `(j) (k : ℕ) : Integrable (fun ω => (Z j ω)^k) μ`
- Checked inside [C26.cfFairSignLower / zMom](C26.lean#L2859) · `(j)`
- Checked inside [C26.cfFairSignLower / zTwo](C26.lean#L2861) · `(j) : (∫ ω, (Z j ω)^2 ∂μ) = 1`
- Checked inside [C26.cfFairSignLower / zFour](C26.lean#L2863) · `(j) : (∫ ω, (Z j ω)^4 ∂μ) ≤ 3`
- Checked inside [C26.cfFairSignLower / p](C26.lean#L2866) · `: 0 ≤ ∑ i, (x i)^4`

## Corollary 13.22 · The inclusive two-sided estimate.

In the fair-sign row model, for m>0 and 0<ε<1, the event ε≤|Y/m−1| has probability at most 2 exp(−mε²/8).

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 115 · EPUB c13.xhtml · [C26.cfFairSignTails](C26.lean#L2878)

```lean
theorem cfFairSignTails {m n : ℕ} (hm : 0 < m)
    (S : Fin m → Ω → Fin n → ℝ)
    (meas : ∀ j i, Measurable (fun ω => S j ω i))
    (coord : ∀ j, iIndepFun (fun i ω => S j ω i) μ)
    (rows : iIndepFun S μ)
    (law : ∀ j i, HasLaw (fun ω => S j ω i)
      (bernoulliMeasure 1 (-1) cfFairHalf) μ)
    (x : Fin n → ℝ) (unit : ∑ i, (x i)^2 = 1)
    (e : ℝ) (he : 0 < e) (hlt : e < 1) :
    let Y := fun ω => ∑ j, (∑ i, x i*S j ω i)^2
    μ.real {ω | e ≤ |Y ω/(m:ℝ)-1|} ≤
      2*Real.exp (-(m:ℝ)*e^2/8)
```

- Checked inside [C26.cfFairSignTails / prob](C26.lean#L2891) · `: IsProbabilityMeasure μ`
- Checked inside [C26.cfFairSignTails / mass](C26.lean#L2892) · `: 0 < (m:ℝ)`
- Checked inside [C26.cfFairSignTails / upper](C26.lean#L2893) · `:= cfFairSignUpper S meas coord rows law x unit e he hlt`
- Checked inside [C26.cfFairSignTails / lower](C26.lean#L2894) · `:= cfFairSignLower S meas coord rows law x unit e he`
- Checked inside [C26.cfFairSignTails / lo](C26.lean#L2895) · `: Real.exp (-(m:ℝ)*e^2/6) ≤ Real.exp (-(m:ℝ)*e^2/8)`
- Checked inside [C26.cfFairSignTails / event](C26.lean#L2898) · `: {ω | e ≤ |Y ω/(m:ℝ)-1|} = {ω | (m:ℝ)*(1+e) ≤ Y ω} ∪ {ω | Y ω ≤ (m:ℝ)*(1-e)}`

## Theorem 13.23 · The quarter-net transfer.

Fix a linear isometry Q from a real r-dimensional inner-product space F into the ambient space. If a fixed ambient unit vector fails the strict energy test at tolerance ε/2 with measure at most p, then the event that some vector in F fails the strict relative energy test at tolerance ε has measure at most 9ʳp.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 117 · EPUB c13.xhtml · [C26.cfQuarterNetTransfer](C26.lean#L2935)

```lean
theorem cfQuarterNetTransfer {m n : ℕ}
    (Q : F →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (row : Fin m → Ω → EuclideanSpace ℝ (Fin n))
    (e : ℝ) (p : ENNReal)
    (cut : ∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 →
      μ {ω | e/2 < |cfSketchEnergy row u ω - 1|} ≤ p) :
    μ {ω | ∃ v : F, e*‖v‖^2 <
      |cfSketchEnergy row (Q v) ω - ‖v‖^2|} ≤
        (↑(9 ^ finrank ℝ F : ℕ) : ENNReal)*p
```

- Checked inside [C26.cfQuarterNetTransfer / empty](C26.lean#L2946) · `: {ω | ∃ v : F, e*‖v‖^2 < |cfSketchEnergy row (Q v) ω - ‖v‖^2|} = (∅ : Set Ω)`
- Checked inside [C26.cfQuarterNetTransfer / containment](C26.lean#L2956) · `: {ω | ∃ v : F, e*‖v‖^2 < |cfSketchEnergy row (Q v) ω - ‖v‖^2|} ⊆ ⋃ y ∈ s, bad y`
- Checked inside [C26.cfQuarterNetTransfer / good](C26.lean#L2961) · `(y) (hy : y ∈ s) : |cfSketchEnergy row (Q y) ω - ‖Q y‖^2| ≤ (e/2)*‖Q y‖^2`
- Checked inside [C26.cfQuarterNetTransfer / tested](C26.lean#L2967) · `(y) (hy : y ∈ s) : |⟪T y, y⟫_ℝ| ≤ e/2`
- Checked inside [C26.cfQuarterNetTransfer / normLe](C26.lean#L2970) · `:= cfQuarterCapture T (cfSubspaceSelfAdjoint Q row ω) s unit cover (e/2) tested`
- Checked inside [C26.cfQuarterNetTransfer / check](C26.lean#L2974) · `: |cfSketchEnergy row (Q v) ω - ‖v‖^2| ≤ e*‖v‖^2`
- Checked inside [C26.cfQuarterNetTransfer / eventBound](C26.lean#L2987) · `(y : F) (hy : y ∈ s) : μ (bad y) ≤ p`
- Checked inside [C26.cfQuarterNetTransfer / one](C26.lean#L2988) · `: ‖Q y‖ = 1`

## Lemma 13.24 · A single direction in Euclidean coordinates.

In the fair-sign row model, for a fixed Euclidean unit vector u, the measure of the strict energy error event ε<|E(u)−1| is at most 2 exp(−mε²/8), when m>0 and 0<ε<1.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 119 · EPUB c13.xhtml · [C26.cfSignUnitVector](C26.lean#L3005)

```lean
theorem cfSignUnitVector {m n : ℕ} (hm : 0 < m)
    (S : Fin m → Ω → Fin n → ℝ)
    (meas : ∀ j i, Measurable (fun ω => S j ω i))
    (coord : ∀ j, iIndepFun (fun i ω => S j ω i) μ)
    (rows : iIndepFun S μ)
    (law : ∀ j i,
      HasLaw (fun ω => S j ω i) (bernoulliMeasure 1 (-1) cfFairHalf) μ)
    (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1)
    (e : ℝ) (he : 0 < e) (hlt : e < 1) :
    μ {ω | e < |cfSketchEnergy
        (fun j ω => WithLp.toLp 2 (S j ω)) u ω - 1|} ≤
      2*ENNReal.ofReal (Real.exp (-(m:ℝ)*e^2/8))
```

- Checked inside [C26.cfSignUnitVector / prob](C26.lean#L3017) · `: IsProbabilityMeasure μ`
- Checked inside [C26.cfSignUnitVector / unit](C26.lean#L3018) · `: ∑ i, (u i)^2 = 1`
- Checked inside [C26.cfSignUnitVector / energy](C26.lean#L3020) · `(ω : Ω) : cfSketchEnergy (fun j ω => WithLp.toLp 2 (S j ω)) u ω = (∑ j, (∑ i, u i * S j ω i)^2)/(m:ℝ)`
- Checked inside [C26.cfSignUnitVector / subset](C26.lean#L3035) · `: B ⊆ D`
- Checked inside [C26.cfSignUnitVector / tail](C26.lean#L3040) · `: μ.real D ≤ 2*Real.exp (-(m:ℝ)*e^2/8)`

## Theorem 13.25 · A fair-sign embedding of a fixed subspace.

In the preceding fair-sign model, fix an r-dimensional subspace before the draw. For m>0 and 0<ε<1, the chance that some vector violates the closed relative energy band at tolerance ε is at most 2·9ʳ exp(−mε²/32).

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 120 · EPUB c13.xhtml · [C26.cfSignEmbedding](C26.lean#L3055)

```lean
theorem cfSignEmbedding {m n : ℕ} (hm : 0 < m)
    (Q : F →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (S : Fin m → Ω → Fin n → ℝ)
    (meas : ∀ j i, Measurable (fun ω => S j ω i))
    (coord : ∀ j, iIndepFun (fun i ω => S j ω i) μ)
    (rows : iIndepFun S μ)
    (law : ∀ j i,
      HasLaw (fun ω => S j ω i) (bernoulliMeasure 1 (-1) cfFairHalf) μ)
    (e : ℝ) (he : 0 < e) (hlt : e < 1) :
    μ {ω | ∃ v : F, e*‖v‖^2 < |cfSketchEnergy
        (fun j ω => WithLp.toLp 2 (S j ω)) (Q v) ω - ‖v‖^2|} ≤
      2 * (↑(9 ^ finrank ℝ F : ℕ) : ENNReal) *
        ENNReal.ofReal (Real.exp (-(m:ℝ)*e^2/32))
```

- Checked inside [C26.cfSignEmbedding / cut](C26.lean#L3069) · `(u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) : μ {ω | e/2 < |cfSketchEnergy (fun j ω => WithLp.toLp 2 (S j ω)) u ω - 1|} ≤ p`
- Checked inside [C26.cfSignEmbedding / h](C26.lean#L3072) · `:= cfSignUnitVector hm S meas coord rows law u hu (e/2) (by positivity) (by linarith)`
- Checked inside [C26.cfSignEmbedding / rate](C26.lean#L3074) · `: -(m:ℝ)*(e/2)^2/8 = -(m:ℝ)*e^2/32`

## Corollary 13.26 · A logarithmic row count.

With the preceding hypotheses and δ>0, if mε²/32≥r log 9+log(2/δ), the relative energy band fails with probability at most δ.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 121 · EPUB c13.xhtml · [C26.cfSignEmbeddingBudget](C26.lean#L3087)

```lean
theorem cfSignEmbeddingBudget {m n : ℕ} (hm : 0 < m)
    (Q : F →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (S : Fin m → Ω → Fin n → ℝ)
    (meas : ∀ j i, Measurable (fun ω => S j ω i))
    (coord : ∀ j, iIndepFun (fun i ω => S j ω i) μ)
    (rows : iIndepFun S μ)
    (law : ∀ j i,
      HasLaw (fun ω => S j ω i) (bernoulliMeasure 1 (-1) cfFairHalf) μ)
    (e : ℝ) (he : 0 < e) (hlt : e < 1) (δ : ℝ) (hδ : 0 < δ)
    (budget : (finrank ℝ F : ℝ)*Real.log 9 + Real.log (2/δ) ≤
      (m:ℝ)*e^2/32) :
    μ {ω | ∃ v : F, e*‖v‖^2 < |cfSketchEnergy
        (fun j ω => WithLp.toLp 2 (S j ω)) (Q v) ω - ‖v‖^2|} ≤
      ENNReal.ofReal δ
```

- Checked inside [C26.cfSignEmbeddingBudget / ratio](C26.lean#L3108) · `: (9:ℝ)^k*(2/δ) ≤ Real.exp t`
- Checked inside [C26.cfSignEmbeddingBudget / expBudget](C26.lean#L3109) · `:= Real.exp_le_exp.mpr budget`
- Checked inside [C26.cfSignEmbeddingBudget / opp](C26.lean#L3114) · `: -(m:ℝ)*e^2/32 = -t`

## Corollary 13.27 · The eight-dimensional budget.

For a fixed eight-dimensional subspace, 3316 independent fair-sign rows suffice for tolerance one half and failure probability at most one sixteenth.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 122 · EPUB c13.xhtml · [C26.cfSign3316](C26.lean#L3132)

```lean
theorem cfSign3316 {n : ℕ} (Q : F →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (dimension : finrank ℝ F = 8)
    (S : Fin 3316 → Ω → Fin n → ℝ)
    (meas : ∀ j i, Measurable (fun ω => S j ω i))
    (coord : ∀ j, iIndepFun (fun i ω => S j ω i) μ)
    (rows : iIndepFun S μ)
    (law : ∀ j i,
      HasLaw (fun ω => S j ω i)
        (bernoulliMeasure 1 (-1) cfFairHalf) μ) :
    μ {ω | ∃ v : F, (1/2:ℝ)*‖v‖^2 < |cfSketchEnergy
      (fun j ω => WithLp.toLp 2 (S j ω)) (Q v) ω - ‖v‖^2|} ≤
      ENNReal.ofReal (1/16)
```

- Checked inside [C26.cfSign3316 / expGt](C26.lean#L3146) · `: (2:ℝ) < Real.exp (7/10)`
- Checked inside [C26.cfSign3316 / logTwo](C26.lean#L3150) · `: Real.log 2 < (7/10:ℝ)`
- Checked inside [C26.cfSign3316 / logNine](C26.lean#L3152) · `: Real.log 9 ≤ 4*Real.log 2`
- Checked inside [C26.cfSign3316 / h](C26.lean#L3153) · `: Real.log 9 ≤ Real.log ((2:ℝ)^4)`
- Checked inside [C26.cfSign3316 / log32](C26.lean#L3156) · `: Real.log ((2:ℝ)/(1/16)) = 5*Real.log 2`

## Lemma 14.1 · Energy and inversion.

The two outputs of one unnormalized pair transformation have twice the incoming energy. Applying the operation a second time gives twice each original coordinate.

Checked inline · 14. Spread the mass before taking samples · PDF code p. 125 · EPUB c14.xhtml · [C26.cfPairStage](C26.lean#L3200)

```lean
theorem cfPairStage (a b : Int) :
    let p := cfButterfly a b
    p.1^2+p.2^2 = 2*(a^2+b^2) ∧
    cfButterfly p.1 p.2 = (2*a,2*b)
```


## Exercise 14.2 · Count additions exactly.

For n equal to 2 raised to k, let C(k) count all the additions and subtractions performed by the complete recursion, with C(0) zero. Derive a closed formula and evaluate it for n equal to 1024.

Checked inline · 14. Spread the mass before taking samples · PDF code p. 126 · EPUB c14.xhtml · [C26.cfStageCost](C26.lean#L3218)

```lean
theorem cfStageCost (k : Nat) :
    cfStages k = k*2^k ∧ cfStages 10 = 10240
```


## Proposition 14.3 · From entries to a row.

If a row of r squared entries has each scaled entry bounded by B, its scaled row energy is at most rB. Thus a simultaneous entry event suffices for a row bound without further probability loss.

Checked inline · 14. Spread the mass before taking samples · PDF code p. 127 · EPUB c14.xhtml · [C26.cfMixedRow](C26.lean#L3240)

```lean
theorem cfMixedRow (xs : List Nat) (B r : Nat)
    (h : ∀ x ∈ xs, x ≤ B) (g : xs.length = r) :
    cfEnergy xs ≤ r*B
```


## Exercise 14.4 · An exactly flat family.

Take a subspace generated by r distinct coordinate axes. Compute every row energy of HₙDQ exactly for this Q, and compare with the all-ones input in the absence of D.

Checked inline · 14. Spread the mass before taking samples · PDF code p. 127 · EPUB c14.xhtml · [C26.cfPeak](C26.lean#L3256)

```lean
theorem cfPeak :
    cfEnergy [1,1,1,1,1,1,1,1] = cfEnergy [8,0,0,0,0,0,0,0] ∧
    1 < 8
```


## Lemma 14.5 · Control one mixed entry.

For n>0 let H be a flat real matrix of order n, so that every entry has square 1/n. Let Q have unit columns. For one row i and column j, the probability that nWᵢⱼ² exceeds a² is at most 2 exp(−a²/2) for a>0.

Checked inline · 14. Spread the mass before taking samples · PDF code p. 129 · EPUB c14.xhtml · [C26.cfMixEntryTail](C26.lean#L3290)

```lean
theorem cfMixEntryTail (hn : 0 < n) (i : Fin n) (j : Fin r)
    (a : ℝ) (ha : 0 < a) :
    μ.real {ω | a^2 < (n : ℝ) * (cfMixedEntry S H Q i j ω)^2}
      ≤ 2 * Real.exp (-(a^2) / 2)
```

- Checked inside [C26.cfMixEntryTail / npos](C26.lean#L3297) · `: (0 : ℝ) < n`
- Checked inside [C26.cfMixEntryTail / dsq](C26.lean#L3298) · `: d^2 = (n : ℝ)`
- Checked inside [C26.cfMixEntryTail / xsq](C26.lean#L3299) · `(k : Fin n) : (x k)^2 = (Q k j)^2`
- Checked inside [C26.cfMixEntryTail / xunit](C26.lean#L3302) · `: ∑ k, (x k)^2 = 1`
- Checked inside [C26.cfMixEntryTail / y_eq](C26.lean#L3306) · `(ω : Ω) : Y ω = d * cfMixedEntry S H Q i j ω`
- Checked inside [C26.cfMixEntryTail / y_sq](C26.lean#L3310) · `(ω : Ω) : (Y ω)^2 = (n : ℝ) * (cfMixedEntry S H Q i j ω)^2`
- Checked inside [C26.cfMixEntryTail / sub](C26.lean#L3315) · `: {ω | a^2 < (n : ℝ) * (cfMixedEntry S H Q i j ω)^2} ⊆ U ∪ L`
- Checked inside [C26.cfMixEntryTail / hU](C26.lean#L3321) · `: Y ω < a`
- Checked inside [C26.cfMixEntryTail / hL](C26.lean#L3322) · `: -a < Y ω`
- Checked inside [C26.cfMixEntryTail / habs](C26.lean#L3323) · `: |Y ω| < a`
- Checked inside [C26.cfMixEntryTail / hs](C26.lean#L3324) · `:= (sq_lt_sq₀ (abs_nonneg _) ha.le).2 habs`

## Proposition 14.6 · Control all entries on one draw.

In the model of Lemma 14.5 with r columns, the probability that at least one scaled square exceeds a² is at most 2nr exp(−a²/2).

Checked inline · 14. Spread the mass before taking samples · PDF code p. 130 · EPUB c14.xhtml · [C26.cfMixAllEntries](C26.lean#L3341)

```lean
theorem cfMixAllEntries (hn : 0 < n) (a : ℝ) (ha : 0 < a) :
    μ.real {ω | ∃ i j, a^2 < (n : ℝ) * (cfMixedEntry S H Q i j ω)^2}
      ≤ (2 * n * r : ℝ) * Real.exp (-(a^2) / 2)
```

- Checked inside [C26.cfMixAllEntries / eql](C26.lean#L3347) · `: {ω | ∃ i j, a^2 < (n : ℝ) * (cfMixedEntry S H Q i j ω)^2} = ⋃ p, E p`

## Theorem 14.7 · The largest mixed row.

If n,r>0 and 0<γ<1, the probability that any scaled row energy n∑ⱼWᵢⱼ² exceeds 2r log(2nr/γ) is at most γ.

Checked inline · 14. Spread the mass before taking samples · PDF code p. 131 · EPUB c14.xhtml · [C26.cfMixRowBudget](C26.lean#L3366)

```lean
theorem cfMixRowBudget (hn : 0 < n) (hr : 0 < r) (γ : ℝ) (hg : 0 < γ)
    (hg1 : γ < 1) :
    μ.real {ω | ∃ i, (2 * r : ℝ) * Real.log (2 * n * r / γ) <
      (n : ℝ) * ∑ j, (cfMixedEntry S H Q i j ω)^2} ≤ γ
```

- Checked inside [C26.cfMixRowBudget / npos](C26.lean#L3371) · `: (0 : ℝ) < n`
- Checked inside [C26.cfMixRowBudget / rpos](C26.lean#L3372) · `: (0 : ℝ) < r`
- Checked inside [C26.cfMixRowBudget / n1](C26.lean#L3373) · `: (1 : ℝ) ≤ n`
- Checked inside [C26.cfMixRowBudget / r1](C26.lean#L3374) · `: (1 : ℝ) ≤ r`
- Checked inside [C26.cfMixRowBudget / Npos](C26.lean#L3376) · `: 0 < N`
- Checked inside [C26.cfMixRowBudget / hN](C26.lean#L3377) · `: 1 < N / γ`
- Checked inside [C26.cfMixRowBudget / log_pos](C26.lean#L3384) · `:= Real.log_pos hN`
- Checked inside [C26.cfMixRowBudget / ha](C26.lean#L3385) · `: 0 < a`
- Checked inside [C26.cfMixRowBudget / ha_sq](C26.lean#L3386) · `: a^2 = 2 * Real.log (N / γ)`
- Checked inside [C26.cfMixRowBudget / sub](C26.lean#L3388) · `: {ω | ∃ i, (2 * r : ℝ) * Real.log (2 * n * r / γ) < (n : ℝ) * ∑ j, (cfMixedEntry S H Q i j ω)^2} ⊆ {ω | ∃ i j, a^2 < (n : ℝ) * (cfMixedEntry S H Q i j ω)^2}`
- Checked inside [C26.cfMixRowBudget / each](C26.lean#L3394) · `(j : Fin r) : (n : ℝ) * (cfMixedEntry S H Q i j ω)^2 ≤ a^2`
- Checked inside [C26.cfMixRowBudget / hsum](C26.lean#L3397) · `:= Finset.sum_le_sum (s := Finset.univ) (fun j _ => each j)`
- Checked inside [C26.cfMixRowBudget / Htail](C26.lean#L3405) · `:= cfMixAllEntries S meas ind law H Q flat unit hn a ha`
- Checked inside [C26.cfMixRowBudget / exp_eq](C26.lean#L3406) · `: Real.exp (-(a^2) / 2) = (N / γ)⁻¹`
- Checked inside [C26.cfMixRowBudget / exponent](C26.lean#L3407) · `: -(2 * Real.log (N / γ)) / 2 = -Real.log (N / γ)`

## Lemma 14.8 · The support of a fair sign.

A real random variable with the fair two-point law at 1 and −1 has square one almost surely.

Checked inline · 14. Spread the mass before taking samples · PDF code p. 132 · EPUB c14.xhtml · [C26.cfMixSignsSquare](C26.lean#L3433)

```lean
theorem cfMixSignsSquare {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (S : Ω → ℝ)
    (law : HasLaw S (bernoulliMeasure 1 (-1) cfFairHalf) μ) :
    ∀ᵐ ω ∂μ, (S ω)^2 = 1
```

- Checked inside [C26.cfMixSignsSquare / sq_meas](C26.lean#L3438) · `: Measurable (fun x : ℝ => x^2)`
- Checked inside [C26.cfMixSignsSquare / good](C26.lean#L3440) · `: MeasurableSet {x : ℝ | x^2 = 1}`

## Proposition 14.9 · Preserve all column inner products.

Let the columns of H be orthonormal and let every sign sₖ satisfy sₖ²=1. The column Gram matrix of H D Q is the column Gram matrix of Q. The claim holds for any real input matrix Q.

Checked inline · 14. Spread the mass before taking samples · PDF code p. 133 · EPUB c14.xhtml · [C26.cfMixGram](C26.lean#L3455)

```lean
theorem cfMixGram (H : Fin n → Fin n → ℝ) (Q : Fin n → Fin r → ℝ)
    (s : Fin n → ℝ) (sign : ∀ k, (s k)^2 = 1)
    (orth : ∀ a b : Fin n, ∑ i, H i a * H i b = if a = b then 1 else 0)
    (a b : Fin r) :
    let W := fun i j => ∑ k, H i k * (s k * Q k j)
    ∑ i, W i a * W i b = ∑ k, Q k a * Q k b
```

- Checked inside [C26.cfMixGram / diag](C26.lean#L3486) · `: (if k = k then (1 : ℝ) else 0) = 1`

## Corollary 14.10 · Isometry on the same random draw.

If every diagonal entry has the fair sign law and H has orthonormal columns, the mixed column Gram matrix equals the original one almost surely.

Checked inline · 14. Spread the mass before taking samples · PDF code p. 134 · EPUB c14.xhtml · [C26.cfMixGramAE](C26.lean#L3502)

```lean
theorem cfMixGramAE {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (S : Fin n → Ω → ℝ)
    (law : ∀ k, HasLaw (S k) (bernoulliMeasure 1 (-1) cfFairHalf) μ)
    (H : Fin n → Fin n → ℝ) (Q : Fin n → Fin r → ℝ)
    (orth : ∀ a b : Fin n,
      ∑ i, H i a * H i b = if a = b then 1 else 0) :
    ∀ᵐ ω ∂μ, ∀ a b : Fin r,
      (∑ i, (∑ k, H i k * (S k ω * Q k a)) *
            (∑ k, H i k * (S k ω * Q k b))) = ∑ k, Q k a * Q k b
```

- Checked inside [C26.cfMixGramAE / squares](C26.lean#L3511) · `: ∀ᵐ ω ∂μ, ∀ k, (S k ω)^2 = 1`

## Proposition 14.11 · A deterministic cap.

Every row of a real matrix with orthonormal columns has squared length at most one.

Checked inline · 14. Spread the mass before taking samples · PDF code p. 135 · EPUB c14.xhtml · [C26.cfMixRowCap](C26.lean#L3522)

```lean
theorem cfMixRowCap (W : Fin n → Fin r → ℝ)
    (orth : ∀ a b : Fin r, ∑ i, W i a * W i b = if a = b then 1 else 0)
    (i : Fin n) : ∑ j, (W i j)^2 ≤ 1
```

- Checked inside [C26.cfMixRowCap / p_energy](C26.lean#L3529) · `: ∑ k, (p k)^2 = E`
- Checked inside [C26.cfMixRowCap / self](C26.lean#L3558) · `: p i = E`
- Checked inside [C26.cfMixRowCap / hsquare](C26.lean#L3560) · `: E^2 ≤ E`
- Checked inside [C26.cfMixRowCap / hE](C26.lean#L3568) · `: 1 < E`
- Checked inside [C26.cfMixRowCap / hmul](C26.lean#L3569) · `:= mul_pos (show 0 < E by linarith) (show 0 < E - 1 by linarith)`

## Corollary 14.12 · How much energy is available.

If W has r unit columns, the sum of the squared lengths of its rows is r.

Checked inline · 14. Spread the mass before taking samples · PDF code p. 136 · EPUB c14.xhtml · [C26.cfMixTotalEnergy](C26.lean#L3579)

```lean
theorem cfMixTotalEnergy (W : Fin n → Fin r → ℝ)
    (unit : ∀ j, ∑ i, (W i j)^2 = 1) :
    ∑ i, ∑ j, (W i j)^2 = (r : ℝ)
```


## Proposition 14.13 · Coordinate columns have constant row energy.

Let H have order n and every entry square 1/n. Select r distinct coordinate columns and multiply each selected column by a sign with square one. For every row the squared length is r/n.

Checked inline · 14. Spread the mass before taking samples · PDF code p. 136 · EPUB c14.xhtml · [C26.cfMixCoordinateFlat](C26.lean#L3592)

```lean
theorem cfMixCoordinateFlat (H : Fin n → Fin n → ℝ)
    (flat : ∀ i j, (H i j)^2 = 1 / (n : ℝ)) (pick : Fin r ↪ Fin n)
    (s : Fin n → ℝ) (sign : ∀ j, (s j)^2 = 1) (i : Fin n) :
    ∑ j, (H i (pick j) * s (pick j))^2 = (r : ℝ) / n
```


## Lemma 15.1 · A linear functional on a coarse net.

Let u be the maximum reading of a linear functional on the unit sphere and v an absolute net reading. If u is nonnegative and u−v ≤ u/2, then u² ≤ 4v².

Checked inline · 15. A complete transform followed by a short read · PDF code p. 138 · EPUB c15.xhtml · [C26.cfLinearNet](C26.lean#L3629)

```lean
theorem cfLinearNet (u v : Nat) (h : 2*u ≤ 2*v+u) :
    u^2 ≤ 4*v^2
```

- Checked inside [C26.cfLinearNet / k](C26.lean#L3631) · `:= Nat.pow_le_pow_left (show u ≤ 2*v by omega) 2`

## Exercise 15.2 · Catch a missing factor.

Let W have one column of length one with all four entries equal to one half. Draw any m positive rows with replacement. Compare the true sketch energy to the result of using the normalization 1/√m without the numerator √n.

Checked inline · 15. A complete transform followed by a short read · PDF code p. 141 · EPUB c15.xhtml · [C26.cfNormalization](C26.lean#L3683)

```lean
theorem cfNormalization (m : Nat) (h : 0 < m) :
    m*4 = 4*m ∧ m*1 < 4*m ∧ 4*(m*1) = 4*m
```


## Proposition 15.3 · A conditional count.

Out of q equally likely first-stage outcomes suppose h fail. On every other first-stage outcome permit at most b failures among t equally likely continuations. Then the combined failures are at most ht+(q−h)b, bounded by ht+qb.

Checked inline · 15. A complete transform followed by a short read · PDF code p. 142 · EPUB c15.xhtml · [C26.cfConditional](C26.lean#L3701)

```lean
theorem cfConditional (q h t b : Nat) (g : h ≤ q) :
    h*t+(q-h)*b+h*b = h*t+q*b ∧
    h*t+(q-h)*b ≤ h*t+q*b
```

- Checked inside [C26.cfConditional / k](C26.lean#L3705) · `:= Nat.mul_le_mul_right b g`

## Exercise 15.4 · Which cost remains?

Take γ and β both equal to one hundredth. Give the sharper combined failure bound and compare it with one fiftieth. If the row budget exceeds n, should one expect savings in the following dense least squares factorization?

Checked inline · 15. A complete transform followed by a short read · PDF code p. 143 · EPUB c15.xhtml · [C26.cfTwoFailures](C26.lean#L3715)

```lean
theorem cfTwoFailures :
    1*100+(100-1)*1 = 199 ∧ 199+1 = 2*100
```


## Lemma 16.1 · Two coordinates of sensitivity.

For a row (a,b) and a coefficient direction (x,y), the deficit in the squared Cauchy–Schwarz bound equals the square of ay−bx. Verify the identity over integers, which also checks the cleared formula on a rational grid.

Checked inline · 16. A row seen from the column space · PDF code p. 145 · EPUB c16.xhtml · [C26.rsPlane](C26.lean#L3743)

```lean
theorem rsPlane (a b x y : Int) :
    (a*x+b*y)*(a*x+b*y) + (a*y-b*x)*(a*y-b*x) =
      (a*a+b*b)*(x*x+y*y)
```


## Exercise 16.2 · A small entry with a large vote.

Set m equal to 1000 and divide the first column by 100. Compare the probability assigned to the solitary row by sampling proportional to squared row norms and by sampling proportional to leverage.

Checked inline · 16. A row seen from the column space · PDF code p. 146 · EPUB c16.xhtml · [C26.rsRareRow](C26.lean#L3765)

```lean
theorem rsRareRow :
    1 + 1000 * (100*100) = 10000001 ∧
    2 * 5000000 < 1 + 1000 * (100*100)
```


## Proposition 16.3 · A deletion determinant.

In two dimensions the determinant of the rank one downdate with diagonal base tI and vector (a,b) is t times t−a²−b² in parentheses.

Checked inline · 16. A row seen from the column space · PDF code p. 147 · EPUB c16.xhtml · [C26.rsDeletion](C26.lean#L3780)

```lean
theorem rsDeletion (t a b : Int) :
    (t-a*a)*(t-b*b) - (a*b)*(a*b) = t*(t-a*a-b*b)
```


## Exercise 16.4 · An obligation to several rows.

Suppose three scores, scaled by a common denominator d, have numerators a,b,c summing to twice d. Show that removing two designated rows leaves a total score at most d in the remaining row. Deduce a lower bound for the removed mass. Does this assert that the two rows span?

Checked inline · 16. A row seen from the column space · PDF code p. 147 · EPUB c16.xhtml · [C26.rsRemoved](C26.lean#L3794)

```lean
theorem rsRemoved (a b c d : Nat)
    (h : a+b+c = 2*d) (hc : c ≤ d) :
    d ≤ a+b
```


## Lemma 17.1 · Charging an exceptional row.

Suppose a row can carry the fraction h/d of the squared mass of a unit vector. If the scaled contribution of one draw is required to be at most b/d, then n times h must be at most s times b. For positive b this is also sufficient for that particular contribution.

Checked inline · 17. Uniform sampling and coherence · PDF code p. 149 · EPUB c17.xhtml · [C26.rsDrawCutoff](C26.lean#L3821)

```lean
theorem rsDrawCutoff (n h s b : Nat) (hb : 0 < b) :
    rsDrawFits n h s b ↔ (n*h+b-1)/b ≤ s
```


## Exercise 17.2 · Four rows.

With m equal to three and independent uniform draws, determine whether eight draws give failure probability at most one tenth. Find the first successful sample count.

Checked inline · 17. Uniform sampling and coherence · PDF code p. 150 · EPUB c17.xhtml · [C26.rsFourRows](C26.lean#L3838)

```lean
theorem rsFourRows :
    4^8 < 10*(3^8+1) ∧ 10*(3^9+1) ≤ 4^9
```


## Proposition 17.3 · The finite population threshold.

For sampling without replacement at risk one twentieth, the cleared failure bound is equivalent to the stated fraction of all rows.

Checked inline · 17. Uniform sampling and coherence · PDF code p. 150 · EPUB c17.xhtml · [C26.rsWithout](C26.lean#L3854)

```lean
theorem rsWithout (s n : Nat) (h : s ≤ n) :
    20*(n-s) ≤ n ↔ 19*n ≤ 20*s
```


## Exercise 17.4 · A two-row rotation.

Use the unnormalized sign matrix taking (a,b) to (a+b,a−b). Determine the normalization needed for energy preservation. Give an input with two equal nonzero magnitudes that becomes concentrated on the first row.

Checked inline · 17. Uniform sampling and coherence · PDF code p. 152 · EPUB c17.xhtml · [C26.rsRotate](C26.lean#L3884)

```lean
theorem rsRotate (a b : Int) :
    (a+b)*(a+b)+(a-b)*(a-b) = 2*(a*a+b*b) ∧
    ((1+1,1-1) : Int × Int) = (2,0)
```


## Lemma 18.1 · Group repetitions exactly.

Suppose integer row weights w occur a and b times in two batches. For any tested scalar coordinate x, combining their counts gives the same unnormalized weighted sum of squares. Explain why the row itself receives a square root factor.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 154 · EPUB c18.xhtml · [C26.rsAggregate](C26.lean#L3908)

```lean
theorem rsAggregate (w a b x : Int) :
    (a+b)*w*(x*x) = a*w*(x*x) + b*w*(x*x)
```


## Proposition 18.2 · A finite minimax certificate.

Write the two masses and probabilities in common integer units. If score numerators a,b sum to r times the probability denominator, and each is bounded by r times its probability numerator, both inequalities must be tight.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 155 · EPUB c18.xhtml · [C26.rsTight](C26.lean#L3922)

```lean
theorem rsTight (a b r p q : Nat)
    (h : a+b = r*(p+q)) (ha : a ≤ r*p) (hb : b ≤ r*q) :
    a = r*p ∧ b = r*q
```


## Exercise 18.3 · Two attempts at balance.

Take the design with one solitary row and nine ordinary rows. Compare B for uniform sampling, leverage sampling and a rule assigning the solitary row probability one quarter and sharing the rest equally.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 156 · EPUB c18.xhtml · [C26.rsTwoMasses](C26.lean#L3937)

```lean
theorem rsTwoMasses (b : Nat) :
    (rsPairBound 1 9 b ↔ 10 ≤ b) ∧
    (rsPairBound 1 1 b ↔ 2 ≤ b) ∧
    (rsPairBound 1 3 b ↔ 4 ≤ b)
```


## Exercise 18.4 · One quarter for insurance.

If q has B at most six, show that the mixture with one quarter uniform has B at most eight. Give a bound even for a row missed by a proposed distribution when no such guarantee on q is available.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 156 · EPUB c18.xhtml · [C26.rsMix](C26.lean#L3954)

```lean
theorem rsMix (p q l : Nat) (h : l ≤ 6*q) (e : 3*q ≤ 4*p) :
    l ≤ 8*p
```


## Lemma 19.1 · Center after averaging.

For a scalar entry with possible values a and b of equal probability, four times the centered second moment equals the squared difference of the values.

Checked inline · 19. The variance of a sampled Gram matrix · PDF code p. 158 · EPUB c19.xhtml · [C26.rsTwoVariance](C26.lean#L3976)

```lean
theorem rsTwoVariance (a b : Int) :
    2*(a*a+b*b) - (a+b)*(a+b) = (a-b)*(a-b)
```


## Proposition 19.2 · Cost of an imbalance.

For two blocks of scores a,b sampled with relative probabilities p,q, the excess of the second moment above (a+b)², multiplied by pq, is (aq−bp)².

Checked inline · 19. The variance of a sampled Gram matrix · PDF code p. 158 · EPUB c19.xhtml · [C26.rsImbalance](C26.lean#L3991)

```lean
theorem rsImbalance (a b p q : Int) :
    (p+q)*(a*a*q+b*b*p) - p*q*((a+b)*(a+b)) =
      (a*q-b*p)*(a*q-b*p)
```


## Exercise 19.3 · Exactness without concentration.

For rank one, describe the sampled Gram matrix under leverage sampling. For rank two, can its Frobenius error have zero expectation at any finite positive s?

Checked inline · 19. The variance of a sampled Gram matrix · PDF code p. 159 · EPUB c19.xhtml · [C26.rsNoVariance](C26.lean#L4010)

```lean
theorem rsNoVariance (r : Nat) (h : 0 < r) :
    r*(r-1) = 0 ↔ r = 1
```


## Exercise 19.4 · The elementary bill.

For r equal to 100, ε equal to one quarter and risk at most one hundredth, find the smallest integer sample count certified by this Markov estimate.

Checked inline · 19. The variance of a sampled Gram matrix · PDF code p. 159 · EPUB c19.xhtml · [C26.rsMarkov](C26.lean#L4025)

```lean
theorem rsMarkov (s : Nat) :
    100*(100-1)*16*100 ≤ s ↔ 15840000 ≤ s
```


## Lemma 20.1 · The derivative comparison.

After clearing denominators the numerator in the upper tail derivative comparison is a square.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 161 · EPUB c20.xhtml · [C26.rsDerivative](C26.lean#L4053)

```lean
theorem rsDerivative (x : Int) :
    (2+x)*(2+x)-4*(1+x) = x*x
```


## Proposition 20.2 · Three sampling rules.

The formula uses B=r at leverage probabilities, B=μr at uniform probabilities and B at most r/β when each pᵢ is at least βℓᵢ/r for positive β at most one.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 162 · EPUB c20.xhtml · [C26.rsDominance](C26.lean#L4072)

```lean
theorem rsDominance (a d r l p : Nat)
    (h : a*l ≤ d*(r*p)) : l*a ≤ d*r*p
```


## Exercise 20.3 · Close the numerical gap.

Use r equal to 100, δ equal to 0.01 and ε equal to one quarter. Give a certified leverage count using log 20000 less than ten. Compare with Chapter 19.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 163 · EPUB c20.xhtml · [C26.rsChernoffCount](C26.lean#L4084)

```lean
theorem rsChernoffCount :
    20000*10^10 < 27^10 ∧
    3*100*10*16 = 48000 ∧ 48000*330 = 15840000
```


## Exercise 20.4 · A random design chosen earlier.

A first random pass selects a distribution satisfying B ≤ 2r except with probability δ/3. Give the conditional second-pass failure budget that yields total failure at most δ. Which random choices must be fresh?

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 163 · EPUB c20.xhtml · [C26.rsAllocate](C26.lean#L4096)

```lean
theorem rsAllocate (bad good d : Nat)
    (h : 3*bad ≤ d) (k : 3*good ≤ 2*d) : bad+good ≤ d
```


## Exercise 21.1 · Coverage without accuracy.

For four blocks and twelve samples with tolerance one quarter determine every acceptable individual integer count. Give a list covering all blocks but failing the embedding.

Checked inline · 21. The price of seeing every direction · PDF code p. 165 · EPUB c21.xhtml · [C26.rsBands](C26.lean#L4123)

```lean
theorem rsBands (k : Nat) :
    (rsBand 4 12 k ↔ k = 3) ∧ 1+3+4+4 = 12 ∧
    ¬ rsBand 4 12 1 ∧ ¬ rsBand 4 12 4
```


## Lemma 21.2 · Pairwise misses.

The one-draw comparison after clearing denominators is r(r−2) ≤ (r−1)². It remains valid after taking the same natural power of both sides.

Checked inline · 21. The price of seeing every direction · PDF code p. 166 · EPUB c21.xhtml · [C26.rsMissPair](C26.lean#L4143)

```lean
theorem rsMissPair (r s : Nat) (h : 2 ≤ r) :
    (r*(r-2))^s ≤ ((r-1)*(r-1))^s
```


## Proposition 21.3 · Inverting a rational risk.

Suppose the expected missing count is represented by a/b and the permitted risk is 1/d. The lower bound a/(a+b) fits that risk precisely when (d−1)a ≤ b for positive denominators.

Checked inline · 21. The price of seeing every direction · PDF code p. 167 · EPUB c21.xhtml · [C26.rsMissBudget](C26.lean#L4164)

```lean
theorem rsMissBudget (a b d : Nat) (h : 0 < d) :
    d*a ≤ a+b ↔ (d-1)*a ≤ b
```

- Checked inside [C26.rsMissBudget / e](C26.lean#L4167) · `:= Nat.mul_le_mul_right a h`

## Exercise 21.4 · Six independent labels.

At s=r=6 compute the exact probability of full rank and compare with one fiftieth. Would drawing the six distinct indices of a six-row identity without replacement give the same answer?

Checked inline · 21. The price of seeing every direction · PDF code p. 168 · EPUB c21.xhtml · [C26.rsSixLabels](C26.lean#L4183)

```lean
theorem rsSixLabels :
    1*2*3*4*5*6 = 720 ∧ 50*720 < 6^6
```


## Lemma 22.1 · From a rough basis to safe weights.

With θ at most one third, each squared row norm lies between three quarters and three halves of its score. If a second map preserves these squared row norms within one third, the final weights lie between one half and twice the scores.

Checked inline · 22. Estimating leverage before sampling · PDF code p. 171 · EPUB c22.xhtml · [C26.rsTwoMaps](C26.lean#L4215)

```lean
theorem rsTwoMaps (l b w : Nat) (a : 3*l ≤ 4*b)
    (c : 2*b ≤ 3*l) (e : 2*b ≤ 3*w) (f : 3*w ≤ 4*b) :
    l ≤ 2*w ∧ w ≤ 2*l
```


## Proposition 22.2 · Normalize after taking both bounds.

If every score is between zero and one, the scores sum to a positive d, and the weights satisfy the conclusion of Lemma 22.1, sampling proportional to the weights yields B at most 4d in the notation of Chapter 18.

Checked inline · 22. Estimating leverage before sampling · PDF code p. 172 · EPUB c22.xhtml · [C26.rsNormalize](C26.lean#L4232)

```lean
theorem rsNormalize (l w d W : Nat) (a : l ≤ 2*w)
    (b : W ≤ 2*d) : l*W ≤ 4*d*w
```


## Exercise 22.3 · A hidden dependence.

Suppose k is less than d. Can a fixed realization of the right map preserve the squared norm of every row chosen after seeing it, with relative error γ strictly below one? Give the two-dimensional version.

Checked inline · 22. Estimating leverage before sampling · PDF code p. 172 · EPUB c22.xhtml · [C26.rsNullRow](C26.lean#L4246)

```lean
theorem rsNullRow (a b : Int) (h : a ≠ 0 ∨ b ≠ 0) :
    (-b)*a+a*b = 0 ∧ (-b ≠ 0 ∨ a ≠ 0)
```


## Exercise 22.4 · Counting the work.

In an idealized model charge nd² for forming the full transformed table and (d²+nd)k for the compressed alternative. For n equal to ten thousand and d equal to two hundred, determine the greatest integer k with a strict saving. Which costs are being held fixed?

Checked inline · 22. Estimating leverage before sampling · PDF code p. 173 · EPUB c22.xhtml · [C26.rsCompressWork](C26.lean#L4264)

```lean
theorem rsCompressWork (k : Nat) :
    (200^2+10000*200)*k < 10000*200^2 ↔ k ≤ 196
```


## Lemma 23.1 · Curvature and tilt.

For a scalar quadratic Gu²−2gu with Gh=g, the excess over its value at h is G times the square of u−h.

Checked inline · 23. The cross term the embedding misses · PDF code p. 175 · EPUB c23.xhtml · [C26.rsTilt](C26.lean#L4300)

```lean
theorem rsTilt (G g h u : Int) (a : G*h = g) :
    G*u*u-2*g*u-(G*h*h-2*g*h) = G*(u-h)*(u-h)
```


## Proposition 23.2 · A weighted energy test.

In a two-block model suppose the two sampling ratios are bounded by B. Then their residual-weighted sum is at most B times the total residual energy for any nonnegative block energies.

Checked inline · 23. The cross term the embedding misses · PDF code p. 176 · EPUB c23.xhtml · [C26.rsResidualMass](C26.lean#L4322)

```lean
theorem rsResidualMass (x y u v B : Nat) (h : u ≤ B) (j : v ≤ B) :
    u*x + v*y ≤ B*(x+y)
```


## Exercise 23.3 · Several draws in the same example.

Let s be positive and k the number of first-row draws. Find the fitted coordinate and characterize when its square is at most one quarter.

Checked inline · 23. The cross term the embedding misses · PDF code p. 177 · EPUB c23.xhtml · [C26.rsSignBalance](C26.lean#L4338)

```lean
theorem rsSignBalance (s k : Int) :
    (-s ≤ 2*(2*k-s) ∧ 2*(2*k-s) ≤ s) ↔
      (s ≤ 4*k ∧ 4*k ≤ 3*s)
```


## Exercise 23.4 · An adaptive response.

Return to the uniform draws in Exercise 23.3 and set s equal to two. Write down the three possible fitted coordinates and their probabilities for the fixed residual. Then explain why selecting a response after observing a general sketch is outside the preceding moment proof.

Checked inline · 23. The cross term the embedding misses · PDF code p. 179 · EPUB c23.xhtml · [C26.rsPairEnergy](C26.lean#L4365)

```lean
theorem rsPairEnergy (x : Int) :
    (x+x)*(x+x)+(x-x)*(x-x)+(x-x)*(x-x)+(-x-x)*(-x-x) =
      8*(x*x)
```


## Proposition 23.5 · Two limits on the same sequence of draws.

Suppose the first-row indicators are pairwise independent and identically distributed with first-row probability p strictly between zero and one. Almost surely Gₙ tends to one, gₙ tends to zero, the pooled displacement gₙ/Gₙ tends to zero and the average 2tₙ−1 of the one-draw fits tends to 2p−1.

Checked inline · 23. The cross term the embedding misses · PDF code p. 181 · EPUB c23.xhtml · [C26.rsStrongLaw](C26.lean#L4409)

```lean
theorem rsStrongLaw {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : ℕ → Set Ω) (ha : MeasurableSet (A 0))
    (ind : ∀ i j, i ≠ j → IndepFun
      ((A i).indicator (fun _ => (1:ℝ)))
      ((A j).indicator (fun _ => (1:ℝ))) μ)
    (law : ∀ i, IdentDistrib
      ((A i).indicator (fun _ => (1:ℝ)))
      ((A 0).indicator (fun _ => (1:ℝ))) μ μ)
    (p : ℝ) (prob : μ.real (A 0) = p)
    (pos : 0 < p) (small : p < 1) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n => rsCurvature p (rsFrequency A n ω))
        atTop (nhds 1) ∧
      Tendsto (fun n => rsTiltMean p (rsFrequency A n ω))
        atTop (nhds 0) ∧
      Tendsto (fun n => rsTiltMean p (rsFrequency A n ω) /
        rsCurvature p (rsFrequency A n ω)) atTop (nhds 0) ∧
      Tendsto (fun n => 2*rsFrequency A n ω-1)
        atTop (nhds (2*p-1))
```

- Checked inside [C26.rsStrongLaw / hx](C26.lean#L4430) · `: Integrable (X 0) μ`
- Checked inside [C26.rsStrongLaw / mean](C26.lean#L4432) · `: (∫ x, X 0 x ∂μ) = p`
- Checked inside [C26.rsStrongLaw / freq](C26.lean#L4434) · `: ∀ᵐ ω ∂μ, Tendsto (fun n => rsFrequency A n ω) atTop (nhds p)`
- Checked inside [C26.rsStrongLaw / q](C26.lean#L4436) · `:= strong_law_ae_real X hx (fun {i j} hij => ind i j hij) law`
- Checked inside [C26.rsStrongLaw / t](C26.lean#L4441) · `: Tendsto (fun n => rsFrequency A n ω / (2*p)) atTop (nhds (1/2))`
- Checked inside [C26.rsStrongLaw / h](C26.lean#L4443) · `:= hω.div_const (2*p)`
- Checked inside [C26.rsStrongLaw / z](C26.lean#L4446) · `: Tendsto (fun n => (1-rsFrequency A n ω) / (2*(1-p))) atTop (nhds (1/2))`
- Checked inside [C26.rsStrongLaw / nz](C26.lean#L4449) · `: 0 < 1-p`
- Checked inside [C26.rsStrongLaw / h](C26.lean#L4450) · `:= (tendsto_const_nhds (x := (1:ℝ))).sub hω`
- Checked inside [C26.rsStrongLaw / q](C26.lean#L4451) · `:= h.div_const (2*(1-p))`
- Checked inside [C26.rsStrongLaw / g](C26.lean#L4454) · `:= t.add z`
- Checked inside [C26.rsStrongLaw / b](C26.lean#L4455) · `:= t.sub z`
- Checked inside [C26.rsStrongLaw / ratio](C26.lean#L4458) · `:= b.div g (by norm_num)`

## Theorem 24.1 · A cleared certificate.

Let E be the optimal squared residual, H the squared displacement of the fit, and D an upper bound on the squared tilt. With τ represented by a/d, assume H ≤ 4D and 4dD ≤ aE. Then the full error clears the desired target.

Checked inline · 24. Two tolerances for least squares · PDF code p. 184 · EPUB c24.xhtml · [C26.rsFit](C26.lean#L4479)

```lean
theorem rsFit (E H D a d : Nat)
    (h : H ≤ 4*D) (g : 4*d*D ≤ a*E) :
    d*(E+H) ≤ (d+a)*E
```

- Checked inside [C26.rsFit / m](C26.lean#L4482) · `:= Nat.mul_le_mul_left d h`

## Exercise 24.2 · A budget for a fixed response.

Let r and B be 50, τ equal to 0.01 and δ equal to 0.1. Use the bound log 2000 less than eight. Which term dominates and by how much does the sufficient count change if τ halves?

Checked inline · 24. Two tolerances for least squares · PDF code p. 185 · EPUB c24.xhtml · [C26.rsFitBudget](C26.lean#L4505)

```lean
theorem rsFitBudget :
    2000 * 10^8 < 27^8 ∧
    max (12*50*8) (8*50*100*10) = 400000 ∧
    max (12*50*8) (8*50*200*10) = 800000
```


## Proposition 24.3 · A minimum preserves one success.

If some energy in a list is at most a threshold, the running minimum initialized with any energy finishes at most that threshold.

Checked inline · 24. Two tolerances for least squares · PDF code p. 186 · EPUB c24.xhtml · [C26.rsWitness](C26.lean#L4529)

```lean
theorem rsWitness (b t : Nat) (xs : List Nat)
    (h : b ≤ t ∨ ∃ x ∈ xs, x ≤ t) : rsBest b xs ≤ t
```


## Exercise 24.4 · The cost of a shared pilot.

Suppose a common pilot for estimating the probabilities fails with probability at most one thousandth. Given a good pilot, each of five independent trials fails with probability at most one quarter. Is total risk at most two thousandths certified?

Checked inline · 24. Two tolerances for least squares · PDF code p. 187 · EPUB c24.xhtml · [C26.rsSharedPilot](C26.lean#L4551)

```lean
theorem rsSharedPilot :
    4^5 + 1000 < 2*4^5
```


## Proposition 25.1 · Designing for a condition number.

To guarantee a condition number for B of at most K by this bound, it suffices that ε ≤ (K²−1)/(K²+1). Under the stated estimate these tests are equivalent after clearing the positive denominators.

Checked inline · 25. A sketch as a change of coordinates · PDF code p. 189 · EPUB c25.xhtml · [C26.rsCondition](C26.lean#L4581)

```lean
theorem rsCondition (h d M : Int) :
    d+h ≤ M*(d-h) ↔ (M+1)*h ≤ (M-1)*d
```


## Exercise 25.2 · Two distortions.

Compare ε equal to three fifths with ε equal to one third. Determine the smallest certified integer bound for the condition number of H in each case, and say what this implies for B.

Checked inline · 25. A sketch as a change of coordinates · PDF code p. 189 · EPUB c25.xhtml · [C26.rsConditionTargets](C26.lean#L4593)

```lean
theorem rsConditionTargets (M : Nat) :
    (5+3 ≤ M*(5-3) ↔ 4 ≤ M) ∧
    (3+1 ≤ M*(3-1) ↔ 2 ≤ M)
```


## Lemma 25.3 · The adjoint order in two dimensions.

Let R have rows (1,t) and (0,1). For a row (a,b) of A and a vector (x,y), applying the row after the triangular solve equals applying the transformed row directly.

Checked inline · 25. A sketch as a change of coordinates · PDF code p. 190 · EPUB c25.xhtml · [C26.rsRightSolve](C26.lean#L4610)

```lean
theorem rsRightSolve (t a b x y : Int) :
    a*(x-t*y)+b*y = a*x+(b-a*t)*y
```


## Exercise 25.4 · Reusing a factor.

A setup costs 120 time units. Each transformed solve costs 15 and a direct alternative costs 39 per response. At how many responses is the setup strictly profitable? State the assumption on the design.

Checked inline · 25. A sketch as a change of coordinates · PDF code p. 191 · EPUB c25.xhtml · [C26.rsAmortize](C26.lean#L4625)

```lean
theorem rsAmortize (m : Nat) :
    120+15*m < 39*m ↔ 6 ≤ m
```


## Lemma 26.1 · Equioscillation.

For positive a ≤ c, after clearing the denominator a+c the two optimal endpoint multipliers are c−a and a−c. A trial step whose cleared endpoint magnitudes are both at most this radius must equal the balancing step.

Checked inline · 26. Refinement with the true residual · PDF code p. 193 · EPUB c26.xhtml · [C26.rsBalance](C26.lean#L4657)

```lean
theorem rsBalance (a c D w h : Int)
    (p : c*(D-w*a) ≤ c*h) (q : a*(w*c-D) ≤ a*h) :
    D*(c-a) ≤ (a+c)*h
```


## Exercise 26.2 · The undamped correction.

With ω equal to one, derive the worst contraction factor as a function of ε. At which distortion does the bound cease to guarantee strict contraction? Construct a scalar example showing the boundary can occur.

Checked inline · 26. Refinement with the true residual · PDF code p. 194 · EPUB c26.xhtml · [C26.rsUndamped](C26.lean#L4673)

```lean
theorem rsUndamped (h d : Nat) (u : h < d) :
    (h < d-h ↔ 2*h < d) ∧ (1-2 : Int) = -1
```


## Proposition 26.3 · A geometric certificate.

Suppose the initial error is at most E, and every certified output error times m is bounded by the preceding error. After k steps the error times m raised to k is at most E.

Checked inline · 26. Refinement with the true residual · PDF code p. 196 · EPUB c26.xhtml · [C26.rsGeometric](C26.lean#L4709)

```lean
theorem rsGeometric (x : Nat → Nat) (m E : Nat) (h : x 0 ≤ E)
    (d : ∀ k, m*x (k+1) ≤ x k) (k : Nat) : m^k*x k ≤ E
```


## Exercise 26.4 · Norm versus objective.

With ε equal to one third and the optimal constant step, determine the first iteration at which the bound certifies a reduction by a million in the excess over the minimum squared loss. Does the same count suffice for a millionfold reduction of the fitted error norm?

Checked inline · 26. Refinement with the true residual · PDF code p. 196 · EPUB c26.xhtml · [C26.rsPrecision](C26.lean#L4724)

```lean
theorem rsPrecision :
    9^6 < 1000000 ∧ 1000000 ≤ 9^7 ∧
    3^12 < 1000000 ∧ 1000000 ≤ 3^13
```


## Proposition 27.1 · Contract the excess.

In integer units take a contraction factor one third and a noise budget two thirds of F. The excess of the new error over F, capped below by zero, times three is bounded by the previous capped excess.

Checked inline · 27. What a small computed residual certifies · PDF code p. 198 · EPUB c27.xhtml · [C26.rsPlateau](C26.lean#L4747)

```lean
theorem rsPlateau (v w F : Nat) (h : 3*w ≤ v+2*F) :
    3*(w-F) ≤ v-F
```


## Exercise 27.2 · A safe stop.

Suppose a is at least one half. The computed gradient norm is three units and its evaluation error is at most one. Can one certify squared fitted error at most thirty? What if the error bound drops to one half?

Checked inline · 27. What a small computed residual certifies · PDF code p. 199 · EPUB c27.xhtml · [C26.rsStop](C26.lean#L4765)

```lean
theorem rsStop :
    30 < 2*(3+1)^2 ∧ 2*7^2 ≤ 30*4
```


## Lemma 27.3 · Relative stopping test.

If J equals the optimal value O plus D, and D is at most U while J is at least L, the cleared comparison 101U ≤ L guarantees 100D ≤ O.

Checked inline · 27. What a small computed residual certifies · PDF code p. 201 · EPUB c27.xhtml · [C26.rsRelativeStop](C26.lean#L4791)

```lean
theorem rsRelativeStop (J O D U L : Nat)
    (h : J = O+D) (u : D ≤ U) (l : L ≤ J)
    (e : 101*U ≤ L) : 100*D ≤ O
```


## Exercise 27.4 · A residual that drifts.

Suppose exact scalar residual updates subtract a correction c, while stored updates subtract the same c and introduce an additive perturbation h. Show how the discrepancy evolves and decide whether a fixed positive h can accumulate even if the exact residual stays fixed.

Checked inline · 27. What a small computed residual certifies · PDF code p. 201 · EPUB c27.xhtml · [C26.rsDrift](C26.lean#L4806)

```lean
theorem rsDrift (saved actual c h : Int) :
    (saved-c+h)-(actual-c) = saved-actual+h
```


## Lemma 28.1 · The direction of monotonicity.

A squared singular value t contributes t/(t+λ) to a quantity studied below. Increasing λ from a to b with 0 < a ≤ b decreases this fraction. Determine when equality can occur.

Checked inline · 28. Leverage at a chosen resolution · PDF code p. 203 · EPUB c28.xhtml · [C26.rsShrink](C26.lean#L4832)

```lean
theorem rsShrink (t a b : Nat) (h : a ≤ b) :
    t*(t+a) ≤ t*(t+b) ∧
    (t*(t+a) = t*(t+b) ↔ t = 0 ∨ a = b)
```

- Checked inside [C26.rsShrink / ht](C26.lean#L4839) · `: 0 < t`
- Checked inside [C26.rsShrink / e](C26.lean#L4842) · `:= Nat.eq_of_mul_eq_mul_left ht k`
- Checked inside [C26.rsShrink / e](C26.lean#L4845) · `: a = b`

## Exercise 28.2 · A direction made cheap to ignore.

Revisit Chapter 16 with one solitary observation, 100 ordinary observations, first-column entry 1/10 and all nonzero second-column entries one. Set λ equal to one. Compare the ridge score of the solitary row with that of a single ordinary row.

Checked inline · 28. Leverage at a chosen resolution · PDF code p. 204 · EPUB c28.xhtml · [C26.rsRidgePair](C26.lean#L4860)

```lean
theorem rsRidgePair :
    (100+1)*1 = 101 ∧ (100+1)*100 = 101*100 ∧
    1+100 = 101
```


## Proposition 28.3 · A local ceiling.

Suppose the unregularized energy is at least the measured row energy h, and h ≤ tc with t an upper bound on squared row norm and c the squared coefficient norm. Show that the regularized fraction cannot exceed t/(t+λ).

Checked inline · 28. Leverage at a chosen resolution · PDF code p. 205 · EPUB c28.xhtml · [C26.rsCeiling](C26.lean#L4879)

```lean
theorem rsCeiling (h D c t l : Nat) (a : h ≤ D) (b : h ≤ t*c) :
    h*(t+l) ≤ t*(D+l*c)
```

- Checked inside [C26.rsCeiling / z](C26.lean#L4882) · `:= Nat.mul_le_mul_right l b`

## Exercise 28.4 · A row of many copies.

For m identical scalar rows of value one and penalty λ, find the total ridge leverage of the data and the leverage of the single added penalty row.

Checked inline · 28. Leverage at a chosen resolution · PDF code p. 205 · EPUB c28.xhtml · [C26.rsPenalty](C26.lean#L4893)

```lean
theorem rsPenalty (m p q : Nat) :
    m*q+p = p+q*m
```


## Lemma 29.1 · A coarse tail estimate.

Suppose the scale λ is represented indirectly by a positive estimate E of T and λ=E/k. If E is at least half the true T then the bound becomes D ≤ 3k.

Checked inline · 29. An effective dimension for sampling · PDF code p. 207 · EPUB c29.xhtml · [C26.rsTailScale](C26.lean#L4915)

```lean
theorem rsTailScale (E T k : Nat) (h : T ≤ 2*E) :
    k*E+k*T ≤ 3*k*E
```

- Checked inside [C26.rsTailScale / a](C26.lean#L4917) · `:= Nat.mul_le_mul_left k h`

## Proposition 29.2 · A penalty does not cancel from a relative error.

If the sampled regularized energy lies within one quarter of the original regularized energy then the absolute data error times four is at most the sum of the data energy and the penalty.

Checked inline · 29. An effective dimension for sampling · PDF code p. 208 · EPUB c29.xhtml · [C26.rsPenaltyError](C26.lean#L4936)

```lean
theorem rsPenaltyError (f g p : Int)
    (l : 3*(f+p) ≤ 4*(g+p)) (u : 4*(g+p) ≤ 5*(f+p)) :
    4*(f-g) ≤ f+p ∧ 4*(g-f) ≤ f+p
```


## Exercise 29.3 · A hidden large error.

Give a nonnegative scalar example where a sampled energy vanishes and the regularized comparison with distortion one quarter still holds. Find the smallest penalty relative to the nonzero original energy permitting this.

Checked inline · 29. An effective dimension for sampling · PDF code p. 209 · EPUB c29.xhtml · [C26.rsHidden](C26.lean#L4948)

```lean
theorem rsHidden (f p : Nat) :
    (3*(f+p) ≤ 4*p ∧ 4*p ≤ 5*(f+p)) ↔ 3*f ≤ p
```


## Exercise 29.4 · A one-sided regularization path.

A certificate controls both signs of the data discrepancy at penalty p. Transfer the guarantee to a larger penalty q with the same tolerance. Why can the direction not be reversed?

Checked inline · 29. An effective dimension for sampling · PDF code p. 209 · EPUB c29.xhtml · [C26.rsPath](C26.lean#L4962)

```lean
theorem rsPath (f g p q : Int) (a : p ≤ q)
    (h : 4*(g-f) ≤ f+p) (e : 4*(f-g) ≤ f+p) :
    4*(g-f) ≤ f+q ∧ 4*(f-g) ≤ f+q
```


## Lemma 30.1 · Exchanging captured mass.

Two weights x and y are attached to values a ≥ b. Moving h from y to x increases the captured sum by h(a−b). For h nonnegative this is nonnegative.

Checked inline · 30. From one direction to a projection cost · PDF code p. 211 · EPUB c30.xhtml · [C26.rsExchange](C26.lean#L4981)

```lean
theorem rsExchange (a b x y h : Int) (p : b ≤ a) (q : 0 ≤ h) :
    a*x+b*y ≤ a*(x+h)+b*(y-h)
```

- Checked inside [C26.rsExchange / e](C26.lean#L4983) · `:= Int.mul_le_mul_of_nonneg_right p q`

## Exercise 30.2 · Two poor estimates on one instance.

Let k equal one, d equal 101, the top squared singular value equal 10000 and the remaining hundred values each equal one. At λ = T/k and the optimal P, compare the two bounds after removing the common factor ε.

Checked inline · 30. From one direction to a projection cost · PDF code p. 212 · EPUB c30.xhtml · [C26.rsTwoCosts](C26.lean#L5001)

```lean
theorem rsTwoCosts :
    100 + 100*(101-1) = 101*100 ∧
    10000+100*1 = 101*100
```


## Proposition 30.3 · Allowance for an inexact search.

Suppose a candidate has sampled cost at most the sampled cost of P⋆ plus η. With α = 1/40 and hence ε = 1/10, the above assumptions give nine times its true cost at most eleven times T plus ten times η.

Checked inline · 30. From one direction to a projection cost · PDF code p. 215 · EPUB c30.xhtml · [C26.rsOffset](C26.lean#L5038)

```lean
theorem rsOffset (f g t u c e : Int)
    (a : 9*f ≤ 10*(g+c)) (b : g ≤ u+e)
    (d : 10*(u+c) ≤ 11*t) :
    9*f ≤ 11*t+10*e
```


## Exercise 30.4 · A selection trap.

Two candidates have true costs 1 and 100. Their sampled costs are 2 and 1 respectively. Find separate corrections making both corrected costs exact. Show that no single correction even gives ten percent accuracy for both.

Checked inline · 30. From one direction to a projection cost · PDF code p. 215 · EPUB c30.xhtml · [C26.rsSelectionTrap](C26.lean#L5051)

```lean
theorem rsSelectionTrap (z : Int) :
    2+(-1 : Int) = 1 ∧ 1+(99 : Int) = 100 ∧
    ¬ (900 ≤ 10+z ∧ 20+z ≤ 11)
```


## Lemma 31.1 · No hidden coefficient error.

If the sum of the projection error and a list of nonnegative coefficient errors equals the projection error, every listed coefficient error is zero.

Checked inline · 31. Finding the range before finding the factors · PDF code p. 218 · EPUB c31.xhtml · [C26.rfNoSlack](C26.lean#L5093)

```lean
theorem rfNoSlack (xs : List Nat) (e : Nat)
    (h : e + rfEnergy xs = e) : ∀ x ∈ xs, x = 0
```


## Exercise 31.2 · A second spectral minimizer.

Let A be diagonal with entries three and two. Restrict the approximation to have columns in the first coordinate line. Exhibit two distinct diagonal minimizers for the spectral norm and compare their squared Frobenius errors.

Checked inline · 31. Finding the range before finding the factors · PDF code p. 218 · EPUB c31.xhtml · [C26.rfNonunique](C26.lean#L5111)

```lean
theorem rfNonunique :
    max 0 2 = max 1 2 ∧ 0^2+2^2 < 1^2+2^2
```


## Proposition 31.3 · The storage threshold.

Suppose n = r+a and d = r+b. The two factors take strictly less space than the original exactly when ab exceeds r squared.

Checked inline · 31. Finding the range before finding the factors · PDF code p. 220 · EPUB c31.xhtml · [C26.rfStorage](C26.lean#L5139)

```lean
theorem rfStorage (r a b : Nat) :
    r*((r+a)+(r+b)) < (r+a)*(r+b) ↔ r*r < a*b
```


## Exercise 31.4 · The last useful width.

For a matrix with 120 rows and 80 columns determine the largest integer width giving a strict saving in this storage model. What if the target is forty and the extra width is eight?

Checked inline · 31. Finding the range before finding the factors · PDF code p. 220 · EPUB c31.xhtml · [C26.rfLastWidth](C26.lean#L5151)

```lean
theorem rfLastWidth (r : Nat) :
    (r*(120+80) < 120*80 ↔ r ≤ 47) ∧
    (40+8)*(120+80) = 120*80
```


## Lemma 32.1 · Cancellation before norm bounds.

In one leading coordinate and one tail coordinate, a trial map whose leading action is the identity leaves only the weighted tail discrepancy.

Checked inline · 32. A graph inside the sampled space · PDF code p. 222 · EPUB c32.xhtml · [C26.rfTrialResidual](C26.lean#L5182)

```lean
theorem rfTrialResidual (s t h z a b : Int) (e : h = 1) :
    rfTrial s t h z a b = (0,t*(b-z*a))
```


## Proposition 32.2 · A cheap relative guarantee.

Given a squared optimal tail T and a certified leakage bound D, suppose the error e satisfies e ≤ T+D and vD ≤ uT with v positive. Then ve ≤ (v+u)T.

Checked inline · 32. A graph inside the sampled space · PDF code p. 223 · EPUB c32.xhtml · [C26.rfTransfer](C26.lean#L5200)

```lean
theorem rfTransfer (e t d u v : Nat) (h : e ≤ t+d)
    (b : v*d ≤ u*t) : v*e ≤ (v+u)*t
```

- Checked inside [C26.rfTransfer / q](C26.lean#L5202) · `:= Nat.mul_le_mul_left v h`

## Exercise 32.3 · A tilted line.

Let A have diagonal (4,1) and Ω be the column (1,2). Compute the deterministic squared bound and the actual squared Frobenius projection error. Use only integers after clearing the common denominator.

Checked inline · 32. A graph inside the sampled space · PDF code p. 223 · EPUB c32.xhtml · [C26.rfTilted](C26.lean#L5214)

```lean
theorem rfTilted :
    let a := 2^2+4^2
    8^2+4^2 = 4*a ∧ 4*a < (1+2^2)*a
```


## Exercise 32.4 · A missing leading coordinate.

For diagonal entries s and t with s larger, take Ω equal to the second coordinate vector. Show that the squared error to squared optimal tail ratio can exceed any fixed positive integer B even when the sampled column is perfectly conditioned on its own span.

Checked inline · 32. A graph inside the sampled space · PDF code p. 223 · EPUB c32.xhtml · [C26.rfMissLeading](C26.lean#L5226)

```lean
theorem rfMissLeading (B : Nat) : B < (B+1)^2
```


## Lemma 33.1 · The dimension that controls the pole.

After removing the span of the other k−1 independent rows from k+p coordinates, the remaining dimension exceeds two exactly when p exceeds one.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 225 · EPUB c33.xhtml · [C26.rfReciprocal](C26.lean#L5253)

```lean
theorem rfReciprocal (k p : Nat) (h : 0 < k) :
    rfComplementDim k p = p+1 ∧
    (2 < rfComplementDim k p ↔ 1 < p)
```


## Proposition 33.2 · Budget conversion.

For integer k, p with p at least two, a sufficient condition for a squared error factor at most 1+1/m, where m is positive, is p ≥ mk+1. It is necessary for this particular bound.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 226 · EPUB c33.xhtml · [C26.rfWidth](C26.lean#L5273)

```lean
theorem rfWidth (m k p : Nat) (hp : 2 ≤ p) :
    m*((p-1)+k) ≤ (m+1)*(p-1) ↔ m*k+1 ≤ p
```


## Exercise 33.3 · Expected norm or squared norm?

With k = 12 and p = 10, certify an expected Frobenius norm at most eight fifths of the optimal tail norm. Can the same numerical factor be certified for its square by this estimate?

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 227 · EPUB c33.xhtml · [C26.rfTwoScales](C26.lean#L5285)

```lean
theorem rfTwoScales :
    21*5^2 ≤ 8^2*9 ∧ 21*5 > 8*9
```


## Exercise 33.4 · Cost of a conditioning failure.

Suppose a researcher discards all trials with residual energy above five times the certified expected upper bound. How small is the chance that four independent trials all fail this test when the bound is positive?

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 227 · EPUB c33.xhtml · [C26.rfRepeated](C26.lean#L5296)

```lean
theorem rfRepeated (x y : Nat) (h : 5*x ≤ y) :
    625*x^4 ≤ y^4
```


## Proposition 34.1 · What was saved.

For tail energy T at least a² and extra width p at least two, the numerator saved by bounding only the leakage with its Frobenius norm is (p−1)(T−a²). This is a valid improvement even when the leakage estimate itself is loose.

Checked inline · 34. Spectral error and the shape of a tail · PDF code p. 229 · EPUB c34.xhtml · [C26.rfSaved](C26.lean#L5325)

```lean
theorem rfSaved (p k t a : Nat) (h : a*a ≤ t) :
    (p-1)*t+k*t = (p-1)*(a*a)+k*t+(p-1)*(t-a*a)
```

- Checked inside [C26.rfSaved / e](C26.lean#L5327) · `:= congrArg (fun z => (p-1)*z) (Nat.add_sub_of_le h)`

## Lemma 34.2 · Distance from the limiting ratio.

In the sign example the difference between m+1 and the squared residual is m(m+1) divided by L²+m.

Checked inline · 34. Spectral error and the shape of a tail · PDF code p. 231 · EPUB c34.xhtml · [C26.rfTiltLimit](C26.lean#L5371)

```lean
theorem rfTiltLimit (l m : Nat) :
    rfTiltDen l m * (m+1) = rfTiltNum l m + m*(m+1)
```


## Exercise 34.3 · Which diagnostic fails?

Set L = 100 and m = 99. Show that the spectral norm of the residual exceeds nine while the absolute inner product between the sampled unit vector and the leading direction exceeds 99 hundredths.

Checked inline · 34. Spectral error and the shape of a tail · PDF code p. 232 · EPUB c34.xhtml · [C26.rfTwoDiagnostics](C26.lean#L5382)

```lean
theorem rfTwoDiagnostics :
    rfTiltNum 100 99 > 81*rfTiltDen 100 99 ∧
    100^2*10000 > 9801*rfTiltDen 100 99
```


## Exercise 34.4 · A flat tail with more samples.

Let the tail have m equal singular values a. If the sampled space contains all leading directions and exactly b independent directions in that tail, with b less than m, compute both residual norms. Explain the discrepancy with the large stable rank bound.

Checked inline · 34. Spectral error and the shape of a tail · PDF code p. 232 · EPUB c34.xhtml · [C26.rfTailSplit](C26.lean#L5394)

```lean
theorem rfTailSplit (m b a : Nat) (h : b ≤ m) :
    rfFlat b a + rfFlat (m-b) a = rfFlat m a
```


## Lemma 35.1 · Why averaging before squaring helps.

For two values with equal weights the square of their sum plus their squared difference equals twice the sum of their squares.

Checked inline · 35. Power iteration without forming a large power · PDF code p. 234 · EPUB c35.xhtml · [C26.rfJensenPair](C26.lean#L5422)

```lean
theorem rfJensenPair (x y : Int) :
    (x+y)*(x+y)+rfMomentGap x y = 2*(x*x+y*y)
```


## Proposition 35.2 · A root budget.

Suppose an upper bound for the dimensionless moment factor is F ≥ 1. A proposed norm factor a/b with positive b suffices for this estimate if b raised to 2h times F is at most a raised to 2h. Prove the corresponding implication after clearing the scale σ.

Checked inline · 35. Power iteration without forming a large power · PDF code p. 235 · EPUB c35.xhtml · [C26.rfMomentBudget](C26.lean#L5442)

```lean
theorem rfMomentBudget (a b h f s e : Nat)
    (he : e ≤ s^(2*h)*f) (hf : b^(2*h)*f ≤ a^(2*h)) :
    b^(2*h)*e ≤ (s*a)^(2*h)
```


## Exercise 35.3 · A concrete choice of q.

Let F = 256. Find the smallest q for which the root test certifies norm factor at most two. Count all block products including the factor extraction.

Checked inline · 35. Power iteration without forming a large power · PDF code p. 236 · EPUB c35.xhtml · [C26.rfSixProducts](C26.lean#L5461)

```lean
theorem rfSixProducts :
    2^(4*1+2) < 256 ∧ 256 ≤ 2^(4*2+2) ∧ 2*2+2 = 6
```


## Exercise 35.4 · A relative scale.

A wanted direction has singular value one eighth of the leading value. With q = 9, compare its relative magnitude after one unbroken power with two to the power minus 53. What does this test establish?

Checked inline · 35. Power iteration without forming a large power · PDF code p. 236 · EPUB c35.xhtml · [C26.rfUnbroken](C26.lean#L5472)

```lean
theorem rfUnbroken : 2^53 < (8 : Nat)^(2*9+1)
```


## Lemma 36.1 · No loss at the endpoint.

All the filters have value one at x equal to one in the scaled variable.

Checked inline · 36. Keeping the Krylov history · PDF code p. 238 · EPUB c36.xhtml · [C26.rfAtOne](C26.lean#L5499)

```lean
theorem rfAtOne (n : Nat) :
    rfCheb 1 n = 1 ∧ rfCheb 1 (n+1) = 1
```


## Proposition 36.2 · A leakage target.

Suppose the squared correction under the square root is at most δ. Then the root is at most 1+δ for nonnegative δ. Verify the comparison after writing δ = a/b with a and b nonnegative and b positive.

Checked inline · 36. Keeping the Krylov history · PDF code p. 241 · EPUB c36.xhtml · [C26.rfLeakRoot](C26.lean#L5544)

```lean
theorem rfLeakRoot (a b : Nat) :
    b*b+a*b ≤ (b+a)*(b+a)
```


## Exercise 36.3 · See acceleration at a fixed point.

Evaluate T₅ at two. Compare with the fifth power there. Does this gain come with growth at the endpoint one?

Checked inline · 36. Keeping the Krylov history · PDF code p. 241 · EPUB c36.xhtml · [C26.rfFilter](C26.lean#L5556)

```lean
theorem rfFilter :
    rfCheb 2 5 = 362 ∧ 2^5 = 32 ∧ rfCheb 1 5 = 1
```


## Exercise 36.4 · Price the history.

If each block has width ℓ and no direction is discarded, how many candidate columns are stored? Compare this with storing just the last block under a capacity of 192 columns for ℓ = 24.

Checked inline · 36. Keeping the Krylov history · PDF code p. 241 · EPUB c36.xhtml · [C26.rfHistory](C26.lean#L5567)

```lean
theorem rfHistory (q : Nat) :
    (q+1)*24 ≤ 192 ↔ q ≤ 7
```


## Lemma 37.1 · Compare two feasible truncations.

Suppose the selected coefficient tail is no larger than the coefficient error of a feasible competitor. If the competitor has total energy equal to the optimal tail plus leakage, the selected energy is bounded by that same sum.

Checked inline · 37. Return exactly k directions · PDF code p. 243 · EPUB c37.xhtml · [C26.rfCompare](C26.lean#L5596)

```lean
theorem rfCompare (miss tail alt t leak : Nat) (h : tail ≤ alt)
    (e : miss+alt = t+leak) : rfExtract miss tail ≤ t+leak
```


## Exercise 37.2 · A hidden factor of two.

Take A diagonal with entries five, four, three. Let Q contain the first and third coordinate vectors and let k be one. Compute the spectral residual of the projection, that of the small truncation on its domain and the final error. Locate the slack in adding squared maxima.

Checked inline · 37. Return exactly k directions · PDF code p. 245 · EPUB c37.xhtml · [C26.rfSeparateMax](C26.lean#L5629)

```lean
theorem rfSeparateMax :
    max (4^2) (3^2) = 16 ∧ 4^2+3^2 = 25 ∧
    (4 : Nat)^2 + 3^2 > max (4^2) (3^2)
```


## Proposition 37.3 · A score that survives truncation.

Suppose E is the energy of A and s is the sum of the first k squared singular values of B. The squared Frobenius residual e satisfies e+s = E. Hence an implementation can certify a budget b by the comparison E ≤ s+b.

Checked inline · 37. Return exactly k directions · PDF code p. 246 · EPUB c37.xhtml · [C26.rfScore](C26.lean#L5641)

```lean
theorem rfScore (e s t E miss : Nat) (a : E = miss+(s+t))
    (b : e = miss+t) (budget : Nat) :
    e+s = E ∧ (e ≤ budget ↔ E ≤ s+budget)
```


## Exercise 37.4 · Choose the first affordable rank.

An array has energy 200 and the squared singular values of the small matrix start with 81, 64, 25 and 9. The budget for squared residual is 30. Determine the minimum number of triples to keep.

Checked inline · 37. Return exactly k directions · PDF code p. 246 · EPUB c37.xhtml · [C26.rfBudgetChoice](C26.lean#L5653)

```lean
theorem rfBudgetChoice :
    81+64+30 < 200 ∧ 81+64+25+30 = 200 ∧
    81+64+25+9+21 = 200
```


## Lemma 38.1 · The misplaced mass.

Express all weights in units of a common denominator. When the leading captured mass and the trailing mass sum to the prescribed total, the missing leading mass equals the trailing mass.

Checked inline · 38. Principal components and ambiguous directions · PDF code p. 249 · EPUB c38.xhtml · [C26.rfMissMass](C26.lean#L5687)

```lean
theorem rfMissMass (total hit outside : Nat)
    (h : hit+outside = total) : rfMassGap total hit = outside
```


## Theorem 38.2 · The gap inequality.

Suppose the missed leading energy is at least λ times m and the captured trailing energy is at most ν times m. Then the positive difference of these energies is at least (λ−ν)m when λ ≥ ν.

Checked inline · 38. Principal components and ambiguous directions · PDF code p. 249 · EPUB c38.xhtml · [C26.rfGap](C26.lean#L5699)

```lean
theorem rfGap (a b m hi lo : Nat)
    (x : hi*m ≤ a) (y : b ≤ lo*m) : (hi-lo)*m ≤ a-b
```


## Exercise 38.3 · Orthogonal answers.

Take squared singular values 10001 and 10000. Compare the two coordinate lines as candidates for one principal component. Determine their relative squared reconstruction error and explain equality in the gap inequality.

Checked inline · 38. Principal components and ambiguous directions · PDF code p. 250 · EPUB c38.xhtml · [C26.rfNearTie](C26.lean#L5714)

```lean
theorem rfNearTie :
    10001*10000 = (10000+1)*10000 ∧
    (10001-10000)*1 = 1
```


## Exercise 38.4 · A centered scalar stream.

Two batches have sizes two and three with respective means one and six. Each batch is constant. Compute the sum of squared deviations about the global mean and explain the error of adding just the within-batch deviations.

Checked inline · 38. Principal components and ambiguous directions · PDF code p. 250 · EPUB c38.xhtml · [C26.rfCenters](C26.lean#L5726)

```lean
theorem rfCenters :
    2*1+3*6 = (2+3)*4 ∧ 2*(4-1)^2+3*(6-4)^2 = 30
```


## Counterexample 39.1 · Symmetry without positivity.

Use the matrix with every entry one in dimension two, and let P project onto the first coordinate. The symmetrized left projection has a negative quadratic form.

Checked inline · 39. A positive approximation from one block of columns · PDF code p. 253 · EPUB c39.xhtml · [C26.rfSymFailure](C26.lean#L5761)

```lean
theorem rfSymFailure :
    (1+(-2) : Int)^2 = 1 ∧ rfSymForm 1 1 1 (-2) = -2
```


## Exercise 39.2 · An interval of completions.

The first column is (4,6). If a positive semidefinite completion has trace at most seventeen, determine every allowed second diagonal value. What if the trace bound is removed?

Checked inline · 39. A positive approximation from one block of columns · PDF code p. 254 · EPUB c39.xhtml · [C26.rfCompletion](C26.lean#L5783)

```lean
theorem rfCompletion (c : Int) :
    4*c ≥ 6^2 ∧ 4+c ≤ 17 ↔ 9 ≤ c ∧ c ≤ 13
```


## Lemma 39.3 · Zero pivot.

A positive semidefinite two by two matrix with zero first diagonal must have zero off-diagonal entry. Verify the determinant implication for integer entries.

Checked inline · 39. A positive approximation from one block of columns · PDF code p. 255 · EPUB c39.xhtml · [C26.rfZeroPivot](C26.lean#L5794)

```lean
theorem rfZeroPivot (b c : Int) (h : 0*c-b*b ≥ 0) : b = 0
```

- Checked inside [C26.rfZeroPivot / he](C26.lean#L5795) · `: b*b = 0`
- Checked inside [C26.rfZeroPivot / hs](C26.lean#L5796) · `: 0 ≤ b*b`
- Checked inside [C26.rfZeroPivot / u](C26.lean#L5799) · `: 0 ≤ -b`

## Exercise 39.4 · A redundant query.

For the matrix with first column (4,6) and second diagonal thirteen, compare the Nyström answer from querying the first coordinate once with that from querying it twice. Why would using an ordinary inverse in the second calculation fail?

Checked inline · 39. A positive approximation from one block of columns · PDF code p. 255 · EPUB c39.xhtml · [C26.rfDuplicate](C26.lean#L5812)

```lean
theorem rfDuplicate :
    (4*4-4*4 : Int) = 0 ∧ 4*9 = 6^2 ∧ 4*13 > 6^2
```


## Proposition 40.1 · One loss in two languages.

Let E be the total energy of S, equal to the trace of A. Suppose e plus the retained singular energy of PS equals E and the retained energy equals the trace m of Nₖ. Then e is the trace deficit of Nₖ.

Checked inline · 40. A fixed rank trace guarantee · PDF code p. 258 · EPUB c40.xhtml · [C26.rfTraceBridge](C26.lean#L5863)

```lean
theorem rfTraceBridge (E kept m e : Nat) (h : e+kept = E)
    (g : kept = m) : rfDiscard E m = e
```


## Exercise 40.2 · A trace deficit can vanish in the wrong order.

Give two positive diagonal matrices of trace six whose difference has trace norm eight. Explain which assumption in the trace argument fails.

Checked inline · 40. A fixed rank trace guarantee · PDF code p. 259 · EPUB c40.xhtml · [C26.rfWrongOrder](C26.lean#L5875)

```lean
theorem rfWrongOrder :
    (5+1 : Int) = 1+5 ∧
    (5-1 : Int).natAbs + (1-5 : Int).natAbs = 8
```


## Lemma 40.3 · A robust decision.

If the true trace is at most U and the retained trace at least L, then U ≤ L+b certifies that the true nonnegative deficit is at most b.

Checked inline · 40. A fixed rank trace guarantee · PDF code p. 260 · EPUB c40.xhtml · [C26.rfTraceBox](C26.lean#L5892)

```lean
theorem rfTraceBox (E m U L b : Nat)
    (h : E ≤ U) (g : L ≤ m) (j : U ≤ L+b) :
    rfDiscard E m ≤ b
```


## Exercise 40.4 · Choose rank with rounding uncertainty.

The measured total is 1000 with absolute uncertainty two. Three retained eigenvalues sum to 970 with absolute uncertainty three on the sum. A fourth is measured as eight with uncertainty one. Which ranks can be certified against a budget of thirty using just these intervals?

Checked inline · 40. A fixed rank trace guarantee · PDF code p. 260 · EPUB c40.xhtml · [C26.rfTraceRounding](C26.lean#L5905)

```lean
theorem rfTraceRounding :
    1002-967 = 35 ∧ 30 < 1002-967 ∧
    1002-(967+7) = 28 ∧ 1002-(967+7) ≤ 30
```


## Theorem 41.1 · A cleared quotient bound.

Let m be the denominator and a the residual quadratic form. If m ≥ λt and a ≤ et for a common squared length t, then λ(m+a) ≤ (λ+e)m.

Checked inline · 41. A shifted solve with a positive sketch · PDF code p. 262 · EPUB c41.xhtml · [C26.rfShifted](C26.lean#L5935)

```lean
theorem rfShifted (m a l t e : Nat) (h : l*t ≤ m)
    (g : a ≤ e*t) : l*rfQuotNum m a ≤ (l+e)*m
```


## Exercise 41.2 · A convergence certificate.

Let e ≤ 3λ and λ positive. Assume the initial error norm is positive. Show that the energy error bound after seven steps is less than one thousandth of the initial norm.

Checked inline · 41. A shifted solve with a positive sketch · PDF code p. 263 · EPUB c41.xhtml · [C26.rfSevenSteps](C26.lean#L5957)

```lean
theorem rfSevenSteps (e l : Nat) (h : e ≤ 3*l) :
    l+e ≤ 4*l ∧ 2*1000 < (3 : Nat)^7
```


## Lemma 41.3 · The tail can be large in trace.

For m equal omitted eigenvalues λ, the trace certificate would give condition bound 1+m, while the spectral certificate gives two for m positive and λ positive.

Checked inline · 41. A shifted solve with a positive sketch · PDF code p. 264 · EPUB c41.xhtml · [C26.rfFlatShift](C26.lean#L5970)

```lean
theorem rfFlatShift (m l : Nat) :
    l+m*l = (1+m)*l ∧ l+l = 2*l
```


## Exercise 41.4 · A failure of a one-sided test.

Let A be zero and choose a candidate N diagonal with entries nine and zero. Take λ equal to one. Compute the preconditioned eigenvalues. What would go wrong with testing only the largest eigenvalue of A−N against zero?

Checked inline · 41. A shifted solve with a positive sketch · PDF code p. 264 · EPUB c41.xhtml · [C26.rfOverestimate](C26.lean#L5982)

```lean
theorem rfOverestimate :
    max (-9 : Int) 0 = 0 ∧ (9+1 : Nat) = 10*(0+1) ∧
    (1 : Nat) < 9+1
```


## Lemma 42.1 · A useful cancellation.

The numerator of the coefficient inflation factor over the denominator s−r−1 equals s−1 for every admissible r.

Checked inline · 42. Recovering coefficients in one pass · PDF code p. 266 · EPUB c42.xhtml · [C26.rfFactor](C26.lean#L6018)

```lean
theorem rfFactor (s r : Nat) (h : r+2 ≤ s) :
    rfExtra s r + r = s-1 ∧ 0 < rfExtra s r
```


## Proposition 42.2 · Uniform control over random rank.

Suppose r ≤ ℓ and ℓ+2 ≤ s. For every nonnegative target numerator t the comparison t/(s−r−1) ≤ t/(s−ℓ−1) follows by clearing the two positive denominators.

Checked inline · 42. Recovering coefficients in one pass · PDF code p. 268 · EPUB c42.xhtml · [C26.rfRankMonotone](C26.lean#L6043)

```lean
theorem rfRankMonotone (r l s t : Nat)
    (a : r ≤ l) (b : l+2 ≤ s) :
    0 < rfExtra s l ∧ t*rfExtra s l ≤ t*rfExtra s r
```


## Exercise 42.3 · Allocate a square budget.

For k = 8 and ℓ+s = 64, compare ℓ equal to 12, 16 and 24 using the displayed product estimate. Which candidate wins?

Checked inline · 42. Recovering coefficients in one pass · PDF code p. 268 · EPUB c42.xhtml · [C26.rfAllocation](C26.lean#L6058)

```lean
theorem rfAllocation :
    47*15*(39*3) < 51*11*(31*7) ∧
    47*15*(15*15) < 39*23*(31*7)
```


## Exercise 42.4 · A reused observation can be blind.

Let a row measurement select the second coordinate of a two-dimensional vector and suppose the chosen basis consists of the first coordinate vector. Show that this measurement cannot recover its coefficient, even for an exactly represented vector.

Checked inline · 42. Recovering coefficients in one pass · PDF code p. 269 · EPUB c42.xhtml · [C26.rfBlind](C26.lean#L6086)

```lean
theorem rfBlind :
    let observe := fun p : Int × Int => p.2
    ∀ a b : Int, a ≠ b →
      observe (a,0) = observe (b,0) ∧
      ((a,0) : Int × Int) ≠ (b,0)
```


## Lemma 43.1 · Which block is counted twice?

The sum of the two one-sided omitted energies exceeds the ideal two-sided residual by exactly the energy of the block outside both spaces.

Checked inline · 43. Two subspaces and a streaming core · PDF code p. 271 · EPUB c43.xhtml · [C26.rfBothSides](C26.lean#L6123)

```lean
theorem rfBothSides (c d e : Nat) :
    (d+e)+(c+e) = rfBlockLoss c d e + e
```


## Proposition 43.2 · A safe core size.

Suppose each second moment factor is at most one. Write them as x/u and y/v with positive denominators. After clearing uv, the expected extra core error is at most the exact-core error.

Checked inline · 43. Two subspaces and a streaming core · PDF code p. 272 · EPUB c43.xhtml · [C26.rfCore](C26.lean#L6144)

```lean
theorem rfCore (x y u v c d e : Nat) (h : x ≤ u) (g : y ≤ v) :
    u*y*c+x*v*d+x*y*e ≤ u*v*rfBlockLoss c d e
```


## Exercise 43.3 · Center without division.

A linear measurement gives value z on the raw data and u on the outer product of the all-ones vector with the sum of the rows. If z₁,z₂ and u₁,u₂ are additive contributions, show how to form the measurement of n times the centered matrix.

Checked inline · 43. Two subspaces and a streaming core · PDF code p. 273 · EPUB c43.xhtml · [C26.rfMergedCenter](C26.lean#L6166)

```lean
theorem rfMergedCenter (n x y u v : Int) :
    n*(x+y)-(u+v) = (n*x-u)+(n*y-v)
```


## Exercise 43.4 · A mixed term matters.

Suppose both factors α and β equal two and the entire omitted energy lies in E. Compare the expected squared error factor against the ideal core with the factor one would obtain by considering only the LD and CRᵀ terms.

Checked inline · 43. Two subspaces and a streaming core · PDF code p. 274 · EPUB c43.xhtml · [C26.rfCoupled](C26.lean#L6178)

```lean
theorem rfCoupled (e : Nat) (h : 0 < e) :
    (1+2*2)*e = 5*e ∧ e < (1+2*2)*e
```


## Lemma 44.1 · An integer budget for the maximum test.

With α equal to ten and three independent probes, the miss probability bound is one in a thousand. Doubling the number of independent probes squares the bound.

Checked inline · 44. Measure a residual with fresh randomness · PDF code p. 277 · EPUB c44.xhtml · [C26.rfMissBudget](C26.lean#L6219)

```lean
theorem rfMissBudget (a m : Nat) :
    rfMisses 10 3 = 1000 ∧
    rfMisses a (m+m) = rfMisses a m * rfMisses a m
```


## Exercise 44.2 · A two-coordinate warning.

Let an observation use just the first coordinate vector. Give a projection that passes the observation perfectly and fails on the second coordinate vector. Verify that its residual is idempotent on every integer pair.

Checked inline · 44. Measure a residual with fresh randomness · PDF code p. 277 · EPUB c44.xhtml · [C26.rfUnseen](C26.lean#L6240)

```lean
theorem rfUnseen (p : Int × Int) :
    rfOutside (1,0) = (0,0) ∧ rfOutside (0,1) = (0,1) ∧
    rfOutside (rfOutside p) = rfOutside p
```


## Proposition 44.3 · Equal weights reduce relative variance.

For r equal nonzero squared singular values a, the effective count is r. Verify the identity after clearing the sum of their squares.

Checked inline · 44. Measure a residual with fresh randomness · PDF code p. 278 · EPUB c44.xhtml · [C26.rfEffective](C26.lean#L6259)

```lean
theorem rfEffective (r a : Nat) :
    (r*a)*(r*a) = r*(r*(a*a))
```


## Exercise 44.4 · A variance budget.

For r₂ at least ten, how many probes suffice by Chebyshev's inequality to make a relative error of at least one fifth have probability at most one tenth? Give the least count justified by this particular comparison.

Checked inline · 44. Measure a residual with fresh randomness · PDF code p. 279 · EPUB c44.xhtml · [C26.rfVarianceBudget](C26.lean#L6270)

```lean
theorem rfVarianceBudget (m : Nat) :
    2*25*10 ≤ 10*m ↔ 50 ≤ m
```


## Proposition 45.1 · Simultaneous budget.

If each candidate has a miss allowance at most a in units of a common probability denominator, the sum of the allowances is at most the number of candidates times a.

Checked inline · 45. Stopping on evidence · PDF code p. 281 · EPUB c45.xhtml · [C26.rfMenu](C26.lean#L6303)

```lean
theorem rfMenu (events : List Nat) (a : Nat)
    (h : ∀ x ∈ events, x ≤ a) :
    rfCap events ≤ events.length*a
```

- Checked inside [C26.rfMenu / hx](C26.lean#L6310) · `:= h x (by simp)`
- Checked inside [C26.rfMenu / ht](C26.lean#L6311) · `:= ih (by intro y hy exact h y (by simp [hy]))`

## Lemma 45.2 · Spending half the remainder.

In integer units choose a starting budget and let a round consume at most half of what is left. Define the next remainder by subtraction. Then accumulated spending plus the remainder stays equal to the initial amount and the next allowance fits.

Checked inline · 45. Stopping on evidence · PDF code p. 282 · EPUB c45.xhtml · [C26.rfReserve](C26.lean#L6329)

```lean
theorem rfReserve (total spent left take : Nat)
    (e : spent+left = total) (h : 2*take ≤ left) :
    spent+take+(left-take) = total ∧ take ≤ left-take
```


## Exercise 45.3 · A fixed menu with a shared batch.

Budget a miss probability of at most one in ten thousand over 32 preselected candidates with α equal to ten. Find the smallest certified common batch size.

Checked inline · 45. Stopping on evidence · PDF code p. 283 · EPUB c45.xhtml · [C26.rfSharedBatch](C26.lean#L6341)

```lean
theorem rfSharedBatch :
    10^5 < 32*10000 ∧ 32*10000 ≤ 10^6
```


## Exercise 45.4 · A conservative stopping rule.

A positive residual has trace bounded above by twelve, and a solver uses a shift of two. A fresh spectral test supplies an upper bound five on an event of the stated confidence. Compare the two upper bounds on condition number. May the solver certify a target of four on that event?

Checked inline · 45. Stopping on evidence · PDF code p. 284 · EPUB c45.xhtml · [C26.rfCertifiedShift](C26.lean#L6361)

```lean
theorem rfCertifiedShift :
    2+12 = 7*2 ∧ 2+5 < 4*2 ∧ 2+12 > 4*2
```


## Theorem 46.1 · An unbiased square.

For an arbitrary integral symmetric two by two matrix, the sum of the four sign measurements equals four times the trace.

Checked inline · 46. A trace from a quadratic form · PDF code p. 287 · EPUB c46.xhtml · [C26.trFour](C26.lean#L6401)

```lean
theorem trFour (a b d : Int) :
    trProbe a b d 1 1 + trProbe a b d 1 (-1) +
    trProbe a b d (-1) 1 + trProbe a b d (-1) (-1) =
      4*(a+d)
```


## Exercise 46.2 · The two samplers trade places.

Compare the sign and coordinate estimators on the two matrices with diagonal pairs (2,0) and (1,1), with respective off-diagonal entries zero and one. Which is exact in each case?

Checked inline · 46. A trace from a quadratic form · PDF code p. 288 · EPUB c46.xhtml · [C26.trTrade](C26.lean#L6417)

```lean
theorem trTrade :
    trProbe 2 0 0 1 1 = 2 ∧ trProbe 2 0 0 1 (-1) = 2 ∧
    trProbe 1 1 1 1 1 = 4 ∧ trProbe 1 1 1 1 (-1) = 0 ∧
    (2*2,2*0) ≠ (2*1,2*1)
```


## Lemma 46.3 · A blind probe.

Take the two-dimensional sign vector (1,1). The integer matrix equal to twice the complementary projector gives a zero measurement on that vector and four on the orthogonal sign vector.

Checked inline · 46. A trace from a quadratic form · PDF code p. 289 · EPUB c46.xhtml · [C26.trBlind](C26.lean#L6433)

```lean
theorem trBlind :
    trProbe 1 (-1) 1 1 1 = 0 ∧
    trProbe 1 (-1) 1 1 (-1) = 4
```


## Exercise 46.4 · A nonsymmetric input.

Which portion of a real square matrix is visible in a quadratic measurement? Explain why estimating the trace of a nonsymmetric matrix is still possible.

Checked inline · 46. A trace from a quadratic form · PDF code p. 289 · EPUB c46.xhtml · [C26.trSkew](C26.lean#L6447)

```lean
theorem trSkew (b x y : Int) : b*x*y - b*y*x = 0
```


## Lemma 47.1 · Three correlated characters.

On three independent signs, multiply the vector by its first sign to fix that coordinate at one. For off-diagonal entries a,b,c the four remaining errors have sum zero.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 291 · EPUB c47.xhtml · [C26.trThree](C26.lean#L6476)

```lean
theorem trThree (a b c : Int) :
    trErr3 a b c 1 1 + trErr3 a b c 1 (-1) +
      trErr3 a b c (-1) 1 + trErr3 a b c (-1) (-1) = 0
```


## Exercise 47.2 · The cost of a missing fourth moment.

Compute the variance for this matrix under fully independent signs and under the constrained signs.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 292 · EPUB c47.xhtml · [C26.trFourth](C26.lean#L6491)

```lean
theorem trFourth :
    (4 : Int)^2 + 0^2 + 0^2 + (-4)^2 = 4*8 ∧
    (4 : Int)^2 + (-4)^2 = 2*16
```


## Proposition 47.3 · A spectral budget.

For a finite list of nonnegative integer eigenvalue units, the sum of squares is bounded by the square of the sum.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 293 · EPUB c47.xhtml · [C26.trPositive](C26.lean#L6515)

```lean
theorem trPositive (xs : List Nat) : trMass xs ≤ xs.sum*xs.sum
```


## Exercise 47.4 · An ill-conditioned question.

For a symmetric matrix with zero diagonal and off-diagonal k, compare the trace and the error of a single sign measurement. Can a fixed relative tolerance express the typical uncertainty?

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 293 · EPUB c47.xhtml · [C26.trZeroMean](C26.lean#L6529)

```lean
theorem trZeroMean (k : Int) :
    trProbe 0 k 0 1 1 = 2*k ∧ trProbe 0 k 0 1 (-1) = -2*k
```


## Theorem 48.1 · An integer amplification rule.

For 2k+1 groups the union estimate with k+1 bad groups is at most one divided by two raised to k. In fact the displayed comparison has fourfold slack.

Checked inline · 48. Confidence is a separate resource · PDF code p. 295 · EPUB c48.xhtml · [C26.trAmplify](C26.lean#L6554)

```lean
theorem trAmplify (k : Nat) :
    4 * (2^k * 2^trGroups k) = 8^(k+1)
```


## Exercise 48.2 · A conservative budget.

For ε equal to one quarter choose the group size and the number of groups with k equal to twenty. Verify that the failure estimate is below one millionth.

Checked inline · 48. Confidence is a separate resource · PDF code p. 295 · EPUB c48.xhtml · [C26.trBudget](C26.lean#L6569)

```lean
theorem trBudget : 16*4^2 * trGroups 20 = 10496 ∧
    1000000 < 2^20
```


## Lemma 48.3 · A median of three.

Given x at most y at most z, if at least two observations are in the closed integer interval from l to u, the middle one belongs to that interval.

Checked inline · 48. Confidence is a separate resource · PDF code p. 296 · EPUB c48.xhtml · [C26.trMedian](C26.lean#L6583)

```lean
theorem trMedian (l u x y z : Int) (a : x ≤ y) (b : y ≤ z)
    (h : (l ≤ x ∧ y ≤ u) ∨ (l ≤ y ∧ z ≤ u) ∨
      (l ≤ x ∧ z ≤ u)) : l ≤ y ∧ y ≤ u
```


## Exercise 48.4 · Repeated evidence.

Suppose all groups receive the same random response, which lies outside the requested interval with probability one eighth. For any odd group count find the probability of median failure. Compare with the independent estimate for nine groups.

Checked inline · 48. Confidence is a separate resource · PDF code p. 296 · EPUB c48.xhtml · [C26.trRepeat](C26.lean#L6595)

```lean
theorem trRepeat : 8^5 = 64 * 2^trGroups 4 ∧ 8 < 64
```


## Proposition 49.1 · A rotated decomposition.

Compress an integral symmetric plane matrix to the diagonal line and its perpendicular. The two Rayleigh quotients add to the trace.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 298 · EPUB c49.xhtml · [C26.trRotated](C26.lean#L6621)

```lean
theorem trRotated (a b d : Int) :
    trCompression a b d + trComplement a b d = 2*(a+d)
```


## Exercise 49.2 · A smaller residual can have more noise.

Check the two full probe values and the two deflated values for this identity. Compute the resulting variance.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 299 · EPUB c49.xhtml · [C26.trMoreNoise](C26.lean#L6636)

```lean
theorem trMoreNoise :
    trProbe 1 0 1 1 1 = 2 ∧ trProbe 1 0 1 1 (-1) = 2 ∧
    2 + trProbe 1 (-1) 1 1 1 = 2 ∧
    2 + trProbe 1 (-1) 1 1 (-1) = 6
```


## Lemma 49.3 · Mixture with constant mean.

Two experiments have group totals mτ and nτ and are combined without rescaling their observations. The resulting total is exactly (m+n)τ.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 300 · EPUB c49.xhtml · [C26.trMix](C26.lean#L6652)

```lean
theorem trMix (m n t a b : Int) (ha : a = m*t) (hb : b = n*t) :
    a+b = (m+n)*t
```


## Exercise 49.4 · Count the passes.

A pilot uses h products at once. It returns r columns. An exact compression and s independent corrections are required. How many further products and adaptive batches are necessary for the procedure above?

Checked inline · 49. Pay exactly for a subspace · PDF code p. 300 · EPUB c49.xhtml · [C26.trCost](C26.lean#L6663)

```lean
theorem trCost (h r s : Nat) (hr : r ≤ h) :
    h+r+s ≤ 2*h+s
```


## Lemma 50.1 · A finite spectral tail estimate.

Suppose every member x of a finite list satisfies hx ≤ t and the sum is at most t. Then h times the sum of squares is at most t squared.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 303 · EPUB c50.xhtml · [C26.trTailBound](C26.lean#L6694)

```lean
theorem trTailBound (xs : List Nat) (h t : Nat)
    (a : ∀ x ∈ xs, h*x ≤ t) (b : xs.sum ≤ t) :
    h * trTail xs ≤ t*t
```


## Proposition 50.2 · Clear the probability bound.

With the stated k and s, nine times the numerator of the Chebyshev estimate is at most the denominator. The maximum product count is 30u+2.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 304 · EPUB c50.xhtml · [C26.trHutch](C26.lean#L6718)

```lean
theorem trHutch (u : Nat) :
    9*(4*(u*u)) ≤ (6*u)*(6*u+1) ∧
    2*(2*(6*u)+1)+6*u = 30*u+2
```

- Checked inside [C26.trHutch / h](C26.lean#L6722) · `: 6*u*(6*u) = 36*(u*u)`

## Exercise 50.3 · A break-even check.

For reciprocal accuracy u compare this conservative budget with the single-group sign bound of Chapter 48. Determine when the displayed linear budget is no larger than the quadratic one for positive integer u.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 305 · EPUB c50.xhtml · [C26.trBreakEven](C26.lean#L6735)

```lean
theorem trBreakEven (u : Nat) (h : 2 ≤ u) :
    30*u+2 ≤ 16*(u*u)
```

- Checked inside [C26.trBreakEven / e](C26.lean#L6737) · `:= Nat.mul_le_mul_right u h`

## Exercise 50.4 · A fixed total budget.

Suppose the available count beyond two is 8k₀ and you can choose k and s with 4k+s = 8k₀. Show that the simplified variance denominator ks is maximized at k equal to k₀.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 305 · EPUB c50.xhtml · [C26.trBalance](C26.lean#L6747)

```lean
theorem trBalance (k s u : Int) (h : 4*k+s = 8*u) :
    k*s ≤ 4*(u*u)
```

- Checked inside [C26.trBalance / p](C26.lean#L6749) · `: 0 ≤ (k-u)*(k-u)`
- Checked inside [C26.trBalance / f](C26.lean#L6753) · `: 0 ≤ -(k-u)`
- Checked inside [C26.trBalance / q](C26.lean#L6755) · `:= congrArg (fun z => k*z) h`

## Theorem 51.1 · Symmetrization on a pair.

Four times the squared error of the average of x and y about t, expressed without fractions, plus the squared difference of x and y is twice the sum of their individual squared errors.

Checked inline · 51. Exchange the pilot and the test · PDF code p. 307 · EPUB c51.xhtml · [C26.trSymmetry](C26.lean#L6784)

```lean
theorem trSymmetry (x y t : Int) :
    trDev (x+y) (2*t) + trDev x y =
      2*(trDev x t + trDev y t)
```

- Checked inside [C26.trSymmetry / e](C26.lean#L6787) · `: x+y-2*t = (x-t)+(y-t)`
- Checked inside [C26.trSymmetry / f](C26.lean#L6788) · `: x-y = (x-t)-(y-t)`

## Exercise 51.2 · A deceptive error bar.

Verify that rescaling the two equal estimates by subtracting the true trace gives a squared error of one in both cases. Compare with their squared difference.

Checked inline · 51. Exchange the pilot and the test · PDF code p. 308 · EPUB c51.xhtml · [C26.trPaired](C26.lean#L6814)

```lean
theorem trPaired (p : Bool) :
    trDev (trLeave p) 2 = 1 ∧
    trDev (trLeave p) (trLeave p) = 0
```


## Lemma 51.3 · Shared product accounting.

For m pilot columns whose joint image has rank r at most m, the initial sketch and the products with the joint basis fit in a budget of 2m.

Checked inline · 51. Exchange the pilot and the test · PDF code p. 309 · EPUB c51.xhtml · [C26.trShare](C26.lean#L6829)

```lean
theorem trShare (m r : Nat) (h : r ≤ m) : m+r ≤ 2*m
```


## Exercise 51.4 · A rank loss.

Supply three columns in a plane for which dropping one distinguished column changes the rank but dropping either other column does not. Why should a program hesitate before inverting all triangular factors?

Checked inline · 51. Exchange the pilot and the test · PDF code p. 309 · EPUB c51.xhtml · [C26.trRankLoss](C26.lean#L6839)

```lean
theorem trRankLoss :
    let det := fun a b c d : Int => a*d-b*c
    det 1 1 0 0 = 0 ∧ det 1 0 0 1 = 1
```


## Lemma 52.1 · A rank one check.

If a matrix is the outer product of an integral vector with itself, using its two scalar test responses x and y gives a core xy. The crossed product of the response vectors equals the core times the original matrix.

Checked inline · 52. All questions in one batch · PDF code p. 311 · EPUB c52.xhtml · [C26.trOuterEntry](C26.lean#L6868)

```lean
theorem trOuterEntry (u v x y : Int) :
    (u*x)*(v*y) = (x*y)*(trOuter u v).2.1
```


## Exercise 52.2 · An unlucky sign sketch.

For A with all entries one on a plane, let both tests be independent pairs of signs. Find the probability that a scalar core vanishes. What does the pseudoinverse construction return for B in that event?

Checked inline · 52. All questions in one batch · PDF code p. 312 · EPUB c52.xhtml · [C26.trCoreFailure](C26.lean#L6881)

```lean
theorem trCoreFailure :
    let survives := fun a b : Int => a+b ≠ 0
    survives 1 1 ∧ survives (-1) (-1) ∧
    ¬ survives 1 (-1) ∧ ¬ survives (-1) 1 ∧
    4^2-2^2 = 12
```


## Proposition 52.3 · Two confidence regimes.

If v ≤ u, the sum uv+v² is at most 2uv. If u ≤ v, it is at most twice v².

Checked inline · 52. All questions in one batch · PDF code p. 313 · EPUB c52.xhtml · [C26.trRegimes](C26.lean#L6904)

```lean
theorem trRegimes (u v : Nat) :
    (v ≤ u → u*v+v*v ≤ 2*(u*v)) ∧
    (u ≤ v → u*v+v*v ≤ 2*(v*v))
```

- Checked inside [C26.trRegimes / e](C26.lean#L6908) · `:= Nat.mul_le_mul_right v h <;> omega`

## Exercise 52.4 · Exact fallback.

Suppose n equals 5000, u equals 100 and v equals eight. Evaluate uv+v² and uv². Can you conclude that the nonadaptive method will beat exact recovery on this machine?

Checked inline · 52. All questions in one batch · PDF code p. 313 · EPUB c52.xhtml · [C26.trQueryScales](C26.lean#L6917)

```lean
theorem trQueryScales :
    100*8+8*8 = 864 ∧ 100*8*8 = 6400 ∧
    864 < 5000 ∧ 5000 < 6400
```


## Lemma 53.1 · Two spectral masses.

For a diagonal plane operator with eigenvalues a and b and a vector (x,y), the first unnormalized moment is the sum of the eigenvalues times their squared coordinates. For a constant eigenvalue it is that value times the entire mass.

Checked inline · 53. The measure seen by a vector · PDF code p. 315 · EPUB c53.xhtml · [C26.trEqualMass](C26.lean#L6943)

```lean
theorem trEqualMass (a x y : Int) :
    trMoment a a x y = a*(x*x+y*y)
```


## Exercise 53.2 · Normalization bias.

In a plane choose the first axis with probability one quarter and the second with probability three quarters. Give the chosen vector squared length four or four thirds respectively, with a balanced sign. Check isotropy and evaluate the expected normalized Rayleigh quotient on the projector onto the first axis.

Checked inline · 53. The measure seen by a vector · PDF code p. 315 · EPUB c53.xhtml · [C26.trBiased](C26.lean#L6955)

```lean
theorem trBiased :
    3*12 = 12*3 ∧ 9*4 = 12*3 ∧ 3*2 ≠ 12
```


## Proposition 53.3 · Known nodes.

Two assignments of integer weights to the same pair of distinct integer nodes agree if their total and first moments agree.

Checked inline · 53. The measure seen by a vector · PDF code p. 316 · EPUB c53.xhtml · [C26.trTwoNodes](C26.lean#L6969)

```lean
theorem trTwoNodes (a b x y u v : Int) (hab : a ≠ b)
    (s : x+y = u+v) (r : a*x+b*y = a*u+b*v) :
    x = u ∧ y = v
```

- Checked inside [C26.trTwoNodes / e](C26.lean#L6972) · `:= congrArg (fun t => b*t) s`
- Checked inside [C26.trTwoNodes / p](C26.lean#L6974) · `: (a-b)*(x-u) = 0`

## Exercise 53.4 · Unknown nodes.

Give two different symmetric pairs of nodes with equal weights whose first moments match and whose second moments differ. Explain the implication for one-step quadrature.

Checked inline · 53. The measure seen by a vector · PDF code p. 316 · EPUB c53.xhtml · [C26.trMomentTrap](C26.lean#L6986)

```lean
theorem trMomentTrap :
    (-1 : Int)+1 = -3+3 ∧
    (-1 : Int)^2+1^2 ≠ (-3 : Int)^2+3^2
```


## Lemma 54.1 · Splitting the degree.

For degree d no greater than twice n, the pair produced by taking the smaller of d and n and assigning the remainder to the other side sums to d and has both entries at most n.

Checked inline · 54. Why k steps buy nearly twice as many moments · PDF code p. 318 · EPUB c54.xhtml · [C26.trSplitIndex](C26.lean#L7016)

```lean
theorem trSplitIndex (d n : Nat) (h : d ≤ 2*n) :
    let p := trSplitDegree n d
    p.1+p.2 = d ∧ p.1 ≤ n ∧ p.2 ≤ n
```


## Proposition 54.2 · Two approximation errors.

Suppose two answers are each within e of the same exact polynomial integral. Then they are within 2e of each other.

Checked inline · 54. Why k steps buy nearly twice as many moments · PDF code p. 319 · EPUB c54.xhtml · [C26.trTwoErrors](C26.lean#L7039)

```lean
theorem trTwoErrors (a b p e : Int)
    (x : trNear a p e) (y : trNear b p e) :
    trNear a b (2*e)
```


## Exercise 54.3 · The first missing moment.

Take a symmetric matrix with two diagonal entries 1,3 and start with equal squared weights. Compare the exact degree two moment with the one-node rule. Identify the difference as a variance.

Checked inline · 54. Why k steps buy nearly twice as many moments · PDF code p. 320 · EPUB c54.xhtml · [C26.trOneStep](C26.lean#L7052)

```lean
theorem trOneStep :
    (1 : Int)^2 + 3^2 - 2*2^2 =
      (1-2)^2 + (3-2)^2 ∧
    (1 : Int)^2+3^2 = 2*5
```


## Exercise 54.4 · A failure of an implementation test.

A program checks only that the quadrature weights add to one and that the nodes lie in the spectral interval. Construct a rule on the preceding example passing both checks while failing already at degree one.

Checked inline · 54. Why k steps buy nearly twice as many moments · PDF code p. 320 · EPUB c54.xhtml · [C26.trBadRule](C26.lean#L7065)

```lean
theorem trBadRule :
    (1 : Nat) ≤ 3 ∧ 1+0 = 1 ∧ 2*1 ≠ 1+3
```


## Proposition 55.1 · A rational stopping test.

For ρ = p/q with p smaller than q, the condition that the displayed tail bound is at most the reciprocal of a positive scale is equivalent to the integer comparison above. Multiplying both sides by q leaves the test unchanged.

Checked inline · 55. The logarithm has two error budgets · PDF code p. 322 · EPUB c55.xhtml · [C26.trPolyTest](C26.lean#L7096)

```lean
theorem trPolyTest (p q d scale : Nat) (h : p < q) :
    trTailTest p q d scale ↔
    scale*p^(d+1)*q ≤ (d+1)*(q-p)*q^(d+1)
```


## Exercise 55.2 · A small interval.

For b twice a and k equal to four, certify the scalar tail bound at degree seven. If n equals 64, what is the resulting two-sided quadrature allowance?

Checked inline · 55. The logarithm has two error budgets · PDF code p. 324 · EPUB c55.xhtml · [C26.trLogEight](C26.lean#L7115)

```lean
theorem trLogEight :
    trTailTest 1 2 7 1024 ∧ ¬ trTailTest 1 2 7 1025 ∧
    8*(2*64) = 1024
```


## Lemma 55.3 · Separate the two errors.

Suppose the computed average is within q units of the exact sample average, and the latter within s units of the true trace. The total error is at most q+s.

Checked inline · 55. The logarithm has two error budgets · PDF code p. 324 · EPUB c55.xhtml · [C26.trCombine](C26.lean#L7128)

```lean
theorem trCombine (x y t q s : Int)
    (a : trNear x y q) (b : trNear y t s) :
    trNear x t (q+s)
```


## Exercise 55.4 · A determinant of one.

Use a diagonal matrix with entries four and one quarter. Compare exact sign measurements of its logarithm with the single-node Lanczos answer on those signs.

Checked inline · 55. The logarithm has two error budgets · PDF code p. 324 · EPUB c55.xhtml · [C26.trLogBias](C26.lean#L7141)

```lean
theorem trLogBias : 16*1 = 4^2 ∧ 16+1 = 17 ∧ 17 > 8
```


## Proposition 56.1 · Test a congruence.

For a symmetric two by two K and diagonal scaling with entries x and y, the determinant after congruence is the original determinant times x²y². No assumption relates the diagonal basis of the scaling to the eigenvectors of K.

Checked inline · 56. A preconditioner with a known determinant · PDF code p. 326 · EPUB c56.xhtml · [C26.trCongruence](C26.lean#L7169)

```lean
theorem trCongruence (a b d x y : Int) :
    trDet (x*x*a) (x*y*b) (x*y*b) (y*y*d) =
      (x*x*(y*y))*trDet a b b d
```


## Exercise 56.2 · A failure of simultaneous diagonalization.

Take B diagonal with entries one and zero. Let A−B have all entries one. Compute the two products AB and BA and compare the determinant ratio of I+A to I+B.

Checked inline · 56. A preconditioner with a known determinant · PDF code p. 327 · EPUB c56.xhtml · [C26.trNoCommute](C26.lean#L7188)

```lean
theorem trNoCommute :
    (2 : Int)*0+1*0 ≠ 1*1+0*1 ∧
    trDet 3 1 1 2 = 5 ∧ trDet 2 0 0 1 = 2 ∧
    2+3 = 5
```


## Lemma 56.3 · Control by two residual summaries.

If a finite nonnegative list is bounded by r and its sum by t, its sum of squares is at most rt.

Checked inline · 56. A preconditioner with a known determinant · PDF code p. 328 · EPUB c56.xhtml · [C26.trMixedNorm](C26.lean#L7201)

```lean
theorem trMixedNorm (xs : List Nat) (r t : Nat)
    (h : ∀ a ∈ xs, a ≤ r) (g : xs.sum ≤ t) :
    trMass xs ≤ r*t
```


## Exercise 56.4 · A tail concentrated in one direction.

At fixed trace six and norm bound four, compare the two residual spectra (4,2,0) and (2,2,2). Evaluate the common bound and the actual sums of squares.

Checked inline · 56. A preconditioner with a known determinant · PDF code p. 328 · EPUB c56.xhtml · [C26.trSummaries](C26.lean#L7221)

```lean
theorem trSummaries :
    trMass [4,2,0] = 20 ∧ trMass [2,2,2] = 12 ∧
    4*6 = 24 ∧ 2*6 = 12
```


## Theorem 57.1 · More independent probes preserve the guarantee.

In the integer test for inverse failure probability h, if m probes suffice and m is at most n, then n probes also suffice with the same pilot and error budgets.

Checked inline · 57. When one probe can be justified · PDF code p. 330 · EPUB c57.xhtml · [C26.trMore](C26.lean#L7252)

```lean
theorem trMore (v a b m n h : Nat) (x : trAdequate v a b m h)
    (y : m ≤ n) : trAdequate v a b n h
```


## Exercise 57.2 · A threshold between one and two.

Use thousandths as error units and their squares as variance units. Take total tolerance 50, quadrature allowance ten and inverse failure probability twenty. Where is the largest integral V for a single probe, and what happens at the next integer?

Checked inline · 57. When one probe can be justified · PDF code p. 330 · EPUB c57.xhtml · [C26.trOneOrTwo](C26.lean#L7263)

```lean
theorem trOneOrTwo :
    trAdequate 40 50 10 1 20 ∧
    ¬ trAdequate 41 50 10 1 20 ∧
    trAdequate 41 50 10 2 20
```


## Proposition 57.3 · A break-even rule.

With fixed k, compare a pilot enlarged by d products against a saving of j probes. The enlarged pilot costs no more precisely when d is at most kj.

Checked inline · 57. When one probe can be justified · PDF code p. 331 · EPUB c57.xhtml · [C26.trBuy](C26.lean#L7280)

```lean
theorem trBuy (r k m j d : Nat) :
    r+d+k*m ≤ r+k*(m+j) ↔ d ≤ k*j
```


## Exercise 57.4 · Changing both knobs.

A pilot of width twenty leaves a requirement of five probes at twelve steps. A pilot of width fifty leaves a single probe at eight steps. Compare total products and determine the extra projection overhead, in product-time units, that would erase the advantage.

Checked inline · 57. When one probe can be justified · PDF code p. 331 · EPUB c57.xhtml · [C26.trTwoPilots](C26.lean#L7292)

```lean
theorem trTwoPilots (e : Nat) :
    50+1*8+e ≤ 20+5*12 ↔ e ≤ 22
```


## Proposition 58.1 · Two ways to obtain 196.

The mean squared deviation of the four distinct measurements is 196. The sum-of-squares formula of Chapter 47 gives the same answer.

Checked inline · 58. Enumerate every probe · PDF code p. 333 · EPUB c58.xhtml · [C26.trCensus](C26.lean#L7319)

```lean
theorem trCensus :
    40+20+8+4 = 4*18 ∧ trFourVar 18 40 20 8 4 = 4*196 ∧
    4*(6^2+3^2+2^2) = 196
```


## Lemma 58.2 · A rescaling of errors.

For every squared inner product s the two centered estimates, with the second multiplied by fourteen, are negatives of one another.

Checked inline · 58. Enumerate every probe · PDF code p. 334 · EPUB c58.xhtml · [C26.trPointwise](C26.lean#L7336)

```lean
theorem trPointwise (s : Int) :
    (4+s-18)+(14*19-s-14*18) = 0
```


## Exercise 58.3 · Check the intermediate strategy.

Recover the two measurements after coordinate deflation by considering the product of the second and third signs. Compute the variance reduction factor with respect to an ordinary sign probe.

Checked inline · 58. Enumerate every probe · PDF code p. 335 · EPUB c58.xhtml · [C26.trAxis](C26.lean#L7347)

```lean
theorem trAxis :
    trDev 22 18 + trDev 14 18 = 2*16 ∧
    196*4 = 49*16
```


## Exercise 58.4 · Check the basis dependence.

Replace u by the first coordinate vector, keeping the same rule A = I+uuᵀ. What does the sign estimator return? Compare the variance of the coordinate estimator.

Checked inline · 58. Enumerate every probe · PDF code p. 335 · EPUB c58.xhtml · [C26.trDiagonalCheck](C26.lean#L7359)

```lean
theorem trDiagonalCheck :
    8+4+4+4 = 4*5 ∧ trFourVar 5 8 4 4 4 = 4*3
```


## Theorem 59.1 · Exact cancellation of the random part.

For any squared projection s the corrected error about eighteen is (1−α)(s−14). In particular the correction α equal to one gives zero error on every input.

Checked inline · 59. A control variate can beat deflation · PDF code p. 337 · EPUB c59.xhtml · [C26.trCorrect](C26.lean#L7390)

```lean
theorem trCorrect (s a : Int) :
    trControl s a - 18 = (1-a)*(s-14) ∧
    trControl s 1 = 18
```


## Exercise 59.2 · A fitted coefficient that changes the mean.

Evaluate the corrected mean in the two-outcome example. What would happen if the coefficient were the independent sign of a second experiment?

Checked inline · 59. A control variate can beat deflation · PDF code p. 338 · EPUB c59.xhtml · [C26.trFitted](C26.lean#L7409)

```lean
theorem trFitted :
    let f := fun a b : Int => 10-a*b
    f 1 1 + f (-1) (-1) = 18 ∧
    f 1 1 + f 1 (-1) + f (-1) 1 + f (-1) (-1) = 40
```


## Proposition 59.3 · A cleared square.

Adding the squared covariance to the scaled score gives exactly the squared residual of the normal equation.

Checked inline · 59. A control variate can beat deflation · PDF code p. 339 · EPUB c59.xhtml · [C26.trComplete](C26.lean#L7430)

```lean
theorem trComplete (v c a : Int) :
    v*trScore v c a + c*c = (v*a-c)*(v*a-c)
```

- Checked inside [C26.trComplete / p](C26.lean#L7432) · `: v*(v*(a*a)) = v*a*(v*a)`
- Checked inside [C26.trComplete / q](C26.lean#L7433) · `: v*(2*(c*a)) = 2*(v*a*c)`

## Exercise 59.4 · A zero-variance control.

Can the optimal coefficient formula be used when W is already constant? Show what the correction does and determine the covariance.

Checked inline · 59. A control variate can beat deflation · PDF code p. 339 · EPUB c59.xhtml · [C26.trConstant](C26.lean#L7446)

```lean
theorem trConstant (x w a : Int) :
    x-a*(w-w) = x ∧ trScore 0 0 a = 0
```


## Theorem 60.1 · A persistent ordering.

For every budget at least three the leading-direction strategy has no larger risk than the coordinate strategy, which has no larger risk than the ordinary estimator under the given menu.

Checked inline · 60. A decision under a product budget · PDF code p. 341 · EPUB c60.xhtml · [C26.trOrdering](C26.lean#L7472)

```lean
theorem trOrdering (b : Nat) (h : 3 ≤ b) :
    trRiskLE 1 2 16 1 b ∧ trRiskLE 16 1 196 0 b
```


## Exercise 60.2 · Change the setup charge.

A better pilot costs eleven products and achieves variance one per subsequent observation. The cheaper pilot still costs one with variance sixteen. Find the first admissible integer budget at which the more expensive method is at least as accurate.

Checked inline · 60. A decision under a product budget · PDF code p. 341 · EPUB c60.xhtml · [C26.trLate](C26.lean#L7484)

```lean
theorem trLate (b : Nat) :
    trRiskLE 1 11 16 1 b ↔ 12 ≤ b
```


## Proposition 60.3 · Optimal allocation on two pilot outcomes.

The cleared excess is the square of y−3x. It vanishes at counts two and six. This argument compares allocations with the same expected cost.

Checked inline · 60. A decision under a product budget · PDF code p. 343 · EPUB c60.xhtml · [C26.trAllocation](C26.lean#L7506)

```lean
theorem trAllocation (x y : Int) :
    trAlloc x y = (y-3*x)*(y-3*x) ∧ trAlloc 2 6 = 0
```

- Checked inside [C26.trAllocation / e](C26.lean#L7513) · `: 3*x*(3*x) = 9*(x*x)`

## Exercise 60.4 · Expected cost versus a hard cap.

For the two allocations compare the average number of probes and the largest number on any run. Which one is allowed under a hard cap of four?

Checked inline · 60. A decision under a product budget · PDF code p. 343 · EPUB c60.xhtml · [C26.trHardCap](C26.lean#L7527)

```lean
theorem trHardCap (x y : Nat) (a : x ≤ 4) (b : y ≤ 4)
    (h : x+y = 8) : x = 4 ∧ y = 4
```
