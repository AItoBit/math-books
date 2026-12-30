# C31 · First-Order Methods

Working draft. The English statements below include the assumptions. The Lean signatures use the variables declared in the linked source. Each numbered result is followed by its proof or solution and its complete code. Local steps are checked within the enclosing declaration.

[PDF](C31.pdf) · [EPUB](C31.epub) · [Dependencies](axioms.txt)

## Proposition 1.1 · A one-call certificate.

At x equal to u/v with v nonzero, scale both gaps by eight times v². Twice the first scaled gap plus the second equals three times v² plus six times (2u−v)².

Checked inline · 1. What an oracle knows · PDF code p. 14 · EPUB c1.xhtml · [C31.ofmFirstQuery](C31.lean#L71)

```lean
theorem ofmFirstQuery (u v : Int) :
    2*ofmGapA u v + ofmGapB u v =
    3*v^2+6*(2*u-v)^2
```


## Exercise 1.2 · Examine two plausible steps.

Starting from zero take a step against the observed derivative with step lengths one and one quarter. Find the larger gap for each and compare them with the balanced step one half.

Checked inline · 1. What an oracle knows · PDF code p. 14 · EPUB c1.xhtml · [C31.ofmThreeSteps](C31.lean#L84)

```lean
theorem ofmThreeSteps :
    max (ofmGapA 4 4) (ofmGapB 4 4) = 144 ∧
    max (ofmGapA 1 4) (ofmGapB 1 4) = 36 ∧
    max (ofmGapA 2 4) (ofmGapB 2 4) = 16
```


## Lemma 1.3 · Count components.

A procedure using u complete passes over m terms and v batches of b component gradients has component cost um+vb, including repetitions. It fits in the budget of u+k complete passes exactly when vb ≤ km.

Checked inline · 1. What an oracle knows · PDF code p. 16 · EPUB c1.xhtml · [C31.ofmCalls](C31.lean#L102)

```lean
theorem ofmCalls (u m v b k : Nat) :
    u*m+v*b ≤ (u+k)*m ↔ v*b ≤ k*m
```


## Exercise 1.4 · A change of units.

Replace f by cf for a positive scalar c. Determine how the step length in x−η∇f(x) must change to preserve the update, and how a target objective gap should change. Does the minimizer move?

Checked inline · 1. What an oracle knows · PDF code p. 16 · EPUB c1.xhtml · [C31.ofmUnits](C31.lean#L114)

```lean
theorem ofmUnits (x g c h k : Int) (a : c*k = h) :
    x-k*(c*g) = x-h*g
```


## Lemma 2.1 · Cancellation at a barycenter.

In one coordinate let nonnegative weights a and b satisfy (a+b)z = ax+by. The weighted linear displacements from z cancel for every slope g.

Checked inline · 2. One supporting plane controls all points · PDF code p. 19 · EPUB c2.xhtml · [C31.ofmBarycenter](C31.lean#L141)

```lean
theorem ofmBarycenter (a b x y z g : Int)
    (h : (a+b)*z = a*x+b*y) :
    a*(g*(x-z))+b*(g*(y-z)) = 0
```


## Exercise 2.2 · A misleading stopping rule.

A solver stops only if the oracle supplies a subgradient of norm at most one half. At the minimum of the absolute value can a valid oracle prevent stopping? Check the supporting inequality on every integer with slope one.

Checked inline · 2. One supporting plane controls all points · PDF code p. 20 · EPUB c2.xhtml · [C31.ofmCorner](C31.lean#L158)

```lean
theorem ofmCorner (y : Int) :
    y ≤ max y (-y) ∧ (2 : Int)*1 > 1
```


## Proposition 2.3 · Add two support inequalities.

If the scalar supporting conditions hold in both directions, the product of the two differences is nonnegative.

Checked inline · 2. One supporting plane controls all points · PDF code p. 22 · EPUB c2.xhtml · [C31.ofmMonotone](C31.lean#L178)

```lean
theorem ofmMonotone (x y g h u v : Int)
    (a : u+g*(y-x) ≤ v) (b : v+h*(x-y) ≤ u) :
    0 ≤ (g-h)*(x-y)
```


## Exercise 2.4 · An average from two queries.

Suppose u and v are upper bounds on gaps at x and y. For z equal to one third x plus two thirds y, bound its gap and decide whether a target of four is certified when u is eight and v is two.

Checked inline · 2. One supporting plane controls all points · PDF code p. 22 · EPUB c2.xhtml · [C31.ofmAverage](C31.lean#L192)

```lean
theorem ofmAverage (u v g : Int)
    (h : 3*g ≤ u+2*v) (a : u ≤ 8) (b : v ≤ 2) :
    g ≤ 4
```


## Lemma 3.1 · A model with equality.

For a scalar quadratic with curvature L and any linear term, the doubled difference between the new value and its first-order prediction equals L times the squared displacement.

Checked inline · 3. A quadratic allowance for a linear model · PDF code p. 24 · EPUB c3.xhtml · [C31.ofmQuadraticModel](C31.lean#L219)

```lean
theorem ofmQuadraticModel (L b x d : Int) :
    (L*(x+d)^2+2*b*(x+d))-(L*x^2+2*b*x) -
      2*(L*x+b)*d = L*d^2
```


## Exercise 3.2 · Trial counts.

Suppose L equals nineteen and M₀ equals three. What is the largest number of failed attempts? Give a smooth scalar objective where this number is reached from a nonstationary point.

Checked inline · 3. A quadratic allowance for a linear model · PDF code p. 26 · EPUB c3.xhtml · [C31.ofmDoublings](C31.lean#L236)

```lean
theorem ofmDoublings :
    3*2^2 < 19 ∧ 19 ≤ 3*2^3 ∧ 3*2^3 < 2*19
```


## Proposition 3.3 · An exact cancellation.

In each coordinate the doubled linear contribution at this step plus the quadratic allowance, scaled by L, equals the squared error minus the squared gradient.

Checked inline · 3. A quadratic allowance for a linear model · PDF code p. 27 · EPUB c3.xhtml · [C31.ofmNoiseModel](C31.lean#L254)

```lean
theorem ofmNoiseModel (g e : Int) :
    -2*g*(g+e)+(g+e)^2 = e^2-g^2
```


## Exercise 3.4 · Read the descent certificate.

The squared gradient is at least 25, the squared error at most nine and L equals four. Which positive decrease is guaranteed? What if the same bound on the error is available when the gradient vanishes?

Checked inline · 3. A quadratic allowance for a linear model · PDF code p. 27 · EPUB c3.xhtml · [C31.ofmNoisyStep](C31.lean#L265)

```lean
theorem ofmNoisyStep (u v G E : Int)
    (h : 8*(v-u) ≤ E-G) (a : 25 ≤ G) (b : E ≤ 9) :
    v ≤ u-2
```


## Lemma 4.1 · Compatibility of two models.

If a doubled gap lies between μD and LD for a positive squared distance D, then μ ≤ L.

Checked inline · 4. Curvature below as well as above · PDF code p. 29 · EPUB c4.xhtml · [C31.ofmCurvature](C31.lean#L292)

```lean
theorem ofmCurvature (m L D G : Nat) (h : 0 < D)
    (low : m*D ≤ G) (high : G ≤ L*D) : m ≤ L :=
  Nat.le_of_mul_le_mul_right (Nat.le_trans low high) h
```


## Proposition 4.2 · The supporting bowl.

Multiplying the doubled increment of a scalar lower quadratic model by its curvature and adding the squared slope gives a perfect square.

Checked inline · 4. Curvature below as well as above · PDF code p. 31 · EPUB c4.xhtml · [C31.ofmBowl](C31.lean#L310)

```lean
theorem ofmBowl (m d g : Int) :
    m*(2*g*d+m*d^2)+g^2 = (m*d+g)^2
```


## Exercise 4.3 · How informative is one gradient?

The gradient norm is six, the lower curvature is two and the smoothness bound is eighteen. Find the allowed interval for the gap and construct two scalar quadratics realizing its endpoints at the same query with the same gradient and value.

Checked inline · 4. Curvature below as well as above · PDF code p. 31 · EPUB c4.xhtml · [C31.ofmGapInterval](C31.lean#L321)

```lean
theorem ofmGapInterval (G : Int) :
    (2*2*G ≤ 6^2 ∧ 6^2 ≤ 2*18*G) ↔
    1 ≤ G ∧ G ≤ 9
```


## Exercise 4.4 · A sensitivity test.

Take f(x) = 3x²/2. Find x(a) and the absolute displacement when a changes from six to fifteen. Does the sensitivity bound with μ equal to three have slack?

Checked inline · 4. Curvature below as well as above · PDF code p. 32 · EPUB c4.xhtml · [C31.ofmLinearShift](C31.lean#L340)

```lean
theorem ofmLinearShift (x y : Int) (a : 3*x = 6)
    (b : 3*y = 15) : x = 2 ∧ y = 5 ∧ 3*(y-x) = 15-6
```


## Lemma 5.1 · Best coefficient of decrease.

In the normalized step variable t = Lη, the doubled decrease coefficient times L is 2t−t². Its deficit from one is (1−t)².

Checked inline · 5. Descent before convexity · PDF code p. 34 · EPUB c5.xhtml · [C31.ofmWindow](C31.lean#L364)

```lean
theorem ofmWindow (p q : Int) :
    q^2-(2*p*q-p^2) = (q-p)^2
```


## Exercise 5.2 · A boundary orbit.

Take f(x) = 2x² and start at three. Compare the first two updates at steps one quarter, one half and three quarters.

Checked inline · 5. Descent before convexity · PDF code p. 34 · EPUB c5.xhtml · [C31.ofmOscillation](C31.lean#L375)

```lean
theorem ofmOscillation :
    let next := fun k x : Int => (1-k)*x
    next 1 3 = 0 ∧ next 2 3 = -3 ∧
    next 2 (next 2 3) = 3 ∧ next 3 (next 3 3) = 12
```


## Proposition 5.3 · No long run of expensive gradients.

For a list of squared gradients all at least t, its length times t cannot exceed an upper bound on their sum.

Checked inline · 5. Descent before convexity · PDF code p. 36 · EPUB c5.xhtml · [C31.ofmStationary](C31.lean#L404)

```lean
theorem ofmStationary (xs : List Nat) (t B : Nat)
    (h : ∀ x ∈ xs, t ≤ x) (p : ofmCharge xs ≤ B) :
    xs.length*t ≤ B
```

- Checked inside [C31.ofmStationary / g](C31.lean#L414) · `:= ih h.2`

## Exercise 5.4 · Norm or squared norm?

With L equal to ten and an initial objective at most twenty above a known lower bound, find the sufficient number of calls for a best gradient norm at most one tenth. Repeat for a best squared norm at most one tenth.

Checked inline · 5. Descent before convexity · PDF code p. 37 · EPUB c5.xhtml · [C31.ofmTwoBudgets](C31.lean#L427)

```lean
theorem ofmTwoBudgets (n : Nat) :
    (100*(2*10*20) ≤ n ↔ 40000 ≤ n) ∧
    (10*(2*10*20) ≤ n ↔ 4000 ≤ n)
```


## Lemma 6.1 · An exact distance expansion.

For a scalar coordinate displacement from z equal to d and gradient coordinate g, the difference of L²d² and (Ld−g)² is 2Lgd−g².

Checked inline · 6. A distance that pays for suboptimality · PDF code p. 39 · EPUB c6.xhtml · [C31.ofmDistance](C31.lean#L454)

```lean
theorem ofmDistance (L d g : Int) :
    L^2*d^2-(L*d-g)^2 = 2*L*g*d-g^2
```


## Proposition 6.2 · Finite potential argument.

If every step pays a charge by a drop in potential, then at every finite horizon the partial sum of charges plus the terminal potential is bounded by the starting potential.

Checked inline · 6. A distance that pays for suboptimality · PDF code p. 41 · EPUB c6.xhtml · [C31.ofmTelescoping](C31.lean#L477)

```lean
theorem ofmTelescoping (P c : Nat → Int)
    (h : ∀ i, P (i+1)+c i ≤ P i) (n : Nat) :
    ofmPrefix c n + P n ≤ P 0
```

- Checked inside [C31.ofmTelescoping / k](C31.lean#L484) · `:= h n`

## Exercise 6.3 · A fixed final target.

Suppose every one of N charges is at least twice an integer G. The initial potential is at most B and the terminal potential at least zero. Deduce the bound on the final target. Which hypothesis fails if a stochastic method uses the gap at its last iterate for G?

Checked inline · 6. A distance that pays for suboptimality · PDF code p. 42 · EPUB c6.xhtml · [C31.ofmLastBound](C31.lean#L494)

```lean
theorem ofmLastBound (P : Nat → Int) (n : Nat) (G B : Int)
    (h : ∀ i, P (i+1)+2*G ≤ P i) (a : P 0 ≤ B)
    (b : 0 ≤ P n) : (n : Int)*(2*G) ≤ B
```

- Checked inside [C31.ofmLastBound / k](C31.lean#L497) · `:= ofmTelescoping P (fun _ => 2*G) h n`
- Checked inside [C31.ofmLastBound / s](C31.lean#L498) · `: ofmPrefix (fun _ => 2*G) n = (n : Int)*(2*G)`

## Exercise 6.4 · A quadratic diagnostic.

Take f(x) = x²/2 but use L = 2 in the iteration. Starting at one compute the first three gaps. How does the gap at step three compare with the bound using R = 1?

Checked inline · 6. A distance that pays for suboptimality · PDF code p. 43 · EPUB c6.xhtml · [C31.ofmQuadraticGaps](C31.lean#L518)

```lean
theorem ofmQuadraticGaps (n : Nat) :
    2*(2^n)^2 = 2*4^n ∧
    2*4^1 = 8 ∧ 2*4^2 = 32 ∧ 2*4^3 = 128
```


## Lemma 7.1 · Recover the two-point estimate.

Let u and v be the shifted values at x and y, and w the value after a descent step on the shifted function. If v ≤ w and 2Lw ≤ 2Lu−D for D the squared gradient difference, then D ≤ 2L(u−v).

Checked inline · 7. A price for changing gradients · PDF code p. 45 · EPUB c7.xhtml · [C31.ofmTwoPoint](C31.lean#L546)

```lean
theorem ofmTwoPoint (u v w D L : Int) (l : 0 ≤ L)
    (a : v ≤ w) (b : 2*L*w ≤ 2*L*u-D) :
    D ≤ 2*L*(u-v)
```

- Checked inside [C31.ofmTwoPoint / k](C31.lean#L549) · `:= Int.mul_le_mul_of_nonneg_left a (show 0 ≤ 2*L by omega)`

## Proposition 7.2 · Consecutive gradients shrink.

Put y = x−g/L and h = ∇f(y). The inequality ‖g−h‖² ≤ ⟨g−h,g⟩ implies ‖h‖²+‖g−h‖² ≤ ‖g‖².

Checked inline · 7. A price for changing gradients · PDF code p. 46 · EPUB c7.xhtml · [C31.ofmGradientDecay](C31.lean#L568)

```lean
theorem ofmGradientDecay (G H C : Int)
    (a : G+H-2*C ≤ G-C) : H+(G+H-2*C) ≤ G
```


## Exercise 7.3 · The stronger decrease.

Using the preceding formulas show that twice L times the objective decrease is at least twice the smaller squared gradient norm. At a step of length 1/L which endpoint supplies that smaller norm?

Checked inline · 7. A price for changing gradients · PDF code p. 48 · EPUB c7.xhtml · [C31.ofmDescentPair](C31.lean#L590)

```lean
theorem ofmDescentPair (G H C D : Int)
    (a : G+H-2*C ≤ G-C)
    (b : 2*C+(G+H-2*C) ≤ D) (s : 0 ≤ G+H-2*C) :
    2*H ≤ D
```


## Exercise 7.4 · A forbidden transcript.

A one-dimensional oracle claims f(0) = 0, g(0) = 0, f(1) = 1/4 and g(1) = 1. Can these data come from a convex function with L equal to one? Check the ordinary support tests before using the stronger test.

Checked inline · 7. A price for changing gradients · PDF code p. 48 · EPUB c7.xhtml · [C31.ofmImpossible](C31.lean#L603)

```lean
theorem ofmImpossible :
    (0 : Int) ≤ 1 ∧ (1-4 : Int) ≤ 0 ∧
    ¬ (2 : Int) ≤ 1
```


## Lemma 8.1 · A triangular sum of improvements.

Charging twice each of F+H through F+NH gives 2NF+N(N+1)H.

Checked inline · 8. An exact worst-case constant · PDF code p. 52 · EPUB c8.xhtml · [C31.ofmTriangle](C31.lean#L645)

```lean
theorem ofmTriangle (F H : Int) (n : Nat) :
    ofmSlopeBill F H n = 2*(n : Int)*F+
      (n : Int)*(n+1 : Int)*H
```


## Proposition 8.2 · The endpoint multiplier.

For a final normalized gradient coordinate g and displacement coordinate d, the algebraic slack from multiplying the endpoint comparison by n+1 is a square.

Checked inline · 8. An exact worst-case constant · PDF code p. 53 · EPUB c8.xhtml · [C31.ofmEndpoint](C31.lean#L668)

```lean
theorem ofmEndpoint (n d g : Int) :
    d^2+n*(n+1)*g^2-(n+1)*(2*g*d-g^2) =
    (d-(n+1)*g)^2
```


## Exercise 8.3 · Check a certificate from three supplied comparisons.

Let C be the last inner product. Starting only with the distance budget, the supporting inequality and the nonnegative endpoint slack, deduce the sharp estimate. Which scalar needs a sign hypothesis when multiplying the support estimate?

Checked inline · 8. An exact worst-case constant · PDF code p. 54 · EPUB c8.xhtml · [C31.ofmExactBound](C31.lean#L680)

```lean
theorem ofmExactBound (n F C D H B : Int)
    (hn : 0 ≤ n) (d : D+2*n*F+n*(n+1)*H ≤ B)
    (s : 2*F ≤ 2*C-H)
    (p : (n+1)*(2*C-H) ≤ D+n*(n+1)*H) :
    (4*n+2)*F ≤ B
```

- Checked inside [C31.ofmExactBound / k](C31.lean#L685) · `:= Int.mul_le_mul_of_nonneg_left s (show 0 ≤ n+1 by omega)`

## Exercise 8.4 · A numerical trajectory.

Take N equal to four, R equal to nine and L equal to three. Determine every query and the final gap. Then verify the general extremal gap identity in doubled normalized units.

Checked inline · 8. An exact worst-case constant · PDF code p. 55 · EPUB c8.xhtml · [C31.ofmHuber](C31.lean#L702)

```lean
theorem ofmHuber (n a : Int) :
    (2*n+1)*(2*a*((n+1)*a)-a^2) = ((2*n+1)*a)^2 ∧
    (4*4+2 : Int)*27 = 2*3*9^2
```


## Proposition 9.1 · Pay a fixed fraction.

If the new gap U satisfies 2LU ≤ 2LF−G, and G is at least 2μF, then LU ≤ (L−μ)F. Here G represents the squared gradient norm.

Checked inline · 9. A contraction from two curvature bounds · PDF code p. 57 · EPUB c9.xhtml · [C31.ofmLinearGap](C31.lean#L723)

```lean
theorem ofmLinearGap (L m F U G : Int)
    (d : 2*L*U ≤ 2*L*F-G) (s : 2*m*F ≤ G) :
    L*U ≤ (L-m)*F
```


## Lemma 9.2 · Expand the shifted inequality.

Write H for the squared norm of h, C for the inner product and D for the squared norm of d. The shifted cocoercivity condition implies the last comparison.

Checked inline · 9. A contraction from two curvature bounds · PDF code p. 58 · EPUB c9.xhtml · [C31.ofmSector](C31.lean#L747)

```lean
theorem ofmSector (L m H C D : Int)
    (a : (L-m)*(C-m*D) ≥ H-2*m*C+m^2*D) :
    H+L*m*D ≤ (L+m)*C
```

- Checked inside [C31.ofmSector / k](C31.lean#L750) · `: (L-m)*(C-m*D)-(H-2*m*C+m^2*D) = (L+m)*C-(H+L*m*D)`

## Exercise 9.3 · Check the cancellation.

Use the sector inequality alone to bound the expanded next squared distance after clearing denominators.

Checked inline · 9. A contraction from two curvature bounds · PDF code p. 60 · EPUB c9.xhtml · [C31.ofmContract](C31.lean#L768)

```lean
theorem ofmContract (L m H C D : Int)
    (s : H+L*m*D ≤ (L+m)*C) :
    (L+m)^2*D-4*((L+m)*C)+4*H ≤ (L-m)^2*D
```


## Exercise 9.4 · Equal loss at opposite ends.

Compare the scalar quadratics of curvatures one and nine. Find the common step that minimizes the larger absolute error multiplier and compute the contraction after three steps.

Checked inline · 9. A contraction from two curvature bounds · PDF code p. 60 · EPUB c9.xhtml · [C31.ofmBalance](C31.lean#L781)

```lean
theorem ofmBalance (p q : Int) :
    4*q ≤ 5*(q-p) ∨ 4*q ≤ 5*(9*p-q)
```


## Example 10.1 · A hidden eigenvalue.

In units of one ninth the polynomial for the two proposed steps vanishes at one and nine but has absolute value greater than nine at five.

Checked inline · 10. Exact line search can keep turning · PDF code p. 62 · EPUB c10.xhtml · [C31.ofmInterior](C31.lean#L806)

```lean
theorem ofmInterior :
    ofmTwoStep 1 = 0 ∧ ofmTwoStep 9 = 0 ∧
    ofmTwoStep 5 = -16 ∧ ofmTwoStep 5 < -9
```


## Lemma 10.2 · Orthogonality after line search.

In a plane with diagonal curvatures a,b let the gradient be (u,v) and take the step p/q. If p times the curvature-weighted squared length equals q times the ordinary squared length then the old gradient is perpendicular to the next gradient.

Checked inline · 10. Exact line search can keep turning · PDF code p. 64 · EPUB c10.xhtml · [C31.ofmLineOrthogonal](C31.lean#L825)

```lean
theorem ofmLineOrthogonal (u v a b p q : Int)
    (h : p*(a*u^2+b*v^2) = q*(u^2+v^2)) :
    u*((q-p*a)*u)+v*((q-p*b)*v) = 0
```


## Exercise 10.3 · Preserve the ratio.

Assume u and v have equal squares. Verify the one-fifth step condition without dividing and show that the new gradient coordinates still have equal squares.

Checked inline · 10. Exact line search can keep turning · PDF code p. 65 · EPUB c10.xhtml · [C31.ofmSlowPair](C31.lean#L844)

```lean
theorem ofmSlowPair (u v : Int) (h : u^2 = v^2) :
    u^2+9*v^2 = 5*(u^2+v^2) ∧
    (4*u)^2 = (-4*v)^2
```


## Exercise 10.4 · The price of each search.

Suppose a matrix-vector product costs one unit and dot products are charged separately. Starting with a known gradient, how many further matrix-vector products are needed to take k exact gradient line searches on a positive definite quadratic while carrying the gradient forward? Why is this accounting special to quadratics?

Checked inline · 10. Exact line search can keep turning · PDF code p. 66 · EPUB c10.xhtml · [C31.ofmReuse](C31.lean#L856)

```lean
theorem ofmReuse (k : Nat) :
    (1+2*k)-(1+k) = k ∧ 1+k ≤ 1+2*k
```


## Lemma 11.1 · Midpoint improvement.

The squared distance identity for a midpoint can be expressed with integer coefficients after multiplying by four.

Checked inline · 11. A projection remembers the normal direction · PDF code p. 69 · EPUB c11.xhtml · [C31.ofmMidpoint](C31.lean#L886)

```lean
theorem ofmMidpoint (u p q : Int) :
    (2*u-p-q)^2+(p-q)^2 = 2*((u-p)^2+(u-q)^2)
```


## Proposition 11.2 · Retain the rejected displacement.

Write A for the squared distance between inputs, B for that between projections and C for the inner product of the two differences. Under B ≤ C the two output squares sum to at most A.

Checked inline · 11. A projection remembers the normal direction · PDF code p. 71 · EPUB c11.xhtml · [C31.ofmFirm](C31.lean#L904)

```lean
theorem ofmFirm (A B C : Int) (h : B ≤ C) :
    B+(A+B-2*C) ≤ A
```


## Exercise 11.3 · A sloping boundary.

Project (4,3) onto the half-space with first coordinate plus twice the second at most five. Compute the squared length of the rejected vector and test the inequality against the origin.

Checked inline · 11. A projection remembers the normal direction · PDF code p. 72 · EPUB c11.xhtml · [C31.ofmHalfspace](C31.lean#L918)

```lean
theorem ofmHalfspace :
    (4+2*3 : Int)-5 = 1^2+2^2 ∧
    (3+2*1 : Int) = 5 ∧
    (3^2+1^2 : Int)+(1^2+2^2) < 4^2+3^2
```


## Exercise 11.4 · Why closedness matters.

For the open ray x > 0 find the infimum of the distance from −1. Prove that no candidate on the ray realizes it, using the point halfway from that candidate to zero.

Checked inline · 11. A projection remembers the normal direction · PDF code p. 72 · EPUB c11.xhtml · [C31.ofmOpenRay](C31.lean#L931)

```lean
theorem ofmOpenRay (x : Int) (h : 0 < x) :
    0 < x ∧ 2+x < 2*(1+x)
```


## Lemma 12.1 · A step pays a comparison.

Suppose the projected step gives the distance inequality above with C denoting the inner product and G the squared gradient norm. If the loss difference F is at most C, the step gives the claimed upper bound on 2ηF.

Checked inline · 12. A subgradient can point uphill · PDF code p. 74 · EPUB c12.xhtml · [C31.ofmRegretStep](C31.lean#L955)

```lean
theorem ofmRegretStep (D U C F G t : Int)
    (p : 0 ≤ t) (a : U ≤ D-2*t*C+t^2*G) (b : F ≤ C) :
    2*t*F ≤ D-U+t^2*G
```

- Checked inside [C31.ofmRegretStep / h](C31.lean#L958) · `:= Int.mul_le_mul_of_nonneg_left b (show 0 ≤ 2*t by omega)`

## Exercise 12.2 · Balance the charges.

Suppose R and G are positive and the horizon T is given. Choose η minimizing the regret bound. What is the resulting gap bound for one fixed objective?

Checked inline · 12. A subgradient can point uphill · PDF code p. 76 · EPUB c12.xhtml · [C31.ofmBalanced](C31.lean#L978)

```lean
theorem ofmBalanced (R G k t : Int) :
    R^2+t^2*k^2*G^2-2*t*R*G*k = (R-t*G*k)^2
```


## Example 12.3 · Better than every fixed point.

On the interval from minus one to one take losses f₁(x) = x and f₂(x) = −x. Every fixed point incurs cumulative loss zero. The sequence of actions minus one then one incurs cumulative loss minus two.

Checked inline · 12. A subgradient can point uphill · PDF code p. 77 · EPUB c12.xhtml · [C31.ofmNegative](C31.lean#L992)

```lean
theorem ofmNegative (z : Int) :
    z+(-z) = 0 ∧ (-1 : Int)+(-1) < z+(-z)
```


## Exercise 12.4 · Last or average?

On the absolute value objective take x₁ equal to one and step four with no constraints. Compute four query points, their mean and the last objective value. Which output happens to minimize the objective over the four observed points? Does averaging here reach the optimum?

Checked inline · 12. A subgradient can point uphill · PDF code p. 77 · EPUB c12.xhtml · [C31.ofmCornerOrbit](C31.lean#L1003)

```lean
theorem ofmCornerOrbit :
    (1-4 : Int) = -3 ∧ (-3+4 : Int) = 1 ∧
    (1-3+1-3 : Int) = 4*(-1) ∧
    max (-3 : Int) 3 > max (-1 : Int) 1
```


## Lemma 13.1 · A change of price.

If the old price a is at most b and the present distance squared D is at most M, changing the price on D costs at most (b−a)M.

Checked inline · 13. Choose the step without a horizon · PDF code p. 79 · EPUB c13.xhtml · [C31.ofmPrice](C31.lean#L1029)

```lean
theorem ofmPrice (a b D M : Int) (h : a ≤ b) (k : D ≤ M) :
    b*D-a*D ≤ (b-a)*M
```


## Proposition 13.2 · Pay the square-root increment.

For b at least a the difference between twice b times the increment b−a and the energy increment b²−a² is a square.

Checked inline · 13. Choose the step without a horizon · PDF code p. 81 · EPUB c13.xhtml · [C31.ofmRootCost](C31.lean#L1052)

```lean
theorem ofmRootCost (a b : Int) :
    2*b*(b-a)-(b^2-a^2) = (b-a)^2
```


## Exercise 13.3 · A rare large update.

For one hundred rounds the gradient norms are one except for a single norm equal to fifty. Use R and s equal to one. Compare the adaptive upper bound with the bound obtained from the best constant step using only the maximum norm.

Checked inline · 13. Choose the step without a horizon · PDF code p. 81 · EPUB c13.xhtml · [C31.ofmSpike](C31.lean#L1063)

```lean
theorem ofmSpike :
    1+99+50^2 = 2600 ∧ 2600 < 51^2 ∧
    3*51-2 = 151 ∧ 151 < 2*(50*10)
```


## Exercise 13.4 · Check units at a restart.

Suppose a computation changes objective units by multiplying every gradient by c positive. How should a positive reserve s be changed to keep the same updates? What if earlier measured gradients are still stored in the old units?

Checked inline · 13. Choose the step without a horizon · PDF code p. 82 · EPUB c13.xhtml · [C31.ofmEnergyUnits](C31.lean#L1078)

```lean
theorem ofmEnergyUnits (s u c : Int) :
    (c*s)^2+c^2*u = c^2*(s^2+u)
```


## Example 14.1 · A centered error meets its own history.

Let the past query be the sign observed in a previous round. With a repeated sign, the expected product of current error and query is one. With an independent new sign the expected product is zero.

Checked inline · 14. A stochastic oracle is a conditional promise · PDF code p. 85 · EPUB c14.xhtml · [C31.ofmHistory](C31.lean#L1104)

```lean
theorem ofmHistory :
    (1 : Int)+(-1) = 0 ∧ 1*1+(-1 : Int)*(-1) = 2 ∧
    1*1+1*(-1 : Int)+(-1)*1+(-1)*(-1) = 0
```


## Lemma 14.2 · A two-point noise law.

An equal mixture of g+a and g−a has second moment g²+a² and variance a².

Checked inline · 14. A stochastic oracle is a conditional promise · PDF code p. 86 · EPUB c14.xhtml · [C31.ofmVariance](C31.lean#L1121)

```lean
theorem ofmVariance (g a : Int) :
    (g+a)^2+(g-a)^2 = 2*(g^2+a^2) ∧
    ((g+a)-g)^2+((g-a)-g)^2 = 2*a^2
```


## Exercise 14.3 · A finite population correction.

Take m equal to ten and B equal to four. What fraction of the single-draw variance remains under sampling without replacement? Compare with replacement. Check the formula for B equal to m.

Checked inline · 14. A stochastic oracle is a conditional promise · PDF code p. 88 · EPUB c14.xhtml · [C31.ofmFiniteBatch](C31.lean#L1142)

```lean
theorem ofmFiniteBatch (B m : Int) :
    B*(m-1)-B*(B-1) = B*(m-B) ∧
    (6*(10-4) : Int) = 4*(10-1) ∧
    m*(m-m) = 0
```


## Exercise 14.4 · Selecting the step after seeing the error.

Suppose a query is at a stationary point and the stochastic gradient is a fair sign. Choose step one on the positive sign and step two on the negative sign. What is the expected displacement of the unprojected update?

Checked inline · 14. A stochastic oracle is a conditional promise · PDF code p. 88 · EPUB c14.xhtml · [C31.ofmAfterDraw](C31.lean#L1155)

```lean
theorem ofmAfterDraw :
    (1 : Int)+(-1) = 0 ∧ -(1*1 : Int)-2*(-1) = 1
```


## Proposition 15.1 · A probabilistic conversion.

Suppose a nonnegative returned gap has expectation at most B. For a threshold a positive the probability of reaching or exceeding a is at most B/a. In the uniform finite case with n outcomes and k large gaps the cleared bound is ka ≤ nB.

Checked inline · 15. Which stochastic iterate should we return? · PDF code p. 92 · EPUB c15.xhtml · [C31.ofmConfidence](C31.lean#L1183)

```lean
theorem ofmConfidence (k n a B total : Nat)
    (h : k*a ≤ total) (b : total ≤ n*B) :
    k*a ≤ n*B := Nat.le_trans h b
```


## Lemma 15.2 · Adjacent coefficients match.

When weights grow as the round number and the step is chosen as above, the coefficient t(t+1) paid at round t equals the initial coefficient of round t+1. The initial coefficient at one vanishes.

Checked inline · 15. Which stochastic iterate should we return? · PDF code p. 93 · EPUB c15.xhtml · [C31.ofmWeightMatch](C31.lean#L1205)

```lean
theorem ofmWeightMatch (t : Int) :
    t*(t+1) = (t+1)*((t+1)-1) ∧
    (1 : Int)*(1-1) = 0 ∧ t*(t+1)-t*(t-1) = 2*t
```


## Exercise 15.3 · Keep one accumulator.

Before appending the next point, suppose the old weighted sum in one coordinate is t(t−1)/2 times its old average. Derive the formula for the new average and check it at t equal to three.

Checked inline · 15. Which stochastic iterate should we return? · PDF code p. 95 · EPUB c15.xhtml · [C31.ofmAccumulator](C31.lean#L1224)

```lean
theorem ofmAccumulator (t x y : Int) :
    t*(t-1)*x+2*t*y = t*((t-1)*x+2*y) ∧
    (3-1 : Int) = 2
```


## Exercise 15.4 · Read an expectation honestly.

Let G equal three and μ equal two. Find the first T for which the weighted expected gap bound is at most one hundredth. Using only the nonnegative-gap probability conversion, how many rounds suffice to make the probability of gap at least one tenth at most one hundredth?

Checked inline · 15. Which stochastic iterate should we return? · PDF code p. 95 · EPUB c15.xhtml · [C31.ofmTwoTargets](C31.lean#L1236)

```lean
theorem ofmTwoTargets (T : Nat) :
    (9*100 ≤ T+1 ↔ 899 ≤ T) ∧
    (9*1000 ≤ T+1 ↔ 8999 ≤ T)
```


## Lemma 16.1 · Separate signal and noise.

Let a represent the normalized step Lη and let H be a squared gradient norm. For 0 ≤ a ≤ 1, twice the normalized decrease (2a−a²)H less a² times a noise level V is at least aH−a²V.

Checked inline · 16. Smooth stochastic descent and a noise floor · PDF code p. 98 · EPUB c16.xhtml · [C31.ofmSignal](C31.lean#L1263)

```lean
theorem ofmSignal (p q H V : Int) (h : 0 ≤ p)
    (k : p ≤ q) (g : 0 ≤ H) :
    p*q*H-p^2*V ≤ (2*p*q-p^2)*H-p^2*V
```

- Checked inside [C31.ofmSignal / a](C31.lean#L1266) · `:= Int.mul_nonneg h (show 0 ≤ q-p by omega)`
- Checked inside [C31.ofmSignal / b](C31.lean#L1268) · `:= Int.mul_le_mul_of_nonneg_right (show p*q ≤ 2*p*q-p^2 by rw [Int.mul_assoc]; omega) g`

## Exercise 16.2 · Locate the clipping threshold.

At a fixed elementary budget N = bT and variance σ²/b, show that the unconstrained step is at most 1/L exactly when 2LΔb² ≤ Nσ². Evaluate the largest admissible batch dividing N when L and Δ equal one, σ² equals two and N equals 4096.

Checked inline · 16. Smooth stochastic descent and a noise floor · PDF code p. 99 · EPUB c16.xhtml · [C31.ofmClip](C31.lean#L1284)

```lean
theorem ofmClip (b : Nat) :
    2*b*b ≤ 4096*2 ↔ b ≤ 64
```

- Checked inside [C31.ofmClip / g](C31.lean#L1290) · `: 65 ≤ b`
- Checked inside [C31.ofmClip / t](C31.lean#L1291) · `:= Nat.mul_le_mul g g`
- Checked inside [C31.ofmClip / t](C31.lean#L1295) · `:= Nat.mul_le_mul h h`

## Proposition 16.3 · A stationary second moment.

The claimed fixed value solves the affine recursion. Clearing its denominator leaves a polynomial identity valid also for a rational step p/q.

Checked inline · 16. Smooth stochastic descent and a noise floor · PDF code p. 101 · EPUB c16.xhtml · [C31.ofmNoiseFloor](C31.lean#L1309)

```lean
theorem ofmNoiseFloor (p q : Int) :
    (q^2-(q-p)^2)*p = p^2*(2*q-p)
```


## Exercise 16.4 · A point or an average of points?

Use the scalar noisy quadratic at step one. Starting with the first updated point, compute the expected squared gradient at a uniformly selected updated point and at the average of T updated points.

Checked inline · 16. Smooth stochastic descent and a noise floor · PDF code p. 101 · EPUB c16.xhtml · [C31.ofmAverageNoise](C31.lean#L1320)

```lean
theorem ofmAverageNoise :
    (1+1+1+1 : Int) = 4 ∧
    ((1+1)^2+(1-1)^2+(-1+1)^2+(-1-1)^2 : Int) = 8
```


## Exercise 17.1 · A small value by a bad choice of units.

For the opening example take x equal to one. Determine Gη(1) for every positive η. Can the mapping be made arbitrarily small at this fixed nonoptimal point?

Checked inline · 17. Measure the step that remains feasible · PDF code p. 104 · EPUB c17.xhtml · [C31.ofmRayStep](C31.lean#L1347)

```lean
theorem ofmRayStep (p q : Int) (a : 0 < p) (b : 0 < q) :
    q-max 0 (q-3*p) = min q (3*p) ∧
    0 < q-max 0 (q-3*p)
```


## Proposition 17.2 · Keep the projection sign.

At step 1/L suppose the model yields 2L times the objective decrease at least 2C−H, with C the inner product between gradient and mapping and H the squared mapping norm. The normal inequality C ≥ H then implies a decrease of at least H/(2L).

Checked inline · 17. Measure the step that remains feasible · PDF code p. 105 · EPUB c17.xhtml · [C31.ofmProjected](C31.lean#L1370)

```lean
theorem ofmProjected (D C H L : Int)
    (h : H ≤ C) (a : 2*C-H ≤ 2*L*D) : H ≤ 2*L*D
```


## Lemma 17.3 · Three-point calculation.

For real coordinates x,y,z the two-distance difference minus the squared step equals twice the product of x−y and y−z.

Checked inline · 17. Measure the step that remains feasible · PDF code p. 106 · EPUB c17.xhtml · [C31.ofmThreePoint](C31.lean#L1392)

```lean
theorem ofmThreePoint (x y z : Int) :
    (x-z)^2-(y-z)^2-(x-y)^2 = 2*(x-y)*(y-z)
```


## Exercise 17.4 · Complete the square before projecting.

Verify the equivalence of the two minimizations above and specify the constant removed. For the scalar ray problem at x equal to one and η equal to one half, find the projection and the mapping.

Checked inline · 17. Measure the step that remains feasible · PDF code p. 107 · EPUB c17.xhtml · [C31.ofmProjectModel](C31.lean#L1410)

```lean
theorem ofmProjectModel (u x t g : Int) :
    (u-(x-t*g))^2 = (u-x)^2+2*t*g*(u-x)+t^2*g^2 ∧
    max (0 : Int) (2-3) = 0 ∧ (2 : Int)*(1-0) = 2
```


## Lemma 18.1 · The three distances.

In one coordinate the difference of the three squares above is twice the product of x−p and p−z.

Checked inline · 18. A gradient step with a nonsmooth destination · PDF code p. 110 · EPUB c18.xhtml · [C31.spmDistances](C31.lean#L1441)

```lean
theorem spmDistances (x p z : Int) :
    (x-z)*(x-z)-(p-z)*(p-z)-(x-p)*(x-p) =
      2*((x-p)*(p-z))
```


## Proposition 18.2 · Exact identification in one step.

For nonnegative threshold t, the soft threshold vanishes exactly on the closed interval from −t to t. At other inputs the output has the same sign as the input.

Checked inline · 18. A gradient step with a nonsmooth destination · PDF code p. 111 · EPUB c18.xhtml · [C31.spmSoftZone](C31.lean#L1464)

```lean
theorem spmSoftZone (t x : Int) (h : 0 ≤ t) :
    (spmSoft t x = 0 ↔ -t ≤ x ∧ x ≤ t) ∧
    (0 < spmSoft t x ↔ t < x) ∧
    (spmSoft t x < 0 ↔ x < -t)
```


## Exercise 18.3 · Composition in a special case.

Show that applying two soft thresholds of nonnegative sizes equals one threshold at their sum. Does the same additive parameter law hold for the proximal map of a quadratic?

Checked inline · 18. A gradient step with a nonsmooth destination · PDF code p. 112 · EPUB c18.xhtml · [C31.spmSoftAdd](C31.lean#L1478)

```lean
theorem spmSoftAdd (a b x : Int) (p : 0 ≤ a) (q : 0 ≤ b) :
    spmSoft b (spmSoft a x) = spmSoft (a+b) x
```


## Exercise 18.4 · A certificate at the kink.

At input seven with threshold ten, verify the optimality inequality against any integer candidate z after multiplying the objective by twice the step. Identify the source of uniqueness.

Checked inline · 18. A gradient step with a nonsmooth destination · PDF code p. 112 · EPUB c18.xhtml · [C31.spmKink](C31.lean#L1490)

```lean
theorem spmKink (z : Int) :
    z*z ≤ (z-7)*(z-7)+20*max z (-z)-49
```


## Lemma 19.1 · A squared test of firmness.

With a the input difference and b the output difference, the scalar firm inequality ab ≥ b² is equivalent to the sum-of-squares estimate b²+(a−b)² ≤ a².

Checked inline · 19. A differentiable price for moving · PDF code p. 114 · EPUB c19.xhtml · [C31.spmFirm](C31.lean#L1517)

```lean
theorem spmFirm (a b : Int) :
    b*b ≤ a*b ↔ b*b + (a-b)*(a-b) ≤ a*a
```


## Proposition 19.2 · The residual square.

Write a=x−p and b=u−p. After scaling by twice the step, the lower model at u has the form 2ab+(b−a−h)². Its excess above a²+2ah is (b−h)².

Checked inline · 19. A differentiable price for moving · PDF code p. 115 · EPUB c19.xhtml · [C31.spmEnvelope](C31.lean#L1537)

```lean
theorem spmEnvelope (a b h : Int) :
    2*(a*b)+(b-a-h)*(b-a-h) =
    a*a+2*(a*h)+(b-h)*(b-h)
```


## Exercise 19.3 · An exact tradeoff.

For a convex G-Lipschitz function the preceding argument gives a maximum smoothing bias ηG²/2. Prove the scalar inequality by completing the square and exhibit a function attaining the bound.

Checked inline · 19. A differentiable price for moving · PDF code p. 117 · EPUB c19.xhtml · [C31.spmBias](C31.lean#L1554)

```lean
theorem spmBias (d t : Int) :
    0 ≤ d*d - 2*(t*d) + t*t
```

- Checked inside [C31.spmBias / h](C31.lean#L1556) · `: 0 ≤ (d-t)*(d-t)`

## Exercise 19.4 · A step on the envelope.

Show that gradient descent of step η on Eηg gives the proximal iteration on g. Determine the fixed points using the optimality condition. What happens if g has no minimizer?

Checked inline · 19. A differentiable price for moving · PDF code p. 117 · EPUB c19.xhtml · [C31.spmEnvelopeStep](C31.lean#L1572)

```lean
theorem spmEnvelopeStep (x p t v : Int) (h : t*v = x-p) :
    x-t*v = p ∧ (p=x ↔ t*v=0)
```


## Lemma 20.1 · Cancel the linearization.

Work in common scaled units. Suppose the smooth difference is bounded by A+B, the nonsmooth difference by D−A−R and D is a potential drop. Show that B ≤ R suffices to bound the composite difference by D, whatever the sign of A.

Checked inline · 20. Forward on the smooth term and backward on the rest · PDF code p. 120 · EPUB c20.xhtml · [C31.spmCancel](C31.lean#L1598)

```lean
theorem spmCancel (f g A B D R : Int)
    (p : f ≤ A+B) (q : g ≤ D-A-R) (h : B ≤ R) :
    f+g+(R-B) ≤ D ∧ f+g ≤ D
```


## Theorem 20.2 · Telescoping a fixed target gap.

Suppose every step pays at least w times a target gap G from a nonnegative potential. After N steps, NwG plus the final potential is at most the initial one.

Checked inline · 20. Forward on the smooth term and backward on the rest · PDF code p. 121 · EPUB c20.xhtml · [C31.spmLast](C31.lean#L1617)

```lean
theorem spmLast (D : Nat → Nat) (w G N : Nat)
    (h : ∀ k, k < N → w*G+D (k+1) ≤ D k) :
    N*(w*G)+D N ≤ D 0
```

- Checked inside [C31.spmLast / d](C31.lean#L1623) · `:= ih (fun k hk => h k (by omega))`
- Checked inside [C31.spmLast / e](C31.lean#L1624) · `:= h n (by omega)`

## Exercise 20.3 · A coordinate appearing at the boundary.

With η equal to one quarter, λ equal to two and current coordinate zero, determine exactly when a gradient entry g creates a nonzero coordinate. What happens at g equal to minus two?

Checked inline · 20. Forward on the smooth term and backward on the rest · PDF code p. 122 · EPUB c20.xhtml · [C31.spmActive](C31.lean#L1638)

```lean
theorem spmActive (g : Int) :
    (spmSoft 2 (-g) ≠ 0 ↔ g < -2 ∨ 2 < g) ∧
    spmSoft 2 2 = 0
```


## Exercise 20.4 · Which step test failed?

For the scalar smooth quadratic f(x)=Lx²/2 with g zero, use ηL=3/2. Does the function decrease away from the minimizer? Can we still discard the displacement term in the general comparison proof just because the function decreases?

Checked inline · 20. Forward on the smooth term and backward on the rest · PDF code p. 123 · EPUB c20.xhtml · [C31.spmStepSigns](C31.lean#L1651)

```lean
theorem spmStepSigns (x y : Int) (h : 2*y = -x) :
    4*(y*y) = x*x ∧ (2-3 : Int) < 0 ∧ (4-3 : Int) > 0
```

- Checked inside [C31.spmStepSigns / e](C31.lean#L1653) · `:= congrArg (fun u : Int => u*u) h`

## Proposition 21.1 · Transfer to a nearby point.

Suppose a measured mapping norm is at most M and ηL is at most one. If a candidate subgradient norm is at most twice M and the distance bound is R, then a gap estimated by their product is at most 2RM.

Checked inline · 21. What vanishes at a constrained solution? · PDF code p. 126 · EPUB c21.xhtml · [C31.spmNearby](C31.lean#L1679)

```lean
theorem spmNearby (gap r v R M : Nat)
    (h : gap ≤ r*v) (d : r ≤ R) (e : v ≤ 2*M) :
    gap ≤ 2*R*M
```


## Exercise 21.2 · Clip the displacement.

On the half-line show that travel is the smaller of x and the step t. Compare the mapping at x=10 for step one and step one thousand.

Checked inline · 21. What vanishes at a constrained solution? · PDF code p. 127 · EPUB c21.xhtml · [C31.spmClip](C31.lean#L1701)

```lean
theorem spmClip (x t : Int) :
    spmTravel x t = min x t ∧
    spmTravel 10 1 = 1 ∧ spmTravel 10 1000 = 10
```


## Lemma 21.3 · A finite search for a small residual.

Suppose a nonempty list of squared readings on an integer grid has sum at most its length times T. At least one reading is at most T.

Checked inline · 21. What vanishes at a constrained solution? · PDF code p. 129 · EPUB c21.xhtml · [C31.spmSmall](C31.lean#L1721)

```lean
theorem spmSmall (a T : Nat) (xs : List Nat)
    (h : a+xs.sum ≤ (xs.length+1)*T) :
    ∃ b ∈ a :: xs, b ≤ T
```

- Checked inside [C31.spmSmall / q](C31.lean#L1730) · `: x+xs.sum ≤ (xs.length+1)*T`

## Exercise 21.4 · A stationary maximum.

On the interval from minus one to one take f(x)=−x². Start exactly at zero. Compute the projected iterates for any positive step and bound the actual gap from below.

Checked inline · 21. What vanishes at a constrained solution? · PDF code p. 129 · EPUB c21.xhtml · [C31.spmMaximum](C31.lean#L1743)

```lean
theorem spmMaximum (t : Int) :
    min 1 (max (-1) (0-t*0)) = 0 ∧
    (-(0*0) : Int) - (-(1*1)) = 1
```


## Lemma 22.1 · The model minimizer.

For any scalar trial h and positive L, twice L times the predicted objective change plus g² equals (g+Lh)².

Checked inline · 22. Paying for one coordinate at a time · PDF code p. 132 · EPUB c22.xhtml · [C31.spmModel](C31.lean#L1771)

```lean
theorem spmModel (L g h : Int) :
    L*(2*g*h+L*h*h)+g*g = (g+L*h)*(g+L*h)
```


## Proposition 22.2 · Clear the contraction.

Let D be the gap before a step and H its conditional expected value after the step, both expressed on a common grid. If the squared gradient G lies between 2μD and 2dM(D−H), then dMH ≤ (dM−μ)D.

Checked inline · 22. Paying for one coordinate at a time · PDF code p. 133 · EPUB c22.xhtml · [C31.spmCoord](C31.lean#L1791)

```lean
theorem spmCoord (G D H m u : Int)
    (a : 2*u*D ≤ G) (b : G ≤ 2*m*(D-H)) :
    m*H ≤ (m-u)*D
```


## Exercise 22.3 · A sharp isotropic example.

Take the quadratic with all diagonal entries one and no off-diagonal entries. Set every initial coordinate to one. For uniform independent coordinate choices, compute the expected gap after N steps and compare it with the contraction bound.

Checked inline · 22. Paying for one coordinate at a time · PDF code p. 134 · EPUB c22.xhtml · [C31.spmMiss](C31.lean#L1806)

```lean
theorem spmMiss (d N : Nat) (h : 1 ≤ d) :
    (d-1)^(N+1)+(d-1)^N = (d-1)^N*d
```


## Exercise 22.4 · A parallel step.

In the three-variable sum example start from (1,0,0). Compare the independent proposals based on the old vector with a sequence of three exact coordinate updates.

Checked inline · 22. Paying for one coordinate at a time · PDF code p. 135 · EPUB c22.xhtml · [C31.spmParallel](C31.lean#L1821)

```lean
theorem spmParallel (a b c : Int) :
    let s := a+b+c
    (a-s)+(b-s)+(c-s) = -2*s ∧
    (a-s)+b+c = 0
```


## Exercise 23.1 · Two curvatures.

Take coordinate constants one and nine. Compare the minimax value under curvature sampling with uniform sampling. For the diagonal quadratic with these entries, give an initial point for which uniform sampling has a larger first expected decrease.

Checked inline · 23. Probabilities and separable penalties · PDF code p. 137 · EPUB c23.xhtml · [C31.spmUnequal](C31.lean#L1843)

```lean
theorem spmUnequal :
    1*9 = 9*1 ∧ 10 < 18 ∧ 1*2 < 1*10
```


## Lemma 23.2 · Charge the smallest probability.

If nonnegative model decreases a and b are weighted by integer masses m and n each at least t, then the weighted decrease is at least t times their sum.

Checked inline · 23. Probabilities and separable penalties · PDF code p. 139 · EPUB c23.xhtml · [C31.spmLaw](C31.lean#L1867)

```lean
theorem spmLaw (a b m n t : Nat) (p : t ≤ m) (q : t ≤ n) :
    t*(a+b) ≤ m*a+n*b
```


## Proposition 23.3 · A composite payment.

With θ equal to 1/κ, the cleared joint-model estimate 2κ²Δ ≥ 2κD−W and W ≤ κD imply 2κΔ ≥ D when κ is positive.

Checked inline · 23. Probabilities and separable penalties · PDF code p. 141 · EPUB c23.xhtml · [C31.spmComposite](C31.lean#L1883)

```lean
theorem spmComposite (k D W a : Nat) (p : 0 < k)
    (h : 2*k*D ≤ 2*k*k*a+W) (b : W ≤ k*D) :
    D ≤ 2*k*a
```


## Exercise 23.4 · A missing coordinate.

For F(x,y) equal to the sum of the two squared coordinates, let the sampling law choose only the first coordinate. Start at (3,4). Find the gap after any positive number of exact coordinate minimizations. Identify exactly where the probabilistic proof loses force.

Checked inline · 23. Probabilities and separable penalties · PDF code p. 141 · EPUB c23.xhtml · [C31.spmUnseen](C31.lean#L1904)

```lean
theorem spmUnseen :
    spmFirstOnly (3,4) = (0,4) ∧
    spmFirstOnly (0,4) = (0,4) ∧ (4 : Int)*4 = 16
```


## Lemma 24.1 · Ignore an affine tilt.

On a scalar quadratic with linear and constant terms, twice the tangent deficit reduces to a coefficient times the squared increment. In particular the two affine terms disappear.

Checked inline · 24. Replace the squared distance · PDF code p. 143 · EPUB c24.xhtml · [C31.spmAffine](C31.lean#L1935)

```lean
theorem spmAffine (a b x z : Int) :
    spmTilt a b z - spmTilt a b x - (2*x+a)*(z-x) =
      (z-x)*(z-x)
```


## Proposition 24.2 · A formal three-point identity.

Treat the three function values and the two derivatives as independent symbols. The stated equality holds even before imposing convexity or any relation between the symbols.

Checked inline · 24. Replace the squared distance · PDF code p. 145 · EPUB c24.xhtml · [C31.spmThree](C31.lean#L1962)

```lean
theorem spmThree (a b c g q x p z : Int) :
    spmDiv c a g x z - spmDiv c b q p z -
      spmDiv b a g x p = (q-g)*(z-p)
```


## Exercise 24.3 · A unit test for argument order.

On the positive line with h(x)=−log x compute D(2,1) and D(1,2). Determine which is larger using the integral of 1/t on the interval from one to two.

Checked inline · 24. Replace the squared distance · PDF code p. 145 · EPUB c24.xhtml · [C31.spmOrder](C31.lean#L1975)

```lean
theorem spmOrder (u d : Int) (h : 4*u < 3*d) :
    2*u-d < 2*d-2*u
```


## Exercise 24.4 · The price of a linear gain.

For nonnegative readings u and v, show that twice their product minus v² is bounded by u². Identify the maximizing v for fixed u. Interpret u as the step times the dual norm.

Checked inline · 24. Replace the squared distance · PDF code p. 146 · EPUB c24.xhtml · [C31.spmPay](C31.lean#L1989)

```lean
theorem spmPay (u v : Int) :
    u*u-(2*(u*v)-v*v) = (v-u)*(v-u)
```


## Lemma 25.1 · A debit and a refund.

In scaled units let A bound the comparison at p, B the cost of shifting the comparison to x, and M the displacement charge. Show how the two occurrences of M cancel.

Checked inline · 25. Mirror descent as a comparison argument · PDF code p. 149 · EPUB c25.xhtml · [C31.spmRefund](C31.lean#L2025)

```lean
theorem spmRefund (A B M D E Q : Int)
    (a : A ≤ D-E-M) (b : B ≤ M+Q) :
    A+B ≤ D-E+Q
```


## Proposition 25.2 · Weighted telescope.

Let a sequence of payments pₜ satisfy pₜ+D at the next time at most D at the current time plus qₜ. Then the sum of all payments plus the final divergence is bounded by the initial divergence plus the sum of all charges.

Checked inline · 25. Mirror descent as a comparison argument · PDF code p. 151 · EPUB c25.xhtml · [C31.spmTelescope](C31.lean#L2052)

```lean
theorem spmTelescope (p D q : Nat → Int)
    (h : ∀ i, p i+D (i+1) ≤ D i+q i) (N : Nat) :
    spmSum p N + D N ≤ D 0 + spmSum q N
```

- Checked inside [C31.spmTelescope / e](C31.lean#L2059) · `:= h n`

## Exercise 25.3 · Tune a fixed horizon.

Suppose D(z,x₀) ≤ R²/2 and every dual norm is at most G, with R,G positive. Choose a constant step depending on N to make the two numerator terms equal. Find the resulting bound.

Checked inline · 25. Mirror descent as a comparison argument · PDF code p. 152 · EPUB c25.xhtml · [C31.spmBalance](C31.lean#L2069)

```lean
theorem spmBalance (R m y : Nat) (p : m*y = R) :
    m*m*(y*y) = R*R
```


## Exercise 25.4 · An average with the wrong weights.

Exhibit two nonnegative gaps with step weights nine and one for which the weighted average is at most one but the ordinary average is at least five. What guarantee on the last gap can be read from this example alone?

Checked inline · 25. Mirror descent as a comparison argument · PDF code p. 152 · EPUB c25.xhtml · [C31.spmWrongWeights](C31.lean#L2081)

```lean
theorem spmWrongWeights (m : Nat) :
    (m+1)*0 + 1*(m+2) = (m+1)+1 ∧
    2*m ≤ 2*(0+(m+2))
```


## Lemma 26.1 · A weighted square.

For two positive masses p,q and magnitudes a,b, clearing denominators in the two-coordinate Cauchy comparison gives the square (aq−bp)² as the slack.

Checked inline · 26. Entropy and the price of many choices · PDF code p. 155 · EPUB c26.xhtml · [C31.spmEntropy](C31.lean#L2102)

```lean
theorem spmEntropy (a b p q : Int) :
    (a*a*q+b*b*p)*(p+q)-(a+b)*(a+b)*(p*q) =
    (a*q-b*p)*(a*q-b*p)
```


## Exercise 26.2 · Common rescaling.

Suppose two unnormalized weights a,b are multiplied by the same positive number c. Verify that normalizing the first weight yields the same fraction and explain what fails if c vanishes.

Checked inline · 26. Entropy and the price of many choices · PDF code p. 156 · EPUB c26.xhtml · [C31.spmNormalize](C31.lean#L2128)

```lean
theorem spmNormalize (a b c : Nat) :
    (c*a)*(a+b) = a*(c*a+c*b)
```


## Proposition 26.3 · A finite regret budget.

Suppose a common scale represents the logarithmic initialization and the total movement charge by integers A and B. If the doubled weighted regret is at most 2A+B and B ≤ 2A then the weighted regret is at most 2A.

Checked inline · 26. Entropy and the price of many choices · PDF code p. 158 · EPUB c26.xhtml · [C31.spmRegret](C31.lean#L2143)

```lean
theorem spmRegret (A B R : Int) (u : 2*R ≤ 2*A+B)
    (h : B ≤ 2*A) : R ≤ 2*A
```


## Exercise 26.4 · A comparator on the boundary.

Take two alternatives with initial weights one half each. Choose η=log 2 and repeat the loss vector (0,1) for k rounds. Find the ratio of the two unnormalized weights and the probability of the second alternative. Is the best fixed comparator ever reached in finite time?

Checked inline · 26. Entropy and the price of many choices · PDF code p. 158 · EPUB c26.xhtml · [C31.spmOdds](C31.lean#L2154)

```lean
theorem spmOdds (k : Nat) :
    2^(k+1)+1 = 2*(2^k+1)-1 ∧ 1 < 2^k+1
```

- Checked inside [C31.spmOdds / e](C31.lean#L2156) · `: 0 < 2^k`

## Lemma 27.1 · Weighted Hessian bands.

If two counts lie between μ and L, any nonnegative weighted sum of those counts lies between the same two constants times the sum of the weights.

Checked inline · 27. Smoothness measured by another function · PDF code p. 161 · EPUB c27.xhtml · [C31.spmRelativeBand](C31.lean#L2180)

```lean
theorem spmRelativeBand (u L a b p q : Nat)
    (ha : u ≤ a) (hb : u ≤ b) (e : a ≤ L) (g : b ≤ L) :
    u*(p+q) ≤ a*p+b*q ∧ a*p+b*q ≤ L*(p+q)
```


## Proposition 27.2 · Geometric decay in the correct order.

Let D be the divergence with the minimizer in its first argument. If every transition obeys LD at the next step at most (L−μ)D at the current step, derive the corresponding N-step power comparison.

Checked inline · 27. Smoothness measured by another function · PDF code p. 162 · EPUB c27.xhtml · [C31.spmRelativeRate](C31.lean#L2203)

```lean
theorem spmRelativeRate (D : Nat → Nat) (L m N : Nat)
    (h : ∀ i, L*D (i+1) ≤ m*D i) :
    L^N*D N ≤ m^N*D 0
```


## Exercise 27.3 · One step or many.

Take b=L. Find the next iterate from any positive x. For b less than L show that the new iterate lies between x and b.

Checked inline · 27. Smoothness measured by another function · PDF code p. 164 · EPUB c27.xhtml · [C31.spmCount](C31.lean#L2230)

```lean
theorem spmCount (L x b : Int) :
    L*x-b*(x+L-b) = (L-b)*(x-b) ∧
    L*x-x*(x+L-b) = x*(b-x)
```


## Exercise 27.4 · A count of zero.

If b is zero, the scalar objective on the positive line is x. Derive the reciprocal trajectory for any positive L. Why is a convergence claim using a finite initial divergence to a minimizer unavailable?

Checked inline · 27. Smoothness measured by another function · PDF code p. 164 · EPUB c27.xhtml · [C31.spmUnitGrowth](C31.lean#L2244)

```lean
theorem spmUnitGrowth (x : Nat → Int)
    (h : ∀ i, x (i+1) = x i+1) (N : Nat) :
    x N = x 0+N
```


## Lemma 28.1 · Two different meanings of uniqueness.

Strong monotonicity rules out two distinct zeros. Ordinary monotonicity alone does not. In a squared-distance comparison, show that positive strength forces a zero distance when the paired outputs both vanish.

Checked inline · 28. An operator with no objective function · PDF code p. 167 · EPUB c28.xhtml · [C31.spmUnique](C31.lean#L2273)

```lean
theorem spmUnique (m D : Nat) (p : 0 < m) (h : m*D ≤ 0) :
    D = 0
```

- Checked inside [C31.spmUnique / e](C31.lean#L2275) · `: m*D = 0`

## Proposition 28.2 · A certificate of expansion.

For an integer-scaled step with numerator a and denominator d, the transformed coordinates dx+ay and dy−ax have total squared norm (d²+a²) times the original squared norm.

Checked inline · 28. An operator with no objective function · PDF code p. 169 · EPUB c28.xhtml · [C31.spmTurn](C31.lean#L2290)

```lean
theorem spmTurn (d a x y : Int) :
    (d*x+a*y)*(d*x+a*y)+(d*y-a*x)*(d*y-a*x) =
      (d*d+a*a)*(x*x+y*y)
```


## Exercise 28.3 · A stronger comparison.

A field is called β-cocoercive if the monotone pairing is at least β times the squared norm of the output difference. For β positive show that a forward step of size at most 2β is nonexpansive. Explain why J fails the hypothesis.

Checked inline · 28. An operator with no objective function · PDF code p. 170 · EPUB c28.xhtml · [C31.spmCoco](C31.lean#L2309)

```lean
theorem spmCoco (u b D P : Nat)
    (h : b*D ≤ P) (e : u ≤ 2*b) :
    u*u*D ≤ 2*u*P
```


## Exercise 28.4 · Repair a rotation with damping.

Add the identity to J. Find the factor by which the squared norm changes in a forward step and minimize it over positive steps.

Checked inline · 28. An operator with no objective function · PDF code p. 170 · EPUB c28.xhtml · [C31.spmDamping](C31.lean#L2325)

```lean
theorem spmDamping (a d : Int) :
    2*((d-a)*(d-a)+a*a)-d*d = (2*a-d)*(2*a-d)
```


## Lemma 29.1 · Agreement at a common input.

If two candidate destinations have the same input, then their difference d and the difference e of the scaled operator outputs sum to zero. Prove that de ≥ 0 forces d=e=0 in one dimension.

Checked inline · 29. Resolvents and implicit iterations · PDF code p. 172 · EPUB c29.xhtml · [C31.spmCommon](C31.lean#L2356)

```lean
theorem spmCommon (d e : Int) (a : d+e = 0) (h : 0 ≤ d*e) :
    d=0 ∧ e=0
```

- Checked inside [C31.spmCommon / j](C31.lean#L2358) · `: e = -d`
- Checked inside [C31.spmCommon / g](C31.lean#L2363) · `: 0 < d*d`

## Proposition 29.2 · A last-step bound.

Since the resolvent is nonexpansive, successive step lengths are nonincreasing. If N steps have total squared length at most D, then the last squared length times N is at most D.

Checked inline · 29. Resolvents and implicit iterations · PDF code p. 174 · EPUB c29.xhtml · [C31.spmResidual](C31.lean#L2386)

```lean
theorem spmResidual (F : Nat → Nat) (N a : Nat)
    (h : ∀ i, i < N → a+F (i+1) ≤ F i) :
    N*a ≤ F 0
```

- Checked inside [C31.spmResidual / b](C31.lean#L2389) · `:= spmLast F 1 a N (by simpa using h)`

## Exercise 29.3 · Return to the rotation.

At unit step solve the implicit equation for the field (−y,x). Compare the squared lengths of the input and output with the corresponding explicit step.

Checked inline · 29. Resolvents and implicit iterations · PDF code p. 175 · EPUB c29.xhtml · [C31.spmImplicit](C31.lean#L2400)

```lean
theorem spmImplicit (u v : Int) :
    (u+v)-(v-u) = 2*u ∧ (v-u)+(u+v) = 2*v ∧
    (u+v)*(u+v)+(v-u)*(v-u) = 2*(u*u+v*v)
```


## Exercise 29.4 · A different cost model.

Suppose the scaled strong monotonicity factors are two and four, so the respective norm contraction bounds are one half and one quarter per outer step. Their costs are three and eight units. Compare the cost certified for a factor of 256 reduction.

Checked inline · 29. Resolvents and implicit iterations · PDF code p. 175 · EPUB c29.xhtml · [C31.spmImplicitBudget](C31.lean#L2413)

```lean
theorem spmImplicitBudget :
    2^8 = 256 ∧ 4^4 = 256 ∧ 8*3 < 4*8
```


## Lemma 30.1 · The reflected test.

For scalar displacement differences b and d, firm nonexpansiveness is equivalent to (2b−d)² ≤ d².

Checked inline · 30. Two reflections and a hidden solution · PDF code p. 178 · EPUB c30.xhtml · [C31.spmReflect](C31.lean#L2435)

```lean
theorem spmReflect (b d : Int) :
    b*b ≤ b*d ↔ (2*b-d)*(2*b-d) ≤ d*d
```


## Proposition 30.2 · Quantify the mismatch.

Before a fixed point is reached, the sum of the two scaled graph values is x−y and the auxiliary displacement is y−x. At a fixed point the graph values cancel.

Checked inline · 30. Two reflections and a hidden solution · PDF code p. 179 · EPUB c30.xhtml · [C31.spmShadow](C31.lean#L2459)

```lean
theorem spmShadow (z x y p : Int) (h : p = z+y-x) :
    (z-x)+(2*x-z-y) = z-p ∧ (p=z ↔ x=y)
```


## Exercise 30.3 · A nontrivial shadow.

In one dimension take A(x)=x−2 and B(x)=x with unit step. Find the solution, the two resolvents and the fixed point. What would uncorrected successive resolvents produce at stationarity?

Checked inline · 30. Two reflections and a hidden solution · PDF code p. 180 · EPUB c30.xhtml · [C31.spmAffineShadow](C31.lean#L2470)

```lean
theorem spmAffineShadow (x y z : Int)
    (a : 2*x = z+2) (b : 2*y = 2*x-z) (c : x=y) :
    x=1 ∧ z=0 ∧ 4*2=2+2*3
```


## Exercise 30.4 · Vary the relaxation.

For perpendicular lines replace the half average by a fraction θ of the reflected product and 1−θ of the identity. Find the interval giving strict contraction and the parameter giving one-step convergence.

Checked inline · 30. Two reflections and a hidden solution · PDF code p. 181 · EPUB c30.xhtml · [C31.spmRelax](C31.lean#L2485)

```lean
theorem spmRelax (p q : Int) :
    (-q < q-2*p ∧ q-2*p < q ↔ 0 < p ∧ p < q) ∧
    (q-2*p = 0 ↔ 2*p = q)
```


## Lemma 31.1 · Two residuals from a single sweep.

The primal discrepancy x−z′ equals the change of the scaled multiplier. The sum of the selected subgradients is −ρ times the change of z.

Checked inline · 31. Two copies and a multiplier · PDF code p. 183 · EPUB c31.xhtml · [C31.spmADMM](C31.lean#L2510)

```lean
theorem spmADMM (x z w u v r : Int) (h : v = u+x-w) :
    x-w = v-u ∧ -(r*(x-z+u))+r*v = -(r*(w-z))
```


## Proposition 31.2 · The energy debit.

In coordinates relative to the solution, if the sum of the two new-point pairings is nonpositive, the old squared energy pays for the new squared energy and both squared increments.

Checked inline · 31. Two copies and a multiplier · PDF code p. 185 · EPUB c31.xhtml · [C31.spmEnergy](C31.lean#L2534)

```lean
theorem spmEnergy (u v a b : Int) (h : a*u+b*v ≤ 0) :
    u*u+v*v+a*a+b*b ≤ (u-a)*(u-a)+(v-b)*(v-b)
```


## Exercise 31.3 · The first sweep matters.

Let g be identically zero and start with z equal to zero and u equal to one. Take f also zero except for the constraint x=2 imposed by an indicator. At ρ equal to one, compute a and b in the first sweep. Is their pairing nonnegative?

Checked inline · 31. Two copies and a multiplier · PDF code p. 185 · EPUB c31.xhtml · [C31.spmFirstSweep](C31.lean#L2547)

```lean
theorem spmFirstSweep :
    (1+2-3 : Int) = 0 ∧ ((0-1 : Int)*(3-0)) = -3
```


## Exercise 31.4 · What the sum proves.

Suppose after initialization the squared energy is at most 50. Over the next 200 sweeps show that both unscaled increments have norm at most one half on at least one common sweep. Does this tell us they are small on every sweep?

Checked inline · 31. Two copies and a multiplier · PDF code p. 186 · EPUB c31.xhtml · [C31.spmJoint](C31.lean#L2558)

```lean
theorem spmJoint (a b : Nat) (h : 200*(a+b) ≤ 4*50) :
    a ≤ 1 ∧ b ≤ 1
```


## Exercise 32.1 · A best response on a square.

At x=−2 and y=3, compute the gap on the interval of radius four. Identify an attaining pair and prove that no feasible pair does better.

Checked inline · 32. A gap with two opponents · PDF code p. 188 · EPUB c32.xhtml · [C31.spmCorner](C31.lean#L2591)

```lean
theorem spmCorner (u v : Int) (a : -4 ≤ u) (b : -4 ≤ v) :
    spmGap (-2) 3 u v ≤ 20 ∧ spmGap (-2) 3 (-4) (-4) = 20
```


## Lemma 32.2 · Off-diagonal cancellation.

Suppose the two payoff differences are bounded by the corresponding operator pairings. Their sum gives a nonnegative total pairing even when each comparison can have either sign.

Checked inline · 32. A gap with two opponents · PDF code p. 190 · EPUB c32.xhtml · [C31.spmOpponents](C31.lean#L2610)

```lean
theorem spmOpponents (a b P Q : Int)
    (h : a-b ≤ P) (e : b-a ≤ Q) : 0 ≤ P+Q
```


## Proposition 32.3 · Two fixed tests versus switching.

Choose one of two opponents and keep it fixed over two rounds. Suppose each fixed cumulative advantage is at most B. Show that the best fixed total is at most B while a switching opponent can have total 2B for positive B.

Checked inline · 32. A gap with two opponents · PDF code p. 191 · EPUB c32.xhtml · [C31.spmSwitch](C31.lean#L2628)

```lean
theorem spmSwitch (a b c d B : Int)
    (p : a+c ≤ B) (q : b+d ≤ B) (h : 0 < B) :
    max (a+c) (b+d) ≤ B ∧ max B 0 + max 0 B = 2*B
```


## Exercise 32.4 · A cycle with perfect average.

In the bilinear game take four successive points (1,0), (0,1), (−1,0) and (0,−1). Evaluate the full-square gap of radius one at each point and at their average. What conclusion about a last point can a guarantee on the average supply here?

Checked inline · 32. A gap with two opponents · PDF code p. 191 · EPUB c32.xhtml · [C31.spmCycle](C31.lean#L2640)

```lean
theorem spmCycle (r : Int) (h : 0 < r) :
    r+0+(-r)+0 = 0 ∧ 0+r+0+(-r) = 0 ∧
    max r (-r) + max (-r) r = 2*r
```


## Lemma 33.1 · A canceled cross term.

For displacements a=x−p and b=p−q the combination −‖a+b‖²+2⟨a,b⟩ equals −‖a‖²−‖b‖². If a field error term is at most the sum of these squares, no positive error remains.

Checked inline · 33. Two evaluations and a stable rotation · PDF code p. 194 · EPUB c33.xhtml · [C31.spmExtra](C31.lean#L2671)

```lean
theorem spmExtra (a b e : Int) (h : e ≤ a*a+b*b) :
    -((a+b)*(a+b))+2*(a*b)+e ≤ 0
```


## Exercise 33.2 · Budget the calls.

Suppose the squared test radius is at most 12 and L=5. Use the boundary step 1/L. Find the smallest number of complete iterations certified for gap at most one thousandth. Express the cost in field evaluations assuming neither call can be reused.

Checked inline · 33. Two evaluations and a stable rotation · PDF code p. 195 · EPUB c33.xhtml · [C31.spmCallCount](C31.lean#L2688)

```lean
theorem spmCallCount (N : Nat) :
    (12*5*1000 ≤ 2*N ↔ 30000 ≤ N) ∧ 2*30000 = 60000
```


## Proposition 33.3 · The best scalar rotation step.

Over real step sizes the squared multiplier 1−η²+η⁴ is at least three quarters. Equality for a positive step occurs at η² equal to one half.

Checked inline · 33. Two evaluations and a stable rotation · PDF code p. 197 · EPUB c33.xhtml · [C31.spmBestTurn](C31.lean#L2702)

```lean
theorem spmBestTurn (h d : Int) :
    4*(d*d-h*d+h*h)-3*(d*d) = (2*h-d)*(2*h-d)
```


## Exercise 33.4 · Two steps with the wrong anchor.

What happens if the second move starts at p instead of x in this unconstrained rotation? Give the squared multiplier and compare at η=1.

Checked inline · 33. Two evaluations and a stable rotation · PDF code p. 197 · EPUB c33.xhtml · [C31.spmBadAnchor](C31.lean#L2717)

```lean
theorem spmBadAnchor (a b : Int) :
    (a-b)-(b+a) = -2*b ∧ (b+a)+(a-b) = 2*a ∧
    (1+1 : Int)*(1+1) = 4
```


## Lemma 34.1 · The missing transpose partner.

In the dual condition the extrapolation leaves exactly the negative coupling applied to the primal displacement. In one dimension with coupling coefficient k, the same identity holds on every integer grid.

Checked inline · 34. A coupled primal and dual step · PDF code p. 200 · EPUB c34.xhtml · [C31.spmPairBlocks](C31.lean#L2748)

```lean
theorem spmPairBlocks (k x p y q : Int) :
    k*(2*p-x)-k*p = -(k*(x-p)) ∧
    -(k*y)+k*q = -(k*(y-q))
```


## Exercise 34.2 · An exact scalar test.

For η=σ=1 and k=3/5 clear the factor five in the metric. Show that its lower and upper comparisons with the ordinary squared norm have constants two and eight in these units. Find directions attaining both limits.

Checked inline · 34. A coupled primal and dual step · PDF code p. 202 · EPUB c34.xhtml · [C31.spmMetricRange](C31.lean#L2773)

```lean
theorem spmMetricRange (a b : Int) :
    spmMetric a b - 2*(a*a+b*b) = 3*((a-b)*(a-b)) ∧
    8*(a*a+b*b) - spmMetric a b = 3*((a+b)*(a+b))
```


## Proposition 34.3 · The comparison uses both blocks.

In the bilinear part of the support inequalities, the two contributions on the new pair cancel exactly. The remaining terms are the payoff at the new primal and test dual minus that at the test primal and new dual.

Checked inline · 34. A coupled primal and dual step · PDF code p. 203 · EPUB c34.xhtml · [C31.spmBilinear](C31.lean#L2797)

```lean
theorem spmBilinear (k p q u v : Int) :
    k*(p-u)*q-k*p*(q-v) = k*p*v-k*u*q
```


## Exercise 34.4 · A cancellation at the metric boundary.

Set f and g identically zero, take K equal to one and both steps equal to one. Compute the next two states. Does failure of positive definiteness by itself prove divergence?

Checked inline · 34. A coupled primal and dual step · PDF code p. 204 · EPUB c34.xhtml · [C31.spmTwoSweeps](C31.lean#L2814)

```lean
theorem spmTwoSweeps (x y : Int) :
    spmBoundary x y = (x-y,x-y) ∧
    spmBoundary (spmBoundary x y).1 (spmBoundary x y).2 =
      (0,0)
```


## Lemma 35.1 · Concatenate two schedules.

The response to a concatenated list of steps in a scalar mode is the product of the two responses.

Checked inline · 35. A method is a polynomial on a quadratic · PDF code p. 207 · EPUB c35.xhtml · [C31.acmAppend](C31.lean#L2855)

```lean
theorem acmAppend (t : Int) (u v : List Int) :
    acmProduct t (u++v) = acmProduct t u * acmProduct t v
```


## Proposition 35.2 · A mode cannot hide its multiplier.

For a positive initial energy w in one mode, a bound b on the squared multiplier s is equivalent to the weighted energy bound sw ≤ bw.

Checked inline · 35. A method is a polynomial on a quadratic · PDF code p. 208 · EPUB c35.xhtml · [C31.acmMode](C31.lean#L2874)

```lean
theorem acmMode (s b w : Nat) (h : 0 < w) :
    s*w ≤ b*w ↔ s ≤ b
```


## Exercise 35.3 · Kill two modes.

A Hessian has just eigenvalues one and nine. Use steps one and one ninth. Find the final error on each mode. What is the intermediate amplification at eigenvalue nine when the larger step is first?

Checked inline · 35. A method is a polynomial on a quadratic · PDF code p. 209 · EPUB c35.xhtml · [C31.acmTwoModes](C31.lean#L2887)

```lean
theorem acmTwoModes :
    (1-1 : Int)*(9-1) = 0 ∧ (1-9 : Int)*(9-9) = 0 ∧
    (1-9 : Int) = -8
```


## Exercise 35.4 · A missing eigenvalue.

Keep those two steps but insert the eigenvalue five. Show that the new mode is larger in absolute value after both steps than before either. Which piece of the design problem was left out?

Checked inline · 35. A method is a polynomial on a quadratic · PDF code p. 209 · EPUB c35.xhtml · [C31.acmInterior](C31.lean#L2899)

```lean
theorem acmInterior :
    ((1-5 : Int)*(9-5)).natAbs = 16 ∧ (9 : Nat) < 16
```


## Lemma 36.1 · Alternation at the two ends.

The polynomials at x equal to one are always one. At minus one their values are alternating signs.

Checked inline · 36. The minimax polynomial · PDF code p. 212 · EPUB c36.xhtml · [C31.acmEnds](C31.lean#L2935)

```lean
theorem acmEnds (k : Nat) :
    acmCheb 1 k = 1 ∧ acmCheb (-1) k = (-1 : Int)^k
```


## Proposition 36.2 · The reciprocal parameter.

If √κ equals u/v with u > v > 0, the quantities u−v and u+v satisfy the cleared numerator identity for γ as the mean of ρ and its reciprocal.

Checked inline · 36. The minimax polynomial · PDF code p. 214 · EPUB c36.xhtml · [C31.acmReciprocal](C31.lean#L2966)

```lean
theorem acmReciprocal (u v : Int) :
    (u-v)*(u-v)+(u+v)*(u+v) = 2*(u*u+v*v) ∧
    (u-v)*(u+v) = u*u-v*v
```


## Exercise 36.3 · Degree two on a small interval.

For μ = 1 and L = 9 find the normalized quadratic. Verify the three alternating errors and compare their absolute value with the error of two optimal constant steps.

Checked inline · 36. The minimax polynomial · PDF code p. 215 · EPUB c36.xhtml · [C31.acmDegreeTwo](C31.lean#L2980)

```lean
theorem acmDegreeTwo :
    let p := fun t : Int => 2*(5-t)^2-16
    (p 0,p 1,p 5,p 9) = (34,16,-16,16) ∧
    16*25 < 16*34
```


## Exercise 36.4 · A strict alternation test.

Suppose a competing polynomial has scaled values u,v,w strictly between −16 and 16 at the three test points above. Check the signs of the three candidate-minus-competitor differences. Why is the root outside the interval essential?

Checked inline · 36. The minimax polynomial · PDF code p. 215 · EPUB c36.xhtml · [C31.acmAlternate](C31.lean#L2993)

```lean
theorem acmAlternate (u v w : Int)
    (a : u < 16) (b : -16 < v) (c : w < 16) :
    0 < 16-u ∧ -16-v < 0 ∧ 0 < 16-w
```


## Proposition 37.1 · A cleared endpoint constraint.

Write √κ = u/v and r = a/b with positive denominators. If u(b−a) ≤ v(b+a), then b(u−v) ≤ a(u+v). In fact the conditions are equivalent.

Checked inline · 37. The heavy ball on a quadratic · PDF code p. 218 · EPUB c37.xhtml · [C31.acmOptimal](C31.lean#L3031)

```lean
theorem acmOptimal (u v a b : Int) :
    u*(b-a) ≤ v*(b+a) ↔ b*(u-v) ≤ a*(u+v)
```


## Lemma 37.2 · The linear prefactor.

The affine coefficient a+bk obeys the centered second difference equation. This is the cancellation obtained on factoring the common power z raised to k+2 from the repeated-root recurrence.

Checked inline · 37. The heavy ball on a quadratic · PDF code p. 219 · EPUB c37.xhtml · [C31.acmLinearFactor](C31.lean#L3052)

```lean
theorem acmLinearFactor (a b k : Int) :
    a+b*(k+2) = 2*(a+b*(k+1))-(a+b*k)
```


## Exercise 37.3 · A transient increase.

Set μ = 1 and L = 25. Compute the tuned parameters and the first two updated errors at λ = 25 from initial error one and zero velocity. Compare the second error with the radius squared.

Checked inline · 37. The heavy ball on a quadratic · PDF code p. 220 · EPUB c37.xhtml · [C31.acmTransient](C31.lean#L3064)

```lean
theorem acmTransient :
    (9-25 : Int) = -16 ∧
    (-12 : Int)*(-16)-4*9 = 3*52 ∧ 52 > 3*4
```


## Exercise 37.4 · Why the Chebyshev method can differ.

For the same interval compare the optimal degree one error with the absolute first heavy-ball error on the upper mode. Does the spectral radius result predict equality?

Checked inline · 37. The heavy ball on a quadratic · PDF code p. 220 · EPUB c37.xhtml · [C31.acmOneStep](C31.lean#L3076)

```lean
theorem acmOneStep :
    (24 : Nat)*9 < 16*26 ∧ 24 < 26 ∧ 16 > 9
```


## Proposition 38.1 · A closed orbit.

Applying the scaled update successively at p,q,r returns to the initial ordered pair. All three states are distinct.

Checked inline · 38. A cycle hidden between quadratic regions · PDF code p. 223 · EPUB c38.xhtml · [C31.acmCycle](C31.lean#L3112)

```lean
theorem acmCycle :
    acmHBNum 2592 792 1225 = 9*(-2208) ∧
    acmHBNum 792 (-2208) 1225 = 9*2592 ∧
    acmHBNum (-2208) 2592 1225 = 9*792 ∧
    (-2208 : Int) < 792 ∧ (792 : Int) < 2592
```


## Exercise 38.2 · Enter a small neighborhood.

Check the two exact fractions at indices eleven and twelve, retaining the common denominator until the last comparison.

Checked inline · 38. A cycle hidden between quadratic regions · PDF code p. 224 · EPUB c38.xhtml · [C31.acmEntered](C31.lean#L3143)

```lean
theorem acmEntered :
    let z := acmRun 12
    0 < z.den ∧ z.old*98415 = z.den*212192 ∧
    z.now*885735 = z.den*545128
```


## Lemma 38.3 · The invariant margin.

Both initial differences are below 1/22 in absolute value. The bound 2/22 on later errors lies strictly below the smallest distance of an orbit point from the edge of its own region.

Checked inline · 38. A cycle hidden between quadratic regions · PDF code p. 226 · EPUB c38.xhtml · [C31.acmMargins](C31.lean#L3161)

```lean
theorem acmMargins :
    22*(212192*1225-2592*98415 : Int).natAbs < 98415*1225 ∧
    22*(545128*1225-792*885735 : Int).natAbs < 885735*1225 ∧
    2*1225 < 22*142
```


## Exercise 38.4 · Control all later multipliers.

Verify the first three comparisons and the inequality proving monotonicity for j at least two. What is the limit of the three residue subsequences?

Checked inline · 38. A cycle hidden between quadratic regions · PDF code p. 226 · EPUB c38.xhtml · [C31.acmAllLater](C31.lean#L3174)

```lean
theorem acmAllLater (j : Nat) (h : 2 ≤ j) :
    16 < 2*9 ∧ 52 < 2*27 ∧
    2*(8+5*j) ≤ 3*(3+5*j)
```


## Lemma 39.1 · Complete the aggregate square.

Adding twice a linear term q times the displacement to the squared displacement moves the center from z to z−q and subtracts q² from the minimum.

Checked inline · 39. Store the lower models · PDF code p. 229 · EPUB c39.xhtml · [C31.acmComplete](C31.lean#L3219)

```lean
theorem acmComplete (u z q : Int) :
    acmShiftedSquare u z q =
      (u-(z-q))*(u-(z-q))-q*q
```


## Proposition 39.2 · Chain the two certificates.

In integer units let m be twice the model minimum and h bound the squared radius. If 2Af ≤ m ≤ h+2Af⋆, then 2A(f−f⋆) ≤ h even when the objective values are negative.

Checked inline · 39. Store the lower models · PDF code p. 230 · EPUB c39.xhtml · [C31.acmCertificate](C31.lean#L3240)

```lean
theorem acmCertificate (A f v m h : Int)
    (p : 2*A*f ≤ m) (q : m ≤ h+2*A*v) :
    2*A*(f-v) ≤ h
```


## Exercise 39.3 · The uncorrected minimum.

Let f(u) be u²/2, x₀ equal to two and the first query y equal to zero with weight one. Then change y to one. In which case does the bare aggregate minimum exceed the true optimum?

Checked inline · 39. Store the lower models · PDF code p. 231 · EPUB c39.xhtml · [C31.acmBareModel](C31.lean#L3253)

```lean
theorem acmBareModel (u : Int) :
    (u-2)*(u-2)+2*u-1 = (u-1)*(u-1)+2 ∧
    (0 : Int) < 2 ∧ (2 : Int)-4 ≤ 0
```


## Exercise 39.4 · Changing the origin of values.

Add a scalar c to every function value without changing the gradients. What happens to zₖ, mₖ and the test comparing the current weighted value with the minimum, for a fixed schedule and fixed query points?

Checked inline · 39. Store the lower models · PDF code p. 231 · EPUB c39.xhtml · [C31.acmValueShift](C31.lean#L3266)

```lean
theorem acmValueShift (A c m f : Int) :
    A*(f+c) ≤ m+A*c ↔ A*f ≤ m
```


## Lemma 40.1 · Interpolation cancels the unknown gradient.

The coefficient of g is zero whenever the cleared weighted-average equation holds in a coordinate.

Checked inline · 40. Derive the accelerated step · PDF code p. 234 · EPUB c40.xhtml · [C31.acmBlend](C31.lean#L3298)

```lean
theorem acmBlend (A a x z y : Int)
    (h : (A+a)*y = A*x+a*z) : acmBalance A a x z y = 0
```


## Theorem 40.2 · Two identities for the schedule.

In units of 1/(4L), the aggregate increases by 2(k+2) and the next aggregate dominates the square (k+2)² with slack exactly k.

Checked inline · 40. Derive the accelerated step · PDF code p. 235 · EPUB c40.xhtml · [C31.acmSchedule](C31.lean#L3326)

```lean
theorem acmSchedule (k : Nat) :
    acmWeight (k+1) = acmWeight k + 2*(k+2) ∧
    acmWeight (k+1) = (k+2)^2+k
```


## Exercise 40.3 · An exact call count.

For LR² = 200 and a desired gap of at most one, find the smallest k certified by the explicit schedule. Show how to exclude all smaller positive k without testing them individually.

Checked inline · 40. Derive the accelerated step · PDF code p. 236 · EPUB c40.xhtml · [C31.acmCalls](C31.lean#L3340)

```lean
theorem acmCalls (k : Nat) :
    400 ≤ acmWeight k ↔ 19 ≤ k
```

- Checked inside [C31.acmCalls / j](C31.lean#L3347) · `: k*(k+3) ≤ 18*21`
- Checked inside [C31.acmCalls / j](C31.lean#L3351) · `: 19*22 ≤ k*(k+3)`

## Exercise 40.4 · Where the minimum went.

For the optimal weight satisfying La² = A′, derive x′ as a convex combination of the old x and the new z′. Why does this formula change if the inequality is strict?

Checked inline · 40. Derive the accelerated step · PDF code p. 236 · EPUB c40.xhtml · [C31.acmRecover](C31.lean#L3362)

```lean
theorem acmRecover (A a x z y g : Int)
    (h : A*x+a*z = (A+a)*y) :
    A*x+a*(z-a*g) = (A+a)*y-a*a*g
```


## Lemma 41.1 · An average of two squares.

For centers z and y, the sum of the two squared displacements equals twice the squared displacement from their midpoint plus half their squared separation. Verify this without fractions.

Checked inline · 41. A contracting model under strong convexity · PDF code p. 239 · EPUB c41.xhtml · [C31.acmMidpoint](C31.lean#L3399)

```lean
theorem acmMidpoint (u z y : Int) :
    2*(acmCentered u z+acmCentered u y) =
      (2*u-z-y)*(2*u-z-y)+acmCentered z y
```

- Checked inside [C31.acmMidpoint / h](C31.lean#L3405) · `:= (acmReciprocal (u-y) (u-z)).1`

## Theorem 41.2 · Iterate a rational contraction.

Let a nonnegative sequence e satisfy b times its next value at most a times its current value at every step. Then b raised to k times its k-th value is at most a raised to k times its initial value.

Checked inline · 41. A contracting model under strong convexity · PDF code p. 240 · EPUB c41.xhtml · [C31.acmDecay](C31.lean#L3433)

```lean
theorem acmDecay (e : Nat → Nat) (a b : Nat)
    (h : ∀ k, b*e (k+1) ≤ a*e k) (k : Nat) :
    acmScaledGap e b k ≤ a^k*e 0
```


## Exercise 41.3 · Why curvature must be certified.

Let f(x) = x²/2. Use a claimed strong convexity parameter two in the model at y equal to one. Test it at zero and identify the failed inequality.

Checked inline · 41. A contracting model under strong convexity · PDF code p. 241 · EPUB c41.xhtml · [C31.acmBadCurvature](C31.lean#L3454)

```lean
theorem acmBadCurvature :
    (1-2+2 : Int) > 0 ∧ (1-2+1 : Int) = 0
```


## Exercise 41.4 · A finite horizon comparison.

If κ = 16, show that thirteen steps certify a gap at most one twentieth of the initial gap using the factor two above. Does twelve suffice by the same bound?

Checked inline · 41. A contracting model under strong convexity · PDF code p. 241 · EPUB c41.xhtml · [C31.acmThirteen](C31.lean#L3465)

```lean
theorem acmThirteen :
    40*3^13 ≤ (4 : Nat)^13 ∧ 40*3^12 > (4 : Nat)^12
```


## Proposition 42.1 · Eliminate one state.

Suppose two cleared center identities hold, so u is the scaled new center and y is the next query. Then the displacement from the new iterate has the stated momentum numerator.

Checked inline · 42. Where to evaluate the gradient · PDF code p. 243 · EPUB c42.xhtml · [C31.acmEliminate](C31.lean#L3500)

```lean
theorem acmEliminate (a b u x y z : Int)
    (h : u = b*z-(b-a)*x) (j : (b+a)*y = b*z+u) :
    (b+a)*(y-z) = (b-a)*(z-x)
```


## Exercise 42.2 · Find the discrepancy in any mode.

Compare the two gradient locations starting from extrapolation y and current x. Multiply the difference between the two new iterates by L. How does it depend on λ?

Checked inline · 42. Where to evaluate the gradient · PDF code p. 244 · EPUB c42.xhtml · [C31.acmQuery](C31.lean#L3517)

```lean
theorem acmQuery (L lam x y : Int) :
    (L*y-lam*y)-(L*y-lam*x) = lam*(x-y)
```


## Lemma 42.3 · The variable coefficient.

If the new center is the affine combination determined by t, and s times the next query is the sum of that center and s−1 copies of the new position, the proposed displacement follows.

Checked inline · 42. Where to evaluate the gradient · PDF code p. 246 · EPUB c42.xhtml · [C31.acmVariable](C31.lean#L3536)

```lean
theorem acmVariable (s t x z u y : Int)
    (h : u = t*z-(t-1)*x) (g : s*y = (s-1)*z+u) :
    s*(y-z) = (t-1)*(z-x)
```


## Exercise 42.4 · A boundary case.

If μ equals L, what becomes of the extrapolation in the strongly convex schedule? Prove directly that the gradient step is exact for an unconstrained differentiable function satisfying both bounds.

Checked inline · 42. Where to evaluate the gradient · PDF code p. 246 · EPUB c42.xhtml · [C31.acmExactBoundary](C31.lean#L3549)

```lean
theorem acmExactBoundary (f model optimum : Int)
    (h : optimum ≤ f) (g : f ≤ model) (m : model = optimum) :
    f = optimum
```


## Lemma 43.1 · Three comparisons in order.

In doubled units let q and m be the model values at the candidate and the comparator. If the true candidate value is at most q, q plus the strong convexity correction is at most m, and m is bounded by the true comparator value plus the input quadratic, the comparison inequality follows.

Checked inline · 43. A lower model from a proximal step · PDF code p. 249 · EPUB c43.xhtml · [C31.acmThreeBounds](C31.lean#L3582)

```lean
theorem acmThreeBounds (F U q m inCost outCost : Int)
    (h : F ≤ q) (j : q+outCost ≤ m) (k : m ≤ U+inCost) :
    F-U ≤ inCost-outCost
```


## Proposition 43.2 · The intercept correction.

In a scalar coordinate the difference of the two squared distances in the comparison inequality equals twice the product of y−x′ and y−u minus (y−x′)².

Checked inline · 43. A lower model from a proximal step · PDF code p. 250 · EPUB c43.xhtml · [C31.acmIntercept](C31.lean#L3603)

```lean
theorem acmIntercept (u y z : Int) :
    acmDelta u y z = 2*(y-z)*(y-u)-(y-z)*(y-z)
```


## Exercise 43.3 · Extrapolation outside a feasible interval.

Minimize x²/2 over the nonnegative half line, using curvature bound L = 2. Start one step at y equal to −2. Find x′, G and the affine minorant. Test its value at u equal to zero.

Checked inline · 43. A lower model from a proximal step · PDF code p. 251 · EPUB c43.xhtml · [C31.acmOutside](C31.lean#L3617)

```lean
theorem acmOutside (u : Int) (h : 0 ≤ u) :
    4-4*(u+2) ≤ 0 ∧ 4-4*(0+2 : Int) = -4
```


## Exercise 43.4 · Diagnose a fixed point.

Show that G vanishes exactly at a minimizer, without assuming differentiability of h. Use a scalar minimum comparison to justify the reverse implication.

Checked inline · 43. A lower model from a proximal step · PDF code p. 251 · EPUB c43.xhtml · [C31.acmFixed](C31.lean#L3628)

```lean
theorem acmFixed (gap cost : Int) (h : 0 ≤ gap)
    (j : 0 ≤ cost) (k : gap ≤ -cost) : gap = 0 ∧ cost = 0
```


## Lemma 44.1 · The first displacement.

Suppose the extrapolation satisfies t(y−x) = (s−1)(x−w). Then ty minus the scaled comparator (t−1)x+x⋆ equals the previous auxiliary point sx−(s−1)w minus x⋆.

Checked inline · 44. FISTA and a telescoping distance · PDF code p. 254 · EPUB c44.xhtml · [C31.acmDisplacement](C31.lean#L3661)

```lean
theorem acmDisplacement (t s y x w opt : Int)
    (h : t*(y-x) = (s-1)*(x-w)) :
    t*y-((t-1)*x+opt) = acmAux s x w-opt
```


## Theorem 44.2 · A step of the potential.

If the cleared comparison bounds the new energy by 2(t²−t) times the old gap plus the old distance term, and t²−t ≤ s², then the new energy is bounded by the old potential with parameter s.

Checked inline · 44. FISTA and a telescoping distance · PDF code p. 255 · EPUB c44.xhtml · [C31.acmPotentialStep](C31.lean#L3687)

```lean
theorem acmPotentialStep (t s d D e E : Nat)
    (h : acmPotential t d e ≤ 2*(t*t-t)*D+E)
    (j : t*t-t ≤ s*s) :
    acmPotential t d e ≤ acmPotential s D E
```


## Exercise 44.3 · Remove the square root.

Consider tₖ = (k+1)/2 for k ≥ 1. Test the inequality needed for the potential and compute its slack. What is the extrapolation coefficient after step k?

Checked inline · 44. FISTA and a telescoping distance · PDF code p. 256 · EPUB c44.xhtml · [C31.acmSlack](C31.lean#L3704)

```lean
theorem acmSlack (k : Int) :
    (k+1)*(k+1)-2*(k+1)+1 = k*k
```


## Exercise 44.4 · Does a small gap bound the last step?

Use the potential to bound ‖zₖ−x⋆‖. Then bound ‖xₖ−x⋆‖ by induction and derive a bound on ‖xₖ−xₖ₋₁‖ for k ≥ 1.

Checked inline · 44. FISTA and a telescoping distance · PDF code p. 256 · EPUB c44.xhtml · [C31.acmStepLength](C31.lean#L3716)

```lean
theorem acmStepLength (t d R a b : Nat)
    (h : t*d ≤ a+b) (j : a ≤ R) (k : b ≤ R) :
    t*d ≤ 2*R
```


## Proposition 45.1 · Halve an epoch gap.

Suppose μ and L are represented by positive integers and A and B are the old and new gaps in a common scale. From μ(m+1)²B ≤ 4LA and μ(m+1)² ≥ 8L, deduce 2B ≤ A.

Checked inline · 45. Restart with a reason · PDF code p. 258 · EPUB c45.xhtml · [C31.acmHalf](C31.lean#L3750)

```lean
theorem acmHalf (m u L A B : Nat) (h : 0 < L)
    (j : u*acmEpoch m*B ≤ 4*L*A)
    (k : 8*L ≤ u*acmEpoch m) : 2*B ≤ A
```

- Checked inside [C31.acmHalf / q](C31.lean#L3754) · `:= Nat.le_trans (Nat.mul_le_mul_right B k) j`

## Lemma 45.2 · A certificate using a lower bound.

For b ≤ v ≤ y ≤ x, where v is the unknown optimum, the test 2(y−b) ≤ x−b implies 2(y−v) ≤ x−v.

Checked inline · 45. Restart with a reason · PDF code p. 260 · EPUB c45.xhtml · [C31.acmLowerTest](C31.lean#L3775)

```lean
theorem acmLowerTest (b v y x : Int) (h : b ≤ v)
    (j : 2*acmBelow y b ≤ acmBelow x b) :
    2*acmBelow y v ≤ acmBelow x v
```


## Exercise 45.3 · A finite budget.

With L/μ = 50 choose the smallest positive epoch length accepted by the halving argument. Find the cost of a factor 1024 reduction and compare with one epoch of the same total length under the convex bound alone.

Checked inline · 45. Restart with a reason · PDF code p. 260 · EPUB c45.xhtml · [C31.acmRestartWork](C31.lean#L3788)

```lean
theorem acmRestartWork :
    acmEpoch 18 < 8*50 ∧ 8*50 ≤ acmEpoch 19 ∧
    2^10 = 1024 ∧ 19*10 = 190 ∧
    acmEpoch 190 < 200*1024
```


## Exercise 45.4 · Reset too often.

If a program restarts after every iteration, identify the resulting method. For f(x) = x²/2 with a supplied smoothness bound L = 10 and h zero, compute the relative objective gap after one such step.

Checked inline · 45. Restart with a reason · PDF code p. 261 · EPUB c45.xhtml · [C31.acmResetExample](C31.lean#L3804)

```lean
theorem acmResetExample :
    (10-1 : Nat)^2 = 81 ∧ 2*81 > 10^2
```


## Lemma 46.1 · A local curvature bound.

Each squared difference is at most twice the sum of the squared endpoints. The exact slack is the squared sum of the endpoints.

Checked inline · 46. One new coordinate per call · PDF code p. 264 · EPUB c46.xhtml · [C31.acmCurvature](C31.lean#L3835)

```lean
theorem acmCurvature (x y : Int) :
    acmLink x y + (x+y)*(x+y) = 2*(x*x+y*y)
```


## Theorem 46.2 · A common-slope certificate.

For arbitrary integer scale n, target A and list of drops, twice nA times their sum is at most n² times their squared sum plus one copy of A² per entry.

Checked inline · 46. One new coordinate per call · PDF code p. 267 · EPUB c46.xhtml · [C31.acmCommonSlope](C31.lean#L3864)

```lean
theorem acmCommonSlope (ds : List Int) (n A : Int) :
    2*n*A*ds.sum ≤ n*n*acmSquares ds + (ds.length : Int)*(A*A)
```

- Checked inside [C31.acmCommonSlope / s](C31.lean#L3869) · `: 0 ≤ (n*d-A)*(n*d-A)`
- Checked inside [C31.acmCommonSlope / j](C31.lean#L3872) · `: 0 ≤ -(n*d-A)`
- Checked inside [C31.acmCommonSlope / e](C31.lean#L3875) · `: n*d*(n*d) = n*n*(d*d)`
- Checked inside [C31.acmCommonSlope / f](C31.lean#L3876) · `: 2*n*A*d = 2*(n*d*A)`

## Exercise 46.3 · Solve a visible prefix.

Let a = 12 and k = 3. Find the optimal visible point and compare its unscaled energy with the abrupt prefix consisting of three copies of twelve followed by zeros.

Checked inline · 46. One new coordinate per call · PDF code p. 268 · EPUB c46.xhtml · [C31.acmRamp](C31.lean#L3890)

```lean
theorem acmRamp :
    acmSquares [3,3,3,3] = 36 ∧
    acmSquares [0,0,0,12] = 144 ∧
    4*acmSquares [3,3,3,3] = 12^2
```


## Exercise 46.4 · Select the dimension.

For a budget k, choose m = k+1 and a = R/√m. Express the lower bound in L,R and k. Compare its order with Chapter 44.

Checked inline · 46. One new coordinate per call · PDF code p. 268 · EPUB c46.xhtml · [C31.acmChainScale](C31.lean#L3903)

```lean
theorem acmChainScale (k : Nat) :
    8*(k+1)*(k+1) = 8*(k+1)^2 ∧
    2*(8*(k+1)^2) = 16*(k+1)^2
```


## Lemma 47.1 · Room for the answer.

With D at least 2N+2, each query stage i ≤ N leaves room for a fresh direction. The final choice also leaves room even if all the listed constraints including the output are independent.

Checked inline · 47. Hiding a chain from unrestricted queries · PDF code p. 272 · EPUB c47.xhtml · [C31.acmRoom](C31.lean#L3938)

```lean
theorem acmRoom (D N i : Nat) (h : 2*N+2 ≤ D) (g : i ≤ N) :
    acmConstraints i < D ∧ N+N+1 < D
```


## Exercise 47.2 · Why include the output?

Consider an algorithm with one call that always outputs a fixed unit vector after seeing its answer. Explain why imposing orthogonality only to the query does not force the last hidden coordinate of that output to vanish.

Checked inline · 47. Hiding a chain from unrestricted queries · PDF code p. 273 · EPUB c47.xhtml · [C31.acmOutputMatters](C31.lean#L3955)

```lean
theorem acmOutputMatters :
    acmPair (0,1) (0,0) = 0 ∧
    acmPair (0,1) (1,0) = 0 ∧ acmPair (0,1) (0,1) = 1
```


## Proposition 47.3 · The quantifiers differ even for two choices.

There is a binary loss table in which every algorithm has an instance of unit loss but no instance forces unit loss on both algorithms.

Checked inline · 47. Hiding a chain from unrestricted queries · PDF code p. 274 · EPUB c47.xhtml · [C31.acmQuantifiers](C31.lean#L3977)

```lean
theorem acmQuantifiers :
    (∀ alg, ∃ i, acmLoss alg i = 1) ∧
    ¬ ∃ i, ∀ alg, acmLoss alg i = 1
```


## Exercise 47.4 · A longer hidden tail.

Suppose we need m ≥ N+1 hidden directions rather than just N+1. Give a sufficient ambient dimension for every remaining direction to be orthogonal to all queries and the output, as well as to the other hidden directions.

Checked inline · 47. Hiding a chain from unrestricted queries · PDF code p. 274 · EPUB c47.xhtml · [C31.acmLongTail](C31.lean#L3989)

```lean
theorem acmLongTail (m N D i : Nat)
    (h : N+1 ≤ m) (j : m+N+1 ≤ D) (k : i ≤ m) :
    2*N+2 ≤ D ∧ i-1+N+1 < D
```


## Lemma 48.1 · A geometric interior row.

Let r be p/q. Suppose the cleared diagonal comparison is d p q = c(p²+q²). Then three adjacent scaled entries q²,pq,p² give zero in the tridiagonal row.

Checked inline · 48. A geometric tail under strong convexity · PDF code p. 277 · EPUB c48.xhtml · [C31.acmGeomRow](C31.lean#L4024)

```lean
theorem acmGeomRow (d c p q : Int)
    (h : d*(p*q) = c*(p*p+q*q)) :
    acmRow d c (q*q) (p*q) (p*p) = 0
```


## Exercise 48.2 · The endpoint in integers.

Use L = 9 and μ = 1, so c = 2 and r = 1/2. For m = 4 and a = 8, compute the four outputs of H on the proposed minimizer. How much error would the unmodified final diagonal introduce?

Checked inline · 48. A geometric tail under strong convexity · PDF code p. 277 · EPUB c48.xhtml · [C31.acmBoundary](C31.lean#L4038)

```lean
theorem acmBoundary :
    acmRow 5 2 0 8 4 = 32 ∧ acmRow 5 2 8 4 2 = 0 ∧
    acmRow 5 2 4 2 1 = 0 ∧ acmRow 4 2 2 1 0 = 0 ∧
    acmRow 5 2 2 1 0 = 1
```


## Proposition 48.3 · No infinite chain is required.

If the missing continuation has weight at most half a common scale s and the full continuation is nonnegative and at most s, the ratio correction in the tail formula is at least one half whenever its denominator is positive.

Checked inline · 48. A geometric tail under strong convexity · PDF code p. 279 · EPUB c48.xhtml · [C31.acmTailCorrection](C31.lean#L4060)

```lean
theorem acmTailCorrection (s u v : Nat)
    (h : 2*u ≤ s) (g : v < s) :
    0 < s-v ∧ s-v ≤ 2*(s-u)
```


## Exercise 48.4 · A distance obstruction.

With r equal to one half, N = 3 and m = 5 compute the exact tail fraction. Compare it with the general bound using one half times r raised to 2N.

Checked inline · 48. A geometric tail under strong convexity · PDF code p. 280 · EPUB c48.xhtml · [C31.acmFiveLinks](C31.lean#L4075)

```lean
theorem acmFiveLinks :
    acmSquares [16,8,4,2,1] = 341 ∧
    acmSquares [2,1] = 5 ∧ (5 : Nat)*128 > 341
```


## Lemma 49.1 · Resolve the implicit bound.

For nonnegative integer w,v,b satisfying the squared comparison, the next root w is at most v+2b.

Checked inline · 49. When the gradient arrives with an error · PDF code p. 283 · EPUB c49.xhtml · [C31.acmRootBound](C31.lean#L4123)

```lean
theorem acmRootBound (w v b : Nat) (h : acmRootStep w v b) :
    w ≤ v+2*b
```

- Checked inside [C31.acmRootBound / k](C31.lean#L4127) · `: v+2*b < w`
- Checked inside [C31.acmRootBound / q](C31.lean#L4128) · `:= Nat.mul_lt_mul_of_pos_right k (show 0 < w by omega)`
- Checked inside [C31.acmRootBound / p](C31.lean#L4129) · `:= Nat.mul_le_mul_left v (show v ≤ w by omega)`

## Proposition 49.2 · Accumulated perturbations.

Suppose a sequence of roots satisfies the one-step test with the successive increments of a nondecreasing allowance B, starting with B zero. Then each root is bounded by the initial one plus twice the current allowance.

Checked inline · 49. When the gradient arrives with an error · PDF code p. 284 · EPUB c49.xhtml · [C31.acmAccumulated](C31.lean#L4141)

```lean
theorem acmAccumulated (w B : Nat → Nat) (e : B 0 = 0)
    (m : ∀ k, B k ≤ B (k+1))
    (h : ∀ k, acmRootStep (w (k+1)) (w k) (B (k+1)-B k))
    (k : Nat) : w k ≤ w 0 + 2*B k
```

- Checked inside [C31.acmAccumulated / g](C31.lean#L4148) · `:= acmRootBound _ _ _ (h k)`
- Checked inside [C31.acmAccumulated / j](C31.lean#L4149) · `:= m k`

## Exercise 49.3 · An equal accuracy contract.

Let LR = 5100 and N = 50. Find the largest integer tolerance certified by the finite horizon test. How does the required precision change at N = 100?

Checked inline · 49. When the gradient arrives with an error · PDF code p. 286 · EPUB c49.xhtml · [C31.acmAccuracy](C31.lean#L4164)

```lean
theorem acmAccuracy (e : Nat) :
    (e*50*51 ≤ 5100 ↔ e ≤ 2) ∧
    (e*100*101 ≤ 5100 ↔ e = 0) ∧ 100*101 < 2*5100
```


## Exercise 49.4 · Persistent bias.

For f(x) = Lx²/2 and a constant gradient error e, take the step of length 1/L from any extrapolated y. Find the returned point and its gap. Does momentum change this answer?

Checked inline · 49. When the gradient arrives with an error · PDF code p. 286 · EPUB c49.xhtml · [C31.acmBias](C31.lean#L4176)

```lean
theorem acmBias (L y e : Int) :
    L*y-(L*y+e) = -e ∧ (-e)*(-e) = e*e
```


## Counterexample 50.1 · A small value near a corner.

For Q(x) = |x|+x²/2 take w = 1/n with n a positive integer. Show that its gap tends to zero while the only subgradient at w has norm strictly above one.

Checked inline · 50. An inner solve has several notions of accuracy · PDF code p. 289 · EPUB c50.xhtml · [C31.acmCorner](C31.lean#L4205)

```lean
theorem acmCorner (n : Nat) (h : 0 < n) :
    2*n+1 ≤ 3*n ∧ n < n+1
```


## Lemma 50.2 · Expand around the returned point.

The squared distance from u to w minus the squared distance from u to v equals twice the product of v−w and u−w minus the squared distance between v and w in a scalar coordinate.

Checked inline · 50. An inner solve has several notions of accuracy · PDF code p. 290 · EPUB c50.xhtml · [C31.acmInnerExpansion](C31.lean#L4223)

```lean
theorem acmInnerExpansion (u v w : Int) :
    acmDelta u w v =
      2*(v-w)*(u-w)-(v-w)*(v-w)
```


## Exercise 50.3 · A rational inflation factor.

Show that the more conservative bound w ≤ v+3b follows from w² ≤ v²+b²+2bw for nonnegative w,v,b.

Checked inline · 50. An inner solve has several notions of accuracy · PDF code p. 292 · EPUB c50.xhtml · [C31.acmInnerRoot](C31.lean#L4244)

```lean
theorem acmInnerRoot (w v b : Nat)
    (h : w*w ≤ v*v+b*b+2*b*w) : w ≤ v+3*b
```

- Checked inside [C31.acmInnerRoot / p](C31.lean#L4248) · `: (v+3*b)*(v+b) < w*(w-2*b)`

## Exercise 50.4 · A feasibility warning.

Suppose h is the indicator of a closed feasible set. An inner solver returns an infeasible point at distance at most ε from that set. Can its objective gap be certified by ε? Explain the role of repairing feasibility before using an objective bound.

Checked inline · 50. An inner solve has several notions of accuracy · PDF code p. 292 · EPUB c50.xhtml · [C31.acmInfeasible](C31.lean#L4262)

```lean
theorem acmInfeasible (d : Int) (h : 0 < d) :
    -d < 0 ∧ 0-(-d) = d
```


## Proposition 51.1 · Cancellation in the one-call bound.

Let d be the squared starting distance, t the squared gradient and q the inner product multiplied by L+μ. Write S for (L+μ)² and T for (L−μ)². If q ≥ t+μLd, then the cleared squared new distance is at most Td.

Checked inline · 51. What an exact complexity result must match · PDF code p. 295 · EPUB c51.xhtml · [C31.acmSingle](C31.lean#L4299)

```lean
theorem acmSingle (S T p d q t : Int) (h : q ≥ t+p*d)
    (j : S-T = 4*p) : acmSingleCost (S*d) q t ≤ T*d
```

- Checked inside [C31.acmSingle / v](C31.lean#L4301) · `:= congrArg (fun z => z*d) j`

## Lemma 51.2 · The price of indistinguishability.

For centers (c,h) and (c,−h) the sum of the two squared distances of a point (u,v) equals twice h² plus twice the squared distance to (c,0).

Checked inline · 51. What an exact complexity result must match · PDF code p. 297 · EPUB c51.xhtml · [C31.acmOppositeCenters](C31.lean#L4322)

```lean
theorem acmOppositeCenters (u v c h : Int) :
    (acmLink u c + acmLink v h) +
      (acmLink u c + acmLink v (-h)) =
    2*(h*h)+2*(acmLink u c+v*v)
```

- Checked inside [C31.acmOppositeCenters / e](C31.lean#L4326) · `:= (acmReciprocal v h).1`

## Exercise 51.3 · An integral pair of inverse matrices.

Take reciprocal curvatures five and twenty. Determine s,u,t. For b = 1, verify the radius and squared one-call factor. Give the actual two-dimensional output attaining it.

Checked inline · 51. What an exact complexity result must match · PDF code p. 297 · EPUB c51.xhtml · [C31.acmIntegralPair](C31.lean#L4338)

```lean
theorem acmIntegralPair :
    8+17 = 5+20 ∧ 8*17-6^2 = 5*20 ∧
    8^2+6^2 = 100 ∧ 36*25^2 = 100*15^2
```


## Exercise 51.4 · Check the first step of the exact sequence.

Show that the cited squared factor at one call reduces to the factor obtained directly above. What happens to this factor as μ approaches zero?

Checked inline · 51. What an exact complexity result must match · PDF code p. 300 · EPUB c51.xhtml · [C31.acmFirstExact](C31.lean#L4371)

```lean
theorem acmFirstExact (a b : Int) :
    (b-a)*(b-a)+4*(a*b) = (b+a)*(b+a)
```


## Proposition 52.1 · Opposite disturbances.

After clearing a common denominator, the sum of squares of the two possible next iterates is twice the deterministic squared part plus twice the squared disturbance.

Checked inline · 52. A finite sum is an oracle specification · PDF code p. 302 · EPUB c52.xhtml · [C31.vrNoise](C31.lean#L4402)

```lean
theorem vrNoise (a b : Int) :
    (a+b)*(a+b)+(a-b)*(a-b) = 2*(a*a)+2*(b*b)
```


## Lemma 52.2 · Finite population correction.

The common numerator after combining the diagonal and off-diagonal terms is b(n−b).

Checked inline · 52. A finite sum is an oracle specification · PDF code p. 304 · EPUB c52.xhtml · [C31.vrFinite](C31.lean#L4421)

```lean
theorem vrFinite (n b : Int) :
    b*(n-1)-b*(b-1) = b*(n-b)
```


## Exercise 52.3 · The last sample in a shuffled epoch.

For the two functions above suppose the first index was the component with gradient x−1. Start at zero and take a step of length one half. Determine the conditional mean of the second gradient under a random permutation. Compare with the full gradient there.

Checked inline · 52. A finite sum is an oracle specification · PDF code p. 305 · EPUB c52.xhtml · [C31.vrShuffled](C31.lean#L4433)

```lean
theorem vrShuffled :
    let x : Int := 1
    x+2 = 3 ∧ (x-2)+(x+2) = 2*x ∧ x+2 ≠ x
```


## Exercise 52.4 · A batch of five.

For a population of ten centered vectors of average squared length nine, find both variances for a batch of five. How do they compare for a full batch?

Checked inline · 52. A finite sum is an oracle specification · PDF code p. 305 · EPUB c52.xhtml · [C31.vrBatches](C31.lean#L4445)

```lean
theorem vrBatches :
    9*(10-5) = 5*(10-1)*1 ∧ 9*1 > 5*1 ∧
    9*(10-10) = 0 ∧ 0 < 9
```


## Lemma 53.1 · Exact centering.

For a two-component average the two corrected gradients have the same sum as the current components if the stored reference mean is exact.

Checked inline · 53. Subtract a remembered gradient · PDF code p. 307 · EPUB c53.xhtml · [C31.vrCenter](C31.lean#L4475)

```lean
theorem vrCenter (a b c d g : Int) (h : 2*g = c+d) :
    vrSample a c g + vrSample b d g = a+b
```


## Exercise 53.2 · Reuse the sampled index.

Suppose the two component gradients are x+c and x−c. Show that using the same component twice removes the offset. Compute the error for the mismatched pair, first plus and then minus.

Checked inline · 53. Subtract a remembered gradient · PDF code p. 308 · EPUB c53.xhtml · [C31.vrPaired](C31.lean#L4487)

```lean
theorem vrPaired (x y c : Int) :
    vrSample (x+c) (y+c) y = x ∧
    vrSample (x-c) (y-c) y = x ∧
    vrSample (x+c) (y-c) y = x+2*c
```


## Proposition 53.3 · A cleared moment bound.

If the two displacement moments are bounded by 2L times their respective gaps and the estimator moment is at most twice their sum, then it is bounded by 4L times the sum of gaps.

Checked inline · 53. Subtract a remembered gradient · PDF code p. 310 · EPUB c53.xhtml · [C31.vrMoment](C31.lean#L4508)

```lean
theorem vrMoment (L x y u v w : Int)
    (a : u ≤ 2*L*x) (b : v ≤ 2*L*y) (c : w ≤ 2*(u+v)) :
    w ≤ 4*L*(x+y)
```


## Exercise 53.4 · An old reference.

For two components with gradients zero and 2x, take x equal to zero and y equal to three. Find both possible estimators and their second moment.

Checked inline · 53. Subtract a remembered gradient · PDF code p. 310 · EPUB c53.xhtml · [C31.vrStale](C31.lean#L4522)

```lean
theorem vrStale :
    vrSample 0 0 3 = 3 ∧ vrSample 0 6 3 = -3 ∧
    vrSample 0 0 3 ^ 2 + vrSample 0 6 3 ^ 2 = 18
```


## Lemma 54.1 · Join two portions of an epoch.

An estimate on the first portion and one on the second combine by adding the two gap charges and the two errors. The intermediate distance cancels exactly.

Checked inline · 54. A complete epoch of SVRG · PDF code p. 313 · EPUB c54.xhtml · [C31.vrChain](C31.lean#L4555)

```lean
theorem vrChain (u v w a b c d : Nat)
    (x : vrEpoch u v a c) (y : vrEpoch v w b d) :
    vrEpoch u w (a+b) (c+d)
```


## Proposition 54.2 · A rational half.

With a positive epoch length and mμ at least 64L, the cleared inequality for the sum of the two displayed terms to be at most one half holds.

Checked inline · 54. A complete epoch of SVRG · PDF code p. 314 · EPUB c54.xhtml · [C31.vrHalve](C31.lean#L4571)

```lean
theorem vrHalve (L m u : Nat) (h : 64*L ≤ m*u) :
    64*L + 2*(m*u) ≤ 3*(m*u)
```


## Exercise 54.3 · Charge every gradient.

For n equal to ten thousand and L/μ equal to twenty, take the indicated epoch length. How many component gradients guarantee a reduction of the expected gap by a factor of at least one thousand if no individual reference gradients are stored?

Checked inline · 54. A complete epoch of SVRG · PDF code p. 315 · EPUB c54.xhtml · [C31.vrBill](C31.lean#L4582)

```lean
theorem vrBill :
    64*20 = 1280 ∧ 1000 ≤ 2^10 ∧
    10*(10000+2*1280) = 125600 ∧
    10*(10000+1280) = 112800
```


## Exercise 54.4 · An unreliable interpretation.

Given just an expected gap bound of one thousandth of the initial positive gap, what failure probability follows for a final gap larger than one hundredth of the initial gap? How many successive halvings suffice to reduce this probability bound to one percent?

Checked inline · 54. A complete epoch of SVRG · PDF code p. 315 · EPUB c54.xhtml · [C31.vrMarkov](C31.lean#L4595)

```lean
theorem vrMarkov :
    100*100 ≤ 2^14 ∧ 2^13 < 100*100 ∧ 10*100 = 1000
```


## Lemma 55.1 · Maintaining the sum.

If the table sum equals the sum of all unaffected entries plus the old entry, removing the old entry and adding the new one gives the new table sum.

Checked inline · 55. A table of gradients · PDF code p. 317 · EPUB c55.xhtml · [C31.vrReplace](C31.lean#L4621)

```lean
theorem vrReplace (s t old newValue : Int) (h : s = t+old) :
    vrUpdate s old newValue = t+newValue
```


## Proposition 55.2 · Combine two recurrences.

In a cleared one-step estimate let loss be the charge in the distance inequality, paid be a compensating charge from the table and added be its possible increase. If the two bounds below hold, the combined potential satisfies their sum.

Checked inline · 55. A table of gradients · PDF code p. 319 · EPUB c55.xhtml · [C31.vrPotStep](C31.lean#L4647)

```lean
theorem vrPotStep (r h u v c loss paid added noise : Nat)
    (a : u+loss ≤ r+noise) (b : v+paid ≤ h+added) :
    vrPot u v c + loss + c*paid ≤
      vrPot r h c + noise + c*added
```

- Checked inside [C31.vrPotStep / e](C31.lean#L4651) · `:= Nat.mul_le_mul_left c b`

## Exercise 55.3 · The gap coefficient.

Put η = 1/(8L) and multiply 2η−12Lη² by 64L. Check positivity. What happens at 1/(6L)?

Checked inline · 55. A table of gradients · PDF code p. 320 · EPUB c55.xhtml · [C31.vrGapCoefficient](C31.lean#L4663)

```lean
theorem vrGapCoefficient :
    2*8-12 = 4 ∧ 2*6 = 12 ∧ 2*8 > 12
```


## Exercise 55.4 · An unused entry.

At the optimum let every component value in the table equal its correct gradient except one entry with scalar error n. Find the two possible corrected gradients and compute their mean square.

Checked inline · 55. A table of gradients · PDF code p. 320 · EPUB c55.xhtml · [C31.vrUnused](C31.lean#L4674)

```lean
theorem vrUnused (n : Int) :
    1-n+(n-1) = 0 ∧
    (1-n)*(1-n)+(n-1) = n*(n-1)
```


## Proposition 56.1 · The prior error survives.

If two equiprobable estimates of the gradient change have mean equal to the actual change, the mean new error is the old error.

Checked inline · 56. Recursive gradient differences · PDF code p. 323 · EPUB c56.xhtml · [C31.vrMartingale](C31.lean#L4709)

```lean
theorem vrMartingale (old a b t : Int) (h : a+b = 2*t) :
    vrIncrement old a t + vrIncrement old b t = 2*old
```


## Exercise 56.2 · Bias after one random difference.

At one step let the old error be three and the two centered increments be plus or minus two. Compute the next mean and second moment. Repeat with old error minus three and combine the two experiments equally.

Checked inline · 56. Recursive gradient differences · PDF code p. 323 · EPUB c56.xhtml · [C31.vrConditional](C31.lean#L4721)

```lean
theorem vrConditional :
    (1 : Int)+5 = 2*3 ∧ (1 : Int)^2+5^2 = 2*13 ∧
    (1 : Int)+5+(-5)+(-1) = 0
```


## Lemma 56.3 · Charge an increment at most once per remaining position.

The sum of all nonempty prefix sums of a list of nonnegative charges is at most the list length times its sum.

Checked inline · 56. Recursive gradient differences · PDF code p. 325 · EPUB c56.xhtml · [C31.vrPrefixBound](C31.lean#L4743)

```lean
theorem vrPrefixBound (xs : List Nat) :
    vrPrefixes xs ≤ xs.length*xs.sum
```


## Exercise 56.4 · A deliberately uneven path.

A three-increment epoch has charges 9,0,1. Compute the prefix sum total. Reverse the path of charges while keeping its total fixed.

Checked inline · 56. Recursive gradient differences · PDF code p. 325 · EPUB c56.xhtml · [C31.vrPath](C31.lean#L4759)

```lean
theorem vrPath :
    vrPrefixes [9,0,1] = 28 ∧
    vrPrefixes [1,0,9] = 12 ∧ 28 ≤ 3*(9+0+1)
```


## Lemma 57.1 · Polarization.

Twice the scalar product equals the two squares minus the square of the difference. Summing over coordinates gives the inner product identity.

Checked inline · 57. A descent inequality with a useful negative term · PDF code p. 327 · EPUB c57.xhtml · [C31.vrPolar](C31.lean#L4787)

```lean
theorem vrPolar (x y : Int) :
    2*(x*y) = vrSq x + vrSq y - vrSq (x-y)
```


## Proposition 57.2 · A uniform choice.

If the sum of N squared norms is at most B, and B is at most N times a requested tolerance in squared units, then the mean passes the test.

Checked inline · 57. A descent inequality with a useful negative term · PDF code p. 328 · EPUB c57.xhtml · [C31.vrUniform](C31.lean#L4806)

```lean
theorem vrUniform (s b n t : Nat) (a : s ≤ b) (c : b ≤ n*t) :
    s ≤ n*t
```


## Exercise 57.3 · A stationary maximum.

Consider F(x) = cos x. Give a global smoothness bound. At x equal to zero compute the gradient norm and the gap to the global minimum.

Checked inline · 57. A descent inequality with a useful negative term · PDF code p. 329 · EPUB c57.xhtml · [C31.vrMaximum](C31.lean#L4817)

```lean
theorem vrMaximum : (1 : Int)-(-1) = 2 ∧ vrSq 0 = 0
```


## Exercise 57.4 · A bad output rule.

Two candidate points have true scalar gradients one and four. The first is measured exactly. The second is measured as zero or eight with equal probability. Compare the expected true squared gradient of the candidate with smaller measured magnitude against choosing the first point every time.

Checked inline · 57. A descent inequality with a useful negative term · PDF code p. 329 · EPUB c57.xhtml · [C31.vrWinner](C31.lean#L4827)

```lean
theorem vrWinner :
    0+8 = 2*4 ∧ 1^2+4^2 = 17 ∧ 17 > 2*1^2
```


## Lemma 58.1 · A uniform error charge.

For positive b and q ≤ b, a bound 4bE ≤ qS implies that the total error is at most one quarter of the total direction energy.

Checked inline · 58. A finite-sum stationarity theorem · PDF code p. 332 · EPUB c58.xhtml · [C31.vrCharge](C31.lean#L4857)

```lean
theorem vrCharge (b q e s : Nat) (h : 0 < b)
    (k : q ≤ b) (a : 4*b*e ≤ q*s) : vrQuarter e s
```

- Checked inside [C31.vrCharge / g](C31.lean#L4859) · `: b*(4*e) ≤ b*s`

## Theorem 58.2 · A closed potential estimate.

In units clearing quarters, suppose 4G+2S ≤ 4B+4E and 4E ≤ S. Then 4G+S ≤ 4B. Hence G ≤ B.

Checked inline · 58. A finite-sum stationarity theorem · PDF code p. 333 · EPUB c58.xhtml · [C31.vrClose](C31.lean#L4874)

```lean
theorem vrClose (g s b e : Nat) (h : 4*g+2*s ≤ 4*b+4*e)
    (a : vrQuarter e s) : 4*g+s ≤ 4*b ∧ g ≤ b
```


## Exercise 58.3 · A budget at a batch boundary.

Take n equal to 10000, b and q equal to 100, and N equal to 301. Compute the exact charged cost. How much would be missed by charging only three anchors and treating the last update as an ordinary difference?

Checked inline · 58. A finite-sum stationarity theorem · PDF code p. 334 · EPUB c58.xhtml · [C31.vrEpochCost](C31.lean#L4889)

```lean
theorem vrEpochCost :
    4*10000+297*200 = 99400 ∧
    3*10000+298*200 = 89600 ∧ 99400-89600 = 9800
```


## Exercise 58.4 · A larger step.

Consider the same proof with b equal to q and η equal to h/L. For which h between zero and one can the negative direction charge pay all the error? Test h equal to three fifths and two thirds.

Checked inline · 58. A finite-sum stationarity theorem · PDF code p. 334 · EPUB c58.xhtml · [C31.vrStepTest](C31.lean#L4901)

```lean
theorem vrStepTest :
    3^2+3*5 ≤ 5^2 ∧ 2^2+2*3 > 3^2
```


## Lemma 59.1 · Independent seeds inject a second variance.

At coincident points two independent balanced offsets of magnitude one give a mean squared difference of two. A paired seed gives zero.

Checked inline · 59. What does a stochastic lower bound measure? · PDF code p. 337 · EPUB c59.xhtml · [C31.vrOracle](C31.lean#L4930)

```lean
theorem vrOracle :
    vrDiffNoise 1 1 + vrDiffNoise 1 (-1) +
      vrDiffNoise (-1) 1 + vrDiffNoise (-1) (-1) = 4*2 ∧
    vrDiffNoise 1 1 + vrDiffNoise (-1) (-1) = 0
```


## Exercise 59.2 · Substitute a growing population.

Let ε = 1/u, n = u² and take u² inner steps. Compare the two terms n and √n times the number of steps for positive integral u.

Checked inline · 59. What does a stochastic lower bound measure? · PDF code p. 339 · EPUB c59.xhtml · [C31.vrCube](C31.lean#L4948)

```lean
theorem vrCube (u : Nat) (h : 1 ≤ u) :
    u*u ≤ u*u*u ∧ u*u+u*u*u ≤ 2*(u*u*u)
```

- Checked inside [C31.vrCube / a](C31.lean#L4950) · `:= Nat.mul_le_mul_left (u*u) h`

## Proposition 59.3 · A family with a fixed mean.

For m positive, give one of m equiprobable outcomes magnitude m and every other outcome zero. The mean is one and the second moment is m.

Checked inline · 59. What does a stochastic lower bound measure? · PDF code p. 340 · EPUB c59.xhtml · [C31.vrRare](C31.lean#L4964)

```lean
theorem vrRare (n : Nat) :
    let xs := (n+1) :: List.replicate n 0
    xs.sum = n+1 ∧ (xs.map (fun x => x*x)).sum = (n+1)*(n+1)
```


## Exercise 59.4 · Probability from a squared guarantee.

Suppose the expected squared gradient is at most ε²/16 with ε positive. Bound the probability of norm greater than ε. For three independent runs what is the chance all three fail this test?

Checked inline · 59. What does a stochastic lower bound measure? · PDF code p. 340 · EPUB c59.xhtml · [C31.vrThreeTrials](C31.lean#L4976)

```lean
theorem vrThreeTrials : 16^3 = 4096 ∧ 16 < 4096
```


## Lemma 60.1 · The dual comparison.

At L equal to one in one dimension the slack of the primal inequality, multiplied by two, agrees with twice the difference between hⱼ and the value of the i-th dual quadratic at gⱼ.

Checked inline · 60. Interpolating an oracle transcript · PDF code p. 343 · EPUB c60.xhtml · [C31.peDual](C31.lean#L5009)

```lean
theorem peDual (x y f g a b : Int) :
    peSlack x y f g a b =
    2*((b*y-g)-(a*x-f)-x*(b-a))-(a-b)*(a-b)
```


## Exercise 60.2 · A false transcript.

A proposed one-smooth convex function has gradient zero at zero and gradient two at one. Could any two recorded values make this possible?

Checked inline · 60. Interpolating an oracle transcript · PDF code p. 344 · EPUB c60.xhtml · [C31.peImpossible](C31.lean#L5029)

```lean
theorem peImpossible (f g : Int) :
    ¬ (0 ≤ peSlack 0 1 f g 0 2 ∧
       0 ≤ peSlack 1 0 g f 2 0)
```


## Proposition 60.3 · Repeated points.

At two identical inputs, satisfying both interpolation inequalities forces the gradient values and function values to coincide.

Checked inline · 60. Interpolating an oracle transcript · PDF code p. 345 · EPUB c60.xhtml · [C31.peRepeat](C31.lean#L5042)

```lean
theorem peRepeat (f g s : Int) (hs : 0 ≤ s)
    (a : 2*(f-g) ≥ s) (b : 2*(g-f) ≥ s) :
    s = 0 ∧ f = g
```


## Exercise 60.4 · A genuinely curved pair.

For the one-dimensional quadratic x²/2 take samples at zero and two. Evaluate both interpolation slacks at smoothness one. Why are both inequalities tight?

Checked inline · 60. Interpolating an oracle transcript · PDF code p. 345 · EPUB c60.xhtml · [C31.peQuadratic](C31.lean#L5054)

```lean
theorem peQuadratic :
    peSlack 2 0 2 0 2 0 = 0 ∧ peSlack 0 2 0 2 0 2 = 0
```


## Lemma 61.1 · The size of a transcript.

With the minimizer included, the number of data points is N+2. The number of ordered inequalities between different data points is (N+2)(N+1).

Checked inline · 61. A worst case as a semidefinite program · PDF code p. 348 · EPUB c61.xhtml · [C31.pePairs](C31.lean#L5080)

```lean
theorem pePairs (n : Nat) :
    peVariables n * (peVariables n - 1) = (n+2)*(n+1)
```


## Exercise 61.2 · Count the scalar variables.

For three steps count independent entries of the symmetric Gram matrix, scalar objective values and ordered interpolation inequalities. Is the radius bound included in the last number?

Checked inline · 61. A worst case as a semidefinite program · PDF code p. 350 · EPUB c61.xhtml · [C31.peThree](C31.lean#L5096)

```lean
theorem peThree :
    peVariables 3 = 5 ∧ (5*6)/2 = 15 ∧ 3+1 = 4 ∧ 5*4 = 20
```


## Proposition 61.3 · Add valid inequalities.

Two nonnegative interpolation slacks multiplied by nonnegative integer weights, plus a nonnegative remainder, cannot yield a negative gap between a bound and a candidate value.

Checked inline · 61. A worst case as a semidefinite program · PDF code p. 351 · EPUB c61.xhtml · [C31.peWitness](C31.lean#L5110)

```lean
theorem peWitness (a b x y r u v : Int) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 ≤ r)
    (e : u-v = a*x+b*y+r) : v ≤ u
```

- Checked inside [C31.peWitness / p](C31.lean#L5113) · `:= Int.mul_nonneg ha hx`
- Checked inside [C31.peWitness / q](C31.lean#L5114) · `:= Int.mul_nonneg hb hy`

## Exercise 61.4 · A sign trap.

A candidate proof ends with a symmetric matrix having diagonal entries one and off-diagonal entries two. All entries are positive. Find a vector showing it cannot be the coefficient matrix of a nonnegative quadratic remainder.

Checked inline · 61. A worst case as a semidefinite program · PDF code p. 351 · EPUB c61.xhtml · [C31.peIndefinite](C31.lean#L5124)

```lean
theorem peIndefinite :
    let x := (1 : Int)
    let y := (-1 : Int)
    x*x+4*x*y+y*y = -2
```


## Lemma 62.1 · The coefficient of the mixed term.

After multiplying the square identity by four, the mixed coefficient left after completing the first square is minus twice the common pure coefficient c(4−c).

Checked inline · 62. A sharp certificate for a long step · PDF code p. 354 · EPUB c62.xhtml · [C31.peMixed](C31.lean#L5161)

```lean
theorem peMixed (c : Int) :
    4*(c*(c-2))-2*(c*c) = -2*peRemainder c
```


## Theorem 62.2 · Two extremizers at one step.

In the normalized unit-radius problem the step 3/2 has worst gap 1/8. A Huber function of width 1/4 and the unit quadratic both attain it.

Checked inline · 62. A sharp certificate for a long step · PDF code p. 355 · EPUB c62.xhtml · [C31.peExtremizers](C31.lean#L5179)

```lean
theorem peExtremizers :
    let huberY := (8 : Int)-3
    let quadY := (8 : Int)-12
    2*2*huberY-2*2 = 16 ∧ quadY*quadY = 16 ∧
    8*16 = 128
```


## Exercise 62.3 · Recover the best scalar step.

Prove that no other nonnegative fixed step gives a smaller worst gap in this model. What additional class of methods would this argument fail to cover?

Checked inline · 62. A sharp certificate for a long step · PDF code p. 356 · EPUB c62.xhtml · [C31.peHalfGrid](C31.lean#L5193)

```lean
theorem peHalfGrid (p : Nat) :
    (p < 3 → 2+2*p < 8) ∧
    (3 < p → 1 < (p-2)*(p-2))
```

- Checked inside [C31.peHalfGrid / t](C31.lean#L5199) · `: 2 ≤ p-2`
- Checked inside [C31.peHalfGrid / e](C31.lean#L5200) · `:= Nat.mul_le_mul t t`

## Exercise 62.4 · Undo the normalization.

For L equal to six and R equal to two, give the step length and worst gap. Verify that the radius enters quadratically.

Checked inline · 62. A sharp certificate for a long step · PDF code p. 356 · EPUB c62.xhtml · [C31.peScale](C31.lean#L5210)

```lean
theorem peScale : 2*6 = 3*4 ∧ 8*3 = 6*2^2
```


## Proposition 63.1 · The iterate stays on the outer branch.

In units of t, if a prefix has used at most total S, its remaining coordinate is at least S+1. The final Huber value has numerator 2S+1 after clearing twice the squared denominator.

Checked inline · 63. Two adversaries for a whole schedule · PDF code p. 358 · EPUB c63.xhtml · [C31.peOuter](C31.lean#L5236)

```lean
theorem peOuter (s p : Nat) (h : p ≤ s) :
    s+1 ≤ pePrefix s p ∧ 2*pePrefix s s - 1 = 2*s+1
```


## Exercise 63.2 · A deceptive unit factor.

Take steps one and three. Check the final polynomial at curvatures one and one half. What does the linear-region lower bound say?

Checked inline · 63. Two adversaries for a whole schedule · PDF code p. 359 · EPUB c63.xhtml · [C31.peUnitFactor](C31.lean#L5253)

```lean
theorem peUnitFactor :
    (1-1 : Int)*(1-3) = 0 ∧
    (2-1 : Int)*(2-3) = -1 ∧
    4*(1+3)+2 = 18 ∧ 18 < 64
```


## Counterexample 63.3 · Commutativity fails on a clipped gradient.

In units of thirds and with threshold one, exchanging the two steps changes the final point from minus one to zero.

Checked inline · 63. Two adversaries for a whole schedule · PDF code p. 361 · EPUB c63.xhtml · [C31.peOrder](C31.lean#L5277)

```lean
theorem peOrder :
    peStep (peStep 3 1 1) 3 1 = -1 ∧
    peStep (peStep 3 3 1) 1 1 = 0
```


## Exercise 63.4 · What survives a permutation?

For two arbitrary integral step parameters and integral curvature verify the invariance of the quadratic product and of the sum. Explain why extending to any finite order needs no new identity.

Checked inline · 63. Two adversaries for a whole schedule · PDF code p. 361 · EPUB c63.xhtml · [C31.pePermutation](C31.lean#L5289)

```lean
theorem pePermutation (a b l : Int) :
    (1-a*l)*(1-b*l) = (1-b*l)*(1-a*l) ∧ a+b = b+a
```


## Lemma 64.1 · A short step controls the next gradient.

Suppose three scalars represent the squared gradient norm, its inner product with the previous gradient and its inner product with the new point. Under the two cocoercivity inequalities, their last two entries sum to at least twice the first.

Checked inline · 64. Order changes the worst case · PDF code p. 364 · EPUB c64.xhtml · [C31.peSecondGradient](C31.lean#L5319)

```lean
theorem peSecondGradient (old s product point : Int)
    (a : old-product ≥ old-2*product+s) (b : point ≥ s) :
    2*s ≤ product+point
```


## Theorem 64.2 · A strict separation.

Under the normalized assumptions, the order (1,3) has worst gap at most 13/24 and the order (3,1) has worst gap at least 16/24.

Checked inline · 64. Order changes the worst case · PDF code p. 365 · EPUB c64.xhtml · [C31.peSeparate](C31.lean#L5336)

```lean
theorem peSeparate (f g r : Int) (a : peBoundShort f g r)
    (b : g ≤ 4) (c : r ≤ 6) :
    f ≤ 13 ∧ f < 16
```


## Exercise 64.3 · Verify the witness on an integer grid.

Use coordinates in thirds and project the gradient onto the interval from −2 to 3 in these units. Check both orders of the two steps on this same objective.

Checked inline · 64. Order changes the worst case · PDF code p. 366 · EPUB c64.xhtml · [C31.peAsymSteps](C31.lean#L5351)

```lean
theorem peAsymSteps :
    peAsym (peAsym 3 3) 1 = -4 ∧
    peAsym (peAsym 3 1) 3 = 0 ∧
    2*2*4-2^2 = 12
```


## Exercise 64.4 · A more general first spike.

Put a step h greater than one first, followed by nonnegative steps with sum S. Construct a lower bound by clipping the derivative above at one and below at minus t. Choose t to keep the remaining trajectory in the outer negative region.

Checked inline · 64. Order changes the worst case · PDF code p. 366 · EPUB c64.xhtml · [C31.peSpike](C31.lean#L5364)

```lean
theorem peSpike (s t : Nat) :
    (2*s+1)*t = s*t+(s+1)*t
```


## Proposition 65.1 · Block length.

Starting with the empty block at level zero, doubling and inserting a central step gives length plus one equal to two raised to the level.

Checked inline · 65. The silver schedule · PDF code p. 369 · EPUB c65.xhtml · [C31.pePower](C31.lean#L5396)

```lean
theorem pePower (k : Nat) : peLength k + 1 = 2^k
```


## Lemma 65.2 · Reversible exact arithmetic.

The two coordinate transformations for ρ and its inverse undo each other on all integer pairs.

Checked inline · 65. The silver schedule · PDF code p. 370 · EPUB c65.xhtml · [C31.peInvert](C31.lean#L5421)

```lean
theorem peInvert (p : Int × Int) :
    peInverse (peSilver p) = p ∧ peSilver (peInverse p) = p
```


## Exercise 65.3 · Seven steps.

Compute ρ cubed, the sum of the first seven step lengths and the final signed scalar multiplier at curvature one.

Checked inline · 65. The silver schedule · PDF code p. 371 · EPUB c65.xhtml · [C31.peSeven](C31.lean#L5434)

```lean
theorem peSeven :
    peSilver (peSilver (peSilver (1,0))) = (7,5) ∧
    peInverse (peInverse (peInverse (1,0))) = (-7,5)
```


## Exercise 65.4 · Read an exponent without a decimal.

Show that p lies strictly between one and three halves using comparisons of ρ squared with four and eight.

Checked inline · 65. The silver schedule · PDF code p. 372 · EPUB c65.xhtml · [C31.peExponent](C31.lean#L5451)

```lean
theorem peExponent : 1^2 < 2^2*2 ∧ 2^2*2 < 5^2
```


## Lemma 66.1 · The exponent at interruption.

The exponent at every first step after a complete block is minus one. At the following completed block it is minus the next level.

Checked inline · 66. A schedule that can be interrupted · PDF code p. 374 · EPUB c66.xhtml · [C31.peInterruption](C31.lean#L5475)

```lean
theorem peInterruption (k : Int) :
    peInterrupted k = -1 ∧ peInterrupted k-k = -(k+1)
```


## Exercise 66.2 · Padding a block.

Take the largest k with 2ᵏ−1 at most N. Prove that the completed block accounts for more than half of N+1 when its length is counted with the initial point.

Checked inline · 66. A schedule that can be interrupted · PDF code p. 375 · EPUB c66.xhtml · [C31.pePadding](C31.lean#L5487)

```lean
theorem pePadding (n k : Nat) (h : n+1 < 2^(k+1)) :
    n+1 < 2*2^k
```


## Proposition 66.3 · The two exponents are distinct.

If p exceeds one then twice p divided by 1+p lies strictly between one and p.

Checked inline · 66. A schedule that can be interrupted · PDF code p. 377 · EPUB c66.xhtml · [C31.peBetween](C31.lean#L5506)

```lean
theorem peBetween (a b : Nat) (h : b < a) (hb : 0 < b) :
    a+b < 2*a ∧ 2*a*b < a*(a+b)
```

- Checked inside [C31.peBetween / e](C31.lean#L5508) · `:= Nat.mul_lt_mul_of_pos_left h (show 0 < a by omega)`

## Exercise 66.4 · A quantifier test.

Suppose a sequence of worst gaps is at least n raised to −(p+δₙ) for infinitely many n, with δₙ tending to zero. Explain why an upper bound K times n raised to −(p+c) for all large n is impossible for any fixed c positive.

Checked inline · 66. A schedule that can be interrupted · PDF code p. 377 · EPUB c66.xhtml · [C31.peRatio](C31.lean#L5519)

```lean
theorem peRatio (k r d : Nat) (a : k < r) (b : 0 < d) :
    k*d < r*d
```


## Proposition 67.1 · Two terminal records.

In units of one eighth for position and derivative and one hundred twenty-eighth for value, the records for those two endpoints are (−4,16,−4) and (5,16,2).

Checked inline · 67. Exact experiments with two changes of curvature · PDF code p. 380 · EPUB c67.xhtml · [C31.peRecords](C31.lean#L5541)

```lean
theorem peRecords :
    (2: Int)*8-3*8 = 2*(-4) ∧ 2*8-3*2 = 2*5 ∧
    2*(-4)*(-4)-(-4)^2 = 16 ∧ 2*5*2-2^2 = 16
```


## Exercise 67.2 · Reverse the ranking.

On the symmetric function record the two trajectories in thirds and their final values in eighteenths. Check both derivatives at the boundaries.

Checked inline · 67. Exact experiments with two changes of curvature · PDF code p. 381 · EPUB c67.xhtml · [C31.peOrderSymmetric](C31.lean#L5562)

```lean
theorem peOrderSymmetric :
    3-peThird 3 = 2 ∧ 2-3*peThird 2 = -1 ∧
    3-3*peThird 3 = 0 ∧ peThird 0 = 0 ∧
    peThird 1 = 1 ∧ peThird (-1) = -1
```


## Exercise 67.3 · Remove a trivial stratum.

Count the equalities left after removing all starts at zero. Compare the new proportion with one sixth.

Checked inline · 67. Exact experiments with two changes of curvature · PDF code p. 382 · EPUB c67.xhtml · [C31.peStrata](C31.lean#L5580)

```lean
theorem peStrata :
    17*7*4*4 = 1904 ∧ 362-7*16 = 250 ∧
    1904-7*16 = 1792 ∧ 6*250 < 1792
```


## Lemma 67.4 · An exact relative scale.

The eighth power of ρ has pair (577,408). The reciprocal has pair (577,−408). Explain how a unit determinant controls cancellation.

Checked inline · 67. Exact experiments with two changes of curvature · PDF code p. 383 · EPUB c67.xhtml · [C31.pePairEight](C31.lean#L5595)

```lean
theorem pePairEight :
    17^2+2*12^2 = 577 ∧ 2*17*12 = 408 ∧
    577^2 = 2*408^2+1
```


## Proposition 68.1 · A smaller radius.

If all n steps belong to the interval from zero to two, T = n+2 is valid. A long step h above two increases the current squared radius by a factor of at most (h−1)².

Checked inline · 68. Turning a numerical bound into a proof · PDF code p. 386 · EPUB c68.xhtml · [C31.peRadius](C31.lean#L5620)

```lean
theorem peRadius (p q : Int) :
    q*q + p*(p-2*q) = (p-q)*(p-q)
```


## Lemma 68.2 · An exact off-diagonal check.

With a symmetric two by two residual having zero diagonal and common off-diagonal entry t, a lower bound for the quadratic form is minus the absolute value of t times the squared norm.

Checked inline · 68. Turning a numerical bound into a proof · PDF code p. 388 · EPUB c68.xhtml · [C31.peOffDiagonal](C31.lean#L5640)

```lean
theorem peOffDiagonal (x y : Int) :
    x*x+y*y+2*x*y = (x+y)*(x+y) ∧
    x*x+y*y-2*x*y = (x-y)*(x-y)
```


## Exercise 68.3 · Cost a repair.

Suppose n = 2 and both steps are at most two. Use millionths as units. Let u be 140000, d be −3, the three components of e be 1, −4 and −8, and the maximum absolute row sum be 5. Give a certified upper value conditional on this residual report being exact.

Checked inline · 68. Turning a numerical bound into a proof · PDF code p. 390 · EPUB c68.xhtml · [C31.peRepair](C31.lean#L5659)

```lean
theorem peRepair (v s r : Int) (hs : 0 ≤ s)
    (hr : -3-6-5*4 ≤ r) (he : 140000-v = s+r) :
    v ≤ 140029
```


## Exercise 68.4 · Separate the orders despite rounding.

Suppose the upper bound 13/24 in Chapter 64 were available only with a nonnegative additive correction ε. How large a correction preserves strict separation from the opposite lower example?

Checked inline · 68. Turning a numerical bound into a proof · PDF code p. 391 · EPUB c68.xhtml · [C31.peSeparation](C31.lean#L5676)

```lean
theorem peSeparation (u v d : Int)
    (h : 8*(u+v) < d) :
    13*d+24*u < 16*d-24*v
```
