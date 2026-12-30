# X12 · Quantum Topology

Working draft. The English statements below include the assumptions. The Lean signatures use the variables declared in the linked source. Each numbered result is followed by its proof or solution and its complete code. Local steps are checked within the enclosing declaration.

[PDF](X12.pdf) · [EPUB](X12.epub) · [Dependencies](axioms.txt)

## Example 1.1 · Calibrate the positive crossing.

In the descending braid just described use tangent (−1,−1) for the underpass and (1,−1) for the overpass. Compute the two possible determinants obtained by exchanging the height information.

Checked inline · 1. What does a crossing remember? · PDF code p. 13 · EPUB c1.xhtml · [X12.knCalibration](X12.lean#L74)

```lean
theorem knCalibration :
    knDet (-1,-1) (1,-1) = 2 ∧
      knDet (1,-1) (-1,-1) = -2
```


## Lemma 1.2 · Changing one datum.

Interchanging the ordered pair of tangents or reversing just one tangent negates the determinant.

Checked inline · 1. What does a crossing remember? · PDF code p. 13 · EPUB c1.xhtml · [X12.knOneChange](X12.lean#L86)

```lean
theorem knOneChange (u v : KnVector) :
    knDet v u = -knDet u v ∧
    knDet (knReverse u) v = -knDet u v ∧
    knDet u (knReverse v) = -knDet u v
```


## Exercise 1.3 · Turn the page.

Check a counterclockwise quarter turn and simultaneous reversal of both arrows. Which operation can come from changing the orientation of a single knot?

Checked inline · 1. What does a crossing remember? · PDF code p. 14 · EPUB c1.xhtml · [X12.knTwoChanges](X12.lean#L101)

```lean
theorem knTwoChanges (u v : KnVector) :
    knDet (knTurn u) (knTurn v) = knDet u v ∧
    knDet (knReverse u) (knReverse v) = knDet u v
```


## Exercise 1.4 · Why interpolation works.

Model a rational interpolation by nonnegative integer weights a and b with positive sum. If the two height gaps are positive integers, show the weighted numerator is positive. What happens if one gap is reversed?

Checked inline · 1. What does a crossing remember? · PDF code p. 15 · EPUB c1.xhtml · [X12.knGap](X12.lean#L120)

```lean
theorem knGap (a b u v : Nat) (h : 0 < a+b)
    (j : 0 < u) (k : 0 < v) :
    0 < a*u+b*v ∧ (1:Int)*1+1*(-1) = 0
```

- Checked inside [X12.knGap / p](X12.lean#L123) · `:= Nat.mul_le_mul_left a j`
- Checked inside [X12.knGap / q](X12.lean#L124) · `:= Nat.mul_le_mul_left b k`

## Theorem 2.1 · Local equality gives global equality.

If a function takes equal values on the endpoints of every forward change, it takes equal values on endpoints connected by a trace.

Checked inline · 2. Which changes of diagram are harmless? · PDF code p. 19 · EPUB c2.xhtml · [X12.knGlobal](X12.lean#L168)

```lean
theorem knGlobal {D R : Type} {step : D → D → Prop}
    (f : D → R) (law : ∀ x y, step x y → f x = f y)
    {x y : D} (p : KnPath step x y) : f x = f y
```


## Exercise 2.2 · The direction of an obstruction.

Under the same local hypothesis show that different readings imply that no trace connects the two records.

Checked inline · 2. Which changes of diagram are harmless? · PDF code p. 19 · EPUB c2.xhtml · [X12.knObstruction](X12.lean#L184)

```lean
theorem knObstruction {D R : Type} {step : D → D → Prop}
    (f : D → R) (law : ∀ x y, step x y → f x = f y)
    (x y : D) (e : f x ≠ f y) : ¬ KnPath step x y
```


## Exercise 2.3 · The logical converse fails.

Give two distinct Boolean records and a function satisfying every local equality for the empty move relation, with equal readings but no connecting trace.

Checked inline · 2. Which changes of diagram are harmless? · PDF code p. 20 · EPUB c2.xhtml · [X12.knWeakTest](X12.lean#L197)

```lean
theorem knWeakTest :
    let step := fun _ _ : Bool => False
    let f := fun _ : Bool => (0:Nat)
    (∀ x y, step x y → f x = f y) ∧ f false = f true ∧
      ¬ KnPath step false true
```


## Lemma 2.4 · A common exterior.

Suppose applying a fixed context to two local records turns every permitted local step into a trace on larger records. Then any invariant on the larger records restricts to an invariant for local traces in that context.

Checked inline · 2. Which changes of diagram are harmless? · PDF code p. 20 · EPUB c2.xhtml · [X12.knContext](X12.lean#L214)

```lean
theorem knContext {D E R : Type} {s : D → D → Prop}
    {t : E → E → Prop} (put : D → E) (f : E → R)
    (lift : ∀ x y, s x y → KnPath t (put x) (put y))
    (law : ∀ x y, t x y → f x = f y)
    {x y : D} (p : KnPath s x y) : f (put x) = f (put y)
```


## Proposition 3.1 · Parity of a signed sum.

If the number p of positive signs and the number n of negative signs add to 2k, their signed sum is twice the integer k−n.

Checked inline · 3. Linking number and writhe · PDF code p. 23 · EPUB c3.xhtml · [X12.knHalfCount](X12.lean#L247)

```lean
theorem knHalfCount (p n k : Nat) (h : p+n = 2*k) :
    knSigned p n = 2*((k:Int)-n)
```


## Exercise 3.2 · Cancel a pair.

Show that adding one sign of each kind leaves the signed reading unchanged. Determine the change on replacing a single positive sign by a negative sign.

Checked inline · 3. Linking number and writhe · PDF code p. 24 · EPUB c3.xhtml · [X12.knChangeSign](X12.lean#L259)

```lean
theorem knChangeSign (p n : Nat) :
    knSigned (p+1) (n+1) = knSigned p n ∧
    knSigned p (n+1) = knSigned (p+1) n - 2
```


## Lemma 3.3 · A single overpassing count.

If the overpassing and underpassing signed totals a and b satisfy the planar cancellation a−b = 0, the total is twice either of them.

Checked inline · 3. Linking number and writhe · PDF code p. 24 · EPUB c3.xhtml · [X12.knOverCount](X12.lean#L272)

```lean
theorem knOverCount (a b : Int) (h : a-b = 0) :
    a+b = 2*a ∧ a+b = 2*b
```


## Exercise 3.4 · One reversal.

A two-component drawing has self-writhes a,b and linking number l. Compute the change in total writhe when only the first orientation is reversed. Specialize to the positive Hopf diagram.

Checked inline · 3. Linking number and writhe · PDF code p. 25 · EPUB c3.xhtml · [X12.knOneReversal](X12.lean#L288)

```lean
theorem knOneReversal (a b l : Int) :
    (a+b-2*l)-(a+b+2*l) = -4*l ∧
    (0: Int)+0-2*1 = -2
```


## Theorem 4.1 · Double every self-crossing.

If p,n are the positive and negative self-crossing counts, the mixed count from the push-off rule is twice the self-writhe.

Checked inline · 4. A narrow ribbon carries an integer · PDF code p. 28 · EPUB c4.xhtml · [X12.knPushOff](X12.lean#L311)

```lean
theorem knPushOff (p n : Nat) :
    knSigned (2*p) (2*n) = 2*knSigned p n
```


## Lemma 4.2 · Compensated curls.

Transferring any signed number of turns from the correction into the drawing preserves the intended framing number.

Checked inline · 4. A narrow ribbon carries an integer · PDF code p. 29 · EPUB c4.xhtml · [X12.knCompensate](X12.lean#L339)

```lean
theorem knCompensate (p : KnRibbon) (k : Int) :
    knFrame (knCurl p k) = knFrame p
```


## Exercise 4.3 · Return to zero correction.

For a pair of integers recording a diagram and its correction, find the unique integer transfer leaving no extra correction. Compute the new drawing number.

Checked inline · 4. A narrow ribbon carries an integer · PDF code p. 30 · EPUB c4.xhtml · [X12.knAbsorb](X12.lean#L352)

```lean
theorem knAbsorb (p : KnRibbon) (k : Int) :
    (knCurl p k).extra = 0 ↔ k = p.extra ∧
      (knCurl p k).drawn = knFrame p
```


## Exercise 4.4 · Compare two ribbon records.

Show that two records have the same intended number precisely when a transfer changes one into the other.

Checked inline · 4. A narrow ribbon carries an integer · PDF code p. 31 · EPUB c4.xhtml · [X12.knRibbonOrbit](X12.lean#L365)

```lean
theorem knRibbonOrbit (p q : KnRibbon) :
    knFrame p = knFrame q ↔ ∃ k, knCurl p k = q
```


## Lemma 5.1 · A boundary check.

Suppose m+n and n+p are both even. Show that the exposed boundary after stacking is also even.

Checked inline · 5. A diagram with ends · PDF code p. 34 · EPUB c5.xhtml · [X12.knBoundary](X12.lean#L406)

```lean
theorem knBoundary (m n p : Nat) (h : ∃ a, m+n = 2*a)
    (k : ∃ b, n+p = 2*b) : ∃ c, m+p = 2*c
```


## Proposition 5.2 · The two crossingless products.

Stacking a vertical box with no circles is an identity on either side. Stacking two plain paired boxes produces one circle and a paired box.

Checked inline · 5. A diagram with ends · PDF code p. 36 · EPUB c5.xhtml · [X12.knSmallStack](X12.lean#L440)

```lean
theorem knSmallStack (x : KnBox) :
    knStack (.vertical,0) x = x ∧
    knStack x (.vertical,0) = x ∧
    knStack (.paired,0) (.paired,0) = (.paired,1)
```


## Exercise 5.3 · Associativity before evaluating circles.

Prove associativity for all three-box stacks in this model, including arbitrary initial counts of circles.

Checked inline · 5. A diagram with ends · PDF code p. 37 · EPUB c5.xhtml · [X12.knAssociative](X12.lean#L454)

```lean
theorem knAssociative (x y z : KnBox) :
    knStack (knStack x y) z = knStack x (knStack y z)
```


## Exercise 5.4 · Cut a closure in a different place.

Prove that closing a stack of two boxes in this model gives the same number of circles after the boxes are exchanged.

Checked inline · 5. A diagram with ends · PDF code p. 37 · EPUB c5.xhtml · [X12.knCyclicLoops](X12.lean#L478)

```lean
theorem knCyclicLoops (x y : KnBox) :
    knLoops (knStack x y) = knLoops (knStack y x)
```


## Proposition 6.1 · Stack by distributivity.

The vertical basis vector acts as a unit on both sides. The paired basis vector squares to d times itself.

Checked inline · 6. Replacing a crossing by a sum · PDF code p. 41 · EPUB c6.xhtml · [X12.knBasis](X12.lean#L522)

```lean
theorem knBasis (d : Int) (p : KnCoeffs) :
    knMul d (1,0) p = p ∧ knMul d p (1,0) = p ∧
    knMul d (0,1) (0,1) = (0,d)
```


## Theorem 6.2 · Three linear combinations.

The coefficient multiplication is associative for every integer d.

Checked inline · 6. Replacing a crossing by a sum · PDF code p. 41 · EPUB c6.xhtml · [X12.knMulAssoc](X12.lean#L535)

```lean
theorem knMulAssoc (d : Int) (p q r : KnCoeffs) :
    knMul d (knMul d p q) r = knMul d p (knMul d q r)
```


## Exercise 6.3 · Close after adding a turn.

Compute the normalized closure of a two-strand coefficient pair multiplied by the paired basis vector. Compare it with the direct closure formula.

Checked inline · 6. Replacing a crossing by a sum · PDF code p. 42 · EPUB c6.xhtml · [X12.knPairedClose](X12.lean#L550)

```lean
theorem knPairedClose (d : Int) (p : KnCoeffs) :
    knClose d (knMul d p (0,1)) = p.1+d*p.2 ∧
    knClose d p = d*p.1+p.2
```


## Exercise 6.4 · Two tests for a coefficient pair.

Suppose both closures vanish. Show that multiplying either coefficient by d²−1 gives zero. When can the tests fail to separate integer pairs?

Checked inline · 6. Replacing a crossing by a sum · PDF code p. 43 · EPUB c6.xhtml · [X12.knTwoClosures](X12.lean#L562)

```lean
theorem knTwoClosures (d x y : Int)
    (h : knClose d (x,y) = 0)
    (k : knClose d (knMul d (x,y) (0,1)) = 0) :
    (d*d-1)*x = 0 ∧ (d*d-1)*y = 0
```

- Checked inside [X12.knTwoClosures / p](X12.lean#L569) · `: d*x = -y`
- Checked inside [X12.knTwoClosures / q](X12.lean#L570) · `: d*y = -x`

## Lemma 7.1 · Size of the expansion.

A complete recurrence tree for n crossings has 2 to the power n leaves, counting repeated contributions separately.

Checked inline · 7. The bracket as a sum over states · PDF code p. 46 · EPUB c7.xhtml · [X12.knLeaves](X12.lean#L615)

```lean
theorem knLeaves (n : Nat) : knStates n = 2^n
```


## Proposition 7.2 · Weights at a branch.

Restoring an A choice shifts both extreme exponents of the remaining state up by one. Restoring a B choice shifts them down by one.

Checked inline · 7. The bracket as a sum over states · PDF code p. 47 · EPUB c7.xhtml · [X12.knBranch](X12.lean#L627)

```lean
theorem knBranch (a b c : Nat) :
    knTop (a+1) b c = knTop a b c + 1 ∧
    knBot (a+1) b c = knBot a b c + 1 ∧
    knTop a (b+1) c = knTop a b c - 1 ∧
    knBot a (b+1) c = knBot a b c - 1
```


## Exercise 7.3 · How wide is a state?

Compute the difference of the extreme exponents for a state with c circles. What happens after adjoining a trivial circle?

Checked inline · 7. The bracket as a sum over states · PDF code p. 48 · EPUB c7.xhtml · [X12.knStateWidth](X12.lean#L645)

```lean
theorem knStateWidth (a b c : Nat) (hc : 0 < c) :
    knTop a b c - knBot a b c = (4*(c-1):Nat) ∧
    knTop a b (c+1) = knTop a b c + 2 ∧
    knBot a b (c+1) = knBot a b c - 2
```


## Exercise 7.4 · A one-crossing diagnostic.

Close a single positive braid crossing on two strands. Find the exponent intervals for its two states. Which extreme disappears?

Checked inline · 7. The bracket as a sum over states · PDF code p. 48 · EPUB c7.xhtml · [X12.knFirstIntervals](X12.lean#L659)

```lean
theorem knFirstIntervals :
    knTop 1 0 2 = 3 ∧ knBot 1 0 2 = -1 ∧
    knTop 0 1 1 = -1 ∧ knBot 0 1 1 = -1
```


## Lemma 8.1 · Composition of weights.

Applying two monomial weights in succession adds their exponents. Translation by zero is the identity.

Checked inline · 8. Two crossings that undo one another · PDF code p. 51 · EPUB c8.xhtml · [X12.knShiftLaw](X12.lean#L697)

```lean
theorem knShiftLaw (a b : Int) (p : KnSeries) :
    knShift a (knShift b p) = knShift (a+b) p ∧
    knShift 0 p = p
```


## Proposition 8.2 · The paired coefficient vanishes.

For any contribution p obtained by gluing the paired shape into the outside, the three paired terms of XY cancel identically.

Checked inline · 8. Two crossings that undo one another · PDF code p. 52 · EPUB c8.xhtml · [X12.knSecondMove](X12.lean#L715)

```lean
theorem knSecondMove (p : KnSeries) (n : Int) :
    knShift 2 p n + knShift (-2) p n + knLoop p n = 0
```


## Exercise 8.3 · Moving a loop past a weight.

Verify that a monomial can be applied either before or after removing a loop, including negative monomial degrees.

Checked inline · 8. Two crossings that undo one another · PDF code p. 53 · EPUB c8.xhtml · [X12.knLoopShift](X12.lean#L729)

```lean
theorem knLoopShift (k : Int) (p : KnSeries) :
    knShift k (knLoop p) = knLoop (knShift k p)
```


## Exercise 8.4 · Detecting a wrong loop weight.

Assume an operator L on coefficient functions makes the sum of the three paired terms vanish for every p and degree. Prove uniqueness of L.

Checked inline · 8. Two crossings that undo one another · PDF code p. 53 · EPUB c8.xhtml · [X12.knForce](X12.lean#L743)

```lean
theorem knForce (L : KnSeries → KnSeries)
    (h : ∀ p n, knShift 2 p n + knShift (-2) p n +
      L p n = 0) :
    L = knLoop
```

- Checked inside [X12.knForce / h₁](X12.lean#L748) · `:= h p n`
- Checked inside [X12.knForce / h₂](X12.lean#L749) · `:= knSecondMove p n`

## Lemma 9.1 · The extra states.

The extra one-letter state, the state selecting the two outside letters and the full three-letter state together give zero.

Checked inline · 9. The third move on three strands · PDF code p. 56 · EPUB c9.xhtml · [X12.knExtra](X12.lean#L792)

```lean
theorem knExtra (p : KnSeries) (n : Int) :
    knShift 1 p n + knShift (-1) (knLoop p) n +
    knShift (-3) p n = 0
```


## Proposition 9.2 · Braid equality in the five coordinates.

The coefficient record of the left side is unchanged when reflected across the two generator positions.

Checked inline · 9. The third move on three strands · PDF code p. 57 · EPUB c9.xhtml · [X12.knThirdMove](X12.lean#L807)

```lean
theorem knThirdMove (p : KnSeries) (n : Int) :
    knReflect (knTriple p n) = knTriple p n
```

- Checked inside [X12.knThirdMove / h](X12.lean#L809) · `:= knExtra p n`

## Exercise 9.3 · First mixed relation.

If XYX = YXY and the crossings are invertible, show XY followed by the inverse of X equals the inverse of Y followed by XY.

Checked inline · 9. The third move on three strands · PDF code p. 58 · EPUB c9.xhtml · [X12.knMixed](X12.lean#L823)

```lean
theorem knMixed {S : Type} (X Y U V : S → S)
    (hx : ∀ z, X (U z) = z) (hy : ∀ z, V (Y z) = z)
    (hb : ∀ z, X (Y (X z)) = Y (X (Y z))) (z : S) :
    X (Y (U z)) = V (X (Y z))
```

- Checked inside [X12.knMixed / h](X12.lean#L827) · `:= congrArg V (hb (U z))`

## Exercise 9.4 · Reverse all three crossings.

Derive the braid relation for the inverse maps. Explain how this and the previous calculation cover the six height orders.

Checked inline · 9. The third move on three strands · PDF code p. 58 · EPUB c9.xhtml · [X12.knInverted](X12.lean#L838)

```lean
theorem knInverted {S : Type} (X Y U V : S → S)
    (hx : ∀ z, X (U z) = z) (hu : ∀ z, U (X z) = z)
    (hy : ∀ z, Y (V z) = z) (hv : ∀ z, V (Y z) = z)
    (hb : ∀ z, X (Y (X z)) = Y (X (Y z))) (z : S) :
    U (V (U z)) = V (U (V z))
```

- Checked inside [X12.knInverted / h](X12.lean#L843) · `:= congrArg (fun a => U (V (U a))) (hb (V (U (V z))))`

## Proposition 10.1 · Twist multipliers.

A positive curl negates the coefficients and translates their support up three degrees. A negative curl negates them and translates down three.

Checked inline · 10. Paying for a twist · PDF code p. 60 · EPUB c10.xhtml · [X12.knCurlRule](X12.lean#L872)

```lean
theorem knCurlRule (p : KnSeries) (n : Int) :
    knPlus p n = -p (n-3) ∧ knMinus p n = -p (n+3)
```


## Theorem 10.2 · Positive correction.

Applying the normalization for writhe w+1 to the positively twisted polynomial gives the old normalization.

Checked inline · 10. Paying for a twist · PDF code p. 62 · EPUB c10.xhtml · [X12.knPayPositive](X12.lean#L901)

```lean
theorem knPayPositive (w : Int) (p : KnSeries) :
    knNormalize (w+1) (knPlus p) = knNormalize w p
```


## Exercise 10.3 · Undo the other kink.

Prove the corresponding identity at writhe w−1, including when w is zero or negative.

Checked inline · 10. Paying for a twist · PDF code p. 63 · EPUB c10.xhtml · [X12.knPayNegative](X12.lean#L915)

```lean
theorem knPayNegative (w : Int) (p : KnSeries) :
    knNormalize (w-1) (knMinus p) = knNormalize w p
```


## Exercise 10.4 · Why a sign is indispensable.

Suppose we translate the positive curl polynomial down three degrees without multiplying by any sign. Find the resulting function. Does translating alone preserve the unknot value?

Checked inline · 10. Paying for a twist · PDF code p. 63 · EPUB c10.xhtml · [X12.knWrongSign](X12.lean#L929)

```lean
theorem knWrongSign (p : KnSeries) :
    knShift (-3) (knPlus p) = fun n => -p n
```


## Lemma 11.1 · The Seifert residue.

The normalized upper degree at the oriented state is congruent to 2(μ−1) modulo four under the component parity condition.

Checked inline · 11. The Jones variable · PDF code p. 65 · EPUB c11.xhtml · [X12.knResidue](X12.lean#L956)

```lean
theorem knResidue (p m s u : Int)
    (h : (s-u-p-m)%2 = 0) :
    (-2*(p-m)+2*(s-1)-2*(u-1))%4 = 0
```


## Lemma 11.2 · Stability under changing a resolution.

An A to B change, accompanied by either allowed change of circle count, preserves the residue of the upper degree.

Checked inline · 11. The Jones variable · PDF code p. 66 · EPUB c11.xhtml · [X12.knSwitchResidue](X12.lean#L968)

```lean
theorem knSwitchResidue (x d : Int) (h : d = 1 ∨ d = -1) :
    (x-2+2*d)%4 = x%4 ∧ (x-2+2*d = x ∨ x-2+2*d = x-4)
```


## Proposition 11.3 · Elimination in the skein relation.

The weighted difference of the two normalized crossing polynomials depends only on the oriented smoothing.

Checked inline · 11. The Jones variable · PDF code p. 67 · EPUB c11.xhtml · [X12.knJonesRelation](X12.lean#L997)

```lean
theorem knJonesRelation (i e : KnSeries) (n : Int) :
    knShift 4 (knCrossP i e) n - knShift (-4) (knCrossM i e) n
    = knShift (-2) i n - knShift 2 i n
```


## Exercise 11.4 · A consistency check for two components.

A proposed two-component answer has exactly two terms, each with coefficient one or minus one. Determine their signs. What if the proposed signs differ?

Checked inline · 11. The Jones variable · PDF code p. 68 · EPUB c11.xhtml · [X12.knTwoSigns](X12.lean#L1016)

```lean
theorem knTwoSigns (a b : Int) (ha : a = 1 ∨ a = -1)
    (hb : b = 1 ∨ b = -1) (h : a+b = -2) :
    a = -1 ∧ b = -1
```


## Lemma 12.1 · Two crossings before closure.

The pair attached to the square of X has vertical term A²p and paired term p−A⁻⁴p.

Checked inline · 12. A Hopf link with both orientations · PDF code p. 71 · EPUB c12.xhtml · [X12.knTwice](X12.lean#L1056)

```lean
theorem knTwice (p : KnSeries) :
    knDouble p = (knShift 2 p,fun n => p n - p (n+4))
```


## Proposition 12.2 · The uncorrected Hopf value.

Closure of the square gives the two-term Laurent polynomial above times the initial factor p.

Checked inline · 12. A Hopf link with both orientations · PDF code p. 72 · EPUB c12.xhtml · [X12.knHopf](X12.lean#L1077)

```lean
theorem knHopf (p : KnSeries) :
    knFinish (knDouble p) = fun n => -p (n-4)-p (n+4)
```


## Exercise 12.3 · Correct the orientation.

Compute V for the two downward strands and verify the specialization at one.

Checked inline · 12. A Hopf link with both orientations · PDF code p. 73 · EPUB c12.xhtml · [X12.knHopfDown](X12.lean#L1092)

```lean
theorem knHopfDown (p : KnSeries) :
    knNormalize 2 (knFinish (knDouble p)) =
      fun n => -p (n+2)-p (n+10)
```


## Exercise 12.4 · Reverse just one component.

Keep the overpasses in place and orient one component oppositely. Compute the change in the Jones polynomial. Compare the answer with the first polynomial at reciprocal t.

Checked inline · 12. A Hopf link with both orientations · PDF code p. 73 · EPUB c12.xhtml · [X12.knHopfReverse](X12.lean#L1107)

```lean
theorem knHopfReverse (p : KnSeries) :
    knNormalize (-2) (knFinish (knDouble p)) =
      knShift 12 (knNormalize 2 (knFinish (knDouble p)))
```


## Lemma 13.1 · Before closing the trefoil.

After three positive crossings the paired coefficient reads the terms at n−1, n+3 and n+7 of the initial scalar, with signs plus, minus, plus.

Checked inline · 13. The positive trefoil · PDF code p. 75 · EPUB c13.xhtml · [X12.knThreePair](X12.lean#L1138)

```lean
theorem knThreePair (p : KnSeries) :
    knThree p =
      (knShift 3 p,fun n => p (n-1)-p (n+3)+p (n+7))
```


## Proposition 13.2 · Closing three crossings.

The uncorrected polynomial has three monomials, with exponent pattern 5, −3, −7.

Checked inline · 13. The positive trefoil · PDF code p. 76 · EPUB c13.xhtml · [X12.knTrefoil](X12.lean#L1157)

```lean
theorem knTrefoil (p : KnSeries) :
    knFinish (knThree p) =
      fun n => -p (n-5)-p (n+3)+p (n+7)
```


## Exercise 13.3 · Two checks on the answer.

Verify the normalization in every degree. Compute the values at one and at minus one.

Checked inline · 13. The positive trefoil · PDF code p. 77 · EPUB c13.xhtml · [X12.knTrefoilNormal](X12.lean#L1176)

```lean
theorem knTrefoilNormal (p : KnSeries) :
    knNormalize 3 (knFinish (knThree p)) =
      fun n => p (n+4)+p (n+12)-p (n+16)
```


## Exercise 13.4 · Predict the next closure.

Compute the bracket of four positive crossings and deduce its Jones exponents.

Checked inline · 13. The positive trefoil · PDF code p. 78 · EPUB c13.xhtml · [X12.knFourth](X12.lean#L1197)

```lean
theorem knFourth (p : KnSeries) :
    knFinish (knNext (knThree p)) =
      fun n => -p (n-6)-p (n+2)+p (n+6)-p (n+10)
```


## Lemma 14.1 · Reflection and local weights.

Reflecting twice is the identity. Reflecting changes the sign of a translation and commutes with the loop weight.

Checked inline · 14. Mirror images and connected sums · PDF code p. 80 · EPUB c14.xhtml · [X12.knReflection](X12.lean#L1233)

```lean
theorem knReflection (k : Int) (p : KnSeries) :
    knMirror (knMirror p) = p ∧
    knMirror (knShift k p) = knShift (-k) (knMirror p) ∧
    knMirror (knLoop p) = knLoop (knMirror p)
```


## Proposition 14.2 · Reflection and the correction.

Normalize the mirrored series with writhe −w. The result equals the mirror of the normalized original.

Checked inline · 14. Mirror images and connected sums · PDF code p. 81 · EPUB c14.xhtml · [X12.knMirrorCorrection](X12.lean#L1257)

```lean
theorem knMirrorCorrection (w : Int) (p : KnSeries) :
    knNormalize (-w) (knMirror p) =
      knMirror (knNormalize w p)
```


## Exercise 14.3 · A single coefficient detects handedness.

Use the positive trefoil to give a chirality obstruction in a single degree.

Checked inline · 14. Mirror images and connected sums · PDF code p. 82 · EPUB c14.xhtml · [X12.knChiral](X12.lean#L1273)

```lean
theorem knChiral :
    let f := knNormalize 3 (knFinish (knThree knScalarOne))
    f (-4) = 1 ∧ knMirror f (-4) = 0
```


## Exercise 14.4 · A reciprocal composite.

Compare the two circle exponents just used. Deduce a reciprocal polynomial built from a pair of chiral knots.

Checked inline · 14. Mirror images and connected sums · PDF code p. 83 · EPUB c14.xhtml · [X12.knJoin](X12.lean#L1290)

```lean
theorem knJoin (c d : Nat) (h : 0 < c) (k : 0 < d) :
    c+d-1 = (c-1)+(d-1)+1 ∧
    (c+d-1)-1 = (c-1)+(d-1)
```


## Proposition 15.1 · The first merger obstructs cancellation.

Consider a state reached from all A by u mergers and v splits. Its upper degree is exactly M−4u. If u is positive it cannot affect the coefficient in degree M.

Checked inline · 15. How extreme degrees survive · PDF code p. 86 · EPUB c15.xhtml · [X12.knMergers](X12.lean#L1320)

```lean
theorem knMergers (n a u v : Int) (h : 0 < u) :
    let d := knUpper (n-2*(u+v)) (a-u+v)
    d = knUpper n a - 4*u ∧ d ≤ knUpper n a - 4
```


## Lemma 15.2 · The tree bound and its defect.

If r of the remaining changes are mergers after the spanning tree, the sum a+b is n+2−2r.

Checked inline · 15. How extreme degrees survive · PDF code p. 87 · EPUB c15.xhtml · [X12.knTree](X12.lean#L1338)

```lean
theorem knTree (a b n r s : Int)
    (h : n = a-1+r+s) (k : b = 1+s-r) :
    a+b = n+2-2*r
```


## Exercise 15.3 · Convert the tree bound into a crossing bound.

Show that any connected diagram with n crossings has Jones span at most n. How much can be subtracted if r extra mergers occur in the tree argument?

Checked inline · 15. How extreme degrees survive · PDF code p. 88 · EPUB c15.xhtml · [X12.knSpanBound](X12.lean#L1350)

```lean
theorem knSpanBound (a b n r top bot : Int)
    (h : a+b = n+2-2*r) (hr : 0 ≤ r)
    (ht : top ≤ knUpper n a) (hb : knLower n b ≤ bot) :
    top-bot ≤ 4*(n-r) ∧ top-bot ≤ 4*n
```


## Exercise 15.4 · Locate a failed hypothesis.

A single positive kink on an unknot has n = 1, a = 2 and b = 1. The tree defect r is zero. Explain the failure of the crossing bound to be sharp.

Checked inline · 15. How extreme degrees survive · PDF code p. 88 · EPUB c15.xhtml · [X12.knKinkBounds](X12.lean#L1365)

```lean
theorem knKinkBounds :
    knUpper 1 2 = 3 ∧ knLower 1 1 = -1 ∧
    knUpper 1 2 - knLower 1 1 = 4
```


## Proposition 16.1 · Counting the regions.

For a connected alternating projection with n crossings and n greater than zero, a+b = n+2.

Checked inline · 16. Why reduced alternating diagrams are economical · PDF code p. 91 · EPUB c16.xhtml · [X12.knRegions](X12.lean#L1390)

```lean
theorem knRegions (n e a b : Int)
    (h : 4*n = 2*e) (k : n-e+a+b = 2) :
    a+b = n+2
```


## Theorem 16.2 · The crossing comparison.

A connected reduced alternating diagram with n crossings has Jones span n. Every connected diagram of the same oriented link has at least n crossings.

Checked inline · 16. Why reduced alternating diagrams are economical · PDF code p. 93 · EPUB c16.xhtml · [X12.knMinimal](X12.lean#L1405)

```lean
theorem knMinimal (n a b k : Int) (h : a+b = n+2)
    (bound : knUpper n a - knLower n b ≤ 4*k) :
    knUpper n a - knLower n b = 4*n ∧ n ≤ k
```


## Exercise 16.3 · Check adequacy directly.

Count its all-A and all-B circles without coloring. Find the degree span.

Checked inline · 16. Why reduced alternating diagrams are economical · PDF code p. 94 · EPUB c16.xhtml · [X12.knFigureEight](X12.lean#L1421)

```lean
theorem knFigureEight :
    knUpper 4 3 = 8 ∧ knLower 4 3 = -8 ∧
    knUpper 4 3 - knLower 4 3 = 4*4
```


## Exercise 16.4 · Comparing with the trefoil.

Could a diagram with only two crossings represent the positive trefoil? Use its actual polynomial to avoid any assumption about reduction.

Checked inline · 16. Why reduced alternating diagrams are economical · PDF code p. 94 · EPUB c16.xhtml · [X12.knTrefoilMinimum](X12.lean#L1433)

```lean
theorem knTrefoilMinimum (k : Nat) (h : 4-1 ≤ k) :
    3 ≤ k ∧ k ≠ 2
```


## Lemma 17.1 · Forgetting the heights.

An adjacent interchange is its own inverse on positions.

Checked inline · 17. Reading a braid one layer at a time · PDF code p. 98 · EPUB c17.xhtml · [X12.knSwapBack](X12.lean#L1467)

```lean
theorem knSwapBack (i x : Nat) :
    knSwap i (knSwap i x) = x
```


## Proposition 17.2 · Endpoint braid relation.

Three successive swaps at positions i, i+1 and i have the same effect as the word with the two indices exchanged.

Checked inline · 17. Reading a braid one layer at a time · PDF code p. 98 · EPUB c17.xhtml · [X12.knSwapThree](X12.lean#L1478)

```lean
theorem knSwapThree (i x : Nat) :
    knSwap i (knSwap (i+1) (knSwap i x)) =
    knSwap (i+1) (knSwap i (knSwap (i+1) x))
```


## Exercise 17.3 · Two independent events.

Check commutation of the endpoint permutations for swaps on disjoint pairs. Explain why the index separation is essential.

Checked inline · 17. Reading a braid one layer at a time · PDF code p. 99 · EPUB c17.xhtml · [X12.knSwapFar](X12.lean#L1490)

```lean
theorem knSwapFar (i j x : Nat) (h : i+1 < j) :
    knSwap i (knSwap j x) = knSwap j (knSwap i x)
```


## Exercise 17.4 · A test for proposed integer gradings.

Suppose a grading assigns integers x and y to neighboring positive generators and extends additively to concatenation. Show that it respects the braid relation exactly when the two assigned integers agree. Give infinitely many pure braids detected by the usual grading.

Checked inline · 17. Reading a braid one layer at a time · PDF code p. 100 · EPUB c17.xhtml · [X12.knAbelian](X12.lean#L1504)

```lean
theorem knAbelian (x y : Int) :
    (x+y+x = y+x+y ↔ x = y) ∧ (2*x = 2*y ↔ x = y)
```


## Lemma 18.1 · A fixed cut gives a conjugation test.

If cyclicity holds, a piece followed in the closure by its inverse can be erased after moving the cut, even if the two pieces were initially at opposite ends.

Checked inline · 18. Closing a braid and changing its index · PDF code p. 103 · EPUB c18.xhtml · [X12.knCutPrinciple](X12.lean#L1536)

```lean
theorem knCutPrinciple {S R : Type} (mul : S → S → S)
    (T : S → R) (assoc : ∀ x y z,
      mul (mul x y) z = mul x (mul y z))
    (cyc : knCyclic mul T) (a b z one : S)
    (cancel : mul b a = one) (unit : mul one z = z) :
    T (mul (mul a z) b) = T z
```


## Proposition 18.2 · Stabilization factors.

For the positive and negative braid stabilizations the two trace identities give the two curl operators.

Checked inline · 18. Closing a braid and changing its index · PDF code p. 104 · EPUB c18.xhtml · [X12.knStabilize](X12.lean#L1554)

```lean
theorem knStabilize (p : KnSeries) (n : Int) :
    knShift 1 (knLoop p) n + knShift (-1) p n = -p (n-3) ∧
    knShift (-1) (knLoop p) n + knShift 1 p n = -p (n+3)
```


## Exercise 18.3 · Construct a Markov invariant.

Given braid evaluations with cyclicity and the preceding stabilization laws, normalize by the exponent sum. Show that either stabilization leaves the result unchanged.

Checked inline · 18. Closing a braid and changing its index · PDF code p. 105 · EPUB c18.xhtml · [X12.knBothStabilizations](X12.lean#L1567)

```lean
theorem knBothStabilizations (w : Int) (p : KnSeries) :
    knNormalize (w+1) (knPlus p) =
    knNormalize (w-1) (knMinus p)
```


## Exercise 18.4 · Try a linear correction on the exponent itself.

Could a nonconstant expression ax+bn in the exponent sum x and strand count n survive both stabilizations?

Checked inline · 18. Closing a braid and changing its index · PDF code p. 105 · EPUB c18.xhtml · [X12.knLinearFailure](X12.lean#L1579)

```lean
theorem knLinearFailure (a b : Int)
    (hp : a+b = 0) (hm : -a+b = 0) :
    a = 0 ∧ b = 0
```


## Lemma 19.1 · An inverse in both directions.

The second input can be recovered from the two outputs, and decoding arbitrary outputs gives inputs with precisely the stated new first color.

Checked inline · 19. The Burau representation on a row of colors · PDF code p. 108 · EPUB c19.xhtml · [X12.knDecoding](X12.lean#L1611)

```lean
theorem knDecoding (x y : KnSeries) :
    knUnmix (knMix x y) x = y ∧ knMix y (knUnmix x y) = x
```


## Proposition 19.2 · Burau braid equation.

Mixing distributes over another mixing with the same initial color in the displayed sense.

Checked inline · 19. The Burau representation on a row of colors · PDF code p. 109 · EPUB c19.xhtml · [X12.knBurauBraid](X12.lean#L1633)

```lean
theorem knBurauBraid (x y z : KnSeries) :
    knMix (knMix x y) (knMix x z) =
    knMix x (knMix y z)
```


## Exercise 19.3 · Test the constant direction.

Show that equal input colors give equal output colors. Compute the induced action on a two-strand difference x−y.

Checked inline · 19. The Burau representation on a row of colors · PDF code p. 110 · EPUB c19.xhtml · [X12.knReduced](X12.lean#L1650)

```lean
theorem knReduced (x y : KnSeries) :
    knMix x x = x ∧
    ∀ n, knMix x y n - x n = -(x (n+4)-y (n+4))
```


## Exercise 19.4 · Translating the entire column.

Check directly that adding a common color to every strand changes no output differences.

Checked inline · 19. The Burau representation on a row of colors · PDF code p. 111 · EPUB c19.xhtml · [X12.knTranslate](X12.lean#L1667)

```lean
theorem knTranslate (x y h : KnSeries) :
    knMix (fun i => x i + h i) (fun i => y i + h i) =
      fun i => knMix x y i + h i
```


## Lemma 20.1 · The paired direction.

Left multiplication by the rescaled generator acts by −q⁻¹ on the paired direction.

Checked inline · 20. Two routes to a Hecke relation · PDF code p. 114 · EPUB c20.xhtml · [X12.knGRoot](X12.lean#L1708)

```lean
theorem knGRoot (p : KnSeries) :
    knGPaired p = fun n => -p (n+2)
```


## Proposition 20.2 · The local inverse.

In the planar model g has inverse q⁻¹·1+e. The paired coefficient in the product is zero at every Laurent degree.

Checked inline · 20. Two routes to a Hecke relation · PDF code p. 114 · EPUB c20.xhtml · [X12.knGInverse](X12.lean#L1721)

```lean
theorem knGInverse (p : KnSeries) (n : Int) :
    knShift 2 (knShift (-2) p) n = p n ∧
    knGPaired p n + knShift (-2) p n = 0
```


## Exercise 20.3 · Verify the unscaled matrix relation.

Compute the result of applying the Burau transformation twice to (x,y). Show that both entries agree with the indicated linear combination of the original and once-transformed entries.

Checked inline · 20. Two routes to a Hecke relation · PDF code p. 115 · EPUB c20.xhtml · [X12.knBurauQuadratic](X12.lean#L1739)

```lean
theorem knBurauQuadratic (x y : KnSeries) (n : Int) :
    let u := knMix x y
    knMix u x n = u n - u (n+4) + x (n+4) ∧
    u n = x n - x (n+4) + y (n+4)
```


## Exercise 20.4 · Identify the Hecke normalization.

Check the rescaled identity g² = (q−q⁻¹)g+1 coefficient by coefficient in the two positions.

Checked inline · 20. Two routes to a Hecke relation · PDF code p. 116 · EPUB c20.xhtml · [X12.knBurauHecke](X12.lean#L1760)

```lean
theorem knBurauHecke (x y : KnSeries) (n : Int) :
    let z := knGBurau x y
    let w := knGBurau z.1 z.2
    w.1 n = z.1 (n-2)-z.1 (n+2)+x n ∧
    w.2 n = z.2 (n-2)-z.2 (n+2)+y n
```


## Lemma 21.1 · An innermost arc.

Removing an adjacent opening and closing at the start of a word does not change the final state, whatever the initial height.

Checked inline · 21. What remains after resolving a tangle? · PDF code p. 120 · EPUB c21.xhtml · [X12.ribShortArc](X12.lean#L1812)

```lean
theorem ribShortArc (h : Nat) (w : List Bool) :
    ribRead h (true :: false :: w) = ribRead h w
```


## Proposition 21.2 · Joining two traversals.

Reading a concatenation from a given height agrees with reading the first word and, if successful, continuing with the second from the returned height.

Checked inline · 21. What remains after resolving a tangle? · PDF code p. 120 · EPUB c21.xhtml · [X12.ribReadAppend](X12.lean#L1823)

```lean
theorem ribReadAppend (u v : List Bool) (h : Nat) :
    ribRead h (u ++ v) =
      (ribRead h u).bind (fun k => ribRead k v)
```


## Exercise 21.3 · Juxtaposing balanced intervals.

If two consecutive intervals of endpoints each admit a matching recorded by a balanced word, show that the concatenated word is balanced.

Checked inline · 21. What remains after resolving a tangle? · PDF code p. 121 · EPUB c21.xhtml · [X12.ribConcat](X12.lean#L1843)

```lean
theorem ribConcat (u v : List Bool)
    (a : RibBalanced u) (b : RibBalanced v) :
    RibBalanced (u ++ v)
```


## Exercise 21.4 · Four endpoints.

Classify the balanced words of length four. Which tempting third pairing of four points around a disk is missing?

Checked inline · 21. What remains after resolving a tangle? · PDF code p. 121 · EPUB c21.xhtml · [X12.ribFour](X12.lean#L1857)

```lean
theorem ribFour (a b c d : Bool) :
    RibBalanced [a,b,c,d] ↔
      [a,b,c,d] = [true,false,true,false] ∨
      [a,b,c,d] = [true,true,false,false]
```


## Proposition 22.1 · Counting both seams.

The product of the one-through records is associative, including the count of circles removed.

Checked inline · 22. The Temperley–Lieb algebra · PDF code p. 124 · EPUB c22.xhtml · [X12.ribJoinAssoc](X12.lean#L1902)

```lean
theorem ribJoinAssoc (p q r : RibThree) :
    ribJoin (ribJoin p q) r = ribJoin p (ribJoin q r)
```


## Lemma 22.2 · One circle and no circles.

The square of a generator has the same boundary data and one new circle. In a three-letter alternating product beginning and ending with that generator there are no new circles and the original generator returns.

Checked inline · 22. The Temperley–Lieb algebra · PDF code p. 125 · EPUB c22.xhtml · [X12.ribSeams](X12.lean#L1914)

```lean
theorem ribSeams (i : Bool) :
    ribJoin (ribTurn i) (ribTurn i) = ⟨i,i,1⟩ ∧
    ribJoin (ribTurn i) (ribJoin (ribTurn (!i)) (ribTurn i)) =
      ribTurn i
```


## Exercise 22.3 · A noncommuting pair.

Show that products of the two different generators in opposite orders have different top data and therefore different records.

Checked inline · 22. The Temperley–Lieb algebra · PDF code p. 125 · EPUB c22.xhtml · [X12.ribDistinct](X12.lean#L1927)

```lean
theorem ribDistinct :
    (ribJoin (ribTurn false) (ribTurn true)).top ≠
      (ribJoin (ribTurn true) (ribTurn false)).top ∧
    ribJoin (ribTurn false) (ribTurn true) ≠
      ribJoin (ribTurn true) (ribTurn false)
```


## Exercise 22.4 · Closure of the small ideal.

In the three-point records, show that every product can be obtained by choosing a left generator for the top position and a right generator for the bottom, with suitable accumulated circles. In particular factor every bare one-through record into two generators with a possible special case for equal positions.

Checked inline · 22. The Temperley–Lieb algebra · PDF code p. 126 · EPUB c22.xhtml · [X12.ribFactorThree](X12.lean#L1944)

```lean
theorem ribFactorThree (i j : Bool) :
    (⟨i,j,0⟩ : RibThree) = if i = j then ribTurn i
      else ribJoin (ribTurn i) (ribTurn j)
```


## Lemma 23.1 · The inverse test.

A two-crossing cancellation with exchanged weights gives the straight diagram exactly if ab = 1 and a² + b² + δab = 0.

Checked inline · 23. A crossing from two diagrams · PDF code p. 128 · EPUB c23.xhtml · [X12.ribInverseTest](X12.lean#L1969)

```lean
theorem ribInverseTest (a b δ : Int) :
    ribPair δ (a,b) (b,a) = (1,0) ↔
      a*b = 1 ∧ a*a+b*b+δ*(a*b) = 0
```


## Proposition 23.2 · The braid defect.

The coefficient of e in the first product minus its coefficient in the exchanged product is b(a² + b² + δab). The coefficient of f is its negative. Thus the two-crossing equations imply the adjacent braid relation.

Checked inline · 23. A crossing from two diagrams · PDF code p. 129 · EPUB c23.xhtml · [X12.ribBraidDefect](X12.lean#L1984)

```lean
theorem ribBraidDefect (a b δ : Int) :
    a*a*b+a*a*b+a*b*b*δ+b*b*b-a*a*b =
      b*(a*a+b*b+δ*(a*b))
```

- Checked inside [X12.ribBraidDefect / h](X12.lean#L1987) · `: a*b*b*δ = b*(δ*(a*b))`
- Checked inside [X12.ribBraidDefect / g](X12.lean#L1988) · `: b*b*b = b*(b*b)`
- Checked inside [X12.ribBraidDefect / k](X12.lean#L1989) · `: a*a*b = b*(a*a)`

## Exercise 23.3 · A character by stacking.

Show that right multiplication of a pair (a,b) by the turn is (0,a+δb). Deduce the value of a positive braid on that sector.

Checked inline · 23. A crossing from two diagrams · PDF code p. 131 · EPUB c23.xhtml · [X12.ribOnTurn](X12.lean#L2005)

```lean
theorem ribOnTurn (δ a b : Int) :
    ribPair δ (a,b) (0,1) = (0,a+δ*b)
```


## Exercise 23.4 · A repeated eigenvalue.

Determine the kernel of simultaneous evaluation at 0 and δ when δ vanishes. Does this force the turn itself to vanish?

Checked inline · 23. A crossing from two diagrams · PDF code p. 131 · EPUB c23.xhtml · [X12.ribNilpotent](X12.lean#L2016)

```lean
theorem ribNilpotent :
    (∀ b : Int, ribPair 0 (0,b) (0,b) = (0,0)) ∧
    ((0,1) : Int × Int) ≠ (0,0)
```


## Proposition 24.1 · Cyclicity.

For arbitrary endomorphisms on n positions, tₙ(xy) = tₙ(yx). In the three-position records even the number of circles agrees before specializing δ.

Checked inline · 24. Closing the tower · PDF code p. 134 · EPUB c24.xhtml · [X12.ribCyclicThree](X12.lean#L2048)

```lean
theorem ribCyclicThree (p q : RibThree) :
    ribClosedThree (ribJoin p q) =
      ribClosedThree (ribJoin q p)
```


## Lemma 24.2 · Last-strand rules.

One has tₙ₊₁(ι(x)) = δtₙ(x), and for n positive, tₙ₊₁(ι(x)eₙ) = tₙ(x). In particular closing a two-strand pair gives δ times the linear combination aδ + b.

Checked inline · 24. Closing the tower · PDF code p. 135 · EPUB c24.xhtml · [X12.ribLastRules](X12.lean#L2068)

```lean
theorem ribLastRules (a b δ : Int) :
    ribClosePair δ (a,b) = (a*δ+b)*δ
```


## Exercise 24.3 · Remove the extra smoothing.

Assuming uv = 1 and δ = −u²−v², simplify uδ + v. Explain why the term v disappears.

Checked inline · 24. Closing the tower · PDF code p. 136 · EPUB c24.xhtml · [X12.ribStabilization](X12.lean#L2084)

```lean
theorem ribStabilization (u v : Int) (h : u*v = 1) :
    u*(-(u*u)-v*v)+v = -(u*(u*u))
```


## Exercise 24.4 · A normalization independent of strand count.

Establish that δ⁻¹(−A³)⁻ʷ tₙ(B(β)) is unchanged by both stabilizations and conjugation.

Checked inline · 24. Closing the tower · PDF code p. 136 · EPUB c24.xhtml · [X12.ribFramingCancel](X12.lean#L2096)

```lean
theorem ribFramingCancel (r w s : Int) :
    r+s-(w+s) = r-w
```


## Proposition 25.1 · A conditional trace.

For a and b as above, Eₙ(ι(a)xι(b)) = a Eₙ(x)b. Also Eₙ(ι(a)) = δa and Eₙ(eₙ₋₁) = 1 when n is at least two. On two positions E₂(u,v) = δu + v.

Checked inline · 25. Partial closure and invisible diagrams · PDF code p. 138 · EPUB c25.xhtml · [X12.ribPullBands](X12.lean#L2113)

```lean
theorem ribPullBands (a b u v δ : Int) :
    δ*(a*u*b)+a*v*b = a*(δ*u+v)*b
```


## Lemma 25.2 · The first Gram matrix.

In the ordered two-position basis the Gram matrix has rows (δ²,δ) and (δ,δ²). Its determinant is δ²(δ²−1). Over a field the form is nonsingular exactly when δ is different from 0, 1 and −1.

Checked inline · 25. Partial closure and invisible diagrams · PDF code p. 140 · EPUB c25.xhtml · [X12.ribGram](X12.lean#L2131)

```lean
theorem ribGram (δ : Int) :
    δ*δ*(δ*δ)-δ*δ = δ*δ*(δ*δ-1)
```


## Exercise 25.3 · Detect all invisible pairs.

At δ = 1 characterize the pairs (a,b) pairing to zero with every (c,d).

Checked inline · 25. Partial closure and invisible diagrams · PDF code p. 141 · EPUB c25.xhtml · [X12.ribInvisible](X12.lean#L2145)

```lean
theorem ribInvisible (a b : Int) :
    (∀ c d : Int, ribClosePair 1 (ribPair 1 (a,b) (c,d)) = 0)
      ↔ a+b = 0
```

- Checked inside [X12.ribInvisible / g](X12.lean#L2152) · `:= congrArg (fun z : Int => z*(c+d)) h`

## Exercise 25.4 · Why test against every partner?

At δ = 2 find a nonzero pair of trace zero whose product with e has nonzero trace.

Checked inline · 25. Partial closure and invisible diagrams · PDF code p. 141 · EPUB c25.xhtml · [X12.ribTraceWitness](X12.lean#L2164)

```lean
theorem ribTraceWitness :
    ribClosePair 2 (1,-2) = 0 ∧
    ribClosePair 2 (ribPair 2 (1,-2) (0,1)) = -6
```


## Lemma 26.1 · A formula without division.

The numerator N = δ·1−e annihilates the turn on both sides and satisfies N² = δN. Its closure is δ³−δ.

Checked inline · 26. The projector that kills every turn · PDF code p. 143 · EPUB c26.xhtml · [X12.ribNumerator](X12.lean#L2183)

```lean
theorem ribNumerator (δ : Int) :
    ribPair δ (δ,-1) (0,1) = (0,0) ∧
    ribPair δ (0,1) (δ,-1) = (0,0) ∧
    ribPair δ (δ,-1) (δ,-1) = (δ*δ,-δ) ∧
    ribClosePair δ (δ,-1) = δ*(δ*δ)-δ
```


## Proposition 26.2 · Uniqueness by absorption.

Such a projector is unique, central and idempotent when δ is invertible. The uniqueness argument works in any multiplication with the corresponding absorption equations.

Checked inline · 26. The projector that kills every turn · PDF code p. 144 · EPUB c26.xhtml · [X12.ribUnique](X12.lean#L2203)

```lean
theorem ribUnique {D : Type} (mul : D → D → D) (p r : D)
    (h : mul p r = p) (k : mul p r = r) : p = r :=
  h.symm.trans k
```


## Exercise 26.3 · A redundant inner box.

In an associative multiplication let p absorb g on the right and let g absorb h on the right. Show that p absorbs h as well. Interpret this for a chain of nested blocks.

Checked inline · 26. The projector that kills every turn · PDF code p. 146 · EPUB c26.xhtml · [X12.ribNested](X12.lean#L2219)

```lean
theorem ribNested {D : Type} (m : D → D → D)
    (a : ∀ x y z, m (m x y) z = m x (m y z))
    (p g h : D) (u : m p g = p) (v : m g h = g) :
    m p h = p
```


## Exercise 26.4 · The missing projector.

Show directly over the integers that at δ = 0 no pair with straight coefficient one annihilates the turn. Can one repair this by replacing the coefficient ring by a field with δ still zero?

Checked inline · 26. The projector that kills every turn · PDF code p. 146 · EPUB c26.xhtml · [X12.ribNoProjection](X12.lean#L2235)

```lean
theorem ribNoProjection (b : Int) :
    ribPair 0 (1,b) (0,1) ≠ (0,0)
```


## Lemma 27.1 · Eliminate the sandwich.

With this notation he = rge, eh = reg and h² = rh. Abstractly the first reduction needs only associativity, central scalar action, gp = g and the sandwich formula.

Checked inline · 27. The Jones–Wenzl recursion · PDF code p. 148 · EPUB c27.xhtml · [X12.ribSandwich](X12.lean#L2262)

```lean
theorem ribSandwich {D : Type} (m : D → D → D) (R : D → D)
    (a : ∀ x y z, m (m x y) z = m x (m y z))
    (s : ∀ x y, m x (R y) = R (m x y))
    (g e p : D) (b : m g p = g)
    (k : m e (m g e) = R (m p e)) :
    m (m (m g e) g) e = R (m g e)
```


## Proposition 27.2 · Propagation of the trace.

The induction closes with Eₙ₊₁(fₙ₊₁) = (dₙ₊₁/dₙ) fₙ. The full trace is tₙ(fₙ) = dₙ for every n.

Checked inline · 27. The Jones–Wenzl recursion · PDF code p. 150 · EPUB c27.xhtml · [X12.ribTraceStep](X12.lean#L2280)

```lean
theorem ribTraceStep (δ : Int) (j : Nat) :
    ribDim δ (j+2) + ribDim δ j = δ * ribDim δ (j+1)
```


## Exercise 27.3 · Adjacent traces cannot both vanish.

Show that dₙ₊₁² − dₙ dₙ₊₂ = 1. Use this to exclude simultaneous zeros in any field.

Checked inline · 27. The Jones–Wenzl recursion · PDF code p. 151 · EPUB c27.xhtml · [X12.ribAdjacent](X12.lean#L2299)

```lean
theorem ribAdjacent (δ : Int) (n : Nat) :
    ribDim δ (n+1) * ribDim δ (n+1) -
      ribDim δ n * ribDim δ (n+2) = 1
```

- Checked inside [X12.ribAdjacent / h](X12.lean#L2310) · `: c*c = b*(δ*c)-a*c`

## Exercise 27.4 · The classical value.

Compute dₙ at δ = −2 and identify where the sign originates.

Checked inline · 27. The Jones–Wenzl recursion · PDF code p. 152 · EPUB c27.xhtml · [X12.ribClassical](X12.lean#L2326)

```lean
theorem ribClassical (n : Nat) :
    ribDim (-2) n = (-1 : Int)^n * ((n : Int)+1)
```


## Lemma 28.1 · Corners compose.

The composite of two maps satisfying the corner conditions again satisfies those conditions.

Checked inline · 28. Splitting a cable into colors · PDF code p. 155 · EPUB c28.xhtml · [X12.ribCorner](X12.lean#L2360)

```lean
theorem ribCorner {D : Type} (m : D → D → D)
    (a : ∀ x y z, m (m x y) z = m x (m y z))
    (s v u p : D) (h : m s v = v) (k : m u p = u) :
    m (m s (m v u)) p = m v u
```


## Proposition 28.2 · Fundamental fusion.

There is an isomorphism Pₙ ⊗ P₁ ≅ Pₙ₊₁ ⊕ Pₙ₋₁ for n positive, and P₀ ⊗ P₁ ≅ P₁.

Checked inline · 28. Splitting a cable into colors · PDF code p. 156 · EPUB c28.xhtml · [X12.ribRetract](X12.lean#L2378)

```lean
theorem ribRetract {D : Type} (m : D → D → D)
    (a : ∀ x y z, m (m x y) z = m x (m y z))
    (i j p : D) (h : m j i = p) (k : m i p = i) :
    m (m i j) (m i j) = m i j
```


## Exercise 28.3 · Four strands.

Compute the multiplicities of colors 0,2 and 4. Recover the dimension of the four-strand endomorphism algebra.

Checked inline · 28. Splitting a cable into colors · PDF code p. 158 · EPUB c28.xhtml · [X12.ribWalkFour](X12.lean#L2402)

```lean
theorem ribWalkFour :
    ribWalk 4 0 = 2 ∧ ribWalk 4 2 = 3 ∧ ribWalk 4 4 = 1 ∧
    ribWalk 4 0 ^ 2 + ribWalk 4 2 ^ 2 + ribWalk 4 4 ^ 2 =
      14
```


## Exercise 28.4 · A support bound.

Prove that a color larger than the number of strands has zero multiplicity.

Checked inline · 28. Splitting a cable into colors · PDF code p. 158 · EPUB c28.xhtml · [X12.ribWalkBound](X12.lean#L2414)

```lean
theorem ribWalkBound (m j : Nat) (h : m < j) :
    ribWalk m j = 0
```


## Proposition 29.1 · Annular recursion.

The patterns satisfy S₀ = 1, S₁ = z and Sₙ₊₁ = zSₙ − Sₙ₋₁ for n positive. Each has leading term zⁿ.

Checked inline · 29. The annulus and the colored Jones polynomial · PDF code p. 160 · EPUB c29.xhtml · [X12.ribAnnularStep](X12.lean#L2440)

```lean
theorem ribAnnularStep (z : Int) (n : Nat) :
    z * ribDim z (n+1) =
      ribDim z (n+2) + ribDim z n :=
  (ribTraceStep z n).symm
```


## Lemma 29.2 · Trivial companion.

On the zero-framed unknot, L sends Sₙ to dₙ. In particular its value on the fourth color is δ⁴−3δ²+1.

Checked inline · 29. The annulus and the colored Jones polynomial · PDF code p. 162 · EPUB c29.xhtml · [X12.ribFourth](X12.lean#L2457)

```lean
theorem ribFourth (z : Int) :
    ribDim z 4 = z*(z*(z*z))-3*(z*z)+1
```


## Exercise 29.3 · Distinguish two wrong shortcuts.

For a linear functional with values 1,3,4,10 on 1,z,z²,z³, evaluate S₂ and S₃. Compare with substitution of the single number 3.

Checked inline · 29. The annulus and the colored Jones polynomial · PDF code p. 163 · EPUB c29.xhtml · [X12.ribSatelliteTest](X12.lean#L2474)

```lean
theorem ribSatelliteTest :
    (4 : Int)-1 = 3 ∧ (10 : Int)-2*3 = 4 ∧
    ribDim 3 2 = 8 ∧ ribDim 3 3 = 21
```


## Exercise 29.4 · Parity of the cable expansion.

Prove that replacing z by −z multiplies Sₙ by (−1)ⁿ. What does this say about the parallels needed for odd colors?

Checked inline · 29. The annulus and the colored Jones polynomial · PDF code p. 164 · EPUB c29.xhtml · [X12.ribParity](X12.lean#L2486)

```lean
theorem ribParity (z : Int) (n : Nat) :
    ribDim (-z) n = (-1 : Int)^n * ribDim z n
```


## Proposition 30.1 · Twist on a color.

In the bracket ribbon structure the twist on Pₙ is θₙ = (−1)ⁿ Aⁿ⁽ⁿ⁺²⁾. In particular θ₀ = 1, θ₁ = −A³ and θ₂ = A⁸.

Checked inline · 30. Twists, framings and channel eigenvalues · PDF code p. 166 · EPUB c30.xhtml · [X12.ribTwCount](X12.lean#L2524)

```lean
theorem ribTwCount (n : Int) :
    3*n+(n*n-n) = ribTw n
```


## Lemma 30.2 · Two eigenvalues for one neighboring strand.

For n positive the double exchange of Pₙ with P₁ acts by A to the powers 2n and −2n−4 on the upper and lower summands, respectively.

Checked inline · 30. Twists, framings and channel eigenvalues · PDF code p. 168 · EPUB c30.xhtml · [X12.ribTwoChannels](X12.lean#L2542)

```lean
theorem ribTwoChannels (n : Int) :
    ribTw (n+1)-ribTw n-ribTw 1 = 2*n ∧
    ribTw (n-1)-ribTw n-ribTw 1 = -2*n-4
```


## Exercise 30.3 · Powers of the two-strand braid.

Determine the unnormalized closure of σ₁ raised to any integer m. Check the cases m = 0 and m = 1.

Checked inline · 30. Twists, framings and channel eigenvalues · PDF code p. 169 · EPUB c30.xhtml · [X12.ribTopEigen](X12.lean#L2559)

```lean
theorem ribTopEigen (a b δ : Int) :
    ribPair δ (a,b) (δ,-1) = (a*δ,-a)
```


## Exercise 30.4 · Adjacent channels of a larger cable.

If c and c−2 occur in the same tensor product, compute the ratio of their double-braiding eigenvalues.

Checked inline · 30. Twists, framings and channel eigenvalues · PDF code p. 169 · EPUB c30.xhtml · [X12.ribChannelRatio](X12.lean#L2571)

```lean
theorem ribChannelRatio (c : Int) :
    ribTw c - ribTw (c-2) = 4*c
```


## Lemma 31.1 · The fundamental meridian.

Write H(m,n) for the unnormalized Hopf evaluation. Then H(1,n) = −(qⁿ⁺¹ + q⁻⁽ⁿ⁺¹⁾) dₙ.

Checked inline · 31. Evaluating a colored Hopf link · PDF code p. 171 · EPUB c31.xhtml · [X12.ribMeridianExp](X12.lean#L2596)

```lean
theorem ribMeridianExp (n : Int) :
    n+(n+2) = 2*(n+1) ∧ n-(n+2) = -n-2+n ∧
    -n-2-n = -2*(n+1)
```


## Proposition 31.2 · Hopf formula.

One has H(m,n) = (−1)ᵐ⁺ⁿ Q((m+1)(n+1)). In particular the result is symmetric in the two colors.

Checked inline · 31. Evaluating a colored Hopf link · PDF code p. 173 · EPUB c31.xhtml · [X12.ribHopfSymmetry](X12.lean#L2619)

```lean
theorem ribHopfSymmetry (m n : Nat) :
    ribHopfIndex m n = ribHopfIndex n m
```


## Exercise 31.3 · A satellite with two meridians.

For fixed n, express H(2,n)dₙ through H(1,n) and dₙ. Explain the extra subtraction.

Checked inline · 31. Evaluating a colored Hopf link · PDF code p. 174 · EPUB c31.xhtml · [X12.ribDoubleMeridian](X12.lean#L2634)

```lean
theorem ribDoubleMeridian (x d : Int) :
    ((x*x-1)*d)*d = (x*d)*(x*d)-d*d
```


## Exercise 31.4 · First vanishing at level two.

Suppose q is a primitive eighth root with q⁴ = −1. Which entries of the Hopf table for colors 0,1,2 vanish?

Checked inline · 31. Evaluating a colored Hopf link · PDF code p. 174 · EPUB c31.xhtml · [X12.ribLevelTwoZero](X12.lean#L2647)

```lean
theorem ribLevelTwoZero (m n : Fin 3) :
    (4 ∣ (m.val+1)*(n.val+1)) ↔ m.val = 1 ∧ n.val = 1
```


## Lemma 32.1 · Rescaling the bends.

If the cup is multiplied by u and the cap by v with uv = 1 in the scalar field, both snake equations persist. Rescaling only the cup by a scalar different from one cannot preserve an identity on a nonzero object.

Checked inline · 32. Bending an arrow · PDF code p. 177 · EPUB c32.xhtml · [X12.ribBendScale](X12.lean#L2674)

```lean
theorem ribBendScale (u v x : Int) (h : u*v = 1) :
    u*(v*x) = x ∧ v*(u*x) = x
```


## Proposition 32.2 · A reversible change of boundary.

The transformations B and C are inverse bijections on these Hom sets. In particular a map out of U ⊗ X is determined by its bend.

Checked inline · 32. Bending an arrow · PDF code p. 178 · EPUB c32.xhtml · [X12.ribBendInjective](X12.lean#L2689)

```lean
theorem ribBendInjective {U V : Type} (b : U → V) (c : V → U)
    (h : ∀ x, c (b x) = x) (x y : U) (k : b x = b y) :
    x = y
```


## Exercise 32.3 · Duals as precomposition.

Verify contravariance for ordinary linear functionals by evaluating on a vector. Identify exactly where linearity is needed.

Checked inline · 32. Bending an arrow · PDF code p. 180 · EPUB c32.xhtml · [X12.ribPullFunctional](X12.lean#L2707)

```lean
theorem ribPullFunctional {X Y Z K : Type}
    (f : X → Y) (g : Y → Z) (φ : Z → K) :
    φ ∘ (g ∘ f) = (φ ∘ g) ∘ f
```


## Exercise 32.4 · The danger of an upside-down matrix.

On a two-dimensional space choose a cup with coefficient matrix U having rows (0,a) and (b,0). Take a cap with rows (0,c) and (d,0). Find the snake equations and compute the closed circle.

Checked inline · 32. Bending an arrow · PDF code p. 180 · EPUB c32.xhtml · [X12.ribReverseSnake](X12.lean#L2718)

```lean
theorem ribReverseSnake (a b c d : Int)
    (h : a*d = 1) (k : b*c = 1) :
    c*b = 1 ∧ d*a = 1
```


## Proposition 33.1 · Three strands.

The colored braid relation follows from the hexagons and naturality. As a consequence, any family of involutive set exchanges given by the ordinary swap also satisfies the three-strand relation.

Checked inline · 33. Braiding, balancing and the ribbon trace · PDF code p. 182 · EPUB c33.xhtml · [X12.ribSwaps](X12.lean#L2754)

```lean
theorem ribSwaps {D : Type} (p : D × D × D) :
    ribLeftSwap (ribRightSwap (ribLeftSwap p)) =
      ribRightSwap (ribLeftSwap (ribRightSwap p))
```


## Lemma 33.2 · Moving a twist through a cut.

If a simple summand Z occurs in X ⊗ Y and the twists on X,Y,Z are scalar, then double braiding acts on its inclusion by the ratio of the output twist to the two input twists.

Checked inline · 33. Braiding, balancing and the ribbon trace · PDF code p. 183 · EPUB c33.xhtml · [X12.ribTwistTelescopes](X12.lean#L2773)

```lean
theorem ribTwistTelescopes (x y z u v t : Int) :
    (u-x-y)+(t-u-z) = (v-y-z)+(t-x-v)
```


## Exercise 33.3 · Trace on a direct summand.

Let i from Y to X and p from X to Y satisfy pi = id on Y. Show that the trace on X of ip equals the dimension of Y, defined as its identity trace.

Checked inline · 33. Braiding, balancing and the ribbon trace · PDF code p. 185 · EPUB c33.xhtml · [X12.ribCyclicRetract](X12.lean#L2788)

```lean
theorem ribCyclicRetract {A B K : Type}
    (trA : A → K) (trB : B → K) (ip : A) (pi unitB : B)
    (cyc : trA ip = trB pi) (h : pi = unitB) :
    trA ip = trB unitB
```


## Exercise 33.4 · A parity change.

Assume simple objects are graded by parity and every nonzero fusion channel preserves the sum of parities. Multiply the twist on each odd simple by −1. Check the balancing condition and explain the effect on the trace.

Checked inline · 33. Braiding, balancing and the ribbon trace · PDF code p. 185 · EPUB c33.xhtml · [X12.ribParityBalance](X12.lean#L2800)

```lean
theorem ribParityBalance (a b c : Nat)
    (h : c%2 = (a+b)%2) :
    (c%2 = 1) ↔
      (a%2 = 1 ∧ b%2 = 0) ∨ (a%2 = 0 ∧ b%2 = 1)
```


## Lemma 34.1 · Interchange of disjoint slices.

Switching the heights of two independent elementary operations makes no change to the evaluated morphism.

Checked inline · 34. The Reshetikhin–Turaev functor on tangles · PDF code p. 188 · EPUB c34.xhtml · [X12.ribDisjoint](X12.lean#L2824)

```lean
theorem ribDisjoint {A B C D : Type} (f : A → C) (g : B → D)
    (x : A × B) :
    Prod.map f (id : D → D) (Prod.map id g x) =
      Prod.map (id : C → C) g (Prod.map f id x)
```


## Proposition 34.2 · Stacking as functoriality.

Fix an evaluation of two composable colored tangles. Their stack evaluates to the composite of the evaluations, and the value is independent of the parenthesization of a stack of three.

Checked inline · 34. The Reshetikhin–Turaev functor on tangles · PDF code p. 190 · EPUB c34.xhtml · [X12.ribStack](X12.lean#L2849)

```lean
theorem ribStack {S : Type} (u v : List (S → S)) (x : S) :
    ribRun (u ++ v) x = ribRun v (ribRun u x)
```


## Exercise 34.3 · When is reduction reversible?

Given the closed scalar and the dimension, decide when they determine the scalar of the cut tangle by division. Give a model of the obstruction at dimension zero.

Checked inline · 34. The Reshetikhin–Turaev functor on tangles · PDF code p. 191 · EPUB c34.xhtml · [X12.ribLostScalar](X12.lean#L2863)

```lean
theorem ribLostScalar (d : Int) :
    0*d = 1*d ↔ d = 0
```


## Exercise 34.4 · Moving a basepoint.

For a sequence of endomorphisms cut the closed ribbon just before a block u or just after it. Express the relation between the resulting open maps and prove equality of their traces. Must the open maps coincide?

Checked inline · 34. The Reshetikhin–Turaev functor on tangles · PDF code p. 191 · EPUB c34.xhtml · [X12.ribCutChoice](X12.lean#L2873)

```lean
theorem ribCutChoice :
    let p := ribTurn false
    let q := ribTurn true
    ribJoin p q ≠ ribJoin q p ∧
      ribClosedThree (ribJoin p q) = ribClosedThree (ribJoin q p)
```


## Lemma 35.1 · The commutator survives the tensor product.

These assignments respect the defining relations and hence extend to an algebra map Δ from U to U ⊗ U.

Checked inline · 35. The tensor product for quantum sl₂ · PDF code p. 193 · EPUB c35.xhtml · [X12.ribCommTensor](X12.lean#L2904)

```lean
theorem ribCommTensor (k l ki li : Int) :
    (k-ki)*l+ki*(l-li) = k*l-ki*li
```


## Proposition 35.2 · A weighted sum rule.

On a tensor of weight vectors the coefficient of an E acting in position i is q raised to the sum of all weights strictly to its right. The coefficient for F is q raised to the negative sum strictly to its left.

Checked inline · 35. The tensor product for quantum sl₂ · PDF code p. 195 · EPUB c35.xhtml · [X12.ribWeightBlock](X12.lean#L2923)

```lean
theorem ribWeightBlock (u v : List Int) :
    (u ++ v).sum = u.sum+v.sum ∧
    -(u ++ v).sum = -u.sum-v.sum
```


## Exercise 35.3 · The square of reversal.

Compute S² on all generators. Give its action by conjugation on a word with a letters E and b letters F.

Checked inline · 35. The tensor product for quantum sl₂ · PDF code p. 196 · EPUB c35.xhtml · [X12.ribWordDegree](X12.lean#L2947)

```lean
theorem ribWordDegree (a b c d : Nat) :
    ribDegree (a+c) (b+d) = ribDegree a b + ribDegree c d
```


## Exercise 35.4 · A first nonsymmetric tensor action.

On the fundamental module take vectors plus and minus of weights 1 and −1, with E sending minus to plus and killing plus. Compare E on plus-minus and minus-plus. Is the ordinary flip an intertwiner?

Checked inline · 35. The tensor product for quantum sl₂ · PDF code p. 196 · EPUB c35.xhtml · [X12.ribFlipObstruction](X12.lean#L2959)

```lean
theorem ribFlipObstruction (q : Int) (h : q ≠ 1) :
    (0*q+1 : Int) ≠ 1*q+0
```


## Lemma 36.1 · The two zigzags.

These maps make V self-dual, and the closed circle is δ = −q−q⁻¹.

Checked inline · 36. A cup, a cap and a quantum crossing · PDF code p. 198 · EPUB c36.xhtml · [X12.ribCupTest](X12.lean#L2983)

```lean
theorem ribCupTest (q r : Int) (h : q*r = 1) :
    (-r)*(-q) = 1 ∧ (-q)*(-r) = 1 ∧
    1*(-q)+(-r)*1 = -q-r
```


## Proposition 36.2 · The local braid matrix.

The positive crossing B = A·1 + A⁻¹e acts on pp and mm by A. On the remaining inputs it satisfies B(pm) = A⁻¹ mp,   B(mp) = A⁻¹ pm + (A−A⁻³)mp.

Checked inline · 36. A cup, a cap and a quantum crossing · PDF code p. 199 · EPUB c36.xhtml · [X12.ribScaledBlock](X12.lean#L2998)

```lean
theorem ribScaledBlock (q r x y : Int) :
    (q*x+(-q*x+y),q*y+(x-r*y)) = (y,x+(q-r)*y)
```


## Exercise 36.3 · Two eigenlines.

Find eigenvectors for the scaled crossing on the middle block, and determine when the displayed eigenlines become the same.

Checked inline · 36. A cup, a cap and a quantum crossing · PDF code p. 201 · EPUB c36.xhtml · [X12.ribCrossEigen](X12.lean#L3021)

```lean
theorem ribCrossEigen (q r : Int) (h : q*r = 1) :
    ribMiddle q r r 1 = (q*r,q) ∧
    ribMiddle q r 1 (-r) = (-r,(-r)*(-r))
```


## Exercise 36.4 · Three heights.

Suppose a cup contributes a fixed vector u and a cap computes a scalar function C satisfying C(au) = aC(u). Compute the effect of applying the cup-cap endomorphism twice to a general vector x. Identify the only homogeneity assumption needed.

Checked inline · 36. A cup, a cap and a quantum crossing · PDF code p. 201 · EPUB c36.xhtml · [X12.ribRankOne](X12.lean#L3034)

```lean
theorem ribRankOne {D : Type} (cup : Int → D) (cap : D → Int)
    (δ : Int) (h : ∀ t, cap (cup t) = t*δ) (x : D) :
    cup (cap (cup (cap x))) = cup (cap x * δ)
```


## Lemma 37.1 · A quantum determinant.

For integers a,b one has Q(a+1)Q(b) − Q(a)Q(b+1) = Q(b−a).

Checked inline · 37. The irreducible behind a color · PDF code p. 203 · EPUB c37.xhtml · [X12.ribQuantumDet](X12.lean#L3057)

```lean
theorem ribQuantumDet (a b : Int) :
    -(a+1)+b = b-a-1 ∧ a+1-b = a-b+1 ∧
    -a+(b+1) = b-a+1 ∧ a-(b+1) = a-b-1
```


## Proposition 37.2 · The image is V(n).

The highest all-plus tensor generates W and the resulting module is isomorphic to the string V(n).

Checked inline · 37. The irreducible behind a color · PDF code p. 205 · EPUB c37.xhtml · [X12.ribWeightString](X12.lean#L3085)

```lean
theorem ribWeightString (n j i : Nat) :
    ribWeight n (j+1) = ribWeight n j - 2 ∧
    (ribWeight n j = ribWeight n i ↔ j = i)
```


## Exercise 37.3 · Count dimensions without summing a series.

Check that the dimensions of the channels sum to (a+1)(b+1) when a is at least b.

Checked inline · 37. The irreducible behind a color · PDF code p. 206 · EPUB c37.xhtml · [X12.ribPairDimensions](X12.lean#L3103)

```lean
theorem ribPairDimensions (a b j : Int) :
    (a+b-2*j+1)+(a+b-2*(b-j)+1) = 2*(a+1)
```


## Exercise 37.4 · A weight vector on three strands.

Write the word coefficients of weight one in the image of f₃, normalizing ppm to have coefficient one. Explain both cap equations.

Checked inline · 37. The irreducible behind a color · PDF code p. 206 · EPUB c37.xhtml · [X12.ribThreeWeight](X12.lean#L3113)

```lean
theorem ribThreeWeight (q : Int) :
    (-q)*q+q*q = 0 ∧ (-q)*1+q = 0
```


## Lemma 38.1 · The first zero.

For 0 ≤ n ≤ k+1 the trace dₙ vanishes exactly at n = k+1. The projector fₖ₊₁ exists and is nonzero in the specialized matching category.

Checked inline · 38. Roots of unity and the negligible ideal · PDF code p. 208 · EPUB c38.xhtml · [X12.ribFirstZero](X12.lean#L3134)

```lean
theorem ribFirstZero (k n : Nat) (h : n ≤ k+1) :
    k+2 ∣ n+1 ↔ n = k+1
```

- Checked inside [X12.ribFirstZero / b](X12.lean#L3138) · `:= Nat.le_of_dvd (by omega : 0 < n+1) a`

## Proposition 38.2 · A disappearing simple.

Suppose all endomorphisms of a nonzero object X are scalars. Then its identity is negligible precisely when its dimension is zero. In particular Pₖ₊₁ becomes a zero object in the quotient.

Checked inline · 38. Roots of unity and the negligible ideal · PDF code p. 210 · EPUB c38.xhtml · [X12.ribZeroSimple](X12.lean#L3156)

```lean
theorem ribZeroSimple (d : Int) :
    (∀ x : Int, x*d = 0) ↔ d = 0
```


## Exercise 38.3 · Zero dimension without negligibility.

At k = 1 the signed dimensions of P₀ and P₁ are 1 and −1. Show that the identity of their sum has trace zero and survives the quotient.

Checked inline · 38. Roots of unity and the negligible ideal · PDF code p. 212 · EPUB c38.xhtml · [X12.ribSumVisible](X12.lean#L3176)

```lean
theorem ribSumVisible :
    (1 : Int)+(-1) = 0 ∧ (1 : Int)*1+0*(-1) ≠ 0
```


## Exercise 38.4 · Top boundary at level two.

Compute the decomposition of four fundamental strands after the quotient at k = 2. Compare with the generic answer.

Checked inline · 38. Roots of unity and the negligible ideal · PDF code p. 212 · EPUB c38.xhtml · [X12.ribBoundaryWalk](X12.lean#L3193)

```lean
theorem ribBoundaryWalk :
    let f := ribLevelTwoStep
    f (f (f (f (1,0,0)))) = (2,0,2) ∧ 2^2+2^2 = (8 : Nat)
```


## Lemma 39.1 · Reflection at the wall.

In R one has S(k+1+j) = −S(k+1−j) for 1 ≤ j ≤ k+1, with parentheses indicating the index of the polynomial.

Checked inline · 39. Reflection and truncated SU(2) fusion · PDF code p. 214 · EPUB c39.xhtml · [X12.ribReflectStep](X12.lean#L3214)

```lean
theorem ribReflectStep (z p r u v : Int)
    (hp : p = -u) (hr : r = -v) :
    z*p-r = -(z*u-v)
```


## Theorem 39.2 · Truncated fusion.

At level k the product of a and b contains c with multiplicity one precisely when the three labels lie between 0 and k, satisfy the triangle inequalities, have even sum and have sum at most 2k. All other multiplicities vanish.

Checked inline · 39. Reflection and truncated SU(2) fusion · PDF code p. 216 · EPUB c39.xhtml · [X12.ribBounds](X12.lean#L3240)

```lean
theorem ribBounds (k a b c : Nat) (h : b ≤ a) (g : a ≤ k) :
    RibChannel k a b c ↔
      a-b ≤ c ∧ c ≤ min (a+b) (2*k-a-b) ∧
      c%2 = (a+b)%2
```


## Exercise 39.3 · A simple of order two.

Prove that tensoring by k sends b to k−b. Deduce its square and explain why its dimension in the positive convention must be one.

Checked inline · 39. Reflection and truncated SU(2) fusion · PDF code p. 217 · EPUB c39.xhtml · [X12.ribSimpleCurrent](X12.lean#L3257)

```lean
theorem ribSimpleCurrent (k b c : Nat) (h : b ≤ k) :
    RibChannel k k b c ↔ c = k-b
```


## Exercise 39.4 · A level-five product.

Decompose the product of colors four and three at level five. Display the reflected and cancelled terms, and compare with the rule that only discards high labels.

Checked inline · 39. Reflection and truncated SU(2) fusion · PDF code p. 217 · EPUB c39.xhtml · [X12.ribLevelFive](X12.lean#L3269)

```lean
theorem ribLevelFive (c : Nat) :
    RibChannel 5 4 3 c ↔ c = 1 ∨ c = 3
```


## Lemma 40.1 · The positive Hopf table.

In the positive convention the unnormalized Hopf value on a,b is sin((a+1)(b+1)π/h) divided by sin(π/h).

Checked inline · 40. Positive dimensions and the SU(2) matrix · PDF code p. 220 · EPUB c40.xhtml · [X12.ribHopfSign](X12.lean#L3294)

```lean
theorem ribHopfSign (a b : Nat) :
    ((a+b)+a+b)%2 = 0
```


## Theorem 40.2 · The normalized S matrix.

Let D be the positive square root of the sum of dₙ² over the surviving colors. Then D = √(h/2) divided by sin(π/h). The Hopf table divided by D has entries S(a,b) = √(2/h) sin((a+1)(b+1)π/h). It is symmetric and orthogonal. In particular it is invertible, with square the identity.

Checked inline · 40. Positive dimensions and the SU(2) matrix · PDF code p. 221 · EPUB c40.xhtml · [X12.ribFrequencies](X12.lean#L3309)

```lean
theorem ribFrequencies (h s t j : Int)
    (a : 1 ≤ s) (b : s < h) (c : 1 ≤ t) (d : t < h)
    (p : s-t = (2*h)*j) :
    0 < s+t ∧ s+t < 2*h ∧ s = t
```

- Checked inside [X12.ribFrequencies / u](X12.lean#L3318) · `:= Int.mul_le_mul_of_nonneg_left (show j ≤ -1 by omega) (show 0 ≤ 2*h by omega)`
- Checked inside [X12.ribFrequencies / u](X12.lean#L3322) · `:= Int.mul_le_mul_of_nonneg_left (show 1 ≤ j by omega) (show 0 ≤ 2*h by omega)`

## Exercise 40.3 · The semion.

Evaluate the dimensions, twists and S matrix at k = 1. Determine the square of the matrix obtained by omitting its common normalizing factor.

Checked inline · 40. Positive dimensions and the SU(2) matrix · PDF code p. 223 · EPUB c40.xhtml · [X12.ribSemionSquare](X12.lean#L3343)

```lean
theorem ribSemionSquare (x y : Int) :
    ribSemion (ribSemion (x,y)) = (2*x,2*y)
```


## Exercise 40.4 · The level-two fusion graph.

At k = 2 compute the dimensions and twists, then show that tensoring by the fundamental object twice has the same effect on multiplicities as adding the identity operation to reversal of the three labels.

Checked inline · 40. Positive dimensions and the SU(2) matrix · PDF code p. 223 · EPUB c40.xhtml · [X12.ribIsingSquare](X12.lean#L3355)

```lean
theorem ribIsingSquare (x y z : Nat) :
    ribLevelTwoStep (ribLevelTwoStep (x,y,z)) =
      (x+z,y+y,z+x)
```


## Lemma 41.1 · Twisting a longitude.

Adding k times the meridian column to the longitude column leaves their determinant unchanged.

Checked inline · 41. The slope of a filling · PDF code p. 226 · EPUB c41.xhtml · [X12.surTwistArea](X12.lean#L3391)

```lean
theorem surTwistArea (u v : SurSlope) (k : Int) :
    surArea u (surShift u v k) = surArea u v
```


## Proposition 41.2 · Reconstructing a vector.

If Δ(u,v) equals one then w equals Δ(w,v)u + Δ(u,w)v. In particular any second column w completing u to an oriented basis differs from v by an integral multiple of u.

Checked inline · 41. The slope of a filling · PDF code p. 227 · EPUB c41.xhtml · [X12.surReconstruct](X12.lean#L3403)

```lean
theorem surReconstruct (u v w : SurSlope) (h : surArea u v = 1) :
    (surArea w v * u.1 + surArea u w * v.1,
     surArea w v * u.2 + surArea u w * v.2) = w
```


## Exercise 41.3 · Integral distance.

Find the signed determinant between two integral framings f and g. How many intersections are needed between the corresponding unoriented slopes in minimal position?

Checked inline · 41. The slope of a filling · PDF code p. 228 · EPUB c41.xhtml · [X12.surFrames](X12.lean#L3420)

```lean
theorem surFrames (f g : Int) :
    surArea (f,1) (g,1) = f-g
```


## Exercise 41.4 · A fractional slope.

Complete the meridian (7,3) to an oriented basis in two ways and find the twist relating your choices.

Checked inline · 41. The slope of a filling · PDF code p. 228 · EPUB c41.xhtml · [X12.surSevenThirds](X12.lean#L3431)

```lean
theorem surSevenThirds :
    surArea (7,3) (2,1) = 1 ∧
    surShift (7,3) (2,1) (-2) = (-12,-5)
```


## Lemma 42.1 · Two handles.

For a matrix with rows (a,b) and (b,c), composing with the matrix of rows (c,−b) and (−b,a) gives multiplication by ac − b².

Checked inline · 42. The four-dimensional trace · PDF code p. 231 · EPUB c42.xhtml · [X12.surAdjugate](X12.lean#L3467)

```lean
theorem surAdjugate (a b c : Int) (v : SurSlope) :
    surForm a b c (surForm c (-b) a v) =
    surScale (surDisc a b c) v
```


## Proposition 42.2 · A linked pair.

Suppose b equals one. The functional sending (x,y) to x − ay takes the image of the matrix into multiples of 1 − ac and induces a cyclic presentation of the cokernel.

Checked inline · 42. The four-dimensional trace · PDF code p. 232 · EPUB c42.xhtml · [X12.surCyclic](X12.lean#L3481)

```lean
theorem surCyclic (a c : Int) (v : SurSlope) :
    (surForm a 1 c v).1 - a*(surForm a 1 c v).2 =
    (1-a*c)*v.2
```


## Exercise 42.3 · A surviving surface.

For a positive Hopf link with both framings one, exhibit a generator of the kernel.

Checked inline · 42. The four-dimensional trace · PDF code p. 233 · EPUB c42.xhtml · [X12.surHopfKernel](X12.lean#L3494)

```lean
theorem surHopfKernel (x y : Int) :
    surForm 1 1 1 (x,y) = (0,0) ↔ y = -x
```


## Exercise 42.4 · Equal orders.

Compare an unlink with framings two and two to a Hopf link with framings one and five.

Checked inline · 42. The four-dimensional trace · PDF code p. 233 · EPUB c42.xhtml · [X12.surEqualOrders](X12.lean#L3506)

```lean
theorem surEqualOrders :
    surDisc 2 0 2 = 4 ∧ surDisc 1 1 5 = 4 ∧
    1 - (1 : Int) * 5 = -4
```


## Lemma 43.1 · Symmetry before reduction.

The two-handle numerator obtained by clearing the determinant is symmetric in the representatives.

Checked inline · 43. A rational linking form on torsion · PDF code p. 237 · EPUB c43.xhtml · [X12.surNumeratorSymm](X12.lean#L3546)

```lean
theorem surNumeratorSymm (a b c : Int) (u v : SurSlope) :
    surLinkNum a b c u v = surLinkNum a b c v u
```


## Proposition 43.2 · Vanishing on relations.

The numerator evaluated on Au and v is −det(A) times the integral dot product of u with v.

Checked inline · 43. A rational linking form on torsion · PDF code p. 237 · EPUB c43.xhtml · [X12.surLinkRelation](X12.lean#L3558)

```lean
theorem surLinkRelation (a b c : Int) (u v : SurSlope) :
    surLinkNum a b c (surForm a b c u) v =
    -surDisc a b c * surDot u v
```


## Exercise 43.3 · A generator of order five.

Use a Hopf link with framings three and two. Compute the numerator for the square of the first meridian and the determinant.

Checked inline · 43. A rational linking form on torsion · PDF code p. 238 · EPUB c43.xhtml · [X12.surFiveLink](X12.lean#L3571)

```lean
theorem surFiveLink :
    surDisc 3 1 2 = 5 ∧
    surLinkNum 3 1 2 (1,0) (1,0) = -2 ∧
    surLinkNum 3 1 2 (2,0) (2,0) = -8
```


## Exercise 43.4 · Seeing an orientation.

Can the boundary of a single handle with framing three admit an orientation reversing self-homeomorphism?

Checked inline · 43. A rational linking form on torsion · PDF code p. 238 · EPUB c43.xhtml · [X12.surNoMinusSquare](X12.lean#L3584)

```lean
theorem surNoMinusSquare :
    ∀ u : Fin 3, (u.val * u.val) % 3 ≠ 2
```


## Proposition 44.1 · Repeated slides.

Applying the old matrix between the basis change and its transpose produces framings a + 2kb + k²c and c and linking number b + kc.

Checked inline · 44. Sliding one handle over another · PDF code p. 241 · EPUB c44.xhtml · [X12.surSlideMatrix](X12.lean#L3617)

```lean
theorem surSlideMatrix (a b c k : Int) (v : SurSlope) :
    surDual k (surForm a b c (surBasis k v)) =
    surForm (surFrame a b c k) (b+k*c) c v
```


## Lemma 44.2 · Preserving the determinant.

The two-handle determinant does not change after any integral number of signed slides.

Checked inline · 44. Sliding one handle over another · PDF code p. 242 · EPUB c44.xhtml · [X12.surSlideDisc](X12.lean#L3630)

```lean
theorem surSlideDisc (a b c k : Int) :
    surDisc (surFrame a b c k) (b+k*c) c = surDisc a b c
```


## Exercise 44.3 · Returning a relative class.

What operation on relative vectors undoes the transformation induced by the k slides?

Checked inline · 44. Sliding one handle over another · PDF code p. 243 · EPUB c44.xhtml · [X12.surUndoDual](X12.lean#L3643)

```lean
theorem surUndoDual (k : Int) (v : SurSlope) :
    surDual (-k) (surDual k v) = v
```


## Exercise 44.4 · Eliminating a linking number.

Start with a = 7, b = 4 and c = 2. Find a slide coefficient removing the off-diagonal entry and read off the group.

Checked inline · 44. Sliding one handle over another · PDF code p. 243 · EPUB c44.xhtml · [X12.surDiagonalize](X12.lean#L3654)

```lean
theorem surDiagonalize :
    surFrame 7 4 2 (-2) = -1 ∧
    4 + (-2 : Int)*2 = 0 ∧ surDisc 7 4 2 = -2
```


## Proposition 45.1 · Cancelling stabilization.

The new correction plus the raw factor (1,e) equals the old correction whenever the parameters change from (m,s) to (m+1,s+e).

Checked inline · 45. What Kirby calculus asks of an invariant · PDF code p. 246 · EPUB c45.xhtml · [X12.surStabilize](X12.lean#L3687)

```lean
theorem surStabilize (m s e : Int) :
    surAdd (surCorrection (m+1) (s+e)) (1,e) =
    surCorrection m s
```


## Lemma 45.2 · Both signs together.

A positive and a negative stabilization need a combined correction of (−2,0) relative to the old correction.

Checked inline · 45. What Kirby calculus asks of an invariant · PDF code p. 247 · EPUB c45.xhtml · [X12.surBothSigns](X12.lean#L3701)

```lean
theorem surBothSigns (m s : Int) :
    surCorrection (m+2) s =
    surAdd (surCorrection m s) (-2,0)
```


## Exercise 45.3 · Split presentations.

Compare the correction on a split union with the product of the two corrections.

Checked inline · 45. What Kirby calculus asks of an invariant · PDF code p. 248 · EPUB c45.xhtml · [X12.surSplitUnion](X12.lean#L3714)

```lean
theorem surSplitUnion (m s n t : Int) :
    surCorrection (m+n) (s+t) =
    surAdd (surAdd (surCorrection m s)
      (surCorrection n t)) (1,0)
```


## Exercise 45.4 · A null direction.

Compare the correction of the empty diagram with that of the zero-framed unknot. Why is the latter case outside the stabilization rule?

Checked inline · 45. What Kirby calculus asks of an invariant · PDF code p. 248 · EPUB c45.xhtml · [X12.surEmptyAndZero](X12.lean#L3728)

```lean
theorem surEmptyAndZero :
    surCorrection 0 0 = (-1,0) ∧
    surCorrection 1 0 = (-2,0)
```


## Lemma 46.1 · Retaining primitive coordinates.

Applying the same prefix to both columns preserves their determinant.

Checked inline · 46. Plumbing a lens space · PDF code p. 252 · EPUB c46.xhtml · [X12.surPrefixArea](X12.lean#L3769)

```lean
theorem surPrefixArea (a : Int) (u v : SurSlope) :
    surArea (surPrefix a u) (surPrefix a v) = surArea u v
```


## Proposition 46.2 · Recovering a tail.

Knowing the prefixed pair and the first coefficient recovers the tail by the rule (p,q) ↦ (q,aq − p).

Checked inline · 46. Plumbing a lens space · PDF code p. 252 · EPUB c46.xhtml · [X12.surRemovePrefix](X12.lean#L3781)

```lean
theorem surRemovePrefix (a : Int) (u : SurSlope) :
    ((surPrefix a u).2,
     a*(surPrefix a u).2 - (surPrefix a u).1) = u
```


## Exercise 46.3 · A three-term chain.

Compute the lens space associated to the chain with entries three, two and two, and the linking square of its first meridian.

Checked inline · 46. Plumbing a lens space · PDF code p. 253 · EPUB c46.xhtml · [X12.surChainSeven](X12.lean#L3794)

```lean
theorem surChainSeven : surFraction [3,2,2] = (7,3)
```


## Exercise 46.4 · Changing the diagram length.

Prove that replacing adjacent coefficients a,b by a+1,1,b+1 preserves the fraction even when another tail follows.

Checked inline · 46. Plumbing a lens space · PDF code p. 253 · EPUB c46.xhtml · [X12.surInsertOne](X12.lean#L3804)

```lean
theorem surInsertOne (a b : Int) (v : SurSlope) :
    surPrefix (a+1) (surPrefix 1 (surPrefix (b+1) v)) =
    surPrefix a (surPrefix b v)
```


## Lemma 47.1 · Radical arithmetic.

Multiplication by √2 twice is multiplication by two on both coordinates.

Checked inline · 47. From ribbon calculus to modular data · PDF code p. 257 · EPUB c47.xhtml · [X12.surRootTwice](X12.lean#L3854)

```lean
theorem surRootTwice (v : SurSlope) :
    surRootMul (0,1) (surRootMul (0,1) v) = surScale 2 v
```


## Proposition 47.2 · Orthogonality.

The three distinct level-two rows of H have pairwise zero dot products.

Checked inline · 47. From ribbon calculus to modular data · PDF code p. 257 · EPUB c47.xhtml · [X12.surRowsOff](X12.lean#L3865)

```lean
theorem surRowsOff :
    surRDot surR0 surRx = (0,0) ∧
    surRDot surR0 surRy = (0,0) ∧
    surRDot surRx surRy = (0,0)
```


## Exercise 47.3 · Normalizing the rows.

Compute the squared length of each row and recover D.

Checked inline · 47. From ribbon calculus to modular data · PDF code p. 258 · EPUB c47.xhtml · [X12.surRowsDiag](X12.lean#L3878)

```lean
theorem surRowsDiag :
    surRDot surR0 surR0 = (4,0) ∧
    surRDot surRx surRx = (4,0) ∧
    surRDot surRy surRy = (4,0)
```


## Exercise 47.4 · A transparent label.

What happens to the two-row Hopf matrix if both labels have dimension one and every double braiding is the identity?

Checked inline · 47. From ribbon calculus to modular data · PDF code p. 258 · EPUB c47.xhtml · [X12.surTransparent](X12.lean#L3891)

```lean
theorem surTransparent : surArea (1,1) (1,1) = 0
```


## Lemma 48.1 · Fusion operators.

Two multiplications by x give the sum of the identity and multiplication by y.

Checked inline · 48. The Kirby color and a sliding identity · PDF code p. 261 · EPUB c48.xhtml · [X12.surFusionSquare](X12.lean#L3930)

```lean
theorem surFusionSquare (z : SurFusion) :
    surByX (surByX z) = surPlus3 z (surByY z)
```


## Proposition 48.2 · A closed average.

In these coordinates multiplication by the formal sum of the unit and y sends a vector to a y-invariant vector.

Checked inline · 48. The Kirby color and a sliding identity · PDF code p. 261 · EPUB c48.xhtml · [X12.surEvenAverage](X12.lean#L3942)

```lean
theorem surEvenAverage (z : SurFusion) :
    surByY (surPlus3 z (surByY z)) =
    surPlus3 z (surByY z)
```


## Exercise 48.3 · A meridian at level two.

Compute the closed measurement of the middle label by the Kirby color and compare it to that of the unit.

Checked inline · 48. The Kirby color and a sliding identity · PDF code p. 263 · EPUB c48.xhtml · [X12.surMeasureUnit](X12.lean#L3960)

```lean
theorem surMeasureUnit :
    surRDot surR0 surRx = (0,0) ∧
    surRDot surR0 surR0 = (4,0)
```


## Exercise 48.4 · A missing weight.

Suppose we forget the weight √2 on x and sum the three labels with equal weights. Does an encircled y strand still vanish?

Checked inline · 48. The Kirby color and a sliding identity · PDF code p. 263 · EPUB c48.xhtml · [X12.surUnweighted](X12.lean#L3972)

```lean
theorem surUnweighted :
    surRDot ((1,0),(1,0),(1,0)) surRy = (2,-1) ∧
    ((2,-1) : SurSlope) ≠ (0,0)
```


## Proposition 49.1 · Rewriting the correction.

In D and κ exponents the inertia formula has exactly the same correction pair as the size and signature formula.

Checked inline · 49. A normalized invariant of the boundary · PDF code p. 267 · EPUB c49.xhtml · [X12.surInertia](X12.lean#L4011)

```lean
theorem surInertia (r t b : Int) :
    surCorrection (r+t+b) (r-t) =
    surAdd (-b-1,0) (-r-t,-r+t)
```


## Lemma 49.2 · Orientation reversal.

Replacing s by −s preserves the D exponent and reverses the κ exponent.

Checked inline · 49. A normalized invariant of the boundary · PDF code p. 267 · EPUB c49.xhtml · [X12.surReverse](X12.lean#L4024)

```lean
theorem surReverse (m s : Int) :
    surCorrection m (-s) =
    ((surCorrection m s).1, -(surCorrection m s).2)
```


## Exercise 49.3 · Calibrating three presentations.

Check the corrected values on the empty link, a single positive stabilization, and a single zero-framed unknot.

Checked inline · 49. A normalized invariant of the boundary · PDF code p. 268 · EPUB c49.xhtml · [X12.surCalibrate](X12.lean#L4036)

```lean
theorem surCalibrate :
    surCorrection 0 0 = (-1,0) ∧
    surAdd (surCorrection 1 1) (1,1) = (-1,0) ∧
    surAdd (surCorrection 1 0) (2,0) = (0,0)
```


## Exercise 49.4 · Several free summands.

Compute the invariant of the connected sum of g copies of S² × S¹, taking the empty connected sum to be S³.

Checked inline · 49. A normalized invariant of the boundary · PDF code p. 268 · EPUB c49.xhtml · [X12.surHandles](X12.lean#L4049)

```lean
theorem surHandles (g : Nat) :
    surAdd (surCorrection g 0) (2*(g : Int),0) =
    ((g : Int)-1,0)
```


## Lemma 50.1 · The two Gauss sums.

In Gaussian coordinates their product is two, and the square of the positive sum is twice i.

Checked inline · 50. The semion calculation · PDF code p. 271 · EPUB c50.xhtml · [X12.surSemionGauss](X12.lean#L4087)

```lean
theorem surSemionGauss :
    surCMul (1,1) (1,-1) = (2,0) ∧
    surCMul (1,1) (1,1) = (0,2)
```


## Proposition 50.2 · Lifting a parity class.

Changing the first entry of a two-component integral color vector from r to r + 2h changes the quadratic exponent by a multiple of four.

Checked inline · 50. The semion calculation · PDF code p. 272 · EPUB c50.xhtml · [X12.surQParity](X12.lean#L4099)

```lean
theorem surQParity (a b c r s h : Int) :
    surQ a b c (r+2*h) s - surQ a b c r s =
    4*(a*h*(r+h)+b*h*s)
```


## Exercise 50.3 · A direct slide proof.

Recheck the slide formula for a two-component semion sum by a change of variables.

Checked inline · 50. The semion calculation · PDF code p. 273 · EPUB c50.xhtml · [X12.surQSlide](X12.lean#L4112)

```lean
theorem surQSlide (a b c k r s : Int) :
    surQ (surFrame a b c k) (b+k*c) c r s =
    surQ a b c r (s+k*r)
```


## Exercise 50.4 · A vanishing example.

Evaluate the raw semion sum of the zero-framed Hopf link and compare it with that of a single component of framing two.

Checked inline · 50. The semion calculation · PDF code p. 273 · EPUB c50.xhtml · [X12.surSemionTests](X12.lean#L4125)

```lean
theorem surSemionTests :
    surAdd (3,0) (-1,0) = (2,0) ∧
    surAdd (1,0) (surCMul (0,1) (0,1)) = (0,0)
```


## Proposition 51.1 · Period four.

For every natural n the raw semion sum at n+4 equals that at n.

Checked inline · 51. Lens spaces as tests of normalization · PDF code p. 276 · EPUB c51.xhtml · [X12.surPeriod](X12.lean#L4162)

```lean
theorem surPeriod (n : Nat) :
    surSemionSum (n+4) = surSemionSum n
```


## Lemma 51.2 · Cancellation at two.

The raw sum vanishes for n = 2 and the next three raw sums are 1−i, two and 1+i, respectively.

Checked inline · 51. Lens spaces as tests of normalization · PDF code p. 277 · EPUB c51.xhtml · [X12.surPeriodValues](X12.lean#L4173)

```lean
theorem surPeriodValues :
    surSemionSum 2 = (0,0) ∧ surSemionSum 3 = (1,-1) ∧
    surSemionSum 4 = (2,0) ∧ surSemionSum 5 = (1,1)
```


## Exercise 51.3 · Raw Hopf sum.

Evaluate those four terms for L(5,2).

Checked inline · 51. Lens spaces as tests of normalization · PDF code p. 278 · EPUB c51.xhtml · [X12.surLensFiveTwo](X12.lean#L4188)

```lean
theorem surLensFiveTwo :
    surAdd (surSemionSum 3)
      (surAdd (surPhase 2) (surPhase 7)) = (0,-2)
```


## Exercise 51.4 · Comparing both lens spaces.

Determine the two normalized answers and check whether they agree after reversing orientation.

Checked inline · 51. Lens spaces as tests of normalization · PDF code p. 278 · EPUB c51.xhtml · [X12.surLensSigns](X12.lean#L4200)

```lean
theorem surLensSigns :
    surCMul (1,-1) (surSemionSum 5) = (2,0) ∧
    surCMul (0,-1) (0,-2) = (-2,0)
```


## Lemma 52.1 · Coordinates of a twist.

Successive meridian twists with integral exponents a and b combine by addition.

Checked inline · 52. The torus and its two preferred moves · PDF code p. 281 · EPUB c52.xhtml · [X12.surTwistAdd](X12.lean#L4235)

```lean
theorem surTwistAdd (a b : Int) (v : SurSlope) :
    surT a (surT b v) = surT (a+b) v
```


## Proposition 52.2 · The continued fraction word.

The prefix operation of Chapter 46 is t raised to a followed in matrix notation by s, that is, tᵃs acting on a column.

Checked inline · 52. The torus and its two preferred moves · PDF code p. 282 · EPUB c52.xhtml · [X12.surWord](X12.lean#L4246)

```lean
theorem surWord (a : Int) (v : SurSlope) :
    surT a (surS v) = surPrefix a v
```


## Exercise 52.3 · A change of marking.

Verify that the exchange s squared reverses both slopes, and interpret this effect on a core state.

Checked inline · 52. The torus and its two preferred moves · PDF code p. 283 · EPUB c52.xhtml · [X12.surHalfTurn](X12.lean#L4262)

```lean
theorem surHalfTurn (v : SurSlope) :
    surS (surS v) = surScale (-1) v
```


## Exercise 52.4 · Tracking the first column.

Use t³s t²s on the standard meridian. Then apply one more s on the left. Why are the two resulting columns different?

Checked inline · 52. The torus and its two preferred moves · PDF code p. 283 · EPUB c52.xhtml · [X12.surComplement](X12.lean#L4273)

```lean
theorem surComplement :
    surT 3 (surS (surT 2 (surS (1,0)))) = (5,2) ∧
    surS (5,2) = (-2,5)
```


## Proposition 53.1 · The integral relation.

Three successive applications of st give the half turn on every integral column.

Checked inline · 53. The projective action and the anomaly · PDF code p. 285 · EPUB c53.xhtml · [X12.surSTCube](X12.lean#L4303)

```lean
theorem surSTCube (v : SurSlope) :
    surST (surST (surST v)) = surS (surS v)
```


## Lemma 53.2 · The semion cube.

The cube of M is the scalar 2+2i times the identity.

Checked inline · 53. The projective action and the anomaly · PDF code p. 286 · EPUB c53.xhtml · [X12.surMCube](X12.lean#L4329)

```lean
theorem surMCube (v : SurWave) :
    surM (surM (surM v)) = surWaveScale (2,2) v
```


## Exercise 53.3 · Repeating a relator.

In the semion theory, how many repetitions of the projectively trivial word (ST)³ S⁻² first act by the identity in the chosen lift?

Checked inline · 53. The projective action and the anomaly · PDF code p. 288 · EPUB c53.xhtml · [X12.surPhaseOrder](X12.lean#L4347)

```lean
theorem surPhaseOrder :
    surCMul (0,2) (0,2) = (-4,0) ∧
    surCMul (-4,0) (-4,0) = (16,0)
```


## Exercise 53.4 · Correcting the torus lift.

Measure phases in units of π/12 for the semion theory. Which integral shift on each T cancels the phase discrepancy in the cube?

Checked inline · 53. The projective action and the anomaly · PDF code p. 288 · EPUB c53.xhtml · [X12.surLiftChoices](X12.lean#L4359)

```lean
theorem surLiftChoices :
    3 + 3*(-1 : Int) = 0 ∧
    (3 + 3*7) % 24 = 0 ∧ (3 + 3*15) % 24 = 0
```


## Lemma 54.1 · Cutting twice.

In an integral two-state model the map represented by the product of two matrices acts by successive applications, the right factor first.

Checked inline · 54. Gluing cobordisms and taking traces · PDF code p. 292 · EPUB c54.xhtml · [X12.surSew](X12.lean#L4398)

```lean
theorem surSew (a b : SurOperator) (v : SurSlope) :
    surApply (surProduct a b) v = surApply a (surApply b v)
```


## Proposition 54.2 · Moving a cut.

Closing a two-state product gives the same answer in either cyclic order.

Checked inline · 54. Gluing cobordisms and taking traces · PDF code p. 293 · EPUB c54.xhtml · [X12.surTraceCyclic](X12.lean#L4410)

```lean
theorem surTraceCyclic (a b : SurOperator) :
    surClose (surProduct a b) = surClose (surProduct b a)
```


## Exercise 54.3 · Testing the product.

Compute the product of the torus with a circle in the semion theory, using the trace and then the surgery sum.

Checked inline · 54. Gluing cobordisms and taking traces · PDF code p. 294 · EPUB c54.xhtml · [X12.surThreeTorus](X12.lean#L4425)

```lean
theorem surThreeTorus :
    surClose ((1,0),(0,1)) = 2 ∧ (2 : Nat)^3 = 4*2
```


## Exercise 54.4 · A gluing contraction.

For a vector with coordinates (2,−1), a map with rows (1,2) and (3,1), and a final functional with row (4,−2), evaluate the closed contraction.

Checked inline · 54. Gluing cobordisms and taking traces · PDF code p. 294 · EPUB c54.xhtml · [X12.surContraction](X12.lean#L4436)

```lean
theorem surContraction :
    surDot (4,-2) (surApply ((1,2),(3,1)) (2,-1)) = -10 ∧
    surDot (-2,6) (2,-1) = -10
```


## Lemma 55.1 · Two more punctures.

The multiplicity vector for n+2 copies of x is the sum of the vector for n copies and its reversal.

Checked inline · 55. Sewing labeled surfaces · PDF code p. 298 · EPUB c55.xhtml · [X12.surTwoSteps](X12.lean#L4474)

```lean
theorem surTwoSteps (n : Nat) :
    surWalk (n+2) =
    surPlus3 (surWalk n) (surByY (surWalk n))
```


## Proposition 55.2 · Even numbers of x labels.

For 2r+2 copies of x the multiplicities of the unit and y are both 2 to the power r, and the multiplicity of x vanishes.

Checked inline · 55. Sewing labeled surfaces · PDF code p. 299 · EPUB c55.xhtml · [X12.surEvenWalk](X12.lean#L4486)

```lean
theorem surEvenWalk (r : Nat) :
    surWalk (2*r+2) = ((2 : Int)^r,0,(2 : Int)^r)
```


## Exercise 55.3 · An odd number of points.

Determine the full output for an odd number of x labels and the dimension of its sphere space.

Checked inline · 55. Sewing labeled surfaces · PDF code p. 300 · EPUB c55.xhtml · [X12.surOddWalk](X12.lean#L4503)

```lean
theorem surOddWalk (r : Nat) :
    surWalk (2*r+1) = (0,(2 : Int)^r,0)
```


## Exercise 55.4 · Counting across two different cuts.

On a sphere with six x points compare a cut separating three from three with a cut separating two from four.

Checked inline · 55. Sewing labeled surfaces · PDF code p. 300 · EPUB c55.xhtml · [X12.surSixPoints](X12.lean#L4522)

```lean
theorem surSixPoints :
    surChannels (surWalk 3) (surWalk 3) = 4 ∧
    surChannels (surWalk 2) (surWalk 4) = 4
```


## Proposition 56.1 · Eigenvalues of x.

Applying the character table after tensoring with x multiplies the three evaluations by √2, zero and −√2 respectively.

Checked inline · 56. Diagonalizing fusion and the Verlinde formula · PDF code p. 304 · EPUB c56.xhtml · [X12.surDiagonalX](X12.lean#L4572)

```lean
theorem surDiagonalX (z : SurFusion) :
    surEvaluate (surByX z) =
    surPointwise surRx (surEvaluate z)
```


## Lemma 56.2 · Eigenvalues of y.

Applying the character table after tensoring with y preserves both outside evaluations and negates the middle one.

Checked inline · 56. Diagonalizing fusion and the Verlinde formula · PDF code p. 304 · EPUB c56.xhtml · [X12.surDiagonalY](X12.lean#L4587)

```lean
theorem surDiagonalY (z : SurFusion) :
    surEvaluate (surByY z) =
    surPointwise ((1,0),(-1,0),(1,0)) (surEvaluate z)
```


## Exercise 56.3 · Undoing the transform.

Reconstruct twice the unit coefficient of an integral vector from the rational parts of its first two evaluations.

Checked inline · 56. Diagonalizing fusion and the Verlinde formula · PDF code p. 305 · EPUB c56.xhtml · [X12.surRecover](X12.lean#L4602)

```lean
theorem surRecover (z : SurFusion) :
    (surEvaluate z).1.1 + (surEvaluate z).2.1.1 = 2*z.1 ∧
    (surEvaluate z).1.1 - (surEvaluate z).2.1.1 = 2*z.2.2 ∧
    (surEvaluate z).1.2 = z.2.1
```


## Exercise 56.4 · A product in character coordinates.

Recover the square of x from its three eigenvalues.

Checked inline · 56. Diagonalizing fusion and the Verlinde formula · PDF code p. 305 · EPUB c56.xhtml · [X12.surRecoverSquare](X12.lean#L4616)

```lean
theorem surRecoverSquare :
    surPointwise surRx surRx = surEvaluate (1,0,1) ∧
    surEvaluate (1,0,1) ≠ surEvaluate (2,0,0)
```


## Lemma 57.1 · Two growth rates.

After one handle the sum of the coordinates is four times its old value and the difference is twice its old value.

Checked inline · 57. Counting states in higher genus · PDF code p. 309 · EPUB c57.xhtml · [X12.surHandleRates](X12.lean#L4667)

```lean
theorem surHandleRates (v : SurSlope) :
    (surHandle v).1 + (surHandle v).2 = 4*(v.1+v.2) ∧
    (surHandle v).1 - (surHandle v).2 = 2*(v.1-v.2)
```


## Proposition 57.2 · All genera at level two.

The sum and difference after g handles are respectively the gth powers of four and two.

Checked inline · 57. Counting states in higher genus · PDF code p. 309 · EPUB c57.xhtml · [X12.surGenusRates](X12.lean#L4680)

```lean
theorem surGenusRates (g : Nat) :
    (surGenus g).1 + (surGenus g).2 = (4 : Int)^g ∧
    (surGenus g).1 - (surGenus g).2 = (2 : Int)^g
```

- Checked inside [X12.surGenusRates / h](X12.lean#L4686) · `:= surHandleRates (surGenus g)`

## Exercise 57.3 · One marked point.

Compute the unmarked dimensions at genera two and three and the corresponding dimensions with one point labeled y.

Checked inline · 57. Counting states in higher genus · PDF code p. 310 · EPUB c57.xhtml · [X12.surGenusValues](X12.lean#L4697)

```lean
theorem surGenusValues :
    surGenus 2 = (10,6) ∧ surGenus 3 = (36,28)
```


## Exercise 57.4 · A separating neck.

Cut a genus-three surface into pieces of genera one and two, each with a single new marking. Recover the unmarked dimension of genus three.

Checked inline · 57. Counting states in higher genus · PDF code p. 310 · EPUB c57.xhtml · [X12.surSeparating](X12.lean#L4708)

```lean
theorem surSeparating :
    surDot (surGenus 1) (surGenus 2) = (surGenus 3).1
```


## Lemma 58.1 · The orbit denominator.

Suppose a group of order n acts with two orbits of sizes r and s and stabilizer orders h and k, so n = rh = sk. Then the common numerator identity n(h+k) = (r+s)hk holds.

Checked inline · 58. An untwisted finite gauge theory · PDF code p. 313 · EPUB c58.xhtml · [X12.surOrbitWeights](X12.lean#L4734)

```lean
theorem surOrbitWeights (n r s h k : Nat)
    (a : n = r*h) (b : n = s*k) :
    n*(h+k) = (r+s)*h*k
```


## Proposition 58.2 · A six-element gauge group.

For cyclic G of order six and p equal to zero, two, three or five, the respective counts before division are six, two, three and one.

Checked inline · 58. An untwisted finite gauge theory · PDF code p. 314 · EPUB c58.xhtml · [X12.surSixGroup](X12.lean#L4760)

```lean
theorem surSixGroup :
    surCyclicCount 6 0 = 6 ∧ surCyclicCount 6 2 = 2 ∧
    surCyclicCount 6 3 = 3 ∧ surCyclicCount 6 5 = 1
```


## Exercise 58.3 · A nonabelian check.

Use the permutation group on three letters for a lens space with p = 2. Compare the homomorphism count with the sum over orbits.

Checked inline · 58. An untwisted finite gauge theory · PDF code p. 315 · EPUB c58.xhtml · [X12.surTranspositions](X12.lean#L4772)

```lean
theorem surTranspositions :
    (1 : Nat)*2 + 1*6 = 4*2 ∧
    3*2 = 6
```


## Exercise 58.4 · Free generators.

For a connected sum of g copies of S² × S¹ compute the count for any finite group of order n.

Checked inline · 58. An untwisted finite gauge theory · PDF code p. 315 · EPUB c58.xhtml · [X12.surFreeGenerator](X12.lean#L4784)

```lean
theorem surFreeGenerator (n g : Nat) :
    n^(g+1) = n^g*n
```


## Lemma 59.1 · Two possible incoming fields.

Suppose two incoming fields have automorphism orders a and b, and both restrict to the same boundary class of automorphism order c. Fix one following field of automorphism order e with that incoming class and final boundary order d. The two contributions to the outgoing value are the weights cd/(ae) and cd/(be). Applying the two cobordism operators successively gives the same answer.

Checked inline · 59. Finite sums on a cut manifold · PDF code p. 318 · EPUB c59.xhtml · [X12.surGlueWeight](X12.lean#L4818)

```lean
theorem surGlueWeight (a b c d u v : Int) :
    (u*c*b + v*c*a)*d = u*c*d*b + v*c*d*a
```


## Proposition 59.2 · Three centralizers.

In this permutation model the numbers of ordered commuting pairs in the centralizers of the identity, a reflection and a nontrivial translation are eighteen, four and nine.

Checked inline · 59. Finite sums on a cut manifold · PDF code p. 320 · EPUB c59.xhtml · [X12.surCentralPairs](X12.lean#L4854)

```lean
theorem surCentralPairs :
    surPairCount (surCentral (0,false)) = 18 ∧
    surPairCount (surCentral (0,true)) = 4 ∧
    surPairCount (surCentral (1,false)) = 9
```


## Exercise 59.3 · A trace without a basis.

Compute the three-torus invariant by summing the pair counts over all possible first holonomies.

Checked inline · 59. Finite sums on a cut manifold · PDF code p. 321 · EPUB c59.xhtml · [X12.surCommutingTriples](X12.lean#L4867)

```lean
theorem surCommutingTriples :
    (surPermutations.map fun x =>
      surPairCount (surCentral x)).sum = 6*8
```


## Exercise 59.4 · Which delta functions are fixed?

Let G be cyclic of order three. Under the permutation (a,b) ↦ (a,b+a) of torus holonomies, how many basis delta functions are fixed?

Checked inline · 59. Finite sums on a cut manifold · PDF code p. 321 · EPUB c59.xhtml · [X12.surFixedPairs](X12.lean#L4879)

```lean
theorem surFixedPairs :
    (((List.range 3).flatMap fun a =>
      (List.range 3).filter fun b => (b+a)%3 == b).length) = 3
```


## Lemma 60.1 · An added vertex.

If the number of flat assignments is multiplied by n when the number of vertices increases by one, the count divided by n raised to the vertex count stays unchanged for positive n.

Checked inline · 60. State sums, centers and doubling · PDF code p. 323 · EPUB c60.xhtml · [X12.surVertex](X12.lean#L4898)

```lean
theorem surVertex (n v f : Nat) :
    (f*n)*n^v = f*n^(v+1)
```


## Proposition 60.2 · Removing a phase.

For integral complex coordinates multiplication by the conjugate gives a real pair with first coordinate the sum of the squares.

Checked inline · 60. State sums, centers and doubling · PDF code p. 326 · EPUB c60.xhtml · [X12.surNormSquare](X12.lean#L4926)

```lean
theorem surNormSquare (z : SurSlope) :
    surCMul z (surConj z) = (z.1*z.1 + z.2*z.2,0)
```


## Exercise 60.3 · A distinction lost by doubling.

What happens to the semion comparison of L(5,1) and L(5,2) after passing to its state sum?

Checked inline · 60. State sums, centers and doubling · PDF code p. 326 · EPUB c60.xhtml · [X12.surDoubledLens](X12.lean#L4937)

```lean
theorem surDoubledLens :
    surCMul (1,0) (surConj (1,0)) = (1,0) ∧
    surCMul (-1,0) (surConj (-1,0)) = (1,0)
```


## Exercise 60.4 · Same fusion rule, different state sums.

Compare the untwisted graded category for the group of order two with the fusion category underlying the semion theory on L(2,1).

Checked inline · 60. State sums, centers and doubling · PDF code p. 327 · EPUB c60.xhtml · [X12.surTwoAssociators](X12.lean#L4949)

```lean
theorem surTwoAssociators :
    surCyclicCount 2 2 = 2 ∧
    surCMul (surSemionSum 2) (surConj (surSemionSum 2)) =
    (0,0)
```


## Lemma 61.1 · Splitting doubles the group rank.

When an edge is a split, the next free group has twice the rank of the previous one.

Checked inline · 61. Keep the states before adding them · PDF code p. 330 · EPUB c61.xhtml · [X12.khDouble](X12.lean#L4984)

```lean
theorem khDouble (k : Nat) : khRank (k+1) = 2*khRank k
```


## Exercise 61.2 · Keep the copies distinct.

Compute the total number of enhanced states for the Hopf square. Find the incorrect alternating rank obtained by identifying its two middle vertices.

Checked inline · 61. Keep the states before adding them · PDF code p. 331 · EPUB c61.xhtml · [X12.khSquareCount](X12.lean#L4998)

```lean
theorem khSquareCount :
    khRank 2+2*khRank 1+khRank 2 = 12 ∧
    4-2*khRank 1+4 = 4 ∧ 4-khRank 1+4 = 6
```


## Proposition 61.3 · Edge parity.

If consecutive circle counts differ by one and the second state has one more selected crossing, the two sums have equal remainder modulo two.

Checked inline · 61. Keep the states before adding them · PDF code p. 332 · EPUB c61.xhtml · [X12.khParity](X12.lean#L5013)

```lean
theorem khParity (k l r : Nat) (h : k+1=l ∨ l+1=k) :
    (k+r)%2 = (l+(r+1))%2
```


## Exercise 61.4 · The empty resolution.

In a crossingless diagram of k circles, how many vertices and enhanced states are there? Include the empty diagram. Explain which convention for the first circle appears here.

Checked inline · 61. Keep the states before adding them · PDF code p. 332 · EPUB c61.xhtml · [X12.khVacuum](X12.lean#L5024)

```lean
theorem khVacuum :
    khRank 0 = 1 ∧ khRank 1 = 2 ∧ khRank 3 = 8
```


## Proposition 62.1 · The order of merging.

The product of three labels is independent of which pair is multiplied first.

Checked inline · 62. The algebra of a saddle · PDF code p. 334 · EPUB c62.xhtml · [X12.khAssoc](X12.lean#L5052)

```lean
theorem khAssoc (x y z : Bool) :
    (khM x y).bind (fun w => khM w z) =
    (khM y z).bind (fun w => khM x w)
```


## Lemma 62.2 · The adjunction test.

The coefficient in Δw with output labels dual to u and v equals the pairing of w with the product uv.

Checked inline · 62. The algebra of a saddle · PDF code p. 335 · EPUB c62.xhtml · [X12.khAdjoint](X12.lean#L5080)

```lean
theorem khAdjoint (w u v : Bool) :
    khD w (!u) (!v) = (match khM u v with
      | none => 0
      | some z => khPair w z)
```


## Exercise 62.3 · The counit.

Split a circle and apply the trace to the first output. What remains on the second output?

Checked inline · 62. The algebra of a saddle · PDF code p. 336 · EPUB c62.xhtml · [X12.khCounit](X12.lean#L5093)

```lean
theorem khCounit (w v : Bool) :
    khD w true v = if w = v then 1 else 0
```


## Exercise 62.4 · The handle operator.

Compute the composite of a split and a merge on a general input a+bX. Apply the composite twice. What is the value of a torus obtained by creating a unit, adding the handle and applying the trace?

Checked inline · 62. The algebra of a saddle · PDF code p. 336 · EPUB c62.xhtml · [X12.khHandleSquare](X12.lean#L5109)

```lean
theorem khHandleSquare (p : Int × Int) :
    khHandle (khHandle p) = (0,0) ∧
    (khHandle (1,0)).2 = 2
```


## Lemma 63.1 · Move a dot.

Multiplying by X on either input before a merge gives the same output as multiplying by X afterwards.

Checked inline · 63. Why two saddles commute · PDF code p. 338 · EPUB c63.xhtml · [X12.khMove](X12.lean#L5139)

```lean
theorem khMove (a b : KhElt) :
    khTimes (khByX a) b = khByX (khTimes a b) ∧
    khTimes a (khByX b) = khByX (khTimes a b)
```


## Proposition 63.2 · A compatible split.

Applying X to the input of Δ agrees with applying X to either one of the outputs.

Checked inline · 63. Why two saddles commute · PDF code p. 339 · EPUB c63.xhtml · [X12.khSplitX](X12.lean#L5165)

```lean
theorem khSplitX (a : KhElt) :
    khDotL (khSplit a) = khSplit (khByX a) ∧
    khDotR (khSplit a) = khSplit (khByX a)
```


## Exercise 63.3 · Three outputs.

Starting with a unit, compute both iterated splits. Which labelings of three circles occur? Repeat on X.

Checked inline · 63. Why two saddles commute · PDF code p. 340 · EPUB c63.xhtml · [X12.khCoassoc](X12.lean#L5177)

```lean
theorem khCoassoc (w a b c : Bool) :
    khD w false c * khD false a b +
    khD w true c * khD true a b =
    khD w a false * khD false b c +
    khD w a true * khD true b c
```


## Exercise 63.4 · A disconnected test.

Two independent splits act on two X inputs. Compare the coefficient of an output with four X labels in the two orders. Generalize to arbitrary chosen input and output labels.

Checked inline · 63. Why two saddles commute · PDF code p. 340 · EPUB c63.xhtml · [X12.khDisjoint](X12.lean#L5191)

```lean
theorem khDisjoint (a b i j k l : Bool) :
    khD a i j * khD b k l = khD b k l * khD a i j
```


## Theorem 64.1 · The square sign.

The signed coefficients with prefix counts a,b+1 in one order and b,a in the other sum to zero for all initial counts.

Checked inline · 64. The differential and its two degrees · PDF code p. 342 · EPUB c64.xhtml · [X12.khSquareSign](X12.lean#L5216)

```lean
theorem khSquareSign (a b : Nat) :
    khSign a * khSign (b+1) + khSign b * khSign a = 0
```


## Lemma 64.2 · An edge has degree (1,0).

A change of one selected crossing with internal label loss one fixes the second degree and raises the first degree by one.

Checked inline · 64. The differential and its two degrees · PDF code p. 343 · EPUB c64.xhtml · [X12.khDegree](X12.lean#L5242)

```lean
theorem khDegree (P M r l : Int) :
    khBideg P M (r+1) (l-1) =
      ((khBideg P M r l).1+1,(khBideg P M r l).2)
```


## Exercise 64.3 · Change the ordering.

Swap two adjacent crossings in the ordering. Find a sign on each vertex that conjugates the old differential to the new one.

Checked inline · 64. The differential and its two degrees · PDF code p. 344 · EPUB c64.xhtml · [X12.khSwapTest](X12.lean#L5260)

```lean
theorem khSwapTest (b : Bool) :
    khSwap true b = khSign b.toNat * khSwap false b ∧
    khSwap b true = khSign b.toNat * khSwap b false
```


## Exercise 64.4 · Why j has one parity.

For k circles of which x carry X, compute l and deduce that j has fixed parity on all enhanced states.

Checked inline · 64. The differential and its two degrees · PDF code p. 344 · EPUB c64.xhtml · [X12.khLabelParity](X12.lean#L5272)

```lean
theorem khLabelParity (P M r k x : Int) :
    (khBideg P M r (k-2*x)).2 % 2 = (k+r+P)%2
```


## Theorem 65.1 · State-by-state normalization.

After the sign substitution the monomial exponents agree and the two sign exponents have the same parity.

Checked inline · 65. The polynomial returns · PDF code p. 346 · EPUB c65.xhtml · [X12.khState](X12.lean#L5298)

```lean
theorem khState (P M r : Int) :
    -2*(r+P-2*M) = khBracketExp P M r ∧
    (r-M+(r+P-2*M))%2 = (P-M)%2
```


## Lemma 65.2 · A three-term cancellation.

Suppose three successive dimensions equal the cohomology dimensions plus the incoming and outgoing ranks, with no maps outside these degrees. Then the alternating sums agree.

Checked inline · 65. The polynomial returns · PDF code p. 347 · EPUB c65.xhtml · [X12.khEuler](X12.lean#L5314)

```lean
theorem khEuler (x y z a b : Int) :
    (x+a)-(a+y+b)+(b+z) = x-y+z
```


## Exercise 65.3 · A first circle and a second one.

Find the graded Euler polynomials for the unknot and the two-component unlink. Compare with their normalized polynomials.

Checked inline · 65. The polynomial returns · PDF code p. 348 · EPUB c65.xhtml · [X12.khTwoCircles](X12.lean#L5325)

```lean
theorem khTwoCircles (x y : Int) :
    (x+y)*(x+y) = x*x+2*(x*y)+y*y
```


## Exercise 65.4 · A polynomial cannot see the distinction.

Compare the two-term complexes of free rank one groups in adjacent degrees with maps multiplication by one and by two. Keep the same quantum degree. Show that the Euler characteristics agree while the cokernels differ.

Checked inline · 65. The polynomial returns · PDF code p. 348 · EPUB c65.xhtml · [X12.khMiss](X12.lean#L5337)

```lean
theorem khMiss :
    (∀ z : Int, ∃ y, 1*y = z) ∧
    ¬ ∃ y : Int, 2*y = 1
```


## Proposition 66.1 · Coordinates of the surviving pair.

The proposed positive-curl map lands in the kernel. Conversely any vector killed by the merge has this form with the two coordinates read from the terms ending in X.

Checked inline · 66. What contracts at a curl? · PDF code p. 350 · EPUB c66.xhtml · [X12.khCurlKernel](X12.lean#L5368)

```lean
theorem khCurlKernel (a : KhElt) (p : KhFour) :
    khMerge (khPlusKer a) = (0,0) ∧
    (khMerge p = (0,0) →
      khPlusKer (p.2.1,p.2.2.2) = p)
```


## Lemma 66.2 · A split quotient.

The negative-curl quotient kills Δ and is the identity on the copy represented by tensoring with the unit.

Checked inline · 66. What contracts at a curl? · PDF code p. 351 · EPUB c66.xhtml · [X12.khCurlQuot](X12.lean#L5391)

```lean
theorem khCurlQuot (a : KhElt) :
    khCurlOut (khSplit a) = (0,0) ∧
    khCurlOut (a.1,0,a.2,0) = a
```


## Exercise 66.3 · Check both shifts.

Verify the two changes in normalized bidegree for an arbitrary old height, internal degree and pair of crossing counts.

Checked inline · 66. What contracts at a curl? · PDF code p. 352 · EPUB c66.xhtml · [X12.khBothCurls](X12.lean#L5406)

```lean
theorem khBothCurls (P M r l : Int) :
    khBideg (P+1) M r (l-1) = khBideg P M r l ∧
    khBideg P (M+1) (r+1) (l+1) = khBideg P M r l
```


## Exercise 66.4 · A warning about cancellation.

In a two-term complex with differential given by the matrix with rows (1,b) and (c,d), eliminate the first generator pair by integral row and column operations. What differential is left?

Checked inline · 66. What contracts at a curl? · PDF code p. 353 · EPUB c66.xhtml · [X12.khPivot](X12.lean#L5419)

```lean
theorem khPivot (b c d x y : Int) :
    c*x+d*y-c*(x+b*y) = (d-c*b)*y
```


## Theorem 67.1 · Diagonal kernel.

The split of the coordinate difference is zero exactly when the two inputs agree.

Checked inline · 67. Integral cohomology of the Hopf link · PDF code p. 355 · EPUB c67.xhtml · [X12.khDiagonal](X12.lean#L5446)

```lean
theorem khDiagonal (u v : KhElt) :
    khSplit (v.1-u.1,v.2-u.2) = (0,0,0,0) ↔ u = v
```


## Exercise 67.2 · No hidden torsion.

Show directly that the last quotient is free by subtracting the split of a chosen input from an arbitrary four-coordinate vector.

Checked inline · 67. Integral cohomology of the Hopf link · PDF code p. 357 · EPUB c67.xhtml · [X12.khHopfRemainder](X12.lean#L5463)

```lean
theorem khHopfRemainder (a b c d : Int) :
    let s := khSplit (b,d)
    (a-s.1,b-s.2.1,c-s.2.2.1,d-s.2.2.2) =
      (a,0,c-b,0)
```


## Lemma 67.3 · Locate the generators.

The four representatives at the ends have bidegrees (0,0), (0,2), (2,4) and (2,6).

Checked inline · 67. Integral cohomology of the Hopf link · PDF code p. 357 · EPUB c67.xhtml · [X12.khHopfDegrees](X12.lean#L5476)

```lean
theorem khHopfDegrees :
    khBideg 2 0 0 (-2) = (0,0) ∧
    khBideg 2 0 0 0 = (0,2) ∧
    khBideg 2 0 2 0 = (2,4) ∧
    khBideg 2 0 2 2 = (2,6)
```


## Exercise 67.4 · Reverse just one component.

Both crossing signs change. The underlying smoothing cube stays fixed. Find the uniform shift of the two gradings and the effect on the Euler polynomial.

Checked inline · 67. Integral cohomology of the Hopf link · PDF code p. 358 · EPUB c67.xhtml · [X12.khReverseHopf](X12.lean#L5493)

```lean
theorem khReverseHopf (r l : Int) :
    khBideg 0 2 r l =
      ((khBideg 2 0 r l).1-2,(khBideg 2 0 r l).2-6)
```


## Lemma 68.1 · A primitive image.

The image of the cyclic difference map on integer triples consists of all triples of sum zero.

Checked inline · 68. The trefoil complex through height two · PDF code p. 361 · EPUB c68.xhtml · [X12.khCyclicImage](X12.lean#L5523)

```lean
theorem khCyclicImage (x y z : Int) :
    (∃ a b c, khCycle a b c = (x,y,z)) ↔ x+y+z = 0
```


## Proposition 68.2 · The remaining free class.

In the mixed kernel, the sum of the three q coordinates vanishes exactly when the p and q triples agree. With that sum zero these vectors are precisely the image of the previous differential.

Checked inline · 68. The trefoil complex through height two · PDF code p. 362 · EPUB c68.xhtml · [X12.khMixTest](X12.lean#L5551)

```lean
theorem khMixTest (a b c x y z : Int)
    (h : khMix a b c x y z = (0,0,0)) :
    x+y+z = 0 ↔ a = x ∧ b = y ∧ c = z
```


## Exercise 68.3 · A representative of a generator.

Find a mixed kernel vector with q sum equal to one. Use it to see that the cohomology in bidegree (2,5) is infinite cyclic.

Checked inline · 68. The trefoil complex through height two · PDF code p. 363 · EPUB c68.xhtml · [X12.khMixedGenerator](X12.lean#L5564)

```lean
theorem khMixedGenerator (n : Int) :
    khMix 0 (-n) (-n) n 0 0 = (0,0,0) ∧ n+0+0 = n
```


## Exercise 68.4 · A rank check before the last block.

Compute the alternating sum of the four cochain ranks. Given the free classes found so far, what alternating rank must the unexamined portion contribute?

Checked inline · 68. The trefoil complex through height two · PDF code p. 363 · EPUB c68.xhtml · [X12.khTrefoilRank](X12.lean#L5576)

```lean
theorem khTrefoilRank :
    (4-6+12-8 : Int) = 2 ∧ (2+1-1 : Int) = 2
```


## Theorem 69.1 · Image of the final matrix.

An integral triple occurs as the image of the degree seven map exactly when its coordinate sum is even.

Checked inline · 69. The trefoil has an integral obstruction · PDF code p. 365 · EPUB c69.xhtml · [X12.khEvenImage](X12.lean#L5601)

```lean
theorem khEvenImage (x y z : Int) :
    (∃ a b c, khLast a b c = (x,y,z)) ↔
    ∃ s : Int, x+y+z = 2*s
```


## Exercise 69.2 · Change the ground field.

Compare the integral kernel with the kernel modulo two. Explain why reducing a list of integral cohomology generators modulo two can miss a class.

Checked inline · 69. The trefoil has an integral obstruction · PDF code p. 366 · EPUB c69.xhtml · [X12.khLastKernel](X12.lean#L5620)

```lean
theorem khLastKernel (a b c : Int) :
    (khLast a b c = (0,0,0) → a=0 ∧ b=0 ∧ c=0) ∧
    (1+1 : Int)%2 = 0
```


## Proposition 69.3 · Check the quotient without inversion.

Multiply the normalized Jones expression by the circle factor and clear one negative power by multiplying by v. The result agrees with the shifted Euler expression at every integer v.

Checked inline · 69. The trefoil has an integral obstruction · PDF code p. 368 · EPUB c69.xhtml · [X12.khPolynomial](X12.lean#L5640)

```lean
theorem khPolynomial (v : Int) :
    (1+v^2)*(v^2+v^6-v^8) = v^2+v^4+v^6-v^10
```


## Exercise 69.4 · See the element of order two.

Choose the first coordinate vector of the target in degree seven. Give an explicit preimage for its double and prove the original vector has none.

Checked inline · 69. The trefoil has an integral obstruction · PDF code p. 368 · EPUB c69.xhtml · [X12.khTorsion](X12.lean#L5655)

```lean
theorem khTorsion :
    khLast (-1) 1 1 = (2,0,0) ∧
    ¬ ∃ a b c, khLast a b c = (1,0,0)
```


## Proposition 70.1 · A marked isomorphism.

At one vertex the coefficient of the unit determines the image under multiplication by X, and that operation hits every multiple of X. Its kernel is the marked subgroup.

Checked inline · 70. Mark a point and remove one circle factor · PDF code p. 370 · EPUB c70.xhtml · [X12.khMarkedIso](X12.lean#L5683)

```lean
theorem khMarkedIso (a b : KhElt) (n : Int) :
    (khByX a = khByX b ↔ khMarked a = khMarked b) ∧
    khByX (n,0) = (0,n)
```


## Exercise 70.2 · Locate the connecting term.

In the preceding split compute the coefficient of X1 before and after the proposed projection and lift. Why would equality be required for a chain section?

Checked inline · 70. Mark a point and remove one circle factor · PDF code p. 372 · EPUB c70.xhtml · [X12.khLiftFails](X12.lean#L5700)

```lean
theorem khLiftFails : khD false true false = 1 ∧
    khD false true false ≠ 0
```


## Lemma 70.3 · Normalized shifts agree.

If the sum of the unmarked label degrees is l, the reduced subcomplex and the shifted quotient give the same quantum degree on the corresponding two generators.

Checked inline · 70. Mark a point and remove one circle factor · PDF code p. 372 · EPUB c70.xhtml · [X12.khReducedDegrees](X12.lean#L5711)

```lean
theorem khReducedDegrees (P M r l : Int) :
    (khBideg P M r (l-1)).2 + 1 =
    (khBideg P M r (l+1)).2 - 1
```


## Exercise 70.4 · A marked Hopf calculation.

Mark a closing arc of the positive two-crossing Hopf diagram. Compute the reduced groups using the marked subcomplex and compare their Euler polynomial with Chapter 67.

Checked inline · 70. Mark a point and remove one circle factor · PDF code p. 373 · EPUB c70.xhtml · [X12.khMarkedHopf](X12.lean#L5724)

```lean
theorem khMarkedHopf :
    khM true false = some true ∧ khM true true = none ∧
    (khBideg 2 0 0 (-2)).2+1 = 1 ∧
    (khBideg 2 0 2 0).2+1 = 5
```


## Lemma 71.1 · A changed multiplication.

The pair product representing multiplication in B is associative.

Checked inline · 71. Lee's deformation of the circle algebra · PDF code p. 376 · EPUB c71.xhtml · [X12.leeAssociative](X12.lean#L5768)

```lean
theorem leeAssociative (u v w : LeeElement) :
    leeMul (leeMul u v) w = leeMul u (leeMul v w)
```


## Proposition 71.2 · Orthogonal colors.

The products aa and bb are twice a and twice b, respectively, while ab is zero.

Checked inline · 71. Lee's deformation of the circle algebra · PDF code p. 376 · EPUB c71.xhtml · [X12.leeColors](X12.lean#L5782)

```lean
theorem leeColors :
    leeMul (1,1) (1,1) = (2,2) ∧
    leeMul (1,-1) (1,-1) = (2,-2) ∧
    leeMul (1,1) (1,-1) = (0,0)
```


## Exercise 71.3 · The sign at a split.

In the tensor basis ordered by 1 with 1, 1 with X, X with 1 and X with X, compute the splits of a and b.

Checked inline · 71. Lee's deformation of the circle algebra · PDF code p. 377 · EPUB c71.xhtml · [X12.leeColorSplit](X12.lean#L5801)

```lean
theorem leeColorSplit :
    leeSplit (1,1) = leeTensor (1,1) (1,1) ∧
    leeSplit (1,-1) = leeTensor (-1,1) (1,-1)
```


## Exercise 71.4 · A handle on one circle.

Identify the map obtained by a split followed by a merge. How does it act on the two preferred lines?

Checked inline · 71. Lee's deformation of the circle algebra · PDF code p. 377 · EPUB c71.xhtml · [X12.leeHandle](X12.lean#L5813)

```lean
theorem leeHandle (v : LeeElement) :
    leeMul (0,2) v = (2*v.2,2*v.1)
```


## Lemma 72.1 · Where the new terms land.

Both new operations raise the quantum degree by four independently of the degree contribution from all other circles and of the old resolution height.

Checked inline · 72. Reading the filtration one page at a time · PDF code p. 379 · EPUB c72.xhtml · [X12.leeShift](X12.lean#L5829)

```lean
theorem leeShift (j r : Int) :
    (j + 1 + (r+1)) - (j - 2 + r) = 4 ∧
    (j + 2 + (r+1)) - (j - 1 + r) = 4
```


## Proposition 72.2 · A diagonal restriction.

A page r arrow changes the quantity j − 2i by 4r − 2. If the first page lies on two diagonals whose values differ by two, every page r with r at least two has zero differential.

Checked inline · 72. Reading the filtration one page at a time · PDF code p. 381 · EPUB c72.xhtml · [X12.leeDiagonal](X12.lean#L5846)

```lean
theorem leeDiagonal (i j r : Int) (h : 2 ≤ r) :
    (j+4*r-2*(i+1)) - (j-2*i) = 4*r-2 ∧ 6 ≤ 4*r-2
```


## Exercise 72.3 · Correcting a representative.

Find the unique correction to x by a multiple of z that removes the y component of its differential. Determine the next page arrow.

Checked inline · 72. Reading the filtration one page at a time · PDF code p. 382 · EPUB c72.xhtml · [X12.leeCorrection](X12.lean#L5865)

```lean
theorem leeCorrection (b : Int) :
    ((leeToy 1 b).1 = 0 ↔ b = -1) ∧
    leeToy 1 (-1) = (0,-1)
```


## Exercise 72.4 · Counting cancellations.

A finite page has total dimension n and differential of total rank r. What is the change of dimension in passing to its cohomology?

Checked inline · 72. Reading the filtration one page at a time · PDF code p. 382 · EPUB c72.xhtml · [X12.leePageRank](X12.lean#L5878)

```lean
theorem leePageRank (n r k h : Nat)
    (a : n = k+r) (b : k = h+r) :
    n = h + 2*r
```


## Lemma 73.1 · The local test.

Exactly one smoothing is allowed if and only if the colors at a,c differ and the colors at b,d differ.

Checked inline · 73. Orientation classes and the two filtration levels · PDF code p. 385 · EPUB c73.xhtml · [X12.leeLocal](X12.lean#L5908)

```lean
theorem leeLocal :
    ∀ a b c d : Bool,
      (leeFirst a b c d ≠ leeSecond a b c d) ↔
      (a ≠ c ∧ b ≠ d)
```


## Proposition 73.2 · Counting orientation choices.

Adding one further component doubles the number of possible assignments of directions to the components.

Checked inline · 73. Orientation classes and the two filtration levels · PDF code p. 386 · EPUB c73.xhtml · [X12.leeOrientationCount](X12.lean#L5924)

```lean
theorem leeOrientationCount (m : Nat) :
    2^(m+1) = (2 : Nat)^m + 2^m
```


## Exercise 73.3 · The basepoint operator.

Verify its involutivity and the eigenvalues on the canonical colors.

Checked inline · 73. Orientation classes and the two filtration levels · PDF code p. 388 · EPUB c73.xhtml · [X12.leeBasepoint](X12.lean#L5941)

```lean
theorem leeBasepoint (v : LeeElement) :
    leeMul (0,1) (leeMul (0,1) v) = v ∧
    leeMul (0,1) (1,1) = (1,1) ∧
    leeMul (0,1) (1,-1) = (-1,1)
```


## Exercise 73.4 · The filtration gap.

Write the two odd levels as 2r+1 and 2t+1 in increasing order. Show that a loss of at most two forces consecutive values of r and t.

Checked inline · 73. Orientation classes and the two filtration levels · PDF code p. 388 · EPUB c73.xhtml · [X12.leeGap](X12.lean#L5954)

```lean
theorem leeGap (r t : Int)
    (a : 2*r+1 < 2*t+1) (b : 2*t+1-2 ≤ 2*r+1) :
    t = r+1
```


## Proposition 74.1 · Two directions of a movie.

Suppose the lower levels u and v satisfy the two filtration estimates for a genus g cobordism. Then both signed differences of the corresponding Rasmussen invariants are at most 2g.

Checked inline · 74. Rasmussen's invariant and smooth surfaces · PDF code p. 391 · EPUB c74.xhtml · [X12.leeMovie](X12.lean#L5977)

```lean
theorem leeMovie (u v g : Int)
    (a : u-2*g ≤ v) (b : v-2*g ≤ u) :
    (u+1)-(v+1) ≤ 2*g ∧ (v+1)-(u+1) ≤ 2*g
```


## Lemma 74.2 · Matching bounds.

Suppose a surface genus g satisfies 1−2g = k−c and another genus h satisfies h at most g and c−k+1 at most 2h. Then h equals g.

Checked inline · 74. Rasmussen's invariant and smooth surfaces · PDF code p. 393 · EPUB c74.xhtml · [X12.leeSharp](X12.lean#L6000)

```lean
theorem leeSharp (k c g h : Int)
    (a : 1-2*g = k-c) (b : h ≤ g) (d : c-k+1 ≤ 2*h) :
    h = g
```


## Exercise 74.3 · The positive trefoil.

Find the two Lee levels and the smooth slice genus of the closure of the positive two-strand braid with three crossings.

Checked inline · 74. Rasmussen's invariant and smooth surfaces · PDF code p. 394 · EPUB c74.xhtml · [X12.leeTrefoil](X12.lean#L6012)

```lean
theorem leeTrefoil :
    (3 : Int)-2 = 1 ∧ 3-2+2 = (3 : Int) ∧
    3-2+1 = (2 : Int)*1
```


## Exercise 74.4 · A family of positive knots.

Let p and q be relatively prime integers at least two. Use the closure of q repetitions of the positive braid passing successively through generators one to p−1 to compute s for the positive torus knot T(p,q).

Checked inline · 74. Rasmussen's invariant and smooth surfaces · PDF code p. 394 · EPUB c74.xhtml · [X12.leeTorus](X12.lean#L6024)

```lean
theorem leeTorus (p q : Int) :
    q*(p-1)-p+1 = (p-1)*(q-1)
```
