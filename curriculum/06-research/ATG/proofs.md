# ATG · Arithmetic Tensor Geometry

Working draft. The English statements below include the assumptions. The Lean signatures use the variables declared in the linked source. Each numbered result is followed by its proof or solution and its complete code. Local steps are checked within the enclosing declaration.

[PDF](ATG.pdf) · [EPUB](ATG.epub) · [Dependencies](axioms.txt)

## Proposition 1.1 · Local equality tests.

The coefficient for one bit shared by three stations equals the product of the tests on the first two and the last two. Omitting the middle comparison and comparing the first bit separately with each of the others works as well.

Checked inline · 1. What is being shared? · PDF code p. 11 · EPUB c1.xhtml · [ATG.idxTwoTests](ATG.lean#L68)

```lean
theorem idxTwoTests (i j k : Bool) :
    idxTriple i j k = idxEdge i j * idxEdge j k ∧
    idxTriple i j k = idxEdge i j * idxEdge i k
```


## Exercise 1.2 · What is lost on forgetting a switch?

Sum the triple coefficient over the last bit. Identify the resulting matrix. Then sum over the middle bit instead.

Checked inline · 1. What is being shared? · PDF code p. 12 · EPUB c1.xhtml · [ATG.idxForget](ATG.lean#L80)

```lean
theorem idxForget (i j : Bool) :
    idxTriple i j false + idxTriple i j true = idxEdge i j ∧
    idxTriple i false j + idxTriple i true j = idxEdge i j
```


## Lemma 1.3 · Reading the fork.

Regard the local tuple at the first station as a row and the two remote switches together as a column. The resulting coefficient is one on equal tuples and zero elsewhere.

Checked inline · 1. What is being shared? · PDF code p. 13 · EPUB c1.xhtml · [ATG.idxForkPair](ATG.lean#L103)

```lean
theorem idxForkPair (p q : Bool × Bool) :
    idxFork p q.1 q.2 = if p = q then 1 else 0
```


## Exercise 1.4 · Tying the two switches together.

At the first station keep only tuples having equal coordinates, replacing such a tuple by its common bit. Compute the image coefficient and compare the number of surviving basis terms with the original number.

Checked inline · 1. What is being shared? · PDF code p. 14 · EPUB c1.xhtml · [ATG.idxTie](ATG.lean#L116)

```lean
theorem idxTie (i j k : Bool) :
    idxFork (i,i) j k = idxTriple i j k
```


## Lemma 2.1 · The four input terms.

The coefficient in row i and column j after the two local maps is the sum over input pairs of the corresponding input coefficient times the selected entries of the two maps.

Checked inline · 2. What a local map is allowed to do · PDF code p. 17 · EPUB c2.xhtml · [ATG.idxFour](ATG.lean#L156)

```lean
theorem idxFour (A B M : IdxMat) (i j : Bool) :
    idxLocal A B M i j =
      (A i false * M false false * B j false +
       A i true * M true false * B j false) +
      (A i false * M false true * B j true +
       A i true * M true true * B j true)
```


## Proposition 2.2 · No hidden communication in a composite.

The two by two matrix multiplication used here is associative, and transposition reverses a product.

Checked inline · 2. What a local map is allowed to do · PDF code p. 18 · EPUB c2.xhtml · [ATG.idxMatrixLaws](ATG.lean#L171)

```lean
theorem idxMatrixLaws (A B C : IdxMat) :
    idxMul (idxMul A B) C = idxMul A (idxMul B C) ∧
    idxTranspose (idxMul A B) =
      idxMul (idxTranspose B) (idxTranspose A)
```


## Exercise 2.3 · Check the order twice.

Apply A and B first, then C and D. Express the composite as one pair of local maps.

Checked inline · 2. What a local map is allowed to do · PDF code p. 19 · EPUB c2.xhtml · [ATG.idxCompose](ATG.lean#L189)

```lean
theorem idxCompose (A B C D M : IdxMat) :
    idxLocal C D (idxLocal A B M) =
      idxLocal (idxMul C A) (idxMul D B) M
```


## Exercise 2.4 · Selection and erasure.

A vector supported on two blocks has coordinates a and b. Adding the coordinates after selecting each block separately recovers the sum. Show that the assignment from the pair to the sum cannot also remember which block was occupied.

Checked inline · 2. What a local map is allowed to do · PDF code p. 20 · EPUB c2.xhtml · [ATG.idxLostBlock](ATG.lean#L208)

```lean
theorem idxLostBlock :
    (∀ a b : Int, (a + 0) + (0 + b) = a+b) ∧
    ¬ ∃ f : Int → Int, ∀ a b : Int, f (a+b) = a
```

- Checked inside [ATG.idxLostBlock / p](ATG.lean#L215) · `:= h 1 0`
- Checked inside [ATG.idxLostBlock / q](ATG.lean#L216) · `:= h 0 1`

## Proposition 3.1 · The minor survives.

For any fixed pair of internal labels, restriction to those labels gives the identity coefficients on C.

Checked inline · 3. An identity matrix inside a tensor · PDF code p. 23 · EPUB c3.xhtml · [ATG.idxMinor](ATG.lean#L251)

```lean
theorem idxMinor {U V C : Type} [DecidableEq C]
    (u : U) (v : V) (i j : C) :
    idxBlock (u,i) (v,j) = if i = j then 1 else 0
```


## Exercise 3.2 · Identical and distinct columns.

Fix an available left label. Show that two columns, as functions on all rows, are equal exactly when their crossing labels agree.

Checked inline · 3. An identity matrix inside a tensor · PDF code p. 24 · EPUB c3.xhtml · [ATG.idxColumns](ATG.lean#L263)

```lean
theorem idxColumns {U V C : Type} [DecidableEq C]
    (u : U) (x y : V × C) :
    (∀ p : U × C, idxBlock p x = idxBlock p y) ↔ x.2 = y.2
```

- Checked inside [ATG.idxColumns / k](ATG.lean#L270) · `:= h (u,x.2)`

## Lemma 3.3 · Counting visible entries.

With a and b internal choices and r crossing choices on each side, the rectangular array after deletion has ab times r squared entries. Of these, abr are occupied, leaving ab times r times the predecessor of r empty.

Checked inline · 3. An identity matrix inside a tensor · PDF code p. 26 · EPUB c3.xhtml · [ATG.idxEntries](ATG.lean#L287)

```lean
theorem idxEntries (a b r : Nat) :
    (a*r)*(b*r) = a*b*r + a*b*r*(r-1)
```


## Exercise 3.4 · An asymmetric test.

A left internal index has three choices, a right internal one has two, and a crossing index has four. Determine the size of the reduced array, its number of occupied entries and the fraction of the squared norm in one block.

Checked inline · 3. An identity matrix inside a tensor · PDF code p. 26 · EPUB c3.xhtml · [ATG.idxRectangle](ATG.lean#L304)

```lean
theorem idxRectangle :
    (3*4 : Nat) = 12 ∧ 2*4 = 8 ∧ (3*2)*4 = 24 ∧
    12*8 - 24 = 6*(4*3)
```


## Theorem 4.1 · A half unit per terminal.

If every isolated terminal sees at least n bits, twice the total edge capacity is at least three times n. Equality forces every reading to equal n and all three edge capacities to coincide.

Checked inline · 4. The price of crossing a cut · PDF code p. 29 · EPUB c4.xhtml · [ATG.idxTriangleBound](ATG.lean#L332)

```lean
theorem idxTriangleBound (x y z n : Nat)
    (a : n ≤ x+z) (b : n ≤ x+y) (c : n ≤ y+z) :
    3*n ≤ 2*(x+y+z) ∧
    (3*n = 2*(x+y+z) →
      idxLoads x y z = (n,n,n) ∧ x = y ∧ y = z)
```


## Exercise 4.2 · Integral rounding.

For n odd determine the smallest total integer capacity satisfying the three cut inequalities. Produce a feasible choice attaining it.

Checked inline · 4. The price of crossing a cut · PDF code p. 29 · EPUB c4.xhtml · [ATG.idxRound](ATG.lean#L347)

```lean
theorem idxRound (x y z m : Nat) (a : 2*m+1 ≤ x+z)
    (b : 2*m+1 ≤ x+y) (c : 2*m+1 ≤ y+z) :
    3*m+2 ≤ x+y+z ∧
    idxLoads (m+1) (m+1) m = (2*m+1,2*m+2,2*m+1) ∧
    (m+1)+(m+1)+m = 3*m+2
```


## Proposition 4.3 · Feasibility certificate.

A triple of natural numbers occurs as the three loads of an integral network exactly when it satisfies the three triangle inequalities and has even sum.

Checked inline · 4. The price of crossing a cut · PDF code p. 31 · EPUB c4.xhtml · [ATG.idxFeasible](ATG.lean#L365)

```lean
theorem idxFeasible (a b c : Nat) :
    (∃ x y z, idxLoads x y z = (a,b,c)) ↔
    a ≤ b+c ∧ b ≤ a+c ∧ c ≤ a+b ∧
      ∃ h : Nat, a+b+c = 2*h
```


## Exercise 4.4 · A missing network.

The shared bit has readings (1,1,1). Show that no network of integral edge capacities has exactly those readings. Give a network with exactly the readings of two independent shared bits.

Checked inline · 4. The price of crossing a cut · PDF code p. 31 · EPUB c4.xhtml · [ATG.idxTwice](ATG.lean#L385)

```lean
theorem idxTwice :
    (¬ ∃ x y z, idxLoads x y z = (1,1,1)) ∧
    idxLoads 1 1 1 = (2,2,2)
```


## Theorem 5.1 · The moving threshold.

The sum through n unit steps is the smaller of b and n minus a, truncated at zero.

Checked inline · 5. Reading the geometry of a line · PDF code p. 34 · EPUB c5.xhtml · [ATG.idxRunFormula](ATG.lean#L422)

```lean
theorem idxRunFormula (a b n : Nat) :
    idxRun a b n = min b n - a
```


## Exercise 5.2 · A station inserted in a wire.

For a ≤ b ≤ c compare a bit crossing from a to c with two separate bits, one shared between a,b and the other between b,c. Determine every threshold reading.

Checked inline · 5. Reading the geometry of a line · PDF code p. 34 · EPUB c5.xhtml · [ATG.idxSplitGap](ATG.lean#L438)

```lean
theorem idxSplitGap (a b c k : Nat) (p : a ≤ b) (q : b ≤ c) :
    idxVisible a c k = idxVisible a b k + idxVisible b c k
```


## Lemma 5.3 · Consistency through a chain.

If a stream of labels has equal neighbors at every step strictly before n, then every label through position n equals the first.

Checked inline · 5. Reading the geometry of a line · PDF code p. 36 · EPUB c5.xhtml · [ATG.idxAlong](ATG.lean#L455)

```lean
theorem idxAlong {C : Type} (f : Nat → C) (n : Nat)
    (h : ∀ k, k < n → f k = f (k+1)) (i : Nat) (p : i ≤ n) :
    f i = f 0
```


## Exercise 5.4 · Put a price on each gap.

Two consecutive gaps have lengths u and v. A network meets demand a on the first and b on the second. Show that increasing either capacity cannot lower its weighted cost. When can extra capacity be free?

Checked inline · 5. Reading the geometry of a line · PDF code p. 36 · EPUB c5.xhtml · [ATG.idxGapOrder](ATG.lean#L470)

```lean
theorem idxGapOrder (u v a b x y z : Nat)
    (h : a ≤ x) (j : b ≤ y) (hz : 0 < z) :
    u*a+v*b ≤ u*x+v*y ∧ (u*z = 0 ↔ u = 0)
```


## Proposition 6.1 · Three projected points.

Twice their range equals the sum of the three pair distances.

Checked inline · 6. From a projection to half a perimeter · PDF code p. 40 · EPUB c6.xhtml · [ATG.idxVariation](ATG.lean#L509)

```lean
theorem idxVariation (a b c : Nat) :
    2*idxRange a b c =
      idxDistance a b + idxDistance b c + idxDistance c a
```


## Exercise 6.2 · Why boundary order matters.

A path visits projected coordinates 0,3,1,4 and then returns to 0. Compare its variation with twice its range. Explain why summing the edges of an arbitrary tour would give a wrong cost.

Checked inline · 6. From a projection to half a perimeter · PDF code p. 41 · EPUB c6.xhtml · [ATG.idxBadOrder](ATG.lean#L522)

```lean
theorem idxBadOrder :
    idxDistance 0 3 + idxDistance 3 1 +
      idxDistance 1 4 + idxDistance 4 0 = 12 ∧
    2*(4-0 : Nat) < 12
```


## Lemma 6.3 · The detour charge.

If a triangle has integer side lengths a,b,c and integer half-perimeter p, then twice the increase from edge c to the whole triangle equals a plus b minus c. The increase vanishes exactly in the degenerate case c = a+b, assuming the corresponding triangle inequality.

Checked inline · 6. From a projection to half a perimeter · PDF code p. 42 · EPUB c6.xhtml · [ATG.idxDetour](ATG.lean#L538)

```lean
theorem idxDetour (a b c p : Nat) (h : 2*p = a+b+c)
    (t : c ≤ a+b) :
    2*(p-c) = a+b-c ∧ (p = c ↔ c = a+b)
```


## Exercise 6.4 · Independent copies.

Take m independent shared bits on the triangle of side lengths three, four and five. Compute twice the total half-perimeter charge and compare the cost of routing every bit separately along the legs.

Checked inline · 6. From a projection to half a perimeter · PDF code p. 42 · EPUB c6.xhtml · [ATG.idxLegs](ATG.lean#L550)

```lean
theorem idxLegs (m : Nat) :
    (3+4+5)*m = 2*(6*m) ∧ (3+4)*m - 6*m = m
```


## Theorem 7.1 · A finite cut certificate.

If every listed first reading is bounded by the second, the first accumulated value is at most the second accumulated value.

Checked inline · 7. A planar lower bound from ranks · PDF code p. 45 · EPUB c7.xhtml · [ATG.idxFiniteTest](ATG.lean#L587)

```lean
theorem idxFiniteTest (xs : List (Nat × Nat × Nat))
    (h : ∀ p ∈ xs, p.2.1 ≤ p.2.2) :
    (idxPairSum xs).1 ≤ (idxPairSum xs).2
```

- Checked inside [ATG.idxFiniteTest / e](ATG.lean#L594) · `:= h (w,x,y) (by simp)`
- Checked inside [ATG.idxFiniteTest / f](ATG.lean#L595) · `:= ih (fun p hp => h p (by simp [hp]))`

## Lemma 7.2 · Positive mass detects slack.

Suppose one tested pair has readings x strictly below y and has positive weight w. If the remaining totals satisfy a ≤ b, then the full totals are strictly ordered.

Checked inline · 7. A planar lower bound from ranks · PDF code p. 47 · EPUB c7.xhtml · [ATG.idxSlack](ATG.lean#L610)

```lean
theorem idxSlack (w x y a b : Nat) (hw : 0 < w)
    (h : x < y) (k : a ≤ b) : w*x+a < w*y+b
```

- Checked inside [ATG.idxSlack / e](ATG.lean#L612) · `:= Nat.mul_lt_mul_of_pos_left h hw`

## Exercise 7.3 · An invisible cut.

Model a projected parallelogram by integers a,b,c,d in cyclic order with a+c = b+d. Show that the first and third projections cannot both be strictly below each of the other two.

Checked inline · 7. A planar lower bound from ranks · PDF code p. 47 · EPUB c7.xhtml · [ATG.idxNoSeparation](ATG.lean#L622)

```lean
theorem idxNoSeparation (a b c d : Int) (h : a+c = b+d) :
    ¬ (a < b ∧ a < d ∧ c < b ∧ c < d)
```


## Exercise 7.4 · A cost in three readings.

With AB of length three, BC of length five and AC of length four, find the masses and show that their weighted evaluation on arbitrary edge capacities gives precisely the network length.

Checked inline · 7. A planar lower bound from ranks · PDF code p. 48 · EPUB c7.xhtml · [ATG.idxWeighted](ATG.lean#L636)

```lean
theorem idxWeighted (x y z : Nat) :
    (x+z)+2*(x+y)+3*(y+z) = 3*x+5*y+4*z
```


## Proposition 8.1 · The envelope is expensive.

In units of twice the integrated weight, the load triples (n,n,0) and (0,n,n) each cost 2n. Their pointwise maximum costs 3n.

Checked inline · 8. A sum of networks can change the best cut · PDF code p. 51 · EPUB c8.xhtml · [ATG.idxEnvelope](ATG.lean#L662)

```lean
theorem idxEnvelope (n : Nat) :
    n+n+0 = 2*n ∧ 0+n+n = 2*n ∧
    max n 0 + max n n + max 0 n = 3*n
```


## Exercise 8.2 · Quantifiers in the wrong order.

Find, for every positive n, two lists of three readings for which every coordinate has a witness reaching n but neither list reaches n at every coordinate.

Checked inline · 8. A sum of networks can change the best cut · PDF code p. 52 · EPUB c8.xhtml · [ATG.idxOrder](ATG.lean#L677)

```lean
theorem idxOrder (n : Nat) (h : n > 0) :
    (∀ x, ∃ k, idxCandidate n k x = n) ∧
    ¬ ∃ k, ∀ x, idxCandidate n k x = n
```

- Checked inside [ATG.idxOrder / e](ATG.lean#L687) · `:= f (some k)`

## Lemma 8.3 · Bounding the excess.

For three edge capacities a,b,c and comparison values x,y,z, the excess across the isolated first terminal is at most the sum of all three positive edge excesses. Use natural subtraction for positive parts.

Checked inline · 8. A sum of networks can change the best cut · PDF code p. 54 · EPUB c8.xhtml · [ATG.idxExcess](ATG.lean#L705)

```lean
theorem idxExcess (a b c x y z : Nat) :
    (a+c)-(x+z) ≤ (a-x)+(b-y)+(c-z)
```


## Exercise 8.4 · Make the loss explicit.

Let the loads for two choices be (5,2,4) and (4,4,3). The cut weights are one, two and three. Compute both weighted totals, the weighted maximum profile and the smallest uniform slack for using the first choice everywhere.

Checked inline · 8. A sum of networks can change the best cut · PDF code p. 54 · EPUB c8.xhtml · [ATG.idxThreeCosts](ATG.lean#L716)

```lean
theorem idxThreeCosts :
    (5+2*2+3*4 : Nat) = 21 ∧ 4+2*4+3*3 = 21 ∧
    5+2*4+3*4 = 25 ∧ max (5-5) (max (4-2) (4-4)) = 2
```


## Example 9.1 · A family of large corrections.

For every integer k, the scaled target four is the sum of the approximate entry 3−32k, the correction 32k and a residual one. The correction is divisible by 32. The distance from the scaled target has no fixed upper bound as k grows.

Checked inline · 9. Keeping the two errors separate · PDF code p. 57 · EPUB c9.xhtml · [ATG.idxLargeError](ATG.lean#L743)

```lean
theorem idxLargeError :
    (∀ k : Int, (3-32*k)+32*k+1 = 4 ∧ 32 ∣ 32*k) ∧
    ∀ n : Nat, ∃ k : Int, (n:Int) < 4-(3-32*k)
```


## Exercise 9.2 · Uniqueness in a narrow window.

After clearing denominators suppose two decompositions of the same integer discrepancy use corrections divisible by 32 and residuals strictly between −16 and 16. Prove both parts agree. What happens at the endpoints?

Checked inline · 9. Keeping the two errors separate · PDF code p. 58 · EPUB c9.xhtml · [ATG.idxWindow](ATG.lean#L759)

```lean
theorem idxWindow (a b r s : Int) (e : 32*a+r = 32*b+s)
    (p : -16 < r ∧ r < 16) (q : -16 < s ∧ s < 16) :
    (a = b ∧ r = s) ∧ (0: Int)+16 = 32+(-16)
```


## Lemma 9.3 · An integer support bound.

For a list of nonnegative squared magnitudes in scaled integer units, the count of nonzero entries is at most the sum of the magnitudes.

Checked inline · 9. Keeping the two errors separate · PDF code p. 59 · EPUB c9.xhtml · [ATG.idxSupport](ATG.lean#L784)

```lean
theorem idxSupport (xs : List Nat) : idxNonzero xs ≤ xs.sum
```


## Exercise 9.4 · A drifting scale.

For a product with squared norm four per copy, let n = 2m. An error has squared norm 4 to the power m. Express the squared relative error as a reciprocal power and show that the absolute squared error grows at least linearly in m.

Checked inline · 9. Keeping the two errors separate · PDF code p. 60 · EPUB c9.xhtml · [ATG.idxDrift](ATG.lean#L798)

```lean
theorem idxDrift (m : Nat) :
    4^(2*m) = (4^m:Nat)*(4^m) ∧ m+1 ≤ 4^m
```


## Lemma 10.1 · Moving the loss.

If h is at most d, the budget inequality is equivalent to the lower bound (d−h)r ≤ dR.

Checked inline · 10. What each error can do alone · PDF code p. 62 · EPUB c10.xhtml · [ATG.arRetained](ATG.lean#L831)

```lean
theorem arRetained (h d r R : Nat) (u : h ≤ d) :
    arBudget h d r R ↔ (d-h)*r ≤ d*R
```

- Checked inside [ATG.arRetained / k](ATG.lean#L835) · `:= Nat.mul_le_mul_right r u`

## Exercise 10.2 · A cutoff between integers.

For rank seventeen and relative error at most one third, how many of the seventeen singular directions must the approximant retain in the sense of rank? Check that losing one direction actually fits the budget.

Checked inline · 10. What each error can do alone · PDF code p. 63 · EPUB c10.xhtml · [ATG.arRound](ATG.lean#L845)

```lean
theorem arRound (R : Nat) :
    arBudget 1 9 17 R ↔ 16 ≤ R
```


## Proposition 10.3 · An odd minor.

Subtracting any twice-integral two by two matrix from the identity leaves a nonzero determinant.

Checked inline · 10. What each error can do alone · PDF code p. 64 · EPUB c10.xhtml · [ATG.arOdd](ATG.lean#L867)

```lean
theorem arOdd (a b c d : Int) :
    arDet (1-2*a) (-2*b) (-2*c) (1-2*d) ≠ 0
```

- Checked inside [ATG.arOdd / h](ATG.lean#L869) · `: arDet (1-2*a) (-2*b) (-2*c) (1-2*d) = 1 + 2*(2*(a*d)-a-d-2*(b*c))`

## Exercise 10.4 · Remove the denominators.

Multiply Z in this example by M. Verify the zero determinant and the dependence of its rows using integer arithmetic.

Checked inline · 10. What each error can do alone · PDF code p. 65 · EPUB c10.xhtml · [ATG.arCollapse](ATG.lean#L889)

```lean
theorem arCollapse (m : Int) :
    arDet m (-(m*m)) (-1) m = 0 ∧
    m+m*(-1) = 0 ∧ -(m*m)+m*m = 0
```


## Lemma 11.1 · A list minimum.

Every nonempty list of natural numbers contains an entry no larger than every other entry.

Checked inline · 11. Find one accurate block · PDF code p. 68 · EPUB c11.xhtml · [ATG.arLeast](ATG.lean#L924)

```lean
theorem arLeast (xs : List Nat) (h : xs ≠ []) :
    ∃ a ∈ xs, ∀ y ∈ xs, a ≤ y
```


## Proposition 11.2 · Paying for every block.

If a is at most every entry of a finite list, the number of entries times a is at most their sum.

Checked inline · 11. Find one accurate block · PDF code p. 70 · EPUB c11.xhtml · [ATG.arCharge](ATG.lean#L952)

```lean
theorem arCharge (xs : List Nat) (a : Nat)
    (h : ∀ y ∈ xs, a ≤ y) : arSmall xs a
```

- Checked inside [ATG.arCharge / k](ATG.lean#L958) · `:= ih (fun y p => h y (List.mem_cons_of_mem x p))`
- Checked inside [ATG.arCharge / u](ATG.lean#L959) · `:= h x (by simp)`

## Theorem 11.3 · Select a representative.

Given a nonempty list of squared errors in common units, some entry times the number of blocks is at most the sum of all entries.

Checked inline · 11. Find one accurate block · PDF code p. 70 · EPUB c11.xhtml · [ATG.arBlock](ATG.lean#L970)

```lean
theorem arBlock (xs : List Nat) (h : xs ≠ []) :
    ∃ a ∈ xs, arSmall xs a
```


## Exercise 11.4 · A risky fixed choice.

Three blocks have squared errors 10, 1 and 1 in common units. The proposed budget per block is four. Check that the first block fails while the average criterion succeeds. Could a fourth block of squared error five be added without changing this budget?

Checked inline · 11. Find one accurate block · PDF code p. 71 · EPUB c11.xhtml · [ATG.arRisk](ATG.lean#L985)

```lean
theorem arRisk :
    ¬ arSmall [10,1,1] 10 ∧ arSmall [10,1,1] 1 ∧
    [10,1,1,5].sum > (4*4 : Nat)
```


## Lemma 12.1 · A rotation with a denominator.

The sum of the squares of the transformed numerators equals twenty-five times the original sum of squares.

Checked inline · 12. The kernel must be paid for · PDF code p. 75 · EPUB c12.xhtml · [ATG.arRotate](ATG.lean#L1025)

```lean
theorem arRotate (x y : Int) :
    arRotX x y * arRotX x y + arRotY x y * arRotY x y =
      25*(x*x+y*y)
```


## Exercise 12.2 · What did the rotation lose?

Rotate the pair (2,0). Show that its first new coordinate is not an integer although its former entries were both even. Check the equality of squared norms after clearing denominators.

Checked inline · 12. The kernel must be paid for · PDF code p. 75 · EPUB c12.xhtml · [ATG.arRotGrid](ATG.lean#L1043)

```lean
theorem arRotGrid :
    ¬ (5 : Int) ∣ arRotX 2 0 ∧
    arRotX 2 0 * arRotX 2 0 + arRotY 2 0 * arRotY 2 0 = 100
```


## Proposition 12.3 · Strict positivity in a rational budget.

Let h/d be a squared error allowance strictly below one with natural h,d. For positive r the cleared inequality dr ≤ ds+hr forces positive s.

Checked inline · 12. The kernel must be paid for · PDF code p. 76 · EPUB c12.xhtml · [ATG.arLive](ATG.lean#L1055)

```lean
theorem arLive (r s h d : Nat) (hr : 0 < r) (hd : h < d)
    (e : arBudget h d r s) : 0 < s
```

- Checked inside [ATG.arLive / k](ATG.lean#L1057) · `:= Nat.mul_lt_mul_of_pos_right hd hr`

## Exercise 12.4 · How many directions at half error?

For relative error one half and a block of size 101, determine the least rank allowed by the kernel estimate.

Checked inline · 12. The kernel must be paid for · PDF code p. 76 · EPUB c12.xhtml · [ATG.arHalf](ATG.lean#L1071)

```lean
theorem arHalf (s : Nat) : arBudget 1 4 101 s ↔ 76 ≤ s
```


## Proposition 13.1 · The first forced factor.

If ad−bc vanishes, the two-row mixed determinant is divisible by m for all integer entries and m.

Checked inline · 13. How much of a minor comes from divisible rows? · PDF code p. 80 · EPUB c13.xhtml · [ATG.arMixedFactor](ATG.lean#L1111)

```lean
theorem arMixedFactor (a b c d u v w z m : Int)
    (h : arDet a b c d = 0) :
    m ∣ arMixedRows a b c d u v w z m
```


## Lemma 13.2 · A common exponent.

Let j ≤ R ≤ s be natural. The power M to the exponent s−R divides the power M to the exponent s−j over the integers.

Checked inline · 13. How much of a minor comes from divisible rows? · PDF code p. 80 · EPUB c13.xhtml · [ATG.arUniform](ATG.lean#L1129)

```lean
theorem arUniform (M : Int) (j R s : Nat) (h : j ≤ R)
    (k : R ≤ s) : M^(s-R) ∣ M^(s-j)
```


## Exercise 13.3 · Cancellation cannot remove the common factor.

Given a list of signed determinant contributions, each divisible by a fixed integer, prove the same divisibility for their sum.

Checked inline · 13. How much of a minor comes from divisible rows? · PDF code p. 81 · EPUB c13.xhtml · [ATG.arSumFactor](ATG.lean#L1141)

```lean
theorem arSumFactor (M : Int) (xs : List Int)
    (h : ∀ x ∈ xs, M ∣ x) : M ∣ xs.sum
```


## Exercise 13.4 · Audit the denominator tax.

Compare the cleared exponent (q+b)(s−R) with the exponent bs paid to return to the original determinant. Simplify the net exponent in signed arithmetic.

Checked inline · 13. How much of a minor comes from divisible rows? · PDF code p. 81 · EPUB c13.xhtml · [ATG.arTax](ATG.lean#L1157)

```lean
theorem arTax (q b s R : Int) :
    (q+b)*(s-R)-b*s = q*(s-R)-b*R ∧
    (2+3)*(5-3)-3*5 = (-5 : Int)
```


## Theorem 14.1 · The orthogonality defect.

For integer coordinates a,b,c,d, the squared determinant plus the squared dot product is the product of the two row energies.

Checked inline · 14. How large can the same minor be? · PDF code p. 85 · EPUB c14.xhtml · [ATG.arArea](ATG.lean#L1198)

```lean
theorem arArea (a b c d : Int) :
    arDet a b c d * arDet a b c d + (a*c+b*d)*(a*c+b*d) =
      arEnergy a b * arEnergy c d
```


## Lemma 14.2 · The equal-energy defect.

For two integer energies x and y, their squared sum minus four times their product is the square of their difference.

Checked inline · 14. How large can the same minor be? · PDF code p. 86 · EPUB c14.xhtml · [ATG.arImbalance](ATG.lean#L1220)

```lean
theorem arImbalance (x y : Int) :
    (x+y)*(x+y)-4*(x*y) = (x-y)*(x-y)
```


## Exercise 14.3 · Recover the norm bound.

Use the two identities to show that four times the squared determinant is at most the square of total energy. When is equality possible over the reals?

Checked inline · 14. How large can the same minor be? · PDF code p. 86 · EPUB c14.xhtml · [ATG.arBoundTwo](ATG.lean#L1233)

```lean
theorem arBoundTwo (a b c d : Int) :
    4*(arDet a b c d * arDet a b c d) ≤
      (arEnergy a b + arEnergy c d)*
        (arEnergy a b + arEnergy c d)
```

- Checked inside [ATG.arBoundTwo / h](ATG.lean#L1237) · `:= arArea a b c d`
- Checked inside [ATG.arBoundTwo / k](ATG.lean#L1238) · `:= arImbalance (arEnergy a b) (arEnergy c d)`
- Checked inside [ATG.arBoundTwo / sq](ATG.lean#L1239) · `: ∀ x : Int, 0 ≤ x*x`
- Checked inside [ATG.arBoundTwo / n](ATG.lean#L1243) · `: 0 ≤ -x`
- Checked inside [ATG.arBoundTwo / j](ATG.lean#L1246) · `:= sq (a*c+b*d)`
- Checked inside [ATG.arBoundTwo / l](ATG.lean#L1247) · `:= sq (arEnergy a b-arEnergy c d)`

## Exercise 14.4 · A nonprincipal witness.

Give a rank-one matrix of size two all of whose principal minors of order one vanish. For an entry of size one in such a witness, which term of J−F accounts for the full value?

Checked inline · 14. How large can the same minor be? · PDF code p. 87 · EPUB c14.xhtml · [ATG.arOffDiagonal](ATG.lean#L1257)

```lean
theorem arOffDiagonal :
    let m := fun i j : Bool => if !i && j then 1 else (0:Int)
    m false true = 1 ∧ (∀ i, m i i = 0) ∧
      arDet (m false false) (m false true)
        (m true false) (m true true) = 0
```


## Lemma 15.1 · Collect rank terms.

Suppose a cleared logarithmic bound says vqs ≤ v(q+b)R + us, with u ≤ vq. Then s times the margin is at most v(q+b)R.

Checked inline · 15. The cut estimate with two errors · PDF code p. 91 · EPUB c15.xhtml · [ATG.arCollect](ATG.lean#L1305)

```lean
theorem arCollect (v q b R s u : Nat) (h : u ≤ v*q)
    (e : v*q*s ≤ v*(q+b)*R + u*s) :
    s * arMargin q v u ≤ v*(q+b)*R
```

- Checked inside [ATG.arCollect / k](ATG.lean#L1308) · `:= Nat.mul_le_mul_right s h`

## Theorem 15.2 · Transfer two lower estimates.

Assume ar ≤ ds and s times m is at most wR for natural quantities. Then arm ≤ dwR.

Checked inline · 15. The cut estimate with two errors · PDF code p. 92 · EPUB c15.xhtml · [ATG.arTransfer](ATG.lean#L1320)

```lean
theorem arTransfer (a r d s m w R : Nat) (h : a*r ≤ d*s)
    (k : s*m ≤ w*R) : a*r*m ≤ d*w*R
```


## Exercise 15.3 · The easy rank branch.

Prove the same cleared bound when R ≥ s, ar ≤ ds and m ≤ w. Explain why no determinant estimate is needed.

Checked inline · 15. The cut estimate with two errors · PDF code p. 92 · EPUB c15.xhtml · [ATG.arEasy](ATG.lean#L1335)

```lean
theorem arEasy (a r d s m w R : Nat) (h : a*r ≤ d*s)
    (k : s ≤ R) (u : m ≤ w) : a*r*m ≤ d*w*R
```


## Exercise 15.4 · The scalar obstruction.

Show that a unit entry cannot be canceled by an even correction with residual strictly between minus one and one.

Checked inline · 15. The cut estimate with two errors · PDF code p. 93 · EPUB c15.xhtml · [ATG.arUnitEntry](ATG.lean#L1351)

```lean
theorem arUnitEntry (z : Int) :
    1-2*z ≤ -1 ∨ 1 ≤ 1-2*z
```


## Exercise 16.1 · The cost of the second error.

Determine the two integer thresholds obtained from the coarse two-error certificate and the norm-only estimate. Compare cleared inequalities, keeping the relative norm bound fixed.

Checked inline · 16. Numerical certificates and a family near equality · PDF code p. 95 · EPUB c16.xhtml · [ATG.arCoarse](ATG.lean#L1373)

```lean
theorem arCoarse (R : Nat) :
    (16*101*3 ≤ 25*6*R ↔ 33 ≤ R) ∧
    (16*101 ≤ 25*R ↔ 65 ≤ R)
```


## Lemma 16.2 · A rational upper bound.

The integer comparison certifying log₂(7/4) below five sixths holds, with the stated positive slack.

Checked inline · 16. Numerical certificates and a family near equality · PDF code p. 96 · EPUB c16.xhtml · [ATG.arLogCertificate](ATG.lean#L1388)

```lean
theorem arLogCertificate :
    (7:Nat)^6 + 13423 = 2^5*4^6 ∧ (7:Nat)^6 < 2^5*4^6
```


## Proposition 16.3 · Certifying thirty-five.

Given the two cleared inequalities 16 times 101 at most 25s and 19s at most 36R, prove R at least thirty-five.

Checked inline · 16. Numerical certificates and a family near equality · PDF code p. 97 · EPUB c16.xhtml · [ATG.arRefine](ATG.lean#L1400)

```lean
theorem arRefine (s R : Nat) (h : 16*101 ≤ 25*s)
    (k : 19*s ≤ 36*R) : 35 ≤ R
```

- Checked inside [ATG.arRefine / u](ATG.lean#L1402) · `:= arTransfer 16 101 25 s 19 36 R h (by rw [Nat.mul_comm]; exact k)`

## Exercise 16.4 · A sharpness experiment with repeated pairs.

Take a target identity of size 2k. Repeat the rank-one two by two construction of Chapter 10 on each diagonal block, with no other entries. Determine the rank ratio and the squared relative error for M = 2 raised to q and b = q.

Checked inline · 16. Numerical certificates and a family near equality · PDF code p. 98 · EPUB c16.xhtml · [ATG.arPairs](ATG.lean#L1420)

```lean
theorem arPairs (k M q : Nat) :
    2*M^2*k = M^2*(2*k) ∧ 2*k = k+k ∧ q+q = 2*q
```


## Lemma 17.1 · Check the two rational comparisons.

Verify the integer inequalities used to bound 1/√3 by 3/5 and log₂(8/5) by 3/4.

Checked inline · 17. Many copies and a uniform loss in bits · PDF code p. 101 · EPUB c17.xhtml · [ATG.arUniformLog](ATG.lean#L1454)

```lean
theorem arUniformLog :
    (5:Nat)^2 < 3*3^2 ∧ (8:Nat)^4 < 2^3*5^4
```


## Proposition 17.2 · A common four-bit allowance.

For natural b,q with b ≤ q and q positive, the cleared comparison 3r(4q−3) ≤ 16(q+b)R implies r ≤ 16R.

Checked inline · 17. Many copies and a uniform loss in bits · PDF code p. 101 · EPUB c17.xhtml · [ATG.arFourBits](ATG.lean#L1465)

```lean
theorem arFourBits (r R q b : Nat) (h : b ≤ q) (k : 0 < q)
    (e : 3*r*(4*q-3) ≤ 16*(q+b)*R) : r ≤ 16*R
```

- Checked inside [ATG.arFourBits / u](ATG.lean#L1467) · `: 2*r*q ≤ 3*r*(4*q-3)`
- Checked inside [ATG.arFourBits / t](ATG.lean#L1469) · `: 16*(q+b)*R ≤ 16*(2*q)*R`
- Checked inside [ATG.arFourBits / w](ATG.lean#L1471) · `:= Nat.le_trans u (Nat.le_trans e t)`

## Exercise 17.3 · Losing copies rather than bits.

Suppose the basic crossing index has size two. If 2 raised to n is at most sixteen times R and n is at least four, show that R is at least 2 raised to n−4.

Checked inline · 17. Many copies and a uniform loss in bits · PDF code p. 102 · EPUB c17.xhtml · [ATG.arFourCopies](ATG.lean#L1483)

```lean
theorem arFourCopies (n R : Nat) (h : 4 ≤ n)
    (e : 2^n ≤ 16*R) : 2^(n-4) ≤ R
```

- Checked inside [ATG.arFourCopies / p](ATG.lean#L1485) · `: 16*2^(n-4) = (2:Nat)^n`

## Exercise 17.4 · What a uniform loss integrates to.

In integer units let weights a and b be given on two cuts. Suppose the target readings x and y are at most the achieved readings u and v plus the same loss k. Show that the total loss is at most k times the sum of the weights.

Checked inline · 17. Many copies and a uniform loss in bits · PDF code p. 103 · EPUB c17.xhtml · [ATG.arWeight](ATG.lean#L1501)

```lean
theorem arWeight (a b x y u v k : Nat) (h : x ≤ u+k)
    (j : y ≤ v+k) : a*x+b*y ≤ a*u+b*v+(a+b)*k
```

- Checked inside [ATG.arWeight / p](ATG.lean#L1503) · `:= Nat.mul_le_mul_left a h`
- Checked inside [ATG.arWeight / t](ATG.lean#L1504) · `:= Nat.mul_le_mul_left b j`

## Proposition 18.1 · Repeated blocks.

The value of n direct copies of x is n times the value of x, with the empty direct sum assigned value zero.

Checked inline · 18. A price before taking logarithms · PDF code p. 109 · EPUB c18.xhtml · [ATG.spCopiesPrice](ATG.lean#L1563)

```lean
theorem spCopiesPrice {T : Type} (p : SpPrice T) (x : T)
    (n : Nat) : p.price (spCopies p x n) = n*p.price x
```


## Lemma 18.2 · Rank bounds in the model.

If the unit is below x and x is below r copies of the unit, the value of x lies between one and r.

Checked inline · 18. A price before taking logarithms · PDF code p. 109 · EPUB c18.xhtml · [ATG.spRankBounds](ATG.lean#L1576)

```lean
theorem spRankBounds {T : Type} (p : SpPrice T) (x : T)
    (r : Nat) (l : p.below p.unit x)
    (u : p.below x (spCopies p p.unit r)) :
    1 ≤ p.price x ∧ p.price x ≤ r
```


## Exercise 18.3 · Invariance without a basis.

Prove that two opposite restrictions force equal prices. Does this use the product or direct sum axioms?

Checked inline · 18. A price before taking logarithms · PDF code p. 110 · EPUB c18.xhtml · [ATG.spMutual](ATG.lean#L1592)

```lean
theorem spMutual {T : Type} (p : SpPrice T) (x y : T)
    (h : p.below x y) (k : p.below y x) :
    p.price x = p.price y
```


## Exercise 18.4 · The trivial cut fails.

At a normalized unit the sum of two unit blocks cannot have value one. Show also that a product with the unit leaves the price fixed.

Checked inline · 18. A price before taking logarithms · PDF code p. 110 · EPUB c18.xhtml · [ATG.spUnitTest](ATG.lean#L1604)

```lean
theorem spUnitTest {T : Type} (p : SpPrice T) (x : T) :
    p.price (p.blocks p.unit p.unit) ≠ 1 ∧
    p.price (p.prod x p.unit) = p.price x
```


## Lemma 19.1 · Product powers.

For the alphabet model the price of d to the nth power is the nth power of the price.

Checked inline · 19. How the station set sets the scale · PDF code p. 113 · EPUB c19.xhtml · [ATG.spAlphabetPower](ATG.lean#L1640)

```lean
theorem spAlphabetPower (p : SpAlphabet) (d n : Nat) :
    p.f (d^n) = (p.f d)^n
```


## Proposition 19.2 · The dyadic sandwich.

If d to the nth power lies between two specified consecutive powers of two, the corresponding unlogged prices obey the power inequalities with bases f(d) and f(2).

Checked inline · 19. How the station set sets the scale · PDF code p. 113 · EPUB c19.xhtml · [ATG.spSandwich](ATG.lean#L1653)

```lean
theorem spSandwich (p : SpAlphabet) (d n k : Nat)
    (l : 2^k ≤ d^n) (r : d^n < 2^(k+1)) :
    (p.f 2)^k ≤ (p.f d)^n ∧ (p.f d)^n ≤ (p.f 2)^(k+1)
```


## Exercise 19.3 · Zero cost of a bit.

Under the preceding sandwich assumptions, if f(2) equals one, determine the nth power of f(d).

Checked inline · 19. How the station set sets the scale · PDF code p. 114 · EPUB c19.xhtml · [ATG.spFreeAlphabet](ATG.lean#L1666)

```lean
theorem spFreeAlphabet (p : SpAlphabet) (d n k : Nat)
    (l : 2^k ≤ d^n) (r : d^n < 2^(k+1)) (h : p.f 2 = 1) :
    (p.f d)^n = 1
```

- Checked inside [ATG.spFreeAlphabet / a](ATG.lean#L1669) · `:= spSandwich p d n k l r`

## Exercise 19.4 · Check the cube.

Express this last change of unlogged price without fractional powers by cubing the predicted outer price and squaring the original price. Show that leaving the price unchanged fails this test.

Checked inline · 19. How the station set sets the scale · PDF code p. 115 · EPUB c19.xhtml · [ATG.spOuterScale](ATG.lean#L1689)

```lean
theorem spOuterScale :
    (4:Nat)^3 = 8^2 ∧ (8:Nat)^3 ≠ 8^2
```


## Lemma 20.1 · An absent label.

If a does not occur in the list, its matching sum is zero.

Checked inline · 20. Moving a factor across the plane · PDF code p. 118 · EPUB c20.xhtml · [ATG.spAbsent](ATG.lean#L1717)

```lean
theorem spAbsent {A : Type} [DecidableEq A] (a : A) (g : A → Int)
    (xs : List A) (h : a ∉ xs) : spSelect a g xs = 0
```


## Proposition 20.2 · Recovering the coefficient.

On a list without repetitions that contains a the matching sum is exactly g(a).

Checked inline · 20. Moving a factor across the plane · PDF code p. 118 · EPUB c20.xhtml · [ATG.spRecover](ATG.lean#L1733)

```lean
theorem spRecover {A : Type} [DecidableEq A] (a : A) (g : A → Int)
    (xs : List A) (h : xs.Nodup) (k : a ∈ xs) :
    spSelect a g xs = g a
```

- Checked inside [ATG.spRecover / t](ATG.lean#L1742) · `:= spAbsent a g xs u`
- Checked inside [ATG.spRecover / q](ATG.lean#L1745) · `:= ih v ((List.mem_cons.mp k).resolve_left e)`

## Exercise 20.3 · Concatenating moves.

Given a move from x to y and one from y to z with separate costs in the two directions, show that the forward costs add and the backward costs add.

Checked inline · 20. Moving a factor across the plane · PDF code p. 120 · EPUB c20.xhtml · [ATG.spJoinMoves](ATG.lean#L1770)

```lean
theorem spJoinMoves (x y z a b c d : Int) (h : SpMove x y a b)
    (k : SpMove y z c d) : SpMove x z (a+c) (d+b)
```


## Exercise 20.4 · How much separation survives?

Two nonzero tensors have prices x and y with x strictly greater than y. They move independently with symmetric costs a and b. Give a condition on the old gap ensuring that the new order remains strict. Show that equality in this condition could allow a tie.

Checked inline · 20. Moving a factor across the plane · PDF code p. 120 · EPUB c20.xhtml · [ATG.spStableGap](ATG.lean#L1782)

```lean
theorem spStableGap (x y u v a b : Int) (h : SpMove x u a a)
    (k : SpMove y v b b) (l : a+b < x-y) :
    v < u ∧ (SpMove 2 1 1 1 ∧ SpMove 0 1 1 1)
```


## Lemma 21.1 · Removing the tags.

Projecting every entry of an injected list onto its original coordinate recovers the list, regardless of its length.

Checked inline · 21. Merging separate blocks · PDF code p. 122 · EPUB c21.xhtml · [ATG.spMerge](ATG.lean#L1812)

```lean
theorem spMerge {J A : Type} (j : J) (xs : List A) :
    (spBlock j xs).map Prod.snd = xs
```


## Proposition 21.2 · A uniform bill.

The sum of a list of prices bounded by u is at most its length times u.

Checked inline · 21. Merging separate blocks · PDF code p. 124 · EPUB c21.xhtml · [ATG.spCeilingSum](ATG.lean#L1847)

```lean
theorem spCeilingSum (xs : List Nat) (u : Nat)
    (h : SpCeiling xs u) : xs.sum ≤ xs.length*u
```

- Checked inside [ATG.spCeilingSum / a](ATG.lean#L1852) · `:= h x (by simp)`
- Checked inside [ATG.spCeilingSum / b](ATG.lean#L1853) · `:= ih (fun y k => h y (List.mem_cons_of_mem x k))`

## Exercise 21.3 · One expensive method.

A first method costs p in unlogged units. Each other price is at most u. Compare keeping the first price separate with charging every term the price p when u is at most p.

Checked inline · 21. Merging separate blocks · PDF code p. 124 · EPUB c21.xhtml · [ATG.spTwoTiers](ATG.lean#L1864)

```lean
theorem spTwoTiers (xs : List Nat) (p u : Nat)
    (h : SpCeiling xs u) (k : u ≤ p) :
    (p::xs).sum ≤ p+xs.length*u ∧
    p+xs.length*u ≤ (p::xs).length*p
```

- Checked inside [ATG.spTwoTiers / a](ATG.lean#L1868) · `:= spCeilingSum xs u h`
- Checked inside [ATG.spTwoTiers / b](ATG.lean#L1869) · `:= Nat.mul_le_mul_left xs.length k`

## Exercise 21.4 · An exact model of equality.

In the repeated-block model take m copies of the unit. Show that every upper bound on their total price must be at least m. Is a multiplicative factor smaller than m always possible when each price is one?

Checked inline · 21. Merging separate blocks · PDF code p. 125 · EPUB c21.xhtml · [ATG.spSharp](ATG.lean#L1883)

```lean
theorem spSharp (p : SpPrice T) (m b : Nat)
    (h : p.price (spCopies p p.unit m) ≤ b) : m ≤ b
```


## Lemma 22.1 · A constant translation.

If u is the least upper bound of f, then u plus c is the least upper bound of the function j sent to f(j) plus c.

Checked inline · 22. A supremum over compatible systems · PDF code p. 128 · EPUB c22.xhtml · [ATG.spTranslate](ATG.lean#L1916)

```lean
theorem spTranslate {J : Type} (f : J → Int) (u c : Int)
    (h : SpSup f u) : SpSup (fun j => f j+c) (u+c)
```

- Checked inside [ATG.spTranslate / a](ATG.lean#L1920) · `:= h.up j`
- Checked inside [ATG.spTranslate / a](ATG.lean#L1923) · `:= h.least (b-c) (by intro j have e := k j omega)`
- Checked inside [ATG.spTranslate / e](ATG.lean#L1925) · `:= k j`

## Proposition 22.2 · The price of a product.

Suppose f and g have respective least upper bounds u and v, and the pointwise sum has least upper bound w. Then w is at most u plus v.

Checked inline · 22. A supremum over compatible systems · PDF code p. 129 · EPUB c22.xhtml · [ATG.spSubadditive](ATG.lean#L1936)

```lean
theorem spSubadditive {J : Type} (f g : J → Int) (u v w : Int)
    (a : SpSup f u) (b : SpSup g v)
    (h : SpSup (fun j => f j+g j) w) : w ≤ u+v
```

- Checked inside [ATG.spSubadditive / l](ATG.lean#L1941) · `:= a.up j`
- Checked inside [ATG.spSubadditive / k](ATG.lean#L1942) · `:= b.up j`

## Exercise 22.3 · Two incompatible witnesses.

On two indices give f the values 0 and 3 and g the values 3 and 0. Compare the maximum of the pointwise sum with the sum of the maxima. What conclusion about planar systems is warranted?

Checked inline · 22. A supremum over compatible systems · PDF code p. 129 · EPUB c22.xhtml · [ATG.spSeparate](ATG.lean#L1952)

```lean
theorem spSeparate :
    max ((0:Int)+3) (3+0) < max (0:Int) 3 + max (3:Int) 0
```


## Exercise 22.4 · A uniform allowance.

Suppose the price in every system is bounded by a fixed allowance c plus the price of a selected summand, where the selection may depend on the system. All summands are uniformly bounded by L. Prove the least upper bound is at most L plus c.

Checked inline · 22. A supremum over compatible systems · PDF code p. 130 · EPUB c22.xhtml · [ATG.spAnyWitness](ATG.lean#L1966)

```lean
theorem spAnyWitness {J K : Type} (f : J → Int) (g : J → K → Int)
    (u L c : Int) (a : SpSup f u)
    (b : ∀ j, ∃ k, f j ≤ g j k+c)
    (h : ∀ j k, g j k ≤ L) : u ≤ L+c
```

- Checked inside [ATG.spAnyWitness / l](ATG.lean#L1973) · `:= h j k`

## Lemma 23.1 · Reading a nonzero column.

Whenever a row and column belong to the indicated support, decoding the column gives that row.

Checked inline · 23. Three full ranks and a cheap presentation · PDF code p. 133 · EPUB c23.xhtml · [ATG.spDecodeHit](ATG.lean#L2012)

```lean
theorem spDecodeHit {J : Type} [DecidableEq J]
    (x : Option J) (c : Option J × Option J)
    (h : SpSupport x c) : spDecode c = some x
```


## Exercise 23.2 · One column in every row.

Given a chosen ordinary label j, produce a supporting column for any specified row. Explain why requiring such a j matters.

Checked inline · 23. Three full ranks and a cheap presentation · PDF code p. 134 · EPUB c23.xhtml · [ATG.spRowHit](ATG.lean#L2026)

```lean
theorem spRowHit {J : Type} (j : J) (x : Option J) :
    ∃ c, SpSupport x c
```


## Proposition 23.3 · Disjoint supports.

If the same column is supported in two rows then those rows agree.

Checked inline · 23. Three full ranks and a cheap presentation · PDF code p. 134 · EPUB c23.xhtml · [ATG.spDisjoint](ATG.lean#L2039)

```lean
theorem spDisjoint {J : Type} [DecidableEq J]
    (x y : Option J) (c : Option J × Option J)
    (h : SpSupport x c) (k : SpSupport y c) : x = y
```


## Exercise 23.4 · A strict separation certificate.

Double the two prices and exponentiate the base-two expressions. Check the resulting comparison at d equal to 32 and prove it holds for every d at least 27.

Checked inline · 23. Three full ranks and a cheap presentation · PDF code p. 135 · EPUB c23.xhtml · [ATG.spTriangleGap](ATG.lean#L2059)

```lean
theorem spTriangleGap (d : Nat) (h : 27 ≤ d) :
    27*(d-1)^2 < d^3 ∧ 27*(32-1)^2 < (32:Nat)^3
```

- Checked inside [ATG.spTriangleGap / a](ATG.lean#L2062) · `: (d-1)^2 < d^2`
- Checked inside [ATG.spTriangleGap / b](ATG.lean#L2065) · `:= Nat.mul_lt_mul_of_pos_left a (by decide : 0 < 27)`
- Checked inside [ATG.spTriangleGap / c](ATG.lean#L2066) · `:= Nat.mul_le_mul_right (d^2) h`

## Lemma 24.1 · Moving the saving inside the budget.

The cleared bound is equivalent to r times the saving being at most p times the sum of the size parameter and the saving, plus r times the constant.

Checked inline · 24. The planar theorem with two errors · PDF code p. 139 · EPUB c24.xhtml · [ATG.spRearrange](ATG.lean#L2111)

```lean
theorem spRearrange (p r B C s : Int) :
    SpLoss p r B C s ↔ r*s ≤ p*(B+s) + r*C
```


## Proposition 24.2 · A sum of methods.

Suppose the cleared theorem bounds the loss from a target w to an approximation price z. If z is at most a proposed maximal method price L plus overhead u, the bound also holds for the saving w minus L minus u.

Checked inline · 24. The planar theorem with two errors · PDF code p. 139 · EPUB c24.xhtml · [ATG.spSupply](ATG.lean#L2124)

```lean
theorem spSupply (p r B C w z L u : Int) (a : p < r)
    (h : SpLoss p r B C (w-z)) (k : z ≤ L+u) :
    SpLoss p r B C (w-L-u)
```

- Checked inside [ATG.spSupply / e](ATG.lean#L2127) · `:= Int.mul_le_mul_of_nonneg_left (show w-L-u ≤ w-z by omega) (show 0 ≤ r-p by omega)`

## Exercise 24.3 · A half-budget regime.

If the error parameter is at most one half, derive the weaker estimate s ≤ B + 2C for nonnegative B and C. Verify the endpoint t equal to one half by clearing denominators.

Checked inline · 24. The planar theorem with two errors · PDF code p. 140 · EPUB c24.xhtml · [ATG.spHalf](ATG.lean#L2138)

```lean
theorem spHalf (B C s : Int) :
    SpLoss 1 2 B C s ↔ s ≤ B+2*C
```


## Exercise 24.4 · The excluded endpoint.

In the purely algebraic inequality set p = r = 1 and assume B and C nonnegative. What restriction remains on s? Why does this forbid a limiting substitution at the endpoint?

Checked inline · 24. The planar theorem with two errors · PDF code p. 140 · EPUB c24.xhtml · [ATG.spBoundary](ATG.lean#L2150)

```lean
theorem spBoundary (B C : Int) (b : 0 ≤ B) (c : 0 ≤ C) :
    ∀ s, SpLoss 1 1 B C s
```


## Theorem 25.1 · Aggregate bound.

Suppose the stability estimate holds in the cleared model at size nB and target nw. If z is bounded by L plus u, then the combined bound holds.

Checked inline · 25. The lower bound per copy · PDF code p. 143 · EPUB c25.xhtml · [ATG.spAggregate](ATG.lean#L2186)

```lean
theorem spAggregate (p r n w L u B C z : Int)
    (a : p < r) (h : SpLoss p r (n*B) C (n*w-z))
    (k : z ≤ L+u) : SpCombined p r n w L u B C
```

- Checked inside [ATG.spAggregate / e](ATG.lean#L2189) · `:= spSupply p r (n*B) C (n*w) z L u a h k`

## Exercise 25.2 · Zero error in the displayed estimate.

Specialize the combined inequality to p equal to zero and r equal to one. Determine the finite lower bound for L. Does the constant C disappear?

Checked inline · 25. The lower bound per copy · PDF code p. 143 · EPUB c25.xhtml · [ATG.spNoErrorEstimate](ATG.lean#L2202)

```lean
theorem spNoErrorEstimate (n w L u B C : Int) :
    SpCombined 0 1 n w L u B C ↔ n*w-u-C ≤ L
```


## Lemma 25.3 · A uniform factor of two.

Let p,r be integers with 2p at most r. Suppose the cleared loss obeys (r−p)s ≤ k. Show that rs ≤ 2k whenever s is nonnegative.

Checked inline · 25. The lower bound per copy · PDF code p. 145 · EPUB c25.xhtml · [ATG.spTwiceLoss](ATG.lean#L2222)

```lean
theorem spTwiceLoss (p r s k : Int) (a : 2*p ≤ r)
    (b : 0 ≤ s) (h : (r-p)*s ≤ k) : r*s ≤ 2*k
```

- Checked inside [ATG.spTwiceLoss / l](ATG.lean#L2224) · `:= Int.mul_le_mul_of_nonneg_right (show r ≤ 2*(r-p) by omega) b`

## Exercise 25.4 · Which method is expensive?

Consider two methods at each n. One has cost n and the other zero, with the roles exchanged on every other n. Show that the maximum is always n and that either fixed method has zero cost at one of two successive positive indices. What quantifier cannot be exchanged?

Checked inline · 25. The lower bound per copy · PDF code p. 145 · EPUB c25.xhtml · [ATG.spChangingMax](ATG.lean#L2239)

```lean
theorem spChangingMax (n : Nat) :
    max (spFirst n) (spSecond n) = n ∧
    (spFirst n = 0 ∨ spFirst (n+1) = 0) ∧
    (spSecond n = 0 ∨ spSecond (n+1) = 0)
```


## Lemma 26.1 · Clearing a rational tolerance.

Suppose a nonnegative rational upper estimate for α is p/r with r positive. For positive q and nonnegative b the sufficient inequality p/r + b/(b+q) less than one becomes p(b+q) < rq. Verify the integer comparison after taking common denominators.

Checked inline · 26. When precision stops improving · PDF code p. 147 · EPUB c26.xhtml · [ATG.spAdmissible](ATG.lean#L2264)

```lean
theorem spAdmissible (p r b q : Int) :
    p*(b+q) + r*b < r*(b+q) ↔ p*(b+q) < r*q
```


## Exercise 26.2 · Denominator loss alone.

Set ε equal to zero. Simplify the loss numerator β B + C divided by 1 minus β to a term involving ρ B and a rescaled C. Verify the cleared identity.

Checked inline · 26. When precision stops improving · PDF code p. 147 · EPUB c26.xhtml · [ATG.spDenominator](ATG.lean#L2276)

```lean
theorem spDenominator (b q B C : Int) :
    b*B+(b+q)*C = b*B+q*C+b*C
```


## Proposition 26.3 · The two triangle thresholds.

Write t = p/r with 0 ≤ p < r. Compare the scaled lower bound after multiplying by 2(r−p) first with zero and then with the scaled unit rate. Verify the thresholds just found.

Checked inline · 26. When precision stops improving · PDF code p. 149 · EPUB c26.xhtml · [ATG.spTriangleThresholds](ATG.lean#L2301)

```lean
theorem spTriangleThresholds (p r : Int) :
    (0 < 3*(r-p)-6*p ↔ 3*p < r) ∧
    (2*(r-p) < 3*(r-p)-6*p ↔ 7*p < r)
```


## Exercise 26.4 · Exponential presentations.

In the triangle with t tending to zero and h equal to one third, what rate does the bound give? Clear denominators and show how it changes if h is one half instead.

Checked inline · 26. When precision stops improving · PDF code p. 150 · EPUB c26.xhtml · [ATG.spMethodCost](ATG.lean#L2316)

```lean
theorem spMethodCost :
    let rate := fun k : Int => 3*(6-k)
    rate 2 = 12 ∧ rate 3 = 9
```


## Exercise 27.1 · The two-component picture.

Model the split algebra of degree two by pairs with componentwise multiplication and sum of coordinates as trace. Write out the trace of a threefold product in these coordinates and verify the diagonal formula.

Checked inline · 27. What the field trace does to a tensor · PDF code p. 154 · EPUB c27.xhtml · [ATG.trcDiagonal](ATG.lean#L2351)

```lean
theorem trcDiagonal (x y z : Int × Int) :
    let m := fun a b : Int × Int => (a.1*b.1, a.2*b.2)
    let t := fun a : Int × Int => a.1+a.2
    t (m (m x y) z) = x.1*y.1*z.1+x.2*y.2*z.2
```


## Proposition 27.2 · The missing cross terms.

The product of the coordinate sums equals the sum of matched products plus the two mismatched products.

Checked inline · 27. What the field trace does to a tensor · PDF code p. 155 · EPUB c27.xhtml · [ATG.trcCross](ATG.lean#L2374)

```lean
theorem trcCross (u v : Int × Int) :
    trcPair u * trcPair v =
      trcDot u v + (u.1*v.2 + u.2*v.1)
```


## Exercise 27.3 · Which operation gives the shared index?

Find inputs on which the product of the traces is one but the trace of the product is zero.

Checked inline · 27. What the field trace does to a tensor · PDF code p. 155 · EPUB c27.xhtml · [ATG.trcSplitWitness](ATG.lean#L2387)

```lean
theorem trcSplitWitness :
    trcPair (1,0) * trcPair (0,1) = 1 ∧
    trcDot (1,0) (0,1) = 0
```


## Lemma 27.4 · Passing a common divisor through a trace.

Let a function t to the integers satisfy t(m(a)) = d times t(a) for every a. If each input entry is in the image of m then every output is a multiple of d.

Checked inline · 27. What the field trace does to a tensor · PDF code p. 156 · EPUB c27.xhtml · [ATG.trcPass](ATG.lean#L2409)

```lean
theorem trcPass {A J : Type} (d : Int) (m : A → A) (t : A → Int)
    (law : ∀ a, t (m a) = d*t a) (u : J → A)
    (h : ∀ j, ∃ a, u j = m a) : ∀ j, trcMultiple d (t (u j))
```


## Example 28.1 · A conjugate pair is one place.

A degree-six field has two real embeddings and two conjugate pairs. Check the numerator of the total archimedean weight and that of a selected set consisting of one real place and one complex place.

Checked inline · 28. Places and one denominator for an array · PDF code p. 159 · EPUB c28.xhtml · [ATG.trcPlaceCount](ATG.lean#L2434)

```lean
theorem trcPlaceCount :
    (2:Nat)*1 + 2*2 = 6 ∧ 2*(1+2) = 6
```


## Lemma 28.2 · Joining two denominator constraints.

For two entries with required denominator exponents a and b at a fixed prime, the simultaneous condition on an exponent e is that it reach the maximum. This maximum is no larger than the sum.

Checked inline · 28. Places and one denominator for an array · PDF code p. 161 · EPUB c28.xhtml · [ATG.trcCommon](ATG.lean#L2450)

```lean
theorem trcCommon (a b e : Nat) :
    ((a ≤ e ∧ b ≤ e) ↔ max a b ≤ e) ∧ max a b ≤ a+b
```


## Exercise 28.3 · Repeating an entry.

Consider the entries one twelfth, five eighteenths and another one twelfth. Compute the common denominator and compare with multiplying the denominators.

Checked inline · 28. Places and one denominator for an array · PDF code p. 161 · EPUB c28.xhtml · [ATG.trcDenominator](ATG.lean#L2461)

```lean
theorem trcDenominator :
    (2:Nat)^(max 2 (max 1 2)) * 3^(max 1 (max 2 1)) = 36 ∧
    12*18*12 = 72*36 ∧ 12 ∣ (36:Nat) ∧ 18 ∣ (36:Nat)
```


## Exercise 28.4 · Adding exponents.

Suppose each of t factors requires at most b denominator bits at a given prime. Prove that the sum of the recorded exponents is at most tb.

Checked inline · 28. Places and one denominator for an array · PDF code p. 162 · EPUB c28.xhtml · [ATG.trcBitSum](ATG.lean#L2476)

```lean
theorem trcBitSum (bs : List Nat) (b : Nat)
    (h : ∀ k ∈ bs, k ≤ b) : bs.sum ≤ bs.length*b
```

- Checked inside [ATG.trcBitSum / hx](ATG.lean#L2481) · `:= h x (by simp)`
- Checked inside [ATG.trcBitSum / ht](ATG.lean#L2482) · `:= ih (fun k e => h k (by simp [e]))`

## Proposition 29.1 · The diagonal pairing.

The trace of the product of x and y is twice the product of their constant coordinates plus four times the product of their θ coordinates.

Checked inline · 29. A quadratic trace computed in both coordinates · PDF code p. 164 · EPUB c29.xhtml · [ATG.trcQuadPair](ATG.lean#L2514)

```lean
theorem trcQuadPair (x y : TrcQuad) :
    trcTrace (trcMul x y) = 2*x.1*y.1+4*x.2*y.2
```


## Exercise 29.2 · The norm returns to the base field.

Show that multiplying an integral pair by its conjugate produces a pair with zero second coordinate. Identify the first.

Checked inline · 29. A quadratic trace computed in both coordinates · PDF code p. 165 · EPUB c29.xhtml · [ATG.trcNorm](ATG.lean#L2526)

```lean
theorem trcNorm (x : TrcQuad) :
    trcMul x (trcConj x) = (x.1*x.1-2*x.2*x.2,0)
```


## Theorem 29.3 · Recovering both coordinates.

The traces against the two cleared probes give precisely four times the pair of input coefficients, and equality of those readings implies equality of inputs.

Checked inline · 29. A quadratic trace computed in both coordinates · PDF code p. 166 · EPUB c29.xhtml · [ATG.trcDualProbe](ATG.lean#L2542)

```lean
theorem trcDualProbe (x y : TrcQuad) :
    let read := fun v =>
      (trcTrace (trcMul (2,0) v),trcTrace (trcMul (0,1) v))
    read x = (4*x.1,4*x.2) ∧ (read x = read y → x = y)
```


## Exercise 29.4 · An integral trace without an integral multiplier.

For ordinary integral pairs prove that pairing with 2 always gives a multiple of four, although the constant coordinate of 2 is not a multiple of four. What does this say about the sufficient divisibility test of Chapter 27?

Checked inline · 29. A quadratic trace computed in both coordinates · PDF code p. 167 · EPUB c29.xhtml · [ATG.trcExtraTwo](ATG.lean#L2563)

```lean
theorem trcExtraTwo :
    (∀ x : TrcQuad, trcMultiple 4 (trcTrace (trcMul (2,0) x))) ∧
    ¬ trcMultiple 4 2
```


## Lemma 30.1 · A split error.

In integer scalar coordinates let a be the unperturbed multiplier and h its perturbation. Applying a+h to u instead of a to y changes the result by hu plus a times the input error.

Checked inline · 30. A multiplier changes two error estimates · PDF code p. 169 · EPUB c30.xhtml · [ATG.trcShift](ATG.lean#L2594)

```lean
theorem trcShift (a h u y : Int) :
    (a+h)*u-a*y = h*u+a*(u-y)
```


## Exercise 30.2 · A complex pair.

Represent the multiplier by real and imaginary coordinates a,b and the principal value by c,d, initially integers. Compute the real coordinate of the sum of their product and the conjugate product. Why does the normalization need a half?

Checked inline · 30. A multiplier changes two error estimates · PDF code p. 170 · EPUB c30.xhtml · [ATG.trcAtComplex](ATG.lean#L2606)

```lean
theorem trcAtComplex (a b c d : Int) :
    (a*c-b*d)+(a*c-(-b)*(-d)) = 2*(a*c-b*d) ∧
    (a*d+b*c)+(a*(-d)+(-b)*c) = 0
```


## Proposition 30.3 · The sign of the correction.

Under the trace equation and the stated definition of E, verify the final decomposition in every integral coordinate.

Checked inline · 30. A multiplier changes two error estimates · PDF code p. 172 · EPUB c30.xhtml · [ATG.trcSigns](ATG.lean#L2629)

```lean
theorem trcSigns (Y A R G Z E : Int) (h : G = Y+A+R)
    (e : E = (-A-Z)-R) : Y = Z+G+E
```


## Exercise 30.4 · Error after summing embeddings.

Each of at most two to the power k contributions has norm at most two to the power L−Q. Determine a sufficient inequality on Q for total norm at most two to the negative power b. Check the exponent comparison.

Checked inline · 30. A multiplier changes two error estimates · PDF code p. 172 · EPUB c30.xhtml · [ATG.trcBitLoss](ATG.lean#L2640)

```lean
theorem trcBitLoss (k L Q b : Int) :
    k+L-Q ≤ -b ↔ k+L+b ≤ Q
```


## Lemma 31.1 · A polynomial family preserving a minor.

For arbitrary integer coordinates of two column vectors, the determinant of their two by two outer product vanishes.

Checked inline · 31. A uniform bound on a polynomial family · PDF code p. 175 · EPUB c31.xhtml · [ATG.trcOuter](ATG.lean#L2664)

```lean
theorem trcOuter (a b c d : Int) :
    (a*c)*(b*d)-(a*d)*(b*c) = 0
```


## Exercise 31.2 · Perturb one entry.

Start with the matrix of all ones. Add h to its last entry. Show that the determinant of the new matrix is h. Which step in a certificate argument would fail if a minor vanished only at the assigned point?

Checked inline · 31. A uniform bound on a polynomial family · PDF code p. 176 · EPUB c31.xhtml · [ATG.trcPerturb](ATG.lean#L2675)

```lean
theorem trcPerturb (h : Int) :
    1*(1+h)-1*1 = h ∧ (1*(1+h)-1*1 = 0 ↔ h = 0)
```


## Proposition 31.3 · Telescoping three factors.

Expand the change of a triple product as a sum of three terms, each containing only one difference, changing the factors in order from left to right.

Checked inline · 31. A uniform bound on a polynomial family · PDF code p. 176 · EPUB c31.xhtml · [ATG.trcTelescoping](ATG.lean#L2686)

```lean
theorem trcTelescoping (a b c x y z : Int) :
    a*b*c-x*y*z =
      (a-x)*b*c+x*(b-y)*c+x*y*(c-z)
```


## Exercise 31.4 · Two tests of a parameter.

View the displayed matrix as the map sending (a,b) to (a,zb). Determine when it kills the second coordinate vector and when it acts as the identity on every pair.

Checked inline · 31. A uniform bound on a polynomial family · PDF code p. 177 · EPUB c31.xhtml · [ATG.trcParameter](ATG.lean#L2703)

```lean
theorem trcParameter (z : Int) :
    let f := fun p : Int × Int => (p.1,z*p.2)
    (f (0,1) = (0,0) ↔ z = 0) ∧
    ((∀ p, f p = p) ↔ z = 1)
```


## Lemma 32.1 · A common grid.

Suppose every integer exponent in a list is at least −b. After shifting each by b, all the shifted exponents are nonnegative. Check also the converse entrywise.

Checked inline · 32. Changing the radix and keeping the denominator · PDF code p. 180 · EPUB c32.xhtml · [ATG.trcGrid](ATG.lean#L2736)

```lean
theorem trcGrid (js : List Int) (b : Int) :
    (∀ j ∈ js, -b ≤ j) ↔ (∀ j ∈ js, 0 ≤ j+b)
```

- Checked inside [ATG.trcGrid / k](ATG.lean#L2739) · `:= h j hj <;> omega`

## Exercise 32.2 · A finite tail with no fractions.

Show that after clearing a common denominator the first m terms of the geometric tail have numerators summing to two to the mth power minus one. Use the recurrence that doubles the old numerator sum and adds one.

Checked inline · 32. Changing the radix and keeping the denominator · PDF code p. 182 · EPUB c32.xhtml · [ATG.trcTail](ATG.lean#L2765)

```lean
theorem trcTail (n : Nat) : trcDigits n + 1 = 2^n
```


## Example 32.3 · A Laurent family with three coefficients.

Take W(z) = a/z + b + cz. Discard the negative exponent and evaluate at two. Express six times the retained answer as an integer combination of W(1), W(−1) and twice W(2).

Checked inline · 32. Changing the radix and keeping the denominator · PDF code p. 184 · EPUB c32.xhtml · [ATG.trcThreeSamples](ATG.lean#L2784)

```lean
theorem trcThreeSamples (a b c : Int) :
    -3*(a+b+c)+(-a+b-c)+4*(a+2*b+4*c) = 6*(b+2*c)
```


## Exercise 32.4 · Where does the logarithm enter?

Assume the original representation has at most two to the power k products per evaluation and the sample count is at most two to the power h. Bound the total number of products and state the resulting additive cost in P.

Checked inline · 32. Changing the radix and keeping the denominator · PDF code p. 184 · EPUB c32.xhtml · [ATG.trcSampleCount](ATG.lean#L2795)

```lean
theorem trcSampleCount (m r k h : Nat) (a : m ≤ 2^k)
    (b : r ≤ 2^h) : m*r ≤ 2^(k+h)
```


## Lemma 33.1 · Two estimates in one scale.

Suppose a lower estimate permits loss at most a from target y and an upper estimate gives value at most y−g+b. Then the proposed gap g is at most a+b. Here all quantities are measured in a common integral scale.

Checked inline · 33. A conditional obstruction from one trace per power · PDF code p. 187 · EPUB c33.xhtml · [ATG.trcBudget](ATG.lean#L2836)

```lean
theorem trcBudget (y v a b g : Int) (low : trcGap y v a)
    (high : v ≤ y-g+b) : g ≤ a+b
```


## Exercise 33.2 · A finite separation test.

Suppose both error budgets are at most a quarter of the positive gap, after clearing the common denominator. Prove that the two estimates cannot hold.

Checked inline · 33. A conditional obstruction from one trace per power · PDF code p. 188 · EPUB c33.xhtml · [ATG.trcNoRoom](ATG.lean#L2848)

```lean
theorem trcNoRoom (y v a b g : Int) (pos : 0 < g)
    (a₀ : 4*a ≤ g) (b₀ : 4*b ≤ g) (low : trcGap y v a) :
    ¬ v ≤ y-g+b
```

- Checked inside [ATG.trcNoRoom / h](ATG.lean#L2852) · `:= trcBudget y v a b g low high`

## Proposition 33.3 · Counting the retained descriptions.

Under the stated quadratic bounds on the terms and the Laurent range, the number of products after interpolation is at most three times t to the fourth power.

Checked inline · 33. A conditional obstruction from one trace per power · PDF code p. 189 · EPUB c33.xhtml · [ATG.trcTriangleCost](ATG.lean#L2865)

```lean
theorem trcTriangleCost (t m L : Nat) (h : 1 ≤ t)
    (a : m ≤ t^2) (b : L ≤ t^2) : m*(2*L+1) ≤ 3*t^4
```

- Checked inside [ATG.trcTriangleCost / u](ATG.lean#L2867) · `: 1 ≤ t^2`
- Checked inside [ATG.trcTriangleCost / v](ATG.lean#L2868) · `: 2*L+1 ≤ 3*t^2`

## Exercise 33.4 · Precision and denominator.

With b equal to t and q equal to t squared, identify β after cancellation. Which choice would instead keep β at one half?

Checked inline · 33. A conditional obstruction from one trace per power · PDF code p. 189 · EPUB c33.xhtml · [ATG.trcFraction](ATG.lean#L2880)

```lean
theorem trcFraction (t : Nat) :
    t*(t+1) = t^2+t ∧ 2*t = t+t
```


## Exercise 34.1 · The available radius.

Model the two losses by positive integer units q and a with q at most a. If the gain is at least eight times a, how much is left after removing q and five times a?

Checked inline · 34. Reading the adelic transfer argument · PDF code p. 193 · EPUB c34.xhtml · [ATG.trcRadius](ATG.lean#L2919)

```lean
theorem trcRadius (q a gain : Int) (h : q ≤ a)
    (k : 8*a ≤ gain) : 2*a ≤ -q-5*a+gain
```


## Lemma 34.2 · Residual exponent.

If a nonnegative gain parameter B₁ is at least nine times a nonnegative cost A₁, check after clearing thirds that the residual exponent 3A₁−2B₁/3 is at most −B₁/3.

Checked inline · 34. Reading the adelic transfer argument · PDF code p. 195 · EPUB c34.xhtml · [ATG.trcExponent](ATG.lean#L2935)

```lean
theorem trcExponent (a b : Int) (h : 9*a ≤ b) :
    9*a-2*b ≤ -b
```


## Exercise 34.3 · Retained factors.

In an integral model let g = 1/M with M at least eight, and let kM² be at most t. Verify 2k(1+g) at most tg/2 after clearing the denominator.

Checked inline · 34. Reading the adelic transfer argument · PDF code p. 195 · EPUB c34.xhtml · [ATG.trcExceptional](ATG.lean#L2946)

```lean
theorem trcExceptional (M k t : Nat) (h : 8 ≤ M)
    (u : k*(M*M) ≤ t) : 4*k*(M+1) ≤ t
```

- Checked inside [ATG.trcExceptional / e](ATG.lean#L2948) · `:= Nat.mul_le_mul_right M h`
- Checked inside [ATG.trcExceptional / b](ATG.lean#L2949) · `: 4*(M+1) ≤ M*M`

## Proposition 34.4 · Beating a fixed power.

Let J be at least two. If the exponent N is at least d+c+1, show that J to the power N dominates J to the power d times J to the power c times J.

Checked inline · 34. Reading the adelic transfer argument · PDF code p. 197 · EPUB c34.xhtml · [ATG.trcUniform](ATG.lean#L2965)

```lean
theorem trcUniform (J d c N : Nat) (h : 2 ≤ J) (k : d+c+1 ≤ N) :
    J^d * J^c * J ≤ J^N
```


## Proposition 35.1 · The pointwise estimate in bits.

Suppose r is at most sixteen times R, R is at most m times two raised to L, m is at most two raised to h, and L is at most u plus the slack. Then r is at most two raised to u plus the total loss in the exponent.

Checked inline · 35. One network that almost wins everywhere · PDF code p. 200 · EPUB c35.xhtml · [ATG.capOne](ATG.lean#L3005)

```lean
theorem capOne (r R m L u h s : Nat)
    (a : r ≤ 16*R) (d : R ≤ m*2^L)
    (e : m ≤ 2^h) (j : L ≤ u+s) :
    r ≤ 2^(u+capLoss h s)
```


## Theorem 35.2 · Integrate a uniform loss on a finite family.

If every row has its left reading bounded by its right reading plus k, the weighted sum of the left readings is bounded by that of the right readings plus k times the total mass.

Checked inline · 35. One network that almost wins everywhere · PDF code p. 203 · EPUB c35.xhtml · [ATG.capAll](ATG.lean#L3047)

```lean
theorem capAll (ps : List CapRow) (k : Nat)
    (h : ∀ p ∈ ps, capLeft p ≤ capRight p + k) :
    capSum capLeft ps ≤ capSum capRight ps +
      capSum (fun _ => 1) ps * k
```

- Checked inside [ATG.capAll / e](ATG.lean#L3054) · `:= Nat.mul_le_mul_left p.1 (h p (by simp))`
- Checked inside [ATG.capAll / d](ATG.lean#L3056) · `:= ih (by intro x hx exact h x (by simp [hx]))`

## Exercise 35.3 · A rejection test.

In the three-four-five triangle seek one hundred independent shared bits at all three vertices. Suppose there are at most eight summands and one network is within two bits of the maximum on each cut. Under the error hypotheses of this chapter, can that network cost 545?

Checked inline · 35. One network that almost wins everywhere · PDF code p. 204 · EPUB c35.xhtml · [ATG.capReject](ATG.lean#L3069)

```lean
theorem capReject (w : Nat)
    (h : 6*100 ≤ w + 6*capLoss 3 2) : 546 ≤ w
```


## Exercise 35.4 · A rate obstruction.

Repeat the target n times, at fixed locations, and suppose the selected input saves at least one unit of cost per copy. The mass is six. Suppose h and s are integer bounds for the presentation bits and slack with twelve times their sum at most n. How large can n be?

Checked inline · 35. One network that almost wins everywhere · PDF code p. 204 · EPUB c35.xhtml · [ATG.capRate](ATG.lean#L3081)

```lean
theorem capRate (n h s : Nat) (p : 12*(h+s) ≤ n)
    (g : n ≤ 6*capLoss h s) : n ≤ 48
```


## Lemma 36.1 · Exact feasibility.

The uniform slack is at most s exactly when every coordinate of the target triple is at most the corresponding candidate coordinate plus s.

Checked inline · 36. A triangle as a research seminar · PDF code p. 207 · EPUB c36.xhtml · [ATG.capFeasible](ATG.lean#L3114)

```lean
theorem capFeasible (m u : CapVec) (s : Nat) :
    capSlack m u ≤ s ↔
    m.1 ≤ u.1+s ∧ m.2.1 ≤ u.2.1+s ∧
      m.2.2 ≤ u.2.2+s
```


## Exercise 36.2 · Replace one long wire.

Compute the triples for these networks. If the edge BC in the second network grows to seven bits, find the new best uniform slack and identify a minimizing candidate.

Checked inline · 36. A triangle as a research seminar · PDF code p. 208 · EPUB c36.xhtml · [ATG.capReplace](ATG.lean#L3131)

```lean
theorem capReplace :
    capSlack (capLoads 0 5 0) (capLoads 6 0 6) = 0 ∧
    capSlack (12,7,7) (capLoads 6 0 6) = 1 ∧
    capSlack (12,7,7) (capLoads 0 7 0) = 12
```


## Proposition 36.3 · Gap identity.

When the envelope bounds the three readings, the cost of the candidate plus its weighted gap equals the envelope cost. The gap is at most six times the uniform slack.

Checked inline · 36. A triangle as a research seminar · PDF code p. 209 · EPUB c36.xhtml · [ATG.capCompare](ATG.lean#L3155)

```lean
theorem capCompare (m u : CapVec)
    (h : u.1 ≤ m.1) (j : u.2.1 ≤ m.2.1)
    (k : u.2.2 ≤ m.2.2) :
    capCost u + capGap m u = capCost m ∧
    capGap m u ≤ 6*capSlack m u
```


## Exercise 36.4 · Two different best choices.

Compare the two inputs consisting of four bits on AB and three bits on BC respectively. Which minimizes uniform slack? Which minimizes integrated gap? Can this distinction persist at arbitrary scale?

Checked inline · 36. A triangle as a research seminar · PDF code p. 210 · EPUB c36.xhtml · [ATG.capTwoOptima](ATG.lean#L3170)

```lean
theorem capTwoOptima (n : Nat) (h : 0 < n) :
    let m : CapVec := (4*n,4*n,3*n)
    let u := capLoads (4*n) 0 0
    let v := capLoads 0 (3*n) 0
    capSlack m u < capSlack m v ∧ capGap m v < capGap m u
```
