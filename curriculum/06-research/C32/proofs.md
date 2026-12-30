# C32 · Semidefinite Programming and Sums of Squares

Working draft. The English statements below include the assumptions. The Lean signatures use the variables declared in the linked source. Each numbered result is followed by its proof or solution and its complete code. Local steps are checked within the enclosing declaration.

[PDF](C32.pdf) · [EPUB](C32.epub) · [Dependencies](axioms.txt)

## Lemma 1.1 · Move a mixture to the other side.

For any integers a,b, the pairing of z with Mix(a,b,x,y) equals a times A(z,x) plus b times A(z,y).

Checked inline · 1. What would count as a certificate? · PDF code p. 15 · EPUB c1.xhtml · [C32.coneRight](C32.lean#L87)

```lean
theorem coneRight {I : Type} (A : ConeForm I)
    (a b : Int) (x y z : ConeVec I) :
    A.pair z (coneMix a b x y) =
      a*A.pair z x + b*A.pair z y
```


## Exercise 1.2 · The rest position.

Show that pairing the zero vector with any vector gives zero in either order.

Checked inline · 1. What would count as a certificate? · PDF code p. 15 · EPUB c1.xhtml · [C32.coneRest](C32.lean#L100)

```lean
theorem coneRest {I : Type} (A : ConeForm I) (x : ConeVec I) :
    A.pair (fun _ => 0) x = 0 ∧ A.pair x (fun _ => 0) = 0
```

- Checked inside [C32.coneRest / t](C32.lean#L102) · `:= A.lin 0 0 x x x`

## Proposition 1.3 · Restrict a quadratic form.

The quadratic value on Mix(a,b,x,y) is a²Q(x)+2ab A(x,y)+b²Q(y).

Checked inline · 1. What would count as a certificate? · PDF code p. 17 · EPUB c1.xhtml · [C32.coneExpand](C32.lean#L117)

```lean
theorem coneExpand {I : Type} (A : ConeForm I)
    (a b : Int) (x y : ConeVec I) :
    coneQ A (coneMix a b x y) =
      a^2*coneQ A x + 2*a*b*A.pair x y + b^2*coneQ A y
```


## Exercise 1.4 · Recover a mixed measurement.

Subtract the energies of x and y from the energy of their sum. Prove that the difference is twice their pairing without any sign conditions on the form.

Checked inline · 1. What would count as a certificate? · PDF code p. 17 · EPUB c1.xhtml · [C32.conePolar](C32.lean#L132)

```lean
theorem conePolar {I : Type} (A : ConeForm I)
    (x y : ConeVec I) :
    coneQ A (coneMix 1 1 x y) - coneQ A x - coneQ A y =
      2*A.pair x y
```


## Theorem 2.1 · Closure under positive combinations.

Given two PSD forms and two nonnegative integer multipliers, their combination is PSD.

Checked inline · 2. The cone and its order · PDF code p. 19 · EPUB c2.xhtml · [C32.coneCombine](C32.lean#L166)

```lean
theorem coneCombine {I : Type} (a b : Int) (A B : ConeForm I)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (u : ConePSD A)
    (v : ConePSD B) : ConePSD (coneJoin a b A B)
```


## Exercise 2.2 · Clear a scale.

For a strictly positive integer k prove that the combination with coefficients k and zero of A with itself is PSD if and only if A is PSD.

Checked inline · 2. The cone and its order · PDF code p. 20 · EPUB c2.xhtml · [C32.coneScale](C32.lean#L180)

```lean
theorem coneScale {I : Type} (A : ConeForm I)
    (k : Int) (hk : 0 < k) :
    ConePSD (coneJoin k 0 A A) ↔ ConePSD A
```

- Checked inside [C32.coneScale / t](C32.lean#L186) · `:= h x`

## Proposition 2.3 · The order test.

For any two forms A,B, the comparison A ≼ B holds if and only if the form B−A is PSD.

Checked inline · 2. The cone and its order · PDF code p. 22 · EPUB c2.xhtml · [C32.coneCompare](C32.lean#L209)

```lean
theorem coneCompare {I : Type} (A B : ConeForm I) :
    ConeLe A B ↔ ConePSD (coneJoin 1 (-1) B A)
```


## Exercise 2.4 · Agreement of all entries.

If A ≼ B and B ≼ A, prove equality of A(x,y) and B(x,y) for every x,y.

Checked inline · 2. The cone and its order · PDF code p. 22 · EPUB c2.xhtml · [C32.coneAntisymm](C32.lean#L222)

```lean
theorem coneAntisymm {I : Type} (A B : ConeForm I)
    (u : ConeLe A B) (v : ConeLe B A) (x y : ConeVec I) :
    A.pair x y = B.pair x y
```

- Checked inside [C32.coneAntisymm / h](C32.lean#L225) · `(z : ConeVec I) : coneQ A z = coneQ B z`
- Checked inside [C32.coneAntisymm / t](C32.lean#L227) · `:= conePolar A x y`
- Checked inside [C32.coneAntisymm / s](C32.lean#L229) · `:= conePolar B x y`

## Lemma 3.1 · One squared response.

At every vector the quadratic value of an outer product is the square of the reading there. In particular the outer product is PSD.

Checked inline · 3. A list of measurements as a Gram factor · PDF code p. 25 · EPUB c3.xhtml · [C32.coneSquare](C32.lean#L272)

```lean
theorem coneSquare {I : Type} (f : ConeRow I) :
    (∀ x, coneQ (coneAtom f) x = (f.read x)^2) ∧
    ConePSD (coneAtom f)
```

- Checked inside [C32.coneSquare / t](C32.lean#L275) · `(x : ConeVec I) : coneQ (coneAtom f) x = (f.read x)^2`

## Exercise 3.2 · Arbitrarily many sensors.

Show that the Gram form of every finite list of rows is PSD.

Checked inline · 3. A list of measurements as a Gram factor · PDF code p. 26 · EPUB c3.xhtml · [C32.coneGramPos](C32.lean#L288)

```lean
theorem coneGramPos {I : Type} (fs : List (ConeRow I)) :
    ConePSD (coneGram fs)
```


## Theorem 3.3 · The silent directions.

The quadratic value of a Gram form at x vanishes if and only if every listed row reads zero at x.

Checked inline · 3. A list of measurements as a Gram factor · PDF code p. 27 · EPUB c3.xhtml · [C32.coneSilent](C32.lean#L306)

```lean
theorem coneSilent {I : Type} (fs : List (ConeRow I))
    (x : ConeVec I) :
    coneQ (coneGram fs) x = 0 ↔ ∀ f ∈ fs, f.read x = 0
```

- Checked inside [C32.coneSilent / n](C32.lean#L312) · `:= coneGramPos fs x`
- Checked inside [C32.coneSilent / p](C32.lean#L313) · `:= Int.sq_nonneg (f.read x)`
- Checked inside [C32.coneSilent / t](C32.lean#L319) · `: (f.read x)^2 = 0`
- Checked inside [C32.coneSilent / d](C32.lean#L321) · `:= Int.mul_eq_zero.mp t`

## Exercise 3.4 · A repeated channel.

Insert k copies of f before any list of rows. At x,y prove that the new pairing equals the old pairing plus k times f(x)f(y).

Checked inline · 3. A list of measurements as a Gram factor · PDF code p. 28 · EPUB c3.xhtml · [C32.coneRepeat](C32.lean#L335)

```lean
theorem coneRepeat {I : Type} (f : ConeRow I)
    (fs : List (ConeRow I)) (k : Nat) (x y : ConeVec I) :
    (coneGram (List.replicate k f ++ fs)).pair x y =
    (coneGram fs).pair x y + (k : Int)*(f.read x*f.read y)
```


## Lemma 4.1 · Restrict the available motions.

For every linear command map the pullback of a PSD form is PSD.

Checked inline · 4. A change of variables with integer inputs · PDF code p. 31 · EPUB c4.xhtml · [C32.coneTransport](C32.lean#L379)

```lean
theorem coneTransport {I J : Type} (A : ConeForm I)
    (T : ConeMap J I) (h : ConePSD A) :
    ConePSD (conePull A T) :=
  fun z => h (T.run z)
```


## Exercise 4.2 · A multiple of one vector.

For any integer k, prove that the energy at the displacement with entries k x(i) equals k² times the energy at x.

Checked inline · 4. A change of variables with integer inputs · PDF code p. 32 · EPUB c4.xhtml · [C32.coneHom](C32.lean#L392)

```lean
theorem coneHom {I : Type} (A : ConeForm I)
    (x : ConeVec I) (k : Int) :
    coneQ A (fun i => k*x i) = k^2*coneQ A x
```

- Checked inside [C32.coneHom / h](C32.lean#L395) · `:= coneExpand A k 0 x x`

## Theorem 4.3 · Reflection under scaled reachability.

If for every displacement x some kx is reachable with k a nonzero integer, the pullback is PSD if and only if the original form is PSD.

Checked inline · 4. A change of variables with integer inputs · PDF code p. 33 · EPUB c4.xhtml · [C32.coneReflect](C32.lean#L409)

```lean
theorem coneReflect {I J : Type} (A : ConeForm I)
    (T : ConeMap J I)
    (reach : ∀ x : ConeVec I, ∃ z k,
      k ≠ (0 : Int) ∧ T.run z = fun i => k*x i) :
    ConePSD (conePull A T) ↔ ConePSD A
```

- Checked inside [C32.coneReflect / p](C32.lean#L417) · `: 0 < k^2`
- Checked inside [C32.coneReflect / u](C32.lean#L418) · `:= Int.sq_nonneg k`
- Checked inside [C32.coneReflect / v](C32.lean#L419) · `: k^2 ≠ 0`
- Checked inside [C32.coneReflect / t](C32.lean#L425) · `: 0 ≤ coneQ A (T.run z)`

## Exercise 4.4 · A new sensor list.

Show that the pairing of the Gram form of the transformed list equals the pairing in the pullback of the old Gram form, on any pair of commands.

Checked inline · 4. A change of variables with integer inputs · PDF code p. 34 · EPUB c4.xhtml · [C32.conePreGram](C32.lean#L447)

```lean
theorem conePreGram {I J : Type} (T : ConeMap J I)
    (fs : List (ConeRow I)) (z w : ConeVec J) :
    (coneGram (fs.map (conePre T))).pair z w =
    (conePull (coneGram fs) T).pair z w
```


## Theorem 5.1 · The kernel test.

For a PSD form A and any u, Q(u) is zero if and only if A(u,x) vanishes for every x.

Checked inline · 5. Zero energy forces a row to vanish · PDF code p. 36 · EPUB c5.xhtml · [C32.coneNull](C32.lean#L480)

```lean
theorem coneNull {I : Type} (A : ConeForm I)
    (h : ConePSD A) (u : ConeVec I) :
    coneQ A u = 0 ↔ ConeKernel A u
```

- Checked inside [C32.coneNull / pos](C32.lean#L490) · `: 1 ≤ b^2`
- Checked inside [C32.coneNull / p](C32.lean#L491) · `:= Int.sq_nonneg b`
- Checked inside [C32.coneNull / q](C32.lean#L492) · `: b^2 ≠ 0`
- Checked inside [C32.coneNull / hc](C32.lean#L497) · `: 0 ≤ c`
- Checked inside [C32.coneNull / v](C32.lean#L498) · `:= Int.mul_le_mul_of_nonneg_right pos (show 0 ≤ c+1 by omega)`
- Checked inside [C32.coneNull / t](C32.lean#L500) · `:= h (coneMix (-(b*(c+1))) 1 u x)`

## Exercise 5.2 · Add a silent direction.

Let A be PSD with Q(u) = 0. For any x and any integer t, show that adding t times u to x leaves its quadratic value unchanged.

Checked inline · 5. Zero energy forces a row to vanish · PDF code p. 37 · EPUB c5.xhtml · [C32.coneSilentShift](C32.lean#L512)

```lean
theorem coneSilentShift {I : Type} (A : ConeForm I)
    (h : ConePSD A) (u x : ConeVec I) (e : coneQ A u = 0)
    (t : Int) : coneQ A (coneMix t 1 u x) = coneQ A x
```


## Lemma 5.3 · The two-direction minor.

For a PSD form the square of A(u,x) is at most Q(u)Q(x) for all u,x.

Checked inline · 5. Zero energy forces a row to vanish · PDF code p. 38 · EPUB c5.xhtml · [C32.coneCS](C32.lean#L528)

```lean
theorem coneCS {I : Type} (A : ConeForm I)
    (h : ConePSD A) (u x : ConeVec I) :
    (A.pair u x)^2 ≤ coneQ A u * coneQ A x
```

- Checked inside [C32.coneCS / p](C32.lean#L534) · `:= h u`
- Checked inside [C32.coneCS / t](C32.lean#L535) · `:= h (coneMix (-A.pair u x) (coneQ A u) u x)`

## Exercise 5.4 · When is the minor zero?

For positive a and PSD A prove that b² = ac is equivalent to ax−bu belonging to the kernel of A.

Checked inline · 5. Zero energy forces a row to vanish · PDF code p. 39 · EPUB c5.xhtml · [C32.coneEqual](C32.lean#L547)

```lean
theorem coneEqual {I : Type} (A : ConeForm I)
    (h : ConePSD A) (u x : ConeVec I) (p : 0 < coneQ A u) :
    (A.pair u x)^2 = coneQ A u*coneQ A x ↔
    ConeKernel A (coneMix (-A.pair u x) (coneQ A u) u x)
```

- Checked inside [C32.coneEqual / e](C32.lean#L555) · `: (-b)^2*a+2*(-b)*a*b+a^2*c = a*(a*c-b^2)`

## Lemma 6.1 · Principal data.

The PSD condition on the table implies that a and c are nonnegative and b² ≤ ac.

Checked inline · 6. A complete test in two coordinates · PDF code p. 42 · EPUB c6.xhtml · [C32.coneNecessary](C32.lean#L592)

```lean
theorem coneNecessary (a b c : Int) (h : ConePSD (coneTwo a b c)) :
    0 ≤ a ∧ 0 ≤ c ∧ b^2 ≤ a*c
```

- Checked inside [C32.coneNecessary / x](C32.lean#L594) · `:= h (coneCoord 1 0)`
- Checked inside [C32.coneNecessary / y](C32.lean#L595) · `:= h (coneCoord 0 1)`
- Checked inside [C32.coneNecessary / z](C32.lean#L596) · `:= coneCS _ h (coneCoord 1 0) (coneCoord 0 1)`

## Exercise 6.2 · A scaled completion.

Multiply the energy by a. Show that the answer is (as+bt)²+(ac−b²)t² for arbitrary table entries and both coordinates of any vector.

Checked inline · 6. A complete test in two coordinates · PDF code p. 43 · EPUB c6.xhtml · [C32.coneCompleteSquare](C32.lean#L606)

```lean
theorem coneCompleteSquare (a b c : Int) (x : ConeVec Bool) :
    a*coneQ (coneTwo a b c) x =
      (a*x false+b*x true)^2 + (a*c-b^2)*(x true)^2
```


## Theorem 6.3 · Binary feasibility.

The symmetric two-coordinate table is PSD exactly when a ≥ 0, c ≥ 0 and b² ≤ ac.

Checked inline · 6. A complete test in two coordinates · PDF code p. 44 · EPUB c6.xhtml · [C32.coneBinary](C32.lean#L622)

```lean
theorem coneBinary (a b c : Int) :
    ConePSD (coneTwo a b c) ↔
    0 ≤ a ∧ 0 ≤ c ∧ b^2 ≤ a*c
```

- Checked inside [C32.coneBinary / s](C32.lean#L629) · `:= Int.sq_nonneg b`
- Checked inside [C32.coneBinary / e](C32.lean#L630) · `: b*b = 0`
- Checked inside [C32.coneBinary / hb](C32.lean#L633) · `:= (Int.mul_eq_zero.mp e).elim id id`
- Checked inside [C32.coneBinary / p](C32.lean#L634) · `:= Int.mul_nonneg hc (Int.sq_nonneg (x true))`

## Exercise 6.4 · A failed leading test.

Let k be any positive integer. Put a = b = 0 and c = −k. Show that the first diagonal and the determinant both meet a nonnegative test but the table fails the PSD test.

Checked inline · 6. A complete test in two coordinates · PDF code p. 45 · EPUB c6.xhtml · [C32.coneLeading](C32.lean#L650)

```lean
theorem coneLeading (k : Int) (hk : 0 < k) :
    let a : Int := 0
    let b : Int := 0
    let c := -k
    0 ≤ a ∧ 0 ≤ a*c-b^2 ∧ ¬ConePSD (coneTwo a b c)
```


## Lemma 7.1 · Read the new table through the old one.

For every x,y, pairing y with the residual of x under A gives R(y,x).

Checked inline · 7. Elimination without division · PDF code p. 48 · EPUB c7.xhtml · [C32.coneResidualRead](C32.lean#L690)

```lean
theorem coneResidualRead {I : Type} (A : ConeForm I)
    (u x y : ConeVec I) :
    A.pair y (coneResidual A u x) = (coneSchur A u).pair y x
```


## Exercise 7.2 · Does the pivot survive?

Show that u belongs to the kernel of R for every form. Also show that every direction in the kernel of A belongs to the kernel of R.

Checked inline · 7. Elimination without division · PDF code p. 49 · EPUB c7.xhtml · [C32.coneKilled](C32.lean#L705)

```lean
theorem coneKilled {I : Type} (A : ConeForm I) (u : ConeVec I) :
    ConeKernel (coneSchur A u) u ∧
    ∀ y, ConeKernel A y → ConeKernel (coneSchur A u) y
```


## Proposition 7.3 · Forward Schur test.

If A is PSD then R is PSD for any u, without a strict inequality on the pivot.

Checked inline · 7. Elimination without division · PDF code p. 50 · EPUB c7.xhtml · [C32.coneSchurPSD](C32.lean#L726)

```lean
theorem coneSchurPSD {I : Type} (A : ConeForm I)
    (h : ConePSD A) (u : ConeVec I) : ConePSD (coneSchur A u)
```

- Checked inside [C32.coneSchurPSD / t](C32.lean#L729) · `:= coneCS A h u x`

## Exercise 7.4 · Reverse Schur test.

Suppose Q(u) is strictly positive and R is PSD. Prove A is PSD.

Checked inline · 7. Elimination without division · PDF code p. 51 · EPUB c7.xhtml · [C32.coneSchurBack](C32.lean#L741)

```lean
theorem coneSchurBack {I : Type} (A : ConeForm I)
    (u : ConeVec I) (p : 0 < coneQ A u)
    (h : ConePSD (coneSchur A u)) : ConePSD A
```

- Checked inside [C32.coneSchurBack / t](C32.lean#L745) · `: 0 ≤ coneQ A u*coneQ A x + (-1)*(A.pair u x*A.pair u x)`
- Checked inside [C32.coneSchurBack / s](C32.lean#L747) · `:= Int.sq_nonneg (A.pair u x)`

## Lemma 8.1 · Test a linear sensor on the coordinate units.

Suppose x vanishes outside a finite list of indices, and a linear sensor f reads zero at every unit on the list. Then f reads zero on x.

Checked inline · 8. How to certify that elimination terminates · PDF code p. 54 · EPUB c8.xhtml · [C32.coneLocal](C32.lean#L777)

```lean
theorem coneLocal {I : Type} [DecidableEq I]
    (f : ConeRow I) (s : List I) (x : ConeVec I)
    (hx : ∀ i, i ∉ s → x i = 0)
    (hf : ∀ i ∈ s, f.read (coneUnit i) = 0) : f.read x = 0
```

- Checked inside [C32.coneLocal / e](C32.lean#L783) · `: x = fun _ => 0`
- Checked inside [C32.coneLocal / u](C32.lean#L784) · `:= f.lin 0 0 x x`
- Checked inside [C32.coneLocal / hy](C32.lean#L790) · `: ∀ j, j ∉ s → y j = 0`
- Checked inside [C32.coneLocal / v](C32.lean#L796) · `:= ih y hy (fun j hj => hf j (by simp [hj]))`
- Checked inside [C32.coneLocal / e](C32.lean#L797) · `: x = coneMix (x i) 1 (coneUnit i) y`

## Exercise 8.2 · A complete coordinate inspection.

Given a list s containing every index, prove that the list of corresponding unit vectors detects every form on these coordinates.

Checked inline · 8. How to certify that elimination terminates · PDF code p. 55 · EPUB c8.xhtml · [C32.coneAllUnits](C32.lean#L810)

```lean
theorem coneAllUnits {I : Type} [DecidableEq I]
    (A : ConeForm I) (s : List I) (all : ∀ i, i ∈ s) :
    ConeDetect A (s.map coneUnit)
```


## Exercise 8.3 · Skip a silent row.

Suppose a detecting list starts at u and A is PSD with Q(u) = 0. Show that its tail is still detecting for A.

Checked inline · 8. How to certify that elimination terminates · PDF code p. 56 · EPUB c8.xhtml · [C32.coneSkip](C32.lean#L831)

```lean
theorem coneSkip {I : Type} (A : ConeForm I)
    (u : ConeVec I) (us : List (ConeVec I))
    (h : ConePSD A) (d : ConeDetect A (u :: us))
    (e : coneQ A u = 0) : ConeDetect A us
```


## Theorem 8.4 · Detection after a pivot.

If a list starting at u detects A, its tail detects the new form R from eliminating u. This implication requires no sign assumptions.

Checked inline · 8. How to certify that elimination terminates · PDF code p. 57 · EPUB c8.xhtml · [C32.coneShorten](C32.lean#L847)

```lean
theorem coneShorten {I : Type} (A : ConeForm I)
    (u : ConeVec I) (us : List (ConeVec I))
    (d : ConeDetect A (u :: us)) :
    ConeDetect (coneSchur A u) us
```

- Checked inside [C32.coneShorten / k](C32.lean#L852) · `: ConeKernel A (coneResidual A u x)`

## Exercise 9.1 · Check a scaled Gram representation.

Given a scaled Gram certificate for A, prove A is PSD on its entire input space.

Checked inline · 9. A finite Gram theorem with a scale · PDF code p. 60 · EPUB c9.xhtml · [C32.coneVerify](C32.lean#L885)

```lean
theorem coneVerify {I : Type} (A : ConeForm I)
    (w : ConeFactor A) : ConePSD A
```

- Checked inside [C32.coneVerify / n](C32.lean#L889) · `:= coneGramPos fs x`

## Lemma 9.2 · Reinsert a pivot row.

Let a = Q(u) be positive. A scaled Gram certificate for the eliminated form gives a scaled Gram certificate for A.

Checked inline · 9. A finite Gram theorem with a scale · PDF code p. 61 · EPUB c9.xhtml · [C32.coneLift](C32.lean#L905)

```lean
theorem coneLift {I : Type} (A : ConeForm I) (u : ConeVec I)
    (p : 0 < coneQ A u) (w : ConeFactor (coneSchur A u)) :
    ConeFactor A
```


## Theorem 9.3 · Existence from a detecting list.

Every PSD form A with a finite detecting list admits a scaled Gram certificate.

Checked inline · 9. A finite Gram theorem with a scale · PDF code p. 62 · EPUB c9.xhtml · [C32.coneConstruct](C32.lean#L926)

```lean
theorem coneConstruct {I : Type} (A : ConeForm I)
    (us : List (ConeVec I)) (h : ConePSD A)
    (d : ConeDetect A us) : ConeFactor A
```

- Checked inside [C32.coneConstruct / k](C32.lean#L933) · `:= d x (by simp) y`
- Checked inside [C32.coneConstruct / p](C32.lean#L939) · `: 0 < coneQ A u`

## Exercise 9.4 · Finite coordinates.

Assume equality of indices is decidable and a list s contains every index. Prove that A is PSD exactly when it has a positive integer scale and a finite list of integer rows matching every scaled pairing.

Checked inline · 9. A finite Gram theorem with a scale · PDF code p. 63 · EPUB c9.xhtml · [C32.coneGramIff](C32.lean#L952)

```lean
theorem coneGramIff {I : Type} [DecidableEq I]
    (A : ConeForm I) (s : List I) (all : ∀ i, i ∈ s) :
    ConePSD A ↔ ConeFactor A
```


## Lemma 10.1 · Linearity of the test.

For arbitrary integer a,b the test on the combination aA+bB equals a times the test on A plus b times the test on B, on the same list of directions.

Checked inline · 10. A face selected by zero measurements · PDF code p. 66 · EPUB c10.xhtml · [C32.coneExposeLin](C32.lean#L988)

```lean
theorem coneExposeLin {I : Type} (A B : ConeForm I)
    (a b : Int) (us : List (ConeVec I)) :
    coneExpose (coneJoin a b A B) us =
    a*coneExpose A us + b*coneExpose B us
```


## Theorem 10.2 · Exposure.

For any PSD form A the test is nonnegative. Its value is zero exactly when A belongs to the kernel face of the given list.

Checked inline · 10. A face selected by zero measurements · PDF code p. 67 · EPUB c10.xhtml · [C32.coneExposed](C32.lean#L1007)

```lean
theorem coneExposed {I : Type} (A : ConeForm I)
    (us : List (ConeVec I)) (h : ConePSD A) :
    0 ≤ coneExpose A us ∧
    (coneExpose A us = 0 ↔ ConeFace us A)
```

- Checked inside [C32.coneExposed / p](C32.lean#L1015) · `:= h u`
- Checked inside [C32.coneExposed / t](C32.lean#L1016) · `:= ih.1`
- Checked inside [C32.coneExposed / e](C32.lean#L1018) · `: coneQ A u + coneExpose A us = 0 ↔ coneQ A u = 0 ∧ coneExpose A us = 0`

## Exercise 10.3 · Combine candidates.

Prove that for nonnegative integer multipliers the combination of two members of the same kernel face belongs to that face.

Checked inline · 10. A face selected by zero measurements · PDF code p. 69 · EPUB c10.xhtml · [C32.coneFaceJoin](C32.lean#L1033)

```lean
theorem coneFaceJoin {I : Type} (us : List (ConeVec I))
    (A B : ConeForm I) (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (x : ConeFace us A) (y : ConeFace us B) :
    ConeFace us (coneJoin a b A B)
```

- Checked inside [C32.coneFaceJoin / p](C32.lean#L1037) · `:= coneCombine _ _ A B ha hb x.1 y.1`

## Exercise 10.4 · Split a member.

Suppose A and B are PSD, and their sum belongs to the face. Prove that A and B each belong to it.

Checked inline · 10. A face selected by zero measurements · PDF code p. 69 · EPUB c10.xhtml · [C32.coneFaceSplit](C32.lean#L1050)

```lean
theorem coneFaceSplit {I : Type} (us : List (ConeVec I))
    (A B : ConeForm I) (x : ConePSD A) (y : ConePSD B)
    (z : ConeFace us (coneJoin 1 1 A B)) :
    ConeFace us A ∧ ConeFace us B
```

- Checked inside [C32.coneFaceSplit / a](C32.lean#L1054) · `:= coneExposed A us x`
- Checked inside [C32.coneFaceSplit / b](C32.lean#L1055) · `:= coneExposed B us y`
- Checked inside [C32.coneFaceSplit / t](C32.lean#L1056) · `:= (coneExposed _ us z.1).2.mpr z`

## Lemma 11.1 · Sum a relation.

Let three integer functions h,f,g satisfy h(i) = a f(i)+b g(i) at every listed index. Then the sum of h is a times the sum of f plus b times the sum of g on this list.

Checked inline · 11. Recovering entries and taking a trace · PDF code p. 72 · EPUB c11.xhtml · [C32.coneSumLaw](C32.lean#L1084)

```lean
theorem coneSumLaw {I : Type} (s : List I)
    (h f g : I → Int) (a b : Int)
    (t : ∀ i ∈ s, h i = a*f i + b*g i) :
    coneSum s h = a*coneSum s f + b*coneSum s g
```

- Checked inside [C32.coneSumLaw / p](C32.lean#L1091) · `:= ih (fun j hj => t j (by simp [hj]))`

## Exercise 11.2 · Read a coordinate.

For a duplicate-free list s and any v,j, the reading of the dot sensor of v at e(j) is v(j) if j is listed and zero if j is absent.

Checked inline · 11. Recovering entries and taking a trace · PDF code p. 73 · EPUB c11.xhtml · [C32.coneDotUnit](C32.lean#L1115)

```lean
theorem coneDotUnit {I : Type} [DecidableEq I]
    (s : List I) (nodup : s.Nodup) (v : ConeVec I) (j : I) :
    (coneDot s v).read (coneUnit j) =
    if j ∈ s then v j else 0
```


## Theorem 11.3 · Coordinate expansion.

For any row f, any input x and a duplicate-free enumeration s of all indices, f(x) equals the sum of f(e(i))x(i) on s.

Checked inline · 11. Recovering entries and taking a trace · PDF code p. 74 · EPUB c11.xhtml · [C32.coneRowExpand](C32.lean#L1140)

```lean
theorem coneRowExpand {I : Type} [DecidableEq I]
    (s : List I) (n : s.Nodup) (all : ∀ i, i ∈ s)
    (f : ConeRow I) (x : ConeVec I) :
    f.read x = coneSum s (fun i => f.read (coneUnit i)*x i)
```

- Checked inside [C32.coneRowExpand / e](C32.lean#L1151) · `: d.read x = 0`

## Exercise 11.4 · Linear accounting in the right table.

If each listed entry of H is a times the corresponding entry of B plus b times that of C, prove that pairing A with H gives a times its pairing with B plus b times its pairing with C. The assertion uses the same list on both axes and allows repetitions.

Checked inline · 11. Recovering entries and taking a trace · PDF code p. 76 · EPUB c11.xhtml · [C32.coneTraceLaw](C32.lean#L1181)

```lean
theorem coneTraceLaw {I : Type} [DecidableEq I] (s : List I)
    (A H B C : ConeForm I) (a b : Int)
    (h : ∀ i ∈ s, ∀ j ∈ s, H.pair (coneUnit i) (coneUnit j) =
      a*B.pair (coneUnit i) (coneUnit j) +
      b*C.pair (coneUnit i) (coneUnit j)) :
    coneTrace s A H = a*coneTrace s A B + b*coneTrace s A C
```


## Lemma 12.1 · Evaluate an outer product objective.

For the complete enumeration s without repetitions, pairing A with the outer product of f equals Q for A at the coefficient vector v of f.

Checked inline · 12. Testing positivity by a trace pairing · PDF code p. 78 · EPUB c12.xhtml · [C32.coneTraceAtom](C32.lean#L1217)

```lean
theorem coneTraceAtom {I : Type} [DecidableEq I] (s : List I)
    (n : s.Nodup) (all : ∀ i, i ∈ s)
    (A : ConeForm I) (f : ConeRow I) :
    coneTrace s A (coneAtom f) = coneQ A (coneCoeffs f)
```

- Checked inside [C32.coneTraceAtom / entry](C32.lean#L1222) · `(x : ConeVec I) : A.pair x v = coneSum s (fun j => A.pair x (coneUnit j)*v j)`
- Checked inside [C32.coneTraceAtom / row](C32.lean#L1226) · `(i : I) : coneSum s (fun j => A.pair (coneUnit i) (coneUnit j) * (coneAtom f).pair (coneUnit i) (coneUnit j)) = A.pair v (coneUnit i)*v i`
- Checked inside [C32.coneTraceAtom / t](C32.lean#L1232) · `:= coneSumLaw s (fun j => A.pair (coneUnit i) (coneUnit j)*(v i*v j)) g g (v i) 0 (by intro j _; unfold g; grind)`

## Exercise 12.2 · The Gram trace.

With a complete duplicate-free enumeration and A PSD, its trace pairing with any Gram form is nonnegative. The pairing vanishes exactly when every listed row has its coefficient vector in the kernel of A.

Checked inline · 12. Testing positivity by a trace pairing · PDF code p. 80 · EPUB c12.xhtml · [C32.coneTraceGram](C32.lean#L1251)

```lean
theorem coneTraceGram {I : Type} [DecidableEq I] (s : List I)
    (n : s.Nodup) (all : ∀ i, i ∈ s)
    (A : ConeForm I) (h : ConePSD A) (fs : List (ConeRow I)) :
    0 ≤ coneTrace s A (coneGram fs) ∧
    (coneTrace s A (coneGram fs) = 0 ↔
      ∀ f ∈ fs, ConeKernel A (coneCoeffs f))
```

- Checked inside [C32.coneTraceGram / t](C32.lean#L1259) · `:= coneTraceLaw s A (coneGram []) A A 0 0 (by intro i _ j _; simp [coneGram, coneZero])`
- Checked inside [C32.coneTraceGram / t](C32.lean#L1263) · `:= coneTraceLaw s A (coneGram (f :: fs)) (coneAtom f) (coneGram fs) 1 1 (by intro i _ j _; rfl)`
- Checked inside [C32.coneTraceGram / p](C32.lean#L1267) · `:= h (coneCoeffs f)`

## Proposition 12.3 · A supplied witness for complementarity.

Suppose s is complete without repetitions and A is PSD. Let a positive k and a list of rows represent kB by the full Gram pairing identity. The trace pairing of A and B is nonnegative and is zero precisely when all these coefficient vectors lie in the kernel of A.

Checked inline · 12. Testing positivity by a trace pairing · PDF code p. 82 · EPUB c12.xhtml · [C32.coneComplement](C32.lean#L1277)

```lean
theorem coneComplement {I : Type} [DecidableEq I] (s : List I)
    (n : s.Nodup) (all : ∀ i, i ∈ s)
    (A B : ConeForm I) (h : ConePSD A) (k : Int) (p : 0 < k)
    (fs : List (ConeRow I))
    (e : ∀ x y, (coneGram fs).pair x y = k*B.pair x y) :
    0 ≤ coneTrace s A B ∧
    (coneTrace s A B = 0 ↔
      ∀ f ∈ fs, ConeKernel A (coneCoeffs f))
```

- Checked inside [C32.coneComplement / t](C32.lean#L1285) · `:= coneTraceLaw s A (coneGram fs) B B k 0 (by intro i _ j _; simp [e])`
- Checked inside [C32.coneComplement / r](C32.lean#L1288) · `:= coneTraceGram s n all A h fs`

## Exercise 12.4 · Identify the dual class.

On a complete duplicate-free enumeration, show that A is PSD if and only if the trace pairing of A with B is nonnegative for every PSD form B.

Checked inline · 12. Testing positivity by a trace pairing · PDF code p. 83 · EPUB c12.xhtml · [C32.coneSelfDual](C32.lean#L1307)

```lean
theorem coneSelfDual {I : Type} [DecidableEq I] (s : List I)
    (n : s.Nodup) (all : ∀ i, i ∈ s) (A : ConeForm I) :
    ConePSD A ↔ ∀ B, ConePSD B → 0 ≤ coneTrace s A B
```

- Checked inside [C32.coneSelfDual / t](C32.lean#L1315) · `:= d _ (coneSquare (coneDot s x)).2`
- Checked inside [C32.coneSelfDual / v](C32.lean#L1316) · `: coneCoeffs (coneDot s x) = x`

## Lemma 13.1 · A hidden diagonal cannot repair a zero pivot.

The pair (0,b) is visible if and only if b is zero.

Checked inline · 13. The shadow of a two-coordinate cone · PDF code p. 86 · EPUB c13.xhtml · [C32.coneVertical](C32.lean#L1345)

```lean
theorem coneVertical (b : Int) : ConeVisible 0 b ↔ b = 0
```

- Checked inside [C32.coneVertical / m](C32.lean#L1348) · `:= (coneNecessary 0 b c h).2.2`
- Checked inside [C32.coneVertical / p](C32.lean#L1350) · `:= Int.sq_nonneg b`
- Checked inside [C32.coneVertical / t](C32.lean#L1351) · `: b*b = 0`

## Exercise 13.2 · A uniform completion formula.

For every positive integer a and any b prove that c = b² always gives a valid completion.

Checked inline · 13. The shadow of a two-coordinate cone · PDF code p. 87 · EPUB c13.xhtml · [C32.coneFill](C32.lean#L1367)

```lean
theorem coneFill (a b : Int) (h : 0 < a) :
    ConePSD (coneTwo a b (b^2))
```

- Checked inside [C32.coneFill / p](C32.lean#L1369) · `:= Int.sq_nonneg b`
- Checked inside [C32.coneFill / t](C32.lean#L1370) · `:= Int.mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) p`

## Theorem 13.3 · Eliminate the hidden variable.

The pair (a,b) is visible precisely when a is positive or both entries are zero.

Checked inline · 13. The shadow of a two-coordinate cone · PDF code p. 88 · EPUB c13.xhtml · [C32.coneProjection](C32.lean#L1386)

```lean
theorem coneProjection (a b : Int) :
    ConeVisible a b ↔ 0 < a ∨ (a = 0 ∧ b = 0)
```

- Checked inside [C32.coneProjection / p](C32.lean#L1394) · `:= (coneNecessary a b c hc).1`

## Exercise 13.4 · Which linear inequalities survive?

Show that ua+vb is nonnegative for every visible pair if and only if u ≥ 0 and v = 0.

Checked inline · 13. The shadow of a two-coordinate cone · PDF code p. 90 · EPUB c13.xhtml · [C32.coneVisibleDual](C32.lean#L1409)

```lean
theorem coneVisibleDual (u v : Int) :
    (∀ a b, ConeVisible a b → 0 ≤ u*a+v*b) ↔
    0 ≤ u ∧ v = 0
```

- Checked inside [C32.coneVisibleDual / x](C32.lean#L1414) · `(b : Int) : ConeVisible 1 b`
- Checked inside [C32.coneVisibleDual / p](C32.lean#L1416) · `: 0 ≤ u`
- Checked inside [C32.coneVisibleDual / t](C32.lean#L1420) · `: 1 ≤ v^2`
- Checked inside [C32.coneVisibleDual / r](C32.lean#L1421) · `:= Int.sq_nonneg v`
- Checked inside [C32.coneVisibleDual / e](C32.lean#L1422) · `: v^2 ≠ 0`
- Checked inside [C32.coneVisibleDual / q](C32.lean#L1427) · `:= Int.mul_le_mul_of_nonneg_right t (show 0 ≤ u+1 by omega)`
- Checked inside [C32.coneVisibleDual / bad](C32.lean#L1429) · `:= h 1 (-(v*(u+1))) (x _)`
- Checked inside [C32.coneVisibleDual / p](C32.lean#L1432) · `:= (coneProjection a b).mp h`

## Proposition 14.1 · The target passes all valid homogeneous tests.

At every positive integer scale D the pair (0,D) is invisible, meaning that it has no PSD completion. Nevertheless every homogeneous integer linear measurement nonnegative on the whole visible set takes value zero at (0,D).

Checked inline · 14. Infeasible at every scale · PDF code p. 93 · EPUB c14.xhtml · [C32.coneNoTest](C32.lean#L1452)

```lean
theorem coneNoTest (D : Int) (p : 0 < D) :
    ¬ConeVisible 0 D ∧
    ∀ u v : Int, (∀ a b, ConeVisible a b → 0 ≤ u*a+v*b) →
      u*0 + v*D = 0
```

- Checked inside [C32.coneNoTest / e](C32.lean#L1460) · `:= ((coneVisibleDual u v).mp h).2`

## Exercise 14.2 · Arbitrary precision.

Given any positive integer N, find a scale D greater than N and a hidden entry c such that the target (0,D) has no completion while (1,D) has a PSD completion with exactly that c.

Checked inline · 14. Infeasible at every scale · PDF code p. 94 · EPUB c14.xhtml · [C32.conePrecision](C32.lean#L1472)

```lean
theorem conePrecision (N : Int) (h : 0 < N) :
    ∃ D c : Int, N < D ∧ ¬ConeVisible 0 D ∧
      ConePSD (coneTwo 1 D c)
```


## Theorem 14.3 · A cap on the hidden diagonal.

Suppose D is positive and the table with entries a,D,c is PSD. If c ≤ LD for an integer L then D ≤ aL.

Checked inline · 14. Infeasible at every scale · PDF code p. 95 · EPUB c14.xhtml · [C32.coneEscape](C32.lean#L1491)

```lean
theorem coneEscape (D a c L : Int) (p : 0 < D)
    (h : ConePSD (coneTwo a D c)) (cap : c ≤ L*D) :
    D ≤ a*L
```

- Checked inside [C32.coneEscape / t](C32.lean#L1495) · `:= Int.mul_le_mul_of_nonneg_left cap ha`

## Exercise 14.4 · The exact threshold.

For D positive, a completion with entries 1,D,c and c ≤ LD exists if and only if D ≤ L.

Checked inline · 14. Infeasible at every scale · PDF code p. 96 · EPUB c14.xhtml · [C32.coneThreshold](C32.lean#L1507)

```lean
theorem coneThreshold (D L : Int) (p : 0 < D) :
    (∃ c, ConePSD (coneTwo 1 D c) ∧ c ≤ L*D) ↔ D ≤ L
```

- Checked inside [C32.coneThreshold / t](C32.lean#L1514) · `:= Int.mul_le_mul_of_nonneg_right h (by omega : 0 ≤ D)`

## Exercise 15.1 · Account for the exponent.

For every integer k, prove that T(k,0) equals k and T(k,j+1) equals the square of T(k,j) for every natural j.

Checked inline · 15. A chain of hidden completions · PDF code p. 99 · EPUB c15.xhtml · [C32.coneTowerStep](C32.lean#L1545)

```lean
theorem coneTowerStep (k : Int) (j : Nat) :
    coneTower k 0 = k ∧ coneTower k (j+1) = (coneTower k j)^2
```


## Theorem 15.2 · Propagation of compulsory size.

Let a be positive, k nonnegative and x(0) at least ak. If x satisfies a chain of length n, then x(n) is at least a T(k,n).

Checked inline · 15. A chain of hidden completions · PDF code p. 101 · EPUB c15.xhtml · [C32.coneGrowth](C32.lean#L1562)

```lean
theorem coneGrowth (a k : Int) (x : Nat → Int) (n : Nat)
    (p : 0 < a) (q : 0 ≤ k) (start : a*k ≤ x 0)
    (h : ConeChain a x n) :
    a*coneTower k n ≤ x n
```

- Checked inside [C32.coneGrowth / w](C32.lean#L1571) · `:= ih (fun j hj => h j (by omega))`
- Checked inside [C32.coneGrowth / z](C32.lean#L1572) · `: 0 ≤ a*coneTower k n`
- Checked inside [C32.coneGrowth / y](C32.lean#L1574) · `:= Int.mul_le_mul w w z (by omega)`
- Checked inside [C32.coneGrowth / r](C32.lean#L1575) · `:= (coneNecessary _ _ _ (h n (by omega))).2.2`

## Proposition 15.3 · A witness meeting every bound.

Suppose a and k are nonnegative integers. The sequence x(j) = a T(k,j) starts at ak and satisfies a chain of every prescribed finite length with pivot a.

Checked inline · 15. A chain of hidden completions · PDF code p. 102 · EPUB c15.xhtml · [C32.coneGrowExact](C32.lean#L1588)

```lean
theorem coneGrowExact (a k : Int) (n : Nat)
    (p : 0 ≤ a) (q : 0 ≤ k) :
    let x := fun j => a*coneTower k j
    x 0 = a*k ∧ ConeChain a x n
```


## Exercise 15.4 · A sharp family with an unattainable target.

Fix D positive and a chain of n+1 blocks. Show that no chain with zero pivot can start at D. With pivot one, show that a chain starting at D and ending at most C exists exactly when D raised to the exponent two raised to n+1 is at most C.

Checked inline · 15. A chain of hidden completions · PDF code p. 104 · EPUB c15.xhtml · [C32.coneChainLimit](C32.lean#L1611)

```lean
theorem coneChainLimit (D C : Int) (n : Nat) (p : 0 < D) :
    (¬∃ x, x 0 = D ∧ ConeChain 0 x (n+1)) ∧
    ((∃ x, x 0 = D ∧ ConeChain 1 x (n+1) ∧ x (n+1) ≤ C) ↔
      coneTower D (n+1) ≤ C)
```

- Checked inside [C32.coneChainLimit / z](C32.lean#L1617) · `:= h 0 (by omega)`
- Checked inside [C32.coneChainLimit / u](C32.lean#L1622) · `:= coneGrowth 1 D x (n+1) (by decide) (by omega) (by omega) h`
- Checked inside [C32.coneChainLimit / u](C32.lean#L1626) · `:= coneGrowExact 1 D (n+1) (by decide) (by omega)`

## Lemma 16.1 · One linear combination.

For every integer a and functions f and g on the names, the sum over J of af + g is a times the sum of f plus the sum of g.

Checked inline · 16. What a dual certificate must measure · PDF code p. 107 · EPUB c16.xhtml · [C32.sdCollect](C32.lean#L1667)

```lean
theorem sdCollect {I : Type} (J : List I) (a : Int)
    (f g : I → Int) :
    sdSum J (fun i => a * f i + g i) =
      a * sdSum J f + sdSum J g
```


## Proposition 16.2 · Linearity in the measuring matrix.

For all A, B and X and any integer a, one has ⟨aA + B,X⟩ = a⟨A,X⟩ + ⟨B,X⟩.

Checked inline · 16. What a dual certificate must measure · PDF code p. 108 · EPUB c16.xhtml · [C32.sdLeft](C32.lean#L1685)

```lean
theorem sdLeft {I : Type} (J : List I) (a : Int)
    (A B X : SdMat I) :
    sdPair J (sdMix a A B) X =
      a * sdPair J A X + sdPair J B X
```


## Exercise 16.3 · Reversing the roles.

Show that ⟨A,X⟩ = ⟨X,A⟩ without a symmetry assumption on either input.

Checked inline · 16. What a dual certificate must measure · PDF code p. 109 · EPUB c16.xhtml · [C32.sdSwap](C32.lean#L1700)

```lean
theorem sdSwap {I : Type} (J : List I) (A X : SdMat I) :
    sdPair J A X = sdPair J X A
```

- Checked inside [C32.sdSwap / h](C32.lean#L1702) · `(i j : I) : A i j * X i j = X i j * A i j`

## Exercise 16.4 · A line of candidates.

Given any direction D and starting point X, express ⟨A,tD + X⟩ as t⟨A,D⟩ + ⟨A,X⟩ for every integer t.

Checked inline · 16. What a dual certificate must measure · PDF code p. 109 · EPUB c16.xhtml · [C32.sdRight](C32.lean#L1717)

```lean
theorem sdRight {I : Type} (J : List I) (t : Int)
    (A D X : SdMat I) :
    sdPair J A (sdMix t D X) =
      t * sdPair J A D + sdPair J A X
```


## Lemma 17.1 · Extracting a common multiplier.

For every integer c and function f, summing c times f over J gives c times the sum of f.

Checked inline · 17. A slack matrix presented by factors · PDF code p. 112 · EPUB c17.xhtml · [C32.sdExtract](C32.lean#L1758)

```lean
theorem sdExtract {I : Type} (J : List I) (c : Int)
    (f : I → Int) :
    sdSum J (fun i => c * f i) = c * sdSum J f
```


## Proposition 17.2 · Outer products pass every test.

For any vector v the matrix R(v) is PSD.

Checked inline · 17. A slack matrix presented by factors · PDF code p. 113 · EPUB c17.xhtml · [C32.sdAtomPSD](C32.lean#L1773)

```lean
theorem sdAtomPSD {I : Type} (v : I → Int) :
    SdPSD (sdAtom v)
```

- Checked inside [C32.sdAtomPSD / k](C32.lean#L1778) · `(i j : I) : sdAtom u i j * sdAtom v i j = f i * f j`
- Checked inside [C32.sdAtomPSD / b](C32.lean#L1782) · `(i : I) : f i * sdSum J f = sdSum J f * f i`

## Exercise 17.3 · Motion along a PSD direction.

Given PSD matrices D and X and a nonnegative integer t, show that tD + X is PSD.

Checked inline · 17. A slack matrix presented by factors · PDF code p. 114 · EPUB c17.xhtml · [C32.sdCone](C32.lean#L1799)

```lean
theorem sdCone {I : Type} {D X : SdMat I} (t : Int)
    (a : 0 ≤ t) (d : SdPSD D) (x : SdPSD X) :
    SdPSD (sdMix t D X)
```


## Exercise 17.4 · The sign used by duality.

If S has a factor certificate and X is PSD, prove ⟨S,X⟩ ≥ 0 for any coordinate list J.

Checked inline · 17. A slack matrix presented by factors · PDF code p. 115 · EPUB c17.xhtml · [C32.sdSafe](C32.lean#L1817)

```lean
theorem sdSafe {I : Type} (J : List I) {S X : SdMat I}
    (f : SdFactors S) (x : SdPSD X) : 0 ≤ sdPair J S X
```


## Lemma 18.1 · The sign of a charge.

Given a feasible X and admissible y, every row occurring in L has a nonnegative charge.

Checked inline · 18. Combining equations and upper bounds · PDF code p. 118 · EPUB c18.xhtml · [C32.sdRow](C32.lean#L1870)

```lean
theorem sdRow {P : SdData I K} {J : List I} {L : List K}
    {X : SdMat I} {y : K → Int}
    (x : SdFit P J L X) (s : SdSigns P L y)
    (k : K) (h : k ∈ L) : 0 ≤ sdFee P J y X k
```

- Checked inside [C32.sdRow / u](C32.lean#L1875) · `:= x.2 k h`

## Lemma 18.2 · Zero total.

For any integer function f nonnegative on L, the sum over L is nonnegative, and it vanishes exactly when f vanishes at every name in L.

Checked inline · 18. Combining equations and upper bounds · PDF code p. 119 · EPUB c18.xhtml · [C32.sdTotal](C32.lean#L1890)

```lean
theorem sdTotal (L : List K) (f : K → Int)
    (h : ∀ k ∈ L, 0 ≤ f k) :
    0 ≤ sdSum L f ∧
    (sdSum L f = 0 ↔ ∀ k ∈ L, f k = 0)
```

- Checked inside [C32.sdTotal / a](C32.lean#L1897) · `:= h i (by simp)`
- Checked inside [C32.sdTotal / r](C32.lean#L1910) · `:= e i (by simp)`
- Checked inside [C32.sdTotal / q](C32.lean#L1911) · `:= c.mpr (fun k m => e k (List.mem_cons_of_mem _ m))`

## Exercise 18.3 · Contraction after assembly.

Show that ⟨B(y),X⟩ equals the sum of yₖ⟨Aₖ,X⟩ over L for every matrix X.

Checked inline · 18. Combining equations and upper bounds · PDF code p. 120 · EPUB c18.xhtml · [C32.sdCombine](C32.lean#L1932)

```lean
theorem sdCombine (P : SdData I K) (J : List I) (L : List K)
    (y : K → Int) (X : SdMat I) :
    sdPair J (sdBlend P y L) X =
      sdSum L (fun k => y k * sdPair J (P.A k) X)
```

- Checked inside [C32.sdCombine / z](C32.lean#L1938) · `: sdSum J (fun _ => 0) = 0`

## Exercise 18.4 · A price identity.

For arbitrary multipliers and candidate, the total charge is the total price minus ⟨B(y),X⟩.

Checked inline · 18. Combining equations and upper bounds · PDF code p. 121 · EPUB c18.xhtml · [C32.sdBill](C32.lean#L1950)

```lean
theorem sdBill (P : SdData I K) (J : List I) (L : List K)
    (y : K → Int) (X : SdMat I) :
    sdSum L (sdFee P J y X) =
      sdPrice P L y - sdPair J (sdBlend P y L) X
```


## Proposition 19.1 · The two parts of the gap.

For every candidate and multiplier assignment and any integer q, the gap p − qF(X) is the sum of the row charges plus ⟨S,X⟩.

Checked inline · 19. Weak duality with an exact gap formula · PDF code p. 124 · EPUB c19.xhtml · [C32.sdGap](C32.lean#L1995)

```lean
theorem sdGap (P : SdData I K) (J : List I) (L : List K)
    (C X : SdMat I) (y : K → Int) (q : Int) :
    sdPrice P L y - q * sdPair J C X =
      sdSum L (sdFee P J y X) +
        sdPair J (sdSlack P L C y q) X
```


## Theorem 19.2 · Weak duality.

Given a feasible X and a dual certificate at scale q, one has qF(X) ≤ p.

Checked inline · 19. Weak duality with an exact gap formula · PDF code p. 125 · EPUB c19.xhtml · [C32.sdWeak](C32.lean#L2011)

```lean
theorem sdWeak (x : SdFit P J L X) (d : SdDual P L C y q) :
    q * sdPair J C X ≤ sdPrice P L y
```

- Checked inside [C32.sdWeak / r](C32.lean#L2013) · `:= (sdTotal L _ (sdRow x d.2.1)).1`
- Checked inside [C32.sdWeak / b](C32.lean#L2014) · `:= sdSafe J d.2.2 x.1`
- Checked inside [C32.sdWeak / a](C32.lean#L2015) · `:= sdGap P J L C X y q`

## Exercise 19.3 · Complementarity as an equivalence.

For feasible X and a dual certificate, show that qF(X) = p exactly when the slack pairing vanishes and every listed charge is zero.

Checked inline · 19. Weak duality with an exact gap formula · PDF code p. 126 · EPUB c19.xhtml · [C32.sdComplement](C32.lean#L2026)

```lean
theorem sdComplement (x : SdFit P J L X)
    (d : SdDual P L C y q) :
    q * sdPair J C X = sdPrice P L y ↔
      sdPair J (sdSlack P L C y q) X = 0 ∧
      ∀ k ∈ L, sdFee P J y X k = 0
```

- Checked inside [C32.sdComplement / b](C32.lean#L2032) · `:= sdSafe J d.2.2 x.1`
- Checked inside [C32.sdComplement / a](C32.lean#L2033) · `:= sdGap P J L C X y q`

## Exercise 19.4 · One wasted multiplier.

For a feasible pair, suppose a listed row has a nonzero multiplier and its measurement is strictly below its right side. Prove qF(X) < p.

Checked inline · 19. Weak duality with an exact gap formula · PDF code p. 127 · EPUB c19.xhtml · [C32.sdWaste](C32.lean#L2047)

```lean
theorem sdWaste (x : SdFit P J L X)
    (d : SdDual P L C y q) (k : K) (m : k ∈ L)
    (a : y k ≠ 0) (h : sdPair J (P.A k) X < P.b k) :
    q * sdPair J C X < sdPrice P L y
```

- Checked inside [C32.sdWaste / b](C32.lean#L2051) · `:= sdWeak x d`
- Checked inside [C32.sdWaste / r](C32.lean#L2052) · `: q * sdPair J C X ≠ sdPrice P L y`
- Checked inside [C32.sdWaste / z](C32.lean#L2054) · `:= ((sdComplement x d).mp e).2 k m`
- Checked inside [C32.sdWaste / u](C32.lean#L2056) · `:= (Int.mul_eq_zero.mp z).resolve_left a`

## Theorem 20.1 · A certified primal optimum.

Let X be feasible and suppose a dual certificate has zero slack pairing against X and zero charges on all listed rows. Then X is a primal optimum.

Checked inline · 20. Certifying optimality on both sides · PDF code p. 129 · EPUB c20.xhtml · [C32.sdMax](C32.lean#L2084)

```lean
theorem sdMax (x : SdFit P J L X) (d : SdDual P L C y q)
    (s : sdPair J (sdSlack P L C y q) X = 0)
    (h : ∀ k ∈ L, sdFee P J y X k = 0) :
    SdBest P J L C X
```

- Checked inside [C32.sdMax / e](C32.lean#L2088) · `:= (sdComplement x d).mpr ⟨s,h⟩`

## Proposition 20.2 · A least price across scales.

If X is feasible and matches a certificate with qF(X) = p, then for every other certificate with price numerator d and scale r one has rp ≤ qd.

Checked inline · 20. Certifying optimality on both sides · PDF code p. 130 · EPUB c20.xhtml · [C32.sdMin](C32.lean#L2102)

```lean
theorem sdMin (x : SdFit P J L X) (d : SdDual P L C y q)
    (e : q * sdPair J C X = sdPrice P L y)
    (v : K → Int) (r : Int) (b : SdDual P L C v r) :
    r * sdPrice P L y ≤ q * sdPrice P L v
```


## Exercise 20.3 · Stop before equality.

Assume the same feasibility and certificate conditions but replace matching by p < q(F(X) + 1). Prove that X is still a primal optimum in the integer model.

Checked inline · 20. Certifying optimality on both sides · PDF code p. 131 · EPUB c20.xhtml · [C32.sdSpacing](C32.lean#L2120)

```lean
theorem sdSpacing (x : SdFit P J L X)
    (d : SdDual P L C y q)
    (e : sdPrice P L y < q * (sdPair J C X + 1)) :
    SdBest P J L C X
```

- Checked inside [C32.sdSpacing / h](C32.lean#L2128) · `: sdPair J C X + 1 ≤ sdPair J C Z`
- Checked inside [C32.sdSpacing / u](C32.lean#L2129) · `:= Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt d.1)`
- Checked inside [C32.sdSpacing / w](C32.lean#L2130) · `:= sdWeak z d`

## Exercise 20.4 · An active set shared across optima.

Given feasible X with a matching dual certificate and any primal optimum Z, show that each listed row carrying a nonzero multiplier is tight at Z.

Checked inline · 20. Certifying optimality on both sides · PDF code p. 132 · EPUB c20.xhtml · [C32.sdActive](C32.lean#L2143)

```lean
theorem sdActive (x : SdFit P J L X)
    (d : SdDual P L C y q)
    (e : q * sdPair J C X = sdPrice P L y)
    {Z : SdMat I} (z : SdBest P J L C Z)
    (k : K) (m : k ∈ L) (a : y k ≠ 0) :
    sdPair J (P.A k) Z = P.b k
```

- Checked inside [C32.sdActive / l](C32.lean#L2149) · `:= Int.mul_le_mul_of_nonneg_left (z.2 X x) (Int.le_of_lt d.1)`
- Checked inside [C32.sdActive / r](C32.lean#L2151) · `:= sdWeak z.1 d`
- Checked inside [C32.sdActive / j](C32.lean#L2152) · `: q * sdPair J C Z = sdPrice P L y`
- Checked inside [C32.sdActive / w](C32.lean#L2153) · `:= ((sdComplement z.1 d).mp j).2 k m`
- Checked inside [C32.sdActive / b](C32.lean#L2155) · `:= (Int.mul_eq_zero.mp w).resolve_left a`

## Theorem 21.1 · A certificate of contradiction.

If y is admissible on L, B(y) has a factor certificate and p is strictly negative, then for any coordinate list J there is no X satisfying the program.

Checked inline · 21. Infeasible systems and escaping objectives · PDF code p. 134 · EPUB c21.xhtml · [C32.sdImpossible](C32.lean#L2172)

```lean
theorem sdImpossible (s : SdSigns P L y)
    (f : SdFactors (sdBlend P y L))
    (a : sdPrice P L y < 0) (J : List I) :
    ¬ ∃ X, SdFit P J L X
```

- Checked inside [C32.sdImpossible / r](C32.lean#L2177) · `:= (sdTotal L _ (sdRow x s)).1`
- Checked inside [C32.sdImpossible / b](C32.lean#L2178) · `:= sdSafe J f x.1`

## Proposition 21.2 · Every nonnegative integer step works.

If X is feasible and D satisfies the homogeneous direction conditions, then tD + X is feasible for every nonnegative integer t.

Checked inline · 21. Infeasible systems and escaping objectives · PDF code p. 136 · EPUB c21.xhtml · [C32.sdRay](C32.lean#L2203)

```lean
theorem sdRay (x : SdFit P J L X) {D : SdMat I}
    (d : SdDirection P J L D) (t : Int) (n : 0 ≤ t) :
    SdFit P J L (sdMix t D X)
```

- Checked inside [C32.sdRay / c](C32.lean#L2212) · `:= Int.mul_le_mul_of_nonneg_left u n`

## Exercise 21.3 · Exceed any target.

Suppose X is feasible and a homogeneous direction D satisfies F(D) > 0. For every integer m construct a feasible Z with m < F(Z).

Checked inline · 21. Infeasible systems and escaping objectives · PDF code p. 137 · EPUB c21.xhtml · [C32.sdEscape](C32.lean#L2228)

```lean
theorem sdEscape (x : SdFit P J L X) {D : SdMat I}
    (d : SdDirection P J L D) (h : 0 < sdPair J C D)
    (m : Int) : ∃ Z, SdFit P J L Z ∧ m < sdPair J C Z
```

- Checked inside [C32.sdEscape / a](C32.lean#L2232) · `: 0 ≤ t`
- Checked inside [C32.sdEscape / b](C32.lean#L2233) · `: m < sdPair J C X + t`
- Checked inside [C32.sdEscape / r](C32.lean#L2234) · `:= Int.mul_le_mul_of_nonneg_left (show 1 ≤ sdPair J C D by omega) a`

## Exercise 21.4 · Exclude every quoted price.

Under the assumptions of Exercise 21.3, prove that no assignment of multipliers and scale can give a dual certificate for C.

Checked inline · 21. Infeasible systems and escaping objectives · PDF code p. 138 · EPUB c21.xhtml · [C32.sdNoQuote](C32.lean#L2249)

```lean
theorem sdNoQuote (x : SdFit P J L X) {D : SdMat I}
    (d : SdDirection P J L D) (h : 0 < sdPair J C D) :
    ¬ ∃ y q, SdDual P L C y q
```

- Checked inside [C32.sdNoQuote / p](C32.lean#L2254) · `:= sdWeak z b`
- Checked inside [C32.sdNoQuote / a](C32.lean#L2255) · `:= b.1`
- Checked inside [C32.sdNoQuote / j](C32.lean#L2256) · `:= Int.mul_le_mul_of_nonneg_right (show 1 ≤ r by omega) (show 0 ≤ sdPair J C Z by omega)`

## Lemma 22.1 · Detecting a zero square.

For every integer z, its square is nonnegative and vanishes exactly when z vanishes.

Checked inline · 22. A feasible system with a missing direction · PDF code p. 140 · EPUB c22.xhtml · [C32.sdSquare](C32.lean#L2288)

```lean
theorem sdSquare (z : Int) :
    0 ≤ z*z ∧ (z*z = 0 ↔ z = 0)
```


## Lemma 22.2 · Diagonal signs.

If P(a,b,c) holds, then a ≥ 0 and c ≥ 0.

Checked inline · 22. A feasible system with a missing direction · PDF code p. 141 · EPUB c22.xhtml · [C32.sdAxes](C32.lean#L2309)

```lean
theorem sdAxes {a b c : Int} (h : SdPlane a b c) :
    0 ≤ a ∧ 0 ≤ c
```


## Exercise 22.3 · Eliminate a row.

Prove that P(0,b,c) holds exactly when b = 0 and c ≥ 0.

Checked inline · 22. A feasible system with a missing direction · PDF code p. 142 · EPUB c22.xhtml · [C32.sdBlind](C32.lean#L2323)

```lean
theorem sdBlind (b c : Int) :
    SdPlane 0 b c ↔ b = 0 ∧ 0 ≤ c
```

- Checked inside [C32.sdBlind / a](C32.lean#L2327) · `:= (sdAxes h).2`
- Checked inside [C32.sdBlind / d](C32.lean#L2328) · `:= h (-(c+1)) b`
- Checked inside [C32.sdBlind / u](C32.lean#L2329) · `: (c+2)*(b*b) ≤ (c+2)*0`
- Checked inside [C32.sdBlind / e](C32.lean#L2330) · `: 0 * -(c+1) * -(c+1) + 2*b * -(c+1) * b + c*b*b = -((c+2)*(b*b))`
- Checked inside [C32.sdBlind / v](C32.lean#L2336) · `:= Int.le_of_mul_le_mul_left u (by omega)`
- Checked inside [C32.sdBlind / w](C32.lean#L2337) · `:= sdSquare b`

## Exercise 22.4 · A positive direction survives.

For every c > 0 show that P(0,0,c) holds, strict positivity on the plane fails and the restricted form cv² is strictly positive on every nonzero integer v.

Checked inline · 22. A feasible system with a missing direction · PDF code p. 143 · EPUB c22.xhtml · [C32.sdRestricted](C32.lean#L2352)

```lean
theorem sdRestricted (c : Int) (p : 0 < c) :
    SdPlane 0 0 c ∧ ¬ SdStrict 0 0 c ∧
      ∀ v : Int, v ≠ 0 → 0 < c*(v*v)
```

- Checked inside [C32.sdRestricted / d](C32.lean#L2357) · `:= h 1 0 (Or.inl (by decide))`
- Checked inside [C32.sdRestricted / z](C32.lean#L2360) · `:= sdSquare v`

## Proposition 23.1 · The complete primal slice.

For every N > 0, feasibility is equivalent to a = 0, b = 0 and c = N.

Checked inline · 23. Upper bounds with no least member · PDF code p. 146 · EPUB c23.xhtml · [C32.sdSingleton](C32.lean#L2385)

```lean
theorem sdSingleton {N : Int} (n : 0 < N) (a b c : Int) :
    SdSlice N a b c ↔ a = 0 ∧ b = 0 ∧ c = N
```

- Checked inside [C32.sdSingleton / z](C32.lean#L2389) · `:= (sdBlind b c).mp p`

## Theorem 23.2 · The slack check for this slice.

Given N > 0, a feasible block and a valid quote, one has tN − qc = sa + 2tb + (t − q)c and qc ≤ tN.

Checked inline · 23. Upper bounds with no least member · PDF code p. 147 · EPUB c23.xhtml · [C32.sdSliceGap](C32.lean#L2412)

```lean
theorem sdSliceGap {N a b c s t q : Int} (n : 0 < N)
    (x : SdSlice N a b c) (d : SdQuote s t q) :
    t*N - q*c = s*a + 2*t*b + (t-q)*c ∧ q*c ≤ t*N
```

- Checked inside [C32.sdSliceGap / e](C32.lean#L2415) · `: t*N - q*c = s*a + 2*t*b + (t-q)*c`
- Checked inside [C32.sdSliceGap / u](C32.lean#L2419) · `:= Int.mul_nonneg (sdAxes d.2).2 (show 0 ≤ c by omega)`

## Exercise 23.3 · Exclude the candidate price one.

Prove that every valid quote satisfies t > q.

Checked inline · 23. Upper bounds with no least member · PDF code p. 148 · EPUB c23.xhtml · [C32.sdAbove](C32.lean#L2436)

```lean
theorem sdAbove {s t q : Int} (d : SdQuote s t q) :
    q < t
```

- Checked inside [C32.sdAbove / a](C32.lean#L2438) · `:= (sdAxes d.2).2`
- Checked inside [C32.sdAbove / p](C32.lean#L2440) · `: SdPlane 0 t s`
- Checked inside [C32.sdAbove / h](C32.lean#L2442) · `:= d.2 v u`
- Checked inside [C32.sdAbove / k](C32.lean#L2444) · `: 0*u*u + 2*t*u*v + s*v*v = s*v*v + 2*t*v*u + 0*u*u`
- Checked inside [C32.sdAbove / z](C32.lean#L2448) · `:= (sdBlind _ _).mp p`
- Checked inside [C32.sdAbove / b](C32.lean#L2449) · `:= d.1`

## Exercise 23.4 · Always a cheaper quote.

For every positive integer r prove validity of the quote with s = (r + 1)², t = r + 1 and q = r. Also show that any valid quote with entries s,t,q has another valid quote with some entries h,k,l satisfying qk < lt.

Checked inline · 23. Upper bounds with no least member · PDF code p. 150 · EPUB c23.xhtml · [C32.sdCheaper](C32.lean#L2463)

```lean
theorem sdCheaper :
    (∀ r : Int, 0 < r → SdQuote ((r+1)*(r+1)) (r+1) r) ∧
    (∀ s t q : Int, SdQuote s t q →
      ∃ h k l, SdQuote h k l ∧ q*k < l*t)
```

- Checked inside [C32.sdCheaper / f](C32.lean#L2467) · `(r : Int) (a : 0 < r) : SdQuote ((r+1)*(r+1)) (r+1) r`
- Checked inside [C32.sdCheaper / e](C32.lean#L2471) · `: (r+1)*(r+1)*u*u + 2*(r+1)*u*v + (r+1-r)*v*v = ((r+1)*u+v)*((r+1)*u+v)`
- Checked inside [C32.sdCheaper / a](C32.lean#L2478) · `:= d.1`
- Checked inside [C32.sdCheaper / b](C32.lean#L2479) · `:= sdAbove d`
- Checked inside [C32.sdCheaper / m](C32.lean#L2481) · `:= Int.mul_le_mul_of_nonneg_left (show q+1 ≤ t by omega) (show 0 ≤ q+1 by omega)`
- Checked inside [C32.sdCheaper / e](C32.lean#L2483) · `: (q+1)*(q+1) = q*(q+1+1) + 1`

## Lemma 24.1 · Checking the sign convention.

For any feasible block and arbitrary integers s,t,q, the numerator tN + qd of the price difference is sa + 2tb + (t + q)d.

Checked inline · 24. A positive gap with two attained optima · PDF code p. 153 · EPUB c24.xhtml · [C32.sdBlockBill](C32.lean#L2513)

```lean
theorem sdBlockBill {N a b c d : Int} (x : SdBlock N a b c d)
    (s t q : Int) :
    t*N + q*d = s*a + 2*t*b + (t+q)*d
```


## Proposition 24.2 · All primal solutions.

For N > 0 the primal constraints hold exactly when a = b = 0, c ≥ 0 and d = N.

Checked inline · 24. A positive gap with two attained optima · PDF code p. 154 · EPUB c24.xhtml · [C32.sdBlockForm](C32.lean#L2529)

```lean
theorem sdBlockForm {N : Int} (n : 0 < N) (a b c d : Int) :
    SdBlock N a b c d ↔
      a = 0 ∧ b = 0 ∧ 0 ≤ c ∧ d = N
```

- Checked inside [C32.sdBlockForm / z](C32.lean#L2534) · `:= (sdBlind b c).mp p`

## Exercise 24.3 · All dual solutions.

Prove that the dual conditions are equivalent to q > 0, t = 0 and s ≥ 0.

Checked inline · 24. A positive gap with two attained optima · PDF code p. 155 · EPUB c24.xhtml · [C32.sdOldForm](C32.lean#L2549)

```lean
theorem sdOldForm (s t q : Int) :
    SdOld s t q ↔ 0 < q ∧ t = 0 ∧ 0 ≤ s
```

- Checked inside [C32.sdOldForm / d](C32.lean#L2553) · `: SdPlane 0 t s`
- Checked inside [C32.sdOldForm / e](C32.lean#L2555) · `: 0*u*u + 2*t*u*v + s*v*v = s*v*v + 2*t*v*u + 0*u*u`

## Exercise 24.4 · A unit gap at every scale.

For any N,q > 0 show that both systems have feasible points. For every feasible pair prove d = N and t = 0, and show that tN + qd equals the positive product qN. Thus the normalized primal and dual values are constantly −1 and 0 respectively, with both attained.

Checked inline · 24. A positive gap with two attained optima · PDF code p. 156 · EPUB c24.xhtml · [C32.sdUnitGap](C32.lean#L2575)

```lean
theorem sdUnitGap (N q : Int) (n : 0 < N) (p : 0 < q) :
    SdBlock N 0 0 0 N ∧ SdOld 0 0 q ∧
    ∀ a b c d s t, SdBlock N a b c d → SdOld s t q →
      d = N ∧ t = 0 ∧ t*N + q*d = q*N ∧ 0 < q*N
```

- Checked inside [C32.sdUnitGap / f](C32.lean#L2582) · `:= ((sdBlockForm n _ _ _ _).mp x).2.2.2`
- Checked inside [C32.sdUnitGap / g](C32.lean#L2583) · `:= ((sdOldForm _ _ _).mp y).2.1`

## Proposition 25.1 · The feasible set is unchanged.

For every integer N and all candidate entries the augmented constraints hold exactly when the original block constraints do.

Checked inline · 25. Repairing a dual by exposing an equation · PDF code p. 159 · EPUB c25.xhtml · [C32.sdSame](C32.lean#L2608)

```lean
theorem sdSame (N a b c d : Int) :
    SdAug N a b c d ↔ SdBlock N a b c d
```

- Checked inside [C32.sdSame / p](C32.lean#L2613) · `:= x.1`
- Checked inside [C32.sdSame / z](C32.lean#L2615) · `:= (sdBlind b c).mp p`

## Theorem 25.2 · The adjusted gap.

For an augmented feasible point and an augmented quote, tN + qd equals sa + 2(t + r)b + (t + q)d and is nonnegative.

Checked inline · 25. Repairing a dual by exposing an equation · PDF code p. 160 · EPUB c25.xhtml · [C32.sdNewBill](C32.lean#L2636)

```lean
theorem sdNewBill {N a b c d s t r q : Int}
    (x : SdAug N a b c d) (y : SdNew s t r q) :
    t*N + q*d = s*a + 2*(t+r)*b + (t+q)*d ∧
    0 ≤ t*N + q*d
```

- Checked inside [C32.sdNewBill / u](C32.lean#L2640) · `:= sdBlockBill x.1 s t q`
- Checked inside [C32.sdNewBill / h](C32.lean#L2641) · `:= x.2`
- Checked inside [C32.sdNewBill / z](C32.lean#L2642) · `: b = 0`
- Checked inside [C32.sdNewBill / j](C32.lean#L2643) · `:= x.1.2.2.1`
- Checked inside [C32.sdNewBill / k](C32.lean#L2644) · `:= Int.mul_nonneg y.2.2 x.1.2.1`

## Exercise 25.3 · All admissible prices.

For q > 0, show that there exist integers s and r giving an augmented quote with numerator t exactly when −q ≤ t.

Checked inline · 25. Repairing a dual by exposing an equation · PDF code p. 161 · EPUB c25.xhtml · [C32.sdPriceRange](C32.lean#L2660)

```lean
theorem sdPriceRange (q t : Int) (p : 0 < q) :
    (∃ s r, SdNew s t r q) ↔ -q ≤ t
```


## Exercise 25.4 · Close the unit gap.

Fix positive N and q. Show that the augmented system has the feasible point (0,0,0,N). Verify the quote s = 0, t = −q, r = q. Show that it matches every augmented feasible point, and that no quote at any positive scale has a smaller normalized price.

Checked inline · 25. Repairing a dual by exposing an equation · PDF code p. 163 · EPUB c25.xhtml · [C32.sdRepair](C32.lean#L2680)

```lean
theorem sdRepair (N q : Int) (n : 0 < N) (p : 0 < q) :
    SdAug N 0 0 0 N ∧ SdNew 0 (-q) q q ∧
    (∀ a b c d, SdAug N a b c d → (-q)*N + q*d = 0) ∧
    ∀ s k r l, SdNew s k r l → l*(-q) ≤ q*k
```

- Checked inside [C32.sdRepair / j](C32.lean#L2689) · `:= ((sdBlockForm n _ _ _ _).mp x.1).2.2.2`
- Checked inside [C32.sdRepair / h](C32.lean#L2693) · `:= y.2.2`
- Checked inside [C32.sdRepair / u](C32.lean#L2694) · `:= Int.mul_le_mul_of_nonneg_left (show -l ≤ k by omega) (Int.le_of_lt p)`

## Lemma 26.1 · Spin encoding.

On every edge (i,j), twice the crossing indicator is one minus the product of the two spins.

Checked inline · 26. Lifting a graph cut to a matrix · PDF code p. 166 · EPUB c26.xhtml · [C32.sdBits](C32.lean#L2733)

```lean
theorem sdBits (f : I → Bool) (i j : I) :
    2 * sdCross f (i,j) =
      1 - sdSpin (f i) * sdSpin (f j)
```


## Proposition 26.2 · Entry bounds at fixed scale.

If X is a correlation matrix at scale D, every entry Xᵢⱼ lies between −D and D inclusive.

Checked inline · 26. Lifting a graph cut to a matrix · PDF code p. 167 · EPUB c26.xhtml · [C32.sdRange](C32.lean#L2760)

```lean
theorem sdRange {D : Int} {X : SdMat I} (x : SdCorr D X)
    (i j : I) : -D ≤ X i j ∧ X i j ≤ D
```

- Checked inside [C32.sdRange / p](C32.lean#L2763) · `:= x.1`
- Checked inside [C32.sdRange / a](C32.lean#L2768) · `:= x.2.1.2 [i,j] (fun _ => 1)`
- Checked inside [C32.sdRange / b](C32.lean#L2769) · `:= x.2.1.2 [i,j] (fun k => if k = i then 1 else -1)`
- Checked inside [C32.sdRange / z](C32.lean#L2770) · `:= x.2.1.1 j i`

## Exercise 26.3 · Feasibility of the lift.

For every positive integer D and every cut f prove that its lift is a correlation matrix at scale D.

Checked inline · 26. Lifting a graph cut to a matrix · PDF code p. 168 · EPUB c26.xhtml · [C32.sdLifted](C32.lean#L2791)

```lean
theorem sdLifted (D : Int) (p : 0 < D) (f : I → Bool) :
    SdCorr D (sdLift D f)
```


## Exercise 26.4 · No change in cut units.

For every edge list and every cut, the score of the lift at scale D equals 2D times the cut count.

Checked inline · 26. Lifting a graph cut to a matrix · PDF code p. 169 · EPUB c26.xhtml · [C32.sdLiftScore](C32.lean#L2805)

```lean
theorem sdLiftScore (D : Int) (E : List (I × I))
    (f : I → Bool) :
    sdScore D E (sdLift D f) = 2*D * sdCut E f
```

- Checked inside [C32.sdLiftScore / r](C32.lean#L2813) · `:= sdBits f i j`
- Checked inside [C32.sdLiftScore / a](C32.lean#L2814) · `: D - sdLift D f i j = 2*D * sdCross f (i,j)`

## Lemma 27.1 · The residual on one edge.

For a correlation matrix X the test on edge (i,j) equals twice the difference between the proposed price 2D and the earned amount D − Xᵢⱼ.

Checked inline · 27. An edge certificate and its equality cases · PDF code p. 171 · EPUB c27.xhtml · [C32.sdLocal](C32.lean#L2845)

```lean
theorem sdLocal (x : SdCorr D X) (i j : I) :
    sdProbe X (i,j) = 2 * (2*D - (D - X i j))
```

- Checked inside [C32.sdLocal / h](C32.lean#L2847) · `:= x.2.1.1 j i`

## Proposition 27.2 · Gap decomposition on the network.

For every correlation matrix and edge list, twice the quantity 2Dm − G(X) equals the sum of the edge tests.

Checked inline · 27. An edge certificate and its equality cases · PDF code p. 172 · EPUB c27.xhtml · [C32.sdNetwork](C32.lean#L2861)

```lean
theorem sdNetwork (x : SdCorr D X) (E : List (I × I)) :
    2 * (2*D*(E.length : Int) - sdScore D E X) =
      sdSum E (sdProbe X)
```


## Exercise 27.3 · Saturating the edge bound.

Show G(X) ≤ 2Dm. Prove equality holds exactly when Xᵢⱼ = −D on every listed edge.

Checked inline · 27. An edge certificate and its equality cases · PDF code p. 173 · EPUB c27.xhtml · [C32.sdCapacity](C32.lean#L2884)

```lean
theorem sdCapacity (x : SdCorr D X) (E : List (I × I)) :
    sdScore D E X ≤ 2*D*(E.length : Int) ∧
    (sdScore D E X = 2*D*(E.length : Int) ↔
      ∀ e ∈ E, X e.1 e.2 = -D)
```

- Checked inside [C32.sdCapacity / p](C32.lean#L2888) · `(e : I × I) (_ : e ∈ E) : 0 ≤ sdProbe X e`
- Checked inside [C32.sdCapacity / z](C32.lean#L2891) · `:= sdNetwork x E`
- Checked inside [C32.sdCapacity / u](C32.lean#L2897) · `:= b.mp (by omega) _ m`
- Checked inside [C32.sdCapacity / u](C32.lean#L2902) · `: sdSum E (sdProbe X) = 0`
- Checked inside [C32.sdCapacity / w](C32.lean#L2905) · `: X i j = -D`

## Exercise 27.4 · Exactness for a crossing partition.

Let D > 0 and suppose f gives different labels to the endpoints of each listed edge. Prove its lift is feasible, earns 2Dm and has score at least that of every feasible correlation matrix at scale D.

Checked inline · 27. An edge certificate and its equality cases · PDF code p. 175 · EPUB c27.xhtml · [C32.sdBipartite](C32.lean#L2920)

```lean
theorem sdBipartite (D : Int) (p : 0 < D)
    (E : List (I × I)) (f : I → Bool)
    (h : ∀ e ∈ E, f e.1 ≠ f e.2) :
    SdCorr D (sdLift D f) ∧
    sdScore D E (sdLift D f) = 2*D*(E.length : Int) ∧
    ∀ Z, SdCorr D Z → sdScore D E Z ≤ sdScore D E (sdLift D f)
```

- Checked inside [C32.sdBipartite / a](C32.lean#L2926) · `:= sdLifted D p f`
- Checked inside [C32.sdBipartite / r](C32.lean#L2927) · `: sdScore D E (sdLift D f) = 2*D*(E.length : Int)`
- Checked inside [C32.sdBipartite / k](C32.lean#L2930) · `:= h e m`

## Lemma 28.1 · Increment of the edge score.

Prepending i to J adds Dn − R(i,J) to G(J,X), for any integer matrix X and scale D.

Checked inline · 28. One quadratic test for a complete graph · PDF code p. 178 · EPUB c28.xhtml · [C32.sdPrepend](C32.lean#L2967)

```lean
theorem sdPrepend (D : Int) (J : List I)
    (X : SdMat I) (i : I) :
    sdClique D (i :: J) X =
      D*(J.length : Int) - sdSum J (X i) + sdClique D J X
```

- Checked inside [C32.sdPrepend / h](C32.lean#L2971) · `(L : List I) : sdScore D ((L.map (fun j => (i,j))) ++ sdComplete J) X = D*(L.length : Int) - sdSum L (X i) + sdScore D (sdComplete J) X`

## Lemma 28.2 · Increment of the quadratic test.

For a correlation matrix X, prepending i changes W by D + 2R(i,J).

Checked inline · 28. One quadratic test for a complete graph · PDF code p. 179 · EPUB c28.xhtml · [C32.sdGlobalStep](C32.lean#L2996)

```lean
theorem sdGlobalStep (x : SdCorr D X) (J : List I) (i : I) :
    sdGlobal (i :: J) X =
      D + 2*sdSum J (X i) + sdGlobal J X
```

- Checked inside [C32.sdGlobalStep / c](C32.lean#L2999) · `(L : List I) : sdSum L (fun j => X j i + sdSum J (X j)) = sdSum L (X i) + sdSum L (fun j => sdSum J (X j))`
- Checked inside [C32.sdGlobalStep / b](C32.lean#L3006) · `:= x.2.1.1 j i`

## Exercise 28.3 · Eliminate the row sums.

Prove that 2G(J,X) + W(J,X) = Dn² for every vertex list J and correlation matrix X.

Checked inline · 28. One quadratic test for a complete graph · PDF code p. 181 · EPUB c28.xhtml · [C32.sdBalance](C32.lean#L3025)

```lean
theorem sdBalance (x : SdCorr D X) (J : List I) :
    2*sdClique D J X + sdGlobal J X =
      D*(J.length : Int)*(J.length : Int)
```


## Exercise 28.4 · The complete graph bound.

Show that 2G(J,X) ≤ Dn², with equality exactly when the all-ones test on J is zero.

Checked inline · 28. One quadratic test for a complete graph · PDF code p. 182 · EPUB c28.xhtml · [C32.sdCliqueBound](C32.lean#L3050)

```lean
theorem sdCliqueBound (x : SdCorr D X) (J : List I) :
    2*sdClique D J X ≤ D*(J.length : Int)*(J.length : Int) ∧
    (2*sdClique D J X = D*(J.length : Int)*(J.length : Int) ↔
      sdGlobal J X = 0)
```

- Checked inside [C32.sdCliqueBound / p](C32.lean#L3054) · `: 0 ≤ sdGlobal J X`
- Checked inside [C32.sdCliqueBound / h](C32.lean#L3055) · `:= sdBalance x J`

## Proposition 29.1 · Imbalance as a quadratic test.

For every list J and cut f the value of W on the lift equals D z², where z is the sum of the spins.

Checked inline · 29. The parity information that a cut carries · PDF code p. 184 · EPUB c29.xhtml · [C32.sdLiftTest](C32.lean#L3080)

```lean
theorem sdLiftTest (D : Int) (J : List I) (f : I → Bool) :
    sdGlobal J (sdLift D f) =
      D*(sdTilt J f * sdTilt J f)
```

- Checked inside [C32.sdLiftTest / h](C32.lean#L3084) · `(i j : I) : sdLift D f i j = D*(u i*u j)`
- Checked inside [C32.sdLiftTest / b](C32.lean#L3086) · `(i : I) : u i * sdSum J u = sdSum J u * u i`

## Theorem 29.2 · All the crossing edges from one number.

For any list of length n and any cut with spin sum z, one has 4K + z² = n².

Checked inline · 29. The parity information that a cut carries · PDF code p. 185 · EPUB c29.xhtml · [C32.sdCutIdentity](C32.lean#L3101)

```lean
theorem sdCutIdentity (J : List I) (f : I → Bool) :
    4*sdCut (sdComplete J) f + sdTilt J f * sdTilt J f =
      (J.length : Int)*(J.length : Int)
```

- Checked inside [C32.sdCutIdentity / h](C32.lean#L3104) · `:= sdBalance (sdLifted 1 (by decide) f) J`

## Exercise 29.3 · A witness for the parity.

For every list and assignment exhibit an integer k with z = n − 2k.

Checked inline · 29. The parity information that a cut carries · PDF code p. 186 · EPUB c29.xhtml · [C32.sdParity](C32.lean#L3119)

```lean
theorem sdParity (J : List I) (f : I → Bool) :
    ∃ k : Int, sdTilt J f = (J.length : Int) - 2*k
```


## Exercise 29.4 · The closest possible balance.

Suppose n = 2r + 1 for some integer r. Show that 4K ≤ n² − 1 and that equality holds exactly when the spin sum is 1 or −1.

Checked inline · 29. The parity information that a cut carries · PDF code p. 188 · EPUB c29.xhtml · [C32.sdOdd](C32.lean#L3149)

```lean
theorem sdOdd (J : List I) (f : I → Bool) (r : Int)
    (a : (J.length : Int) = 2*r + 1) :
    4*sdCut (sdComplete J) f ≤
        (J.length : Int)*(J.length : Int) - 1 ∧
    (4*sdCut (sdComplete J) f =
        (J.length : Int)*(J.length : Int) - 1 ↔
      sdTilt J f = 1 ∨ sdTilt J f = -1)
```

- Checked inside [C32.sdOdd / u](C32.lean#L3158) · `: z ≠ 0`
- Checked inside [C32.sdOdd / v](C32.lean#L3159) · `:= sdSquare z`
- Checked inside [C32.sdOdd / p](C32.lean#L3160) · `: 1 ≤ z*z`
- Checked inside [C32.sdOdd / w](C32.lean#L3161) · `:= sdCutIdentity J f`
- Checked inside [C32.sdOdd / j](C32.lean#L3168) · `: (z-1)*(z+1) = z*z-1`
- Checked inside [C32.sdOdd / c](C32.lean#L3169) · `:= Int.mul_eq_zero.mp (show (z-1)*(z+1) = 0 by omega)`

## Proposition 30.1 · A factored triangle.

For every positive integer h the proposed matrix T is a correlation matrix at scale 2h. Its entries are 2h on the diagonal and −h everywhere off the diagonal.

Checked inline · 30. The triangle and an exact rounding threshold · PDF code p. 192 · EPUB c30.xhtml · [C32.sdTriangleData](C32.lean#L3216)

```lean
theorem sdTriangleData (h : Int) (p : 0 < h) :
    SdCorr (2*h) (sdTriangle h) ∧
    ∀ i j, sdTriangle h i j = if i = j then 2*h else -h
```

- Checked inside [C32.sdTriangleData / a](C32.lean#L3219) · `: SdPSD (sdTriangle h)`
- Checked inside [C32.sdTriangleData / b](C32.lean#L3225) · `(i j : SdNode) : sdTriangle h i j = if i = j then 2*h else -h`

## Theorem 30.2 · Value of the matrix program.

For every positive h, T is feasible and has score 9h. Every correlation matrix at scale 2h has score at most 9h.

Checked inline · 30. The triangle and an exact rounding threshold · PDF code p. 193 · EPUB c30.xhtml · [C32.sdTriangleOpt](C32.lean#L3241)

```lean
theorem sdTriangleOpt (h : Int) (p : 0 < h) :
    SdCorr (2*h) (sdTriangle h) ∧
    sdClique (2*h) sdThree (sdTriangle h) = 9*h ∧
    ∀ X : SdMat SdNode, SdCorr (2*h) X →
      sdClique (2*h) sdThree X ≤ 9*h
```

- Checked inside [C32.sdTriangleOpt / z](C32.lean#L3247) · `: sdGlobal sdThree (sdTriangle h) = 0`
- Checked inside [C32.sdTriangleOpt / j](C32.lean#L3250) · `:= (sdCliqueBound a sdThree).2.mpr z`
- Checked inside [C32.sdTriangleOpt / n](C32.lean#L3251) · `: (sdThree.length : Int) = 3`
- Checked inside [C32.sdTriangleOpt / w](C32.lean#L3255) · `:= (sdCliqueBound x sdThree).1`

## Exercise 30.3 · The best sign lift.

Prove that isolating A cuts two edges and gives lift score 8h. For every competing assignment prove that it cuts at most two edges and that its lift score is at most 8h, for every positive h.

Checked inline · 30. The triangle and an exact rounding threshold · PDF code p. 195 · EPUB c30.xhtml · [C32.sdTriangleCut](C32.lean#L3281)

```lean
theorem sdTriangleCut (h : Int) (p : 0 < h) :
    sdCut (sdComplete sdThree) sdSolo = 2 ∧
    sdRoundScore h sdSolo = 8*h ∧
    ∀ f : SdNode → Bool, sdCut (sdComplete sdThree) f ≤ 2 ∧
      sdRoundScore h f ≤ 8*h
```

- Checked inside [C32.sdTriangleCut / z](C32.lean#L3286) · `: sdCut (sdComplete sdThree) sdSolo = 2`
- Checked inside [C32.sdTriangleCut / u](C32.lean#L3291) · `:= (sdOdd sdThree f 1 (by decide)).1`
- Checked inside [C32.sdTriangleCut / b](C32.lean#L3293) · `: sdCut (sdComplete sdThree) f ≤ 2`
- Checked inside [C32.sdTriangleCut / a](C32.lean#L3296) · `:= Int.mul_le_mul_of_nonneg_left b (show 0 ≤ 2*(2*h) by omega)`

## Exercise 30.4 · The exact threshold.

Prove that the constant rule isolating A retains at least eight ninths of every feasible input score. Conversely, for any deterministic rule and positive integers p,q with 8q < 9p, exhibit a feasible input on which the rule fails to retain p/q of the score.

Checked inline · 30. The triangle and an exact rounding threshold · PDF code p. 197 · EPUB c30.xhtml · [C32.sdThreshold](C32.lean#L3312)

```lean
theorem sdThreshold (h : Int) (a : 0 < h) :
    (∀ X : SdMat SdNode, SdCorr (2*h) X →
      8*sdClique (2*h) sdThree X ≤ 9*sdRoundScore h sdSolo) ∧
    ∀ R : SdMat SdNode → SdNode → Bool,
      ∀ p q : Int, 0 < p → 0 < q → 8*q < 9*p →
        ∃ X, SdCorr (2*h) X ∧
          q*sdRoundScore h (R X) < p*sdClique (2*h) sdThree X
```

- Checked inside [C32.sdThreshold / u](C32.lean#L3323) · `:= b X x`
- Checked inside [C32.sdThreshold / m](C32.lean#L3329) · `:= Int.mul_le_mul_of_nonneg_left (w (R (sdTriangle h))).2 (Int.le_of_lt v)`
- Checked inside [C32.sdThreshold / j](C32.lean#L3331) · `:= Int.mul_lt_mul_of_pos_right k a`

## Lemma 31.1 · One variable at a time.

For any rational z and natural i and j the power with exponent i+j is the product of the powers with exponents i and j.

Checked inline · 31. Reading a polynomial certificate · PDF code p. 200 · EPUB c31.xhtml · [C32.sosPow](C32.lean#L3371)

```lean
theorem sosPow (z : Rat) (i j : Nat) :
    z ^ (i+j) = z ^ i * z ^ j
```


## Theorem 31.2 · Multiplication by joining.

For every pair of addresses a and b and every point x, evaluation at their join equals the product of the evaluations at a and b.

Checked inline · 31. Reading a polynomial certificate · PDF code p. 201 · EPUB c31.xhtml · [C32.sosJoinEval](C32.lean#L3388)

```lean
theorem sosJoinEval (a b : SosKey) (x : SosPoint) :
    sosMon (sosJoin a b) x = sosMon a x * sosMon b x
```


## Exercise 31.3 · Reversing the factors.

Show that joining a with b gives exactly the same address as joining b with a, including when their lengths differ.

Checked inline · 31. Reading a polynomial certificate · PDF code p. 203 · EPUB c31.xhtml · [C32.sosJoinSwap](C32.lean#L3409)

```lean
theorem sosJoinSwap (a b : SosKey) :
    sosJoin a b = sosJoin b a
```


## Exercise 31.4 · Padding at the far end.

Show that the empty address and the one-entry address containing zero are unequal yet give equal values at every point.

Checked inline · 31. Reading a polynomial certificate · PDF code p. 203 · EPUB c31.xhtml · [C32.sosPadding](C32.lean#L3425)

```lean
theorem sosPadding :
    ([] : SosKey) ≠ [0] ∧ ∀ x, sosMon [] x = sosMon [0] x
```


## Exercise 32.1 · Vanishing on the list.

If f is zero on each entry in a list s, prove that its total is zero. Require no information about its values elsewhere.

Checked inline · 32. A finite sum that remembers every occurrence · PDF code p. 205 · EPUB c32.xhtml · [C32.sosNull](C32.lean#L3455)

```lean
theorem sosNull {A : Type} (s : List A) (f : A → Rat)
    (h : ∀ t ∈ s, f t = 0) : sosTotal s f = 0
```


## Lemma 32.2 · Separate two charges.

The total of a pointwise sum of functions f and g is the sum of their totals on the same list.

Checked inline · 32. A finite sum that remembers every occurrence · PDF code p. 206 · EPUB c32.xhtml · [C32.sosAdd](C32.lean#L3470)

```lean
theorem sosAdd {A : Type} (s : List A) (f g : A → Rat) :
    sosTotal s (fun t => f t + g t) =
      sosTotal s f + sosTotal s g
```


## Exercise 32.3 · An external scalar.

Show that a constant rational multiplier on the left or on the right inside a total can be moved outside on the same side.

Checked inline · 32. A finite sum that remembers every occurrence · PDF code p. 207 · EPUB c32.xhtml · [C32.sosGain](C32.lean#L3487)

```lean
theorem sosGain {A : Type} (s : List A) (c : Rat) (f : A → Rat) :
    sosTotal s (fun t => c * f t) = c * sosTotal s f ∧
    sosTotal s (fun t => f t * c) = sosTotal s f * c
```


## Theorem 32.4 · Exchange of totals.

For any lists r and s and rational table f(i,j), taking the total over s first and then over r equals taking the total over r first and then over s.

Checked inline · 32. A finite sum that remembers every occurrence · PDF code p. 208 · EPUB c32.xhtml · [C32.sosExchange](C32.lean#L3506)

```lean
theorem sosExchange {A B : Type} (r : List A) (s : List B)
    (f : A → B → Rat) :
    sosTotal r (fun i => sosTotal s (f i)) =
      sosTotal s (fun j => sosTotal r (fun i => f i j))
```


## Lemma 33.1 · Add a block.

For every rational charge f the total on two lists concatenated in order equals the sum of their totals.

Checked inline · 33. A product routine with a proof · PDF code p. 211 · EPUB c33.xhtml · [C32.sosAppend](C32.lean#L3542)

```lean
theorem sosAppend {A : Type} (r s : List A) (f : A → Rat) :
    sosTotal (r ++ s) f = sosTotal r f + sosTotal s f
```


## Exercise 33.2 · Transform a list.

For any function g and any rational charge f on its output type, show that summing f on the mapped list gives the total of i ↦ f(g(i)) on the original list.

Checked inline · 33. A product routine with a proof · PDF code p. 212 · EPUB c33.xhtml · [C32.sosMap](C32.lean#L3556)

```lean
theorem sosMap {A B : Type} (r : List A) (g : A → B)
    (f : B → Rat) :
    sosTotal (r.map g) f = sosTotal r (fun i => f (g i))
```


## Exercise 33.3 · Produce one row per entry.

Suppose g assigns a list to each entry i. Show that the total of f on the concatenation of these lists equals the total over i of the individual row totals.

Checked inline · 33. A product routine with a proof · PDF code p. 213 · EPUB c33.xhtml · [C32.sosRows](C32.lean#L3570)

```lean
theorem sosRows {A B : Type} (r : List A) (g : A → List B)
    (f : B → Rat) :
    sosTotal (r.flatMap g) f =
      sosTotal r (fun i => sosTotal (g i) f)
```


## Theorem 33.4 · Evaluation of a product.

At every rational point, the polynomial file produced from p and q by this routine evaluates to the product of their values.

Checked inline · 33. A product routine with a proof · PDF code p. 214 · EPUB c33.xhtml · [C32.sosProductEval](C32.lean#L3596)

```lean
theorem sosProductEval (p q : SosPoly) (x : SosPoint) :
    sosEval (sosProduct p q) x = sosEval p x * sosEval q x
```

- Checked inside [C32.sosProductEval / h](C32.lean#L3599) · `(u v : SosTerm) : u.2*v.2 * sosMon (sosJoin u.1 v.1) x = f u * f v`
- Checked inside [C32.sosProductEval / k](C32.lean#L3606) · `(u : SosTerm)`

## Exercise 34.1 · Local equality.

Prove that equality of two charges f and g on all entries of a list s suffices for equality of the corresponding totals.

Checked inline · 34. Matching every relevant coefficient · PDF code p. 216 · EPUB c34.xhtml · [C32.sosOn](C32.lean#L3638)

```lean
theorem sosOn {A : Type} (s : List A) (f g : A → Rat)
    (h : ∀ t ∈ s, f t = g t) : sosTotal s f = sosTotal s g
```


## Lemma 34.2 · Charge a term once.

If K has no duplicates and contains the address of a term t, then summing hit(t,a) times the monomial at a over K gives exactly the contribution of t to evaluation at x.

Checked inline · 34. Matching every relevant coefficient · PDF code p. 217 · EPUB c34.xhtml · [C32.sosOnce](C32.lean#L3653)

```lean
theorem sosOnce (K : List SosKey) (t : SosTerm) (x : SosPoint)
    (d : K.Nodup) (m : t.1 ∈ K) :
    sosTotal K (fun a => sosHit t a * sosMon a x) =
      t.2 * sosMon t.1 x
```

- Checked inside [C32.sosOnce / z](C32.lean#L3663) · `:= sosNull as (fun b => sosHit t b * sosMon b x) (by intro b p have n : t.1 ≠ b := by intro e apply r rw [← h,e] exact p simp [sosHit,n])`
- Checked inside [C32.sosOnce / n](C32.lean#L3666) · `: t.1 ≠ b`
- Checked inside [C32.sosOnce / p](C32.lean#L3674) · `: t.1 ∈ as`

## Theorem 34.3 · Reconstructing a polynomial.

Let K be duplicate free and cover the addresses in p. The sum over K of the coefficient at a times its monomial value at x equals evaluation of p at x.

Checked inline · 34. Matching every relevant coefficient · PDF code p. 219 · EPUB c34.xhtml · [C32.sosGather](C32.lean#L3688)

```lean
theorem sosGather (K : List SosKey) (p : SosPoly) (x : SosPoint)
    (d : K.Nodup) (c : sosCovers K p) :
    sosTotal K (fun a => sosCoeff p a * sosMon a x) =
      sosEval p x
```

- Checked inside [C32.sosGather / h](C32.lean#L3693) · `(a : SosKey) : sosCoeff p a * sosMon a x = sosTotal p (f a)`

## Exercise 34.4 · Sound comparison.

If p and q match on K, prove that their evaluations agree at every rational point.

Checked inline · 34. Matching every relevant coefficient · PDF code p. 220 · EPUB c34.xhtml · [C32.sosMatchEval](C32.lean#L3717)

```lean
theorem sosMatchEval (K : List SosKey) (p q : SosPoly)
    (h : sosMatch K p q) (x : SosPoint) :
    sosEval p x = sosEval q x
```


## Exercise 35.1 · A single square.

Prove that the square of any rational u is nonnegative and that it vanishes exactly when u is zero.

Checked inline · 35. What a list of squares proves · PDF code p. 222 · EPUB c35.xhtml · [C32.sosSquare](C32.lean#L3748)

```lean
theorem sosSquare (u : Rat) :
    0 ≤ u*u ∧ (u*u = 0 ↔ u = 0)
```

- Checked inside [C32.sosSquare / p](C32.lean#L3753) · `: 0 ≤ -u`
- Checked inside [C32.sosSquare / q](C32.lean#L3754) · `:= Rat.mul_nonneg p p`

## Theorem 35.2 · Detect every residual.

For any list s and function f its energy is nonnegative. This energy equals zero if and only if f vanishes on every member of s.

Checked inline · 35. What a list of squares proves · PDF code p. 223 · EPUB c35.xhtml · [C32.sosEnergySpec](C32.lean#L3765)

```lean
theorem sosEnergySpec {A : Type} (s : List A) (f : A → Rat) :
    0 ≤ sosEnergy s f ∧
    (sosEnergy s f = 0 ↔ ∀ t ∈ s, f t = 0)
```

- Checked inside [C32.sosEnergySpec / h](C32.lean#L3771) · `:= sosSquare (f t)`

## Exercise 35.3 · The value of a square file.

Prove that the evaluation of Squares(F) at x is the energy on F of the individual evaluations at x.

Checked inline · 35. What a list of squares proves · PDF code p. 224 · EPUB c35.xhtml · [C32.sosFile](C32.lean#L3794)

```lean
theorem sosFile (F : List SosPoly) (x : SosPoint) :
    sosEval (sosSquares F) x =
      sosEnergy F (fun p => sosEval p x)
```


## Theorem 35.4 · A verified sum of squares.

Suppose p matches Squares(F) on K. At each rational point x its value is nonnegative and is zero exactly when every polynomial listed in F vanishes at x.

Checked inline · 35. What a list of squares proves · PDF code p. 225 · EPUB c35.xhtml · [C32.sosCertified](C32.lean#L3811)

```lean
theorem sosCertified (K : List SosKey) (p : SosPoly)
    (F : List SosPoly) (h : sosMatch K p (sosSquares F))
    (x : SosPoint) :
    0 ≤ sosEval p x ∧
    (sosEval p x = 0 ↔ ∀ q ∈ F, sosEval q x = 0)
```


## Lemma 36.1 · Outer product.

For any row a and input u, the form of the matrix with entries a(i)a(j) on B is the square of L(B,a,u).

Checked inline · 36. The matrix behind the residuals · PDF code p. 228 · EPUB c36.xhtml · [C32.sosOuter](C32.lean#L3849)

```lean
theorem sosOuter {I : Type} (B : List I) (a u : I → Rat) :
    sosForm B (fun i j => a i*a j) u =
      sosLin B a u * sosLin B a u
```

- Checked inside [C32.sosOuter / h](C32.lean#L3853) · `(i j : I) : a i*a j * (u i*u j) = f i * f j`
- Checked inside [C32.sosOuter / k](C32.lean#L3857) · `(i : I)`

## Exercise 36.2 · Form of a sum.

Prove that the form at u of the entrywise sum of matrices P and Q equals the sum of their forms at u. Symmetry of either matrix is unnecessary.

Checked inline · 36. The matrix behind the residuals · PDF code p. 229 · EPUB c36.xhtml · [C32.sosFormAdd](C32.lean#L3869)

```lean
theorem sosFormAdd {I : Type} (B : List I)
    (P Q : I → I → Rat) (u : I → Rat) :
    sosForm B (fun i j => P i j + Q i j) u =
      sosForm B P u + sosForm B Q u
```


## Exercise 36.3 · Symmetry on all indices.

For the given rows show G(i,j) = G(j,i) for arbitrary i and j, including those outside a proposed basis list.

Checked inline · 36. The matrix behind the residuals · PDF code p. 230 · EPUB c36.xhtml · [C32.sosSym](C32.lean#L3891)

```lean
theorem sosSym {D I : Type} (R : List D) (A : D → I → Rat)
    (i j : I) : sosGram R A i j = sosGram R A j i :=
  sosOn R _ _ (fun _ _ => Rat.mul_comm _ _)
```


## Theorem 36.4 · A Gram certificate.

For every B, R and A the form of G at every u equals the energy on R of the residuals r ↦ L(B,A(r,·),u). The matrix G is PSD on B.

Checked inline · 36. The matrix behind the residuals · PDF code p. 231 · EPUB c36.xhtml · [C32.sosGramProof](C32.lean#L3902)

```lean
theorem sosGramProof {D I : Type} (B : List I) (R : List D)
    (A : D → I → Rat) :
    (∀ u, sosForm B (sosGram R A) u =
      sosEnergy R (fun r => sosLin B (A r) u)) ∧
    sosPSD B (sosGram R A)
```

- Checked inside [C32.sosGramProof / e](C32.lean#L3907) · `(u : I → Rat) : sosForm B (sosGram R A) u = sosEnergy R (fun r => sosLin B (A r) u)`

## Lemma 37.1 · A coefficient equation.

For any address b the coefficient at b of the image equals the double total over B of Q(i,j) when the join is b and zero otherwise.

Checked inline · 37. The linear equations of a Gram search · PDF code p. 234 · EPUB c37.xhtml · [C32.sosImageCoeff](C32.lean#L3952)

```lean
theorem sosImageCoeff {I : Type} (B : List I)
    (a : I → SosKey) (Q : I → I → Rat) (b : SosKey) :
    sosCoeff (sosImage B a Q) b =
      sosTotal B (fun i => sosTotal B (fun j =>
        if sosJoin (a i) (a j) = b then Q i j else 0))
```


## Exercise 37.2 · Evaluation of the image.

Prove that the value of the image at x equals the form of Q at the monomial vector z, with no positivity or symmetry hypotheses.

Checked inline · 37. The linear equations of a Gram search · PDF code p. 235 · EPUB c37.xhtml · [C32.sosImageValue](C32.lean#L3969)

```lean
theorem sosImageValue {I : Type} (B : List I)
    (a : I → SosKey) (Q : I → I → Rat) (x : SosPoint) :
    sosEval (sosImage B a Q) x =
      sosForm B Q (fun i => sosMon (a i) x)
```


## Theorem 37.3 · Soundness of the Gram search.

For any matrix Q that is PSD on B and any p matching its image on K, the value of p is nonnegative at every rational assignment.

Checked inline · 37. The linear equations of a Gram search · PDF code p. 236 · EPUB c37.xhtml · [C32.sosGramSafe](C32.lean#L3983)

```lean
theorem sosGramSafe {I : Type} (B : List I) (a : I → SosKey)
    (Q : I → I → Rat) (p : SosPoly) (K : List SosKey)
    (d : sosPSD B Q) (h : sosMatch K p (sosImage B a Q))
    (x : SosPoint) : 0 ≤ sosEval p x
```


## Exercise 37.4 · A zero test from the factor.

Let p match the image of the Gram matrix of rows R and A on K. Show that p evaluates to zero at x exactly when each listed row has zero linear value on the monomial vector at x.

Checked inline · 37. The linear equations of a Gram search · PDF code p. 237 · EPUB c37.xhtml · [C32.sosGramRoot](C32.lean#L4000)

```lean
theorem sosGramRoot {D I : Type} (B : List I) (a : I → SosKey)
    (R : List D) (A : D → I → Rat) (p : SosPoly)
    (K : List SosKey)
    (h : sosMatch K p (sosImage B a (sosGram R A)))
    (x : SosPoint) :
    sosEval p x = 0 ↔ ∀ r ∈ R,
      sosLin B (A r) (fun i => sosMon (a i) x) = 0
```


## Exercise 38.1 · Count the free entries.

Show that the five equations hold exactly when a = f = 1, b = e = 0 and d = 2−2c. Do this for arbitrary rational entries.

Checked inline · 38. An entire Gram interval for one quartic · PDF code p. 240 · EPUB c38.xhtml · [C32.sosFree](C32.lean#L4042)

```lean
theorem sosFree (a b c d e f : Rat) :
    sosFive a b c d e f ↔
    a = 1 ∧ b = 0 ∧ d = 2-2*c ∧ e = 0 ∧ f = 1
```


## Lemma 38.2 · The monomial curve.

For all rational t and x, the form P at the triple 1,x,x² is 1 + 2x² + x⁴.

Checked inline · 38. An entire Gram interval for one quartic · PDF code p. 241 · EPUB c38.xhtml · [C32.sosCurve](C32.lean#L4055)

```lean
theorem sosCurve (t x : Rat) :
    sosPencil t 1 x (x*x) = 1+2*(x*x)+(x*x)*(x*x)
```


## Exercise 38.3 · Expose the endpoints.

Establish the identity 2P(t,u,v,w) = (1+t)(u+w)² + (1−t)((u−w)² + 4v²) for every rational parameter and every triple.

Checked inline · 38. An entire Gram interval for one quartic · PDF code p. 242 · EPUB c38.xhtml · [C32.sosEndpoints](C32.lean#L4070)

```lean
theorem sosEndpoints (t u v w : Rat) :
    2*sosPencil t u v w =
      (1+t)*((u+w)*(u+w)) +
      (1-t)*((u-w)*(u-w) + 4*(v*v))
```


## Theorem 38.4 · All feasible parameters.

For a rational t the form P is nonnegative at every rational triple if and only if −1 ≤ t ≤ 1.

Checked inline · 38. An entire Gram interval for one quartic · PDF code p. 243 · EPUB c38.xhtml · [C32.sosInterval](C32.lean#L4085)

```lean
theorem sosInterval (t : Rat) :
    (∀ u v w, 0 ≤ sosPencil t u v w) ↔ -1 ≤ t ∧ t ≤ 1
```

- Checked inside [C32.sosInterval / a](C32.lean#L4089) · `:= h 1 0 1`
- Checked inside [C32.sosInterval / b](C32.lean#L4090) · `:= h 1 0 (-1)`
- Checked inside [C32.sosInterval / a](C32.lean#L4094) · `: 0 ≤ 1+t`
- Checked inside [C32.sosInterval / b](C32.lean#L4095) · `: 0 ≤ 1-t`
- Checked inside [C32.sosInterval / p](C32.lean#L4096) · `:= Rat.mul_nonneg a (sosSquare (u+w)).1`
- Checked inside [C32.sosInterval / z](C32.lean#L4097) · `:= Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) (sosSquare v).1`
- Checked inside [C32.sosInterval / q](C32.lean#L4099) · `:= Rat.mul_nonneg b (Rat.add_nonneg (sosSquare (u-w)).1 z)`
- Checked inside [C32.sosInterval / e](C32.lean#L4101) · `:= sosEndpoints t u v w`

## Exercise 39.1 · Check the specification.

Show that the target file evaluates to M at the first two coordinates of any point, and that its coefficient at address two, two is −3.

Checked inline · 39. A coefficient that a small basis cannot supply · PDF code p. 246 · EPUB c39.xhtml · [C32.sosMotzFile](C32.lean#L4145)

```lean
theorem sosMotzFile (x : SosPoint) :
    sosEval sosTarget x = sosMotz (x 0) (x 1) ∧
    sosCoeff sosTarget [2,2] = -3
```


## Lemma 39.2 · A unique ordered pair.

For any rational matrix Q on the four names the coefficient of the image at two, two is exactly Q(mixed,mixed).

Checked inline · 39. A coefficient that a small basis cannot supply · PDF code p. 248 · EPUB c39.xhtml · [C32.sosOnePair](C32.lean#L4164)

```lean
theorem sosOnePair (Q : SosFour → SosFour → Rat) :
    sosCoeff (sosImage sosFour sosAddress Q) [2,2] =
      Q .mixed .mixed
```


## Exercise 39.3 · A test vector.

If Q is PSD on these four positions, prove Q(mixed,mixed) ≥ 0.

Checked inline · 39. A coefficient that a small basis cannot supply · PDF code p. 248 · EPUB c39.xhtml · [C32.sosPivot](C32.lean#L4178)

```lean
theorem sosPivot (Q : SosFour → SosFour → Rat)
    (d : sosPSD sosFour Q) : 0 ≤ Q .mixed .mixed
```

- Checked inside [C32.sosPivot / h](C32.lean#L4180) · `:= d.2 (fun i => if i = .mixed then 1 else 0)`

## Theorem 39.4 · Restricted Gram obstruction.

For every ledger K and matrix Q that is PSD on the four basis positions, the target fails to match the image of Q on K.

Checked inline · 39. A coefficient that a small basis cannot supply · PDF code p. 249 · EPUB c39.xhtml · [C32.sosBlocked](C32.lean#L4193)

```lean
theorem sosBlocked (K : List SosKey)
    (Q : SosFour → SosFour → Rat) (d : sosPSD sosFour Q) :
    ¬ sosMatch K sosTarget (sosImage sosFour sosAddress Q)
```

- Checked inside [C32.sosBlocked / p](C32.lean#L4197) · `: ([2,2] : SosKey) ∈ K`
- Checked inside [C32.sosBlocked / e](C32.lean#L4199) · `:= h.2.2.2 [2,2] p`
- Checked inside [C32.sosBlocked / b](C32.lean#L4201) · `:= sosPivot Q d`

## Exercise 40.1 · The exceptional branch.

For rational d,a suppose d ≥ 0, da ≥ 0 and d = 0 implies a ≥ 0. Prove a ≥ 0.

Checked inline · 40. A multiplier that vanishes · PDF code p. 252 · EPUB c40.xhtml · [C32.sosCancel](C32.lean#L4222)

```lean
theorem sosCancel (d a : Rat) (h : 0 ≤ d) (p : 0 ≤ d*a)
    (z : d = 0 → 0 ≤ a) : 0 ≤ a
```

- Checked inside [C32.sosCancel / u](C32.lean#L4228) · `: 0 < d`
- Checked inside [C32.sosCancel / v](C32.lean#L4229) · `: 0 < -a`
- Checked inside [C32.sosCancel / w](C32.lean#L4230) · `:= Rat.mul_pos u v`

## Lemma 40.2 · The cleared identity.

For every rational x and y the product r M(x,y) equals A² + B² + C².

Checked inline · 40. A multiplier that vanishes · PDF code p. 253 · EPUB c40.xhtml · [C32.sosCleared](C32.lean#L4256)

```lean
theorem sosCleared (x y : Rat) :
    sosAux x y * sosMotz x y =
      sosA x y * sosA x y + sosB x y * sosB x y +
      sosC x y * sosC x y
```


## Theorem 40.3 · Sign of the original polynomial.

For every pair of rational numbers x,y the Motzkin polynomial M(x,y) is nonnegative.

Checked inline · 40. A multiplier that vanishes · PDF code p. 254 · EPUB c40.xhtml · [C32.sosMotzSign](C32.lean#L4271)

```lean
theorem sosMotzSign (x y : Rat) : 0 ≤ sosMotz x y
```

- Checked inside [C32.sosMotzSign / u](C32.lean#L4272) · `:= sosSquare x`
- Checked inside [C32.sosMotzSign / v](C32.lean#L4273) · `:= sosSquare y`
- Checked inside [C32.sosMotzSign / hx](C32.lean#L4281) · `: x = 0`
- Checked inside [C32.sosMotzSign / hy](C32.lean#L4282) · `: y = 0`

## Exercise 40.4 · Which inputs give zero?

Prove that M(x,y) is zero exactly when x² and y² are both one.

Checked inline · 40. A multiplier that vanishes · PDF code p. 256 · EPUB c40.xhtml · [C32.sosMotzRoots](C32.lean#L4297)

```lean
theorem sosMotzRoots (x y : Rat) :
    sosMotz x y = 0 ↔ x*x = 1 ∧ y*y = 1
```

- Checked inside [C32.sosMotzRoots / e](C32.lean#L4301) · `:= sosCleared x y`
- Checked inside [C32.sosMotzRoots / a](C32.lean#L4303) · `:= (sosSquare (sosA x y)).1`
- Checked inside [C32.sosMotzRoots / b](C32.lean#L4304) · `:= sosSquare (sosB x y)`
- Checked inside [C32.sosMotzRoots / c](C32.lean#L4305) · `:= sosSquare (sosC x y)`
- Checked inside [C32.sosMotzRoots / s](C32.lean#L4306) · `:= b.2.mp (by grind)`
- Checked inside [C32.sosMotzRoots / t](C32.lean#L4307) · `:= c.2.mp (by grind)`
- Checked inside [C32.sosMotzRoots / hx](C32.lean#L4308) · `: x ≠ 0`
- Checked inside [C32.sosMotzRoots / hy](C32.lean#L4313) · `: y ≠ 0`
- Checked inside [C32.sosMotzRoots / l](C32.lean#L4320) · `:= (Rat.mul_eq_zero.mp s).resolve_left hx`
- Checked inside [C32.sosMotzRoots / m](C32.lean#L4321) · `:= (Rat.mul_eq_zero.mp t).resolve_left hy`

## Exercise 41.1 · Sign of a finite bill.

Given a rational charge f that is nonnegative on every member of a list L, show that its total on L is nonnegative.

Checked inline · 41. Certificates under inequalities and equations · PDF code p. 259 · EPUB c41.xhtml · [C32.sosBill](C32.lean#L4360)

```lean
theorem sosBill {A : Type} (L : List A) (f : A → Rat)
    (h : ∀ a ∈ L, 0 ≤ f a) : 0 ≤ sosTotal L f
```


## Lemma 41.2 · Inequality generators.

Suppose x is feasible for G,H and every generator used in L occurs in G. The evaluation of the inequality file Cone(L) at x is nonnegative.

Checked inline · 41. Certificates under inequalities and equations · PDF code p. 260 · EPUB c41.xhtml · [C32.sosConeSign](C32.lean#L4376)

```lean
theorem sosConeSign (G H : List SosPoly) (L : SosIneq)
    (x : SosPoint) (p : sosFeasible G H x)
    (m : ∀ t ∈ L, t.1 ∈ G) :
    0 ≤ sosEval (sosCone L) x
```


## Exercise 41.3 · Equality generators.

Assume x is feasible and every generator used in J belongs to H. Prove that the file Ideal(J) evaluates to zero at x.

Checked inline · 41. Certificates under inequalities and equations · PDF code p. 261 · EPUB c41.xhtml · [C32.sosIdealZero](C32.lean#L4398)

```lean
theorem sosIdealZero (G H : List SosPoly) (J : SosEq)
    (x : SosPoint) (p : sosFeasible G H x)
    (m : ∀ t ∈ J, t.1 ∈ H) :
    sosEval (sosIdeal J) x = 0
```


## Theorem 41.4 · Sign of an authorized body.

For every authorized certificate C and every feasible x, the value of its body at x is nonnegative.

Checked inline · 41. Certificates under inequalities and equations · PDF code p. 263 · EPUB c41.xhtml · [C32.sosBodySafe](C32.lean#L4435)

```lean
theorem sosBodySafe (G H : List SosPoly) (C : SosCert)
    (h : sosAllows G H C) (x : SosPoint) (p : sosFeasible G H x) :
    0 ≤ sosEval (sosBody C) x
```


## Exercise 42.1 · The shifted objective.

For every polynomial file p, rational number c and point x, show that the gap file evaluates to the value of p minus c.

Checked inline · 42. Lower bounds, attainment and infeasibility · PDF code p. 265 · EPUB c42.xhtml · [C32.sosGapEval](C32.lean#L4471)

```lean
theorem sosGapEval (p : SosPoly) (c : Rat) (x : SosPoint) :
    sosEval (sosGap p c) x = sosEval p x - c
```


## Theorem 42.2 · Verified lower bound.

If verification succeeds for G,H,p,c,C,K, then at every feasible point x the value of p is at least c.

Checked inline · 42. Lower bounds, attainment and infeasibility · PDF code p. 266 · EPUB c42.xhtml · [C32.sosLower](C32.lean#L4487)

```lean
theorem sosLower (G H : List SosPoly) (p : SosPoly) (c : Rat)
    (C : SosCert) (K : List SosKey) (v : sosVerify G H p c C K)
    (x : SosPoint) (f : sosFeasible G H x) :
    c ≤ sosEval p x
```

- Checked inside [C32.sosLower / e](C32.lean#L4491) · `:= sosMatchEval K _ _ v.2 x`
- Checked inside [C32.sosLower / b](C32.lean#L4493) · `:= sosBodySafe G H C v.1 x f`

## Theorem 42.3 · Exact attainment.

Suppose verification succeeds and y is feasible with value c. Then y is a minimum point, and a point x is a minimum point exactly when it is feasible with value c.

Checked inline · 42. Lower bounds, attainment and infeasibility · PDF code p. 268 · EPUB c42.xhtml · [C32.sosAttain](C32.lean#L4516)

```lean
theorem sosAttain (G H : List SosPoly) (p : SosPoly) (c : Rat)
    (C : SosCert) (K : List SosKey) (v : sosVerify G H p c C K)
    (y : SosPoint) (fy : sosFeasible G H y) (ey : sosEval p y = c) :
    sosMinimum G H p y ∧
    ∀ x, sosMinimum G H p x ↔
      sosFeasible G H x ∧ sosEval p x = c
```

- Checked inside [C32.sosAttain / a](C32.lean#L4522) · `(z : SosPoint) (f : sosFeasible G H z) (e : sosEval p z = c) : sosMinimum G H p z`
- Checked inside [C32.sosAttain / u](C32.lean#L4533) · `:= m.2 y fy`
- Checked inside [C32.sosAttain / l](C32.lean#L4534) · `:= sosLower G H p c C K v x m.1`

## Exercise 42.4 · Refuting feasibility.

Suppose verification succeeds with the empty objective file and lower bound one. Prove there exists no feasible point.

Checked inline · 42. Lower bounds, attainment and infeasibility · PDF code p. 269 · EPUB c42.xhtml · [C32.sosImpossible](C32.lean#L4549)

```lean
theorem sosImpossible (G H : List SosPoly) (C : SosCert)
    (K : List SosKey) (v : sosVerify G H [] 1 C K) :
    ¬ ∃ x, sosFeasible G H x
```

- Checked inside [C32.sosImpossible / e](C32.lean#L4553) · `:= sosLower G H [] 1 C K v x h`

## Exercise 43.1 · Audit the encoding.

Prove that a point z is feasible for these lists precisely when x = z(0) lies between zero and one inclusive. Also show that the objective file has value x(1−x) at every z.

Checked inline · 43. An interval certificate from start to finish · PDF code p. 272 · EPUB c43.xhtml · [C32.sosLineModel](C32.lean#L4581)

```lean
theorem sosLineModel (z : SosPoint) :
    (sosFeasible sosLine [] z ↔ 0 ≤ z 0 ∧ z 0 ≤ 1) ∧
    sosEval sosCost z = z 0 * (1-z 0)
```


## Lemma 43.2 · Verification on four addresses.

The certificate with these two residual blocks verifies the objective file with lower bound zero, generator list G, no equality generators and the displayed four-address ledger.

Checked inline · 43. An interval certificate from start to finish · PDF code p. 274 · EPUB c43.xhtml · [C32.sosSharesCheck](C32.lean#L4608)

```lean
theorem sosSharesCheck :
    sosVerify sosLine [] sosCost 0 sosShares sosLedger
```


## Theorem 43.3 · Sign and its equality cases.

At any feasible z the value of the cost file is nonnegative. It is zero if and only if coordinate zero is either zero or one.

Checked inline · 43. An interval certificate from start to finish · PDF code p. 275 · EPUB c43.xhtml · [C32.sosPure](C32.lean#L4623)

```lean
theorem sosPure (z : SosPoint) (f : sosFeasible sosLine [] z) :
    0 ≤ sosEval sosCost z ∧
    (sosEval sosCost z = 0 ↔ z 0 = 0 ∨ z 0 = 1)
```


## Exercise 43.4 · All optimal designs.

For any rational assignment z prove that z is a minimum point for this problem exactly when its first coordinate is zero or one.

Checked inline · 43. An interval certificate from start to finish · PDF code p. 276 · EPUB c43.xhtml · [C32.sosDesign](C32.lean#L4638)

```lean
theorem sosDesign (z : SosPoint) :
    sosMinimum sosLine [] sosCost z ↔ z 0 = 0 ∨ z 0 = 1
```

- Checked inside [C32.sosDesign / f](C32.lean#L4641) · `:= (sosLineModel y).1.mpr (by dsimp [y] grind)`
- Checked inside [C32.sosDesign / e](C32.lean#L4644) · `:= (sosPure y f).2.mpr (Or.inl rfl)`
- Checked inside [C32.sosDesign / t](C32.lean#L4645) · `:= sosAttain _ _ _ _ _ _ sosSharesCheck y f e`
- Checked inside [C32.sosDesign / p](C32.lean#L4651) · `:= (sosLineModel z).1.mpr (by grind)`

## Lemma 44.1 · A scaled gap identity.

If N(a,b) = t² then for every x,y one has 2t(t−L(x,y)) = (tx−a)² + (ty−b)² + t²(1−N(x,y)).

Checked inline · 44. A circle constraint and a rational normal · PDF code p. 279 · EPUB c44.xhtml · [C32.sosRadial](C32.lean#L4678)

```lean
theorem sosRadial (a b t x y : Rat) (h : sosRad a b = t*t) :
    2*t*(t-sosScore a b x y) =
      (t*x-a)*(t*x-a) + (t*y-b)*(t*y-b) +
      t*t*(1-sosRad x y)
```


## Exercise 44.2 · Normalize a direction.

For nonzero t satisfying N(a,b) = t², prove N(a/t,b/t) = 1 and L(a/t,b/t) = t.

Checked inline · 44. A circle constraint and a rational normal · PDF code p. 280 · EPUB c44.xhtml · [C32.sosNormal](C32.lean#L4696)

```lean
theorem sosNormal (a b t : Rat) (p : t ≠ 0)
    (h : sosRad a b = t*t) :
    sosRad (a/t) (b/t) = 1 ∧ sosScore a b (a/t) (b/t) = t
```

- Checked inside [C32.sosNormal / u](C32.lean#L4699) · `: a/t*t = a`
- Checked inside [C32.sosNormal / v](C32.lean#L4700) · `: b/t*t = b`
- Checked inside [C32.sosNormal / q](C32.lean#L4701) · `: t*t ≠ 0`
- Checked inside [C32.sosNormal / e](C32.lean#L4705) · `: (sosRad (a/t) (b/t)-1)*(t*t) = 0`
- Checked inside [C32.sosNormal / z](C32.lean#L4708) · `:= (Rat.mul_eq_zero.mp e).resolve_right q`
- Checked inside [C32.sosNormal / e](C32.lean#L4710) · `: (sosScore a b (a/t) (b/t)-t)*t = 0`
- Checked inside [C32.sosNormal / z](C32.lean#L4713) · `:= (Rat.mul_eq_zero.mp e).resolve_right p`

## Theorem 44.3 · The circle certificate.

Suppose t is positive, N(a,b) = t² and N(x,y) = 1. Then L(x,y) ≤ t, with equality if and only if tx = a and ty = b.

Checked inline · 44. A circle constraint and a rational normal · PDF code p. 282 · EPUB c44.xhtml · [C32.sosCircle](C32.lean#L4726)

```lean
theorem sosCircle (a b t x y : Rat) (p : 0 < t)
    (h : sosRad a b = t*t) (f : sosRad x y = 1) :
    sosScore a b x y ≤ t ∧
    (sosScore a b x y = t ↔ t*x = a ∧ t*y = b)
```

- Checked inside [C32.sosCircle / e](C32.lean#L4730) · `:= sosRadial a b t x y h`
- Checked inside [C32.sosCircle / u](C32.lean#L4732) · `:= sosSquare (t*x-a)`
- Checked inside [C32.sosCircle / v](C32.lean#L4733) · `:= sosSquare (t*y-b)`
- Checked inside [C32.sosCircle / r](C32.lean#L4734) · `: 0 < 2*t`
- Checked inside [C32.sosCircle / s](C32.lean#L4735) · `: 0 ≤ 2*t*(t-sosScore a b x y)`
- Checked inside [C32.sosCircle / k](C32.lean#L4736) · `:= sosCancel _ _ (Rat.le_of_lt r) s (by grind)`
- Checked inside [C32.sosCircle / i](C32.lean#L4742) · `:= u.2.mp (by grind)`
- Checked inside [C32.sosCircle / j](C32.lean#L4743) · `:= v.2.mp (by grind)`
- Checked inside [C32.sosCircle / z](C32.lean#L4747) · `: 2*t*(t-sosScore a b x y) = 0`
- Checked inside [C32.sosCircle / l](C32.lean#L4748) · `:= (Rat.mul_eq_zero.mp z).resolve_left (Rat.ne_of_gt r)`

## Exercise 44.4 · Identify the maximizer.

For positive t with N(a,b) = t² prove that x,y is feasible and has score at least the score of every feasible pair if and only if x = a/t and y = b/t.

Checked inline · 44. A circle constraint and a rational normal · PDF code p. 284 · EPUB c44.xhtml · [C32.sosDirection](C32.lean#L4759)

```lean
theorem sosDirection (a b t x y : Rat) (p : 0 < t)
    (h : sosRad a b = t*t) :
    (sosRad x y = 1 ∧ ∀ u v, sosRad u v = 1 →
      sosScore a b u v ≤ sosScore a b x y) ↔
      x = a/t ∧ y = b/t
```

- Checked inside [C32.sosDirection / n](C32.lean#L4764) · `:= Rat.ne_of_gt p`
- Checked inside [C32.sosDirection / d](C32.lean#L4765) · `:= sosNormal a b t n h`
- Checked inside [C32.sosDirection / c](C32.lean#L4768) · `:= sosCircle a b t x y p h f`
- Checked inside [C32.sosDirection / l](C32.lean#L4769) · `:= m _ _ d.1`
- Checked inside [C32.sosDirection / e](C32.lean#L4771) · `:= c.2.mp (by grind)`

## Exercise 45.1 · A two-control representation.

Prove that the displayed panel with leaves a, a+c, a+b, a+b+c+d has value a + bx + cy + dxy for all rational inputs, even outside the box.

Checked inline · 45. Products of generators on a box · PDF code p. 287 · EPUB c45.xhtml · [C32.sosPanelEval](C32.lean#L4816)

```lean
theorem sosPanelEval (a b c d : Rat) (z : SosPoint) :
    sosTree (sosPanel a b c d) z =
      a+b*z 0+c*z 1+d*z 0*z 1
```


## Theorem 45.2 · A product certificate.

At every assignment z the gap tree of T at threshold c evaluates to the cost of T minus c. If z lies in the box and c is at most the price of T, this gap evaluation is nonnegative.

Checked inline · 45. Products of generators on a box · PDF code p. 289 · EPUB c45.xhtml · [C32.sosSlackProof](C32.lean#L4851)

```lean
theorem sosSlackProof (T : SosTree) (c : Rat) (z : SosPoint) :
    sosSlack c T z = sosTree T z - c ∧
    (sosBox z → c ≤ sosPrice T → 0 ≤ sosSlack c T z)
```

- Checked inside [C32.sosSlackProof / a](C32.lean#L4859) · `:= il (sosTail z)`
- Checked inside [C32.sosSlackProof / b](C32.lean#L4860) · `:= ir (sosTail z)`
- Checked inside [C32.sosSlackProof / g](C32.lean#L4866) · `: sosBox (sosTail z)`
- Checked inside [C32.sosSlackProof / q](C32.lean#L4867) · `:= f 0`
- Checked inside [C32.sosSlackProof / p](C32.lean#L4869) · `: c ≤ sosPrice l ∧ c ≤ sosPrice r`

## Exercise 45.3 · Construct a corner.

For every finite blend tree T prove that there exists a corner z in the box whose cost equals the price of T.

Checked inline · 45. Products of generators on a box · PDF code p. 291 · EPUB c45.xhtml · [C32.sosCheapest](C32.lean#L4894)

```lean
theorem sosCheapest (T : SosTree) :
    ∃ z, sosCorner z ∧ sosBox z ∧ sosTree T z = sosPrice T
```


## Theorem 45.4 · Exact threshold test.

For any tree T and rational c the inequality c ≤ cost holds on the whole box if and only if c is at most the price of T.

Checked inline · 45. Products of generators on a box · PDF code p. 293 · EPUB c45.xhtml · [C32.sosThreshold](C32.lean#L4934)

```lean
theorem sosThreshold (T : SosTree) (c : Rat) :
    (∀ z, sosBox z → c ≤ sosTree T z) ↔ c ≤ sosPrice T
```

- Checked inside [C32.sosThreshold / k](C32.lean#L4942) · `:= sosSlackProof T c z`
- Checked inside [C32.sosThreshold / b](C32.lean#L4943) · `:= k.2 f p`

## Lemma 46.1 · Partition of an observable.

For any index and observable, adding the false gate and the true gate gives the original observable.

Checked inline · 46. Polynomials as observables on a cube · PDF code p. 296 · EPUB c46.xhtml · [C32.moPartition](C32.lean#L4974)

```lean
theorem moPartition {I : Type} (i : I) (f : MoFn I) :
    (fun x => moGate i false f x + moGate i true f x) = f
```


## Lemma 46.2 · Squaring a gate.

The pointwise square of a gated function equals the gated square. In particular the square of a literal equals that literal.

Checked inline · 46. Polynomials as observables on a cube · PDF code p. 296 · EPUB c46.xhtml · [C32.moGateSq](C32.lean#L4986)

```lean
theorem moGateSq {I : Type} (i : I) (b : Bool) (f : MoFn I) :
    (fun x => moGate i b f x * moGate i b f x) =
      moGate i b (fun x => f x * f x) ∧
    (fun x => moLit i b x * moLit i b x) = moLit i b
```


## Exercise 46.3 · One literal.

Give a level-one construction for the literal at any index and either setting.

Checked inline · 46. Polynomials as observables on a cube · PDF code p. 298 · EPUB c46.xhtml · [C32.moLiteral](C32.lean#L5018)

```lean
theorem moLiteral {I : Type} (i : I) (b : Bool) :
    MoLow 1 (moLit i b)
```


## Exercise 46.4 · A conflicting pair.

Apply the false gate at i to the true literal at the very same index. Prove that this apparently quadratic expression admits a construction at level zero.

Checked inline · 46. Polynomials as observables on a cube · PDF code p. 298 · EPUB c46.xhtml · [C32.moConflict](C32.lean#L5029)

```lean
theorem moConflict {I : Type} (i : I) :
    MoLow 0 (moGate i false (moLit i true))
```

- Checked inside [C32.moConflict / h](C32.lean#L5031) · `: moGate i false (moLit i true) = fun _ => 0`

## Lemma 47.1 · One level of padding.

Every construction at level d also gives a construction at level d+1.

Checked inline · 47. A calculus of degree bounds · PDF code p. 300 · EPUB c47.xhtml · [C32.moRaise](C32.lean#L5049)

```lean
theorem moRaise {I : Type} {d : Nat} {f : MoFn I}
    (h : MoLow d f) : MoLow (d+1) f
```


## Theorem 47.2 · Product budget.

The pointwise product of observables with levels d and e admits a construction at level d+e.

Checked inline · 47. A calculus of degree bounds · PDF code p. 301 · EPUB c47.xhtml · [C32.moProduct](C32.lean#L5064)

```lean
theorem moProduct {I : Type} {d e : Nat} {f g : MoFn I}
    (h : MoLow d f) (k : MoLow e g) :
    MoLow (d+e) (fun x => f x * g x)
```

- Checked inside [C32.moProduct / a](C32.lean#L5080) · `: (fun x => moGate i b f x * g x) = moGate i b (fun x => f x * g x)`

## Exercise 47.3 · A sign and its square.

Prove that the spin at i has level one and that its square is the constant one on all worlds.

Checked inline · 47. A calculus of degree bounds · PDF code p. 303 · EPUB c47.xhtml · [C32.moSign](C32.lean#L5103)

```lean
theorem moSign {I : Type} (i : I) :
    MoLow 1 (moSpin i) ∧
    (fun x => moSpin i x * moSpin i x) = (fun _ => 1)
```


## Exercise 47.4 · An edge in sign coordinates.

For indices i,j and any world x show that twice the disagreement indicator plus the product of the two spins equals one. Allow i and j to coincide.

Checked inline · 47. A calculus of degree bounds · PDF code p. 303 · EPUB c47.xhtml · [C32.moEdge](C32.lean#L5117)

```lean
theorem moEdge {I : Type} (i j : I) (x : MoWorld I) :
    (if x i = x j then (0 : Int) else 2) +
      moSpin i x * moSpin j x = 1
```


## Lemma 48.1 · Constants record the scale.

For any integer k the reading of the constant k equals k times the mass.

Checked inline · 48. What is a pseudoexpectation allowed to see? · PDF code p. 306 · EPUB c48.xhtml · [C32.moConst](C32.lean#L5151)

```lean
theorem moConst {I : Type} (L : MoLin I) (k : Int) :
    L.ev (fun _ => k) = k * moMass L
```


## Proposition 48.2 · Mass and nesting.

Every functional positive at level d+1 has nonnegative mass and is positive at level d.

Checked inline · 48. What is a pseudoexpectation allowed to see? · PDF code p. 306 · EPUB c48.xhtml · [C32.moNested](C32.lean#L5162)

```lean
theorem moNested {I : Type} (L : MoLin I) (d : Nat)
    (h : MoPos L (d+1)) : 0 ≤ moMass L ∧ MoPos L d
```


## Exercise 48.3 · Point mass.

Show that evaluation at any world has mass one, and that it passes positivity at any specified level.

Checked inline · 48. What is a pseudoexpectation allowed to see? · PDF code p. 308 · EPUB c48.xhtml · [C32.moPointPos](C32.lean#L5192)

```lean
theorem moPointPos {I : Type} (x : MoWorld I) (d : Nat) :
    moMass (moPoint x) = 1 ∧ MoPos (moPoint x) d
```

- Checked inside [C32.moPointPos / h](C32.lean#L5197) · `:= Int.sq_nonneg (f x)`

## Exercise 48.4 · Combining readings.

Prove that summing two level-d positive functionals preserves level-d positivity and adds their masses.

Checked inline · 48. What is a pseudoexpectation allowed to see? · PDF code p. 308 · EPUB c48.xhtml · [C32.moSumPos](C32.lean#L5208)

```lean
theorem moSumPos {I : Type} (L K : MoLin I) (d : Nat)
    (h : MoPos L d) (k : MoPos K d) :
    MoPos (moSum L K) d ∧
      moMass (moSum L K) = moMass L + moMass K
```


## Lemma 49.1 · A row against a vector.

The row sum for f against the list ys equals the reading of f times the combined observable of ys.

Checked inline · 49. The moment matrix in a chosen basis · PDF code p. 311 · EPUB c49.xhtml · [C32.moRowId](C32.lean#L5249)

```lean
theorem moRowId {I : Type} (L : MoLin I) (f : MoFn I)
    (ys : MoTerms I) :
    moRow L f ys = L.ev (fun x => f x * moCombine ys x)
```

- Checked inside [C32.moRowId / e](C32.lean#L5258) · `: (fun x => f x * (c*g x)) = (fun x => c * (f x*g x))`

## Lemma 49.2 · The whole matrix.

The double sum with row list xs and column list ys equals the reading of the product of their combined observables.

Checked inline · 49. The moment matrix in a chosen basis · PDF code p. 311 · EPUB c49.xhtml · [C32.moMatrixId](C32.lean#L5271)

```lean
theorem moMatrixId {I : Type} (L : MoLin I) (ys xs : MoTerms I) :
    moMatrix L ys xs =
      L.ev (fun x => moCombine xs x * moCombine ys x)
```


## Exercise 49.3 · Combine the degree evidence.

When every term has an observable of level d, prove that its combined observable has level d as well.

Checked inline · 49. The moment matrix in a chosen basis · PDF code p. 312 · EPUB c49.xhtml · [C32.moCombinedLow](C32.lean#L5291)

```lean
theorem moCombinedLow {I : Type} (xs : MoTerms I) (d : Nat)
    (h : ∀ y ∈ xs, MoLow d y.2) : MoLow d (moCombine xs)
```


## Exercise 49.4 · A full family of PSD tests.

Prove that level-d positivity is equivalent to nonnegativity of the matrix quadratic sum on every list of weighted level-d observables, using the same list on both sides.

Checked inline · 49. The moment matrix in a chosen basis · PDF code p. 313 · EPUB c49.xhtml · [C32.moAllMatrices](C32.lean#L5308)

```lean
theorem moAllMatrices {I : Type} (L : MoLin I) (d : Nat) :
    MoPos L d ↔ ∀ xs : MoTerms I,
      (∀ y ∈ xs, MoLow d y.2) → 0 ≤ moMatrix L xs xs
```

- Checked inside [C32.moAllMatrices / e](C32.lean#L5316) · `:= h [(1,f)] (by simpa using hf)`

## Lemma 50.1 · Add the branches.

On every observable the two branch readings add to the original reading.

Checked inline · 50. Conditioning without dividing · PDF code p. 316 · EPUB c50.xhtml · [C32.moSplit](C32.lean#L5351)

```lean
theorem moSplit {I : Type} (L : MoLin I) (i : I) (f : MoFn I) :
    (moBranch L i false).ev f + (moBranch L i true).ev f =
      L.ev f
```


## Theorem 50.2 · Spending one level.

A functional positive at level d+1 gives two branches each positive at level d.

Checked inline · 50. Conditioning without dividing · PDF code p. 316 · EPUB c50.xhtml · [C32.moBranchPos](C32.lean#L5364)

```lean
theorem moBranchPos {I : Type} (L : MoLin I) (i : I)
    (b : Bool) (d : Nat) (h : MoPos L (d+1)) :
    MoPos (moBranch L i b) d
```

- Checked inside [C32.moBranchPos / e](C32.lean#L5368) · `:= h _ (.gate i b hf)`

## Exercise 50.3 · A repeated question.

Under the branch at i with setting b, show that applying the same gate again leaves the reading unchanged, and the gate for the other setting gives zero.

Checked inline · 50. Conditioning without dividing · PDF code p. 317 · EPUB c50.xhtml · [C32.moAgain](C32.lean#L5382)

```lean
theorem moAgain {I : Type} (L : MoLin I) (i : I)
    (b : Bool) (f : MoFn I) :
    let K := moBranch L i b
    K.ev (moGate i b f) = K.ev f ∧
    K.ev (moGate i (!b) f) = 0
```

- Checked inside [C32.moAgain / u](C32.lean#L5387) · `: moGate i b (moGate i b f) = moGate i b f`
- Checked inside [C32.moAgain / v](C32.lean#L5390) · `: moGate i b (moGate i (!b) f) = fun _ => 0`

## Exercise 50.4 · Branch masses.

If the parent passes level d+1, prove that each branch mass is nonnegative and their sum is the parent mass.

Checked inline · 50. Conditioning without dividing · PDF code p. 318 · EPUB c50.xhtml · [C32.moWeights](C32.lean#L5402)

```lean
theorem moWeights {I : Type} (L : MoLin I) (i : I)
    (d : Nat) (h : MoPos L (d+1)) :
    0 ≤ moMass (moBranch L i false) ∧
    0 ≤ moMass (moBranch L i true) ∧
    moMass (moBranch L i false) +
      moMass (moBranch L i true) = moMass L
```


## Lemma 51.1 · Shrink the list.

If f uses the list with head i and tail is, then either substitution at i gives an observable using the tail.

Checked inline · 51. Forgetting a coordinate · PDF code p. 320 · EPUB c51.xhtml · [C32.moShrink](C32.lean#L5436)

```lean
theorem moShrink {I : Type} [DecidableEq I] (i : I) (b : Bool)
    (is : List I) (f : MoFn I) (h : MoUses (i::is) f) :
    MoUses is (moSub i b f)
```


## Lemma 51.2 · Split with substitution.

The sum of the false branch applied to the false substitution and the true branch applied to the true substitution equals the parent reading of the original observable.

Checked inline · 51. Forgetting a coordinate · PDF code p. 321 · EPUB c51.xhtml · [C32.moCondition](C32.lean#L5453)

```lean
theorem moCondition {I : Type} [DecidableEq I] (L : MoLin I)
    (i : I) (f : MoFn I) :
    (moBranch L i false).ev (moSub i false f) +
    (moBranch L i true).ev (moSub i true f) = L.ev f
```

- Checked inside [C32.moCondition / e](C32.lean#L5461) · `: moSet i (x i) x = x`

## Exercise 51.3 · No coordinates left.

If f uses the empty list, prove that it is the constant function with value at the all-false world.

Checked inline · 51. Forgetting a coordinate · PDF code p. 322 · EPUB c51.xhtml · [C32.moEmpty](C32.lean#L5476)

```lean
theorem moEmpty {I : Type} (f : MoFn I) (h : MoUses [] f) :
    f = (fun _ => f (fun _ => false))
```


## Exercise 51.4 · Reading a leaf.

Under any functional and the empty support condition, evaluate the reading as the value at the all-false world times the mass.

Checked inline · 51. Forgetting a coordinate · PDF code p. 322 · EPUB c51.xhtml · [C32.moLeaf](C32.lean#L5488)

```lean
theorem moLeaf {I : Type} (L : MoLin I) (f : MoFn I)
    (h : MoUses [] f) :
    L.ev f = f (fun _ => false) * moMass L
```


## Proposition 52.1 · The leaf inequality.

For an empty support list, a functional positive at level zero and an upper bound B holding at every world, the reading is at most B times the mass.

Checked inline · 52. Exactness at the size of the support · PDF code p. 324 · EPUB c52.xhtml · [C32.moLeafUpper](C32.lean#L5507)

```lean
theorem moLeafUpper {I : Type} (L : MoLin I) (f : MoFn I)
    (u : MoUses [] f) (B : Int) (h : MoPos L 0)
    (g : ∀ x, f x ≤ B) : L.ev f ≤ B * moMass L
```

- Checked inside [C32.moLeafUpper / p](C32.lean#L5510) · `: 0 ≤ moMass L`

## Theorem 52.2 · Exact upper comparison.

Take any list of indices with decidable equality and an observable using that list. If L is positive at level equal to the list length and f is at most B everywhere, then L applied to f is at most B times the mass of L.

Checked inline · 52. Exactness at the size of the support · PDF code p. 325 · EPUB c52.xhtml · [C32.moExact](C32.lean#L5521)

```lean
theorem moExact {I : Type} [DecidableEq I] (is : List I)
    (L : MoLin I) (f : MoFn I) (B : Int) (u : MoUses is f)
    (h : MoPos L is.length) (g : ∀ x, f x ≤ B) :
    L.ev f ≤ B * moMass L
```

- Checked inside [C32.moExact / step](C32.lean#L5528) · `(b : Bool)`
- Checked inside [C32.moExact / e](C32.lean#L5531) · `:= Int.add_le_add (step false) (step true)`

## Exercise 52.3 · A converse.

At any fixed level d, suppose every positive-at-d functional of mass one reads f at most B. Prove f is at most B at every world.

Checked inline · 52. Exactness at the size of the support · PDF code p. 326 · EPUB c52.xhtml · [C32.moConverse](C32.lean#L5546)

```lean
theorem moConverse {I : Type} (f : MoFn I) (B : Int) (d : Nat)
    (h : ∀ L : MoLin I, MoPos L d → moMass L = 1 → L.ev f ≤ B) :
    ∀ x, f x ≤ B
```


## Exercise 52.4 · A high ambient dimension.

Fix an index i in any type with decidable equality. Suppose the two integer payoffs a and b are at most B. Prove that a level-one positive functional reads the payoff choosing a on true and b on false at most B times mass.

Checked inline · 52. Exactness at the size of the support · PDF code p. 327 · EPUB c52.xhtml · [C32.moOneBit](C32.lean#L5559)

```lean
theorem moOneBit {I : Type} [DecidableEq I] (L : MoLin I)
    (i : I) (a b B : Int) (ha : a ≤ B) (hb : b ≤ B)
    (h : MoPos L 1) :
    L.ev (fun x => if x i then a else b) ≤ B * moMass L
```


## Lemma 53.1 · Both candidates are covered.

The payoff at the result of the comparison dominates the payoffs at both its inputs.

Checked inline · 53. A constructive witness for the upper bound · PDF code p. 329 · EPUB c53.xhtml · [C32.moBetterBoth](C32.lean#L5595)

```lean
theorem moBetterBoth {I : Type} (f : MoFn I) (x y : MoWorld I) :
    f x ≤ f (moBetter f x y) ∧ f y ≤ f (moBetter f x y)
```


## Theorem 53.2 · A maximizing assignment.

For any valid support list the chosen world attains a value at least that of each given world.

Checked inline · 53. A constructive witness for the upper bound · PDF code p. 330 · EPUB c53.xhtml · [C32.moPickBest](C32.lean#L5607)

```lean
theorem moPickBest {I : Type} [DecidableEq I] (is : List I)
    (f : MoFn I) (h : MoUses is f) (x : MoWorld I) :
    f x ≤ f (moPick is f)
```

- Checked inside [C32.moPickBest / u](C32.lean#L5614) · `:= ih (moSub i (x i) f) (moShrink i (x i) is f h)`
- Checked inside [C32.moPickBest / r](C32.lean#L5615) · `: moSet i (x i) x = x`

## Exercise 53.3 · Attainment and domination together.

Given a valid support list for f, let y be the chosen world. Show that point evaluation at y passes the list-length level with unit mass, and every functional positive at that level reads f at most f(y) times its own mass.

Checked inline · 53. A constructive witness for the upper bound · PDF code p. 332 · EPUB c53.xhtml · [C32.moOptimal](C32.lean#L5636)

```lean
theorem moOptimal {I : Type} [DecidableEq I] (is : List I)
    (f : MoFn I) (h : MoUses is f) :
    let y := moPick is f
    (moMass (moPoint y) = 1 ∧ MoPos (moPoint y) is.length) ∧
    ∀ L : MoLin I, MoPos L is.length →
      L.ev f ≤ f y * moMass L
```


## Exercise 53.4 · An incomplete support.

Give a one-bit example on which an empty support list returns zero while value one is attainable.

Checked inline · 53. A constructive witness for the upper bound · PDF code p. 332 · EPUB c53.xhtml · [C32.moIncomplete](C32.lean#L5653)

```lean
theorem moIncomplete :
    let f : MoFn Unit := moLit () true
    f (moPick [] f) = 0 ∧ f (fun _ => true) = 1 ∧
    ¬MoUses [] f
```

- Checked inside [C32.moIncomplete / e](C32.lean#L5659) · `:= h (fun _ => false) (fun _ => true) (by simp)`

## Theorem 54.1 · Evaluation of a certificate.

If f has a certificate at level d then every level-d positive functional reads f as a nonnegative integer.

Checked inline · 54. A second proof language for the cube · PDF code p. 334 · EPUB c54.xhtml · [C32.moSound](C32.lean#L5685)

```lean
theorem moSound {I : Type} (d : Nat) (L : MoLin I)
    (h : MoPos L d) (f : MoFn I) (s : MoSOS d f) :
    0 ≤ L.ev f
```


## Lemma 54.2 · A gated certificate.

Applying a gate to a certified observable produces a certificate at the next level.

Checked inline · 54. A second proof language for the cube · PDF code p. 335 · EPUB c54.xhtml · [C32.moGateCert](C32.lean#L5704)

```lean
theorem moGateCert {I : Type} (i : I) (b : Bool)
    (d : Nat) (f : MoFn I) (s : MoSOS d f) :
    MoSOS (d+1) (moGate i b f)
```

- Checked inside [C32.moGateCert / eq](C32.lean#L5712) · `: moGate i b (fun x => f x + g x) = fun x => moGate i b f x + moGate i b g x`
- Checked inside [C32.moGateCert / eq](C32.lean#L5719) · `: moGate i b (fun x => k * f x) = fun x => k * moGate i b f x`

## Exercise 54.3 · A constant slack.

Prove that any nonnegative integer constant admits a certificate at every level.

Checked inline · 54. A second proof language for the cube · PDF code p. 337 · EPUB c54.xhtml · [C32.moPositiveConst](C32.lean#L5736)

```lean
theorem moPositiveConst {I : Type} (k : Int) (hk : 0 ≤ k)
    (d : Nat) : MoSOS (I := I) d (fun _ => k)
```

- Checked inside [C32.moPositiveConst / e](C32.lean#L5738) · `: MoSOS (I`

## Exercise 54.4 · A negative evaluation rules out every level.

If f has a negative value at a given assignment x, show that no level-d certificate can exist, for arbitrary d.

Checked inline · 54. A second proof language for the cube · PDF code p. 337 · EPUB c54.xhtml · [C32.moNegative](C32.lean#L5749)

```lean
theorem moNegative {I : Type} (d : Nat) (f : MoFn I)
    (x : MoWorld I) (h : f x < 0) : ¬MoSOS d f
```

- Checked inside [C32.moNegative / e](C32.lean#L5752) · `:= moSound d (moPoint x) (moPointPos x d).2 f s`

## Lemma 55.1 · Joining two children.

Gate each substituted observable by its matching setting. The sum of these two observables equals the original function.

Checked inline · 55. A local completeness theorem · PDF code p. 339 · EPUB c55.xhtml · [C32.moJoin](C32.lean#L5771)

```lean
theorem moJoin {I : Type} [DecidableEq I] (i : I) (f : MoFn I) :
    (fun x => moGate i false (moSub i false f) x +
      moGate i true (moSub i true f) x) = f
```


## Theorem 55.2 · Completeness on a support.

For indices with decidable equality, every everywhere nonnegative integer observable using a list of length n admits a weighted sum-of-squares certificate at level n.

Checked inline · 55. A local completeness theorem · PDF code p. 340 · EPUB c55.xhtml · [C32.moComplete](C32.lean#L5784)

```lean
theorem moComplete {I : Type} [DecidableEq I] (is : List I)
    (f : MoFn I) (h : MoUses is f) (p : ∀ x, 0 ≤ f x) :
    MoSOS is.length f
```

- Checked inside [C32.moComplete / c](C32.lean#L5792) · `(b : Bool)`
- Checked inside [C32.moComplete / u](C32.lean#L5794) · `:= moGateCert i false _ _ (c false)`
- Checked inside [C32.moComplete / v](C32.lean#L5795) · `:= moGateCert i true _ _ (c true)`
- Checked inside [C32.moComplete / e](C32.lean#L5796) · `:= MoSOS.add u v`

## Exercise 55.3 · Upper slack.

Under a valid support hypothesis, prove that the upper slack has a certificate at the support length if and only if the objective is at most B at every world.

Checked inline · 55. A local completeness theorem · PDF code p. 341 · EPUB c55.xhtml · [C32.moSlackIff](C32.lean#L5816)

```lean
theorem moSlackIff {I : Type} [DecidableEq I] (is : List I)
    (f : MoFn I) (h : MoUses is f) (B : Int) :
    MoSOS is.length (moSlack B f) ↔ ∀ x, f x ≤ B
```

- Checked inside [C32.moSlackIff / e](C32.lean#L5821) · `: 0 ≤ moSlack B f x`
- Checked inside [C32.moSlackIff / e](C32.lean#L5831) · `:= p x`

## Exercise 55.4 · Zero residual.

Given a valid support list for f, take the value at the world returned by the search as B. Prove existence of the upper slack certificate at the support length and show that its value at the returned world is zero.

Checked inline · 55. A local completeness theorem · PDF code p. 342 · EPUB c55.xhtml · [C32.moTight](C32.lean#L5842)

```lean
theorem moTight {I : Type} [DecidableEq I] (is : List I)
    (f : MoFn I) (h : MoUses is f) :
    let y := moPick is f
    MoSOS is.length (moSlack (f y) f) ∧ moSlack (f y) f y = 0
```


## Lemma 56.1 · Raising a certificate.

A certificate at level d can be used at any level e with d at most e.

Checked inline · 56. Sparse objectives and local budgets · PDF code p. 344 · EPUB c56.xhtml · [C32.moPad](C32.lean#L5862)

```lean
theorem moPad {I : Type} (d e : Nat) (f : MoFn I)
    (s : MoSOS d f) (h : d ≤ e) : MoSOS e f
```

- Checked inside [C32.moPad / one](C32.lean#L5864) · `(k : Nat) (g : MoFn I) (c : MoSOS k g) : MoSOS (k+1) g`

## Proposition 56.2 · Add two upper certificates.

Suppose f and g have certified upper slacks for bounds B and C at a common level. Then the sum of the objectives has a certified upper slack for bound B+C at the same level.

Checked inline · 56. Sparse objectives and local budgets · PDF code p. 345 · EPUB c56.xhtml · [C32.moAddUpper](C32.lean#L5881)

```lean
theorem moAddUpper {I : Type} (d : Nat) (f g : MoFn I)
    (B C : Int) (s : MoSOS d (moSlack B f))
    (t : MoSOS d (moSlack C g)) :
    MoSOS d (moSlack (B+C) (fun x => f x + g x))
```

- Checked inside [C32.moAddUpper / e](C32.lean#L5885) · `: moSlack (B+C) (fun x => f x + g x) = fun x => moSlack B f x + moSlack C g x`

## Exercise 56.3 · Read the slack.

Show that level-d positivity and a level-d upper certificate imply that the reading of the objective is at most B times the mass.

Checked inline · 56. Sparse objectives and local budgets · PDF code p. 346 · EPUB c56.xhtml · [C32.moUpper](C32.lean#L5903)

```lean
theorem moUpper {I : Type} (d : Nat) (L : MoLin I)
    (f : MoFn I) (B : Int) (h : MoPos L d)
    (s : MoSOS d (moSlack B f)) :
    L.ev f ≤ B * moMass L
```

- Checked inside [C32.moUpper / e](C32.lean#L5907) · `:= moSound d L h _ s`

## Exercise 56.4 · Simultaneous saturation.

Suppose the two individual payoffs at a given world are at most their respective bounds. Prove that the total value equals the total bound precisely when both individual equalities hold.

Checked inline · 56. Sparse objectives and local budgets · PDF code p. 346 · EPUB c56.xhtml · [C32.moSaturate](C32.lean#L5919)

```lean
theorem moSaturate {I : Type} (f g : MoFn I) (x : MoWorld I)
    (B C : Int) (a : f x ≤ B) (b : g x ≤ C) :
    f x + g x = B+C ↔ f x = B ∧ g x = C
```


## Theorem 57.1 · One level for the entire list.

If every listed cluster passes the three checks at budget d, the sum of the cluster caps is a level-d certified upper bound for the sum of the rewards.

Checked inline · 57. Many clusters and a shared bit · PDF code p. 348 · EPUB c57.xhtml · [C32.moSparse](C32.lean#L5954)

```lean
theorem moSparse {I : Type} [DecidableEq I]
    (rs : List (MoBlock I)) (d : Nat)
    (h : ∀ r ∈ rs, MoCheck d r) :
    MoSOS d (moSlack (moCap rs) (moReward rs))
```

- Checked inside [C32.moSparse / s](C32.lean#L5964) · `:= (moSlackIff r.scope r.reward u r.cap).mpr v`
- Checked inside [C32.moSparse / t](C32.lean#L5965) · `:= ih fun a ha => h a (.inr ha)`

## Lemma 57.2 · A common witness.

If one world attains every listed cap, its global reward is the sum of those caps.

Checked inline · 57. Many clusters and a shared bit · PDF code p. 349 · EPUB c57.xhtml · [C32.moCommon](C32.lean#L5975)

```lean
theorem moCommon {I : Type} (rs : List (MoBlock I))
    (x : MoWorld I) (h : ∀ r ∈ rs, r.reward x = r.cap) :
    moReward rs x = moCap rs
```


## Exercise 57.3 · Each wish can be granted.

For either target b, check the block at level one and exhibit a world attaining its cap.

Checked inline · 57. Many clusters and a shared bit · PDF code p. 350 · EPUB c57.xhtml · [C32.moGrant](C32.lean#L6000)

```lean
theorem moGrant (b : Bool) :
    MoCheck 1 (moWish b) ∧
    (moWish b).reward (fun _ => b) = (moWish b).cap
```


## Exercise 57.4 · One unit of slack everywhere.

For the list consisting of the false wish and the true wish, prove that the cap sum is two but the global reward is one at every world.

Checked inline · 57. Many clusters and a shared bit · PDF code p. 351 · EPUB c57.xhtml · [C32.moCannot](C32.lean#L6018)

```lean
theorem moCannot :
    let rs := [moWish false,moWish true]
    moCap rs = 2 ∧ ∀ x, moReward rs x = 1
```


## Lemma 58.1 · Two patterns on an edge.

The disagreement observable for any pair of indices has a level-two construction.

Checked inline · 58. A triangle has two ledgers · PDF code p. 353 · EPUB c58.xhtml · [C32.moDisLow](C32.lean#L6047)

```lean
theorem moDisLow {I : Type} (i j : I) : MoLow 2 (moDis i j)
```

- Checked inside [C32.moDisLow / h](C32.lean#L6048) · `: moDis i j = fun x => moLit i false x * moLit j true x + moLit i true x * moLit j false x`

## Proposition 58.2 · The affine certificate.

The imbalance has level one. Its square equals nine minus four times the number of edges cut, as an identity of functions.

Checked inline · 58. A triangle has two ledgers · PDF code p. 354 · EPUB c58.xhtml · [C32.moNine](C32.lean#L6068)

```lean
theorem moNine {I : Type} (i j k : I) :
    MoLow 1 (moImbalance i j k) ∧
    (fun x => moImbalance i j k x * moImbalance i j k x) =
      (fun x => 9 + (-4) * moCut i j k x)
```


## Exercise 58.3 · A level-one bound in cut units.

For any level-one positive functional show that four times its triangle reading is at most nine times its mass.

Checked inline · 58. A triangle has two ledgers · PDF code p. 355 · EPUB c58.xhtml · [C32.moNineBound](C32.lean#L6084)

```lean
theorem moNineBound {I : Type} (L : MoLin I) (i j k : I)
    (h : MoPos L 1) :
    4 * L.ev (moCut i j k) ≤ 9 * moMass L
```

- Checked inside [C32.moNineBound / e](C32.lean#L6087) · `:= h _ (moNine i j k).1`

## Exercise 58.4 · Possible discrete values.

Prove that every triangle cut on a world has value either zero or two.

Checked inline · 58. A triangle has two ledgers · PDF code p. 355 · EPUB c58.xhtml · [C32.moParity](C32.lean#L6098)

```lean
theorem moParity {I : Type} (i j k : I) (x : MoWorld I) :
    moCut i j k x = 0 ∨ moCut i j k x = 2
```


## Proposition 59.1 · A quadratic root.

The slack q is at level two and its square equals two times q pointwise.

Checked inline · 59. Closing the gap with one more level · PDF code p. 357 · EPUB c59.xhtml · [C32.moTwo](C32.lean#L6117)

```lean
theorem moTwo {I : Type} (i j k : I) :
    let q := moSlack 2 (moCut i j k)
    MoLow 2 q ∧ (fun x => q x * q x) = (fun x => 2 * q x)
```

- Checked inside [C32.moTwo / c](C32.lean#L6120) · `: MoLow 2 (moCut i j k)`

## Theorem 59.2 · The strengthened bound.

For every functional positive at level two, its triangle reading is at most twice its mass.

Checked inline · 59. Closing the gap with one more level · PDF code p. 357 · EPUB c59.xhtml · [C32.moTwoBound](C32.lean#L6133)

```lean
theorem moTwoBound {I : Type} (L : MoLin I) (i j k : I)
    (h : MoPos L 2) : L.ev (moCut i j k) ≤ 2*moMass L
```

- Checked inside [C32.moTwoBound / e](C32.lean#L6135) · `:= h _ (moTwo i j k).1`

## Exercise 59.3 · A point witness at every level.

Exhibit one world with triangle value two whose point evaluation has unit mass and is positive at every level.

Checked inline · 59. Closing the gap with one more level · PDF code p. 359 · EPUB c59.xhtml · [C32.moTwoPoint](C32.lean#L6165)

```lean
theorem moTwoPoint :
    ∃ x : MoWorld MoSite, moTri x = 2 ∧ moMass (moPoint x) = 1 ∧
      ∀ d, MoPos (moPoint x) d
```


## Exercise 59.4 · Store a scaled certificate.

In the weighted sum-of-squares predicate, certify twice the upper slack at bound two and level two for any triple.

Checked inline · 59. Closing the gap with one more level · PDF code p. 359 · EPUB c59.xhtml · [C32.moTwoCert](C32.lean#L6178)

```lean
theorem moTwoCert {I : Type} (i j k : I) :
    MoSOS 2 (fun x => 2 * moSlack 2 (moCut i j k) x)
```


## Lemma 60.1 · Level zero is constant.

If the level of a construction is zero, its observable has the same value at every world, over any index type.

Checked inline · 60. What can the first level test? · PDF code p. 361 · EPUB c60.xhtml · [C32.moZero](C32.lean#L6205)

```lean
theorem moZero {I : Type} {d : Nat} {f : MoFn I}
    (h : MoLow d f) (e : d = 0) : ∃ c : Int, ∀ x, f x = c
```


## Exercise 60.2 · The six gated constants.

On the three-site cube, prove that gating the constant k by any single literal yields an affine observable.

Checked inline · 60. What can the first level test? · PDF code p. 362 · EPUB c60.xhtml · [C32.moGateAffine](C32.lean#L6225)

```lean
theorem moGateAffine (i : MoSite) (b : Bool) (k : Int) :
    MoAffine (moGate i b (fun _ => k))
```


## Theorem 60.3 · Affine normal form.

Every observable on the three-site cube constructed at a level at most one is affine.

Checked inline · 60. What can the first level test? · PDF code p. 364 · EPUB c60.xhtml · [C32.moAffineLow](C32.lean#L6257)

```lean
theorem moAffineLow {d : Nat} {f : MoFn MoSite}
    (h : MoLow d f) (e : d ≤ 1) : MoAffine f
```


## Exercise 60.4 · No loss of affine tests.

Prove the converse at level one. Every affine observable on the three-site cube has a construction at that level.

Checked inline · 60. What can the first level test? · PDF code p. 365 · EPUB c60.xhtml · [C32.moLowAffine](C32.lean#L6285)

```lean
theorem moLowAffine (f : MoFn MoSite) (h : MoAffine f) :
    MoLow 1 f
```

- Checked inside [C32.moLowAffine / u](C32.lean#L6289) · `: MoLow 1 moX`
- Checked inside [C32.moLowAffine / v](C32.lean#L6290) · `: MoLow 1 moY`
- Checked inside [C32.moLowAffine / w](C32.lean#L6291) · `: MoLow 1 moZ`

## Exercise 61.1 · Read the signed table.

Compute its mass and its reading of the triangle objective. Compare four times the objective with nine times the mass.

Checked inline · 61. Negative weights that pass the test · PDF code p. 368 · EPUB c61.xhtml · [C32.moReadTable](C32.lean#L6329)

```lean
theorem moReadTable :
    moMass moSigned = 16 ∧ moSigned.ev moTri = 36 ∧
    4*moSigned.ev moTri = 9*moMass moSigned
```


## Exercise 61.2 · Locate one negative entry.

Test the indicator that all three coordinates are false. Check its nonnegativity at every world and compute its reading under the signed table.

Checked inline · 61. Negative weights that pass the test · PDF code p. 369 · EPUB c61.xhtml · [C32.moNegativeEntry](C32.lean#L6344)

```lean
theorem moNegativeEntry :
    (∀ x, 0 ≤ moCorner x) ∧ moSigned.ev moCorner = -1
```


## Lemma 61.3 · Four coefficient identity.

If f takes the values a+bX+cY+dZ, then the signed reading of its square is four times the square of 2a+b+c+d plus twice the sum of the squares of b−c, c−d and d−b.

Checked inline · 61. Negative weights that pass the test · PDF code p. 370 · EPUB c61.xhtml · [C32.moEnergy](C32.lean#L6362)

```lean
theorem moEnergy (f : MoFn MoSite) (a b c d : Int)
    (h : ∀ x, f x = a + b*moX x + c*moY x + d*moZ x) :
    moSigned.ev (fun x => f x * f x) =
      4*(2*a+b+c+d)^2 + 2*((b-c)^2+(c-d)^2+(d-b)^2)
```


## Theorem 61.4 · Positive on every affine square.

The signed functional passes level one positivity.

Checked inline · 61. Negative weights that pass the test · PDF code p. 370 · EPUB c61.xhtml · [C32.moSignedPos](C32.lean#L6376)

```lean
theorem moSignedPos : MoPos moSigned 1
```

- Checked inside [C32.moSignedPos / u](C32.lean#L6380) · `:= Int.sq_nonneg (2*a+b+c+d)`
- Checked inside [C32.moSignedPos / v](C32.lean#L6381) · `:= Int.sq_nonneg (b-c)`
- Checked inside [C32.moSignedPos / w](C32.lean#L6382) · `:= Int.sq_nonneg (c-d)`
- Checked inside [C32.moSignedPos / z](C32.lean#L6383) · `:= Int.sq_nonneg (d-b)`

## Proposition 62.1 · Failure at level two.

The signed functional does not pass the level-two square tests.

Checked inline · 62. Separating two levels · PDF code p. 372 · EPUB c62.xhtml · [C32.moFails](C32.lean#L6396)

```lean
theorem moFails : ¬MoPos moSigned 2
```

- Checked inside [C32.moFails / e](C32.lean#L6398) · `:= moTwoBound moSigned MoSite.A MoSite.B MoSite.C h`

## Theorem 62.2 · A uniform obstruction.

For every positive integer k, there is no level-one weighted certificate of k times the upper slack at two for the triangle.

Checked inline · 62. Separating two levels · PDF code p. 373 · EPUB c62.xhtml · [C32.moNoScale](C32.lean#L6413)

```lean
theorem moNoScale (k : Int) (hk : 0 < k) :
    ¬MoSOS 1 (fun x => k * moSlack 2 moTri x)
```

- Checked inside [C32.moNoScale / e](C32.lean#L6416) · `:= moSound 1 moSigned moSignedPos _ s`

## Exercise 62.3 · Compare to every rival.

Prove that for any level-one positive functional L, its triangle reading times the signed mass is at most the signed reading times its mass. This is the cleared comparison with a maximizer when both masses are positive.

Checked inline · 62. Separating two levels · PDF code p. 374 · EPUB c62.xhtml · [C32.moChampion](C32.lean#L6430)

```lean
theorem moChampion (L : MoLin MoSite) (h : MoPos L 1) :
    moMass moSigned * L.ev moTri ≤ moSigned.ev moTri * moMass L
```

- Checked inside [C32.moChampion / e](C32.lean#L6432) · `:= moNineBound L MoSite.A MoSite.B MoSite.C h`

## Exercise 62.4 · Compare the two witnesses.

On the world with only the first bit true, show that eight times the signed reading equals nine times the signed mass times the world value. Also show that the world value times that mass is strictly smaller than the signed reading.

Checked inline · 62. Separating two levels · PDF code p. 374 · EPUB c62.xhtml · [C32.moRatio](C32.lean#L6444)

```lean
theorem moRatio :
    let x := moBits true false false
    8 * moSigned.ev moTri = 9 * moMass moSigned * moTri x ∧
    moMass moSigned * moTri x < moSigned.ev moTri
```


## Exercise 63.1 · Mass and objective in two parameters.

Compute the mass as 6u−2v and the triangle reading as 12u.

Checked inline · 63. A slice through the moment cone · PDF code p. 377 · EPUB c63.xhtml · [C32.moFamilyValues](C32.lean#L6476)

```lean
theorem moFamilyValues (u v : Int) :
    moMass (moFamily u v) = 6*u-2*v ∧
    (moFamily u v).ev moTri = 12*u
```


## Lemma 63.2 · Boundary decomposition.

For every observable f the reading in this family is v times the signed reading from Chapter 61 plus u−3v times the sum over the six nonconstant worlds.

Checked inline · 63. A slice through the moment cone · PDF code p. 377 · EPUB c63.xhtml · [C32.moDecompose](C32.lean#L6489)

```lean
theorem moDecompose (u v : Int) (f : MoFn MoSite) :
    (moFamily u v).ev f =
      v*moSigned.ev f + (u-3*v)*moSix f
```


## Theorem 63.3 · Exact first-level boundary.

For every integer u and nonnegative integer v the functional passes level one if and only if 3v is at most u.

Checked inline · 63. A slice through the moment cone · PDF code p. 379 · EPUB c63.xhtml · [C32.moBoundary](C32.lean#L6505)

```lean
theorem moBoundary (u v : Int) (hv : 0 ≤ v) :
    MoPos (moFamily u v) 1 ↔ 3*v ≤ u
```

- Checked inside [C32.moBoundary / e](C32.lean#L6509) · `:= moNineBound (moFamily u v) MoSite.A MoSite.B MoSite.C h`
- Checked inside [C32.moBoundary / n](C32.lean#L6516) · `(x : MoWorld MoSite) : 0 ≤ f x*f x`
- Checked inside [C32.moBoundary / a](C32.lean#L6517) · `:= Int.sq_nonneg (f x)`

## Exercise 63.4 · The next slice.

For nonnegative u and v prove that level-two positivity holds exactly when v is zero.

Checked inline · 63. A slice through the moment cone · PDF code p. 380 · EPUB c63.xhtml · [C32.moBoundaryTwo](C32.lean#L6534)

```lean
theorem moBoundaryTwo (u v : Int) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    MoPos (moFamily u v) 2 ↔ v = 0
```

- Checked inside [C32.moBoundaryTwo / e](C32.lean#L6538) · `:= moTwoBound (moFamily u v) MoSite.A MoSite.B MoSite.C h`
- Checked inside [C32.moBoundaryTwo / n](C32.lean#L6546) · `(x : MoWorld MoSite) : 0 ≤ f x*f x`
- Checked inside [C32.moBoundaryTwo / a](C32.lean#L6547) · `:= Int.sq_nonneg (f x)`

## Lemma 64.1 · Identifying variables.

Substitution by any index map sends a level-d construction to another level-d construction, even if multiple indices acquire the same image.

Checked inline · 64. Reusing a witness across triangles · PDF code p. 382 · EPUB c64.xhtml · [C32.moPullLow](C32.lean#L6579)

```lean
theorem moPullLow {I J : Type} (c : I → J) {d : Nat}
    {f : MoFn I} (h : MoLow d f) : MoLow d (moPull c f)
```


## Theorem 64.2 · A common functional.

For every index map, projection preserves mass and transfers positivity at the same level from the original functional to the projected one.

Checked inline · 64. Reusing a witness across triangles · PDF code p. 383 · EPUB c64.xhtml · [C32.moProjectPos](C32.lean#L6594)

```lean
theorem moProjectPos {I J : Type} (c : I → J) (L : MoLin J)
    (d : Nat) (h : MoPos L d) :
    moMass (moProject c L) = moMass L ∧
    MoPos (moProject c L) d
```


## Exercise 64.3 · A colored triangle.

Given the stated color order on one triple, show that its substituted cut observable equals the original three-site objective.

Checked inline · 64. Reusing a witness across triangles · PDF code p. 384 · EPUB c64.xhtml · [C32.moColored](C32.lean#L6627)

```lean
theorem moColored {I : Type} (c : I → MoSite) (r : MoTriple I)
    (h : MoColors c r) :
    moPull c (moCut r.i r.j r.k) = moTri
```


## Exercise 64.4 · An entire list.

Suppose every triple is ordered by the same coloring. Show that substituting in the total gives the number of records times the three-site objective.

Checked inline · 64. Reusing a witness across triangles · PDF code p. 385 · EPUB c64.xhtml · [C32.moManyPull](C32.lean#L6640)

```lean
theorem moManyPull {I : Type} (c : I → MoSite)
    (rs : List (MoTriple I)) (h : ∀ r ∈ rs, MoColors c r) :
    moPull c (moMany rs) =
      fun y => Int.ofNat rs.length * moTri y
```

- Checked inside [C32.moManyPull / e](C32.lean#L6648) · `:= moColored c r (h r (.inl rfl))`
- Checked inside [C32.moManyPull / v](C32.lean#L6649) · `:= ih (fun t ht => h t (.inr ht))`

## Theorem 65.1 · Upper ledger at level one.

For every list and every level-one positive functional, four times the total reading is at most m times nine times the mass.

Checked inline · 65. A scalable separation · PDF code p. 388 · EPUB c65.xhtml · [C32.moManyOne](C32.lean#L6671)

```lean
theorem moManyOne {I : Type} (rs : List (MoTriple I))
    (L : MoLin I) (h : MoPos L 1) :
    4 * L.ev (moMany rs) ≤ Int.ofNat rs.length * (9 * moMass L)
```

- Checked inside [C32.moManyOne / e](C32.lean#L6677) · `:= moNineBound L r.i r.j r.k h`

## Theorem 65.2 · Upper ledger at level two.

At the second level the total reading is at most m times twice the mass for every record list.

Checked inline · 65. A scalable separation · PDF code p. 388 · EPUB c65.xhtml · [C32.moManyTwo](C32.lean#L6690)

```lean
theorem moManyTwo {I : Type} (rs : List (MoTriple I))
    (L : MoLin I) (h : MoPos L 2) :
    L.ev (moMany rs) ≤ Int.ofNat rs.length * (2 * moMass L)
```

- Checked inside [C32.moManyTwo / e](C32.lean#L6696) · `:= moTwoBound L r.i r.j r.k h`

## Exercise 65.3 · A signed extremizer on the whole graph.

Given a common coloring in record order, exhibit a level-one positive functional with mass sixteen and total reading 36m.

Checked inline · 65. A scalable separation · PDF code p. 389 · EPUB c65.xhtml · [C32.moManySigned](C32.lean#L6712)

```lean
theorem moManySigned {I : Type} (c : I → MoSite)
    (rs : List (MoTriple I)) (h : ∀ r ∈ rs, MoColors c r) :
    ∃ L : MoLin I, MoPos L 1 ∧ moMass L = 16 ∧
      L.ev (moMany rs) = Int.ofNat rs.length * 36
```


## Exercise 65.4 · A maximizing discrete cut.

Under the same coloring assumption, exhibit a world with total value 2m whose point functional has unit mass and passes level two. Show that every other world has value at most this one.

Checked inline · 65. A scalable separation · PDF code p. 390 · EPUB c65.xhtml · [C32.moManyCut](C32.lean#L6728)

```lean
theorem moManyCut {I : Type} (c : I → MoSite)
    (rs : List (MoTriple I)) (h : ∀ r ∈ rs, MoColors c r) :
    ∃ x : MoWorld I, moMany rs x = Int.ofNat rs.length * 2 ∧
      moMass (moPoint x) = 1 ∧ MoPos (moPoint x) 2 ∧
      ∀ y, moMany rs y ≤ moMany rs x
```

- Checked inside [C32.moManyCut / a](C32.lean#L6734) · `: moMany rs x = Int.ofNat rs.length * 2`
