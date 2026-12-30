# C26 · Randomized Numerical Linear Algebra

Working draft. The English statements below include the assumptions. The Lean signatures use the variables declared in the linked source. Each numbered result is followed by its proof or solution and its complete code. Local steps are checked within the enclosing declaration.

[PDF](C26.pdf) · [EPUB](C26.epub) · [Dependencies](axioms.txt)

## Lemma 1.1 · A minimax certificate.

The two losses sum to four plus twice the squared input, and at the origin each equals two.

Checked inline · 1. The row that decides a fit · PDF code p. 8 · EPUB c1.xhtml · [C26.cfLossPair](C26.lean#L108)

```lean
theorem cfLossPair (x : Int) :
    cfLoss x 1 + cfLoss x (-1) = 4+2*x^2 ∧
    cfLoss 0 1 = 2 ∧ cfLoss 0 (-1) = 2
```


## Proposition 1.2 · A necessary budget.

Success on nine tenths of all sign and position pairs forces inspection of at least four fifths of the candidate rows on the zero path for a deterministic algorithm.

Checked inline · 1. The row that decides a fit · PDF code p. 9 · EPUB c1.xhtml · [C26.cfBudget](C26.lean#L136)

```lean
theorem cfBudget (n h wins : Nat) (u : h ≤ n)
    (v : wins ≤ 2*h+(n-h)) (w : 18*n ≤ 10*wins) :
    4*n ≤ 5*h
```


## Exercise 1.3 · Achieve the bound. ★★★

For n equal to fifteen, find the smallest number of distinct requests that allows failure probability at most one tenth on every input. Describe the randomization explicitly.

Checked inline · 1. The row that decides a fit · PDF code p. 9 · EPUB c1.xhtml · [C26.cfFifteen](C26.lean#L150)

```lean
theorem cfFifteen :
    10*(15+12) = 9*(2*15) ∧
    10*(15+11) < 9*(2*15)
```


## Exercise 1.4 · An accounting test. ★

A preprocessing stage costs 800 units and makes each later fit cost 30 units. A direct fit costs 110 units each time. Determine the first number of fits at which the preprocessing plan is strictly cheaper.

Checked inline · 1. The row that decides a fit · PDF code p. 10 · EPUB c1.xhtml · [C26.cfAmortized](C26.lean#L175)

```lean
theorem cfAmortized (k : Nat) :
    800+30*k < 110*k ↔ 11 ≤ k
```


## Lemma 1.5 · The two quadratic losses.

At every real x the first loss is Nx². The second loss is nx²+N²(x−1)². Every collection of labels avoiding j gives exactly the same rows in both files.

Checked inline · 1. The row that decides a fit · PDF code p. 10 · EPUB c1.xhtml · [C26.cfTwoFiles](C26.lean#L203)

```lean
theorem cfTwoFiles (j : Fin (n+1)) (x : ℝ) :
    let N := (n : ℝ)+1
    cfRowsLoss (fun _ : Fin (n+1) => (1,0)) x = N*x^2 ∧
    cfRowsLoss (cfRow j) x = (n : ℝ)*x^2 + N^2*(x-1)^2 ∧
    ∀ S : Finset (Fin (n+1)), j ∉ S → ∀ i ∈ S, cfRow j i = (1,0)
```

- Checked inside [C26.cfTwoFiles / common](C26.lean#L212) · `: ∑ i ∈ Finset.univ.erase j, f i = ∑ _i ∈ Finset.univ.erase j, x^2`
- Checked inside [C26.cfTwoFiles / ne](C26.lean#L225) · `: i ≠ j`

## Theorem 1.6 · A changed answer with a known gap.

The first file has unique minimizer zero. The second has the strictly positive unique minimizer c = N²/(N²+n). At every x the excess over its minimum equals (N²+n)(x−c)².

Checked inline · 1. The row that decides a fit · PDF code p. 10 · EPUB c1.xhtml · [C26.cfChangedFit](C26.lean#L235)

```lean
theorem cfChangedFit (j : Fin (n+1)) :
    let N := (n : ℝ)+1
    let D := N^2+(n : ℝ)
    let c := N^2/D
    let F := cfRowsLoss (fun _ : Fin (n+1) => (1,0))
    let G := cfRowsLoss (cfRow j)
    0 < c ∧ ∀ x : ℝ, F 0 ≤ F x ∧ (F x = F 0 ↔ x = 0) ∧
      G x - G c = D*(x-c)^2 ∧ G c ≤ G x ∧ (G x = G c ↔ x = c)
```

- Checked inside [C26.cfChangedFit / hn](C26.lean#L244) · `: 0 < N`
- Checked inside [C26.cfChangedFit / hd](C26.lean#L245) · `: 0 < D`
- Checked inside [C26.cfChangedFit / root](C26.lean#L246) · `: D*c = N^2`
- Checked inside [C26.cfChangedFit / first](C26.lean#L247) · `(x) : F x = N*x^2`
- Checked inside [C26.cfChangedFit / second](C26.lean#L248) · `(x) : G x = (n : ℝ)*x^2 + N^2*(x-1)^2`
- Checked inside [C26.cfChangedFit / gap](C26.lean#L251) · `: G x - G c = D*(x-c)^2`

## Proposition 1.7 · Decoding over the reals.

Let the target s be either 1 or −1. With no visible noise, any finite multiplicative guarantee forces the solver to return s. With the extra unit of loss, an answer strictly below twice the optimum has the correct sign. Returning zero reaches the factor two for both targets, and some target incurs at least that factor for every answer.

Checked inline · 1. The row that decides a fit · PDF code p. 11 · EPUB c1.xhtml · [C26.cfDecode](C26.lean#L276)

```lean
theorem cfDecode (s x c : ℝ) (sign : s = 1 ∨ s = -1) :
    ((x-s)^2 ≤ c*0 → x = s) ∧
    1 ≤ 1+(x-s)^2 ∧ 1+(s-s)^2 = 1 ∧
    (1+(x-s)^2 < 2 → 0 < s*x) ∧
    1+((0 : ℝ)-s)^2 = 2 ∧
    (2 ≤ 1+(x-1)^2 ∨ 2 ≤ 1+(x+1)^2)
```

- Checked inside [C26.cfDecode / pair](C26.lean#L282) · `: 1+(x-1)^2 + (1+(x+1)^2) = 4+2*x^2`

## Counterexample 1.8 · Sign alone is insufficient.

For target 1 the estimate 10 has the correct sign and noisy loss 82, while the minimum is one.

Checked inline · 1. The row that decides a fit · PDF code p. 11 · EPUB c1.xhtml · [C26.cfPositiveMistake](C26.lean#L302)

```lean
theorem cfPositiveMistake :
    (0 : ℝ) < 10 ∧ 1+(10-1 : ℝ)^2 = 82 ∧ 1+(1-1 : ℝ)^2 = 1
```


## Exercise 1.9 · Can a biased coin do as well? ★★

There are 455 tickets and each specified position is missed by 91 of them. On a miss guess positive with a fixed probability q. Find the mean failure rate over the two possible signs and determine every q for which each sign has failure probability at most one tenth.

Checked inline · 1. The row that decides a fit · PDF code p. 11 · EPUB c1.xhtml · [C26.cfFallback](C26.lean#L315)

```lean
theorem cfFallback (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    let a := (91/455 : ℝ)*(1-q)
    let b := (91/455 : ℝ)*q
    0 ≤ a ∧ 0 ≤ b ∧ (a+b)/2 = 1/10 ∧
    ((a ≤ 1/10 ∧ b ≤ 1/10) ↔ q = 1/2) ∧
    (q = 1 → a = 0 ∧ b = 1/5)
```


## Lemma 2.1 · The cross term.

If two plane vectors (a,b) and (u,v) have zero inner product then the squared length of their difference is the sum of the two squared lengths.

Checked inline · 2. The choice of a coordinate system · PDF code p. 12 · EPUB c2.xhtml · [C26.cfPythagoras](C26.lean#L356)

```lean
theorem cfPythagoras (a b u v : Int) (h : a*u+b*v = 0) :
    (a-u)^2+(b-v)^2 = a^2+b^2+(u^2+v^2)
```


## Proposition 2.2 · Clear every denominator.

Multiplying the two-row objective by twenty-five gives a square measuring the coefficient discrepancy plus a square independent of the choice of coefficient.

Checked inline · 2. The choice of a coordinate system · PDF code p. 12 · EPUB c2.xhtml · [C26.cfResolved](C26.lean#L375)

```lean
theorem cfResolved (x p q : Int) :
    25*cfTwo x p q =
    (25*x-3*p-4*q)^2 + (4*p-3*q)^2
```


## Exercise 2.3 · A residual with no coefficient error. ★★

Take p equal to two and q equal to eleven. Find the optimum and the error at coefficient three. Which part of the objective remains after an exact solve?

Checked inline · 2. The choice of a coordinate system · PDF code p. 13 · EPUB c2.xhtml · [C26.cfUnavoidable](C26.lean#L390)

```lean
theorem cfUnavoidable :
    3*2+4*11 = 25*2 ∧ cfTwo 2 2 11 = 25 ∧
    cfTwo 3 2 11 = 50
```


## Exercise 2.4 · Two answers to a singular system. ★★★

Take the column (3,4) twice. With the same data as before show that any coefficient pair of sum two is optimal and determine the unique minimum length pair.

Checked inline · 2. The choice of a coordinate system · PDF code p. 13 · EPUB c2.xhtml · [C26.cfSingular](C26.lean#L407)

```lean
theorem cfSingular (x y : Int) (h : x+y = 2) :
    cfTwo (x+y) 2 11 = 25 ∧
    2*(x^2+y^2) = 4+(x-y)^2
```

- Checked inside [C26.cfSingular / e](C26.lean#L413) · `: 2*(x^2+y^2) = (x+y)^2+(x-y)^2`

## Theorem 2.5 · A factorization without a rank assumption.

The map R is onto, QR equals A, the range of Q is S and Q∗Q is the identity.

Checked inline · 2. The choice of a coordinate system · PDF code p. 13 · EPUB c2.xhtml · [C26.cfCoordinateFactors](C26.lean#L454)

```lean
theorem cfCoordinateFactors (A : X →ₗ[ℝ] Y)
    (b : OrthonormalBasis (Fin d) ℝ A.range) :
    let Q := cfSynthesis A b
    let R := cfAnalysis A b
    Function.Surjective R ∧ (∀ x, Q (R x) = A x) ∧
    Q.toLinearMap.range = A.range ∧
    LinearMap.adjoint Q.toLinearMap ∘ₗ Q.toLinearMap =
      LinearMap.id
```

- Checked inside [C26.cfCoordinateFactors / act](C26.lean#L463) · `(x : X) : Q (R x) = A x`
- Checked inside [C26.cfCoordinateFactors / eq](C26.lean#L470) · `: A.rangeRestrict x = b.repr.symm y`

## Corollary 2.6 · A coordinate for each dimension of the range.

For every A there are a linear isometry Q from a space of dimension rank A and an onto map R to that space with A = QR.

Checked inline · 2. The choice of a coordinate system · PDF code p. 14 · EPUB c2.xhtml · [C26.cfThin](C26.lean#L488)

```lean
theorem cfThin (A : X →ₗ[ℝ] Y) :
    let Z := EuclideanSpace ℝ (Fin (Module.finrank ℝ A.range))
    ∃ (Q : Z →ₗᵢ[ℝ] Y) (R : X →ₗ[ℝ] Z),
      Function.Surjective R ∧ ∀ x, Q (R x) = A x
```

- Checked inside [C26.cfThin / step](C26.lean#L494) · `:= cfCoordinateFactors A b`

## Proposition 2.7 · When the factor is triangular.

Let the input have d coordinates. If the range of A also has dimension d, the preceding basis can be chosen so that the ith coordinate of R applied to the jth coordinate vector vanishes whenever j is less than i.

Checked inline · 2. The choice of a coordinate system · PDF code p. 14 · EPUB c2.xhtml · [C26.cfTriangular](C26.lean#L504)

```lean
theorem cfTriangular (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] Y)
    (rank : Module.finrank ℝ A.range = d) :
    ∃ b : OrthonormalBasis (Fin d) ℝ A.range,
      Function.Surjective (cfAnalysis A b) ∧
      (∀ x, cfSynthesis A b (cfAnalysis A b x) = A x) ∧
      ∀ i j : Fin d, j < i →
        cfAnalysis A b (EuclideanSpace.single j 1) i = 0
```

- Checked inside [C26.cfTriangular / size](C26.lean#L512) · `: Module.finrank ℝ A.range = Fintype.card (Fin d)`
- Checked inside [C26.cfTriangular / step](C26.lean#L515) · `:= cfCoordinateFactors A b`

## Lemma 2.8 · Distance to every candidate.

For a subspace S of a finite dimensional real inner product space, write P for orthogonal projection onto S. For v in S and data y, the squared distance from y to v equals the squared distance from y to Py plus the squared distance from v to Py.

Checked inline · 2. The choice of a coordinate system · PDF code p. 14 · EPUB c2.xhtml · [C26.cfProjectionGap](C26.lean#L539)

```lean
theorem cfProjectionGap (S : Submodule ℝ Y)
    (y v : Y) (hv : v ∈ S) :
    ‖y-v‖^2 = ‖y-S.starProjection y‖^2 +
      ‖v-S.starProjection y‖^2
```

- Checked inside [C26.cfProjectionGap / ort](C26.lean#L543) · `:= Submodule.starProjection_inner_eq_zero y _ (S.sub_mem hv (S.starProjection_apply_mem y))`
- Checked inside [C26.cfProjectionGap / eq](C26.lean#L545) · `:= (norm_sub_sq_eq_norm_sq_add_norm_sq_iff_real_inner_eq_zero _ _).mpr ort`

## Theorem 2.9 · The fitted point and the normal equation.

A coefficient x minimizes squared loss exactly when Ax is the orthogonal projection of y onto the range of A. Equivalently A∗(y−Ax) is zero. At least one minimizer exists.

Checked inline · 2. The choice of a coordinate system · PDF code p. 15 · EPUB c2.xhtml · [C26.cfOptimalProjection](C26.lean#L558)

```lean
theorem cfOptimalProjection (A : X →ₗ[ℝ] Y) (y : Y) :
    let S := A.range
    let best := fun x => ∀ z, ‖y-A x‖^2 ≤ ‖y-A z‖^2
    (∃ x, best x) ∧ ∀ x, (best x ↔ A x = S.starProjection y) ∧
      (best x ↔ LinearMap.adjoint A (y-A x) = 0)
```

- Checked inside [C26.cfOptimalProjection / gap](C26.lean#L565) · `(z : X)`
- Checked inside [C26.cfOptimalProjection / low](C26.lean#L567) · `(x : X) (hx : A x = S.starProjection y) : best x`
- Checked inside [C26.cfOptimalProjection / eq](C26.lean#L572) · `: best x ↔ A x = S.starProjection y`
- Checked inside [C26.cfOptimalProjection / le](C26.lean#L574) · `:= h u`
- Checked inside [C26.cfOptimalProjection / zero](C26.lean#L576) · `: ‖A x-S.starProjection y‖^2 = 0`

## Proposition 2.10 · The small problem.

Using the factorization in Theorem 2.5, set c = Q∗y and e = y−Qc. Then Q∗e vanishes, and at every x the squared loss equals the sum of the squared length of e and the squared distance from Rx to c. A coefficient minimizes exactly when Rx = c.

Checked inline · 2. The choice of a coordinate system · PDF code p. 15 · EPUB c2.xhtml · [C26.cfReducedLoss](C26.lean#L601)

```lean
theorem cfReducedLoss (A : X →ₗ[ℝ] Y)
    (b : OrthonormalBasis (Fin d) ℝ A.range) (y : Y) :
    let Q := cfSynthesis A b
    let R := cfAnalysis A b
    let L := LinearMap.adjoint Q.toLinearMap
    let c := L y
    let e := y-Q c
    L e = 0 ∧ ∀ x, ‖y-A x‖^2 = ‖e‖^2 + ‖R x-c‖^2 ∧
      ((∀ z, ‖y-A x‖^2 ≤ ‖y-A z‖^2) ↔ R x = c)
```

- Checked inside [C26.cfReducedLoss / unit](C26.lean#L612) · `: L (Q c) = c`
- Checked inside [C26.cfReducedLoss / he](C26.lean#L613) · `: L e = 0`
- Checked inside [C26.cfReducedLoss / proj](C26.lean#L617) · `: A.range.starProjection y = Q c`
- Checked inside [C26.cfReducedLoss / mem](C26.lean#L618) · `: Q c ∈ A.range`

## Lemma 2.11 · The price of a null component.

If x is active and Az equals Ax, the excess of the squared length of z over that of x is the squared length of z−x. Equality of lengths forces z = x.

Checked inline · 2. The choice of a coordinate system · PDF code p. 16 · EPUB c2.xhtml · [C26.cfNullCost](C26.lean#L657)

```lean
omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem cfNullCost (A : X →ₗ[ℝ] Y) {x z : X}
    (hx : x ∈ A.ker.orthogonal) (same : A z = A x) :
    ‖z‖^2 = ‖x‖^2 + ‖z-x‖^2 ∧ (‖z‖ = ‖x‖ ↔ z = x)
```

- Checked inside [C26.cfNullCost / hk](C26.lean#L660) · `: z-x ∈ A.ker`
- Checked inside [C26.cfNullCost / orth](C26.lean#L662) · `: ⟪z-x,x⟫_ℝ = 0`
- Checked inside [C26.cfNullCost / p](C26.lean#L663) · `:= norm_add_sq_eq_norm_sq_add_norm_sq_real orth`
- Checked inside [C26.cfNullCost / gap](C26.lean#L665) · `: ‖z‖^2 = ‖x‖^2 + ‖z-x‖^2`
- Checked inside [C26.cfNullCost / zero](C26.lean#L669) · `: ‖z-x‖^2 = 0`

## Theorem 2.12 · A unique active solution.

For every y there is exactly one active least squares minimizer. It is the unique shortest coefficient among all minimizers.

Checked inline · 2. The choice of a coordinate system · PDF code p. 16 · EPUB c2.xhtml · [C26.cfUniqueActive](C26.lean#L679)

```lean
theorem cfUniqueActive (A : X →ₗ[ℝ] Y) (y : Y) :
    let best := fun x => ∀ z, ‖y-A x‖^2 ≤ ‖y-A z‖^2
    ∃ x, best x ∧ x ∈ A.ker.orthogonal ∧
      ∀ z, best z → ‖x‖^2 ≤ ‖z‖^2 ∧
        (‖z‖ = ‖x‖ ↔ z = x) ∧ (z ∈ A.ker.orthogonal → z = x)
```

- Checked inside [C26.cfUniqueActive / hx](C26.lean#L687) · `: x ∈ A.ker.orthogonal`
- Checked inside [C26.cfUniqueActive / eq](C26.lean#L689) · `: A x = A.range.starProjection y`
- Checked inside [C26.cfUniqueActive / zero](C26.lean#L690) · `:= LinearMap.mem_ker.mp (A.ker.starProjection_apply_mem u)`
- Checked inside [C26.cfUniqueActive / same](C26.lean#L695) · `:= ((spec z).1.mp hz).trans eq.symm`
- Checked inside [C26.cfUniqueActive / other](C26.lean#L698) · `:= (cfNullCost A active same.symm).1`
- Checked inside [C26.cfUniqueActive / zero](C26.lean#L699) · `: ‖z-x‖^2 = 0`

## Proposition 2.13 · Keeping actual columns.

Given a linear map and a finite basis of the input, one can retain a subset of its columns that is independent and spans the range. Every original column is a linear combination of the retained columns. This is a choice of columns before orthonormalization.

Checked inline · 2. The choice of a coordinate system · PDF code p. 16 · EPUB c2.xhtml · [C26.cfRetain](C26.lean#L714)

```lean
theorem cfRetain {X Y ι : Type}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    [Fintype ι] (A : X →ₗ[ℝ] Y) (b : Module.Basis ι ℝ X) :
    ∃ (κ : Type) (_f : Fintype κ) (p : κ → ι),
      Function.Injective p ∧ LinearIndependent ℝ (A ∘ b ∘ p) ∧
      Submodule.span ℝ (Set.range (A ∘ b ∘ p)) = A.range ∧
      ∀ j, ∃ c : κ → ℝ, (∑ i, c i • A (b (p i))) = A (b j)
```

- Checked inside [C26.cfRetain / eq](C26.lean#L723) · `: Submodule.span ℝ (Set.range (A ∘ b ∘ p)) = A.range`
- Checked inside [C26.cfRetain / hw](C26.lean#L728) · `: A (b j) ∈ Submodule.span ℝ (Set.range (A ∘ b ∘ p))`

## Lemma 3.1 · The missing lower bound.

If a squared prediction error P dominates a squared coefficient error E times a positive squared lower scale s, and P is at most t, then sE ≤ t. In particular P smaller than sk excludes E at least k.

Checked inline · 3. A small residual can hide a large coefficient · PDF code p. 17 · EPUB c3.xhtml · [C26.cfPredict](C26.lean#L751)

```lean
theorem cfPredict (P E s t k : Nat)
    (h : s*E ≤ P) (g : P ≤ t) (small : P < s*k) :
    s*E ≤ t ∧ E < k
```

- Checked inside [C26.cfPredict / a](C26.lean#L757) · `:= Nat.mul_le_mul_left s (Nat.le_of_not_gt w)`

## Exercise 3.2 · A visible input disappears. ★★

On the grid with M equal to one hundred take t equal to one hundredth. Compute the exact Gram determinant and the determinant after rounding.

Checked inline · 3. A small residual can hide a large coefficient · PDF code p. 17 · EPUB c3.xhtml · [C26.cfRoundedGram](C26.lean#L774)

```lean
theorem cfRoundedGram :
    2*1 < 100 ∧
    10000*10001-10000*10000 = 10000 ∧
    10000*10000-10000*10000 = 0
```


## Proposition 3.3 · A determinant test for two columns.

The determinant of the Gram matrix of two plane columns equals the square of their signed area.

Checked inline · 3. A small residual can hide a large coefficient · PDF code p. 18 · EPUB c3.xhtml · [C26.cfArea](C26.lean#L789)

```lean
theorem cfArea (a b c d : Int) :
    (a^2+b^2)*(c^2+d^2)-(a*c+b*d)^2 =
      (a*d-b*c)^2
```


## Exercise 3.4 · What can be certified without rank? ★★

Give two coefficients an arbitrarily large distance apart that make the same prediction for the row (1,1). Explain why comparing only losses cannot distinguish them.

Checked inline · 3. A small residual can hide a large coefficient · PDF code p. 18 · EPUB c3.xhtml · [C26.cfNull](C26.lean#L803)

```lean
theorem cfNull (k : Int) :
    k+(-k) = 0 ∧ k^2+(-k)^2 = 2*k^2
```


## Lemma 3.5 · The image of each axis.

For every x the inner product of Avᵢ with Ax is sᵢ² times the inner product of vᵢ with x. Distinct basis vectors have orthogonal images, and the length of the ith image is sᵢ.

Checked inline · 3. A small residual can hide a large coefficient · PDF code p. 18 · EPUB c3.xhtml · [C26.cfSingularAxes](C26.lean#L834)

```lean
theorem cfSingularAxes (A : X →ₗ[ℝ] Y) :
    let v := cfRightBasis A
    (∀ i x, ⟪A (v i),A x⟫_ℝ =
      (A.singularValues i)^2 * ⟪v i,x⟫_ℝ) ∧
    (∀ i j, i ≠ j → ⟪A (v i),A (v j)⟫_ℝ = 0) ∧
    ∀ i, ‖A (v i)‖ = A.singularValues i
```

- Checked inside [C26.cfSingularAxes / act](C26.lean#L841) · `(i) (x : X) : ⟪A (v i),A x⟫_ℝ = (A.singularValues i)^2 * ⟪v i,x⟫_ℝ`
- Checked inside [C26.cfSingularAxes / eig](C26.lean#L843) · `: LinearMap.adjoint A (A (v i)) = (A.singularValues i)^2 • v i`

## Theorem 3.6 · A diagonal formula for prediction error.

For every x the squared length of Ax is the sum of the squared coordinates of x in v, weighted by sᵢ². In particular, components with zero singular value contribute nothing.

Checked inline · 3. A small residual can hide a large coefficient · PDF code p. 19 · EPUB c3.xhtml · [C26.cfImageEnergy](C26.lean#L864)

```lean
theorem cfImageEnergy (A : X →ₗ[ℝ] Y) (x : X) :
    ‖A x‖^2 = ∑ i, (A.singularValues (Fin.val i))^2 *
      ⟪cfRightBasis A i,x⟫_ℝ^2
```


## Proposition 3.7 · The active directions.

A basis vector vᵢ belongs to the kernel precisely when its index is at least the rank. Every earlier vector is active. Dividing each nonzero image by its singular value produces an orthonormal family spanning the range.

Checked inline · 3. A small residual can hide a large coefficient · PDF code p. 19 · EPUB c3.xhtml · [C26.cfActiveAxes](C26.lean#L897)

```lean
theorem cfActiveAxes (A : X →ₗ[ℝ] Y) :
    let v := cfRightBasis A
    (∀ i, v i ∈ A.ker ↔ Module.finrank ℝ A.range ≤ i.val) ∧
    (∀ i : Fin (Module.finrank ℝ X), i.val < Module.finrank ℝ A.range →
      v i ∈ A.ker.orthogonal) ∧
    Orthonormal ℝ (cfLeftAxis A) ∧
    Submodule.span ℝ (Set.range (cfLeftAxis A)) = A.range
```

- Checked inside [C26.cfActiveAxes / pos](C26.lean#L908) · `(i : Fin r) : 0 < A.singularValues i`
- Checked inside [C26.cfActiveAxes / unit](C26.lean#L910) · `: Orthonormal ℝ (cfLeftAxis A)`
- Checked inside [C26.cfActiveAxes / diff](C26.lean#L917) · `: j i ≠ j k`
- Checked inside [C26.cfActiveAxes / nz](C26.lean#L927) · `:= (A.singularValues_pos_iff_lt_finrank_range.mpr hi).ne'`
- Checked inside [C26.cfActiveAxes / h](C26.lean#L928) · `:= act i x`

## Theorem 3.8 · The compact inverse formula.

The vector A†y is active and its prediction is the orthogonal projection of y onto the range of A. Thus it is the shortest least squares solution. The formula also covers rank zero.

Checked inline · 3. A small residual can hide a large coefficient · PDF code p. 20 · EPUB c3.xhtml · [C26.cfPinvProjection](C26.lean#L969)

```lean
theorem cfPinvProjection (A : X →ₗ[ℝ] Y) (y : Y) :
    cfPinv A y ∈ A.ker.orthogonal ∧
    A (cfPinv A y) = A.range.starProjection y ∧
    (∀ z, ‖y-A (cfPinv A y)‖^2 ≤ ‖y-A z‖^2) ∧
    (∀ z, (∀ w, ‖y-A z‖^2 ≤ ‖y-A w‖^2) →
      ‖cfPinv A y‖^2 ≤ ‖z‖^2 ∧
      (‖z‖ = ‖cfPinv A y‖ ↔ z = cfPinv A y))
```

- Checked inside [C26.cfPinvProjection / act](C26.lean#L977) · `: cfPinv A y ∈ A.ker.orthogonal`
- Checked inside [C26.cfPinvProjection / read](C26.lean#L982) · `: A (cfPinv A y) = ∑ i, ⟪cfLeftAxis A i,y⟫_ℝ • cfLeftAxis A i`
- Checked inside [C26.cfPinvProjection / coord](C26.lean#L989) · `(j) : ⟪cfLeftAxis A j,y-A (cfPinv A y)⟫_ℝ = 0`
- Checked inside [C26.cfPinvProjection / eq](C26.lean#L994) · `: A (cfPinv A y) = A.range.starProjection y`
- Checked inside [C26.cfPinvProjection / opt](C26.lean#L1004) · `:= (cfOptimalProjection A y).2`

## Lemma 3.9 · The last live direction.

Suppose r is positive and let s be the smallest positive singular value. Then s times the length of an active x is at most the length of Ax. This estimate is attained at the last active basis vector.

Checked inline · 3. A small residual can hide a large coefficient · PDF code p. 20 · EPUB c3.xhtml · [C26.cfLeastGain](C26.lean#L1018)

```lean
theorem cfLeastGain (A : X →ₗ[ℝ] Y)
    (hr : 0 < Module.finrank ℝ A.range) :
    let r := Module.finrank ℝ A.range
    let s := A.singularValues (r-1)
    0 < s ∧ (∀ x ∈ A.ker.orthogonal, s*‖x‖ ≤ ‖A x‖) ∧
    ∃ x ∈ A.ker.orthogonal, ‖x‖ = 1 ∧ ‖A x‖ = s
```

- Checked inside [C26.cfLeastGain / last](C26.lean#L1025) · `: r-1 < r`
- Checked inside [C26.cfLeastGain / hs](C26.lean#L1026) · `: 0 < s`
- Checked inside [C26.cfLeastGain / active](C26.lean#L1028) · `:= cfActiveAxes A`
- Checked inside [C26.cfLeastGain / lo](C26.lean#L1038) · `: s ≤ A.singularValues i`
- Checked inside [C26.cfLeastGain / zero](C26.lean#L1042) · `: ⟪cfRightBasis A i,x⟫_ℝ = 0`

## Theorem 3.10 · The exact amplification of data errors.

For positive rank r and smallest positive singular value s, the distance between the shortest fits to y and z is at most the distance between y and z divided by s. The largest output norm of the inverse on unit inputs is exactly 1/s.

Checked inline · 3. A small residual can hide a large coefficient · PDF code p. 21 · EPUB c3.xhtml · [C26.cfAmplification](C26.lean#L1070)

```lean
theorem cfAmplification (A : X →ₗ[ℝ] Y)
    (hr : 0 < Module.finrank ℝ A.range) :
    let r := Module.finrank ℝ A.range
    let s := A.singularValues (r-1)
    (∀ y z, ‖cfPinv A y - cfPinv A z‖ ≤ ‖y-z‖/s) ∧
    IsGreatest {w : ℝ | ∃ y, ‖y‖ = 1 ∧ ‖cfPinv A y‖ = w} (1/s)
```

- Checked inside [C26.cfAmplification / bound](C26.lean#L1078) · `(y z : Y) : ‖cfPinv A y - cfPinv A z‖ ≤ ‖y-z‖/s`
- Checked inside [C26.cfAmplification / unit](C26.lean#L1087) · `:= (cfActiveAxes A).2.2.1`
- Checked inside [C26.cfAmplification / zero](C26.lean#L1097) · `: cfPinv A 0 = 0`

## Exercise 3.11 · How small can the residual look? ★★

Given a positive tolerance ε, choose the second entry t of a diagonal design with first entry one so that the zero coefficient has residual length below ε but lies distance one from the exact coefficient. Show uniqueness.

Checked inline · 3. A small residual can hide a large coefficient · PDF code p. 22 · EPUB c3.xhtml · [C26.cfSmallResidual](C26.lean#L1109)

```lean
theorem cfSmallResidual {ε : ℝ} (h : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
    (∀ x y : ℝ, x^2+(t*y-t)^2 = 0 ↔ x = 0 ∧ y = 1) ∧
    (0-0 : ℝ)^2 + (0-1 : ℝ)^2 = 1 ∧
    (0 : ℝ)^2+(t*0-t)^2 < ε^2
```

- Checked inside [C26.cfSmallResidual / ht](C26.lean#L1115) · `: 0 < t`
- Checked inside [C26.cfSmallResidual / hi](C26.lean#L1116) · `: t < 1`
- Checked inside [C26.cfSmallResidual / low](C26.lean#L1117) · `: t < ε`
- Checked inside [C26.cfSmallResidual / ex](C26.lean#L1122) · `: x^2 = 0`
- Checked inside [C26.cfSmallResidual / ey](C26.lean#L1123) · `: (t*y-t)^2 = 0`
- Checked inside [C26.cfSmallResidual / v](C26.lean#L1124) · `: t*y = t*1`

## Theorem 3.12 · Squaring the gains.

Suppose the input space has dimension n+1 and the design has rank n+1. Write M and s for its first and last singular values. The extreme gains of the design are M and s, and those of the Gram map G are M² and s². Thus the condition number of G is the square of the condition number of A.

Checked inline · 3. A small residual can hide a large coefficient · PDF code p. 22 · EPUB c3.xhtml · [C26.cfGramNorms](C26.lean#L1154)

```lean
theorem cfGramNorms (A : X →ₗ[ℝ] Y) {n : ℕ}
    (hd : Module.finrank ℝ X = n+1)
    (hr : Module.finrank ℝ A.range = n+1) :
    let G := LinearMap.adjoint A ∘ₗ A
    let s := A.singularValues n
    let M := A.singularValues 0
    0 < s ∧
    (∀ x, s * ‖x‖ ≤ ‖A x‖ ∧ ‖A x‖ ≤ M * ‖x‖ ∧
      s^2 * ‖x‖ ≤ ‖G x‖ ∧ ‖G x‖ ≤ M^2 * ‖x‖) ∧
    (∃ x, ‖x‖ = 1 ∧ ‖A x‖ = s ∧ G x = s^2 • x) ∧
    (∃ x, ‖x‖ = 1 ∧ ‖A x‖ = M ∧ G x = M^2 • x) ∧
    M^2 / s^2 = (M/s)^2
```

- Checked inside [C26.cfGramNorms / hs](C26.lean#L1168) · `: 0 < s`
- Checked inside [C26.cfGramNorms / hM](C26.lean#L1170) · `: 0 ≤ M`
- Checked inside [C26.cfGramNorms / act](C26.lean#L1171) · `(i) : G (v i) = (A.singularValues i)^2 • v i`
- Checked inside [C26.cfGramNorms / extremes](C26.lean#L1174) · `(i : Fin (Module.finrank ℝ X)) : s ≤ A.singularValues i ∧ A.singularValues i ≤ M`
- Checked inside [C26.cfGramNorms / axis](C26.lean#L1178) · `(i : Fin (Module.finrank ℝ X)) : ∃ x, ‖x‖ = 1 ∧ ‖A x‖ = A.singularValues i ∧ G x = (A.singularValues i)^2 • x`
- Checked inside [C26.cfGramNorms / energy](C26.lean#L1185) · `: ‖G x‖^2 = ∑ i, ((A.singularValues (Fin.val i))^2)^2 * ⟪v i,x⟫_ℝ^2`
- Checked inside [C26.cfGramNorms / bounds](C26.lean#L1192) · `(p : ℕ) (u : ℝ) (hu : 0 ≤ u) (e : u^2 = ∑ i, ((A.singularValues (Fin.val i))^p)^2 * ⟪v i,x⟫_ℝ^2) : s^p * ‖x‖ ≤ u ∧ u ≤ M^p * ‖x‖`
- Checked inside [C26.cfGramNorms / h](C26.lean#L1208) · `:= A.singularValues_nonneg i`
- Checked inside [C26.cfGramNorms / a](C26.lean#L1212) · `:= bounds 1 ‖A x‖ (norm_nonneg _) (by simp only [pow_one] exact cfImageEnergy A x)`

## Theorem 3.13 · The first singular perturbation.

Under the hypotheses of Theorem 3.12 allow any linear error D whose gain is at most u times the largest gain of G. A nonzero vector can be lost by G+D exactly when u times the squared condition number of A is at least one.

Checked inline · 3. A small residual can hide a large coefficient · PDF code p. 23 · EPUB c3.xhtml · [C26.cfGramThreshold](C26.lean#L1227)

```lean
theorem cfGramThreshold (A : X →ₗ[ℝ] Y) {n : ℕ}
    (hd : Module.finrank ℝ X = n+1)
    (hr : Module.finrank ℝ A.range = n+1) (u : ℝ) :
    let G := LinearMap.adjoint A ∘ₗ A
    let s := A.singularValues n
    let M := A.singularValues 0
    (∃ D : X →ₗ[ℝ] X, (∀ x, ‖D x‖ ≤ u*M^2*‖x‖) ∧
      ∃ x ≠ 0, (G+D) x = 0) ↔ 1 ≤ u * (M/s)^2
```

- Checked inside [C26.cfGramThreshold / pos](C26.lean#L1237) · `: 0 < s^2`
- Checked inside [C26.cfGramThreshold / low](C26.lean#L1242) · `: s^2 * ‖x‖ ≤ ‖D x‖`
- Checked inside [C26.cfGramThreshold / ex](C26.lean#L1243) · `: G x = -(D x)`
- Checked inside [C26.cfGramThreshold / w](C26.lean#L1244) · `: s^2 * ‖x‖ ≤ ‖G x‖`

## Theorem 3.14 · Reading the compact factorization in both directions.

On an input x the design has expansion ∑ sᵢ⟪vᵢ,x⟫uᵢ over the r positive axes. The inverse applied to Ax gives ∑ ⟪vᵢ,x⟫vᵢ over the same indices. The active right axes span the orthogonal complement of the kernel.

Checked inline · 3. A small residual can hide a large coefficient · PDF code p. 24 · EPUB c3.xhtml · [C26.cfCompact](C26.lean#L1279)

```lean
theorem cfCompact (A : X →ₗ[ℝ] Y) :
    let r := Module.finrank ℝ A.range
    let v := fun i : Fin r =>
      cfRightBasis A (Fin.castLE A.finrank_range_le i)
    (∀ x, A x = ∑ i : Fin r, (A.singularValues i * ⟪v i,x⟫_ℝ) • cfLeftAxis A i) ∧
    (∀ x, cfPinv A (A x) = ∑ i, ⟪v i,x⟫_ℝ • v i) ∧
    Submodule.span ℝ (Set.range v) = A.ker.orthogonal
```

- Checked inside [C26.cfCompact / pos](C26.lean#L1287) · `(i : Fin r) : A.singularValues i ≠ 0`
- Checked inside [C26.cfCompact / back](C26.lean#L1289) · `(x : X) : cfPinv A (A x) = ∑ i, ⟪v i,x⟫_ℝ • v i`
- Checked inside [C26.cfCompact / ax](C26.lean#L1292) · `: ⟪A (v i),A x⟫_ℝ = (A.singularValues i)^2 * ⟪v i,x⟫_ℝ`
- Checked inside [C26.cfCompact / same](C26.lean#L1300) · `(x : X) : A (cfPinv A (A x)) = A x`
- Checked inside [C26.cfCompact / inker](C26.lean#L1319) · `: x-cfPinv A (A x) ∈ A.ker`
- Checked inside [C26.cfCompact / active](C26.lean#L1321) · `:= A.ker.orthogonal.sub_mem hx (cfPinvProjection A (A x)).1`
- Checked inside [C26.cfCompact / eq](C26.lean#L1322) · `: x = cfPinv A (A x)`

## Exercise 3.15 · Two equally good grid points. ★

At the midpoint j+1/2 in units of the grid spacing, which integer grid indices minimize squared distance?

Checked inline · 3. A small residual can hide a large coefficient · PDF code p. 24 · EPUB c3.xhtml · [C26.cfGridTie](C26.lean#L1337)

```lean
theorem cfGridTie (i j : ℤ) :
    let d := ((j : ℝ) + 1/2 - i)^2
    1/4 ≤ d ∧ (d = 1/4 ↔ i = j ∨ i = j+1)
```

- Checked inside [C26.cfGridTie / factor](C26.lean#L1341) · `: d - 1/4 = ((i : ℝ)-j) * ((i : ℝ)-(j+1))`

## Lemma 4.1 · An energy comparison.

For a list of squared singular values bounded by M, their sum is at most the length of the list times M.

Checked inline · 4. The scale on which to compare errors · PDF code p. 25 · EPUB c4.xhtml · [C26.cfEnergyBound](C26.lean#L1381)

```lean
theorem cfEnergyBound (xs : List Nat) (M : Nat)
    (h : ∀ x ∈ xs, x ≤ M) :
    cfEnergy xs ≤ xs.length*M
```

- Checked inside [C26.cfEnergyBound / a](C26.lean#L1387) · `:= h x (by simp)`
- Checked inside [C26.cfEnergyBound / b](C26.lean#L1388) · `:= ih (by intro y hy exact h y (by simp [hy]))`

## Proposition 4.2 · Four probes in the plane.

For a row (a,b) and all four possible pairs of signs, the sum of the four squared dot products equals four times the squared row length.

Checked inline · 4. The scale on which to compare errors · PDF code p. 25 · EPUB c4.xhtml · [C26.cfPlaneProbe](C26.lean#L1404)

```lean
theorem cfPlaneProbe (a b : Int) :
    (a+b)^2+(a-b)^2+(-a+b)^2+(-a-b)^2 =
      4*(a^2+b^2)
```


## Exercise 4.3 · Ranking two errors. ★★

Compare the diagonal errors (3,0,0) and (2,2,2) in both norms. Which is preferred under mean squared probe loss? Which is preferred under the worst unit input?

Checked inline · 4. The scale on which to compare errors · PDF code p. 25 · EPUB c4.xhtml · [C26.cfPreference](C26.lean#L1418)

```lean
theorem cfPreference :
    cfEnergy [9,0,0] < cfEnergy [4,4,4] ∧
    max 9 (max 0 0) > max 4 (max 4 4)
```


## Exercise 4.4 · Stable rank near one. ★★

Consider one squared singular value 10000 and k further squared singular values equal to one. For which k is the stable rank at most 1.01? What is the largest possible exact rank in this family under that constraint?

Checked inline · 4. The scale on which to compare errors · PDF code p. 26 · EPUB c4.xhtml · [C26.cfTailCount](C26.lean#L1437)

```lean
theorem cfTailCount (k : Nat) :
    100*(10000+k) ≤ 101*10000 ↔ k+1 ≤ 101
```


## Theorem 4.5 · The rectangular energy identity.

Let B be a real matrix with finite row and column sets. For a probe isotropic in second moment, the sum of squares of the entries of Bg is integrable and its expectation is the squared Frobenius norm of B.

Checked inline · 4. The scale on which to compare errors · PDF code p. 26 · EPUB c4.xhtml · [C26.cfProbeEnergy](C26.lean#L1459)

```lean
theorem cfProbeEnergy (B : Matrix J ι ℝ) (g : Ω → ι → ℝ)
    (prod : ∀ i j, Integrable (fun ω => g ω i * g ω j) μ)
    (iso : ∀ i j, (∫ ω, g ω i * g ω j ∂μ) =
      if i = j then 1 else 0) :
    let E := fun ω => ∑ r, (∑ i, B r i * g ω i)^2
    Integrable E μ ∧ (∫ ω, E ω ∂μ) = ∑ r, ∑ i, (B r i)^2
```

- Checked inside [C26.cfProbeEnergy / expand](C26.lean#L1467) · `(ω) : E ω = ∑ r, ∑ i, ∑ j, T r i j ω`
- Checked inside [C26.cfProbeEnergy / pair](C26.lean#L1477) · `(r i j) : Integrable (T r i j) μ`
- Checked inside [C26.cfProbeEnergy / terms](C26.lean#L1479) · `(r i) : Integrable (fun ω => ∑ j, T r i j ω) μ`
- Checked inside [C26.cfProbeEnergy / rows](C26.lean#L1481) · `(r) : Integrable (fun ω => ∑ i, ∑ j, T r i j ω) μ`

## Counterexample 4.6 · A mean of one.

The one-dimensional probe which always equals one is isotropic in second moment. Its centered variance is zero.

Checked inline · 4. The scale on which to compare errors · PDF code p. 27 · EPUB c4.xhtml · [C26.cfConstantProbe](C26.lean#L1501)

```lean
theorem cfConstantProbe (μ : Measure Ω) [IsProbabilityMeasure μ] :
    let g : Ω → ℝ := fun _ => 1
    Integrable (fun ω => g ω * g ω) μ ∧
    (∫ ω, g ω * g ω ∂μ) = 1 ∧ (∫ ω, g ω ∂μ) = 1 ∧
    (∫ ω, (g ω - ∫ t, g t ∂μ)^2 ∂μ) = 0
```


## Theorem 4.7 · Every orthonormal frame gives the same entry sum.

Let b and c be orthonormal bases of the input and output of a real finite-dimensional map A. The sum of squares of the entries in these bases equals the sum of the squares of the first r singular values, where r is the rank. This includes the zero map.

Checked inline · 4. The scale on which to compare errors · PDF code p. 27 · EPUB c4.xhtml · [C26.cfFrameEnergy](C26.lean#L1529)

```lean
theorem cfFrameEnergy {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : X →ₗ[ℝ] Y) (b : OrthonormalBasis ι ℝ X)
    (c : OrthonormalBasis κ ℝ Y) :
    (∑ j, ∑ i, ⟪c i,A (b j)⟫_ℝ^2) =
      ∑ i ∈ Finset.range (Module.finrank ℝ A.range), (A.singularValues i)^2
```

- Checked inside [C26.cfFrameEnergy / h](C26.lean#L1548) · `:= Nat.le_of_not_lt (mt Finset.mem_range.mpr hi)`

## Theorem 4.8 · Worst gain without injectivity.

On a nonzero input space the largest output length over unit vectors equals the first singular value. A zero map is allowed. For a zero-dimensional input space use the bound on all inputs and the convention that the norm is zero.

Checked inline · 4. The scale on which to compare errors · PDF code p. 27 · EPUB c4.xhtml · [C26.cfTopGain](C26.lean#L1558)

```lean
theorem cfTopGain (A : X →ₗ[ℝ] Y) :
    (∀ x, ‖A x‖ ≤ A.singularValues 0 * ‖x‖) ∧
    (0 < Module.finrank ℝ X →
      IsGreatest {t : ℝ | ∃ x, ‖x‖ = 1 ∧ ‖A x‖ = t} (A.singularValues 0)) ∧
    (Module.finrank ℝ X = 0 → A.singularValues 0 = 0)
```

- Checked inside [C26.cfTopGain / bound](C26.lean#L1563) · `(x : X) : ‖A x‖ ≤ A.singularValues 0 * ‖x‖`

## Theorem 4.9 · The stable rank interval.

Assume r is positive. Divide the squared Frobenius norm by the squared largest gain. The resulting number lies between one and r.

Checked inline · 4. The scale on which to compare errors · PDF code p. 28 · EPUB c4.xhtml · [C26.cfStableRank](C26.lean#L1588)

```lean
theorem cfStableRank (A : X →ₗ[ℝ] Y)
    (hr : 0 < Module.finrank ℝ A.range) :
    let r := Module.finrank ℝ A.range
    let k := (∑ i ∈ Finset.range r, (A.singularValues i)^2) /
      (A.singularValues 0)^2
    1 ≤ k ∧ k ≤ r
```

- Checked inside [C26.cfStableRank / h](C26.lean#L1595) · `:= A.singularValues_pos_iff_lt_finrank_range.mpr hr`
- Checked inside [C26.cfStableRank / pos](C26.lean#L1596) · `:= pow_pos h 2`

## Proposition 4.10 · A dimension obstruction.

Let A map into Y and let a linear sketch S map Y into a finite-dimensional space Z. Suppose every vector in the range of A retains at least a fixed positive fraction of its squared length under S. Then the dimension of Z is at least the rank of A.

Checked inline · 4. The scale on which to compare errors · PDF code p. 28 · EPUB c4.xhtml · [C26.cfSketchRank](C26.lean#L1631)

```lean
theorem cfSketchRank [FiniteDimensional ℝ Z]
    (A : X →ₗ[ℝ] Y) (S : Y →ₗ[ℝ] Z) {a : ℝ} (pos : 0 < a)
    (low : ∀ y ∈ A.range, a * ‖y‖^2 ≤ ‖S y‖^2) :
    Module.finrank ℝ A.range ≤ Module.finrank ℝ Z
```

- Checked inside [C26.cfSketchRank / b](C26.lean#L1639) · `:= low _ (A.range.sub_mem x.property y.property)`
- Checked inside [C26.cfSketchRank / p](C26.lean#L1643) · `:= norm_pos_iff.mpr (sub_ne_zero.mpr h)`

## Counterexample 4.11 · A blind isometric test.

Let Q be a linear isometric embedding into a finite-dimensional space Y which it does not fill. There is a linear map on Y whose largest gain is one, although it vanishes on every test vector Qx.

Checked inline · 4. The scale on which to compare errors · PDF code p. 28 · EPUB c4.xhtml · [C26.cfBlindTest](C26.lean#L1653)

```lean
theorem cfBlindTest [FiniteDimensional ℝ Y] (Q : X →ₗᵢ[ℝ] Y)
    (miss : ¬Function.Surjective Q) :
    ∃ T : Y →ₗ[ℝ] Y, (∀ y, ‖T y‖ ≤ ‖y‖) ∧ (∀ x, T (Q x) = 0) ∧
      ∃ y, ‖y‖ = 1 ∧ T y = y
```

- Checked inside [C26.cfBlindTest / hole](C26.lean#L1659) · `: ∃ z, z ∉ R`
- Checked inside [C26.cfBlindTest / hw](C26.lean#L1664) · `: w ∈ R.orthogonal`
- Checked inside [C26.cfBlindTest / nz](C26.lean#L1666) · `: w ≠ 0`

## Theorem 4.12 · One threshold for three tests.

Let H be symmetric on a real finite-dimensional space and let e be nonnegative. The following conditions are equivalent. The absolute quadratic value at each x is at most e times its squared length. Each eigenvalue has absolute value at most e. The output length at each x is at most e times its length.

Checked inline · 4. The scale on which to compare errors · PDF code p. 29 · EPUB c4.xhtml · [C26.cfBandTest](C26.lean#L1703)

```lean
theorem cfBandTest (H : X →ₗ[ℝ] X) (h : H.IsSymmetric)
    {e : ℝ} (he : 0 ≤ e) :
    let quad := ∀ x, |⟪x,H x⟫_ℝ| ≤ e * ‖x‖^2
    let band := ∀ i, |h.eigenvalues rfl i| ≤ e
    let gain := ∀ x, ‖H x‖ ≤ e * ‖x‖
    (quad ↔ band) ∧ (quad ↔ gain)
```

- Checked inside [C26.cfBandTest / test](C26.lean#L1711) · `: quad → band`
- Checked inside [C26.cfBandTest / a](C26.lean#L1713) · `:= q (b i)`
- Checked inside [C26.cfBandTest / eig](C26.lean#L1714) · `: H (b i) = h.eigenvalues rfl i • b i`
- Checked inside [C26.cfBandTest / estimate](C26.lean#L1719) · `: band → gain`
- Checked inside [C26.cfBandTest / eig](C26.lean#L1726) · `: H (b i) = h.eigenvalues rfl i • b i`
- Checked inside [C26.cfBandTest / low](C26.lean#L1729) · `:= (sq_le_sq₀ (abs_nonneg _) he).mpr (bound i)`
- Checked inside [C26.cfBandTest / last](C26.lean#L1732) · `: gain → quad`

## Theorem 4.13 · Certifying every sketched vector.

Let Q be an isometry onto the subspace under study, let S be a sketch with finite-dimensional output and write B for the composition SQ. Form H by subtracting the identity from B∗B. The relative squared length error on the range of Q is at most e exactly when H has gain at most e, for any nonnegative e.

Checked inline · 4. The scale on which to compare errors · PDF code p. 30 · EPUB c4.xhtml · [C26.cfCompressedGram](C26.lean#L1748)

```lean
theorem cfCompressedGram [FiniteDimensional ℝ Z]
    (Q : X →ₗᵢ[ℝ] Y) (S : Y →ₗ[ℝ] Z) {e : ℝ} (he : 0 ≤ e) :
    let B := S ∘ₗ Q.toLinearMap
    let H := (LinearMap.adjoint B ∘ₗ B) - LinearMap.id
    H.IsSymmetric ∧ (∀ x, ⟪x,H x⟫_ℝ = ‖S (Q x)‖^2 - ‖Q x‖^2) ∧
    ((∀ y ∈ Q.toLinearMap.range, |‖S y‖^2 - ‖y‖^2| ≤ e * ‖y‖^2) ↔
      ∀ x, ‖H x‖ ≤ e * ‖x‖)
```

- Checked inside [C26.cfCompressedGram / sym](C26.lean#L1756) · `: H.IsSymmetric`
- Checked inside [C26.cfCompressedGram / eq](C26.lean#L1758) · `(x) : ⟪x,H x⟫_ℝ = ‖S (Q x)‖^2 - ‖Q x‖^2`

## Corollary 4.14 · A convenient sufficient test.

If the sum of the squared entries of H in orthonormal coordinates is at most e², with e nonnegative, the gain of H is at most e. A symmetric H then passes the quadratic test as well.

Checked inline · 4. The scale on which to compare errors · PDF code p. 30 · EPUB c4.xhtml · [C26.cfEnergySuffices](C26.lean#L1787)

```lean
theorem cfEnergySuffices {X ι : Type}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [Fintype ι]
    (H : X →ₗ[ℝ] X) (b : OrthonormalBasis ι ℝ X)
    {e : ℝ} (he : 0 ≤ e)
    (low : (∑ j, ∑ i, ⟪b i,H (b j)⟫_ℝ^2) ≤ e^2) :
    (∀ x, ‖H x‖ ≤ e * ‖x‖) ∧
    (H.IsSymmetric → ∀ x, |⟪x,H x⟫_ℝ| ≤ e * ‖x‖^2) ∧
    (∀ x y : ℝ, x^2+y^2 = 1 → (1*x+0*y)^2+(0*x+1*y)^2 = 1) ∧
    (1 : ℝ)^2+0^2+0^2+1^2 > 1^2
```

- Checked inside [C26.cfEnergySuffices / bound](C26.lean#L1798) · `: H.singularValues 0 ≤ e`
- Checked inside [C26.cfEnergySuffices / gain](C26.lean#L1805) · `(x)`

## Exercise 4.15 · From covariance to a measurement. ★★

Suppose the coordinates of a random probe are square integrable, their means vanish and the covariance matrix is the identity. Prove the rectangular energy identity under precisely these assumptions.

Checked inline · 4. The scale on which to compare errors · PDF code p. 30 · EPUB c4.xhtml · [C26.cfCenteredProbe](C26.lean#L1820)

```lean
theorem cfCenteredProbe {ι J Ω : Type}
    [Fintype ι] [DecidableEq ι] [Fintype J] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (B : Matrix J ι ℝ) (g : Ω → ι → ℝ)
    (sq : ∀ i, MemLp (fun ω => g ω i) 2 μ)
    (mean : ∀ i, (∫ ω, g ω i ∂μ) = 0)
    (cov : ∀ i j, covariance (fun ω => g ω i) (fun ω => g ω j) μ =
      if i = j then 1 else 0) :
    let E := fun ω => ∑ r, (∑ i, B r i * g ω i)^2
    Integrable E μ ∧ (∫ ω, E ω ∂μ) = ∑ r, ∑ i, (B r i)^2
```


## Proposition 5.1 · One exception per axis.

On three coordinates each fixed axis is kept in exactly two of the three erasures. The axis indexed by the erased coordinate is never kept.

Checked inline · 5. A guarantee with the quantifiers in order · PDF code p. 31 · EPUB c5.xhtml · [C26.cfAdaptive](C26.lean#L1864)

```lean
theorem cfAdaptive (i : Nat) (h : i < 3) :
    cfKeeps 0 i + cfKeeps 1 i + cfKeeps 2 i = 2 ∧
    cfKeeps i i = 0
```

- Checked inside [C26.cfAdaptive / u](C26.lean#L1867) · `: i = 0 ∨ i = 1 ∨ i = 2`

## Exercise 5.2 · Translate a design requirement. ★★

What is the largest allowed squared distortion if the displayed condition number estimate is required to be at most two? Check a rational distortion p/q with q positive and p below q.

Checked inline · 5. A guarantee with the quantifiers in order · PDF code p. 32 · EPUB c5.xhtml · [C26.cfCondition](C26.lean#L1884)

```lean
theorem cfCondition (p q : Nat) (h : p < q) :
    q+p ≤ 4*(q-p) ↔ 5*p ≤ 3*q
```


## Lemma 5.3 · The polarization budget.

Suppose signed errors a and b of two squared norms are bounded in absolute value by p and q respectively. If p+q = 4e and a−b = 4h then h lies between −e and e.

Checked inline · 5. A guarantee with the quantifiers in order · PDF code p. 32 · EPUB c5.xhtml · [C26.cfPolar](C26.lean#L1900)

```lean
theorem cfPolar (a b p q e h : Int)
    (ha : -p ≤ a ∧ a ≤ p) (hb : -q ≤ b ∧ b ≤ q)
    (sum : p+q = 4*e) (diff : a-b = 4*h) :
    -e ≤ h ∧ h ≤ e
```


## Exercise 5.4 · A test set too small. ★★

Send both coordinate unit vectors of a plane to the scalar one. Verify that the lengths of those two vectors are preserved. Which vector detects a rank failure? Explain the role of a mixed term.

Checked inline · 5. A guarantee with the quantifiers in order · PDF code p. 32 · EPUB c5.xhtml · [C26.cfAxesOnly](C26.lean#L1915)

```lean
theorem cfAxesOnly :
    (1+0 : Int)^2 = 1 ∧ (0+1 : Int)^2 = 1 ∧
    (1+(-1) : Int)^2 = 0 ∧ (1 : Int)^2+(-1)^2 = 2
```


## Lemma 5.5 · Reserve the extra dimensions in advance.

Let X be finite dimensional. If the dimension of W is at most r and r is at most the dimension of X, some r-dimensional subspace contains W.

Checked inline · 5. A guarantee with the quantifiers in order · PDF code p. 33 · EPUB c5.xhtml · [C26.cfExtendSpace](C26.lean#L1946)

```lean
theorem cfExtendSpace [FiniteDimensional ℝ X]
    (W : Submodule ℝ X) (r : ℕ) (lo : Module.finrank ℝ W ≤ r)
    (hi : r ≤ Module.finrank ℝ X) :
    ∃ V : Submodule ℝ X, W ≤ V ∧ Module.finrank ℝ V = r
```

- Checked inside [C26.cfExtendSpace / hole](C26.lean#L1961) · `: ∃ v, v ∉ U`
- Checked inside [C26.cfExtendSpace / top](C26.lean#L1963) · `: U = ⊤`

## Theorem 5.6 · A smaller space inherits the same risk.

Suppose each fixed space of dimension r has failure probability at most δ. If r does not exceed the ambient dimension then each fixed W of dimension at most r has failure probability at most δ.

Checked inline · 5. A guarantee with the quantifiers in order · PDF code p. 33 · EPUB c5.xhtml · [C26.cfFixedSpace](C26.lean#L1979)

```lean
theorem cfFixedSpace [FiniteDimensional ℝ X]
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (S : Ω → X →ₗ[ℝ] Y) (ε : ℝ) (δ : ℝ≥0∞) (r : ℕ)
    (hi : r ≤ Module.finrank ℝ X)
    (risk : ∀ V : Submodule ℝ X, Module.finrank ℝ V = r →
      μ {ω | ¬ cfBandOn (S ω) V ε} ≤ δ)
    (W : Submodule ℝ X) (lo : Module.finrank ℝ W ≤ r) :
    μ {ω | ¬ cfBandOn (S ω) W ε} ≤ δ
```


## Lemma 5.7 · The four units of squared length.

Suppose Band holds on W. For unit vectors u and v in W the change in their real inner product has absolute value at most ε.

Checked inline · 5. A guarantee with the quantifiers in order · PDF code p. 33 · EPUB c5.xhtml · [C26.cfUnitPair](C26.lean#L1999)

```lean
theorem cfUnitPair {S : X →ₗ[ℝ] Y} {W : Submodule ℝ X} {ε : ℝ}
    (band : cfBandOn S W ε) {u v : X} (hu : u ∈ W) (hv : v ∈ W)
    (a : ‖u‖ = 1) (b : ‖v‖ = 1) :
    |⟪S u,S v⟫_ℝ - ⟪u,v⟫_ℝ| ≤ ε
```

- Checked inside [C26.cfUnitPair / plus](C26.lean#L2003) · `:= band _ (W.add_mem hu hv)`
- Checked inside [C26.cfUnitPair / minus](C26.lean#L2004) · `:= band _ (W.sub_mem hu hv)`

## Theorem 5.8 · Restore the scale.

Under the same band condition, the inner product error for arbitrary x and y in W is at most ε times the product of their lengths.

Checked inline · 5. A guarantee with the quantifiers in order · PDF code p. 34 · EPUB c5.xhtml · [C26.cfArbitraryPair](C26.lean#L2017)

```lean
theorem cfArbitraryPair {S : X →ₗ[ℝ] Y} {W : Submodule ℝ X} {ε : ℝ}
    (band : cfBandOn S W ε) {x y : X} (hx : x ∈ W) (hy : y ∈ W) :
    |⟪S x,S y⟫_ℝ - ⟪x,y⟫_ℝ| ≤ ε * (‖x‖ * ‖y‖)
```

- Checked inside [C26.cfArbitraryPair / hu](C26.lean#L2026) · `: u ∈ W`
- Checked inside [C26.cfArbitraryPair / hv](C26.lean#L2027) · `: v ∈ W`
- Checked inside [C26.cfArbitraryPair / h](C26.lean#L2028) · `:= cfUnitPair band hu hv (NormedSpace.norm_normalize a) (NormedSpace.norm_normalize b)`
- Checked inside [C26.cfArbitraryPair / pos](C26.lean#L2030) · `: 0 ≤ ‖x‖ * ‖y‖`
- Checked inside [C26.cfArbitraryPair / scale](C26.lean#L2031) · `: ∀ r s : ℝ, ⟪S (r • u),S (s • v)⟫_ℝ - ⟪r • u,s • v⟫_ℝ = (⟪S u,S v⟫_ℝ - ⟪u,v⟫_ℝ) * (r*s)`
- Checked inside [C26.cfArbitraryPair / eq](C26.lean#L2038) · `:= scale ‖x‖ ‖y‖`

## Exercise 5.9 · Two choices made after the draw. ★★★

Two routines see the same sketch and the same random tape. They return vectors x and y that always lie in a fixed W. If Band fails on W with probability at most δ, bound the probability that the absolute inner product error strictly exceeds ε times the product of the two lengths. May the routines communicate?

Checked inline · 5. A guarantee with the quantifiers in order · PDF code p. 34 · EPUB c5.xhtml · [C26.cfAdaptivePair](C26.lean#L2053)

```lean
theorem cfAdaptivePair {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Ω → X →ₗ[ℝ] Y)
    (W : Submodule ℝ X) (ε : ℝ) (δ : ℝ≥0∞)
    (risk : μ {ω | ¬ cfBandOn (S ω) W ε} ≤ δ)
    (x y : Ω → X) (hx : ∀ ω, x ω ∈ W) (hy : ∀ ω, y ω ∈ W) :
    μ {ω | ε * (‖x ω‖ * ‖y ω‖) <
      |⟪S ω (x ω),S ω (y ω)⟫_ℝ - ⟪x ω,y ω⟫_ℝ|} ≤ δ
```


## Theorem 5.10 · A ratio for any two unit inputs.

Suppose Band holds on W with 0 ≤ ε < 1. For any two unit vectors u and v in W, the length of Sv is positive and the ratio of the length of Su to that of Sv is at most √((1+ε)/(1−ε)).

Checked inline · 5. A guarantee with the quantifiers in order · PDF code p. 35 · EPUB c5.xhtml · [C26.cfPairRatio](C26.lean#L2082)

```lean
theorem cfPairRatio {S : X →ₗ[ℝ] Y} {W : Submodule ℝ X} {ε : ℝ}
    (pos : 0 ≤ ε) (lt : ε < 1) (band : cfBandOn S W ε)
    {u v : X} (hu : u ∈ W) (hv : v ∈ W)
    (a : ‖u‖ = 1) (b : ‖v‖ = 1) :
    0 < ‖S v‖ ∧ ‖S u‖ / ‖S v‖ ≤ Real.sqrt ((1+ε)/(1-ε))
```

- Checked inside [C26.cfPairRatio / up](C26.lean#L2087) · `:= (band u hu).2`
- Checked inside [C26.cfPairRatio / lo](C26.lean#L2088) · `:= (band v hv).1`
- Checked inside [C26.cfPairRatio / hp](C26.lean#L2091) · `:= sub_pos.mpr lt`
- Checked inside [C26.cfPairRatio / hsq](C26.lean#L2092) · `:= hp.trans_le lo`
- Checked inside [C26.cfPairRatio / plus](C26.lean#L2093) · `: 0 ≤ 1+ε`

## Corollary 5.11 · The real cutoff.

For distortion below one, the sufficient condition number estimate is at most two exactly when ε is at most three fifths.

Checked inline · 5. A guarantee with the quantifiers in order · PDF code p. 35 · EPUB c5.xhtml · [C26.cfRootCutoff](C26.lean#L2106)

```lean
theorem cfRootCutoff {ε : ℝ} (lt : ε < 1) :
    Real.sqrt ((1+ε)/(1-ε)) ≤ 2 ↔ ε ≤ 3/5
```


## Proposition 5.12 · A direction lost by every short map.

Suppose X and Y are finite dimensional and W has larger dimension than Y. For each linear S from X to Y there is a nonzero vector of W mapped to zero.

Checked inline · 5. A guarantee with the quantifiers in order · PDF code p. 35 · EPUB c5.xhtml · [C26.cfLostAfterDraw](C26.lean#L2122)

```lean
theorem cfLostAfterDraw [FiniteDimensional ℝ X]
    [FiniteDimensional ℝ Y] (W : Submodule ℝ X)
    (small : Module.finrank ℝ Y < Module.finrank ℝ W)
    (S : X →ₗ[ℝ] Y) : ∃ w ∈ W, w ≠ 0 ∧ S w = 0
```

- Checked inside [C26.cfLostAfterDraw / collision](C26.lean#L2127) · `: ∃ x y : W, T x = T y ∧ x ≠ y`
- Checked inside [C26.cfLostAfterDraw / inj](C26.lean#L2129) · `: Function.Injective T`

## Exercise 5.13 · More than one protected axis. ★★★

Let P be a fixed subset of n coordinate indices. Delete one coordinate uniformly at random. Count the choices for which all axes in P survive. For n positive find the probability of simultaneous success. Compare the result for a singleton with the rule that chooses the deleted axis after observing the deletion.

Checked inline · 5. A guarantee with the quantifiers in order · PDF code p. 35 · EPUB c5.xhtml · [C26.cfProtectedLabels](C26.lean#L2147)

```lean
theorem cfProtectedLabels {n : ℕ} (hn : 0 < n) (P : Finset (Fin n)) :
    let safe := Finset.univ.filter (fun i : Fin n => i ∉ P)
    safe.card = n-P.card ∧
    (safe.card : ℝ) / n = 1 - (P.card : ℝ) / n ∧
    (∀ i : Fin n, ((Finset.univ.filter
      (fun j : Fin n => j ∉ ({i} : Finset (Fin n)))).card : ℝ) / n =
        1 - 1/(n : ℝ)) ∧
    (Finset.univ.filter
      (fun j : Fin n => j ∉ ({j} : Finset (Fin n)))) = ∅
```

- Checked inside [C26.cfProtectedLabels / count](C26.lean#L2157) · `(Q : Finset (Fin n)) : (Finset.univ.filter (fun j : Fin n => j ∉ Q)).card = n-Q.card`
- Checked inside [C26.cfProtectedLabels / eq](C26.lean#L2159) · `: Finset.univ.filter (fun j : Fin n => j ∉ Q) = Finset.univ \ Q`
- Checked inside [C26.cfProtectedLabels / prob](C26.lean#L2163) · `(Q : Finset (Fin n)) : ((Finset.univ.filter (fun j : Fin n => j ∉ Q)).card : ℝ) / n = 1 - (Q.card : ℝ) / n`
- Checked inside [C26.cfProtectedLabels / bound](C26.lean#L2166) · `: Q.card ≤ n`
- Checked inside [C26.cfProtectedLabels / np](C26.lean#L2167) · `: (n : ℝ) ≠ 0`

## Lemma 5.14 · Two inputs, one operator bound.

Let H be a bounded linear operator on a real inner product space, with operator norm at most ε. For any u and v, the absolute value of the inner product of u with Hv is at most ε‖u‖‖v‖.

Checked inline · 5. A guarantee with the quantifiers in order · PDF code p. 36 · EPUB c5.xhtml · [C26.cfBilinearFromNorm](C26.lean#L2188)

```lean
theorem cfBilinearFromNorm {X : Type} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (H : X →L[ℝ] X) (u v : X)
    {ε : ℝ} (bound : ‖H‖ ≤ ε) :
    |⟪u,H v⟫_ℝ| ≤ ε * ‖u‖ * ‖v‖
```


## Counterexample 5.15 · Same certificate, opposite answers.

For any ε strictly between three fifths and one, the same squared-length band on the plane admits both a map with gain ratio one and a map with gain ratio greater than two.

Checked inline · 5. A guarantee with the quantifiers in order · PDF code p. 36 · EPUB c5.xhtml · [C26.cfLooseBand](C26.lean#L2216)

```lean
theorem cfLooseBand {ε : ℝ} (large : 3/5 < ε) (small : ε < 1) :
    let a := Real.sqrt (1+ε)
    let b := Real.sqrt (1-ε)
    let band := fun p q : ℝ => ∀ x y : ℝ,
      (1-ε)*(x^2+y^2) ≤ (p*x)^2+(q*y)^2 ∧
        (p*x)^2+(q*y)^2 ≤ (1+ε)*(x^2+y^2)
    band 1 1 ∧ band a b ∧ (1:ℝ)/1 = 1 ∧ 0 < b ∧ 2 < a/b
```

- Checked inside [C26.cfLooseBand / he](C26.lean#L2224) · `: 0 < ε`
- Checked inside [C26.cfLooseBand / hb](C26.lean#L2225) · `: 0 < b`
- Checked inside [C26.cfLooseBand / ha](C26.lean#L2226) · `: 0 ≤ a`
- Checked inside [C26.cfLooseBand / ea](C26.lean#L2227) · `: a^2 = 1+ε`
- Checked inside [C26.cfLooseBand / eb](C26.lean#L2228) · `: b^2 = 1-ε`

## Theorem 6.1 · Exact solve transfer.

Suppose the original and compressed losses at two candidates satisfy their bands with distortion p/q, and the second compressed loss is at most the first. Then the second original loss times q−p is bounded by the first times q+p.

Checked inline · 6. Embed the residual family · PDF code p. 37 · EPUB c6.xhtml · [C26.cfTransfer](C26.lean#L2272)

```lean
theorem cfTransfer (p q f g u v : Nat)
    (h : cfBand p q f g) (j : cfBand p q u v)
    (better : v ≤ g) : (q-p)*u ≤ (q+p)*f :=
  Nat.le_trans j.1 (Nat.le_trans (Nat.mul_le_mul_left q better) h.2)
```


## Exercise 6.2 · Buy a ten percent residual guarantee. ★★

Find the largest embedding distortion that suffices in this comparison to bound the residual norm ratio by 11/10. Interpret the answer for a consistent system.

Checked inline · 6. Embed the residual family · PDF code p. 37 · EPUB c6.xhtml · [C26.cfTenPercent](C26.lean#L2286)

```lean
theorem cfTenPercent (p q : Nat) (h : p < q) :
    100*(q+p) ≤ 121*(q-p) ↔ 221*p ≤ 21*q
```


## Example 6.3 · Arbitrarily large original loss.

On integer inputs the sketch in this example fixes the first axis and annihilates the residual at x equal to M. For any nonnegative integer budget K, setting M equal to K+1 gives original loss greater than K.

Checked inline · 6. Embed the residual family · PDF code p. 38 · EPUB c6.xhtml · [C26.cfBadResponse](C26.lean#L2300)

```lean
theorem cfBadResponse (x : Int) (K : Nat) :
    x+(K : Int)*0 = x ∧
    ((K : Int)+1) + ((K : Int)+1)*(-1) = 0 ∧
    K < (K+1)^2+1
```


## Exercise 6.4 · Allocate an additive tolerance. ★★

Take ε equal to one fifth and τ equal to zero. The optimum original loss is fifty. Find the largest integer η allowed by the displayed upper estimate if it must imply an original loss of at most eighty without any rounding.

Checked inline · 6. Embed the residual family · PDF code p. 38 · EPUB c6.xhtml · [C26.cfTolerance](C26.lean#L2324)

```lean
theorem cfTolerance (eta : Nat) :
    6*50+5*eta ≤ 4*80 ↔ eta ≤ 4
```


## Lemma 6.5 · Every candidate is covered.

The residual b−Ax belongs to the augmented space for every x.

Checked inline · 6. Embed the residual family · PDF code p. 39 · EPUB c6.xhtml · [C26.cfResidualIn](C26.lean#L2353)

```lean
theorem cfResidualIn (A : X →ₗ[ℝ] Y) (b : Y) (x : X) :
    b - A x ∈ cfAugmented A b
```


## Theorem 6.6 · A comparison with any reference fit.

Suppose the augmented space satisfies Band. Suppose the compressed squared loss of x is at most c times that of z plus η, where c is nonnegative. Then the original squared loss of x times 1−ε is at most the original squared loss of z times c(1+ε) plus η.

Checked inline · 6. Embed the residual family · PDF code p. 39 · EPUB c6.xhtml · [C26.cfAnyReference](C26.lean#L2368)

```lean
theorem cfAnyReference (A : X →ₗ[ℝ] Y) (S : Y →ₗ[ℝ] Z)
    (b : Y) (x z : X) {ε c η : ℝ} (hc : 0 ≤ c)
    (band : cfBandOn S (cfAugmented A b) ε)
    (stop : ‖S (b - A x)‖^2 ≤ c * ‖S (b - A z)‖^2 + η) :
    (1-ε)*‖b - A x‖^2 ≤ c*((1+ε)*‖b - A z‖^2) + η
```

- Checked inside [C26.cfAnyReference / lo](C26.lean#L2373) · `:= (band _ (cfResidualIn A b x)).1`
- Checked inside [C26.cfAnyReference / hi](C26.lean#L2374) · `:= (band _ (cfResidualIn A b z)).2`
- Checked inside [C26.cfAnyReference / scale](C26.lean#L2375) · `:= mul_le_mul_of_nonneg_left hi hc`

## Corollary 6.7 · Comparing two random iterates.

Let x and z be any functions of the outcome. Suppose their compressed losses pass the preceding comparison for every outcome. The outer probability of a strict violation of the original comparison is at most the outer probability of failure on the augmented space.

Checked inline · 6. Embed the residual family · PDF code p. 39 · EPUB c6.xhtml · [C26.cfRandomReference](C26.lean#L2385)

```lean
theorem cfRandomReference {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : X →ₗ[ℝ] Y) (b : Y)
    (S : Ω → Y →ₗ[ℝ] Z) (x z : Ω → X)
    (ε c η : ℝ) (hc : 0 ≤ c)
    (stop : ∀ ω, ‖S ω (b - A (x ω))‖^2 ≤
      c * ‖S ω (b - A (z ω))‖^2 + η) :
    μ {ω | c*((1+ε)*‖b - A (z ω)‖^2) + η <
      (1-ε)*‖b - A (x ω)‖^2} ≤
      μ {ω | ¬ cfBandOn (S ω) (cfAugmented A b) ε}
```


## Exercise 6.8 · A certificate at zero loss. ★★

Assume ε is strictly below one and the augmented band holds. A competitor z fits b exactly and x has compressed loss no larger than that of z. Prove Ax = b without assuming A injective.

Checked inline · 6. Embed the residual family · PDF code p. 39 · EPUB c6.xhtml · [C26.cfExactResponse](C26.lean#L2408)

```lean
theorem cfExactResponse (A : X →ₗ[ℝ] Y) (S : Y →ₗ[ℝ] Z)
    (b : Y) (x z : X) {ε : ℝ} (he : ε < 1)
    (band : cfBandOn S (cfAugmented A b) ε) (hz : A z = b)
    (stop : ‖S (b - A x)‖^2 ≤ ‖S (b - A z)‖^2) : A x = b
```

- Checked inside [C26.cfExactResponse / h](C26.lean#L2412) · `:= cfAnyReference A S b x z (η := 0) (show (0 : ℝ) ≤ 1 by norm_num) band (by simpa using stop)`

## Proposition 6.9 · The precise dimension of the residual span.

Let the data space be finite dimensional. If b lies in the range of A, the augmented space equals that range. Otherwise the augmented space has dimension one more than the rank of A.

Checked inline · 6. Embed the residual family · PDF code p. 40 · EPUB c6.xhtml · [C26.cfAugmentedSize](C26.lean#L2439)

```lean
theorem cfAugmentedSize [FiniteDimensional ℝ Y]
    (A : X →ₗ[ℝ] Y) (b : Y) :
    (b ∈ A.range → cfAugmented A b = A.range) ∧
    (b ∉ A.range → Module.finrank ℝ (cfAugmented A b) =
      Module.finrank ℝ A.range + 1)
```


## Lemma 6.10 · A lower band preserves the kernel.

If the squared lower bound on the range of A has a positive factor, then S composed with A has the same kernel as A.

Checked inline · 6. Embed the residual family · PDF code p. 40 · EPUB c6.xhtml · [C26.cfKernelFromLower](C26.lean#L2458)

```lean
theorem cfKernelFromLower (A : X →ₗ[ℝ] Y) (S : Y →ₗ[ℝ] Z)
    {a : ℝ} (pos : 0 < a)
    (low : ∀ y ∈ A.range, a * ‖y‖^2 ≤ ‖S y‖^2) :
    (S ∘ₗ A).ker = A.ker
```

- Checked inside [C26.cfKernelFromLower / h](C26.lean#L2466) · `:= low (A x) ⟨x,rfl⟩`

## Exercise 6.11 · The solution set survives. ★★★

Suppose Az = b and the two kernels of Lemma 6.10 agree. Show that every x solves the original equation exactly when it solves the compressed equation. Do you need to embed an extra direction for this conclusion?

Checked inline · 6. Embed the residual family · PDF code p. 40 · EPUB c6.xhtml · [C26.cfSameSolutions](C26.lean#L2482)

```lean
theorem cfSameSolutions (A : X →ₗ[ℝ] Y) (S : Y →ₗ[ℝ] Z)
    {b : Y} {z : X} (fit : A z = b)
    (same : (S ∘ₗ A).ker = A.ker) (x : X) :
    S (A x) = S b ↔ A x = b
```

- Checked inside [C26.cfSameSolutions / membership](C26.lean#L2486) · `: x-z ∈ (S ∘ₗ A).ker ↔ x-z ∈ A.ker`

## Proposition 6.12 · A checkable stopping rule.

Suppose a compressed objective G has a certified lower bound b for every coefficient vector. If G at a candidate z is at most cb+η, with c nonnegative, then the candidate satisfies the comparison G(z) ≤ cG(x)+η against every reference x.

Checked inline · 6. Embed the residual family · PDF code p. 41 · EPUB c6.xhtml · [C26.cfStopFromLower](C26.lean#L2504)

```lean
theorem cfStopFromLower {X : Type} (G : X → ℝ) (z : X)
    {b c η : ℝ} (hc : 0 ≤ c) (lower : ∀ x, b ≤ G x)
    (stop : G z ≤ c*b+η) : ∀ x, G z ≤ c*G x+η
```


## Exercise 6.13 · Two identical iterates. ★

Fit a single coefficient x using the column (1,0) and response (0,h). Give two successive iterates with zero step and an arbitrarily large gap in squared loss. Can step length alone certify a fixed additive tolerance for all iterative methods?

Checked inline · 6. Embed the residual family · PDF code p. 41 · EPUB c6.xhtml · [C26.cfStalledFit](C26.lean#L2519)

```lean
theorem cfStalledFit (h D : ℝ) (hd : 0 ≤ D) :
    let G := fun x : ℝ => x^2+h^2
    let x := D+1
    (∀ y, G 0 ≤ G y) ∧ |x-x| = 0 ∧ D < G x-G 0
```


## Example 6.14 · A small additive error with a large relative cost.

Fix any positive allowance η and desired excess factor K > 0. For the same design one can choose a response with strictly positive optimal loss and a candidate using exactly η of the allowance whose loss exceeds (1+K) times the optimum.

Checked inline · 6. Embed the residual family · PDF code p. 41 · EPUB c6.xhtml · [C26.cfAdditiveRatio](C26.lean#L2538)

```lean
theorem cfAdditiveRatio (η K : ℝ) (he : 0 < η) (hk : 0 < K) :
    let h := Real.sqrt (η/(K+1))
    let x := Real.sqrt η
    let G := fun y : ℝ => y^2+h^2
    0 < G 0 ∧ (∀ y, G 0 ≤ G y) ∧ G x = G 0+η ∧
      G x / G 0 = K+2 ∧ (1+K)*G 0 < G x
```

- Checked inside [C26.cfAdditiveRatio / hh](C26.lean#L2545) · `: h^2 = η/(K+1)`
- Checked inside [C26.cfAdditiveRatio / hx](C26.lean#L2546) · `: x^2 = η`
- Checked inside [C26.cfAdditiveRatio / zero](C26.lean#L2547) · `: G 0 = η/(K+1)`
- Checked inside [C26.cfAdditiveRatio / z](C26.lean#L2548) · `: 0 < G 0`
- Checked inside [C26.cfAdditiveRatio / ratio](C26.lean#L2549) · `: G x = (K+2)*G 0`
- Checked inside [C26.cfAdditiveRatio / p](C26.lean#L2553) · `: 0 < K+1`

## Theorem 7.1 · A second-order budget.

Write U for prediction error squared and E for optimal loss. Given q²U ≤ p²(U+E) with p ≤ q, the total loss U+E times q²−p² is at most q²E.

Checked inline · 7. The angle that improves the loss bound · PDF code p. 42 · EPUB c7.xhtml · [C26.cfAngle](C26.lean#L2589)

```lean
theorem cfAngle (p q U E : Nat) (le : p ≤ q)
    (h : q^2*U ≤ p^2*(U+E)) :
    (q^2-p^2)*(U+E) ≤ q^2*E
```

- Checked inside [C26.cfAngle / t](C26.lean#L2592) · `:= Nat.pow_le_pow_left le 2`
- Checked inside [C26.cfAngle / s](C26.lean#L2593) · `:= Nat.mul_le_mul_right (U+E) t`

## Exercise 7.2 · Compare sketch sizes. ★★★

For a squared loss factor of 101/100, find the largest distortion allowed by the sharper result and by the comparison in Chapter 6. Compare dimensions for a sketch whose row bound is proportional to the inverse squared distortion.

Checked inline · 7. The angle that improves the loss bound · PDF code p. 42 · EPUB c7.xhtml · [C26.cfPrecision](C26.lean#L2607)

```lean
theorem cfPrecision (p q : Nat) (le : p < q) :
    (100*q^2 ≤ 101*(q^2-p^2) ↔ 101*p^2 ≤ q^2) ∧
    (100*(q+p) ≤ 101*(q-p) ↔ 201*p ≤ q) ∧
    201^2 = 400*101+1
```

- Checked inside [C26.cfPrecision / a](C26.lean#L2611) · `:= Nat.pow_le_pow_left (Nat.le_of_lt le) 2`

## Proposition 7.3 · An extremal metric.

The symmetric matrix with rows (−9,12) and (12,9) multiplies every squared length by 225.

Checked inline · 7. The angle that improves the loss bound · PDF code p. 43 · EPUB c7.xhtml · [C26.cfMetric](C26.lean#L2626)

```lean
theorem cfMetric (x y : Int) :
    (-9*x+12*y)^2 + (12*x+9*y)^2 = 225*(x^2+y^2)
```


## Exercise 7.4 · Construct a family of equality cases. ★★★★

Replace 3,4,5 by positive lengths a,b,c satisfying a²+b² = c². Guess a symmetric matrix which, divided by c², has eigenvalues 1 plus or minus a/c and produces coefficient a/b.

Checked inline · 7. The angle that improves the loss bound · PDF code p. 43 · EPUB c7.xhtml · [C26.cfTriple](C26.lean#L2639)

```lean
theorem cfTriple (a b c x y : Int) (h : a^2+b^2 = c^2) :
    (-a^2*x+a*b*y)^2+(a*b*x+a^2*y)^2 =
    a^2*c^2*(x^2+y^2)
```


## Lemma 7.5 · The missing angle controls the fitted error.

Let u and e lie in a space satisfying Band. Assume u is perpendicular to e and Su is perpendicular to S(u−e). Then the length of u is at most ε times the length of u−e, provided ε is nonnegative.

Checked inline · 7. The angle that improves the loss bound · PDF code p. 43 · EPUB c7.xhtml · [C26.cfAngleFromBand](C26.lean#L2663)

```lean
theorem cfAngleFromBand {W : Submodule ℝ Y} {S : Y →ₗ[ℝ] Z}
    {ε : ℝ} (pos : 0 ≤ ε) (band : cfBandOn S W ε)
    {u e : Y} (hu : u ∈ W) (he : e ∈ W)
    (old : ⟪u,e⟫_ℝ = 0) (new : ⟪S u,S (u-e)⟫_ℝ = 0) :
    ‖u‖ ≤ ε*‖u-e‖
```

- Checked inside [C26.cfAngleFromBand / change](C26.lean#L2671) · `:= cfArbitraryPair band hu (W.sub_mem hu he)`

## Theorem 7.6 · A sharp transfer without inverses.

Under the same hypotheses the squared length of u−e multiplied by 1−ε² is at most the squared length of e.

Checked inline · 7. The angle that improves the loss bound · PDF code p. 43 · EPUB c7.xhtml · [C26.cfLossFromBand](C26.lean#L2684)

```lean
theorem cfLossFromBand {W : Submodule ℝ Y} {S : Y →ₗ[ℝ] Z}
    {ε : ℝ} (pos : 0 ≤ ε) (band : cfBandOn S W ε)
    {u e : Y} (hu : u ∈ W) (he : e ∈ W)
    (old : ⟪u,e⟫_ℝ = 0) (new : ⟪S u,S (u-e)⟫_ℝ = 0) :
    (1-ε^2)*‖u-e‖^2 ≤ ‖e‖^2
```

- Checked inside [C26.cfLossFromBand / h](C26.lean#L2689) · `:= cfAngleFromBand pos band hu he old new`
- Checked inside [C26.cfLossFromBand / bound](C26.lean#L2690) · `:= pow_le_pow_left₀ (norm_nonneg _) h 2`
- Checked inside [C26.cfLossFromBand / pyth](C26.lean#L2692) · `:= norm_sub_sq_real u e`

## Lemma 7.7 · Test a minimizing residual in any fitted direction.

In finite dimensions let x minimize the squared length of b−Ax. For every coefficient change h, the vector Ah is perpendicular to b−Ax.

Checked inline · 7. The angle that improves the loss bound · PDF code p. 44 · EPUB c7.xhtml · [C26.cfPerpOfMinimum](C26.lean#L2718)

```lean
theorem cfPerpOfMinimum (A : X →ₗ[ℝ] Y) (b : Y) (x : X)
    (best : ∀ z, ‖b-A x‖^2 ≤ ‖b-A z‖^2) (h : X) :
    ⟪A h,b-A x⟫_ℝ = 0
```

- Checked inside [C26.cfPerpOfMinimum / fit](C26.lean#L2721) · `:= ((cfOptimalProjection A b).2 x).1.mp best`

## Theorem 7.8 · A loss bound for the actual minimizers.

Fix a design A, response b and sketch S in finite dimensions. Let x minimize original squared loss and let z minimize compressed squared loss. If the augmented space satisfies Band with ε nonnegative, the original loss at z times 1−ε² is at most the original loss at x.

Checked inline · 7. The angle that improves the loss bound · PDF code p. 44 · EPUB c7.xhtml · [C26.cfSharpMinima](C26.lean#L2733)

```lean
theorem cfSharpMinima (A : X →ₗ[ℝ] Y) (S : Y →ₗ[ℝ] Z)
    (b : Y) (x z : X) {ε : ℝ} (pos : 0 ≤ ε)
    (band : cfBandOn S (cfAugmented A b) ε)
    (best : ∀ t, ‖b-A x‖^2 ≤ ‖b-A t‖^2)
    (small : ∀ t, ‖S b-S (A z)‖^2 ≤ ‖S b-S (A t)‖^2) :
    (1-ε^2)*‖b-A z‖^2 ≤ ‖b-A x‖^2
```

- Checked inside [C26.cfSharpMinima / hu](C26.lean#L2741) · `: u ∈ cfAugmented A b`
- Checked inside [C26.cfSharpMinima / he](C26.lean#L2743) · `: e ∈ cfAugmented A b`
- Checked inside [C26.cfSharpMinima / old](C26.lean#L2744) · `: ⟪u,e⟫_ℝ = 0`
- Checked inside [C26.cfSharpMinima / cut](C26.lean#L2745) · `: ⟪S u,S b-S (A z)⟫_ℝ = 0`
- Checked inside [C26.cfSharpMinima / diff](C26.lean#L2747) · `: u-e = -(b-A z)`
- Checked inside [C26.cfSharpMinima / new](C26.lean#L2750) · `: ⟪S u,S (u-e)⟫_ℝ = 0`
- Checked inside [C26.cfSharpMinima / h](C26.lean#L2752) · `:= cfLossFromBand pos band hu he old new`

## Corollary 7.9 · One probability budget for every optimum.

Choose a fixed A and b. Let the random map satisfy the dimension r guarantee of Theorem 5.6 at risk δ. Suppose r lies between the dimension of the augmented space and that of the data space, and 0 ≤ ε < 1. With outer failure probability at most δ, every compressed minimizer has original loss at most 1/(1−ε²) times the loss of any original minimizer.

Checked inline · 7. The angle that improves the loss bound · PDF code p. 44 · EPUB c7.xhtml · [C26.cfUniformMinima](C26.lean#L2763)

```lean
theorem cfUniformMinima {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : X →ₗ[ℝ] Y) (b : Y)
    (S : Ω → Y →ₗ[ℝ] Z) {ε : ℝ} (pos : 0 ≤ ε) (lt : ε < 1)
    (δ : ℝ≥0∞) (r : ℕ)
    (lo : Module.finrank ℝ (cfAugmented A b) ≤ r)
    (hi : r ≤ Module.finrank ℝ Y)
    (risk : ∀ V : Submodule ℝ Y, Module.finrank ℝ V = r →
      μ {ω | ¬ cfBandOn (S ω) V ε} ≤ δ) :
    μ {ω | ∃ x z : X,
      (∀ t, ‖b-A x‖^2 ≤ ‖b-A t‖^2) ∧
      (∀ t, ‖S ω b-S ω (A z)‖^2 ≤ ‖S ω b-S ω (A t)‖^2) ∧
      ‖b-A x‖^2 / (1-ε^2) < ‖b-A z‖^2} ≤ δ
```

- Checked inside [C26.cfUniformMinima / p](C26.lean#L2778) · `: 0 < 1-ε^2`
- Checked inside [C26.cfUniformMinima / h](C26.lean#L2779) · `:= (div_lt_iff₀ p).mp bad`

## Proposition 7.10 · Linear and quadratic excess.

Assume 0 ≤ ε ≤ 1/2. Subtract one from each of the two loss factors. For the comparison in Chapter 6 the result lies between 2ε and 4ε. For the angle argument it lies between ε² and 4ε²/3.

Checked inline · 7. The angle that improves the loss bound · PDF code p. 45 · EPUB c7.xhtml · [C26.cfTwoExcesses](C26.lean#L2796)

```lean
theorem cfTwoExcesses (ε : ℝ) (he : 0 ≤ ε) (cap : ε ≤ 1/2) :
    let a := (1+ε)/(1-ε)-1
    let b := 1/(1-ε^2)-1
    (2*ε ≤ a ∧ a ≤ 4*ε) ∧ (ε^2 ≤ b ∧ b ≤ 4*ε^2/3)
```

- Checked inside [C26.cfTwoExcesses / p](C26.lean#L2801) · `: 0 < 1-ε`
- Checked inside [C26.cfTwoExcesses / u](C26.lean#L2802) · `: ε^2 ≤ 1/4`
- Checked inside [C26.cfTwoExcesses / q](C26.lean#L2803) · `: 0 < 1-ε^2`
- Checked inside [C26.cfTwoExcesses / first](C26.lean#L2804) · `: a = 2*ε/(1-ε)`
- Checked inside [C26.cfTwoExcesses / second](C26.lean#L2808) · `: b = ε^2/(1-ε^2)`
- Checked inside [C26.cfTwoExcesses / z](C26.lean#L2813) · `:= sq_nonneg ε`
- Checked inside [C26.cfTwoExcesses / r](C26.lean#L2814) · `:= mul_le_mul_of_nonneg_left u z`

## Exercise 7.11 · Build the extremal sketch by hand. ★★★

For the matrix G of this chapter with rows (16,12)/25 and (12,34)/25, check its action on the orthogonal directions (2,−1) and (1,2). Construct a real symmetric square root and check it on an arbitrary input.

Checked inline · 7. The angle that improves the loss bound · PDF code p. 45 · EPUB c7.xhtml · [C26.cfExtremalRoot](C26.lean#L2828)

```lean
theorem cfExtremalRoot (x y : ℝ) :
    let G := fun a b : ℝ => ((16*a+12*b)/25,(12*a+34*b)/25)
    let t := Real.sqrt 10 / 25
    let S := fun a b : ℝ => (t*(6*a+2*b),t*(2*a+9*b))
    G 2 (-1) = (2/5*2,2/5*(-1)) ∧ G 1 2 = (8/5*1,8/5*2) ∧
    S (S x y).1 (S x y).2 = G x y
```

- Checked inside [C26.cfExtremalRoot / h](C26.lean#L2836) · `: t^2 = 10/625`

## Lemma 8.1 · Four places and two labels.

For a two-coordinate vector the sum of fourth powers over all sign choices is four times the sum of the two fourth powers and six mixed products.

Checked inline · 8. A sketch made of fair signs · PDF code p. 46 · EPUB c8.xhtml · [C26.cfFourth](C26.lean#L2874)

```lean
theorem cfFourth (x y : Int) :
    2*(x+y)^4+2*(x-y)^4 = 4*(x^4+y^4+6*x^2*y^2)
```


## Exercise 8.2 · Check the variance failure. ★★

Compute the second moment and the variance of the squared row output in the dependent experiment. Does the independent upper bound still hold?

Checked inline · 8. A sketch made of fair signs · PDF code p. 47 · EPUB c8.xhtml · [C26.cfDependent](C26.lean#L2890)

```lean
theorem cfDependent :
    2*4^2 = 8*4 ∧ 2*4^4 = 8*64 ∧
    64-4^2 = 48 ∧ 2*4^2 < 48
```


## Proposition 8.3 · Averaging a variance bound.

Suppose the variance V of the sum is at most m times a common bound B, and the variance W of the average satisfies m²W = V. For positive m the inequality mW ≤ B follows.

Checked inline · 8. A sketch made of fair signs · PDF code p. 47 · EPUB c8.xhtml · [C26.cfAverage](C26.lean#L2905)

```lean
theorem cfAverage (m V W B : Nat) (h : 0 < m)
    (s : V ≤ m*B) (g : m^2*W = V) : m*W ≤ B
```


## Exercise 8.4 · Reuse one row. ★★★

Let x have two unit entries. Use one sign row and copy it m times before scaling. For which m does the estimated squared norm lie within one half of its true value with positive probability?

Checked inline · 8. A sketch made of fair signs · PDF code p. 47 · EPUB c8.xhtml · [C26.cfRepeat](C26.lean#L2920)

```lean
theorem cfRepeat (m : Nat) (h : 0 < m) :
    ¬ (m ≤ 0 ∧ 0 ≤ 3*m) ∧ ¬ (m ≤ 4*m ∧ 4*m ≤ 3*m)
```


## Lemma 8.5 · One fair coordinate.

A real sign with probabilities one half at one and minus one is integrable. Its mean is zero, its square is integrable and its second moment is one.

Checked inline · 8. A sketch made of fair signs · PDF code p. 48 · EPUB c8.xhtml · [C26.cfFairCoordinate](C26.lean#L2943)

```lean
theorem cfFairCoordinate (S : Ω → ℝ)
    (law : HasLaw S (bernoulliMeasure 1 (-1) cfFairHalf) μ) :
    Integrable S μ ∧ (∫ ω, S ω ∂μ) = 0 ∧
    Integrable (fun ω => S ω * S ω) μ ∧
    (∫ ω, S ω * S ω ∂μ) = 1
```

- Checked inside [C26.cfFairCoordinate / hf](C26.lean#L2949) · `:= integrable_bernoulliMeasure (1 : ℝ) (-1) cfFairHalf f`

## Theorem 8.6 · A row made from pairs.

Let the signs of one row be fair and pairwise independent. For a fixed finite vector a, the squared signed sum is integrable and its expectation equals the sum of the squares of the coordinates of a.

Checked inline · 8. A sketch made of fair signs · PDF code p. 48 · EPUB c8.xhtml · [C26.cfTwoWiseEnergy](C26.lean#L2965)

```lean
theorem cfTwoWiseEnergy (S : ι → Ω → ℝ)
    (law : ∀ i, HasLaw (S i) (bernoulliMeasure 1 (-1) cfFairHalf) μ)
    (pairs : Pairwise fun i j => IndepFun (S i) (S j) μ) (a : ι → ℝ) :
    Integrable (fun ω => (∑ i, a i * S i ω)^2) μ ∧
    (∫ ω, (∑ i, a i * S i ω)^2 ∂μ) = ∑ i, (a i)^2
```

- Checked inside [C26.cfTwoWiseEnergy / one](C26.lean#L2970) · `:= fun i => cfFairCoordinate (S i) (law i)`
- Checked inside [C26.cfTwoWiseEnergy / terms](C26.lean#L2971) · `(i j : ι) : Integrable (fun ω => S i ω * S j ω) μ`
- Checked inside [C26.cfTwoWiseEnergy / cov](C26.lean#L2976) · `(i j : ι) : (∫ ω, S i ω * S j ω ∂μ) = if i = j then 1 else 0`

## Exercise 8.7 · Can a biased generator spoil one axis? ★

Fix one label k. Suppose every coordinate of a outside k is zero. Determine the squared signed sum for any assignment of signs. Allow the assignment to be selected after seeing a.

Checked inline · 8. A sketch made of fair signs · PDF code p. 48 · EPUB c8.xhtml · [C26.cfAxisExact](C26.lean#L2999)

```lean
omit [DecidableEq ι] in
theorem cfAxisExact (k : ι) (a s : ι → ℝ)
    (axis : ∀ i, i ≠ k → a i = 0) (sign : ∀ i, s i = 1 ∨ s i = -1) :
    (∑ i, a i * s i)^2 = ∑ i, (a i)^2
```

- Checked inside [C26.cfAxisExact / lin](C26.lean#L3002) · `: (∑ i, a i * s i) = a k * s k`
- Checked inside [C26.cfAxisExact / quad](C26.lean#L3006) · `: (∑ i, (a i)^2) = (a k)^2`

## Lemma 9.1 · Count a costly event.

For nonnegative integer certificates in a list, the count at or above a threshold times that threshold is bounded by the total.

Checked inline · 9. Buying confidence with repetitions · PDF code p. 49 · EPUB c9.xhtml · [C26.cfMarkov](C26.lean#L3041)

```lean
theorem cfMarkov (xs : List Nat) (q : Nat) :
    cfBad q xs*q ≤ xs.sum
```


## Exercise 9.2 · An explicit budget. ★★★

Use ε equal to one quarter and require failure at most one in 1024. Compare the direct second moment row count with the median construction using the displayed bound. Take the smallest odd k certified by that bound.

Checked inline · 9. Buying confidence with repetitions · PDF code p. 50 · EPUB c9.xhtml · [C26.cfRepeatBudget](C26.lean#L3065)

```lean
theorem cfRepeatBudget :
    2*16*1024 = 32768 ∧ 17*256 = 4352 ∧
    2^17*1024 = 8^9 ∧ 2^15*1024 > 8^8
```


## Proposition 9.3 · Median robustness.

In a sorted list of 2h+1 values, if the median is below the target interval then at least h+1 values lie below the lower endpoint. If the median is above the interval, at least h+1 lie above the upper endpoint. In either case at most h values can be good.

Checked inline · 9. Buying confidence with repetitions · PDF code p. 50 · EPUB c9.xhtml · [C26.cfMedian](C26.lean#L3077)

```lean
theorem cfMedian (h below above good : Nat)
    (count : below+above+good = 2*h+1)
    (bad : h+1 ≤ below ∨ h+1 ≤ above) : good ≤ h
```


## Exercise 9.4 · A failure of quadratic structure. ★★★

On a plane take the median of three readings x², y² and (x+y)². Show that this function cannot be ‖S(x,y)‖² for any fixed real linear S.

Checked inline · 9. Buying confidence with repetitions · PDF code p. 50 · EPUB c9.xhtml · [C26.cfNotLinear](C26.lean#L3096)

```lean
theorem cfNotLinear :
    cfReading 1 1 + cfReading 1 (-1) ≠
      2*(cfReading 1 0 + cfReading 0 1)
```


## Proposition 9.5 · What a ceiling costs.

Let a nonempty finite set of outcomes have nonnegative costs x. Write C for the sum of the rounded certificates. For any positive threshold q, the number of outcomes with cost at least q, multiplied by Lq, is at most C. Further, C is strictly below L times the true total plus the number of outcomes.

Checked inline · 9. Buying confidence with repetitions · PDF code p. 51 · EPUB c9.xhtml · [C26.cfCeilingCost](C26.lean#L3114)

```lean
theorem cfCeilingCost {ι : Type} [Fintype ι] [Nonempty ι]
    (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) {L q : ℝ} (hl : 0 < L)
    (hq : 0 < q) :
    let C := ∑ i, (⌈L*x i⌉₊ : ℝ)
    let A := Finset.univ.filter fun i => q ≤ x i
    (A.card : ℝ)*(L*q) ≤ C ∧
    C < L * (∑ i, x i) + Fintype.card ι ∧
    (A.card : ℝ) ≤ C / (L*q)
```

- Checked inside [C26.cfCeilingCost / lower](C26.lean#L3123) · `: (A.card : ℝ)*(L*q) ≤ C`

## Exercise 9.6 · A threshold between machine values. ★★

Use scale one and consider one outcome with cost 7/5. Mark it at threshold 4/3. Compare rounding to nearest and rounding upward. Could nearest rounding miss an exceedance at an integer threshold?

Checked inline · 9. Buying confidence with repetitions · PDF code p. 51 · EPUB c9.xhtml · [C26.cfNearestThreshold](C26.lean#L3151)

```lean
theorem cfNearestThreshold (y : ℝ) (n : ℕ) (h : (n : ℝ) ≤ y) :
    4/3 < (7/5 : ℝ) ∧ ⌊(7/5 : ℝ)+1/2⌋₊ = 1 ∧
    ⌈(7/5 : ℝ)⌉₊ = 2 ∧ n ≤ ⌊y+1/2⌋₊
```


## Corollary 9.7 · The exact repetition threshold.

Write the number of batches as 2r+1 and let δ be positive. The certificate 1/(4·2ʳ) is at most δ precisely when r is at least log(1/(4δ))/log 2. Thus for δ at least one quarter the choice r equal to zero already suffices for this certificate.

Checked inline · 9. Buying confidence with repetitions · PDF code p. 51 · EPUB c9.xhtml · [C26.cfRepeatCutoff](C26.lean#L3165)

```lean
theorem cfRepeatCutoff (r : ℕ) (δ : ℝ) (hd : 0 < δ) :
    (1 / (4 * (2 : ℝ)^r) ≤ δ ↔ Real.log (1/(4*δ)) / Real.log 2 ≤ r) ∧
    (1 / (4 * (2 : ℝ)^0) ≤ δ ↔ 1/4 ≤ δ)
```

- Checked inside [C26.cfRepeatCutoff / h2](C26.lean#L3169) · `: 0 < Real.log 2`

## Lemma 10.1 · Two tilted precisions.

With ε = p/q, the upper tilt satisfies (1−2λ)(q+p) = q and the lower tilt satisfies (1−2λ)(q−p) = q. Both tilted precisions are positive.

Checked inline · 10. A Gaussian calculation with constants · PDF code p. 52 · EPUB c10.xhtml · [C26.cfTilts](C26.lean#L3195)

```lean
theorem cfTilts (p q : Int) (h : 0 < p) (k : p < q) :
    (q+p)-p = q ∧ (q-p)-(-p) = q ∧
    0 < q+p ∧ 0 < q-p ∧ 0 < q
```


## Proposition 10.2 · A common integrand estimate.

For 0 ≤ t < 1 both integrands dominate t/2. In integer coordinates t = a/b this follows from a(b+a) ≤ 2ab and a(b−a) ≤ 2ab.

Checked inline · 10. A Gaussian calculation with constants · PDF code p. 52 · EPUB c10.xhtml · [C26.cfIntegrands](C26.lean#L3214)

```lean
theorem cfIntegrands (a b : Int) (ha : 0 ≤ a) (h : a < b) :
    a*(b+a) ≤ a*(2*b) ∧ a*(b-a) ≤ a*(2*b)
```


## Exercise 10.3 · A confidence in bits. ★★

Use the common exponent to guarantee failure at most 2 raised to −20 for one vector, with ε = 1/4. Give a sufficient integer row count using log 2 less than 7/10.

Checked inline · 10. A Gaussian calculation with constants · PDF code p. 52 · EPUB c10.xhtml · [C26.cfGaussianBudget](C26.lean#L3228)

```lean
theorem cfGaussianBudget :
    6000+4200+1470+343 > 2*6000 ∧
    10*1881 < 128*21*7 ∧ 128*21*7 ≤ 10*1882
```


## Exercise 10.4 · Spend a factor of four. ★

If ε is halved, find a row multiplier that keeps the exponent unchanged. Does the same multiplier work for the direct variance bound of Chapter 9?

Checked inline · 10. A Gaussian calculation with constants · PDF code p. 53 · EPUB c10.xhtml · [C26.cfScaling](C26.lean#L3251)

```lean
theorem cfScaling (m p q : Nat) :
    (4*m)*p^2*q^2 = m*(2*p)^2*q^2
```


## Proposition 10.5 · Tilt one normal square.

For every real t < 1/2, exp(tZ²) is integrable and its expectation is 1/√(1−2t).

Checked inline · 10. A Gaussian calculation with constants · PDF code p. 53 · EPUB c10.xhtml · [C26.cfSquareGaussian](C26.lean#L3265)

```lean
theorem cfSquareGaussian (t : ℝ) (ht : t < 1/2) :
    Integrable (fun x : ℝ => Real.exp (t*x^2)) (gaussianReal 0 1) ∧
    mgf (fun x : ℝ => x^2) (gaussianReal 0 1) t =
      (Real.sqrt (1-2*t))⁻¹
```

- Checked inside [C26.cfSquareGaussian / hb](C26.lean#L3269) · `: 0 < (1/2:ℝ)-t`
- Checked inside [C26.cfSquareGaussian / hv](C26.lean#L3270) · `: (1 : NNReal) ≠ 0`
- Checked inside [C26.cfSquareGaussian / shape](C26.lean#L3271) · `(x : ℝ) : gaussianPDFReal 0 1 x * Real.exp (t*x^2) = (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-((1/2:ℝ)-t)*x^2)`

## Proposition 10.6 · Multiply the tilted moments.

Let Z₁,…,Zₘ be independent measurable standard normal random variables on a common probability space, and let Y be the sum of their squares. For t < 1/2, exp(tY) is integrable and its expectation is (1/√(1−2t)) raised to the m-th power. An empty sum has Y=0 and gives expectation one.

Checked inline · 10. A Gaussian calculation with constants · PDF code p. 54 · EPUB c10.xhtml · [C26.cfIndependentSquares](C26.lean#L3303)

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

- Checked inside [C26.cfIndependentSquares / hX](C26.lean#L3313) · `: iIndepFun X μ`
- Checked inside [C26.cfIndependentSquares / hmeas](C26.lean#L3315) · `(i : Fin m) : Measurable (X i)`
- Checked inside [C26.cfIndependentSquares / hrow](C26.lean#L3317) · `:= cfSquareGaussian t ht`
- Checked inside [C26.cfIndependentSquares / h](C26.lean#L3324) · `(i : Fin m) : mgf (X i) μ t = (Real.sqrt (1-2*t))⁻¹`

## Lemma 10.7 · Lower bounds for the two rates.

If 0 ≤ ε < 1, then ε−log(1+ε) ≥ ε²/4 and −ε−log(1−ε) ≥ ε²/2.

Checked inline · 10. A Gaussian calculation with constants · PDF code p. 54 · EPUB c10.xhtml · [C26.cfGaussianRates](C26.lean#L3341)

```lean
theorem cfGaussianRates (e : ℝ) (he : 0 ≤ e) (hlt : e < 1) :
    e^2/4 ≤ e-Real.log (1+e) ∧
    e^2/2 ≤ -e-Real.log (1-e)
```

- Checked inside [C26.cfGaussianRates / up](C26.lean#L3344) · `(x : ℝ) (hx : x ∈ Set.uIcc 0 e) : 0 < 1+x`
- Checked inside [C26.cfGaussianRates / down](C26.lean#L3347) · `(x : ℝ) (hx : x ∈ Set.uIcc 0 e) : 0 < 1-x`
- Checked inside [C26.cfGaussianRates / iup](C26.lean#L3350) · `: IntervalIntegrable (fun x => x/(1+x)) volume 0 e`
- Checked inside [C26.cfGaussianRates / idown](C26.lean#L3354) · `: IntervalIntegrable (fun x => x/(1-x)) volume 0 e`
- Checked inside [C26.cfGaussianRates / eu](C26.lean#L3359) · `: (∫ x in 0..e, x/(1+x)) = e-Real.log (1+e)`
- Checked inside [C26.cfGaussianRates / h](C26.lean#L3360) · `:= intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => x-Real.log (1+x)) (f' := fun x => x/(1+x)) (fun x hx => by have d := ((hasDerivAt_id x).const_add 1).log (up x hx).ne' convert (hasDerivAt_id x).sub d using 1 · rfl · simp only [id_eq] field_simp [(up x hx).ne'] ring) iup`
- Checked inside [C26.cfGaussianRates / d](C26.lean#L3363) · `:= ((hasDerivAt_id x).const_add 1).log (up x hx).ne'`
- Checked inside [C26.cfGaussianRates / ed](C26.lean#L3370) · `: (∫ x in 0..e, x/(1-x)) = -e-Real.log (1-e)`
- Checked inside [C26.cfGaussianRates / h](C26.lean#L3371) · `:= intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -x-Real.log (1-x)) (f' := fun x => x/(1-x)) (fun x hx => by have d := ((hasDerivAt_id x).const_sub 1).log (down x hx).ne' convert (hasDerivAt_id x).neg.sub d using 1 · rfl · simp only [id_eq] field_simp [(down x hx).ne'] ring) idown`
- Checked inside [C26.cfGaussianRates / d](C26.lean#L3374) · `:= ((hasDerivAt_id x).const_sub 1).log (down x hx).ne'`
- Checked inside [C26.cfGaussianRates / small](C26.lean#L3383) · `:= intervalIntegral.integral_mono_on he ((continuous_id.div_const 2).intervalIntegrable 0 e) iup (fun x hx => by have hx' : x < 1 := hx.2.trans_lt hlt have hp : 0 < 1+x := by linarith [hx.1] apply (le_div_iff₀ hp).2 simp only [id_eq] nlinarith [mul_nonneg hx.1 (show 0 ≤ 1-x by linarith)])`
- Checked inside [C26.cfGaussianRates / hp](C26.lean#L3387) · `: 0 < 1+x`
- Checked inside [C26.cfGaussianRates / small](C26.lean#L3395) · `:= intervalIntegral.integral_mono_on he (continuous_id.intervalIntegrable 0 e) idown (fun x hx => by have hp : 0 < 1-x := by linarith [hx.2] apply (le_div_iff₀ hp).2 simp only [id_eq] nlinarith [sq_nonneg x])`
- Checked inside [C26.cfGaussianRates / hp](C26.lean#L3398) · `: 0 < 1-x`

## Theorem 10.8 · Two tails for normalized Gaussian energy.

With the independent normals and Y from Proposition 10.6, assume m>0 and 0<ε<1. The probability of |Y/m−1| ≥ ε is at most 2 exp(−mε²/8).

Checked inline · 10. A Gaussian calculation with constants · PDF code p. 55 · EPUB c10.xhtml · [C26.cfGaussianTail](C26.lean#L3413)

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

- Checked inside [C26.cfGaussianTail / hp](C26.lean#L3425) · `: 0 < 1+e`
- Checked inside [C26.cfGaussianTail / hn](C26.lean#L3426) · `: 0 < 1-e`
- Checked inside [C26.cfGaussianTail / mass](C26.lean#L3427) · `: 0 < (m:ℝ)`
- Checked inside [C26.cfGaussianTail / up](C26.lean#L3429) · `: 1-2*u = (1+e)⁻¹`
- Checked inside [C26.cfGaussianTail / lo](C26.lean#L3433) · `: 1-2*l = (1-e)⁻¹`
- Checked inside [C26.cfGaussianTail / ut](C26.lean#L3437) · `: u < 1/2`
- Checked inside [C26.cfGaussianTail / pos](C26.lean#L3438) · `: 0 < (1+e)⁻¹`
- Checked inside [C26.cfGaussianTail / lt](C26.lean#L3440) · `: l < 1/2`
- Checked inside [C26.cfGaussianTail / pos](C26.lean#L3441) · `: 0 < (1-e)⁻¹`
- Checked inside [C26.cfGaussianTail / zu](C26.lean#L3443) · `: 0 ≤ u`
- Checked inside [C26.cfGaussianTail / zl](C26.lean#L3445) · `: l ≤ 0`
- Checked inside [C26.cfGaussianTail / hu](C26.lean#L3447) · `:= cfIndependentSquares Z meas independent law u ut`
- Checked inside [C26.cfGaussianTail / hl](C26.lean#L3448) · `:= cfIndependentSquares Z meas independent law l lt`
- Checked inside [C26.cfGaussianTail / rate](C26.lean#L3449) · `:= cfGaussianRates e he.le hlt`
- Checked inside [C26.cfGaussianTail / gu](C26.lean#L3450) · `: cgf Y μ u = (m:ℝ)/2 * Real.log (1+e)`
- Checked inside [C26.cfGaussianTail / gl](C26.lean#L3454) · `: cgf Y μ l = (m:ℝ)/2 * Real.log (1-e)`
- Checked inside [C26.cfGaussianTail / ux](C26.lean#L3458) · `: -u*((m:ℝ)*(1+e)) = -(m:ℝ)*e/2`
- Checked inside [C26.cfGaussianTail / lx](C26.lean#L3461) · `: -l*((m:ℝ)*(1-e)) = (m:ℝ)*e/2`
- Checked inside [C26.cfGaussianTail / upper](C26.lean#L3464) · `: μ.real {ω | (m:ℝ)*(1+e) ≤ Y ω} ≤ Real.exp (-(m:ℝ)*e^2/8)`
- Checked inside [C26.cfGaussianTail / h](C26.lean#L3466) · `:= measure_ge_le_exp_cgf ((m:ℝ)*(1+e)) zu hu.1`
- Checked inside [C26.cfGaussianTail / lower](C26.lean#L3470) · `: μ.real {ω | Y ω ≤ (m:ℝ)*(1-e)} ≤ Real.exp (-(m:ℝ)*e^2/8)`
- Checked inside [C26.cfGaussianTail / h](C26.lean#L3472) · `:= measure_le_le_exp_cgf ((m:ℝ)*(1-e)) zl hl.1`
- Checked inside [C26.cfGaussianTail / event](C26.lean#L3477) · `: {ω | e ≤ |Y ω/(m:ℝ)-1|} = {ω | (m:ℝ)*(1+e) ≤ Y ω} ∪ {ω | Y ω ≤ (m:ℝ)*(1-e)}`

## Corollary 10.9 · A fixed unit vector through a Gaussian sketch.

Let the m unscaled rows be independent measurable standard Gaussian vectors in d-dimensional Euclidean space. Let x be a fixed unit vector and form S by dividing every row by √m, where m>0. If 0<ε<1, the probability of |‖Sx‖²−1| ≥ ε is at most 2 exp(−mε²/8).

Checked inline · 10. A Gaussian calculation with constants · PDF code p. 56 · EPUB c10.xhtml · [C26.cfGaussianProjection](C26.lean#L3511)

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

- Checked inside [C26.cfGaussianProjection / projected](C26.lean#L3524) · `: (stdGaussian _).map L = gaussianReal 0 1`
- Checked inside [C26.cfGaussianProjection / result](C26.lean#L3530) · `:= cfGaussianTail hm (fun i => L ∘ row i) (fun i => L.continuous.measurable.comp (meas i)) (independent.comp _ (fun _ => L.continuous.measurable)) (fun i => HasLaw.comp ⟨L.continuous.aemeasurable, projected⟩ (law i)) e he hlt`

## Lemma 10.10 · The objective per row.

In the setting of Proposition 10.6 and for t below one half, the logarithm of the moment generating function of Y minus tma equals m times L(a,t).

Checked inline · 10. A Gaussian calculation with constants · PDF code p. 56 · EPUB c10.xhtml · [C26.cfPerRowObjective](C26.lean#L3561)

```lean
theorem cfPerRowObjective {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m : ℕ} (Z : Fin m → Ω → ℝ)
    (meas : ∀ i, Measurable (Z i))
    (independent : iIndepFun Z μ)
    (law : ∀ i, HasLaw (Z i) (gaussianReal 0 1) μ)
    (a t : ℝ) (ht : t < 1/2) :
    let Y := ∑ i, (fun ω => (Z i ω)^2)
    cgf Y μ t - t*((m : ℝ)*a) = (m : ℝ)*cfLogEnvelope a t
```

- Checked inside [C26.cfPerRowObjective / hp](C26.lean#L3570) · `: 0 < 1-2*t`

## Lemma 10.11 · The cost of a mistuned weight.

Suppose a is positive and t is below one half. Put u = a(1−2t). Then twice the difference between L(a,t) and (1−a+log a)/2 is u−1−log u.

Checked inline · 10. A Gaussian calculation with constants · PDF code p. 57 · EPUB c10.xhtml · [C26.cfTiltGap](C26.lean#L3583)

```lean
theorem cfTiltGap (a t : ℝ) (ha : 0 < a) (ht : t < 1/2) :
    let u := a*(1-2*t)
    2*(cfLogEnvelope a t - (1-a+Real.log a)/2) =
      u-1-Real.log u
```

- Checked inside [C26.cfTiltGap / hp](C26.lean#L3587) · `: 0 < 1-2*t`

## Theorem 10.12 · A unique optimum.

For positive a the candidate tilt is below one half. Among all t below one half the minimum of L(a,t) is (1−a+log a)/2, attained exactly at the candidate.

Checked inline · 10. A Gaussian calculation with constants · PDF code p. 57 · EPUB c10.xhtml · [C26.cfTiltOptimal](C26.lean#L3599)

```lean
theorem cfTiltOptimal (a : ℝ) (ha : 0 < a) :
    cfBestTilt a < 1/2 ∧
    ∀ t : ℝ, t < 1/2 →
      (1-a+Real.log a)/2 ≤ cfLogEnvelope a t ∧
      (cfLogEnvelope a t = (1-a+Real.log a)/2 ↔ t = cfBestTilt a)
```

- Checked inside [C26.cfTiltOptimal / d](C26.lean#L3604) · `: 0 < 2*a`
- Checked inside [C26.cfTiltOptimal / hp](C26.lean#L3607) · `: 0 < a*(1-2*t)`
- Checked inside [C26.cfTiltOptimal / gap](C26.lean#L3608) · `:= cfTiltGap a t ha ht`
- Checked inside [C26.cfTiltOptimal / unique](C26.lean#L3610) · `: a*(1-2*t) = 1 ↔ t = cfBestTilt a`

## Exercise 10.13 · Same objective, opposite tests. ★★

For 0 < ε < 1 compute the minimizing tilts at 1+ε and 1−ε. Check that each has the sign required by the corresponding tail, and compare the two minimum values with the rate functions in Lemma 10.7.

Checked inline · 10. A Gaussian calculation with constants · PDF code p. 57 · EPUB c10.xhtml · [C26.cfBothTilts](C26.lean#L3633)

```lean
theorem cfBothTilts (ε : ℝ) (he : 0 < ε) (lt : ε < 1) :
    let p := ε/(2*(1+ε))
    let q := -ε/(2*(1-ε))
    0 < p ∧ q < 0 ∧ p < 1/2 ∧ q < 1/2 ∧
    cfLogEnvelope (1+ε) p = -(ε-Real.log (1+ε))/2 ∧
    cfLogEnvelope (1-ε) q = -(-ε-Real.log (1-ε))/2
```

- Checked inside [C26.cfBothTilts / up](C26.lean#L3640) · `: 0 < 1+ε`
- Checked inside [C26.cfBothTilts / low](C26.lean#L3641) · `: 0 < 1-ε`
- Checked inside [C26.cfBothTilts / a](C26.lean#L3642) · `: p = cfBestTilt (1+ε)`
- Checked inside [C26.cfBothTilts / b](C26.lean#L3643) · `: q = cfBestTilt (1-ε)`

## Proposition 11.1 · Count unordered pairs.

Index N locations from zero through N−1, keeping separate indices even for coincident locations. The list obtained by comparing each new location with each earlier one contains exactly the pairs (i,j) with i < j < N, without repetitions. If L is its length, then 2L+N=N². Thus the test budget before discarding zero or repeated directions is N(N−1)/2.

Checked inline · 11. How many lengths must survive? · PDF code p. 58 · EPUB c11.xhtml · [C26.cfPairsFormula](C26.lean#L3685)

```lean
theorem cfPairsFormula (n : Nat) :
    2*(cfPairs n).length+n = n^2 ∧
    (∀ i j, (i,j) ∈ cfPairs n ↔ i < j ∧ j < n) ∧
    (cfPairs n).Nodup
```

- Checked inside [C26.cfPairsFormula / newMember](C26.lean#L3694) · `(i j : Nat) : (i,j) ∈ (List.range n).map (fun v => (v,n)) ↔ i < n ∧ j = n`
- Checked inside [C26.cfPairsFormula / step](C26.lean#L3700) · `: (n+1)^2 = n^2+2*n+1`
- Checked inside [C26.cfPairsFormula / oldBound](C26.lean#L3715) · `:= ((members i j).mp hp).2`
- Checked inside [C26.cfPairsFormula / newIndex](C26.lean#L3716) · `:= ((newMember i j).mp hq).2`

## Exercise 11.2 · The vertices of a simplex. ★★

Take one hundred and one locations, ε equal to one half and δ equal to 1/100. Bound the Gaussian row count by a multiple of log 2 using a nearby power of two. Would the result compress a simplex in one hundred dimensions?

Checked inline · 11. How many lengths must survive? · PDF code p. 59 · EPUB c11.xhtml · [C26.cfSimplex](C26.lean#L3728)

```lean
theorem cfSimplex :
    101*100*100 ≤ 2^20 ∧
    32*20*7 = 10*448 ∧ 100 < 448
```


## Lemma 11.3 · A margin preserves order.

Let f and g be original squared distances and u and v their sketched squared distances. Fix 0 ≤ ε < 1. Suppose u ≤ (1+ε)f, (1−ε)g ≤ v and (1+ε)f < (1−ε)g. Then u < v. For identifying a unique nearest candidate, use the smallest original squared distance for f and apply the lemma to each competing candidate as g.

Checked inline · 11. How many lengths must survive? · PDF code p. 59 · EPUB c11.xhtml · [C26.cfMargin](C26.lean#L3755)

```lean
theorem cfMargin {K : Type} [Lean.Grind.CommRing K]
     [LE K] [LT K]
    [Std.LawfulOrderLT K] [Std.IsLinearOrder K] (e f g u v : K)
    (_he : 0 ≤ e ∧ e < 1)
    (hu : u ≤ (1+e)*f) (hv : (1-e)*g ≤ v)
    (margin : (1+e)*f < (1-e)*g) : u < v
```


## Exercise 11.4 · Clear the projection. ★★★

Let d=k+3 for a natural number k. Multiply the projector by d to obtain the matrix dI−J, where J has every entry one. Write its first two columns as lists u and v. Compute their squared lengths, the squared length of u−v and the sum of each row. By permuting indices this suffices for any one column, any two distinct columns and any row.

Checked inline · 11. How many lengths must survive? · PDF code p. 60 · EPUB c11.xhtml · [C26.cfLostDirection](C26.lean#L3775)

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

Checked inline · 11. How many lengths must survive? · PDF code p. 60 · EPUB c11.xhtml · [C26.cfFailureUnion](C26.lean#L3806)

```lean
theorem cfFailureUnion {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (events : List (Set Ω)) :
    μ (events.foldr (· ∪ ·) ∅) ≤ (events.map μ).sum
```


## Corollary 11.6 · A uniform budget for different tests.

If each event in L has measure at most p, where p is an extended nonnegative real number, then μ(U(L)) ≤ |L|p. In particular, a finite test schedule whose per-test bound is p meets any allowed failure budget δ with |L|p ≤ δ.

Checked inline · 11. How many lengths must survive? · PDF code p. 61 · EPUB c11.xhtml · [C26.cfUniformFailure](C26.lean#L3826)

```lean
theorem cfUniformFailure {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (events : List (Set Ω))
    (p δ : ENNReal) (each : ∀ s ∈ events, μ s ≤ p) :
    μ (events.foldr (· ∪ ·) ∅) ≤ (events.length : ENNReal)*p ∧
    ((events.length : ENNReal)*p ≤ δ →
      μ (events.foldr (· ∪ ·) ∅) ≤ δ)
```

- Checked inside [C26.cfUniformFailure / totals](C26.lean#L3832) · `: (events.map μ).sum ≤ (events.length : ENNReal)*p`
- Checked inside [C26.cfUniformFailure / head](C26.lean#L3837) · `:= each event (by simp)`
- Checked inside [C26.cfUniformFailure / rest](C26.lean#L3838) · `:= ih fun s hs => each s (List.mem_cons_of_mem _ hs)`
- Checked inside [C26.cfUniformFailure / union](C26.lean#L3841) · `:= le_trans (cfFailureUnion μ events) totals`

## Proposition 11.7 · Apply the budget to unordered pairs.

For N labelled locations, assign an event Aᵢⱼ to each pair i < j < N. Suppose μ(Aᵢⱼ) ≤ 2p for every such pair. Then the measure of their union is at most N(N−1)p. A coincident pair may be assigned the empty event. The bound holds for N=0 and N=1, when the union is empty.

Checked inline · 11. How many lengths must survive? · PDF code p. 61 · EPUB c11.xhtml · [C26.cfPairFailure](C26.lean#L3851)

```lean
theorem cfPairFailure {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (n : Nat)
    (failure : Nat × Nat → Set Ω) (p : ENNReal)
    (bound : ∀ i j, i < j → j < n → μ (failure (i,j)) ≤ 2*p) :
    μ (((cfPairs n).map failure).foldr (· ∪ ·) ∅) ≤
      (↑(n*(n-1)) : ENNReal)*p
```

- Checked inside [C26.cfPairFailure / each](C26.lean#L3857) · `: ∀ s ∈ (cfPairs n).map failure, μ s ≤ 2*p`
- Checked inside [C26.cfPairFailure / pair](C26.lean#L3860) · `:= (cfPairsFormula n).2.1 i j`
- Checked inside [C26.cfPairFailure / budget](C26.lean#L3863) · `:= (cfUniformFailure μ _ (2*p) 0 each).1`
- Checked inside [C26.cfPairFailure / sq](C26.lean#L3865) · `: 2*(cfPairs n).length+n = n*n`
- Checked inside [C26.cfPairFailure / count](C26.lean#L3867) · `: n*(n-1) = 2*(cfPairs n).length`

## Lemma 11.8 · Remove the unit-length restriction.

Let the m unscaled rows be independent measurable standard Gaussian vectors and let m>0. For a fixed vector v, write E(v) for the sum of its squared row readings divided by m. If 0<ε<1, the probability of |E(v)−‖v‖²| > ε‖v‖² is at most 2 exp(−mε²/8).

Checked inline · 11. How many lengths must survive? · PDF code p. 61 · EPUB c11.xhtml · [C26.cfGaussianRelative](C26.lean#L3892)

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

- Checked inside [C26.cfGaussianRelative / hu](C26.lean#L3906) · `: ‖u‖ = 1`
- Checked inside [C26.cfGaussianRelative / scale](C26.lean#L3907) · `: ‖v‖ • u = v`
- Checked inside [C26.cfGaussianRelative / energy](C26.lean#L3908) · `(ω : Ω) : cfSketchEnergy row v ω = ‖v‖^2*cfSketchEnergy row u ω`
- Checked inside [C26.cfGaussianRelative / sumEq](C26.lean#L3911) · `: (∑ i, (innerSL ℝ v (row i ω))^2) = ‖v‖^2 * (∑ i, (innerSL ℝ u (row i ω))^2)`
- Checked inside [C26.cfGaussianRelative / lin](C26.lean#L3916) · `: innerSL ℝ v (row i ω) = ‖v‖ * innerSL ℝ u (row i ω)`
- Checked inside [C26.cfGaussianRelative / cut](C26.lean#L3923) · `: {ω | e*‖v‖^2 < |cfSketchEnergy row v ω - ‖v‖^2|} ⊆ {ω | e ≤ |cfSketchEnergy row u ω - 1|}`
- Checked inside [C26.cfGaussianRelative / tail](C26.lean#L3934) · `:= cfGaussianProjection hm u hu row meas independent law e he hlt`

## Theorem 11.9 · Simultaneous preservation of a fixed data set.

Fix N labelled points before drawing the Gaussian sketch from Lemma 11.8. The probability that there exist two labels in the data set whose squared distance changes by more than ε times that distance is at most N(N−1) exp(−mε²/8). Here the relative error is measured against the original squared distance.

Checked inline · 11. How many lengths must survive? · PDF code p. 62 · EPUB c11.xhtml · [C26.cfGaussianPairs](C26.lean#L3949)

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

- Checked inside [C26.cfGaussianPairs / unionMem](C26.lean#L3964) · `(ω : Ω) (pairs : List (Nat × Nat)) : ω ∈ (pairs.map fail).foldr (· ∪ ·) ∅ ↔ ∃ ij ∈ pairs, ω ∈ fail ij`
- Checked inside [C26.cfGaussianPairs / hset](C26.lean#L3970) · `: {ω | ∃ i j, i < n ∧ j < n ∧ e*‖x i-x j‖^2 < |cfSketchEnergy row (x i-x j) ω - ‖x i-x j‖^2|} = ((cfPairs n).map fail).foldr (· ∪ ·) ∅`
- Checked inside [C26.cfGaussianPairs / flip](C26.lean#L3981) · `: x i-x j = -(x j-x i)`
- Checked inside [C26.cfGaussianPairs / eneg](C26.lean#L3982) · `(v : EuclideanSpace ℝ (Fin d)) : cfSketchEnergy row (-v) ω = cfSketchEnergy row v ω`

## Corollary 11.10 · A sufficient row count at confidence 1−δ.

Assume N≥2 and δ>0. Under the previous hypotheses, if mε²/8 ≥ log(N(N−1)/δ), then the probability that any pair fails is at most δ. In the confidence interpretation take δ<1.

Checked inline · 11. How many lengths must survive? · PDF code p. 63 · EPUB c11.xhtml · [C26.cfGaussianPairBudget](C26.lean#L4004)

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

- Checked inside [C26.cfGaussianPairBudget / h](C26.lean#L4016) · `:= cfGaussianPairs hm n row meas independent law x e he hlt`
- Checked inside [C26.cfGaussianPairBudget / hk](C26.lean#L4023) · `: 0 < k`
- Checked inside [C26.cfGaussianPairBudget / hpos](C26.lean#L4024) · `: 0 < n * (n-1)`
- Checked inside [C26.cfGaussianPairBudget / hratio](C26.lean#L4027) · `: k/δ ≤ Real.exp t`
- Checked inside [C26.cfGaussianPairBudget / expNeg](C26.lean#L4031) · `: -(m:ℝ)*e^2/8 = -t`

## Corollary 11.11 · A deterministic choice exists.

Under Corollary 11.10 with 0<δ<1, some realization of the sketch preserves every squared distance in the data set to relative error at most ε.

Checked inline · 11. How many lengths must survive? · PDF code p. 63 · EPUB c11.xhtml · [C26.cfGaussianPairsExist](C26.lean#L4049)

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

- Checked inside [C26.cfGaussianPairsExist / hF](C26.lean#L4065) · `: μ F < 1`
- Checked inside [C26.cfGaussianPairsExist / every](C26.lean#L4069) · `(ω : Ω) : ω ∈ F`

## Proposition 12.1 · A net with integer radius ratio.

For ρ equal to one quarter the ratio of outer to inner radii is nine. If the volume argument yields k times t raised to r at most (9t) raised to r for a positive t, then k ≤ 9ʳ.

Checked inline · 12. From a finite net to an entire sphere · PDF code p. 64 · EPUB c12.xhtml · [C26.cfPacking](C26.lean#L4094)

```lean
theorem cfPacking (k t r : Nat) (ht : 0 < t)
    (h : k*t^r ≤ (9*t)^r) : k ≤ 9^r
```


## Lemma 12.2 · Absorb the unknown norm.

Let D be the unknown norm, α the bound on the tested values and E the desired bound. Express the net radius as ρ=a/b with b positive and 2a<b. If bD ≤ bα+2aD and bα ≤ (b−2a)E, then D ≤ E.

Checked inline · 12. From a finite net to an entire sphere · PDF code p. 64 · EPUB c12.xhtml · [C26.cfAbsorb](C26.lean#L4109)

```lean
theorem cfAbsorb {K : Type} [Lean.Grind.CommRing K]
     [LE K] [LT K]
    [Std.LawfulOrderLT K] [Std.IsLinearOrder K]
    [Lean.Grind.OrderedRing K]
    (a b D alpha E : K) (_hb : 0 < b) (gap : 2*a < b)
    (tested : b*D ≤ b*alpha+2*a*D)
    (budget : b*alpha ≤ (b-2*a)*E) : D ≤ E
```

- Checked inside [C26.cfAbsorb / absorbed](C26.lean#L4116) · `: (b-2*a)*D ≤ b*alpha`
- Checked inside [C26.cfAbsorb / combined](C26.lean#L4117) · `: (b-2*a)*D ≤ (b-2*a)*E`
- Checked inside [C26.cfAbsorb / other](C26.lean#L4121) · `:= Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left (show E < D by grind) (show 0 < b-2*a by grind)`

## Exercise 12.3 · Include the response. ★★

A design has rank twelve. Its response is outside the column space. For ε equal to one half and δ equal to 1/64, give a sufficient row count by bounding 9 by 16 and log 2 by 7/10. Round up after the last multiplication.

Checked inline · 12. From a finite net to an entire sphere · PDF code p. 65 · EPUB c12.xhtml · [C26.cfAugmentedCount](C26.lean#L4145)

```lean
theorem cfAugmentedCount :
    9^13*128 ≤ 2^59 ∧
    10*5286 < 128*59*7 ∧ 128*59*7 ≤ 10*5287
```


## Exercise 12.4 · A tradeoff in net radius. ★★★

Compare ρ equal to one eighth with one quarter at fixed ε. Which gives the smaller coefficient of r in the sufficient Gaussian dimension, ignoring the confidence term?

Checked inline · 12. From a finite net to an entire sphere · PDF code p. 65 · EPUB c12.xhtml · [C26.cfNetChoice](C26.lean#L4159)

```lean
theorem cfNetChoice : 17^4 < 9^9 ∧ 16 < 4*9
```


## Proposition 12.5 · Volume bound for a separated set.

Let F be an r-dimensional real normed space. If ρ>0 and s is a finite set of unit vectors with d(x,y)>ρ for distinct members x and y, then |s|≤(1+2/ρ)ʳ.

Checked inline · 12. From a finite net to an entire sphere · PDF code p. 65 · EPUB c12.xhtml · [C26.cfVolumePacking](C26.lean#L4180)

```lean
theorem cfVolumePacking (s : Finset E) (ρ : ℝ) (hρ : 0 < ρ)
    (sphere : ∀ x ∈ s, ‖x‖ = 1)
    (separated : (s : Set E).Pairwise fun x y => ρ < dist x y) :
    (s.card : ℝ) ≤ (1 + 2/ρ) ^ finrank ℝ E
```

- Checked inside [C26.cfVolumePacking / ht](C26.lean#L4189) · `: 0 < t`
- Checked inside [C26.cfVolumePacking / hR](C26.lean#L4190) · `: 0 < R`
- Checked inside [C26.cfVolumePacking / disjoint](C26.lean#L4192) · `: Set.PairwiseDisjoint (s : Set E) fun x => ball x t`
- Checked inside [C26.cfVolumePacking / h](C26.lean#L4196) · `:= separated hx hy hxy`
- Checked inside [C26.cfVolumePacking / inside](C26.lean#L4200) · `: U ⊆ ball (0 : E) R`
- Checked inside [C26.cfVolumePacking / scaling](C26.lean#L4207) · `(x : E) (r : ℝ) (hr : 0 < r) : μ (ball x r) = ENNReal.ofReal (r^k) * μ (ball 0 1)`
- Checked inside [C26.cfVolumePacking / budget](C26.lean#L4210) · `: (s.card : ℝ≥0∞) * ENNReal.ofReal (t^k) * μ (ball 0 1) ≤ ENNReal.ofReal (R^k) * μ (ball 0 1)`
- Checked inside [C26.cfVolumePacking / canceled](C26.lean#L4221) · `:= (ENNReal.mul_le_mul_iff_left (measure_ball_pos μ (0 : E) zero_lt_one).ne' measure_ball_lt_top.ne).1 budget`
- Checked inside [C26.cfVolumePacking / realBudget](C26.lean#L4225) · `:= ENNReal.toReal_le_of_le_ofReal (pow_nonneg hR.le _) canceled`

## Proposition 12.6 · Build a net at a prescribed radius.

In a finite-dimensional real normed space of dimension r, let ρ>0 and let the integer N be at least (1+2/ρ)ʳ. There is a finite set of at most N unit vectors within distance ρ of every unit vector.

Checked inline · 12. From a finite net to an entire sphere · PDF code p. 66 · EPUB c12.xhtml · [C26.cfRadiusNet](C26.lean#L4245)

```lean
theorem cfRadiusNet (ρ : ℝ) (hρ : 0 < ρ) (N : ℕ)
    (size : (1 + 2/ρ)^finrank ℝ E ≤ (N : ℝ)) :
    ∃ s : Finset E, s.card ≤ N ∧
      (∀ x ∈ s, ‖x‖ = 1) ∧
      ∀ x : E, ‖x‖ = 1 → ∃ y ∈ s, dist x y ≤ ρ
```

- Checked inside [C26.cfRadiusNet / cap](C26.lean#L4254) · `(s : Finset E) (hs : onSphere s) (ha : apart s) : s.card ≤ N`
- Checked inside [C26.cfRadiusNet / h](C26.lean#L4256) · `:= (C26.cfVolumePacking s ρ hρ hs ha).trans size`
- Checked inside [C26.cfRadiusNet / extend](C26.lean#L4258) · `(fuel : ℕ) : ∀ s : Finset E, onSphere s → apart s → N < s.card + fuel → ∃ t : Finset E, t.card ≤ N ∧ onSphere t ∧ ∀ x : E, ‖x‖ = 1 → ∃ y ∈ t, dist x y ≤ ρ`
- Checked inside [C26.cfRadiusNet / fresh](C26.lean#L4272) · `: x ∉ s`
- Checked inside [C26.cfRadiusNet / bad](C26.lean#L4274) · `:= distance x mem`
- Checked inside [C26.cfRadiusNet / largerSphere](C26.lean#L4277) · `: onSphere (insert x s)`
- Checked inside [C26.cfRadiusNet / largerApart](C26.lean#L4282) · `: apart (insert x s)`

## Corollary 12.7 · The quarter-net.

A sphere of dimension parameter r as in Proposition 12.6 has a quarter-net of at most 9ʳ points.

Checked inline · 12. From a finite net to an entire sphere · PDF code p. 67 · EPUB c12.xhtml · [C26.cfQuarterNet](C26.lean#L4308)

```lean
theorem cfQuarterNet :
    ∃ s : Finset E, s.card ≤ 9 ^ finrank ℝ E ∧
      (∀ x ∈ s, ‖x‖ = 1) ∧
      ∀ x : E, ‖x‖ = 1 → ∃ y ∈ s, dist x y ≤ 1/4
```


## Lemma 12.8 · Quarter-net controls the operator norm.

In a nonzero finite-dimensional real inner-product space let T be self-adjoint. If |q(y)|≤a for each point y of a quarter-net on the unit sphere, then ‖T‖≤2a.

Checked inline · 12. From a finite net to an entire sphere · PDF code p. 67 · EPUB c12.xhtml · [C26.cfQuarterCapture](C26.lean#L4337)

```lean
theorem cfQuarterCapture [Nontrivial F] (T : F →L[ℝ] F)
    (hT : IsSelfAdjoint T)
    (s : Finset F) (unit : ∀ y ∈ s, ‖y‖ = 1)
    (cover : ∀ x : F, ‖x‖ = 1 → ∃ y ∈ s, dist x y ≤ 1/4)
    (α : ℝ) (tested : ∀ y ∈ s, |⟪T y, y⟫_ℝ| ≤ α) : ‖T‖ ≤ 2*α
```

- Checked inside [C26.cfQuarterCapture / sphereNonempty](C26.lean#L4343) · `: (sphere (0:F) 1).Nonempty`
- Checked inside [C26.cfQuarterCapture / qcont](C26.lean#L4347) · `: Continuous q`
- Checked inside [C26.cfQuarterCapture / hx](C26.lean#L4351) · `: ‖x‖ = 1`
- Checked inside [C26.cfQuarterCapture / normAt](C26.lean#L4352) · `: ‖T‖ ≤ q x`
- Checked inside [C26.cfQuarterCapture / one](C26.lean#L4363) · `: ‖u‖ = 1`
- Checked inside [C26.cfQuarterCapture / hy1](C26.lean#L4368) · `:= unit y hy`
- Checked inside [C26.cfQuarterCapture / near](C26.lean#L4369) · `: ‖x-y‖ ≤ (4:ℝ)⁻¹`
- Checked inside [C26.cfQuarterCapture / first](C26.lean#L4371) · `: |⟪T (x-y), x⟫_ℝ| ≤ ‖T‖/4`
- Checked inside [C26.cfQuarterCapture / second](C26.lean#L4378) · `: |⟪T y, x-y⟫_ℝ| ≤ ‖T‖/4`
- Checked inside [C26.cfQuarterCapture / exactDifference](C26.lean#L4387) · `: ⟪T x,x⟫_ℝ = ⟪T y,y⟫_ℝ + ⟪T (x-y),x⟫_ℝ + ⟪T y,x-y⟫_ℝ`
- Checked inside [C26.cfQuarterCapture / expand](C26.lean#L4391) · `: q x ≤ q y + |⟪T (x-y),x⟫_ℝ| + |⟪T y,x-y⟫_ℝ|`
- Checked inside [C26.cfQuarterCapture / bound](C26.lean#L4395) · `: q y ≤ α`

## Lemma 12.9 · Self-adjointness of the error operator.

For any realized rows and a linear isometry Q, the operator T defined above is self-adjoint.

Checked inline · 12. From a finite net to an entire sphere · PDF code p. 68 · EPUB c12.xhtml · [C26.cfSubspaceSelfAdjoint](C26.lean#L4418)

```lean
theorem cfSubspaceSelfAdjoint (Q : F →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (row : Fin m → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    IsSelfAdjoint (cfSubspaceError Q row ω)
```


## Lemma 12.10 · Quadratic form of the error operator.

For every v in F, ⟨Tv,v⟩=E(Qv)−‖v‖².

Checked inline · 12. From a finite net to an entire sphere · PDF code p. 69 · EPUB c12.xhtml · [C26.cfSubspaceEnergy](C26.lean#L4432)

```lean
theorem cfSubspaceEnergy (Q : F →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (row : Fin m → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) (x : F) :
    ⟪cfSubspaceError Q row ω x, x⟫_ℝ =
      cfSketchEnergy row (Q x) ω - ‖x‖^2
```


## Lemma 12.11 · Measurability of uniform failure.

If every row is measurable, the event that some v in F has |E(Qv)−‖v‖²|>ε‖v‖² is measurable.

Checked inline · 12. From a finite net to an entire sphere · PDF code p. 69 · EPUB c12.xhtml · [C26.cfSubspaceFailureMeasurable](C26.lean#L4460)

```lean
theorem cfSubspaceFailureMeasurable
    (Q : F →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (row : Fin m → Ω → EuclideanSpace ℝ (Fin d))
    (meas : ∀ i, Measurable (row i)) (e : ℝ) :
    MeasurableSet {ω | ∃ v : F,
      e*‖v‖^2 < |cfSketchEnergy row (Q v) ω - ‖v‖^2|}
```

- Checked inside [C26.cfSubspaceFailureMeasurable / cont](C26.lean#L4470) · `(v) : Continuous (test v)`
- Checked inside [C26.cfSubspaceFailureMeasurable / openCut](C26.lean#L4473) · `(v) : IsOpen (cut v)`
- Checked inside [C26.cfSubspaceFailureMeasurable / openUnion](C26.lean#L4475) · `: IsOpen (⋃ v, cut v)`
- Checked inside [C26.cfSubspaceFailureMeasurable / measured](C26.lean#L4476) · `: Measurable (fun ω i => row i ω)`

## Theorem 12.12 · One draw for the whole subspace.

Let m>0 and 0<ε<1. Under the measurable independent standard Gaussian row model of Chapter 11, the probability of any v∈F for which |E(Qv)−‖v‖²|>ε‖v‖² is at most 2·9ʳ exp(−mε²/32).

Checked inline · 12. From a finite net to an entire sphere · PDF code p. 69 · EPUB c12.xhtml · [C26.cfGaussianSubspace](C26.lean#L4492)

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

- Checked inside [C26.cfGaussianSubspace / empty](C26.lean#L4504) · `: {ω | ∃ v : F, e*‖v‖^2 < |cfSketchEnergy row (Q v) ω - ‖v‖^2|} = (∅ : Set Ω)`
- Checked inside [C26.cfGaussianSubspace / containment](C26.lean#L4515) · `: {ω | ∃ v : F, e*‖v‖^2 < |cfSketchEnergy row (Q v) ω - ‖v‖^2|} ⊆ ⋃ y ∈ s, bad y`
- Checked inside [C26.cfGaussianSubspace / good](C26.lean#L4519) · `(y) (hy : y ∈ s) : |cfSketchEnergy row (Q y) ω - ‖Q y‖^2| ≤ (e/2)*‖Q y‖^2`
- Checked inside [C26.cfGaussianSubspace / tested](C26.lean#L4525) · `(y) (hy : y ∈ s) : |⟪T y, y⟫_ℝ| ≤ e/2`
- Checked inside [C26.cfGaussianSubspace / normLe](C26.lean#L4528) · `:= cfQuarterCapture T (cfSubspaceSelfAdjoint Q row ω) s unit cover (e/2) tested`
- Checked inside [C26.cfGaussianSubspace / check](C26.lean#L4532) · `: |cfSketchEnergy row (Q v) ω - ‖v‖^2| ≤ e*‖v‖^2`
- Checked inside [C26.cfGaussianSubspace / eventBound](C26.lean#L4544) · `(y : F) : μ (bad y) ≤ 2*p`
- Checked inside [C26.cfGaussianSubspace / tail](C26.lean#L4545) · `:= cfGaussianRelative hm row meas independent law (Q y) (e/2) (by positivity) (by linarith)`
- Checked inside [C26.cfGaussianSubspace / rate](C26.lean#L4547) · `: -(m:ℝ)*(e/2)^2/8 = -(m:ℝ)*e^2/32`

## Corollary 12.13 · A sufficient row threshold for a subspace.

Under Theorem 12.12, let δ>0. If mε²/32 ≥ r log 9 + log(2/δ), the probability of uniform failure is at most δ. For a confidence statement take δ<1.

Checked inline · 12. From a finite net to an entire sphere · PDF code p. 70 · EPUB c12.xhtml · [C26.cfGaussianSubspaceBudget](C26.lean#L4566)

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

- Checked inside [C26.cfGaussianSubspaceBudget / h](C26.lean#L4577) · `:= cfGaussianSubspace hm Q row meas independent law e he hlt`
- Checked inside [C26.cfGaussianSubspaceBudget / ratio](C26.lean#L4585) · `: (9:ℝ)^k*(2/δ) ≤ Real.exp t`
- Checked inside [C26.cfGaussianSubspaceBudget / expBudget](C26.lean#L4586) · `:= Real.exp_le_exp.mpr budget`
- Checked inside [C26.cfGaussianSubspaceBudget / opp](C26.lean#L4591) · `: -(m:ℝ)*e^2/32 = -t`

## Lemma 13.1 · The discarded odd factors.

The product of the positive even integers through 2k is no larger than the factorial of 2k.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 71 · EPUB c13.xhtml · [C26.cfCosh](C26.lean#L4630)

```lean
theorem cfCosh (k : Nat) : cfEvenProd k ≤ cfFact (2*k)
```


## Proposition 13.2 · Choose the lower tilt.

Six times the expression −λε+3λ²/2 is (3λ−ε)²−ε². The minimum at λ equal to ε/3 is therefore minus ε²/6 for positive ε.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 71 · EPUB c13.xhtml · [C26.cfLowerTilt](C26.lean#L4654)

```lean
theorem cfLowerTilt (l e : Int) :
    -6*l*e+9*l^2 = (3*l-e)^2-e^2
```


## Exercise 13.3 · The sparse input test. ★★★

For x a coordinate vector, compare the true lower-tail probability with the exponential estimate proved below. Which step in the derivation loses information even about a single row?

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 71 · EPUB c13.xhtml · [C26.cfMomentLoss](C26.lean#L4667)

```lean
theorem cfMomentLoss (l : Int) :
    (2-2*l+3*l^2)-(2-2*l+l^2) = 2*l^2
```


## Exercise 13.4 · Buy a subspace guarantee. ★★

Use the net radius one quarter for a rank-eight design and no additional response direction. With ε equal to one half and δ equal to one sixteenth, certify a sufficient row count using 9 < 16 and log 2 < 7/10.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 72 · EPUB c13.xhtml · [C26.cfSignRows](C26.lean#L4680)

```lean
theorem cfSignRows :
    32*9^8 < 2^37 ∧
    3315*10 < 128*37*7 ∧ 128*37*7 ≤ 3316*10
```


## Proposition 13.5 · Integrating one sign.

For one fair sign S and real a,t, E exp(taS)=cosh(ta).

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 72 · EPUB c13.xhtml · [C26.cfFairSignMGF](C26.lean#L4704)

```lean
theorem cfFairSignMGF (S : Ω → ℝ)
    (h : HasLaw S (bernoulliMeasure 1 (-1) cfFairHalf) μ)
    (a t : ℝ) :
    mgf (fun ω => a*S ω) μ t = Real.cosh (t*a)
```

- Checked inside [C26.cfFairSignMGF / hg](C26.lean#L4709) · `: Continuous g`

## Proposition 13.6 · Multiplication of moments.

For the independent signs above, M(Z,t)=∏ cosh(txᵢ), and exp(tZ) is integrable.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 72 · EPUB c13.xhtml · [C26.cfSignLinearMGF](C26.lean#L4722)

```lean
theorem cfSignLinearMGF {n : ℕ} (S : Fin n → Ω → ℝ)
    (meas : ∀ i, Measurable (S i)) (ind : iIndepFun S μ)
    (law : ∀ i, HasLaw (S i) (bernoulliMeasure 1 (-1) cfFairHalf) μ)
    (x : Fin n → ℝ) (t : ℝ) :
    (mgf (fun ω => ∑ i, x i * S i ω) μ t =
      ∏ i, Real.cosh (t*x i)) ∧
    Integrable (fun ω => Real.exp (t*(∑ i, x i*S i ω))) μ
```

- Checked inside [C26.cfSignLinearMGF / wMeas](C26.lean#L4730) · `(i) : Measurable (W i)`
- Checked inside [C26.cfSignLinearMGF / wInd](C26.lean#L4731) · `: iIndepFun W μ`
- Checked inside [C26.cfSignLinearMGF / hprob](C26.lean#L4733) · `: IsProbabilityMeasure μ`
- Checked inside [C26.cfSignLinearMGF / expInt](C26.lean#L4734) · `(i : Fin n) : Integrable (fun ω => Real.exp (t*W i ω)) μ`
- Checked inside [C26.cfSignLinearMGF / applySum](C26.lean#L4739) · `(ω : Ω) : (∑ i, W i) ω = ∑ i, x i*S i ω`
- Checked inside [C26.cfSignLinearMGF / hInt](C26.lean#L4745) · `:= iIndepFun.integrable_exp_mul_sum (t := t) (X := W) wInd wMeas (s := Finset.univ) (fun i _ => expInt i)`

## Lemma 13.7 · A Gaussian bound on the product.

The product is at most exp(t² ∑ xᵢ²/2).

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 73 · EPUB c13.xhtml · [C26.cfSignCoshProduct](C26.lean#L4756)

```lean
theorem cfSignCoshProduct {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    (∏ i, Real.cosh (t*x i)) ≤ Real.exp (t^2*(∑ i, (x i)^2)/2)
```

- Checked inside [C26.cfSignCoshProduct / prod](C26.lean#L4759) · `(u : Finset (Fin n)) : (∏ i ∈ u, Real.cosh (t*x i)) ≤ ∏ i ∈ u, Real.exp ((t*x i)^2/2)`

## Corollary 13.8 · Two one-sided tails.

If ∑ xᵢ²=1 and a>0, then each of P(Z≥a) and P(Z≤−a) is at most exp(−a²/2).

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 73 · EPUB c13.xhtml · [C26.cfSignLinearTails](C26.lean#L4782)

```lean
theorem cfSignLinearTails {n : ℕ} (S : Fin n → Ω → ℝ)
    (meas : ∀ i, Measurable (S i)) (ind : iIndepFun S μ)
    (law : ∀ i, HasLaw (S i) (bernoulliMeasure 1 (-1) cfFairHalf) μ)
    (x : Fin n → ℝ) (unit : ∑ i, (x i)^2 = 1)
    (a : ℝ) (ha : 0 < a) :
    μ.real {ω | a ≤ ∑ i, x i*S i ω} ≤ Real.exp (-(a^2)/2) ∧
    μ.real {ω | (∑ i, x i*S i ω) ≤ -a} ≤ Real.exp (-(a^2)/2)
```

- Checked inside [C26.cfSignLinearTails / hprob](C26.lean#L4789) · `: IsProbabilityMeasure μ`
- Checked inside [C26.cfSignLinearTails / h](C26.lean#L4792) · `:= measure_ge_le_exp_mul_mgf a ha.le int`
- Checked inside [C26.cfSignLinearTails / bound](C26.lean#L4795) · `:= cfSignCoshProduct x a`
- Checked inside [C26.cfSignLinearTails / h](C26.lean#L4802) · `:= measure_le_le_exp_mul_mgf (-a) (neg_nonpos.mpr ha.le) int`
- Checked inside [C26.cfSignLinearTails / bound](C26.lean#L4805) · `:= cfSignCoshProduct x (-a)`

## Theorem 13.9 · Gaussian averaging.

Suppose Z is measurable and every real exponential tilt exp(tZ) is integrable, with E exp(tZ)≤exp(t²/2). For 0≤λ<1/2, the function exp(λZ²) is integrable and has expectation at most (1−2λ) raised to minus one half.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 73 · EPUB c13.xhtml · [C26.cfSquareFromLinear](C26.lean#L4822)

```lean
theorem cfSquareFromLinear [IsProbabilityMeasure μ] (Z : Ω → ℝ)
    (meas : Measurable Z)
    (int : ∀ t : ℝ, Integrable (fun ω => Real.exp (t*Z ω)) μ)
    (bounded : ∀ t : ℝ, mgf Z μ t ≤ Real.exp (t^2/2))
    (l : ℝ) (hl : 0 ≤ l) (hlt : l < 1/2) :
    Integrable (fun ω => Real.exp (l*(Z ω)^2)) μ ∧
      mgf (fun ω => (Z ω)^2) μ l ≤ (Real.sqrt (1-2*l))⁻¹
```

- Checked inside [C26.cfSquareFromLinear / aSq](C26.lean#L4832) · `: a^2 = 2*l`
- Checked inside [C26.cfSquareFromLinear / exponent](C26.lean#L4833) · `(z : ℝ) : (a*z)^2/2 = l*z^2`
- Checked inside [C26.cfSquareFromLinear / row](C26.lean#L4836) · `(ω : Ω) : (∫⁻ g, f ω g ∂ν) = ENNReal.ofReal (Real.exp (l*(Z ω)^2))`
- Checked inside [C26.cfSquareFromLinear / shape](C26.lean#L4838) · `(g : ℝ) : (a*g)*Z ω = (a*Z ω)*g`
- Checked inside [C26.cfSquareFromLinear / col](C26.lean#L4846) · `(g : ℝ) : (∫⁻ ω, f ω g ∂μ) ≤ ENNReal.ofReal (Real.exp (l*g^2))`
- Checked inside [C26.cfSquareFromLinear / square](C26.lean#L4854) · `:= cfSquareGaussian l hlt`
- Checked inside [C26.cfSquareFromLinear / swapped](C26.lean#L4855) · `: AEMeasurable (Function.uncurry f) (μ.prod ν)`
- Checked inside [C26.cfSquareFromLinear / hbound](C26.lean#L4859) · `: (∫⁻ ω, ENNReal.ofReal (Real.exp (l*(Z ω)^2)) ∂μ) ≤ ENNReal.ofReal ((Real.sqrt (1-2*l))⁻¹)`
- Checked inside [C26.cfSquareFromLinear / hIntegrable](C26.lean#L4871) · `: Integrable (fun ω => Real.exp (l*(Z ω)^2)) μ`

## Theorem 13.10 · Independent rows.

Let Z₁,…,Zₘ be independent measurable real row readings, each satisfying the integrability and linear moment hypotheses in the preceding theorem. Write Y=∑ Zᵢ². For 0<ε<1, P(Y≥m(1+ε))≤exp(−mε²/8).

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 74 · EPUB c13.xhtml · [C26.cfSquareSumUpper](C26.lean#L4887)

```lean
theorem cfSquareSumUpper {m : ℕ} (Z : Fin m → Ω → ℝ)
    (meas : ∀ i, Measurable (Z i)) (ind : iIndepFun Z μ)
    (int : ∀ i (t : ℝ), Integrable (fun ω => Real.exp (t*Z i ω)) μ)
    (bounded : ∀ i (t : ℝ), mgf (Z i) μ t ≤ Real.exp (t^2/2))
    (e : ℝ) (he : 0 < e) (hlt : e < 1) :
    μ.real {ω | (m:ℝ)*(1+e) ≤ ∑ i, (Z i ω)^2} ≤
      Real.exp (-(m:ℝ)*e^2/8)
```

- Checked inside [C26.cfSquareSumUpper / prob](C26.lean#L4898) · `: IsProbabilityMeasure μ`
- Checked inside [C26.cfSquareSumUpper / hX](C26.lean#L4899) · `(i) : Measurable (X i)`
- Checked inside [C26.cfSquareSumUpper / iX](C26.lean#L4900) · `: iIndepFun X μ`
- Checked inside [C26.cfSquareSumUpper / hp](C26.lean#L4902) · `: 0 < 1+e`
- Checked inside [C26.cfSquareSumUpper / up](C26.lean#L4903) · `: 1-2*u = (1+e)⁻¹`
- Checked inside [C26.cfSquareSumUpper / zu](C26.lean#L4907) · `: 0 ≤ u`
- Checked inside [C26.cfSquareSumUpper / ut](C26.lean#L4908) · `: u < 1/2`
- Checked inside [C26.cfSquareSumUpper / pos](C26.lean#L4909) · `: 0 < (1+e)⁻¹`
- Checked inside [C26.cfSquareSumUpper / ha](C26.lean#L4911) · `: 0 < a`
- Checked inside [C26.cfSquareSumUpper / rows](C26.lean#L4912) · `(i : Fin m)`
- Checked inside [C26.cfSquareSumUpper / total](C26.lean#L4914) · `: Integrable (fun ω => Real.exp (u*Y ω)) μ`
- Checked inside [C26.cfSquareSumUpper / eachNonneg](C26.lean#L4916) · `(i : Fin m) : 0 ≤ mgf (X i) μ u`
- Checked inside [C26.cfSquareSumUpper / prod](C26.lean#L4918) · `(s : Finset (Fin m)) : (∏ i ∈ s, mgf (X i) μ u) ≤ ∏ _ ∈ s, a`
- Checked inside [C26.cfSquareSumUpper / mgfLe](C26.lean#L4927) · `: mgf Y μ u ≤ a^m`
- Checked inside [C26.cfSquareSumUpper / aEq](C26.lean#L4931) · `: a^m = Real.exp ((m:ℝ)/2 * Real.log (1+e))`
- Checked inside [C26.cfSquareSumUpper / ux](C26.lean#L4937) · `: -u*((m:ℝ)*(1+e)) = -(m:ℝ)*e/2`
- Checked inside [C26.cfSquareSumUpper / evalY](C26.lean#L4940) · `(ω : Ω) : Y ω = ∑ i, (Z i ω)^2`
- Checked inside [C26.cfSquareSumUpper / t](C26.lean#L4943) · `:= measure_ge_le_exp_mul_mgf ((m:ℝ)*(1+e)) zu total`
- Checked inside [C26.cfSquareSumUpper / rate](C26.lean#L4955) · `:= (cfGaussianRates e he.le hlt).1`
- Checked inside [C26.cfSquareSumUpper / mass](C26.lean#L4956) · `: 0 ≤ (m:ℝ)`

## Corollary 13.11 · The actual fair-sign row law.

Fix a unit coefficient vector x. Within each row let entries be independent measurable fair signs. Suppose also that the row vectors are independent of one another. Then Y=∑ⱼ(∑ᵢ xᵢ Sⱼᵢ)² obeys the independent-row upper bound.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 75 · EPUB c13.xhtml · [C26.cfFairSignUpper](C26.lean#L4965)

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

- Checked inside [C26.cfFairSignUpper / zMeas](C26.lean#L4976) · `(j) : Measurable (z j)`
- Checked inside [C26.cfFairSignUpper / zInd](C26.lean#L4979) · `: iIndepFun z μ`
- Checked inside [C26.cfFairSignUpper / zInt](C26.lean#L4981) · `(j) (t : ℝ) : Integrable (fun ω => Real.exp (t*z j ω)) μ`
- Checked inside [C26.cfFairSignUpper / zBound](C26.lean#L4985) · `(j) (t : ℝ) : mgf (z j) μ t ≤ Real.exp (t^2/2)`

## Proposition 13.12 · The law of one weighted sign.

If a real random variable S is a fair sign, then aS takes each of the values a and −a with mass one half, with both masses at the same point when a=0.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 75 · EPUB c13.xhtml · [C26.cfWeightedSignLaw](C26.lean#L5014)

```lean
theorem cfWeightedSignLaw (S : Ω → ℝ)
    (hs : HasLaw S (bernoulliMeasure 1 (-1) cfFairHalf) μ) (a : ℝ) :
    HasLaw (fun ω => a*S ω)
      (bernoulliMeasure a (-a) cfFairHalf) μ
```

- Checked inside [C26.cfWeightedSignLaw / scaleMeas](C26.lean#L5018) · `: Measurable (fun x : ℝ => a*x)`
- Checked inside [C26.cfWeightedSignLaw / ht](C26.lean#L5019) · `: (bernoulliMeasure (1:ℝ) (-1) cfFairHalf).map (fun x => a*x) = bernoulliMeasure a (-a) cfFairHalf`

## Proposition 13.13 · Adding an independent weighted sign.

Let U and V be independent measurable real variables on a probability space and suppose U has the fair law at a and −a. The law of U+V is the average of the laws of a+V and −a+V.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 76 · EPUB c13.xhtml · [C26.cfSignSumLaw](C26.lean#L5038)

```lean
theorem cfSignSumLaw [IsProbabilityMeasure μ] (U V : Ω → ℝ) (a : ℝ)
    (hs : HasLaw U (bernoulliMeasure a (-a) cfFairHalf) μ)
    (uMeas : Measurable U) (vMeas : Measurable V)
    (ind : IndepFun U V μ) :
    μ.map (fun ω => U ω + V ω) =
      (1/2:ℝ≥0) • μ.map (fun ω => a+V ω) +
        (1/2:ℝ≥0) • μ.map (fun ω => -a+V ω)
```

- Checked inside [C26.cfSignSumLaw / hp](C26.lean#L5048) · `: unitInterval.toNNReal cfFairHalf = (1/2:ℝ≥0)`
- Checked inside [C26.cfSignSumLaw / hn](C26.lean#L5052) · `: unitInterval.toNNReal (unitInterval.symm cfFairHalf) = (1/2:ℝ≥0)`
- Checked inside [C26.cfSignSumLaw / plus](C26.lean#L5062) · `: Measurable (fun t : ℝ => a+t)`
- Checked inside [C26.cfSignSumLaw / minus](C26.lean#L5063) · `: Measurable (fun t : ℝ => -a+t)`

## Corollary 13.14 · The expectation recurrence.

Under the preceding hypotheses, suppose f is measurable and both f(a+V) and f(−a+V) are integrable. Then f(U+V) is integrable and its expectation is the average of the two translated expectations.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 76 · EPUB c13.xhtml · [C26.cfSignExpectation](C26.lean#L5075)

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

- Checked inside [C26.cfSignExpectation / pMeas](C26.lean#L5089) · `: Measurable P`
- Checked inside [C26.cfSignExpectation / nMeas](C26.lean#L5090) · `: Measurable N`
- Checked inside [C26.cfSignExpectation / tMeas](C26.lean#L5091) · `: Measurable T`
- Checked inside [C26.cfSignExpectation / pInt](C26.lean#L5092) · `: Integrable f (μ.map P)`
- Checked inside [C26.cfSignExpectation / nInt](C26.lean#L5095) · `: Integrable f (μ.map N)`
- Checked inside [C26.cfSignExpectation / ht](C26.lean#L5098) · `: μ.map T = (1/2:ℝ≥0) • μ.map P + (1/2:ℝ≥0) • μ.map N`

## Lemma 13.15 · A partial row is measurable.

A finite sum of measurable weighted entries on the same probability space is measurable.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 77 · EPUB c13.xhtml · [C26.cfPartialRowMeas](C26.lean#L5140)

```lean
theorem cfPartialRowMeas (s : Finset (Fin n)) :
    Measurable (cfPartialRow U s)
```

- Checked inside [C26.cfPartialRowMeas / pointwise](C26.lean#L5142) · `(ω : Ω) : cfPartialRow U s ω = ∑ i ∈ s, U i ω`

## Lemma 13.16 · Integrability on a finite row.

Let Uᵢ be independent measurable weighted signs with the fair laws at xᵢ and −xᵢ. If V is their sum over a finite set and f is measurable and real-valued, then f(V) is integrable.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 77 · EPUB c13.xhtml · [C26.cfPartialRowIntegral](C26.lean#L5155)

```lean
theorem cfPartialRowIntegral (s : Finset (Fin n))
    (f : ℝ → ℝ) (hf : Measurable f) :
    Integrable (fun ω => f (cfPartialRow U s ω)) μ
```

- Checked inside [C26.cfPartialRowIntegral / prob](C26.lean#L5159) · `: IsProbabilityMeasure μ`
- Checked inside [C26.cfPartialRowIntegral / hmeas](C26.lean#L5164) · `:= cfPartialRowMeas U meas s`
- Checked inside [C26.cfPartialRowIntegral / hiDep](C26.lean#L5165) · `: IndepFun (U i) (cfPartialRow U s) μ`
- Checked inside [C26.cfPartialRowIntegral / p](C26.lean#L5167) · `:= ih (fun t => f (x i+t)) (hf.comp (measurable_const.add measurable_id))`
- Checked inside [C26.cfPartialRowIntegral / q](C26.lean#L5169) · `:= ih (fun t => f (-x i+t)) (hf.comp (measurable_const.add measurable_id))`
- Checked inside [C26.cfPartialRowIntegral / h](C26.lean#L5171) · `:= (cfSignExpectation (U i) (cfPartialRow U s) (x i) (law i) (meas i) hmeas hiDep f hf p q).1`

## Theorem 13.17 · Second and fourth moments of a sign row.

Under the preceding hypotheses, put H=∑ xᵢ² and K=∑ xᵢ⁴ over the partial row. Its sum V satisfies E V²=H and E V⁴=3H²−2K.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 77 · EPUB c13.xhtml · [C26.cfSignRowMoments](C26.lean#L5182)

```lean
theorem cfSignRowMoments (s : Finset (Fin n)) :
    (∫ ω, (cfPartialRow U s ω)^2 ∂μ) = ∑ i ∈ s, (x i)^2 ∧
    (∫ ω, (cfPartialRow U s ω)^4 ∂μ) =
      3*(∑ i ∈ s, (x i)^2)^2 - 2*(∑ i ∈ s, (x i)^4)
```

- Checked inside [C26.cfSignRowMoments / prob](C26.lean#L5187) · `: IsProbabilityMeasure μ`
- Checked inside [C26.cfSignRowMoments / hV](C26.lean#L5193) · `:= cfPartialRowMeas U meas s`
- Checked inside [C26.cfSignRowMoments / hInd](C26.lean#L5194) · `: IndepFun (U i) V μ`
- Checked inside [C26.cfSignRowMoments / ea](C26.lean#L5196) · `(k : ℕ) : (∫ ω, (U i ω+V ω)^k ∂μ) = ∫ ω, ((a+V ω)^k + (-a+V ω)^k)/2 ∂μ`
- Checked inside [C26.cfSignRowMoments / fp](C26.lean#L5199) · `: Measurable (fun t : ℝ => t^k)`
- Checked inside [C26.cfSignRowMoments / hplus](C26.lean#L5200) · `: Integrable (fun ω => (a+V ω)^k) μ`
- Checked inside [C26.cfSignRowMoments / hminus](C26.lean#L5203) · `: Integrable (fun ω => (-a+V ω)^k) μ`
- Checked inside [C26.cfSignRowMoments / p2](C26.lean#L5209) · `(ω : Ω) : ((a+V ω)^2 + (-a+V ω)^2)/2 = (V ω)^2+a^2`
- Checked inside [C26.cfSignRowMoments / p4](C26.lean#L5211) · `(ω : Ω) : ((a+V ω)^4 + (-a+V ω)^4)/2 = (V ω)^4 + 6*a^2*(V ω)^2 + a^4`
- Checked inside [C26.cfSignRowMoments / e2](C26.lean#L5213) · `: Integrable (fun ω => (V ω)^2) μ`
- Checked inside [C26.cfSignRowMoments / e4](C26.lean#L5216) · `: Integrable (fun ω => (V ω)^4) μ`
- Checked inside [C26.cfSignRowMoments / one](C26.lean#L5219) · `: μ.real Set.univ = 1`
- Checked inside [C26.cfSignRowMoments / mid](C26.lean#L5229) · `: Integrable (fun ω => 6*a^2*(V ω)^2) μ`
- Checked inside [C26.cfSignRowMoments / upper](C26.lean#L5231) · `: Integrable (fun ω => (V ω)^4 + 6*a^2*(V ω)^2) μ`

## Lemma 13.18 · A quadratic bound for a negative exponential.

For u≥0, exp(−u)≤1−u+u²/2.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 78 · EPUB c13.xhtml · [C26.cfNegativeExpQuadratic](C26.lean#L5253)

```lean
theorem cfNegativeExpQuadratic (u : ℝ) (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1-u+u^2/2
```

- Checked inside [C26.cfNegativeExpQuadratic / hp](C26.lean#L5255) · `: 0 ≤ 1-u+u^2/2`
- Checked inside [C26.cfNegativeExpQuadratic / h](C26.lean#L5256) · `:= mul_le_mul_of_nonneg_left (Real.quadratic_le_exp_of_nonneg hu) hp`
- Checked inside [C26.cfNegativeExpQuadratic / hprod](C26.lean#L5258) · `: (1-u+u^2/2)*(1+u+u^2/2) = 1+u^4/4`

## Proposition 13.19 · The negative square tilt.

Let Z be measurable on a probability space, with integrable second and fourth powers, E Z²=1 and E Z⁴≤3. For λ≥0, exp(−λZ²) is integrable and has expectation at most exp(−λ+3λ²/2).

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 78 · EPUB c13.xhtml · [C26.cfNegativeSquareTilt](C26.lean#L5270)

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

- Checked inside [C26.cfNegativeSquareTilt / bnd](C26.lean#L5280) · `(ω) : F ω ≤ 1`
- Checked inside [C26.cfNegativeSquareTilt / fInt](C26.lean#L5284) · `: Integrable F μ`
- Checked inside [C26.cfNegativeSquareTilt / gInt](C26.lean#L5289) · `: Integrable G μ`
- Checked inside [C26.cfNegativeSquareTilt / tangent](C26.lean#L5292) · `(ω) : F ω ≤ G ω`
- Checked inside [C26.cfNegativeSquareTilt / z](C26.lean#L5293) · `:= cfNegativeExpQuadratic (l*(Z ω)^2) (by positivity)`
- Checked inside [C26.cfNegativeSquareTilt / one](C26.lean#L5302) · `: μ.real Set.univ = 1`
- Checked inside [C26.cfNegativeSquareTilt / p2](C26.lean#L5303) · `: Integrable (fun ω => l*(Z ω)^2) μ`
- Checked inside [C26.cfNegativeSquareTilt / p4](C26.lean#L5304) · `: Integrable (fun ω => (l^2/2)*(Z ω)^4) μ`
- Checked inside [C26.cfNegativeSquareTilt / p](C26.lean#L5306) · `: Integrable (fun ω => 1-l*(Z ω)^2) μ`
- Checked inside [C26.cfNegativeSquareTilt / h](C26.lean#L5315) · `:= Real.add_one_le_exp (-l+3*l^2/2)`

## Theorem 13.20 · Independent readings with a negative tilt.

Suppose m independent measurable readings each satisfy the moment and integrability hypotheses of the preceding proposition. If Y is the sum of their squares and ε>0, then P(Y≤m(1−ε))≤exp(−mε²/6).

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 79 · EPUB c13.xhtml · [C26.cfIndependentSignLower](C26.lean#L5324)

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

- Checked inside [C26.cfIndependentSignLower / hl](C26.lean#L5337) · `: 0 ≤ l`
- Checked inside [C26.cfIndependentSignLower / prob](C26.lean#L5338) · `: IsProbabilityMeasure μ`
- Checked inside [C26.cfIndependentSignLower / hX](C26.lean#L5339) · `(i) : Measurable (X i)`
- Checked inside [C26.cfIndependentSignLower / iX](C26.lean#L5340) · `: iIndepFun X μ`
- Checked inside [C26.cfIndependentSignLower / tilted](C26.lean#L5342) · `(i : Fin m)`
- Checked inside [C26.cfIndependentSignLower / eInt](C26.lean#L5345) · `(i : Fin m) : Integrable (fun ω => Real.exp (-l*X i ω)) μ`
- Checked inside [C26.cfIndependentSignLower / total](C26.lean#L5348) · `: Integrable (fun ω => Real.exp (-l*Y ω)) μ`
- Checked inside [C26.cfIndependentSignLower / eachNonneg](C26.lean#L5350) · `(i : Fin m) : 0 ≤ mgf (X i) μ (-l)`
- Checked inside [C26.cfIndependentSignLower / prod](C26.lean#L5352) · `(s : Finset (Fin m)) : (∏ i ∈ s, mgf (X i) μ (-l)) ≤ ∏ _ ∈ s, Real.exp b`
- Checked inside [C26.cfIndependentSignLower / mgfLe](C26.lean#L5362) · `: mgf Y μ (-l) ≤ Real.exp ((m:ℝ)*b)`
- Checked inside [C26.cfIndependentSignLower / evalY](C26.lean#L5366) · `(ω : Ω) : Y ω = ∑ i, (Z i ω)^2`
- Checked inside [C26.cfIndependentSignLower / bound](C26.lean#L5369) · `:= measure_le_le_exp_mul_mgf ((m:ℝ)*(1-e)) (neg_nonpos.mpr hl) total`

## Corollary 13.21 · The lower tail for fair-sign rows.

Fix a unit coefficient vector x. Let signs be independent within each row, with fair marginal laws, and suppose the row vectors are independent of one another. If Y is the sum of the squared row readings and ε>0, then P(Y≤m(1−ε))≤exp(−mε²/6).

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 80 · EPUB c13.xhtml · [C26.cfFairSignLower](C26.lean#L5388)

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

- Checked inside [C26.cfFairSignLower / wMeas](C26.lean#L5400) · `(j i) : Measurable (W j i)`
- Checked inside [C26.cfFairSignLower / wInd](C26.lean#L5401) · `(j) : iIndepFun (W j) μ`
- Checked inside [C26.cfFairSignLower / wLaw](C26.lean#L5403) · `(j i) : HasLaw (W j i) (bernoulliMeasure (x i) (-x i) cfFairHalf) μ`
- Checked inside [C26.cfFairSignLower / eZ](C26.lean#L5406) · `(j ω) : Z j ω = ∑ i, x i*S j ω i`
- Checked inside [C26.cfFairSignLower / zMeas](C26.lean#L5408) · `(j) : Measurable (Z j)`
- Checked inside [C26.cfFairSignLower / zInd](C26.lean#L5410) · `: iIndepFun Z μ`
- Checked inside [C26.cfFairSignLower / eq](C26.lean#L5411) · `: Z = (fun j ω => ∑ i, x i*S j ω i)`
- Checked inside [C26.cfFairSignLower / zInt](C26.lean#L5415) · `(j) (k : ℕ) : Integrable (fun ω => (Z j ω)^k) μ`
- Checked inside [C26.cfFairSignLower / zMom](C26.lean#L5418) · `(j)`
- Checked inside [C26.cfFairSignLower / zTwo](C26.lean#L5420) · `(j) : (∫ ω, (Z j ω)^2 ∂μ) = 1`
- Checked inside [C26.cfFairSignLower / zFour](C26.lean#L5422) · `(j) : (∫ ω, (Z j ω)^4 ∂μ) ≤ 3`
- Checked inside [C26.cfFairSignLower / p](C26.lean#L5425) · `: 0 ≤ ∑ i, (x i)^4`

## Corollary 13.22 · The inclusive two-sided estimate.

In the fair-sign row model, for m>0 and 0<ε<1, the event ε≤|Y/m−1| has probability at most 2 exp(−mε²/8).

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 80 · EPUB c13.xhtml · [C26.cfFairSignTails](C26.lean#L5437)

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

- Checked inside [C26.cfFairSignTails / prob](C26.lean#L5450) · `: IsProbabilityMeasure μ`
- Checked inside [C26.cfFairSignTails / mass](C26.lean#L5451) · `: 0 < (m:ℝ)`
- Checked inside [C26.cfFairSignTails / upper](C26.lean#L5452) · `:= cfFairSignUpper S meas coord rows law x unit e he hlt`
- Checked inside [C26.cfFairSignTails / lower](C26.lean#L5453) · `:= cfFairSignLower S meas coord rows law x unit e he`
- Checked inside [C26.cfFairSignTails / lo](C26.lean#L5454) · `: Real.exp (-(m:ℝ)*e^2/6) ≤ Real.exp (-(m:ℝ)*e^2/8)`
- Checked inside [C26.cfFairSignTails / event](C26.lean#L5457) · `: {ω | e ≤ |Y ω/(m:ℝ)-1|} = {ω | (m:ℝ)*(1+e) ≤ Y ω} ∪ {ω | Y ω ≤ (m:ℝ)*(1-e)}`

## Theorem 13.23 · The quarter-net transfer.

Fix a linear isometry Q from a real r-dimensional inner-product space F into the ambient space. If a fixed ambient unit vector fails the strict energy test at tolerance ε/2 with measure at most p, then the event that some vector in F fails the strict relative energy test at tolerance ε has measure at most 9ʳp.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 81 · EPUB c13.xhtml · [C26.cfQuarterNetTransfer](C26.lean#L5494)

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

- Checked inside [C26.cfQuarterNetTransfer / empty](C26.lean#L5505) · `: {ω | ∃ v : F, e*‖v‖^2 < |cfSketchEnergy row (Q v) ω - ‖v‖^2|} = (∅ : Set Ω)`
- Checked inside [C26.cfQuarterNetTransfer / containment](C26.lean#L5515) · `: {ω | ∃ v : F, e*‖v‖^2 < |cfSketchEnergy row (Q v) ω - ‖v‖^2|} ⊆ ⋃ y ∈ s, bad y`
- Checked inside [C26.cfQuarterNetTransfer / good](C26.lean#L5520) · `(y) (hy : y ∈ s) : |cfSketchEnergy row (Q y) ω - ‖Q y‖^2| ≤ (e/2)*‖Q y‖^2`
- Checked inside [C26.cfQuarterNetTransfer / tested](C26.lean#L5526) · `(y) (hy : y ∈ s) : |⟪T y, y⟫_ℝ| ≤ e/2`
- Checked inside [C26.cfQuarterNetTransfer / normLe](C26.lean#L5529) · `:= cfQuarterCapture T (cfSubspaceSelfAdjoint Q row ω) s unit cover (e/2) tested`
- Checked inside [C26.cfQuarterNetTransfer / check](C26.lean#L5533) · `: |cfSketchEnergy row (Q v) ω - ‖v‖^2| ≤ e*‖v‖^2`
- Checked inside [C26.cfQuarterNetTransfer / eventBound](C26.lean#L5546) · `(y : F) (hy : y ∈ s) : μ (bad y) ≤ p`
- Checked inside [C26.cfQuarterNetTransfer / one](C26.lean#L5547) · `: ‖Q y‖ = 1`

## Lemma 13.24 · A single direction in Euclidean coordinates.

In the fair-sign row model, for a fixed Euclidean unit vector u, the measure of the strict energy error event ε<|E(u)−1| is at most 2 exp(−mε²/8), when m>0 and 0<ε<1.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 82 · EPUB c13.xhtml · [C26.cfSignUnitVector](C26.lean#L5564)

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

- Checked inside [C26.cfSignUnitVector / prob](C26.lean#L5576) · `: IsProbabilityMeasure μ`
- Checked inside [C26.cfSignUnitVector / unit](C26.lean#L5577) · `: ∑ i, (u i)^2 = 1`
- Checked inside [C26.cfSignUnitVector / energy](C26.lean#L5579) · `(ω : Ω) : cfSketchEnergy (fun j ω => WithLp.toLp 2 (S j ω)) u ω = (∑ j, (∑ i, u i * S j ω i)^2)/(m:ℝ)`
- Checked inside [C26.cfSignUnitVector / subset](C26.lean#L5594) · `: B ⊆ D`
- Checked inside [C26.cfSignUnitVector / tail](C26.lean#L5599) · `: μ.real D ≤ 2*Real.exp (-(m:ℝ)*e^2/8)`

## Theorem 13.25 · A fair-sign embedding of a fixed subspace.

In the preceding fair-sign model, fix an r-dimensional subspace before the draw. For m>0 and 0<ε<1, the chance that some vector violates the closed relative energy band at tolerance ε is at most 2·9ʳ exp(−mε²/32).

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 82 · EPUB c13.xhtml · [C26.cfSignEmbedding](C26.lean#L5614)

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

- Checked inside [C26.cfSignEmbedding / cut](C26.lean#L5628) · `(u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) : μ {ω | e/2 < |cfSketchEnergy (fun j ω => WithLp.toLp 2 (S j ω)) u ω - 1|} ≤ p`
- Checked inside [C26.cfSignEmbedding / h](C26.lean#L5631) · `:= cfSignUnitVector hm S meas coord rows law u hu (e/2) (by positivity) (by linarith)`
- Checked inside [C26.cfSignEmbedding / rate](C26.lean#L5633) · `: -(m:ℝ)*(e/2)^2/8 = -(m:ℝ)*e^2/32`

## Corollary 13.26 · A logarithmic row count.

With the preceding hypotheses and δ>0, if mε²/32≥r log 9+log(2/δ), the relative energy band fails with probability at most δ.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 83 · EPUB c13.xhtml · [C26.cfSignEmbeddingBudget](C26.lean#L5646)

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

- Checked inside [C26.cfSignEmbeddingBudget / ratio](C26.lean#L5667) · `: (9:ℝ)^k*(2/δ) ≤ Real.exp t`
- Checked inside [C26.cfSignEmbeddingBudget / expBudget](C26.lean#L5668) · `:= Real.exp_le_exp.mpr budget`
- Checked inside [C26.cfSignEmbeddingBudget / opp](C26.lean#L5673) · `: -(m:ℝ)*e^2/32 = -t`

## Corollary 13.27 · The eight-dimensional budget.

For a fixed eight-dimensional subspace, 3316 independent fair-sign rows suffice for tolerance one half and failure probability at most one sixteenth.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 83 · EPUB c13.xhtml · [C26.cfSign3316](C26.lean#L5691)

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

- Checked inside [C26.cfSign3316 / expGt](C26.lean#L5705) · `: (2:ℝ) < Real.exp (7/10)`
- Checked inside [C26.cfSign3316 / logTwo](C26.lean#L5709) · `: Real.log 2 < (7/10:ℝ)`
- Checked inside [C26.cfSign3316 / logNine](C26.lean#L5711) · `: Real.log 9 ≤ 4*Real.log 2`
- Checked inside [C26.cfSign3316 / h](C26.lean#L5712) · `: Real.log 9 ≤ Real.log ((2:ℝ)^4)`
- Checked inside [C26.cfSign3316 / log32](C26.lean#L5715) · `: Real.log ((2:ℝ)/(1/16)) = 5*Real.log 2`

## Lemma 13.28 · Count without enumerating arrays.

The number of sign arrays with exactly k agreements is the binomial coefficient choosing k out of m, times 2ᵐ. The conclusion includes k greater than m, when this count is zero.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 84 · EPUB c13.xhtml · [C26.cfAgreementCount](C26.lean#L5773)

```lean
theorem cfAgreementCount (m k : ℕ) :
    (Finset.univ.filter fun u : Fin m → Bool × Bool =>
      (cfAgreeing u).card = k).card = m.choose k * 2^m
```

- Checked inside [C26.cfAgreementCount / enc](C26.lean#L5778) · `: (Finset.univ.filter fun u : Fin m → Bool × Bool => (cfAgreeing u).card = k).card = (sets ×ˢ cols).card`

## Proposition 13.29 · The exact point mass.

Under the uniform law on all two-column sign arrays, the probability of k matches is the binomial coefficient choosing k out of m divided by 2ᵐ.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 84 · EPUB c13.xhtml · [C26.cfAgreementMass](C26.lean#L5793)

```lean
theorem cfAgreementMass (m k : ℕ) :
    (uniformOn (Set.univ : Set (Fin m → Bool × Bool))).real
      {u | (cfAgreeing u).card = k} = (m.choose k : ℝ) / 2^m
```

- Checked inside [C26.cfAgreementMass / eq](C26.lean#L5798) · `: (U : Set (Fin m → Bool × Bool)) ∩ {u | (cfAgreeing u).card = k} = (V : Set (Fin m → Bool × Bool))`
- Checked inside [C26.cfAgreementMass / ratio](C26.lean#L5802) · `: (uniformOn (U : Set (Fin m → Bool × Bool))).real {u | (cfAgreeing u).card = k} = (V.card : ℝ) / U.card`
- Checked inside [C26.cfAgreementMass / vs](C26.lean#L5808) · `: V.card = m.choose k * 2^m`
- Checked inside [C26.cfAgreementMass / us](C26.lean#L5809) · `: U.card = (2*2)^m`

## Lemma 13.30 · Separating the deterministic charge.

The total T is m(a−b)² + 4abk. This remains true if a or b is negative.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 85 · EPUB c13.xhtml · [C26.cfAgreementEnergy](C26.lean#L5834)

```lean
theorem cfAgreementEnergy {m : ℕ} (a b : ℝ) (u : Fin m → Bool × Bool) :
    cfTwoEnergy a b u =
      (m : ℝ)*(a-b)^2 + 4*a*b*((cfAgreeing u).card : ℝ)
```

- Checked inside [C26.cfAgreementEnergy / point](C26.lean#L5837) · `(p : Bool × Bool) : ((if p.1 then a else -a)+(if p.2 then b else -b))^2 = (a-b)^2+(if p.1 = p.2 then 4*a*b else 0)`

## Theorem 13.31 · An exact tie test.

Fix m, a and b. Some array has total energy equal to half of m(a²+b²) precisely when there is an integer k between zero and m inclusive satisfying 8abk = m(4ab−a²−b²).

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 85 · EPUB c13.xhtml · [C26.cfTieCriterion](C26.lean#L5854)

```lean
theorem cfTieCriterion (m : ℕ) (a b : ℝ) :
    (∃ u : Fin m → Bool × Bool,
      2 * cfTwoEnergy a b u = (m : ℝ)*(a^2+b^2)) ↔
    ∃ k : ℕ, k ≤ m ∧ 8*a*b*k = (m : ℝ)*(4*a*b-a^2-b^2)
```

- Checked inside [C26.cfTieCriterion / e](C26.lean#L5868) · `: cfAgreeing u = S`

## Exercise 13.32 · The missing atom. ★★★

For input (1,1) determine all row counts at which a tie can occur. Give its probability for twelve rows. Compare the mass with the difference between the two reported failure probabilities.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 85 · EPUB c13.xhtml · [C26.cfUnitPairBoundary](C26.lean#L5883)

```lean
theorem cfUnitPairBoundary (m : ℕ) :
    ((∃ u : Fin m → Bool × Bool,
      2 * cfTwoEnergy 1 1 u = (m : ℝ)*(1^2+1^2)) ↔ 4 ∣ m) ∧
    (uniformOn (Set.univ : Set (Fin 12 → Bool × Bool))).real
      {u | 2 * cfTwoEnergy 1 1 u = (12 : ℝ)*(1^2+1^2)} =
        299/4096 - 79/4096
```

- Checked inside [C26.cfUnitPairBoundary / e](C26.lean#L5893) · `: (m : ℝ) = 4*k`
- Checked inside [C26.cfUnitPairBoundary / eq](C26.lean#L5899) · `: {u : Fin 12 → Bool × Bool | 2 * cfTwoEnergy 1 1 u = (12 : ℝ)*(1^2+1^2)} = {u | (cfAgreeing u).card = 3}`
- Checked inside [C26.cfUnitPairBoundary / e](C26.lean#L5906) · `: ((cfAgreeing u).card : ℝ) = 3`

## Lemma 14.1 · Energy and inversion.

The two outputs of one unnormalized pair transformation have twice the incoming energy. Applying the operation a second time gives twice each original coordinate.

Checked inline · 14. Spread the mass before taking samples · PDF code p. 86 · EPUB c14.xhtml · [C26.cfPairStage](C26.lean#L5939)

```lean
theorem cfPairStage (a b : Int) :
    let p := cfButterfly a b
    p.1^2+p.2^2 = 2*(a^2+b^2) ∧
    cfButterfly p.1 p.2 = (2*a,2*b)
```


## Exercise 14.2 · Count additions exactly. ★★

For n equal to 2 raised to k, let C(k) count all the additions and subtractions performed by the complete recursion, with C(0) zero. Derive a closed formula and evaluate it for n equal to 1024.

Checked inline · 14. Spread the mass before taking samples · PDF code p. 86 · EPUB c14.xhtml · [C26.cfStageCost](C26.lean#L5959)

```lean
theorem cfStageCost (k : Nat) :
    cfStages k = k*2^k ∧ cfStages 10 = 10240
```


## Proposition 14.3 · From entries to a row.

If a row of r squared entries has each scaled entry bounded by B, its scaled row energy is at most rB. Thus a simultaneous entry event suffices for a row bound without further probability loss.

Checked inline · 14. Spread the mass before taking samples · PDF code p. 87 · EPUB c14.xhtml · [C26.cfMixedRow](C26.lean#L5981)

```lean
theorem cfMixedRow (xs : List Nat) (B r : Nat)
    (h : ∀ x ∈ xs, x ≤ B) (g : xs.length = r) :
    cfEnergy xs ≤ r*B
```


## Exercise 14.4 · An exactly flat family. ★★★

Take a subspace generated by r distinct coordinate axes. Compute every row energy of HₙDQ exactly for this Q, and compare with the all-ones input in the absence of D.

Checked inline · 14. Spread the mass before taking samples · PDF code p. 87 · EPUB c14.xhtml · [C26.cfPeak](C26.lean#L5999)

```lean
theorem cfPeak :
    cfEnergy [1,1,1,1,1,1,1,1] = cfEnergy [8,0,0,0,0,0,0,0] ∧
    1 < 8
```


## Lemma 14.5 · Control one mixed entry.

For n>0 let H be a flat real matrix of order n, so that every entry has square 1/n. Let Q have unit columns. For one row i and column j, the probability that nWᵢⱼ² exceeds a² is at most 2 exp(−a²/2) for a>0.

Checked inline · 14. Spread the mass before taking samples · PDF code p. 88 · EPUB c14.xhtml · [C26.cfMixEntryTail](C26.lean#L6033)

```lean
theorem cfMixEntryTail (hn : 0 < n) (i : Fin n) (j : Fin r)
    (a : ℝ) (ha : 0 < a) :
    μ.real {ω | a^2 < (n : ℝ) * (cfMixedEntry S H Q i j ω)^2}
      ≤ 2 * Real.exp (-(a^2) / 2)
```

- Checked inside [C26.cfMixEntryTail / npos](C26.lean#L6040) · `: (0 : ℝ) < n`
- Checked inside [C26.cfMixEntryTail / dsq](C26.lean#L6041) · `: d^2 = (n : ℝ)`
- Checked inside [C26.cfMixEntryTail / xsq](C26.lean#L6042) · `(k : Fin n) : (x k)^2 = (Q k j)^2`
- Checked inside [C26.cfMixEntryTail / xunit](C26.lean#L6045) · `: ∑ k, (x k)^2 = 1`
- Checked inside [C26.cfMixEntryTail / y_eq](C26.lean#L6049) · `(ω : Ω) : Y ω = d * cfMixedEntry S H Q i j ω`
- Checked inside [C26.cfMixEntryTail / y_sq](C26.lean#L6053) · `(ω : Ω) : (Y ω)^2 = (n : ℝ) * (cfMixedEntry S H Q i j ω)^2`
- Checked inside [C26.cfMixEntryTail / sub](C26.lean#L6058) · `: {ω | a^2 < (n : ℝ) * (cfMixedEntry S H Q i j ω)^2} ⊆ U ∪ L`
- Checked inside [C26.cfMixEntryTail / hU](C26.lean#L6064) · `: Y ω < a`
- Checked inside [C26.cfMixEntryTail / hL](C26.lean#L6065) · `: -a < Y ω`
- Checked inside [C26.cfMixEntryTail / habs](C26.lean#L6066) · `: |Y ω| < a`
- Checked inside [C26.cfMixEntryTail / hs](C26.lean#L6067) · `:= (sq_lt_sq₀ (abs_nonneg _) ha.le).2 habs`

## Proposition 14.6 · Control all entries on one draw.

In the model of Lemma 14.5 with r columns, the probability that at least one scaled square exceeds a² is at most 2nr exp(−a²/2).

Checked inline · 14. Spread the mass before taking samples · PDF code p. 88 · EPUB c14.xhtml · [C26.cfMixAllEntries](C26.lean#L6084)

```lean
theorem cfMixAllEntries (hn : 0 < n) (a : ℝ) (ha : 0 < a) :
    μ.real {ω | ∃ i j, a^2 < (n : ℝ) * (cfMixedEntry S H Q i j ω)^2}
      ≤ (2 * n * r : ℝ) * Real.exp (-(a^2) / 2)
```

- Checked inside [C26.cfMixAllEntries / eql](C26.lean#L6090) · `: {ω | ∃ i j, a^2 < (n : ℝ) * (cfMixedEntry S H Q i j ω)^2} = ⋃ p, E p`

## Theorem 14.7 · The largest mixed row.

If n,r>0 and 0<γ<1, the probability that any scaled row energy n∑ⱼWᵢⱼ² exceeds 2r log(2nr/γ) is at most γ.

Checked inline · 14. Spread the mass before taking samples · PDF code p. 89 · EPUB c14.xhtml · [C26.cfMixRowBudget](C26.lean#L6109)

```lean
theorem cfMixRowBudget (hn : 0 < n) (hr : 0 < r) (γ : ℝ) (hg : 0 < γ)
    (hg1 : γ < 1) :
    μ.real {ω | ∃ i, (2 * r : ℝ) * Real.log (2 * n * r / γ) <
      (n : ℝ) * ∑ j, (cfMixedEntry S H Q i j ω)^2} ≤ γ
```

- Checked inside [C26.cfMixRowBudget / npos](C26.lean#L6114) · `: (0 : ℝ) < n`
- Checked inside [C26.cfMixRowBudget / rpos](C26.lean#L6115) · `: (0 : ℝ) < r`
- Checked inside [C26.cfMixRowBudget / n1](C26.lean#L6116) · `: (1 : ℝ) ≤ n`
- Checked inside [C26.cfMixRowBudget / r1](C26.lean#L6117) · `: (1 : ℝ) ≤ r`
- Checked inside [C26.cfMixRowBudget / Npos](C26.lean#L6119) · `: 0 < N`
- Checked inside [C26.cfMixRowBudget / hN](C26.lean#L6120) · `: 1 < N / γ`
- Checked inside [C26.cfMixRowBudget / log_pos](C26.lean#L6127) · `:= Real.log_pos hN`
- Checked inside [C26.cfMixRowBudget / ha](C26.lean#L6128) · `: 0 < a`
- Checked inside [C26.cfMixRowBudget / ha_sq](C26.lean#L6129) · `: a^2 = 2 * Real.log (N / γ)`
- Checked inside [C26.cfMixRowBudget / sub](C26.lean#L6131) · `: {ω | ∃ i, (2 * r : ℝ) * Real.log (2 * n * r / γ) < (n : ℝ) * ∑ j, (cfMixedEntry S H Q i j ω)^2} ⊆ {ω | ∃ i j, a^2 < (n : ℝ) * (cfMixedEntry S H Q i j ω)^2}`
- Checked inside [C26.cfMixRowBudget / each](C26.lean#L6137) · `(j : Fin r) : (n : ℝ) * (cfMixedEntry S H Q i j ω)^2 ≤ a^2`
- Checked inside [C26.cfMixRowBudget / hsum](C26.lean#L6140) · `:= Finset.sum_le_sum (s := Finset.univ) (fun j _ => each j)`
- Checked inside [C26.cfMixRowBudget / Htail](C26.lean#L6148) · `:= cfMixAllEntries S meas ind law H Q flat unit hn a ha`
- Checked inside [C26.cfMixRowBudget / exp_eq](C26.lean#L6149) · `: Real.exp (-(a^2) / 2) = (N / γ)⁻¹`
- Checked inside [C26.cfMixRowBudget / exponent](C26.lean#L6150) · `: -(2 * Real.log (N / γ)) / 2 = -Real.log (N / γ)`

## Lemma 14.8 · The support of a fair sign.

A real random variable with the fair two-point law at 1 and −1 has square one almost surely.

Checked inline · 14. Spread the mass before taking samples · PDF code p. 89 · EPUB c14.xhtml · [C26.cfMixSignsSquare](C26.lean#L6176)

```lean
theorem cfMixSignsSquare {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (S : Ω → ℝ)
    (law : HasLaw S (bernoulliMeasure 1 (-1) cfFairHalf) μ) :
    ∀ᵐ ω ∂μ, (S ω)^2 = 1
```

- Checked inside [C26.cfMixSignsSquare / sq_meas](C26.lean#L6181) · `: Measurable (fun x : ℝ => x^2)`
- Checked inside [C26.cfMixSignsSquare / good](C26.lean#L6183) · `: MeasurableSet {x : ℝ | x^2 = 1}`

## Proposition 14.9 · Preserve all column inner products.

Let the columns of H be orthonormal and let every sign sₖ satisfy sₖ²=1. The column Gram matrix of H D Q is the column Gram matrix of Q. The claim holds for any real input matrix Q.

Checked inline · 14. Spread the mass before taking samples · PDF code p. 90 · EPUB c14.xhtml · [C26.cfMixGram](C26.lean#L6198)

```lean
theorem cfMixGram (H : Fin n → Fin n → ℝ) (Q : Fin n → Fin r → ℝ)
    (s : Fin n → ℝ) (sign : ∀ k, (s k)^2 = 1)
    (orth : ∀ a b : Fin n, ∑ i, H i a * H i b = if a = b then 1 else 0)
    (a b : Fin r) :
    let W := fun i j => ∑ k, H i k * (s k * Q k j)
    ∑ i, W i a * W i b = ∑ k, Q k a * Q k b
```

- Checked inside [C26.cfMixGram / diag](C26.lean#L6229) · `: (if k = k then (1 : ℝ) else 0) = 1`

## Corollary 14.10 · Isometry on the same random draw.

If every diagonal entry has the fair sign law and H has orthonormal columns, the mixed column Gram matrix equals the original one almost surely.

Checked inline · 14. Spread the mass before taking samples · PDF code p. 90 · EPUB c14.xhtml · [C26.cfMixGramAE](C26.lean#L6245)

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

- Checked inside [C26.cfMixGramAE / squares](C26.lean#L6254) · `: ∀ᵐ ω ∂μ, ∀ k, (S k ω)^2 = 1`

## Lemma 14.11 · The sum of squared readings.

If W has orthonormal columns, the sum of the squares of its readings on any real vector v equals the sum of the squares of the coordinates of v.

Checked inline · 14. Spread the mass before taking samples · PDF code p. 90 · EPUB c14.xhtml · [C26.cfSampleFrameEnergy](C26.lean#L6265)

```lean
theorem cfSampleFrameEnergy {n r : ℕ} (W : Fin n → Fin r → ℝ)
    (orth : ∀ a b : Fin r, ∑ i, W i a * W i b = if a = b then 1 else 0)
    (v : Fin r → ℝ) :
    ∑ i, (∑ j, W i j * v j)^2 = ∑ j, (v j)^2
```


## Proposition 14.12 · A deterministic cap.

Every row of a real matrix with orthonormal columns has squared length at most one.

Checked inline · 14. Spread the mass before taking samples · PDF code p. 91 · EPUB c14.xhtml · [C26.cfMixRowCap](C26.lean#L6304)

```lean
theorem cfMixRowCap (W : Fin n → Fin r → ℝ)
    (orth : ∀ a b : Fin r, ∑ i, W i a * W i b = if a = b then 1 else 0)
    (i : Fin n) : ∑ j, (W i j)^2 ≤ 1
```

- Checked inside [C26.cfMixRowCap / p_energy](C26.lean#L6311) · `: ∑ k, (p k)^2 = E`
- Checked inside [C26.cfMixRowCap / self](C26.lean#L6313) · `: p i = E`
- Checked inside [C26.cfMixRowCap / hsquare](C26.lean#L6315) · `: E^2 ≤ E`
- Checked inside [C26.cfMixRowCap / hE](C26.lean#L6323) · `: 1 < E`
- Checked inside [C26.cfMixRowCap / hmul](C26.lean#L6324) · `:= mul_pos (show 0 < E by linarith) (show 0 < E - 1 by linarith)`

## Corollary 14.13 · How much energy is available.

If W has r unit columns, the sum of the squared lengths of its rows is r.

Checked inline · 14. Spread the mass before taking samples · PDF code p. 91 · EPUB c14.xhtml · [C26.cfMixTotalEnergy](C26.lean#L6334)

```lean
theorem cfMixTotalEnergy (W : Fin n → Fin r → ℝ)
    (unit : ∀ j, ∑ i, (W i j)^2 = 1) :
    ∑ i, ∑ j, (W i j)^2 = (r : ℝ)
```


## Proposition 14.14 · Coordinate columns have constant row energy.

Let H have order n and every entry square 1/n. Select r distinct coordinate columns and multiply each selected column by a sign with square one. For every row the squared length is r/n.

Checked inline · 14. Spread the mass before taking samples · PDF code p. 91 · EPUB c14.xhtml · [C26.cfMixCoordinateFlat](C26.lean#L6347)

```lean
theorem cfMixCoordinateFlat (H : Fin n → Fin n → ℝ)
    (flat : ∀ i j, (H i j)^2 = 1 / (n : ℝ)) (pick : Fin r ↪ Fin n)
    (s : Fin n → ℝ) (sign : ∀ j, (s j)^2 = 1) (i : Fin n) :
    ∑ j, (H i (pick j) * s (pick j))^2 = (r : ℝ) / n
```


## Lemma 15.1 · A linear functional on a coarse net.

Suppose u,v are nonnegative reals and u−v≤u/2. Then u²≤4v². For a row reading, u is the row norm and v is the absolute reading in the chosen nearby direction.

Checked inline · 15. A complete transform followed by a short read · PDF code p. 92 · EPUB c15.xhtml · [C26.cfLinearNet](C26.lean#L6376)

```lean
theorem cfLinearNet (u v : ℝ) (hu : 0 ≤ u) (h : u-v ≤ u/2) :
    u^2 ≤ 4*v^2
```

- Checked inside [C26.cfLinearNet / hle](C26.lean#L6378) · `: u ≤ 2*v`
- Checked inside [C26.cfLinearNet / hsq](C26.lean#L6379) · `:= (sq_le_sq₀ hu (hu.trans hle)).2 hle`

## Exercise 15.2 · Catch a missing factor. ★

Let W have one column with four entries all equal to 1/2. For a positive number m of reads with replacement, compute the squared sketch norm on the unit coefficient 1, first with √(4/m) and then with √(1/m).

Checked inline · 15. A complete transform followed by a short read · PDF code p. 92 · EPUB c15.xhtml · [C26.cfNormalization](C26.lean#L6390)

```lean
theorem cfNormalization {m : ℕ} (hm : 0 < m) (pick : Fin m → Fin 4) :
    let row : Fin 4 → ℝ := fun _ => 1/2
    (∑ k, (Real.sqrt (4/(m:ℝ)) * row (pick k))^2) = 1 ∧
    (∑ k, (Real.sqrt (1/(m:ℝ)) * row (pick k))^2) = 1/4
```

- Checked inside [C26.cfNormalization / mh](C26.lean#L6394) · `: 0 < (m:ℝ)`
- Checked inside [C26.cfNormalization / constant](C26.lean#L6395) · `(c : ℝ) (hc : 0 ≤ c) : (∑ _k : Fin m, (Real.sqrt (c/(m:ℝ)) * (1/2))^2) = c/4`

## Proposition 15.3 · A conditional count.

Among q first-stage labels and t continuations per label, suppose h first-stage labels are bad. For each remaining label at most b of its continuations fail. The total count is at most ht+(q−h)b, which is at most ht+qb.

Checked inline · 15. A complete transform followed by a short read · PDF code p. 92 · EPUB c15.xhtml · [C26.cfConditional](C26.lean#L6410)

```lean
theorem cfConditional {q t : ℕ} (bad : Finset (Fin q)) (b : ℕ)
    (F : Fin q → Finset (Fin t)) (good : ∀ i ∉ bad, (F i).card ≤ b) :
    (∑ i, (F i).card) ≤ bad.card*t+(q-bad.card)*b ∧
      bad.card*t+(q-bad.card)*b ≤ bad.card*t+q*b
```

- Checked inside [C26.cfConditional / hsub](C26.lean#L6415) · `: bad ⊆ Finset.univ`
- Checked inside [C26.cfConditional / bad_sum](C26.lean#L6416) · `: (∑ i ∈ bad, (F i).card) ≤ bad.card*t`
- Checked inside [C26.cfConditional / good_sum](C26.lean#L6421) · `: (∑ i ∈ Finset.univ \ bad, (F i).card) ≤ (q-bad.card)*b`

## Exercise 15.4 · Compare two confidence budgets. ★

For γ=β=1/100 compute γ+(1−γ)β and compare it with 1/50.

Checked inline · 15. A complete transform followed by a short read · PDF code p. 93 · EPUB c15.xhtml · [C26.cfTwoFailures](C26.lean#L6441)

```lean
theorem cfTwoFailures :
    (1/100:ℝ)+(1-(1/100:ℝ))*(1/100:ℝ) = 199/10000 ∧
      (199/10000:ℝ) < 1/50
```


## Lemma 15.5 · The scale of the largest row.

If W has n>0 rows and r orthonormal columns, a row attains the maximum squared length. Write B for n times this maximum. Then r≤B≤n.

Checked inline · 15. A complete transform followed by a short read · PDF code p. 93 · EPUB c15.xhtml · [C26.cfSampleMaximumNormalizedRow](C26.lean#L6458)

```lean
theorem cfSampleMaximumNormalizedRow {n r : ℕ} (hn : 0 < n)
    (W : Fin n → Fin r → ℝ)
    (orth : ∀ a b : Fin r, ∑ i, W i a * W i b = if a = b then 1 else 0)
      :
    ∃ i : Fin n, (∀ k : Fin n, (∑ j, (W k j)^2) ≤ ∑ j, (W i j)^2) ∧
      (r:ℝ) ≤ (n:ℝ)*∑ j, (W i j)^2 ∧ (n:ℝ)*∑ j, (W i j)^2 ≤ n
```

- Checked inside [C26.cfSampleMaximumNormalizedRow / nonempty](C26.lean#L6465) · `: (Finset.univ : Finset (Fin n)).Nonempty`
- Checked inside [C26.cfSampleMaximumNormalizedRow / columns](C26.lean#L6470) · `(j : Fin r) : ∑ i, (W i j)^2 = 1`
- Checked inside [C26.cfSampleMaximumNormalizedRow / cap](C26.lean#L6476) · `:= C26.cfMixRowCap W orth i`

## Corollary 15.6 · A half-net of controlled size.

In an r-dimensional real normed space a half-net on the unit sphere exists with at most 5ʳ members.

Checked inline · 15. A complete transform followed by a short read · PDF code p. 93 · EPUB c15.xhtml · [C26.cfHalfNet](C26.lean#L6493)

```lean
theorem cfHalfNet :
    ∃ s : Finset E, s.card ≤ 5 ^ finrank ℝ E ∧
      (∀ x ∈ s, ‖x‖ = 1) ∧
      ∀ x : E, ‖x‖ = 1 → ∃ y ∈ s, dist x y ≤ 1/2
```


## Lemma 15.7 · A nearby unit vector.

If x and y are unit vectors in a real inner-product space and d(x,y)≤1/2, then ⟨x,y⟩≥7/8.

Checked inline · 15. A complete transform followed by a short read · PDF code p. 93 · EPUB c15.xhtml · [C26.cfSampleUnitInner](C26.lean#L6514)

```lean
theorem cfSampleUnitInner (x y : F) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (near : dist x y ≤ 1/2) : 7/8 ≤ ⟪x,y⟫_ℝ
```

- Checked inside [C26.cfSampleUnitInner / h](C26.lean#L6516) · `:= norm_sub_sq_real x y`
- Checked inside [C26.cfSampleUnitInner / hsq](C26.lean#L6519) · `:= (sq_le_sq₀ (norm_nonneg (x-y)) (by norm_num)).2 near`

## Proposition 15.8 · Capture a row by one reading.

For each nonzero vector w and each half-net on the unit sphere, a member y has 49‖w‖²≤64⟨w,y⟩².

Checked inline · 15. A complete transform followed by a short read · PDF code p. 94 · EPUB c15.xhtml · [C26.cfSampleHalfCapture](C26.lean#L6528)

```lean
theorem cfSampleHalfCapture (v : F) (hv : v ≠ 0) (s : Finset F)
    (unit : ∀ y ∈ s, ‖y‖ = 1)
    (cover : ∀ x : F, ‖x‖ = 1 → ∃ y ∈ s, dist x y ≤ 1/2) :
    ∃ y ∈ s, 49 * ‖v‖^2 ≤ 64 * ⟪v,y⟫_ℝ^2
```

- Checked inside [C26.cfSampleHalfCapture / hx](C26.lean#L6533) · `: ‖x‖ = 1`
- Checked inside [C26.cfSampleHalfCapture / h](C26.lean#L6536) · `:= cfSampleUnitInner x y hx (unit y hy) hxy`
- Checked inside [C26.cfSampleHalfCapture / scale](C26.lean#L6537) · `: ‖v‖ • x = v`
- Checked inside [C26.cfSampleHalfCapture / inner_scale](C26.lean#L6538) · `: ⟪v,y⟫_ℝ = ‖v‖ * ⟪x,y⟫_ℝ`
- Checked inside [C26.cfSampleHalfCapture / lower](C26.lean#L6542) · `: (7/8)*‖v‖ ≤ ‖v‖ * ⟪x,y⟫_ℝ`
- Checked inside [C26.cfSampleHalfCapture / left_nonneg](C26.lean#L6545) · `: 0 ≤ (7/8:ℝ)*‖v‖`
- Checked inside [C26.cfSampleHalfCapture / hs](C26.lean#L6546) · `:= (sq_le_sq₀ left_nonneg (left_nonneg.trans lower)).2 lower`

## Example 15.9 · Equality for a pair.

In five dimensions there are two unit vectors at distance 1/2 whose inner product is 7/8.

Checked inline · 15. A complete transform followed by a short read · PDF code p. 94 · EPUB c15.xhtml · [C26.cfSampleHalfCaptureSharp](C26.lean#L6555)

```lean
theorem cfSampleHalfCaptureSharp :
    ∃ x y : EuclideanSpace ℝ (Fin 5),
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ dist x y = 1/2 ∧ ⟪x,y⟫_ℝ = 7/8
```

- Checked inside [C26.cfSampleHalfCaptureSharp / hx](C26.lean#L6564) · `: ‖x‖ = 1`
- Checked inside [C26.cfSampleHalfCaptureSharp / hy](C26.lean#L6568) · `: ‖y‖ = 1`
- Checked inside [C26.cfSampleHalfCaptureSharp / hin](C26.lean#L6572) · `: ⟪x,y⟫_ℝ = 7/8`

## Theorem 15.10 · A directional bound for all mixed rows.

Let n>0. Let H be flat with entry squares 1/n, let Q have r orthonormal columns, and form W=HDQ with the independent fair signs of Chapter 14. For 0<γ<1 the probability that some scaled row energy exceeds (128/49)log(2n5ʳ/γ) is at most γ.

Checked inline · 15. A complete transform followed by a short read · PDF code p. 94 · EPUB c15.xhtml · [C26.cfSampleMixedRowsHalfnet](C26.lean#L6596)

```lean
theorem cfSampleMixedRowsHalfnet {X : Type*} [MeasurableSpace X] {μ :
  Measure X}
    {n r : ℕ} (hn : 0 < n)
    (S : Fin n → X → ℝ) (sm : ∀ k, Measurable (S k)) (si : iIndepFun S
      μ)
    (sl : ∀ k, HasLaw (S k) (bernoulliMeasure 1 (-1) C26.cfFairHalf) μ)
    (H : Fin n → Fin n → ℝ) (Q : Fin n → Fin r → ℝ)
    (flat : ∀ i k, (H i k)^2 = 1/(n:ℝ))
    (orthQ : ∀ a b : Fin r, ∑ i, Q i a * Q i b = if a = b then 1 else
      0)
    (γ : ℝ) (hg : 0 < γ) (hg1 : γ < 1) :
    μ.real {x | ∃ i,
      (128/49:ℝ)*Real.log (2*n*5^r/γ) <
        (n:ℝ) * ∑ j, (C26.cfMixedEntry S H Q i j x)^2} ≤ γ
```

- Checked inside [C26.cfSampleMixedRowsHalfnet / prob](C26.lean#L6611) · `: IsProbabilityMeasure μ`
- Checked inside [C26.cfSampleMixedRowsHalfnet / card](C26.lean#L6614) · `: s.card ≤ 5^r`
- Checked inside [C26.cfSampleMixedRowsHalfnet / n1](C26.lean#L6616) · `: (1:ℝ) ≤ n`
- Checked inside [C26.cfSampleMixedRowsHalfnet / p1](C26.lean#L6617) · `: (1:ℝ) ≤ 5^r`
- Checked inside [C26.cfSampleMixedRowsHalfnet / hD](C26.lean#L6618) · `: 1 < D/γ`
- Checked inside [C26.cfSampleMixedRowsHalfnet / d2](C26.lean#L6620) · `: (2:ℝ) ≤ D`
- Checked inside [C26.cfSampleMixedRowsHalfnet / logpos](C26.lean#L6624) · `:= Real.log_pos hD`
- Checked inside [C26.cfSampleMixedRowsHalfnet / a0](C26.lean#L6626) · `: 0 < a`
- Checked inside [C26.cfSampleMixedRowsHalfnet / asq](C26.lean#L6627) · `: a^2 = 2 * Real.log (D/γ)`
- Checked inside [C26.cfSampleMixedRowsHalfnet / reading](C26.lean#L6631) · `(x i y) : ⟪w x i,y⟫_ℝ = C26.cfMixedEntry S H (coeff y) i 0 x`
- Checked inside [C26.cfSampleMixedRowsHalfnet / each](C26.lean#L6646) · `(i) (y) (hy : y ∈ s) : μ.real (A i y) ≤ 2*Real.exp (-(a^2)/2)`
- Checked inside [C26.cfSampleMixedRowsHalfnet / single](C26.lean#L6648) · `(_ : Fin 1) : ∑ k, (coeff y k 0)^2 = 1`
- Checked inside [C26.cfSampleMixedRowsHalfnet / h](C26.lean#L6652) · `:= C26.cfMixEntryTail S sm si sl H (coeff y) flat single hn i 0 a a0`
- Checked inside [C26.cfSampleMixedRowsHalfnet / sub](C26.lean#L6655) · `: {x | ∃ i, (128/49:ℝ)*Real.log (2*n*5^r/γ) < (n:ℝ) * ∑ j, (C26.cfMixedEntry S H Q i j x)^2} ⊆ ⋃ i, ⋃ y ∈ s, A i y`
- Checked inside [C26.cfSampleMixedRowsHalfnet / energy](C26.lean#L6661) · `: ‖w x i‖^2 = ∑ j, (C26.cfMixedEntry S H Q i j x)^2`
- Checked inside [C26.cfSampleMixedRowsHalfnet / wn](C26.lean#L6668) · `: w x i ≠ 0`
- Checked inside [C26.cfSampleMixedRowsHalfnet / h](C26.lean#L6673) · `:= mul_le_mul_of_nonneg_left hyn (Nat.cast_nonneg n : (0:ℝ) ≤ n)`
- Checked inside [C26.cfSampleMixedRowsHalfnet / exp_eq](C26.lean#L6678) · `: Real.exp (-(a^2)/2) = (D/γ)⁻¹`
- Checked inside [C26.cfSampleMixedRowsHalfnet / castcard](C26.lean#L6694) · `: (s.card:ℝ) ≤ (5:ℝ)^r`
- Checked inside [C26.cfSampleMixedRowsHalfnet / Dne](C26.lean#L6700) · `: D ≠ 0`

## Lemma 15.11 · Integrate a uniform row index.

For a uniformly distributed index I among n labels, the expectation of any real reading f(I) is the sum of the n readings divided by n. The formal identity also uses zero for both sides under the zero measure at n=0.

Checked inline · 15. A complete transform followed by a short read · PDF code p. 96 · EPUB c15.xhtml · [C26.cfSampleUniformAverage](C26.lean#L6715)

```lean
theorem cfSampleUniformAverage {n : ℕ}
    (I : Ω → Fin n) (law : HasLaw I (uniformOn Set.univ) μ)
    (f : Fin n → ℝ) :
    (∫ ω, f (I ω) ∂μ) = (∑ i, f i) / (n:ℝ)
```

- Checked inside [C26.cfSampleUniformAverage / fmeas](C26.lean#L6719) · `: Measurable f`
- Checked inside [C26.cfSampleUniformAverage / law_eq](C26.lean#L6720) · `: (uniformOn (Set.univ : Set (Fin n))) = (n:ENNReal)⁻¹ • Measure.count`

## Lemma 15.12 · The sample scale.

For m reads fₖ, the sum of the squares of √(n/m)fₖ equals the sum of n fₖ² divided by m. Here n and m are nonnegative integers, and at m=0 the empty sum is zero.

Checked inline · 15. A complete transform followed by a short read · PDF code p. 96 · EPUB c15.xhtml · [C26.cfSampleNormalizedSampleEnergy](C26.lean#L6736)

```lean
theorem cfSampleNormalizedSampleEnergy {n m : ℕ}
    (f : Fin m → ℝ) :
    ∑ k, (Real.sqrt ((n:ℝ)/m) * f k)^2 =
      (∑ k, (n:ℝ)*(f k)^2)/(m:ℝ)
```


## Lemma 15.13 · A bounded exponential chord.

For B>0, 0≤y≤B and real s, exp(sy/B)≤1+(exp(s)−1)y/B.

Checked inline · 15. A complete transform followed by a short read · PDF code p. 96 · EPUB c15.xhtml · [C26.cfSampleChord](C26.lean#L6752)

```lean
theorem cfSampleChord (B : ℝ) (hB : 0 < B) (s y : ℝ)
    (hy : 0 ≤ y) (hyB : y ≤ B) :
    Real.exp (s*y/B) ≤ 1 + (Real.exp s - 1)/B*y
```

- Checked inside [C26.cfSampleChord / hu](C26.lean#L6756) · `: 0 ≤ u`
- Checked inside [C26.cfSampleChord / huv](C26.lean#L6757) · `: u ≤ 1`
- Checked inside [C26.cfSampleChord / h](C26.lean#L6758) · `:= convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ s) (show 0 ≤ 1-u by linarith) hu (show 1-u+u = 1 by ring)`

## Proposition 15.14 · One bounded reading.

If Y is measurable, lies between zero and B almost surely with B>0, and has expectation one on a probability space, then exp(sY/B) is integrable and its expectation is at most exp((exp(s)−1)/B) for every real s.

Checked inline · 15. A complete transform followed by a short read · PDF code p. 96 · EPUB c15.xhtml · [C26.cfSampleBoundedMgf](C26.lean#L6779)

```lean
theorem cfSampleBoundedMgf [IsProbabilityMeasure μ] (B : ℝ) (hB : 0 <
  B)
    (Y : Ω → ℝ) (meas : Measurable Y)
    (aeb : ∀ᵐ ω ∂μ, 0 ≤ Y ω ∧ Y ω ≤ B)
    (mean : ∫ ω, Y ω ∂μ = 1) (s : ℝ) :
    Integrable (fun ω => Real.exp (s*Y ω/B)) μ ∧
      (∫ ω, Real.exp (s*Y ω/B) ∂μ) ≤ Real.exp ((Real.exp s-1)/B)
```

- Checked inside [C26.cfSampleBoundedMgf / Fmeas](C26.lean#L6788) · `: Measurable F`
- Checked inside [C26.cfSampleBoundedMgf / intY](C26.lean#L6791) · `: Integrable Y μ`
- Checked inside [C26.cfSampleBoundedMgf / intF](C26.lean#L6796) · `: Integrable F μ`
- Checked inside [C26.cfSampleBoundedMgf / b](C26.lean#L6799) · `:= cfSampleChord B hB s (Y ω) hw.1 hw.2`
- Checked inside [C26.cfSampleBoundedMgf / u0](C26.lean#L6800) · `: 0 ≤ Y ω/B`
- Checked inside [C26.cfSampleBoundedMgf / u1](C26.lean#L6801) · `: Y ω/B ≤ 1`
- Checked inside [C26.cfSampleBoundedMgf / p](C26.lean#L6802) · `:= mul_le_mul_of_nonneg_right u1 (Real.exp_pos s).le`
- Checked inside [C26.cfSampleBoundedMgf / intc](C26.lean#L6809) · `: Integrable (fun ω => c*Y ω) μ`

## Proposition 15.15 · Independent readings.

For m independent measurable readings satisfying the preceding range and mean assumptions with the same B, the exponential tilt of their sum at s/B is integrable and has expectation at most exp(m(exp(s)−1)/B).

Checked inline · 15. A complete transform followed by a short read · PDF code p. 97 · EPUB c15.xhtml · [C26.cfSampleBoundedSumMgf](C26.lean#L6828)

```lean
theorem cfSampleBoundedSumMgf {m : ℕ} (B : ℝ) (hB : 0 < B)
    (Y : Fin m → Ω → ℝ) (meas : ∀ i, Measurable (Y i))
    (ind : iIndepFun Y μ)
    (range : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ Y i ω ∧ Y i ω ≤ B)
    (mean : ∀ i, ∫ ω, Y i ω ∂μ = 1) (s : ℝ) :
    Integrable (fun ω => Real.exp ((s/B)*(∑ i, Y i) ω)) μ ∧
      mgf (∑ i, Y i) μ (s/B) ≤ Real.exp ((m:ℝ)*((Real.exp s-1)/B)) :=
        by
  have prob : IsProbabilityMeasure μ := ind.isProbabilityMeasure
  let cap := (Real.exp s-1)/B
  have one (i : Fin m) := cfSampleBoundedMgf B hB (Y i) (meas i) (range
    i) (mean i) s
  have integral (i : Fin m) : Integrable (fun ω => Real.exp ((s/B)*Y i
    ω)) μ
```

- Checked inside [C26.cfSampleBoundedSumMgf / prob](C26.lean#L6836) · `: IsProbabilityMeasure μ`
- Checked inside [C26.cfSampleBoundedSumMgf / one](C26.lean#L6838) · `(i : Fin m)`
- Checked inside [C26.cfSampleBoundedSumMgf / integral](C26.lean#L6840) · `(i : Fin m) : Integrable (fun ω => Real.exp ((s/B)*Y i ω)) μ`
- Checked inside [C26.cfSampleBoundedSumMgf / bound](C26.lean#L6844) · `(u : Finset (Fin m)) : (∏ i ∈ u, mgf (Y i) μ (s/B)) ≤ ∏ _ ∈ u, Real.exp cap`
- Checked inside [C26.cfSampleBoundedSumMgf / single](C26.lean#L6851) · `: mgf (Y i) μ (s/B) ≤ Real.exp cap`

## Lemma 15.16 · The logarithmic tilt maximizes the rate.

For d>−1, the rate s(1+d)−(exp(s)−1) is at most (1+d)log(1+d)−d, attained when s=log(1+d).

Checked inline · 15. A complete transform followed by a short read · PDF code p. 97 · EPUB c15.xhtml · [C26.cfSampleLogTilt](C26.lean#L6866)

```lean
theorem cfSampleLogTilt (d : ℝ) (hd : -1 < d) (s : ℝ) :
    s*(1+d)-(Real.exp s-1) ≤ (1+d)*Real.log (1+d)-d ∧
      Real.log (1+d)*(1+d)-(Real.exp (Real.log (1+d))-1) =
        (1+d)*Real.log (1+d)-d
```

- Checked inside [C26.cfSampleLogTilt / hp](C26.lean#L6870) · `: 0 < 1+d`
- Checked inside [C26.cfSampleLogTilt / et](C26.lean#L6872) · `: Real.exp t = 1+d`
- Checked inside [C26.cfSampleLogTilt / h](C26.lean#L6873) · `:= mul_le_mul_of_nonneg_left (Real.add_one_le_exp (s-t)) (Real.exp_pos t).le`

## Lemma 15.17 · A lower bound for log(1+d).

If 0≤d≤1, then log(1+d)≥d/2.

Checked inline · 15. A complete transform followed by a short read · PDF code p. 98 · EPUB c15.xhtml · [C26.cfSampleLogOnePlusLower](C26.lean#L6893)

```lean
theorem cfSampleLogOnePlusLower (d : ℝ) (d0 : 0 ≤ d) (d1 : d ≤ 1) :
    d/2 ≤ Real.log (1+d)
```

- Checked inside [C26.cfSampleLogOnePlusLower / xpos](C26.lean#L6895) · `: 0 < 1+d`
- Checked inside [C26.cfSampleLogOnePlusLower / hinv](C26.lean#L6896) · `:= Real.log_le_sub_one_of_pos (inv_pos.mpr xpos)`
- Checked inside [C26.cfSampleLogOnePlusLower / bound](C26.lean#L6898) · `: d/2 ≤ d/(1+d)`
- Checked inside [C26.cfSampleLogOnePlusLower / eq](C26.lean#L6901) · `: d/(1+d) = 1-(1+d)⁻¹`

## Lemma 15.18 · Differentiate the logarithmic rate.

For d>−1 the derivative of the function t ↦ (1+t)log(1+t)−t at d is log(1+d).

Checked inline · 15. A complete transform followed by a short read · PDF code p. 98 · EPUB c15.xhtml · [C26.cfSampleLogRateDeriv](C26.lean#L6913)

```lean
theorem cfSampleLogRateDeriv (d : ℝ) (hd : 0 < 1+d) :
    HasDerivAt (fun t => (1+t)*Real.log (1+t)-t) (Real.log (1+d)) d :=
      by
  have l : HasDerivAt (fun t : ℝ => 1+t) 1 d := (hasDerivAt_id
    d).const_add 1
  have logD := (Real.hasDerivAt_log hd.ne').comp d l
  have h := (l.mul logD).sub (hasDerivAt_id d)
  have eq : Real.log (1+d) + (1+d)*(1+d)⁻¹ - 1 = Real.log (1+d)
```

- Checked inside [C26.cfSampleLogRateDeriv / l](C26.lean#L6916) · `: HasDerivAt (fun t : ℝ => 1+t) 1 d`
- Checked inside [C26.cfSampleLogRateDeriv / logD](C26.lean#L6918) · `:= (Real.hasDerivAt_log hd.ne').comp d l`
- Checked inside [C26.cfSampleLogRateDeriv / h](C26.lean#L6919) · `:= (l.mul logD).sub (hasDerivAt_id d)`
- Checked inside [C26.cfSampleLogRateDeriv / eq](C26.lean#L6920) · `: Real.log (1+d) + (1+d)*(1+d)⁻¹ - 1 = Real.log (1+d)`
- Checked inside [C26.cfSampleLogRateDeriv / form](C26.lean#L6922) · `: (fun t : ℝ => (1+t)*Real.log (1+t)-t) = (fun t : ℝ => 1+t) * (Real.log ∘ fun t : ℝ => 1+t) - id`

## Lemma 15.19 · Differentiate the quadratic comparison.

The derivative of t ↦ t²/4 at d equals d/2.

Checked inline · 15. A complete transform followed by a short read · PDF code p. 98 · EPUB c15.xhtml · [C26.cfSampleSquareQuarterDeriv](C26.lean#L6935)

```lean
theorem cfSampleSquareQuarterDeriv (d : ℝ) :
    HasDerivAt (fun t : ℝ => t^2/4) (d/2) d
```

- Checked inside [C26.cfSampleSquareQuarterDeriv / h](C26.lean#L6937) · `:= ((hasDerivAt_id d).pow 2).div_const 4`
- Checked inside [C26.cfSampleSquareQuarterDeriv / eq](C26.lean#L6938) · `: (2:ℝ)*d/4 = d/2`

## Corollary 15.20 · The upper logarithmic rate.

For 0≤a≤1, the expression (1+a)log(1+a)−a is at least a²/4.

Checked inline · 15. A complete transform followed by a short read · PDF code p. 98 · EPUB c15.xhtml · [C26.cfSampleLogUpperRate](C26.lean#L6947)

```lean
theorem cfSampleLogUpperRate (a : ℝ) (a0 : 0 ≤ a) (a1 : a ≤ 1) :
    a^2/4 ≤ (1+a)*Real.log (1+a)-a
```

- Checked inside [C26.cfSampleLogUpperRate / fd](C26.lean#L6950) · `(t : ℝ) (ht : t ∈ Icc 0 a) : HasDerivAt f (Real.log (1+t)-t/2) t`
- Checked inside [C26.cfSampleLogUpperRate / diff](C26.lean#L6954) · `: DifferentiableOn ℝ f (Icc 0 a)`
- Checked inside [C26.cfSampleLogUpperRate / mono](C26.lean#L6956) · `:= monotoneOn_of_deriv_nonneg (convex_Icc 0 a) diff.continuousOn (diff.mono interior_subset) (by intro t ht have h : t ∈ Icc 0 a := interior_subset ht rw [(fd t h).deriv] exact sub_nonneg.2 (cfSampleLogOnePlusLower t h.1 (h.2.trans a1)))`
- Checked inside [C26.cfSampleLogUpperRate / h](C26.lean#L6959) · `: t ∈ Icc 0 a`
- Checked inside [C26.cfSampleLogUpperRate / h](C26.lean#L6963) · `:= mono (left_mem_Icc.2 a0) (right_mem_Icc.2 a0) a0`
- Checked inside [C26.cfSampleLogUpperRate / zero](C26.lean#L6964) · `: f 0 = 0`

## Corollary 15.21 · The lower logarithmic rate.

For 0≤a<1, the expression (1−a)log(1−a)+a is at least a²/4.

Checked inline · 15. A complete transform followed by a short read · PDF code p. 98 · EPUB c15.xhtml · [C26.cfSampleLogLowerRate](C26.lean#L6974)

```lean
theorem cfSampleLogLowerRate (a : ℝ) (a0 : 0 ≤ a) (a1 : a < 1) :
    a^2/4 ≤ (1-a)*Real.log (1-a)+a
```

- Checked inside [C26.cfSampleLogLowerRate / pos](C26.lean#L6977) · `(t : ℝ) (ht : t ∈ Icc 0 a) : 0 < 1-t`
- Checked inside [C26.cfSampleLogLowerRate / fd](C26.lean#L6978) · `(t : ℝ) (ht : t ∈ Icc 0 a) : HasDerivAt f (-Real.log (1-t)-t/2) t`
- Checked inside [C26.cfSampleLogLowerRate / hpos](C26.lean#L6980) · `: 0 < 1 + -t`
- Checked inside [C26.cfSampleLogLowerRate / D](C26.lean#L6981) · `:= (cfSampleLogRateDeriv (-t) hpos).comp t (hasDerivAt_id t).neg`
- Checked inside [C26.cfSampleLogLowerRate / diff](C26.lean#L6987) · `: DifferentiableOn ℝ f (Icc 0 a)`
- Checked inside [C26.cfSampleLogLowerRate / mono](C26.lean#L6989) · `:= monotoneOn_of_deriv_nonneg (convex_Icc 0 a) diff.continuousOn (diff.mono interior_subset) (by intro t ht have h : t ∈ Icc 0 a := interior_subset ht rw [(fd t h).deriv] linarith [Real.log_le_sub_one_of_pos (pos t h), h.1])`
- Checked inside [C26.cfSampleLogLowerRate / h](C26.lean#L6992) · `: t ∈ Icc 0 a`
- Checked inside [C26.cfSampleLogLowerRate / h](C26.lean#L6995) · `:= mono (left_mem_Icc.2 a0) (right_mem_Icc.2 a0) a0`
- Checked inside [C26.cfSampleLogLowerRate / zero](C26.lean#L6996) · `: f 0 = 0`

## Lemma 15.22 · A polynomial bound for the fixed tilt.

For −1≤d≤1 we have exp(d/2)≤1+d/2+d²/4.

Checked inline · 15. A complete transform followed by a short read · PDF code p. 99 · EPUB c15.xhtml · [C26.cfSampleTiltPolynomial](C26.lean#L7006)

```lean
theorem cfSampleTiltPolynomial (d : ℝ) (lo : -1 ≤ d) (hi : d ≤ 1) :
    Real.exp (d/2) ≤ 1+d/2+d^2/4
```

- Checked inside [C26.cfSampleTiltPolynomial / hP](C26.lean#L7009) · `: 0 ≤ P`
- Checked inside [C26.cfSampleTiltPolynomial / base](C26.lean#L7010) · `: 0 ≤ 1-d/6`
- Checked inside [C26.cfSampleTiltPolynomial / tangent](C26.lean#L7011) · `: 1-d/6 ≤ Real.exp (-d/6)`
- Checked inside [C26.cfSampleTiltPolynomial / cube](C26.lean#L7013) · `:= pow_le_pow_left₀ base tangent 3`
- Checked inside [C26.cfSampleTiltPolynomial / scale](C26.lean#L7015) · `: (3:ℕ) * (-d/6) = -(d/2)`
- Checked inside [C26.cfSampleTiltPolynomial / hu](C26.lean#L7018) · `: 0 ≤ u`
- Checked inside [C26.cfSampleTiltPolynomial / identity](C26.lean#L7019) · `: P * (1-d/6)^3 - 1 = d^2 * (11+47*u+13*u^2+u^3)/864`
- Checked inside [C26.cfSampleTiltPolynomial / nonneg](C26.lean#L7023) · `: 0 ≤ d^2 * (11+47*u+13*u^2+u^3)/864`
- Checked inside [C26.cfSampleTiltPolynomial / lower](C26.lean#L7024) · `: 1 ≤ P * (1-d/6)^3`
- Checked inside [C26.cfSampleTiltPolynomial / h](C26.lean#L7025) · `:= lower.trans (mul_le_mul_of_nonneg_left cube hP)`

## Corollary 15.23 · The rate at the fixed tilt.

For −1≤d≤1, putting s=d/2 gives s(1+d)−(exp(s)−1)≥d²/4.

Checked inline · 15. A complete transform followed by a short read · PDF code p. 99 · EPUB c15.xhtml · [C26.cfSampleTiltRate](C26.lean#L7035)

```lean
theorem cfSampleTiltRate (d : ℝ) (lo : -1 ≤ d) (hi : d ≤ 1) :
    d^2/4 ≤ d/2*(1+d)-(Real.exp (d/2)-1)
```


## Theorem 15.24 · Both inclusive tails.

If m independent measurable readings lie almost surely between zero and B, with B>0 and each of mean one, then for 0<a<1 each of the events ∑Yᵢ≥m(1+a) and ∑Yᵢ≤m(1−a) has probability at most exp(−ma²/(4B)).

Checked inline · 15. A complete transform followed by a short read · PDF code p. 99 · EPUB c15.xhtml · [C26.cfSampleBoundedSumTails](C26.lean#L7051)

```lean
theorem cfSampleBoundedSumTails {m : ℕ} (B : ℝ) (hB : 0 < B)
    (Y : Fin m → Ω → ℝ) (meas : ∀ i, Measurable (Y i))
    (ind : iIndepFun Y μ)
    (range : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ Y i ω ∧ Y i ω ≤ B)
    (mean : ∀ i, ∫ ω, Y i ω ∂μ = 1) (ε : ℝ) (he : 0 < ε) (hlt : ε < 1)
      :
    μ.real {ω | (m:ℝ)*(1+ε) ≤ ∑ i, Y i ω} ≤ Real.exp (-(m:ℝ)*ε^2/(4*B))
      ∧
    μ.real {ω | (∑ i, Y i ω) ≤ (m:ℝ)*(1-ε)} ≤ Real.exp
      (-(m:ℝ)*ε^2/(4*B))
```

- Checked inside [C26.cfSampleBoundedSumTails / prob](C26.lean#L7061) · `: IsProbabilityMeasure μ`
- Checked inside [C26.cfSampleBoundedSumTails / eval](C26.lean#L7062) · `(ω : Ω) : (∑ i, Y i) ω = ∑ i, Y i ω`
- Checked inside [C26.cfSampleBoundedSumTails / exp_bound](C26.lean#L7064) · `(d : ℝ) (lo : -1 ≤ d) (hi : d ≤ 1) : Real.exp (-(d/2/B)*((m:ℝ)*(1+d))) * Real.exp ((m:ℝ)*((Real.exp (d/2)-1)/B)) ≤ Real.exp (-(m:ℝ)*d^2/(4*B))`
- Checked inside [C26.cfSampleBoundedSumTails / factor](C26.lean#L7070) · `: 0 ≤ (m:ℝ)/B`
- Checked inside [C26.cfSampleBoundedSumTails / h](C26.lean#L7071) · `:= mul_le_mul_of_nonneg_left (cfSampleTiltRate d lo hi) factor`
- Checked inside [C26.cfSampleBoundedSumTails / pos](C26.lean#L7081) · `: 0 ≤ ε/2/B`
- Checked inside [C26.cfSampleBoundedSumTails / neg](C26.lean#L7087) · `: -ε/2/B ≤ 0`
- Checked inside [C26.cfSampleBoundedSumTails / bound](C26.lean#L7091) · `:= (measure_le_le_exp_mul_mgf ((m:ℝ)*(1-ε)) neg int).trans (mul_le_mul_of_nonneg_left cap (Real.exp_pos _).le)`

## Theorem 15.25 · Uniform reads of a fixed frame.

Fix n,m>0 and a matrix W with orthonormal columns and scaled row energies at most B>0. Draw m independent uniform rows with replacement. For a unit coefficient vector and 0<a<1, the probability of absolute squared sketch error at least a is at most 2 exp(−ma²/(4B)). The sketch scales each read by √(n/m).

Checked inline · 15. A complete transform followed by a short read · PDF code p. 100 · EPUB c15.xhtml · [C26.cfSampleFixedSamplingTails](C26.lean#L7103)

```lean
theorem cfSampleFixedSamplingTails {n r m : ℕ} (hn : 0 < n) (hm : 0 <
  m)
    (B : ℝ) (hB : 0 < B) (W : Fin n → Fin r → ℝ)
    (orth : ∀ a b : Fin r, ∑ i, W i a * W i b = if a = b then 1 else 0)
    (rows : ∀ i, (n:ℝ) * ∑ j, (W i j)^2 ≤ B)
    (I : Fin m → Ω → Fin n) (meas : ∀ i, Measurable (I i))
    (ind : iIndepFun I μ) (law : ∀ i, HasLaw (I i) (uniformOn Set.univ)
      μ)
    (z : Fin r → ℝ) (unit : ∑ j, (z j)^2 = 1)
    (ε : ℝ) (he : 0 < ε) (hlt : ε < 1) :
    μ.real {ω | ε ≤ |(∑ k, (Real.sqrt ((n:ℝ)/m) *
        (∑ j, W (I k ω) j * z j))^2) - 1|}
      ≤ 2 * Real.exp (-(m:ℝ)*ε^2/(4*B))
```

- Checked inside [C26.cfSampleFixedSamplingTails / prob](C26.lean#L7116) · `: IsProbabilityMeasure μ`
- Checked inside [C26.cfSampleFixedSamplingTails / gmeas](C26.lean#L7119) · `: Measurable g`
- Checked inside [C26.cfSampleFixedSamplingTails / mx](C26.lean#L7120) · `: ∀ k, Measurable (X k)`
- Checked inside [C26.cfSampleFixedSamplingTails / ix](C26.lean#L7121) · `: iIndepFun X μ`
- Checked inside [C26.cfSampleFixedSamplingTails / bounds](C26.lean#L7122) · `(k : Fin m) : ∀ᵐ ω ∂μ, 0 ≤ X k ω ∧ X k ω ≤ B`
- Checked inside [C26.cfSampleFixedSamplingTails / c](C26.lean#L7125) · `:= Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (W (I k ω)) z`
- Checked inside [C26.cfSampleFixedSamplingTails / avg](C26.lean#L7130) · `(k : Fin m) : (∫ ω, X k ω ∂μ) = 1`
- Checked inside [C26.cfSampleFixedSamplingTails / npos](C26.lean#L7131) · `: (0:ℝ) < n`
- Checked inside [C26.cfSampleFixedSamplingTails / mpos](C26.lean#L7140) · `: (0:ℝ) < m`
- Checked inside [C26.cfSampleFixedSamplingTails / sub](C26.lean#L7143) · `: {ω | ε ≤ |(∑ k, (Real.sqrt ((n:ℝ)/m) * (∑ j, W (I k ω) j * z j))^2) - 1|} ⊆ U ∪ L`

## Theorem 15.26 · One sample for every coefficient vector.

Under the fixed-frame model with n,m>0, bound B>0 and 0<ε<1, the probability that any vector violates the closed relative squared-energy band is at most 2·9ʳ exp(−mε²/(16B)).

Checked inline · 15. A complete transform followed by a short read · PDF code p. 101 · EPUB c15.xhtml · [C26.cfSampleFixedSamplingUniform](C26.lean#L7170)

```lean
theorem cfSampleFixedSamplingUniform {n r m : ℕ} (hn : 0 < n) (hm : 0 <
  m)
    (B : ℝ) (hB : 0 < B) (W : Fin n → Fin r → ℝ)
    (orth : ∀ a b : Fin r, ∑ i, W i a * W i b = if a = b then 1 else 0)
    (rows : ∀ i, (n:ℝ) * ∑ j, (W i j)^2 ≤ B)
    (I : Fin m → Ω → Fin n) (meas : ∀ i, Measurable (I i))
    (ind : iIndepFun I μ) (law : ∀ i, HasLaw (I i) (uniformOn Set.univ)
      μ)
    (ε : ℝ) (he : 0 < ε) (hlt : ε < 1) :
    let row := fun k ω => WithLp.toLp 2 (fun j => Real.sqrt (n:ℝ) * W
      (I k ω) j)
    μ {ω | ∃ u : EuclideanSpace ℝ (Fin r),
      ε * ‖u‖^2 < |C26.cfSketchEnergy row u ω - ‖u‖^2|} ≤
      (↑(9^r : ℕ) : ENNReal) * ENNReal.ofReal (2 * Real.exp
        (-(m:ℝ)*ε^2/(16*B)))
```

- Checked inside [C26.cfSampleFixedSamplingUniform / prob](C26.lean#L7185) · `: IsProbabilityMeasure μ`
- Checked inside [C26.cfSampleFixedSamplingUniform / energy](C26.lean#L7188) · `(u : EuclideanSpace ℝ (Fin r)) (ω : Ω) : C26.cfSketchEnergy row u ω = ∑ k, (Real.sqrt ((n:ℝ)/m) * (∑ j, W (I k ω) j * u j))^2`
- Checked inside [C26.cfSampleFixedSamplingUniform / reading](C26.lean#L7195) · `: innerSL ℝ u (row k ω) = Real.sqrt (n:ℝ) * ∑ j, W (I k ω) j * u j`
- Checked inside [C26.cfSampleFixedSamplingUniform / cut](C26.lean#L7204) · `(u : EuclideanSpace ℝ (Fin r)) (h : ‖u‖ = 1) : μ {ω | ε/2 < |C26.cfSketchEnergy row u ω - 1|} ≤ P`
- Checked inside [C26.cfSampleFixedSamplingUniform / unit](C26.lean#L7206) · `: ∑ j, (u j)^2 = 1`
- Checked inside [C26.cfSampleFixedSamplingUniform / tail](C26.lean#L7208) · `:= cfSampleFixedSamplingTails hn hm B hB W orth rows I meas ind law (fun j => u j) unit (ε/2) (by positivity) (by linarith)`
- Checked inside [C26.cfSampleFixedSamplingUniform / sub](C26.lean#L7213) · `: {ω | ε/2 < |C26.cfSketchEnergy row u ω - 1|} ⊆ D`
- Checked inside [C26.cfSampleFixedSamplingUniform / rate](C26.lean#L7219) · `: -(m:ℝ)*(ε/2)^2/(4*B) = -(m:ℝ)*ε^2/(16*B)`
- Checked inside [C26.cfSampleFixedSamplingUniform / q](C26.lean#L7224) · `:= C26.cfQuarterNetTransfer (μ := μ) (LinearIsometry.id : EuclideanSpace ℝ (Fin r) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r)) row ε P cut`

## Lemma 15.27 · Translate a tail bound into a row budget.

For β>0, if t≥r log 9+log(2/β), then 2·9ʳ exp(−t)≤β.

Checked inline · 15. A complete transform followed by a short read · PDF code p. 101 · EPUB c15.xhtml · [C26.cfSampleLogBudget](C26.lean#L7235)

```lean
theorem cfSampleLogBudget (r : ℕ) (t β : ℝ) (β0 : 0 < β)
    (budget : (r:ℝ)*Real.log 9 + Real.log (2/β) ≤ t) :
    (9:ℝ)^r*(2*Real.exp (-t)) ≤ β
```

- Checked inside [C26.cfSampleLogBudget / h](C26.lean#L7238) · `:= Real.exp_le_exp.mpr budget`

## Proposition 15.28 · Combine two randomness budgets.

On a product of probability spaces let E be a measurable failure event. If the first-stage good set G is measurable with complement of measure at most γ, and every fiber of E over G has measure at most β with 0≤β≤1, then E has measure at most γ+(1−γ)β.

Checked inline · 15. A complete transform followed by a short read · PDF code p. 102 · EPUB c15.xhtml · [C26.cfSampleCombinedBudget](C26.lean#L7258)

```lean
theorem cfSampleCombinedBudget (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (E : Set (X × Y)) (Emeas : MeasurableSet E)
    (G : Set X) (Gmeas : MeasurableSet G)
    (γ β : ℝ) (β0 : 0 ≤ β) (β1 : β ≤ 1)
    (first : μ.real Gᶜ ≤ γ)
    (fiber : ∀ x ∈ G, ν.real (Prod.mk x ⁻¹' E) ≤ β) :
    (μ.prod ν).real E ≤ γ + (1-γ)*β
```

- Checked inside [C26.cfSampleCombinedBudget / mbad](C26.lean#L7269) · `: Measurable bad`
- Checked inside [C26.cfSampleCombinedBudget / bound](C26.lean#L7270) · `: μ.prod ν E ≤ μ Gᶜ + b*μ G`
- Checked inside [C26.cfSampleCombinedBudget / hbad](C26.lean#L7287) · `: μ Gᶜ ≠ ∞`
- Checked inside [C26.cfSampleCombinedBudget / hgood](C26.lean#L7288) · `: b * μ G ≠ ∞`
- Checked inside [C26.cfSampleCombinedBudget / real_bound](C26.lean#L7290) · `:= ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hbad,hgood⟩) bound`
- Checked inside [C26.cfSampleCombinedBudget / good_eq](C26.lean#L7294) · `: μ.real G = 1-μ.real Gᶜ`
- Checked inside [C26.cfSampleCombinedBudget / h](C26.lean#L7295) · `:= measureReal_compl (μ := μ) Gmeas.compl`

## Theorem 15.29 · A measurable two-stage sampling model.

Let W be a random matrix with measurable entries, n>0 rows and r columns that are orthonormal almost surely. Suppose the chance that any scaled row energy exceeds B>0 is at most γ. On a separate probability space draw m>0 independent uniform row indices, and give the two stages their product law. If 0<ε<1, 0<β≤1 and mε²/(16B)≥r log 9+log(2/β), the probability of uniform strict failure is at most γ+(1−γ)β.

Checked inline · 15. A complete transform followed by a short read · PDF code p. 102 · EPUB c15.xhtml · [C26.cfSampleSampleAfterMixing](C26.lean#L7309)

```lean
theorem cfSampleSampleAfterMixing (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {n r m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (W : X → Fin n → Fin r → ℝ) (wm : ∀ i j, Measurable (fun x => W x i
      j))
    (orth : ∀ᵐ x ∂μ, ∀ a b : Fin r,
      ∑ i, W x i a * W x i b = if a = b then 1 else 0)
    (B : ℝ) (hB : 0 < B) (γ : ℝ)
    (first : μ.real {x | ∃ i, B < (n:ℝ) * ∑ j, (W x i j)^2} ≤ γ)
    (I : Fin m → Y → Fin n) (im : ∀ k, Measurable (I k))
    (ind : iIndepFun I ν) (law : ∀ k, HasLaw (I k) (uniformOn Set.univ)
      ν)
    (ε : ℝ) (he : 0 < ε) (hlt : ε < 1)
    (β : ℝ) (β0 : 0 < β) (β1 : β ≤ 1)
    (budget : (r:ℝ)*Real.log 9 + Real.log (2/β) ≤ (m:ℝ)*ε^2/(16*B)) :
    let row := fun k (p : X × Y) => WithLp.toLp 2
      (fun j => Real.sqrt (n:ℝ) * W p.1 (I k p.2) j)
    (μ.prod ν).real {p | ∃ u : EuclideanSpace ℝ (Fin r),
      ε * ‖u‖^2 < |C26.cfSketchEnergy row u p - ‖u‖^2|} ≤ γ + (1-γ)*β
```

- Checked inside [C26.cfSampleSampleAfterMixing / Gmeas](C26.lean#L7337) · `: MeasurableSet G`
- Checked inside [C26.cfSampleSampleAfterMixing / mrow](C26.lean#L7346) · `: Measurable (fun x => ∑ j : Fin r, (W x i j)^2)`
- Checked inside [C26.cfSampleSampleAfterMixing / row_meas](C26.lean#L7351) · `(k) : Measurable (row k)`
- Checked inside [C26.cfSampleSampleAfterMixing / eq](C26.lean#L7356) · `: (fun p : X × Y => W p.1 (I k p.2) j) = (fun p => ∑ i : Fin n, if I k p.2 = i then W p.1 i j else 0)`
- Checked inside [C26.cfSampleSampleAfterMixing / Emeas](C26.lean#L7368) · `: MeasurableSet E`
- Checked inside [C26.cfSampleSampleAfterMixing / null_bad](C26.lean#L7373) · `: μ.real {x | ¬ isFrame x} = 0`
- Checked inside [C26.cfSampleSampleAfterMixing / sub](C26.lean#L7376) · `: Gᶜ ⊆ F ∪ {x | ¬isFrame x}`
- Checked inside [C26.cfSampleSampleAfterMixing / first_le](C26.lean#L7384) · `: μ.real Gᶜ ≤ γ`
- Checked inside [C26.cfSampleSampleAfterMixing / βbound](C26.lean#L7388) · `: (↑(9^r : ℕ):ENNReal) * ENNReal.ofReal (2 * Real.exp (-(m:ℝ)*ε^2/(16*B))) ≤ ENNReal.ofReal β`
- Checked inside [C26.cfSampleSampleAfterMixing / section_bound](C26.lean#L7396) · `(x : X) (hx : x ∈ G) : ν.real (Prod.mk x ⁻¹' E) ≤ β`
- Checked inside [C26.cfSampleSampleAfterMixing / h](C26.lean#L7398) · `:= cfSampleFixedSamplingUniform hn hm B hB (W x) hx.1 hx.2 I im ind law ε he hlt`

## Theorem 15.30 · Mix, then sample with the smaller budget.

Let n,r,m>0, let Q have orthonormal columns and let H be a flat orthogonal matrix of order n. Use an independent fair sign diagonal on the first probability space and independent uniform row indices on the second. Choose B as the smaller of 2r log(2nr/γ) and (128/49)log(2n5ʳ/γ) before either draw, with 0<γ<1. If 0<ε<1, 0<β≤1 and mε²/(16B)≥r log 9+log(2/β), some coefficient vector fails the closed relative squared-energy band with probability at most γ+(1−γ)β.

Checked inline · 15. A complete transform followed by a short read · PDF code p. 103 · EPUB c15.xhtml · [C26.cfSampleSignedMixingAndSamplingBest](C26.lean#L7411)

```lean
theorem cfSampleSignedMixingAndSamplingBest {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν :
      Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {n r m : ℕ} (hn : 0 < n) (hr : 0 < r) (hm : 0 < m)
    (S : Fin n → X → ℝ) (sm : ∀ k, Measurable (S k))
    (si : iIndepFun S μ)
    (sl : ∀ k, HasLaw (S k) (bernoulliMeasure 1 (-1) C26.cfFairHalf) μ)
    (H : Fin n → Fin n → ℝ) (Q : Fin n → Fin r → ℝ)
    (flat : ∀ i k, (H i k)^2 = 1/(n:ℝ))
    (orthH : ∀ a b : Fin n, ∑ i, H i a * H i b = if a = b then 1 else
      0)
    (orthQ : ∀ a b : Fin r, ∑ i, Q i a * Q i b = if a = b then 1 else
      0)
    (I : Fin m → Y → Fin n) (im : ∀ k, Measurable (I k))
    (ind : iIndepFun I ν) (law : ∀ k, HasLaw (I k) (uniformOn Set.univ)
      ν)
    (ε : ℝ) (he : 0 < ε) (he1 : ε < 1)
    (γ : ℝ) (hg : 0 < γ) (hg1 : γ < 1)
    (β : ℝ) (β0 : 0 < β) (β1 : β ≤ 1)
    (budget :
      let B := min ((2*r:ℝ)*Real.log (2*n*r/γ))
        ((128/49:ℝ)*Real.log (2*n*5^r/γ))
      (r:ℝ)*Real.log 9 + Real.log (2/β) ≤ (m:ℝ)*ε^2/(16*B)) :
    let row := fun k (p : X × Y) => WithLp.toLp 2
      (fun j => Real.sqrt (n:ℝ) * C26.cfMixedEntry S H Q (I k p.2) j
        p.1)
    (μ.prod ν).real {p | ∃ u : EuclideanSpace ℝ (Fin r),
      ε * ‖u‖^2 < |C26.cfSketchEnergy row u p - ‖u‖^2|} ≤ γ + (1-γ)*β
```

- Checked inside [C26.cfSampleSignedMixingAndSamplingBest / logpos](C26.lean#L7445) · `(u : ℝ) (hu : 1 ≤ u) : 0 < Real.log (2*n*u/γ)`
- Checked inside [C26.cfSampleSignedMixingAndSamplingBest / n1](C26.lean#L7448) · `: (1:ℝ) ≤ n`
- Checked inside [C26.cfSampleSignedMixingAndSamplingBest / two](C26.lean#L7449) · `: (2:ℝ) ≤ 2*n*u`
- Checked inside [C26.cfSampleSignedMixingAndSamplingBest / r1](C26.lean#L7453) · `: (1:ℝ) ≤ r`
- Checked inside [C26.cfSampleSignedMixingAndSamplingBest / rpos](C26.lean#L7454) · `: (0:ℝ) < r`
- Checked inside [C26.cfSampleSignedMixingAndSamplingBest / p1](C26.lean#L7455) · `: (1:ℝ) ≤ 5^r`
- Checked inside [C26.cfSampleSignedMixingAndSamplingBest / entry_pos](C26.lean#L7456) · `: 0 < entry`
- Checked inside [C26.cfSampleSignedMixingAndSamplingBest / net_pos](C26.lean#L7459) · `: 0 < net`
- Checked inside [C26.cfSampleSignedMixingAndSamplingBest / hB](C26.lean#L7462) · `: 0 < B`
- Checked inside [C26.cfSampleSignedMixingAndSamplingBest / wm](C26.lean#L7463) · `(i j) : Measurable (fun x => W x i j)`
- Checked inside [C26.cfSampleSignedMixingAndSamplingBest / orth](C26.lean#L7467) · `: ∀ᵐ x ∂μ, ∀ a b : Fin r, ∑ i, W x i a * W x i b = if a = b then 1 else 0`
- Checked inside [C26.cfSampleSignedMixingAndSamplingBest / unit](C26.lean#L7471) · `(j : Fin r) : ∑ k, (Q k j)^2 = 1`
- Checked inside [C26.cfSampleSignedMixingAndSamplingBest / first](C26.lean#L7473) · `: μ.real {x | ∃ i, B < (n:ℝ) * ∑ j, (W x i j)^2} ≤ γ`

## Example 15.31 · An exact two-stage count.

With 100 labels at each stage, declare the first row bad and all its outcomes failures. In every other row let the continuation fail exactly when its label matches the row label. There are 199 failures.

Checked inline · 15. A complete transform followed by a short read · PDF code p. 104 · EPUB c15.xhtml · [C26.cfSampleAttainCount](C26.lean#L7489)

```lean
theorem cfSampleAttainCount :
    (∑ i : Fin 100, ((if i = 0 then Finset.univ else {i}) : Finset (Fin
      100)).card)
      = 199
```

- Checked inside [C26.cfSampleAttainCount / hsub](C26.lean#L7494) · `: ({0} : Finset (Fin 100)) ⊆ Finset.univ`
- Checked inside [C26.cfSampleAttainCount / h](C26.lean#L7498) · `: (∑ i ∈ (Finset.univ : Finset (Fin 100)) \ {0}, ((if i = 0 then Finset.univ else {i}) : Finset (Fin 100)).card) = 99`
- Checked inside [C26.cfSampleAttainCount / ne](C26.lean#L7505) · `: i ≠ 0`

## Lemma 16.1 · Two coordinates of sensitivity.

For a row (a,b) and a coefficient direction (x,y), the deficit in the squared Cauchy–Schwarz bound equals the square of ay−bx. Verify the identity over integers, which also checks the cleared formula on a rational grid.

Checked inline · 16. A row seen from the column space · PDF code p. 105 · EPUB c16.xhtml · [C26.rsPlane](C26.lean#L7534)

```lean
theorem rsPlane (a b x y : Int) :
    (a*x+b*y)*(a*x+b*y) + (a*y-b*x)*(a*y-b*x) =
      (a*a+b*b)*(x*x+y*y)
```


## Theorem 16.2 · The sharp coordinate constant.

For an orthonormal-column frame W the least admissible constant at row i is ℓᵢ.

Checked inline · 16. A row seen from the column space · PDF code p. 105 · EPUB c16.xhtml · [C26.rsLeastScore](C26.lean#L7569)

```lean
theorem rsLeastScore (W : Fin n → Fin r → ℝ)
    (orth : ∀ a b : Fin r, ∑ i, W i a * W i b = if a = b then 1 else 0)
    (i : Fin n) : IsLeast (rsAdmissible (Set.range (rsEval W)) i)
      (rsScore W i)
```

- Checked inside [C26.rsLeastScore / ss](C26.lean#L7573) · `: 0 ≤ rsScore W i`
- Checked inside [C26.rsLeastScore / energy](C26.lean#L7574) · `(z : Fin r → ℝ) : ∑ k, (rsEval W z k)^2 = ∑ j, (z j)^2`
- Checked inside [C26.rsLeastScore / reading](C26.lean#L7586) · `: rsEval W (W i) i = rsScore W i`
- Checked inside [C26.rsLeastScore / v](C26.lean#L7588) · `:= h (rsEval W (W i)) ⟨W i, rfl⟩`

## Corollary 16.3 · The largest visible fraction.

If W has at least one column and its columns are orthonormal, the largest ratio yᵢ²/‖y‖² for nonzero range vectors y is ℓᵢ.

Checked inline · 16. A row seen from the column space · PDF code p. 106 · EPUB c16.xhtml · [C26.rsGreatestRatio](C26.lean#L7601)

```lean
theorem rsGreatestRatio (W : Fin n → Fin r → ℝ)
    (orth : ∀ a b : Fin r, ∑ i, W i a * W i b = if a = b then 1 else 0)
    (hr : 0 < r) (i : Fin n) :
    IsGreatest {q | ∃ y ∈ Set.range (rsEval W), y ≠ 0 ∧
      q = (y i)^2 / (∑ k, (y k)^2)} (rsScore W i)
```

- Checked inside [C26.rsGreatestRatio / cap](C26.lean#L7607) · `:= (rsLeastScore W orth i).1`
- Checked inside [C26.rsGreatestRatio / energy](C26.lean#L7608) · `(z : Fin r → ℝ) : ∑ k, (rsEval W z k)^2 = ∑ j, (z j)^2`
- Checked inside [C26.rsGreatestRatio / eu](C26.lean#L7615) · `: ∑ k, (rsEval W z k)^2 = 1`
- Checked inside [C26.rsGreatestRatio / le](C26.lean#L7621) · `:= cap.2 (rsEval W z) ⟨z, rfl⟩`
- Checked inside [C26.rsGreatestRatio / at_i](C26.lean#L7625) · `: rsEval W (W i) i = rsScore W i`
- Checked inside [C26.rsGreatestRatio / at_zero](C26.lean#L7629) · `: rsEval W (W i) i = 0`
- Checked inside [C26.rsGreatestRatio / pos](C26.lean#L7637) · `: 0 < ∑ k, (y k)^2`

## Proposition 16.4 · Nested ranges.

If two orthonormal frames U and V have nested ranges, with the range of U contained in that of V, then ℓᵢ(U) ≤ ℓᵢ(V) at every row i.

Checked inline · 16. A row seen from the column space · PDF code p. 106 · EPUB c16.xhtml · [C26.rsNestedScore](C26.lean#L7649)

```lean
theorem rsNestedScore {s : ℕ} (U : Fin n → Fin r → ℝ)
    (V : Fin n → Fin s → ℝ)
    (uo : ∀ a b : Fin r, ∑ i, U i a * U i b = if a = b then 1 else 0)
    (vo : ∀ a b : Fin s, ∑ i, V i a * V i b = if a = b then 1 else 0)
    (h : Set.range (rsEval U) ⊆ Set.range (rsEval V)) (i : Fin n) :
    rsScore U i ≤ rsScore V i
```

- Checked inside [C26.rsNestedScore / bv](C26.lean#L7655) · `:= (rsLeastScore V vo i).1`

## Corollary 16.5 · Equal ranges.

Two orthonormal frames with the same range have the same score in every row.

Checked inline · 16. A row seen from the column space · PDF code p. 106 · EPUB c16.xhtml · [C26.rsEqualRangeScore](C26.lean#L7665)

```lean
theorem rsEqualRangeScore {s : ℕ} (U : Fin n → Fin r → ℝ)
    (V : Fin n → Fin s → ℝ)
    (uo : ∀ a b : Fin r, ∑ i, U i a * U i b = if a = b then 1 else 0)
    (vo : ∀ a b : Fin s, ∑ i, V i a * V i b = if a = b then 1 else 0)
    (h : Set.range (rsEval U) = Set.range (rsEval V)) (i : Fin n) :
    rsScore U i = rsScore V i :=
  le_antisymm (rsNestedScore U V uo vo h.le i) (rsNestedScore V U vo uo
    h.ge i)
```


## Proposition 16.6 · Read the projector diagonal.

For a real matrix W, the i-th diagonal entry of WWᵀ is the squared length ℓᵢ of row i.

Checked inline · 16. A row seen from the column space · PDF code p. 107 · EPUB c16.xhtml · [C26.rsProjectionDiagonal](C26.lean#L7681)

```lean
theorem rsProjectionDiagonal (W : Fin n → Fin r → ℝ) (i : Fin n) :
    rsEval W (fun a => ∑ j, W j a * (if j = i then 1 else 0)) i =
      rsScore W i
```


## Lemma 16.7 · Two disjoint regions.

For m > 0 the two normalized columns form an orthonormal frame.

Checked inline · 16. A row seen from the column space · PDF code p. 107 · EPUB c16.xhtml · [C26.rsRegionGram](C26.lean#L7706)

```lean
theorem rsRegionGram (m : ℕ) (hm : 0 < m) (a b : Fin 2) :
    ∑ i, rsTwoRegion m i a * rsTwoRegion m i b = if a = b then 1 else 0
```

- Checked inside [C26.rsRegionGram / hmR](C26.lean#L7709) · `: 0 < (m:ℝ)`
- Checked inside [C26.rsRegionGram / hs](C26.lean#L7710) · `: Real.sqrt (m:ℝ) ≠ 0`
- Checked inside [C26.rsRegionGram / eq](C26.lean#L7711) · `: (m:ℝ) * ((Real.sqrt (m:ℝ))⁻¹ * (Real.sqrt (m:ℝ))⁻¹) = 1`

## Proposition 16.8 · The two regional scores.

For m > 0 the solitary row has score one and the ordinary rows have score 1/m.

Checked inline · 16. A row seen from the column space · PDF code p. 107 · EPUB c16.xhtml · [C26.rsRegionScores](C26.lean#L7725)

```lean
theorem rsRegionScores (m : ℕ) (hm : 0 < m) (i : Fin (m+1)) :
    rsScore (rsTwoRegion m) i = if i = 0 then 1 else (m:ℝ)⁻¹
```

- Checked inside [C26.rsRegionScores / h](C26.lean#L7727) · `: 0 < (m:ℝ)`

## Lemma 16.9 · An explicit change of units.

For m > 0 the raw design and the normalized frame have the same range.

Checked inline · 16. A row seen from the column space · PDF code p. 107 · EPUB c16.xhtml · [C26.rsRegionRange](C26.lean#L7750)

```lean
theorem rsRegionRange (m : ℕ) (hm : 0 < m) :
    Set.range (rsEval (rsTwoRegionDesign m)) = Set.range (rsEval
      (rsTwoRegion m))
```

- Checked inside [C26.rsRegionRange / h](C26.lean#L7753) · `: Real.sqrt (m:ℝ) ≠ 0`

## Exercise 16.10 · A small entry with a large vote. ★★

Take m = 1000 in the raw design. Compare the probabilities of choosing its solitary row by squared raw row lengths and by leverage.

Checked inline · 16. A row seen from the column space · PDF code p. 108 · EPUB c16.xhtml · [C26.rsRareRow](C26.lean#L7787)

```lean
theorem rsRareRow :
    rsScore (rsTwoRegionDesign 1000) 0 / (∑ i, rsScore
      (rsTwoRegionDesign 1000) i) =
        1/10000001 ∧
    rsScore (rsTwoRegion 1000) 0 / (∑ i, rsScore (rsTwoRegion 1000) i)
      = 1/2
```

- Checked inside [C26.rsRareRow / trace](C26.lean#L7793) · `: (∑ i, rsScore (rsTwoRegion 1000) i) = 2`
- Checked inside [C26.rsRareRow / norms](C26.lean#L7796) · `(i : Fin (1000+1)) : rsScore (rsTwoRegionDesign 1000) i = if i = 0 then 1/10000 else 1`

## Lemma 16.11 · The Gram entries after deletion.

For an orthonormal-column frame, the entry at a,b of the Gram matrix after deleting row i is the corresponding identity entry minus WᵢₐWᵢᵦ.

Checked inline · 16. A row seen from the column space · PDF code p. 108 · EPUB c16.xhtml · [C26.rsDeletionGram](C26.lean#L7820)

```lean
theorem rsDeletionGram (W : Fin n → Fin r → ℝ)
    (orth : ∀ a b : Fin r, ∑ j, W j a * W j b = if a = b then 1 else 0)
    (i : Fin n) (a b : Fin r) :
    ∑ j ∈ Finset.univ.erase i, W j a * W j b =
      (if a = b then 1 else 0) - W i a * W i b
```

- Checked inside [C26.rsDeletionGram / h](C26.lean#L7825) · `:= Finset.sum_erase_add Finset.univ (fun j => W j a * W j b) (Finset.mem_univ i)`

## Proposition 16.12 · The action of the Gram downdate.

Under the same frame hypothesis, the action of the new Gram matrix on z has coordinate a equal to zₐ minus Wᵢₐ times the i-th reading of Wz.

Checked inline · 16. A row seen from the column space · PDF code p. 108 · EPUB c16.xhtml · [C26.rsDeletionAction](C26.lean#L7837)

```lean
theorem rsDeletionAction (W : Fin n → Fin r → ℝ)
    (orth : ∀ a b : Fin r, ∑ j, W j a * W j b = if a = b then 1 else 0)
    (i : Fin n) (z : Fin r → ℝ) (a : Fin r) :
    ∑ b, (∑ j ∈ Finset.univ.erase i, W j a * W j b) * z b =
      z a - W i a * rsEval W z i
```


## Corollary 16.13 · The row and its perpendicular directions.

The new Gram matrix maps wᵢ to (1−ℓᵢ)wᵢ and fixes every coefficient vector whose i-th reading vanishes.

Checked inline · 16. A row seen from the column space · PDF code p. 109 · EPUB c16.xhtml · [C26.rsDeletionDirections](C26.lean#L7855)

```lean
theorem rsDeletionDirections (W : Fin n → Fin r → ℝ)
    (orth : ∀ a b : Fin r, ∑ j, W j a * W j b = if a = b then 1 else 0)
    (i : Fin n) (a : Fin r) :
    (∑ b, (∑ j ∈ Finset.univ.erase i, W j a * W j b) * W i b =
      (1 - rsScore W i) * W i a) ∧
    (∀ z : Fin r → ℝ, rsEval W z i = 0 →
      ∑ b, (∑ j ∈ Finset.univ.erase i, W j a * W j b) * z b = z a) :=
        by
  have reading : rsEval W (W i) i = rsScore W i
```

- Checked inside [C26.rsDeletionDirections / reading](C26.lean#L7863) · `: rsEval W (W i) i = rsScore W i`

## Proposition 16.14 · A deletion determinant.

In two dimensions the determinant of the rank one downdate with diagonal base tI and vector (a,b) is t times t−a²−b² in parentheses.

Checked inline · 16. A row seen from the column space · PDF code p. 109 · EPUB c16.xhtml · [C26.rsDeletion](C26.lean#L7878)

```lean
theorem rsDeletion (t a b : Int) :
    (t-a*a)*(t-b*b) - (a*b)*(a*b) = t*(t-a*a-b*b)
```


## Theorem 16.15 · An output supported on the deleted row.

For an orthonormal-column frame the range contains a nonzero output supported only at i exactly when ℓᵢ = 1.

Checked inline · 16. A row seen from the column space · PDF code p. 109 · EPUB c16.xhtml · [C26.rsDeletionSupport](C26.lean#L7892)

```lean
theorem rsDeletionSupport (W : Fin n → Fin r → ℝ)
    (orth : ∀ a b : Fin r, ∑ i, W i a * W i b = if a = b then 1 else 0)
    (i : Fin n) :
    (∃ y ∈ Set.range (rsEval W), y ≠ 0 ∧ ∀ j, j ≠ i → y j = 0) ↔
      rsScore W i = 1
```

- Checked inside [C26.rsDeletionSupport / cap](C26.lean#L7898) · `: rsScore W i ≤ 1`
- Checked inside [C26.rsDeletionSupport / nz](C26.lean#L7901) · `: y i ≠ 0`
- Checked inside [C26.rsDeletionSupport / e](C26.lean#L7909) · `: (∑ j, (y j)^2) = (y i)^2`
- Checked inside [C26.rsDeletionSupport / h](C26.lean#L7914) · `:= (rsLeastScore W orth i).1.2 y hy`
- Checked inside [C26.rsDeletionSupport / c](C26.lean#L7916) · `: 1 ≤ rsScore W i`
- Checked inside [C26.rsDeletionSupport / yi](C26.lean#L7922) · `: y i = 1`
- Checked inside [C26.rsDeletionSupport / e](C26.lean#L7923) · `: ∑ j, (y j)^2 = 1`
- Checked inside [C26.rsDeletionSupport / rest](C26.lean#L7925) · `: ∑ j ∈ Finset.univ.erase i, (y j)^2 = 0`
- Checked inside [C26.rsDeletionSupport / sum](C26.lean#L7926) · `:= Finset.sum_erase_add Finset.univ (fun j => (y j)^2) (Finset.mem_univ i)`
- Checked inside [C26.rsDeletionSupport / zero](C26.lean#L7932) · `: y i = 0`
- Checked inside [C26.rsDeletionSupport / nonneg](C26.lean#L7935) · `: ∀ k ∈ Finset.univ.erase i, 0 ≤ (y k)^2`
- Checked inside [C26.rsDeletionSupport / hj](C26.lean#L7937) · `:= Finset.single_le_sum nonneg (Finset.mem_erase.mpr ⟨ne, Finset.mem_univ j⟩)`

## Corollary 16.16 · Indistinguishable retained readings.

For an orthonormal-column frame two distinct outputs agree on every retained coordinate exactly when ℓᵢ = 1.

Checked inline · 16. A row seen from the column space · PDF code p. 110 · EPUB c16.xhtml · [C26.rsRestrictionLoses](C26.lean#L7949)

```lean
theorem rsRestrictionLoses (W : Fin n → Fin r → ℝ)
    (orth : ∀ a b : Fin r, ∑ i, W i a * W i b = if a = b then 1 else 0)
    (i : Fin n) :
    (∃ x ∈ Set.range (rsEval W), ∃ y ∈ Set.range (rsEval W),
        x ≠ y ∧ ∀ j, j ≠ i → x j = y j) ↔ rsScore W i = 1
```

- Checked inside [C26.rsRestrictionLoses / sub](C26.lean#L7955) · `(a b : Fin r → ℝ) : rsEval W (a - b) = rsEval W a - rsEval W b`
- Checked inside [C26.rsRestrictionLoses / zero](C26.lean#L7960) · `: rsEval W 0 = 0`

## Theorem 16.17 · When deleting a row lowers rank.

Suppose the linear design A and the orthonormal-column frame W have the same output range. The rank of D composed with A is strictly less than the rank of A exactly when ℓᵢ = 1.

Checked inline · 16. A row seen from the column space · PDF code p. 110 · EPUB c16.xhtml · [C26.rsColumnRankDrop](C26.lean#L7999)

```lean
theorem rsColumnRankDrop {d : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (W : Fin n → Fin r → ℝ)
    (orth : ∀ a b : Fin r, ∑ j, W j a * W j b = if a = b then 1 else 0)
    (same : LinearMap.range A = LinearMap.range (rsFrame W)) (i : Fin
      n) :
    (Module.finrank ℝ (LinearMap.range ((rsDelete i).comp A)) <
      Module.finrank ℝ (LinearMap.range A)) ↔ rsScore W i = 1
```

- Checked inside [C26.rsColumnRankDrop / images](C26.lean#L8007) · `: LinearMap.range F = LinearMap.range ((rsDelete i).comp A)`
- Checked inside [C26.rsColumnRankDrop / loss](C26.lean#L8013) · `: (Module.finrank ℝ (LinearMap.range F) < Module.finrank ℝ (LinearMap.range A)) ↔ LinearMap.ker F ≠ ⊥`
- Checked inside [C26.rsColumnRankDrop / relation](C26.lean#L8015) · `:= F.finrank_range_add_finrank_ker`
- Checked inside [C26.rsColumnRankDrop / pos](C26.lean#L8021) · `: 0 < Module.finrank ℝ (LinearMap.ker F)`
- Checked inside [C26.rsColumnRankDrop / supported](C26.lean#L8025) · `: LinearMap.ker F ≠ ⊥ ↔ ∃ y ∈ Set.range (rsEval W), y ≠ 0 ∧ ∀ j, j ≠ i → y j = 0`
- Checked inside [C26.rsColumnRankDrop / hx0](C26.lean#L8031) · `: F x = 0`
- Checked inside [C26.rsColumnRankDrop / frame](C26.lean#L8032) · `: x.val ∈ LinearMap.range (rsFrame W)`
- Checked inside [C26.rsColumnRankDrop / frame](C26.lean#L8038) · `: y ∈ LinearMap.range (rsFrame W)`

## Exercise 16.18 · An obligation to several rows. ★★★

Suppose three scores, scaled by a common denominator d, have numerators a,b,c summing to twice d. Show that removing two designated rows leaves a total score at most d in the remaining row. Deduce a lower bound for the removed mass. Does this assert that the two rows span?

Checked inline · 16. A row seen from the column space · PDF code p. 111 · EPUB c16.xhtml · [C26.rsRemoved](C26.lean#L8055)

```lean
theorem rsRemoved (a b c d : Nat)
    (h : a+b+c = 2*d) (hc : c ≤ d) :
    d ≤ a+b
```


## Lemma 16.19 · The repeated-row frame.

The two columns of this three-row example are orthonormal.

Checked inline · 16. A row seen from the column space · PDF code p. 111 · EPUB c16.xhtml · [C26.rsRepeatedGram](C26.lean#L8076)

```lean
theorem rsRepeatedGram (a b : Fin 2) :
    ∑ i, rsRepeatedPair i a * rsRepeatedPair i b = if a = b then 1 else
      0
```

- Checked inside [C26.rsRepeatedGram / h](C26.lean#L8079) · `: Real.sqrt (2:ℝ) * Real.sqrt 2 = 2`
- Checked inside [C26.rsRepeatedGram / q](C26.lean#L8081) · `: (Real.sqrt (2:ℝ))⁻¹ * (Real.sqrt 2)⁻¹ = 1/2`

## Counterexample 16.20 · A full unit of mass can miss a direction.

The first two rows carry leverage mass one but have a common nonzero vector in their nullspace.

Checked inline · 16. A row seen from the column space · PDF code p. 111 · EPUB c16.xhtml · [C26.rsMassCounterexample](C26.lean#L8093)

```lean
theorem rsMassCounterexample :
    rsScore rsRepeatedPair 0 = 1/2 ∧ rsScore rsRepeatedPair 1 = 1/2 ∧
      rsScore rsRepeatedPair 2 = 1 ∧
    ∃ z : Fin 2 → ℝ, z ≠ 0 ∧ rsEval rsRepeatedPair z 0 = 0 ∧ rsEval
      rsRepeatedPair z 1 = 0
```

- Checked inside [C26.rsMassCounterexample / h](C26.lean#L8098) · `: (Real.sqrt (2:ℝ))^2 = 2`
- Checked inside [C26.rsMassCounterexample / eq](C26.lean#L8104) · `:= congrFun hzero 1`

## Theorem 17.1 · Coherence controls a single read.

For positive n, r and s and an orthonormal-column frame, a maximizing row exists. Its normalized coherence lies between 1 and n/r. For each unit output in the range and each row k, the scaled squared reading is at most μr/s.

Checked inline · 17. Uniform sampling and coherence · PDF code p. 112 · EPUB c17.xhtml · [C26.rsUniformCoherence](C26.lean#L8139)

```lean
theorem rsUniformCoherence {n r s : ℕ} (hn : 0 < n) (hr : 0 < r) (hs :
  0 < s)
    (W : Fin n → Fin r → ℝ)
    (orth : ∀ a b : Fin r, ∑ j, W j a * W j b = if a = b then 1 else 0)
      :
    ∃ i : Fin n, (∀ k, rsScore W k ≤ rsScore W i) ∧
      let c := (n:ℝ) * rsScore W i / r
      1 ≤ c ∧ c ≤ (n:ℝ)/r ∧
      ∀ y ∈ Set.range (rsEval W), (∑ j, (y j)^2) = 1 →
        ∀ k, (n:ℝ)/s * (y k)^2 ≤ c*r/s
```

- Checked inside [C26.rsUniformCoherence / r0](C26.lean#L8151) · `: 0 < (r:ℝ)`
- Checked inside [C26.rsUniformCoherence / visible](C26.lean#L8158) · `:= (rsLeastScore W orth k).1.2 y hy`
- Checked inside [C26.rsUniformCoherence / dom](C26.lean#L8160) · `: (y k)^2 ≤ rsScore W i`
- Checked inside [C26.rsUniformCoherence / sn](C26.lean#L8165) · `: (s:ℝ) ≠ 0`

## Proposition 17.2 · The sampled energy has mean one.

Let each of the s positive draws have the uniform law on the n positive rows. For a fixed unit vector y, the expected sum of its scaled squared readings equals one.

Checked inline · 17. Uniform sampling and coherence · PDF code p. 112 · EPUB c17.xhtml · [C26.rsUniformEnergy](C26.lean#L8175)

```lean
theorem rsUniformEnergy {n s : ℕ} (hn : 0 < n) (hs : 0 < s)
    (I : Fin s → Ω → Fin n) (law : ∀ i, HasLaw (I i) (uniformOn
      Set.univ) μ)
    (y : Fin n → ℝ) (unit : (∑ j, (y j)^2) = 1) :
    (∫ ω, ∑ k, (n:ℝ)/s * (y (I k ω))^2 ∂μ) = 1
```

- Checked inside [C26.rsUniformEnergy / gi](C26.lean#L8182) · `: Integrable g (uniformOn (Set.univ : Set (Fin n)))`
- Checked inside [C26.rsUniformEnergy / each](C26.lean#L8185) · `(k) : Integrable (fun ω => (n:ℝ)/s * (y (I k ω))^2) μ`
- Checked inside [C26.rsUniformEnergy / value](C26.lean#L8187) · `(k) : (∫ ω, (n:ℝ)/s * (y (I k ω))^2 ∂μ) = 1/(s:ℝ)`
- Checked inside [C26.rsUniformEnergy / hnr](C26.lean#L8193) · `: (n:ℝ) ≠ 0`
- Checked inside [C26.rsUniformEnergy / hsr](C26.lean#L8194) · `: (s:ℝ) ≠ 0`

## Lemma 17.3 · Charging an exceptional row.

For positive s and d, a single scaled contribution (n/s)(h/d) is at most b/d exactly when nh ≤ sb.

Checked inline · 17. Uniform sampling and coherence · PDF code p. 113 · EPUB c17.xhtml · [C26.rsChargeReal](C26.lean#L8208)

```lean
theorem rsChargeReal (n s d h b : ℝ) (hs : 0 < s) (hd : 0 < d) :
    n/s*(h/d) ≤ b/d ↔ n*h ≤ s*b
```

- Checked inside [C26.rsChargeReal / eq](C26.lean#L8210) · `: n/s*(h/d) = (n*h/s)/d`

## Corollary 17.4 · The rounded budget.

For a positive natural b the integer feasibility test is equivalent to s being at least the integer floor of (nh+b−1)/b.

Checked inline · 17. Uniform sampling and coherence · PDF code p. 113 · EPUB c17.xhtml · [C26.rsDrawCutoff](C26.lean#L8228)

```lean
theorem rsDrawCutoff (n h s b : Nat) (hb : 0 < b) :
    rsDrawFits n h s b ↔ (n*h+b-1)/b ≤ s
```


## Lemma 17.5 · All draws in a fixed subset.

For s independent draws, each uniform on n labels, the probability that all draws fall in a subset Q is (|Q|/n)ˢ. The assertion applies to a nonempty set of labels when draws are made, and the empty product equals one.

Checked inline · 17. Uniform sampling and coherence · PDF code p. 113 · EPUB c17.xhtml · [C26.rsAllReadsIn](C26.lean#L8246)

```lean
theorem rsAllReadsIn {n s : ℕ} (I : Fin s → Ω → Fin n)
    (ind : iIndepFun I μ) (law : ∀ i, HasLaw (I i) (uniformOn Set.univ)
      μ)
    (Q : Finset (Fin n)) :
    μ.real {ω | ∀ i, I i ω ∈ Q} = ((Q.card : ℝ) / n)^s
```

- Checked inside [C26.rsAllReadsIn / sets_eq](C26.lean#L8252) · `: {ω | ∀ i, I i ω ∈ Q} = ⋂ i ∈ (Finset.univ : Finset (Fin s)), I i ⁻¹' (Q : Set (Fin n))`
- Checked inside [C26.rsAllReadsIn / one_draw](C26.lean#L8257) · `(i : Fin s) : μ (I i ⁻¹' (Q : Set (Fin n))) = (Q.card : ℝ≥0∞) / n`

## Theorem 17.6 · Both regions are necessary and sufficient.

When m is positive, the sampled two-region design has rank two exactly when it samples both kinds of rows.

Checked inline · 17. Uniform sampling and coherence · PDF code p. 114 · EPUB c17.xhtml · [C26.rsRegionSampleRank](C26.lean#L8292)

```lean
theorem rsRegionSampleRank {m s : ℕ} (hm : 0 < m) (I : Fin s → Fin
  (m+1)) :
    Module.finrank ℝ (LinearMap.range (rsRegionSample I)) = 2 ↔
      ((∃ i, I i = 0) ∧ ∃ i, I i ≠ 0)
```

- Checked inside [C26.rsRegionSampleRank / fz](C26.lean#L8297) · `(z : Fin 2 → ℝ) (i : Fin s) (h : I i = 0) : (F z) i = z 0`
- Checked inside [C26.rsRegionSampleRank / fn](C26.lean#L8301) · `(z : Fin 2 → ℝ) (i : Fin s) (h : I i ≠ 0) : (F z) i = (Real.sqrt (m:ℝ))⁻¹ * z 1`
- Checked inside [C26.rsRegionSampleRank / rn](C26.lean#L8305) · `:= F.finrank_range_add_finrank_ker`
- Checked inside [C26.rsRegionSampleRank / fd](C26.lean#L8306) · `: Module.finrank ℝ (Fin 2 → ℝ) = 2`
- Checked inside [C26.rsRegionSampleRank / step](C26.lean#L8309) · `: Module.finrank ℝ (LinearMap.range F) = 2 ↔ Function.Injective F`
- Checked inside [C26.rsRegionSampleRank / killed](C26.lean#L8326) · `: F e = F 0`
- Checked inside [C26.rsRegionSampleRank / z](C26.lean#L8330) · `:= congrFun (hinj killed) 0`
- Checked inside [C26.rsRegionSampleRank / killed](C26.lean#L8334) · `: F e = F 0`
- Checked inside [C26.rsRegionSampleRank / z](C26.lean#L8338) · `:= congrFun (hinj killed) 1`
- Checked inside [C26.rsRegionSampleRank / x0](C26.lean#L8341) · `:= congrFun h i`
- Checked inside [C26.rsRegionSampleRank / x1](C26.lean#L8343) · `:= congrFun h j`
- Checked inside [C26.rsRegionSampleRank / nz](C26.lean#L8345) · `: (Real.sqrt (m:ℝ))⁻¹ ≠ 0`

## Lemma 17.7 · Common row scaling preserves injectivity.

Multiplying the sampled reading map by a nonzero common scalar preserves injectivity on the coefficient space.

Checked inline · 17. Uniform sampling and coherence · PDF code p. 114 · EPUB c17.xhtml · [C26.rsRegionSampleScale](C26.lean#L8359)

```lean
theorem rsRegionSampleScale {m s : ℕ} (I : Fin s → Fin (m+1))
    (c : ℝ) (hc : c ≠ 0) :
    Function.Injective (fun z => c • rsRegionSample I z) ↔
      Function.Injective (rsRegionSample I)
```


## Lemma 17.8 · Two disjoint monochromatic events.

For a positive number s of independent uniform draws, the probability that they are all ordinary or all solitary is (mˢ+1)/(m+1)ˢ.

Checked inline · 17. Uniform sampling and coherence · PDF code p. 115 · EPUB c17.xhtml · [C26.rsRegionFailureUnion](C26.lean#L8378)

```lean
theorem rsRegionFailureUnion {m s : ℕ} (hs : 0 < s)
    (I : Fin s → Ω → Fin (m+1)) (meas : ∀ i, Measurable (I i))
    (ind : iIndepFun I μ) (law : ∀ i, HasLaw (I i) (uniformOn Set.univ)
      μ) :
    μ.real ({ω | ∀ i, I i ω ≠ 0} ∪ {ω | ∀ i, I i ω = 0}) =
      ((m:ℝ)^s + 1) / (m+1:ℝ)^s
```

- Checked inside [C26.rsRegionFailureUnion / hp](C26.lean#L8385) · `: IsProbabilityMeasure μ`
- Checked inside [C26.rsRegionFailureUnion / dis](C26.lean#L8386) · `: Disjoint {ω | ∀ i, I i ω ≠ 0} {ω | ∀ i, I i ω = 0}`
- Checked inside [C26.rsRegionFailureUnion / sm](C26.lean#L8388) · `: MeasurableSet {ω | ∀ i, I i ω = 0}`
- Checked inside [C26.rsRegionFailureUnion / eq](C26.lean#L8389) · `: {ω | ∀ i, I i ω = 0} = ⋂ i, I i ⁻¹' ({0} : Set (Fin (m+1)))`
- Checked inside [C26.rsRegionFailureUnion / out_eq](C26.lean#L8396) · `: {ω | ∀ i, I i ω ≠ 0} = {ω | ∀ i, I i ω ∈ (Finset.univ.erase 0 : Finset (Fin (m+1)))}`
- Checked inside [C26.rsRegionFailureUnion / in_eq](C26.lean#L8401) · `: {ω | ∀ i, I i ω = 0} = {ω | ∀ i, I i ω ∈ ({0} : Finset (Fin (m+1)))}`

## Corollary 17.9 · The exact rank-failure probability.

For positive m and s under the independent uniform law, the probability that the sampled design has rank different from two is (mˢ+1)/(m+1)ˢ.

Checked inline · 17. Uniform sampling and coherence · PDF code p. 115 · EPUB c17.xhtml · [C26.rsRegionRankFailure](C26.lean#L8416)

```lean
theorem rsRegionRankFailure {m s : ℕ} (hm : 0 < m) (hs : 0 < s)
    (I : Fin s → Ω → Fin (m+1)) (meas : ∀ i, Measurable (I i))
    (ind : iIndepFun I μ) (law : ∀ i, HasLaw (I i) (uniformOn Set.univ)
      μ) :
    μ.real {ω | Module.finrank ℝ (LinearMap.range
      (rsRegionSample (fun i => I i ω))) ≠ 2} =
      ((m:ℝ)^s + 1) / (m+1:ℝ)^s
```

- Checked inside [C26.rsRegionRankFailure / events](C26.lean#L8423) · `: {ω | Module.finrank ℝ (LinearMap.range (rsRegionSample (fun i => I i ω))) ≠ 2} = {ω | ∀ i, I i ω ≠ 0} ∪ {ω | ∀ i, I i ω = 0}`

## Exercise 17.10 · Four rows. ★★

For three ordinary rows and one solitary row, determine whether eight independent uniform draws meet a failure tolerance of one tenth. Find the first successful positive sample count.

Checked inline · 17. Uniform sampling and coherence · PDF code p. 115 · EPUB c17.xhtml · [C26.rsFourRowsFirst](C26.lean#L8444)

```lean
theorem rsFourRowsFirst (s : ℕ) :
    ((3:ℝ)^s + 1) / 4^s ≤ 1/10 ↔ 9 ≤ s
```

- Checked inside [C26.rsFourRowsFirst / form](C26.lean#L8447) · `(k : ℕ) : ((3:ℝ)^k + 1)/4^k = miss k`
- Checked inside [C26.rsFourRowsFirst / anti](C26.lean#L8449) · `: Antitone miss`
- Checked inside [C26.rsFourRowsFirst / miss8](C26.lean#L8454) · `: (1/10:ℝ) < miss 8`
- Checked inside [C26.rsFourRowsFirst / miss9](C26.lean#L8455) · `: miss 9 ≤ (1/10:ℝ)`
- Checked inside [C26.rsFourRowsFirst / e](C26.lean#L8460) · `:= anti (show s ≤ 8 by omega)`

## Theorem 17.11 · A uniformly chosen subset.

Among N = n+1 rows choose uniformly a subset of size s ≤ N. The probability of missing a designated row is (N−s)/N.

Checked inline · 17. Uniform sampling and coherence · PDF code p. 116 · EPUB c17.xhtml · [C26.rsUniformSubsetMiss](C26.lean#L8475)

```lean
theorem rsUniformSubsetMiss {n s : ℕ}
    [MeasurableSpace (Finset (Fin (n+1)))] [MeasurableSingletonClass
      (Finset (Fin (n+1)))]
    (a : Fin (n+1)) (hs : s ≤ n+1) :
    (uniformOn ((Finset.univ.powersetCard s :
      Finset (Finset (Fin (n+1)))) : Set (Finset (Fin (n+1))))).real
        {Q | a ∉ Q} = ((n+1:ℝ)-s) / (n+1)
```

- Checked inside [C26.rsUniformSubsetMiss / inter](C26.lean#L8486) · `: space.filter (a ∉ ·) = miss`
- Checked inside [C26.rsUniformSubsetMiss / measured](C26.lean#L8495) · `: (uniformOn (space : Set (Finset (Fin (n+1))))).real {Q | a ∉ Q} = (miss.card : ℝ) / space.card`
- Checked inside [C26.rsUniformSubsetMiss / eq](C26.lean#L8497) · `: (space : Set (Finset (Fin (n+1)))) ∩ {Q | a ∉ Q} = (miss : Set (Finset (Fin (n+1))))`
- Checked inside [C26.rsUniformSubsetMiss / count₀](C26.lean#L8510) · `: space.card = (n+1).choose s`
- Checked inside [C26.rsUniformSubsetMiss / count₁](C26.lean#L8512) · `: miss.card = n.choose s`
- Checked inside [C26.rsUniformSubsetMiss / p](C26.lean#L8515) · `: (0:ℝ) < ((n+1).choose s : ℝ)`
- Checked inside [C26.rsUniformSubsetMiss / b](C26.lean#L8517) · `: (0:ℝ) < (n:ℝ)+1`
- Checked inside [C26.rsUniformSubsetMiss / eq](C26.lean#L8519) · `:= congrArg (fun x : ℕ => (x : ℝ)) (Nat.choose_mul_succ_eq n s)`

## Corollary 17.12 · The finite population threshold.

For a nonempty population of n rows and an allowed size s ≤ n, risk at most one twentieth is equivalent to the cleared bound 19n ≤ 20s.

Checked inline · 17. Uniform sampling and coherence · PDF code p. 116 · EPUB c17.xhtml · [C26.rsWithout](C26.lean#L8531)

```lean
theorem rsWithout (s n : Nat) (h : s ≤ n) :
    20*(n-s) ≤ n ↔ 19*n ≤ 20*s
```


## Lemma 17.13 · A designated row is missed.

With s independent uniform draws on n+1 labels, the probability of missing a fixed label is (n/(n+1))ˢ.

Checked inline · 17. Uniform sampling and coherence · PDF code p. 117 · EPUB c17.xhtml · [C26.rsDesignatedMiss](C26.lean#L8544)

```lean
theorem rsDesignatedMiss {n s : ℕ} (I : Fin s → Ω → Fin (n+1))
    (ind : iIndepFun I μ) (law : ∀ i, HasLaw (I i) (uniformOn Set.univ)
      μ)
    (a : Fin (n+1)) :
    μ.real {ω | ∀ i, I i ω ≠ a} = ((n:ℝ)/(n+1))^s
```

- Checked inside [C26.rsDesignatedMiss / eq](C26.lean#L8550) · `: {ω | ∀ i, I i ω ≠ a} = {ω | ∀ i, I i ω ∈ (Finset.univ.erase a : Finset (Fin (n+1)))}`

## Lemma 17.14 · Bounding the logarithm by integration.

For real n>1, the logarithm L = log(n/(n−1)) lies between 1/n and 1/(n−1).

Checked inline · 17. Uniform sampling and coherence · PDF code p. 117 · EPUB c17.xhtml · [C26.rsMissLogIntegral](C26.lean#L8565)

```lean
theorem rsMissLogIntegral (n : ℝ) (hn : 1 < n) :
    1/n ≤ Real.log (n/(n-1)) ∧ Real.log (n/(n-1)) ≤ 1/(n-1)
```

- Checked inside [C26.rsMissLogIntegral / le](C26.lean#L8567) · `: n-1 ≤ n`
- Checked inside [C26.rsMissLogIntegral / h₁](C26.lean#L8568) · `: 0 < n-1`
- Checked inside [C26.rsMissLogIntegral / h₂](C26.lean#L8569) · `: 0 < n`
- Checked inside [C26.rsMissLogIntegral / pos](C26.lean#L8570) · `(x : ℝ) (hx : x ∈ Set.Icc (n-1) n) : 0 < x`
- Checked inside [C26.rsMissLogIntegral / integ](C26.lean#L8572) · `: IntervalIntegrable (fun x : ℝ => x⁻¹) volume (n-1) n`
- Checked inside [C26.rsMissLogIntegral / exactLog](C26.lean#L8577) · `:= integral_inv_of_pos h₁ h₂`
- Checked inside [C26.rsMissLogIntegral / lower](C26.lean#L8578) · `:= intervalIntegral.integral_mono_on le (intervalIntegrable_const (c := (1/n:ℝ))) integ (fun x hx => by simpa only [one_div] using inv_anti₀ (pos x hx) hx.2)`
- Checked inside [C26.rsMissLogIntegral / upper](C26.lean#L8582) · `:= intervalIntegral.integral_mono_on le integ (intervalIntegrable_const (c := (1/(n-1):ℝ))) (fun x hx => by simpa only [one_div] using inv_anti₀ h₁ hx.1)`
- Checked inside [C26.rsMissLogIntegral / width](C26.lean#L8585) · `: n-(n-1)=1`

## Lemma 17.15 · A strict lower endpoint.

For n>1, the same logarithm L satisfies 1/n < L ≤ 1/(n−1).

Checked inline · 17. Uniform sampling and coherence · PDF code p. 117 · EPUB c17.xhtml · [C26.rsMissLogTangent](C26.lean#L8601)

```lean
theorem rsMissLogTangent (n : ℝ) (hn : 1 < n) :
    let L := Real.log (n/(n-1))
    1/n < L ∧ L ≤ 1/(n-1)
```

- Checked inside [C26.rsMissLogTangent / d](C26.lean#L8605) · `: 0 < n-1`
- Checked inside [C26.rsMissLogTangent / n0](C26.lean#L8606) · `: 0 < n`
- Checked inside [C26.rsMissLogTangent / r](C26.lean#L8607) · `: 1 < n/(n-1)`
- Checked inside [C26.rsMissLogTangent / L0](C26.lean#L8608) · `: 0 < L`
- Checked inside [C26.rsMissLogTangent / p](C26.lean#L8609) · `: Real.exp L = n/(n-1)`
- Checked inside [C26.rsMissLogTangent / q](C26.lean#L8610) · `: Real.exp (-L) = (n-1)/n`
- Checked inside [C26.rsMissLogTangent / strict](C26.lean#L8611) · `: 1-L < Real.exp (-L)`
- Checked inside [C26.rsMissLogTangent / l](C26.lean#L8613) · `: 0 ≤ 1 - L/2`
- Checked inside [C26.rsMissLogTangent / b](C26.lean#L8614) · `: 1 - L/2 ≤ Real.exp (-L/2)`
- Checked inside [C26.rsMissLogTangent / square](C26.lean#L8616) · `:= mul_le_mul b b l (Real.exp_pos _).le`
- Checked inside [C26.rsMissLogTangent / ee](C26.lean#L8617) · `: Real.exp (-L/2) * Real.exp (-L/2) = Real.exp (-L)`
- Checked inside [C26.rsMissLogTangent / d₁](C26.lean#L8625) · `: (1-L)*n < n-1`
- Checked inside [C26.rsMissLogTangent / d₂](C26.lean#L8628) · `: (L+1)*(n-1) ≤ n`

## Proposition 17.16 · The exact feasibility test.

For n>1 and δ>0, write D=log(1/δ). The test ((n−1)/n)ˢ ≤ δ is equivalent to D ≤ sL.

Checked inline · 17. Uniform sampling and coherence · PDF code p. 118 · EPUB c17.xhtml · [C26.rsMissLogTest](C26.lean#L8640)

```lean
theorem rsMissLogTest (n δ : ℝ) (hn : 1 < n) (hd : 0 < δ) (s : ℕ) :
    ((n-1)/n)^s ≤ δ ↔ Real.log (1/δ) ≤ (s:ℝ) * Real.log (n/(n-1))
```

- Checked inside [C26.rsMissLogTest / n0](C26.lean#L8642) · `: 0 < n`
- Checked inside [C26.rsMissLogTest / h](C26.lean#L8643) · `: 0 < n/(n-1)`
- Checked inside [C26.rsMissLogTest / hx](C26.lean#L8644) · `: (n-1)/n = Real.exp (-Real.log (n/(n-1)))`
- Checked inside [C26.rsMissLogTest / e](C26.lean#L8648) · `:= Real.exp_le_exp (x := (s:ℝ) * -Real.log (n/(n-1))) (y := Real.log δ)`

## Corollary 17.17 · Necessary and sufficient budget bounds.

For n>1 and 0<δ<1, passing the exact test requires s ≥ (n−1)D. The stronger budget s ≥ nD gives miss probability strictly less than δ.

Checked inline · 17. Uniform sampling and coherence · PDF code p. 118 · EPUB c17.xhtml · [C26.rsMissLogBudget](C26.lean#L8663)

```lean
theorem rsMissLogBudget (n δ : ℝ) (hn : 1 < n) (hd : 0 < δ)
    (hd1 : δ < 1) (s : ℕ) :
    (((n-1)/n)^s ≤ δ → (n-1) * Real.log (1/δ) ≤ (s:ℝ)) ∧
      (n * Real.log (1/δ) ≤ (s:ℝ) → ((n-1)/n)^s < δ)
```

- Checked inside [C26.rsMissLogBudget / n0](C26.lean#L8669) · `: 0 < n`
- Checked inside [C26.rsMissLogBudget / d0](C26.lean#L8670) · `: 0 < n-1`
- Checked inside [C26.rsMissLogBudget / D0](C26.lean#L8671) · `: 0 < D`
- Checked inside [C26.rsMissLogBudget / bound](C26.lean#L8676) · `:= h'.trans (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg s))`
- Checked inside [C26.rsMissLogBudget / sp](C26.lean#L8681) · `: 0 < (s:ℝ)`
- Checked inside [C26.rsMissLogBudget / b](C26.lean#L8682) · `: D < (s:ℝ)*L`
- Checked inside [C26.rsMissLogBudget / e](C26.lean#L8683) · `: D ≤ (s:ℝ)/n`
- Checked inside [C26.rsMissLogBudget / h](C26.lean#L8688) · `: 0 < n/(n-1)`
- Checked inside [C26.rsMissLogBudget / hx](C26.lean#L8689) · `: (n-1)/n = Real.exp (-L)`
- Checked inside [C26.rsMissLogBudget / Deq](C26.lean#L8691) · `: D = -Real.log δ`

## Proposition 17.18 · A coordinate under a flat matrix.

If every matrix entry has square 1/n, applying the matrix to any unit coordinate vector produces an output with each squared entry equal to 1/n.

Checked inline · 17. Uniform sampling and coherence · PDF code p. 118 · EPUB c17.xhtml · [C26.rsFlatRotationCoordinate](C26.lean#L8708)

```lean
theorem rsFlatRotationCoordinate {n : ℕ} (H : Fin n → Fin n → ℝ)
    (flat : ∀ i j, (H i j)^2 = 1/(n:ℝ)) (a : Fin n) (i : Fin n) :
    (rsEval H (fun j => if j = a then 1 else 0) i)^2 = 1/(n:ℝ)
```

- Checked inside [C26.rsFlatRotationCoordinate / entry](C26.lean#L8711) · `: rsEval H (fun j => if j = a then 1 else 0) i = H i a`

## Counterexample 17.19 · A unit input concentrated by a fixed rotation.

For any square real matrix with orthonormal rows and any chosen row a, there is a unit input whose output is the coordinate vector at a.

Checked inline · 17. Uniform sampling and coherence · PDF code p. 119 · EPUB c17.xhtml · [C26.rsFixedRotationConcentrates](C26.lean#L8724)

```lean
theorem rsFixedRotationConcentrates {n : ℕ} (H : Fin n → Fin n → ℝ)
    (orth : ∀ i j, ∑ k, H i k * H j k = if i = j then 1 else 0)
    (a : Fin n) :
    ∃ z : Fin n → ℝ, (∑ j, (z j)^2) = 1 ∧
      ∀ i, rsEval H z i = if i = a then 1 else 0
```


## Exercise 17.20 · A two-row rotation. ★

Verify that dividing the output of (a,b) ↦ (a+b,a−b) by √2 preserves squared length. Compute the normalized readings for the input (1,1).

Checked inline · 17. Uniform sampling and coherence · PDF code p. 119 · EPUB c17.xhtml · [C26.rsRotationReal](C26.lean#L8742)

```lean
theorem rsRotationReal (a b : ℝ) :
    ((a+b)/Real.sqrt 2)^2+((a-b)/Real.sqrt 2)^2 = a^2+b^2 ∧
      (1+1:ℝ)/Real.sqrt 2 = Real.sqrt 2 ∧ (1-1:ℝ)/Real.sqrt 2 = 0
```

- Checked inside [C26.rsRotationReal / v](C26.lean#L8745) · `: (Real.sqrt (2:ℝ))^2 = 2`
- Checked inside [C26.rsRotationReal / nz](C26.lean#L8746) · `: Real.sqrt (2:ℝ) ≠ 0`

## Exercise 17.21 · How often can the observer tell? ★★

Choose a size-s subset uniformly without replacement. Compute the probability of seeing identical data on the two files. Does it suffice to examine the responses alone?

Checked inline · 17. Uniform sampling and coherence · PDF code p. 119 · EPUB c17.xhtml · [C26.cfSameSample](C26.lean#L8778)

```lean
theorem cfSameSample {s : ℕ}
    [MeasurableSpace (Finset (Fin (n+1)))]
    [MeasurableSingletonClass (Finset (Fin (n+1)))]
    (j : Fin (n+1)) (hs : s ≤ n+1) :
    let μ := uniformOn ((Finset.univ.powersetCard s :
      Finset (Finset (Fin (n+1)))) : Set (Finset (Fin (n+1))))
    {S : Finset (Fin (n+1)) | ∀ i ∈ S, cfRow j i = (1,0)} =
      {S | ∀ i ∈ S, (cfRow j i).2 = 0} ∧
    μ.real {S | ∀ i ∈ S, (cfRow j i).2 = 0} =
      ((n+1:ℝ)-s) / (n+1)
```

- Checked inside [C26.cfSameSample / miss](C26.lean#L8789) · `(S : Finset (Fin (n+1))) (h : ∀ i ∈ S, (cfRow j i).2 = 0) : j ∉ S`
- Checked inside [C26.cfSameSample / eq](C26.lean#L8792) · `: (n : ℝ)+1 = 0`
- Checked inside [C26.cfSameSample / same](C26.lean#L8795) · `:= (cfTwoFiles j 0).2.2`
- Checked inside [C26.cfSameSample / responses](C26.lean#L8796) · `(S : Finset (Fin (n+1))) (h : ∀ i ∈ S, cfRow j i = (1,0)) : ∀ i ∈ S, (cfRow j i).2 = 0`
- Checked inside [C26.cfSameSample / eq](C26.lean#L8801) · `: {S : Finset (Fin (n+1)) | ∀ i ∈ S, (cfRow j i).2 = 0} = {S | j ∉ S}`

## Lemma 18.1 · A normalized law on labels.

Nonnegative weights with sum one define a probability measure on the labels.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 120 · EPUB c18.xhtml · [C26.rsCategoricalProbability](C26.lean#L8838)

```lean
theorem rsCategoricalProbability {n : ℕ} (p : Fin n → ℝ)
    (nonneg : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1) :
    IsProbabilityMeasure (rsCategorical p)
```


## Lemma 18.2 · Finite readings are integrable.

Every real reading on the finite labels is integrable for the categorical measure built from real weights.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 120 · EPUB c18.xhtml · [C26.rsCategoricalIntegrable](C26.lean#L8855)

```lean
theorem rsCategoricalIntegrable {n : ℕ} (p f : Fin n → ℝ) :
    Integrable f (rsCategorical p)
```


## Proposition 18.3 · Integrate by weighting the readings.

Under nonnegative weights, the integral of a reading f is the sum of pᵢf(i).

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 120 · EPUB c18.xhtml · [C26.rsCategoricalAverage](C26.lean#L8868)

```lean
theorem rsCategoricalAverage {n : ℕ} (p f : Fin n → ℝ)
    (nonneg : ∀ i, 0 ≤ p i) :
    (∫ i, f i ∂rsCategorical p) = ∑ i, p i * f i
```


## Lemma 18.4 · One weighted Gram entry.

The product of entries a and b of one weighted row is WᵢₐWᵢᵦ/(spᵢ), using zero at a zero denominator.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 121 · EPUB c18.xhtml · [C26.rsWeightedEntry](C26.lean#L8900)

```lean
theorem rsWeightedEntry {n r : ℕ} (s : ℕ)
    (W : Fin n → Fin r → ℝ) (p : Fin n → ℝ) (nonneg : ∀ i, 0 ≤ p i)
    (i : Fin n) (a b : Fin r) :
    rsWeightedRow s W p i a * rsWeightedRow s W p i b = W i a * W i b /
      (s*p i)
```


## Theorem 18.5 · Group all repeated labels.

Fix the sampled labels and let cᵢ count the reads of label i. Replacing the cᵢ copies by one row of weight √(cᵢ/(spᵢ)) preserves every Gram entry.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 121 · EPUB c18.xhtml · [C26.rsGroupWeightedRows](C26.lean#L8920)

```lean
theorem rsGroupWeightedRows {n r s : ℕ} (W : Fin n → Fin r → ℝ)
    (p : Fin n → ℝ) (nonneg : ∀ i, 0 ≤ p i)
    (I : Fin s → Fin n) (a b : Fin r) :
    let c (i : Fin n) := (Finset.univ.filter fun k => I k = i).card
    let u (i : Fin n) := Real.sqrt ((c i:ℝ)/((s:ℝ)*p i))
    (∑ k, rsWeightedRow s W p (I k) a * rsWeightedRow s W p (I k) b) =
      ∑ i, (u i * W i a) * (u i * W i b)
```

- Checked inside [C26.rsGroupWeightedRows / grouping](C26.lean#L8931) · `: (∑ i : Fin n, ∑ k ∈ Finset.univ with I k = i, f i) = ∑ k, f (I k)`

## Theorem 18.6 · The expected sampled Gram matrix is the identity.

If s>0, columns of W are orthonormal, every zero-probability row vanishes and every read has the law p, the expected product sum in entry a,b is the corresponding identity entry.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 121 · EPUB c18.xhtml · [C26.rsWeightedGramMean](C26.lean#L8962)

```lean
theorem rsWeightedGramMean {n r s : ℕ} (hs : 0 < s)
    (W : Fin n → Fin r → ℝ) (p : Fin n → ℝ) (nonneg : ∀ i, 0 ≤ p i)
    (orth : ∀ a b, ∑ i, W i a * W i b = if a = b then 1 else 0)
    (support : ∀ i, p i = 0 → ∀ a, W i a = 0)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (I : Fin s → Ω → Fin n) (law : ∀ k, HasLaw (I k) (rsCategorical p)
      μ)
    (a b : Fin r) :
    (∫ ω, ∑ k, rsWeightedRow s W p (I k ω) a *
      rsWeightedRow s W p (I k ω) b ∂μ) = if a = b then 1 else 0
```

- Checked inside [C26.rsWeightedGramMean / fi](C26.lean#L8974) · `: Integrable f (rsCategorical p)`
- Checked inside [C26.rsWeightedGramMean / each](C26.lean#L8976) · `k : Integrable (fun ω => f (I k ω)) μ`
- Checked inside [C26.rsWeightedGramMean / m](C26.lean#L8980) · `: Measurable f`
- Checked inside [C26.rsWeightedGramMean / eq](C26.lean#L8981) · `(k : Fin s) : (∫ ω, f (I k ω) ∂μ) = (if a = b then 1 else 0) / (s:ℝ)`
- Checked inside [C26.rsWeightedGramMean / s0](C26.lean#L8993) · `: (s:ℝ) ≠ 0`
- Checked inside [C26.rsWeightedGramMean / sn](C26.lean#L8997) · `: (s:ℝ) ≠ 0`

## Lemma 18.7 · Zero score means a zero row.

A row whose score vanishes has every coordinate zero.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 122 · EPUB c18.xhtml · [C26.rsZeroScoreRow](C26.lean#L9007)

```lean
theorem rsZeroScoreRow {n r : ℕ} (W : Fin n → Fin r → ℝ)
    (i : Fin n) (hz : rsScore W i = 0) (a : Fin r) : W i a = 0
```

- Checked inside [C26.rsZeroScoreRow / sqz](C26.lean#L9010) · `:= (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz a (Finset.mem_univ _)`

## Corollary 18.8 · Positive scores are enough for support.

The same Gram expectation holds if every positive-score row has positive proposal weight.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 122 · EPUB c18.xhtml · [C26.rsWeightedGramSupport](C26.lean#L9022)

```lean
theorem rsWeightedGramSupport {n r s : ℕ} (hs : 0 < s)
    (W : Fin n → Fin r → ℝ) (p : Fin n → ℝ) (nonneg : ∀ i, 0 ≤ p i)
    (orth : ∀ a b, ∑ i, W i a * W i b = if a = b then 1 else 0)
    (support : ∀ i, 0 < rsScore W i → 0 < p i)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (I : Fin s → Ω → Fin n) (law : ∀ k, HasLaw (I k) (rsCategorical p)
      μ)
    (a b : Fin r) :
    (∫ ω, ∑ k, rsWeightedRow s W p (I k ω) a *
      rsWeightedRow s W p (I k ω) b ∂μ) = if a = b then 1 else 0
```


## Counterexample 18.9 · A response on an unobserved row.

Take the one-column frame (1,0) and response (0,1). A proposal concentrated on the first label preserves the frame Gram but observes no response energy.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 122 · EPUB c18.xhtml · [C26.rsBlindResponse](C26.lean#L9049)

```lean
theorem rsBlindResponse (s : ℕ) (hs : 0 < s) :
    let W : Fin 2 → Fin 1 → ℝ := fun i _ => if i = 0 then 1 else 0
    let p : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
    let b : Fin 2 → ℝ := fun i => if i = 0 then 0 else 1
    rsCategorical p = Measure.dirac 0 ∧
      (∑ i, (W i 0)^2) = 1 ∧
      (∑ i, (b i)^2) = 1 ∧
      (∑ _k : Fin s, (rsWeightedRow s W p 0 0)^2) = 1 ∧
      (∑ _k : Fin s, ((Real.sqrt ((s:ℝ)*p 0))⁻¹ * b 0)^2) = 0
```

- Checked inside [C26.rsBlindResponse / sn](C26.lean#L9063) · `: (s:ℝ) ≠ 0`

## Lemma 18.10 · Quadratic readings of the weighted row.

The quadratic reading of a weighted row on z is the square of its row reading divided by sp.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 123 · EPUB c18.xhtml · [C26.rsWeightedOperatorForm](C26.lean#L9087)

```lean
theorem rsWeightedOperatorForm {n r : ℕ} (W : Fin n → Fin r → ℝ)
    (i : Fin n) (s p : ℝ) (z : EuclideanSpace ℝ (Fin r)) :
    let v : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (W i)
    ⟪z,rsWeightedOuter v s p z⟫_ℝ = (∑ a, W i a*z a)^2/(s*p)
```

- Checked inside [C26.rsWeightedOperatorForm / read](C26.lean#L9092) · `: ⟪v,z⟫_ℝ = ∑ a, W i a*z a`
- Checked inside [C26.rsWeightedOperatorForm / flip](C26.lean#L9094) · `: ⟪z,v⟫_ℝ = ⟪v,z⟫_ℝ`

## Proposition 18.11 · One weighted row is positive.

The rank-one operator for v with nonnegative s and p is positive.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 123 · EPUB c18.xhtml · [C26.rsWeightedOuterPositive](C26.lean#L9107)

```lean
theorem rsWeightedOuterPositive {r : ℕ} (v : EuclideanSpace ℝ (Fin r))
  (s p : ℝ)
    (hs : 0 ≤ s) (hp : 0 ≤ p) : (rsWeightedOuter v s p).IsPositive :=
      by
  exact (isPositive_rankOne_self v).smul_of_nonneg (inv_nonneg.mpr
    (mul_nonneg hs hp))
```


## Proposition 18.12 · The row direction and its perpendicular space.

The operator sends v to ‖v‖²v/(sp) and vanishes on all directions perpendicular to v.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 123 · EPUB c18.xhtml · [C26.rsWeightedOuterAction](C26.lean#L9121)

```lean
theorem rsWeightedOuterAction {r : ℕ} (v : EuclideanSpace ℝ (Fin r)) (s
  p : ℝ) :
    rsWeightedOuter v s p v = (‖v‖^2/(s*p)) • v ∧
      ∀ z, ⟪v,z⟫_ℝ = 0 → rsWeightedOuter v s p z = 0
```


## Lemma 18.13 · Exact norm of one weighted row.

For nonnegative s and p the operator norm is ‖v‖²/(sp).

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 123 · EPUB c18.xhtml · [C26.rsWeightedOuterNorm](C26.lean#L9139)

```lean
theorem rsWeightedOuterNorm {r : ℕ} (v : EuclideanSpace ℝ (Fin r)) (s p
  : ℝ)
    (hs : 0 ≤ s) (hp : 0 ≤ p) :
    ‖rsWeightedOuter v s p‖ = ‖v‖^2/(s*p)
```


## Proposition 18.14 · A scalar budget bounds every quadratic reading.

For positive s and p, if ℓᵢ≤Bp, the quadratic reading of the weighted row lies between zero and (B/s) times the squared coefficient norm.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 124 · EPUB c18.xhtml · [C26.rsWeightedDirectionalCap](C26.lean#L9154)

```lean
theorem rsWeightedDirectionalCap {n r : ℕ} (W : Fin n → Fin r → ℝ)
    (i : Fin n) (p s B : ℝ) (hp : 0 < p) (hs : 0 < s)
    (budget : rsScore W i ≤ B*p) (z : Fin r → ℝ) :
    let q := (∑ a, W i a * z a)^2 / (s*p)
    0 ≤ q ∧ q ≤ (B/s) * ∑ a, (z a)^2
```

- Checked inside [C26.rsWeightedDirectionalCap / den](C26.lean#L9160) · `: 0 < s*p`

## Theorem 18.15 · From the score budget to the operator norm.

For a selected row i with p>0 and s>0, if ℓᵢ≤Bp, its Gram operator is positive and has norm ℓᵢ/(sp)≤B/s.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 124 · EPUB c18.xhtml · [C26.rsWeightedOperatorCap](C26.lean#L9186)

```lean
theorem rsWeightedOperatorCap {n r : ℕ} (W : Fin n → Fin r → ℝ)
    (i : Fin n) (s p B : ℝ) (hs : 0 < s) (hp : 0 < p)
    (budget : rsScore W i ≤ B*p) :
    let v : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (W i)
    let T := rsWeightedOuter v s p
    T.IsPositive ∧ ‖T‖ = rsScore W i/(s*p) ∧ ‖T‖ ≤ B/s
```

- Checked inside [C26.rsWeightedOperatorCap / score](C26.lean#L9193) · `: ‖v‖^2 = rsScore W i`

## Corollary 18.16 · Every eigenvalue obeys the same bound.

Under the same assumptions, the absolute value of a real eigenvalue with a nonzero eigenvector is at most B/s.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 124 · EPUB c18.xhtml · [C26.rsWeightedEigenvalueCap](C26.lean#L9214)

```lean
theorem rsWeightedEigenvalueCap {n r : ℕ} (W : Fin n → Fin r → ℝ)
    (i : Fin n) (s p B : ℝ) (hs : 0 < s) (hp : 0 < p)
    (budget : rsScore W i ≤ B*p) (z : EuclideanSpace ℝ (Fin r))
    (hz : z ≠ 0) (eigenvalue : ℝ)
    (he : rsWeightedOuter (WithLp.toLp 2 (W i)) s p z = eigenvalue • z)
      :
    |eigenvalue| ≤ B/s
```

- Checked inside [C26.rsWeightedEigenvalueCap / action](C26.lean#L9222) · `:= (rsWeightedOuter v s p).le_opNorm z`

## Lemma 18.17 · Add the budget constraints.

For any finite real scores and weights with sum one, feasibility gives ∑ℓᵢ≤B. At equality every individual constraint is tight.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 125 · EPUB c18.xhtml · [C26.rsScoreBudget](C26.lean#L9240)

```lean
theorem rsScoreBudget {n : ℕ} (l p : Fin n → ℝ) (B : ℝ)
    (psum : ∑ i, p i = 1) (dom : ∀ i, l i ≤ B*p i) :
    (∑ i, l i) ≤ B ∧ ((∑ i, l i) = B → ∀ i, l i = B*p i)
```

- Checked inside [C26.rsScoreBudget / bsum](C26.lean#L9243) · `: ∑ i, B*p i = B`
- Checked inside [C26.rsScoreBudget / zero](C26.lean#L9248) · `: ∑ j, (B*p j - l j) = 0`

## Theorem 18.18 · The unique optimal law is normalized leverage.

For r>0 and an orthonormal-column frame, the weights ℓᵢ/r are nonnegative, sum to one and attain B=r. Every feasible proposal has B≥r, and attaining r forces these weights on every label.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 125 · EPUB c18.xhtml · [C26.rsLeverageOptimal](C26.lean#L9261)

```lean
theorem rsLeverageOptimal {n r : ℕ} (hr : 0 < r)
    (W : Fin n → Fin r → ℝ)
    (orth : ∀ a b, ∑ i, W i a * W i b = if a = b then 1 else 0) :
    let p₀ : Fin n → ℝ := fun i => rsScore W i / (r:ℝ)
    (∀ i, 0 ≤ p₀ i) ∧ (∑ i, p₀ i) = 1 ∧
      (∀ i, rsScore W i = (r:ℝ)*p₀ i) ∧
      ∀ (p : Fin n → ℝ) (B : ℝ), (∑ i, p i) = 1 →
        (∀ i, rsScore W i ≤ B*p i) →
          (r:ℝ) ≤ B ∧ (B = (r:ℝ) → p = p₀)
```

- Checked inside [C26.rsLeverageOptimal / R](C26.lean#L9270) · `: 0 < (r:ℝ)`
- Checked inside [C26.rsLeverageOptimal / total](C26.lean#L9271) · `: ∑ i, rsScore W i = (r:ℝ)`
- Checked inside [C26.rsLeverageOptimal / h](C26.lean#L9290) · `:= tight eq.symm i`

## Exercise 18.19 · Two attempts at balance. ★★

Take a table with one solitary row and nine ordinary rows. Compare the least feasible budget when the solitary probability is 1/10, 1/2 or 1/4 and the ordinary probability is divided equally among the nine rows.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 125 · EPUB c18.xhtml · [C26.rsTwoMassesReal](C26.lean#L9308)

```lean
theorem rsTwoMassesReal :
    (1:ℝ)/(1/10) = 10 ∧ (1:ℝ)/9/((1-1/10)/9) = 10/9 ∧
    (1:ℝ)/(1/2) = 2 ∧ (1:ℝ)/9/((1-1/2)/9) = 2 ∧
    (1:ℝ)/(1/4) = 4 ∧ (1:ℝ)/9/((1-1/4)/9) = 4/3 ∧
    ∀ B, (rsPairBudget (1/10) B ↔ 10 ≤ B) ∧
      (rsPairBudget (1/2) B ↔ 2 ≤ B) ∧
      (rsPairBudget (1/4) B ↔ 4 ≤ B)
```


## Theorem 18.20 · Uniform mixing insures support.

For n>0, 0<γ<1 and scores at most one, the mixture qᵢ=(1−γ)pᵢ+γ/n sums to one and has floor γ/n. It transfers a nonnegative feasible B to B/(1−γ) and always gives the independent bound n/γ.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 126 · EPUB c18.xhtml · [C26.rsUniformSafeguard](C26.lean#L9334)

```lean
theorem rsUniformSafeguard {n : ℕ} (hn : 0 < n) (p l : Fin n → ℝ)
    (p0 : ∀ i, 0 ≤ p i) (p1 : ∑ i, p i = 1)
    (cap : ∀ i, l i ≤ 1) (γ : ℝ) (hg : 0 < γ) (hg1 : γ < 1) :
    let q : Fin n → ℝ := fun i => (1-γ)*p i + γ/(n:ℝ)
    (∑ i, q i) = 1 ∧
      (∀ i, γ/(n:ℝ) ≤ q i) ∧
      (∀ B : ℝ, 0 ≤ B → (∀ i, l i ≤ B*p i) →
        ∀ i, l i ≤ (B/(1-γ))*q i) ∧
      ∀ i, l i ≤ ((n:ℝ)/γ)*q i
```

- Checked inside [C26.rsUniformSafeguard / n0](C26.lean#L9343) · `: (0:ℝ) < n`
- Checked inside [C26.rsUniformSafeguard / g0](C26.lean#L9344) · `: 0 < 1-γ`

## Exercise 18.21 · One quarter for insurance. ★★★

Use one quarter uniform. Show that six as an old budget implies eight as a new budget. Give a new bound without assuming the old budget.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 126 · EPUB c18.xhtml · [C26.rsMixQuarter](C26.lean#L9377)

```lean
theorem rsMixQuarter {n : ℕ} (hn : 0 < n) (p l : Fin n → ℝ)
    (p0 : ∀ i, 0 ≤ p i) (p1 : ∑ i, p i = 1)
    (cap : ∀ i, l i ≤ 1) :
    let q : Fin n → ℝ := fun i => (1-1/4)*p i + (1/4)/(n:ℝ)
    (∀ i, l i ≤ (4*(n:ℝ))*q i) ∧
      ((∀ i, l i ≤ 6*p i) → ∀ i, l i ≤ 8*q i)
```

- Checked inside [C26.rsMixQuarter / res](C26.lean#L9383) · `:= rsUniformSafeguard hn p l p0 p1 cap (1/4) (by norm_num) (by norm_num)`

## Theorem 18.22 · The weight of a single label.

The categorical measure of a singleton is the nonnegative part of the weight at its label.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 126 · EPUB c18.xhtml · [C26.categorical_singleton](C26.lean#L9416)

```lean
theorem categorical_singleton {n : ℕ} (p : Fin n → ℝ) (i : Fin n) :
    rsCategorical p {i} = ENNReal.ofReal (p i)
```


## Theorem 18.23 · Uniform treatment of labels.

Uniform weights assign equal singleton masses to any two labels in a table with m+1 rows.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 127 · EPUB c18.xhtml · [C26.uniform_region_label](C26.lean#L9432)

```lean
theorem uniform_region_label {m : ℕ} (i j : Fin (m+1)) :
    let p : Fin (m+1) → ℝ := fun _ => 1/(m+1:ℝ)
    rsCategorical p {i} = rsCategorical p {j}
```


## Theorem 18.24 · Equal treatment of the two regions.

For m>0, the half-region weights give a probability law that puts mass one half on the solitary label.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 127 · EPUB c18.xhtml · [C26.half_region_law](C26.lean#L9455)

```lean
theorem half_region_law {m : ℕ} (hm : 0 < m) :
    let p := halfRegionWeights m
    IsProbabilityMeasure (rsCategorical p) ∧ rsCategorical p {0} = 1/2
```

- Checked inside [C26.half_region_law / mpos](C26.lean#L9460) · `: (0:ℝ) < m`

## Counterexample 18.25 · Changing the law can change the Gram mean.

Take the one-column frame (1,0). Use a single draw concentrated on the first row and keep the scale from the uniform two-row law. The original Gram entry is one and the expected sampled entry is two.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 127 · EPUB c18.xhtml · [C26.stale_uniform_scaling_bias](C26.lean#L9482)

```lean
theorem stale_uniform_scaling_bias :
    let W : Fin 2 → Fin 1 → ℝ := fun i _ => if i = 0 then 1 else 0
    let p : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
    let u : Fin 2 → ℝ := fun _ => 1/2
    (∑ i, (W i 0)^2) = 1 ∧
      (∫ i, (rsWeightedRow 1 W u i 0)^2 ∂rsCategorical p) = 2
```


## Theorem 18.26 · The algebraic zero convention.

A zero probability gives a zero scaled row in the formula for every draw count and coordinate.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 127 · EPUB c18.xhtml · [C26.weighted_row_for_zero_probability](C26.lean#L9503)

```lean
theorem weighted_row_for_zero_probability {n r s : ℕ} (p : Fin n → ℝ)
    (W : Fin n → Fin r → ℝ) (i : Fin n) (a : Fin r) (h : p i = 0) :
    rsWeightedRow s W p i a = 0
```


## Theorem 18.27 · Realized labels have positive weights almost surely.

For a finite tuple of reads with the given categorical marginal, almost surely every observed label has positive weight.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 128 · EPUB c18.xhtml · [C26.draws_in_support](C26.lean#L9516)

```lean
theorem draws_in_support {n s : ℕ} (p : Fin n → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (I : Fin s → Ω → Fin n) (law : ∀ k, HasLaw (I k) (rsCategorical p)
      μ) :
    ∀ᵐ ω ∂μ, ∀ k, 0 < p (I k ω)
```


## Theorem 18.28 · The sample matrix implements the read.

Row k of SW has precisely the scaled entries at label I(k).

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 128 · EPUB c18.xhtml · [C26.sampling_matrix_apply](C26.lean#L9552)

```lean
theorem sampling_matrix_apply {n r s : ℕ} (W : Matrix (Fin n) (Fin r)
  ℝ)
    (p : Fin n → ℝ) (I : Fin s → Fin n) (k : Fin s) (a : Fin r) :
    (samplingMatrix p I * W) k a = rsWeightedRow s W p (I k) a
```


## Theorem 18.29 · The sample matrix gives the claimed Gram.

Every entry of (SW)ᵀ(SW) is the sum of the products of the two corresponding returned entries.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 128 · EPUB c18.xhtml · [C26.sampling_matrix_gram](C26.lean#L9568)

```lean
theorem sampling_matrix_gram {n r s : ℕ} (W : Matrix (Fin n) (Fin r) ℝ)
    (p : Fin n → ℝ) (I : Fin s → Fin n) (a b : Fin r) :
    let A := samplingMatrix p I * W
    (A.transpose * A) a b =
      ∑ k, rsWeightedRow s W p (I k) a * rsWeightedRow s W p (I k) b :=
        by
  dsimp
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, sampling_matrix_apply]
```


## Theorem 18.30 · The budget constraint covers both cases.

For a nonnegative score and weight, the constraint ℓ≤Bp is equivalent to either p=0 with ℓ=0, or p>0 with ℓ/p≤B.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 128 · EPUB c18.xhtml · [C26.feasible_at_label](C26.lean#L9586)

```lean
theorem feasible_at_label {l p B : ℝ} (hl : 0 ≤ l) (hp : 0 ≤ p) :
    l ≤ B*p ↔ (p = 0 ∧ l = 0) ∨ (0 < p ∧ l/p ≤ B)
```


## Theorem 18.31 · Mixing proposals mixes their laws.

For nonnegative weights and 0≤γ≤1, the categorical measure of the mixed weights is the corresponding mixture of the original and uniform measures.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 128 · EPUB c18.xhtml · [C26.categorical_mix](C26.lean#L9601)

```lean
theorem categorical_mix {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i) (γ : ℝ) (hg : 0 ≤ γ) (hg1 : γ ≤ 1) :
    rsCategorical (fun i => (1-γ)*p i + γ/n) =
      ENNReal.ofReal (1-γ) • rsCategorical p +
      ENNReal.ofReal γ • rsCategorical (fun _ => 1/(n:ℝ))
```

- Checked inside [C26.categorical_mix / hc](C26.lean#L9606) · `: 0 ≤ 1-γ`

## Lemma 19.1 · Center two equally likely values.

Four times the centered second moment of an equally likely pair a,b equals (a−b)².

Checked inline · 19. The variance of a sampled Gram matrix · PDF code p. 129 · EPUB c19.xhtml · [C26.rsTwoVariance](C26.lean#L9645)

```lean
theorem rsTwoVariance (a b : Int) :
    2*(a*a+b*b) - (a+b)*(a+b) = (a-b)*(a-b)
```


## Theorem 19.2 · Mean and variance of an independent sample average.

With identical categorical marginals and independent draws, the sample average has the population mean. Its variance is the population second moment minus the squared mean, divided by s.

Checked inline · 19. The variance of a sampled Gram matrix · PDF code p. 129 · EPUB c19.xhtml · [C26.categorical_sample_average_variance](C26.lean#L9658)

```lean
theorem categorical_sample_average_variance {n s : ℕ} (hs : 0 < s)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (p f : Fin n → ℝ) (np : ∀ i, 0 ≤ p i)
    (I : Fin s → Ω → Fin n) (ind : iIndepFun I μ)
    (law : ∀ k, HasLaw (I k) (rsCategorical p) μ) :
    let first := ∑ i, p i*f i
    let second := ∑ i, p i*(f i)^2
    let average := fun ω => (s:ℝ)⁻¹ * ∑ k, f (I k ω)
    (∫ ω, average ω ∂μ) = first ∧
      Var[average; μ] = (second-first^2)/(s:ℝ)
```

- Checked inside [C26.categorical_sample_average_variance / probability](C26.lean#L9668) · `: IsProbabilityMeasure μ`
- Checked inside [C26.categorical_sample_average_variance / m](C26.lean#L9672) · `: Measurable f`
- Checked inside [C26.categorical_sample_average_variance / msq](C26.lean#L9673) · `: Measurable (fun i => (f i)^2)`
- Checked inside [C26.categorical_sample_average_variance / eachMean](C26.lean#L9674) · `(k : Fin s) : (∫ ω, reads k ω ∂μ) = first`
- Checked inside [C26.categorical_sample_average_variance / eachSecond](C26.lean#L9678) · `(k : Fin s) : (∫ ω, (reads k ω)^2 ∂μ) = second`
- Checked inside [C26.categorical_sample_average_variance / eachInt](C26.lean#L9682) · `(k : Fin s) : Integrable (reads k) μ`
- Checked inside [C26.categorical_sample_average_variance / eachLp](C26.lean#L9684) · `(k : Fin s) : MemLp (reads k) 2 μ`
- Checked inside [C26.categorical_sample_average_variance / independentReads](C26.lean#L9688) · `: iIndepFun reads μ`
- Checked inside [C26.categorical_sample_average_variance / eachVar](C26.lean#L9690) · `(k : Fin s) : Var[reads k; μ] = second-first^2`
- Checked inside [C26.categorical_sample_average_variance / s0](C26.lean#L9694) · `: (s:ℝ) ≠ 0`
- Checked inside [C26.categorical_sample_average_variance / swap](C26.lean#L9702) · `: (fun ω => ∑ k, reads k ω) = ∑ k, reads k`

## Theorem 19.3 · The centered loss is integrable.

If u is the population mean, the squared difference between the sample average and u is integrable. Its integral equals the variance from the preceding theorem.

Checked inline · 19. The variance of a sampled Gram matrix · PDF code p. 130 · EPUB c19.xhtml · [C26.categorical_centered_square](C26.lean#L9722)

```lean
theorem categorical_centered_square {n s : ℕ} (hs : 0 < s)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (p f : Fin n → ℝ) (np : ∀ i, 0 ≤ p i)
    (I : Fin s → Ω → Fin n) (ind : iIndepFun I μ)
    (law : ∀ k, HasLaw (I k) (rsCategorical p) μ) (u : ℝ)
    (first : ∑ i, p i*f i = u) :
    let err := fun ω => ((s:ℝ)⁻¹ * (∑ k, f (I k ω)) - u)^2
    Integrable err μ ∧ (∫ ω, err ω ∂μ) =
      ((∑ i, p i*(f i)^2)-u^2)/(s:ℝ)
```

- Checked inside [C26.categorical_centered_square / each](C26.lean#L9734) · `(k) : MemLp (read k) 2 μ`
- Checked inside [C26.categorical_centered_square / h](C26.lean#L9735) · `: Integrable (read k) μ`
- Checked inside [C26.categorical_centered_square / hsum](C26.lean#L9740) · `: MemLp (fun ω => ∑ k, read k ω) 2 μ`
- Checked inside [C26.categorical_centered_square / havg](C26.lean#L9742) · `: MemLp avg 2 μ`
- Checked inside [C26.categorical_centered_square / hdiff](C26.lean#L9743) · `: MemLp (fun ω => avg ω-u) 2 μ`
- Checked inside [C26.categorical_centered_square / hz](C26.lean#L9744) · `:= (memLp_two_iff_integrable_sq hdiff.aestronglyMeasurable).mp hdiff`
- Checked inside [C26.categorical_centered_square / res](C26.lean#L9746) · `:= categorical_sample_average_variance hs p f np I ind law`

## Theorem 19.4 · The mean of the reads is the weighted Gram entry.

For nonnegative proposal weights, every entry of G is the sum of the corresponding weighted products of Chapter 18.

Checked inline · 19. The variance of a sampled Gram matrix · PDF code p. 130 · EPUB c19.xhtml · [C26.mean_gram_entry_eq_scaled](C26.lean#L9780)

```lean
theorem mean_gram_entry_eq_scaled {n r s : ℕ}
    (W : Fin n → Fin r → ℝ) (p : Fin n → ℝ) (np : ∀ i, 0 ≤ p i)
    {Ω : Type*} (I : Fin s → Ω → Fin n) (ω : Ω) (a b : Fin r) :
    meanGram W p I ω a b =
      ∑ k, rsWeightedRow s W p (I k ω) a * rsWeightedRow s W p (I k ω)
        b
```


## Theorem 19.5 · Identify the actual sampled Gram matrix.

For S built from the realized labels at ω, G is exactly (SW)ᵀ(SW).

Checked inline · 19. The variance of a sampled Gram matrix · PDF code p. 131 · EPUB c19.xhtml · [C26.actual_gram_eq_mean](C26.lean#L9802)

```lean
theorem actual_gram_eq_mean {n r s : ℕ}
    (W : Matrix (Fin n) (Fin r) ℝ) (p : Fin n → ℝ)
    (np : ∀ i, 0 ≤ p i) {Ω : Type*} (I : Fin s → Ω → Fin n)
    (ω : Ω) :
    let A := samplingMatrix p (fun k => I k ω) * W
    A.transpose * A = meanGram W p I ω
```


## Theorem 19.6 · The total second moment is a score sum.

Summing the second moments of all single readings gives ∑ᵢℓᵢ²/pᵢ.

Checked inline · 19. The variance of a sampled Gram matrix · PDF code p. 131 · EPUB c19.xhtml · [C26.gram_second_frob](C26.lean#L9820)

```lean
theorem gram_second_frob {n r : ℕ} (W : Fin n → Fin r → ℝ) (p : Fin n →
  ℝ) :
    (∑ a, ∑ b, ∑ i, p i*(gramRead W p a b i)^2) =
      ∑ i, (rsScore W i)^2/(p i)
```

- Checked inside [C26.gram_second_frob / flip](C26.lean#L9824) · `: (∑ a, ∑ b, ∑ i, p i*(gramRead W p a b i)^2) = ∑ i, ∑ a, ∑ b, p i*(gramRead W p a b i)^2`
- Checked inside [C26.gram_second_frob / scalar](C26.lean#L9833) · `(a b : Fin r) : p i*(gramRead W p a b i)^2 = (W i a*W i b)^2/p i`

## Theorem 19.7 · Exact expected squared Frobenius loss.

Assume s>0, the columns of W are orthonormal, and positive-score rows have positive weight. With independent draws of the categorical law and nonnegative weights, the loss ‖G−I‖² in Frobenius norm is integrable and has expectation (∑ᵢℓᵢ²/pᵢ−r)/s.

Checked inline · 19. The variance of a sampled Gram matrix · PDF code p. 131 · EPUB c19.xhtml · [C26.expected_gram_frobenius_error](C26.lean#L9852)

```lean
theorem expected_gram_frobenius_error {n r s : ℕ} (hs : 0 < s)
    (W : Fin n → Fin r → ℝ) (p : Fin n → ℝ) (np : ∀ i, 0 ≤ p i)
    (orth : ∀ a b, ∑ i, W i a * W i b = if a = b then 1 else 0)
    (support : ∀ i, 0 < rsScore W i → 0 < p i)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (I : Fin s → Ω → Fin n) (ind : iIndepFun I μ)
    (law : ∀ k, HasLaw (I k) (rsCategorical p) μ) :
    let loss := fun ω => ∑ a : Fin r, ∑ b : Fin r,
      (meanGram W p I ω a b - (if a = b then 1 else 0))^2
    Integrable loss μ ∧ (∫ ω, loss ω ∂μ) =
      ((∑ i, (rsScore W i)^2/p i) - (r:ℝ))/(s:ℝ)
```

- Checked inside [C26.expected_gram_frobenius_error / first](C26.lean#L9867) · `(a b : Fin r) : ∑ i, p i*Z a b i = δ a b`
- Checked inside [C26.expected_gram_frobenius_error / score](C26.lean#L9872) · `: rsScore W i = 0`
- Checked inside [C26.expected_gram_frobenius_error / centered](C26.lean#L9878) · `(a b : Fin r) : Integrable (L a b) μ ∧ (∫ ω, L a b ω ∂μ) = ((∑ i, p i*(Z a b i)^2) - (δ a b)^2)/(s:ℝ)`
- Checked inside [C26.expected_gram_frobenius_error / innerInt](C26.lean#L9883) · `(a : Fin r) : Integrable (fun ω => ∑ b, L a b ω) μ`
- Checked inside [C26.expected_gram_frobenius_error / integrated](C26.lean#L9889) · `(a : Fin r) : (∫ ω, ∑ b, L a b ω ∂μ) = ∑ b, ((∑ i, p i*(Z a b i)^2) - (δ a b)^2)/(s:ℝ)`
- Checked inside [C26.expected_gram_frobenius_error / count](C26.lean#L9896) · `: (∑ a : Fin r, ∑ b : Fin r, (δ a b)^2) = (r:ℝ)`

## Proposition 19.8 · Two blocks.

For positive relative weights p,q on two blocks with scores a,b, the excess second moment multiplied by pq equals (aq−bp)².

Checked inline · 19. The variance of a sampled Gram matrix · PDF code p. 132 · EPUB c19.xhtml · [C26.rsImbalance](C26.lean#L9912)

```lean
theorem rsImbalance (a b p q : Int) :
    (p+q)*(a*a*q+b*b*p) - p*q*((a+b)*(a+b)) =
      (a*q-b*p)*(a*q-b*p)
```


## Theorem 19.9 · The excess is a sum of squared slacks.

Let L be the score sum. For normalized weights and zero scores at zero weights, the difference ∑ᵢℓᵢ²/pᵢ−L² equals ∑ᵢ(ℓᵢ−Lpᵢ)²/pᵢ.

Checked inline · 19. The variance of a sampled Gram matrix · PDF code p. 132 · EPUB c19.xhtml · [C26.moment_excess](C26.lean#L9932)

```lean
theorem moment_excess {n : ℕ} (l p : Fin n → ℝ)
    (one : ∑ i, p i = 1) (support : ∀ i, p i = 0 → l i = 0) :
    let L := ∑ i, l i
    (∑ i, (l i)^2/(p i)) - L^2 = ∑ i, (l i - L*p i)^2/(p i)
```

- Checked inside [C26.moment_excess / expand](C26.lean#L9937) · `(i : Fin n) : (l i - L*p i)^2/(p i) = (l i)^2/(p i)-2*L*l i+L^2*p i`

## Theorem 19.10 · The lowest second moment and equality.

Under the preceding support and normalization conditions, nonnegative weights give second moment at least L². Equality holds exactly when every score equals L times its weight.

Checked inline · 19. The variance of a sampled Gram matrix · PDF code p. 133 · EPUB c19.xhtml · [C26.moment_minimum](C26.lean#L9957)

```lean
theorem moment_minimum {n : ℕ} (l p : Fin n → ℝ)
    (nonneg : ∀ i, 0 ≤ p i) (one : ∑ i, p i = 1)
    (support : ∀ i, p i = 0 → l i = 0) :
    let L := ∑ i, l i
    L^2 ≤ ∑ i, (l i)^2/(p i) ∧
      ((∑ i, (l i)^2/(p i)) = L^2 ↔ ∀ i, l i = L*p i)
```

- Checked inside [C26.moment_minimum / id](C26.lean#L9964) · `: (∑ i, (l i)^2/(p i)) - L^2 = ∑ i, (l i-L*p i)^2/(p i)`
- Checked inside [C26.moment_minimum / each](C26.lean#L9966) · `(i : Fin n) : 0 ≤ (l i-L*p i)^2/(p i)`
- Checked inside [C26.moment_minimum / s0](C26.lean#L9973) · `: ∑ i, (l i-L*p i)^2/(p i) = 0`
- Checked inside [C26.moment_minimum / sel](C26.lean#L9977) · `:= (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => each`
- Checked inside [C26.moment_minimum / zz](C26.lean#L9980) · `:= (div_eq_zero_iff.mp sel).resolve_right z`
- Checked inside [C26.moment_minimum / zero](C26.lean#L9984) · `(i : Fin n) : (l i-L*p i)^2/(p i) = 0`

## Theorem 19.11 · Normalized scores attain the minimum.

If scores are nonnegative and L>0, weights ℓᵢ/L are nonnegative, sum to one, satisfy the support condition and give second moment L².

Checked inline · 19. The variance of a sampled Gram matrix · PDF code p. 133 · EPUB c19.xhtml · [C26.leverage_moment_attained](C26.lean#L9998)

```lean
theorem leverage_moment_attained {n : ℕ} (l : Fin n → ℝ)
    (nonneg : ∀ i, 0 ≤ l i) (pos : 0 < ∑ i, l i) :
    let L := ∑ i, l i
    let p (i : Fin n) := l i/L
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
      (∀ i, p i = 0 → l i = 0) ∧ (∑ i, (l i)^2/p i) = L^2
```

- Checked inside [C26.leverage_moment_attained / pn](C26.lean#L10006) · `i : 0 ≤ p i`
- Checked inside [C26.leverage_moment_attained / p1](C26.lean#L10007) · `: ∑ i, p i = 1`
- Checked inside [C26.leverage_moment_attained / ps](C26.lean#L10010) · `i (h : p i = 0) : l i = 0`

## Theorem 19.12 · The sum of the frame scores is the rank.

For an orthonormal-column frame with r columns the score sum is r.

Checked inline · 19. The variance of a sampled Gram matrix · PDF code p. 133 · EPUB c19.xhtml · [C26.frame_score_total](C26.lean#L10025)

```lean
theorem frame_score_total {n r : ℕ} (W : Fin n → Fin r → ℝ)
    (orth : ∀ a b, ∑ i, W i a * W i b = if a = b then 1 else 0) :
    ∑ i, rsScore W i = (r:ℝ)
```


## Theorem 19.13 · A lower bound for every supported law.

For the independent draws of the exact loss theorem, assume also normalized proposal weights. Then the expected squared Frobenius loss is at least r(r−1)/s.

Checked inline · 19. The variance of a sampled Gram matrix · PDF code p. 134 · EPUB c19.xhtml · [C26.gram_frobenius_loss_minimum_bound](C26.lean#L10056)

```lean
theorem gram_frobenius_loss_minimum_bound {n r s : ℕ} (hs : 0 < s)
    (W : Fin n → Fin r → ℝ) (p : Fin n → ℝ) (np : ∀ i, 0 ≤ p i)
    (one : ∑ i, p i = 1)
    (orth : ∀ a b, ∑ i, W i a * W i b = if a = b then 1 else 0)
    (support : ∀ i, 0 < rsScore W i → 0 < p i)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (I : Fin s → Ω → Fin n) (ind : iIndepFun I μ)
    (law : ∀ k, HasLaw (I k) (rsCategorical p) μ) :
    (r:ℝ)*((r:ℝ)-1)/(s:ℝ) ≤
      ∫ ω, frobSquare (meanGram W p I ω - 1) ∂μ
```

- Checked inside [C26.gram_frobenius_loss_minimum_bound / zero](C26.lean#L10067) · `(i) (z : p i = 0) : rsScore W i = 0`
- Checked inside [C26.gram_frobenius_loss_minimum_bound / low](C26.lean#L10071) · `:= (moment_minimum (rsScore W) p np one zero).1`
- Checked inside [C26.gram_frobenius_loss_minimum_bound / eq](C26.lean#L10073) · `:= (expected_gram_frobenius_error hs W p np orth support I ind law).2`
- Checked inside [C26.gram_frobenius_loss_minimum_bound / same](C26.lean#L10075) · `(ω) : frobSquare (meanGram W p I ω - 1) = ∑ a, ∑ b, (meanGram W p I ω a b - (if a = b then 1 else 0))^2`

## Theorem 19.14 · The exact loss at leverage sampling.

When r,s are positive and the proposal uses normalized leverage, the squared Frobenius loss is integrable and has expectation r(r−1)/s.

Checked inline · 19. The variance of a sampled Gram matrix · PDF code p. 134 · EPUB c19.xhtml · [C26.leverage_gram_moments](C26.lean#L10092)

```lean
theorem leverage_gram_moments {n r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (W : Fin n → Fin r → ℝ)
    (orth : ∀ a b, ∑ i, W i a * W i b = if a = b then 1 else 0)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (I : Fin s → Ω → Fin n) (ind : iIndepFun I μ)
    (law : ∀ k, HasLaw (I k) (rsCategorical (fun i => rsScore W
      i/(r:ℝ))) μ) :
    let p := fun i => rsScore W i/(r:ℝ)
    let E := fun ω => meanGram W p I ω - 1
    Integrable (fun ω => frobSquare (E ω)) μ ∧
      (∫ ω, frobSquare (E ω) ∂μ) = (r:ℝ)*((r:ℝ)-1)/(s:ℝ)
```

- Checked inside [C26.leverage_gram_moments / r0](C26.lean#L10105) · `: 0 < (r:ℝ)`
- Checked inside [C26.leverage_gram_moments / nscore](C26.lean#L10106) · `(i) : 0 ≤ rsScore W i`
- Checked inside [C26.leverage_gram_moments / np](C26.lean#L10108) · `(i) : 0 ≤ p i`
- Checked inside [C26.leverage_gram_moments / support](C26.lean#L10109) · `(i) (h : 0 < rsScore W i) : 0 < p i`
- Checked inside [C26.leverage_gram_moments / total](C26.lean#L10110) · `:= frame_score_total W orth`
- Checked inside [C26.leverage_gram_moments / pos](C26.lean#L10111) · `: 0 < ∑ i, rsScore W i`
- Checked inside [C26.leverage_gram_moments / opt](C26.lean#L10112) · `:= (leverage_moment_attained (rsScore W) nscore pos).2.2.2`
- Checked inside [C26.leverage_gram_moments / same](C26.lean#L10115) · `(ω) : frobSquare (meanGram W p I ω - 1) = ∑ a, ∑ b, (meanGram W p I ω a b - (if a = b then 1 else 0))^2`
- Checked inside [C26.leverage_gram_moments / eq](C26.lean#L10119) · `:= expected_gram_frobenius_error hs W p np orth support I ind law`

## Theorem 19.15 · Rank one is exact almost surely.

For independent leverage samples of a one-column frame and s>0, the sampled Gram equals the identity almost surely.

Checked inline · 19. The variance of a sampled Gram matrix · PDF code p. 135 · EPUB c19.xhtml · [C26.rank_one_leverage_gram_exact](C26.lean#L10137)

```lean
theorem rank_one_leverage_gram_exact {n s : ℕ} (hs : 0 < s)
    (W : Fin n → Fin 1 → ℝ)
    (orth : ∀ a b, ∑ i, W i a * W i b = if a = b then 1 else 0)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (I : Fin s → Ω → Fin n) (ind : iIndepFun I μ)
    (law : ∀ k, HasLaw (I k) (rsCategorical (fun i => rsScore W i)) μ)
      :
    (fun ω => meanGram W (rsScore W) I ω) =ᵐ[μ] (fun _ => 1)
```

- Checked inside [C26.rank_one_leverage_gram_exact / moments](C26.lean#L10149) · `:= leverage_gram_moments (r:=1) (by decide) hs W orth I ind (by simpa using law')`
- Checked inside [C26.rank_one_leverage_gram_exact / intAndZero](C26.lean#L10152) · `: Integrable (fun ω => frobSquare (E ω)) μ ∧ (∫ ω, frobSquare (E ω) ∂μ) = 0`
- Checked inside [C26.rank_one_leverage_gram_exact / nonneg](C26.lean#L10155) · `: 0 ≤ (fun ω => frobSquare (E ω))`
- Checked inside [C26.rank_one_leverage_gram_exact / ae0](C26.lean#L10158) · `:= (integral_eq_zero_iff_of_nonneg nonneg intAndZero.1).mp intAndZero.2`
- Checked inside [C26.rank_one_leverage_gram_exact / E0](C26.lean#L10162) · `: E ω = 0`
- Checked inside [C26.rank_one_leverage_gram_exact / hrow](C26.lean#L10164) · `:= (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp h a (Finset.mem_univ a)`
- Checked inside [C26.rank_one_leverage_gram_exact / hab](C26.lean#L10167) · `:= (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hrow b (Finset.mem_univ b)`

## Theorem 19.16 · Rank two has positive expected error.

For an orthonormal two-column frame and any supported normalized proposal, finitely many positive independent draws have strictly positive expected squared Frobenius loss.

Checked inline · 19. The variance of a sampled Gram matrix · PDF code p. 135 · EPUB c19.xhtml · [C26.rank_two_gram_positive_loss](C26.lean#L10181)

```lean
theorem rank_two_gram_positive_loss {n s : ℕ} (hs : 0 < s)
    (W : Fin n → Fin 2 → ℝ) (p : Fin n → ℝ) (np : ∀ i, 0 ≤ p i)
    (one : ∑ i, p i = 1)
    (orth : ∀ a b, ∑ i, W i a * W i b = if a = b then 1 else 0)
    (support : ∀ i, 0 < rsScore W i → 0 < p i)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (I : Fin s → Ω → Fin n) (ind : iIndepFun I μ)
    (law : ∀ k, HasLaw (I k) (rsCategorical p) μ) :
    0 < ∫ ω, frobSquare (meanGram W p I ω - 1) ∂μ
```

- Checked inside [C26.rank_two_gram_positive_loss / bound](C26.lean#L10190) · `:= gram_frobenius_loss_minimum_bound hs W p np one orth support I ind law`

## Exercise 19.17 · When the positive-rank bound vanishes. ★

For a positive natural rank, the numerator r(r−1) is zero precisely when r=1.

Checked inline · 19. The variance of a sampled Gram matrix · PDF code p. 135 · EPUB c19.xhtml · [C26.rsNoVariance](C26.lean#L10205)

```lean
theorem rsNoVariance (r : Nat) (h : 0 < r) :
    r*(r-1) = 0 ↔ r = 1
```


## Theorem 19.18 · Operator norm is bounded by Frobenius norm.

For a real matrix the norm of its Euclidean operator is at most the square root of its squared Frobenius norm.

Checked inline · 19. The variance of a sampled Gram matrix · PDF code p. 136 · EPUB c19.xhtml · [C26.matrix_operator_le_frobenius](C26.lean#L10222)

```lean
theorem matrix_operator_le_frobenius {m n : ℕ} (A : Matrix (Fin m) (Fin
  n) ℝ) :
    ‖matrixOp A‖ ≤ Real.sqrt (frobSquare A)
```

- Checked inside [C26.matrix_operator_le_frobenius / f0](C26.lean#L10225) · `: 0 ≤ frobSquare A`

## Theorem 19.19 · Markov control of operator error.

On a finite measure space with integrable squared Frobenius loss, the measure of operator error greater than ε>0 is at most the integral of that loss divided by ε².

Checked inline · 19. The variance of a sampled Gram matrix · PDF code p. 136 · EPUB c19.xhtml · [C26.matrix_operator_markov](C26.lean#L10250)

```lean
theorem matrix_operator_markov {m n : ℕ} {Ω : Type*} [MeasurableSpace
  Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (A : Ω → Matrix (Fin m) (Fin n)
      ℝ)
    (int : Integrable (fun ω => frobSquare (A ω)) μ) (ε : ℝ) (he : 0 <
      ε) :
    μ.real {ω | ε < ‖matrixOp (A ω)‖} ≤
      (∫ ω, frobSquare (A ω) ∂μ)/ε^2
```

- Checked inside [C26.matrix_operator_markov / nonneg](C26.lean#L10258) · `(ω : Ω) : 0 ≤ frobSquare (A ω)`
- Checked inside [C26.matrix_operator_markov / incl](C26.lean#L10261) · `: {ω | ε < ‖matrixOp (A ω)‖} ⊆ {ω | ε^2 ≤ frobSquare (A ω)}`
- Checked inside [C26.matrix_operator_markov / up](C26.lean#L10264) · `: ε ≤ Real.sqrt (frobSquare (A ω))`
- Checked inside [C26.matrix_operator_markov / squared](C26.lean#L10267) · `:= (sq_le_sq₀ he.le (Real.sqrt_nonneg _)).mpr up`
- Checked inside [C26.matrix_operator_markov / m](C26.lean#L10270) · `:= mul_meas_ge_le_integral_of_nonneg (ae_of_all μ nonneg) int (ε^2)`
- Checked inside [C26.matrix_operator_markov / eps2](C26.lean#L10272) · `: 0 < ε^2`

## Theorem 19.20 · Failure probability at the optimal proposal.

With positive rank and draw count and independent leverage sampling, the probability of operator error greater than ε>0 is at most r(r−1)/(sε²).

Checked inline · 19. The variance of a sampled Gram matrix · PDF code p. 136 · EPUB c19.xhtml · [C26.leverage_gram_operator_risk](C26.lean#L10284)

```lean
theorem leverage_gram_operator_risk {n r s : ℕ} (hr : 0 < r) (hs : 0 <
  s)
    (W : Fin n → Fin r → ℝ)
    (orth : ∀ a b, ∑ i, W i a * W i b = if a = b then 1 else 0)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (I : Fin s → Ω → Fin n) (ind : iIndepFun I μ)
    (law : ∀ k, HasLaw (I k) (rsCategorical (fun i => rsScore W
      i/(r:ℝ))) μ)
    (ε : ℝ) (he : 0 < ε) :
    let p := fun i => rsScore W i/(r:ℝ)
    μ.real {ω | ε < ‖matrixOp (meanGram W p I ω - 1)‖} ≤
      (r:ℝ)*((r:ℝ)-1)/((s:ℝ)*ε^2)
```

- Checked inside [C26.leverage_gram_operator_risk / moments](C26.lean#L10299) · `:= leverage_gram_moments hr hs W orth I ind law`
- Checked inside [C26.leverage_gram_operator_risk / bound](C26.lean#L10302) · `:= matrix_operator_markov E moments.1 ε he`

## Exercise 19.21 · The elementary bill. ★★

For r=100, ε=1/4 and risk tolerance 1/100, find the least integer sample count certified by this estimate.

Checked inline · 19. The variance of a sampled Gram matrix · PDF code p. 137 · EPUB c19.xhtml · [C26.rsMarkov](C26.lean#L10316)

```lean
theorem rsMarkov (s : Nat) :
    100*(100-1)*16*100 ≤ s ↔ 15840000 ≤ s
```


## Example 19.22 · The same mean and different risks.

Consider the unit column with two equal positive entries. Draw one row with probabilities p and q, both positive and adding to one. The sampled Gram scalar has mean one and expected squared error (p−q)²/(4pq). The error vanishes exactly for equal weights.

Checked inline · 19. The variance of a sampled Gram matrix · PDF code p. 137 · EPUB c19.xhtml · [C26.cfEqualColumn](C26.lean#L10337)

```lean
theorem cfEqualColumn {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (mass : p+q = 1) :
    let a := 1/(2*p)
    let b := 1/(2*q)
    let risk := p*(a-1)^2 + q*(b-1)^2
    p*a+q*b = 1 ∧ risk = (p-q)^2/(4*p*q) ∧ (risk = 0 ↔ p = q)
```

- Checked inside [C26.cfEqualColumn / ea](C26.lean#L10344) · `: a-1 = (q-p)/(2*p)`
- Checked inside [C26.cfEqualColumn / eb](C26.lean#L10348) · `: b-1 = (p-q)/(2*q)`
- Checked inside [C26.cfEqualColumn / eq](C26.lean#L10352) · `: risk = (p-q)^2/(4*p*q)`

## Exercise 19.23 · Miss a risk target by as much as you wish. ★★★

Given D ≥ 0, choose positive p and q as in Example 19.22 for which the expected squared error is strictly greater than D. Keep the same unit column and the same number of samples.

Checked inline · 19. The variance of a sampled Gram matrix · PDF code p. 137 · EPUB c19.xhtml · [C26.cfUnboundedRowRisk](C26.lean#L10373)

```lean
theorem cfUnboundedRowRisk (D : ℝ) (hd : 0 ≤ D) :
    ∃ p q : ℝ, 0 < p ∧ 0 < q ∧ p+q = 1 ∧
      D < (p-q)^2/(4*p*q)
```

- Checked inside [C26.cfUnboundedRowRisk / hp](C26.lean#L10378) · `: 0 < p`
- Checked inside [C26.cfUnboundedRowRisk / hs](C26.lean#L10379) · `: p ≤ 1/4`
- Checked inside [C26.cfUnboundedRowRisk / hq](C26.lean#L10383) · `: 0 < q`
- Checked inside [C26.cfUnboundedRowRisk / eq](C26.lean#L10384) · `: 4*p*(D+1) = 1`
- Checked inside [C26.cfUnboundedRowRisk / mass](C26.lean#L10385) · `: p+q = 1`
- Checked inside [C26.cfUnboundedRowRisk / id](C26.lean#L10386) · `: (p-q)^2 = 1-4*p*q`

## Theorem 20.1 · The scalar exponential chord.

For any real tilt θ, positive R, and 0≤x≤R, exp(θx)≤1+x(exp(θR)−1)/R.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 138 · EPUB c20.xhtml · [C26.exp_chord](C26.lean#L10418)

```lean
theorem exp_chord (θ R x : ℝ) (hR : 0 < R) (hx0 : 0 ≤ x) (hxR : x ≤ R)
  :
    Real.exp (θ*x) ≤ 1 + ((Real.exp (θ*R) - 1)/R)*x
```

- Checked inside [C26.exp_chord / b0](C26.lean#L10422) · `: 0 ≤ b`
- Checked inside [C26.exp_chord / b1](C26.lean#L10423) · `: b ≤ 1`
- Checked inside [C26.exp_chord / hb](C26.lean#L10424) · `: b*R = x`
- Checked inside [C26.exp_chord / h](C26.lean#L10425) · `:= convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (θ*R)) (sub_nonneg.mpr b1) b0 (sub_add_cancel 1 b)`
- Checked inside [C26.exp_chord / arg](C26.lean#L10429) · `: b*(θ*R) = θ*x`

## Theorem 20.2 · Exponentiate in an eigenbasis.

For a real symmetric matrix A, the matrix exponential of θA is diagonal in an orthonormal eigenbasis of A, with entries exp(θλᵢ).

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 138 · EPUB c20.xhtml · [C26.exp_in_eigenbasis](C26.lean#L10443)

```lean
theorem exp_in_eigenbasis {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (h : A.IsHermitian) (θ : ℝ) :
    NormedSpace.exp (θ • A) =
      conjStarAlgAut ℝ _ h.eigenvectorUnitary
        (diagonal (fun i => Real.exp (θ*h.eigenvalues i)))
```

- Checked inside [C26.exp_in_eigenbasis / diag](C26.lean#L10449) · `: F (diagonal h.eigenvalues) = A`
- Checked inside [C26.exp_in_eigenbasis / sd](C26.lean#L10455) · `: θ • A = F (diagonal (fun i => θ*h.eigenvalues i))`

## Theorem 20.3 · The trace is the sum of exponentials.

The trace of exp(θA) is ∑ᵢ exp(θλᵢ).

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 139 · EPUB c20.xhtml · [C26.trace_exp_eigenvalues](C26.lean#L10478)

```lean
theorem trace_exp_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (h : A.IsHermitian) (θ : ℝ) :
    (NormedSpace.exp (θ • A)).trace = ∑ i, Real.exp (θ*h.eigenvalues i)
```


## Theorem 20.4 · One eigenvalue detects a violation.

If θt≤θλᵢ for one eigenvalue, then exp(θt)≤tr exp(θA).

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 139 · EPUB c20.xhtml · [C26.trace_exp_bounds_eigenvalue](C26.lean#L10493)

```lean
theorem trace_exp_bounds_eigenvalue {n : Type*} [Fintype n]
  [DecidableEq n]
    (A : Matrix n n ℝ) (h : A.IsHermitian) (θ threshold : ℝ)
    (i : n) (hi : θ*threshold ≤ θ*h.eigenvalues i) :
    Real.exp (θ*threshold) ≤ (NormedSpace.exp (θ • A)).trace
```


## Theorem 20.5 · Lift the chord to symmetric matrices.

If A is real symmetric with eigenvalues between 0 and R, the difference I+(exp(θR)−1)A/R−exp(θA) is positive semidefinite.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 139 · EPUB c20.xhtml · [C26.exp_chord_psd](C26.lean#L10511)

```lean
theorem exp_chord_psd {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (h : A.IsHermitian) (θ R : ℝ) (hR : 0 < R)
    (lo : ∀ i, 0 ≤ h.eigenvalues i) (hi : ∀ i, h.eigenvalues i ≤ R) :
    (1 + ((Real.exp (θ*R)-1)/R) • A - NormedSpace.exp (θ •
      A)).PosSemidef
```

- Checked inside [C26.exp_chord_psd / diag](C26.lean#L10519) · `: F (diagonal h.eigenvalues) = A`
- Checked inside [C26.exp_chord_psd / hed](C26.lean#L10523) · `:= exp_in_eigenbasis A h θ`
- Checked inside [C26.exp_chord_psd / form](C26.lean#L10526) · `: 1 + c • A - NormedSpace.exp (θ • A) = F (diagonal d)`
- Checked inside [C26.exp_chord_psd / hd](C26.lean#L10539) · `: (diagonal d).PosSemidef`

## Theorem 20.6 · Positivity of the matrix exponential.

The exponential of any real multiple of a real symmetric matrix is positive semidefinite.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 139 · EPUB c20.xhtml · [C26.exp_is_psd](C26.lean#L10555)

```lean
theorem exp_is_psd {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (h : A.IsHermitian) (θ : ℝ) :
    (NormedSpace.exp (θ • A)).PosSemidef
```

- Checked inside [C26.exp_is_psd / hp](C26.lean#L10559) · `: (diagonal (fun i => Real.exp (θ*h.eigenvalues i))).PosSemidef`

## Theorem 20.7 · Trace of a product of two positive matrices.

For positive semidefinite A and B, tr(AB)≥0.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 140 · EPUB c20.xhtml · [C26.trace_product_nonneg](C26.lean#L10574)

```lean
theorem trace_product_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A*B).trace
```

- Checked inside [C26.trace_product_nonneg / hC](C26.lean#L10580) · `: C.PosSemidef`
- Checked inside [C26.trace_product_nonneg / spectral](C26.lean#L10583) · `: A = U*D*star U`

## Theorem 20.8 · Compare traces against a positive factor.

If A and C−B are positive semidefinite, then tr(AB)≤tr(AC).

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 140 · EPUB c20.xhtml · [C26.trace_product_mono](C26.lean#L10607)

```lean
theorem trace_product_mono {n : Type*} [Fintype n] [DecidableEq n]
    (A B C : Matrix n n ℝ) (hA : A.PosSemidef) (h : (C-B).PosSemidef) :
    (A*B).trace ≤ (A*C).trace
```

- Checked inside [C26.trace_product_mono / lower](C26.lean#L10610) · `:= trace_product_nonneg A (C-B) hA h`

## Theorem 20.9 · Average the exponential chord.

For a finite table of symmetric matrices with spectrum between 0 and R, take nonnegative weights summing to one. If their weighted mean is mI, the weighted mean of exp(θX) is bounded in quadratic form order by (1+m(exp(θR)−1)/R)I.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 140 · EPUB c20.xhtml · [C26.weighted_exponential_chord](C26.lean#L10622)

```lean
theorem weighted_exponential_chord {n ι : Type*} [Fintype n]
  [DecidableEq n] [Fintype ι]
    (X : ι → Matrix n n ℝ) (w : ι → ℝ) (θ R mean : ℝ) (hR : 0 < R)
    (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1)
    (hX : ∀ i, (X i).IsHermitian)
    (lo : ∀ i j, 0 ≤ (hX i).eigenvalues j)
    (hi : ∀ i j, (hX i).eigenvalues j ≤ R)
    (iso : ∑ i, w i • X i = mean • (1 : Matrix n n ℝ)) :
    (((1 + (Real.exp (θ*R)-1)/R * mean) : ℝ) • (1 : Matrix n n ℝ) -
      ∑ i, w i • NormedSpace.exp (θ • X i)).PosSemidef
```

- Checked inside [C26.weighted_exponential_chord / total](C26.lean#L10633) · `: (∑ i, w i • (1 + c • X i - NormedSpace.exp (θ • X i))).PosSemidef`
- Checked inside [C26.weighted_exponential_chord / const](C26.lean#L10638) · `: (∑ i, w i • (1 : Matrix n n ℝ)) = 1`
- Checked inside [C26.weighted_exponential_chord / lin](C26.lean#L10640) · `: (∑ i, w i • (c • X i)) = (c*mean) • (1 : Matrix n n ℝ)`

## Theorem 20.10 · One trace step.

For fixed symmetric H, assume the weighted exponential mean is at most αI in quadratic form order. Assume also the Golden–Thompson trace comparison for H and each θXᵢ. The weighted trace after one draw is at most α tr exp(H).

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 141 · EPUB c20.xhtml · [C26.trace_step_of_exponential_chord](C26.lean#L10659)

```lean
theorem trace_step_of_exponential_chord {n ι : Type*} [Fintype n]
  [DecidableEq n] [Fintype ι]
    (H : Matrix n n ℝ) (hH : H.IsHermitian) (X : ι → Matrix n n ℝ)
    (w : ι → ℝ) (θ α : ℝ) (w0 : ∀ i, 0 ≤ w i)
    (moment : (α • (1 : Matrix n n ℝ) -
      ∑ i, w i • NormedSpace.exp (θ • X i)).PosSemidef)
    (gt : ∀ i, (NormedSpace.exp (H+θ • X i)).trace ≤
      (NormedSpace.exp H * NormedSpace.exp (θ • X i)).trace) :
    (∑ i, w i * (NormedSpace.exp (H+θ • X i)).trace) ≤
      α * (NormedSpace.exp H).trace
```

- Checked inside [C26.trace_step_of_exponential_chord / epos](C26.lean#L10670) · `: E.PosSemidef`
- Checked inside [C26.trace_step_of_exponential_chord / h](C26.lean#L10671) · `:= trace_product_mono E _ _ epos moment`

## Theorem 20.11 · Iterate the trace step.

For symmetric summands, nonnegative weights, α≥0 and the preceding one-step hypotheses at each symmetric partial sum, the depth-k recursive average is at most αᵏ tr exp(H).

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 141 · EPUB c20.xhtml · [C26.trace_read_average_bound](C26.lean#L10702)

```lean
theorem trace_read_average_bound {n ι : Type*} [Fintype n] [DecidableEq
  n] [Fintype ι]
    (w : ι → ℝ) (X : ι → Matrix n n ℝ) (θ α : ℝ) (hα : 0 ≤ α)
    (w0 : ∀ i, 0 ≤ w i) (hX : ∀ i, (X i).IsHermitian)
    (moment : (α • (1 : Matrix n n ℝ) -
      ∑ i, w i • NormedSpace.exp (θ • X i)).PosSemidef)
    (gt : ∀ (H : Matrix n n ℝ), H.IsHermitian → ∀ i,
      (NormedSpace.exp (H+θ • X i)).trace ≤
        (NormedSpace.exp H * NormedSpace.exp (θ • X i)).trace)
    (k : ℕ) (H : Matrix n n ℝ) (hH : H.IsHermitian) :
    traceReadAverage w X θ k H ≤ α^k * (NormedSpace.exp H).trace
```

- Checked inside [C26.trace_read_average_bound / hh](C26.lean#L10716) · `(i) : (H+θ • X i).IsHermitian`

## Theorem 20.12 · Bound the scalar multiplier.

For a positive sample count s and R>0 with sR≥1, α=1+(exp(θR)−1)/(sR) is positive and αˢ≤exp((exp(θR)−1)/R).

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 141 · EPUB c20.xhtml · [C26.trace_growth_scalar_bound](C26.lean#L10739)

```lean
theorem trace_growth_scalar_bound (θ R : ℝ) (s : ℕ)
    (hR : 0 < R) (hs : 0 < s) (hsize : 1 ≤ (s:ℝ)*R) :
    let α := 1+(Real.exp (θ*R)-1)/((s:ℝ)*R)
    0 < α ∧ α^s ≤ Real.exp ((Real.exp (θ*R)-1)/R)
```

- Checked inside [C26.trace_growth_scalar_bound / sp](C26.lean#L10745) · `: 0 < (s:ℝ)`
- Checked inside [C26.trace_growth_scalar_bound / den](C26.lean#L10746) · `: 0 < (s:ℝ)*R`
- Checked inside [C26.trace_growth_scalar_bound / qp](C26.lean#L10747) · `: 0 < 1+q`
- Checked inside [C26.trace_growth_scalar_bound / ex](C26.lean#L10753) · `: 1+q ≤ Real.exp q`
- Checked inside [C26.trace_growth_scalar_bound / move](C26.lean#L10755) · `: (s:ℝ)*q = t/R`

## Theorem 20.13 · Each weighted outer product is positive.

The row contribution formed from the square-root-scaled row is positive semidefinite.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 142 · EPUB c20.xhtml · [C26.row_psd](C26.lean#L10783)

```lean
theorem row_psd {n r : ℕ} (s : ℕ) (W : Fin n → Fin r → ℝ)
    (p : Fin n → ℝ) (i : Fin n) :
    (rowContribution s W p i).PosSemidef
```


## Theorem 20.14 · The sum is the sampled Gram.

For a fixed tuple of row labels, the sum of their row contribution matrices is (SW)ᵀ(SW).

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 142 · EPUB c20.xhtml · [C26.sum_rows_is_gram](C26.lean#L10797)

```lean
theorem sum_rows_is_gram {n r s : ℕ} (W : Matrix (Fin n) (Fin r) ℝ)
    (p : Fin n → ℝ) (I : Fin s → Fin n) :
    let A := C26.samplingMatrix p I * W
    ∑ k, rowContribution s W p (I k) = A.transpose * A
```


## Theorem 20.15 · The mean of one contribution.

With orthonormal columns, a positive draw count s, nonnegative weights and support on every positive-score row, the weighted mean of one row contribution is I/s.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 142 · EPUB c20.xhtml · [C26.mean_single_row](C26.lean#L10814)

```lean
theorem mean_single_row {n r s : ℕ} (hs : 0 < s)
    (W : Fin n → Fin r → ℝ) (p : Fin n → ℝ)
    (np : ∀ i, 0 ≤ p i)
    (support : ∀ i, 0 < C26.rsScore W i → 0 < p i)
    (orth : ∀ a b, ∑ i, W i a * W i b = if a=b then 1 else 0) :
    ∑ i, p i • rowContribution s W p i =
      ((s:ℝ)⁻¹) • (1 : Matrix (Fin r) (Fin r) ℝ)
```

- Checked inside [C26.mean_single_row / score](C26.lean#L10829) · `: C26.rsScore W i=0`
- Checked inside [C26.mean_single_row / spos](C26.lean#L10834) · `: (s:ℝ) ≠ 0`

## Theorem 20.16 · The trace reads the row score.

With nonnegative weights, the trace of one row contribution is ℓᵢ/(spᵢ), using the total inverse convention.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 143 · EPUB c20.xhtml · [C26.row_trace](C26.lean#L10845)

```lean
theorem row_trace {n r : ℕ} (s : ℕ) (W : Fin n → Fin r → ℝ)
    (p : Fin n → ℝ) (np : ∀ i, 0 ≤ p i) (i : Fin n) :
    (rowContribution s W p i).trace = C26.rsScore W i/((s:ℝ)*p i)
```


## Theorem 20.17 · Every row eigenvalue obeys the budget.

If s>0, B≥0 and ℓᵢ≤Bpᵢ, each eigenvalue of the row contribution is at most B/s.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 143 · EPUB c20.xhtml · [C26.row_eigenvalue_cap](C26.lean#L10862)

```lean
theorem row_eigenvalue_cap {n r s : ℕ} (hs : 0 < s)
    (W : Fin n → Fin r → ℝ) (p : Fin n → ℝ) (np : ∀ i, 0 ≤ p i)
    (B : ℝ) (hB : 0 ≤ B) (i : Fin n) (bound : C26.rsScore W i ≤ B*p i)
    (j : Fin r) :
    (row_psd s W p i).isHermitian.eigenvalues j ≤ B/(s:ℝ)
```

- Checked inside [C26.row_eigenvalue_cap / one](C26.lean#L10868) · `: h.isHermitian.eigenvalues j ≤ (rowContribution s W p i).trace`
- Checked inside [C26.row_eigenvalue_cap / sp](C26.lean#L10878) · `: 0 < (s:ℝ)`

## Theorem 20.18 · The joint law is a product.

A finite tuple of independent measurable reads with categorical marginals has their product law.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 143 · EPUB c20.xhtml · [C26.independent_tuple_law](C26.lean#L10896)

```lean
theorem independent_tuple_law {n s : ℕ} (p : Fin n → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (I : Fin s → Ω → Fin n) (ind : iIndepFun I μ)
    (law : ∀ k, HasLaw (I k) (C26.rsCategorical p) μ) :
    HasLaw (fun ω k => I k ω) (Measure.pi (fun _ : Fin s =>
      C26.rsCategorical p)) μ
```


## Theorem 20.19 · Multiply the weights on a tuple.

For normalized nonnegative weights, the product measure of a singleton tuple is the product of its coordinate weights.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 143 · EPUB c20.xhtml · [C26.product_atom_mass](C26.lean#L10916)

```lean
theorem product_atom_mass {n s : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i=1) (x : Fin s → Fin n) :
    (Measure.pi (fun _ : Fin s => C26.rsCategorical p)) {x} =
      ∏ k, ENNReal.ofReal (p (x k))
```


## Theorem 20.20 · Integrate over finite atoms.

On a finite space with measurable singletons and finite measure, the integral of any real function is the sum of its values times the singleton masses.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 144 · EPUB c20.xhtml · [C26.finite_integral_atoms](C26.lean#L10933)

```lean
theorem finite_integral_atoms {E : Type*} [Fintype E] [MeasurableSpace
  E]
    [MeasurableSingletonClass E] (ν : Measure E) [IsFiniteMeasure ν] (f
      : E → ℝ) :
    (∫ x, f x ∂ν) = ∑ x, (ν {x}).toReal * f x
```

- Checked inside [C26.finite_integral_atoms / whole](C26.lean#L10939) · `: ν = ∑ x : E, ν {x} • Measure.dirac x`
- Checked inside [C26.finite_integral_atoms / int](C26.lean#L10942) · `(x : E) : Integrable f (ν {x} • Measure.dirac x)`

## Theorem 20.21 · Integrate a function of actual reads.

For independent reads with normalized categorical weights, the integral of a real function of the read tuple equals its finite sum with product weights.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 144 · EPUB c20.xhtml · [C26.integrate_independent_tuple](C26.lean#L10959)

```lean
theorem integrate_independent_tuple {n s : ℕ}
    (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i=1)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (I : Fin s → Ω → Fin n) (ind : iIndepFun I μ)
    (law : ∀ k, HasLaw (I k) (C26.rsCategorical p) μ) (F : (Fin s → Fin
      n) → ℝ) :
    (∫ ω, F (fun k => I k ω) ∂μ) = ∑ x, (∏ k, p (x k)) * F x
```

- Checked inside [C26.integrate_independent_tuple / joint](C26.lean#L10968) · `:= independent_tuple_law p I ind law`
- Checked inside [C26.integrate_independent_tuple / fm](C26.lean#L10969) · `: Measurable F`

## Theorem 20.22 · Identify the recursive expectation.

The recursive trace average equals the finite sum over complete read tuples weighted by the product of their weights.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 144 · EPUB c20.xhtml · [C26.trace_read_average_eq_sum](C26.lean#L10984)

```lean
theorem trace_read_average_eq_sum {n r : ℕ} (w : Fin n → ℝ)
    (X : Fin n → Matrix (Fin r) (Fin r) ℝ) (θ : ℝ) (s : ℕ)
    (H : Matrix (Fin r) (Fin r) ℝ) :
    traceReadAverage w X θ s H =
      ∑ labels : Fin s → Fin n, (∏ k, w (labels k)) *
        (NormedSpace.exp (H + θ • ∑ k, X (labels k))).trace
```

- Checked inside [C26.trace_read_average_eq_sum / reidx](C26.lean#L10996) · `:= (Fin.consEquiv (fun _ : Fin (s+1) => Fin n)).sum_comp F`

## Lemma 20.23 · The numerator after clearing denominators.

For integer x, the expression (2+x)²−4(1+x) is x².

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 144 · EPUB c20.xhtml · [C26.rsDerivative](C26.lean#L11022)

```lean
theorem rsDerivative (x : Int) :
    (2+x)*(2+x)-4*(1+x) = x*x
```


## Theorem 20.24 · The upper logarithmic comparison.

For x≥0, log(1+x)≥2x/(2+x).

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 145 · EPUB c20.xhtml · [C26.upper_log_by_derivative](C26.lean#L11035)

```lean
theorem upper_log_by_derivative (e : ℝ) (he : 0 ≤ e) :
    2*e/(2+e) ≤ Real.log (1+e)
```

- Checked inside [C26.upper_log_by_derivative / p₁](C26.lean#L11039) · `(x : ℝ) (hx : x ∈ Set.uIcc 0 e) : 0 < 1+x`
- Checked inside [C26.upper_log_by_derivative / p₂](C26.lean#L11042) · `(x : ℝ) (hx : x ∈ Set.uIcc 0 e) : 0 < 2+x`
- Checked inside [C26.upper_log_by_derivative / deriv](C26.lean#L11044) · `(x : ℝ) (hx : x ∈ Set.uIcc 0 e) : HasDerivAt f (g x) x`
- Checked inside [C26.upper_log_by_derivative / a](C26.lean#L11046) · `:= ((hasDerivAt_id x).const_add 1).log (p₁ x hx).ne'`
- Checked inside [C26.upper_log_by_derivative / b](C26.lean#L11047) · `:= ((hasDerivAt_id x).const_mul (2:ℝ)).div ((hasDerivAt_id x).const_add 2) (p₂ x hx).ne'`
- Checked inside [C26.upper_log_by_derivative / cont](C26.lean#L11054) · `: ContinuousOn g (Set.uIcc 0 e)`
- Checked inside [C26.upper_log_by_derivative / fundamental](C26.lean#L11060) · `:= intervalIntegral.integral_eq_sub_of_hasDerivAt deriv cont.intervalIntegrable`
- Checked inside [C26.upper_log_by_derivative / nonneg](C26.lean#L11063) · `: 0 ≤ ∫ x in 0..e, g x`
- Checked inside [C26.upper_log_by_derivative / hu](C26.lean#L11066) · `: x ∈ Set.uIcc (0:ℝ) e`

## Theorem 20.25 · Simplify the two scalar rates.

For 0≤ε<1, the lower-tail rate ε+(1−ε)log(1−ε) is at least ε²/2, and the upper-tail rate (1+ε)log(1+ε)−ε is at least ε²/3.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 145 · EPUB c20.xhtml · [C26.chernoff_rates](C26.lean#L11081)

```lean
theorem chernoff_rates (e : ℝ) (he : 0 ≤ e) (h1 : e < 1) :
    e^2/2 ≤ e+(1-e)*Real.log (1-e) ∧
      e^2/3 ≤ (1+e)*Real.log (1+e)-e
```

- Checked inside [C26.chernoff_rates / plus](C26.lean#L11084) · `(x : ℝ) (hx : x ∈ Set.uIcc 0 e) : 0 < 1+x`
- Checked inside [C26.chernoff_rates / minus](C26.lean#L11087) · `(x : ℝ) (hx : x ∈ Set.uIcc 0 e) : 0 < 1-x`
- Checked inside [C26.chernoff_rates / ip](C26.lean#L11090) · `: IntervalIntegrable (fun x => Real.log (1+x)) volume 0 e`
- Checked inside [C26.chernoff_rates / im](C26.lean#L11093) · `: IntervalIntegrable (fun x => -Real.log (1-x)) volume 0 e`
- Checked inside [C26.chernoff_rates / ep](C26.lean#L11096) · `:= intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => (1+x)*Real.log (1+x)-x) (fun x hx => by have a := (hasDerivAt_id x).const_add 1 have b := a.log (plus x hx).ne' convert (a.mul b).sub (hasDerivAt_id x) using 1 · rfl · simp only [id_eq, one_mul] field_simp [(plus x hx).ne'] ring) ip`
- Checked inside [C26.chernoff_rates / a](C26.lean#L11099) · `:= (hasDerivAt_id x).const_add 1`
- Checked inside [C26.chernoff_rates / b](C26.lean#L11100) · `:= a.log (plus x hx).ne'`
- Checked inside [C26.chernoff_rates / em](C26.lean#L11106) · `:= intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => x+(1-x)*Real.log (1-x)) (fun x hx => by have a := (hasDerivAt_id x).const_sub 1 have b := a.log (minus x hx).ne' convert (hasDerivAt_id x).add (a.mul b) using 1 · rfl · simp only [id_eq] field_simp [(minus x hx).ne'] ring) im`
- Checked inside [C26.chernoff_rates / a](C26.lean#L11109) · `:= (hasDerivAt_id x).const_sub 1`
- Checked inside [C26.chernoff_rates / b](C26.lean#L11110) · `:= a.log (minus x hx).ne'`
- Checked inside [C26.chernoff_rates / h](C26.lean#L11117) · `:= intervalIntegral.integral_mono_on he (continuous_id.intervalIntegrable 0 e) im (fun x hx => by have hu : x ∈ Set.uIcc (0:ℝ) e := by simpa [Set.uIcc_of_le he] using hx exact show x ≤ -Real.log (1-x) by linarith [Real.log_le_sub_one_of_pos (minus x hu)])`
- Checked inside [C26.chernoff_rates / hu](C26.lean#L11119) · `: x ∈ Set.uIcc (0:ℝ) e`
- Checked inside [C26.chernoff_rates / h](C26.lean#L11124) · `:= intervalIntegral.integral_mono_on he ((continuous_id.const_mul (2:ℝ)).div_const 3 |>.intervalIntegrable 0 e) ip (fun x hx => by have denom : 0 < 2+x := by linarith [hx.1] have le : 2*x/3 ≤ 2*x/(2+x) := by apply (le_div_iff₀ denom).2 nlinarith [mul_nonneg hx.1 (show 0 ≤ 1-x by linarith [hx.2])] exact le.trans (upper_log_by_derivative x hx.1))`
- Checked inside [C26.chernoff_rates / denom](C26.lean#L11128) · `: 0 < 2+x`
- Checked inside [C26.chernoff_rates / le](C26.lean#L11129) · `: 2*x/3 ≤ 2*x/(2+x)`
- Checked inside [C26.chernoff_rates / twice](C26.lean#L11133) · `: (∫ x : ℝ in 0..e, 2*x) = e^2`

## Theorem 20.26 · Combine the two events.

Given the two spectral-rate bounds with common positive R and nonnegative dimension factor r, the union has measure at most 2r exp(−ε²/(3R)).

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 146 · EPUB c20.xhtml · [C26.combine_chernoff_tails](C26.lean#L11151)

```lean
theorem combine_chernoff_tails {Ω : Type*} [MeasurableSpace Ω] {μ :
  Measure Ω}
    (L U : Set Ω) (r R e : ℝ) (hr : 0 ≤ r) (hR : 0 < R) (he : 0 ≤ e)
      (he1 : e < 1)
    (lower : μ.real L ≤ r * Real.exp (-(e+(1-e)*Real.log (1-e))/R))
    (upper : μ.real U ≤ r * Real.exp (-((1+e)*Real.log (1+e)-e)/R)) :
    μ.real (L ∪ U) ≤ 2*r*Real.exp (-e^2/(3*R))
```

- Checked inside [C26.combine_chernoff_tails / a](C26.lean#L11159) · `: μ.real L ≤ r*Real.exp (-e^2/(3*R))`
- Checked inside [C26.combine_chernoff_tails / b](C26.lean#L11164) · `: μ.real U ≤ r*Real.exp (-e^2/(3*R))`

## Theorem 20.27 · Solve the draw-count inequality.

For positive r, B, δ and ε, a draw count at least 3B log(2r/δ)/ε² makes 2r exp(−sε²/(3B)) at most δ.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 146 · EPUB c20.xhtml · [C26.chernoff_budget](C26.lean#L11181)

```lean
theorem chernoff_budget (r B s e δ : ℝ) (hr : 0 < r) (hB : 0 < B)
    (he : 0 < e) (hd : 0 < δ)
    (hs : 3*B*Real.log (2*r/δ)/e^2 ≤ s) :
    2*r*Real.exp (-(s*e^2)/(3*B)) ≤ δ
```

- Checked inside [C26.chernoff_budget / ep](C26.lean#L11185) · `: 0 < e^2`
- Checked inside [C26.chernoff_budget / den](C26.lean#L11186) · `: 0 < 3*B`
- Checked inside [C26.chernoff_budget / er](C26.lean#L11187) · `: 0 < 2*r/δ`
- Checked inside [C26.chernoff_budget / h](C26.lean#L11188) · `:= (div_le_iff₀ ep).mp hs`
- Checked inside [C26.chernoff_budget / logBound](C26.lean#L11189) · `: Real.log (2*r/δ) ≤ s*e^2/(3*B)`
- Checked inside [C26.chernoff_budget / negBound](C26.lean#L11192) · `: -(s*e^2)/(3*B) ≤ -Real.log (2*r/δ)`

## Theorem 20.28 · A strict logarithmic check.

The natural logarithm of 20,000 is less than 10.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 146 · EPUB c20.xhtml · [C26.log_twenty_thousand_lt_ten](C26.lean#L11209)

```lean
theorem log_twenty_thousand_lt_ten : Real.log (20000:ℝ) < 10
```

- Checked inside [C26.log_twenty_thousand_lt_ten / lowerSeries](C26.lean#L11210) · `:= Real.sum_le_exp_of_nonneg (x:=1) (by positivity) 6`
- Checked inside [C26.log_twenty_thousand_lt_ten / h](C26.lean#L11213) · `: (27/10:ℝ) < Real.exp 1`
- Checked inside [C26.log_twenty_thousand_lt_ten / h10](C26.lean#L11214) · `: (27/10:ℝ)^10 ≤ (Real.exp 1)^10`
- Checked inside [C26.log_twenty_thousand_lt_ten / exp10](C26.lean#L11216) · `: Real.exp 10 = (Real.exp 1)^10`

## Theorem 20.29 · Read quadratic values in the eigenbasis.

If every eigenvalue of a symmetric operator lies between 1−ε and 1+ε, every quadratic reading differs from the vector's squared norm by at most ε times that norm.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 147 · EPUB c20.xhtml · [C26.spectral_band_controls_quadratic](C26.lean#L11231)

```lean
theorem spectral_band_controls_quadratic {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ
      E]
    {n : ℕ} (dim : Module.finrank ℝ E = n)
    (T : E →ₗ[ℝ] E) (sym : T.IsSymmetric)
    (e : ℝ) (band : ∀ i, 1-e ≤ sym.eigenvalues dim i ∧
                         sym.eigenvalues dim i ≤ 1+e) (z : E) :
    |⟪z,T z⟫_ℝ-‖z‖^2| ≤ e*‖z‖^2
```

- Checked inside [C26.spectral_band_controls_quadratic / energy](C26.lean#L11242) · `: (∑ i, (c i)^2) = ‖z‖^2`
- Checked inside [C26.spectral_band_controls_quadratic / h](C26.lean#L11243) · `:= PiLp.norm_sq_eq_of_L2 (fun _ : Fin n => ℝ) (b.repr z)`
- Checked inside [C26.spectral_band_controls_quadratic / quad](C26.lean#L11246) · `: ⟪z,T z⟫_ℝ = ∑ i, eigenvalues i * (c i)^2`
- Checked inside [C26.spectral_band_controls_quadratic / eq](C26.lean#L11250) · `: b.repr (T z) i = eigenvalues i * c i`

## Theorem 20.30 · A Gram matrix is symmetric.

The Euclidean linear map associated with AᵀA is symmetric.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 147 · EPUB c20.xhtml · [C26.gram_symmetric](C26.lean#L11278)

```lean
theorem gram_symmetric {m r : ℕ} (A : Matrix (Fin m) (Fin r) ℝ) :
    (Aᵀ*A).toEuclideanLin.IsSymmetric
```

- Checked inside [C26.gram_symmetric / h](C26.lean#L11281) · `: Aᴴ = Aᵀ`

## Theorem 20.31 · A spectral band embeds the column range.

For a frame W with orthonormal columns and sketch S, the closed spectral band from 1−ε to 1+ε for (SW)ᵀ(SW) implies the same squared-length factors for every vector in the column range of W.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 147 · EPUB c20.xhtml · [C26.gram_band_embeds_range](C26.lean#L11292)

```lean
theorem gram_band_embeds_range {m n r : ℕ} (W : Matrix (Fin n) (Fin r)
  ℝ)
    (orth : ∀ a b, ∑ i, W i a * W i b = if a = b then 1 else 0)
    (S : Matrix (Fin m) (Fin n) ℝ)
    (e : ℝ) (band : ∀ i,
      let eig := (gram_symmetric (S*W)).eigenvalues
        finrank_euclideanSpace_fin i
      1-e ≤ eig ∧ eig ≤ 1+e) :
    ∀ y ∈ Set.range (W.mulVec), (1-e)*(∑ j, (y j)^2) ≤
      ∑ i, ((S.mulVec y) i)^2 ∧
      (∑ i, ((S.mulVec y) i)^2) ≤ (1+e)*(∑ j, (y j)^2)
```

- Checked inside [C26.gram_band_embeds_range / energy](C26.lean#L11307) · `: ‖u‖^2 = ∑ j, ((W.mulVec z) j)^2`
- Checked inside [C26.gram_band_embeds_range / form](C26.lean#L11311) · `: ⟪u,(Aᵀ*A).toEuclideanLin u⟫_ℝ = ∑ i, ((S.mulVec (W.mulVec z)) i)^2`
- Checked inside [C26.gram_band_embeds_range / c](C26.lean#L11319) · `:= spectral_band_controls_quadratic finrank_euclideanSpace_fin (Aᵀ*A).toEuclideanLin (gram_symmetric A) e band u`

## Theorem 20.32 · A spectral band controls operator error.

A symmetric operator with all eigenvalues between 1−ε and 1+ε and ε≥0 differs from the identity by at most ε in operator norm.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 148 · EPUB c20.xhtml · [C26.spectral_band_controls_operator](C26.lean#L11332)

```lean
theorem spectral_band_controls_operator {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ
      E]
    {n : ℕ} (dim : Module.finrank ℝ E = n)
    (T : E →ₗ[ℝ] E) (sym : T.IsSymmetric)
    (e : ℝ) (he : 0 ≤ e) (band : ∀ i, 1-e ≤ sym.eigenvalues dim i ∧
                                     sym.eigenvalues dim i ≤ 1+e) :
    ‖T.toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ ≤ e
```

- Checked inside [C26.spectral_band_controls_operator / energy](C26.lean#L11341) · `(z : E) : ‖z‖^2 = ∑ i, (b.repr z i)^2`
- Checked inside [C26.spectral_band_controls_operator / h](C26.lean#L11342) · `:= PiLp.norm_sq_eq_of_L2 (fun _ : Fin n => ℝ) (b.repr z)`
- Checked inside [C26.spectral_band_controls_operator / eq](C26.lean#L11352) · `: b.repr (T z) i = sym.eigenvalues dim i * b.repr z i`
- Checked inside [C26.spectral_band_controls_operator / h](C26.lean#L11354) · `: |sym.eigenvalues dim i-1| ≤ e`
- Checked inside [C26.spectral_band_controls_operator / hs](C26.lean#L11356) · `: (sym.eigenvalues dim i-1)^2 ≤ e^2`

## Theorem 20.33 · Failure is in one of the two tails.

For a random sampled matrix with the stated strict spectral-tail bounds, operator error greater than ε has measure at most 2r exp(−ε²/(3R)).

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 148 · EPUB c20.xhtml · [C26.gram_operator_risk_from_spectral_tails](C26.lean#L11371)

```lean
theorem gram_operator_risk_from_spectral_tails {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {m r : ℕ} (A : Ω → Matrix (Fin m) (Fin r) ℝ)
    (e R : ℝ) (he : 0 ≤ e) (he1 : e < 1) (hR : 0 < R)
    (lower : μ.real {ω | ∃ i,
      (gram_symmetric (A ω)).eigenvalues finrank_euclideanSpace_fin i <
        1-e} ≤
        (r:ℝ)*Real.exp (-(e+(1-e)*Real.log (1-e))/R))
    (upper : μ.real {ω | ∃ i,
      1+e < (gram_symmetric (A ω)).eigenvalues
        finrank_euclideanSpace_fin i} ≤
        (r:ℝ)*Real.exp (-((1+e)*Real.log (1+e)-e)/R)) :
    μ.real {ω | e < ‖(((A ω)ᵀ*(A
      ω)).toEuclideanLin).toContinuousLinearMap
      - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin r))‖} ≤
      2*(r:ℝ)*Real.exp (-e^2/(3*R))
```

- Checked inside [C26.gram_operator_risk_from_spectral_tails / incl](C26.lean#L11391) · `: {ω | e < ‖(((A ω)ᵀ*(A ω)).toEuclideanLin).toContinuousLinearMap - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin r))‖} ⊆ L ∪ U`
- Checked inside [C26.gram_operator_risk_from_spectral_tails / band](C26.lean#L11397) · `(i) : 1-e ≤ (gram_symmetric (A ω)).eigenvalues finrank_euclideanSpace_fin i ∧ (gram_symmetric (A ω)).eigenvalues finrank_euclideanSpace_fin i ≤ 1+e`

## Theorem 20.34 · A dominated proposal buys a score budget.

If r,β>0 and βℓ/r≤p, then ℓ≤(r/β)p.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 149 · EPUB c20.xhtml · [C26.coverage_implies_budget](C26.lean#L11420)

```lean
theorem coverage_implies_budget (r β l p : ℝ) (hr : 0 < r) (hb : 0 < β)
    (h : β*l/r ≤ p) : l ≤ (r/β)*p
```


## Theorem 20.35 · The coherence budget for uniform reads.

For a nonempty orthonormal-column frame of positive rank, uniform weights satisfy the score budget B=cr, where c=n times the maximum score divided by rank.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 149 · EPUB c20.xhtml · [C26.uniform_law_score_budget](C26.lean#L11435)

```lean
theorem uniform_law_score_budget {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (W : Fin n → Fin r → ℝ)
    (orth : ∀ a b, ∑ i, W i a * W i b = if a = b then 1 else 0) :
    ∃ i : Fin n, (∀ k, C26.rsScore W k ≤ C26.rsScore W i) ∧
      let c := (n:ℝ)*C26.rsScore W i/r
      ∀ k, C26.rsScore W k ≤ (c*r)*(1/(n:ℝ))
```

- Checked inside [C26.uniform_law_score_budget / n0](C26.lean#L11446) · `: (n:ℝ) ≠ 0`
- Checked inside [C26.uniform_law_score_budget / r0](C26.lean#L11447) · `: (r:ℝ) ≠ 0`

## Theorem 20.36 · Evaluate the exponential certificate.

At r=B=100, ε=1/4, and s=48,000, the upper risk bound is at most 1/100.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 149 · EPUB c20.xhtml · [C26.forty_eight_thousand_budget](C26.lean#L11460)

```lean
theorem forty_eight_thousand_budget :
    2*(100:ℝ)*Real.exp (-(48000*(1/4)^2)/(3*100)) ≤ 1/100
```


## Theorem 20.37 · Use a target failure tolerance.

If a random sampled Gram satisfies the two rate bounds with R=B/s and s meets the logarithmic budget, operator error greater than ε has measure at most δ.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 149 · EPUB c20.xhtml · [C26.gram_target_risk_given_matrix_tails](C26.lean#L11473)

```lean
theorem gram_target_risk_given_matrix_tails {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {m r : ℕ} (A : Ω → Matrix (Fin m) (Fin r) ℝ) (hr : 0 < r)
    (e B s δ : ℝ) (he : 0 < e) (he1 : e < 1)
    (hB : 0 < B) (hs : 0 < s) (hd : 0 < δ)
    (budget : 3*B*Real.log (2*(r:ℝ)/δ)/e^2 ≤ s)
    (lower : μ.real {ω | ∃ i,
      (gram_symmetric (A ω)).eigenvalues finrank_euclideanSpace_fin i <
        1-e} ≤
        (r:ℝ)*Real.exp (-(e+(1-e)*Real.log (1-e))/(B/s)))
    (upper : μ.real {ω | ∃ i,
      1+e < (gram_symmetric (A ω)).eigenvalues
        finrank_euclideanSpace_fin i} ≤
        (r:ℝ)*Real.exp (-((1+e)*Real.log (1+e)-e)/(B/s))) :
    μ.real {ω | e < ‖(((A ω)ᵀ*(A
      ω)).toEuclideanLin).toContinuousLinearMap
      - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin r))‖} ≤ δ
```

- Checked inside [C26.gram_target_risk_given_matrix_tails / q](C26.lean#L11490) · `:= gram_operator_risk_from_spectral_tails A e (B/s) he.le he1 (div_pos hB hs) lower upper`
- Checked inside [C26.gram_target_risk_given_matrix_tails / algebra](C26.lean#L11492) · `: -e^2/(3*(B/s)) = -(s*e^2)/(3*B)`

## Theorem 20.38 · Markov at an exponential threshold.

Let μ be a finite measure. If a nonnegative integrable f is at least exp(a) on a set A and its integral is at most r exp(b), then μ(A)≤r exp(b−a).

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 149 · EPUB c20.xhtml · [C26.bounded_trace_moment_event](C26.lean#L11505)

```lean
theorem bounded_trace_moment_event {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {A : Set Ω} (f : Ω → ℝ)
    (nonneg : ∀ ω, 0 ≤ f ω) (fi : Integrable f μ) (a b r : ℝ)
    (major : ∀ ω ∈ A, Real.exp a ≤ f ω)
    (moment : (∫ ω, f ω ∂μ) ≤ r*Real.exp b) :
    μ.real A ≤ r*Real.exp (b-a)
```

- Checked inside [C26.bounded_trace_moment_event / sub](C26.lean#L11511) · `: A ⊆ {ω | Real.exp a ≤ f ω}`
- Checked inside [C26.bounded_trace_moment_event / m](C26.lean#L11512) · `:= mul_meas_ge_le_integral_of_nonneg (ae_of_all μ nonneg) fi (Real.exp a)`

## Theorem 20.39 · Optimize the upper tilt.

Let μ be finite, with R>0 and ε≥0. For each real θ suppose fθ is nonnegative and integrable, and its integral is at most r exp((exp(θR)−1)/R). On a set U suppose fθ≥exp(θ(1+ε)) for θ≥0. Then μ(U)≤r exp(−((1+ε)log(1+ε)−ε)/R).

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 150 · EPUB c20.xhtml · [C26.optimized_trace_upper](C26.lean#L11531)

```lean
theorem optimized_trace_upper {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {U : Set Ω} (f : ℝ → Ω → ℝ)
    (nonneg : ∀ θ ω, 0 ≤ f θ ω) (integ : ∀ θ, Integrable (f θ) μ)
    (r R e : ℝ) (hR : 0 < R) (he : 0 ≤ e)
    (major : ∀ θ ≥ 0, ∀ ω ∈ U, Real.exp (θ*(1+e)) ≤ f θ ω)
    (moment : ∀ θ, (∫ ω, f θ ω ∂μ) ≤ r*Real.exp ((Real.exp (θ*R)-1)/R))
      :
    μ.real U ≤ r*Real.exp (-((1+e)*Real.log (1+e)-e)/R)
```

- Checked inside [C26.optimized_trace_upper / p](C26.lean#L11540) · `: 0 < 1+e`
- Checked inside [C26.optimized_trace_upper / θ0](C26.lean#L11541) · `: 0 ≤ θ`
- Checked inside [C26.optimized_trace_upper / q](C26.lean#L11543) · `:= bounded_trace_moment_event (f θ) (nonneg θ) (integ θ) (θ*(1+e)) ((Real.exp (θ*R)-1)/R) r (major θ θ0) (moment θ)`
- Checked inside [C26.optimized_trace_upper / exp](C26.lean#L11545) · `: Real.exp (θ*R) = 1+e`
- Checked inside [C26.optimized_trace_upper / exponent](C26.lean#L11549) · `: ((1+e-1)/R)-θ*(1+e) = -((1+e)*Real.log (1+e)-e)/R`

## Theorem 20.40 · Optimize the lower tilt.

Keep the hypotheses of Theorem 20.39 on μ, R and the family fθ. Take 0≤ε<1. On a set L suppose fθ≥exp(θ(1−ε)) for every θ≤0. Then μ(L)≤r exp(−(ε+(1−ε)log(1−ε))/R).

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 150 · EPUB c20.xhtml · [C26.optimized_trace_lower](C26.lean#L11564)

```lean
theorem optimized_trace_lower {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {L : Set Ω} (f : ℝ → Ω → ℝ)
    (nonneg : ∀ θ ω, 0 ≤ f θ ω) (integ : ∀ θ, Integrable (f θ) μ)
    (r R e : ℝ) (hR : 0 < R) (he : 0 ≤ e) (he1 : e < 1)
    (major : ∀ θ ≤ 0, ∀ ω ∈ L, Real.exp (θ*(1-e)) ≤ f θ ω)
    (moment : ∀ θ, (∫ ω, f θ ω ∂μ) ≤ r*Real.exp ((Real.exp (θ*R)-1)/R))
      :
    μ.real L ≤ r*Real.exp (-(e+(1-e)*Real.log (1-e))/R)
```

- Checked inside [C26.optimized_trace_lower / p](C26.lean#L11573) · `: 0 < 1-e`
- Checked inside [C26.optimized_trace_lower / θ0](C26.lean#L11574) · `: θ ≤ 0`
- Checked inside [C26.optimized_trace_lower / q](C26.lean#L11577) · `:= bounded_trace_moment_event (f θ) (nonneg θ) (integ θ) (θ*(1-e)) ((Real.exp (θ*R)-1)/R) r (major θ θ0) (moment θ)`
- Checked inside [C26.optimized_trace_lower / exp](C26.lean#L11579) · `: Real.exp (θ*R) = 1-e`
- Checked inside [C26.optimized_trace_lower / exponent](C26.lean#L11583) · `: ((1-e-1)/R)-θ*(1-e) = -(e+(1-e)*Real.log (1-e))/R`

## Theorem 20.41 · The moment of the actual Gram trace.

Under the independent supported sampling law, positive rank and draw count, and the score budget, assume Golden–Thompson for each partial sum and possible row. For R=B/s the integral of the trace of the tilted Gram exponential is at most r exp((exp(θR)−1)/R).

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 151 · EPUB c20.xhtml · [C26.trace_moment_of_weighted_gram](C26.lean#L11602)

```lean
theorem trace_moment_of_weighted_gram {n r s : ℕ} (hr : 0 < r) (hs : 0
  < s)
    (W : Matrix (Fin n) (Fin r) ℝ) (p : Fin n → ℝ)
    (np : ∀ i, 0 ≤ p i) (p1 : ∑ i, p i=1)
    (orth : ∀ a b, ∑ i, W i a * W i b = if a=b then 1 else 0)
    (support : ∀ i, 0 < C26.rsScore W i → 0 < p i)
    (B θ : ℝ) (budget : ∀ i, C26.rsScore W i ≤ B*p i)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (I : Fin s → Ω → Fin n) (ind : iIndepFun I μ)
    (law : ∀ k, HasLaw (I k) (C26.rsCategorical p) μ)
    (gt : ∀ (H : Matrix (Fin r) (Fin r) ℝ), H.IsHermitian → ∀ i,
      (NormedSpace.exp (H + θ • rowContribution s W p i)).trace ≤
        (NormedSpace.exp H * NormedSpace.exp (θ • rowContribution s W p
          i)).trace) :
    let R := B/(s:ℝ)
    (∫ ω, (NormedSpace.exp (θ • C26.meanGram W p I ω)).trace ∂μ) ≤
      (r:ℝ) * Real.exp ((Real.exp (θ*R)-1)/R)
```

- Checked inside [C26.trace_moment_of_weighted_gram / sp](C26.lean#L11622) · `: 0 < (s:ℝ)`
- Checked inside [C26.trace_moment_of_weighted_gram / rb](C26.lean#L11623) · `: (r:ℝ) ≤ B`
- Checked inside [C26.trace_moment_of_weighted_gram / hB](C26.lean#L11625) · `: 0 < B`
- Checked inside [C26.trace_moment_of_weighted_gram / R0](C26.lean#L11626) · `: 0 < R`
- Checked inside [C26.trace_moment_of_weighted_gram / size](C26.lean#L11627) · `: 1 ≤ (s:ℝ)*R`
- Checked inside [C26.trace_moment_of_weighted_gram / hX](C26.lean#L11631) · `(i) : (X i).IsHermitian`
- Checked inside [C26.trace_moment_of_weighted_gram / lo](C26.lean#L11632) · `(i j) : 0 ≤ (hX i).eigenvalues j`
- Checked inside [C26.trace_moment_of_weighted_gram / hi](C26.lean#L11634) · `(i j) : (hX i).eigenvalues j ≤ R`
- Checked inside [C26.trace_moment_of_weighted_gram / iso](C26.lean#L11636) · `: ∑ i, p i • X i = ((s:ℝ)⁻¹) • (1 : Matrix (Fin r) (Fin r) ℝ)`
- Checked inside [C26.trace_moment_of_weighted_gram / mgf](C26.lean#L11639) · `:= weighted_exponential_chord X p θ R ((s:ℝ)⁻¹) R0 np p1 hX lo hi iso`
- Checked inside [C26.trace_moment_of_weighted_gram / coefficient](C26.lean#L11641) · `: 1+(Real.exp (θ*R)-1)/R * (s:ℝ)⁻¹ = α`
- Checked inside [C26.trace_moment_of_weighted_gram / ag](C26.lean#L11647) · `:= trace_growth_scalar_bound θ R s R0 hs size`
- Checked inside [C26.trace_moment_of_weighted_gram / htree](C26.lean#L11649) · `:= trace_read_average_bound p X θ α ag.1.le np hX mgf gt s (0 : Matrix (Fin r) (Fin r) ℝ) isHermitian_zero`
- Checked inside [C26.trace_moment_of_weighted_gram / trace0](C26.lean#L11651) · `: (NormedSpace.exp (0 : Matrix (Fin r) (Fin r) ℝ)).trace = (r:ℝ)`
- Checked inside [C26.trace_moment_of_weighted_gram / agree](C26.lean#L11657) · `(ω : Ω) : C26.meanGram W p I ω = ∑ k, X (I k ω)`
- Checked inside [C26.trace_moment_of_weighted_gram / joint](C26.lean#L11660) · `:= integrate_independent_tuple p np p1 I ind law F`
- Checked inside [C26.trace_moment_of_weighted_gram / recover](C26.lean#L11661) · `:= trace_read_average_eq_sum p X θ s (0 : Matrix (Fin r) (Fin r) ℝ)`

## Theorem 20.42 · Finite real readings are integrable.

Every real function on a finite space with measurable singletons is integrable for a finite measure.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 151 · EPUB c20.xhtml · [C26.finite_integrable_atoms](C26.lean#L11682)

```lean
theorem finite_integrable_atoms {E : Type*} [Fintype E]
  [MeasurableSpace E]
    [MeasurableSingletonClass E] (ν : Measure E) [IsFiniteMeasure ν]
    (f : E → ℝ) : Integrable f ν
```

- Checked inside [C26.finite_integrable_atoms / whole](C26.lean#L11687) · `: ν = ∑ x : E, ν {x} • Measure.dirac x`

## Theorem 20.43 · The sampled Gram is positive.

The actual Gram for the specified nonnegative weights is positive semidefinite on every realized draw tuple.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 152 · EPUB c20.xhtml · [C26.mean_gram_psd](C26.lean#L11702)

```lean
theorem mean_gram_psd {n r s : ℕ} (W : Matrix (Fin n) (Fin r) ℝ)
    (p : Fin n → ℝ) (np : ∀ i, 0 ≤ p i) {Ω : Type*}
    (I : Fin s → Ω → Fin n) (ω : Ω) : (C26.meanGram W p I ω).PosSemidef
```

- Checked inside [C26.mean_gram_psd / sum](C26.lean#L11706) · `:= (sum_rows_is_gram W p (fun k => I k ω)).trans (C26.actual_gram_eq_mean W p np I ω)`

## Theorem 20.44 · Both tails for the actual draw.

Assume the hypotheses of Theorem 20.41 for all real tilts. For 0≤ε<1, the probability that the minimum eigenvalue of the sampled Gram is at most 1−ε is bounded by r exp(−(ε+(1−ε)log(1−ε))/R). The probability that its maximum eigenvalue is at least 1+ε is bounded by r exp(−((1+ε)log(1+ε)−ε)/R).

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 152 · EPUB c20.xhtml · [C26.conditional_weighted_gram_spectral_tails](C26.lean#L11719)

```lean
theorem conditional_weighted_gram_spectral_tails {n r s : ℕ}
    (hr : 0 < r) (hs : 0 < s) (W : Matrix (Fin n) (Fin r) ℝ) (p : Fin n
      → ℝ)
    (np : ∀ i, 0 ≤ p i) (p1 : ∑ i, p i=1)
    (orth : ∀ a b, ∑ i, W i a * W i b = if a=b then 1 else 0)
    (support : ∀ i, 0 < C26.rsScore W i → 0 < p i)
    (B : ℝ) (budget : ∀ i, C26.rsScore W i ≤ B*p i)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (I : Fin s → Ω → Fin n) (ind : iIndepFun I μ)
    (law : ∀ k, HasLaw (I k) (C26.rsCategorical p) μ)
    (gt : ∀ (H : Matrix (Fin r) (Fin r) ℝ), H.IsHermitian → ∀ (θ : ℝ)
      (i : Fin n),
      (NormedSpace.exp (H + θ • rowContribution s W p i)).trace ≤
        (NormedSpace.exp H * NormedSpace.exp (θ • rowContribution s W p
          i)).trace)
    (ε : ℝ) (he : 0 ≤ ε) (he1 : ε < 1) :
    let R := B/(s:ℝ)
    let eigs (ω : Ω) := (mean_gram_psd W p np I
      ω).isHermitian.eigenvalues
    μ.real {ω | ∃ j, eigs ω j ≤ 1-ε} ≤
        (r:ℝ)*Real.exp (-(ε+(1-ε)*Real.log (1-ε))/R) ∧
      μ.real {ω | ∃ j, 1+ε ≤ eigs ω j} ≤
        (r:ℝ)*Real.exp (-((1+ε)*Real.log (1+ε)-ε)/R)
```

- Checked inside [C26.conditional_weighted_gram_spectral_tails / R0](C26.lean#L11750) · `: 0 < R`
- Checked inside [C26.conditional_weighted_gram_spectral_tails / nonneg](C26.lean#L11753) · `(θ ω) : 0 ≤ f θ ω`
- Checked inside [C26.conditional_weighted_gram_spectral_tails / integ](C26.lean#L11755) · `(θ) : Integrable (f θ) μ`
- Checked inside [C26.conditional_weighted_gram_spectral_tails / moment](C26.lean#L11762) · `(θ) : (∫ ω, f θ ω ∂μ) ≤ (r:ℝ)*Real.exp ((Real.exp (θ*R)-1)/R)`

## Theorem 20.45 · Equal symmetric matrices have equal spectra.

When symmetric matrices are equal, their eigenvalue functions agree at each index.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 152 · EPUB c20.xhtml · [C26.matrix_eigenvalues_congr](C26.lean#L11787)

```lean
theorem matrix_eigenvalues_congr {r : ℕ} {A B : Matrix (Fin r) (Fin r)
  ℝ}
    (same : A=B) (ha : A.IsHermitian) (hb : B.IsHermitian) (i : Fin r)
      :
    ha.eigenvalues i = hb.eigenvalues i
```


## Theorem 20.46 · Transfer an eigenvalue to matrix indexing.

Every real eigenvalue in the Euclidean map's indexed list occurs in the Hermitian matrix's indexed list.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 153 · EPUB c20.xhtml · [C26.euclidean_eigenvalues_correspond](C26.lean#L11803)

```lean
theorem euclidean_eigenvalues_correspond {r : ℕ} (A : Matrix (Fin r)
  (Fin r) ℝ)
    (h : A.toEuclideanLin.IsSymmetric) (i : Fin r) :
    ∃ j, (isSymmetric_toEuclideanLin_iff.mp h).eigenvalues j =
      h.eigenvalues finrank_euclideanSpace_fin i
```

- Checked inside [C26.euclidean_eigenvalues_correspond / heig](C26.lean#L11810) · `:= h.hasEigenvalue_eigenvalues finrank_euclideanSpace_fin i`

## Theorem 20.47 · Operator risk with the matrix comparison supplied.

Under the independent supported sampling model and Golden–Thompson comparison, the operator error above ε has probability at most 2r exp(−sε²/(3B)).

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 153 · EPUB c20.xhtml · [C26.conditional_weighted_gram_operator_risk](C26.lean#L11825)

```lean
theorem conditional_weighted_gram_operator_risk {n r s : ℕ}
    (hr : 0 < r) (hs : 0 < s) (W : Matrix (Fin n) (Fin r) ℝ) (p : Fin n
      → ℝ)
    (np : ∀ i, 0 ≤ p i) (p1 : ∑ i, p i=1)
    (orth : ∀ a b, ∑ i, W i a * W i b = if a=b then 1 else 0)
    (support : ∀ i, 0 < C26.rsScore W i → 0 < p i)
    (B : ℝ) (budget : ∀ i, C26.rsScore W i ≤ B*p i)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (I : Fin s → Ω → Fin n) (ind : iIndepFun I μ)
    (law : ∀ k, HasLaw (I k) (C26.rsCategorical p) μ)
    (gt : ∀ (H : Matrix (Fin r) (Fin r) ℝ), H.IsHermitian → ∀ (θ : ℝ)
      (i : Fin n),
      (NormedSpace.exp (H + θ • rowContribution s W p i)).trace ≤
        (NormedSpace.exp H * NormedSpace.exp (θ • rowContribution s W p
          i)).trace)
    (ε : ℝ) (he : 0 ≤ ε) (he1 : ε < 1) :
    let A (ω : Ω) := C26.samplingMatrix p (fun k => I k ω) * W
    μ.real {ω | ε < ‖((A ω)ᵀ*(A
      ω)).toEuclideanLin.toContinuousLinearMap -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin r))‖} ≤
      2*(r:ℝ)*Real.exp (-(s:ℝ)*ε^2/(3*B))
```

- Checked inside [C26.conditional_weighted_gram_operator_risk / sp](C26.lean#L11849) · `: 0 < (s:ℝ)`
- Checked inside [C26.conditional_weighted_gram_operator_risk / B0](C26.lean#L11850) · `: 0 < B`
- Checked inside [C26.conditional_weighted_gram_operator_risk / R0](C26.lean#L11852) · `: 0 < R`
- Checked inside [C26.conditional_weighted_gram_operator_risk / eqeigs](C26.lean#L11853) · `(ω) (i : Fin r) : ∃ j, (mean_gram_psd W p np I ω).isHermitian.eigenvalues j = (gram_symmetric (A ω)).eigenvalues finrank_euclideanSpace_fin i`
- Checked inside [C26.conditional_weighted_gram_operator_risk / L](C26.lean#L11866) · `: μ.real {ω | ∃ j, (gram_symmetric (A ω)).eigenvalues finrank_euclideanSpace_fin j < 1-ε} ≤ (r:ℝ)*Real.exp (-(ε+(1-ε)*Real.log (1-ε))/R)`
- Checked inside [C26.conditional_weighted_gram_operator_risk / U](C26.lean#L11875) · `: μ.real {ω | ∃ j, 1+ε < (gram_symmetric (A ω)).eigenvalues finrank_euclideanSpace_fin j} ≤ (r:ℝ)*Real.exp (-((1+ε)*Real.log (1+ε)-ε)/R)`
- Checked inside [C26.conditional_weighted_gram_operator_risk / risk](C26.lean#L11884) · `:= gram_operator_risk_from_spectral_tails (μ:=μ) A ε R he he1 R0 L U`
- Checked inside [C26.conditional_weighted_gram_operator_risk / ex](C26.lean#L11886) · `: -ε^2/(3*R) = -(s:ℝ)*ε^2/(3*B)`

## Theorem 20.48 · The sampling certificate with the comparison supplied.

For rank 100 and 48,000 independent leverage draws, the probability of Gram operator error above 1/4 is at most 1/100 under the same matrix comparison.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 154 · EPUB c20.xhtml · [C26.conditional_leverage_risk_48000](C26.lean#L11900)

```lean
theorem conditional_leverage_risk_48000 {n r s : ℕ} (rank : (r:ℝ)=100)
  (rows : (s:ℝ)=48000)
    (W : Matrix (Fin n) (Fin r) ℝ)
    (orth : ∀ a b, ∑ i, W i a * W i b = if a=b then 1 else 0)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (I : Fin s → Ω → Fin n) (ind : iIndepFun I μ)
    (law : ∀ k, HasLaw (I k) (C26.rsCategorical (fun i => C26.rsScore W
      i/(r:ℝ))) μ)
    (gt : ∀ (H : Matrix (Fin r) (Fin r) ℝ), H.IsHermitian →
      ∀ (θ : ℝ) (i : Fin n),
      (NormedSpace.exp (H + θ • rowContribution s W (fun i =>
        C26.rsScore W i/(r:ℝ)) i)).trace ≤
        (NormedSpace.exp H * NormedSpace.exp
          (θ • rowContribution s W (fun i => C26.rsScore W i/(r:ℝ))
            i)).trace) :
    let p := fun i => C26.rsScore W i/(r:ℝ)
    let A (ω : Ω) := C26.samplingMatrix p (fun k => I k ω) * W
    μ.real {ω | (1:ℝ)/4 < ‖((A ω)ᵀ*(A
      ω)).toEuclideanLin.toContinuousLinearMap -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin r))‖} ≤ 1/100
```

- Checked inside [C26.conditional_leverage_risk_48000 / rp](C26.lean#L11922) · `: 0 < (r:ℝ)`
- Checked inside [C26.conditional_leverage_risk_48000 / hr](C26.lean#L11923) · `: 0 < r`
- Checked inside [C26.conditional_leverage_risk_48000 / opt](C26.lean#L11924) · `:= C26.rsLeverageOptimal hr W orth`
- Checked inside [C26.conditional_leverage_risk_48000 / np](C26.lean#L11925) · `: ∀ i, 0 ≤ p i`
- Checked inside [C26.conditional_leverage_risk_48000 / p1](C26.lean#L11926) · `: ∑ i, p i=1`
- Checked inside [C26.conditional_leverage_risk_48000 / covered](C26.lean#L11927) · `(i) (hi : 0 < C26.rsScore W i) : 0 < p i`
- Checked inside [C26.conditional_leverage_risk_48000 / bound](C26.lean#L11929) · `(i) : C26.rsScore W i ≤ (r:ℝ)*p i`
- Checked inside [C26.conditional_leverage_risk_48000 / hs](C26.lean#L11931) · `: 0 < s`
- Checked inside [C26.conditional_leverage_risk_48000 / q](C26.lean#L11935) · `:= conditional_weighted_gram_operator_risk hr hs W p np p1 orth covered (r:ℝ) bound I ind law gt (1/4) (by norm_num) (by norm_num)`

## Theorem 20.49 · Golden–Thompson over the reals.

For real symmetric A and B, tr exp(A+B)≤tr(exp(A)exp(B)).

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 154 · EPUB c20.xhtml · [C26.real_golden_thompson](C26.lean#L11955)

```lean
theorem real_golden_thompson {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (NormedSpace.exp (A+B)).trace ≤ (NormedSpace.exp A *
      NormedSpace.exp B).trace
```

- Checked inside [C26.real_golden_thompson / hc](C26.lean#L11960) · `: Continuous f`
- Checked inside [C26.real_golden_thompson / herm](C26.lean#L11962) · `(M : Matrix n n ℝ) (hM : M.IsHermitian) : (f M).IsHermitian`
- Checked inside [C26.real_golden_thompson / eq](C26.lean#L11966) · `: star (M j i) = M i j`
- Checked inside [C26.real_golden_thompson / h](C26.lean#L11968) · `:= golden_thompson (herm A hA) (herm B hB)`
- Checked inside [C26.real_golden_thompson / exp_map](C26.lean#L11970) · `(M : Matrix n n ℝ) : f (NormedSpace.exp M) = NormedSpace.exp (f M)`
- Checked inside [C26.real_golden_thompson / trace_cast](C26.lean#L11976) · `(M : Matrix n n ℝ) : (f M).trace = (M.trace : ℂ)`

## Theorem 20.50 · The weighted Gram concentration theorem.

Let W have r>0 orthonormal columns and sample s>0 rows independently with common probabilities pᵢ. Assume pᵢ>0 at each positive row score ℓᵢ and ℓᵢ≤Bpᵢ at every index. For 0≤ε<1, the probability that the Euclidean operator norm of (SW)ᵀ(SW)−I exceeds ε is at most 2r exp(−sε²/(3B)).

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 155 · EPUB c20.xhtml · [C26.weighted_gram_operator_risk](C26.lean#L11989)

```lean
theorem weighted_gram_operator_risk {n r s : ℕ}
    (hr : 0 < r) (hs : 0 < s) (W : Matrix (Fin n) (Fin r) ℝ) (p : Fin n
      → ℝ)
    (np : ∀ i, 0 ≤ p i) (p1 : ∑ i, p i=1)
    (orth : ∀ a b, ∑ i, W i a * W i b = if a=b then 1 else 0)
    (support : ∀ i, 0 < C26.rsScore W i → 0 < p i)
    (B : ℝ) (budget : ∀ i, C26.rsScore W i ≤ B*p i)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (I : Fin s → Ω → Fin n) (ind : iIndepFun I μ)
    (law : ∀ k, HasLaw (I k) (C26.rsCategorical p) μ)
    (ε : ℝ) (he : 0 ≤ ε) (he1 : ε < 1) :
    let A (ω : Ω) := C26.samplingMatrix p (fun k => I k ω) * W
    μ.real {ω | ε < ‖((A ω)ᵀ*(A
      ω)).toEuclideanLin.toContinuousLinearMap -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin r))‖} ≤
      2*(r:ℝ)*Real.exp (-(s:ℝ)*ε^2/(3*B)) :=
  conditional_weighted_gram_operator_risk hr hs W p np p1 orth support
    B budget I ind law
    (fun _ hH θ i => real_golden_thompson hH
      ((row_psd s W p i).isHermitian.smul (show IsSelfAdjoint θ from
        rfl))) ε he he1
```


## Theorem 20.51 · The actual 48,000-draw guarantee.

For independent leverage sampling at rank 100, 48,000 rows suffice to make the probability of Gram operator error exceeding 1/4 at most 1/100.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 155 · EPUB c20.xhtml · [C26.leverage_risk_48000](C26.lean#L12019)

```lean
theorem leverage_risk_48000 {n r s : ℕ} (rank : (r:ℝ)=100) (rows :
  (s:ℝ)=48000)
    (W : Matrix (Fin n) (Fin r) ℝ)
    (orth : ∀ a b, ∑ i, W i a * W i b = if a=b then 1 else 0)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (I : Fin s → Ω → Fin n) (ind : iIndepFun I μ)
    (law : ∀ k, HasLaw (I k) (C26.rsCategorical (fun i => C26.rsScore W
      i/(r:ℝ))) μ) :
    let p := fun i => C26.rsScore W i/(r:ℝ)
    let A (ω : Ω) := C26.samplingMatrix p (fun k => I k ω) * W
    μ.real {ω | (1:ℝ)/4 < ‖((A ω)ᵀ*(A
      ω)).toEuclideanLin.toContinuousLinearMap -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin r))‖} ≤ 1/100
          :=
  conditional_leverage_risk_48000 rank rows W orth I ind law
    (fun _ hH θ i => real_golden_thompson hH
      ((row_psd s W (fun j => C26.rsScore W j/(r:ℝ))
        i).isHermitian.smul
        (show IsSelfAdjoint θ from rfl)))
```


## Theorem 20.52 · Operator error controls every represented vector.

If (SW)ᵀ(SW) differs from the identity by at most ε in Euclidean operator norm, the sketch preserves squared lengths on the column range of W within the factors 1−ε and 1+ε.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 155 · EPUB c20.xhtml · [C26.gram_operator_band_embeds_range](C26.lean#L12047)

```lean
theorem gram_operator_band_embeds_range {m n r : ℕ} (W : Matrix (Fin n)
  (Fin r) ℝ)
    (orth : ∀ a b, ∑ i, W i a * W i b = if a=b then 1 else 0)
    (S : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ)
    (h : ‖(((S*W)ᵀ*(S*W)).toEuclideanLin).toContinuousLinearMap -
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin r))‖ ≤ ε) :
    ∀ y ∈ Set.range W.mulVec, (1-ε)*(∑ j, (y j)^2) ≤
      ∑ i, ((S.mulVec y) i)^2 ∧
      (∑ i, ((S.mulVec y) i)^2) ≤ (1+ε)*(∑ j, (y j)^2)
```

- Checked inside [C26.gram_operator_band_embeds_range / energy](C26.lean#L12062) · `: ‖u‖^2 = ∑ j, (W.mulVec z j)^2`
- Checked inside [C26.gram_operator_band_embeds_range / form](C26.lean#L12066) · `: ⟪u,(Aᵀ*A).toEuclideanLin u⟫_ℝ = ∑ i, ((S.mulVec (W.mulVec z)) i)^2`
- Checked inside [C26.gram_operator_band_embeds_range / dh](C26.lean#L12074) · `: ‖d u‖ ≤ ε*‖u‖`
- Checked inside [C26.gram_operator_band_embeds_range / dform](C26.lean#L12077) · `: ⟪u,d u⟫_ℝ = (∑ i, (S.mulVec (W.mulVec z) i)^2) - ∑ j, (W.mulVec z j)^2`
- Checked inside [C26.gram_operator_band_embeds_range / bound](C26.lean#L12081) · `: |⟪u,d u⟫_ℝ| ≤ ε*‖u‖^2`

## Theorem 20.53 · The probability of any range violation.

Under the hypotheses of Theorem 20.50, the probability that there exists a vector y in the column range of W with ‖Sy‖² strictly below (1−ε)‖y‖² or strictly above (1+ε)‖y‖² is at most 2r exp(−sε²/(3B)).

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 156 · EPUB c20.xhtml · [C26.weighted_embedding_failure](C26.lean#L12097)

```lean
theorem weighted_embedding_failure {n r s : ℕ}
    (hr : 0 < r) (hs : 0 < s) (W : Matrix (Fin n) (Fin r) ℝ) (p : Fin n
      → ℝ)
    (np : ∀ i, 0 ≤ p i) (p1 : ∑ i, p i=1)
    (orth : ∀ a b, ∑ i, W i a * W i b = if a=b then 1 else 0)
    (support : ∀ i, 0 < C26.rsScore W i → 0 < p i)
    (B : ℝ) (budget : ∀ i, C26.rsScore W i ≤ B*p i)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (I : Fin s → Ω → Fin n) (ind : iIndepFun I μ)
    (law : ∀ k, HasLaw (I k) (C26.rsCategorical p) μ)
    (ε : ℝ) (he : 0 ≤ ε) (he1 : ε < 1) :
    let S (ω : Ω) := C26.samplingMatrix p (fun k => I k ω)
    μ.real {ω | ¬ ∀ y ∈ Set.range W.mulVec,
      (1-ε)*(∑ j, (y j)^2) ≤ ∑ i, ((S ω).mulVec y i)^2 ∧
        (∑ i, ((S ω).mulVec y i)^2) ≤ (1+ε)*(∑ j, (y j)^2)} ≤
      2*(r:ℝ)*Real.exp (-(s:ℝ)*ε^2/(3*B))
```


## Proposition 20.54 · A cleared coverage comparison.

For natural grid numerators a,d,r,l,p with a·l≤d·(r·p), the inequality l·a≤d·r·p holds.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 156 · EPUB c20.xhtml · [C26.rsDominance](C26.lean#L12134)

```lean
theorem rsDominance (a d r l p : Nat)
    (h : a*l ≤ d*(r*p)) : l*a ≤ d*r*p
```


## Exercise 20.55 · Reproduce the numerical comparison. ★★

Check the exact arithmetic behind the logarithm test, the 48,000-row certificate and its ratio to 15,840,000.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 156 · EPUB c20.xhtml · [C26.rsChernoffCount](C26.lean#L12149)

```lean
theorem rsChernoffCount :
    20000*10^10 < 27^10 ∧
    3*100*10*16 = 48000 ∧ 48000*330 = 15840000
```


## Theorem 20.56 · The selected weighted row is measurable.

Let each pilot weight pᵢ(x) be measurable and each label Iₖ(x,y) be jointly measurable. For a fixed frame W, the resulting scaled row of the second-stage sample is a measurable Euclidean vector.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 157 · EPUB c20.xhtml · [C26.weightedRead_measurable](C26.lean#L12172)

```lean
theorem weightedRead_measurable {n r s : ℕ} (W : Matrix (Fin n) (Fin r)
  ℝ)
    (p : X → Fin n → ℝ) (pm : ∀ i, Measurable (fun x => p x i))
    (I : Fin s → X × Y → Fin n) (im : ∀ k, Measurable (I k)) (k : Fin
      s) :
    Measurable (fun z : X × Y =>
      WithLp.toLp 2 (C26.rsWeightedRow s W (p z.1) (I k z)))
```

- Checked inside [C26.weightedRead_measurable / rewrite](C26.lean#L12183) · `: (fun z : X × Y => C26.rsWeightedRow s W (p z.1) (I k z) j) = (fun z => ∑ i : Fin n, if I k z = i then C26.rsWeightedRow s W (p z.1) i j else 0)`

## Theorem 20.57 · The two readings of strict range failure.

For an orthonormal frame and a fixed tuple of weighted reads, a coefficient vector with absolute squared-energy error greater than ε times its squared norm exists exactly when some vector in the column range violates the closed band with multipliers 1−ε and 1+ε.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 157 · EPUB c20.xhtml · [C26.weightedRangeFailure_iff](C26.lean#L12206)

```lean
theorem weightedRangeFailure_iff {n r s : ℕ} (W : Matrix (Fin n) (Fin
  r) ℝ)
    (orth : ∀ a b, ∑ i, W i a * W i b = if a=b then 1 else 0)
    (p : Fin n → ℝ) (I : Fin s → Fin n) (ε : ℝ) :
    let S := C26.samplingMatrix p I
    (∃ u : EuclideanSpace ℝ (Fin r), ε * ‖u‖^2 <
      |(∑ k, ⟪u, WithLp.toLp 2 (C26.rsWeightedRow s W p (I k))⟫_ℝ^2) -
        ‖u‖^2|) ↔
      ¬ ∀ y ∈ Set.range W.mulVec,
        (1-ε)*(∑ j, (y j)^2) ≤ ∑ i, ((S.mulVec y) i)^2 ∧
        (∑ i, ((S.mulVec y) i)^2) ≤ (1+ε)*(∑ j, (y j)^2)
```

- Checked inside [C26.weightedRangeFailure_iff / energy](C26.lean#L12218) · `(z : Fin r → ℝ) : ‖WithLp.toLp 2 z‖^2 = ∑ j, (W.mulVec z j)^2`
- Checked inside [C26.weightedRangeFailure_iff / sampled](C26.lean#L12223) · `(u : EuclideanSpace ℝ (Fin r)) : (∑ k, ⟪u, WithLp.toLp 2 (C26.rsWeightedRow s W p (I k))⟫_ℝ^2) = ∑ i, ((C26.samplingMatrix p I).mulVec (W.mulVec u.ofLp) i)^2`
- Checked inside [C26.weightedRangeFailure_iff / eq](C26.lean#L12242) · `:= h (W.mulVec u.ofLp) ⟨u.ofLp,rfl⟩`
- Checked inside [C26.weightedRangeFailure_iff / hz](C26.lean#L12250) · `:= le_of_not_gt (fun bad => nh ⟨WithLp.toLp 2 z,bad⟩)`

## Theorem 20.58 · The joint range failure event is measurable.

Under the measurability hypotheses of Theorem 20.56 and orthonormality of W, the joint event of strict range failure is measurable on the product of the pilot and fresh randomness spaces.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 158 · EPUB c20.xhtml · [C26.weightedRangeFailure_measurable](C26.lean#L12262)

```lean
theorem weightedRangeFailure_measurable {n r s : ℕ} (W : Matrix (Fin n)
  (Fin r) ℝ)
    (orth : ∀ a b, ∑ i, W i a * W i b = if a=b then 1 else 0)
    (p : X → Fin n → ℝ) (pm : ∀ i, Measurable (fun x => p x i))
    (I : Fin s → X × Y → Fin n) (im : ∀ k, Measurable (I k)) (ε : ℝ) :
    let S (z : X × Y) := C26.samplingMatrix (p z.1) (fun k => I k z)
    MeasurableSet {z | ¬ ∀ y ∈ Set.range W.mulVec,
        (1-ε)*(∑ j, (y j)^2) ≤ ∑ i, ((S z).mulVec y i)^2 ∧
        (∑ i, ((S z).mulVec y i)^2) ≤ (1+ε)*(∑ j, (y j)^2)}
```

- Checked inside [C26.weightedRangeFailure_measurable / isOpen](C26.lean#L12277) · `(u) : IsOpen (cut u)`
- Checked inside [C26.weightedRangeFailure_measurable / openUnion](C26.lean#L12281) · `: IsOpen (⋃ u, cut u)`
- Checked inside [C26.weightedRangeFailure_measurable / measured](C26.lean#L12282) · `: Measurable row`

## Theorem 20.59 · Use the selected proposal on a fresh pass.

Let 0<δ≤1 and 0<ε<1, take positive rank r and s>0, and suppose all pilot proposals are supported on the positive row scores. On each fixed pilot history let the fresh draws be independent with the selected common law. Require the proposal weights and the draw labels to be measurable as in Theorem 20.56. If the pilot probability of violating any inequality ℓᵢ≤2rpᵢ is at most δ/3 and s≥6r log(3r/δ)/ε², the probability of strict range failure on the product space is at most δ.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 158 · EPUB c20.xhtml · [C26.weightedTwoPassBudget](C26.lean#L12299)

```lean
theorem weightedTwoPassBudget {n r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ]
      [IsProbabilityMeasure ν]
    (W : Matrix (Fin n) (Fin r) ℝ)
    (orth : ∀ a b, ∑ i, W i a * W i b = if a=b then 1 else 0)
    (p : X → Fin n → ℝ) (pm : ∀ i, Measurable (fun x => p x i))
    (np : ∀ x i, 0 ≤ p x i) (p1 : ∀ x, ∑ i, p x i=1)
    (support : ∀ x i, 0 < C26.rsScore W i → 0 < p x i)
    (I : Fin s → X × Y → Fin n) (im : ∀ k, Measurable (I k))
    (ind : ∀ x, iIndepFun (fun k y => I k (x,y)) ν)
    (law : ∀ x k, HasLaw (fun y => I k (x,y)) (C26.rsCategorical (p x))
      ν)
    (ε δ : ℝ) (he : 0 < ε) (he1 : ε < 1) (hd : 0 < δ) (hd1 : δ ≤ 1)
    (first : μ.real {x | ∃ i, 2*(r:ℝ)*p x i < C26.rsScore W i} ≤ δ/3)
    (budget : 3*(2*(r:ℝ))*Real.log (2*(r:ℝ)/(2*δ/3))/ε^2 ≤ (s:ℝ)) :
    let S (z : X × Y) := C26.samplingMatrix (p z.1) (fun k => I k z)
    (μ.prod ν).real {z | ¬ ∀ y ∈ Set.range W.mulVec,
        (1-ε)*(∑ j, (y j)^2) ≤ ∑ i, ((S z).mulVec y i)^2 ∧
        (∑ i, ((S z).mulVec y i)^2) ≤ (1+ε)*(∑ j, (y j)^2)} ≤ δ
```

- Checked inside [C26.weightedTwoPassBudget / gm](C26.lean#L12323) · `: MeasurableSet G`
- Checked inside [C26.weightedTwoPassBudget / em](C26.lean#L12327) · `: MeasurableSet E`
- Checked inside [C26.weightedTwoPassBudget / fg](C26.lean#L12329) · `: μ.real Gᶜ ≤ δ/3`
- Checked inside [C26.weightedTwoPassBudget / pr](C26.lean#L12335) · `: 0 < (r:ℝ)`
- Checked inside [C26.weightedTwoPassBudget / target](C26.lean#L12336) · `:= C26.chernoff_budget r (2*(r:ℝ)) s ε (2*δ/3) pr (by positivity) he (by positivity) budget`
- Checked inside [C26.weightedTwoPassBudget / sectionBound](C26.lean#L12338) · `(x) (hx : x ∈ G) : ν.real (Prod.mk x ⁻¹' E) ≤ 2*δ/3`
- Checked inside [C26.weightedTwoPassBudget / all](C26.lean#L12344) · `:= C26.cfSampleCombinedBudget μ ν E em G gm (δ/3) (2*δ/3) (by positivity) (by linarith) fg sectionBound`

## Exercise 20.60 · Allocate risk after a random first pass. ★★★

A first pass selects a proposal of budget at most 2r except with probability δ/3. What conditional failure allowance on that good event suffices for total failure at most δ?

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 159 · EPUB c20.xhtml · [C26.rsAllocate](C26.lean#L12358)

```lean
theorem rsAllocate (bad good d : Nat)
    (h : 3*bad ≤ d) (k : 3*good ≤ 2*d) : bad+good ≤ d
```


## Counterexample 20.61 · A bad direction for each draw.

Map the plane to the line by (x,y) ↦ x+σy with a fair sign σ. Both coordinate vectors retain their lengths on every draw. For every fixed input the expected squared output is exactly its squared length. Nevertheless, for either sign some nonzero input is erased and another has its squared length doubled.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 159 · EPUB c20.xhtml · [C26.cfFairBadDirection](C26.lean#L12379)

```lean
theorem cfFairBadDirection (x y σ : ℝ) (sign : σ^2 = 1) :
    let E := fun a b : ℝ => (a+σ*b)^2
    E 1 0 = 1 ∧ E 0 1 = 1 ∧
    ((x+y)^2+(x-y)^2)/2 = x^2+y^2 ∧
    (-σ)^2+1^2 = 2 ∧ σ^2+1^2 = 2 ∧
    E (-σ) 1 = 0 ∧ E σ 1 = 4
```


## Theorem 20.62 · The untested entry.

Suppose a real two-column Gram matrix has diagonal entries one and mixed entry c. Its squared-length band with tolerance ε ≥ 0 holds on the whole plane exactly when |c| ≤ ε.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 159 · EPUB c20.xhtml · [C26.cfPlaneMixed](C26.lean#L12397)

```lean
theorem cfPlaneMixed (c ε : ℝ) (he : 0 ≤ ε) :
    (∀ x y : ℝ, |(x^2+2*c*x*y+y^2)-(x^2+y^2)| ≤ ε*(x^2+y^2))
      ↔ |c| ≤ ε
```

- Checked inside [C26.cfPlaneMixed / eq](C26.lean#L12402) · `: (1:ℝ)^2 + 2*c*1*1+1^2-(1^2+1^2) = 2*c`
- Checked inside [C26.cfPlaneMixed / a](C26.lean#L12403) · `:= h 1 1`
- Checked inside [C26.cfPlaneMixed / test](C26.lean#L12409) · `: 2 * abs x * abs y ≤ x^2+y^2`

## Exercise 21.1 · Coverage without accuracy. ★★

For four blocks and twelve samples with tolerance one quarter determine every acceptable individual integer count. Give a list covering all blocks but failing the embedding.

Checked inline · 21. The price of seeing every direction · PDF code p. 160 · EPUB c21.xhtml · [C26.rsBands](C26.lean#L12440)

```lean
theorem rsBands (k : Nat) :
    (rsBand 4 12 k ↔ k = 3) ∧ 1+3+4+4 = 12 ∧
    ¬ rsBand 4 12 1 ∧ ¬ rsBand 4 12 4
```


## Lemma 21.2 · Pairwise misses.

The one-draw comparison after clearing denominators is r(r−2) ≤ (r−1)². It remains valid after taking the same natural power of both sides.

Checked inline · 21. The price of seeing every direction · PDF code p. 160 · EPUB c21.xhtml · [C26.rsMissPair](C26.lean#L12460)

```lean
theorem rsMissPair (r s : Nat) (h : 2 ≤ r) :
    (r*(r-2))^s ≤ ((r-1)*(r-1))^s
```


## Proposition 21.3 · Inverting a rational risk.

Suppose the expected missing count is represented by a/b and the permitted risk is 1/d. The lower bound a/(a+b) fits that risk precisely when (d−1)a ≤ b for positive denominators.

Checked inline · 21. The price of seeing every direction · PDF code p. 161 · EPUB c21.xhtml · [C26.rsMissBudget](C26.lean#L12481)

```lean
theorem rsMissBudget (a b d : Nat) (h : 0 < d) :
    d*a ≤ a+b ↔ (d-1)*a ≤ b
```

- Checked inside [C26.rsMissBudget / e](C26.lean#L12484) · `:= Nat.mul_le_mul_right a h`

## Exercise 21.4 · Six independent labels. ★★

At s=r=6 compute the exact probability of full rank and compare with one fiftieth. Would drawing the six distinct indices of a six-row identity without replacement give the same answer?

Checked inline · 21. The price of seeing every direction · PDF code p. 161 · EPUB c21.xhtml · [C26.rsSixLabels](C26.lean#L12502)

```lean
theorem rsSixLabels :
    1*2*3*4*5*6 = 720 ∧ 50*720 < 6^6
```


## Theorem 21.5 · The probability of a finite block.

Let every draw have the uniform law on a finite alphabet and let the draws be mutually independent. For a finite set of draw indices T and a set of labels A, the probability that all those draws land in A is (card(A)/r) raised to card(T).

Checked inline · 21. The price of seeing every direction · PDF code p. 162 · EPUB c21.xhtml · [C26.uniformFiniteBlock](C26.lean#L12538)

```lean
theorem uniformFiniteBlock {α ι Ω : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace
      Ω]
    {μ : Measure Ω} (I : ι → Ω → α) (ind : iIndepFun I μ)
    (law : ∀ j, HasLaw (I j) (uniformOn Set.univ) μ)
    (T : Finset ι) (A : Finset α) :
    μ {ω | ∀ j ∈ T, I j ω ∈ A} =
      ((A.card : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞)) ^ T.card
```

- Checked inside [C26.uniformFiniteBlock / marginal](C26.lean#L12548) · `(j : ι) : μ (E j) = (A.card : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞)`
- Checked inside [C26.uniformFiniteBlock / intersection](C26.lean#L12556) · `:= ind.meas_biInter (S := T) (s := E) (fun j _ => ⟨(A : Set α), A.measurableSet, rfl⟩)`
- Checked inside [C26.uniformFiniteBlock / sets](C26.lean#L12558) · `: {ω | ∀ j ∈ T, I j ω ∈ A} = ⋂ j ∈ T, E j`

## Theorem 21.6 · Read the block probability as a real number.

In the same model the real-valued probability of the block event is (card(A)/r) raised to card(T).

Checked inline · 21. The price of seeing every direction · PDF code p. 162 · EPUB c21.xhtml · [C26.uniformFiniteBlockReal](C26.lean#L12572)

```lean
theorem uniformFiniteBlockReal {α ι Ω : Type*} [Fintype α] [DecidableEq
  α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace
      Ω]
    {μ : Measure Ω} (I : ι → Ω → α) (ind : iIndepFun I μ)
    (law : ∀ j, HasLaw (I j) (uniformOn Set.univ) μ)
    (T : Finset ι) (A : Finset α) :
    μ.real {ω | ∀ j ∈ T, I j ω ∈ A} =
      ((A.card : ℝ) / (Fintype.card α : ℝ)) ^ T.card
```


## Theorem 21.7 · A fresh block after a history.

Let P and T be disjoint finite sets of indices. The probability of a specified measurable history on P and of all the T draws landing in A is the probability of the history times (card(A)/r) raised to card(T).

Checked inline · 21. The price of seeing every direction · PDF code p. 162 · EPUB c21.xhtml · [C26.uniformBlockAfterHistory](C26.lean#L12593)

```lean
theorem uniformBlockAfterHistory {α ι Ω : Type*} [Fintype α]
  [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace
      Ω]
    {μ : Measure Ω} (I : ι → Ω → α) (ind : iIndepFun I μ) (im : ∀ j,
      Measurable (I j))
    (law : ∀ j, HasLaw (I j) (uniformOn Set.univ) μ)
    (P T : Finset ι) (disjoint : Disjoint P T) (A : Finset α)
    (H : Set (↥P → α)) (hm : MeasurableSet H) :
    μ ((fun ω (j : P) => I j ω) ⁻¹' H ∩ {ω | ∀ j ∈ T, I j ω ∈ A}) =
      μ ((fun ω (j : P) => I j ω) ⁻¹' H) *
        ((A.card : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞)) ^ T.card
```

- Checked inside [C26.uniformBlockAfterHistory / km](C26.lean#L12606) · `: MeasurableSet K`
- Checked inside [C26.uniformBlockAfterHistory / pullback](C26.lean#L12610) · `: (fun ω (j : T) => I j ω) ⁻¹' K = {ω | ∀ j ∈ T, I j ω ∈ A}`

## Theorem 21.8 · The next k draws.

For a prefix of length n, the probability of a measurable history and of remaining in A for the next k draws is the mass of the history times (card(A)/r) raised to k.

Checked inline · 21. The price of seeing every direction · PDF code p. 163 · EPUB c21.xhtml · [C26.uniformWindowAfterPrefix](C26.lean#L12627)

```lean
theorem uniformWindowAfterPrefix {α Ω : Type*} [Fintype α] [DecidableEq
  α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace
      Ω]
    {μ : Measure Ω} (I : ℕ → Ω → α) (ind : iIndepFun I μ) (im : ∀ j,
      Measurable (I j))
    (law : ∀ j, HasLaw (I j) (uniformOn Set.univ) μ)
    (n k : ℕ) (A : Finset α) (H : Set (↥(Finset.range n) → α)) (hm :
      MeasurableSet H) :
    μ ((fun ω (j : Finset.range n) => I j ω) ⁻¹' H ∩
      {ω | ∀ j ∈ Finset.Ico n (n+k), I j ω ∈ A}) =
      μ ((fun ω (j : Finset.range n) => I j ω) ⁻¹' H) *
        ((A.card : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞)) ^ k
```

- Checked inside [C26.uniformWindowAfterPrefix / apart](C26.lean#L12640) · `: Disjoint (Finset.range n) (Finset.Ico n (n+k))`
- Checked inside [C26.uniformWindowAfterPrefix / a](C26.lean#L12642) · `:= Finset.mem_range.mp h₁`
- Checked inside [C26.uniformWindowAfterPrefix / b](C26.lean#L12643) · `:= (Finset.mem_Ico.mp h₂).1`

## Theorem 21.9 · The real draw-count inequality.

Let r>1 and 0<δ<1. If r(1−1/r) raised to s is at most δ/(1−δ), then s is at least log(r(1−δ)/δ) divided by log(r/(r−1)). It is also at least (r−1) log(r(1−δ)/δ).

Checked inline · 21. The price of seeing every direction · PDF code p. 163 · EPUB c21.xhtml · [C26.necessaryLogarithmicRows](C26.lean#L12657)

```lean
theorem necessaryLogarithmicRows (r δ : ℝ) (s : ℕ) (hr : 1 < r)
    (hδ : 0 < δ) (hδ1 : δ < 1)
    (miss : r * (1-1/r)^s ≤ δ/(1-δ)) :
    Real.log (r*(1-δ)/δ)/Real.log (r/(r-1)) ≤ (s:ℝ) ∧
      (r-1)*Real.log (r*(1-δ)/δ) ≤ (s:ℝ)
```

- Checked inside [C26.necessaryLogarithmicRows / r0](C26.lean#L12662) · `: 0 < r`
- Checked inside [C26.necessaryLogarithmicRows / rm](C26.lean#L12663) · `: 0 < r - 1`
- Checked inside [C26.necessaryLogarithmicRows / dm](C26.lean#L12664) · `: 0 < 1 - δ`
- Checked inside [C26.necessaryLogarithmicRows / hq](C26.lean#L12665) · `: 0 < 1 - 1/r`
- Checked inside [C26.necessaryLogarithmicRows / rr](C26.lean#L12667) · `: 1 < r/(r-1)`
- Checked inside [C26.necessaryLogarithmicRows / diff](C26.lean#L12668) · `: 1-1/r = (r/(r-1))⁻¹`
- Checked inside [C26.necessaryLogarithmicRows / cleaned](C26.lean#L12671) · `: (1-1/r)^s ≤ δ/(r*(1-δ))`
- Checked inside [C26.necessaryLogarithmicRows / logged](C26.lean#L12675) · `:= Real.log_le_log (pow_pos hq s) cleaned`
- Checked inside [C26.necessaryLogarithmicRows / inverse](C26.lean#L12676) · `: δ/(r*(1-δ)) = (r*(1-δ)/δ)⁻¹`
- Checked inside [C26.necessaryLogarithmicRows / rearranged](C26.lean#L12679) · `: Real.log (r*(1-δ)/δ) ≤ (s:ℝ)*Real.log (r/(r-1))`
- Checked inside [C26.necessaryLogarithmicRows / cap](C26.lean#L12684) · `: Real.log (r/(r-1)) ≤ 1/(r-1)`
- Checked inside [C26.necessaryLogarithmicRows / h](C26.lean#L12685) · `:= Real.log_le_sub_one_of_pos (div_pos r0 rm)`
- Checked inside [C26.necessaryLogarithmicRows / product](C26.lean#L12689) · `:= mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg s)`
- Checked inside [C26.necessaryLogarithmicRows / result](C26.lean#L12690) · `:= (le_div_iff₀ rm).1 (show Real.log (r*(1-δ)/δ) ≤ (s:ℝ)/(r-1) from rearranged.trans (by simpa [div_eq_mul_inv] using product))`

## Theorem 21.10 · The number of failed windows plus the first success.

If the first draw outside A after a prefix of length n occurs at offset q, the sum of the indicators of staying in A for the next k draws is q+1.

Checked inline · 21. The price of seeing every direction · PDF code p. 164 · EPUB c21.xhtml · [C26.geometricWaiting_find](C26.lean#L12718)

```lean
theorem geometricWaiting_find {α Ω : Type*} [DecidableEq α] (I : ℕ → Ω
  → α)
    (n : ℕ) (A : Finset α) (ω : Ω) (eventual : ∃ k, I (n+k) ω ∉ A) :
    geometricWaiting I n A ω = (Nat.find eventual + 1 : ℕ)
```

- Checked inside [C26.geometricWaiting_find / eq](C26.lean#L12724) · `(k : ℕ) : (∀ j ∈ Finset.Ico n (n+k), I j ω ∈ A) ↔ k ≤ q`
- Checked inside [C26.geometricWaiting_find / h₁](C26.lean#L12731) · `:= (Finset.mem_Ico.mp hj).1`
- Checked inside [C26.geometricWaiting_find / h₂](C26.lean#L12732) · `:= (Finset.mem_Ico.mp hj).2`
- Checked inside [C26.geometricWaiting_find / smaller](C26.lean#L12733) · `: j-n < q`
- Checked inside [C26.geometricWaiting_find / a](C26.lean#L12734) · `: I (n+(j-n)) ω ∈ A`

## Theorem 21.11 · A path that stays in A forever.

If all subsequent draws belong to A, the waiting variable equals infinity.

Checked inline · 21. The price of seeing every direction · PDF code p. 164 · EPUB c21.xhtml · [C26.geometricWaiting_never](C26.lean#L12760)

```lean
theorem geometricWaiting_never {α Ω : Type*} (I : ℕ → Ω → α)
    (n : ℕ) (A : Finset α) (ω : Ω) (never : ∀ k, I (n+k) ω ∈ A) :
    geometricWaiting I n A ω = ∞
```

- Checked inside [C26.geometricWaiting_never / keep](C26.lean#L12765) · `k : ∀ j ∈ Finset.Ico n (n+k), I j ω ∈ A`

## Theorem 21.12 · Integrate the wait over a prefix history.

For any measurable history of the first n draws, the integral of the waiting variable over that history is its probability times the reciprocal of 1−card(A)/r, with the extended nonnegative convention at zero.

Checked inline · 21. The price of seeing every direction · PDF code p. 164 · EPUB c21.xhtml · [C26.geometricWaiting_average](C26.lean#L12784)

```lean
theorem geometricWaiting_average {α Ω : Type*} [Fintype α] [DecidableEq
  α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace
      Ω]
    {μ : Measure Ω} (I : ℕ → Ω → α) (ind : iIndepFun I μ) (im : ∀ j,
      Measurable (I j))
    (law : ∀ j, HasLaw (I j) (uniformOn Set.univ) μ)
    (n : ℕ) (A : Finset α) (H : Set (↥(Finset.range n) → α)) (hm :
      MeasurableSet H) :
    (∫⁻ ω in (fun x (j : Finset.range n) => I j x) ⁻¹' H,
      geometricWaiting I n A ω ∂μ) =
       μ ((fun x (j : Finset.range n) => I j x) ⁻¹' H) *
         (1 - ((A.card : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞)))⁻¹
```

- Checked inside [C26.geometricWaiting_average / em](C26.lean#L12799) · `(k : ℕ) : MeasurableSet (E k)`
- Checked inside [C26.geometricWaiting_average / hf](C26.lean#L12804) · `(k : ℕ) : AEMeasurable ((E k).indicator (1 : Ω → ℝ≥0∞)) (μ.restrict past)`

## Theorem 21.13 · Measurability of a wait.

If the draws are measurable and label singletons are measurable, the waiting variable is measurable.

Checked inline · 21. The price of seeing every direction · PDF code p. 165 · EPUB c21.xhtml · [C26.geometricWaiting_measurable](C26.lean#L12827)

```lean
theorem geometricWaiting_measurable {α Ω : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace Ω] (I : ℕ → Ω → α)
    (im : ∀ j, Measurable (I j)) (n : ℕ) (A : Finset α) :
    Measurable (geometricWaiting I n A)
```


## Theorem 21.14 · Every proper seen set is left almost surely.

If A has uniform mass strictly below one, almost surely a later draw lies outside A.

Checked inline · 21. The price of seeing every direction · PDF code p. 165 · EPUB c21.xhtml · [C26.geometricWaiting_eventual](C26.lean#L12847)

```lean
theorem geometricWaiting_eventual {α Ω : Type*} [Fintype α]
  [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace
      Ω]
    {μ : Measure Ω} (I : ℕ → Ω → α) (ind : iIndepFun I μ) (im : ∀ j,
      Measurable (I j))
    (law : ∀ j, HasLaw (I j) (uniformOn Set.univ) μ) (n : ℕ) (A :
      Finset α)
    (hA : (A.card : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞) < 1) :
    ∀ᵐ ω ∂μ, ∃ k, I (n+k) ω ∉ A
```

- Checked inside [C26.geometricWaiting_eventual / ave](C26.lean#L12858) · `:= geometricWaiting_average I ind im law n A Set.univ MeasurableSet.univ`
- Checked inside [C26.geometricWaiting_eventual / finite](C26.lean#L12862) · `: (∫⁻ ω, geometricWaiting I n A ω ∂μ) ≠ ∞`
- Checked inside [C26.geometricWaiting_eventual / never](C26.lean#L12868) · `(k) : I (n+k) ω ∈ A`

## Theorem 21.15 · A finite prefix covers the alphabet almost surely.

With independent uniform draws from a finite alphabet, almost surely some finite prefix contains every label.

Checked inline · 21. The price of seeing every direction · PDF code p. 165 · EPUB c21.xhtml · [C26.uniformCoverage_eventual](C26.lean#L12881)

```lean
theorem uniformCoverage_eventual {α Ω : Type*} [Fintype α] [DecidableEq
  α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace
      Ω]
    {μ : Measure Ω} (I : ℕ → Ω → α) (ind : iIndepFun I μ) (im : ∀ j,
      Measurable (I j))
    (law : ∀ j, HasLaw (I j) (uniformOn Set.univ) μ) :
    ∀ᵐ ω ∂μ, ∃ n : ℕ, ∀ a, ∃ j < n, I j ω = a
```

- Checked inside [C26.uniformCoverage_eventual / hitEach](C26.lean#L12890) · `(a : α) : ∀ᵐ ω ∂μ, ∃ k, I k ω = a`
- Checked inside [C26.uniformCoverage_eventual / card0](C26.lean#L12892) · `: 0 < Fintype.card α`
- Checked inside [C26.uniformCoverage_eventual / hcard](C26.lean#L12893) · `: A.card < Fintype.card α`
- Checked inside [C26.uniformCoverage_eventual / hA](C26.lean#L12896) · `: (A.card : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞) < 1`
- Checked inside [C26.uniformCoverage_eventual / ne](C26.lean#L12897) · `: (Fintype.card α : ℝ≥0∞) ≠ 0`

## Theorem 21.16 · Express the wait by the number seen.

If j<r, the real value of the geometric factor 1/(1−j/r) is r/(r−j).

Checked inline · 21. The price of seeing every direction · PDF code p. 166 · EPUB c21.xhtml · [C26.geometricWaiting_factor](C26.lean#L12920)

```lean
theorem geometricWaiting_factor {j r : ℕ} (hj : j < r) :
    ((1 - ((j : ℝ≥0∞) / (r : ℝ≥0∞)))⁻¹).toReal = (r : ℝ) / ((r : ℝ) -
      j)
```

- Checked inside [C26.geometricWaiting_factor / rn](C26.lean#L12923) · `: r ≠ 0`
- Checked inside [C26.geometricWaiting_factor / r0](C26.lean#L12924) · `: (r : ℝ≥0∞) ≠ 0`
- Checked inside [C26.geometricWaiting_factor / hq](C26.lean#L12925) · `: (j : ℝ≥0∞) / (r : ℝ≥0∞) ≤ 1`
- Checked inside [C26.geometricWaiting_factor / hr](C26.lean#L12933) · `: (r : ℝ) ≠ 0`
- Checked inside [C26.geometricWaiting_factor / identity](C26.lean#L12934) · `: 1-(j : ℝ)/(r : ℝ) = ((r : ℝ)-j)/(r : ℝ)`

## Theorem 21.17 · Sum the stage means.

Summing r/(r−j) over j from zero through r−1 gives r times the rth harmonic number.

Checked inline · 21. The price of seeing every direction · PDF code p. 166 · EPUB c21.xhtml · [C26.clockMeans_sum](C26.lean#L12946)

```lean
theorem clockMeans_sum (r : ℕ) :
    (∑ j ∈ Finset.range r, (r:ℝ)/((r:ℝ)-j)) = (r:ℝ)*(harmonic r : ℝ) :=
      by
  let f (j : ℕ) := (r:ℝ)*(((j+1:ℕ):ℝ)⁻¹)
  calc
    _ = ∑ j ∈ Finset.range r, f (r-1-j)
```

- Checked inside [C26.clockMeans_sum / bound](C26.lean#L12954) · `:= Finset.mem_range.mp hj`
- Checked inside [C26.clockMeans_sum / reverse](C26.lean#L12955) · `: r-1-j+1 = r-j`

## Theorem 21.18 · Compare the sum with logarithms.

For r≥1 the sum of the stage means lies between r log(r+1) and r(1+log r). At r=0 the sum and the scaled bounds are defined to be zero.

Checked inline · 21. The price of seeing every direction · PDF code p. 166 · EPUB c21.xhtml · [C26.clockMeans_bounds](C26.lean#L12971)

```lean
theorem clockMeans_bounds (r : ℕ) :
    (r:ℝ)*Real.log ((r+1:ℕ):ℝ) ≤ (∑ j ∈ Finset.range r,
      (r:ℝ)/((r:ℝ)-j)) ∧
    (∑ j ∈ Finset.range r, (r:ℝ)/((r:ℝ)-j)) ≤ (r:ℝ)*(1+Real.log r) :=
      by
  rw [clockMeans_sum]
  exact ⟨mul_le_mul_of_nonneg_left (log_add_one_le_harmonic r)
    (Nat.cast_nonneg r),
    mul_le_mul_of_nonneg_left (harmonic_le_one_add_log r)
      (Nat.cast_nonneg r)⟩
```


## Theorem 21.19 · Longer prefixes retain labels.

The set of labels in a prefix is monotone in the prefix length.

Checked inline · 21. The price of seeing every direction · PDF code p. 166 · EPUB c21.xhtml · [C26.seenLabels_mono](C26.lean#L13015)

```lean
theorem seenLabels_mono (I : ℕ → Ω → α) (ω : Ω) :
    Monotone (seenLabels I ω)
```


## Theorem 21.20 · Append a single draw.

Appending draw n to the prefix of length n inserts its label in the seen set.

Checked inline · 21. The price of seeing every direction · PDF code p. 167 · EPUB c21.xhtml · [C26.seenLabels_step](C26.lean#L13028)

```lean
theorem seenLabels_step (I : ℕ → Ω → α) (ω : Ω) (n : ℕ) :
    seenLabels I ω (n+1) = insert (I n ω) (seenLabels I ω n)
```


## Theorem 21.21 · A first hit is unique.

Two prefix lengths that both satisfy the first-hit condition for j must be equal.

Checked inline · 21. The price of seeing every direction · PDF code p. 167 · EPUB c21.xhtml · [C26.clockHit_unique](C26.lean#L13049)

```lean
theorem clockHit_unique {I : ℕ → Ω → α} {ω : Ω} {j m n : ℕ}
    (hm : ClockHit I ω j m) (hn : ClockHit I ω j n) : m = n
```


## Theorem 21.22 · A first hit sees exactly j labels.

At the first prefix length reaching j labels, the seen set has cardinality j.

Checked inline · 21. The price of seeing every direction · PDF code p. 167 · EPUB c21.xhtml · [C26.clockHit_card](C26.lean#L13063)

```lean
theorem clockHit_card {I : ℕ → Ω → α} {ω : Ω} {j n : ℕ}
    (h : ClockHit I ω j n) : (seenLabels I ω n).card = j
```

- Checked inside [C26.clockHit_card / lower](C26.lean#L13070) · `:= h.2 n (Nat.lt_succ_self n)`
- Checked inside [C26.clockHit_card / upper](C26.lean#L13071) · `:= Finset.card_insert_le (a := I n ω) (s := seenLabels I ω n)`

## Theorem 21.23 · The least eligible prefix realizes the first hit.

If a prefix containing at least j labels exists, the defined clock time satisfies the first-hit condition.

Checked inline · 21. The price of seeing every direction · PDF code p. 167 · EPUB c21.xhtml · [C26.clockTime_hit](C26.lean#L13093)

```lean
theorem clockTime_hit {I : ℕ → Ω → α} {ω : Ω} {j : ℕ}
    (h : ∃ n, j ≤ (seenLabels I ω n).card) :
    ClockHit I ω j (clockTime I ω j)
```


## Theorem 21.24 · The clock starts at zero.

The first prefix reaching zero distinct labels has length zero.

Checked inline · 21. The price of seeing every direction · PDF code p. 167 · EPUB c21.xhtml · [C26.clockTime_zero](C26.lean#L13108)

```lean
theorem clockTime_zero (I : ℕ → Ω → α) (ω : Ω) :
    clockTime I ω 0 = 0 :=
  clockHit_unique (clockTime_hit ⟨0, Nat.zero_le _⟩) ⟨Nat.zero_le _, by
    simp⟩
```


## Theorem 21.25 · A stage wait equals the difference of two hit times.

If n is the first hit of j and m is the first hit of j+1, the waiting variable starting at n with the labels already seen equals m−n.

Checked inline · 21. The price of seeing every direction · PDF code p. 167 · EPUB c21.xhtml · [C26.clockWait_eq](C26.lean#L13121)

```lean
theorem clockWait_eq {I : ℕ → Ω → α} {ω : Ω} {j n m : ℕ}
    (hn : ClockHit I ω j n) (hm : ClockHit I ω (j+1) m) :
    geometricWaiting I n (seenLabels I ω n) ω = (m-n : ℕ)
```

- Checked inside [C26.clockWait_eq / lt](C26.lean#L13124) · `: n < m`
- Checked inside [C26.clockWait_eq / sub](C26.lean#L13126) · `:= Finset.card_le_card (seenLabels_mono I ω c)`
- Checked inside [C26.clockWait_eq / card](C26.lean#L13127) · `:= clockHit_card hn`
- Checked inside [C26.clockWait_eq / upper](C26.lean#L13128) · `:= hm.1`
- Checked inside [C26.clockWait_eq / hnt](C26.lean#L13132) · `: n ≤ t`
- Checked inside [C26.clockWait_eq / same](C26.lean#L13133) · `(q : ℕ) (hq : n ≤ q) (ht : q ≤ t) : seenLabels I ω q = seenLabels I ω n`
- Checked inside [C26.clockWait_eq / u](C26.lean#L13137) · `:= Finset.card_le_card (seenLabels_mono I ω ht)`
- Checked inside [C26.clockWait_eq / v](C26.lean#L13138) · `:= hm.2 t (Nat.lt_succ_self t)`
- Checked inside [C26.clockWait_eq / w](C26.lean#L13139) · `:= clockHit_card hn`
- Checked inside [C26.clockWait_eq / fresh](C26.lean#L13141) · `: I t ω ∉ seenLabels I ω n`
- Checked inside [C26.clockWait_eq / eq](C26.lean#L13143) · `:= clockHit_card hm`
- Checked inside [C26.clockWait_eq / exit](C26.lean#L13147) · `: ∃ k, I (n+k) ω ∉ seenLabels I ω n`
- Checked inside [C26.clockWait_eq / exactFind](C26.lean#L13149) · `: Nat.find exit = t-n`
- Checked inside [C26.clockWait_eq / iq](C26.lean#L13155) · `: n + Nat.find exit + 1 ≤ t`
- Checked inside [C26.clockWait_eq / eq](C26.lean#L13156) · `:= same (n + Nat.find exit + 1) (by omega) iq`
- Checked inside [C26.clockWait_eq / member](C26.lean#L13158) · `: I (n + Nat.find exit) ω ∈ seenLabels I ω (n + Nat.find exit + 1)`

## Theorem 21.26 · Prefix agreement determines every earlier seen set.

If two paths agree at every index less than n, their seen sets agree at every prefix length m≤n.

Checked inline · 21. The price of seeing every direction · PDF code p. 168 · EPUB c21.xhtml · [C26.seenLabels_prefix](C26.lean#L13193)

```lean
theorem seenLabels_prefix {I : ℕ → Ω → α} {ω η : Ω} {n m : ℕ}
    (agree : ∀ k < n, I k ω = I k η) (hm : m ≤ n) :
    seenLabels I ω m = seenLabels I η m
```


## Theorem 21.27 · A first-hit history depends on its finite prefix.

For a length n and a set A of size j, the event of first reaching j at n with seen set A is the inverse image of a subset of the prefix tuple space.

Checked inline · 21. The price of seeing every direction · PDF code p. 168 · EPUB c21.xhtml · [C26.clockHistory_prefix](C26.lean#L13227)

```lean
theorem clockHistory_prefix (I : ℕ → Ω → α) (j : ℕ) (p : ClockIndex α
  j) :
    ∃ H : Set (↥(Finset.range p.1) → α),
      clockHistory I j p = (fun ω (k : Finset.range p.1) => I k ω) ⁻¹'
        H
```

- Checked inside [C26.clockHistory_prefix / agree](C26.lean#L13239) · `(m : ℕ) (hm : m ≤ p.1) : seenLabels I η m = seenLabels I ω m`
- Checked inside [C26.clockHistory_prefix / h](C26.lean#L13243) · `:= agree p.1 le_rfl`

## Theorem 21.28 · Histories at a given stage form disjoint events.

At a fixed stage j, different pairs of first-hit length and seen set have disjoint histories.

Checked inline · 21. The price of seeing every direction · PDF code p. 169 · EPUB c21.xhtml · [C26.clockHistory_disjoint](C26.lean#L13256)

```lean
theorem clockHistory_disjoint (I : ℕ → Ω → α) (j : ℕ) :
    Pairwise (fun p q => Disjoint (clockHistory I j p) (clockHistory I
      j q))
```

- Checked inside [C26.clockHistory_disjoint / hn](C26.lean#L13263) · `:= clockHit_unique hp.1 hq.1`

## Theorem 21.29 · The stage variable on its own history.

On a specified history the stage variable equals the waiting variable for that history's prefix and seen set.

Checked inline · 21. The price of seeing every direction · PDF code p. 169 · EPUB c21.xhtml · [C26.clockStage_on](C26.lean#L13287)

```lean
theorem clockStage_on [Fintype α] {I : ℕ → Ω → α} {j : ℕ} {ω : Ω}
    {p : ClockIndex α j} (h : ω ∈ clockHistory I j p) :
    clockStage I j ω = geometricWaiting I p.1 p.2.val ω
```


## Theorem 21.30 · Coverage supplies all earlier hits.

On any path with a finite covering prefix, each threshold j≤r is reached by some prefix.

Checked inline · 21. The price of seeing every direction · PDF code p. 169 · EPUB c21.xhtml · [C26.covered_hit](C26.lean#L13304)

```lean
theorem covered_hit [Fintype α] {I : ℕ → Ω → α} {ω : Ω}
    (covers : ∃ n : ℕ, ∀ a, ∃ k < n, I k ω = a) {j : ℕ} (hj : j ≤
      Fintype.card α) :
    ∃ n, j ≤ (seenLabels I ω n).card
```

- Checked inside [C26.covered_hit / eq](C26.lean#L13310) · `: seenLabels I ω n = Finset.univ`

## Theorem 21.31 · First-hit histories are measurable.

With measurable draws on a finite alphabet with measurable singletons, each first-hit history is measurable.

Checked inline · 21. The price of seeing every direction · PDF code p. 169 · EPUB c21.xhtml · [C26.clockHistory_measurable](C26.lean#L13332)

```lean
theorem clockHistory_measurable (I : ℕ → Ω → α) (im : ∀ k, Measurable
  (I k))
    (j : ℕ) (p : ClockIndex α j) : MeasurableSet (clockHistory I j p)
```


## Theorem 21.32 · The stage variable is measurable.

With measurable draws, the stage waiting variable is measurable.

Checked inline · 21. The price of seeing every direction · PDF code p. 169 · EPUB c21.xhtml · [C26.clockStage_measurable](C26.lean#L13349)

```lean
theorem clockStage_measurable (I : ℕ → Ω → α) (im : ∀ k, Measurable (I
  k)) (j : ℕ) :
    Measurable (clockStage I j)
```


## Theorem 21.33 · Average over the actual hit history.

For stage j≤r, the nonnegative integral of the stage variable is the reciprocal of 1−j/r. We use the finite values for j<r.

Checked inline · 21. The price of seeing every direction · PDF code p. 170 · EPUB c21.xhtml · [C26.clockStage_average](C26.lean#L13371)

```lean
theorem clockStage_average {μ : Measure Ω} (I : ℕ → Ω → α)
    (ind : iIndepFun I μ) (im : ∀ k, Measurable (I k))
    (law : ∀ k, HasLaw (I k) (uniformOn Set.univ) μ)
    (j : ℕ) (hj : j ≤ Fintype.card α) :
    (∫⁻ ω, clockStage I j ω ∂μ) =
      (1 - ((j : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞)))⁻¹
```

- Checked inside [C26.clockStage_average / all](C26.lean#L13378) · `: ∀ᵐ ω ∂μ, ω ∈ ⋃ p, clockHistory I j p`
- Checked inside [C26.clockStage_average / hit](C26.lean#L13381) · `: ClockHit I ω j n`
- Checked inside [C26.clockStage_average / mass](C26.lean#L13384) · `: (∑' p, μ (clockHistory I j p)) = 1`
- Checked inside [C26.clockStage_average / ae](C26.lean#L13387) · `: (⋃ p, clockHistory I j p) =ᵐ[μ] (Set.univ : Set Ω)`
- Checked inside [C26.clockStage_average / mf](C26.lean#L13392) · `(p : ClockIndex α j) : AEMeasurable (f p) μ`

## Theorem 21.34 · Add the actual waits along a path.

On a path with a finite covering prefix, summing the first j stage waits for j≤r yields the time of the first j-label hit.

Checked inline · 21. The price of seeing every direction · PDF code p. 170 · EPUB c21.xhtml · [C26.clockStage_telescope](C26.lean#L13442)

```lean
theorem clockStage_telescope {I : ℕ → Ω → α} {ω : Ω}
    (h : ∃ n : ℕ, ∀ a, ∃ k < n, I k ω = a) (j : ℕ) (hj : j ≤
      Fintype.card α) :
    (∑ k ∈ Finset.range j, clockStage I k ω) = (clockTime I ω j : ℝ≥0∞)
```

- Checked inside [C26.clockStage_telescope / hn](C26.lean#L13453) · `: ClockHit I ω j n`
- Checked inside [C26.clockStage_telescope / hm](C26.lean#L13455) · `: ClockHit I ω (j+1) m`
- Checked inside [C26.clockStage_telescope / onPart](C26.lean#L13457) · `: ω ∈ clockHistory I j p`
- Checked inside [C26.clockStage_telescope / waiting](C26.lean#L13458) · `:= clockStage_on onPart`
- Checked inside [C26.clockStage_telescope / le](C26.lean#L13461) · `: n ≤ m`

## Theorem 21.35 · The full clock is measurable up to a null set.

Under the stated measurable independent uniform draws, the first covering time is almost everywhere measurable as a nonnegative extended variable.

Checked inline · 21. The price of seeing every direction · PDF code p. 171 · EPUB c21.xhtml · [C26.coverageClock_aemeasurable](C26.lean#L13484)

```lean
theorem coverageClock_aemeasurable {μ : Measure Ω} (I : ℕ → Ω → α)
    (ind : iIndepFun I μ) (im : ∀ k, Measurable (I k))
    (law : ∀ k, HasLaw (I k) (uniformOn Set.univ) μ) :
    AEMeasurable (fun ω => (clockTime I ω (Fintype.card α) : ℝ≥0∞)) μ
```

- Checked inside [C26.coverageClock_aemeasurable / sumMeas](C26.lean#L13489) · `: Measurable (fun ω => ∑ j ∈ Finset.range (Fintype.card α), clockStage I j ω)`

## Theorem 21.36 · The full coverage clock has mean r times the harmonic number.

For independent uniform draws from a finite alphabet with r labels, the expected first covering time is r times the rth harmonic number.

Checked inline · 21. The price of seeing every direction · PDF code p. 171 · EPUB c21.xhtml · [C26.coverageClock_mean](C26.lean#L13509)

```lean
theorem coverageClock_mean {μ : Measure Ω} (I : ℕ → Ω → α)
    (ind : iIndepFun I μ) (im : ∀ k, Measurable (I k))
    (law : ∀ k, HasLaw (I k) (uniformOn Set.univ) μ) :
    let r := Fintype.card α
    (∫⁻ ω, (clockTime I ω r : ℝ≥0∞) ∂μ).toReal = (r:ℝ)*(harmonic r : ℝ)
```

- Checked inside [C26.coverageClock_mean / formula](C26.lean#L13516) · `: (∫⁻ ω, (clockTime I ω r : ℝ≥0∞) ∂μ) = ∑ j ∈ Finset.range r, (1 - ((j : ℝ≥0∞)/(r : ℝ≥0∞)))⁻¹`
- Checked inside [C26.coverageClock_mean / lt](C26.lean#L13536) · `: j < r`
- Checked inside [C26.coverageClock_mean / r0](C26.lean#L13537) · `: (r : ℝ≥0∞) ≠ 0`
- Checked inside [C26.coverageClock_mean / q](C26.lean#L13538) · `: (j : ℝ≥0∞)/(r : ℝ≥0∞) < 1`

## Theorem 21.37 · Logarithmic bounds for the actual clock.

The mean time to cover r labels is at least r log(r+1) and at most r(1+log r).

Checked inline · 21. The price of seeing every direction · PDF code p. 171 · EPUB c21.xhtml · [C26.coverageClock_bounds](C26.lean#L13552)

```lean
theorem coverageClock_bounds {μ : Measure Ω} (I : ℕ → Ω → α)
    (ind : iIndepFun I μ) (im : ∀ k, Measurable (I k))
    (law : ∀ k, HasLaw (I k) (uniformOn Set.univ) μ) :
    let r := Fintype.card α
    (r:ℝ)*Real.log ((r+1:ℕ):ℝ) ≤ (∫⁻ ω, (clockTime I ω r : ℝ≥0∞)
      ∂μ).toReal ∧
    (∫⁻ ω, (clockTime I ω r : ℝ≥0∞) ∂μ).toReal ≤ (r:ℝ)*(1+Real.log r)
```


## Lemma 21.38 · A missing label is observable.

For a measurable sequence of draws into a space with measurable singletons, the event Aₐ is measurable for every prefix length s.

Checked inline · 21. The price of seeing every direction · PDF code p. 172 · EPUB c21.xhtml · [C26.absent_measurable](C26.lean#L13598)

```lean
theorem absent_measurable (I : ℕ → Ω → α) (im : ∀ j, Measurable (I j))
    (s : ℕ) (a : α) : MeasurableSet (absent I s a)
```

- Checked inside [C26.absent_measurable / ev](C26.lean#L13600) · `: absent I s a = ⋂ j ∈ Finset.range s, ((I j) ⁻¹' ({a} : Set α))ᶜ`

## Lemma 21.39 · The chance of missing one specified label.

Under independent uniform draws the probability of Aₐ is p=(1−1/r) raised to s.

Checked inline · 21. The price of seeing every direction · PDF code p. 172 · EPUB c21.xhtml · [C26.absent_mass](C26.lean#L13618)

```lean
theorem absent_mass (I : ℕ → Ω → α) (ind : iIndepFun I μ)
    (law : ∀ j, HasLaw (I j) (uniformOn Set.univ) μ)
    (s : ℕ) (a : α) :
    μ.real (absent I s a) = (1 - 1 / (Fintype.card α : ℝ)) ^ s
```

- Checked inside [C26.absent_mass / hr](C26.lean#L13624) · `: r ≠ 0`
- Checked inside [C26.absent_mass / ev](C26.lean#L13628) · `: absent I s a = {ω | ∀ j ∈ Finset.range s, I j ω ∈ A}`
- Checked inside [C26.absent_mass / count](C26.lean#L13631) · `: (A.card : ℝ) = r - 1`
- Checked inside [C26.absent_mass / size](C26.lean#L13632) · `: A.card + 1 = Fintype.card α`
- Checked inside [C26.absent_mass / sizeR](C26.lean#L13635) · `: (A.card : ℝ) + 1 = r`

## Lemma 21.40 · The chance of missing a pair.

For different labels a and b the probability of Aₐ intersected with Aᵦ is (1−2/r) raised to s.

Checked inline · 21. The price of seeing every direction · PDF code p. 172 · EPUB c21.xhtml · [C26.double_absent_mass](C26.lean#L13651)

```lean
theorem double_absent_mass (I : ℕ → Ω → α) (ind : iIndepFun I μ)
    (law : ∀ j, HasLaw (I j) (uniformOn Set.univ) μ)
    (s : ℕ) (a b : α) (ab : a ≠ b) :
    μ.real (absent I s a ∩ absent I s b) = (1 - 2 /
      (Fintype.card α : ℝ)) ^ s
```

- Checked inside [C26.double_absent_mass / hr](C26.lean#L13658) · `: r ≠ 0`
- Checked inside [C26.double_absent_mass / ev](C26.lean#L13662) · `: absent I s a ∩ absent I s b = {ω | ∀ j ∈ Finset.range s, I j ω ∈ A}`
- Checked inside [C26.double_absent_mass / hb](C26.lean#L13670) · `: b ∈ (Finset.univ : Finset α).erase a`
- Checked inside [C26.double_absent_mass / count](C26.lean#L13671) · `: (A.card : ℝ) = r - 2`
- Checked inside [C26.double_absent_mass / size₁](C26.lean#L13672) · `: ((Finset.univ : Finset α).erase a).card + 1 = Fintype.card α`
- Checked inside [C26.double_absent_mass / size₂](C26.lean#L13676) · `: A.card + 1 = ((Finset.univ : Finset α).erase a).card`
- Checked inside [C26.double_absent_mass / sizeR₁](C26.lean#L13679) · `: (((Finset.univ : Finset α).erase a).card : ℝ) + 1 = r`
- Checked inside [C26.double_absent_mass / sizeR₂](C26.lean#L13683) · `: (A.card : ℝ) + 1 = (((Finset.univ : Finset α).erase a).card : ℝ)`

## Lemma 21.41 · The lower indicator bound.

The real indicator of any event is nonnegative at every outcome.

Checked inline · 21. The price of seeing every direction · PDF code p. 173 · EPUB c21.xhtml · [C26.oneOn_nonneg](C26.lean#L13705)

```lean
theorem oneOn_nonneg (E : Set Ω) (ω : Ω) : 0 ≤ oneOn E ω
```


## Lemma 21.42 · The upper indicator bound.

The indicator of any event is at most one at every outcome.

Checked inline · 21. The price of seeing every direction · PDF code p. 173 · EPUB c21.xhtml · [C26.oneOn_le_one](C26.lean#L13720)

```lean
theorem oneOn_le_one (E : Set Ω) (ω : Ω) : oneOn E ω ≤ 1
```


## Lemma 21.43 · Where two indicators contribute.

The product of two event indicators equals the indicator of their intersection, including when both events coincide.

Checked inline · 21. The price of seeing every direction · PDF code p. 173 · EPUB c21.xhtml · [C26.oneOn_mul](C26.lean#L13735)

```lean
theorem oneOn_mul (E F : Set Ω) (ω : Ω) :
    oneOn E ω * oneOn F ω = oneOn (E ∩ F) ω
```


## Lemma 21.44 · Finite mass and summable readings.

The indicator of a measurable set is integrable under any finite measure.

Checked inline · 21. The price of seeing every direction · PDF code p. 173 · EPUB c21.xhtml · [C26.oneOn_integrable](C26.lean#L13748)

```lean
theorem oneOn_integrable [IsFiniteMeasure μ] {E : Set Ω}
    (mE : MeasurableSet E) :
    Integrable (oneOn E) μ :=
  (integrable_const (1 : ℝ)).indicator mE
```


## Lemma 21.45 · The mass read by an indicator.

The integral of a measurable event indicator under a finite measure is the real mass of that event.

Checked inline · 21. The price of seeing every direction · PDF code p. 173 · EPUB c21.xhtml · [C26.oneOn_mean](C26.lean#L13760)

```lean
theorem oneOn_mean {E : Set Ω} (mE : MeasurableSet E) :
    (∫ ω, oneOn E ω ∂μ) = μ.real E :=
  integral_indicator_one mE

noncomputable def missingCount (I : ℕ → Ω → α) (s : ℕ) (ω : Ω) : ℝ :=
  ∑ a : α, oneOn (absent I s a) ω
```


## Proposition 21.46 · The first moment counts labels.

With measurable independent uniform draws, the expected missing count is m=rp.

Checked inline · 21. The price of seeing every direction · PDF code p. 174 · EPUB c21.xhtml · [C26.missingCount_mean](C26.lean#L13774)

```lean
theorem missingCount_mean (I : ℕ → Ω → α) (im : ∀ j, Measurable (I j))
    (ind : iIndepFun I μ) (law : ∀ j, HasLaw (I j)
      (uniformOn Set.univ) μ) (s : ℕ) :
    (∫ ω, missingCount I s ω ∂μ) =
      (Fintype.card α : ℝ) * (1 - 1 / (Fintype.card α : ℝ)) ^ s
```


## Lemma 21.47 · A negative correlation estimate.

For r at least two and distinct a and b, the probability of missing both is at most p².

Checked inline · 21. The price of seeing every direction · PDF code p. 174 · EPUB c21.xhtml · [C26.double_absent_bound](C26.lean#L13794)

```lean
theorem double_absent_bound (I : ℕ → Ω → α) (ind : iIndepFun I μ)
    (law : ∀ j, HasLaw (I j) (uniformOn Set.univ) μ) (s : ℕ)
    (hr : 2 ≤ Fintype.card α) (a b : α) (ab : a ≠ b) :
    μ.real (absent I s a ∩ absent I s b) ≤ ((1 - 1 /
      (Fintype.card α : ℝ)) ^ s)^2
```

- Checked inside [C26.double_absent_bound / r2](C26.lean#L13800) · `: 2 ≤ r`
- Checked inside [C26.double_absent_bound / rp](C26.lean#L13803) · `: 0 < r`
- Checked inside [C26.double_absent_bound / hnon](C26.lean#L13804) · `: 0 ≤ 1 - 2/r`
- Checked inside [C26.double_absent_bound / hcompare](C26.lean#L13807) · `: 1 - 2/r ≤ (1 - 1/r)^2`
- Checked inside [C26.double_absent_bound / hsq](C26.lean#L13808) · `:= sq_nonneg (1/r)`

## Proposition 21.48 · The diagonal costs just one mean.

For r at least two the second moment of W is at most m+m².

Checked inline · 21. The price of seeing every direction · PDF code p. 174 · EPUB c21.xhtml · [C26.missingCount_second](C26.lean#L13822)

```lean
theorem missingCount_second (I : ℕ → Ω → α) (im : ∀ j, Measurable
    (I j))
    (ind : iIndepFun I μ) (law : ∀ j, HasLaw (I j)
      (uniformOn Set.univ) μ)
    (s : ℕ) (hr : 2 ≤ Fintype.card α) :
    let m := (Fintype.card α : ℝ) * (1 - 1 / (Fintype.card α : ℝ)) ^ s
    (∫ ω, (missingCount I s ω)^2 ∂μ) ≤ m + m^2
```

- Checked inside [C26.missingCount_second / product](C26.lean#L13833) · `(a b : α) : Integrable (oneOn (absent I s a ∩ absent I s b)) μ`
- Checked inside [C26.missingCount_second / point](C26.lean#L13837) · `(ω : Ω) : (missingCount I s ω)^2 = ∑ a : α, ∑ b : α, oneOn (absent I s a ∩ absent I s b) ω`
- Checked inside [C26.missingCount_second / boundRow](C26.lean#L13849) · `(a : α) : (∑ b : α, μ.real (absent I s a ∩ absent I s b)) ≤ p + (r-1)*p^2`
- Checked inside [C26.missingCount_second / eqRow](C26.lean#L13852) · `:= Finset.sum_erase_add (s := (Finset.univ : Finset α)) (f := fun b => μ.real (absent I s a ∩ absent I s b)) (Finset.mem_univ a)`
- Checked inside [C26.missingCount_second / eqDiag](C26.lean#L13855) · `: μ.real (absent I s a ∩ absent I s a) = p`
- Checked inside [C26.missingCount_second / hcard](C26.lean#L13866) · `: (((Finset.univ : Finset α).erase a).card : ℝ) + 1 = r`
- Checked inside [C26.missingCount_second / r0](C26.lean#L13879) · `: 0 ≤ r`

## Lemma 21.49 · Justifying the squared comparison.

The square of the missing count is integrable for every finite measure and every measurable sequence on the finite alphabet.

Checked inline · 21. The price of seeing every direction · PDF code p. 175 · EPUB c21.xhtml · [C26.missingCount_square_integrable](C26.lean#L13892)

```lean
theorem missingCount_square_integrable [IsFiniteMeasure μ]
    (I : ℕ → Ω → α) (im : ∀ j, Measurable (I j)) (s : ℕ) :
    Integrable (fun ω => (missingCount I s ω)^2) μ
```

- Checked inside [C26.missingCount_square_integrable / point](C26.lean#L13895) · `(ω : Ω) : (missingCount I s ω)^2 = ∑ a : α, ∑ b : α, oneOn (absent I s a ∩ absent I s b) ω`

## Theorem 21.50 · Price of a support set.

Let an integrable real W with integrable square vanish off a measurable set E in a finite measure space. Suppose its integral is m≥0 and the integral of W² is at most m+m². Then E has mass at least m/(1+m).

Checked inline · 21. The price of seeing every direction · PDF code p. 175 · EPUB c21.xhtml · [C26.riskFromSquare](C26.lean#L13919)

```lean
theorem riskFromSquare [IsFiniteMeasure μ] {E : Set Ω}
    (mE : MeasurableSet E)
    {W : Ω → ℝ} (hW : Integrable W μ) (h2 : Integrable
      (fun ω => (W ω)^2) μ)
    (support : ∀ ω ∉ E, W ω = 0) {m : ℝ} (hm : 0 ≤ m)
    (mean : (∫ ω, W ω ∂μ) = m) (second : (∫ ω, (W ω)^2 ∂μ) ≤ m + m^2)
      :
    m / (1 + m) ≤ μ.real E
```

- Checked inside [C26.riskFromSquare / pos](C26.lean#L13927) · `: 0 < 1 + m`
- Checked inside [C26.riskFromSquare / bound](C26.lean#L13928) · `(ω : Ω) : (2*(1+m))*W ω ≤ (W ω)^2 + (1+m)^2 * oneOn E ω`
- Checked inside [C26.riskFromSquare / he](C26.lean#L13931) · `: oneOn E ω = 1`
- Checked inside [C26.riskFromSquare / ie](C26.lean#L13935) · `:= (oneOn_integrable (μ := μ) mE).const_mul ((1+m)^2)`
- Checked inside [C26.riskFromSquare / hi](C26.lean#L13936) · `:= integral_mono (hW.const_mul (2*(1+m))) (h2.add ie) bound`

## Corollary 21.51 · Turn a failure allowance into a mean allowance.

Let r≥2. Suppose the draws are measurable, independent and uniform. Outside a measurable exception set E of probability at most δ<1, every label occurs in the first s draws. Then the expected number of missing labels, r times (1−1/r) raised to s, is at most δ/(1−δ).

Checked inline · 21. The price of seeing every direction · PDF code p. 176 · EPUB c21.xhtml · [C26.missBudgetFromFailure](C26.lean#L13954)

```lean
theorem missBudgetFromFailure (I : ℕ → Ω → α) (im : ∀ j, Measurable
    (I j))
    (ind : iIndepFun I μ) (law : ∀ j, HasLaw (I j)
      (uniformOn Set.univ) μ)
    (s : ℕ) (hr : 2 ≤ Fintype.card α) {E : Set Ω}
      (mE : MeasurableSet E)
    (hit : ∀ ω ∉ E, ∀ a, ∃ j ∈ Finset.range s, I j ω = a)
    {δ : ℝ} (hd : δ < 1) (risk : μ.real E ≤ δ) :
    (Fintype.card α : ℝ) * (1 - 1 / (Fintype.card α : ℝ)) ^ s ≤ δ /
      (1-δ)
```

- Checked inside [C26.missBudgetFromFailure / r2](C26.lean#L13967) · `: 2 ≤ r`
- Checked inside [C26.missBudgetFromFailure / rp](C26.lean#L13970) · `: 0 < r`
- Checked inside [C26.missBudgetFromFailure / hm](C26.lean#L13971) · `: 0 ≤ m`
- Checked inside [C26.missBudgetFromFailure / integ](C26.lean#L13973) · `: Integrable (missingCount I s) μ`
- Checked inside [C26.missBudgetFromFailure / vanish](C26.lean#L13976) · `(ω : Ω) (hω : ω ∉ E) : missingCount I s ω = 0`
- Checked inside [C26.missBudgetFromFailure / hn](C26.lean#L13979) · `: ω ∉ absent I s a`
- Checked inside [C26.missBudgetFromFailure / lower](C26.lean#L13981) · `:= riskFromSquare mE integ (missingCount_square_integrable I im s) vanish hm (missingCount_mean I im ind law s) (missingCount_second I im ind law s hr)`
- Checked inside [C26.missBudgetFromFailure / upper](C26.lean#L13985) · `:= (div_le_iff₀ (show 0 < 1 + m by linarith)).1 (lower.trans risk)`

## Theorem 21.52 · A necessary budget for the balanced block embedding.

Suppose r≥2 and the block labels are independent, uniform and measurable. On the complement of a measurable event of probability at most δ, assume that for every vector x the rescaled sampled energy r/s times the sum of its sampled coordinate squares is at least (1−ε) times its squared norm. For s positive, ε<1 and 0<δ<1, both lower bounds of Theorem 21.9 follow.

Checked inline · 21. The price of seeing every direction · PDF code p. 176 · EPUB c21.xhtml · [C26.blockSampleNecessary](C26.lean#L13998)

```lean
theorem blockSampleNecessary (I : ℕ → Ω → α) (im : ∀ j, Measurable
    (I j))
    (ind : iIndepFun I μ) (law : ∀ j, HasLaw (I j)
      (uniformOn Set.univ) μ)
    (s : ℕ) (hr : 2 ≤ Fintype.card α) {E : Set Ω}
      (mE : MeasurableSet E)
    {ε δ : ℝ} (he : ε < 1) (hd : 0 < δ) (hd1 : δ < 1) (risk : μ.real E
      ≤ δ)
    (good : ∀ ω ∉ E, ∀ x : α → ℝ,
      (1-ε) * (∑ a, (x a)^2) ≤ (Fintype.card α : ℝ)/(s:ℝ) *
         ∑ j ∈ Finset.range s, (x (I j ω))^2) :
    let r : ℝ := Fintype.card α
    Real.log (r*(1-δ)/δ) / Real.log (r/(r-1)) ≤ (s:ℝ) ∧
      (r-1)*Real.log (r*(1-δ)/δ) ≤ (s:ℝ)
```

- Checked inside [C26.blockSampleNecessary / hit](C26.lean#L14012) · `(ω : Ω) (hω : ω ∉ E) (a : α) : ∃ j ∈ Finset.range s, I j ω = a`
- Checked inside [C26.blockSampleNecessary / miss](C26.lean#L14015) · `(j : ℕ) (hj : j ∈ Finset.range s) : I j ω ≠ a`
- Checked inside [C26.blockSampleNecessary / zero](C26.lean#L14018) · `: (∑ j ∈ Finset.range s, (x (I j ω))^2) = 0`
- Checked inside [C26.blockSampleNecessary / unit](C26.lean#L14020) · `: (∑ b, (x b)^2) = 1`
- Checked inside [C26.blockSampleNecessary / g](C26.lean#L14021) · `:= good ω hω x`
- Checked inside [C26.blockSampleNecessary / two](C26.lean#L14024) · `: (2:ℝ) ≤ (Fintype.card α : ℝ)`

## Lemma 21.53 · Column inner products.

With m positive copies per label, the inner product of columns a and b is one if the labels agree and zero otherwise.

Checked inline · 21. The price of seeing every direction · PDF code p. 177 · EPUB c21.xhtml · [C26.repeatedAxisGram](C26.lean#L14049)

```lean
theorem repeatedAxisGram {m : ℕ} (hm : 0 < m) (a b : α) :
    (∑ u : α × Fin m, repeatedAxis u a * repeatedAxis u b) =
      if a = b then (1:ℝ) else 0
```

- Checked inside [C26.repeatedAxisGram / hp](C26.lean#L14052) · `: (0:ℝ) < m`
- Checked inside [C26.repeatedAxisGram / e](C26.lean#L14053) · `: (1 / Real.sqrt (m:ℝ))^2 = 1 / (m:ℝ)`
- Checked inside [C26.repeatedAxisGram / per](C26.lean#L14056) · `(j : Fin m) : (∑ i : α, repeatedAxis (i,j) a * repeatedAxis (i,j) b) = if a = b then 1 / (m:ℝ) else 0`

## Lemma 21.54 · The law of one row.

Suppose r and m are positive. Every row has squared length 1/m. Its length squared divided by r equals the uniform row mass 1/(rm). Its length squared multiplied by the number of rows and divided by r equals one.

Checked inline · 21. The price of seeing every direction · PDF code p. 177 · EPUB c21.xhtml · [C26.repeatedAxisWeights](C26.lean#L14079)

```lean
theorem repeatedAxisWeights {m : ℕ} (hm : 0 < m)
    (hr : 0 < Fintype.card α) (u : α × Fin m) :
    let r : ℝ := Fintype.card α
    let l := ∑ a : α, (repeatedAxis u a)^2
    l = 1 / (m:ℝ) ∧ l / r = 1 / (r * m) ∧
      (r * m) * l / r = 1
```

- Checked inside [C26.repeatedAxisWeights / hp](C26.lean#L14085) · `: (0:ℝ) < m`
- Checked inside [C26.repeatedAxisWeights / rp](C26.lean#L14086) · `: (0:ℝ) < Fintype.card α`
- Checked inside [C26.repeatedAxisWeights / val](C26.lean#L14087) · `: (∑ a : α, (repeatedAxis u a)^2) = 1 / (m:ℝ)`

## Theorem 21.55 · Energy of the actual sample.

For any list of s sampled rows, the squared response energy rescaled by rm/s equals r/s times the sum of the squared coordinates at the chosen labels. The sample may contain repetitions.

Checked inline · 21. The price of seeing every direction · PDF code p. 177 · EPUB c21.xhtml · [C26.repeatedAxisEnergy](C26.lean#L14104)

```lean
theorem repeatedAxisEnergy {m s : ℕ} (hm : 0 < m) (hs : 0 < s)
    (J : Fin s → α × Fin m) (x : α → ℝ) :
    let r : ℝ := Fintype.card α
    r * m / s *
      (∑ j, (∑ a : α, repeatedAxis (J j) a * x a)^2) =
      r / s * ∑ j, (x (J j).1)^2
```

- Checked inside [C26.repeatedAxisEnergy / hp](C26.lean#L14110) · `: (0:ℝ) < m`
- Checked inside [C26.repeatedAxisEnergy / sp](C26.lean#L14111) · `: (0:ℝ) < s`
- Checked inside [C26.repeatedAxisEnergy / read](C26.lean#L14112) · `(j : Fin s) : (∑ a : α, repeatedAxis (J j) a * x a)^2 = (x (J j).1)^2 / (m:ℝ)`

## Lemma 21.56 · Cauchy–Schwarz on the support.

In a finite measure space suppose W and its square are integrable. If W vanishes outside a measurable set E, the square of its integral is at most the mass of E times the integral of W².

Checked inline · 21. The price of seeing every direction · PDF code p. 178 · EPUB c21.xhtml · [C26.supportCauchy](C26.lean#L14144)

```lean
theorem supportCauchy [IsFiniteMeasure μ] {E : Set Ω}
    (mE : MeasurableSet E) {W : Ω → ℝ} (hW : Integrable W μ)
    (h2 : Integrable (fun ω => (W ω)^2) μ)
    (hs : ∀ ω ∉ E, W ω = 0) :
    (∫ ω, W ω ∂μ)^2 ≤ μ.real E * ∫ ω, (W ω)^2 ∂μ
```

- Checked inside [C26.supportCauchy / null](C26.lean#L14152) · `: μ E = 0`
- Checked inside [C26.supportCauchy / ae](C26.lean#L14154) · `: W =ᵐ[μ] fun _ => (0:ℝ)`
- Checked inside [C26.supportCauchy / point](C26.lean#L14162) · `(ω : Ω) : 2*b*m*W ω ≤ b^2 * (W ω)^2 + m^2 * oneOn E ω`
- Checked inside [C26.supportCauchy / he](C26.lean#L14165) · `: oneOn E ω = 1`
- Checked inside [C26.supportCauchy / hw](C26.lean#L14169) · `:= h2.const_mul (b^2)`
- Checked inside [C26.supportCauchy / he](C26.lean#L14170) · `:= (oneOn_integrable (μ := μ) mE).const_mul (m^2)`
- Checked inside [C26.supportCauchy / H](C26.lean#L14171) · `:= integral_mono (hW.const_mul (2*b*m)) (hw.add he) point`

## Theorem 21.57 · The chance of a missing direction.

Take s independent uniform draws on r≥2 labels. Write a for r times (1−1/r) raised to s. The probability of missing at least one label lies between a/(1+a) and a.

Checked inline · 21. The price of seeing every direction · PDF code p. 178 · EPUB c21.xhtml · [C26.missingSandwich](C26.lean#L14188)

```lean
theorem missingSandwich {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (I : ℕ → Ω → α) (im : ∀ j, Measurable (I j))
    (ind : iIndepFun I μ)
    (law : ∀ j, HasLaw (I j) (uniformOn Set.univ) μ)
    (s : ℕ) (hr : 2 ≤ Fintype.card α) :
    let r : ℝ := Fintype.card α
    let a := r * (1-1/r)^s
    let E := ⋃ i, absent I s i
    a / (1 + a) ≤ μ.real E ∧ μ.real E ≤ a
```

- Checked inside [C26.missingSandwich / r2](C26.lean#L14202) · `: 2 ≤ r`
- Checked inside [C26.missingSandwich / rp](C26.lean#L14205) · `: 0 < r`
- Checked inside [C26.missingSandwich / ha](C26.lean#L14206) · `: 0 < a`
- Checked inside [C26.missingSandwich / mE](C26.lean#L14208) · `: MeasurableSet E`
- Checked inside [C26.missingSandwich / integrable](C26.lean#L14210) · `: Integrable (missingCount I s) μ`
- Checked inside [C26.missingSandwich / support](C26.lean#L14213) · `(ω : Ω) (hω : ω ∉ E) : missingCount I s ω = 0`
- Checked inside [C26.missingSandwich / hi](C26.lean#L14216) · `: ω ∉ absent I s i`
- Checked inside [C26.missingSandwich / cs](C26.lean#L14219) · `:= supportCauchy mE integrable (missingCount_square_integrable I im s) support`
- Checked inside [C26.missingSandwich / bound](C26.lean#L14222) · `: a^2 ≤ μ.real E * (a + a^2)`
- Checked inside [C26.missingSandwich / h](C26.lean#L14230) · `:= measureReal_iUnion_fintype_le (μ := μ) (absent I s)`

## Corollary 21.58 · Quantifying agreement at small risk.

If a is nonnegative, the gap between the two bounds is a²/(1+a) and is at most a².

Checked inline · 21. The price of seeing every direction · PDF code p. 179 · EPUB c21.xhtml · [C26.missingBoundGap](C26.lean#L14242)

```lean
theorem missingBoundGap (a : ℝ) (ha : 0 ≤ a) :
    a - a/(1+a) = a^2/(1+a) ∧ a - a/(1+a) ≤ a^2
```

- Checked inside [C26.missingBoundGap / hp](C26.lean#L14244) · `: 0 < 1 + a`
- Checked inside [C26.missingBoundGap / e](C26.lean#L14245) · `: a - a/(1+a) = a^2/(1+a)`

## Theorem 21.59 · Rank and coverage.

For a positive copy count, the unscaled rectangular sample has trivial kernel if and only if every label is present. This includes a sample of length zero.

Checked inline · 21. The price of seeing every direction · PDF code p. 179 · EPUB c21.xhtml · [C26.repeatedAxisRank](C26.lean#L14268)

```lean
theorem repeatedAxisRank {m s : ℕ} (hm : 0 < m)
    (J : Fin s → α × Fin m) :
    (∀ x : α → ℝ,
      (∀ j, (∑ a, repeatedAxis (J j) a * x a) = 0) → x = 0) ↔
      ∀ a : α, ∃ j, (J j).1 = a
```

- Checked inside [C26.repeatedAxisRank / hp](C26.lean#L14273) · `:= Real.sqrt_pos.2 (show (0:ℝ) < m by exact_mod_cast hm)`
- Checked inside [C26.repeatedAxisRank / hz](C26.lean#L14278) · `(j : Fin s) : (∑ b, repeatedAxis (J j) b * x b) = 0`
- Checked inside [C26.repeatedAxisRank / ne](C26.lean#L14279) · `: (J j).1 ≠ a`
- Checked inside [C26.repeatedAxisRank / eq](C26.lean#L14281) · `:= congrFun (test x hz) a`
- Checked inside [C26.repeatedAxisRank / eq](C26.lean#L14286) · `:= hx j`

## Proposition 21.60 · The sampled Gram entries.

Suppose the copy count and sample size are both positive. The inner product of two sample columns, multiplied by the number of rows of the original table divided by the sample size, is zero off the diagonal. At a diagonal label a it equals the number of occurrences of a times the rank divided by the sample size.

Checked inline · 21. The price of seeing every direction · PDF code p. 179 · EPUB c21.xhtml · [C26.repeatedAxisSampleGram](C26.lean#L14296)

```lean
theorem repeatedAxisSampleGram {m s : ℕ} (hm : 0 < m) (hs : 0 < s)
    (J : Fin s → α × Fin m) (a b : α) :
    let r : ℝ := Fintype.card α
    let N := (Finset.univ.filter fun j => (J j).1 = a).card
    r * m / s *
        (∑ j, repeatedAxis (J j) a * repeatedAxis (J j) b) =
      if a = b then r * N / s else 0
```

- Checked inside [C26.repeatedAxisSampleGram / hp](C26.lean#L14303) · `: (0:ℝ) < m`
- Checked inside [C26.repeatedAxisSampleGram / sp](C26.lean#L14304) · `: (0:ℝ) < s`
- Checked inside [C26.repeatedAxisSampleGram / per](C26.lean#L14309) · `(j : Fin s) : repeatedAxis (J j) a * repeatedAxis (J j) a = if (J j).1 = a then 1 / (m:ℝ) else 0`
- Checked inside [C26.repeatedAxisSampleGram / per](C26.lean#L14320) · `(j : Fin s) : repeatedAxis (J j) a * repeatedAxis (J j) b = 0`

## Corollary 21.61 · An explicit rank threshold.

Suppose 0 < δ < 1 and r is at least two and at least the square of δ/(1−δ). Then the necessary bound from Theorem 21.52 implies a sample size of at least r log r divided by four.

Checked inline · 21. The price of seeing every direction · PDF code p. 180 · EPUB c21.xhtml · [C26.fixedRiskThreshold](C26.lean#L14338)

```lean
theorem fixedRiskThreshold (r δ : ℝ) (s : ℕ)
    (hr : 2 ≤ r) (hd : 0 < δ) (hd1 : δ < 1)
    (size : (δ / (1-δ))^2 ≤ r)
    (lower : (r-1)*Real.log (r*(1-δ)/δ) ≤ (s:ℝ)) :
    r * Real.log r / 4 ≤ (s:ℝ)
```

- Checked inside [C26.fixedRiskThreshold / rp](C26.lean#L14343) · `: 0 < r`
- Checked inside [C26.fixedRiskThreshold / dm](C26.lean#L14344) · `: 0 < 1-δ`
- Checked inside [C26.fixedRiskThreshold / qp](C26.lean#L14346) · `: 0 < q`
- Checked inside [C26.fixedRiskThreshold / bound](C26.lean#L14347) · `: r ≤ (r/q)^2`
- Checked inside [C26.fixedRiskThreshold / log](C26.lean#L14351) · `:= Real.log_le_log rp bound`
- Checked inside [C26.fixedRiskThreshold / u](C26.lean#L14356) · `: 0 ≤ Real.log r`

## Lemma 21.62 · Locating the deadline.

Almost surely at least one label is absent from the first s draws exactly when the covering time is at least s+1.

Checked inline · 21. The price of seeing every direction · PDF code p. 180 · EPUB c21.xhtml · [C26.deadlineEvent](C26.lean#L14381)

```lean
theorem deadlineEvent (I : ℕ → Ω → α) (ind : iIndepFun I μ)
    (im : ∀ j, Measurable (I j))
    (law : ∀ j, HasLaw (I j) (uniformOn Set.univ) μ)
    (s : ℕ) :
    (⋃ a, absent I s a) =ᵐ[μ]
      {ω | s+1 ≤ clockTime I ω (Fintype.card α)}
```

- Checked inside [C26.deadlineEvent / hit](C26.lean#L14390) · `: ClockHit I ω r T`
- Checked inside [C26.deadlineEvent / le](C26.lean#L14396) · `: T ≤ s`
- Checked inside [C26.deadlineEvent / eq](C26.lean#L14397) · `: seenLabels I ω T = Finset.univ`
- Checked inside [C26.deadlineEvent / mem](C26.lean#L14400) · `: a ∈ seenLabels I ω s`
- Checked inside [C26.deadlineEvent / eq](C26.lean#L14406) · `: seenLabels I ω s = Finset.univ`
- Checked inside [C26.deadlineEvent / small](C26.lean#L14413) · `:= hit.2 s ht`

## Theorem 21.63 · Using the mean clock.

For a nonempty finite alphabet the probability of missing a label in the first s draws is at most r(1+log r)/(s+1).

Checked inline · 21. The price of seeing every direction · PDF code p. 181 · EPUB c21.xhtml · [C26.coverageByMarkov](C26.lean#L14424)

```lean
theorem coverageByMarkov (I : ℕ → Ω → α) (ind : iIndepFun I μ)
    (im : ∀ j, Measurable (I j))
    (law : ∀ j, HasLaw (I j) (uniformOn Set.univ) μ)
    (s : ℕ) (hr : 0 < Fintype.card α) :
    let r : ℝ := Fintype.card α
    μ.real (⋃ a, absent I s a) ≤ r*(1+Real.log r)/((s:ℝ)+1)
```

- Checked inside [C26.coverageByMarkov / rp](C26.lean#L14432) · `: (0:ℝ) < r`
- Checked inside [C26.coverageByMarkov / lp](C26.lean#L14433) · `: 0 < Real.log ((r+1:ℕ):ℝ)`
- Checked inside [C26.coverageByMarkov / b](C26.lean#L14437) · `:= coverageClock_bounds I ind im law`
- Checked inside [C26.coverageByMarkov / finite](C26.lean#L14438) · `: (∫⁻ ω, f ω ∂μ) ≠ ∞`
- Checked inside [C26.coverageByMarkov / pos](C26.lean#L14439) · `: 0 < (∫⁻ ω, f ω ∂μ).toReal`
- Checked inside [C26.coverageByMarkov / hf](C26.lean#L14444) · `: AEMeasurable f μ`
- Checked inside [C26.coverageByMarkov / t](C26.lean#L14446) · `:= mul_meas_ge_le_lintegral₀ hf ((s+1:ℕ):ℝ≥0∞)`
- Checked inside [C26.coverageByMarkov / m](C26.lean#L14447) · `:= (ENNReal.toReal_mono finite t).trans b.2`
- Checked inside [C26.coverageByMarkov / event](C26.lean#L14448) · `: {ω | ((s+1:ℕ):ℝ≥0∞) ≤ f ω} = {ω | s+1 ≤ clockTime I ω r}`

## Theorem 21.64 · Two sufficient budgets for coverage.

Take r at least two and 0 < δ < 1. Each of the following conditions suffices to make the probability of at least one missing label at most δ. The clock condition is s+1 ≥ r(1+log r)/δ. The counting condition is s ≥ r log(r/δ).

Checked inline · 21. The price of seeing every direction · PDF code p. 181 · EPUB c21.xhtml · [C26.eitherCoverageBudget](C26.lean#L14467)

```lean
theorem eitherCoverageBudget (I : ℕ → Ω → α)
    (ind : iIndepFun I μ) (im : ∀ j, Measurable (I j))
    (law : ∀ j, HasLaw (I j) (uniformOn Set.univ) μ)
    (s : ℕ) (hr : 2 ≤ Fintype.card α)
    {δ : ℝ} (hd : 0 < δ) (hd1 : δ < 1) :
    let r : ℝ := Fintype.card α
    r*(1+Real.log r)/δ ≤ (s:ℝ)+1 ∨
      r*Real.log (r/δ) ≤ (s:ℝ) →
      μ.real (⋃ a, absent I s a) ≤ δ
```

- Checked inside [C26.eitherCoverageBudget / two](C26.lean#L14477) · `: 2 ≤ r`
- Checked inside [C26.eitherCoverageBudget / rp](C26.lean#L14480) · `: 0 < r`
- Checked inside [C26.eitherCoverageBudget / dp](C26.lean#L14487) · `:= div_pos hd rp`
- Checked inside [C26.eitherCoverageBudget / du](C26.lean#L14488) · `: δ/r < 1`
- Checked inside [C26.eitherCoverageBudget / h](C26.lean#L14489) · `:= (rsMissLogBudget r (δ/r) (by linarith) dp du s).2`
- Checked inside [C26.eitherCoverageBudget / miss](C26.lean#L14491) · `: (1-1/r)^s < δ/r`
- Checked inside [C26.eitherCoverageBudget / bound](C26.lean#L14495) · `:= (lt_div_iff₀ rp).mp miss`

## Lemma 21.65 · Coherence of the repeated frame.

On a nonempty alphabet with a positive copy count, the supremum of the normalized leverage scores is one.

Checked inline · 21. The price of seeing every direction · PDF code p. 182 · EPUB c21.xhtml · [C26.repeatedAxisCoherence](C26.lean#L14515)

```lean
theorem repeatedAxisCoherence {m : ℕ} (hm : 0 < m)
    (hr : 0 < Fintype.card α) :
    let r : ℝ := Fintype.card α
    (⨆ u : α × Fin m, r*m*(∑ a, (repeatedAxis u a)^2)/r) = 1
```

- Checked inside [C26.repeatedAxisCoherence / point](C26.lean#L14521) · `(u : α × Fin m) : (Fintype.card α : ℝ)*m*(∑ a, (repeatedAxis u a)^2) / Fintype.card α = 1`

## Theorem 21.66 · Rescaling and the kernel.

For any nonzero real multiplier c, the sample with all rows multiplied by c has full column rank if and only if every label is present.

Checked inline · 21. The price of seeing every direction · PDF code p. 182 · EPUB c21.xhtml · [C26.scaledAxisRank](C26.lean#L14536)

```lean
theorem scaledAxisRank {m s : ℕ} (hm : 0 < m)
    (J : Fin s → α × Fin m) {c : ℝ} (hc : c ≠ 0) :
    (∀ x : α → ℝ,
      (∀ j, (∑ a, c * repeatedAxis (J j) a * x a) = 0) → x = 0) ↔
      ∀ a : α, ∃ j, (J j).1 = a
```

- Checked inside [C26.scaledAxisRank / point](C26.lean#L14542) · `(x : α → ℝ) (j : Fin s) : (∑ a, c * repeatedAxis (J j) a * x a) = 0 ↔ (∑ a, repeatedAxis (J j) a * x a) = 0`

## Lemma 21.67 · A projected uniform row.

A row drawn uniformly among all pairs projects to a uniform label if the label type is nonempty and the copy count is positive.

Checked inline · 21. The price of seeing every direction · PDF code p. 182 · EPUB c21.xhtml · [C26.uniformRowLabel](C26.lean#L14560)

```lean
theorem uniformRowLabel {m : ℕ} (hm : 0 < m)
    (hr : 0 < Fintype.card α) :
    HasLaw (Prod.fst : α × Fin m → α)
      (uniformOn Set.univ) (uniformOn Set.univ)
```

- Checked inside [C26.uniformRowLabel / hp](C26.lean#L14567) · `: (0:ℝ) < m`
- Checked inside [C26.uniformRowLabel / rp](C26.lean#L14568) · `: (0:ℝ) < Fintype.card α`
- Checked inside [C26.uniformRowLabel / fibre](C26.lean#L14574) · `: (Prod.fst : α × Fin m → α) ⁻¹' {a} = (S : Set (α × Fin m))`

## Theorem 21.68 · The experiment after forgetting the copy.

For independent measurable uniform row draws, the sequence of first coordinates consists of independent measurable uniform labels.

Checked inline · 21. The price of seeing every direction · PDF code p. 183 · EPUB c21.xhtml · [C26.projectedRows](C26.lean#L14597)

```lean
theorem projectedRows {m : ℕ} (hm : 0 < m)
    (hr : 0 < Fintype.card α)
    [MeasurableSpace Ω] {μ : Measure Ω}
    (J : ℕ → Ω → α × Fin m) (meas : ∀ j, Measurable (J j))
    (ind : iIndepFun J μ)
    (law : ∀ j, HasLaw (J j) (uniformOn Set.univ) μ) :
    let I := fun j ω => (J j ω).1
    (∀ j, Measurable (I j)) ∧ iIndepFun I μ ∧
      ∀ j, HasLaw (I j) (uniformOn Set.univ) μ
```


## Proposition 21.69 · Keeping the second moment.

Suppose the first moment a and second moment q are positive, q is strictly below a+a² and the support inequality a² ≤ bq holds for an event of mass b. Then a/(1+a) is strictly smaller than a²/q, which is at most b.

Checked inline · 21. The price of seeing every direction · PDF code p. 183 · EPUB c21.xhtml · [C26.exactSupportImprovement](C26.lean#L14620)

```lean
theorem exactSupportImprovement (a q b : ℝ)
    (ha : 0 < a) (hq : 0 < q) (sharp : q < a+a^2)
    (support : a^2 ≤ b*q) :
    a/(1+a) < a^2/q ∧ a^2/q ≤ b
```


## Theorem 21.70 · The logarithm survives perfect balance.

Take r at least two and a positive number m of copies of each scaled coordinate row. Take the first s draws of an independent sequence of uniform rows, with s positive. Each draw uses replacement. Fix 0 < δ < 1 and ε < 1. Outside a measurable exceptional event of probability at most δ, suppose that for every x the observed squared energy multiplied by rm/s is at least (1−ε) times its original squared norm. If r is at least the square of δ/(1−δ), then s is at least r log r divided by four.

Checked inline · 21. The price of seeing every direction · PDF code p. 183 · EPUB c21.xhtml · [C26.balancedFrameLowerBound](C26.lean#L14637)

```lean
theorem balancedFrameLowerBound {α Ω : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace Ω]
    {μ : Measure Ω} {m s : ℕ} (hm : 0 < m) (hs : 0 < s)
    (hr : 2 ≤ Fintype.card α)
    (J : ℕ → Ω → α × Fin m) (jm : ∀ j, Measurable (J j))
    (ind : iIndepFun J μ)
    (law : ∀ j, HasLaw (J j) (uniformOn Set.univ) μ)
    {E : Set Ω} (mE : MeasurableSet E)
    {ε δ : ℝ} (he : ε < 1) (hd : 0 < δ) (hd1 : δ < 1)
    (risk : μ.real E ≤ δ)
    (threshold : (δ/(1-δ))^2 ≤ (Fintype.card α : ℝ))
    (good : ∀ ω ∉ E, ∀ x : α → ℝ,
      (1-ε) * (∑ a, (x a)^2) ≤ (Fintype.card α : ℝ)*m/s *
        ∑ j : Fin s, (∑ a, repeatedAxis (J j ω) a * x a)^2) :
    let r : ℝ := Fintype.card α
    r * Real.log r / 4 ≤ (s:ℝ)
```

- Checked inside [C26.balancedFrameLowerBound / transfer](C26.lean#L14657) · `(ω : Ω) (hω : ω ∉ E) (x : α → ℝ) : (1-ε)*(∑ a, (x a)^2) ≤ (Fintype.card α : ℝ)/s * ∑ j ∈ Finset.range s, (x (I j ω))^2`
- Checked inside [C26.balancedFrameLowerBound / e](C26.lean#L14660) · `:= repeatedAxisEnergy hm hs (fun j => J j ω) x`
- Checked inside [C26.balancedFrameLowerBound / index](C26.lean#L14661) · `:= Fin.sum_univ_eq_sum_range (fun j => (x (I j ω))^2) s`
- Checked inside [C26.balancedFrameLowerBound / lower](C26.lean#L14665) · `:= (blockSampleNecessary I meas iid marginal s hr mE he hd hd1 risk transfer).2`

## Lemma 22.1 · From a rough basis to safe weights.

With θ at most one third, each squared row norm lies between three quarters and three halves of its score. If a second map preserves these squared row norms within one third, the final weights lie between one half and twice the scores.

Checked inline · 22. Estimating leverage before sampling · PDF code p. 184 · EPUB c22.xhtml · [C26.rsTwoMaps](C26.lean#L14689)

```lean
theorem rsTwoMaps (l b w : Nat) (a : 3*l ≤ 4*b)
    (c : 2*b ≤ 3*l) (e : 2*b ≤ 3*w) (f : 3*w ≤ 4*b) :
    l ≤ 2*w ∧ w ≤ 2*l
```


## Proposition 22.2 · Normalize after taking both bounds.

If every score is between zero and one, the scores sum to a positive d, and the weights satisfy the conclusion of Lemma 22.1, sampling proportional to the weights yields B at most 4d in the notation of Chapter 18.

Checked inline · 22. Estimating leverage before sampling · PDF code p. 184 · EPUB c22.xhtml · [C26.rsNormalize](C26.lean#L14706)

```lean
theorem rsNormalize (l w d W : Nat) (a : l ≤ 2*w)
    (b : W ≤ 2*d) : l*W ≤ 4*d*w
```


## Exercise 22.3 · A hidden dependence. ★★★

Suppose k is less than d. Can a fixed realization of the right map preserve the squared norm of every row chosen after seeing it, with relative error γ strictly below one? Give the two-dimensional version.

Checked inline · 22. Estimating leverage before sampling · PDF code p. 184 · EPUB c22.xhtml · [C26.rsNullRow](C26.lean#L14722)

```lean
theorem rsNullRow (a b : Int) (h : a ≠ 0 ∨ b ≠ 0) :
    (-b)*a+a*b = 0 ∧ (-b ≠ 0 ∨ a ≠ 0)
```


## Exercise 22.4 · Counting the work. ★★

In an idealized model charge nd² for forming the full transformed table and (d²+nd)k for the compressed alternative. For n equal to ten thousand and d equal to two hundred, determine the greatest integer k with a strict saving. Which costs are being held fixed?

Checked inline · 22. Estimating leverage before sampling · PDF code p. 185 · EPUB c22.xhtml · [C26.rsCompressWork](C26.lean#L14742)

```lean
theorem rsCompressWork (k : Nat) :
    (200^2+10000*200)*k < 10000*200^2 ↔ k ≤ 196
```


## Theorem 22.5 · Why the triangular solve is legitimate.

Let A be injective with finite-dimensional domain. Suppose the squared-length band holds on its range for a linear map T with distortion θ below one. Suppose TA = QR with R a square linear map on the domain. Then R is bijective. No assumption on the diagonal of R is needed.

Checked inline · 22. Estimating leverage before sampling · PDF code p. 185 · EPUB c22.xhtml · [C26.cfPilotFactor](C26.lean#L14769)

```lean
theorem cfPilotFactor [FiniteDimensional ℝ X]
    (A : X →ₗ[ℝ] Y) (T : Y →ₗ[ℝ] Z)
    (Q : X →ₗ[ℝ] Z) (R : X →ₗ[ℝ] X)
    (inj : Function.Injective A)
    {θ : ℝ} (small : θ < 1) (band : cfBandOn T A.range θ)
    (qr : ∀ x, T (A x) = Q (R x)) :
    Function.Bijective R
```

- Checked inside [C26.cfPilotFactor / it](C26.lean#L14776) · `: Function.Injective (T ∘ₗ A)`
- Checked inside [C26.cfPilotFactor / ir](C26.lean#L14781) · `: Function.Injective R`

## Theorem 22.6 · A basis calibrated by the sketch.

Now regard the invertible factor R as a linear equivalence and suppose Q is an isometry. Put B = AR⁻¹. The ranges of B and A coincide. For every z, the squared length of z lies between (1−θ) and (1+θ) times the squared length of Bz.

Checked inline · 22. Estimating leverage before sampling · PDF code p. 186 · EPUB c22.xhtml · [C26.cfPilotCoordinates](C26.lean#L14795)

```lean
theorem cfPilotCoordinates (A : X →ₗ[ℝ] Y) (T : Y →ₗ[ℝ] Z)
    (Q : X →ₗᵢ[ℝ] Z) (R : X ≃ₗ[ℝ] X)
    {θ : ℝ} (band : cfBandOn T A.range θ)
    (qr : ∀ x, T (A x) = Q (R x)) :
    let B := A ∘ₗ R.symm.toLinearMap
    B.range = A.range ∧ ∀ z, (1-θ)*‖B z‖^2 ≤ ‖z‖^2 ∧
      ‖z‖^2 ≤ (1+θ)*‖B z‖^2
```

- Checked inside [C26.cfPilotCoordinates / eq](C26.lean#L14813) · `: T (B z) = Q z`
- Checked inside [C26.cfPilotCoordinates / h](C26.lean#L14816) · `:= band (B z) ⟨R.symm z,rfl⟩`

## Lemma 22.7 · Cancel only after checking for zero.

Let a and b be nonnegative real numbers. Suppose x² ≤ yz and ay² ≤ bx². Then ax² ≤ bz².

Checked inline · 22. Estimating leverage before sampling · PDF code p. 186 · EPUB c22.xhtml · [C26.cfDualCancel](C26.lean#L14827)

```lean
theorem cfDualCancel {a b x y z : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (test : x^2 ≤ y*z) (control : a*y^2 ≤ b*x^2) :
    a*x^2 ≤ b*z^2
```


## Lemma 22.8 · Test the adjoint on one preimage.

Let B and D be linear maps between the same two finite-dimensional real inner product spaces. Write Bᵀ and Dᵀ for their adjoints. If Dz = B(Bᵀy), then ‖Bᵀy‖² ≤ ‖z‖ ‖Dᵀy‖.

Checked inline · 22. Estimating leverage before sampling · PDF code p. 186 · EPUB c22.xhtml · [C26.cfDualTest](C26.lean#L14849)

```lean
theorem cfDualTest [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (B D : X →ₗ[ℝ] Y) (y : Y) (z : X)
    (eq : D z = B (LinearMap.adjoint B y)) :
    ‖LinearMap.adjoint B y‖^2 ≤ ‖z‖ * ‖LinearMap.adjoint D y‖
```


## Theorem 22.9 · Relative accuracy for every row.

Suppose B satisfies the inequalities of Theorem 22.6 with 0 ≤ θ < 1 and U is an isometry with the same range as B. For every y the squared norm of Bᵀy lies between the squared norm of Uᵀy divided by 1+θ and that same quantity divided by 1−θ.

Checked inline · 22. Estimating leverage before sampling · PDF code p. 186 · EPUB c22.xhtml · [C26.cfRelativeRows](C26.lean#L14870)

```lean
theorem cfRelativeRows [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (B : X →ₗ[ℝ] Y) (U : X →ₗᵢ[ℝ] Y)
    (same : B.range = U.toLinearMap.range)
    {θ : ℝ} (nonneg : 0 ≤ θ) (small : θ < 1)
    (cal : ∀ z, (1-θ)*‖B z‖^2 ≤ ‖z‖^2 ∧
      ‖z‖^2 ≤ (1+θ)*‖B z‖^2) (y : Y) :
    let u := LinearMap.adjoint U.toLinearMap y
    let v := LinearMap.adjoint B y
    ‖u‖^2 / (1+θ) ≤ ‖v‖^2 ∧ ‖v‖^2 ≤ ‖u‖^2 / (1-θ)
```

- Checked inside [C26.cfRelativeRows / test](C26.lean#L14884) · `:= cfDualTest U.toLinearMap B y z hz`
- Checked inside [C26.cfRelativeRows / h](C26.lean#L14885) · `:= (cal z).2`
- Checked inside [C26.cfRelativeRows / bound](C26.lean#L14889) · `:= cfDualCancel (a:=1) (b:=1+θ) zero_le_one (by positivity) test (by simpa only [one_mul] using h)`
- Checked inside [C26.cfRelativeRows / test](C26.lean#L14895) · `:= cfDualTest B U.toLinearMap y w hw`
- Checked inside [C26.cfRelativeRows / h](C26.lean#L14897) · `:= (cal v).1`
- Checked inside [C26.cfRelativeRows / bound](C26.lean#L14901) · `:= cfDualCancel (a:=1-θ) (b:=1) (sub_nonneg.mpr small.le) zero_le_one test (by simpa only [one_mul] using h)`

## Exercise 22.10 · A zero row and a right solve. ★★

Suppose the hypotheses of Theorem 22.9 hold. Prove that the two adjoint readings vanish together. In the setting of Theorem 22.6, if RW = Ω, show that AW = BΩ for any number of right sides.

Checked inline · 22. Estimating leverage before sampling · PDF code p. 187 · EPUB c22.xhtml · [C26.cfRowsAndSolve](C26.lean#L14915)

```lean
theorem cfRowsAndSolve [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (A : X →ₗ[ℝ] Y) (R : X ≃ₗ[ℝ] X) (U : X →ₗᵢ[ℝ] Y)
    (W Ω : Z →ₗ[ℝ] X) (solve : ∀ z, R (W z) = Ω z)
    (same : (A ∘ₗ R.symm.toLinearMap).range = U.toLinearMap.range)
    {θ : ℝ} (nonneg : 0 ≤ θ) (small : θ < 1)
    (cal : ∀ z, (1-θ)*‖A (R.symm z)‖^2 ≤ ‖z‖^2 ∧
      ‖z‖^2 ≤ (1+θ)*‖A (R.symm z)‖^2) (y : Y) :
    let B := A ∘ₗ R.symm.toLinearMap
    (LinearMap.adjoint B y = 0 ↔
      LinearMap.adjoint U.toLinearMap y = 0) ∧
      A ∘ₗ W = B ∘ₗ Ω
```

- Checked inside [C26.cfRowsAndSolve / h](C26.lean#L14931) · `:= (div_le_iff₀ (show 0 < 1+θ by positivity)).mp lo`

## Theorem 22.11 · The budget for unequal factors.

Suppose nonnegative scores ℓᵢ have positive sum D and aℓᵢ ≤ wᵢ ≤ bℓᵢ with 0 < a ≤ b. The sum W of the weights is positive. The numbers pᵢ = wᵢ/W are probabilities and ℓᵢ ≤ (b/a)Dpᵢ at every index.

Checked inline · 22. Estimating leverage before sampling · PDF code p. 187 · EPUB c22.xhtml · [C26.cfUnequalBudget](C26.lean#L14956)

```lean
theorem cfUnequalBudget {ι : Type} [Fintype ι]
    (l w : ι → ℝ) (hl : ∀ i, 0 ≤ l i)
    (pos : 0 < ∑ i, l i) {a b : ℝ} (ha : 0 < a) (_ab : a ≤ b)
    (bounds : ∀ i, a*l i ≤ w i ∧ w i ≤ b*l i) :
    let W := ∑ i, w i
    let D := ∑ i, l i
    0 < W ∧ (∑ i, w i / W) = 1 ∧
      ∀ i, 0 ≤ w i / W ∧ l i ≤ b/a * D * (w i/W)
```

- Checked inside [C26.cfUnequalBudget / low](C26.lean#L14965) · `: a*D ≤ W`
- Checked inside [C26.cfUnequalBudget / high](C26.lean#L14969) · `: W ≤ b*D`
- Checked inside [C26.cfUnequalBudget / hp](C26.lean#L14973) · `:= (mul_pos ha pos).trans_le low`
- Checked inside [C26.cfUnequalBudget / hw](C26.lean#L14977) · `:= (mul_nonneg ha.le (hl i)).trans (bounds i).1`
- Checked inside [C26.cfUnequalBudget / h](C26.lean#L14979) · `:= mul_le_mul (bounds i).1 high hp.le hw`

## Theorem 22.12 · No smaller universal multiplier.

For 0 < a < b and any c < b/a there are two positive scores of sum one and permitted weights such that the first score exceeds c times its normalized probability.

Checked inline · 22. Estimating leverage before sampling · PDF code p. 188 · EPUB c22.xhtml · [C26.cfBudgetSharp](C26.lean#L14993)

```lean
theorem cfBudgetSharp {a b c : ℝ} (ha : 0 < a)
    (lt : a < b) (target : c < b/a) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      c * (a*t/(a*t+b*(1-t))) < t
```

- Checked inside [C26.cfBudgetSharp / ca](C26.lean#L14998) · `:= (lt_div_iff₀ ha).mp target`
- Checked inside [C26.cfBudgetSharp / dp](C26.lean#L14999) · `: 0 < d`
- Checked inside [C26.cfBudgetSharp / ht](C26.lean#L15001) · `: 0 < t`
- Checked inside [C26.cfBudgetSharp / h1](C26.lean#L15002) · `: t < 1`
- Checked inside [C26.cfBudgetSharp / hd](C26.lean#L15003) · `: t < d`
- Checked inside [C26.cfBudgetSharp / aux](C26.lean#L15004) · `:= (lt_div_iff₀ (sub_pos.mpr lt)).mp hd`
- Checked inside [C26.cfBudgetSharp / gap](C26.lean#L15005) · `: c*a < a*t+b*(1-t)`
- Checked inside [C26.cfBudgetSharp / hp](C26.lean#L15006) · `:= add_pos (mul_pos ha ht) (mul_pos (ha.trans lt) (sub_pos.mpr h1))`

## Exercise 22.13 · Make the bad pair a genuine frame. ★★★

For the scores in Theorem 22.12, construct a real two-row, one-column orthonormal frame. Give a numerical example for a = 1/2, b = 2 and c = 7/2.

Checked inline · 22. Estimating leverage before sampling · PDF code p. 188 · EPUB c22.xhtml · [C26.cfFrameWitness](C26.lean#L15021)

```lean
theorem cfFrameWitness {t : ℝ} (ht : 0 < t) (h1 : t < 1) :
    (∃ x y : ℝ, x^2 = t ∧ y^2 = 1-t ∧ x^2+y^2 = 1) ∧
    let p : ℝ := (1/2*(1/8))/(1/2*(1/8)+2*(1-1/8))
    p = 1/29 ∧ 7/2 < (1/8)/p ∧ (1/8)/p = 29/8
```


## Proposition 22.14 · Two accuracy parameters.

Suppose 0 ≤ θ,γ < 1 and a score ℓ ≥ 0 is transformed into an energy u between ℓ/(1+θ) and ℓ/(1−θ). If w lies between (1−γ)u and (1+γ)u, then aℓ ≤ w ≤ bℓ. Moreover the multiplier b/a equals (1+θ)(1+γ) divided by (1−θ)(1−γ).

Checked inline · 22. Estimating leverage before sampling · PDF code p. 189 · EPUB c22.xhtml · [C26.cfAccuracyFactors](C26.lean#L15047)

```lean
theorem cfAccuracyFactors {θ γ l u w : ℝ} (ht : 0 ≤ θ)
    (lt : θ < 1) (hg : 0 ≤ γ) (lg : γ < 1) (_hl : 0 ≤ l)
    (pilot : l/(1+θ) ≤ u ∧ u ≤ l/(1-θ))
    (fresh : (1-γ)*u ≤ w ∧ w ≤ (1+γ)*u) :
    let a := (1-γ)/(1+θ)
    let b := (1+γ)/(1-θ)
    0 < a ∧ a*l ≤ w ∧ w ≤ b*l ∧
      b/a = ((1+θ)*(1+γ))/((1-θ)*(1-γ))
```

- Checked inside [C26.cfAccuracyFactors / hp](C26.lean#L15056) · `:= sub_pos.mpr lt`
- Checked inside [C26.cfAccuracyFactors / hq](C26.lean#L15057) · `:= sub_pos.mpr lg`
- Checked inside [C26.cfAccuracyFactors / h](C26.lean#L15059) · `:= mul_le_mul_of_nonneg_left pilot.1 hq.le`
- Checked inside [C26.cfAccuracyFactors / h](C26.lean#L15063) · `:= mul_le_mul_of_nonneg_left pilot.2 (show 0 ≤ 1+γ by positivity)`

## Exercise 22.15 · Spend a fixed factor of four. ★★★

For a specified θ, determine all 0 ≤ γ < 1 for which the preceding multiplier is at most four. Recover Lemma 22.1 and find when even a perfect second pass cannot certify the target.

Checked inline · 22. Estimating leverage before sampling · PDF code p. 189 · EPUB c22.xhtml · [C26.cfFourBudget](C26.lean#L15080)

```lean
theorem cfFourBudget {θ γ : ℝ} (ht : θ < 1) (hg : 0 ≤ γ)
    (lg : γ < 1) :
    let c := (3-5*θ)/(5-3*θ)
    (((1+θ)*(1+γ))/((1-θ)*(1-γ)) ≤ 4 ↔ γ ≤ c) ∧
    (θ = 1/3 → c = 1/3) ∧ (θ = 3/5 → c = 0) ∧
    (3/5 < θ → ¬ γ ≤ c)
```

- Checked inside [C26.cfFourBudget / d](C26.lean#L15087) · `: 0 < 5-3*θ`

## Theorem 22.16 · A balanced split.

Among pairs of nonnegative tolerances below one having the same sum, the multiplier in Proposition 22.14 is smallest at the equal split. Equality holds only at that split.

Checked inline · 22. Estimating leverage before sampling · PDF code p. 189 · EPUB c22.xhtml · [C26.cfBalancedSplit](C26.lean#L15107)

```lean
theorem cfBalancedSplit {θ γ : ℝ} (ht : 0 ≤ θ) (lt : θ < 1)
    (hg : 0 ≤ γ) (lg : γ < 1) :
    let m := (θ+γ)/2
    let x := ((1+m)^2)/((1-m)^2)
    let y := ((1+θ)*(1+γ))/((1-θ)*(1-γ))
    x ≤ y ∧ (x = y ↔ θ = γ)
```

- Checked inside [C26.cfBalancedSplit / hm](C26.lean#L15114) · `: 0 < 1-m`
- Checked inside [C26.cfBalancedSplit / d](C26.lean#L15115) · `:= sq_pos_of_pos hm`
- Checked inside [C26.cfBalancedSplit / e](C26.lean#L15116) · `:= mul_pos (sub_pos.mpr lt) (sub_pos.mpr lg)`
- Checked inside [C26.cfBalancedSplit / gap](C26.lean#L15117) · `: (1+θ)*(1+γ)*(1-m)^2 - (1+m)^2*((1-θ)*(1-γ)) = (θ+γ)*(θ-γ)^2/2`
- Checked inside [C26.cfBalancedSplit / hp](C26.lean#L15128) · `: 0 < θ+γ`
- Checked inside [C26.cfBalancedSplit / hs](C26.lean#L15130) · `:= sq_pos_of_ne_zero (sub_ne_zero.mpr ne)`

## Lemma 23.1 · Curvature and tilt.

For a scalar quadratic Gu²−2gu with Gh=g, the excess over its value at h is G times the square of u−h.

Checked inline · 23. The cross term the embedding misses · PDF code p. 190 · EPUB c23.xhtml · [C26.rsTilt](C26.lean#L15170)

```lean
theorem rsTilt (G g h u : Int) (a : G*h = g) :
    G*u*u-2*g*u-(G*h*h-2*g*h) = G*(u-h)*(u-h)
```


## Proposition 23.2 · A weighted energy test.

In a two-block model suppose the two sampling ratios are bounded by B. Then their residual-weighted sum is at most B times the total residual energy for any nonnegative block energies.

Checked inline · 23. The cross term the embedding misses · PDF code p. 190 · EPUB c23.xhtml · [C26.rsResidualMass](C26.lean#L15192)

```lean
theorem rsResidualMass (x y u v B : Nat) (h : u ≤ B) (j : v ≤ B) :
    u*x + v*y ≤ B*(x+y)
```


## Exercise 23.3 · Several draws in the same example. ★★

Let s be positive and k the number of first-row draws. Find the fitted coordinate and characterize when its square is at most one quarter.

Checked inline · 23. The cross term the embedding misses · PDF code p. 191 · EPUB c23.xhtml · [C26.rsSignBalance](C26.lean#L15210)

```lean
theorem rsSignBalance (s k : Int) :
    (-s ≤ 2*(2*k-s) ∧ 2*(2*k-s) ≤ s) ↔
      (s ≤ 4*k ∧ 4*k ≤ 3*s)
```


## Exercise 23.4 · An adaptive response. ★★★

Return to the uniform draws in Exercise 23.3 and set s equal to two. Write down the three possible fitted coordinates and their probabilities for the fixed residual. Then explain why selecting a response after observing a general sketch is outside the preceding moment proof.

Checked inline · 23. The cross term the embedding misses · PDF code p. 191 · EPUB c23.xhtml · [C26.rsPairEnergy](C26.lean#L15239)

```lean
theorem rsPairEnergy (x : Int) :
    (x+x)*(x+x)+(x-x)*(x-x)+(x-x)*(x-x)+(-x-x)*(-x-x) =
      8*(x*x)
```


## Proposition 23.5 · Two limits on the same sequence of draws.

Suppose the first-row indicators are pairwise independent and identically distributed with first-row probability p strictly between zero and one. Almost surely Gₙ tends to one, gₙ tends to zero, the pooled displacement gₙ/Gₙ tends to zero and the average 2tₙ−1 of the one-draw fits tends to 2p−1.

Checked inline · 23. The cross term the embedding misses · PDF code p. 192 · EPUB c23.xhtml · [C26.rsStrongLaw](C26.lean#L15283)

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

- Checked inside [C26.rsStrongLaw / hx](C26.lean#L15304) · `: Integrable (X 0) μ`
- Checked inside [C26.rsStrongLaw / mean](C26.lean#L15306) · `: (∫ x, X 0 x ∂μ) = p`
- Checked inside [C26.rsStrongLaw / freq](C26.lean#L15308) · `: ∀ᵐ ω ∂μ, Tendsto (fun n => rsFrequency A n ω) atTop (nhds p)`
- Checked inside [C26.rsStrongLaw / q](C26.lean#L15310) · `:= strong_law_ae_real X hx (fun {i j} hij => ind i j hij) law`
- Checked inside [C26.rsStrongLaw / t](C26.lean#L15315) · `: Tendsto (fun n => rsFrequency A n ω / (2*p)) atTop (nhds (1/2))`
- Checked inside [C26.rsStrongLaw / h](C26.lean#L15317) · `:= hω.div_const (2*p)`
- Checked inside [C26.rsStrongLaw / z](C26.lean#L15320) · `: Tendsto (fun n => (1-rsFrequency A n ω) / (2*(1-p))) atTop (nhds (1/2))`
- Checked inside [C26.rsStrongLaw / nz](C26.lean#L15323) · `: 0 < 1-p`
- Checked inside [C26.rsStrongLaw / h](C26.lean#L15324) · `:= (tendsto_const_nhds (x := (1:ℝ))).sub hω`
- Checked inside [C26.rsStrongLaw / q](C26.lean#L15325) · `:= h.div_const (2*(1-p))`
- Checked inside [C26.rsStrongLaw / g](C26.lean#L15328) · `:= t.add z`
- Checked inside [C26.rsStrongLaw / b](C26.lean#L15329) · `:= t.sub z`
- Checked inside [C26.rsStrongLaw / ratio](C26.lean#L15332) · `:= b.div g (by norm_num)`

## Theorem 23.6 · A strict reduction in bias.

Let p and q be positive and sum to one. The two-draw pooled fit has mean (2p−1)(1−2pq). Its absolute bias is strictly smaller than that of the average of the two one-draw fits if and only if p differs from q.

Checked inline · 23. The cross term the embedding misses · PDF code p. 193 · EPUB c23.xhtml · [C26.cfPooledBias](C26.lean#L15354)

```lean
theorem cfPooledBias {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (mass : p+q = 1) :
    let m := p^2-q^2+2*p*q*(q-p)
    m = (2*p-1)*(1-2*p*q) ∧ (|m| < |2*p-1| ↔ p ≠ q)
```

- Checked inside [C26.cfPooledBias / eq](C26.lean#L15359) · `: m = (2*p-1)*(1-2*p*q)`
- Checked inside [C26.cfPooledBias / low](C26.lean#L15363) · `: 0 < 1-2*p*q`
- Checked inside [C26.cfPooledBias / high](C26.lean#L15365) · `: 1-2*p*q < 1`
- Checked inside [C26.cfPooledBias / z](C26.lean#L15370) · `: 2*p-1 = 0`
- Checked inside [C26.cfPooledBias / z](C26.lean#L15373) · `: 2*p-1 ≠ 0`

## Theorem 23.7 · Merge summaries by curvature.

For a finite set of workers, let Gᵢ be their total curvatures, gᵢ their total tilts and xᵢ their local fits. Suppose Gᵢxᵢ = gᵢ and the summed curvature is positive. The pooled solution is the curvature-weighted average of the local fits. It uniquely minimizes the summed scalar objective, even when some of the curvatures vanish.

Checked inline · 23. The cross term the embedding misses · PDF code p. 193 · EPUB c23.xhtml · [C26.cfPoolWorkers](C26.lean#L15385)

```lean
theorem cfPoolWorkers {ι : Type} [Fintype ι]
    (G g x : ι → ℝ) (fit : ∀ i, G i*x i = g i)
    (pos : 0 < ∑ i, G i) :
    let h := (∑ i, G i*x i)/(∑ i, G i)
    let L := fun z : ℝ => ∑ i, (G i*z^2-2*g i*z)
    (∑ i, G i)*h = ∑ i, g i ∧
    ∀ z, L h ≤ L z ∧ (L z = L h ↔ z = h)
```

- Checked inside [C26.cfPoolWorkers / normal](C26.lean#L15393) · `: (∑ i, G i)*h = ∑ i, g i`
- Checked inside [C26.cfPoolWorkers / calcL](C26.lean#L15397) · `(z : ℝ) : L z = (∑ i, G i)*z^2-2*(∑ i, g i)*z`
- Checked inside [C26.cfPoolWorkers / gap](C26.lean#L15403) · `: L z-L h = (∑ i, G i)*(z-h)^2`

## Exercise 23.8 · A report with the wrong weight. ★★

Take p = 3/4 and q = 1/4. One worker observes the first row and another observes the second row. Compare a vote with the pooled solution. Now let the first worker observe three copies of the first row. What if the coordinator averages the two local first-row frequencies without using their sample counts?

Checked inline · 23. The cross term the embedding misses · PDF code p. 194 · EPUB c23.xhtml · [C26.cfUnequalWorkers](C26.lean#L15422)

```lean
theorem cfUnequalWorkers :
    let fit := fun t : ℝ => (t-3*(1-t))/(t+3*(1-t))
    let vote : ℝ := (1+(-1))/2
    vote = 0 ∧ fit (1/2) = -(1/2) ∧ fit (3/4) = 0 ∧
      (3*1+1*0 : ℝ)/(3+1) = 3/4 ∧
      fit ((1+0)/2) ≠ fit ((3*1+1*0)/(3+1))
```


## Theorem 23.9 · Recover both totals from frequencies.

Suppose worker i has sᵢ observations and reports the frequency tᵢ of the first row. Write kᵢ = sᵢtᵢ, s = Σsᵢ, k = Σkᵢ. With one common proposal (p,q), the summed curvature and tilt, after the same clearing of factors as in Exercise 23.8, are kq+(s−k)p and kq−(s−k)p. When s is positive, the first-row frequency in the full sample is the size-weighted mean of the reports.

Checked inline · 23. The cross term the embedding misses · PDF code p. 194 · EPUB c23.xhtml · [C26.cfWorkerCounts](C26.lean#L15441)

```lean
theorem cfWorkerCounts {ι : Type} [Fintype ι]
    (s k t : ι → ℝ) (p q : ℝ) (count : ∀ i, s i*t i = k i) :
    let N := ∑ i, s i
    let K := ∑ i, k i
    let a := fun i => s i*t i*q
    let b := fun i => s i*(1-t i)*p
    (∑ i, (a i+b i)) = K*q+(N-K)*p ∧
    (∑ i, (a i-b i)) = K*q-(N-K)*p ∧
    (∑ i, s i*t i)/N = K/N
```

- Checked inside [C26.cfWorkerCounts / hits](C26.lean#L15451) · `: (∑ i, s i*t i) = K`
- Checked inside [C26.cfWorkerCounts / first](C26.lean#L15453) · `: (∑ i, a i) = K*q`
- Checked inside [C26.cfWorkerCounts / second](C26.lean#L15456) · `: (∑ i, b i) = (N-K)*p`

## Exercise 23.10 · A test that cannot detect selection. ★★★

Let xᵢ be scalar outputs with probability weights wᵢ on a finite space. After observing the outcome, reverse the sign on a chosen subset A. Find the change in the mean. Show that even knowing the average of every function of the squared output cannot detect this operation. Recover Exercise 23.4.

Checked inline · 23. The cross term the embedding misses · PDF code p. 194 · EPUB c23.xhtml · [C26.cfFlipDetection](C26.lean#L15472)

```lean
theorem cfFlipDetection {ι : Type} [Fintype ι]
    (w x : ι → ℝ) (A : ι → Prop) [DecidablePred A] (f : ℝ → ℝ) :
    let y := fun i => if A i then -x i else x i
    (∑ i, w i*y i) - (∑ i, w i*x i) =
      -2 * ∑ i, (if A i then w i*x i else 0) ∧
    (∑ i, w i*f ((y i)^2)) = ∑ i, w i*f ((x i)^2) ∧
    (-2 : ℝ)*(1/4*(-1)) = 1/2
```


## Theorem 24.1 · A cleared certificate.

Let E be the optimal squared residual, H the squared displacement of the fit, and D an upper bound on the squared tilt. With τ represented by a/d, assume H ≤ 4D and 4dD ≤ aE. Then the full error clears the desired target.

Checked inline · 24. Two tolerances for least squares · PDF code p. 195 · EPUB c24.xhtml · [C26.rsFit](C26.lean#L15506)

```lean
theorem rsFit (E H D a d : Nat)
    (h : H ≤ 4*D) (g : 4*d*D ≤ a*E) :
    d*(E+H) ≤ (d+a)*E
```

- Checked inside [C26.rsFit / m](C26.lean#L15509) · `:= Nat.mul_le_mul_left d h`

## Exercise 24.2 · A budget for a fixed response. ★★

Let r and B be 50, τ equal to 0.01 and δ equal to 0.1. Use the bound log 2000 less than eight. Which term dominates and by how much does the sufficient count change if τ halves?

Checked inline · 24. Two tolerances for least squares · PDF code p. 195 · EPUB c24.xhtml · [C26.rsFitBudget](C26.lean#L15534)

```lean
theorem rsFitBudget :
    2000 * 10^8 < 27^8 ∧
    max (12*50*8) (8*50*100*10) = 400000 ∧
    max (12*50*8) (8*50*200*10) = 800000
```


## Proposition 24.3 · A minimum preserves one success.

If some energy in a list is at most a threshold, the running minimum initialized with any energy finishes at most that threshold.

Checked inline · 24. Two tolerances for least squares · PDF code p. 196 · EPUB c24.xhtml · [C26.rsWitness](C26.lean#L15558)

```lean
theorem rsWitness (b t : Nat) (xs : List Nat)
    (h : b ≤ t ∨ ∃ x ∈ xs, x ≤ t) : rsBest b xs ≤ t
```


## Exercise 24.4 · The cost of a shared pilot. ★★★

Suppose a common pilot for estimating the probabilities fails with probability at most one thousandth. Given a good pilot, each of five independent trials fails with probability at most one quarter. Is total risk at most two thousandths certified?

Checked inline · 24. Two tolerances for least squares · PDF code p. 196 · EPUB c24.xhtml · [C26.rsSharedPilot](C26.lean#L15582)

```lean
theorem rsSharedPilot :
    4^5 + 1000 < 2*4^5
```


## Theorem 24.5 · The equation residual uses part of the budget.

Let G be a linear operator on a real inner product space. Suppose ⟨x,Gx⟩ ≥ κ‖x‖² for every x, where κ is positive. For any proposed displacement h and tilt g put r = Gh−g. Then ‖h‖ ≤ (‖g‖+‖r‖)/κ.

Checked inline · 24. Two tolerances for least squares · PDF code p. 197 · EPUB c24.xhtml · [C26.cfFitDefect](C26.lean#L15614)

```lean
theorem cfFitDefect (G : X →ₗ[ℝ] X) {κ : ℝ} (pos : 0 < κ)
    (curve : ∀ x, κ*‖x‖^2 ≤ ⟪x,G x⟫_ℝ) (g h : X) :
    ‖h‖ ≤ (‖g‖+‖G h-g‖)/κ
```


## Theorem 24.6 · A budget split between solver and sketch.

Under the hypotheses of Theorem 24.5 let U be an isometry, and let the original residual e be perpendicular to its image. Suppose the tilt is at most α‖e‖ in norm and the equation residual at most β‖e‖. For α,β ≥ 0, the full squared loss is at most (1+((α+β)/κ)²)‖e‖².

Checked inline · 24. Two tolerances for least squares · PDF code p. 197 · EPUB c24.xhtml · [C26.cfFitSplit](C26.lean#L15638)

```lean
theorem cfFitSplit (U : X →ₗᵢ[ℝ] Y) (e : Y)
    (perp : ∀ x, ⟪U x,e⟫_ℝ = 0)
    (G : X →ₗ[ℝ] X) {κ : ℝ} (pos : 0 < κ)
    (curve : ∀ x, κ*‖x‖^2 ≤ ⟪x,G x⟫_ℝ) (g h : X)
    {α β : ℝ} (_ha : 0 ≤ α) (_hb : 0 ≤ β)
    (tilt : ‖g‖ ≤ α*‖e‖) (defect : ‖G h-g‖ ≤ β*‖e‖) :
    ‖U h-e‖^2 ≤ (1+((α+β)/κ)^2)*‖e‖^2
```

- Checked inside [C26.cfFitSplit / bound](C26.lean#L15645) · `: ‖h‖ ≤ ((α+β)/κ)*‖e‖`
- Checked inside [C26.cfFitSplit / hs](C26.lean#L15649) · `:= pow_le_pow_left₀ (norm_nonneg _) bound 2`

## Example 24.7 · The constant is attained.

In a single coefficient dimension take G to be multiplication by κ > 0. For a nonnegative tilt g and a prescribed error ρ ≥ 0, there exists h with |κh−g| = ρ and |h| = (|g|+ρ)/κ.

Checked inline · 24. Two tolerances for least squares · PDF code p. 197 · EPUB c24.xhtml · [C26.cfFitAttain](C26.lean#L15661)

```lean
theorem cfFitAttain {κ g ρ : ℝ} (pos : 0 < κ)
    (hg : 0 ≤ g) (hr : 0 ≤ ρ) :
    ∃ h : ℝ, |κ*h-g| = ρ ∧ |h| = (|g|+ρ)/κ
```


## Exercise 24.8 · A one percent allowance. ★★

Suppose κ = 1/2 and the sketch uses α = 3/100. What is the largest nonnegative β for which Theorem 24.6 certifies a squared loss factor at most 101/100? Would allocating β = 3/100 still certify this target?

Checked inline · 24. Two tolerances for least squares · PDF code p. 197 · EPUB c24.xhtml · [C26.cfFitOnePercent](C26.lean#L15679)

```lean
theorem cfFitOnePercent (β : ℝ) (hb : 0 ≤ β) :
    (1+((3/100+β)/(1/2))^2 ≤ 101/100 ↔ β ≤ 1/50) ∧
    ((3/100+3/100)/(1/2) : ℝ)^2 = 9/625 ∧
    (1/100 : ℝ) < 9/625
```


## Proposition 25.1 · Designing for a condition number.

To guarantee a condition number for B of at most K by this bound, it suffices that ε ≤ (K²−1)/(K²+1). Under the stated estimate these tests are equivalent after clearing the positive denominators.

Checked inline · 25. A sketch as a change of coordinates · PDF code p. 198 · EPUB c25.xhtml · [C26.rsCondition](C26.lean#L15711)

```lean
theorem rsCondition (h d M : Int) :
    d+h ≤ M*(d-h) ↔ (M+1)*h ≤ (M-1)*d
```


## Exercise 25.2 · Two distortions. ★★

Compare ε equal to three fifths with ε equal to one third. Determine the smallest certified integer bound for the condition number of H in each case, and say what this implies for B.

Checked inline · 25. A sketch as a change of coordinates · PDF code p. 198 · EPUB c25.xhtml · [C26.rsConditionTargets](C26.lean#L15725)

```lean
theorem rsConditionTargets (M : Nat) :
    (5+3 ≤ M*(5-3) ↔ 4 ≤ M) ∧
    (3+1 ≤ M*(3-1) ↔ 2 ≤ M)
```


## Lemma 25.3 · The adjoint order in two dimensions.

Let R have rows (1,t) and (0,1). For a row (a,b) of A and a vector (x,y), applying the row after the triangular solve equals applying the transformed row directly.

Checked inline · 25. A sketch as a change of coordinates · PDF code p. 199 · EPUB c25.xhtml · [C26.rsRightSolve](C26.lean#L15742)

```lean
theorem rsRightSolve (t a b x y : Int) :
    a*(x-t*y)+b*y = a*x+(b-a*t)*y
```


## Exercise 25.4 · Reusing a factor. ★

A setup costs 120 time units. Each transformed solve costs 15 and a direct alternative costs 39 per response. At how many responses is the setup strictly profitable? State the assumption on the design.

Checked inline · 25. A sketch as a change of coordinates · PDF code p. 199 · EPUB c25.xhtml · [C26.rsAmortize](C26.lean#L15759)

```lean
theorem rsAmortize (m : Nat) :
    120+15*m < 39*m ↔ 6 ≤ m
```


## Lemma 26.1 · Equioscillation.

For positive a ≤ c, after clearing the denominator a+c the two optimal endpoint multipliers are c−a and a−c. A trial step whose cleared endpoint magnitudes are both at most this radius must equal the balancing step.

Checked inline · 26. Refinement with the true residual · PDF code p. 200 · EPUB c26.xhtml · [C26.rsBalance](C26.lean#L15791)

```lean
theorem rsBalance (a c D w h : Int)
    (p : c*(D-w*a) ≤ c*h) (q : a*(w*c-D) ≤ a*h) :
    D*(c-a) ≤ (a+c)*h
```


## Exercise 26.2 · The undamped correction. ★★★

With ω equal to one, derive the worst contraction factor as a function of ε. At which distortion does the bound cease to guarantee strict contraction? Construct a scalar example showing the boundary can occur.

Checked inline · 26. Refinement with the true residual · PDF code p. 200 · EPUB c26.xhtml · [C26.rsUndamped](C26.lean#L15809)

```lean
theorem rsUndamped (h d : Nat) (u : h < d) :
    (h < d-h ↔ 2*h < d) ∧ (1-2 : Int) = -1
```


## Proposition 26.3 · A geometric certificate.

Suppose the initial error is at most E, and every certified output error times m is bounded by the preceding error. After k steps the error times m raised to k is at most E.

Checked inline · 26. Refinement with the true residual · PDF code p. 201 · EPUB c26.xhtml · [C26.rsGeometric](C26.lean#L15845)

```lean
theorem rsGeometric (x : Nat → Nat) (m E : Nat) (h : x 0 ≤ E)
    (d : ∀ k, m*x (k+1) ≤ x k) (k : Nat) : m^k*x k ≤ E
```


## Exercise 26.4 · Norm versus objective. ★★

With ε equal to one third and the optimal constant step, determine the first iteration at which the bound certifies a reduction by a million in the excess over the minimum squared loss. Does the same count suffice for a millionfold reduction of the fitted error norm?

Checked inline · 26. Refinement with the true residual · PDF code p. 201 · EPUB c26.xhtml · [C26.rsPrecision](C26.lean#L15862)

```lean
theorem rsPrecision :
    9^6 < 1000000 ∧ 1000000 ≤ 9^7 ∧
    3^12 < 1000000 ∧ 1000000 ≤ 3^13
```


## Proposition 27.1 · Contract the excess.

In integer units take a contraction factor one third and a noise budget two thirds of F. The excess of the new error over F, capped below by zero, times three is bounded by the previous capped excess.

Checked inline · 27. What a small computed residual certifies · PDF code p. 202 · EPUB c27.xhtml · [C26.rsPlateau](C26.lean#L15885)

```lean
theorem rsPlateau (v w F : Nat) (h : 3*w ≤ v+2*F) :
    3*(w-F) ≤ v-F
```


## Exercise 27.2 · A safe stop. ★★

Suppose a is at least one half. The computed gradient norm is three units and its evaluation error is at most one. Can one certify squared fitted error at most thirty? What if the error bound drops to one half?

Checked inline · 27. What a small computed residual certifies · PDF code p. 202 · EPUB c27.xhtml · [C26.rsStop](C26.lean#L15905)

```lean
theorem rsStop :
    30 < 2*(3+1)^2 ∧ 2*7^2 ≤ 30*4
```


## Lemma 27.3 · Relative stopping test.

If J equals the optimal value O plus D, and D is at most U while J is at least L, the cleared comparison 101U ≤ L guarantees 100D ≤ O.

Checked inline · 27. What a small computed residual certifies · PDF code p. 203 · EPUB c27.xhtml · [C26.rsRelativeStop](C26.lean#L15931)

```lean
theorem rsRelativeStop (J O D U L : Nat)
    (h : J = O+D) (u : D ≤ U) (l : L ≤ J)
    (e : 101*U ≤ L) : 100*D ≤ O
```


## Exercise 27.4 · A residual that drifts. ★★

Suppose exact scalar residual updates subtract a correction c, while stored updates subtract the same c and introduce an additive perturbation h. Show how the discrepancy evolves and decide whether a fixed positive h can accumulate even if the exact residual stays fixed.

Checked inline · 27. What a small computed residual certifies · PDF code p. 203 · EPUB c27.xhtml · [C26.rsDrift](C26.lean#L15948)

```lean
theorem rsDrift (saved actual c h : Int) :
    (saved-c+h)-(actual-c) = saved-actual+h
```


## Lemma 28.1 · The direction of monotonicity.

A squared singular value t contributes t/(t+λ) to a quantity studied below. Increasing λ from a to b with 0 < a ≤ b decreases this fraction. Determine when equality can occur.

Checked inline · 28. Leverage at a chosen resolution · PDF code p. 204 · EPUB c28.xhtml · [C26.rsShrink](C26.lean#L15974)

```lean
theorem rsShrink (t a b : Nat) (h : a ≤ b) :
    t*(t+a) ≤ t*(t+b) ∧
    (t*(t+a) = t*(t+b) ↔ t = 0 ∨ a = b)
```

- Checked inside [C26.rsShrink / ht](C26.lean#L15981) · `: 0 < t`
- Checked inside [C26.rsShrink / e](C26.lean#L15984) · `:= Nat.eq_of_mul_eq_mul_left ht k`
- Checked inside [C26.rsShrink / e](C26.lean#L15987) · `: a = b`

## Exercise 28.2 · A direction made cheap to ignore. ★★

Revisit Chapter 16 with one solitary observation, 100 ordinary observations, first-column entry 1/10 and all nonzero second-column entries one. Set λ equal to one. Compare the ridge score of the solitary row with that of a single ordinary row.

Checked inline · 28. Leverage at a chosen resolution · PDF code p. 205 · EPUB c28.xhtml · [C26.rsRidgePair](C26.lean#L16004)

```lean
theorem rsRidgePair :
    (100+1)*1 = 101 ∧ (100+1)*100 = 101*100 ∧
    1+100 = 101
```


## Proposition 28.3 · A local ceiling.

Suppose the unregularized energy is at least the measured row energy h, and h ≤ tc with t an upper bound on squared row norm and c the squared coefficient norm. Show that the regularized fraction cannot exceed t/(t+λ).

Checked inline · 28. Leverage at a chosen resolution · PDF code p. 205 · EPUB c28.xhtml · [C26.rsCeiling](C26.lean#L16023)

```lean
theorem rsCeiling (h D c t l : Nat) (a : h ≤ D) (b : h ≤ t*c) :
    h*(t+l) ≤ t*(D+l*c)
```

- Checked inside [C26.rsCeiling / z](C26.lean#L16026) · `:= Nat.mul_le_mul_right l b`

## Exercise 28.4 · A row of many copies. ★★

For m identical scalar rows of value one and penalty λ, find the total ridge leverage of the data and the leverage of the single added penalty row.

Checked inline · 28. Leverage at a chosen resolution · PDF code p. 205 · EPUB c28.xhtml · [C26.rsPenalty](C26.lean#L16039)

```lean
theorem rsPenalty (m p q : Nat) :
    m*q+p = p+q*m
```


## Lemma 29.1 · A coarse tail estimate.

Suppose the scale λ is represented indirectly by a positive estimate E of T and λ=E/k. If E is at least half the true T then the bound becomes D ≤ 3k.

Checked inline · 29. An effective dimension for sampling · PDF code p. 206 · EPUB c29.xhtml · [C26.rsTailScale](C26.lean#L16061)

```lean
theorem rsTailScale (E T k : Nat) (h : T ≤ 2*E) :
    k*E+k*T ≤ 3*k*E
```

- Checked inside [C26.rsTailScale / a](C26.lean#L16063) · `:= Nat.mul_le_mul_left k h`

## Proposition 29.2 · A penalty does not cancel from a relative error.

If the sampled regularized energy lies within one quarter of the original regularized energy then the absolute data error times four is at most the sum of the data energy and the penalty.

Checked inline · 29. An effective dimension for sampling · PDF code p. 207 · EPUB c29.xhtml · [C26.rsPenaltyError](C26.lean#L16082)

```lean
theorem rsPenaltyError (f g p : Int)
    (l : 3*(f+p) ≤ 4*(g+p)) (u : 4*(g+p) ≤ 5*(f+p)) :
    4*(f-g) ≤ f+p ∧ 4*(g-f) ≤ f+p
```


## Exercise 29.3 · A hidden large error. ★★★

Give a nonnegative scalar example where a sampled energy vanishes and the regularized comparison with distortion one quarter still holds. Find the smallest penalty relative to the nonzero original energy permitting this.

Checked inline · 29. An effective dimension for sampling · PDF code p. 207 · EPUB c29.xhtml · [C26.rsHidden](C26.lean#L16096)

```lean
theorem rsHidden (f p : Nat) :
    (3*(f+p) ≤ 4*p ∧ 4*p ≤ 5*(f+p)) ↔ 3*f ≤ p
```


## Exercise 29.4 · A one-sided regularization path. ★★★

A certificate controls both signs of the data discrepancy at penalty p. Transfer the guarantee to a larger penalty q with the same tolerance. Why can the direction not be reversed?

Checked inline · 29. An effective dimension for sampling · PDF code p. 207 · EPUB c29.xhtml · [C26.rsPath](C26.lean#L16112)

```lean
theorem rsPath (f g p q : Int) (a : p ≤ q)
    (h : 4*(g-f) ≤ f+p) (e : 4*(f-g) ≤ f+p) :
    4*(g-f) ≤ f+q ∧ 4*(f-g) ≤ f+q
```


## Lemma 30.1 · Exchanging captured mass.

Two weights x and y are attached to values a ≥ b. Moving h from y to x increases the captured sum by h(a−b). For h nonnegative this is nonnegative.

Checked inline · 30. From one direction to a projection cost · PDF code p. 208 · EPUB c30.xhtml · [C26.rsExchange](C26.lean#L16131)

```lean
theorem rsExchange (a b x y h : Int) (p : b ≤ a) (q : 0 ≤ h) :
    a*x+b*y ≤ a*(x+h)+b*(y-h)
```

- Checked inside [C26.rsExchange / e](C26.lean#L16133) · `:= Int.mul_le_mul_of_nonneg_right p q`

## Exercise 30.2 · Two poor estimates on one instance. ★★

Let k equal one, d equal 101, the top squared singular value equal 10000 and the remaining hundred values each equal one. At λ = T/k and the optimal P, compare the two bounds after removing the common factor ε.

Checked inline · 30. From one direction to a projection cost · PDF code p. 208 · EPUB c30.xhtml · [C26.rsTwoCosts](C26.lean#L16153)

```lean
theorem rsTwoCosts :
    100 + 100*(101-1) = 101*100 ∧
    10000+100*1 = 101*100
```


## Proposition 30.3 · Allowance for an inexact search.

Suppose a candidate has sampled cost at most the sampled cost of P⋆ plus η. With α = 1/40 and hence ε = 1/10, the above assumptions give nine times its true cost at most eleven times T plus ten times η.

Checked inline · 30. From one direction to a projection cost · PDF code p. 209 · EPUB c30.xhtml · [C26.rsOffset](C26.lean#L16190)

```lean
theorem rsOffset (f g t u c e : Int)
    (a : 9*f ≤ 10*(g+c)) (b : g ≤ u+e)
    (d : 10*(u+c) ≤ 11*t) :
    9*f ≤ 11*t+10*e
```


## Exercise 30.4 · A selection trap. ★★★

Two candidates have true costs 1 and 100. Their sampled costs are 2 and 1 respectively. Find separate corrections making both corrected costs exact. Show that no single correction even gives ten percent accuracy for both.

Checked inline · 30. From one direction to a projection cost · PDF code p. 209 · EPUB c30.xhtml · [C26.rsSelectionTrap](C26.lean#L16205)

```lean
theorem rsSelectionTrap (z : Int) :
    2+(-1 : Int) = 1 ∧ 1+(99 : Int) = 100 ∧
    ¬ (900 ≤ 10+z ∧ 20+z ≤ 11)
```


## Lemma 31.1 · No hidden coefficient error.

If the sum of the projection error and a list of nonnegative coefficient errors equals the projection error, every listed coefficient error is zero.

Checked inline · 31. Finding the range before finding the factors · PDF code p. 210 · EPUB c31.xhtml · [C26.rfNoSlack](C26.lean#L16247)

```lean
theorem rfNoSlack (xs : List Nat) (e : Nat)
    (h : e + rfEnergy xs = e) : ∀ x ∈ xs, x = 0
```


## Exercise 31.2 · A second spectral minimizer. ★★★

Let A be diagonal with entries three and two. Restrict the approximation to have columns in the first coordinate line. Exhibit two distinct diagonal minimizers for the spectral norm and compare their squared Frobenius errors.

Checked inline · 31. Finding the range before finding the factors · PDF code p. 211 · EPUB c31.xhtml · [C26.rfNonunique](C26.lean#L16267)

```lean
theorem rfNonunique :
    max 0 2 = max 1 2 ∧ 0^2+2^2 < 1^2+2^2
```


## Proposition 31.3 · The storage threshold.

Suppose n = r+a and d = r+b. The two factors take strictly less space than the original exactly when ab exceeds r squared.

Checked inline · 31. Finding the range before finding the factors · PDF code p. 211 · EPUB c31.xhtml · [C26.rfStorage](C26.lean#L16295)

```lean
theorem rfStorage (r a b : Nat) :
    r*((r+a)+(r+b)) < (r+a)*(r+b) ↔ r*r < a*b
```


## Exercise 31.4 · The last useful width. ★★

For a matrix with 120 rows and 80 columns determine the largest integer width giving a strict saving in this storage model. What if the target is forty and the extra width is eight?

Checked inline · 31. Finding the range before finding the factors · PDF code p. 211 · EPUB c31.xhtml · [C26.rfLastWidth](C26.lean#L16309)

```lean
theorem rfLastWidth (r : Nat) :
    (r*(120+80) < 120*80 ↔ r ≤ 47) ∧
    (40+8)*(120+80) = 120*80
```


## Lemma 32.1 · Cancellation before norm bounds.

In one leading coordinate and one tail coordinate, a trial map whose leading action is the identity leaves only the weighted tail discrepancy.

Checked inline · 32. A graph inside the sampled space · PDF code p. 212 · EPUB c32.xhtml · [C26.rfTrialResidual](C26.lean#L16340)

```lean
theorem rfTrialResidual (s t h z a b : Int) (e : h = 1) :
    rfTrial s t h z a b = (0,t*(b-z*a))
```


## Proposition 32.2 · A cheap relative guarantee.

Given a squared optimal tail T and a certified leakage bound D, suppose the error e satisfies e ≤ T+D and vD ≤ uT with v positive. Then ve ≤ (v+u)T.

Checked inline · 32. A graph inside the sampled space · PDF code p. 213 · EPUB c32.xhtml · [C26.rfTransfer](C26.lean#L16358)

```lean
theorem rfTransfer (e t d u v : Nat) (h : e ≤ t+d)
    (b : v*d ≤ u*t) : v*e ≤ (v+u)*t
```

- Checked inside [C26.rfTransfer / q](C26.lean#L16360) · `:= Nat.mul_le_mul_left v h`

## Exercise 32.3 · A tilted line. ★★★

Let A have diagonal (4,1) and Ω be the column (1,2). Compute the deterministic squared bound and the actual squared Frobenius projection error. Use only integers after clearing the common denominator.

Checked inline · 32. A graph inside the sampled space · PDF code p. 213 · EPUB c32.xhtml · [C26.rfTilted](C26.lean#L16374)

```lean
theorem rfTilted :
    let a := 2^2+4^2
    8^2+4^2 = 4*a ∧ 4*a < (1+2^2)*a
```


## Exercise 32.4 · A missing leading coordinate. ★★★

For diagonal entries s and t with s larger, take Ω equal to the second coordinate vector. Show that the squared error to squared optimal tail ratio can exceed any fixed positive integer B even when the sampled column is perfectly conditioned on its own span.

Checked inline · 32. A graph inside the sampled space · PDF code p. 213 · EPUB c32.xhtml · [C26.rfMissLeading](C26.lean#L16388)

```lean
theorem rfMissLeading (B : Nat) : B < (B+1)^2
```


## Lemma 33.1 · The dimension that controls the pole.

After removing the span of the other k−1 independent rows from k+p coordinates, the remaining dimension exceeds two exactly when p exceeds one.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 214 · EPUB c33.xhtml · [C26.rfReciprocal](C26.lean#L16415)

```lean
theorem rfReciprocal (k p : Nat) (h : 0 < k) :
    rfComplementDim k p = p+1 ∧
    (2 < rfComplementDim k p ↔ 1 < p)
```


## Proposition 33.2 · Budget conversion.

For integer k, p with p at least two, a sufficient condition for a squared error factor at most 1+1/m, where m is positive, is p ≥ mk+1. It is necessary for this particular bound.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 214 · EPUB c33.xhtml · [C26.rfWidth](C26.lean#L16435)

```lean
theorem rfWidth (m k p : Nat) (hp : 2 ≤ p) :
    m*((p-1)+k) ≤ (m+1)*(p-1) ↔ m*k+1 ≤ p
```


## Exercise 33.3 · Expected norm or squared norm? ★★

With k = 12 and p = 10, certify an expected Frobenius norm at most eight fifths of the optimal tail norm. Can the same numerical factor be certified for its square by this estimate?

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 214 · EPUB c33.xhtml · [C26.rfTwoScales](C26.lean#L16449)

```lean
theorem rfTwoScales :
    21*5^2 ≤ 8^2*9 ∧ 21*5 > 8*9
```


## Exercise 33.4 · Cost of a conditioning failure. ★★

Suppose a researcher discards all trials with residual energy above five times the certified expected upper bound. How small is the chance that four independent trials all fail this test when the bound is positive?

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 215 · EPUB c33.xhtml · [C26.rfRepeated](C26.lean#L16462)

```lean
theorem rfRepeated (x y : Nat) (h : 5*x ≤ y) :
    625*x^4 ≤ y^4
```


## Lemma 33.5 · The area of one slice.

For positive x the kernel exp((1−t)x/2) is integrable over t greater than one, with integral twice the reciprocal of x.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 215 · EPUB c33.xhtml · [C26.rfSlice](C26.lean#L16479)

```lean
theorem rfSlice (x : ℝ) (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => Real.exp ((1-t)/2*x))
      (Set.Ioi 1) ∧
    (∫ t : ℝ in Set.Ioi 1, Real.exp ((1-t)/2*x)) =
      2 * x⁻¹
```

- Checked inside [C26.rfSlice / ha](C26.lean#L16484) · `: -x/2 < 0`
- Checked inside [C26.rfSlice / split](C26.lean#L16485) · `(t : ℝ) : Real.exp ((1-t)/2*x) = Real.exp (x/2) * Real.exp ((-x/2)*t)`

## Lemma 33.6 · A nonempty Gaussian row misses zero.

A sum of squares with at least one standard Gaussian coordinate and all other entries real is positive almost surely. Independence is unnecessary here.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 215 · EPUB c33.xhtml · [C26.rfPositive](C26.lean#L16505)

```lean
theorem rfPositive {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : Nat} (Z : Fin n → Ω → ℝ)
    (j : Fin n) (law : HasLaw (Z j) (gaussianReal 0 1) μ) :
    ∀ᵐ ω ∂μ, 0 < (∑ i, (fun a => (Z i a)^2)) ω
```

- Checked inside [C26.rfPositive / hz](C26.lean#L16509) · `: ∀ᵐ ω ∂μ, Z j ω ≠ 0`

## Proposition 33.7 · The other slice.

Fix t greater than one. Replace x by the sum of n independent standard Gaussian squares. The kernel now has expectation t raised to the power −n/2.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 215 · EPUB c33.xhtml · [C26.rfLaplace](C26.lean#L16530)

```lean
theorem rfLaplace {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : Nat} (Z : Fin n → Ω → ℝ)
    (meas : ∀ i, Measurable (Z i)) (ind : iIndepFun Z μ)
    (law : ∀ i, HasLaw (Z i) (gaussianReal 0 1) μ)
    (t : ℝ) (ht : 1 < t) :
    let X := ∑ i, (fun ω => (Z i ω)^2)
    Integrable (fun ω => Real.exp ((1-t)/2*X ω)) μ ∧
    (∫ ω, Real.exp ((1-t)/2*X ω) ∂μ) =
      t ^ (-(n : ℝ)/2)
```

- Checked inside [C26.rfLaplace / h](C26.lean#L16540) · `:= cfIndependentSquares Z meas ind law ((1-t)/2) (by linarith)`
- Checked inside [C26.rfLaplace / ht0](C26.lean#L16544) · `: 0 ≤ t`

## Theorem 33.8 · Exact threshold and reciprocal moment.

Let X be the sum of n independent standard Gaussian squares, with n positive. The reciprocal is integrable if and only if n exceeds two. In that case its expectation is 1/(n−2).

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 216 · EPUB c33.xhtml · [C26.rfMoment](C26.lean#L16560)

```lean
theorem rfMoment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : Nat} (hn : 0 < n)
    (Z : Fin n → Ω → ℝ) (meas : ∀ i, Measurable (Z i))
    (ind : iIndepFun Z μ)
    (law : ∀ i, HasLaw (Z i) (gaussianReal 0 1) μ) :
    let X := ∑ i, (fun ω => (Z i ω)^2)
    (Integrable (fun ω => (X ω)⁻¹) μ ↔ 2 < n) ∧
    (2 < n → (∫ ω, (X ω)⁻¹ ∂μ) = ((n : ℝ)-2)⁻¹)
```

- Checked inside [C26.rfMoment / mx](C26.lean#L16573) · `: Measurable X`
- Checked inside [C26.rfMoment / e](C26.lean#L16574) · `: X = fun ω => ∑ i, Z i ω ^ 2`
- Checked inside [C26.rfMoment / mk](C26.lean#L16579) · `: AEStronglyMeasurable K (μ.prod ν)`
- Checked inside [C26.rfMoment / norm](C26.lean#L16581) · `(p : Ω × ℝ) : ‖K p‖ = K p`
- Checked inside [C26.rfMoment / slices](C26.lean#L16583) · `: ∀ᵐ ω ∂μ, Integrable (fun t => K (ω,t)) ν ∧ (∫ t, K (ω,t) ∂ν) = 2 * (X ω)⁻¹`
- Checked inside [C26.rfMoment / means](C26.lean#L16588) · `: ∀ᵐ t ∂ν, Integrable (fun ω => K (ω,t)) μ ∧ (∫ ω, K (ω,t) ∂μ) = t ^ a`
- Checked inside [C26.rfMoment / left](C26.lean#L16593) · `: Integrable K (μ.prod ν) ↔ Integrable (fun ω => (X ω)⁻¹) μ`
- Checked inside [C26.rfMoment / right](C26.lean#L16601) · `: Integrable K (μ.prod ν) ↔ a < -1`
- Checked inside [C26.rfMoment / crit](C26.lean#L16607) · `: a < -1 ↔ 2 < n`
- Checked inside [C26.rfMoment / ha](C26.lean#L16613) · `:= crit.mpr h`
- Checked inside [C26.rfMoment / hk](C26.lean#L16614) · `:= right.mpr ha`
- Checked inside [C26.rfMoment / iden](C26.lean#L16615) · `: 2 * (∫ ω, (X ω)⁻¹ ∂μ) = -1/(a+1)`
- Checked inside [C26.rfMoment / h2](C26.lean#L16626) · `: (n : ℝ) - 2 ≠ 0`
- Checked inside [C26.rfMoment / h1](C26.lean#L16629) · `: a + 1 ≠ 0`

## Lemma 33.9 · All the coordinates at once.

Express a standard Gaussian vector in any fixed orthonormal basis. Its coordinates have the product of the standard normal laws, including when the index set is empty.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 217 · EPUB c33.xhtml · [C26.rfTuple](C26.lean#L16652)

```lean
theorem rfTuple {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E)
    (Y : Ω → E) (law : HasLaw Y (stdGaussian E) μ) :
    HasLaw (fun ω i => b.repr (Y ω) i)
      (Measure.pi fun _ : ι => gaussianReal 0 1) μ
```

- Checked inside [C26.rfTuple / rot](C26.lean#L16658) · `: MeasurePreserving b.repr (stdGaussian E) (stdGaussian (EuclideanSpace ℝ ι))`
- Checked inside [C26.rfTuple / forget](C26.lean#L16661) · `: MeasurePreserving V (stdGaussian (EuclideanSpace ℝ ι)) (Measure.pi fun _ : ι => gaussianReal 0 1)`

## Theorem 33.10 · Reciprocal squared length in an inner product space.

Suppose a measurable vector Y has standard Gaussian law in a space of positive dimension n. Its squared length is positive almost surely. The reciprocal is integrable exactly for n greater than two and then has mean 1/(n−2).

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 217 · EPUB c33.xhtml · [C26.rfLength](C26.lean#L16679)

```lean
theorem rfLength (Y : Ω → E) (my : Measurable Y)
    (law : HasLaw Y (stdGaussian E) μ)
    (hn : 0 < Module.finrank ℝ E) :
    let n := Module.finrank ℝ E
    (∀ᵐ ω ∂μ, 0 < ‖Y ω‖^2) ∧
    (Integrable (fun ω => (‖Y ω‖^2)⁻¹) μ ↔ 2 < n) ∧
    (2 < n → (∫ ω, (‖Y ω‖^2)⁻¹ ∂μ) =
      ((n : ℝ)-2)⁻¹)
```

- Checked inside [C26.rfLength / joint](C26.lean#L16691) · `:= rfTuple b Y law`
- Checked inside [C26.rfLength / mz](C26.lean#L16694) · `(i : Fin n) : Measurable (Z i)`
- Checked inside [C26.rfLength / hz](C26.lean#L16697) · `(i : Fin n) : HasLaw (Z i) (gaussianReal 0 1) μ`
- Checked inside [C26.rfLength / ind](C26.lean#L16699) · `: iIndepFun Z μ`
- Checked inside [C26.rfLength / sq](C26.lean#L16704) · `: (∑ i, (fun ω => (Z i ω)^2)) = fun ω => ‖Y ω‖^2`
- Checked inside [C26.rfLength / hp](C26.lean#L16709) · `:= rfPositive Z ⟨0, hn⟩ (hz _)`
- Checked inside [C26.rfLength / he](C26.lean#L16710) · `:= rfMoment hn Z mz ind hz`

## Lemma 33.11 · The law inside a fixed subspace.

The orthogonal projection of a standard Gaussian vector onto a fixed subspace S has standard Gaussian law on S.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 218 · EPUB c33.xhtml · [C26.rfProjectLaw](C26.lean#L16721)

```lean
theorem rfProjectLaw (S : Submodule ℝ E) :
    MeasurePreserving S.orthogonalProjectionOnto
      (stdGaussian E) (stdGaussian S)
```

- Checked inside [C26.rfProjectLaw / h](C26.lean#L16724) · `:= S.orthogonalProjectionOnto.continuous.measurable`

## Exercise 33.12 · Test the oversampling rule. ★★

A fixed subspace has dimension p+1. For a standard Gaussian draw, find precisely when the inverse squared length of its projection is integrable, and find its mean in that case.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 218 · EPUB c33.xhtml · [C26.rfProjected](C26.lean#L16744)

```lean
theorem rfProjected (S : Submodule ℝ E)
    (p : Nat) (dim : Module.finrank ℝ S = p+1) :
    let Q := fun x : E => ‖S.orthogonalProjectionOnto x‖^2
    (∀ᵐ x ∂stdGaussian E, 0 < Q x) ∧
    (Integrable (fun x => (Q x)⁻¹) (stdGaussian E) ↔ 1 < p) ∧
    (1 < p → (∫ x, (Q x)⁻¹ ∂stdGaussian E) =
      ((p : ℝ)-1)⁻¹)
```

- Checked inside [C26.rfProjected / h](C26.lean#L16752) · `:= rfLength S.orthogonalProjectionOnto (rfProjectLaw S).measurable (rfProjectLaw S).hasLaw (by omega)`

## Lemma 33.13 · Remove any specified row.

Consider n+1 independent draws from the standard Gaussian law. Putting the other n draws in their inherited order first and the specified row last gives the product of those two laws.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 218 · EPUB c33.xhtml · [C26.rfSplit](C26.lean#L16779)

```lean
omit [BorelSpace E] in
theorem rfSplit {n : Nat} (j : Fin (n+1)) :
    let γ := stdGaussian E
    MeasurePreserving
      (fun z : Fin (n+1) → E =>
        ((fun i => z (j.succAbove i)), z j))
      (Measure.pi fun _ => γ)
      ((Measure.pi fun _ : Fin n => γ).prod γ)
```


## Theorem 33.14 · Full row rank almost surely.

In dimension d, a tuple of n independent standard Gaussian draws is linearly independent almost surely whenever n is at most d.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 219 · EPUB c33.xhtml · [C26.rfFull](C26.lean#L16800)

```lean
theorem rfFull (n : Nat) (room : n ≤ Module.finrank ℝ E) :
    ∀ᵐ z ∂Measure.pi (fun _ : Fin n => stdGaussian E),
      LinearIndependent ℝ z
```

- Checked inside [C26.rfFull / cont](C26.lean#L16808) · `: Continuous U`
- Checked inside [C26.rfFull / op](C26.lean#L16816) · `: IsOpen {v : Fin (n+1) → E | LinearIndependent ℝ v}`
- Checked inside [C26.rfFull / joint](C26.lean#L16821) · `: ∀ᵐ p ∂ν.prod γ, LinearIndependent ℝ (U p)`
- Checked inside [C26.rfFull / dim](C26.lean#L16826) · `: Module.finrank ℝ S = n`
- Checked inside [C26.rfFull / total](C26.lean#L16828) · `:= S.finrank_add_finrank_orthogonal`
- Checked inside [C26.rfFull / outside](C26.lean#L16829) · `:= rfProjected S.orthogonal (Module.finrank ℝ E - (n+1)) (by omega)`
- Checked inside [C26.rfFull / zero](C26.lean#L16835) · `: S.orthogonal.orthogonalProjectionOnto x = 0`
- Checked inside [C26.rfFull / split](C26.lean#L16839) · `:= rfSplit (E := E) (0 : Fin (n+1))`

## Lemma 33.15 · A measurable cost even where the rank changes.

The function D is upper semicontinuous in all its inputs. In particular R is measurable.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 219 · EPUB c33.xhtml · [C26.rfCostMeasurable](C26.lean#L16872)

```lean
theorem rfCostMeasurable :
    UpperSemicontinuous (rfDist (E := E) (n := n)) ∧
    Measurable (rfCost (E := E) (n := n))
```

- Checked inside [C26.rfCostMeasurable / up](C26.lean#L16875) · `: UpperSemicontinuous (rfDist (E`
- Checked inside [C26.rfCostMeasurable / hc](C26.lean#L16889) · `: Continuous f`
- Checked inside [C26.rfCostMeasurable / mem](C26.lean#L16890) · `: f ⁻¹' Set.Iio t ∈ nhds a`
- Checked inside [C26.rfCostMeasurable / h](C26.lean#L16894) · `: (∑ i, c i • b.1 i) ∈ Submodule.span ℝ (Set.range b.1)`

## Lemma 33.16 · Freeze the other rows.

Suppose z consists of n linearly independent rows in dimension n+1+p. For a fresh Gaussian row x, D(z,x) is positive almost surely. The cost is integrable exactly for p greater than one and then has mean 1/(p−1). The answer does not depend on the conditioning tuple.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 220 · EPUB c33.xhtml · [C26.rfFrozen](C26.lean#L16908)

```lean
theorem rfFrozen (z : Fin n → E) (hz : LinearIndependent ℝ z)
    (p : Nat) (dim : Module.finrank ℝ E = n+1+p) :
    (∀ᵐ x ∂stdGaussian E, 0 < rfDist (z,x)) ∧
    (Integrable (fun x => rfCost (z,x)) (stdGaussian E) ↔
      1 < p) ∧
    (1 < p → (∫ x, rfCost (z,x) ∂stdGaussian E) =
      ((p : ℝ)-1)⁻¹)
```

- Checked inside [C26.rfFrozen / size](C26.lean#L16916) · `: Module.finrank ℝ S = n`
- Checked inside [C26.rfFrozen / total](C26.lean#L16918) · `:= S.finrank_add_finrank_orthogonal`
- Checked inside [C26.rfFrozen / h](C26.lean#L16919) · `:= rfProjected S.orthogonal p (by omega)`
- Checked inside [C26.rfFrozen / eq](C26.lean#L16920) · `(x : E) : rfDist (z,x) = ‖S.orthogonal.orthogonalProjectionOnto x‖`

## Theorem 33.17 · Average over the other rows.

For n+1 independent standard Gaussian rows in dimension n+1+p, every individual charge is measurable. It is integrable if and only if p exceeds one. In that case its expectation is 1/(p−1).

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 220 · EPUB c33.xhtml · [C26.rfRowAverage](C26.lean#L16959)

```lean
theorem rfRowAverage (j : Fin (n+1)) (p : Nat)
    (dim : Module.finrank ℝ E = n+1+p) :
    let μ := Measure.pi fun _ : Fin (n+1) => stdGaussian E
    Measurable (rfCharge (E := E) j) ∧
    (Integrable (rfCharge j) μ ↔ 1 < p) ∧
    (1 < p → (∫ z, rfCharge j z ∂μ) = ((p : ℝ)-1)⁻¹)
```

- Checked inside [C26.rfRowAverage / mr](C26.lean#L16969) · `: Measurable R`
- Checked inside [C26.rfRowAverage / ae](C26.lean#L16970) · `: ∀ᵐ z ∂ν, LinearIndependent ℝ z`
- Checked inside [C26.rfRowAverage / split](C26.lean#L16972) · `:= rfSplit (E := E) j`
- Checked inside [C26.rfRowAverage / pull](C26.lean#L16973) · `: Integrable (rfCharge j) μ ↔ Integrable R (ν.prod γ)`
- Checked inside [C26.rfRowAverage / each](C26.lean#L16976) · `(h : 1 < p) : (∀ᵐ z ∂ν, Integrable (fun x => R (z,x)) γ) ∧ (fun z => ∫ x, R (z,x) ∂γ) =ᵐ[ν] (fun _ => ((p : ℝ)-1)⁻¹)`
- Checked inside [C26.rfRowAverage / crit](C26.lean#L16982) · `: Integrable R (ν.prod γ) ↔ 1 < p`
- Checked inside [C26.rfRowAverage / pos](C26.lean#L16990) · `(b) : ‖R b‖ = R b`

## Exercise 33.18 · What if the columns are dependent? ★★★

For the sum of all n+1 charges, find the threshold for integrability and its mean when finite. Do we need independence between charges?

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 221 · EPUB c33.xhtml · [C26.rfTotal](C26.lean#L17012)

```lean
theorem rfTotal (n p : Nat)
    (dim : Module.finrank ℝ E = n+1+p) :
    let μ := Measure.pi fun _ : Fin (n+1) => stdGaussian E
    let C := fun z : Fin (n+1) → E => ∑ j, rfCharge j z
    (Integrable C μ ↔ 1 < p) ∧
    (1 < p → (∫ z, C z ∂μ) = ((n : ℝ)+1)/(p-1 : ℝ))
```

- Checked inside [C26.rfTotal / row](C26.lean#L17019) · `:= fun j => rfRowAverage j p dim`
- Checked inside [C26.rfTotal / all](C26.lean#L17020) · `(h : 1 < p) (j : Fin (n+1)) (_ : j ∈ Finset.univ) : Integrable (rfCharge j) μ`
- Checked inside [C26.rfTotal / pos](C26.lean#L17027) · `(j) : 0 ≤ rfCharge j z`

## Lemma 33.19 · The cost is a squared norm.

For every z and x, the squared length of h is R(z,x). If x is outside S then h is perpendicular to S and its inner product with x is one.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 222 · EPUB c33.xhtml · [C26.rfDualCost](C26.lean#L17070)

```lean
theorem rfDualCost (z : Fin n → E) (x : E) :
    let S := Submodule.span ℝ (Set.range z)
    ‖rfDual z x‖^2 = rfCost (z,x) ∧
    (x ∉ S → rfDual z x ∈ S.orthogonal ∧
      ⟪x,rfDual z x⟫_ℝ = 1)
```

- Checked inside [C26.rfDualCost / hw](C26.lean#L17077) · `: w ∈ S.orthogonal`
- Checked inside [C26.rfDualCost / dist](C26.lean#L17079) · `: rfDist (z,x) = ‖w‖`
- Checked inside [C26.rfDualCost / sub](C26.lean#L17084) · `: w = x - S.starProjection x`
- Checked inside [C26.rfDualCost / ne](C26.lean#L17095) · `: w ≠ 0`
- Checked inside [C26.rfDualCost / nz](C26.lean#L17099) · `: ‖w‖^2 ≠ 0`
- Checked inside [C26.rfDualCost / pair](C26.lean#L17100) · `: ⟪x,w⟫_ℝ = ‖w‖^2`
- Checked inside [C26.rfDualCost / hh](C26.lean#L17101) · `: ⟪S.starProjection x,w⟫_ℝ = 0`

## Theorem 33.20 · Exact price of any other solution.

Suppose x lies outside S. For every vector y perpendicular to S with inner product one against x, its squared length is R(z,x) plus the squared length of y−h. Thus h is the unique shortest solution.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 222 · EPUB c33.xhtml · [C26.rfDualMinimum](C26.lean#L17118)

```lean
theorem rfDualMinimum (z : Fin n → E) (x y : E)
    (hx : x ∉ Submodule.span ℝ (Set.range z))
    (hy : y ∈ (Submodule.span ℝ (Set.range z)).orthogonal)
    (unit : ⟪x,y⟫_ℝ = 1) :
    ‖y‖^2 = rfCost (z,x) + ‖y-rfDual z x‖^2 ∧
    rfCost (z,x) ≤ ‖y‖^2 ∧
    (‖y‖^2 = rfCost (z,x) ↔ y = rfDual z x)
```

- Checked inside [C26.rfDualMinimum / perp](C26.lean#L17128) · `: d ∈ S.orthogonal`
- Checked inside [C26.rfDualMinimum / proj](C26.lean#L17129) · `: ⟪S.starProjection x,d⟫_ℝ = 0`
- Checked inside [C26.rfDualMinimum / cross](C26.lean#L17131) · `: ⟪rfDual z x,d⟫_ℝ = 0`
- Checked inside [C26.rfDualMinimum / van](C26.lean#L17132) · `: ⟪x,d⟫_ℝ = 0`
- Checked inside [C26.rfDualMinimum / w](C26.lean#L17135) · `: rfPerp z x = x - S.starProjection x`
- Checked inside [C26.rfDualMinimum / e](C26.lean#L17139) · `:= norm_add_sq_real (rfDual z x) d`

## Lemma 33.21 · Read a residual by polarization.

Fix u. The inner product of u with the residual of x against the rows z equals half the squared distance at x+u minus half the sum of the squared distances at x and at u. The residual and the normalized column depend measurably on the rows and x.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 223 · EPUB c33.xhtml · [C26.rfPerpMeasurable](C26.lean#L17167)

```lean
theorem rfPerpMeasurable :
    (∀ (z : Fin n → E) (x u : E), ⟪u,rfPerp z x⟫_ℝ =
      (rfDist (z,u+x)^2 - rfDist (z,u)^2 - rfDist (z,x)^2)/2) ∧
    Measurable (fun a : (Fin n → E) × E => rfPerp a.1 a.2) ∧
    Measurable (fun a : (Fin n → E) × E => rfDual a.1 a.2)
```

- Checked inside [C26.rfPerpMeasurable / polar](C26.lean#L17172) · `(z : Fin n → E) (x u : E) : ⟪u,rfPerp z x⟫_ℝ = (rfDist (z,u+x)^2 - rfDist (z,u)^2 - rfDist (z,x)^2)/2`
- Checked inside [C26.rfPerpMeasurable / d](C26.lean#L17176) · `(v : E) : rfDist (z,v) = ‖T.starProjection v‖`
- Checked inside [C26.rfPerpMeasurable / fixed](C26.lean#L17181) · `: T.starProjection (T.starProjection x) = T.starProjection x`
- Checked inside [C26.rfPerpMeasurable / md](C26.lean#L17189) · `:= (rfCostMeasurable (E := E) (n := n)).1.measurable`
- Checked inside [C26.rfPerpMeasurable / coord](C26.lean#L17192) · `(i) : Measurable (fun a => b.repr (W a) i)`
- Checked inside [C26.rfPerpMeasurable / m1](C26.lean#L17194) · `:= md.comp (measurable_fst.prodMk (measurable_const.add measurable_snd) : Measurable (fun a : (Fin n → E) × E => (a.1,b i+a.2)))`
- Checked inside [C26.rfPerpMeasurable / m2](C26.lean#L17197) · `:= md.comp (measurable_fst.prodMk measurable_const : Measurable (fun a : (Fin n → E) × E => (a.1,b i)))`
- Checked inside [C26.rfPerpMeasurable / mw](C26.lean#L17201) · `: Measurable W`
- Checked inside [C26.rfPerpMeasurable / eq](C26.lean#L17202) · `: W = fun a => ∑ i, b.repr (W a) i • b i`

## Theorem 33.22 · The unique minimum right inverse.

Suppose the rows are independent in the linear algebra sense. Then H₀ is a right inverse. For every right inverse H, F(H) = F(H₀) + F(H−H₀). In particular H₀ is the unique minimizer.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 223 · EPUB c33.xhtml · [C26.rfBest](C26.lean#L17243)

```lean
theorem rfBest (z : Fin (n+1) → E) (hz : LinearIndependent ℝ z) :
    rfIsRight z (rfInverse z) ∧
    ∀ H, rfIsRight z H →
      rfFrob H = rfFrob (rfInverse z) + rfFrob (H - rfInverse z) ∧
      rfFrob (rfInverse z) ≤ rfFrob H ∧
      (rfFrob H = rfFrob (rfInverse z) ↔ H = rfInverse z)
```

- Checked inside [C26.rfBest / out](C26.lean#L17251) · `(j) : z j ∉ S j`
- Checked inside [C26.rfBest / column](C26.lean#L17257) · `(j)`
- Checked inside [C26.rfBest / one](C26.lean#L17269) · `(j) : ‖H j‖^2 = ‖rfInverse z j‖^2 + ‖H j - rfInverse z j‖^2`
- Checked inside [C26.rfBest / orth](C26.lean#L17271) · `: H j ∈ (S j).orthogonal`
- Checked inside [C26.rfBest / unit](C26.lean#L17281) · `: ⟪z j,H j⟫_ℝ = 1`
- Checked inside [C26.rfBest / opt](C26.lean#L17282) · `:= (rfDualMinimum (row j) (z j) (H j) (out j) orth unit).1`
- Checked inside [C26.rfBest / split](C26.lean#L17286) · `: rfFrob H = rfFrob (rfInverse z) + rfFrob (H - rfInverse z)`
- Checked inside [C26.rfBest / pos](C26.lean#L17291) · `: 0 ≤ rfFrob (H - rfInverse z)`
- Checked inside [C26.rfBest / zero](C26.lean#L17296) · `:= (add_eq_left.mp (split.symm.trans eq))`
- Checked inside [C26.rfBest / bound](C26.lean#L17298) · `: ‖H j - rfInverse z j‖^2 ≤ rfFrob (H - rfInverse z)`
- Checked inside [C26.rfBest / h](C26.lean#L17301) · `:= le_antisymm (bound.trans zero.le) (sq_nonneg ‖H j - rfInverse z j‖)`

## Theorem 33.23 · The inverse moment for the actual experiment.

Take k = n+1 and draw k standard Gaussian rows independently in dimension k+p. The array H₀ is measurable and is the unique minimum right inverse almost surely. Its squared Frobenius norm is integrable precisely when p exceeds one. When finite its expectation is k/(p−1).

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 224 · EPUB c33.xhtml · [C26.rfInverseLaw](C26.lean#L17318)

```lean
theorem rfInverseLaw (n p : Nat)
    (dim : Module.finrank ℝ E = n+1+p) :
    let μ := Measure.pi fun _ : Fin (n+1) => stdGaussian E
    let H := rfInverse (n := n) (E := E)
    Measurable H ∧
    (∀ᵐ z ∂μ, rfIsRight z (H z) ∧
      ∀ V, rfIsRight z V → rfFrob (H z) ≤ rfFrob V ∧
        (rfFrob V = rfFrob (H z) ↔ V = H z)) ∧
    (Integrable (fun z => rfFrob (H z)) μ ↔ 1 < p) ∧
    (1 < p → (∫ z, rfFrob (H z) ∂μ) =
      ((n : ℝ)+1)/(p-1 : ℝ))
```

- Checked inside [C26.rfInverseLaw / split](C26.lean#L17333) · `:= rfSplit (E := E) j`
- Checked inside [C26.rfInverseLaw / md](C26.lean#L17334) · `:= (rfPerpMeasurable (E := E) (n := n)).2.2`
- Checked inside [C26.rfInverseLaw / pull](C26.lean#L17335) · `:= md.comp split.measurable`
- Checked inside [C26.rfInverseLaw / eq](C26.lean#L17339) · `(z : Fin (n+1) → E) : rfFrob (H z) = ∑ j, rfCharge j z`

## Lemma 33.24 · A probe in an arbitrary direction.

For a standard Gaussian row x and any fixed h the square of their inner product is integrable with mean ‖h‖².

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 225 · EPUB c33.xhtml · [C26.rfScalar](C26.lean#L17368)

```lean
theorem rfScalar (h : E) :
    Integrable (fun x => ⟪h,x⟫_ℝ^2) (stdGaussian E) ∧
    (∫ x, ⟪h,x⟫_ℝ^2 ∂stdGaussian E) = ‖h‖^2
```

- Checked inside [C26.rfScalar / sq](C26.lean#L17372) · `:= IsGaussian.memLp_dual (stdGaussian E) L 2 (by simp)`

## Proposition 33.25 · Average the leakage.

For a fixed column array H and a fresh block of independent standard Gaussian rows, the leakage is integrable and has mean T F(H).

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 225 · EPUB c33.xhtml · [C26.rfLeakFixed](C26.lean#L17396)

```lean
theorem rfLeakFixed (s : Fin m → ℝ) (H : Fin (n+1) → E) :
    let ν := Measure.pi fun _ : Fin m => stdGaussian E
    Integrable (rfLeak s H) ν ∧
    (∫ Z, rfLeak s H Z ∂ν) = (∑ i, (s i)^2) * rfFrob H
```

- Checked inside [C26.rfLeakFixed / row](C26.lean#L17403) · `(i : Fin m)`
- Checked inside [C26.rfLeakFixed / each](C26.lean#L17405) · `(i j) : Integrable (f i j) ν`
- Checked inside [C26.rfLeakFixed / mean](C26.lean#L17407) · `(i j) : (∫ Z, f i j Z ∂ν) = ‖H j‖^2`
- Checked inside [C26.rfLeakFixed / part](C26.lean#L17411) · `(i) : Integrable (fun Z => (s i)^2 * ∑ j, f i j Z) ν`

## Theorem 33.26 · The two blocks together.

Give the first block k = n+1 standard Gaussian rows in dimension k+p and the second block m standard Gaussian rows in that dimension, all independent. Use H₀ from the first block in the leakage from the second. The leakage is integrable if and only if T is zero or p exceeds one. When p exceeds one its expectation is Tk/(p−1).

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 226 · EPUB c33.xhtml · [C26.rfLeakLaw](C26.lean#L17441)

```lean
theorem rfLeakLaw (s : Fin m → ℝ) (n p : Nat)
    (dim : Module.finrank ℝ E = n+1+p) :
    let μ := Measure.pi fun _ : Fin (n+1) => stdGaussian E
    let ν := Measure.pi fun _ : Fin m => stdGaussian E
    let T := ∑ i, (s i)^2
    let D := fun b : (Fin (n+1) → E) × (Fin m → E) =>
      rfLeak s (rfInverse b.1) b.2
    (Integrable D (μ.prod ν) ↔ T = 0 ∨ 1 < p) ∧
    (1 < p → (∫ b, D b ∂μ.prod ν) =
      T * (((n : ℝ)+1)/(p-1 : ℝ)))
```

- Checked inside [C26.rfLeakLaw / ih](C26.lean#L17453) · `:= rfInverseLaw n p dim`
- Checked inside [C26.rfLeakLaw / invM](C26.lean#L17454) · `: Measurable (rfInverse (n`
- Checked inside [C26.rfLeakLaw / md](C26.lean#L17455) · `: Measurable D`
- Checked inside [C26.rfLeakLaw / pos](C26.lean#L17465) · `(b) : ‖D b‖ = D b`
- Checked inside [C26.rfLeakLaw / mean](C26.lean#L17470) · `(z) : (∫ Z, D (z,Z) ∂ν) = T * F z`
- Checked inside [C26.rfLeakLaw / slices](C26.lean#L17472) · `: ∀ᵐ z ∂μ, Integrable (fun Z => D (z,Z)) ν`
- Checked inside [C26.rfLeakLaw / crit](C26.lean#L17474) · `: Integrable D (μ.prod ν) ↔ T = 0 ∨ 1 < p`

## Exercise 33.27 · An infinite estimate and a bounded error. ★★★

Take any measurable squared error Q on these same draws. Assume it is nonnegative and at most T plus the leakage. For p greater than one derive the bound in squared Frobenius units. Does divergence of the leakage prevent Q from having finite mean?

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 226 · EPUB c33.xhtml · [C26.rfErrorMean](C26.lean#L17498)

```lean
theorem rfErrorMean (s : Fin m → ℝ) (n p : Nat)
    (dim : Module.finrank ℝ E = n+1+p)
    (Q : (Fin (n+1) → E) × (Fin m → E) → ℝ)
    (mq : Measurable Q) (pos : ∀ b, 0 ≤ Q b) :
    let μ := Measure.pi fun _ : Fin (n+1) => stdGaussian E
    let ν := Measure.pi fun _ : Fin m => stdGaussian E
    let T := ∑ i, (s i)^2
    let D := fun b : (Fin (n+1) → E) × (Fin m → E) =>
      rfLeak s (rfInverse b.1) b.2
    (1 < p → (∀ᵐ b ∂μ.prod ν, Q b ≤ T + D b) →
      Integrable Q (μ.prod ν) ∧
      (∫ b, Q b ∂μ.prod ν) ≤ (1+((n : ℝ)+1)/(p-1 : ℝ))*T) ∧
    (∀ B : ℝ, (∀ b, Q b ≤ B) → Integrable Q (μ.prod ν))
```

- Checked inside [C26.rfErrorMean / norm](C26.lean#L17512) · `(b)`
- Checked inside [C26.rfErrorMean / leakage](C26.lean#L17515) · `:= rfLeakLaw s n p dim`
- Checked inside [C26.rfErrorMean / hd](C26.lean#L17516) · `: Integrable D (μ.prod ν)`
- Checked inside [C26.rfErrorMean / hc](C26.lean#L17517) · `: Integrable (fun _ => T) (μ.prod ν)`
- Checked inside [C26.rfErrorMean / h](C26.lean#L17518) · `: Integrable (fun b => T + D b) (μ.prod ν)`
- Checked inside [C26.rfErrorMean / hq](C26.lean#L17519) · `: Integrable Q (μ.prod ν)`

## Lemma 33.28 · Flatten a table of independent draws.

Suppose each of the entries has probability law ρ. Drawing the rows independently, each from the product law over its entries, gives the product law on pairs of indices when we remove the row grouping. Conversely grouping those pairs into rows recovers the original law.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 227 · EPUB c33.xhtml · [C26.rfFlatten](C26.lean#L17542)

```lean
theorem rfFlatten {A : Type} [MeasurableSpace A]
    (ρ : Measure A) [IsProbabilityMeasure ρ]
    (I J : Type) [Fintype I] [Fintype J] :
    let μ := Measure.pi fun _ : I => Measure.pi fun _ : J => ρ
    let ν := Measure.pi fun _ : I × J => ρ
    let e := MeasurableEquiv.curry I J A
    MeasurePreserving e.symm μ ν ∧ MeasurePreserving e ν μ
```

- Checked inside [C26.rfFlatten / forward](C26.lean#L17550) · `: MeasurePreserving e.symm μ ν`
- Checked inside [C26.rfFlatten / pre](C26.lean#L17553) · `: e.symm ⁻¹' Set.univ.pi s = Set.univ.pi R`

## Lemma 33.29 · Exchange rows and columns.

Transposing a rectangular array of independent samples of law ρ produces independent rows with the expected product law.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 227 · EPUB c33.xhtml · [C26.rfTranspose](C26.lean#L17576)

```lean
theorem rfTranspose {A : Type} [MeasurableSpace A]
    (ρ : Measure A) [IsProbabilityMeasure ρ]
    (I J : Type) [Fintype I] [Fintype J] :
    MeasurePreserving (fun z : I → J → A => fun j i => z i j)
      (Measure.pi fun _ : I => Measure.pi fun _ : J => ρ)
      (Measure.pi fun _ : J => Measure.pi fun _ : I => ρ)
```

- Checked inside [C26.rfTranspose / swap](C26.lean#L17582) · `:= measurePreserving_piCongrLeft (fun _ : I × J => ρ) (Equiv.prodComm J I)`
- Checked inside [C26.rfTranspose / rev](C26.lean#L17584) · `:= MeasurePreserving.symm _ swap`

## Theorem 33.30 · Rotate, transpose and split.

Draw l independent standard Gaussian columns in X. For the fixed basis b, the pair (W,Z) has the product law of two independent row blocks with respectively k and m rows. Each row has standard Gaussian law in l dimensions.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 228 · EPUB c33.xhtml · [C26.rfBlocksLaw](C26.lean#L17618)

```lean
theorem rfBlocksLaw
    (b : OrthonormalBasis (Fin k ⊕ Fin m) ℝ X) (l : Nat) :
    let γ := stdGaussian (EuclideanSpace ℝ (Fin l))
    MeasurePreserving (rfBlocks b (l := l))
      (Measure.pi fun _ : Fin l => stdGaussian X)
      ((Measure.pi fun _ : Fin k => γ).prod
        (Measure.pi fun _ : Fin m => γ))
```

- Checked inside [C26.rfBlocksLaw / one](C26.lean#L17628) · `: MeasurePreserving coord (stdGaussian X) (Measure.pi fun _ : Fin k ⊕ Fin m => ρ)`
- Checked inside [C26.rfBlocksLaw / cols](C26.lean#L17632) · `:= measurePreserving_pi (fun _ : Fin l => stdGaussian X) (fun _ : Fin l => Measure.pi fun _ : Fin k ⊕ Fin m => ρ) (f := fun _ => coord) (fun _ => one)`
- Checked inside [C26.rfBlocksLaw / trans](C26.lean#L17636) · `:= rfTranspose ρ (Fin l) (Fin k ⊕ Fin m)`
- Checked inside [C26.rfBlocksLaw / pack](C26.lean#L17637) · `: MeasurePreserving (fun x : Fin l → ℝ => WithLp.toLp 2 x) (Measure.pi fun _ : Fin l => ρ) γ`
- Checked inside [C26.rfBlocksLaw / rows](C26.lean#L17641) · `:= measurePreserving_pi (fun _ : Fin k ⊕ Fin m => Measure.pi fun _ : Fin l => ρ) (fun _ : Fin k ⊕ Fin m => γ) (f := fun _ => WithLp.toLp 2) (fun _ => pack)`
- Checked inside [C26.rfBlocksLaw / split](C26.lean#L17645) · `:= measurePreserving_sumPiEquivProdPi (fun _ : Fin k ⊕ Fin m => γ)`

## Lemma 33.31 · All the trial vectors belong to the sample.

Given any coefficients h in the l-dimensional Euclidean space, the image under A of the combination of sampled inputs with coefficients h lies in the sample span. Its coefficient on each basis image in the resulting expansion is the inner product of the corresponding coordinate row with h.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 228 · EPUB c33.xhtml · [C26.rfInSpan](C26.lean#L17671)

```lean
theorem rfInSpan (A : X →ₗ[ℝ] Y)
    (b : OrthonormalBasis (Fin (n+1) ⊕ Fin m) ℝ X)
    (Ω : Fin l → X) (h : EuclideanSpace ℝ (Fin l)) :
    let v := ∑ t, h t • Ω t
    A v ∈ Submodule.span ℝ (Set.range fun t => A (Ω t)) ∧
    A v = ∑ i, ⟪rfCoordRow b Ω i,h⟫_ℝ • A (b i)
```

- Checked inside [C26.rfInSpan / eq](C26.lean#L17679) · `: A v = ∑ t, h t • A (Ω t)`
- Checked inside [C26.rfInSpan / read](C26.lean#L17685) · `(i) : b.repr v i = ⟪rfCoordRow b Ω i,h⟫_ℝ`
- Checked inside [C26.rfInSpan / eq](C26.lean#L17694) · `:= congrArg A (b.sum_repr v)`

## Proposition 33.32 · Cancel a leading basis image.

Let H be any right inverse of W. For each leading label j the sample span contains the image of the j-th leading basis vector plus a sum of trailing basis images. The coefficient on trailing image i is the inner product of Hⱼ with Zᵢ.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 229 · EPUB c33.xhtml · [C26.rfCancel](C26.lean#L17705)

```lean
theorem rfCancel (A : X →ₗ[ℝ] Y)
    (b : OrthonormalBasis (Fin (n+1) ⊕ Fin m) ℝ X)
    (Ω : Fin l → X)
    (H : Fin (n+1) → EuclideanSpace ℝ (Fin l))
    (right : rfIsRight (rfBlocks b Ω).1 H)
    (j : Fin (n+1)) :
    A (b (Sum.inl j)) +
      (∑ i, ⟪H j,(rfBlocks b Ω).2 i⟫_ℝ • A (b (Sum.inr i))) ∈
      Submodule.span ℝ (Set.range fun t => A (Ω t))
```

- Checked inside [C26.rfCancel / head](C26.lean#L17716) · `: (∑ i, ⟪rfCoordRow b Ω (Sum.inl i),H j⟫_ℝ • A (b (Sum.inl i))) = A (b (Sum.inl j))`
- Checked inside [C26.rfCancel / flip](C26.lean#L17726) · `(i : Fin m) : ⟪rfCoordRow b Ω (Sum.inr i),H j⟫_ℝ = ⟪H j,(rfBlocks b Ω).2 i⟫_ℝ`

## Lemma 33.33 · Weighted orthogonal images.

If the trailing images are pairwise orthogonal and their squared lengths are the numbers sᵢ², then the squared length of their combination with weights cᵢ is the sum of sᵢ²cᵢ². Zero images are allowed.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 229 · EPUB c33.xhtml · [C26.rfOrthogonalSum](C26.lean#L17759)

```lean
theorem rfOrthogonalSum (y : Fin m → Y) (s c : Fin m → ℝ)
    (orth : ∀ i j, i ≠ j → ⟪y i,y j⟫_ℝ = 0)
    (size : ∀ i, ‖y i‖^2 = (s i)^2) :
    ‖∑ i, c i • y i‖^2 = ∑ i, (s i)^2 * (c i)^2
```


## Theorem 33.34 · The deterministic comparison in the actual sample space.

Assume the trailing basis images are pairwise orthogonal with squared lengths sᵢ², and H is any right inverse of W. Then Q is bounded above by T plus the leakage from Z through H.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 230 · EPUB c33.xhtml · [C26.rfComparison](C26.lean#L17782)

```lean
theorem rfComparison (A : X →ₗ[ℝ] Y)
    (b : OrthonormalBasis (Fin (n+1) ⊕ Fin m) ℝ X)
    (s : Fin m → ℝ)
    (orth : ∀ i j, i ≠ j →
      ⟪A (b (Sum.inr i)),A (b (Sum.inr j))⟫_ℝ = 0)
    (size : ∀ i, ‖A (b (Sum.inr i))‖^2 = (s i)^2)
    (Ω : Fin l → X)
    (H : Fin (n+1) → EuclideanSpace ℝ (Fin l))
    (right : rfIsRight (rfBlocks b Ω).1 H) :
    rfRangeError A b Ω ≤
      (∑ i, (s i)^2) + rfLeak s H (rfBlocks b Ω).2
```

- Checked inside [C26.rfComparison / near](C26.lean#L17797) · `(x v : Y) (hv : v ∈ S) : rfDist (samples,x)^2 ≤ dist x v ^ 2`
- Checked inside [C26.rfComparison / head](C26.lean#L17801) · `(j) : rfDist (samples,A (b (Sum.inl j)))^2 ≤ ∑ i, (s i)^2 * ⟪H j,Z i⟫_ℝ^2`
- Checked inside [C26.rfComparison / mem](C26.lean#L17806) · `: x + v ∈ S`
- Checked inside [C26.rfComparison / tail](C26.lean#L17810) · `(i) : rfDist (samples,y i)^2 ≤ (s i)^2`
- Checked inside [C26.rfComparison / h](C26.lean#L17811) · `:= near (y i) 0 S.zero_mem`

## Lemma 33.35 · A measurable and bounded loss.

The range error Q is measurable in the sampled columns and integrable under any probability law on those columns. Its values lie between zero and the total squared length of the basis images.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 230 · EPUB c33.xhtml · [C26.rfLoss](C26.lean#L17840)

```lean
theorem rfLoss (A : X →ₗ[ℝ] Y)
    (b : OrthonormalBasis (Fin (n+1) ⊕ Fin m) ℝ X)
    {l : Nat} (μ : Measure (Fin l → X)) [IsProbabilityMeasure μ] :
    Measurable (rfRangeError A b (l := l)) ∧
    (∀ Ω : Fin l → X, 0 ≤ rfRangeError A b Ω ∧
      rfRangeError A b Ω ≤ ∑ i, ‖A (b i)‖^2) ∧
    Integrable (rfRangeError A b) μ
```

- Checked inside [C26.rfLoss / mg](C26.lean#L17848) · `: Measurable g`
- Checked inside [C26.rfLoss / md](C26.lean#L17851) · `:= (rfCostMeasurable (E := Y) (n := l)).1.measurable`
- Checked inside [C26.rfLoss / mq](C26.lean#L17852) · `: Measurable (rfRangeError A b (l`
- Checked inside [C26.rfLoss / bound](C26.lean#L17858) · `(Ω : Fin l → X) : 0 ≤ rfRangeError A b Ω ∧ rfRangeError A b Ω ≤ ∑ i, ‖A (b i)‖^2`
- Checked inside [C26.rfLoss / h](C26.lean#L17863) · `: rfDist (g Ω,A (b i)) ≤ dist (A (b i)) 0`

## Theorem 33.36 · The expected range error for Gaussian columns.

Let b be a fixed orthonormal basis with k = n+1 leading vectors and m trailing vectors. Suppose the trailing images under A are pairwise orthogonal and have squared lengths sᵢ². Set T to their sum. For k+p independent standard Gaussian columns with p greater than one, the expected squared Frobenius projection error is at most (1+k/(p−1))T.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 231 · EPUB c33.xhtml · [C26.rfGaussianRange](C26.lean#L17883)

```lean
theorem rfGaussianRange (A : X →ₗ[ℝ] Y)
    (b : OrthonormalBasis (Fin (n+1) ⊕ Fin m) ℝ X)
    (s : Fin m → ℝ)
    (orth : ∀ i j, i ≠ j →
      ⟪A (b (Sum.inr i)),A (b (Sum.inr j))⟫_ℝ = 0)
    (size : ∀ i, ‖A (b (Sum.inr i))‖^2 = (s i)^2)
    (p : Nat) (hp : 1 < p) :
    let μ := Measure.pi fun _ : Fin (n+1+p) => stdGaussian X
    Integrable (rfRangeError A b) μ ∧
    (∫ Ω, rfRangeError A b Ω ∂μ) ≤
      (1+((n : ℝ)+1)/(p-1 : ℝ)) * (∑ i, (s i)^2)
```

- Checked inside [C26.rfGaussianRange / dim](C26.lean#L17903) · `: Module.finrank ℝ E = n+1+p`
- Checked inside [C26.rfGaussianRange / joint](C26.lean#L17904) · `: MeasurePreserving U μ (ν.prod ξ)`
- Checked inside [C26.rfGaussianRange / leading](C26.lean#L17906) · `: MeasurePreserving (fun Ω => (U Ω).1) μ ν`
- Checked inside [C26.rfGaussianRange / right](C26.lean#L17908) · `: ∀ᵐ Ω ∂μ, rfIsRight (U Ω).1 (rfInverse (U Ω).1)`
- Checked inside [C26.rfGaussianRange / mean](C26.lean#L17912) · `:= rfLeakLaw s n p dim`
- Checked inside [C26.rfGaussianRange / hd](C26.lean#L17913) · `: Integrable D (ν.prod ξ)`
- Checked inside [C26.rfGaussianRange / pull](C26.lean#L17914) · `: Integrable (D ∘ U) μ`
- Checked inside [C26.rfGaussianRange / bound](C26.lean#L17916) · `: ∀ᵐ Ω ∂μ, rfRangeError A b Ω ≤ T + (D ∘ U) Ω`
- Checked inside [C26.rfGaussianRange / hq](C26.lean#L17920) · `:= (rfLoss A b μ).2.2`
- Checked inside [C26.rfGaussianRange / hc](C26.lean#L17921) · `: Integrable (fun _ => T) μ`

## Lemma 33.37 · Reading a change of weight.

Suppose multiplying g(a,r,x) by a real function f gives C times g(b,s,x) almost everywhere for Lebesgue measure. All four parameters are positive. Then f is integrable under the first law with mean C.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 231 · EPUB c33.xhtml · [C26.rfGammaChange](C26.lean#L17949)

```lean
theorem rfGammaChange {a r b s : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hb : 0 < b) (hs : 0 < s) (f : ℝ → ℝ) (C : ℝ)
    (h : ∀ᵐ x ∂(volume : Measure ℝ),
      gammaPDFReal a r x * f x = C * gammaPDFReal b s x) :
    Integrable f (gammaMeasure a r) ∧
    (∫ x, f x ∂gammaMeasure a r) = C
```

- Checked inside [C26.rfGammaChange / pm](C26.lean#L17955) · `:= isProbabilityMeasure_gammaMeasure hb hs`
- Checked inside [C26.rfGammaChange / ma](C26.lean#L17956) · `: Measurable (gammaPDF a r)`
- Checked inside [C26.rfGammaChange / mb](C26.lean#L17958) · `: Measurable (gammaPDF b s)`
- Checked inside [C26.rfGammaChange / fa](C26.lean#L17960) · `: ∀ᵐ x ∂(volume : Measure ℝ), gammaPDF a r x < ∞`
- Checked inside [C26.rfGammaChange / fb](C26.lean#L17962) · `: ∀ᵐ x ∂(volume : Measure ℝ), gammaPDF b s x < ∞`
- Checked inside [C26.rfGammaChange / w](C26.lean#L17964) · `: (fun x => (gammaPDF a r x).toReal • f x) =ᵐ[volume] fun x => (gammaPDF b s x).toReal • C`

## Proposition 33.38 · An exponential tilt changes the rate.

For t below r the moment generating function at t is (r/(r−t))ᵃ. In particular the integral defining it is finite.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 232 · EPUB c33.xhtml · [C26.rfGammaTilt](C26.lean#L17990)

```lean
theorem rfGammaTilt {a r t : ℝ} (ha : 0 < a) (hr : 0 < r)
    (ht : t < r) :
    Integrable (fun x => Real.exp (t*x)) (gammaMeasure a r) ∧
    mgf id (gammaMeasure a r) t = (r/(r-t))^a
```

- Checked inside [C26.rfGammaTilt / hp](C26.lean#L17994) · `:= sub_pos.mpr ht`
- Checked inside [C26.rfGammaTilt / hn](C26.lean#L18001) · `:= (Real.rpow_pos_of_pos hp a).ne'`
- Checked inside [C26.rfGammaTilt / hg](C26.lean#L18002) · `:= (Real.Gamma_pos_of_pos ha).ne'`

## Lemma 33.39 · Uniqueness from a half-line.

Let X be a measurable real reading on a probability space and ν a probability law on the line. Suppose their exponential moments are finite and agree for every real t below 1/2. Then X has law ν.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 232 · EPUB c33.xhtml · [C26.rfMgfDetermines](C26.lean#L18022)

```lean
theorem rfMgfDetermines {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {X : Ω → ℝ} (mX : Measurable X)
    (h : ∀ t : ℝ, t < 1/2 →
      Integrable (fun ω => Real.exp (t*X ω)) μ ∧
      Integrable (fun x => Real.exp (t*x)) ν ∧
      mgf X μ t = mgf id ν t) :
    HasLaw X ν μ
```

- Checked inside [C26.rfMgfDetermines / ax](C26.lean#L18032) · `: AnalyticOnNhd ℂ (complexMGF X μ) S`
- Checked inside [C26.rfMgfDetermines / ay](C26.lean#L18037) · `: AnalyticOnNhd ℂ (complexMGF id ν) S`
- Checked inside [C26.rfMgfDetermines / approach](C26.lean#L18042) · `: Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] ((0 : ℝ) : ℂ))`
- Checked inside [C26.rfMgfDetermines / same](C26.lean#L18048) · `: Set.EqOn (complexMGF X μ) (complexMGF id ν) S`
- Checked inside [C26.rfMgfDetermines / low](C26.lean#L18054) · `: ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), t < 1/2`

## Theorem 33.40 · The chi-squared density.

For n positive the sum of n independent standard Gaussian squares has the gamma law of shape n/2 and rate 1/2. This is the chi-squared law with n degrees of freedom.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 233 · EPUB c33.xhtml · [C26.rfChiSquared](C26.lean#L18071)

```lean
theorem rfChiSquared {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : Nat} (hn : 0 < n)
    (Z : Fin n → Ω → ℝ) (meas : ∀ i, Measurable (Z i))
    (ind : iIndepFun Z μ)
    (law : ∀ i, HasLaw (Z i) (gaussianReal 0 1) μ) :
    HasLaw (∑ i, (fun ω => (Z i ω)^2))
      (gammaMeasure ((n : ℝ)/2) (1/2)) μ
```

- Checked inside [C26.rfChiSquared / ha](C26.lean#L18079) · `: 0 < (n : ℝ)/2`
- Checked inside [C26.rfChiSquared / hr](C26.lean#L18080) · `: (0 : ℝ) < 1/2`
- Checked inside [C26.rfChiSquared / mx](C26.lean#L18082) · `: Measurable (∑ i, (fun ω => (Z i ω)^2))`
- Checked inside [C26.rfChiSquared / e](C26.lean#L18083) · `: (∑ i, (fun ω => (Z i ω)^2)) = fun ω => ∑ i, Z i ω ^ 2`
- Checked inside [C26.rfChiSquared / left](C26.lean#L18090) · `:= cfIndependentSquares Z meas ind law t ht`
- Checked inside [C26.rfChiSquared / right](C26.lean#L18091) · `:= rfGammaTilt ha hr ht`
- Checked inside [C26.rfChiSquared / h0](C26.lean#L18093) · `: 0 < 1-2*t`
- Checked inside [C26.rfChiSquared / h1](C26.lean#L18094) · `: (1/2)/(1/2-t) = (1-2*t)⁻¹`
- Checked inside [C26.rfChiSquared / hp](C26.lean#L18095) · `: 0 < 1/2-t`

## Proposition 33.41 · Lowering the shape by integration by parts.

If the shape a exceeds one, the reciprocal is integrable with mean r/(a−1).

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 233 · EPUB c33.xhtml · [C26.rfGammaReciprocal](C26.lean#L18118)

```lean
theorem rfGammaReciprocal {a r : ℝ} (ha : 1 < a) (hr : 0 < r) :
    Integrable (fun x : ℝ => x⁻¹) (gammaMeasure a r) ∧
    (∫ x, x⁻¹ ∂gammaMeasure a r) = r/(a-1)
```

- Checked inside [C26.rfGammaReciprocal / hb](C26.lean#L18121) · `: 0 < a-1`
- Checked inside [C26.rfGammaReciprocal / recu](C26.lean#L18122) · `: Real.Gamma a = (a-1) * Real.Gamma (a-1)`
- Checked inside [C26.rfGammaReciprocal / hg](C26.lean#L18130) · `:= (Real.Gamma_pos_of_pos hb).ne'`

## Lemma 33.42 · The obstruction is local.

For any positive shape and rate, integrability of the reciprocal forces a strictly greater than one.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 234 · EPUB c33.xhtml · [C26.rfGammaNecessary](C26.lean#L18141)

```lean
theorem rfGammaNecessary {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (h : Integrable (fun x : ℝ => x⁻¹) (gammaMeasure a r)) :
    1 < a
```

- Checked inside [C26.rfGammaNecessary / hc](C26.lean#L18145) · `: 0 < c`
- Checked inside [C26.rfGammaNecessary / mf](C26.lean#L18146) · `: Measurable (gammaPDF a r)`
- Checked inside [C26.rfGammaNecessary / hf](C26.lean#L18148) · `: ∀ᵐ x ∂(volume : Measure ℝ), gammaPDF a r x < ∞`
- Checked inside [C26.rfGammaNecessary / localBound](C26.lean#L18152) · `: IntegrableOn (fun x : ℝ => c*x^(a-1-1)) (Set.Ioo 0 1)`
- Checked inside [C26.rfGammaNecessary / hx0](C26.lean#L18156) · `: 0 < x`
- Checked inside [C26.rfGammaNecessary / e](C26.lean#L18157) · `: Real.exp (-r) ≤ Real.exp (-(r*x))`
- Checked inside [C26.rfGammaNecessary / test](C26.lean#L18168) · `: IntegrableOn (fun x : ℝ => x^(a-1-1)) (Set.Ioo 0 1)`

## Exercise 33.43 · Two proofs, one threshold. ★★

Recover Theorem 33.8 without auxiliary integration in the tilt. Explain why n must be positive.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 234 · EPUB c33.xhtml · [C26.rfDensityMoment](C26.lean#L18185)

```lean
theorem rfDensityMoment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : Nat} (hn : 0 < n)
    (Z : Fin n → Ω → ℝ) (meas : ∀ i, Measurable (Z i))
    (ind : iIndepFun Z μ)
    (law : ∀ i, HasLaw (Z i) (gaussianReal 0 1) μ) :
    let X := ∑ i, (fun ω => (Z i ω)^2)
    (Integrable (fun ω => (X ω)⁻¹) μ ↔ 2 < n) ∧
    (2 < n → (∫ ω, (X ω)⁻¹ ∂μ) = ((n : ℝ)-2)⁻¹)
```

- Checked inside [C26.rfDensityMoment / dist](C26.lean#L18194) · `: HasLaw X (gammaMeasure ((n : ℝ)/2) (1/2)) μ`
- Checked inside [C26.rfDensityMoment / hr](C26.lean#L18196) · `: (0 : ℝ) < 1/2`
- Checked inside [C26.rfDensityMoment / ha](C26.lean#L18197) · `: 0 < (n : ℝ)/2`
- Checked inside [C26.rfDensityMoment / cast](C26.lean#L18198) · `: 2 < n ↔ 1 < (n : ℝ)/2`
- Checked inside [C26.rfDensityMoment / m](C26.lean#L18201) · `: Measurable (fun x : ℝ => x⁻¹)`
- Checked inside [C26.rfDensityMoment / v](C26.lean#L18209) · `:= rfGammaReciprocal (cast.mp h) hr`

## Proposition 33.44 · Two formulas for the same columns.

Let z consist of k linearly independent rows. Its Gram matrix G has entries ⟪zᵢ,zⱼ⟫. The j-th column of the minimum right inverse is the linear combination of the rows with coefficients from column j of G⁻¹. Its squared length is the j-th diagonal entry of G⁻¹.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 235 · EPUB c33.xhtml · [C26.rfNormalColumns](C26.lean#L18237)

```lean
theorem rfNormalColumns (z : Fin (n+1) → E)
    (hz : LinearIndependent ℝ z) :
    let G := Matrix.gram ℝ z
    G.det ≠ 0 ∧
    ∀ j, rfInverse z j = ∑ i, G⁻¹ i j • z i ∧
      ‖rfInverse z j‖^2 = G⁻¹ j j
```

- Checked inside [C26.rfNormalColumns / det](C26.lean#L18245) · `: G.det ≠ 0`
- Checked inside [C26.rfNormalColumns / inv](C26.lean#L18247) · `: G * G⁻¹ = 1`
- Checked inside [C26.rfNormalColumns / right](C26.lean#L18249) · `: rfIsRight z V`
- Checked inside [C26.rfNormalColumns / read](C26.lean#L18260) · `(u) (hu : rfIsRight z u) (j) : ⟪V j,u j⟫_ℝ = G⁻¹ j j`
- Checked inside [C26.rfNormalColumns / best](C26.lean#L18270) · `:= rfBest z hz`
- Checked inside [C26.rfNormalColumns / lower](C26.lean#L18271) · `: rfFrob V ≤ rfFrob (rfInverse z)`
- Checked inside [C26.rfNormalColumns / orth](C26.lean#L18274) · `: ⟪V j,rfInverse z j - V j⟫_ℝ = 0`
- Checked inside [C26.rfNormalColumns / eq](C26.lean#L18276) · `:= norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ orth`
- Checked inside [C26.rfNormalColumns / eq](C26.lean#L18280) · `:= ((best.2 V right).2.2).mp (le_antisymm lower (best.2 V right).2.1)`

## Corollary 33.45 · The displayed matrix formula.

With the rows written as the real matrix W, the residual construction equals Wᵀ(WWᵀ)⁻¹ entry by entry.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 235 · EPUB c33.xhtml · [C26.rfNormalEntries](C26.lean#L18293)

```lean
theorem rfNormalEntries {d : ℕ}
    (z : Fin (n+1) → EuclideanSpace ℝ (Fin d))
    (hz : LinearIndependent ℝ z) :
    let W := Matrix.of fun i t => z i t
    ∀ j t, rfInverse z j t = (Wᵀ * (W * Wᵀ)⁻¹) t j
```

- Checked inside [C26.rfNormalEntries / gram](C26.lean#L18299) · `: W * Wᵀ = Matrix.gram ℝ z`

## Proposition 34.1 · What was saved.

For tail energy T at least a² and extra width p at least two, the numerator saved by bounding only the leakage with its Frobenius norm is (p−1)(T−a²). This is a valid improvement even when the leakage estimate itself is loose.

Checked inline · 34. Spectral error and the shape of a tail · PDF code p. 236 · EPUB c34.xhtml · [C26.rfSaved](C26.lean#L18340)

```lean
theorem rfSaved (p k t a : Nat) (h : a*a ≤ t) :
    (p-1)*t+k*t = (p-1)*(a*a)+k*t+(p-1)*(t-a*a)
```

- Checked inside [C26.rfSaved / e](C26.lean#L18342) · `:= congrArg (fun z => (p-1)*z) (Nat.add_sub_of_le h)`

## Lemma 34.2 · Distance from the limiting ratio.

In the sign example the difference between m+1 and the squared residual is m(m+1) divided by L²+m.

Checked inline · 34. Spectral error and the shape of a tail · PDF code p. 237 · EPUB c34.xhtml · [C26.rfTiltLimit](C26.lean#L18386)

```lean
theorem rfTiltLimit (l m : Nat) :
    rfTiltDen l m * (m+1) = rfTiltNum l m + m*(m+1)
```


## Exercise 34.3 · Which diagnostic fails? ★★

Set L = 100 and m = 99. Show that the spectral norm of the residual exceeds nine while the absolute inner product between the sampled unit vector and the leading direction exceeds 99 hundredths.

Checked inline · 34. Spectral error and the shape of a tail · PDF code p. 237 · EPUB c34.xhtml · [C26.rfTwoDiagnostics](C26.lean#L18399)

```lean
theorem rfTwoDiagnostics :
    rfTiltNum 100 99 > 81*rfTiltDen 100 99 ∧
    100^2*10000 > 9801*rfTiltDen 100 99
```


## Exercise 34.4 · A flat tail with more samples. ★★★

Let the tail have m equal singular values a. If the sampled space contains all leading directions and exactly b independent directions in that tail, with b less than m, compute both residual norms. Explain the discrepancy with the large stable rank bound.

Checked inline · 34. Spectral error and the shape of a tail · PDF code p. 237 · EPUB c34.xhtml · [C26.rfTailSplit](C26.lean#L18413)

```lean
theorem rfTailSplit (m b a : Nat) (h : b ≤ m) :
    rfFlat b a + rfFlat (m-b) a = rfFlat m a
```


## Lemma 35.1 · Why averaging before squaring helps.

For two values with equal weights the square of their sum plus their squared difference equals twice the sum of their squares.

Checked inline · 35. Power iteration without forming a large power · PDF code p. 238 · EPUB c35.xhtml · [C26.rfJensenPair](C26.lean#L18441)

```lean
theorem rfJensenPair (x y : Int) :
    (x+y)*(x+y)+rfMomentGap x y = 2*(x*x+y*y)
```


## Proposition 35.2 · A root budget.

Suppose an upper bound for the dimensionless moment factor is F ≥ 1. A proposed norm factor a/b with positive b suffices for this estimate if b raised to 2h times F is at most a raised to 2h. Prove the corresponding implication after clearing the scale σ.

Checked inline · 35. Power iteration without forming a large power · PDF code p. 239 · EPUB c35.xhtml · [C26.rfMomentBudget](C26.lean#L18461)

```lean
theorem rfMomentBudget (a b h f s e : Nat)
    (he : e ≤ s^(2*h)*f) (hf : b^(2*h)*f ≤ a^(2*h)) :
    b^(2*h)*e ≤ (s*a)^(2*h)
```


## Exercise 35.3 · A concrete choice of q. ★★

Let F = 256. Find the smallest q for which the root test certifies norm factor at most two. Count all block products including the factor extraction.

Checked inline · 35. Power iteration without forming a large power · PDF code p. 239 · EPUB c35.xhtml · [C26.rfSixProducts](C26.lean#L18482)

```lean
theorem rfSixProducts :
    2^(4*1+2) < 256 ∧ 256 ≤ 2^(4*2+2) ∧ 2*2+2 = 6
```


## Exercise 35.4 · A relative scale. ★★

A wanted direction has singular value one eighth of the leading value. With q = 9, compare its relative magnitude after one unbroken power with two to the power minus 53. What does this test establish?

Checked inline · 35. Power iteration without forming a large power · PDF code p. 239 · EPUB c35.xhtml · [C26.rfUnbroken](C26.lean#L18495)

```lean
theorem rfUnbroken : 2^53 < (8 : Nat)^(2*9+1)
```


## Lemma 36.1 · No loss at the endpoint.

All the filters have value one at x equal to one in the scaled variable.

Checked inline · 36. Keeping the Krylov history · PDF code p. 240 · EPUB c36.xhtml · [C26.rfAtOne](C26.lean#L18522)

```lean
theorem rfAtOne (n : Nat) :
    rfCheb 1 n = 1 ∧ rfCheb 1 (n+1) = 1
```


## Proposition 36.2 · A leakage target.

Suppose the squared correction under the square root is at most δ. Then the root is at most 1+δ for nonnegative δ. Verify the comparison after writing δ = a/b with a and b nonnegative and b positive.

Checked inline · 36. Keeping the Krylov history · PDF code p. 241 · EPUB c36.xhtml · [C26.rfLeakRoot](C26.lean#L18567)

```lean
theorem rfLeakRoot (a b : Nat) :
    b*b+a*b ≤ (b+a)*(b+a)
```


## Exercise 36.3 · See acceleration at a fixed point. ★★

Evaluate T₅ at two. Compare with the fifth power there. Does this gain come with growth at the endpoint one?

Checked inline · 36. Keeping the Krylov history · PDF code p. 241 · EPUB c36.xhtml · [C26.rfFilter](C26.lean#L18581)

```lean
theorem rfFilter :
    rfCheb 2 5 = 362 ∧ 2^5 = 32 ∧ rfCheb 1 5 = 1
```


## Exercise 36.4 · Price the history. ★★

If each block has width ℓ and no direction is discarded, how many candidate columns are stored? Compare this with storing just the last block under a capacity of 192 columns for ℓ = 24.

Checked inline · 36. Keeping the Krylov history · PDF code p. 241 · EPUB c36.xhtml · [C26.rfHistory](C26.lean#L18594)

```lean
theorem rfHistory (q : Nat) :
    (q+1)*24 ≤ 192 ↔ q ≤ 7
```


## Lemma 37.1 · Compare two feasible truncations.

Suppose the selected coefficient tail is no larger than the coefficient error of a feasible competitor. If the competitor has total energy equal to the optimal tail plus leakage, the selected energy is bounded by that same sum.

Checked inline · 37. Return exactly k directions · PDF code p. 242 · EPUB c37.xhtml · [C26.rfCompare](C26.lean#L18623)

```lean
theorem rfCompare (miss tail alt t leak : Nat) (h : tail ≤ alt)
    (e : miss+alt = t+leak) : rfExtract miss tail ≤ t+leak
```


## Exercise 37.2 · A hidden factor of two. ★★★

Take A diagonal with entries five, four, three. Let Q contain the first and third coordinate vectors and let k be one. Compute the spectral residual of the projection, that of the small truncation on its domain and the final error. Locate the slack in adding squared maxima.

Checked inline · 37. Return exactly k directions · PDF code p. 243 · EPUB c37.xhtml · [C26.rfSeparateMax](C26.lean#L18658)

```lean
theorem rfSeparateMax :
    max (4^2) (3^2) = 16 ∧ 4^2+3^2 = 25 ∧
    (4 : Nat)^2 + 3^2 > max (4^2) (3^2)
```


## Proposition 37.3 · A score that survives truncation.

Suppose E is the energy of A and s is the sum of the first k squared singular values of B. The squared Frobenius residual e satisfies e+s = E. Hence an implementation can certify a budget b by the comparison E ≤ s+b.

Checked inline · 37. Return exactly k directions · PDF code p. 243 · EPUB c37.xhtml · [C26.rfScore](C26.lean#L18670)

```lean
theorem rfScore (e s t E miss : Nat) (a : E = miss+(s+t))
    (b : e = miss+t) (budget : Nat) :
    e+s = E ∧ (e ≤ budget ↔ E ≤ s+budget)
```


## Exercise 37.4 · Choose the first affordable rank. ★★

An array has energy 200 and the squared singular values of the small matrix start with 81, 64, 25 and 9. The budget for squared residual is 30. Determine the minimum number of triples to keep.

Checked inline · 37. Return exactly k directions · PDF code p. 243 · EPUB c37.xhtml · [C26.rfBudgetChoice](C26.lean#L18684)

```lean
theorem rfBudgetChoice :
    81+64+30 < 200 ∧ 81+64+25+30 = 200 ∧
    81+64+25+9+21 = 200
```


## Lemma 38.1 · The misplaced mass.

Express all weights in units of a common denominator. When the leading captured mass and the trailing mass sum to the prescribed total, the missing leading mass equals the trailing mass.

Checked inline · 38. Principal components and ambiguous directions · PDF code p. 244 · EPUB c38.xhtml · [C26.rfMissMass](C26.lean#L18718)

```lean
theorem rfMissMass (total hit outside : Nat)
    (h : hit+outside = total) : rfMassGap total hit = outside
```


## Theorem 38.2 · The gap inequality.

Suppose the missed leading energy is at least λ times m and the captured trailing energy is at most ν times m. Then the positive difference of these energies is at least (λ−ν)m when λ ≥ ν.

Checked inline · 38. Principal components and ambiguous directions · PDF code p. 245 · EPUB c38.xhtml · [C26.rfGap](C26.lean#L18730)

```lean
theorem rfGap (a b m hi lo : Nat)
    (x : hi*m ≤ a) (y : b ≤ lo*m) : (hi-lo)*m ≤ a-b
```


## Exercise 38.3 · Orthogonal answers. ★★★

Take squared singular values 10001 and 10000. Compare the two coordinate lines as candidates for one principal component. Determine their relative squared reconstruction error and explain equality in the gap inequality.

Checked inline · 38. Principal components and ambiguous directions · PDF code p. 245 · EPUB c38.xhtml · [C26.rfNearTie](C26.lean#L18747)

```lean
theorem rfNearTie :
    10001*10000 = (10000+1)*10000 ∧
    (10001-10000)*1 = 1
```


## Exercise 38.4 · A centered scalar stream. ★★

Two batches have sizes two and three with respective means one and six. Each batch is constant. Compute the sum of squared deviations about the global mean and explain the error of adding just the within-batch deviations.

Checked inline · 38. Principal components and ambiguous directions · PDF code p. 245 · EPUB c38.xhtml · [C26.rfCenters](C26.lean#L18761)

```lean
theorem rfCenters :
    2*1+3*6 = (2+3)*4 ∧ 2*(4-1)^2+3*(6-4)^2 = 30
```


## Counterexample 39.1 · Symmetry without positivity.

Use the matrix with every entry one in dimension two, and let P project onto the first coordinate. The symmetrized left projection has a negative quadratic form.

Checked inline · 39. A positive approximation from one block of columns · PDF code p. 246 · EPUB c39.xhtml · [C26.rfSymFailure](C26.lean#L18796)

```lean
theorem rfSymFailure :
    (1+(-2) : Int)^2 = 1 ∧ rfSymForm 1 1 1 (-2) = -2
```


## Exercise 39.2 · An interval of completions. ★★

The first column is (4,6). If a positive semidefinite completion has trace at most seventeen, determine every allowed second diagonal value. What if the trace bound is removed?

Checked inline · 39. A positive approximation from one block of columns · PDF code p. 247 · EPUB c39.xhtml · [C26.rfCompletion](C26.lean#L18820)

```lean
theorem rfCompletion (c : Int) :
    4*c ≥ 6^2 ∧ 4+c ≤ 17 ↔ 9 ≤ c ∧ c ≤ 13
```


## Lemma 39.3 · Zero pivot.

A positive semidefinite two by two matrix with zero first diagonal must have zero off-diagonal entry. Verify the determinant implication for integer entries.

Checked inline · 39. A positive approximation from one block of columns · PDF code p. 247 · EPUB c39.xhtml · [C26.rfZeroPivot](C26.lean#L18831)

```lean
theorem rfZeroPivot (b c : Int) (h : 0*c-b*b ≥ 0) : b = 0
```

- Checked inside [C26.rfZeroPivot / he](C26.lean#L18832) · `: b*b = 0`
- Checked inside [C26.rfZeroPivot / hs](C26.lean#L18833) · `: 0 ≤ b*b`
- Checked inside [C26.rfZeroPivot / u](C26.lean#L18836) · `: 0 ≤ -b`

## Exercise 39.4 · A redundant query. ★★★

For the matrix with first column (4,6) and second diagonal thirteen, compare the Nyström answer from querying the first coordinate once with that from querying it twice. Why would using an ordinary inverse in the second calculation fail?

Checked inline · 39. A positive approximation from one block of columns · PDF code p. 247 · EPUB c39.xhtml · [C26.rfDuplicate](C26.lean#L18851)

```lean
theorem rfDuplicate :
    (4*4-4*4 : Int) = 0 ∧ 4*9 = 6^2 ∧ 4*13 > 6^2
```


## Proposition 40.1 · One loss in two languages.

Let E be the total energy of S, equal to the trace of A. Suppose e plus the retained singular energy of PS equals E and the retained energy equals the trace m of Nₖ. Then e is the trace deficit of Nₖ.

Checked inline · 40. A fixed rank trace guarantee · PDF code p. 248 · EPUB c40.xhtml · [C26.rfTraceBridge](C26.lean#L18902)

```lean
theorem rfTraceBridge (E kept m e : Nat) (h : e+kept = E)
    (g : kept = m) : rfDiscard E m = e
```


## Exercise 40.2 · A trace deficit can vanish in the wrong order. ★★★

Give two positive diagonal matrices of trace six whose difference has trace norm eight. Explain which assumption in the trace argument fails.

Checked inline · 40. A fixed rank trace guarantee · PDF code p. 249 · EPUB c40.xhtml · [C26.rfWrongOrder](C26.lean#L18916)

```lean
theorem rfWrongOrder :
    (5+1 : Int) = 1+5 ∧
    (5-1 : Int).natAbs + (1-5 : Int).natAbs = 8
```


## Lemma 40.3 · A robust decision.

If the true trace is at most U and the retained trace at least L, then U ≤ L+b certifies that the true nonnegative deficit is at most b.

Checked inline · 40. A fixed rank trace guarantee · PDF code p. 249 · EPUB c40.xhtml · [C26.rfTraceBox](C26.lean#L18933)

```lean
theorem rfTraceBox (E m U L b : Nat)
    (h : E ≤ U) (g : L ≤ m) (j : U ≤ L+b) :
    rfDiscard E m ≤ b
```


## Exercise 40.4 · Choose rank with rounding uncertainty. ★★

The measured total is 1000 with absolute uncertainty two. Three retained eigenvalues sum to 970 with absolute uncertainty three on the sum. A fourth is measured as eight with uncertainty one. Which ranks can be certified against a budget of thirty using just these intervals?

Checked inline · 40. A fixed rank trace guarantee · PDF code p. 249 · EPUB c40.xhtml · [C26.rfTraceRounding](C26.lean#L18948)

```lean
theorem rfTraceRounding :
    1002-967 = 35 ∧ 30 < 1002-967 ∧
    1002-(967+7) = 28 ∧ 1002-(967+7) ≤ 30
```


## Theorem 41.1 · A cleared quotient bound.

Let m be the denominator and a the residual quadratic form. If m ≥ λt and a ≤ et for a common squared length t, then λ(m+a) ≤ (λ+e)m.

Checked inline · 41. A shifted solve with a positive sketch · PDF code p. 250 · EPUB c41.xhtml · [C26.rfShifted](C26.lean#L18978)

```lean
theorem rfShifted (m a l t e : Nat) (h : l*t ≤ m)
    (g : a ≤ e*t) : l*rfQuotNum m a ≤ (l+e)*m
```


## Exercise 41.2 · A convergence certificate. ★★

Let e ≤ 3λ and λ positive. Assume the initial error norm is positive. Show that the energy error bound after seven steps is less than one thousandth of the initial norm.

Checked inline · 41. A shifted solve with a positive sketch · PDF code p. 251 · EPUB c41.xhtml · [C26.rfSevenSteps](C26.lean#L19002)

```lean
theorem rfSevenSteps (e l : Nat) (h : e ≤ 3*l) :
    l+e ≤ 4*l ∧ 2*1000 < (3 : Nat)^7
```


## Lemma 41.3 · The tail can be large in trace.

For m equal omitted eigenvalues λ, the trace certificate would give condition bound 1+m, while the spectral certificate gives two for m positive and λ positive.

Checked inline · 41. A shifted solve with a positive sketch · PDF code p. 251 · EPUB c41.xhtml · [C26.rfFlatShift](C26.lean#L19015)

```lean
theorem rfFlatShift (m l : Nat) :
    l+m*l = (1+m)*l ∧ l+l = 2*l
```


## Exercise 41.4 · A failure of a one-sided test. ★★★

Let A be zero and choose a candidate N diagonal with entries nine and zero. Take λ equal to one. Compute the preconditioned eigenvalues. What would go wrong with testing only the largest eigenvalue of A−N against zero?

Checked inline · 41. A shifted solve with a positive sketch · PDF code p. 251 · EPUB c41.xhtml · [C26.rfOverestimate](C26.lean#L19029)

```lean
theorem rfOverestimate :
    max (-9 : Int) 0 = 0 ∧ (9+1 : Nat) = 10*(0+1) ∧
    (1 : Nat) < 9+1
```


## Lemma 42.1 · A useful cancellation.

The numerator of the coefficient inflation factor over the denominator s−r−1 equals s−1 for every admissible r.

Checked inline · 42. Recovering coefficients in one pass · PDF code p. 252 · EPUB c42.xhtml · [C26.rfFactor](C26.lean#L19065)

```lean
theorem rfFactor (s r : Nat) (h : r+2 ≤ s) :
    rfExtra s r + r = s-1 ∧ 0 < rfExtra s r
```


## Proposition 42.2 · Uniform control over random rank.

Suppose r ≤ ℓ and ℓ+2 ≤ s. For every nonnegative target numerator t the comparison t/(s−r−1) ≤ t/(s−ℓ−1) follows by clearing the two positive denominators.

Checked inline · 42. Recovering coefficients in one pass · PDF code p. 253 · EPUB c42.xhtml · [C26.rfRankMonotone](C26.lean#L19090)

```lean
theorem rfRankMonotone (r l s t : Nat)
    (a : r ≤ l) (b : l+2 ≤ s) :
    0 < rfExtra s l ∧ t*rfExtra s l ≤ t*rfExtra s r
```


## Exercise 42.3 · Allocate a square budget. ★★

For k = 8 and ℓ+s = 64, compare ℓ equal to 12, 16 and 24 using the displayed product estimate. Which candidate wins?

Checked inline · 42. Recovering coefficients in one pass · PDF code p. 253 · EPUB c42.xhtml · [C26.rfAllocation](C26.lean#L19107)

```lean
theorem rfAllocation :
    47*15*(39*3) < 51*11*(31*7) ∧
    47*15*(15*15) < 39*23*(31*7)
```


## Exercise 42.4 · A reused observation can be blind. ★★

Let a row measurement select the second coordinate of a two-dimensional vector and suppose the chosen basis consists of the first coordinate vector. Show that this measurement cannot recover its coefficient, even for an exactly represented vector.

Checked inline · 42. Recovering coefficients in one pass · PDF code p. 253 · EPUB c42.xhtml · [C26.rfBlind](C26.lean#L19137)

```lean
theorem rfBlind :
    let observe := fun p : Int × Int => p.2
    ∀ a b : Int, a ≠ b →
      observe (a,0) = observe (b,0) ∧
      ((a,0) : Int × Int) ≠ (b,0)
```


## Lemma 43.1 · Which block is counted twice?

The sum of the two one-sided omitted energies exceeds the ideal two-sided residual by exactly the energy of the block outside both spaces.

Checked inline · 43. Two subspaces and a streaming core · PDF code p. 254 · EPUB c43.xhtml · [C26.rfBothSides](C26.lean#L19174)

```lean
theorem rfBothSides (c d e : Nat) :
    (d+e)+(c+e) = rfBlockLoss c d e + e
```


## Proposition 43.2 · A safe core size.

Suppose each second moment factor is at most one. Write them as x/u and y/v with positive denominators. After clearing uv, the expected extra core error is at most the exact-core error.

Checked inline · 43. Two subspaces and a streaming core · PDF code p. 255 · EPUB c43.xhtml · [C26.rfCore](C26.lean#L19195)

```lean
theorem rfCore (x y u v c d e : Nat) (h : x ≤ u) (g : y ≤ v) :
    u*y*c+x*v*d+x*y*e ≤ u*v*rfBlockLoss c d e
```


## Exercise 43.3 · Center without division. ★★

A linear measurement gives value z on the raw data and u on the outer product of the all-ones vector with the sum of the rows. If z₁,z₂ and u₁,u₂ are additive contributions, show how to form the measurement of n times the centered matrix.

Checked inline · 43. Two subspaces and a streaming core · PDF code p. 255 · EPUB c43.xhtml · [C26.rfMergedCenter](C26.lean#L19219)

```lean
theorem rfMergedCenter (n x y u v : Int) :
    n*(x+y)-(u+v) = (n*x-u)+(n*y-v)
```


## Exercise 43.4 · A mixed term matters. ★★★

Suppose both factors α and β equal two and the entire omitted energy lies in E. Compare the expected squared error factor against the ideal core with the factor one would obtain by considering only the LD and CRᵀ terms.

Checked inline · 43. Two subspaces and a streaming core · PDF code p. 255 · EPUB c43.xhtml · [C26.rfCoupled](C26.lean#L19233)

```lean
theorem rfCoupled (e : Nat) (h : 0 < e) :
    (1+2*2)*e = 5*e ∧ e < (1+2*2)*e
```


## Lemma 44.1 · An integer budget for the maximum test.

With α equal to ten and three independent probes, the miss probability bound is one in a thousand. Doubling the number of independent probes squares the bound.

Checked inline · 44. Measure a residual with fresh randomness · PDF code p. 256 · EPUB c44.xhtml · [C26.rfMissBudget](C26.lean#L19274)

```lean
theorem rfMissBudget (a m : Nat) :
    rfMisses 10 3 = 1000 ∧
    rfMisses a (m+m) = rfMisses a m * rfMisses a m
```


## Exercise 44.2 · A two-coordinate warning. ★★

Let an observation use just the first coordinate vector. Give a projection that passes the observation perfectly and fails on the second coordinate vector. Verify that its residual is idempotent on every integer pair.

Checked inline · 44. Measure a residual with fresh randomness · PDF code p. 257 · EPUB c44.xhtml · [C26.rfUnseen](C26.lean#L19297)

```lean
theorem rfUnseen (p : Int × Int) :
    rfOutside (1,0) = (0,0) ∧ rfOutside (0,1) = (0,1) ∧
    rfOutside (rfOutside p) = rfOutside p
```


## Proposition 44.3 · Equal weights reduce relative variance.

For r equal nonzero squared singular values a, the effective count is r. Verify the identity after clearing the sum of their squares.

Checked inline · 44. Measure a residual with fresh randomness · PDF code p. 257 · EPUB c44.xhtml · [C26.rfEffective](C26.lean#L19316)

```lean
theorem rfEffective (r a : Nat) :
    (r*a)*(r*a) = r*(r*(a*a))
```


## Exercise 44.4 · A variance budget. ★★

For r₂ at least ten, how many probes suffice by Chebyshev's inequality to make a relative error of at least one fifth have probability at most one tenth? Give the least count justified by this particular comparison.

Checked inline · 44. Measure a residual with fresh randomness · PDF code p. 257 · EPUB c44.xhtml · [C26.rfVarianceBudget](C26.lean#L19329)

```lean
theorem rfVarianceBudget (m : Nat) :
    2*25*10 ≤ 10*m ↔ 50 ≤ m
```


## Proposition 45.1 · Simultaneous budget.

If each candidate has a miss allowance at most a in units of a common probability denominator, the sum of the allowances is at most the number of candidates times a.

Checked inline · 45. Stopping on evidence · PDF code p. 258 · EPUB c45.xhtml · [C26.rfMenu](C26.lean#L19362)

```lean
theorem rfMenu (events : List Nat) (a : Nat)
    (h : ∀ x ∈ events, x ≤ a) :
    rfCap events ≤ events.length*a
```

- Checked inside [C26.rfMenu / hx](C26.lean#L19369) · `:= h x (by simp)`
- Checked inside [C26.rfMenu / ht](C26.lean#L19370) · `:= ih (by intro y hy exact h y (by simp [hy]))`

## Lemma 45.2 · Spending half the remainder.

In integer units choose a starting budget and let a round consume at most half of what is left. Define the next remainder by subtraction. Then accumulated spending plus the remainder stays equal to the initial amount and the next allowance fits.

Checked inline · 45. Stopping on evidence · PDF code p. 258 · EPUB c45.xhtml · [C26.rfReserve](C26.lean#L19388)

```lean
theorem rfReserve (total spent left take : Nat)
    (e : spent+left = total) (h : 2*take ≤ left) :
    spent+take+(left-take) = total ∧ take ≤ left-take
```


## Exercise 45.3 · A fixed menu with a shared batch. ★★

Budget a miss probability of at most one in ten thousand over 32 preselected candidates with α equal to ten. Find the smallest certified common batch size.

Checked inline · 45. Stopping on evidence · PDF code p. 259 · EPUB c45.xhtml · [C26.rfSharedBatch](C26.lean#L19402)

```lean
theorem rfSharedBatch :
    10^5 < 32*10000 ∧ 32*10000 ≤ 10^6
```


## Exercise 45.4 · A conservative stopping rule. ★★

A positive residual has trace bounded above by twelve, and a solver uses a shift of two. A fresh spectral test supplies an upper bound five on an event of the stated confidence. Compare the two upper bounds on condition number. May the solver certify a target of four on that event?

Checked inline · 45. Stopping on evidence · PDF code p. 259 · EPUB c45.xhtml · [C26.rfCertifiedShift](C26.lean#L19424)

```lean
theorem rfCertifiedShift :
    2+12 = 7*2 ∧ 2+5 < 4*2 ∧ 2+12 > 4*2
```


## Theorem 46.1 · An unbiased square.

For an arbitrary integral symmetric two by two matrix, the sum of the four sign measurements equals four times the trace.

Checked inline · 46. A trace from a quadratic form · PDF code p. 260 · EPUB c46.xhtml · [C26.trFour](C26.lean#L19464)

```lean
theorem trFour (a b d : Int) :
    trProbe a b d 1 1 + trProbe a b d 1 (-1) +
    trProbe a b d (-1) 1 + trProbe a b d (-1) (-1) =
      4*(a+d)
```


## Exercise 46.2 · The two samplers trade places. ★★

Compare the sign and coordinate estimators on the two matrices with diagonal pairs (2,0) and (1,1), with respective off-diagonal entries zero and one. Which is exact in each case?

Checked inline · 46. A trace from a quadratic form · PDF code p. 261 · EPUB c46.xhtml · [C26.trTrade](C26.lean#L19482)

```lean
theorem trTrade :
    trProbe 2 0 0 1 1 = 2 ∧ trProbe 2 0 0 1 (-1) = 2 ∧
    trProbe 1 1 1 1 1 = 4 ∧ trProbe 1 1 1 1 (-1) = 0 ∧
    (2*2,2*0) ≠ (2*1,2*1)
```


## Lemma 46.3 · A blind probe.

Take the two-dimensional sign vector (1,1). The integer matrix equal to twice the complementary projector gives a zero measurement on that vector and four on the orthogonal sign vector.

Checked inline · 46. A trace from a quadratic form · PDF code p. 261 · EPUB c46.xhtml · [C26.trBlind](C26.lean#L19498)

```lean
theorem trBlind :
    trProbe 1 (-1) 1 1 1 = 0 ∧
    trProbe 1 (-1) 1 1 (-1) = 4
```


## Exercise 46.4 · A nonsymmetric input. ★★★

Which portion of a real square matrix is visible in a quadratic measurement? Explain why estimating the trace of a nonsymmetric matrix is still possible.

Checked inline · 46. A trace from a quadratic form · PDF code p. 261 · EPUB c46.xhtml · [C26.trSkew](C26.lean#L19514)

```lean
theorem trSkew (b x y : Int) : b*x*y - b*y*x = 0
```


## Lemma 47.1 · Three correlated characters.

On three independent signs, multiply the vector by its first sign to fix that coordinate at one. For off-diagonal entries a,b,c the four remaining errors have sum zero.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 262 · EPUB c47.xhtml · [C26.trThree](C26.lean#L19543)

```lean
theorem trThree (a b c : Int) :
    trErr3 a b c 1 1 + trErr3 a b c 1 (-1) +
      trErr3 a b c (-1) 1 + trErr3 a b c (-1) (-1) = 0
```


## Exercise 47.2 · The cost of a missing fourth moment. ★★★

Compute the variance for this matrix under fully independent signs and under the constrained signs.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 262 · EPUB c47.xhtml · [C26.trFourth](C26.lean#L19560)

```lean
theorem trFourth :
    (4 : Int)^2 + 0^2 + 0^2 + (-4)^2 = 4*8 ∧
    (4 : Int)^2 + (-4)^2 = 2*16
```


## Proposition 47.3 · A spectral budget.

For a finite list of nonnegative integer eigenvalue units, the sum of squares is bounded by the square of the sum.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 263 · EPUB c47.xhtml · [C26.trPositive](C26.lean#L19584)

```lean
theorem trPositive (xs : List Nat) : trMass xs ≤ xs.sum*xs.sum
```


## Exercise 47.4 · An ill-conditioned question. ★★

For a symmetric matrix with zero diagonal and off-diagonal k, compare the trace and the error of a single sign measurement. Can a fixed relative tolerance express the typical uncertainty?

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 263 · EPUB c47.xhtml · [C26.trZeroMean](C26.lean#L19600)

```lean
theorem trZeroMean (k : Int) :
    trProbe 0 k 0 1 1 = 2*k ∧ trProbe 0 k 0 1 (-1) = -2*k
```


## Lemma 47.5 · Counting the fibres.

Under the uniform law on triples of signs, reduction by the first sign gives each pair probability one quarter. Its two coordinates and their product give the three original pair products.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 263 · EPUB c47.xhtml · [C26.trReduction](C26.lean#L19616)

```lean
theorem trReduction :
    (∀ p : Bool × Bool,
      (Finset.univ.filter fun z => trReduce z = p).card = 2) ∧
    ∀ z : Bool × Bool × Bool,
      let p := trReduce z
      trSign p.1 = trSign z.1 * trSign z.2.1 ∧
      trSign p.2 = trSign z.1 * trSign z.2.2 ∧
      trSign p.1 * trSign p.2 =
        trSign z.2.1 * trSign z.2.2
```


## Proposition 47.6 · The two noise laws.

On the uniform cube of four signs the two-edge error in Exercise 47.2 has mean zero and variance eight. On the uniform cube of three signs with the fourth set to their product it has mean zero and variance sixteen.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 263 · EPUB c47.xhtml · [C26.trPairVariance](C26.lean#L19637)

```lean
theorem trPairVariance :
    let full := (Finset.univ : Finset (Bool × Bool × Bool × Bool))
    let dep := (Finset.univ : Finset (Bool × Bool × Bool))
    let f := fun z : Bool × Bool × Bool × Bool =>
      trPairNoise z.1 z.2.1 z.2.2.1 z.2.2.2
    let g := fun z : Bool × Bool × Bool =>
      trPairNoise z.1 z.2.1 z.2.2 (z.1 ^^ z.2.1 ^^ z.2.2)
    full.card = 16 ∧ dep.card = 8 ∧
    (∑ z ∈ full, f z) = 0 ∧ (∑ z ∈ dep, g z) = 0 ∧
    (∑ z ∈ full, (f z)^2) = 16*8 ∧
    (∑ z ∈ dep, (g z)^2) = 8*16
```


## Corollary 47.7 · A vanishing target.

For the real two by two matrix of Exercise 47.4 every sign probe meets a relative tolerance exactly when k is zero.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 264 · EPUB c47.xhtml · [C26.trZeroRelative](C26.lean#L19657)

```lean
theorem trZeroRelative (k x y ε : ℝ)
    (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    let t : ℝ := 0 + 0
    let q := x * (0*x + k*y) + y * (k*x + 0*y)
    t = 0 ∧ (q = 2*k ∨ q = -2*k) ∧
      (|q-t| ≤ ε * |t| ↔ k = 0)
```


## Lemma 47.8 · A single coordinate flip.

Toggling a bit is an involution. It changes the sign at that coordinate to its negative and fixes the signs at all other coordinates. The square of a pair character is one.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 264 · EPUB c47.xhtml · [C26.trToggleRules](C26.lean#L19690)

```lean
theorem trToggleRules (k : ι) (z : ι → Bool) :
    trToggle k (trToggle k z) = z ∧
    trCoordinate (trToggle k z) k = -trCoordinate z k ∧
    (∀ i, i ≠ k →
      trCoordinate (trToggle k z) i = trCoordinate z i) ∧
    ∀ p : ι × ι, (trCharacter z p)^2 = 1
```

- Checked inside [C26.trToggleRules / unit](C26.lean#L19702) · `(i : ι) : (trCoordinate z i)^2 = 1`

## Lemma 47.9 · Choosing the unpaired endpoint.

Given two distinct increasing pairs, there is a coordinate whose flip negates their character product at every vertex.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 264 · EPUB c47.xhtml · [C26.trOddEndpoint](C26.lean#L19714)

```lean
theorem trOddEndpoint (p q : ι × ι) (hp : p.1 < p.2)
    (hq : q.1 < q.2) (hne : p ≠ q) :
    ∃ k, ∀ z : ι → Bool,
      trCharacter (trToggle k z) p *
        trCharacter (trToggle k z) q =
      -(trCharacter z p * trCharacter z q)
```

- Checked inside [C26.trOddEndpoint / d](C26.lean#L19725) · `: q.2 ≠ p.2`
- Checked inside [C26.trOddEndpoint / l](C26.lean#L19726) · `: q.1 < p.2`

## Lemma 47.10 · Cancellation on the cube.

If flipping a fixed coordinate changes the sign of a real function at every vertex of the sign cube, its sum over the cube is zero.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 265 · EPUB c47.xhtml · [C26.trCancelFlip](C26.lean#L19745)

```lean
theorem trCancelFlip (k : ι) (f : (ι → Bool) → ℝ)
    (odd : ∀ z, f (trToggle k z) = -f z) :
    ∑ z, f z = 0
```

- Checked inside [C26.trCancelFlip / inv](C26.lean#L19748) · `: Function.Involutive (trToggle k)`
- Checked inside [C26.trCancelFlip / h](C26.lean#L19752) · `: (∑ z, f (trToggle k z)) = ∑ z, f z`

## Theorem 47.11 · Orthogonality with a common scale.

Each increasing pair has character sum zero. The sum of the product of the characters of two increasing pairs is zero for distinct pairs and is the size of the cube for equal pairs.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 265 · EPUB c47.xhtml · [C26.trCubeOrthogonal](C26.lean#L19764)

```lean
theorem trCubeOrthogonal (p q : ι × ι) (hp : p.1 < p.2)
    (hq : q.1 < q.2) :
    (∑ z : ι → Bool, trCharacter z p) = 0 ∧
    (∑ z : ι → Bool, trCharacter z p * trCharacter z q) =
      if p = q then (Fintype.card (ι → Bool) : ℝ) else 0
```

- Checked inside [C26.trCubeOrthogonal / one](C26.lean#L19777) · `(z : ι → Bool) : trCharacter z p * trCharacter z p = 1`

## Proposition 47.12 · No drift from the off-diagonal.

The sum over the sign cube of the weighted character sum is zero.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 265 · EPUB c47.xhtml · [C26.trNoDrift](C26.lean#L19804)

```lean
theorem trNoDrift (S : Finset (ι × ι)) (a : ι × ι → ℝ)
    (ord : ∀ p ∈ S, p.1 < p.2) :
    (∑ z : ι → Bool, ∑ p ∈ S, a p * trCharacter z p) = 0
```

- Checked inside [C26.trNoDrift / h](C26.lean#L19809) · `:= (trCubeOrthogonal p p (ord p hp) (ord p hp)).1`

## Theorem 47.13 · Summing the cross terms.

For the same weights and pairs, the sum of the squares of the weighted character sum over all vertices is the size of the cube times the sum of the squared weights.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 266 · EPUB c47.xhtml · [C26.trCubeEnergy](C26.lean#L19819)

```lean
theorem trCubeEnergy (S : Finset (ι × ι)) (a : ι × ι → ℝ)
    (ord : ∀ p ∈ S, p.1 < p.2) :
    (∑ z : ι → Bool, (∑ p ∈ S, a p * trCharacter z p)^2) =
      (Fintype.card (ι → Bool) : ℝ) * ∑ p ∈ S, (a p)^2
```

- Checked inside [C26.trCubeEnergy / pair](C26.lean#L19825) · `(p : ι × ι) (hp : p ∈ S) (q : ι × ι) (hq : q ∈ S) : (∑ z, f z p * f z q) = if p = q then N * (a p)^2 else 0`
- Checked inside [C26.trCubeEnergy / row](C26.lean#L19837) · `(p : ι × ι) (hp : p ∈ S) : (∑ z, f z p * ∑ q ∈ S, f z q) = N * (a p)^2`

## Lemma 47.14 · Summing a symmetric table.

The sum of all entries of a real symmetric table equals its diagonal sum plus twice the sum over the strictly upper triangle.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 266 · EPUB c47.xhtml · [C26.trSplitTable](C26.lean#L19870)

```lean
theorem trSplitTable (A : ι → ι → ℝ)
    (sym : ∀ i j, A i j = A j i) :
    (∑ i, ∑ j, A i j) = (∑ i, A i i) +
      2 * ∑ p ∈ trUpper ι, A p.1 p.2
```

- Checked inside [C26.trSplitTable / split](C26.lean#L19875) · `(i j : ι) : A i j = (if i = j then A i i else 0) + t i j + t j i`
- Checked inside [C26.trSplitTable / upper](C26.lean#L19883) · `: (∑ p ∈ trUpper ι, A p.1 p.2) = ∑ i, ∑ j, t i j`
- Checked inside [C26.trSplitTable / rev](C26.lean#L19886) · `: (∑ i, ∑ j, t j i) = ∑ i, ∑ j, t i j`

## Theorem 47.15 · The centered quadratic reading.

Subtract the trace from the quadratic reading of a sign vector on a real symmetric matrix. The result is twice the weighted character sum on the strictly upper triangle, with weights given by the corresponding matrix entries.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 267 · EPUB c47.xhtml · [C26.trRealDeviation](C26.lean#L19908)

```lean
theorem trRealDeviation (A : ι → ι → ℝ)
    (sym : ∀ i j, A i j = A j i) (z : ι → Bool) :
    trRealProbe A z - (∑ i, A i i) =
      2 * ∑ p ∈ trUpper ι, A p.1 p.2 * trCharacter z p
```

- Checked inside [C26.trRealDeviation / s](C26.lean#L19913) · `(i j) : B i j = B j i`
- Checked inside [C26.trRealDeviation / d](C26.lean#L19917) · `(i : ι) : B i i = A i i`

## Theorem 47.16 · The sign variance formula.

For a real symmetric matrix the average reading over the full sign cube equals the trace. The average squared error equals twice the difference between the sum of all squared entries and the sum of the squared diagonal entries.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 267 · EPUB c47.xhtml · [C26.trRealSignVariance](C26.lean#L19931)

```lean
theorem trRealSignVariance (A : ι → ι → ℝ)
    (sym : ∀ i j, A i j = A j i) :
    let N : ℝ := Fintype.card (ι → Bool)
    let T := ∑ i, A i i
    (∑ z, trRealProbe A z) / N = T ∧
    (∑ z, (trRealProbe A z - T)^2) / N =
      2 * ((∑ i, ∑ j, (A i j)^2) - ∑ i, (A i i)^2)
```

- Checked inside [C26.trRealSignVariance / pos](C26.lean#L19939) · `: 0 < N`
- Checked inside [C26.trRealSignVariance / ord](C26.lean#L19944) · `(p) (hp : p ∈ S) : p.1 < p.2`
- Checked inside [C26.trRealSignVariance / shift](C26.lean#L19946) · `(z : ι → Bool) : trRealProbe A z - T = 2 * ∑ p ∈ S, a p * trCharacter z p`
- Checked inside [C26.trRealSignVariance / h](C26.lean#L19951) · `: (∑ z, (trRealProbe A z - T)) = ∑ z, 2 * ∑ p ∈ S, a p * trCharacter z p`
- Checked inside [C26.trRealSignVariance / upper](C26.lean#L19960) · `: (∑ i, ∑ j, (A i j)^2) = (∑ i, (A i i)^2) + 2 * ∑ p ∈ S, (a p)^2`

## Lemma 47.17 · Grouping by an observation.

Let each outcome of a finite experiment have weight w. Observe a finite label b and score the observation by f. The weighted sum of scores equals the sum over labels of their total weights times their scores.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 268 · EPUB c47.xhtml · [C26.trByLabel](C26.lean#L19986)

```lean
theorem trByLabel {Ω B : Type} [Fintype Ω] [Fintype B]
    [DecidableEq B] (w : Ω → ℝ) (v : Ω → B) (f : B → ℝ) :
    (∑ o, w o * f (v o)) =
      ∑ b, (∑ o, if v o = b then w o else 0) * f b
```


## Proposition 47.18 · Transfer of a local score.

Suppose a generator is four-wise fair. If the score f of a vector is unchanged whenever two vectors agree on a fixed set S of at most four coordinates, its weighted sum agrees with its uniform mean on the cube.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 268 · EPUB c47.xhtml · [C26.trLocalScore](C26.lean#L20021)

```lean
theorem trLocalScore (w : Ω → ℝ) (x : Ω → ι → Bool)
    (fair : trFourFair w x) (S : Finset ι) (size : S.card ≤ 4)
    (f : (ι → Bool) → ℝ)
    (locality : ∀ u v : ι → Bool,
      (∀ i ∈ S, u i = v i) → f u = f v) :
    trAgrees w x f
```

- Checked inside [C26.trLocalScore / agree](C26.lean#L20030) · `(z : ι → Bool) : f z = g (trLook S z)`

## Lemma 47.19 · Adding scores.

If the seed experiment and the uniform cube agree on the mean of each score in a finite list indexed by a finite set K, they agree on the mean of the sum.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 268 · EPUB c47.xhtml · [C26.trAddScores](C26.lean#L20062)

```lean
theorem trAddScores {κ : Type} (w : Ω → ℝ)
    (x : Ω → ι → Bool) (K : Finset κ)
    (g : κ → (ι → Bool) → ℝ)
    (ok : ∀ k ∈ K, trAgrees w x (g k)) :
    trAgrees w x (fun z => ∑ k ∈ K, g k z)
```


## Theorem 47.20 · Why two moments ask for four bits.

Give each pair in a finite set of ordered pairs a score depending only on the two indicated bits. For a four-wise fair generator the mean of the sum of scores, and the mean of its square, equal the respective means on the cube. An index may be repeated in a pair or shared between pairs.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 269 · EPUB c47.xhtml · [C26.trTwoScores](C26.lean#L20080)

```lean
theorem trTwoScores (w : Ω → ℝ) (x : Ω → ι → Bool)
    (fair : trFourFair w x) (K : Finset (ι × ι))
    (g : ι × ι → (ι → Bool) → ℝ)
    (loc : ∀ (p : ι × ι) (u v : ι → Bool),
      u p.1 = v p.1 → u p.2 = v p.2 →
      g p u = g p v) :
    trAgrees w x (fun z => ∑ p ∈ K, g p z) ∧
    trAgrees w x (fun z => (∑ p ∈ K, g p z)^2)
```

- Checked inside [C26.trTwoScores / two](C26.lean#L20088) · `(i j : ι) : ({i,j} : Finset ι).card ≤ 2`
- Checked inside [C26.trTwoScores / four](C26.lean#L20090) · `(i j k l : ι) : ({i,j,k,l} : Finset ι).card ≤ 4`

## Theorem 47.21 · Trace estimation with four-wise signs.

For every real symmetric matrix a four-wise fair generator has weighted mean reading equal to the trace and weighted mean squared error equal to twice the sum of squares of the entries outside the diagonal.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 269 · EPUB c47.xhtml · [C26.trFourVariance](C26.lean#L20125)

```lean
theorem trFourVariance (w : Ω → ℝ) (x : Ω → ι → Bool)
    (fair : trFourFair w x) (A : ι → ι → ℝ)
    (sym : ∀ i j, A i j = A j i) :
    let T := ∑ i, A i i
    (∑ o, w o * trRealProbe A (x o)) = T ∧
    (∑ o, w o * (trRealProbe A (x o) - T)^2) =
      2 * ((∑ i, ∑ j, (A i j)^2) - ∑ i, (A i i)^2)
```

- Checked inside [C26.trFourVariance / loc](C26.lean#L20135) · `(p : ι × ι) (u v : ι → Bool) (a : u p.1 = v p.1) (b : u p.2 = v p.2) : g p u = g p v`
- Checked inside [C26.trFourVariance / mean](C26.lean#L20141) · `:= (trTwoScores w x fair Finset.univ g loc).1`
- Checked inside [C26.trFourVariance / e](C26.lean#L20142) · `(z : ι → Bool) : (∑ p, g p z) = trRealProbe A z`
- Checked inside [C26.trFourVariance / sqr](C26.lean#L20146) · `:= (trTwoScores w x fair (trUpper ι) (fun p z => 2 * g p z) (fun p u v a b => congrArg (2 * ·) (loc p u v a b))).2`
- Checked inside [C26.trFourVariance / e](C26.lean#L20149) · `(z : ι → Bool) : (∑ p ∈ trUpper ι, 2 * g p z) = trRealProbe A z - T`

## Corollary 47.22 · The empty observation.

The pattern equations already force the weights to sum to one, even in dimension zero.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 270 · EPUB c47.xhtml · [C26.trWeightsTotal](C26.lean#L20167)

```lean
theorem trWeightsTotal {ι Ω : Type} [LinearOrder ι]
    [Fintype ι] [Fintype Ω] (w : Ω → ℝ) (x : Ω → ι → Bool)
    (fair : trFourFair w x) : ∑ o, w o = 1
```

- Checked inside [C26.trWeightsTotal / h](C26.lean#L20170) · `:= trLocalScore w x fair ∅ (by simp) (fun _ => 1) (fun _ _ _ => rfl)`
- Checked inside [C26.trWeightsTotal / pos](C26.lean#L20172) · `: 0 < (Fintype.card (ι → Bool) : ℝ)`

## Counterexample 47.23 · Even three bits can mislead.

For the three-bit generator of Proposition 47.6, every choice of three distinct output coordinates is uniform on the eight triples. Yet the four outputs are dependent.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 270 · EPUB c47.xhtml · [C26.trTripleFaces](C26.lean#L20184)

```lean
theorem trTripleFaces :
    let seeds := (Finset.univ : Finset (Bool × Bool × Bool))
    let d := fun z : Bool × Bool × Bool =>
      z.1 ^^ z.2.1 ^^ z.2.2
    (∀ p : Bool × Bool × Bool,
      (seeds.filter fun z => z = p).card = 1 ∧
      (seeds.filter fun z => (z.1,z.2.1,d z) = p).card = 1 ∧
      (seeds.filter fun z => (z.1,z.2.2,d z) = p).card = 1 ∧
      (seeds.filter fun z => (z.2.1,z.2.2,d z) = p).card = 1) ∧
    ∀ z ∈ seeds, (z.1 ^^ z.2.1 ^^ z.2.2 ^^ d z) = false
```


## Lemma 47.24 · Differentiating the normal transform.

Let M(t) be the exponential of half the square of t. Its second derivative at zero is one and its fourth derivative at zero is three.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 270 · EPUB c47.xhtml · [C26.trNormalDerivatives](C26.lean#L20211)

```lean
theorem trNormalDerivatives :
    let M := fun t : ℝ => Real.exp (t^2/2)
    iteratedDeriv 2 M 0 = 1 ∧ iteratedDeriv 4 M 0 = 3
```

- Checked inside [C26.trNormalDerivatives / d](C26.lean#L20215) · `(t : ℝ) : HasDerivAt M (t * M t) t`
- Checked inside [C26.trNormalDerivatives / h](C26.lean#L20216) · `:= (((hasDerivAt_id' t).pow 2).div_const 2).exp`
- Checked inside [C26.trNormalDerivatives / a](C26.lean#L20220) · `: deriv M = fun t => t * M t`
- Checked inside [C26.trNormalDerivatives / b](C26.lean#L20222) · `: iteratedDeriv 2 M = fun t => (1+t^2)*M t`
- Checked inside [C26.trNormalDerivatives / c](C26.lean#L20227) · `: iteratedDeriv 3 M = fun t => (3*t+t^3)*M t`
- Checked inside [C26.trNormalDerivatives / h](C26.lean#L20230) · `:= ((hasDerivAt_id' t).pow 2).const_add (1 : ℝ)`
- Checked inside [C26.trNormalDerivatives / h](C26.lean#L20238) · `:= ((hasDerivAt_id' (0 : ℝ)).const_mul 3).add ((hasDerivAt_id' (0 : ℝ)).pow 3)`

## Theorem 47.25 · Two moments of one standard normal.

Under the real normal law of mean zero and variance one, the second moment is one and the fourth is three.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 271 · EPUB c47.xhtml · [C26.trNormalMoments](C26.lean#L20250)

```lean
theorem trNormalMoments :
    (∫ x, x^2 ∂gaussianReal 0 1) = 1 ∧
    (∫ x, x^4 ∂gaussianReal 0 1) = 3
```

- Checked inside [C26.trNormalMoments / h](C26.lean#L20255) · `: (0 : ℝ) ∈ interior (integrableExpSet (fun x : ℝ => x) μ)`
- Checked inside [C26.trNormalMoments / mg](C26.lean#L20258) · `: mgf (fun x : ℝ => x) μ = M`
- Checked inside [C26.trNormalMoments / d](C26.lean#L20261) · `(n : ℕ) : iteratedDeriv n M 0 = ∫ x, x^n ∂μ`

## Corollary 47.26 · The variance of a squared normal.

The square of a standard normal is square integrable and has variance two.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 271 · EPUB c47.xhtml · [C26.trNormalSquare](C26.lean#L20275)

```lean
theorem trNormalSquare :
    MemLp (fun x : ℝ => x^2) 2 (gaussianReal 0 1) ∧
    variance (fun x : ℝ => x^2) (gaussianReal 0 1) = 2
```

- Checked inside [C26.trNormalSquare / h](C26.lean#L20279) · `: (0 : ℝ) ∈ interior (integrableExpSet (fun x : ℝ => x) μ)`
- Checked inside [C26.trNormalSquare / reduce](C26.lean#L20282) · `(x : ℝ) : (x^2)^2 = x^4`
- Checked inside [C26.trNormalSquare / sq](C26.lean#L20283) · `: MemLp (fun x : ℝ => x^2) 2 μ`

## Theorem 47.27 · Gaussian readings in diagonal coordinates.

Take independent standard normal variables indexed by a finite set. Multiply their squares by arbitrary fixed real numbers and add. The resulting reading has mean the sum of the weights and variance twice the sum of their squares.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 271 · EPUB c47.xhtml · [C26.trGaussianSpectrum](C26.lean#L20310)

```lean
theorem trGaussianSpectrum (a : ι → ℝ) :
    let μ := Measure.pi (fun _ : ι => gaussianReal 0 1)
    let T := fun x : ι → ℝ => ∑ i, a i * (x i)^2
    (∫ x, T x ∂μ) = ∑ i, a i ∧
    variance T μ = 2 * ∑ i, (a i)^2
```

- Checked inside [C26.trGaussianSpectrum / sq](C26.lean#L20318) · `(i : ι) : MemLp (f i) 2 (law i)`
- Checked inside [C26.trGaussianSpectrum / each](C26.lean#L20320) · `(i : ι) : Integrable (fun x : ι → ℝ => f i (x i)) μ`
- Checked inside [C26.trGaussianSpectrum / ev](C26.lean#L20329) · `:= measurePreserving_eval law i`
- Checked inside [C26.trGaussianSpectrum / pull](C26.lean#L20330) · `:= integral_map ev.aemeasurable (f := f i) (by rw [ev.map_eq]; exact (sq i).aestronglyMeasurable)`
- Checked inside [C26.trGaussianSpectrum / eq](C26.lean#L20336) · `: T = ∑ i, fun x : ι → ℝ => f i (x i)`

## Theorem 47.28 · Moving back to the original space.

Suppose a measurable real reading has the diagonal form of Theorem 47.27 in an orthonormal basis of a finite dimensional real inner product space. Its mean and variance under the standard Gaussian law are the same spectral sums.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 272 · EPUB c47.xhtml · [C26.trGaussianBasis](C26.lean#L20353)

```lean
theorem trGaussianBasis {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (b : OrthonormalBasis ι ℝ E) (a : ι → ℝ)
    (Q : E → ℝ) (meas : Measurable Q)
    (diag : ∀ x : ι → ℝ, Q (∑ i, x i • b i) =
      ∑ i, a i * (x i)^2) :
    (∫ y, Q y ∂stdGaussian E) = ∑ i, a i ∧
    variance Q (stdGaussian E) = 2 * ∑ i, (a i)^2
```

- Checked inside [C26.trGaussianBasis / hm](C26.lean#L20363) · `: Measurable U`
- Checked inside [C26.trGaussianBasis / eq](C26.lean#L20365) · `: Q ∘ U = fun x => ∑ i, a i * (x i)^2`
- Checked inside [C26.trGaussianBasis / h](C26.lean#L20367) · `:= trGaussianSpectrum a`

## Lemma 47.29 · The quadratic reading in eigenvector coordinates.

Let A be real symmetric. Write a vector as a linear combination of the vectors in an orthonormal eigenbasis of A. Its quadratic reading is the sum of the eigenvalues times the squares of the corresponding coefficients.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 272 · EPUB c47.xhtml · [C26.trEigenReading](C26.lean#L20397)

```lean
theorem trEigenReading (A : Matrix ι ι ℝ) (h : A.IsHermitian)
    (x : ι → ℝ) :
    let b := h.eigenvectorBasis
    let z := ∑ i, x i • b i
    ⟪z, A.toEuclideanLin z⟫_ℝ = ∑ i, h.eigenvalues i * (x i)^2
```

- Checked inside [C26.trEigenReading / act](C26.lean#L20404) · `(i : ι) : T (b i) = h.eigenvalues i • b i`
- Checked inside [C26.trEigenReading / coord](C26.lean#L20407) · `(y : ι → ℝ) : b.repr (∑ i, y i • b i) = WithLp.toLp 2 y`
- Checked inside [C26.trEigenReading / image](C26.lean#L20411) · `: T z = ∑ i, (x i * h.eigenvalues i) • b i`

## Lemma 47.30 · Counting the squares in two ways.

The sum of the squared entries of a real symmetric matrix is the sum of the squares of its eigenvalues.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 273 · EPUB c47.xhtml · [C26.trEigenMass](C26.lean#L20432)

```lean
theorem trEigenMass (A : Matrix ι ι ℝ) (h : A.IsHermitian) :
    (∑ i, ∑ j, (A i j)^2) = ∑ i, (h.eigenvalues i)^2
```

- Checked inside [C26.trEigenMass / spec](C26.lean#L20435) · `: F (diagonal h.eigenvalues) = A`
- Checked inside [C26.trEigenMass / entries](C26.lean#L20438) · `(i j : ι) : A j i = A i j`

## Theorem 47.31 · The Gaussian trace law.

Let A be a real symmetric matrix. Its quadratic reading on a standard Gaussian vector has mean the trace and variance twice the sum of the squares of all entries.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 273 · EPUB c47.xhtml · [C26.trGaussianMatrix](C26.lean#L20465)

```lean
theorem trGaussianMatrix (A : Matrix ι ι ℝ) (h : A.IsHermitian) :
    let μ := stdGaussian (EuclideanSpace ℝ ι)
    let T := fun z => ⟪z, A.toEuclideanLin z⟫_ℝ
    (∫ z, T z ∂μ) = A.trace ∧
    variance T μ = 2 * ∑ i, ∑ j, (A i j)^2
```

- Checked inside [C26.trGaussianMatrix / cont](C26.lean#L20471) · `: Continuous T`
- Checked inside [C26.trGaussianMatrix / r](C26.lean#L20473) · `:= trGaussianBasis h.eigenvectorBasis h.eigenvalues T cont.measurable (trEigenReading A h)`

## Corollary 47.32 · What is saved by measuring signs?

For a real symmetric matrix the variance of a Gaussian reading minus the variance of a uniform sign reading is twice the sum of the squares of the diagonal entries. The saving is zero precisely when the whole diagonal is zero.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 274 · EPUB c47.xhtml · [C26.trDiagonalSaving](C26.lean#L20496)

```lean
theorem trDiagonalSaving (A : Matrix ι ι ℝ)
    (h : A.IsHermitian) :
    let Q := fun z => ⟪z, A.toEuclideanLin z⟫_ℝ
    let V := variance Q (stdGaussian (EuclideanSpace ℝ ι))
    let S := (∑ z, (trRealProbe A z - A.trace)^2) /
      (Fintype.card (ι → Bool) : ℝ)
    V - S = 2 * ∑ i, (A i i)^2 ∧
    (V = S ↔ ∀ i, A i i = 0)
```

- Checked inside [C26.trDiagonalSaving / sym](C26.lean#L20505) · `(i j : ι) : A i j = A j i`
- Checked inside [C26.trDiagonalSaving / gap](C26.lean#L20507) · `: V - S = 2 * ∑ i, (A i i)^2`

## Theorem 47.33 · The spectral budget in real units.

For a positive semidefinite real matrix, the square of the trace is the sum of the squares of all entries plus twice the sum of the products of eigenvalues at strictly increasing index pairs. In particular it bounds the sum of the squared entries from above.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 274 · EPUB c47.xhtml · [C26.trRealBudget](C26.lean#L20526)

```lean
theorem trRealBudget (A : Matrix ι ι ℝ) (h : A.PosSemidef) :
    let a := h.isHermitian.eigenvalues
    let B := ∑ i, ∑ j, (A i j)^2
    A.trace^2 = B + 2 * ∑ p ∈ trUpper ι, a p.1 * a p.2 ∧
    B ≤ A.trace^2
```

- Checked inside [C26.trRealBudget / tr](C26.lean#L20532) · `: A.trace = ∑ i, a i`
- Checked inside [C26.trRealBudget / mass](C26.lean#L20534) · `: B = ∑ i, (a i)^2`
- Checked inside [C26.trRealBudget / split](C26.lean#L20535) · `:= trSplitTable (fun i j => a i * a j) (fun i j => mul_comm (a i) (a j))`
- Checked inside [C26.trRealBudget / eq](C26.lean#L20537) · `: A.trace^2 = B + 2 * ∑ p ∈ trUpper ι, a p.1 * a p.2`

## Lemma 47.34 · When is the energy positive?

A real matrix has positive sum of squared entries if and only if it is nonzero.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 274 · EPUB c47.xhtml · [C26.trEnergyPos](C26.lean#L20556)

```lean
omit [LinearOrder ι] in
theorem trEnergyPos (A : Matrix ι ι ℝ) :
    0 < (∑ i, ∑ j, (A i j)^2) ↔ A ≠ 0
```

- Checked inside [C26.trEnergyPos / row](C26.lean#L20562) · `(i : ι) : 0 ≤ ∑ j, (A i j)^2`
- Checked inside [C26.trEnergyPos / r](C26.lean#L20568) · `:= (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => row i)).mp e.symm i (Finset.mem_univ _)`
- Checked inside [C26.trEnergyPos / z](C26.lean#L20570) · `:= (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp r j (Finset.mem_univ _)`

## Theorem 47.35 · An effective number of eigenvalues.

For a nonzero positive semidefinite real matrix let d be the square of its trace divided by the sum of its squared entries. Then d lies between one and the dimension. The variance of the Gaussian reading divided by the square of its mean is exactly two divided by d.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 275 · EPUB c47.xhtml · [C26.trEffectiveCount](C26.lean#L20581)

```lean
theorem trEffectiveCount (A : Matrix ι ι ℝ)
    (h : A.PosSemidef) (ne : A ≠ 0) :
    let B := ∑ i, ∑ j, (A i j)^2
    let d := A.trace^2 / B
    let Q := fun z => ⟪z, A.toEuclideanLin z⟫_ℝ
    let μ := stdGaussian (EuclideanSpace ℝ ι)
    1 ≤ d ∧ d ≤ Fintype.card ι ∧
      variance Q μ / (∫ z, Q z ∂μ)^2 = 2 / d
```

- Checked inside [C26.trEffectiveCount / pos](C26.lean#L20590) · `: 0 < B`
- Checked inside [C26.trEffectiveCount / le](C26.lean#L20591) · `: B ≤ A.trace^2`
- Checked inside [C26.trEffectiveCount / bound](C26.lean#L20592) · `: A.trace^2 ≤ Fintype.card ι * B`
- Checked inside [C26.trEffectiveCount / mean](C26.lean#L20599) · `: (∫ z, Q z ∂μ) = A.trace`
- Checked inside [C26.trEffectiveCount / var](C26.lean#L20601) · `: variance Q μ = 2 * B`

## Lemma 47.36 · The outer product.

For every sign string, the quadratic reading of the matrix with entries aᵢaⱼ equals R.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 275 · EPUB c47.xhtml · [C26.trOuterReading](C26.lean#L20633)

```lean
omit [LinearOrder ι] in
theorem trOuterReading (a : ι → ℝ) (z : ι → Bool) :
    trRealProbe (fun i j => a i * a j) z = trRowReading a z
```


## Lemma 47.37 · Two sums for a rank-one matrix.

The trace of the outer product is t. The sum of its squared entries is t² and the sum of its squared diagonal entries is d.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 275 · EPUB c47.xhtml · [C26.trOuterMass](C26.lean#L20652)

```lean
omit [LinearOrder ι] in
theorem trOuterMass (a : ι → ℝ) :
    (∑ i, a i * a i) = ∑ i, (a i)^2 ∧
    (∑ i, ∑ j, (a i * a j)^2) = (∑ i, (a i)^2)^2 ∧
    (∑ i, (a i * a i)^2) = ∑ i, (a i)^4
```


## Theorem 47.38 · Four observed labels suffice.

If the generator passes the four-way fairness test, the weighted mean of R is t. The weighted mean of (R−t)² is 2(t²−d).

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 276 · EPUB c47.xhtml · [C26.trSparseRowLaw](C26.lean#L20668)

```lean
theorem trSparseRowLaw (w : Ω → ℝ) (x : Ω → ι → Bool)
    (fair : trFourFair w x) (a : ι → ℝ) :
    let t := ∑ i, (a i)^2
    (∑ o, w o * trRowReading a (x o)) = t ∧
    (∑ o, w o * (trRowReading a (x o) - t)^2) =
      2 * (t^2 - ∑ i, (a i)^4)
```

- Checked inside [C26.trSparseRowLaw / h](C26.lean#L20675) · `:= trFourVariance w x fair (fun i j => a i * a j) (fun i j => mul_comm _ _)`

## Corollary 47.39 · The fourth moment without a recurrence.

Under the same pattern test, the weighted fourth moment of the signed sum equals 3t²−2d.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 276 · EPUB c47.xhtml · [C26.trSparseFourth](C26.lean#L20687)

```lean
theorem trSparseFourth (w : Ω → ℝ) (x : Ω → ι → Bool)
    (fair : trFourFair w x) (a : ι → ℝ) :
    let t := ∑ i, (a i)^2
    (∑ o, w o * (∑ i, a i * trCoordinate (x o) i)^4) =
      3*t^2 - 2*∑ i, (a i)^4
```


## Exercise 47.40 · Where does the variance vanish? ★★★

For a generator with the four-way property and nonnegative weights, characterize zero variance using only distinct pairs of nonzero coordinates of a. Include the zero vector and the empty index set.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 276 · EPUB c47.xhtml · [C26.trSparseZero](C26.lean#L20717)

```lean
theorem trSparseZero (w : Ω → ℝ) (x : Ω → ι → Bool)
    (fair : trFourFair w x) (a : ι → ℝ) :
    let t := ∑ i, (a i)^2
    (∑ o, w o * (trRowReading a (x o) - t)^2) = 0 ↔
      ∀ i j, i < j → a i = 0 ∨ a j = 0
```

- Checked inside [C26.trSparseZero / h](C26.lean#L20725) · `:= trSplitTable (fun i j => (a i * a j)^2) (fun i j => by rw [mul_comm (a i)])`
- Checked inside [C26.trSparseZero / eq](C26.lean#L20728) · `: (∑ o, w o * (trRowReading a (x o) - t)^2) = 4 * ∑ p ∈ trUpper ι, f p`
- Checked inside [C26.trSparseZero / hh](C26.lean#L20737) · `:= all (i,j) (by simp [trUpper,hij])`
- Checked inside [C26.trSparseZero / lt](C26.lean#L20740) · `: i < j`

## Theorem 48.1 · An integer amplification rule.

For 2k+1 groups the union estimate with k+1 bad groups is at most one divided by two raised to k. In fact the displayed comparison has fourfold slack.

Checked inline · 48. Confidence is a separate resource · PDF code p. 277 · EPUB c48.xhtml · [C26.trAmplify](C26.lean#L20768)

```lean
theorem trAmplify (k : Nat) :
    4 * (2^k * 2^trGroups k) = 8^(k+1)
```


## Exercise 48.2 · A conservative budget. ★★

For ε equal to one quarter choose the group size and the number of groups with k equal to twenty. Verify that the failure estimate is below one millionth.

Checked inline · 48. Confidence is a separate resource · PDF code p. 277 · EPUB c48.xhtml · [C26.trBudget](C26.lean#L20785)

```lean
theorem trBudget : 16*4^2 * trGroups 20 = 10496 ∧
    1000000 < 2^20
```


## Lemma 48.3 · A median of three.

Given x at most y at most z, if at least two observations are in the closed integer interval from l to u, the middle one belongs to that interval.

Checked inline · 48. Confidence is a separate resource · PDF code p. 277 · EPUB c48.xhtml · [C26.trMedian](C26.lean#L20799)

```lean
theorem trMedian (l u x y z : Int) (a : x ≤ y) (b : y ≤ z)
    (h : (l ≤ x ∧ y ≤ u) ∨ (l ≤ y ∧ z ≤ u) ∨
      (l ≤ x ∧ z ≤ u)) : l ≤ y ∧ y ≤ u
```


## Exercise 48.4 · Repeated evidence. ★★★

Suppose all groups receive the same random response, which lies outside the requested interval with probability one eighth. For any odd group count find the probability of median failure. Compare with the independent estimate for nine groups.

Checked inline · 48. Confidence is a separate resource · PDF code p. 278 · EPUB c48.xhtml · [C26.trRepeat](C26.lean#L20813)

```lean
theorem trRepeat : 8^5 = 64 * 2^trGroups 4 ∧ 8 < 64
```


## Lemma 48.5 · One draw copied many times.

Let X be a real response and let A be its acceptance set. For any natural k, the median of 2k+1 copies of X is X on every outcome. The median fails on exactly the original failure event. In particular its failure probability remains one eighth when the initial risk is one eighth.

Checked inline · 48. Confidence is a separate resource · PDF code p. 278 · EPUB c48.xhtml · [C26.trSharedMedian](C26.lean#L20826)

```lean
theorem trSharedMedian {Ω : Type*} (k : ℕ)
    (X : Ω → ℝ) (A : Set ℝ) (P : Set Ω → ℝ)
    (h : P {ω | X ω ∉ A} = 1/8) :
    (∀ ω y, trIsMedian k (fun _ => X ω) y ↔ X ω = y) ∧
    P {ω | ∃ y, trIsMedian k (fun _ => X ω) y ∧ y ∉ A} = 1/8
```

- Checked inside [C26.trSharedMedian / median](C26.lean#L20831) · `(ω : Ω) (y : ℝ) : trIsMedian k (fun _ => X ω) y ↔ X ω = y`
- Checked inside [C26.trSharedMedian / same](C26.lean#L20839) · `: {ω | ∃ y, trIsMedian k (fun _ => X ω) y ∧ y ∉ A} = {ω | X ω ∉ A}`

## Theorem 48.6 · Averaging with only pairwise independence.

Take a positive number m of square integrable real readings of common mean t and common variance v. If every two distinct readings are independent, their average is square integrable, has mean t and has variance v divided by m.

Checked inline · 48. Confidence is a separate resource · PDF code p. 278 · EPUB c48.xhtml · [C26.trBatchLaw](C26.lean#L20862)

```lean
theorem trBatchLaw (X : Fin m → Ω → ℝ) (hm : 0 < m)
    (sq : ∀ i, MemLp (X i) 2 μ)
    (ind : Pairwise fun i j => IndepFun (X i) (X j) μ)
    {t v : ℝ} (mean : ∀ i, (∫ ω, X i ω ∂μ) = t)
    (var : ∀ i, variance (X i) μ = v) :
    MemLp (trBatch X) 2 μ ∧ (∫ ω, trBatch X ω ∂μ) = t ∧
    variance (trBatch X) μ = v / m
```

- Checked inside [C26.trBatchLaw / pos](C26.lean#L20869) · `: 0 < (m : ℝ)`
- Checked inside [C26.trBatchLaw / L](C26.lean#L20870) · `(i : Fin m) : Integrable (X i) μ`
- Checked inside [C26.trBatchLaw / total](C26.lean#L20879) · `: variance (∑ i, X i) μ = (m : ℝ) * v`
- Checked inside [C26.trBatchLaw / eq](C26.lean#L20884) · `: trBatch X = fun ω => (m : ℝ)⁻¹ * (∑ i, X i) ω`

## Theorem 48.7 · The price of a relative tolerance.

Suppose the readings in Theorem 48.6 have positive mean t and variance at most twice t squared. For any positive ε the probability of an error of the average of at least εt is at most two divided by mε².

Checked inline · 48. Confidence is a separate resource · PDF code p. 279 · EPUB c48.xhtml · [C26.trBatchRisk](C26.lean#L20899)

```lean
theorem trBatchRisk (X : Fin m → Ω → ℝ) (hm : 0 < m)
    (sq : ∀ i, MemLp (X i) 2 μ)
    (ind : Pairwise fun i j => IndepFun (X i) (X j) μ)
    {t v ε : ℝ} (mean : ∀ i, (∫ ω, X i ω ∂μ) = t)
    (var : ∀ i, variance (X i) μ = v)
    (ht : 0 < t) (he : 0 < ε) (cap : v ≤ 2 * t^2) :
    μ.real {ω | ε*t ≤ |trBatch X ω - t|} ≤
      2 / ((m : ℝ)*ε^2)
```

- Checked inside [C26.trBatchRisk / pos](C26.lean#L20907) · `: 0 < (m : ℝ)`
- Checked inside [C26.trBatchRisk / h](C26.lean#L20909) · `:= meas_ge_le_variance_div_sq ok (mul_pos he ht)`
- Checked inside [C26.trBatchRisk / bound](C26.lean#L20911) · `: v / m / (ε*t)^2 ≤ 2 / ((m : ℝ)*ε^2)`
- Checked inside [C26.trBatchRisk / tail](C26.lean#L20917) · `:= h.trans (ENNReal.ofReal_le_ofReal bound)`

## Corollary 48.8 · Failure probability at most one eighth.

Under the hypotheses of Theorem 48.7 take mε² at least sixteen. The chance of landing outside the closed interval from t minus εt to t plus εt is at most one eighth.

Checked inline · 48. Confidence is a separate resource · PDF code p. 279 · EPUB c48.xhtml · [C26.trBatchEighth](C26.lean#L20928)

```lean
theorem trBatchEighth (X : Fin m → Ω → ℝ) (hm : 0 < m)
    (sq : ∀ i, MemLp (X i) 2 μ)
    (ind : Pairwise fun i j => IndepFun (X i) (X j) μ)
    {t v ε : ℝ} (mean : ∀ i, (∫ ω, X i ω ∂μ) = t)
    (var : ∀ i, variance (X i) μ = v)
    (ht : 0 < t) (he : 0 < ε) (cap : v ≤ 2 * t^2)
    (size : 16 ≤ (m : ℝ)*ε^2) :
    μ.real {ω | trBatch X ω ∉ Set.Icc (t-ε*t) (t+ε*t)} ≤
      1/8
```

- Checked inside [C26.trBatchEighth / bad](C26.lean#L20937) · `: {ω | trBatch X ω ∉ Set.Icc (t-ε*t) (t+ε*t)} ⊆ {ω | ε*t ≤ |trBatch X ω - t|}`

## Lemma 48.9 · Ties do not create different answers.

Every list of 2k+1 real readings has exactly one median in the sense of Section 48.5. Indices remain distinct even if several readings are equal.

Checked inline · 48. Confidence is a separate resource · PDF code p. 280 · EPUB c48.xhtml · [C26.trOneMedian](C26.lean#L20964)

```lean
theorem trOneMedian (x : Fin (2*k+1) → ℝ) :
    ∃! y, trIsMedian k x y
```


## Lemma 48.10 · A failing median identifies k+1 bad indices.

If the median is outside a closed interval, there exists a set of exactly k+1 distinct original indices whose readings all lie outside that interval.

Checked inline · 48. Confidence is a separate resource · PDF code p. 280 · EPUB c48.xhtml · [C26.trBadIndices](C26.lean#L20979)

```lean
theorem trBadIndices (x : Fin (2*k+1) → ℝ) {y l u : ℝ}
    (med : trIsMedian k x y) (bad : y ∉ Set.Icc l u) :
    ∃ s : Finset (Fin (2*k+1)), s.card = k+1 ∧
      ∀ i ∈ s, x i ∉ Set.Icc l u
```

- Checked inside [C26.trBadIndices / takeBlock](C26.lean#L20985) · `(f : Fin (k+1) → Fin (2*k+1)) (inj : Function.Injective f) (miss : ∀ i, x (σ (f i)) ∉ Set.Icc l u) : ∃ s : Finset (Fin (2*k+1)), s.card = k+1 ∧ ∀ i ∈ s, x i ∉ Set.Icc l u`
- Checked inside [C26.trBadIndices / le](C26.lean#L21003) · `: f i ≤ c`
- Checked inside [C26.trBadIndices / high](C26.lean#L21007) · `: u < x (σ c)`
- Checked inside [C26.trBadIndices / le](C26.lean#L21016) · `: c ≤ f i`

## Lemma 48.11 · The cost of a specified witness.

For mutually independent failure events of probability at most one eighth, the probability of simultaneous failure at every index of a given finite set s is at most one eighth raised to the size of s.

Checked inline · 48. Confidence is a separate resource · PDF code p. 280 · EPUB c48.xhtml · [C26.trWitnessRisk](C26.lean#L21033)

```lean
omit [IsProbabilityMeasure μ] in
theorem trWitnessRisk {ι : Type} (B : ι → Set Ω)
    (ind : iIndepSet B μ) (cap : ∀ i, μ.real (B i) ≤ 1/8)
    (s : Finset ι) :
    μ.real (⋂ i ∈ s, B i) ≤ (1/8 : ℝ)^s.card
```

- Checked inside [C26.trWitnessRisk / eq](C26.lean#L21037) · `: μ.real (⋂ i ∈ s, B i) = ∏ i ∈ s, μ.real (B i)`

## Theorem 48.12 · A bound for the returned reading.

Let 2k+1 real group responses target the same closed interval. Suppose their failure events are mutually independent and each has probability at most one eighth. The probability that the median misses the interval is at most 1/(4·2ᵏ).

Checked inline · 48. Confidence is a separate resource · PDF code p. 281 · EPUB c48.xhtml · [C26.trMedianRisk](C26.lean#L21050)

```lean
theorem trMedianRisk (Y : Fin (2*k+1) → Ω → ℝ) (l u : ℝ)
    (ind : iIndepSet (fun i => {ω | Y i ω ∉ Set.Icc l u}) μ)
    (cap : ∀ i, μ.real {ω | Y i ω ∉ Set.Icc l u} ≤ 1/8) :
    μ.real {ω | ∃ y, trIsMedian k (fun i => Y i ω) y ∧
      y ∉ Set.Icc l u} ≤ 1 / (4 * 2^k)
```

- Checked inside [C26.trMedianRisk / sub](C26.lean#L21059) · `: {ω | ∃ y, trIsMedian k (fun i => Y i ω) y ∧ y ∉ Set.Icc l u} ⊆ ⋃ s ∈ C, hit s`
- Checked inside [C26.trMedianRisk / card](C26.lean#L21065) · `: C.card ≤ 2^(2*k+1)`
- Checked inside [C26.trMedianRisk / le](C26.lean#L21066) · `: C ⊆ U.powerset`
- Checked inside [C26.trMedianRisk / cast](C26.lean#L21070) · `: (C.card : ℝ) ≤ 2^(2*k+1)`
- Checked inside [C26.trMedianRisk / h](C26.lean#L21077) · `:= trWitnessRisk B ind cap s`
- Checked inside [C26.trMedianRisk / h](C26.lean#L21084) · `: (4 : ℝ) * (2^k * 2^(2*k+1)) = 8^(k+1)`

## Theorem 48.13 · Median of group averages.

Within each of 2k+1 groups take m pairwise independent readings. Assume all readings are square integrable with the same positive mean t and the same variance at most 2t². Choose a positive tolerance ε with mε² at least sixteen. Assume the events that the individual averages miss the target interval are mutually independent. Then on each outcome the median is unique. The probability of a relative error strictly above ε is at most 1/(4·2ᵏ).

Checked inline · 48. Confidence is a separate resource · PDF code p. 281 · EPUB c48.xhtml · [C26.trMedianOfBatches](C26.lean#L21104)

```lean
theorem trMedianOfBatches
    (X : Fin (2*k+1) → Fin m → Ω → ℝ)
    (sq : ∀ i j, MemLp (X i j) 2 μ)
    (ind : ∀ i, Pairwise fun j r => IndepFun (X i j) (X i r) μ)
    {t v ε : ℝ} (mean : ∀ i j, (∫ ω, X i j ω ∂μ) = t)
    (var : ∀ i j, variance (X i j) μ = v)
    (ht : 0 < t) (he : 0 < ε) (cap : v ≤ 2 * t^2)
    (size : 16 ≤ (m : ℝ)*ε^2)
    (groups : iIndepSet (fun i =>
      {ω | trBatch (X i) ω ∉ Set.Icc (t-ε*t) (t+ε*t)}) μ) :
    let Y := fun ω i => trBatch (X i) ω
    (∀ ω, ∃! y, trIsMedian k (Y ω) y) ∧
    μ.real {ω | ∃ y, trIsMedian k (Y ω) y ∧
      ε*t < |y-t|} ≤ 1 / (4 * 2^k)
```

- Checked inside [C26.trMedianOfBatches / hm](C26.lean#L21119) · `: 0 < m`
- Checked inside [C26.trMedianOfBatches / e](C26.lean#L21121) · `: m = 0`
- Checked inside [C26.trMedianOfBatches / one](C26.lean#L21123) · `:= fun i => trBatchEighth (X i) hm (sq i) (ind i) (mean i) (var i) ht he cap size`
- Checked inside [C26.trMedianOfBatches / event](C26.lean#L21126) · `(y : ℝ) : ε*t < |y-t| ↔ y ∉ Set.Icc (t-ε*t) (t+ε*t)`

## Corollary 48.14 · Spending the budget from Exercise 48.2.

Take 41 groups of 256 readings at relative tolerance one quarter. Under the moment and independence hypotheses of Theorem 48.13 the probability of exceeding that tolerance is strictly below one millionth.

Checked inline · 48. Confidence is a separate resource · PDF code p. 282 · EPUB c48.xhtml · [C26.trMillionth](C26.lean#L21142)

```lean
theorem trMillionth (X : Fin 41 → Fin 256 → Ω → ℝ)
    (sq : ∀ i j, MemLp (X i j) 2 μ)
    (ind : ∀ i, Pairwise fun j r => IndepFun (X i j) (X i r) μ)
    {t v : ℝ} (mean : ∀ i j, (∫ ω, X i j ω ∂μ) = t)
    (var : ∀ i j, variance (X i j) μ = v)
    (ht : 0 < t) (cap : v ≤ 2 * t^2)
    (groups : iIndepSet (fun i =>
      {ω | trBatch (X i) ω ∉
        Set.Icc (t-(1/4)*t) (t+(1/4)*t)}) μ) :
    μ.real {ω | ∃ y, trIsMedian 20
      (fun i => trBatch (X i) ω) y ∧
      (1/4)*t < |y-t|} < 1 / 1000000
```

- Checked inside [C26.trMillionth / h](C26.lean#L21154) · `:= trMedianOfBatches (k := 20) (ε := 1/4) X sq ind mean var ht (by norm_num) cap (by norm_num) groups`

## Lemma 48.15 · From independent outputs to independent failures.

Suppose the real outputs of the groups are measurable and mutually independent. Fix one closed target interval. The events that the individual outputs miss this interval are mutually independent.

Checked inline · 48. Confidence is a separate resource · PDF code p. 282 · EPUB c48.xhtml · [C26.trIndependentMisses](C26.lean#L21171)

```lean
theorem trIndependentMisses {ι Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} (Y : ι → Ω → ℝ)
    (meas : ∀ i, Measurable (Y i)) (ind : iIndepFun Y μ)
    (l u : ℝ) :
    iIndepSet (fun i => {ω | Y i ω ∉ Set.Icc l u}) μ
```

- Checked inside [C26.trIndependentMisses / hb](C26.lean#L21177) · `: MeasurableSet B`

## Proposition 48.16 · The price of a single certificate.

At tolerance one quarter the upper bound of Theorem 48.7 for a single average is at most one millionth exactly when the positive integer number of readings is at least 32,000,000. The 10,496 readings in Corollary 48.14 are fewer than one three-thousandth of that budget.

Checked inline · 48. Confidence is a separate resource · PDF code p. 283 · EPUB c48.xhtml · [C26.trSingleBudget](C26.lean#L21194)

```lean
theorem trSingleBudget (m : ℕ) (hm : 0 < m) :
    (2 / ((m : ℝ)*(1/4)^2) ≤ 1/1000000 ↔
      32000000 ≤ m) ∧
    3000 * (16 * 4^2 * trGroups 20) < 32000000
```

- Checked inside [C26.trSingleBudget / pos](C26.lean#L21199) · `: 0 < (m : ℝ)`
- Checked inside [C26.trSingleBudget / threshold](C26.lean#L21200) · `: 32000000 ≤ m ↔ (32000000 : ℝ) ≤ m`

## Lemma 48.17 · Checking the one-probe hypotheses.

Let A be a nonzero real positive semidefinite matrix. Its trace is positive. Its quadratic reading on a standard Gaussian vector is square integrable, has mean the trace and has variance at most twice the squared trace.

Checked inline · 48. Confidence is a separate resource · PDF code p. 283 · EPUB c48.xhtml · [C26.trGaussianInputs](C26.lean#L21226)

```lean
theorem trGaussianInputs (A : Matrix ι ι ℝ)
    (h : A.PosSemidef) (ne : A ≠ 0) :
    let Q := fun z => ⟪z, A.toEuclideanLin z⟫_ℝ
    let ν := stdGaussian (EuclideanSpace ℝ ι)
    0 < A.trace ∧ MemLp Q 2 ν ∧
    (∫ z, Q z ∂ν) = A.trace ∧ variance Q ν ≤ 2*A.trace^2
```

- Checked inside [C26.trGaussianInputs / pos](C26.lean#L21234) · `: 0 < B`
- Checked inside [C26.trGaussianInputs / bound](C26.lean#L21235) · `: B ≤ A.trace^2`
- Checked inside [C26.trGaussianInputs / ht](C26.lean#L21236) · `: 0 < A.trace`
- Checked inside [C26.trGaussianInputs / e](C26.lean#L21239) · `: 0 < A.trace^2`
- Checked inside [C26.trGaussianInputs / cont](C26.lean#L21242) · `: Continuous Q`
- Checked inside [C26.trGaussianInputs / mean](C26.lean#L21245) · `: (∫ z, Q z ∂ν) = A.trace`
- Checked inside [C26.trGaussianInputs / var](C26.lean#L21247) · `: variance Q ν = 2*B`

## Theorem 48.18 · One Gaussian group from start to finish.

For the same matrix, take m pairwise independent standard Gaussian vectors on any common probability space. If ε is positive and mε² is at least sixteen, the probability that the average quadratic reading misses the closed relative tolerance interval is at most one eighth.

Checked inline · 48. Confidence is a separate resource · PDF code p. 284 · EPUB c48.xhtml · [C26.trGaussianEighth](C26.lean#L21264)

```lean
theorem trGaussianEighth {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ}
    (A : Matrix ι ι ℝ) (h : A.PosSemidef) (ne : A ≠ 0)
    (Z : Fin m → Ω → EuclideanSpace ℝ ι)
    (law : ∀ i, MeasurePreserving (Z i) μ
      (stdGaussian (EuclideanSpace ℝ ι)))
    (ind : Pairwise fun i j => IndepFun (Z i) (Z j) μ)
    {ε : ℝ} (he : 0 < ε) (size : 16 ≤ (m : ℝ)*ε^2) :
    let Q := fun z => ⟪z, A.toEuclideanLin z⟫_ℝ
    let X := fun i => Q ∘ Z i
    μ.real {ω | trBatch X ω ∉
      Set.Icc (A.trace-ε*A.trace) (A.trace+ε*A.trace)} ≤
      1/8
```

- Checked inside [C26.trGaussianEighth / cont](C26.lean#L21279) · `: Continuous Q`
- Checked inside [C26.trGaussianEighth / hm](C26.lean#L21282) · `: 0 < m`
- Checked inside [C26.trGaussianEighth / e](C26.lean#L21284) · `: m = 0`
- Checked inside [C26.trGaussianEighth / each](C26.lean#L21287) · `(i : Fin m) : MemLp (X i) 2 μ`
- Checked inside [C26.trGaussianEighth / pair](C26.lean#L21289) · `: Pairwise fun i j => IndepFun (X i) (X j) μ`
- Checked inside [C26.trGaussianEighth / e](C26.lean#L21291) · `(i : Fin m) : (∫ ω, X i ω ∂μ) = A.trace`
- Checked inside [C26.trGaussianEighth / v](C26.lean#L21296) · `(i : Fin m) : variance (X i) μ = variance Q ν`

## Counterexample 48.19 · Conditioning can destroy the guarantee.

Estimate the trace of the inverse of the one by one identity. Choose a uniform seed from zero through seven to set a scalar approximate inverse. Seed zero gives the multiplier two and the other seeds give one. Every group applies this same approximate inverse to a unit input and reports its output. Use the acceptance interval from three quarters to five quarters. For any odd number of groups the median has failure probability one eighth. Conditional on the exceptional seed, failure has probability one.

Checked inline · 48. Confidence is a separate resource · PDF code p. 284 · EPUB c48.xhtml · [C26.trSharedSeed](C26.lean#L21316)

```lean
theorem trSharedSeed (k : ℕ) :
    let X := fun s : Fin 8 => (if s = 0 then (2 : ℝ) else 1)*1
    let A := Set.Icc (3/4 : ℝ) (5/4)
    let P := fun E : Set (Fin 8) =>
      (E.toFinset.card : ℝ) / 8
    let B := {s | ∃ y, trIsMedian k (fun _ => X s) y ∧ y ∉ A}
    P {s | X s ∉ A} = 1/8 ∧ B = {0} ∧ P B = 1/8 ∧
      P (B ∩ {0}) / P {0} = 1 ∧ 1/64 < P B
```

- Checked inside [C26.trSharedSeed / event](C26.lean#L21325) · `: {s | X s ∉ A} = ({0} : Set (Fin 8))`
- Checked inside [C26.trSharedSeed / mass](C26.lean#L21328) · `: P {0} = 1/8`
- Checked inside [C26.trSharedSeed / risk](C26.lean#L21336) · `: P {s | X s ∉ A} = 1/8`
- Checked inside [C26.trSharedSeed / med](C26.lean#L21337) · `:= trSharedMedian k X A P risk`
- Checked inside [C26.trSharedSeed / same](C26.lean#L21338) · `: B = {0}`

## Proposition 49.1 · A rotated decomposition.

Compress an integral symmetric plane matrix to the diagonal line and its perpendicular. The two Rayleigh quotients add to the trace.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 285 · EPUB c49.xhtml · [C26.trRotated](C26.lean#L21374)

```lean
theorem trRotated (a b d : Int) :
    trCompression a b d + trComplement a b d = 2*(a+d)
```


## Exercise 49.2 · A smaller residual can have more noise. ★★★

Check the two full probe values and the two deflated values for this identity. Compute the resulting variance.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 285 · EPUB c49.xhtml · [C26.trMoreNoise](C26.lean#L21391)

```lean
theorem trMoreNoise :
    trProbe 1 0 1 1 1 = 2 ∧ trProbe 1 0 1 1 (-1) = 2 ∧
    2 + trProbe 1 (-1) 1 1 1 = 2 ∧
    2 + trProbe 1 (-1) 1 1 (-1) = 6
```


## Lemma 49.3 · Mixture with constant mean.

Two experiments have group totals mτ and nτ and are combined without rescaling their observations. The resulting total is exactly (m+n)τ.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 286 · EPUB c49.xhtml · [C26.trMix](C26.lean#L21407)

```lean
theorem trMix (m n t a b : Int) (ha : a = m*t) (hb : b = n*t) :
    a+b = (m+n)*t
```


## Exercise 49.4 · Count the passes. ★★

A pilot uses h products at once. It returns r columns. An exact compression and s independent corrections are required. How many further products and adaptive batches are necessary for the procedure above?

Checked inline · 49. Pay exactly for a subspace · PDF code p. 286 · EPUB c49.xhtml · [C26.trCost](C26.lean#L21420)

```lean
theorem trCost (h r s : Nat) (hr : r ≤ h) :
    h+r+s ≤ 2*h+s
```


## Example 49.5 · Losing the diagonal advantage.

In the plane identity example, diagonal-line deflation gives the values one and three with probability one half each, mean two and variance one. The original variance is zero. The squared Frobenius norm drops from two to one.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 286 · EPUB c49.xhtml · [C26.trPlaneLaw](C26.lean#L21439)

```lean
theorem trPlaneLaw :
    trMean4 (fun x y => if trPlane x y = 1 then 1 else 0) = 1/2 ∧
    trMean4 (fun x y => if trPlane x y = 3 then 1 else 0) = 1/2 ∧
    trMean4 trPlane = 2 ∧
    trMean4 (fun x y => (trPlane x y - 2)^2) = 1 ∧
    trMean4 (fun x y => (x^2 + y^2 - 2)^2) = 0 ∧
    trFrob2 1 0 0 1 = 2 ∧
    trFrob2 (1/2) (-1/2) (-1/2) (1/2) = 1
```


## Proposition 49.6 · The second request contains both contributions.

Suppose h pilot requests determine r basis columns with r at most h. There are s correction probes. If h and s are positive, the procedure can use two nonempty batches with a total of h+r+s requests, at most 2h+s. Both scalar contributions are recoverable from the second response.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 287 · EPUB c49.xhtml · [C26.trBatched](C26.lean#L21459)

```lean
theorem trBatched {V : Type*} (A : V → V) (pair : V → V → ℝ)
    (h r s : ℕ) (pilot : Fin h → V)
    (basis : (Fin h → V) → Fin r → V)
    (project : (Fin r → V) → V → V) (z : Fin s → V)
    (hr : r ≤ h) (hh : 0 < h) (hs : 0 < s) :
    let q := basis (trRequest A pilot)
    let w := fun i => project q (z i)
    let batch : Fin r ⊕ Fin s → V := Sum.elim q w
    let y := trRequest A batch
    0 < Fintype.card (Fin h) ∧ 0 < Fintype.card (Fin r ⊕ Fin s) ∧
    Fintype.card (Fin h) + Fintype.card (Fin r ⊕ Fin s) ≤ 2*h+s ∧
    (∑ i, pair (q i) (y (.inl i))) +
      (∑ i, pair (w i) (y (.inr i)))/(s:ℝ) =
    (∑ i, pair (q i) (A (q i))) +
      (∑ i, pair (w i) (A (w i)))/(s:ℝ)
```


## Lemma 49.7 · The two projectors.

Suppose Q is real and QᵀQ = I. Put P = QQᵀ and D = I−P. Each matrix is symmetric and idempotent. Their products in either order vanish, and their sum is the identity.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 287 · EPUB c49.xhtml · [C26.trProjectors](C26.lean#L21498)

```lean
theorem trProjectors (Q : Matrix ι κ ℝ) (h : Qᵀ * Q = 1) :
    let P := Q * Qᵀ
    let D := 1 - P
    Pᵀ = P ∧ Dᵀ = D ∧ P * P = P ∧ D * D = D ∧
      P * D = 0 ∧ D * P = 0 ∧ P + D = 1
```

- Checked inside [C26.trProjectors / pt](C26.lean#L21504) · `: Pᵀ = P`
- Checked inside [C26.trProjectors / dt](C26.lean#L21507) · `: Dᵀ = D`
- Checked inside [C26.trProjectors / pp](C26.lean#L21510) · `: P * P = P`
- Checked inside [C26.trProjectors / pd](C26.lean#L21514) · `: P * D = 0`
- Checked inside [C26.trProjectors / dp](C26.lean#L21517) · `: D * P = 0`

## Theorem 49.8 · Splitting the trace.

For any real square A on the row labels and Q as above, the two mixed blocks PAD and DAP have trace zero. The trace of A equals the trace of QᵀAQ plus the trace of DAD.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 288 · EPUB c49.xhtml · [C26.trTraceSplit](C26.lean#L21533)

```lean
theorem trTraceSplit (A : Matrix ι ι ℝ) (Q : Matrix ι κ ℝ)
    (h : Qᵀ * Q = 1) :
    let P := Q * Qᵀ
    let D := 1 - P
    (P * A * D).trace = 0 ∧ (D * A * P).trace = 0 ∧
    A.trace = (Qᵀ * A * Q).trace + (D * A * D).trace
```

- Checked inside [C26.trTraceSplit / x](C26.lean#L21541) · `: (P * A * D).trace = 0`
- Checked inside [C26.trTraceSplit / y](C26.lean#L21543) · `: (D * A * P).trace = 0`
- Checked inside [C26.trTraceSplit / left](C26.lean#L21545) · `: (P * A * P).trace = (Qᵀ * A * Q).trace`

## Proposition 49.9 · Paying for the columns.

For any real Q, the trace of the compression is the sum over its columns of their inner products with their images under A.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 288 · EPUB c49.xhtml · [C26.trPayColumns](C26.lean#L21564)

```lean
omit [DecidableEq ι] [DecidableEq κ] in
theorem trPayColumns (A : Matrix ι ι ℝ) (Q : Matrix ι κ ℝ) :
    (Qᵀ * A * Q).trace =
      ∑ j, dotProduct (fun i => Q i j) (A *ᵥ (fun i => Q i j))
```


## Proposition 49.10 · One product for a correction.

For Q as in Lemma 49.7 and any real vector z, the residual u = Dz equals z−Q(Qᵀz), and Du = u. The quadratic reading of DAD at z is the dot product of u with Au.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 288 · EPUB c49.xhtml · [C26.trOneRead](C26.lean#L21577)

```lean
theorem trOneRead (A : Matrix ι ι ℝ) (Q : Matrix ι κ ℝ)
    (h : Qᵀ * Q = 1) (z : ι → ℝ) :
    let D := 1 - Q * Qᵀ
    let u := D *ᵥ z
    u = z - Q *ᵥ (Qᵀ *ᵥ z) ∧ D *ᵥ u = u ∧
      dotProduct z ((D * A * D) *ᵥ z) = dotProduct u (A *ᵥ u)
```

- Checked inside [C26.trOneRead / move](C26.lean#L21590) · `: z ᵥ* D = D *ᵥ z`

## Lemma 49.11 · Row lengths as a trace.

For any real rectangular matrix M, E(M) is the trace of MMᵀ.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 288 · EPUB c49.xhtml · [C26.trEnergyTrace](C26.lean#L21619)

```lean
theorem trEnergyTrace (M : Matrix ι κ ℝ) :
    trEnergy M = (M * Mᵀ).trace
```


## Lemma 49.12 · A projected row length.

Let B be a symmetric idempotent on the column labels of M. The energy of MB is the trace of MBMᵀ.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 289 · EPUB c49.xhtml · [C26.trProjectedEnergy](C26.lean#L21635)

```lean
theorem trProjectedEnergy (M : Matrix ι κ ℝ)
    (B : Matrix κ κ ℝ) (sym : Bᵀ = B) (idem : B * B = B) :
    trEnergy (M * B) = (M * B * Mᵀ).trace
```


## Theorem 49.13 · The exact cost of the second projection.

With Q, P and D as in Lemma 49.7, the difference between E(DA) and E(DAD) is E(DAP). In particular E(DAD) is at most E(DA). Equality holds precisely when DAP vanishes.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 289 · EPUB c49.xhtml · [C26.trComplementLoss](C26.lean#L21650)

```lean
theorem trComplementLoss (A : Matrix ι ι ℝ)
    (Q : Matrix ι κ ℝ) (h : Qᵀ * Q = 1) :
    let P := Q * Qᵀ
    let D := 1 - P
    let M := D * A
    trEnergy M - trEnergy (M * D) = trEnergy (M * P) ∧
    trEnergy (M * D) ≤ trEnergy M ∧
    (trEnergy (M * D) = trEnergy M ↔ M * P = 0)
```

- Checked inside [C26.trComplementLoss / split](C26.lean#L21660) · `: trEnergy (M * P) + trEnergy (M * D) = trEnergy M`
- Checked inside [C26.trComplementLoss / nn](C26.lean#L21665) · `: 0 ≤ trEnergy (M * P)`
- Checked inside [C26.trComplementLoss / test](C26.lean#L21669) · `: 0 < trEnergy (M * P) ↔ M * P ≠ 0`
- Checked inside [C26.trComplementLoss / z](C26.lean#L21677) · `: trEnergy (M * P) = 0`

## Corollary 49.14 · Testing invariance with vectors.

The obstruction DAP vanishes if and only if D annihilates A applied to every vector of the form Px. In this case P fixes each such output.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 289 · EPUB c49.xhtml · [C26.trInvariant](C26.lean#L21687)

```lean
theorem trInvariant (A P : Matrix ι ι ℝ) :
    (1 - P) * A * P = 0 ↔
      ∀ x : ι → ℝ, P *ᵥ (A *ᵥ (P *ᵥ x)) =
        A *ᵥ (P *ᵥ x)
```

- Checked inside [C26.trInvariant / test](C26.lean#L21691) · `(x : ι → ℝ) : ((1 - P) * A * P) *ᵥ x = 0 ↔ P *ᵥ (A *ᵥ (P *ᵥ x)) = A *ᵥ (P *ᵥ x)`
- Checked inside [C26.trInvariant / v](C26.lean#L21702) · `:= congrFun ((test (Pi.single j 1)).mpr (h (Pi.single j 1))) i`

## Lemma 49.15 · Reading a matrix entry by entry.

For any real square B and vector x, the dot product of x with Bx is the sum of Bᵢⱼ xᵢ xⱼ over all ordered pairs. For a sign vector the formula agrees with the reading used in Chapter 47.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 290 · EPUB c49.xhtml · [C26.trExpandReading](C26.lean#L21726)

```lean
theorem trExpandReading (B : Matrix ι ι ℝ) :
    (∀ x : ι → ℝ, dotProduct x (B *ᵥ x) =
      ∑ i, ∑ j, B i j * (x i * x j)) ∧
    (∀ z : ι → Bool, dotProduct (trCoordinate z) (B *ᵥ trCoordinate z) =
      trRealProbe B z)
```

- Checked inside [C26.trExpandReading / expand](C26.lean#L21731) · `(x : ι → ℝ) : dotProduct x (B *ᵥ x) = ∑ i, ∑ j, B i j * (x i * x j)`

## Theorem 49.16 · A trace without symmetry.

For any fixed real square B and isotropic Z the reading ZᵀBZ is integrable and its expectation is the trace of B.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 290 · EPUB c49.xhtml · [C26.trIsotropicMean](C26.lean#L21749)

```lean
theorem trIsotropicMean (B : Matrix ι ι ℝ) (Z : Ω → ι → ℝ)
    (prod : ∀ i j, Integrable (fun ω => Z ω i * Z ω j) μ)
    (iso : ∀ i j, (∫ ω, Z ω i * Z ω j ∂μ) =
      if i = j then 1 else 0) :
    let T := fun ω => dotProduct (Z ω) (B *ᵥ Z ω)
    Integrable T μ ∧ (∫ ω, T ω ∂μ) = B.trace
```

- Checked inside [C26.trIsotropicMean / each](C26.lean#L21756) · `(i j) : Integrable (fun ω => B i j * (Z ω i * Z ω j)) μ`
- Checked inside [C26.trIsotropicMean / row](C26.lean#L21759) · `(i) : Integrable (fun ω => ∑ j, B i j * (Z ω i * Z ω j)) μ`

## Theorem 49.17 · An unbiased correction for every fixed pilot.

Let Q have orthonormal columns and let Z have the stated isotropic law with Q fixed. Add the trace of the compression to the dot product of DZ with its image under A. This estimate is integrable and has mean equal to the trace of A.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 290 · EPUB c49.xhtml · [C26.trFixedPilot](C26.lean#L21783)

```lean
theorem trFixedPilot (A : Matrix ι ι ℝ) (Q : Matrix ι κ ℝ)
    (h : Qᵀ * Q = 1) (Z : Ω → ι → ℝ)
    (prod : ∀ i j, Integrable (fun ω => Z ω i * Z ω j) μ)
    (iso : ∀ i j, (∫ ω, Z ω i * Z ω j ∂μ) =
      if i = j then 1 else 0) :
    let D := 1 - Q * Qᵀ
    let u := fun ω => D *ᵥ Z ω
    let T := fun ω => (Qᵀ * A * Q).trace +
      dotProduct (u ω) (A *ᵥ u ω)
    Integrable T μ ∧ (∫ ω, T ω ∂μ) = A.trace
```

- Checked inside [C26.trFixedPilot / both](C26.lean#L21797) · `: Integrable Y μ ∧ (∫ ω, Y ω ∂μ) = B.trace`
- Checked inside [C26.trFixedPilot / eq](C26.lean#L21799) · `: T = fun ω => c + Y ω`

## Example 49.18 · Isotropic with a nonzero mean.

In n positive dimensions choose j uniformly and use the jth coordinate vector scaled by the square root of n. Every coordinate has positive mean. The matrix of second moments is the identity.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 291 · EPUB c49.xhtml · [C26.trSpikeLaw](C26.lean#L21828)

```lean
theorem trSpikeLaw (hn : 0 < n) :
    (∀ i : Fin n, 0 < (∑ j, trSpike j i) / (n : ℝ)) ∧
    (∀ i k : Fin n, (∑ j, trSpike j i * trSpike j k) /
      (n : ℝ) = if i = k then 1 else 0)
```

- Checked inside [C26.trSpikeLaw / pos](C26.lean#L21832) · `: 0 < (n : ℝ)`
- Checked inside [C26.trSpikeLaw / e](C26.lean#L21835) · `: (∑ j, trSpike j i) = Real.sqrt (n : ℝ)`

## Counterexample 49.19 · An isotropic probe with zero residual.

Estimate the trace of the identity in dimension n greater than one. Use the same j to choose both the coordinate probe of Example 49.18 and the single unscaled basis column. The algorithm returns one for every j. The trace is n.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 291 · EPUB c49.xhtml · [C26.trSpikeBias](C26.lean#L21861)

```lean
theorem trSpikeBias (hn : 1 < n) (j : Fin n) :
    let Q := trPilotColumn j
    let A : Matrix (Fin n) (Fin n) ℝ := 1
    let u := (1 - Q * Qᵀ) *ᵥ trSpike j
    Qᵀ * Q = 1 ∧ u = 0 ∧
    (Qᵀ * A * Q).trace + dotProduct u (A *ᵥ u) = 1 ∧
    A.trace = (n : ℝ) ∧ 1 < A.trace
```

- Checked inside [C26.trSpikeBias / gram](C26.lean#L21869) · `: Qᵀ * Q = 1`
- Checked inside [C26.trSpikeBias / e](C26.lean#L21871) · `: a = b`
- Checked inside [C26.trSpikeBias / coeff](C26.lean#L21874) · `(k : Fin 1) : (Qᵀ *ᵥ trSpike j) k = Real.sqrt (n : ℝ)`
- Checked inside [C26.trSpikeBias / zero](C26.lean#L21877) · `: u = 0`
- Checked inside [C26.trSpikeBias / t](C26.lean#L21885) · `: A.trace = (n : ℝ)`

## Lemma 49.20 · Integrating any reading of the signs.

If Z has the uniform law on the full sign cube, the expectation of any real function of Z is its sum over the cube divided by the number of vertices.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 292 · EPUB c49.xhtml · [C26.trUniformCube](C26.lean#L21911)

```lean
theorem trUniformCube [DecidableEq ι] (Z : Ω → ι → Bool)
    (law : HasLaw Z (uniformOn Set.univ) μ)
    (f : (ι → Bool) → ℝ) :
    (∫ ω, f (Z ω) ∂μ) =
      (∑ z, f z) / (Fintype.card (ι → Bool) : ℝ)
```

- Checked inside [C26.trUniformCube / fm](C26.lean#L21916) · `: Measurable f`
- Checked inside [C26.trUniformCube / unif](C26.lean#L21917) · `: uniformOn (Set.univ : Set (ι → Bool)) = (Fintype.card (ι → Bool) : ENNReal)⁻¹ • Measure.count`

## Proposition 49.21 · Transporting the census.

For a fixed real symmetric matrix B, the quadratic reading of a uniform sign probe on any probability space is square integrable with mean the trace. Its variance is twice E(B) less twice the sum of its squared diagonal entries.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 292 · EPUB c49.xhtml · [C26.trSignsOnSpace](C26.lean#L21936)

```lean
theorem trSignsOnSpace (B : Matrix ι ι ℝ) (sym : Bᵀ = B)
    (Z : Ω → ι → Bool) (law : HasLaw Z (uniformOn Set.univ) μ) :
    let T := fun ω => trRealProbe B (Z ω)
    MemLp T 2 μ ∧ (∫ ω, T ω ∂μ) = B.trace ∧
    variance T μ = 2 * (trEnergy B - ∑ i, (B i i)^2)
```

- Checked inside [C26.trSignsOnSpace / bm](C26.lean#L21942) · `: Measurable (trRealProbe B)`
- Checked inside [C26.trSignsOnSpace / tm](C26.lean#L21943) · `: AEMeasurable T μ`
- Checked inside [C26.trSignsOnSpace / square](C26.lean#L21946) · `: MemLp T 2 μ`
- Checked inside [C26.trSignsOnSpace / entry](C26.lean#L21949) · `(i j) : B i j = B j i`
- Checked inside [C26.trSignsOnSpace / mean](C26.lean#L21951) · `: (∫ ω, T ω ∂μ) = B.trace`

## Theorem 49.22 · The conditional error of s corrections.

Fix real symmetric A and a basis Q with orthonormal columns. Take s positive, with pairwise independent uniform sign probes. Add the exact trace contribution to the average of the s complementary readings. This estimator is square integrable, its mean is the trace of A and its variance is at most twice E(DA) divided by s.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 293 · EPUB c49.xhtml · [C26.trSignCorrections](C26.lean#L21969)

```lean
theorem trSignCorrections {s : ℕ} (hs : 0 < s)
    (A : Matrix ι ι ℝ) (sym : Aᵀ = A)
    (Q : Matrix ι κ ℝ) (h : Qᵀ * Q = 1)
    (Z : Fin s → Ω → ι → Bool)
    (law : ∀ i, HasLaw (Z i) (uniformOn Set.univ) μ)
    (ind : Pairwise fun i j => IndepFun (Z i) (Z j) μ) :
    let D := 1 - Q * Qᵀ
    let u := fun i ω => D *ᵥ trCoordinate (Z i ω)
    let X := fun i ω => dotProduct (u i ω) (A *ᵥ u i ω)
    let T := fun ω => (Qᵀ * A * Q).trace + trBatch X ω
    MemLp T 2 μ ∧ (∫ ω, T ω ∂μ) = A.trace ∧
      variance T μ ≤ 2 * trEnergy (D * A) / s
```

- Checked inside [C26.trSignCorrections / dt](C26.lean#L21984) · `: Dᵀ = D`
- Checked inside [C26.trSignCorrections / bt](C26.lean#L21985) · `: Bᵀ = B`
- Checked inside [C26.trSignCorrections / eq](C26.lean#L21988) · `(i : Fin s) : X i = trRealProbe B ∘ Z i`
- Checked inside [C26.trSignCorrections / fm](C26.lean#L21992) · `: Measurable (trRealProbe B)`
- Checked inside [C26.trSignCorrections / pair](C26.lean#L21993) · `: Pairwise fun i j => IndepFun (X i) (X j) μ`
- Checked inside [C26.trSignCorrections / moments](C26.lean#L21998) · `(i : Fin s) : MemLp (X i) 2 μ ∧ (∫ ω, X i ω ∂μ) = B.trace ∧ variance (X i) μ = v`

## Proposition 49.23 · Finite pilot laws.

Suppose a pilot has finitely many possible outputs with nonnegative probabilities adding to one. For each output take a square-integrable estimate with mean t on its own probe space. The weighted mean of the estimates is t and the mean squared error of the two-stage procedure is the weighted sum of the probe variances.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 293 · EPUB c49.xhtml · [C26.trPilotRisk](C26.lean#L22034)

```lean
theorem trPilotRisk (w : J → ℝ) (mass : ∑ j, w j = 1)
    {Ω : J → Type} [∀ j, MeasurableSpace (Ω j)]
    (μ : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)]
    (T : ∀ j, Ω j → ℝ) (sq : ∀ j, MemLp (T j) 2 (μ j))
    (t : ℝ) (mean : ∀ j, (∫ x, T j x ∂μ j) = t) :
    (∑ j, w j * ∫ x, T j x ∂μ j) = t ∧
    (∀ j, Integrable (fun x => (T j x - t)^2) (μ j)) ∧
    (∑ j, w j * ∫ x, (T j x - t)^2 ∂μ j) =
      ∑ j, w j * variance (T j) (μ j)
```

- Checked inside [C26.trPilotRisk / e](C26.lean#L22047) · `: MemLp (fun x => T j x - t) 2 (μ j)`

## Corollary 49.24 · Budget the average residual.

Suppose the hypotheses of Proposition 49.23 hold and the jth variance is at most twice a nonnegative amount eⱼ divided by a fixed positive probe count s. If the weighted average of these amounts is at most L then the unconditional mean squared error is at most 2L/s.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 294 · EPUB c49.xhtml · [C26.trAverageResidual](C26.lean#L22061)

```lean
theorem trAverageResidual (w : J → ℝ) (nn : ∀ j, 0 ≤ w j)
    (mass : ∑ j, w j = 1)
    {Ω : J → Type} [∀ j, MeasurableSpace (Ω j)]
    (μ : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (μ j)]
    (T : ∀ j, Ω j → ℝ) (sq : ∀ j, MemLp (T j) 2 (μ j))
    (t : ℝ) (mean : ∀ j, (∫ x, T j x ∂μ j) = t)
    (s : ℕ) (hs : 0 < s) (e : J → ℝ) (L : ℝ)
    (cap : ∀ j, variance (T j) (μ j) ≤ 2 * e j / s)
    (budget : ∑ j, w j * e j ≤ L) :
    (∑ j, w j * ∫ x, (T j x - t)^2 ∂μ j) ≤ 2 * L / s
```

- Checked inside [C26.trAverageResidual / pos](C26.lean#L22072) · `: 0 < (s : ℝ)`

## Theorem 49.25 · No between-pilot term.

Let T be a square-integrable estimate on a probability space. If its conditional mean given G equals a constant t almost surely, its mean is t and its variance equals the integral of its conditional variance. This is also its mean squared error about t.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 294 · EPUB c49.xhtml · [C26.trJointPilot](C26.lean#L22100)

```lean
theorem trJointPilot {Ω : Type} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : MeasurableSpace Ω} (le : G ≤ m)
    (T : Ω → ℝ) (sq : MemLp T 2 μ) (t : ℝ)
    (fixed : μ[T | G] =ᵐ[μ] fun _ => t) :
    let E := fun ω => (T ω - (μ[T | G]) ω)^2
    let V := μ[E | G]
    (∫ ω, T ω ∂μ) = t ∧ Integrable E μ ∧ Integrable V μ ∧
      (∫ ω, V ω ∂μ) = (∫ ω, (T ω - t)^2 ∂μ) ∧
      variance T μ = ∫ ω, V ω ∂μ
```

- Checked inside [C26.trJointPilot / mean](C26.lean#L22111) · `: (∫ ω, T ω ∂μ) = t`
- Checked inside [C26.trJointPilot / agree](C26.lean#L22114) · `: E =ᵐ[μ] fun ω => (T ω - t)^2`
- Checked inside [C26.trJointPilot / centered](C26.lean#L22118) · `: MemLp (fun ω => T ω - t) 2 μ`
- Checked inside [C26.trJointPilot / int](C26.lean#L22120) · `: Integrable E μ`
- Checked inside [C26.trJointPilot / total](C26.lean#L22123) · `: (∫ ω, V ω ∂μ) = ∫ ω, (T ω - t)^2 ∂μ`

## Example 49.26 · A pilot returning no columns.

If the pilot fails, use the empty basis. The compression has trace zero and the complementary probe is the original probe. In particular no division by the number of columns is required.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 295 · EPUB c49.xhtml · [C26.trNoColumns](C26.lean#L22142)

```lean
theorem trNoColumns {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (z : ι → ℝ) :
    let Q : Matrix ι (Fin 0) ℝ := 0
    Qᵀ * Q = 1 ∧ Q * Qᵀ = 0 ∧ (Qᵀ * A * Q).trace = 0 ∧
      (1 - Q * Qᵀ) *ᵥ z = z
```


## Exercise 49.27 · What disappears with the failures? ★★★

A pilot returns the full basis or no basis with equal probabilities. The matrix has both diagonal entries zero and both off-diagonal entries one. Use one fresh uniform sign pair on the empty branch. What mean squared error does one obtain if only full-basis runs are reported? Compare it with the error of the procedure on all runs.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 295 · EPUB c49.xhtml · [C26.trDroppedRuns](C26.lean#L22164)

```lean
theorem trDroppedRuns :
    let T := fun x y : ℝ => 2 * x * y
    let R := trMean4 (fun x y => (T x y)^2)
    trMean4 T = 0 ∧ R = 4 ∧
      (1/2 : ℝ) * 0 + (1/2 : ℝ) * R = 2 ∧
      (0 : ℝ) < (1/2 : ℝ) * R
```


## Lemma 49.28 · The rank-one reading on a probability space.

For a uniform sign vector Z the random reading R of Lemma 47.36 is square integrable. Its mean is t and its variance is 2(t²−d), where t is the sum of the coordinate squares and d is the sum of the fourth powers of a.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 295 · EPUB c49.xhtml · [C26.trOneRowLaw](C26.lean#L22192)

```lean
theorem trOneRowLaw (a : ι → ℝ) (Z : Ω → ι → Bool)
    (law : HasLaw Z (uniformOn Set.univ) μ) :
    let U := trRowReading a ∘ Z
    let t := ∑ i, (a i)^2
    MemLp U 2 μ ∧ (∫ ω, U ω ∂μ) = t ∧
      variance U μ = 2*(t^2 - ∑ i, (a i)^4)
```

- Checked inside [C26.trOneRowLaw / sym](C26.lean#L22200) · `: Bᵀ = B`
- Checked inside [C26.trOneRowLaw / eq](C26.lean#L22203) · `: U = fun ω => trRealProbe B (Z ω)`
- Checked inside [C26.trOneRowLaw / ht](C26.lean#L22207) · `: B.trace = t`
- Checked inside [C26.trOneRowLaw / he](C26.lean#L22208) · `: trEnergy B = t^2`
- Checked inside [C26.trOneRowLaw / hd](C26.lean#L22209) · `: (∑ i, (B i i)^2) = ∑ i, (a i)^4`
- Checked inside [C26.trOneRowLaw / h](C26.lean#L22211) · `:= trSignsOnSpace B sym Z law`

## Theorem 49.29 · The exact cost of averaging sign rows.

For m positive, average the readings of m pairwise independent uniform rows. This average is square integrable, has mean t, and has variance 2(t²−d)/m. For positive t and positive ε, the probability of absolute error at least εt is at most 2/(mε²).

Checked inline · 49. Pay exactly for a subspace · PDF code p. 296 · EPUB c49.xhtml · [C26.trRowAverage](C26.lean#L22221)

```lean
theorem trRowAverage {m : ℕ} (hm : 0 < m) (a : ι → ℝ)
    (Z : Fin m → Ω → ι → Bool)
    (law : ∀ i, HasLaw (Z i) (uniformOn Set.univ) μ)
    (ind : Pairwise fun i j => IndepFun (Z i) (Z j) μ) :
    let X := fun i => trRowReading a ∘ Z i
    let t := ∑ i, (a i)^2
    let v := 2*(t^2 - ∑ i, (a i)^4)
    MemLp (trBatch X) 2 μ ∧ (∫ ω, trBatch X ω ∂μ) = t ∧
    variance (trBatch X) μ = v / m ∧
    (0 < t → ∀ ε : ℝ, 0 < ε →
      μ.real {ω | ε*t ≤ |trBatch X ω - t|} ≤
        2 / ((m : ℝ)*ε^2))
```

- Checked inside [C26.trRowAverage / fm](C26.lean#L22234) · `: Measurable (trRowReading a)`
- Checked inside [C26.trRowAverage / pair](C26.lean#L22235) · `: Pairwise fun i j => IndepFun (X i) (X j) μ`
- Checked inside [C26.trRowAverage / sq](C26.lean#L22239) · `(i) : MemLp (X i) 2 μ`
- Checked inside [C26.trRowAverage / mean](C26.lean#L22240) · `(i) : (∫ ω, X i ω ∂μ) = t`
- Checked inside [C26.trRowAverage / vr](C26.lean#L22242) · `(i) : variance (X i) μ = v`
- Checked inside [C26.trRowAverage / d](C26.lean#L22248) · `: 0 ≤ ∑ i, (a i)^4`

## Proposition 49.30 · The normalization occurs before squaring.

Divide each signed row dot product by √m for m positive. At every outcome the sum of the resulting squares is exactly the average in Theorem 49.29.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 296 · EPUB c49.xhtml · [C26.trRowsScaled](C26.lean#L22260)

```lean
omit [LinearOrder ι] in
theorem trRowsScaled {Δ : Type} {m : ℕ} (hm : 0 < m) (a : ι → ℝ)
    (Z : Fin m → Δ → ι → Bool) (ω : Δ) :
    (∑ i, ((∑ j, a j * trCoordinate (Z i ω) j) /
      Real.sqrt (m : ℝ))^2) =
    trBatch (fun i => trRowReading a ∘ Z i) ω
```

- Checked inside [C26.trRowsScaled / h](C26.lean#L22265) · `: 0 < (m : ℝ)`

## Exercise 49.31 · Spending a failure budget. ★★

For positive ε and δ, show that the row count test m ≥ 2/(δε²) makes the probability of relative error exceeding ε at most δ. Use the same random rows. Explain why a strict error event causes no difficulty.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 296 · EPUB c49.xhtml · [C26.trRowsBudget](C26.lean#L22279)

```lean
theorem trRowsBudget {m : ℕ} (hm : 0 < m) (a : ι → ℝ)
    (Z : Fin m → Ω → ι → Bool)
    (law : ∀ i, HasLaw (Z i) (uniformOn Set.univ) μ)
    (ind : Pairwise fun i j => IndepFun (Z i) (Z j) μ)
    (ε δ : ℝ) (he : 0 < ε) (hd : 0 < δ)
    (enough : 2 / (δ*ε^2) ≤ (m : ℝ)) :
    let t := ∑ i, (a i)^2
    let X := fun i => trRowReading a ∘ Z i
    0 < t → μ.real {ω | ε*t < |trBatch X ω - t|} ≤ δ
```

- Checked inside [C26.trRowsBudget / h](C26.lean#L22289) · `:= (trRowAverage hm a Z law ind).2.2.2 ht ε he`
- Checked inside [C26.trRowsBudget / step](C26.lean#L22294) · `:= (div_le_iff₀ (by positivity : 0 < δ*ε^2)).mp enough`

## Lemma 50.1 · A finite spectral tail estimate.

Suppose every member x of a finite list satisfies hx ≤ t and the sum is at most t. Then h times the sum of squares is at most t squared.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 297 · EPUB c50.xhtml · [C26.trTailBound](C26.lean#L22327)

```lean
theorem trTailBound (xs : List Nat) (h t : Nat)
    (a : ∀ x ∈ xs, h*x ≤ t) (b : xs.sum ≤ t) :
    h * trTail xs ≤ t*t
```


## Proposition 50.2 · Clear the probability bound.

With the stated k and s, nine times the numerator of the Chebyshev estimate is at most the denominator. The maximum product count is 30u+2.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 298 · EPUB c50.xhtml · [C26.trHutch](C26.lean#L22351)

```lean
theorem trHutch (u : Nat) :
    9*(4*(u*u)) ≤ (6*u)*(6*u+1) ∧
    2*(2*(6*u)+1)+6*u = 30*u+2
```

- Checked inside [C26.trHutch / h](C26.lean#L22355) · `: 6*u*(6*u) = 36*(u*u)`

## Exercise 50.3 · A break-even check. ★★

For reciprocal accuracy u compare this conservative budget with the single-group sign bound of Chapter 48. Determine when the displayed linear budget is no larger than the quadratic one for positive integer u.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 298 · EPUB c50.xhtml · [C26.trBreakEven](C26.lean#L22370)

```lean
theorem trBreakEven (u : Nat) (h : 2 ≤ u) :
    30*u+2 ≤ 16*(u*u)
```

- Checked inside [C26.trBreakEven / e](C26.lean#L22372) · `:= Nat.mul_le_mul_right u h`

## Exercise 50.4 · A fixed total budget. ★★★

Suppose the available count beyond two is 8k₀ and you can choose k and s with 4k+s = 8k₀. Show that the simplified variance denominator ks is maximized at k equal to k₀.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 298 · EPUB c50.xhtml · [C26.trBalance](C26.lean#L22384)

```lean
theorem trBalance (k s u : Int) (h : 4*k+s = 8*u) :
    k*s ≤ 4*(u*u)
```

- Checked inside [C26.trBalance / p](C26.lean#L22386) · `: 0 ≤ (k-u)*(k-u)`
- Checked inside [C26.trBalance / f](C26.lean#L22390) · `: 0 ≤ -(k-u)`
- Checked inside [C26.trBalance / q](C26.lean#L22392) · `:= congrArg (fun z => k*z) h`

## Corollary 50.5 · The complete crossover test.

For positive integer u, the linear count is no larger exactly for u at least two.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 298 · EPUB c50.xhtml · [C26.trCrossover](C26.lean#L22405)

```lean
theorem trCrossover (u : ℕ) (hu : 0 < u) :
    (30*u+2 ≤ 16*(u*u) ↔ 2 ≤ u) ∧
    30*1+2 = 32 ∧ 16*(1*1) = 16 ∧
    30*2+2 = 62 ∧ 16*(2*2) = 64
```

- Checked inside [C26.trCrossover / he](C26.lean#L22412) · `: u = 1`

## Proposition 50.6 · When the maximum is attained.

For a positive integer u and nonnegative integer counts satisfying 4k+s = 8u, the unique maximizer of ks is k = u and s = 4u. This pair also has strictly positive counts.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 298 · EPUB c50.xhtml · [C26.trOptimalSplit](C26.lean#L22423)

```lean
theorem trOptimalSplit (k s u : ℕ) (hu : 0 < u)
    (h : 4*k+s = 8*u) :
    4*(u:ℤ)^2 - (k:ℤ)*s = 4*((k:ℤ)-u)^2 ∧
    0 < 4*u ∧ 4*u+4*u = 8*u ∧ u*(4*u) = 4*u^2 ∧
    k*s ≤ 4*u^2 ∧ (k*s = 4*u^2 ↔ k = u ∧ s = 4*u)
```

- Checked inside [C26.trOptimalSplit / he](C26.lean#L22428) · `: (s:ℤ) = 8*u - 4*k`
- Checked inside [C26.trOptimalSplit / gap](C26.lean#L22429) · `: 4*(u:ℤ)^2 - (k:ℤ)*s = 4*((k:ℤ)-u)^2`
- Checked inside [C26.trOptimalSplit / hb](C26.lean#L22433) · `:= trBalance k s u (by omega)`
- Checked inside [C26.trOptimalSplit / hz](C26.lean#L22438) · `: (k:ℤ)*s = 4*(u:ℤ)^2`
- Checked inside [C26.trOptimalSplit / hk](C26.lean#L22441) · `:= sub_eq_zero.mp (sq_eq_zero_iff.mp hz')`

## Lemma 50.7 · The price of a place in line.

Let a be a decreasing list of n nonnegative real numbers, allowing ties, with sum t. At every index j at least k, the quantity (k+1)aⱼ is at most t. Hence k+1 times the sum of squares from index k onward is at most t².

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 299 · EPUB c50.xhtml · [C26.trSortedCap](C26.lean#L22461)

```lean
theorem trSortedCap {n : ℕ} (a : Fin n → ℝ)
    (nn : ∀ i, 0 ≤ a i) (ord : Antitone a) (k : ℕ) :
    let t := ∑ i, a i
    (∀ j : Fin n, k ≤ j.val → ((k : ℝ)+1) * a j ≤ t) ∧
    ((k : ℝ)+1) * (∑ j : Fin n with k ≤ j.val, (a j)^2) ≤ t^2
```

- Checked inside [C26.trSortedCap / sub](C26.lean#L22467) · `(S : Finset (Fin n)) : ∑ i ∈ S, a i ≤ t`
- Checked inside [C26.trSortedCap / cap](C26.lean#L22470) · `(j : Fin n) (hj : k ≤ j.val) : ((k : ℝ)+1) * a j ≤ t`

## Theorem 50.8 · A tail bound in trace units.

For a real positive semidefinite matrix let a be the list of its eigenvalues in decreasing order, with multiplicity. The squared tail after k entries is at most the squared trace divided by k+1.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 299 · EPUB c50.xhtml · [C26.trSpectralRemainder](C26.lean#L22506)

```lean
theorem trSpectralRemainder [DecidableEq ι] (A : Matrix ι ι ℝ)
    (h : A.PosSemidef) (k : ℕ) :
    let a := h.isHermitian.eigenvalues₀
    (∑ j : Fin (Fintype.card ι) with k ≤ j.val, (a j)^2) ≤
      A.trace^2 / ((k : ℝ)+1)
```

- Checked inside [C26.trSpectralRemainder / same](C26.lean#L22514) · `(i : ι) : h.isHermitian.eigenvalues i = a (e.symm i)`
- Checked inside [C26.trSpectralRemainder / nn](C26.lean#L22516) · `(j) : 0 ≤ a j`
- Checked inside [C26.trSpectralRemainder / le](C26.lean#L22517) · `:= h.eigenvalues_nonneg (e j)`
- Checked inside [C26.trSpectralRemainder / tot](C26.lean#L22519) · `: A.trace = ∑ j, a j`

## Corollary 50.9 · No relative scale.

A positive semidefinite real matrix has trace zero if and only if the matrix vanishes.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 300 · EPUB c50.xhtml · [C26.trNoScale](C26.lean#L22535)

```lean
theorem trNoScale [LinearOrder ι] (A : Matrix ι ι ℝ) (h : A.PosSemidef) :
    A.trace = 0 ↔ A = 0
```

- Checked inside [C26.trNoScale / cap](C26.lean#L22540) · `:= (trRealBudget A h).2`

## Proposition 50.10 · A dimension cap.

For any square matrix A the trace is the sum of the dot products of coordinate vectors with their images under A. In dimension at most 30u+2 this computation uses at most the stated budget of products even if positivity is unavailable.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 300 · EPUB c50.xhtml · [C26.trCoordinatesExact](C26.lean#L22553)

```lean
theorem trCoordinatesExact [DecidableEq ι] (A : Matrix ι ι ℝ)
    (u : ℕ) (small : Fintype.card ι ≤ 30*u+2) :
    let Q : Matrix ι ι ℝ := 1
    A.trace = ∑ j, dotProduct (fun i => Q i j)
      (A *ᵥ (fun i => Q i j)) ∧
    (Finset.univ : Finset ι).card ≤ 30*u+2
```


## Theorem 50.11 · Paying for the residual once.

Let T be a square integrable output whose conditional mean given the pilot information G is t. Suppose that its conditional variance is at most 2F/s almost surely, where s is positive and F is integrable. The unconditional mean is t. Both the variance and the mean squared error about t are at most twice the expected F divided by s.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 300 · EPUB c50.xhtml · [C26.trOneResidual](C26.lean#L22585)

```lean
theorem trOneResidual {G : MeasurableSpace Ω} (le : G ≤ m)
    (T F : Ω → ℝ) (sq : MemLp T 2 μ) (ok : Integrable F μ)
    (t s : ℝ) (pos : 0 < s)
    (center : μ[T | G] =ᵐ[μ] fun _ => t)
    (risk : μ[fun ω => (T ω - (μ[T | G]) ω)^2 | G] ≤ᵐ[μ]
      fun ω => 2 * F ω / s) :
    (∫ ω, T ω ∂μ) = t ∧
    variance T μ = (∫ ω, (T ω - t)^2 ∂μ) ∧
    s * variance T μ ≤ 2 * ∫ ω, F ω ∂μ
```

- Checked inside [C26.trOneResidual / bound](C26.lean#L22596) · `:= integral_mono_ae int ((ok.const_mul (2 : ℝ)).div_const s) risk`

## Corollary 50.12 · Two factors in the denominator.

Under the preceding hypotheses with expected F at most 2t²/(k+1), the mean squared error is at most 4t² divided by s(k+1), for any natural k.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 301 · EPUB c50.xhtml · [C26.trTwoFactors](C26.lean#L22610)

```lean
theorem trTwoFactors {G : MeasurableSpace Ω} (le : G ≤ m)
    (T F : Ω → ℝ) (sq : MemLp T 2 μ) (ok : Integrable F μ)
    (t s : ℝ) (pos : 0 < s) (k : ℕ)
    (center : μ[T | G] =ᵐ[μ] fun _ => t)
    (risk : μ[fun ω => (T ω - (μ[T | G]) ω)^2 | G] ≤ᵐ[μ]
      fun ω => 2 * F ω / s)
    (pilot : (∫ ω, F ω ∂μ) ≤ 2*t^2 / ((k : ℝ)+1)) :
    (∫ ω, T ω ∂μ) = t ∧
    variance T μ = (∫ ω, (T ω - t)^2 ∂μ) ∧
    variance T μ ≤ 4*t^2 / (s*((k : ℝ)+1))
```

- Checked inside [C26.trTwoFactors / hk](C26.lean#L22622) · `: 0 < (k : ℝ)+1`
- Checked inside [C26.trTwoFactors / pay](C26.lean#L22623) · `:= (le_div_iff₀ hk).mp pilot`

## Lemma 50.13 · Choosing a reciprocal.

Given positive real accuracy ε, take the least natural u at least 1/ε. Then u is positive, uε is at least one, and the budget 30u+2 is strictly less than 30/ε+32.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 301 · EPUB c50.xhtml · [C26.trReciprocal](C26.lean#L22638)

```lean
theorem trReciprocal (ε : ℝ) (he : 0 < ε) :
    let u := ⌈1/ε⌉₊
    0 < u ∧ 1 ≤ (u : ℝ)*ε ∧
      30*(u : ℝ)+2 < 30/ε+32
```

- Checked inside [C26.trReciprocal / p](C26.lean#L22643) · `: 0 < 1/ε`
- Checked inside [C26.trReciprocal / lo](C26.lean#L22644) · `: 1/ε ≤ (u : ℝ)`
- Checked inside [C26.trReciprocal / hi](C26.lean#L22645) · `: (u : ℝ) < 1/ε+1`

## Theorem 50.14 · One run at prescribed accuracy.

Suppose a square integrable estimate has mean t positive. Take u positive with uε at least one and ε positive. If its variance satisfies the bound of Corollary 50.12 with k and s both 6u, the probability of absolute error at least εt is at most one ninth.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 301 · EPUB c50.xhtml · [C26.trOneNinth](C26.lean#L22657)

```lean
theorem trOneNinth (T : Ω → ℝ) (sq : MemLp T 2 μ)
    {t ε : ℝ} (ht : 0 < t) (he : 0 < ε)
    (mean : (∫ ω, T ω ∂μ) = t) (u : ℕ) (hu : 0 < u)
    (rounds : 1 ≤ (u : ℝ)*ε)
    (cap : variance T μ ≤
      4*t^2 / (6*(u : ℝ)*(6*(u : ℝ)+1))) :
    μ.real {ω | ε*t ≤ |T ω - t|} ≤ 1/9
```

- Checked inside [C26.trOneNinth / pd](C26.lean#L22665) · `: 0 < d`
- Checked inside [C26.trOneNinth / den](C26.lean#L22666) · `: 36 ≤ d*ε^2`
- Checked inside [C26.trOneNinth / q](C26.lean#L22667) · `:= mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1) rounds`
- Checked inside [C26.trOneNinth / budget](C26.lean#L22671) · `: variance T μ / (ε*t)^2 ≤ 1/9`
- Checked inside [C26.trOneNinth / prob](C26.lean#L22679) · `:= meas_ge_le_variance_div_sq sq (mul_pos he ht)`
- Checked inside [C26.trOneNinth / fin](C26.lean#L22681) · `:= prob.trans (ENNReal.ofReal_le_ofReal budget)`

## Theorem 50.15 · Independent repetitions.

Take 2r+1 mutually independent measurable outputs with the same positive mean t. Make each run with the value of u in Theorem 50.14, requiring its second moment and variance hypotheses for each output. The median is unique at each outcome. Its probability of error greater than εt is at most 1/(4·2ʳ).

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 302 · EPUB c50.xhtml · [C26.trIndependentPilots](C26.lean#L22701)

```lean
theorem trIndependentPilots {r : ℕ}
    (Y : Fin (2*r+1) → Ω → ℝ)
    (meas : ∀ i, Measurable (Y i)) (ind : iIndepFun Y μ)
    (sq : ∀ i, MemLp (Y i) 2 μ)
    {t ε : ℝ} (ht : 0 < t) (he : 0 < ε)
    (mean : ∀ i, (∫ ω, Y i ω ∂μ) = t) (u : ℕ) (hu : 0 < u)
    (rounds : 1 ≤ (u : ℝ)*ε)
    (cap : ∀ i, variance (Y i) μ ≤
      4*t^2 / (6*(u : ℝ)*(6*(u : ℝ)+1))) :
    (∀ ω, ∃! y, trIsMedian r (fun i => Y i ω) y) ∧
    μ.real {ω | ∃ y, trIsMedian r (fun i => Y i ω) y ∧
      ε*t < |y-t|} ≤ 1 / (4 * 2^r)
```

- Checked inside [C26.trIndependentPilots / event](C26.lean#L22713) · `(y : ℝ) : ε*t < |y-t| ↔ y ∉ Set.Icc (t-ε*t) (t+ε*t)`
- Checked inside [C26.trIndependentPilots / tail](C26.lean#L22722) · `:= trOneNinth (Y i) (sq i) ht he (mean i) u hu rounds (cap i)`
- Checked inside [C26.trIndependentPilots / incl](C26.lean#L22724) · `: {ω | Y i ω ∉ Set.Icc (t-ε*t) (t+ε*t)} ⊆ {ω | ε*t ≤ |Y i ω - t|}`

## Exercise 50.16 · A nonintegral reciprocal. ★★★

A matrix of dimension 80,000 is tested at relative accuracy 3/40. You want the confidence estimate of Theorem 50.15 to give failure probability at most one thousandth. Find the smallest r justified by the displayed bound and count the maximum products using that r. Would a single exact sweep be cheaper?

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 302 · EPUB c50.xhtml · [C26.trRoundedExample](C26.lean#L22739)

```lean
theorem trRoundedExample :
    ⌈1/((3:ℝ)/40)⌉₊ = 14 ∧
    2*(6*14)+1 = (169 : ℕ) ∧
    169+169+84 = (422 : ℕ) ∧
    (∀ r : ℕ, 1 / (4 * (2:ℝ)^r) ≤ 1/1000 ↔ 8 ≤ r) ∧
    (2*8+1)*422 = (7174 : ℕ) ∧ (7174 : ℕ) < 80000
```

- Checked inside [C26.trRoundedExample / small](C26.lean#L22753) · `:= pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show r ≤ 7 by omega)`
- Checked inside [C26.trRoundedExample / big](C26.lean#L22757) · `:= pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) large`

## Lemma 50.17 · The cubic sum pays for the square.

If nonnegative lengths bᵢ sum to at most t and the sum of their squares is f, then f² is at most t times the sum of their cubes.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 303 · EPUB c50.xhtml · [C26.trCubicGain](C26.lean#L22779)

```lean
theorem trCubicGain {ι : Type} [Fintype ι] (b : ι → ℝ)
    (nn : ∀ i, 0 ≤ b i) {t : ℝ} (mass : ∑ i, b i ≤ t) :
    (∑ i, (b i)^2)^2 ≤ t * ∑ i, (b i)^3
```

- Checked inside [C26.trCubicGain / a](C26.lean#L22783) · `(i) : x i ^ 2 = b i`
- Checked inside [C26.trCubicGain / p](C26.lean#L22784) · `(i) : x i * (x i * b i) = b i ^ 2`
- Checked inside [C26.trCubicGain / q](C26.lean#L22786) · `(i) : (x i * b i)^2 = b i ^ 3`
- Checked inside [C26.trCubicGain / cs](C26.lean#L22789) · `:= Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (fun i => x i * b i)`

## Lemma 50.18 · A comparison that tolerates a zero column.

Let R be a linear contraction annihilating the new residual column w. For any vector x, scalar c and observed coordinate z, the squared length of Rx is at most

‖x‖² − 2c z⟪x,w⟫ + c² z²‖w‖².

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 303 · EPUB c50.xhtml · [C26.trPilotTrial](C26.lean#L22806)

```lean
theorem trPilotTrial (R : E →ₗ[ℝ] E)
    (contract : ∀ y, ‖R y‖ ≤ ‖y‖)
    (x w : E) (kill : R w = 0) (c z : ℝ) :
    ‖R x‖^2 ≤ ‖x‖^2 - (2*c)*(z*⟪x,w⟫_ℝ) +
      c^2*(z^2*‖w‖^2)
```

- Checked inside [C26.trPilotTrial / le](C26.lean#L22811) · `:= contract (x - (c*z) • w)`
- Checked inside [C26.trPilotTrial / h](C26.lean#L22813) · `:= pow_le_pow_left₀ (norm_nonneg _) le 2`

## Proposition 50.19 · An expected gain from two moments.

Let the old vector x have length b. Write w for a random new column and z for one random real coordinate. Suppose R is a random linear contraction annihilating w. Assume the output squared length is integrable. The two products z⟪x,w⟫ and z²‖w‖² must also be integrable, with first mean b² and second mean at most 3f. For t positive, three times t² times the expected squared length of Rx is at most 3t²b²−2tb³+fb².

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 303 · EPUB c50.xhtml · [C26.trColumnGain](C26.lean#L22828)

```lean
theorem trColumnGain (x : E) (w : Ω → E) (z : Ω → ℝ)
    (R : Ω → E →ₗ[ℝ] E) (contract : ∀ ω y, ‖R ω y‖ ≤ ‖y‖)
    (kill : ∀ ω, R ω (w ω) = 0)
    (ok : Integrable (fun ω => ‖R ω x‖^2) μ)
    {t f : ℝ} (ht : 0 < t)
    (ok1 : Integrable (fun ω => z ω * ⟪x,w ω⟫_ℝ) μ)
    (ok2 : Integrable (fun ω => (z ω)^2 * ‖w ω‖^2) μ)
    (first : (∫ ω, z ω * ⟪x,w ω⟫_ℝ ∂μ) = ‖x‖^2)
    (second : (∫ ω, (z ω)^2 * ‖w ω‖^2 ∂μ) ≤ 3*f) :
    3*t^2 * (∫ ω, ‖R ω x‖^2 ∂μ) ≤
      3*t^2*‖x‖^2 - 2*t*‖x‖^3 + f*‖x‖^2
```

- Checked inside [C26.trColumnGain / e](C26.lean#L22840) · `:= (integrable_const (μ := μ) (‖x‖^2)).sub (ok1.const_mul (2*c))`
- Checked inside [C26.trColumnGain / b](C26.lean#L22842) · `:= ok2.const_mul (c^2)`
- Checked inside [C26.trColumnGain / le](C26.lean#L22843) · `:= integral_mono ok (e.add b) (fun ω => trPilotTrial (R ω) (contract ω) x (w ω) (kill ω) c (z ω))`
- Checked inside [C26.trColumnGain / ub](C26.lean#L22849) · `:= le.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left second (sq_nonneg c)))`

## Theorem 50.20 · A step for the whole energy.

Suppose the lengths bᵢ are nonnegative and sum to at most t. Let f be the sum of their squares. If each expected new squared length yᵢ satisfies the conclusion of Proposition 50.19, then 3t² times the sum of the yᵢ is at most 3t²f−f².

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 304 · EPUB c50.xhtml · [C26.trWholeGain](C26.lean#L22871)

```lean
theorem trWholeGain {ι : Type} [Fintype ι] (b y : ι → ℝ)
    {t : ℝ} (nn : ∀ i, 0 ≤ b i)
    (mass : ∑ i, b i ≤ t)
    (each : ∀ i, 3*t^2*y i ≤
      3*t^2*(b i)^2 - 2*t*(b i)^3 +
        (∑ j, (b j)^2)*(b i)^2) :
    let f := ∑ i, (b i)^2
    3*t^2*(∑ i, y i) ≤ 3*t^2*f - f^2
```

- Checked inside [C26.trWholeGain / total](C26.lean#L22880) · `:= Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)`

## Lemma 50.21 · A stable reciprocal estimate.

Suppose a is positive, r is at least two, rx is at most a and ay is at most ax−x². Then (r+1)y is at most a.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 304 · EPUB c50.xhtml · [C26.trGainStep](C26.lean#L22895)

```lean
theorem trGainStep {a r x y : ℝ} (ha : 0 < a) (hr : 2 ≤ r)
    (now : r*x ≤ a) (step : a*y ≤ a*x-x^2) :
    (r+1)*y ≤ a
```

- Checked inside [C26.trGainStep / rp](C26.lean#L22898) · `: 0 < r`
- Checked inside [C26.trGainStep / bound](C26.lean#L22899) · `: r^2*(a*y) ≤ (r-1)*a^2`

## Lemma 50.22 · Averaging a conditional step.

Let X be a square integrable current energy and Y an integrable next energy. Suppose that a times the conditional mean of Y given the information G is at most aX−X² almost surely. Then the ordinary means obey the recurrence in Lemma 50.21.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 304 · EPUB c50.xhtml · [C26.trGainAverage](C26.lean#L22923)

```lean
theorem trGainAverage {G : MeasurableSpace Ω} (le : G ≤ m)
    (X Y : Ω → ℝ) (sq : MemLp X 2 μ) (_int : Integrable Y μ)
    (a : ℝ)
    (step : ∀ᵐ ω ∂μ, a * (μ[Y | G]) ω ≤ a * X ω - (X ω)^2) :
    a * (∫ ω, Y ω ∂μ) ≤
      a * (∫ ω, X ω ∂μ) - (∫ ω, X ω ∂μ)^2
```

- Checked inside [C26.trGainAverage / left](C26.lean#L22929) · `: Integrable (μ[Y | G]) μ`
- Checked inside [C26.trGainAverage / lin](C26.lean#L22930) · `:= (sq.integrable (by norm_num)).const_mul a`
- Checked inside [C26.trGainAverage / quad](C26.lean#L22931) · `:= (memLp_two_iff_integrable_sq sq.aestronglyMeasurable).mp sq`
- Checked inside [C26.trGainAverage / h](C26.lean#L22933) · `:= integral_mono_ae (left.const_mul a) (lin.sub quad) step`
- Checked inside [C26.trGainAverage / nonneg](C26.lean#L22937) · `:= variance_nonneg X μ`

## Theorem 50.23 · A trace budget without a rank test.

Suppose the energies Xⱼ are square integrable, their initial mean is at most t² with t positive, and each conditional update obeys the bound of Theorem 50.20 with current energy Xⱼ. Then the expected energy after j columns is at most 3t²/(j+3). At j equal to 2k+1 this implies the pilot hypothesis of Corollary 50.12.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 305 · EPUB c50.xhtml · [C26.trPilotSchedule](C26.lean#L22948)

```lean
theorem trPilotSchedule (G : ℕ → MeasurableSpace Ω)
    (le : ∀ j, G j ≤ m) (X : ℕ → Ω → ℝ)
    (sq : ∀ j, MemLp (X j) 2 μ) {t : ℝ} (ht : 0 < t)
    (init : (∫ ω, X 0 ω ∂μ) ≤ t^2)
    (step : ∀ j, ∀ᵐ ω ∂μ,
      3*t^2 * (μ[X (j+1) | G j]) ω ≤
        3*t^2 * X j ω - (X j ω)^2) :
    (∀ j, (∫ ω, X j ω ∂μ) ≤ 3*t^2 / ((j : ℝ)+3)) ∧
    (∀ k : ℕ, (∫ ω, X (2*k+1) ω ∂μ) ≤
      2*t^2 / ((k : ℝ)+1))
```

- Checked inside [C26.trPilotSchedule / all](C26.lean#L22958) · `(j : ℕ) : ((j : ℝ)+3) * (∫ ω, X j ω ∂μ) ≤ 3*t^2`
- Checked inside [C26.trPilotSchedule / gain](C26.lean#L22965) · `:= trGainAverage (le j) _ _ (sq j) ((sq (j+1)).integrable (by norm_num)) _ (step j)`
- Checked inside [C26.trPilotSchedule / bound](C26.lean#L22967) · `:= trGainStep (by positivity : 0 < 3*t^2) (by linarith [Nat.cast_nonneg (α := ℝ) j] : 2 ≤ (j : ℝ)+3) ih gain`
- Checked inside [C26.trPilotSchedule / h](C26.lean#L22977) · `:= all (2*k+1)`
- Checked inside [C26.trPilotSchedule / pos](C26.lean#L22979) · `: 0 < 2*(k : ℝ)+1+3`

## Lemma 50.24 · Integrability even at zero.

For a real symmetric matrix A the Gaussian reading ⟪z,Az⟫ has finite second moment.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 305 · EPUB c50.xhtml · [C26.trGaussianL2](C26.lean#L23009)

```lean
theorem trGaussianL2 (A : Matrix ι ι ℝ) (h : A.IsHermitian) :
    MemLp (fun z => ⟪z, A.toEuclideanLin z⟫_ℝ) 2
      (stdGaussian (EuclideanSpace ℝ ι))
```

- Checked inside [C26.trGaussianL2 / cont](C26.lean#L23015) · `: Continuous (fun z => ⟪z, A.toEuclideanLin z⟫_ℝ)`

## Theorem 50.25 · Gaussian cross term.

For two real symmetric matrices A and B the product of their readings on the same standard Gaussian vector has mean tr(A) tr(B) + 2 ∑ᵢⱼ Aᵢⱼ Bᵢⱼ.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 306 · EPUB c50.xhtml · [C26.trGaussianPair](C26.lean#L23029)

```lean
theorem trGaussianPair (A B : Matrix ι ι ℝ)
    (ha : A.IsHermitian) (hb : B.IsHermitian) :
    let μ := stdGaussian (EuclideanSpace ℝ ι)
    let X := fun z => ⟪z, A.toEuclideanLin z⟫_ℝ
    let Y := fun z => ⟪z, B.toEuclideanLin z⟫_ℝ
    Integrable (X * Y) μ ∧
    (∫ z, (X * Y) z ∂μ) =
      A.trace * B.trace + 2 * ∑ i, ∑ j, A i j * B i j
```

- Checked inside [C26.trGaussianPair / hx](C26.lean#L23038) · `: MemLp X 2 μ`
- Checked inside [C26.trGaussianPair / hy](C26.lean#L23039) · `: MemLp Y 2 μ`
- Checked inside [C26.trGaussianPair / sum](C26.lean#L23041) · `: X + Y = fun z => ⟪z, (A+B).toEuclideanLin z⟫_ℝ`
- Checked inside [C26.trGaussianPair / add](C26.lean#L23046) · `: trEnergy (A+B) = trEnergy A + trEnergy B + 2 * ∑ i, ∑ j, A i j * B i j`
- Checked inside [C26.trGaussianPair / eq](C26.lean#L23052) · `:= variance_add hx hy`

## Lemma 50.26 · The coordinates of a reading.

Over the reals a matrix reading equals the dot product of the coefficient vector with its image. Transposing the matrix leaves the reading unchanged.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 306 · EPUB c50.xhtml · [C26.trPilotDot](C26.lean#L23079)

```lean
theorem trPilotDot (B : Matrix ι ι ℝ)
    (z : EuclideanSpace ℝ ι) :
    ⟪z, B.toEuclideanLin z⟫_ℝ = dotProduct z.ofLp (B *ᵥ z.ofLp) ∧
    ⟪z, Bᵀ.toEuclideanLin z⟫_ℝ = ⟪z, B.toEuclideanLin z⟫_ℝ
```

- Checked inside [C26.trPilotDot / asDot](C26.lean#L23083) · `(M : Matrix ι ι ℝ) : ⟪z, M.toEuclideanLin z⟫_ℝ = dotProduct z.ofLp (M *ᵥ z.ofLp)`

## Theorem 50.27 · Mean of a nonsymmetric reading.

For any real square matrix the Gaussian reading is integrable and has mean equal to the trace.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 306 · EPUB c50.xhtml · [C26.trPilotMean](C26.lean#L23098)

```lean
theorem trPilotMean (B : Matrix ι ι ℝ) :
    let μ := stdGaussian (EuclideanSpace ℝ ι)
    let X := fun z => ⟪z, B.toEuclideanLin z⟫_ℝ
    Integrable X μ ∧ (∫ z, X z ∂μ) = B.trace
```

- Checked inside [C26.trPilotMean / hs](C26.lean#L23103) · `: (B+Bᵀ).IsHermitian`
- Checked inside [C26.trPilotMean / eq](C26.lean#L23107) · `: X = fun z => ⟪z, (B+Bᵀ).toEuclideanLin z⟫_ℝ / 2`

## Theorem 50.28 · Two tests of a single coordinate.

For a real symmetric matrix B, the mean of zᵢ(Bz)ᵢ is Bᵢᵢ. The mean of zᵢ² times the full reading is tr(B)+2Bᵢᵢ. Both products are integrable.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 307 · EPUB c50.xhtml · [C26.trPilotCoordinate](C26.lean#L23125)

```lean
theorem trPilotCoordinate (B : Matrix ι ι ℝ)
    (h : B.IsHermitian) (i : ι) :
    let μ := stdGaussian (EuclideanSpace ℝ ι)
    let X := fun z : EuclideanSpace ℝ ι => z i * (B *ᵥ z.ofLp) i
    let Y := fun z : EuclideanSpace ℝ ι =>
      (z i)^2 * ⟪z, B.toEuclideanLin z⟫_ℝ
    (Integrable X μ ∧ (∫ z, X z ∂μ) = B i i) ∧
    (Integrable Y μ ∧ (∫ z, Y z ∂μ) = B.trace + 2 * B i i)
```

- Checked inside [C26.trPilotCoordinate / sym](C26.lean#L23135) · `: J.IsHermitian`
- Checked inside [C26.trPilotCoordinate / pick](C26.lean#L23138) · `(z : EuclideanSpace ℝ ι) (v : ι → ℝ) : dotProduct z.ofLp (J *ᵥ v) = z i * v i`
- Checked inside [C26.trPilotCoordinate / jz](C26.lean#L23143) · `(z : EuclideanSpace ℝ ι) : ⟪z, J.toEuclideanLin z⟫_ℝ = (z i)^2`
- Checked inside [C26.trPilotCoordinate / tr](C26.lean#L23146) · `: (J*B).trace = B i i`
- Checked inside [C26.trPilotCoordinate / single](C26.lean#L23152) · `: (∑ a, ∑ b, J a b * B a b) = B i i`
- Checked inside [C26.trPilotCoordinate / eq](C26.lean#L23159) · `: X = fun z => ⟪z,(J*B).toEuclideanLin z⟫_ℝ`
- Checked inside [C26.trPilotCoordinate / pair](C26.lean#L23164) · `:= trGaussianPair J B sym h`
- Checked inside [C26.trPilotCoordinate / unit](C26.lean#L23165) · `: J.trace = 1`

## Theorem 50.29 · The two moments for any residual matrix.

Let M have columns xᵢ with total squared length f. Put w = Mz for a standard Gaussian vector z. The mean of zᵢ⟪xᵢ,w⟫ is ‖xᵢ‖². The mean of zᵢ²‖w‖² is f+2‖xᵢ‖², at most 3f. Both products are integrable.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 307 · EPUB c50.xhtml · [C26.trPilotMoments](C26.lean#L23185)

```lean
theorem trPilotMoments (M : Matrix κ ι ℝ) (i : ι) :
    let μ := stdGaussian (EuclideanSpace ℝ ι)
    let x := fun j => WithLp.toLp 2 (fun a => M a j)
    let w := fun z : EuclideanSpace ℝ ι =>
      WithLp.toLp 2 (M *ᵥ z.ofLp)
    let f := ∑ j, ‖x j‖^2
    let X := fun z : EuclideanSpace ℝ ι => z i * ⟪x i, w z⟫_ℝ
    let Y := fun z : EuclideanSpace ℝ ι => (z i)^2 * ‖w z‖^2
    (Integrable X μ ∧ (∫ z, X z ∂μ) = ‖x i‖^2) ∧
    (Integrable Y μ ∧ (∫ z, Y z ∂μ) = f + 2 * ‖x i‖^2) ∧
    f + 2 * ‖x i‖^2 ≤ 3 * f
```

- Checked inside [C26.trPilotMoments / sym](C26.lean#L23198) · `: B.IsHermitian`
- Checked inside [C26.trPilotMoments / d](C26.lean#L23201) · `(j : ι) : B j j = ‖x j‖^2`
- Checked inside [C26.trPilotMoments / tr](C26.lean#L23206) · `: B.trace = f`
- Checked inside [C26.trPilotMoments / ip](C26.lean#L23207) · `(u v : EuclideanSpace ℝ κ) : ⟪u,v⟫_ℝ = dotProduct u.ofLp v.ofLp`
- Checked inside [C26.trPilotMoments / atI](C26.lean#L23211) · `(z : EuclideanSpace ℝ ι) : (B *ᵥ z.ofLp) i = ⟪x i, w z⟫_ℝ`
- Checked inside [C26.trPilotMoments / readB](C26.lean#L23217) · `(z : EuclideanSpace ℝ ι) : ⟪z, B.toEuclideanLin z⟫_ℝ = ‖w z‖^2`
- Checked inside [C26.trPilotMoments / h](C26.lean#L23222) · `:= trPilotCoordinate B sym i`
- Checked inside [C26.trPilotMoments / cap](C26.lean#L23225) · `: ‖x i‖^2 ≤ f`

## Lemma 50.30 · The range and kernel of the update.

R(w) kills w, maps every vector into the perpendicular space and fixes that space. At zero it is the identity.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 308 · EPUB c50.xhtml · [C26.trRejectRange](C26.lean#L23262)

```lean
theorem trRejectRange (w : E) :
    trReject w w = 0 ∧
    (∀ x, ⟪trReject w x,w⟫_ℝ = 0) ∧
    (∀ x, ⟪x,w⟫_ℝ = 0 → trReject w x = x) ∧
    (w = 0 → ∀ x, trReject w x = x)
```

- Checked inside [C26.trRejectRange / nz](C26.lean#L23270) · `: ‖w‖^2 ≠ 0`

## Proposition 50.31 · No growth in any column.

The squared length of x splits into the squared lengths of R(w)x and x−R(w)x. The update is a contraction.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 308 · EPUB c50.xhtml · [C26.trRejectLength](C26.lean#L23288)

```lean
theorem trRejectLength (w x : E) :
    ‖x‖^2 = ‖trReject w x‖^2 + ‖x - trReject w x‖^2 ∧
    ‖trReject w x‖ ≤ ‖x‖
```

- Checked inside [C26.trRejectLength / diff](C26.lean#L23291) · `: x - trReject w x = (⟪x,w⟫_ℝ / ‖w‖^2) • w`
- Checked inside [C26.trRejectLength / orth](C26.lean#L23294) · `: ⟪trReject w x, x - trReject w x⟫_ℝ = 0`
- Checked inside [C26.trRejectLength / eq](C26.lean#L23297) · `:= norm_add_sq_real (trReject w x) (x - trReject w x)`
- Checked inside [C26.trRejectLength / split](C26.lean#L23298) · `: trReject w x + (x - trReject w x) = x`

## Lemma 50.32 · Measurable at a rank change.

For measurable old column and direction the updated column is measurable. For a fixed old column its new squared length is integrable on every probability space.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 309 · EPUB c50.xhtml · [C26.trRejectMeasurable](C26.lean#L23314)

```lean
theorem trRejectMeasurable (x w : Ω → E)
    (hx : Measurable x) (hw : Measurable w) :
    Measurable (fun ω => trReject (w ω) (x ω)) ∧
    ∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (a : E),
      Integrable (fun ω => ‖trReject (w ω) a‖^2) μ
```

- Checked inside [C26.trRejectMeasurable / update](C26.lean#L23319) · `(y : Ω → E) (m : Measurable y) : Measurable (fun ω => trReject (w ω) (y ω))`
- Checked inside [C26.trRejectMeasurable / ma](C26.lean#L23326) · `:= update (fun _ => a) measurable_const`

## Theorem 50.33 · The residual after one Gaussian product.

Suppose the sum of the lengths of the columns xᵢ is at most a positive number t. Write f for their total squared length. After one update with a standard Gaussian vector the total squared length is integrable. Its expectation multiplied by 3t² is at most 3t²f−f². The new sum of lengths is at most t on every outcome.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 309 · EPUB c50.xhtml · [C26.trOneGaussianStep](C26.lean#L23365)

```lean
theorem trOneGaussianStep (x : ι → EuclideanSpace ℝ κ)
    {t : ℝ} (ht : 0 < t) (mass : ∑ i, ‖x i‖ ≤ t) :
    let μ := stdGaussian (EuclideanSpace ℝ ι)
    let f := ∑ i, ‖x i‖^2
    let energyAfter := fun z => ∑ i, ‖trUpdated x z i‖^2
    Integrable energyAfter μ ∧
    3*t^2 * (∫ z, energyAfter z ∂μ) ≤ 3*t^2*f - f^2 ∧
    ∀ z, ∑ i, ‖trUpdated x z i‖ ≤ t
```

- Checked inside [C26.trOneGaussianStep / hm](C26.lean#L23376) · `: Measurable (trFresh x)`
- Checked inside [C26.trOneGaussianStep / ok](C26.lean#L23378) · `(i) : Integrable (fun z => ‖trUpdated x z i‖^2) μ`
- Checked inside [C26.trOneGaussianStep / small](C26.lean#L23381) · `(z) (u : EuclideanSpace ℝ κ) : ‖step z u‖ ≤ ‖u‖`
- Checked inside [C26.trOneGaussianStep / kill](C26.lean#L23383) · `(z) : step z (trFresh x z) = 0`
- Checked inside [C26.trOneGaussianStep / bound](C26.lean#L23386) · `(i) : 3*t^2 * (∫ z, ‖trUpdated x z i‖^2 ∂μ) ≤ 3*t^2*‖x i‖^2 - 2*t*‖x i‖^3 + f*‖x i‖^2`
- Checked inside [C26.trOneGaussianStep / m](C26.lean#L23389) · `:= trPilotMoments M i`

## Lemma 50.34 · An envelope for the energy.

Both L and F are measurable. If L(x) ≤ t then F(x) is between zero and t². Under any probability law with this budget almost surely, F is square integrable.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 310 · EPUB c50.xhtml · [C26.trFuelBound](C26.lean#L23428)

```lean
theorem trFuelBound (μ : Measure (ι → EuclideanSpace ℝ κ))
    [IsProbabilityMeasure μ] {t : ℝ}
    (h : ∀ᵐ x ∂μ, trSize x ≤ t) :
    Measurable (trSize (ι := ι) (κ := κ)) ∧
    Measurable (trFuel (ι := ι) (κ := κ)) ∧
    (∀ x : ι → EuclideanSpace ℝ κ, trSize x ≤ t →
      0 ≤ trFuel x ∧ trFuel x ≤ t^2) ∧
    MemLp trFuel 2 μ
```

- Checked inside [C26.trFuelBound / sm](C26.lean#L23436) · `: Continuous (trSize (ι`
- Checked inside [C26.trFuelBound / fm](C26.lean#L23439) · `: Continuous (trFuel (ι`
- Checked inside [C26.trFuelBound / bound](C26.lean#L23442) · `(x : ι → EuclideanSpace ℝ κ) (hx : trSize x ≤ t) : 0 ≤ trFuel x ∧ trFuel x ≤ t^2`
- Checked inside [C26.trFuelBound / pos](C26.lean#L23445) · `: 0 ≤ trSize x`

## Lemma 50.35 · Joint measurability of one draw.

The map taking the pair (x,z) to the entire updated family U(x,z) is measurable.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 310 · EPUB c50.xhtml · [C26.trPairMeasurable](C26.lean#L23472)

```lean
theorem trPairMeasurable :
    Measurable (fun p : (ι → EuclideanSpace ℝ κ) ×
      EuclideanSpace ℝ ι => trUpdated p.1 p.2)
```

- Checked inside [C26.trPairMeasurable / fresh](C26.lean#L23475) · `: Continuous (fun p : (ι → EuclideanSpace ℝ κ) × EuclideanSpace ℝ ι => trFresh p.1 p.2)`

## Theorem 50.36 · Averaging a fresh draw.

If the old state has budget L ≤ t almost surely for t positive, the next state has the same budget almost surely. Write m and m′ for the respective mean energies. Then 3t²m′ ≤ 3t²m−m².

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 311 · EPUB c50.xhtml · [C26.trAdvanceGain](C26.lean#L23515)

```lean
theorem trAdvanceGain
    (μ : Measure (ι → EuclideanSpace ℝ κ))
    [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 < t)
    (budget : ∀ᵐ x ∂μ, trSize x ≤ t) :
    (∀ᵐ x ∂trAdvance μ, trSize x ≤ t) ∧
    3*t^2 * (∫ x, trFuel x ∂trAdvance μ) ≤
      3*t^2 * (∫ x, trFuel x ∂μ) - (∫ x, trFuel x ∂μ)^2
```

- Checked inside [C26.trAdvanceGain / hm](C26.lean#L23525) · `: Measurable U`
- Checked inside [C26.trAdvanceGain / law](C26.lean#L23526) · `: trAdvance μ = (μ.prod γ).map U`
- Checked inside [C26.trAdvanceGain / prob](C26.lean#L23527) · `: IsProbabilityMeasure (trAdvance μ)`
- Checked inside [C26.trAdvanceGain / kept](C26.lean#L23531) · `: ∀ᵐ x ∂trAdvance μ, trSize x ≤ t`
- Checked inside [C26.trAdvanceGain / int](C26.lean#L23539) · `: Integrable trFuel (trAdvance μ)`
- Checked inside [C26.trAdvanceGain / joint](C26.lean#L23542) · `: Integrable (fun p => trFuel (U p)) (μ.prod γ)`
- Checked inside [C26.trAdvanceGain / lin](C26.lean#L23546) · `:= (sq.integrable (by norm_num)).const_mul (3*t^2)`
- Checked inside [C26.trAdvanceGain / quad](C26.lean#L23547) · `:= (memLp_two_iff_integrable_sq sq.aestronglyMeasurable).mp sq`
- Checked inside [C26.trAdvanceGain / lower](C26.lean#L23549) · `:= joint.integral_prod_left.const_mul (3*t^2)`
- Checked inside [C26.trAdvanceGain / gain](C26.lean#L23550) · `:= integral_mono_ae lower (lin.sub quad) (by filter_upwards [budget] with x hx exact (trOneGaussianStep x ht hx).2.1)`
- Checked inside [C26.trAdvanceGain / v](C26.lean#L23555) · `:= variance_nonneg trFuel μ`

## Theorem 50.37 · Energy after j independent draws.

For a deterministic initial family with L(x) ≤ t and t positive, μⱼ is a probability law supported on families of budget at most t. Its mean energy is at most 3t²/(j+3).

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 312 · EPUB c50.xhtml · [C26.trEvolutionBound](C26.lean#L23584)

```lean
theorem trEvolutionBound (x : ι → EuclideanSpace ℝ κ)
    {t : ℝ} (ht : 0 < t) (mass : trSize x ≤ t) (j : ℕ) :
    IsProbabilityMeasure (trEvolution x j) ∧
    (∀ᵐ y ∂trEvolution x j, trSize y ≤ t) ∧
    (∫ y, trFuel y ∂trEvolution x j) ≤ 3*t^2 / ((j : ℝ)+3)
```

- Checked inside [C26.trEvolutionBound / init](C26.lean#L23593) · `: ∀ᵐ y ∂Measure.dirac x, trSize y ≤ t`
- Checked inside [C26.trEvolutionBound / h](C26.lean#L23608) · `:= trGainStep (by positivity : 0 < 3*t^2) (by linarith [Nat.cast_nonneg (α := ℝ) j] : 2 ≤ (j : ℝ)+3) energy gain`

## Exercise 50.38 · Match the pilot width. ★★

With the same initial budget, take 2k+1 draws for a natural number k. Show that the resulting mean energy meets the target 2t²/(k+1) of Corollary 50.12. Does this include k equal to zero?

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 312 · EPUB c50.xhtml · [C26.trEvolutionWidth](C26.lean#L23623)

```lean
theorem trEvolutionWidth (x : ι → EuclideanSpace ℝ κ)
    {t : ℝ} (ht : 0 < t) (mass : trSize x ≤ t) (k : ℕ) :
    (∫ y, trFuel y ∂trEvolution x (2*k+1)) ≤
      2*t^2 / ((k : ℝ)+1)
```


## Proposition 50.39 · Count by rows in a moving basis.

For any real rectangular matrix M and orthonormal input basis b the sum of the squared lengths of M bᵢ equals the sum of the squares of all entries of M.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 312 · EPUB c50.xhtml · [C26.trBasisEnergy](C26.lean#L23653)

```lean
theorem trBasisEnergy (M : Matrix κ ι ℝ)
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) :
    trFuel (fun i => M.toEuclideanLin (b i)) = trEnergy M
```

- Checked inside [C26.trBasisEnergy / readRow](C26.lean#L23657) · `(i : ι) (a : κ) : M.toEuclideanLin (b i) a = ⟪b i,row a⟫_ℝ`

## Theorem 50.40 · Start from the trace.

Suppose A is real positive semidefinite, b is an orthonormal eigenbasis and xᵢ equals A bᵢ. The length of xᵢ equals its eigenvalue. Consequently L(x) equals the trace of A. If the trace is positive, after 2k+1 fresh Gaussian updates the mean energy is at most twice the squared trace divided by k+1.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 313 · EPUB c50.xhtml · [C26.trEigenStart](C26.lean#L23678)

```lean
theorem trEigenStart (A : Matrix ι ι ℝ) (h : A.PosSemidef) :
    let b := h.isHermitian.eigenvectorBasis
    let x := fun i => A.toEuclideanLin (b i)
    (∀ i, ‖x i‖ = h.isHermitian.eigenvalues i) ∧
    trSize x = A.trace ∧
    (0 < A.trace → ∀ k : ℕ,
      (∫ y, trFuel y ∂trEvolution x (2*k+1)) ≤
        2*A.trace^2 / ((k : ℝ)+1))
```

- Checked inside [C26.trEigenStart / act](C26.lean#L23687) · `(i) : x i = h.isHermitian.eigenvalues i • b i`
- Checked inside [C26.trEigenStart / len](C26.lean#L23690) · `(i) : ‖x i‖ = h.isHermitian.eigenvalues i`
- Checked inside [C26.trEigenStart / sum](C26.lean#L23693) · `: trSize x = A.trace`

## Corollary 50.41 · The energy that the pilot controls.

For the same A and eigenbasis b, let D be any matrix whose action never increases a length. Write yᵢ for D acting on A bᵢ. Each length is at most the associated eigenvalue, L(y) is at most the trace of A and F(y) equals the squared Frobenius norm of DA.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 313 · EPUB c50.xhtml · [C26.trResidualBasis](C26.lean#L23706)

```lean
theorem trResidualBasis (A D : Matrix ι ι ℝ)
    (h : A.PosSemidef)
    (small : ∀ u, ‖D.toEuclideanLin u‖ ≤ ‖u‖) :
    let b := h.isHermitian.eigenvectorBasis
    let x := fun i => A.toEuclideanLin (b i)
    let y := fun i => D.toEuclideanLin (x i)
    (∀ i, ‖y i‖ ≤ h.isHermitian.eigenvalues i) ∧
    trSize y ≤ A.trace ∧ trFuel y = trEnergy (D * A)
```

- Checked inside [C26.trResidualBasis / eq](C26.lean#L23719) · `: y = fun i => (D * A).toEuclideanLin (b i)`

## Lemma 50.42 · Insert one product into a span.

Let T be the sum of S and the line spanned by v. Put w = Dₛv. Then Dₜx = R(w)Dₛx for every x, including when v lies in S.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 314 · EPUB c50.xhtml · [C26.trInsertDirection](C26.lean#L23756)

```lean
theorem trInsertDirection (S : Submodule ℝ E) (x v : E) :
    trOutside (S ⊔ ℝ ∙ v) x =
      trReject (trOutside S v) (trOutside S x)
```

- Checked inside [C26.trInsertDirection / eq](C26.lean#L23763) · `: q = trOutside S x - c • w`
- Checked inside [C26.trInsertDirection / perp](C26.lean#L23764) · `(y : E) : trOutside S y ∈ S.orthogonal`
- Checked inside [C26.trInsertDirection / hq](C26.lean#L23766) · `: q ∈ S.orthogonal`
- Checked inside [C26.trInsertDirection / hs](C26.lean#L23769) · `: ∀ a ∈ S, ⟪q,a⟫_ℝ = 0`
- Checked inside [C26.trInsertDirection / hv](C26.lean#L23771) · `: ⟪q,v⟫_ℝ = 0`
- Checked inside [C26.trInsertDirection / hw](C26.lean#L23772) · `: ⟪q,v - S.starProjection v⟫_ℝ = 0`
- Checked inside [C26.trInsertDirection / ht](C26.lean#L23776) · `: ∀ y ∈ T, ⟪q,y⟫_ℝ = 0`
- Checked inside [C26.trInsertDirection / sub](C26.lean#L23782) · `: S ≤ T`
- Checked inside [C26.trInsertDirection / wt](C26.lean#L23783) · `: w ∈ T`
- Checked inside [C26.trInsertDirection / member](C26.lean#L23787) · `: x - q ∈ T`
- Checked inside [C26.trInsertDirection / diff](C26.lean#L23788) · `: x - q = S.starProjection x + c • w`
- Checked inside [C26.trInsertDirection / project](C26.lean#L23795) · `: T.starProjection x = x - q`

## Lemma 50.43 · Form the product before projecting.

The direction formed with coefficients z is the weighted sum of the columns. For any linear operator D on the output space, drawing from the columns Dxᵢ with the same z gives D applied to the original direction.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 314 · EPUB c50.xhtml · [C26.trFreshLinear](C26.lean#L23818)

```lean
omit [Fintype κ] in
theorem trFreshLinear (x : ι → EuclideanSpace ℝ κ)
    (z : EuclideanSpace ℝ ι) :
    trFresh x z = ∑ i, z i • x i ∧
    ∀ D : EuclideanSpace ℝ κ →ₗ[ℝ] EuclideanSpace ℝ κ,
      trFresh (fun i => D (x i)) z = D (trFresh x z)
```

- Checked inside [C26.trFreshLinear / explicitSum](C26.lean#L23823) · `(y : ι → EuclideanSpace ℝ κ) : trFresh y z = ∑ i, z i • y i`

## Theorem 50.44 · Any one column can come last.

With no products, the block residual equals x. For n+1 products choose any label j. Write z′ for the block obtained by omitting j in the inherited order. Then B(x,z) = U(B(x,z′),zⱼ).

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 315 · EPUB c50.xhtml · [C26.trBlockLast](C26.lean#L23859)

```lean
theorem trBlockLast (x : ι → EuclideanSpace ℝ κ) :
    (∀ z : Fin 0 → EuclideanSpace ℝ ι, trBlock x z = x) ∧
    (∀ (z : Fin (n+1) → EuclideanSpace ℝ ι) (j : Fin (n+1)),
      trBlock x z = trUpdated
        (trBlock x (fun i => z (j.succAbove i))) (z j))
```

- Checked inside [C26.trBlockLast / empty](C26.lean#L23866) · `: trSampleSpan x z = ⊥`
- Checked inside [C26.trBlockLast / joined](C26.lean#L23877) · `: trSampleSpan x z = S ⊔ ℝ ∙ v`
- Checked inside [C26.trBlockLast / col](C26.lean#L23891) · `: trFresh (trBlock x rest) (z j) = trOutside S v`

## Theorem 50.45 · From independent columns to the state law.

Take n independent standard Gaussian coefficient vectors. The block residual B(x,z) is a measurable function of the block, and its law is exactly μₙ of Theorem 50.37.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 315 · EPUB c50.xhtml · [C26.trBlockLaw](C26.lean#L23917)

```lean
theorem trBlockLaw (x : ι → EuclideanSpace ℝ κ) (n : ℕ) :
    MeasurePreserving (trBlock x)
      (Measure.pi fun _ : Fin n => stdGaussian (EuclideanSpace ℝ ι))
      (trEvolution x n)
```

- Checked inside [C26.trBlockLaw / eq](C26.lean#L23924) · `: trBlock x (n`
- Checked inside [C26.trBlockLaw / pairLaw](C26.lean#L23935) · `{α β : Type} [MeasurableSpace α] [MeasurableSpace β] (m : Measure α) [IsProbabilityMeasure m] (ν : Measure β) (g : (Fin n → α) → β) (hg : MeasurePreserving g (Measure.pi fun _ => m) ν) : MeasurePreserving (fun z : Fin (n+1) → α => (g (fun i => z (j.succAbove i)), z j)) (Measure.pi fun _ => m) (ν.prod m)`
- Checked inside [C26.trBlockLaw / split](C26.lean#L23943) · `:= measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => m) j`
- Checked inside [C26.trBlockLaw / swap](C26.lean#L23945) · `:= Measure.measurePreserving_swap.comp split`
- Checked inside [C26.trBlockLaw / both](C26.lean#L23946) · `:= hg.prod (MeasurePreserving.id m)`
- Checked inside [C26.trBlockLaw / join](C26.lean#L23947) · `:= both.comp swap`
- Checked inside [C26.trBlockLaw / old](C26.lean#L23949) · `: MeasurePreserving pair (Measure.pi fun _ : Fin (n+1) => γ) ((trEvolution x n).prod γ)`
- Checked inside [C26.trBlockLaw / applyU](C26.lean#L23955) · `: MeasurePreserving U ((trEvolution x n).prod γ) (trEvolution x (n+1))`
- Checked inside [C26.trBlockLaw / same](C26.lean#L23958) · `: trBlock x (n`

## Proposition 50.46 · Change the inputs, keep the products.

Fix any orthonormal basis b. Let xᵢ = A bᵢ and let uⱼ be the coordinate vector of zⱼ in b. The products made from x and u are exactly Azⱼ. The corresponding block residual consists of the images of bᵢ under M(A,z). Its energy equals the squared Frobenius norm of M(A,z).

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 316 · EPUB c50.xhtml · [C26.trRotateBlock](C26.lean#L23994)

```lean
theorem trRotateBlock (A : Matrix ι ι ℝ)
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι))
    (z : Fin n → EuclideanSpace ℝ ι) :
    let x := fun i => A.toEuclideanLin (b i)
    let u := fun j => b.repr (z j)
    (∀ j, trFresh x (u j) = A.toEuclideanLin (z j)) ∧
    (trBlock x u =
      fun i => (trPilotMatrix A z).toEuclideanLin (b i)) ∧
    trFuel (trBlock x u) = trEnergy (trPilotMatrix A z)
```

- Checked inside [C26.trRotateBlock / act](C26.lean#L24004) · `(j) : trFresh x (u j) = A.toEuclideanLin (z j)`
- Checked inside [C26.trRotateBlock / eq](C26.lean#L24006) · `:= congrArg A.toEuclideanLin (b.sum_repr (z j))`
- Checked inside [C26.trRotateBlock / same](C26.lean#L24009) · `: trSampleSpan x u = trImageSpan A z`
- Checked inside [C26.trRotateBlock / result](C26.lean#L24012) · `: trBlock x u = fun i => (trPilotMatrix A z).toEuclideanLin (b i)`

## Lemma 50.47 · Rotate the entire experiment.

Taking coordinates in b separately for each input preserves the product of n standard Gaussian laws. The resulting block residual has exactly the law from Theorem 50.45.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 317 · EPUB c50.xhtml · [C26.trRotateLaw](C26.lean#L24028)

```lean
theorem trRotateLaw (x : ι → EuclideanSpace ℝ ι)
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (n : ℕ) :
    let μ := Measure.pi fun _ : Fin n =>
      stdGaussian (EuclideanSpace ℝ ι)
    let U := fun z : Fin n → EuclideanSpace ℝ ι =>
      fun j => b.repr (z j)
    MeasurePreserving U μ μ ∧
    MeasurePreserving (trBlock x ∘ U) μ (trEvolution x n)
```

- Checked inside [C26.trRotateLaw / one](C26.lean#L24038) · `: MeasurePreserving b.repr γ γ`
- Checked inside [C26.trRotateLaw / all](C26.lean#L24040) · `: MeasurePreserving U μ μ`

## Theorem 50.48 · The Gaussian pilot estimate.

Suppose A is real positive semidefinite and k is a nonnegative integer. Draw 2k+1 independent standard Gaussian vectors in the original input space and project off the span of their images under A. The squared Frobenius norm of the remaining matrix is measurable, integrable and has mean at most 2 tr(A)²/(k+1).

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 317 · EPUB c50.xhtml · [C26.trActualPilot](C26.lean#L24064)

```lean
theorem trActualPilot (A : Matrix ι ι ℝ)
    (h : A.PosSemidef) (k : ℕ) :
    let μ := Measure.pi fun _ : Fin (2*k+1) =>
      stdGaussian (EuclideanSpace ℝ ι)
    let F := fun z : Fin (2*k+1) → EuclideanSpace ℝ ι =>
      trEnergy (trPilotMatrix A z)
    Measurable F ∧ Integrable F μ ∧
    (∫ z, F z ∂μ) ≤ 2*A.trace^2 / ((k : ℝ)+1)
```

- Checked inside [C26.trActualPilot / eq](C26.lean#L24077) · `: F = trFuel ∘ Y`
- Checked inside [C26.trActualPilot / law](C26.lean#L24079) · `: MeasurePreserving Y μ (trEvolution x (2*k+1))`
- Checked inside [C26.trActualPilot / mass](C26.lean#L24081) · `: trSize x = A.trace`
- Checked inside [C26.trActualPilot / nn](C26.lean#L24082) · `: 0 ≤ A.trace`
- Checked inside [C26.trActualPilot / zero](C26.lean#L24086) · `(i) : x i = 0`
- Checked inside [C26.trActualPilot / none](C26.lean#L24093) · `: F = fun _ => 0`
- Checked inside [C26.trActualPilot / pull](C26.lean#L24110) · `:= integral_map (μ := μ) law.measurable.aemeasurable (f := trFuel) fm.aestronglyMeasurable`

## Lemma 50.49 · Coordinates of a complementary projection.

Let S be a subspace and let b be any orthonormal basis of S. Form Q by writing its vectors as columns in the ambient coordinates. Then QᵀQ is the identity on the column labels and the matrix of the projection off S equals I−QQᵀ. Both identities hold for S of dimension zero.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 318 · EPUB c50.xhtml · [C26.trFrame](C26.lean#L24142)

```lean
theorem trFrame (S : Submodule ℝ (EuclideanSpace ℝ ι))
    {κ : Type} [Fintype κ] [DecidableEq κ]
    (b : OrthonormalBasis κ ℝ S) :
    let Q := Matrix.of fun i j => (b j : EuclideanSpace ℝ ι) i
    Qᵀ * Q = 1 ∧ trOutsideMatrix S = 1 - Q * Qᵀ
```

- Checked inside [C26.trFrame / coeff](C26.lean#L24148) · `(j : κ) (v : EuclideanSpace ℝ ι) : (Qᵀ *ᵥ v.ofLp) j = ⟪(b j : EuclideanSpace ℝ ι),v⟫_ℝ`
- Checked inside [C26.trFrame / act](C26.lean#L24163) · `: S.starProjection v = WithLp.toLp 2 ((Q * Qᵀ) *ᵥ v.ofLp)`

## Lemma 50.50 · Reading a column without choosing a basis.

For every block z we have M(A,z) = D(z)A. Each entry of D(z) is measurable in the block, including on the set where the rank drops.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 319 · EPUB c50.xhtml · [C26.trDEntries](C26.lean#L24207)

```lean
theorem trDEntries (A : Matrix ι ι ℝ) (n : ℕ) :
    (∀ z : Fin n → EuclideanSpace ℝ ι,
      trPilotMatrix A z = trD A z * A) ∧
    ∀ i j, Measurable (fun z : Fin n → EuclideanSpace ℝ ι =>
      trD A z i j)
```

- Checked inside [C26.trDEntries / act](C26.lean#L24212) · `(z : Fin n → EuclideanSpace ℝ ι) : (trD A z).toEuclideanLin = trOutside (trImageSpan A z)`
- Checked inside [C26.trDEntries / gm](C26.lean#L24227) · `: Measurable g`
- Checked inside [C26.trDEntries / eq](C26.lean#L24232) · `(z : Fin n → EuclideanSpace ℝ ι) : trSampleSpan (fun r => e r) (g z) = trImageSpan A z`
- Checked inside [C26.trDEntries / read](C26.lean#L24234) · `(l : Fin n) : trFresh (fun r => e r) (g z l) = A.toEuclideanLin (z l)`
- Checked inside [C26.trDEntries / entry](C26.lean#L24240) · `(z : Fin n → EuclideanSpace ℝ ι) : trBlock (fun r => e r) (g z) j i = trD A z i j`

## Theorem 50.51 · Freeze any pilot.

Suppose A is symmetric and s is positive. For every fixed z, T(z,w) is square integrable in w with mean tr(A). Its mean squared error is at most twice the squared Frobenius norm of M(A,z) divided by s.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 319 · EPUB c50.xhtml · [C26.trFreeze](C26.lean#L24282)

```lean
theorem trFreeze (A : Matrix ι ι ℝ) (sym : Aᵀ = A)
    (z : Fin n → EuclideanSpace ℝ ι) (hs : 0 < s) :
    let ν := Measure.pi fun _ : Fin s =>
      uniformOn (Set.univ : Set (ι → Bool))
    let T := fun w : Fin s → ι → Bool => trReport A z w
    MemLp T 2 ν ∧ (∫ w, T w ∂ν) = A.trace ∧
    (∫ w, (T w - A.trace)^2 ∂ν) ≤
      2 * trEnergy (trPilotMatrix A z) / s
```

- Checked inside [C26.trFreeze / frame](C26.lean#L24294) · `: Qᵀ * Q = 1 ∧ trD A z = 1 - Q * Qᵀ`
- Checked inside [C26.trFreeze / law](C26.lean#L24298) · `(l : Fin s) : HasLaw (Z l) ρ ν`
- Checked inside [C26.trFreeze / e](C26.lean#L24299) · `:= measurePreserving_eval (fun _ : Fin s => ρ) l`
- Checked inside [C26.trFreeze / all](C26.lean#L24301) · `: iIndepFun Z ν`
- Checked inside [C26.trFreeze / pair](C26.lean#L24304) · `: Pairwise fun i j => IndepFun (Z i) (Z j) ν`
- Checked inside [C26.trFreeze / main](C26.lean#L24306) · `: MemLp T 2 ν ∧ (∫ w, T w ∂ν) = A.trace ∧ variance T ν ≤ 2 * trEnergy (trPilotMatrix A z) / s`
- Checked inside [C26.trFreeze / pay](C26.lean#L24308) · `: ((1-trD A z)*A).trace = (Qᵀ*A*Q).trace`

## Lemma 50.52 · Joint measurability.

The reported value is measurable in the whole pair of random inputs.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 320 · EPUB c50.xhtml · [C26.trReportMeasurable](C26.lean#L24333)

```lean
theorem trReportMeasurable (A : Matrix ι ι ℝ) (n s : ℕ) :
    Measurable (fun p : (Fin n → EuclideanSpace ℝ ι) ×
      (Fin s → ι → Bool) => trReport A p.1 p.2)
```

- Checked inside [C26.trReportMeasurable / d](C26.lean#L24337) · `(i j : ι) : Measurable (fun p : X => trD A p.1 i j)`
- Checked inside [C26.trReportMeasurable / bit](C26.lean#L24340) · `(l : Fin s) (j : ι) : Measurable (fun p : X => trCoordinate (p.2 l) j)`
- Checked inside [C26.trReportMeasurable / coord](C26.lean#L24347) · `(l : Fin s) (i : ι) : Measurable (fun p : X => u l p i)`
- Checked inside [C26.trReportMeasurable / read](C26.lean#L24350) · `(l : Fin s) : Measurable (fun p : X => dotProduct (u l p) (A *ᵥ u l p))`
- Checked inside [C26.trReportMeasurable / pay](C26.lean#L24357) · `: Measurable (fun p : X => ((1-trD A p.1)*A).trace)`

## Proposition 50.53 · A product calculation with an envelope.

Let T be a jointly measurable real function on two probability spaces with the product law. Suppose that for each first input x, the function T(x,·) is square integrable with a common mean t. Suppose its mean squared error is bounded by g(x), where g is integrable under the first law. Then T is square integrable on the product, has mean t, and has variance at most the integral of g.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 321 · EPUB c50.xhtml · [C26.trProductRisk](C26.lean#L24385)

```lean
theorem trProductRisk (T : X × Y → ℝ) (m : Measurable T)
    (t : ℝ) (g : X → ℝ) (ok : Integrable g μ)
    (each : ∀ x, MemLp (fun y => T (x,y)) 2 ν ∧
      (∫ y, T (x,y) ∂ν) = t ∧
      (∫ y, (T (x,y) - t)^2 ∂ν) ≤ g x) :
    MemLp T 2 (μ.prod ν) ∧ (∫ p, T p ∂μ.prod ν) = t ∧
    variance T (μ.prod ν) ≤ ∫ x, g x ∂μ
```

- Checked inside [C26.trProductRisk / hm](C26.lean#L24393) · `: AEStronglyMeasurable H (μ.prod ν)`
- Checked inside [C26.trProductRisk / norm](C26.lean#L24395) · `(p : X × Y) : ‖H p‖ = H p`
- Checked inside [C26.trProductRisk / bound](C26.lean#L24397) · `: ∀ᵐ x ∂μ, (∫ y, H (x,y) ∂ν) ≤ g x`
- Checked inside [C26.trProductRisk / inner](C26.lean#L24399) · `: Integrable (fun x => ∫ y, H (x,y) ∂ν) μ`
- Checked inside [C26.trProductRisk / sectionInt](C26.lean#L24403) · `(x : X) : Integrable (fun y => H (x,y)) ν`
- Checked inside [C26.trProductRisk / e](C26.lean#L24404) · `:= (each x).1.sub (memLp_const t)`
- Checked inside [C26.trProductRisk / joint](C26.lean#L24406) · `: Integrable H (μ.prod ν)`
- Checked inside [C26.trProductRisk / diff](C26.lean#L24411) · `: MemLp (fun p => T p - t) 2 (μ.prod ν)`
- Checked inside [C26.trProductRisk / sq](C26.lean#L24414) · `: MemLp T 2 (μ.prod ν)`
- Checked inside [C26.trProductRisk / h](C26.lean#L24415) · `:= diff.add (memLp_const t)`
- Checked inside [C26.trProductRisk / mean](C26.lean#L24419) · `: (∫ p, T p ∂μ.prod ν) = t`

## Theorem 50.54 · Unconditional error of the trace estimate.

Take a real positive semidefinite matrix A, k a natural number and s a positive integer. With 2k+1 Gaussian inputs and s fresh sign probes the output is square integrable, has mean tr(A), and has variance at most 4 tr(A)² divided by s(k+1).

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 321 · EPUB c50.xhtml · [C26.trCompleteRisk](C26.lean#L24456)

```lean
theorem trCompleteRisk (A : Matrix ι ι ℝ)
    (h : A.PosSemidef) (k : ℕ) (hs : 0 < s) :
    let μ := trExperiment ι (2*k+1) s
    let T := fun p : (Fin (2*k+1) → EuclideanSpace ℝ ι) ×
      (Fin s → ι → Bool) => trReport A p.1 p.2
    MemLp T 2 μ ∧ (∫ p, T p ∂μ) = A.trace ∧
    variance T μ ≤ 4*A.trace^2 / (s*((k : ℝ)+1))
```

- Checked inside [C26.trCompleteRisk / sym](C26.lean#L24468) · `: Aᵀ = A`

## Exercise 50.55 · What does the instrument return at zero? ★★★

Let A be positive semidefinite with zero trace. Prove an identity for every output of the experiment, even for blocks of probability zero. Find the median of any odd collection of these outputs.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 322 · EPUB c50.xhtml · [C26.trZeroReport](C26.lean#L24504)

```lean
theorem trZeroReport (A : Matrix ι ι ℝ) (h : A.PosSemidef)
    (hz : A.trace = 0) (n s r : ℕ) :
    let T := fun p : (Fin n → EuclideanSpace ℝ ι) ×
      (Fin s → ι → Bool) => trReport A p.1 p.2
    (∀ p, T p = 0) ∧
    ∀ a : Fin (2*r+1) → (Fin n → EuclideanSpace ℝ ι) ×
      (Fin s → ι → Bool), ∀ y, trIsMedian r (T ∘ a) y ↔ y = 0
```

- Checked inside [C26.trZeroReport / zero](C26.lean#L24512) · `(p) : T p = 0`

## Corollary 50.56 · One actual run.

Suppose A is positive semidefinite with positive trace. Choose ε positive and a positive integer u with uε at least one. With k = s = 6u, the probability that the absolute error is at least ε tr(A) is at most one ninth.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 322 · EPUB c50.xhtml · [C26.trActualNinth](C26.lean#L24530)

```lean
theorem trActualNinth (A : Matrix ι ι ℝ) (h : A.PosSemidef)
    (ht : 0 < A.trace) {ε : ℝ} (he : 0 < ε)
    (u : ℕ) (hu : 0 < u) (rounds : 1 ≤ (u : ℝ)*ε) :
    let μ := trExperiment ι (2*(6*u)+1) (6*u)
    μ.real {p | ε*A.trace ≤ |trReport A p.1 p.2 - A.trace|} ≤
      1/9
```

- Checked inside [C26.trActualNinth / prob](C26.lean#L24537) · `: IsProbabilityMeasure μ`

## Theorem 50.57 · A median of complete experiments.

Under the assumptions of Corollary 50.56 take 2r+1 independent copies of the entire experiment. The median exists and is unique on each outcome. The probability that its absolute error exceeds ε tr(A) is at most 1 divided by 4·2ʳ.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 323 · EPUB c50.xhtml · [C26.trActualMedian](C26.lean#L24560)

```lean
theorem trActualMedian (A : Matrix ι ι ℝ) (h : A.PosSemidef)
    (ht : 0 < A.trace) {ε : ℝ} (he : 0 < ε)
    (u : ℕ) (hu : 0 < u) (rounds : 1 ≤ (u : ℝ)*ε) (r : ℕ) :
    let μ := trExperiment ι (2*(6*u)+1) (6*u)
    let ν := Measure.pi fun _ : Fin (2*r+1) => μ
    let T := fun p : (Fin (2*(6*u)+1) → EuclideanSpace ℝ ι) ×
      (Fin (6*u) → ι → Bool) => trReport A p.1 p.2
    (∀ a, ∃! y, trIsMedian r (T ∘ a) y) ∧
    ν.real {a | ∃ y, trIsMedian r (T ∘ a) y ∧
      ε*A.trace < |y - A.trace|} ≤ 1 / (4 * 2^r)
```

- Checked inside [C26.trActualMedian / prob](C26.lean#L24571) · `: IsProbabilityMeasure μ`
- Checked inside [C26.trActualMedian / m](C26.lean#L24577) · `: Measurable T`
- Checked inside [C26.trActualMedian / meas](C26.lean#L24578) · `(i) : Measurable (Y i)`
- Checked inside [C26.trActualMedian / ind](C26.lean#L24580) · `: iIndepFun Y ν`
- Checked inside [C26.trActualMedian / copy](C26.lean#L24586) · `(i) : MemLp (Y i) 2 ν`
- Checked inside [C26.trActualMedian / center](C26.lean#L24589) · `(i) : (∫ a, Y i a ∂ν) = A.trace`
- Checked inside [C26.trActualMedian / eq](C26.lean#L24595) · `: variance (Y i) ν = variance T μ`

## Theorem 50.58 · What the query transcript computes.

When the oracle returns the image under A, the report of the transcript equals T on every input. Its query count is n plus the dimension of the observed span plus s, and is at most 2n+s.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 324 · EPUB c50.xhtml · [C26.trTranscriptLaw](C26.lean#L24639)

```lean
theorem trTranscriptLaw (A : Matrix ι ι ℝ)
    (z : Fin n → EuclideanSpace ℝ ι) (w : Fin s → ι → Bool) :
    let out := trTranscript (fun v => A *ᵥ v) z w
    out.2 = trReport A z w ∧
    out.1 = n + Module.finrank ℝ (trImageSpan A z) + s ∧
    out.1 ≤ 2*n+s
```

- Checked inside [C26.trTranscriptLaw / frame](C26.lean#L24649) · `: trD A z = 1 - Q * Qᵀ`
- Checked inside [C26.trTranscriptLaw / pay](C26.lean#L24650) · `: ((1-trD A z)*A).trace = ∑ j, dotProduct (fun i => Q i j) (A *ᵥ (fun i => Q i j))`
- Checked inside [C26.trTranscriptLaw / rank](C26.lean#L24657) · `: Module.finrank ℝ S ≤ n`
- Checked inside [C26.trTranscriptLaw / h](C26.lean#L24658) · `:= finrank_range_le_card (R := ℝ) (fun j => A.toEuclideanLin (z j))`

## Exercise 50.59 · Counting complete runs. ★★

With k = s = 6u, give a worst-case product bound for one run and for the 2r+1 runs in Theorem 50.57. Does choosing the median call the oracle again?

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 324 · EPUB c50.xhtml · [C26.trTranscriptBudget](C26.lean#L24674)

```lean
theorem trTranscriptBudget (A : Matrix ι ι ℝ) (u r : ℕ)
    (z : Fin (2*r+1) → Fin (2*(6*u)+1) → EuclideanSpace ℝ ι)
    (w : Fin (2*r+1) → Fin (6*u) → ι → Bool) :
    let cost := fun i =>
      (trTranscript (fun v => A *ᵥ v) (z i) (w i)).1
    (∀ i, cost i ≤ 30*u+2) ∧
      (∑ i, cost i) ≤ (2*r+1)*(30*u+2)
```

- Checked inside [C26.trTranscriptBudget / cap](C26.lean#L24682) · `(i) : cost i ≤ 30*u+2`

## Lemma 50.60 · One column of the pilot.

For any input vector x the length of M(A,z)x equals the distance of Ax from the span of the sampled products. For any orthonormal basis b the squared Frobenius norm is the sum of these squared distances over the vectors of b.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 324 · EPUB c50.xhtml · [C26.trRangeIdentity](C26.lean#L24709)

```lean
theorem trRangeIdentity (A : Matrix ι ι ℝ)
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι))
    (z : Fin l → EuclideanSpace ℝ ι) :
    let d := fun x => rfDist
      ((fun t => A.toEuclideanLin (z t)), A.toEuclideanLin x)
    (∀ x, ‖(trPilotMatrix A z).toEuclideanLin x‖ = d x) ∧
    trEnergy (trPilotMatrix A z) = ∑ i, d (b i)^2
```

- Checked inside [C26.trRangeIdentity / act](C26.lean#L24718) · `(x) : ‖(trPilotMatrix A z).toEuclideanLin x‖ = d x`

## Lemma 50.61 · Relabel the tail.

Suppose the d positions are divided into k leading and m trailing positions with k+m = d. For any list of weights on those positions, the sum from index k onward equals the sum over the m right-hand labels of the disjoint union.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 325 · EPUB c50.xhtml · [C26.trLastLabels](C26.lean#L24739)

```lean
theorem trLastLabels {k m d : ℕ} (size : k+m=d)
    (w : Fin d → ℝ) :
    let e : (Fin k ⊕ Fin m) ≃ Fin d :=
      finSumFinEquiv.trans (finCongr size)
    (∑ j : Fin d with k ≤ j.val, w j) =
      ∑ i : Fin m, w (e (Sum.inr i))
```

- Checked inside [C26.trLastLabels / left](C26.lean#L24746) · `(i : Fin k) : (e (Sum.inl i)).val < k`
- Checked inside [C26.trLastLabels / right](C26.lean#L24748) · `(i : Fin m) : k ≤ (e (Sum.inr i)).val`

## Theorem 50.62 · The pilot in tail units.

Let A be a real positive semidefinite matrix of dimension d. Take k = n+1 at most d and p greater than one. For k+p independent standard Gaussian probes the expected energy of M(A,z) is at most the sum of the squared eigenvalues from position k onward times 1+k/(p−1). Positions begin at zero in decreasing order.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 325 · EPUB c50.xhtml · [C26.trTailPilot](C26.lean#L24772)

```lean
theorem trTailPilot (A : Matrix ι ι ℝ) (h : A.PosSemidef)
    (n p : ℕ) (room : n+1 ≤ Fintype.card ι) (hp : 1 < p) :
    let a := h.isHermitian.eigenvalues₀
    let μ := Measure.pi fun _ : Fin (n+1+p) =>
      stdGaussian (EuclideanSpace ℝ ι)
    let F := fun z : Fin (n+1+p) → EuclideanSpace ℝ ι =>
      trEnergy (trPilotMatrix A z)
    Integrable F μ ∧ (∫ z, F z ∂μ) ≤
      (1+((n : ℝ)+1)/(p-1 : ℝ)) *
      ∑ j : Fin (Fintype.card ι) with n+1 ≤ j.val, (a j)^2
```

- Checked inside [C26.trTailPilot / size](C26.lean#L24784) · `: n+1+m = Fintype.card ι`
- Checked inside [C26.trTailPilot / act](C26.lean#L24792) · `(i : Fin m) : A.toEuclideanLin (B (Sum.inr i)) = s i • B (Sum.inr i)`
- Checked inside [C26.trTailPilot / eig](C26.lean#L24794) · `(j : ι) : A.toEuclideanLin (b j) = h.isHermitian.eigenvalues j • b j`
- Checked inside [C26.trTailPilot / same](C26.lean#L24798) · `(j : ι) : h.isHermitian.eigenvalues j = a (f.symm j)`
- Checked inside [C26.trTailPilot / orth](C26.lean#L24803) · `(i j : Fin m) (hne : i ≠ j) : ⟪A.toEuclideanLin (B (Sum.inr i)), A.toEuclideanLin (B (Sum.inr j))⟫_ℝ = 0`
- Checked inside [C26.trTailPilot / leng](C26.lean#L24810) · `(i : Fin m) : ‖A.toEuclideanLin (B (Sum.inr i))‖^2 = (s i)^2`
- Checked inside [C26.trTailPilot / equal](C26.lean#L24814) · `: F = rfRangeError A.toEuclideanLin B`

## Exercise 50.63 · All the end cases at once. ★★

For every nonnegative k, prove that 2k+1 probes give expected energy at most twice the squared spectral tail after k positions. Include the empty matrix.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 326 · EPUB c50.xhtml · [C26.trTwiceTail](C26.lean#L24844)

```lean
theorem trTwiceTail (A : Matrix ι ι ℝ) (h : A.PosSemidef)
    (k : ℕ) :
    let a := h.isHermitian.eigenvalues₀
    let T := ∑ j : Fin (Fintype.card ι) with k ≤ j.val, (a j)^2
    let μ := Measure.pi fun _ : Fin (2*k+1) =>
      stdGaussian (EuclideanSpace ℝ ι)
    let F := fun z : Fin (2*k+1) → EuclideanSpace ℝ ι =>
      trEnergy (trPilotMatrix A z)
    (∫ z, F z ∂μ) ≤ 2*T ∧
    2*T ≤ 2*A.trace^2 / ((k : ℝ)+1)
```

- Checked inside [C26.trTwiceTail / pos](C26.lean#L24855) · `: 0 ≤ T`
- Checked inside [C26.trTwiceTail / tail](C26.lean#L24862) · `: T = ∑ j : Fin (Fintype.card ι) with q ≤ j.val, (a j)^2`
- Checked inside [C26.trTwiceTail / total](C26.lean#L24871) · `: T = ∑ j : Fin (Fintype.card ι), (a j)^2`
- Checked inside [C26.trTwiceTail / cap](C26.lean#L24876) · `(z : Fin (2*k+1) → EuclideanSpace ℝ ι) : F z ≤ 2*T`
- Checked inside [C26.trTwiceTail / bound](C26.lean#L24883) · `:= Metric.infDist_le_dist_of_mem (x := A.toEuclideanLin (b i)) (trImageSpan A z).zero_mem`
- Checked inside [C26.trTwiceTail / c](C26.lean#L24887) · `: Integrable (fun _ => 2*T) μ`
- Checked inside [C26.trTwiceTail / room](C26.lean#L24892) · `: n+1 ≤ Fintype.card ι`
- Checked inside [C26.trTwiceTail / low](C26.lean#L24893) · `: n+1 ≤ k`
- Checked inside [C26.trTwiceTail / hp](C26.lean#L24894) · `: 1 < p`
- Checked inside [C26.trTwiceTail / budget](C26.lean#L24895) · `: (n : ℝ)+1 ≤ (p : ℝ)-1`
- Checked inside [C26.trTwiceTail / factor](C26.lean#L24898) · `: 1+((n : ℝ)+1)/(p-1 : ℝ) ≤ 2`
- Checked inside [C26.trTwiceTail / v](C26.lean#L24899) · `:= (div_le_one (by linarith [Nat.cast_nonneg (α := ℝ) n] : 0 < (p : ℝ)-1)).mpr budget`
- Checked inside [C26.trTwiceTail / bound](C26.lean#L24901) · `(l : ℕ) (hl : l = n+1+p) : (∫ z, trEnergy (trPilotMatrix A z) ∂Measure.pi (fun _ : Fin l => stdGaussian (EuclideanSpace ℝ ι))) ≤ 2*T`

## Theorem 51.1 · Symmetrization on a pair.

Four times the squared error of the average of x and y about t, expressed without fractions, plus the squared difference of x and y is twice the sum of their individual squared errors.

Checked inline · 51. Exchange the pilot and the test · PDF code p. 327 · EPUB c51.xhtml · [C26.trSymmetry](C26.lean#L24937)

```lean
theorem trSymmetry (x y t : Int) :
    trDev (x+y) (2*t) + trDev x y =
      2*(trDev x t + trDev y t)
```

- Checked inside [C26.trSymmetry / e](C26.lean#L24940) · `: x+y-2*t = (x-t)+(y-t)`
- Checked inside [C26.trSymmetry / f](C26.lean#L24941) · `: x-y = (x-t)-(y-t)`

## Exercise 51.2 · A deceptive error bar. ★★

Verify that rescaling the two equal estimates by subtracting the true trace gives a squared error of one in both cases. Compare with their squared difference.

Checked inline · 51. Exchange the pilot and the test · PDF code p. 328 · EPUB c51.xhtml · [C26.trPaired](C26.lean#L24969)

```lean
theorem trPaired (p : Bool) :
    trDev (trLeave p) 2 = 1 ∧
    trDev (trLeave p) (trLeave p) = 0
```


## Lemma 51.3 · Shared product accounting.

For m pilot columns whose joint image has rank r at most m, the initial sketch and the products with the joint basis fit in a budget of 2m.

Checked inline · 51. Exchange the pilot and the test · PDF code p. 328 · EPUB c51.xhtml · [C26.trShare](C26.lean#L24984)

```lean
theorem trShare (m r : Nat) (h : r ≤ m) : m+r ≤ 2*m
```


## Exercise 51.4 · A rank loss. ★★★

Supply three columns in a plane for which dropping one distinguished column changes the rank but dropping either other column does not. Why should a program hesitate before inverting all triangular factors?

Checked inline · 51. Exchange the pilot and the test · PDF code p. 328 · EPUB c51.xhtml · [C26.trRankLoss](C26.lean#L24996)

```lean
theorem trRankLoss :
    let det := fun a b c d : Int => a*d-b*c
    det 1 1 0 0 = 0 ∧ det 1 0 0 1 = 1
```


## Example 51.5 · Rank after each deletion.

Number the columns of the plane matrix from zero. If columns zero and one are the first unit vector and column two is the second unit vector, deleting zero, one or two gives ranks two, two and one respectively.

Checked inline · 51. Exchange the pilot and the test · PDF code p. 328 · EPUB c51.xhtml · [C26.trDeletedRanks](C26.lean#L25010)

```lean
theorem trDeletedRanks :
    let C : Fin 3 → ℝ × ℝ := fun i => if i = 2 then (0,1) else (1,0)
    trRankAfter C 0 = 2 ∧ trRankAfter C 1 = 2 ∧ trRankAfter C 2 =
      1
```

- Checked inside [C26.trDeletedRanks / full](C26.lean#L25015) · `(i : Fin 3) (h : i ≠ 2) : trRankAfter C i = 2`
- Checked inside [C26.trDeletedRanks / a](C26.lean#L25017) · `: ((1,0) : ℝ × ℝ) ∈ S`
- Checked inside [C26.trDeletedRanks / b](C26.lean#L25022) · `: ((0,1) : ℝ × ℝ) ∈ S`
- Checked inside [C26.trDeletedRanks / top](C26.lean#L25024) · `: S = ⊤`
- Checked inside [C26.trDeletedRanks / image](C26.lean#L25032) · `: C '' {j | j ≠ 2} = {((1,0) : ℝ × ℝ)}`

## Lemma 52.1 · A rank one check.

If a matrix is the outer product of an integral vector with itself, using its two scalar test responses x and y gives a core xy. The crossed product of the response vectors equals the core times the original matrix.

Checked inline · 52. All questions in one batch · PDF code p. 329 · EPUB c52.xhtml · [C26.trOuterEntry](C26.lean#L25068)

```lean
theorem trOuterEntry (u v x y : Int) :
    (u*x)*(v*y) = (x*y)*(trOuter u v).2.1
```


## Exercise 52.2 · An unlucky sign sketch. ★★★

For A with all entries one on a plane, let both tests be independent pairs of signs. Find the probability that a scalar core vanishes. What does the pseudoinverse construction return for B in that event?

Checked inline · 52. All questions in one batch · PDF code p. 329 · EPUB c52.xhtml · [C26.trCoreFailure](C26.lean#L25083)

```lean
theorem trCoreFailure :
    let survives := fun a b : Int => a+b ≠ 0
    survives 1 1 ∧ survives (-1) (-1) ∧
    ¬ survives 1 (-1) ∧ ¬ survives (-1) 1 ∧
    4^2-2^2 = 12
```


## Proposition 52.3 · Two confidence regimes.

If v ≤ u, the sum uv+v² is at most 2uv. If u ≤ v, it is at most twice v².

Checked inline · 52. All questions in one batch · PDF code p. 330 · EPUB c52.xhtml · [C26.trRegimes](C26.lean#L25106)

```lean
theorem trRegimes (u v : Nat) :
    (v ≤ u → u*v+v*v ≤ 2*(u*v)) ∧
    (u ≤ v → u*v+v*v ≤ 2*(v*v))
```

- Checked inside [C26.trRegimes / e](C26.lean#L25110) · `:= Nat.mul_le_mul_right v h <;> omega`

## Exercise 52.4 · Exact fallback. ★★

Suppose n equals 5000, u equals 100 and v equals eight. Evaluate uv+v² and uv². Can you conclude that the nonadaptive method will beat exact recovery on this machine?

Checked inline · 52. All questions in one batch · PDF code p. 330 · EPUB c52.xhtml · [C26.trQueryScales](C26.lean#L25121)

```lean
theorem trQueryScales :
    100*8+8*8 = 864 ∧ 100*8*8 = 6400 ∧
    864 < 5000 ∧ 5000 < 6400
```


## Corollary 52.5 · Recovery at every coordinate.

For a real vector w and scalar test readings x and y, the outer product of xw and yw is xy times the outer product of w with itself. Division by a nonzero core recovers this last matrix.

Checked inline · 52. All questions in one batch · PDF code p. 330 · EPUB c52.xhtml · [C26.trCrossedMatrix](C26.lean#L25133)

```lean
theorem trCrossedMatrix {ι : Type*} (w : ι → ℝ) (x y : ℝ) :
    (fun i j => w i*x*(w j*y)) =
      (fun i j => x*y*(w i*w j)) ∧
    (x*y ≠ 0 → (fun i j => (w i*x*(w j*y))/(x*y)) =
      (fun i j => w i*w j))
```

- Checked inside [C26.trCrossedMatrix / h](C26.lean#L25138) · `(i j : ι) : w i*x*(w j*y) = x*y*(w i*w j)`

## Example 52.6 · The singular core event.

For the independent plane tests of Exercise 52.2, the chance of a zero core is three quarters. Every entry of the resulting rank one approximation vanishes on this event.

Checked inline · 52. All questions in one batch · PDF code p. 330 · EPUB c52.xhtml · [C26.trCoreLaw](C26.lean#L25154)

```lean
theorem trCoreLaw :
    let Ω := (Finset.univ : Finset ((Bool × Bool) × Bool × Bool))
    let bad := Ω.filter fun z => trTestSum z.1 * trTestSum z.2 = 0
    (bad.card : ℚ) / Ω.card = 3/4 ∧
    ∀ x y : ℝ, x*y = 0 →
      (fun _ _ : Fin 2 => x * (x*y)⁻¹ * y) =
      (fun _ _ : Fin 2 => (0 : ℝ))
```


## Lemma 53.1 · Two spectral masses.

For a diagonal plane operator with eigenvalues a and b and a vector (x,y), the first unnormalized moment is the sum of the eigenvalues times their squared coordinates. For a constant eigenvalue it is that value times the entire mass.

Checked inline · 53. The measure seen by a vector · PDF code p. 331 · EPUB c53.xhtml · [C26.trEqualMass](C26.lean#L25188)

```lean
theorem trEqualMass (a x y : Int) :
    trMoment a a x y = a*(x*x+y*y)
```


## Exercise 53.2 · Normalization bias. ★★★

In a plane choose the first axis with probability one quarter and the second with probability three quarters. Give the chosen vector squared length four or four thirds respectively, with a balanced sign. Check isotropy and evaluate the expected normalized Rayleigh quotient on the projector onto the first axis.

Checked inline · 53. The measure seen by a vector · PDF code p. 331 · EPUB c53.xhtml · [C26.trBiased](C26.lean#L25202)

```lean
theorem trBiased :
    3*12 = 12*3 ∧ 9*4 = 12*3 ∧ 3*2 ≠ 12
```


## Proposition 53.3 · Known nodes.

Two assignments of integer weights to the same pair of distinct integer nodes agree if their total and first moments agree.

Checked inline · 53. The measure seen by a vector · PDF code p. 332 · EPUB c53.xhtml · [C26.trTwoNodes](C26.lean#L25216)

```lean
theorem trTwoNodes (a b x y u v : Int) (hab : a ≠ b)
    (s : x+y = u+v) (r : a*x+b*y = a*u+b*v) :
    x = u ∧ y = v
```

- Checked inside [C26.trTwoNodes / e](C26.lean#L25219) · `:= congrArg (fun t => b*t) s`
- Checked inside [C26.trTwoNodes / p](C26.lean#L25221) · `: (a-b)*(x-u) = 0`

## Exercise 53.4 · Unknown nodes. ★★

Give two different symmetric pairs of nodes with equal weights whose first moments match and whose second moments differ. Explain the implication for one-step quadrature.

Checked inline · 53. The measure seen by a vector · PDF code p. 332 · EPUB c53.xhtml · [C26.trMomentTrap](C26.lean#L25235)

```lean
theorem trMomentTrap :
    (-1 : Int)+1 = -3+3 ∧
    (-1 : Int)^2+1^2 ≠ (-3 : Int)^2+3^2
```


## Lemma 53.5 · A repeated eigenvalue erases the coordinate split.

For the diagonal plane operator with real diagonal entries a and b, the quadratic form at (x,y) is ax²+by². For a=b it depends only on x²+y². Two vectors of equal squared length therefore have the same first moment in this case.

Checked inline · 53. The measure seen by a vector · PDF code p. 332 · EPUB c53.xhtml · [C26.trMomentReal](C26.lean#L25250)

```lean
theorem trMomentReal (a b x y : ℝ) :
    let dot := fun u v : ℝ × ℝ => u.1*v.1 + u.2*v.2
    let u := (x,y)
    dot u (trDiagonalAction a b u) = a*x^2+b*y^2 ∧
    dot u (trDiagonalAction a a u) = a*dot u u ∧
    ∀ z w : ℝ, x^2+y^2 = z^2+w^2 →
      dot u (trDiagonalAction a a u) =
      dot (z,w) (trDiagonalAction a a (z,w))
```

- Checked inside [C26.trMomentReal / wgt](C26.lean#L25261) · `:= congrArg (fun t : ℝ => a*t) h`

## Counterexample 53.6 · Isotropy before normalization.

Use four equally likely axis tickets, one for the first axis and three for the second. Flip an independent fair sign. Use length two on the first axis and the square root of four thirds on the second. The resulting vector is centered with identity second moment, but its normalized first-axis reading has mean one quarter.

Checked inline · 53. The measure seen by a vector · PDF code p. 333 · EPUB c53.xhtml · [C26.trAxisIsotropy](C26.lean#L25280)

```lean
theorem trAxisIsotropy :
    (∀ i, trSignedAxis i true = -trSignedAxis i false) ∧
    trAxisAverage (fun x _ => x) = 0 ∧ trAxisAverage (fun _ y => y) =
      0 ∧
    trAxisAverage (fun x _ => x^2) = 1 ∧ trAxisAverage
      (fun _ y => y^2) = 1 ∧
    trAxisAverage (fun x y => x*y) = 0 ∧
    trAxisAverage (fun x y => x^2/(x^2+y^2)) = 1/4 ∧
    (1+0:ℝ)/2 ≠ trAxisAverage (fun x y => x^2/(x^2+y^2))
```

- Checked inside [C26.trAxisIsotropy / h](C26.lean#L25289) · `: Real.sqrt (4/3)^2 = 4/3`

## Counterexample 53.7 · Two measures that agree on all affine tests.

Put equal masses at minus t and t. Evaluation at zero equals integration for every affine function. For t equal to one and three the two second moments are one and nine. No single evaluation rule at a common node integrates every quadratic on both pairs.

Checked inline · 53. The measure seen by a vector · PDF code p. 333 · EPUB c53.xhtml · [C26.trOneNodeObstruction](C26.lean#L25306)

```lean
theorem trOneNodeObstruction :
    (∀ a b t : ℝ, trSymmetricMean t (fun x => a*x+b) = a*0+b) ∧
    trSymmetricMean 1 (fun x => x^2) = 1 ∧
    trSymmetricMean 3 (fun x => x^2) = 9 ∧
    ¬ ∃ y : ℝ, ∀ t ∈ ({1,3} : Set ℝ),
      ∀ a b c : ℝ, trSymmetricMean t (fun x => a*x^2+b*x+c) =
        a*y^2+b*y+c
```

- Checked inside [C26.trOneNodeObstruction / h1](C26.lean#L25319) · `:= h 1 (by simp) 1 0 0`
- Checked inside [C26.trOneNodeObstruction / h3](C26.lean#L25320) · `:= h 3 (by simp) 1 0 0`

## Lemma 54.1 · Splitting the degree.

For degree d no greater than twice n, the pair produced by taking the smaller of d and n and assigning the remainder to the other side sums to d and has both entries at most n.

Checked inline · 54. Why k steps buy nearly twice as many moments · PDF code p. 334 · EPUB c54.xhtml · [C26.trSplitIndex](C26.lean#L25349)

```lean
theorem trSplitIndex (d n : Nat) (h : d ≤ 2*n) :
    let p := trSplitDegree n d
    p.1+p.2 = d ∧ p.1 ≤ n ∧ p.2 ≤ n
```


## Proposition 54.2 · Two approximation errors.

Suppose two answers are each within e of the same exact polynomial integral. Then they are within 2e of each other.

Checked inline · 54. Why k steps buy nearly twice as many moments · PDF code p. 335 · EPUB c54.xhtml · [C26.trTwoErrors](C26.lean#L25372)

```lean
theorem trTwoErrors (a b p e : Int)
    (x : trNear a p e) (y : trNear b p e) :
    trNear a b (2*e)
```


## Exercise 54.3 · The first missing moment. ★★

Take a symmetric matrix with two diagonal entries 1,3 and start with equal squared weights. Compare the exact degree two moment with the one-node rule. Identify the difference as a variance.

Checked inline · 54. Why k steps buy nearly twice as many moments · PDF code p. 335 · EPUB c54.xhtml · [C26.trOneStep](C26.lean#L25387)

```lean
theorem trOneStep :
    (1 : Int)^2 + 3^2 - 2*2^2 =
      (1-2)^2 + (3-2)^2 ∧
    (1 : Int)^2+3^2 = 2*5
```


## Exercise 54.4 · A failure of an implementation test. ★★

A program checks only that the quadrature weights add to one and that the nodes lie in the spectral interval. Construct a rule on the preceding example passing both checks while failing already at degree one.

Checked inline · 54. Why k steps buy nearly twice as many moments · PDF code p. 335 · EPUB c54.xhtml · [C26.trBadRule](C26.lean#L25402)

```lean
theorem trBadRule :
    (1 : Nat) ≤ 3 ∧ 1+0 = 1 ∧ 2*1 ≠ 1+3
```


## Lemma 54.5 · The first residual.

In Exercise 54.3 the one-node error on the square function equals both the spectral variance and the squared norm of the first Lanczos residual.

Checked inline · 54. Why k steps buy nearly twice as many moments · PDF code p. 335 · EPUB c54.xhtml · [C26.trResidual](C26.lean#L25417)

```lean
theorem trResidual (x y : ℝ) (hx : x^2 = 1/2) (hy : y^2 = 1/2) :
    let m := trTwoNode id
    let f := fun t : ℝ => t^2
    m = 2 ∧ trTwoNode f = 5 ∧ trSingleNode m f = 4 ∧
    trTwoNode f - trSingleNode m f =
      trTwoNode (fun t => (t-m)^2) ∧
    (x-m*x)^2 + (3*y-m*y)^2 = trTwoNode f - trSingleNode m f
```


## Counterexample 54.6 · A positive rule with the wrong mean.

Evaluation at one is positive, normalized and supported in the allowed interval of Exercise 54.4. It fails on the identity function.

Checked inline · 54. Why k steps buy nearly twice as many moments · PDF code p. 335 · EPUB c54.xhtml · [C26.trFalsePositive](C26.lean#L25434)

```lean
theorem trFalsePositive :
    trSingleNode 1 (fun _ => 1) = 1 ∧
    (1:ℝ) ∈ Set.Icc (1:ℝ) 3 ∧
    (∀ f : ℝ → ℝ, (∀ t, 0 ≤ f t) → 0 ≤ trSingleNode 1 f) ∧
    trSingleNode 1 id ≠ trTwoNode id
```


## Proposition 55.1 · A rational stopping test.

For ρ = p/q with p smaller than q, the condition that the displayed tail bound is at most the reciprocal of a positive scale is equivalent to the integer comparison above. Multiplying both sides by q leaves the test unchanged.

Checked inline · 55. The logarithm has two error budgets · PDF code p. 336 · EPUB c55.xhtml · [C26.trPolyTest](C26.lean#L25470)

```lean
theorem trPolyTest (p q d scale : Nat) (h : p < q) :
    trTailTest p q d scale ↔
    scale*p^(d+1)*q ≤ (d+1)*(q-p)*q^(d+1)
```


## Exercise 55.2 · A small interval. ★★

For b twice a and k equal to four, certify the scalar tail bound at degree seven. If n equals 64, what is the resulting two-sided quadrature allowance?

Checked inline · 55. The logarithm has two error budgets · PDF code p. 336 · EPUB c55.xhtml · [C26.trLogEight](C26.lean#L25491)

```lean
theorem trLogEight :
    trTailTest 1 2 7 1024 ∧ ¬ trTailTest 1 2 7 1025 ∧
    8*(2*64) = 1024
```


## Lemma 55.3 · Separate the two errors.

Suppose the computed average is within q units of the exact sample average, and the latter within s units of the true trace. The total error is at most q+s.

Checked inline · 55. The logarithm has two error budgets · PDF code p. 337 · EPUB c55.xhtml · [C26.trCombine](C26.lean#L25504)

```lean
theorem trCombine (x y t q s : Int)
    (a : trNear x y q) (b : trNear y t s) :
    trNear x t (q+s)
```


## Exercise 55.4 · A determinant of one. ★★★

Use a diagonal matrix with entries four and one quarter. Compare exact sign measurements of its logarithm with the single-node Lanczos answer on those signs.

Checked inline · 55. The logarithm has two error budgets · PDF code p. 337 · EPUB c55.xhtml · [C26.trLogBias](C26.lean#L25519)

```lean
theorem trLogBias : 16*1 = 4^2 ∧ 16+1 = 17 ∧ 17 > 8
```


## Theorem 55.5 · Passing from a tolerance to an integer test.

Let p, q and d be natural numbers with p smaller than q and s a positive integer. At ratio p/q the real tail estimate is at most 1/s exactly when the test of Proposition 55.1 succeeds.

Checked inline · 55. The logarithm has two error budgets · PDF code p. 337 · EPUB c55.xhtml · [C26.trBoundIff](C26.lean#L25532)

```lean
theorem trBoundIff (p q d s : ℕ) (hp : p < q) (hs : 0 < s) :
    trLogTailMajorant ((p:ℝ)/q) d ≤ 1/(s:ℝ) ↔ trTailTest p q d s
```

- Checked inside [C26.trBoundIff / hq](C26.lean#L25534) · `: (0:ℝ) < q`
- Checked inside [C26.trBoundIff / hlt](C26.lean#L25535) · `: (p:ℝ) < q`
- Checked inside [C26.trBoundIff / hpos](C26.lean#L25536) · `: 0 < 1 - (p:ℝ)/q`
- Checked inside [C26.trBoundIff / he](C26.lean#L25543) · `: ((d:ℝ)+1) * (1-(p:ℝ)/q) * ((q:ℝ)^d*q) = ((d:ℝ)+1) * ((q:ℝ)-p) * (q:ℝ)^d`

## Example 55.6 · Restoring the scale.

For the half ratio in Exercise 55.2 the real degree-seven formula equals 1/1024. The full allowance for dimension 64 is 1/8.

Checked inline · 55. The logarithm has two error budgets · PDF code p. 337 · EPUB c55.xhtml · [C26.trEightAllowance](C26.lean#L25556)

```lean
theorem trEightAllowance :
    trLogTailMajorant (1/2) 7 = 1/1024 ∧
    2*64*trLogTailMajorant (1/2) 7 = 1/8
```


## Proposition 55.7 · Bias on every sign vector.

In Exercise 55.4 every sign vector has zero exact logarithmic measurement and Rayleigh quotient 17/8 for the original matrix. The one-node answer is strictly positive.

Checked inline · 55. The logarithm has two error budgets · PDF code p. 337 · EPUB c55.xhtml · [C26.trSignedLog](C26.lean#L25568)

```lean
theorem trSignedLog (x y : ℝ) (hx : x^2 = 1) (hy : y^2 = 1) :
    Real.log 4 + Real.log (1/4) = 0 ∧
    x^2*Real.log 4 + y^2*Real.log (1/4) = 0 ∧
    (4*x^2 + (1/4)*y^2)/(x^2+y^2) = 17/8 ∧
    0 < 2 * Real.log (17/8)
```

- Checked inside [C26.trSignedLog / hz](C26.lean#L25573) · `: Real.log 4 + Real.log (1/4) = 0`

## Proposition 56.1 · Test a congruence.

For a symmetric two by two K and diagonal scaling with entries x and y, the determinant after congruence is the original determinant times x²y². No assumption relates the diagonal basis of the scaling to the eigenvectors of K.

Checked inline · 56. A preconditioner with a known determinant · PDF code p. 338 · EPUB c56.xhtml · [C26.trCongruence](C26.lean#L25604)

```lean
theorem trCongruence (a b d x y : Int) :
    trDet (x*x*a) (x*y*b) (x*y*b) (y*y*d) =
      (x*x*(y*y))*trDet a b b d
```


## Exercise 56.2 · A failure of simultaneous diagonalization. ★★

Take B diagonal with entries one and zero. Let A−B have all entries one. Compute the two products AB and BA and compare the determinant ratio of I+A to I+B.

Checked inline · 56. A preconditioner with a known determinant · PDF code p. 339 · EPUB c56.xhtml · [C26.trNoCommute](C26.lean#L25625)

```lean
theorem trNoCommute :
    (2 : Int)*0+1*0 ≠ 1*1+0*1 ∧
    trDet 3 1 1 2 = 5 ∧ trDet 2 0 0 1 = 2 ∧
    2+3 = 5
```


## Lemma 56.3 · Control by two residual summaries.

If a finite nonnegative list is bounded by r and its sum by t, its sum of squares is at most rt.

Checked inline · 56. A preconditioner with a known determinant · PDF code p. 339 · EPUB c56.xhtml · [C26.trMixedNorm](C26.lean#L25638)

```lean
theorem trMixedNorm (xs : List Nat) (r t : Nat)
    (h : ∀ a ∈ xs, a ≤ r) (g : xs.sum ≤ t) :
    trMass xs ≤ r*t
```


## Exercise 56.4 · A tail concentrated in one direction. ★★

At fixed trace six and norm bound four, compare the two residual spectra (4,2,0) and (2,2,2). Evaluate the common bound and the actual sums of squares.

Checked inline · 56. A preconditioner with a known determinant · PDF code p. 339 · EPUB c56.xhtml · [C26.trSummaries](C26.lean#L25660)

```lean
theorem trSummaries :
    trMass [4,2,0] = 20 ∧ trMass [2,2,2] = 12 ∧
    4*6 = 24 ∧ 2*6 = 12
```


## Example 56.5 · Inspecting the preconditioned residual.

For A with rows (2,1) and (1,1) and B with rows (1,0) and (0,0), AB and BA differ. The ratio of shifted determinants is five halves. With C diagonal of entries √(1/2) and one, the matrix E=C(A−B)C has rank one, trace three halves and shifted determinant five halves.

Checked inline · 56. A preconditioner with a known determinant · PDF code p. 339 · EPUB c56.xhtml · [C26.trFullCongruence](C26.lean#L25679)

```lean
theorem trFullCongruence :
    let A : (ℝ × ℝ) × (ℝ × ℝ) := ((2,1),(1,1))
    let B : (ℝ × ℝ) × (ℝ × ℝ) := ((1,0),(0,0))
    let u := Real.sqrt (1/2)
    let C := ((u,0),(0,1))
    let E := trMulPlane (trMulPlane C (A-B)) C
    trMulPlane A B = ((2,0),(1,0)) ∧ trMulPlane B A = ((2,1),(0,0)) ∧
    trShiftDet A / trShiftDet B = 5/2 ∧
    trMulPlane (trMulPlane C ((2,0),(0,1))) C = ((1,0),(0,1)) ∧
    E.1 = u • E.2 ∧ E.2 ≠ 0 ∧
    E.1.1 + E.2.2 = 3/2 ∧ trShiftDet E = 5/2
```

- Checked inside [C26.trFullCongruence / h](C26.lean#L25690) · `: Real.sqrt (1/2)^2 = 1/2`

## Theorem 57.1 · More independent probes preserve the guarantee.

In the integer test for inverse failure probability h, if m probes suffice and m is at most n, then n probes also suffice with the same pilot and error budgets.

Checked inline · 57. When one probe can be justified · PDF code p. 340 · EPUB c57.xhtml · [C26.trMore](C26.lean#L25722)

```lean
theorem trMore (v a b m n h : Nat) (x : trAdequate v a b m h)
    (y : m ≤ n) : trAdequate v a b n h
```


## Exercise 57.2 · A threshold between one and two. ★★

Use thousandths as error units and their squares as variance units. Take total tolerance 50, quadrature allowance ten and inverse failure probability twenty. Where is the largest integral V for a single probe, and what happens at the next integer?

Checked inline · 57. When one probe can be justified · PDF code p. 341 · EPUB c57.xhtml · [C26.trOneOrTwo](C26.lean#L25735)

```lean
theorem trOneOrTwo :
    trAdequate 40 50 10 1 20 ∧
    ¬ trAdequate 41 50 10 1 20 ∧
    trAdequate 41 50 10 2 20
```


## Proposition 57.3 · A break-even rule.

With fixed k, compare a pilot enlarged by d products against a saving of j probes. The enlarged pilot costs no more precisely when d is at most kj.

Checked inline · 57. When one probe can be justified · PDF code p. 341 · EPUB c57.xhtml · [C26.trBuy](C26.lean#L25752)

```lean
theorem trBuy (r k m j d : Nat) :
    r+d+k*m ≤ r+k*(m+j) ↔ d ≤ k*j
```


## Exercise 57.4 · Changing both knobs. ★★

A pilot of width twenty leaves a requirement of five probes at twelve steps. A pilot of width fifty leaves a single probe at eight steps. Compare total products and determine the extra projection overhead, in product-time units, that would erase the advantage.

Checked inline · 57. When one probe can be justified · PDF code p. 341 · EPUB c57.xhtml · [C26.trTwoPilots](C26.lean#L25766)

```lean
theorem trTwoPilots (e : Nat) :
    50+1*8+e ≤ 20+5*12 ↔ e ≤ 22
```


## Proposition 58.1 · Two ways to obtain 196.

The mean squared deviation of the four distinct measurements is 196. The sum-of-squares formula of Chapter 47 gives the same answer.

Checked inline · 58. Enumerate every probe · PDF code p. 342 · EPUB c58.xhtml · [C26.trCensus](C26.lean#L25793)

```lean
theorem trCensus :
    40+20+8+4 = 4*18 ∧ trFourVar 18 40 20 8 4 = 4*196 ∧
    4*(6^2+3^2+2^2) = 196
```


## Lemma 58.2 · A rescaling of errors.

For every squared inner product s the two centered estimates, with the second multiplied by fourteen, are negatives of one another.

Checked inline · 58. Enumerate every probe · PDF code p. 342 · EPUB c58.xhtml · [C26.trPointwise](C26.lean#L25810)

```lean
theorem trPointwise (s : Int) :
    (4+s-18)+(14*19-s-14*18) = 0
```


## Exercise 58.3 · Check the intermediate strategy. ★★

Recover the two measurements after coordinate deflation by considering the product of the second and third signs. Compute the variance reduction factor with respect to an ordinary sign probe.

Checked inline · 58. Enumerate every probe · PDF code p. 343 · EPUB c58.xhtml · [C26.trAxis](C26.lean#L25823)

```lean
theorem trAxis :
    trDev 22 18 + trDev 14 18 = 2*16 ∧
    196*4 = 49*16
```


## Exercise 58.4 · Check the basis dependence. ★★

Replace u by the first coordinate vector, keeping the same rule A = I+uuᵀ. What does the sign estimator return? Compare the variance of the coordinate estimator.

Checked inline · 58. Enumerate every probe · PDF code p. 343 · EPUB c58.xhtml · [C26.trDiagonalCheck](C26.lean#L25837)

```lean
theorem trDiagonalCheck :
    8+4+4+4 = 4*5 ∧ trFourVar 5 8 4 4 4 = 4*3
```


## Example 58.5 · Deflation leaves one random product.

After removing the first coordinate in the four-dimensional experiment, the total estimate is 18+4bc for the second and third signs b and c. The values fourteen and twenty-two have equal probability. The variance is sixteen and the original variance divided by this one is 49/4.

Checked inline · 58. Enumerate every probe · PDF code p. 343 · EPUB c58.xhtml · [C26.trAxisLaw](C26.lean#L25857)

```lean
theorem trAxisLaw :
    (∀ b c : ℝ, b^2 = 1 → c^2 = 1 →
      trDeflatedAxis b c = 18 + 4*(b*c)) ∧
    trMean4 (fun b c => if trDeflatedAxis b c = 14 then 1 else 0) =
      1/2 ∧
    trMean4 (fun b c => if trDeflatedAxis b c = 22 then 1 else 0) =
      1/2 ∧
    trMean4 trDeflatedAxis = 18 ∧
    trMean4 (fun b c => (trDeflatedAxis b c - 18)^2) = 16 ∧
    trMean4 (fun b c => (4+(3+2*b+c)^2-18)^2) /
      trMean4 (fun b c => (trDeflatedAxis b c - 18)^2) = 49/4
```


## Example 58.6 · The two samplers exchange roles.

With the first unit vector replacing u, every sign measurement is five. The uniform coordinate sampler reads eight with probability one quarter and four with probability three quarters. It has mean five and variance three.

Checked inline · 58. Enumerate every probe · PDF code p. 343 · EPUB c58.xhtml · [C26.trDiagonalLaw](C26.lean#L25884)

```lean
theorem trDiagonalLaw :
    (∀ a b c d : ℝ, a^2 = 1 → b^2 = 1 → c^2 = 1 → d^2 = 1 →
      (a^2+b^2+c^2+d^2)+a^2 = 5) ∧
    trCoordinateMean id = 5 ∧
    trCoordinateMean (fun t => (t-5)^2) = 3 ∧
    trCoordinateMean (fun t => if t = 8 then 1 else 0) = 1/4 ∧
    trCoordinateMean (fun t => if t = 4 then 1 else 0) = 3/4
```


## Theorem 59.1 · Exact cancellation of the random part.

For any squared projection s the corrected error about eighteen is (1−α)(s−14). In particular the correction α equal to one gives zero error on every input.

Checked inline · 59. A control variate can beat deflation · PDF code p. 344 · EPUB c59.xhtml · [C26.trCorrect](C26.lean#L25918)

```lean
theorem trCorrect (s a : Int) :
    trControl s a - 18 = (1-a)*(s-14) ∧
    trControl s 1 = 18
```


## Exercise 59.2 · A fitted coefficient that changes the mean. ★★★

Evaluate the corrected mean in the two-outcome example. What would happen if the coefficient were the independent sign of a second experiment?

Checked inline · 59. A control variate can beat deflation · PDF code p. 344 · EPUB c59.xhtml · [C26.trFitted](C26.lean#L25939)

```lean
theorem trFitted :
    let f := fun a b : Int => 10-a*b
    f 1 1 + f (-1) (-1) = 18 ∧
    f 1 1 + f 1 (-1) + f (-1) 1 + f (-1) (-1) = 40
```


## Proposition 59.3 · A cleared square.

Adding the squared covariance to the scaled score gives exactly the squared residual of the normal equation.

Checked inline · 59. A control variate can beat deflation · PDF code p. 345 · EPUB c59.xhtml · [C26.trComplete](C26.lean#L25960)

```lean
theorem trComplete (v c a : Int) :
    v*trScore v c a + c*c = (v*a-c)*(v*a-c)
```

- Checked inside [C26.trComplete / p](C26.lean#L25962) · `: v*(v*(a*a)) = v*a*(v*a)`
- Checked inside [C26.trComplete / q](C26.lean#L25963) · `: v*(2*(c*a)) = 2*(v*a*c)`

## Exercise 59.4 · A zero-variance control. ★★

Can the optimal coefficient formula be used when W is already constant? Show what the correction does and determine the covariance.

Checked inline · 59. A control variate can beat deflation · PDF code p. 345 · EPUB c59.xhtml · [C26.trConstant](C26.lean#L25978)

```lean
theorem trConstant (x w a : Int) :
    x-a*(w-w) = x ∧ trScore 0 0 a = 0
```


## Counterexample 59.5 · A correct expectation can depend on who fits the coefficient.

For a balanced sign W, the correction 10−αW has mean nine when α=W. For a separately drawn independent fair sign α the values nine and eleven each have probability one half, with mean ten.

Checked inline · 59. A control variate can beat deflation · PDF code p. 345 · EPUB c59.xhtml · [C26.trFitLaw](C26.lean#L25991)

```lean
theorem trFitLaw :
    (∀ w : ℝ, w^2 = 1 → trCorrected w w = 9) ∧
    (trCorrected 1 1 + trCorrected (-1) (-1))/2 = 9 ∧
    trMean4 (fun w a => if trCorrected w a = 9 then 1 else 0) = 1/2 ∧
    trMean4 (fun w a => if trCorrected w a = 11 then 1 else 0) = 1/2 ∧
    trMean4 trCorrected = 10 ∧
    (∀ a : ℝ, (trCorrected 1 a + trCorrected (-1) a)/2 = 10)
```


## Proposition 59.6 · An almost surely constant control.

Let T be square-integrable under a probability measure. If W=w almost surely, then both readings are integrable, every real coefficient leaves the corrected response equal to T almost surely, and both the covariance of T with W and the variance of W are zero.

Checked inline · 59. A control variate can beat deflation · PDF code p. 345 · EPUB c59.xhtml · [C26.trConstantControl](C26.lean#L26012)

```lean
theorem trConstantControl {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T W : Ω → ℝ}
    (ht : MemLp T 2 μ) (w : ℝ) (hw : W =ᵐ[μ] fun _ => w) :
    Integrable T μ ∧ Integrable W μ ∧
    (∀ a : ℝ, (fun ω => T ω - a*(W ω-w)) =ᵐ[μ] T) ∧
    covariance T W μ = 0 ∧ variance W μ = 0
```

- Checked inside [C26.trConstantControl / mean](C26.lean#L26018) · `: (∫ ω, W ω ∂μ) = w`

## Theorem 60.1 · A persistent ordering.

For every budget at least three the leading-direction strategy has no larger risk than the coordinate strategy, which has no larger risk than the ordinary estimator under the given menu.

Checked inline · 60. A decision under a product budget · PDF code p. 346 · EPUB c60.xhtml · [C26.trOrdering](C26.lean#L26059)

```lean
theorem trOrdering (b : Nat) (h : 3 ≤ b) :
    trRiskLE 1 2 16 1 b ∧ trRiskLE 16 1 196 0 b
```


## Exercise 60.2 · Change the setup charge. ★★

A better pilot costs eleven products and achieves variance one per subsequent observation. The cheaper pilot still costs one with variance sixteen. Find the first admissible integer budget at which the more expensive method is at least as accurate.

Checked inline · 60. A decision under a product budget · PDF code p. 346 · EPUB c60.xhtml · [C26.trLate](C26.lean#L26073)

```lean
theorem trLate (b : Nat) :
    trRiskLE 1 11 16 1 b ↔ 12 ≤ b
```


## Proposition 60.3 · Optimal allocation on two pilot outcomes.

The cleared excess is the square of y−3x. It vanishes at counts two and six. This argument compares allocations with the same expected cost.

Checked inline · 60. A decision under a product budget · PDF code p. 347 · EPUB c60.xhtml · [C26.trAllocation](C26.lean#L26095)

```lean
theorem trAllocation (x y : Int) :
    trAlloc x y = (y-3*x)*(y-3*x) ∧ trAlloc 2 6 = 0
```

- Checked inside [C26.trAllocation / e](C26.lean#L26102) · `: 3*x*(3*x) = 9*(x*x)`

## Exercise 60.4 · Expected cost versus a hard cap. ★★

For the two allocations compare the average number of probes and the largest number on any run. Which one is allowed under a hard cap of four?

Checked inline · 60. A decision under a product budget · PDF code p. 347 · EPUB c60.xhtml · [C26.trHardCap](C26.lean#L26118)

```lean
theorem trHardCap (x y : Nat) (a : x ≤ 4) (b : y ≤ 4)
    (h : x+y = 8) : x = 4 ∧ y = 4
```


## Theorem 60.5 · Exact optimal risk.

On the positive real line, fix x+y = 8. The average risk of the two pilot outcomes is at least one, with equality only at (2,6). Equal allocation gives 5/4.

Checked inline · 60. A decision under a product budget · PDF code p. 348 · EPUB c60.xhtml · [C26.trRealAllocation](C26.lean#L26131)

```lean
theorem trRealAllocation (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (cost : x+y = 8) :
    (trRisk x y-1)*(16*x*y) = (y-3*x)^2 ∧
    1 ≤ trRisk x y ∧
    (trRisk x y = 1 ↔ x = 2 ∧ y = 6) ∧
    trRisk 4 4 = 5/4 ∧ trRisk 2 6 = 1
```

- Checked inside [C26.trRealAllocation / h](C26.lean#L26137) · `: (trRisk x y - 1)*(16*x*y) = (y-3*x)^2`
- Checked inside [C26.trRealAllocation / hp](C26.lean#L26141) · `: 0 < 16*x*y`
- Checked inside [C26.trRealAllocation / hmin](C26.lean#L26142) · `: 1 ≤ trRisk x y`
- Checked inside [C26.trRealAllocation / e](C26.lean#L26151) · `:= sub_eq_zero.mp (sq_eq_zero_iff.mp h.symm)`

## Example 60.6 · The mean conceals a peak.

Both allocations in Exercise 60.4 use four probes on average. Only the equal allocation meets the cap of four.

Checked inline · 60. A decision under a product budget · PDF code p. 348 · EPUB c60.xhtml · [C26.trCaps](C26.lean#L26163)

```lean
theorem trCaps :
    ((4:ℝ)+4)/2 = 4 ∧ ((2:ℝ)+6)/2 = 4 ∧
    max (4:ℕ) 4 ≤ 4 ∧ max (2:ℕ) 6 = 6 ∧ ¬ max (2:ℕ) 6 ≤ 4
```
