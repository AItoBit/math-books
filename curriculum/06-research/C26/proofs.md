# C26 · Randomized Numerical Linear Algebra

Working draft. The English statements below include the assumptions. The Lean signatures use the variables declared in the linked source. Each numbered result is followed by its proof or solution and its complete code. Local steps are checked within the enclosing declaration.

[PDF](C26.pdf) · [EPUB](C26.epub) · [Dependencies](axioms.txt)

## Lemma 1.1 · A minimax certificate.

The two losses sum to four plus twice the squared input, and at the origin each equals two.

Checked inline · 1. The row that decides a fit · PDF code p. 8 · EPUB c1.xhtml · [C26.cfLossPair](C26.lean#L135)

```lean
theorem cfLossPair (x : Int) :
    cfLoss x 1 + cfLoss x (-1) = 4+2*x^2 ∧
    cfLoss 0 1 = 2 ∧ cfLoss 0 (-1) = 2
```


## Proposition 1.2 · A necessary budget.

Success on nine tenths of all sign and position pairs forces inspection of at least four fifths of the candidate rows on the zero path for a deterministic algorithm.

Checked inline · 1. The row that decides a fit · PDF code p. 9 · EPUB c1.xhtml · [C26.cfBudget](C26.lean#L163)

```lean
theorem cfBudget (n h wins : Nat) (u : h ≤ n)
    (v : wins ≤ 2*h+(n-h)) (w : 18*n ≤ 10*wins) :
    4*n ≤ 5*h
```


## Exercise 1.3 · Achieve the bound. ★★★

For n equal to fifteen, find the smallest number of distinct requests that allows failure probability at most one tenth on every input. Describe the randomization explicitly.

Checked inline · 1. The row that decides a fit · PDF code p. 9 · EPUB c1.xhtml · [C26.cfFifteen](C26.lean#L177)

```lean
theorem cfFifteen :
    10*(15+12) = 9*(2*15) ∧
    10*(15+11) < 9*(2*15)
```


## Exercise 1.4 · An accounting test. ★

A preprocessing stage costs 800 units and makes each later fit cost 30 units. A direct fit costs 110 units each time. Determine the first number of fits at which the preprocessing plan is strictly cheaper.

Checked inline · 1. The row that decides a fit · PDF code p. 9 · EPUB c1.xhtml · [C26.cfAmortized](C26.lean#L202)

```lean
theorem cfAmortized (k : Nat) :
    800+30*k < 110*k ↔ 11 ≤ k
```


## Lemma 1.5 · The two quadratic losses.

At every real x the first loss is Nx². The second loss is nx²+N²(x−1)². Every collection of labels avoiding j gives exactly the same rows in both files.

Checked inline · 1. The row that decides a fit · PDF code p. 9 · EPUB c1.xhtml · [C26.cfTwoFiles](C26.lean#L230)

```lean
theorem cfTwoFiles (j : Fin (n+1)) (x : ℝ) :
    let N := (n : ℝ)+1
    cfRowsLoss (fun _ : Fin (n+1) => (1,0)) x = N*x^2 ∧
    cfRowsLoss (cfRow j) x = (n : ℝ)*x^2 + N^2*(x-1)^2 ∧
    ∀ S : Finset (Fin (n+1)), j ∉ S → ∀ i ∈ S, cfRow j i = (1,0)
```

- Checked inside [C26.cfTwoFiles / common](C26.lean#L239) · `: ∑ i ∈ Finset.univ.erase j, f i = ∑ _i ∈ Finset.univ.erase j, x^2`
- Checked inside [C26.cfTwoFiles / ne](C26.lean#L252) · `: i ≠ j`

## Theorem 1.6 · A changed answer with a known gap.

The first file has unique minimizer zero. The second has the strictly positive unique minimizer c = N²/(N²+n). At every x the excess over its minimum equals (N²+n)(x−c)².

Checked inline · 1. The row that decides a fit · PDF code p. 10 · EPUB c1.xhtml · [C26.cfChangedFit](C26.lean#L262)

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

- Checked inside [C26.cfChangedFit / hn](C26.lean#L271) · `: 0 < N`
- Checked inside [C26.cfChangedFit / hd](C26.lean#L272) · `: 0 < D`
- Checked inside [C26.cfChangedFit / root](C26.lean#L273) · `: D*c = N^2`
- Checked inside [C26.cfChangedFit / first](C26.lean#L274) · `(x) : F x = N*x^2`
- Checked inside [C26.cfChangedFit / second](C26.lean#L275) · `(x) : G x = (n : ℝ)*x^2 + N^2*(x-1)^2`
- Checked inside [C26.cfChangedFit / gap](C26.lean#L278) · `: G x - G c = D*(x-c)^2`

## Proposition 1.7 · Decoding over the reals.

Let the target s be either 1 or −1. With no visible noise, any finite multiplicative guarantee forces the solver to return s. With the extra unit of loss, an answer strictly below twice the optimum has the correct sign. Returning zero reaches the factor two for both targets, and some target incurs at least that factor for every answer.

Checked inline · 1. The row that decides a fit · PDF code p. 10 · EPUB c1.xhtml · [C26.cfDecode](C26.lean#L303)

```lean
theorem cfDecode (s x c : ℝ) (sign : s = 1 ∨ s = -1) :
    ((x-s)^2 ≤ c*0 → x = s) ∧
    1 ≤ 1+(x-s)^2 ∧ 1+(s-s)^2 = 1 ∧
    (1+(x-s)^2 < 2 → 0 < s*x) ∧
    1+((0 : ℝ)-s)^2 = 2 ∧
    (2 ≤ 1+(x-1)^2 ∨ 2 ≤ 1+(x+1)^2)
```

- Checked inside [C26.cfDecode / pair](C26.lean#L309) · `: 1+(x-1)^2 + (1+(x+1)^2) = 4+2*x^2`

## Counterexample 1.8 · Sign alone is insufficient.

For target 1 the estimate 10 has the correct sign and noisy loss 82, while the minimum is one.

Checked inline · 1. The row that decides a fit · PDF code p. 10 · EPUB c1.xhtml · [C26.cfPositiveMistake](C26.lean#L329)

```lean
theorem cfPositiveMistake :
    (0 : ℝ) < 10 ∧ 1+(10-1 : ℝ)^2 = 82 ∧ 1+(1-1 : ℝ)^2 = 1
```


## Exercise 1.9 · Can a biased coin do as well? ★★

There are 455 tickets and each specified position is missed by 91 of them. On a miss guess positive with a fixed probability q. Find the mean failure rate over the two possible signs and determine every q for which each sign has failure probability at most one tenth.

Checked inline · 1. The row that decides a fit · PDF code p. 11 · EPUB c1.xhtml · [C26.cfFallback](C26.lean#L342)

```lean
theorem cfFallback (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    let a := (91/455 : ℝ)*(1-q)
    let b := (91/455 : ℝ)*q
    0 ≤ a ∧ 0 ≤ b ∧ (a+b)/2 = 1/10 ∧
    ((a ≤ 1/10 ∧ b ≤ 1/10) ↔ q = 1/2) ∧
    (q = 1 → a = 0 ∧ b = 1/5)
```


## Example 1.10 · Opposite errors in the same average.

Let b be positive and consider the two by two matrix with all four entries b. Use the sign vectors (1,1) and (1,−1). The two quadratic readings have absolute error 2b each, yet their average equals the trace. The discrepancy can be made arbitrarily large.

Checked inline · 1. The row that decides a fit · PDF code p. 11 · EPUB c1.xhtml · [C26.cfOppositeReadings](C26.lean#L376)

```lean
theorem cfOppositeReadings (M : ℝ) :
    ∃ b : ℝ, 0 < b ∧ M < 2*b ∧
      |cfTwinRead b 1 1 - 2*b| = 2*b ∧
      |cfTwinRead b 1 (-1) - 2*b| = 2*b ∧
      (cfTwinRead b 1 1 + cfTwinRead b 1 (-1))/2 = 2*b
```

- Checked inside [C26.cfOppositeReadings / pos](C26.lean#L382) · `: 0 < b`
- Checked inside [C26.cfOppositeReadings / lo](C26.lean#L383) · `: M < 2*b`

## Proposition 1.11 · A storage count in scalar entries.

Store an n by k basis array and a full k by k core simultaneously. Counting one scalar per entry requires k times (n + k) slots. When k is positive the two arrays together exceed a single length n work vector, even at k equal to one. The count excludes indices, padding, compressed symmetric storage and other work arrays.

Checked inline · 1. The row that decides a fit · PDF code p. 11 · EPUB c1.xhtml · [C26.cfStoredBasis](C26.lean#L401)

```lean
theorem cfStoredBasis (n k : Nat) :
    Fintype.card (cfDenseSlots n k) = k*(n+k) ∧
    (0 < k → n < Fintype.card (cfDenseSlots n k))
```

- Checked inside [C26.cfStoredBasis / rows](C26.lean#L408) · `: n ≤ n*k`

## Exercise 1.12 · ★ · One block call.

A device accepts one block of k vectors in a call. With n equal to 4096 and k equal to 64, how many scalar slots do the basis and the dense core occupy? Compare with a single work vector. At eight bytes per scalar, report the difference in bytes.

Checked inline · 1. The row that decides a fit · PDF code p. 11 · EPUB c1.xhtml · [C26.cfBlockStorage](C26.lean#L420)

```lean
theorem cfBlockStorage :
    Fintype.card (cfDenseSlots 4096 64) = 266240 ∧
    (Fintype.card (cfDenseSlots 4096 64) - 4096)*8 = 2097152
```


## Lemma 2.1 · The cross term.

If two plane vectors (a,b) and (u,v) have zero inner product then the squared length of their difference is the sum of the two squared lengths.

Checked inline · 2. The choice of a coordinate system · PDF code p. 12 · EPUB c2.xhtml · [C26.cfPythagoras](C26.lean#L452)

```lean
theorem cfPythagoras (a b u v : Int) (h : a*u+b*v = 0) :
    (a-u)^2+(b-v)^2 = a^2+b^2+(u^2+v^2)
```


## Proposition 2.2 · Clear every denominator.

Multiplying the two-row objective by twenty-five gives a square measuring the coefficient discrepancy plus a square independent of the choice of coefficient.

Checked inline · 2. The choice of a coordinate system · PDF code p. 12 · EPUB c2.xhtml · [C26.cfResolved](C26.lean#L471)

```lean
theorem cfResolved (x p q : Int) :
    25*cfTwo x p q =
    (25*x-3*p-4*q)^2 + (4*p-3*q)^2
```


## Exercise 2.3 · A residual with no coefficient error. ★★

Take p equal to two and q equal to eleven. Find the optimum and the error at coefficient three. Which part of the objective remains after an exact solve?

Checked inline · 2. The choice of a coordinate system · PDF code p. 12 · EPUB c2.xhtml · [C26.cfUnavoidable](C26.lean#L486)

```lean
theorem cfUnavoidable :
    3*2+4*11 = 25*2 ∧ cfTwo 2 2 11 = 25 ∧
    cfTwo 3 2 11 = 50
```


## Exercise 2.4 · Two answers to a singular system. ★★★

Take the column (3,4) twice. With the same data as before show that any coefficient pair of sum two is optimal and determine the unique minimum length pair.

Checked inline · 2. The choice of a coordinate system · PDF code p. 13 · EPUB c2.xhtml · [C26.cfSingular](C26.lean#L503)

```lean
theorem cfSingular (x y : Int) (h : x+y = 2) :
    cfTwo (x+y) 2 11 = 25 ∧
    2*(x^2+y^2) = 4+(x-y)^2
```

- Checked inside [C26.cfSingular / e](C26.lean#L509) · `: 2*(x^2+y^2) = (x+y)^2+(x-y)^2`

## Theorem 2.5 · A factorization without a rank assumption.

The map R is onto, QR equals A, the range of Q is S and Q∗Q is the identity.

Checked inline · 2. The choice of a coordinate system · PDF code p. 13 · EPUB c2.xhtml · [C26.cfCoordinateFactors](C26.lean#L550)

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

- Checked inside [C26.cfCoordinateFactors / act](C26.lean#L559) · `(x : X) : Q (R x) = A x`
- Checked inside [C26.cfCoordinateFactors / eq](C26.lean#L566) · `: A.rangeRestrict x = b.repr.symm y`

## Corollary 2.6 · A coordinate for each dimension of the range.

For every A there are a linear isometry Q from a space of dimension rank A and an onto map R to that space with A = QR.

Checked inline · 2. The choice of a coordinate system · PDF code p. 13 · EPUB c2.xhtml · [C26.cfThin](C26.lean#L584)

```lean
theorem cfThin (A : X →ₗ[ℝ] Y) :
    let Z := EuclideanSpace ℝ (Fin (Module.finrank ℝ A.range))
    ∃ (Q : Z →ₗᵢ[ℝ] Y) (R : X →ₗ[ℝ] Z),
      Function.Surjective R ∧ ∀ x, Q (R x) = A x
```

- Checked inside [C26.cfThin / step](C26.lean#L590) · `:= cfCoordinateFactors A b`

## Proposition 2.7 · When the factor is triangular.

Let the input have d coordinates. If the range of A also has dimension d, the preceding basis can be chosen so that the ith coordinate of R applied to the jth coordinate vector vanishes whenever j is less than i.

Checked inline · 2. The choice of a coordinate system · PDF code p. 14 · EPUB c2.xhtml · [C26.cfTriangular](C26.lean#L600)

```lean
theorem cfTriangular (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] Y)
    (rank : Module.finrank ℝ A.range = d) :
    ∃ b : OrthonormalBasis (Fin d) ℝ A.range,
      Function.Surjective (cfAnalysis A b) ∧
      (∀ x, cfSynthesis A b (cfAnalysis A b x) = A x) ∧
      ∀ i j : Fin d, j < i →
        cfAnalysis A b (EuclideanSpace.single j 1) i = 0
```

- Checked inside [C26.cfTriangular / size](C26.lean#L608) · `: Module.finrank ℝ A.range = Fintype.card (Fin d)`
- Checked inside [C26.cfTriangular / step](C26.lean#L611) · `:= cfCoordinateFactors A b`

## Lemma 2.8 · Distance to every candidate.

For a subspace S of a finite dimensional real inner product space, write P for orthogonal projection onto S. For v in S and data y, the squared distance from y to v equals the squared distance from y to Py plus the squared distance from v to Py.

Checked inline · 2. The choice of a coordinate system · PDF code p. 14 · EPUB c2.xhtml · [C26.cfProjectionGap](C26.lean#L635)

```lean
theorem cfProjectionGap (S : Submodule ℝ Y)
    (y v : Y) (hv : v ∈ S) :
    ‖y-v‖^2 = ‖y-S.starProjection y‖^2 +
      ‖v-S.starProjection y‖^2
```

- Checked inside [C26.cfProjectionGap / ort](C26.lean#L639) · `:= Submodule.starProjection_inner_eq_zero y _ (S.sub_mem hv (S.starProjection_apply_mem y))`
- Checked inside [C26.cfProjectionGap / eq](C26.lean#L641) · `:= (norm_sub_sq_eq_norm_sq_add_norm_sq_iff_real_inner_eq_zero _ _).mpr ort`

## Theorem 2.9 · The fitted point and the normal equation.

A coefficient x minimizes squared loss exactly when Ax is the orthogonal projection of y onto the range of A. Equivalently A∗(y−Ax) is zero. At least one minimizer exists.

Checked inline · 2. The choice of a coordinate system · PDF code p. 14 · EPUB c2.xhtml · [C26.cfOptimalProjection](C26.lean#L654)

```lean
theorem cfOptimalProjection (A : X →ₗ[ℝ] Y) (y : Y) :
    let S := A.range
    let best := fun x => ∀ z, ‖y-A x‖^2 ≤ ‖y-A z‖^2
    (∃ x, best x) ∧ ∀ x, (best x ↔ A x = S.starProjection y) ∧
      (best x ↔ LinearMap.adjoint A (y-A x) = 0)
```

- Checked inside [C26.cfOptimalProjection / gap](C26.lean#L661) · `(z : X)`
- Checked inside [C26.cfOptimalProjection / low](C26.lean#L663) · `(x : X) (hx : A x = S.starProjection y) : best x`
- Checked inside [C26.cfOptimalProjection / eq](C26.lean#L668) · `: best x ↔ A x = S.starProjection y`
- Checked inside [C26.cfOptimalProjection / le](C26.lean#L670) · `:= h u`
- Checked inside [C26.cfOptimalProjection / zero](C26.lean#L672) · `: ‖A x-S.starProjection y‖^2 = 0`

## Proposition 2.10 · The small problem.

Using the factorization in Theorem 2.5, set c = Q∗y and e = y−Qc. Then Q∗e vanishes, and at every x the squared loss equals the sum of the squared length of e and the squared distance from Rx to c. A coefficient minimizes exactly when Rx = c.

Checked inline · 2. The choice of a coordinate system · PDF code p. 15 · EPUB c2.xhtml · [C26.cfReducedLoss](C26.lean#L697)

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

- Checked inside [C26.cfReducedLoss / unit](C26.lean#L708) · `: L (Q c) = c`
- Checked inside [C26.cfReducedLoss / he](C26.lean#L709) · `: L e = 0`
- Checked inside [C26.cfReducedLoss / proj](C26.lean#L713) · `: A.range.starProjection y = Q c`
- Checked inside [C26.cfReducedLoss / mem](C26.lean#L714) · `: Q c ∈ A.range`

## Lemma 2.11 · The price of a null component.

If x is active and Az equals Ax, the excess of the squared length of z over that of x is the squared length of z−x. Equality of lengths forces z = x.

Checked inline · 2. The choice of a coordinate system · PDF code p. 15 · EPUB c2.xhtml · [C26.cfNullCost](C26.lean#L753)

```lean
omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem cfNullCost (A : X →ₗ[ℝ] Y) {x z : X}
    (hx : x ∈ A.ker.orthogonal) (same : A z = A x) :
    ‖z‖^2 = ‖x‖^2 + ‖z-x‖^2 ∧ (‖z‖ = ‖x‖ ↔ z = x)
```

- Checked inside [C26.cfNullCost / hk](C26.lean#L756) · `: z-x ∈ A.ker`
- Checked inside [C26.cfNullCost / orth](C26.lean#L758) · `: ⟪z-x,x⟫_ℝ = 0`
- Checked inside [C26.cfNullCost / p](C26.lean#L759) · `:= norm_add_sq_eq_norm_sq_add_norm_sq_real orth`
- Checked inside [C26.cfNullCost / gap](C26.lean#L761) · `: ‖z‖^2 = ‖x‖^2 + ‖z-x‖^2`
- Checked inside [C26.cfNullCost / zero](C26.lean#L765) · `: ‖z-x‖^2 = 0`

## Theorem 2.12 · A unique active solution.

For every y there is exactly one active least squares minimizer. It is the unique shortest coefficient among all minimizers.

Checked inline · 2. The choice of a coordinate system · PDF code p. 15 · EPUB c2.xhtml · [C26.cfUniqueActive](C26.lean#L775)

```lean
theorem cfUniqueActive (A : X →ₗ[ℝ] Y) (y : Y) :
    let best := fun x => ∀ z, ‖y-A x‖^2 ≤ ‖y-A z‖^2
    ∃ x, best x ∧ x ∈ A.ker.orthogonal ∧
      ∀ z, best z → ‖x‖^2 ≤ ‖z‖^2 ∧
        (‖z‖ = ‖x‖ ↔ z = x) ∧ (z ∈ A.ker.orthogonal → z = x)
```

- Checked inside [C26.cfUniqueActive / hx](C26.lean#L783) · `: x ∈ A.ker.orthogonal`
- Checked inside [C26.cfUniqueActive / eq](C26.lean#L785) · `: A x = A.range.starProjection y`
- Checked inside [C26.cfUniqueActive / zero](C26.lean#L786) · `:= LinearMap.mem_ker.mp (A.ker.starProjection_apply_mem u)`
- Checked inside [C26.cfUniqueActive / same](C26.lean#L791) · `:= ((spec z).1.mp hz).trans eq.symm`
- Checked inside [C26.cfUniqueActive / other](C26.lean#L794) · `:= (cfNullCost A active same.symm).1`
- Checked inside [C26.cfUniqueActive / zero](C26.lean#L795) · `: ‖z-x‖^2 = 0`

## Proposition 2.13 · Keeping actual columns.

Given a linear map and a finite basis of the input, one can retain a subset of its columns that is independent and spans the range. Every original column is a linear combination of the retained columns. This is a choice of columns before orthonormalization.

Checked inline · 2. The choice of a coordinate system · PDF code p. 16 · EPUB c2.xhtml · [C26.cfRetain](C26.lean#L810)

```lean
theorem cfRetain {X Y ι : Type}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    [Fintype ι] (A : X →ₗ[ℝ] Y) (b : Module.Basis ι ℝ X) :
    ∃ (κ : Type) (_f : Fintype κ) (p : κ → ι),
      Function.Injective p ∧ LinearIndependent ℝ (A ∘ b ∘ p) ∧
      Submodule.span ℝ (Set.range (A ∘ b ∘ p)) = A.range ∧
      ∀ j, ∃ c : κ → ℝ, (∑ i, c i • A (b (p i))) = A (b j)
```

- Checked inside [C26.cfRetain / eq](C26.lean#L819) · `: Submodule.span ℝ (Set.range (A ∘ b ∘ p)) = A.range`
- Checked inside [C26.cfRetain / hw](C26.lean#L824) · `: A (b j) ∈ Submodule.span ℝ (Set.range (A ∘ b ∘ p))`

## Example 2.14 · One hundred coefficients, two coordinates.

Let A be a linear map between finite-dimensional real inner product spaces. Assume its domain has dimension one hundred and its range has dimension two. Predictions factor through a surjective coordinate map into a Euclidean plane followed by a linear isometry. Each fiber over an attainable prediction is a translate of a space of dimension ninety-eight. In particular every coefficient vector has a different representative with the same prediction.

Checked inline · 2. The choice of a coordinate system · PDF code p. 16 · EPUB c2.xhtml · [C26.cfHundredInputs](C26.lean#L851)

```lean
theorem cfHundredInputs (A : X →ₗ[ℝ] Y) (hundred : Module.finrank ℝ X = 100)
    (plane : Module.finrank ℝ A.range = 2) :
    (∃ (Q : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] Y)
       (R : X →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
       Function.Surjective R ∧ ∀ x, Q (R x) = A x) ∧
    Module.finrank ℝ A.ker = 98 ∧
    (∀ x y, A y = A x ↔ y - x ∈ A.ker) ∧
    ∀ x, ∃ y, y ≠ x ∧ A y = A x
```

- Checked inside [C26.cfHundredInputs / thin](C26.lean#L859) · `:= cfThin A`
- Checked inside [C26.cfHundredInputs / dim](C26.lean#L861) · `: Module.finrank ℝ A.ker = 98`
- Checked inside [C26.cfHundredInputs / d](C26.lean#L862) · `:= A.finrank_range_add_finrank_ker`
- Checked inside [C26.cfHundredInputs / h](C26.lean#L867) · `: 0 < Module.finrank ℝ A.ker`

## Exercise 2.15 · ★★ · What can any decoder recover?

Suppose A has a nonzero kernel vector v. An arbitrary decoder receives only the prediction. Show that on the two coefficient vectors x and x + v its largest recovery error is at least half the length of v. Does the argument require the decoder to be linear?

Checked inline · 2. The choice of a coordinate system · PDF code p. 16 · EPUB c2.xhtml · [C26.cfDecoderGap](C26.lean#L888)

```lean
omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem cfDecoderGap (A : X →ₗ[ℝ] Y) (g : Y → X)
    (x v : X) (zero : A v = 0) :
    ‖v‖ / 2 ≤ max ‖g (A x) - x‖ ‖g (A (x+v)) - (x+v)‖
```

- Checked inside [C26.cfDecoderGap / h](C26.lean#L893) · `:= dist_triangle (x+v) z x`

## Lemma 3.1 · The missing lower bound.

If a squared prediction error P dominates a squared coefficient error E times a positive squared lower scale s, and P is at most t, then sE ≤ t. In particular P smaller than sk excludes E at least k.

Checked inline · 3. A small residual can hide a large coefficient · PDF code p. 17 · EPUB c3.xhtml · [C26.cfPredict](C26.lean#L917)

```lean
theorem cfPredict (P E s t k : Nat)
    (h : s*E ≤ P) (g : P ≤ t) (small : P < s*k) :
    s*E ≤ t ∧ E < k
```

- Checked inside [C26.cfPredict / a](C26.lean#L923) · `:= Nat.mul_le_mul_left s (Nat.le_of_not_gt w)`

## Exercise 3.2 · A visible input disappears. ★★

On the grid with M equal to one hundred take t equal to one hundredth. Compute the exact Gram determinant and the determinant after rounding.

Checked inline · 3. A small residual can hide a large coefficient · PDF code p. 17 · EPUB c3.xhtml · [C26.cfRoundedGram](C26.lean#L940)

```lean
theorem cfRoundedGram :
    2*1 < 100 ∧
    10000*10001-10000*10000 = 10000 ∧
    10000*10000-10000*10000 = 0
```


## Proposition 3.3 · A determinant test for two columns.

The determinant of the Gram matrix of two plane columns equals the square of their signed area.

Checked inline · 3. A small residual can hide a large coefficient · PDF code p. 17 · EPUB c3.xhtml · [C26.cfArea](C26.lean#L955)

```lean
theorem cfArea (a b c d : Int) :
    (a^2+b^2)*(c^2+d^2)-(a*c+b*d)^2 =
      (a*d-b*c)^2
```


## Exercise 3.4 · What can be certified without rank? ★★

Give two coefficients an arbitrarily large distance apart that make the same prediction for the row (1,1). Explain why comparing only losses cannot distinguish them.

Checked inline · 3. A small residual can hide a large coefficient · PDF code p. 18 · EPUB c3.xhtml · [C26.cfNull](C26.lean#L969)

```lean
theorem cfNull (k : Int) :
    k+(-k) = 0 ∧ k^2+(-k)^2 = 2*k^2
```


## Lemma 3.5 · The image of each axis.

For every x the inner product of Avᵢ with Ax is sᵢ² times the inner product of vᵢ with x. Distinct basis vectors have orthogonal images, and the length of the ith image is sᵢ.

Checked inline · 3. A small residual can hide a large coefficient · PDF code p. 18 · EPUB c3.xhtml · [C26.cfSingularAxes](C26.lean#L1000)

```lean
theorem cfSingularAxes (A : X →ₗ[ℝ] Y) :
    let v := cfRightBasis A
    (∀ i x, ⟪A (v i),A x⟫_ℝ =
      (A.singularValues i)^2 * ⟪v i,x⟫_ℝ) ∧
    (∀ i j, i ≠ j → ⟪A (v i),A (v j)⟫_ℝ = 0) ∧
    ∀ i, ‖A (v i)‖ = A.singularValues i
```

- Checked inside [C26.cfSingularAxes / act](C26.lean#L1007) · `(i) (x : X) : ⟪A (v i),A x⟫_ℝ = (A.singularValues i)^2 * ⟪v i,x⟫_ℝ`
- Checked inside [C26.cfSingularAxes / eig](C26.lean#L1009) · `: LinearMap.adjoint A (A (v i)) = (A.singularValues i)^2 • v i`

## Theorem 3.6 · A diagonal formula for prediction error.

For every x the squared length of Ax is the sum of the squared coordinates of x in v, weighted by sᵢ². In particular, components with zero singular value contribute nothing.

Checked inline · 3. A small residual can hide a large coefficient · PDF code p. 18 · EPUB c3.xhtml · [C26.cfImageEnergy](C26.lean#L1030)

```lean
theorem cfImageEnergy (A : X →ₗ[ℝ] Y) (x : X) :
    ‖A x‖^2 = ∑ i, (A.singularValues (Fin.val i))^2 *
      ⟪cfRightBasis A i,x⟫_ℝ^2
```


## Proposition 3.7 · The active directions.

A basis vector vᵢ belongs to the kernel precisely when its index is at least the rank. Every earlier vector is active. Dividing each nonzero image by its singular value produces an orthonormal family spanning the range.

Checked inline · 3. A small residual can hide a large coefficient · PDF code p. 19 · EPUB c3.xhtml · [C26.cfActiveAxes](C26.lean#L1063)

```lean
theorem cfActiveAxes (A : X →ₗ[ℝ] Y) :
    let v := cfRightBasis A
    (∀ i, v i ∈ A.ker ↔ Module.finrank ℝ A.range ≤ i.val) ∧
    (∀ i : Fin (Module.finrank ℝ X), i.val < Module.finrank ℝ A.range →
      v i ∈ A.ker.orthogonal) ∧
    Orthonormal ℝ (cfLeftAxis A) ∧
    Submodule.span ℝ (Set.range (cfLeftAxis A)) = A.range
```

- Checked inside [C26.cfActiveAxes / pos](C26.lean#L1074) · `(i : Fin r) : 0 < A.singularValues i`
- Checked inside [C26.cfActiveAxes / unit](C26.lean#L1076) · `: Orthonormal ℝ (cfLeftAxis A)`
- Checked inside [C26.cfActiveAxes / diff](C26.lean#L1083) · `: j i ≠ j k`
- Checked inside [C26.cfActiveAxes / nz](C26.lean#L1093) · `:= (A.singularValues_pos_iff_lt_finrank_range.mpr hi).ne'`
- Checked inside [C26.cfActiveAxes / h](C26.lean#L1094) · `:= act i x`

## Theorem 3.8 · The compact inverse formula.

The vector A†y is active and its prediction is the orthogonal projection of y onto the range of A. Thus it is the shortest least squares solution. The formula also covers rank zero.

Checked inline · 3. A small residual can hide a large coefficient · PDF code p. 19 · EPUB c3.xhtml · [C26.cfPinvProjection](C26.lean#L1135)

```lean
theorem cfPinvProjection (A : X →ₗ[ℝ] Y) (y : Y) :
    cfPinv A y ∈ A.ker.orthogonal ∧
    A (cfPinv A y) = A.range.starProjection y ∧
    (∀ z, ‖y-A (cfPinv A y)‖^2 ≤ ‖y-A z‖^2) ∧
    (∀ z, (∀ w, ‖y-A z‖^2 ≤ ‖y-A w‖^2) →
      ‖cfPinv A y‖^2 ≤ ‖z‖^2 ∧
      (‖z‖ = ‖cfPinv A y‖ ↔ z = cfPinv A y))
```

- Checked inside [C26.cfPinvProjection / act](C26.lean#L1143) · `: cfPinv A y ∈ A.ker.orthogonal`
- Checked inside [C26.cfPinvProjection / read](C26.lean#L1148) · `: A (cfPinv A y) = ∑ i, ⟪cfLeftAxis A i,y⟫_ℝ • cfLeftAxis A i`
- Checked inside [C26.cfPinvProjection / coord](C26.lean#L1155) · `(j) : ⟪cfLeftAxis A j,y-A (cfPinv A y)⟫_ℝ = 0`
- Checked inside [C26.cfPinvProjection / eq](C26.lean#L1160) · `: A (cfPinv A y) = A.range.starProjection y`
- Checked inside [C26.cfPinvProjection / opt](C26.lean#L1170) · `:= (cfOptimalProjection A y).2`

## Lemma 3.9 · The last live direction.

Suppose r is positive and let s be the smallest positive singular value. Then s times the length of an active x is at most the length of Ax. This estimate is attained at the last active basis vector.

Checked inline · 3. A small residual can hide a large coefficient · PDF code p. 20 · EPUB c3.xhtml · [C26.cfLeastGain](C26.lean#L1184)

```lean
theorem cfLeastGain (A : X →ₗ[ℝ] Y)
    (hr : 0 < Module.finrank ℝ A.range) :
    let r := Module.finrank ℝ A.range
    let s := A.singularValues (r-1)
    0 < s ∧ (∀ x ∈ A.ker.orthogonal, s*‖x‖ ≤ ‖A x‖) ∧
    ∃ x ∈ A.ker.orthogonal, ‖x‖ = 1 ∧ ‖A x‖ = s
```

- Checked inside [C26.cfLeastGain / last](C26.lean#L1191) · `: r-1 < r`
- Checked inside [C26.cfLeastGain / hs](C26.lean#L1192) · `: 0 < s`
- Checked inside [C26.cfLeastGain / active](C26.lean#L1194) · `:= cfActiveAxes A`
- Checked inside [C26.cfLeastGain / lo](C26.lean#L1204) · `: s ≤ A.singularValues i`
- Checked inside [C26.cfLeastGain / zero](C26.lean#L1208) · `: ⟪cfRightBasis A i,x⟫_ℝ = 0`

## Theorem 3.10 · The exact amplification of data errors.

For positive rank r and smallest positive singular value s, the distance between the shortest fits to y and z is at most the distance between y and z divided by s. The largest output norm of the inverse on unit inputs is exactly 1/s.

Checked inline · 3. A small residual can hide a large coefficient · PDF code p. 20 · EPUB c3.xhtml · [C26.cfAmplification](C26.lean#L1236)

```lean
theorem cfAmplification (A : X →ₗ[ℝ] Y)
    (hr : 0 < Module.finrank ℝ A.range) :
    let r := Module.finrank ℝ A.range
    let s := A.singularValues (r-1)
    (∀ y z, ‖cfPinv A y - cfPinv A z‖ ≤ ‖y-z‖/s) ∧
    IsGreatest {w : ℝ | ∃ y, ‖y‖ = 1 ∧ ‖cfPinv A y‖ = w} (1/s)
```

- Checked inside [C26.cfAmplification / bound](C26.lean#L1244) · `(y z : Y) : ‖cfPinv A y - cfPinv A z‖ ≤ ‖y-z‖/s`
- Checked inside [C26.cfAmplification / unit](C26.lean#L1253) · `:= (cfActiveAxes A).2.2.1`
- Checked inside [C26.cfAmplification / zero](C26.lean#L1263) · `: cfPinv A 0 = 0`

## Exercise 3.11 · How small can the residual look? ★★

Given a positive tolerance ε, choose the second entry t of a diagonal design with first entry one so that the zero coefficient has residual length below ε but lies distance one from the exact coefficient. Show uniqueness.

Checked inline · 3. A small residual can hide a large coefficient · PDF code p. 21 · EPUB c3.xhtml · [C26.cfSmallResidual](C26.lean#L1275)

```lean
theorem cfSmallResidual {ε : ℝ} (h : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
    (∀ x y : ℝ, x^2+(t*y-t)^2 = 0 ↔ x = 0 ∧ y = 1) ∧
    (0-0 : ℝ)^2 + (0-1 : ℝ)^2 = 1 ∧
    (0 : ℝ)^2+(t*0-t)^2 < ε^2
```

- Checked inside [C26.cfSmallResidual / ht](C26.lean#L1281) · `: 0 < t`
- Checked inside [C26.cfSmallResidual / hi](C26.lean#L1282) · `: t < 1`
- Checked inside [C26.cfSmallResidual / low](C26.lean#L1283) · `: t < ε`
- Checked inside [C26.cfSmallResidual / ex](C26.lean#L1288) · `: x^2 = 0`
- Checked inside [C26.cfSmallResidual / ey](C26.lean#L1289) · `: (t*y-t)^2 = 0`
- Checked inside [C26.cfSmallResidual / v](C26.lean#L1290) · `: t*y = t*1`

## Theorem 3.12 · Squaring the gains.

Suppose the input space has dimension n+1 and the design has rank n+1. Write M and s for its first and last singular values. The extreme gains of the design are M and s, and those of the Gram map G are M² and s². Thus the condition number of G is the square of the condition number of A.

Checked inline · 3. A small residual can hide a large coefficient · PDF code p. 21 · EPUB c3.xhtml · [C26.cfGramNorms](C26.lean#L1320)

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

- Checked inside [C26.cfGramNorms / hs](C26.lean#L1334) · `: 0 < s`
- Checked inside [C26.cfGramNorms / hM](C26.lean#L1336) · `: 0 ≤ M`
- Checked inside [C26.cfGramNorms / act](C26.lean#L1337) · `(i) : G (v i) = (A.singularValues i)^2 • v i`
- Checked inside [C26.cfGramNorms / extremes](C26.lean#L1340) · `(i : Fin (Module.finrank ℝ X)) : s ≤ A.singularValues i ∧ A.singularValues i ≤ M`
- Checked inside [C26.cfGramNorms / axis](C26.lean#L1344) · `(i : Fin (Module.finrank ℝ X)) : ∃ x, ‖x‖ = 1 ∧ ‖A x‖ = A.singularValues i ∧ G x = (A.singularValues i)^2 • x`
- Checked inside [C26.cfGramNorms / energy](C26.lean#L1351) · `: ‖G x‖^2 = ∑ i, ((A.singularValues (Fin.val i))^2)^2 * ⟪v i,x⟫_ℝ^2`
- Checked inside [C26.cfGramNorms / bounds](C26.lean#L1358) · `(p : ℕ) (u : ℝ) (hu : 0 ≤ u) (e : u^2 = ∑ i, ((A.singularValues (Fin.val i))^p)^2 * ⟪v i,x⟫_ℝ^2) : s^p * ‖x‖ ≤ u ∧ u ≤ M^p * ‖x‖`
- Checked inside [C26.cfGramNorms / h](C26.lean#L1374) · `:= A.singularValues_nonneg i`
- Checked inside [C26.cfGramNorms / a](C26.lean#L1378) · `:= bounds 1 ‖A x‖ (norm_nonneg _) (by simp only [pow_one] exact cfImageEnergy A x)`

## Theorem 3.13 · The first singular perturbation.

Under the hypotheses of Theorem 3.12 allow any linear error D whose gain is at most u times the largest gain of G. A nonzero vector can be lost by G+D exactly when u times the squared condition number of A is at least one.

Checked inline · 3. A small residual can hide a large coefficient · PDF code p. 22 · EPUB c3.xhtml · [C26.cfGramThreshold](C26.lean#L1393)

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

- Checked inside [C26.cfGramThreshold / pos](C26.lean#L1403) · `: 0 < s^2`
- Checked inside [C26.cfGramThreshold / low](C26.lean#L1408) · `: s^2 * ‖x‖ ≤ ‖D x‖`
- Checked inside [C26.cfGramThreshold / ex](C26.lean#L1409) · `: G x = -(D x)`
- Checked inside [C26.cfGramThreshold / w](C26.lean#L1410) · `: s^2 * ‖x‖ ≤ ‖G x‖`

## Theorem 3.14 · Reading the compact factorization in both directions.

On an input x the design has expansion ∑ sᵢ⟪vᵢ,x⟫uᵢ over the r positive axes. The inverse applied to Ax gives ∑ ⟪vᵢ,x⟫vᵢ over the same indices. The active right axes span the orthogonal complement of the kernel.

Checked inline · 3. A small residual can hide a large coefficient · PDF code p. 23 · EPUB c3.xhtml · [C26.cfCompact](C26.lean#L1445)

```lean
theorem cfCompact (A : X →ₗ[ℝ] Y) :
    let r := Module.finrank ℝ A.range
    let v := fun i : Fin r =>
      cfRightBasis A (Fin.castLE A.finrank_range_le i)
    (∀ x, A x = ∑ i : Fin r, (A.singularValues i * ⟪v i,x⟫_ℝ) • cfLeftAxis A i) ∧
    (∀ x, cfPinv A (A x) = ∑ i, ⟪v i,x⟫_ℝ • v i) ∧
    Submodule.span ℝ (Set.range v) = A.ker.orthogonal
```

- Checked inside [C26.cfCompact / pos](C26.lean#L1453) · `(i : Fin r) : A.singularValues i ≠ 0`
- Checked inside [C26.cfCompact / back](C26.lean#L1455) · `(x : X) : cfPinv A (A x) = ∑ i, ⟪v i,x⟫_ℝ • v i`
- Checked inside [C26.cfCompact / ax](C26.lean#L1458) · `: ⟪A (v i),A x⟫_ℝ = (A.singularValues i)^2 * ⟪v i,x⟫_ℝ`
- Checked inside [C26.cfCompact / same](C26.lean#L1466) · `(x : X) : A (cfPinv A (A x)) = A x`
- Checked inside [C26.cfCompact / inker](C26.lean#L1485) · `: x-cfPinv A (A x) ∈ A.ker`
- Checked inside [C26.cfCompact / active](C26.lean#L1487) · `:= A.ker.orthogonal.sub_mem hx (cfPinvProjection A (A x)).1`
- Checked inside [C26.cfCompact / eq](C26.lean#L1488) · `: x = cfPinv A (A x)`

## Exercise 3.15 · Two equally good grid points. ★

At the midpoint j+1/2 in units of the grid spacing, which integer grid indices minimize squared distance?

Checked inline · 3. A small residual can hide a large coefficient · PDF code p. 23 · EPUB c3.xhtml · [C26.cfGridTie](C26.lean#L1503)

```lean
theorem cfGridTie (i j : ℤ) :
    let d := ((j : ℝ) + 1/2 - i)^2
    1/4 ≤ d ∧ (d = 1/4 ↔ i = j ∨ i = j+1)
```

- Checked inside [C26.cfGridTie / factor](C26.lean#L1507) · `: d - 1/4 = ((i : ℝ)-j) * ((i : ℝ)-(j+1))`

## Lemma 4.1 · An energy comparison.

For a list of squared singular values bounded by M, their sum is at most the length of the list times M.

Checked inline · 4. The scale on which to compare errors · PDF code p. 24 · EPUB c4.xhtml · [C26.cfEnergyBound](C26.lean#L1547)

```lean
theorem cfEnergyBound (xs : List Nat) (M : Nat)
    (h : ∀ x ∈ xs, x ≤ M) :
    cfEnergy xs ≤ xs.length*M
```

- Checked inside [C26.cfEnergyBound / a](C26.lean#L1553) · `:= h x (by simp)`
- Checked inside [C26.cfEnergyBound / b](C26.lean#L1554) · `:= ih (by intro y hy exact h y (by simp [hy]))`

## Proposition 4.2 · Four probes in the plane.

For a row (a,b) and all four possible pairs of signs, the sum of the four squared dot products equals four times the squared row length.

Checked inline · 4. The scale on which to compare errors · PDF code p. 24 · EPUB c4.xhtml · [C26.cfPlaneProbe](C26.lean#L1570)

```lean
theorem cfPlaneProbe (a b : Int) :
    (a+b)^2+(a-b)^2+(-a+b)^2+(-a-b)^2 =
      4*(a^2+b^2)
```


## Exercise 4.3 · Ranking two errors. ★★

Compare the diagonal errors (3,0,0) and (2,2,2) in both norms. Which is preferred under mean squared probe loss? Which is preferred under the worst unit input?

Checked inline · 4. The scale on which to compare errors · PDF code p. 24 · EPUB c4.xhtml · [C26.cfPreference](C26.lean#L1584)

```lean
theorem cfPreference :
    cfEnergy [9,0,0] < cfEnergy [4,4,4] ∧
    max 9 (max 0 0) > max 4 (max 4 4)
```


## Exercise 4.4 · Stable rank near one. ★★

Consider one squared singular value 10000 and k further squared singular values equal to one. For which k is the stable rank at most 1.01? What is the largest possible exact rank in this family under that constraint?

Checked inline · 4. The scale on which to compare errors · PDF code p. 25 · EPUB c4.xhtml · [C26.cfTailCount](C26.lean#L1603)

```lean
theorem cfTailCount (k : Nat) :
    100*(10000+k) ≤ 101*10000 ↔ k+1 ≤ 101
```


## Theorem 4.5 · The rectangular energy identity.

Let B be a real matrix with finite row and column sets. For a probe isotropic in second moment, the sum of squares of the entries of Bg is integrable and its expectation is the squared Frobenius norm of B.

Checked inline · 4. The scale on which to compare errors · PDF code p. 25 · EPUB c4.xhtml · [C26.cfProbeEnergy](C26.lean#L1625)

```lean
theorem cfProbeEnergy (B : Matrix J ι ℝ) (g : Ω → ι → ℝ)
    (prod : ∀ i j, Integrable (fun ω => g ω i * g ω j) μ)
    (iso : ∀ i j, (∫ ω, g ω i * g ω j ∂μ) =
      if i = j then 1 else 0) :
    let E := fun ω => ∑ r, (∑ i, B r i * g ω i)^2
    Integrable E μ ∧ (∫ ω, E ω ∂μ) = ∑ r, ∑ i, (B r i)^2
```

- Checked inside [C26.cfProbeEnergy / expand](C26.lean#L1633) · `(ω) : E ω = ∑ r, ∑ i, ∑ j, T r i j ω`
- Checked inside [C26.cfProbeEnergy / pair](C26.lean#L1643) · `(r i j) : Integrable (T r i j) μ`
- Checked inside [C26.cfProbeEnergy / terms](C26.lean#L1645) · `(r i) : Integrable (fun ω => ∑ j, T r i j ω) μ`
- Checked inside [C26.cfProbeEnergy / rows](C26.lean#L1647) · `(r) : Integrable (fun ω => ∑ i, ∑ j, T r i j ω) μ`

## Counterexample 4.6 · A mean of one.

The one-dimensional probe which always equals one is isotropic in second moment. Its centered variance is zero.

Checked inline · 4. The scale on which to compare errors · PDF code p. 25 · EPUB c4.xhtml · [C26.cfConstantProbe](C26.lean#L1667)

```lean
theorem cfConstantProbe (μ : Measure Ω) [IsProbabilityMeasure μ] :
    let g : Ω → ℝ := fun _ => 1
    Integrable (fun ω => g ω * g ω) μ ∧
    (∫ ω, g ω * g ω ∂μ) = 1 ∧ (∫ ω, g ω ∂μ) = 1 ∧
    (∫ ω, (g ω - ∫ t, g t ∂μ)^2 ∂μ) = 0
```


## Theorem 4.7 · Every orthonormal frame gives the same entry sum.

Let b and c be orthonormal bases of the input and output of a real finite-dimensional map A. The sum of squares of the entries in these bases equals the sum of the squares of the first r singular values, where r is the rank. This includes the zero map.

Checked inline · 4. The scale on which to compare errors · PDF code p. 26 · EPUB c4.xhtml · [C26.cfFrameEnergy](C26.lean#L1695)

```lean
theorem cfFrameEnergy {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : X →ₗ[ℝ] Y) (b : OrthonormalBasis ι ℝ X)
    (c : OrthonormalBasis κ ℝ Y) :
    (∑ j, ∑ i, ⟪c i,A (b j)⟫_ℝ^2) =
      ∑ i ∈ Finset.range (Module.finrank ℝ A.range), (A.singularValues i)^2
```

- Checked inside [C26.cfFrameEnergy / h](C26.lean#L1714) · `:= Nat.le_of_not_lt (mt Finset.mem_range.mpr hi)`

## Theorem 4.8 · Worst gain without injectivity.

On a nonzero input space the largest output length over unit vectors equals the first singular value. A zero map is allowed. For a zero-dimensional input space use the bound on all inputs and the convention that the norm is zero.

Checked inline · 4. The scale on which to compare errors · PDF code p. 26 · EPUB c4.xhtml · [C26.cfTopGain](C26.lean#L1724)

```lean
theorem cfTopGain (A : X →ₗ[ℝ] Y) :
    (∀ x, ‖A x‖ ≤ A.singularValues 0 * ‖x‖) ∧
    (0 < Module.finrank ℝ X →
      IsGreatest {t : ℝ | ∃ x, ‖x‖ = 1 ∧ ‖A x‖ = t} (A.singularValues 0)) ∧
    (Module.finrank ℝ X = 0 → A.singularValues 0 = 0)
```

- Checked inside [C26.cfTopGain / bound](C26.lean#L1729) · `(x : X) : ‖A x‖ ≤ A.singularValues 0 * ‖x‖`

## Theorem 4.9 · The stable rank interval.

Assume r is positive. Divide the squared Frobenius norm by the squared largest gain. The resulting number lies between one and r.

Checked inline · 4. The scale on which to compare errors · PDF code p. 26 · EPUB c4.xhtml · [C26.cfStableRank](C26.lean#L1754)

```lean
theorem cfStableRank (A : X →ₗ[ℝ] Y)
    (hr : 0 < Module.finrank ℝ A.range) :
    let r := Module.finrank ℝ A.range
    let k := (∑ i ∈ Finset.range r, (A.singularValues i)^2) /
      (A.singularValues 0)^2
    1 ≤ k ∧ k ≤ r
```

- Checked inside [C26.cfStableRank / h](C26.lean#L1761) · `:= A.singularValues_pos_iff_lt_finrank_range.mpr hr`
- Checked inside [C26.cfStableRank / pos](C26.lean#L1762) · `:= pow_pos h 2`

## Proposition 4.10 · A dimension obstruction.

Let A map into Y and let a linear sketch S map Y into a finite-dimensional space Z. Suppose every vector in the range of A retains at least a fixed positive fraction of its squared length under S. Then the dimension of Z is at least the rank of A.

Checked inline · 4. The scale on which to compare errors · PDF code p. 26 · EPUB c4.xhtml · [C26.cfSketchRank](C26.lean#L1797)

```lean
theorem cfSketchRank [FiniteDimensional ℝ Z]
    (A : X →ₗ[ℝ] Y) (S : Y →ₗ[ℝ] Z) {a : ℝ} (pos : 0 < a)
    (low : ∀ y ∈ A.range, a * ‖y‖^2 ≤ ‖S y‖^2) :
    Module.finrank ℝ A.range ≤ Module.finrank ℝ Z
```

- Checked inside [C26.cfSketchRank / b](C26.lean#L1805) · `:= low _ (A.range.sub_mem x.property y.property)`
- Checked inside [C26.cfSketchRank / p](C26.lean#L1809) · `:= norm_pos_iff.mpr (sub_ne_zero.mpr h)`

## Counterexample 4.11 · A blind isometric test.

Let Q be a linear isometric embedding into a finite-dimensional space Y which it does not fill. There is a linear map on Y whose largest gain is one, although it vanishes on every test vector Qx.

Checked inline · 4. The scale on which to compare errors · PDF code p. 27 · EPUB c4.xhtml · [C26.cfBlindTest](C26.lean#L1819)

```lean
theorem cfBlindTest [FiniteDimensional ℝ Y] (Q : X →ₗᵢ[ℝ] Y)
    (miss : ¬Function.Surjective Q) :
    ∃ T : Y →ₗ[ℝ] Y, (∀ y, ‖T y‖ ≤ ‖y‖) ∧ (∀ x, T (Q x) = 0) ∧
      ∃ y, ‖y‖ = 1 ∧ T y = y
```

- Checked inside [C26.cfBlindTest / hole](C26.lean#L1825) · `: ∃ z, z ∉ R`
- Checked inside [C26.cfBlindTest / hw](C26.lean#L1830) · `: w ∈ R.orthogonal`
- Checked inside [C26.cfBlindTest / nz](C26.lean#L1832) · `: w ≠ 0`

## Theorem 4.12 · One threshold for three tests.

Let H be symmetric on a real finite-dimensional space and let e be nonnegative. The following conditions are equivalent. The absolute quadratic value at each x is at most e times its squared length. Each eigenvalue has absolute value at most e. The output length at each x is at most e times its length.

Checked inline · 4. The scale on which to compare errors · PDF code p. 27 · EPUB c4.xhtml · [C26.cfBandTest](C26.lean#L1869)

```lean
theorem cfBandTest (H : X →ₗ[ℝ] X) (h : H.IsSymmetric)
    {e : ℝ} (he : 0 ≤ e) :
    let quad := ∀ x, |⟪x,H x⟫_ℝ| ≤ e * ‖x‖^2
    let band := ∀ i, |h.eigenvalues rfl i| ≤ e
    let gain := ∀ x, ‖H x‖ ≤ e * ‖x‖
    (quad ↔ band) ∧ (quad ↔ gain)
```

- Checked inside [C26.cfBandTest / test](C26.lean#L1877) · `: quad → band`
- Checked inside [C26.cfBandTest / a](C26.lean#L1879) · `:= q (b i)`
- Checked inside [C26.cfBandTest / eig](C26.lean#L1880) · `: H (b i) = h.eigenvalues rfl i • b i`
- Checked inside [C26.cfBandTest / estimate](C26.lean#L1885) · `: band → gain`
- Checked inside [C26.cfBandTest / eig](C26.lean#L1892) · `: H (b i) = h.eigenvalues rfl i • b i`
- Checked inside [C26.cfBandTest / low](C26.lean#L1895) · `:= (sq_le_sq₀ (abs_nonneg _) he).mpr (bound i)`
- Checked inside [C26.cfBandTest / last](C26.lean#L1898) · `: gain → quad`

## Theorem 4.13 · Certifying every sketched vector.

Let Q be an isometry onto the subspace under study, let S be a sketch with finite-dimensional output and write B for the composition SQ. Form H by subtracting the identity from B∗B. The relative squared length error on the range of Q is at most e exactly when H has gain at most e, for any nonnegative e.

Checked inline · 4. The scale on which to compare errors · PDF code p. 28 · EPUB c4.xhtml · [C26.cfCompressedGram](C26.lean#L1914)

```lean
theorem cfCompressedGram [FiniteDimensional ℝ Z]
    (Q : X →ₗᵢ[ℝ] Y) (S : Y →ₗ[ℝ] Z) {e : ℝ} (he : 0 ≤ e) :
    let B := S ∘ₗ Q.toLinearMap
    let H := (LinearMap.adjoint B ∘ₗ B) - LinearMap.id
    H.IsSymmetric ∧ (∀ x, ⟪x,H x⟫_ℝ = ‖S (Q x)‖^2 - ‖Q x‖^2) ∧
    ((∀ y ∈ Q.toLinearMap.range, |‖S y‖^2 - ‖y‖^2| ≤ e * ‖y‖^2) ↔
      ∀ x, ‖H x‖ ≤ e * ‖x‖)
```

- Checked inside [C26.cfCompressedGram / sym](C26.lean#L1922) · `: H.IsSymmetric`
- Checked inside [C26.cfCompressedGram / eq](C26.lean#L1924) · `(x) : ⟪x,H x⟫_ℝ = ‖S (Q x)‖^2 - ‖Q x‖^2`

## Corollary 4.14 · A convenient sufficient test.

If the sum of the squared entries of H in orthonormal coordinates is at most e², with e nonnegative, the gain of H is at most e. A symmetric H then passes the quadratic test as well.

Checked inline · 4. The scale on which to compare errors · PDF code p. 28 · EPUB c4.xhtml · [C26.cfEnergySuffices](C26.lean#L1953)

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

- Checked inside [C26.cfEnergySuffices / bound](C26.lean#L1964) · `: H.singularValues 0 ≤ e`
- Checked inside [C26.cfEnergySuffices / gain](C26.lean#L1971) · `(x)`

## Exercise 4.15 · From covariance to a measurement. ★★

Suppose the coordinates of a random probe are square integrable, their means vanish and the covariance matrix is the identity. Prove the rectangular energy identity under precisely these assumptions.

Checked inline · 4. The scale on which to compare errors · PDF code p. 28 · EPUB c4.xhtml · [C26.cfCenteredProbe](C26.lean#L1986)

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

Checked inline · 5. A guarantee with the quantifiers in order · PDF code p. 29 · EPUB c5.xhtml · [C26.cfAdaptive](C26.lean#L2030)

```lean
theorem cfAdaptive (i : Nat) (h : i < 3) :
    cfKeeps 0 i + cfKeeps 1 i + cfKeeps 2 i = 2 ∧
    cfKeeps i i = 0
```

- Checked inside [C26.cfAdaptive / u](C26.lean#L2033) · `: i = 0 ∨ i = 1 ∨ i = 2`

## Exercise 5.2 · Translate a design requirement. ★★

What is the largest allowed squared distortion if the displayed condition number estimate is required to be at most two? Check a rational distortion p/q with q positive and p below q.

Checked inline · 5. A guarantee with the quantifiers in order · PDF code p. 29 · EPUB c5.xhtml · [C26.cfCondition](C26.lean#L2050)

```lean
theorem cfCondition (p q : Nat) (h : p < q) :
    q+p ≤ 4*(q-p) ↔ 5*p ≤ 3*q
```


## Lemma 5.3 · The polarization budget.

Suppose signed errors a and b of two squared norms are bounded in absolute value by p and q respectively. If p+q = 4e and a−b = 4h then h lies between −e and e.

Checked inline · 5. A guarantee with the quantifiers in order · PDF code p. 30 · EPUB c5.xhtml · [C26.cfPolar](C26.lean#L2066)

```lean
theorem cfPolar (a b p q e h : Int)
    (ha : -p ≤ a ∧ a ≤ p) (hb : -q ≤ b ∧ b ≤ q)
    (sum : p+q = 4*e) (diff : a-b = 4*h) :
    -e ≤ h ∧ h ≤ e
```


## Exercise 5.4 · A test set too small. ★★

Send both coordinate unit vectors of a plane to the scalar one. Verify that the lengths of those two vectors are preserved. Which vector detects a rank failure? Explain the role of a mixed term.

Checked inline · 5. A guarantee with the quantifiers in order · PDF code p. 30 · EPUB c5.xhtml · [C26.cfAxesOnly](C26.lean#L2081)

```lean
theorem cfAxesOnly :
    (1+0 : Int)^2 = 1 ∧ (0+1 : Int)^2 = 1 ∧
    (1+(-1) : Int)^2 = 0 ∧ (1 : Int)^2+(-1)^2 = 2
```


## Lemma 5.5 · Reserve the extra dimensions in advance.

Let X be finite dimensional. If the dimension of W is at most r and r is at most the dimension of X, some r-dimensional subspace contains W.

Checked inline · 5. A guarantee with the quantifiers in order · PDF code p. 30 · EPUB c5.xhtml · [C26.cfExtendSpace](C26.lean#L2112)

```lean
theorem cfExtendSpace [FiniteDimensional ℝ X]
    (W : Submodule ℝ X) (r : ℕ) (lo : Module.finrank ℝ W ≤ r)
    (hi : r ≤ Module.finrank ℝ X) :
    ∃ V : Submodule ℝ X, W ≤ V ∧ Module.finrank ℝ V = r
```

- Checked inside [C26.cfExtendSpace / hole](C26.lean#L2127) · `: ∃ v, v ∉ U`
- Checked inside [C26.cfExtendSpace / top](C26.lean#L2129) · `: U = ⊤`

## Theorem 5.6 · A smaller space inherits the same risk.

Suppose each fixed space of dimension r has failure probability at most δ. If r does not exceed the ambient dimension then each fixed W of dimension at most r has failure probability at most δ.

Checked inline · 5. A guarantee with the quantifiers in order · PDF code p. 31 · EPUB c5.xhtml · [C26.cfFixedSpace](C26.lean#L2145)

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

Checked inline · 5. A guarantee with the quantifiers in order · PDF code p. 31 · EPUB c5.xhtml · [C26.cfUnitPair](C26.lean#L2165)

```lean
theorem cfUnitPair {S : X →ₗ[ℝ] Y} {W : Submodule ℝ X} {ε : ℝ}
    (band : cfBandOn S W ε) {u v : X} (hu : u ∈ W) (hv : v ∈ W)
    (a : ‖u‖ = 1) (b : ‖v‖ = 1) :
    |⟪S u,S v⟫_ℝ - ⟪u,v⟫_ℝ| ≤ ε
```

- Checked inside [C26.cfUnitPair / plus](C26.lean#L2169) · `:= band _ (W.add_mem hu hv)`
- Checked inside [C26.cfUnitPair / minus](C26.lean#L2170) · `:= band _ (W.sub_mem hu hv)`

## Theorem 5.8 · Restore the scale.

Under the same band condition, the inner product error for arbitrary x and y in W is at most ε times the product of their lengths.

Checked inline · 5. A guarantee with the quantifiers in order · PDF code p. 31 · EPUB c5.xhtml · [C26.cfArbitraryPair](C26.lean#L2183)

```lean
theorem cfArbitraryPair {S : X →ₗ[ℝ] Y} {W : Submodule ℝ X} {ε : ℝ}
    (band : cfBandOn S W ε) {x y : X} (hx : x ∈ W) (hy : y ∈ W) :
    |⟪S x,S y⟫_ℝ - ⟪x,y⟫_ℝ| ≤ ε * (‖x‖ * ‖y‖)
```

- Checked inside [C26.cfArbitraryPair / hu](C26.lean#L2192) · `: u ∈ W`
- Checked inside [C26.cfArbitraryPair / hv](C26.lean#L2193) · `: v ∈ W`
- Checked inside [C26.cfArbitraryPair / h](C26.lean#L2194) · `:= cfUnitPair band hu hv (NormedSpace.norm_normalize a) (NormedSpace.norm_normalize b)`
- Checked inside [C26.cfArbitraryPair / pos](C26.lean#L2196) · `: 0 ≤ ‖x‖ * ‖y‖`
- Checked inside [C26.cfArbitraryPair / scale](C26.lean#L2197) · `: ∀ r s : ℝ, ⟪S (r • u),S (s • v)⟫_ℝ - ⟪r • u,s • v⟫_ℝ = (⟪S u,S v⟫_ℝ - ⟪u,v⟫_ℝ) * (r*s)`
- Checked inside [C26.cfArbitraryPair / eq](C26.lean#L2204) · `:= scale ‖x‖ ‖y‖`

## Exercise 5.9 · Two choices made after the draw. ★★★

Two routines see the same sketch and the same random tape. They return vectors x and y that always lie in a fixed W. If Band fails on W with probability at most δ, bound the probability that the absolute inner product error strictly exceeds ε times the product of the two lengths. May the routines communicate?

Checked inline · 5. A guarantee with the quantifiers in order · PDF code p. 31 · EPUB c5.xhtml · [C26.cfAdaptivePair](C26.lean#L2219)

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

Checked inline · 5. A guarantee with the quantifiers in order · PDF code p. 32 · EPUB c5.xhtml · [C26.cfPairRatio](C26.lean#L2248)

```lean
theorem cfPairRatio {S : X →ₗ[ℝ] Y} {W : Submodule ℝ X} {ε : ℝ}
    (pos : 0 ≤ ε) (lt : ε < 1) (band : cfBandOn S W ε)
    {u v : X} (hu : u ∈ W) (hv : v ∈ W)
    (a : ‖u‖ = 1) (b : ‖v‖ = 1) :
    0 < ‖S v‖ ∧ ‖S u‖ / ‖S v‖ ≤ Real.sqrt ((1+ε)/(1-ε))
```

- Checked inside [C26.cfPairRatio / up](C26.lean#L2253) · `:= (band u hu).2`
- Checked inside [C26.cfPairRatio / lo](C26.lean#L2254) · `:= (band v hv).1`
- Checked inside [C26.cfPairRatio / hp](C26.lean#L2257) · `:= sub_pos.mpr lt`
- Checked inside [C26.cfPairRatio / hsq](C26.lean#L2258) · `:= hp.trans_le lo`
- Checked inside [C26.cfPairRatio / plus](C26.lean#L2259) · `: 0 ≤ 1+ε`

## Corollary 5.11 · The real cutoff.

For distortion below one, the sufficient condition number estimate is at most two exactly when ε is at most three fifths.

Checked inline · 5. A guarantee with the quantifiers in order · PDF code p. 32 · EPUB c5.xhtml · [C26.cfRootCutoff](C26.lean#L2272)

```lean
theorem cfRootCutoff {ε : ℝ} (lt : ε < 1) :
    Real.sqrt ((1+ε)/(1-ε)) ≤ 2 ↔ ε ≤ 3/5
```


## Proposition 5.12 · A direction lost by every short map.

Suppose X and Y are finite dimensional and W has larger dimension than Y. For each linear S from X to Y there is a nonzero vector of W mapped to zero.

Checked inline · 5. A guarantee with the quantifiers in order · PDF code p. 32 · EPUB c5.xhtml · [C26.cfLostAfterDraw](C26.lean#L2288)

```lean
theorem cfLostAfterDraw [FiniteDimensional ℝ X]
    [FiniteDimensional ℝ Y] (W : Submodule ℝ X)
    (small : Module.finrank ℝ Y < Module.finrank ℝ W)
    (S : X →ₗ[ℝ] Y) : ∃ w ∈ W, w ≠ 0 ∧ S w = 0
```

- Checked inside [C26.cfLostAfterDraw / collision](C26.lean#L2293) · `: ∃ x y : W, T x = T y ∧ x ≠ y`
- Checked inside [C26.cfLostAfterDraw / inj](C26.lean#L2295) · `: Function.Injective T`

## Exercise 5.13 · More than one protected axis. ★★★

Let P be a fixed subset of n coordinate indices. Delete one coordinate uniformly at random. Count the choices for which all axes in P survive. For n positive find the probability of simultaneous success. Compare the result for a singleton with the rule that chooses the deleted axis after observing the deletion.

Checked inline · 5. A guarantee with the quantifiers in order · PDF code p. 33 · EPUB c5.xhtml · [C26.cfProtectedLabels](C26.lean#L2313)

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

- Checked inside [C26.cfProtectedLabels / count](C26.lean#L2323) · `(Q : Finset (Fin n)) : (Finset.univ.filter (fun j : Fin n => j ∉ Q)).card = n-Q.card`
- Checked inside [C26.cfProtectedLabels / eq](C26.lean#L2325) · `: Finset.univ.filter (fun j : Fin n => j ∉ Q) = Finset.univ \ Q`
- Checked inside [C26.cfProtectedLabels / prob](C26.lean#L2329) · `(Q : Finset (Fin n)) : ((Finset.univ.filter (fun j : Fin n => j ∉ Q)).card : ℝ) / n = 1 - (Q.card : ℝ) / n`
- Checked inside [C26.cfProtectedLabels / bound](C26.lean#L2332) · `: Q.card ≤ n`
- Checked inside [C26.cfProtectedLabels / np](C26.lean#L2333) · `: (n : ℝ) ≠ 0`

## Lemma 5.14 · Two inputs, one operator bound.

Let H be a bounded linear operator on a real inner product space, with operator norm at most ε. For any u and v, the absolute value of the inner product of u with Hv is at most ε‖u‖‖v‖.

Checked inline · 5. A guarantee with the quantifiers in order · PDF code p. 33 · EPUB c5.xhtml · [C26.cfBilinearFromNorm](C26.lean#L2354)

```lean
theorem cfBilinearFromNorm {X : Type} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (H : X →L[ℝ] X) (u v : X)
    {ε : ℝ} (bound : ‖H‖ ≤ ε) :
    |⟪u,H v⟫_ℝ| ≤ ε * ‖u‖ * ‖v‖
```


## Counterexample 5.15 · Same certificate, opposite answers.

For any ε strictly between three fifths and one, the same squared-length band on the plane admits both a map with gain ratio one and a map with gain ratio greater than two.

Checked inline · 5. A guarantee with the quantifiers in order · PDF code p. 33 · EPUB c5.xhtml · [C26.cfLooseBand](C26.lean#L2382)

```lean
theorem cfLooseBand {ε : ℝ} (large : 3/5 < ε) (small : ε < 1) :
    let a := Real.sqrt (1+ε)
    let b := Real.sqrt (1-ε)
    let band := fun p q : ℝ => ∀ x y : ℝ,
      (1-ε)*(x^2+y^2) ≤ (p*x)^2+(q*y)^2 ∧
        (p*x)^2+(q*y)^2 ≤ (1+ε)*(x^2+y^2)
    band 1 1 ∧ band a b ∧ (1:ℝ)/1 = 1 ∧ 0 < b ∧ 2 < a/b
```

- Checked inside [C26.cfLooseBand / he](C26.lean#L2390) · `: 0 < ε`
- Checked inside [C26.cfLooseBand / hb](C26.lean#L2391) · `: 0 < b`
- Checked inside [C26.cfLooseBand / ha](C26.lean#L2392) · `: 0 ≤ a`
- Checked inside [C26.cfLooseBand / ea](C26.lean#L2393) · `: a^2 = 1+ε`
- Checked inside [C26.cfLooseBand / eb](C26.lean#L2394) · `: b^2 = 1-ε`

## Theorem 6.1 · Exact solve transfer.

Suppose the original and compressed losses at two candidates satisfy their bands with distortion p/q, and the second compressed loss is at most the first. Then the second original loss times q−p is bounded by the first times q+p.

Checked inline · 6. Embed the residual family · PDF code p. 34 · EPUB c6.xhtml · [C26.cfTransfer](C26.lean#L2438)

```lean
theorem cfTransfer (p q f g u v : Nat)
    (h : cfBand p q f g) (j : cfBand p q u v)
    (better : v ≤ g) : (q-p)*u ≤ (q+p)*f :=
  Nat.le_trans j.1 (Nat.le_trans (Nat.mul_le_mul_left q better) h.2)
```


## Exercise 6.2 · Buy a ten percent residual guarantee. ★★

Find the largest embedding distortion that suffices in this comparison to bound the residual norm ratio by 11/10. Interpret the answer for a consistent system.

Checked inline · 6. Embed the residual family · PDF code p. 34 · EPUB c6.xhtml · [C26.cfTenPercent](C26.lean#L2452)

```lean
theorem cfTenPercent (p q : Nat) (h : p < q) :
    100*(q+p) ≤ 121*(q-p) ↔ 221*p ≤ 21*q
```


## Example 6.3 · Arbitrarily large original loss.

On integer inputs the sketch in this example fixes the first axis and annihilates the residual at x equal to M. For any nonnegative integer budget K, setting M equal to K+1 gives original loss greater than K.

Checked inline · 6. Embed the residual family · PDF code p. 35 · EPUB c6.xhtml · [C26.cfBadResponse](C26.lean#L2466)

```lean
theorem cfBadResponse (x : Int) (K : Nat) :
    x+(K : Int)*0 = x ∧
    ((K : Int)+1) + ((K : Int)+1)*(-1) = 0 ∧
    K < (K+1)^2+1
```


## Exercise 6.4 · Allocate an additive tolerance. ★★

Take ε equal to one fifth and τ equal to zero. The optimum original loss is fifty. Find the largest integer η allowed by the displayed upper estimate if it must imply an original loss of at most eighty without any rounding.

Checked inline · 6. Embed the residual family · PDF code p. 35 · EPUB c6.xhtml · [C26.cfTolerance](C26.lean#L2490)

```lean
theorem cfTolerance (eta : Nat) :
    6*50+5*eta ≤ 4*80 ↔ eta ≤ 4
```


## Lemma 6.5 · Every candidate is covered.

The residual b−Ax belongs to the augmented space for every x.

Checked inline · 6. Embed the residual family · PDF code p. 35 · EPUB c6.xhtml · [C26.cfResidualIn](C26.lean#L2519)

```lean
theorem cfResidualIn (A : X →ₗ[ℝ] Y) (b : Y) (x : X) :
    b - A x ∈ cfAugmented A b
```


## Theorem 6.6 · A comparison with any reference fit.

Suppose the augmented space satisfies Band. Suppose the compressed squared loss of x is at most c times that of z plus η, where c is nonnegative. Then the original squared loss of x times 1−ε is at most the original squared loss of z times c(1+ε) plus η.

Checked inline · 6. Embed the residual family · PDF code p. 35 · EPUB c6.xhtml · [C26.cfAnyReference](C26.lean#L2534)

```lean
theorem cfAnyReference (A : X →ₗ[ℝ] Y) (S : Y →ₗ[ℝ] Z)
    (b : Y) (x z : X) {ε c η : ℝ} (hc : 0 ≤ c)
    (band : cfBandOn S (cfAugmented A b) ε)
    (stop : ‖S (b - A x)‖^2 ≤ c * ‖S (b - A z)‖^2 + η) :
    (1-ε)*‖b - A x‖^2 ≤ c*((1+ε)*‖b - A z‖^2) + η
```

- Checked inside [C26.cfAnyReference / lo](C26.lean#L2539) · `:= (band _ (cfResidualIn A b x)).1`
- Checked inside [C26.cfAnyReference / hi](C26.lean#L2540) · `:= (band _ (cfResidualIn A b z)).2`
- Checked inside [C26.cfAnyReference / scale](C26.lean#L2541) · `:= mul_le_mul_of_nonneg_left hi hc`

## Corollary 6.7 · Comparing two random iterates.

Let x and z be any functions of the outcome. Suppose their compressed losses pass the preceding comparison for every outcome. The outer probability of a strict violation of the original comparison is at most the outer probability of failure on the augmented space.

Checked inline · 6. Embed the residual family · PDF code p. 36 · EPUB c6.xhtml · [C26.cfRandomReference](C26.lean#L2551)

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

Checked inline · 6. Embed the residual family · PDF code p. 36 · EPUB c6.xhtml · [C26.cfExactResponse](C26.lean#L2574)

```lean
theorem cfExactResponse (A : X →ₗ[ℝ] Y) (S : Y →ₗ[ℝ] Z)
    (b : Y) (x z : X) {ε : ℝ} (he : ε < 1)
    (band : cfBandOn S (cfAugmented A b) ε) (hz : A z = b)
    (stop : ‖S (b - A x)‖^2 ≤ ‖S (b - A z)‖^2) : A x = b
```

- Checked inside [C26.cfExactResponse / h](C26.lean#L2578) · `:= cfAnyReference A S b x z (η := 0) (show (0 : ℝ) ≤ 1 by norm_num) band (by simpa using stop)`

## Proposition 6.9 · The precise dimension of the residual span.

Let the data space be finite dimensional. If b lies in the range of A, the augmented space equals that range. Otherwise the augmented space has dimension one more than the rank of A.

Checked inline · 6. Embed the residual family · PDF code p. 36 · EPUB c6.xhtml · [C26.cfAugmentedSize](C26.lean#L2605)

```lean
theorem cfAugmentedSize [FiniteDimensional ℝ Y]
    (A : X →ₗ[ℝ] Y) (b : Y) :
    (b ∈ A.range → cfAugmented A b = A.range) ∧
    (b ∉ A.range → Module.finrank ℝ (cfAugmented A b) =
      Module.finrank ℝ A.range + 1)
```


## Lemma 6.10 · A lower band preserves the kernel.

If the squared lower bound on the range of A has a positive factor, then S composed with A has the same kernel as A.

Checked inline · 6. Embed the residual family · PDF code p. 37 · EPUB c6.xhtml · [C26.cfKernelFromLower](C26.lean#L2624)

```lean
theorem cfKernelFromLower (A : X →ₗ[ℝ] Y) (S : Y →ₗ[ℝ] Z)
    {a : ℝ} (pos : 0 < a)
    (low : ∀ y ∈ A.range, a * ‖y‖^2 ≤ ‖S y‖^2) :
    (S ∘ₗ A).ker = A.ker
```

- Checked inside [C26.cfKernelFromLower / h](C26.lean#L2632) · `:= low (A x) ⟨x,rfl⟩`

## Exercise 6.11 · The solution set survives. ★★★

Suppose Az = b and the two kernels of Lemma 6.10 agree. Show that every x solves the original equation exactly when it solves the compressed equation. Do you need to embed an extra direction for this conclusion?

Checked inline · 6. Embed the residual family · PDF code p. 37 · EPUB c6.xhtml · [C26.cfSameSolutions](C26.lean#L2648)

```lean
theorem cfSameSolutions (A : X →ₗ[ℝ] Y) (S : Y →ₗ[ℝ] Z)
    {b : Y} {z : X} (fit : A z = b)
    (same : (S ∘ₗ A).ker = A.ker) (x : X) :
    S (A x) = S b ↔ A x = b
```

- Checked inside [C26.cfSameSolutions / membership](C26.lean#L2652) · `: x-z ∈ (S ∘ₗ A).ker ↔ x-z ∈ A.ker`

## Proposition 6.12 · A checkable stopping rule.

Suppose a compressed objective G has a certified lower bound b for every coefficient vector. If G at a candidate z is at most cb+η, with c nonnegative, then the candidate satisfies the comparison G(z) ≤ cG(x)+η against every reference x.

Checked inline · 6. Embed the residual family · PDF code p. 37 · EPUB c6.xhtml · [C26.cfStopFromLower](C26.lean#L2670)

```lean
theorem cfStopFromLower {X : Type} (G : X → ℝ) (z : X)
    {b c η : ℝ} (hc : 0 ≤ c) (lower : ∀ x, b ≤ G x)
    (stop : G z ≤ c*b+η) : ∀ x, G z ≤ c*G x+η
```


## Exercise 6.13 · Two identical iterates. ★

Fit a single coefficient x using the column (1,0) and response (0,h). Give two successive iterates with zero step and an arbitrarily large gap in squared loss. Can step length alone certify a fixed additive tolerance for all iterative methods?

Checked inline · 6. Embed the residual family · PDF code p. 37 · EPUB c6.xhtml · [C26.cfStalledFit](C26.lean#L2685)

```lean
theorem cfStalledFit (h D : ℝ) (hd : 0 ≤ D) :
    let G := fun x : ℝ => x^2+h^2
    let x := D+1
    (∀ y, G 0 ≤ G y) ∧ |x-x| = 0 ∧ D < G x-G 0
```


## Example 6.14 · A small additive error with a large relative cost.

Fix any positive allowance η and desired excess factor K > 0. For the same design one can choose a response with strictly positive optimal loss and a candidate using exactly η of the allowance whose loss exceeds (1+K) times the optimum.

Checked inline · 6. Embed the residual family · PDF code p. 38 · EPUB c6.xhtml · [C26.cfAdditiveRatio](C26.lean#L2704)

```lean
theorem cfAdditiveRatio (η K : ℝ) (he : 0 < η) (hk : 0 < K) :
    let h := Real.sqrt (η/(K+1))
    let x := Real.sqrt η
    let G := fun y : ℝ => y^2+h^2
    0 < G 0 ∧ (∀ y, G 0 ≤ G y) ∧ G x = G 0+η ∧
      G x / G 0 = K+2 ∧ (1+K)*G 0 < G x
```

- Checked inside [C26.cfAdditiveRatio / hh](C26.lean#L2711) · `: h^2 = η/(K+1)`
- Checked inside [C26.cfAdditiveRatio / hx](C26.lean#L2712) · `: x^2 = η`
- Checked inside [C26.cfAdditiveRatio / zero](C26.lean#L2713) · `: G 0 = η/(K+1)`
- Checked inside [C26.cfAdditiveRatio / z](C26.lean#L2714) · `: 0 < G 0`
- Checked inside [C26.cfAdditiveRatio / ratio](C26.lean#L2715) · `: G x = (K+2)*G 0`
- Checked inside [C26.cfAdditiveRatio / p](C26.lean#L2719) · `: 0 < K+1`

## Lemma 6.15 · Converting a tolerance in both directions.

Suppose the achieved and reference residual norms u and v are nonnegative, and the requested factor c is nonnegative. Then u is at most c times v exactly when the squared loss is at most c squared times the reference loss.

Checked inline · 6. Embed the residual family · PDF code p. 38 · EPUB c6.xhtml · [C26.cfLossUnits](C26.lean#L2748)

```lean
theorem cfLossUnits (u v c : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : 0 ≤ c) :
    (u ≤ c*v ↔ u^2 ≤ c^2 * v^2) ∧ (v = 0 → (u ≤ c*v ↔ u = 0))
```


## Exercise 6.16 · ★★ · A ten percent residual budget.

An earlier comparison bounds the achieved squared loss times 1 − e by the reference squared loss times 1 + e, where e lies between zero and one, excluding one. Find the largest e that guarantees a residual factor of 11/10 by this comparison alone. Show sharpness even if the reference norm is fixed at one.

Checked inline · 6. Embed the residual family · PDF code p. 38 · EPUB c6.xhtml · [C26.cfResidualBudget](C26.lean#L2767)

```lean
theorem cfResidualBudget (e : ℝ) (he : 0 ≤ e) (cap : e < 1) :
    (∀ u v : ℝ, 0 ≤ u → 0 ≤ v → (1-e)*u^2 ≤ (1+e)*v^2 →
      u ≤ 11/10*v) ↔ e ≤ 21/221
```

- Checked inside [C26.cfResidualBudget / pos](C26.lean#L2770) · `: 0 < 1-e`
- Checked inside [C26.cfResidualBudget / hx](C26.lean#L2774) · `: 0 ≤ x`
- Checked inside [C26.cfResidualBudget / pay](C26.lean#L2775) · `: (1-e)*x = 1+e`
- Checked inside [C26.cfResidualBudget / h](C26.lean#L2776) · `:= test (Real.sqrt x) 1 (Real.sqrt_nonneg _) zero_le_one (by rw [Real.sq_sqrt hx,pay,one_pow,mul_one])`
- Checked inside [C26.cfResidualBudget / sq](C26.lean#L2778) · `:= pow_le_pow_left₀ (Real.sqrt_nonneg x) h 2`
- Checked inside [C26.cfResidualBudget / bound](C26.lean#L2780) · `:= mul_le_mul_of_nonneg_left sq pos.le`
- Checked inside [C26.cfResidualBudget / c](C26.lean#L2786) · `: 1+e ≤ (1-e)*(11/10)^2`

## Theorem 7.1 · A second-order budget.

Write U for prediction error squared and E for optimal loss. Given q²U ≤ p²(U+E) with p ≤ q, the total loss U+E times q²−p² is at most q²E.

Checked inline · 7. The angle that improves the loss bound · PDF code p. 39 · EPUB c7.xhtml · [C26.cfAngle](C26.lean#L2814)

```lean
theorem cfAngle (p q U E : Nat) (le : p ≤ q)
    (h : q^2*U ≤ p^2*(U+E)) :
    (q^2-p^2)*(U+E) ≤ q^2*E
```

- Checked inside [C26.cfAngle / t](C26.lean#L2817) · `:= Nat.pow_le_pow_left le 2`
- Checked inside [C26.cfAngle / s](C26.lean#L2818) · `:= Nat.mul_le_mul_right (U+E) t`

## Exercise 7.2 · Compare sketch sizes. ★★★

For a squared loss factor of 101/100, find the largest distortion allowed by the sharper result and by the comparison in Chapter 6. Compare dimensions for a sketch whose row bound is proportional to the inverse squared distortion.

Checked inline · 7. The angle that improves the loss bound · PDF code p. 39 · EPUB c7.xhtml · [C26.cfPrecision](C26.lean#L2832)

```lean
theorem cfPrecision (p q : Nat) (le : p < q) :
    (100*q^2 ≤ 101*(q^2-p^2) ↔ 101*p^2 ≤ q^2) ∧
    (100*(q+p) ≤ 101*(q-p) ↔ 201*p ≤ q) ∧
    201^2 = 400*101+1
```

- Checked inside [C26.cfPrecision / a](C26.lean#L2836) · `:= Nat.pow_le_pow_left (Nat.le_of_lt le) 2`

## Proposition 7.3 · An extremal metric.

The symmetric matrix with rows (−9,12) and (12,9) multiplies every squared length by 225.

Checked inline · 7. The angle that improves the loss bound · PDF code p. 40 · EPUB c7.xhtml · [C26.cfMetric](C26.lean#L2851)

```lean
theorem cfMetric (x y : Int) :
    (-9*x+12*y)^2 + (12*x+9*y)^2 = 225*(x^2+y^2)
```


## Exercise 7.4 · Construct a family of equality cases. ★★★★

Replace 3,4,5 by positive lengths a,b,c satisfying a²+b² = c². Guess a symmetric matrix which, divided by c², has eigenvalues 1 plus or minus a/c and produces coefficient a/b.

Checked inline · 7. The angle that improves the loss bound · PDF code p. 40 · EPUB c7.xhtml · [C26.cfTriple](C26.lean#L2864)

```lean
theorem cfTriple (a b c x y : Int) (h : a^2+b^2 = c^2) :
    (-a^2*x+a*b*y)^2+(a*b*x+a^2*y)^2 =
    a^2*c^2*(x^2+y^2)
```


## Lemma 7.5 · The missing angle controls the fitted error.

Let u and e lie in a space satisfying Band. Assume u is perpendicular to e and Su is perpendicular to S(u−e). Then the length of u is at most ε times the length of u−e, provided ε is nonnegative.

Checked inline · 7. The angle that improves the loss bound · PDF code p. 40 · EPUB c7.xhtml · [C26.cfAngleFromBand](C26.lean#L2888)

```lean
theorem cfAngleFromBand {W : Submodule ℝ Y} {S : Y →ₗ[ℝ] Z}
    {ε : ℝ} (pos : 0 ≤ ε) (band : cfBandOn S W ε)
    {u e : Y} (hu : u ∈ W) (he : e ∈ W)
    (old : ⟪u,e⟫_ℝ = 0) (new : ⟪S u,S (u-e)⟫_ℝ = 0) :
    ‖u‖ ≤ ε*‖u-e‖
```

- Checked inside [C26.cfAngleFromBand / change](C26.lean#L2896) · `:= cfArbitraryPair band hu (W.sub_mem hu he)`

## Theorem 7.6 · A sharp transfer without inverses.

Under the same hypotheses the squared length of u−e multiplied by 1−ε² is at most the squared length of e.

Checked inline · 7. The angle that improves the loss bound · PDF code p. 40 · EPUB c7.xhtml · [C26.cfLossFromBand](C26.lean#L2909)

```lean
theorem cfLossFromBand {W : Submodule ℝ Y} {S : Y →ₗ[ℝ] Z}
    {ε : ℝ} (pos : 0 ≤ ε) (band : cfBandOn S W ε)
    {u e : Y} (hu : u ∈ W) (he : e ∈ W)
    (old : ⟪u,e⟫_ℝ = 0) (new : ⟪S u,S (u-e)⟫_ℝ = 0) :
    (1-ε^2)*‖u-e‖^2 ≤ ‖e‖^2
```

- Checked inside [C26.cfLossFromBand / h](C26.lean#L2914) · `:= cfAngleFromBand pos band hu he old new`
- Checked inside [C26.cfLossFromBand / bound](C26.lean#L2915) · `:= pow_le_pow_left₀ (norm_nonneg _) h 2`
- Checked inside [C26.cfLossFromBand / pyth](C26.lean#L2917) · `:= norm_sub_sq_real u e`

## Lemma 7.7 · Test a minimizing residual in any fitted direction.

In finite dimensions let x minimize the squared length of b−Ax. For every coefficient change h, the vector Ah is perpendicular to b−Ax.

Checked inline · 7. The angle that improves the loss bound · PDF code p. 41 · EPUB c7.xhtml · [C26.cfPerpOfMinimum](C26.lean#L2943)

```lean
theorem cfPerpOfMinimum (A : X →ₗ[ℝ] Y) (b : Y) (x : X)
    (best : ∀ z, ‖b-A x‖^2 ≤ ‖b-A z‖^2) (h : X) :
    ⟪A h,b-A x⟫_ℝ = 0
```

- Checked inside [C26.cfPerpOfMinimum / fit](C26.lean#L2946) · `:= ((cfOptimalProjection A b).2 x).1.mp best`

## Theorem 7.8 · A loss bound for the actual minimizers.

Fix a design A, response b and sketch S in finite dimensions. Let x minimize original squared loss and let z minimize compressed squared loss. If the augmented space satisfies Band with ε nonnegative, the original loss at z times 1−ε² is at most the original loss at x.

Checked inline · 7. The angle that improves the loss bound · PDF code p. 41 · EPUB c7.xhtml · [C26.cfSharpMinima](C26.lean#L2958)

```lean
theorem cfSharpMinima (A : X →ₗ[ℝ] Y) (S : Y →ₗ[ℝ] Z)
    (b : Y) (x z : X) {ε : ℝ} (pos : 0 ≤ ε)
    (band : cfBandOn S (cfAugmented A b) ε)
    (best : ∀ t, ‖b-A x‖^2 ≤ ‖b-A t‖^2)
    (small : ∀ t, ‖S b-S (A z)‖^2 ≤ ‖S b-S (A t)‖^2) :
    (1-ε^2)*‖b-A z‖^2 ≤ ‖b-A x‖^2
```

- Checked inside [C26.cfSharpMinima / hu](C26.lean#L2966) · `: u ∈ cfAugmented A b`
- Checked inside [C26.cfSharpMinima / he](C26.lean#L2968) · `: e ∈ cfAugmented A b`
- Checked inside [C26.cfSharpMinima / old](C26.lean#L2969) · `: ⟪u,e⟫_ℝ = 0`
- Checked inside [C26.cfSharpMinima / cut](C26.lean#L2970) · `: ⟪S u,S b-S (A z)⟫_ℝ = 0`
- Checked inside [C26.cfSharpMinima / diff](C26.lean#L2972) · `: u-e = -(b-A z)`
- Checked inside [C26.cfSharpMinima / new](C26.lean#L2975) · `: ⟪S u,S (u-e)⟫_ℝ = 0`
- Checked inside [C26.cfSharpMinima / h](C26.lean#L2977) · `:= cfLossFromBand pos band hu he old new`

## Corollary 7.9 · One probability budget for every optimum.

Choose a fixed A and b. Let the random map satisfy the dimension r guarantee of Theorem 5.6 at risk δ. Suppose r lies between the dimension of the augmented space and that of the data space, and 0 ≤ ε < 1. With outer failure probability at most δ, every compressed minimizer has original loss at most 1/(1−ε²) times the loss of any original minimizer.

Checked inline · 7. The angle that improves the loss bound · PDF code p. 41 · EPUB c7.xhtml · [C26.cfUniformMinima](C26.lean#L2988)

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

- Checked inside [C26.cfUniformMinima / p](C26.lean#L3003) · `: 0 < 1-ε^2`
- Checked inside [C26.cfUniformMinima / h](C26.lean#L3004) · `:= (div_lt_iff₀ p).mp bad`

## Proposition 7.10 · Linear and quadratic excess.

Assume 0 ≤ ε ≤ 1/2. Subtract one from each of the two loss factors. For the comparison in Chapter 6 the result lies between 2ε and 4ε. For the angle argument it lies between ε² and 4ε²/3.

Checked inline · 7. The angle that improves the loss bound · PDF code p. 42 · EPUB c7.xhtml · [C26.cfTwoExcesses](C26.lean#L3021)

```lean
theorem cfTwoExcesses (ε : ℝ) (he : 0 ≤ ε) (cap : ε ≤ 1/2) :
    let a := (1+ε)/(1-ε)-1
    let b := 1/(1-ε^2)-1
    (2*ε ≤ a ∧ a ≤ 4*ε) ∧ (ε^2 ≤ b ∧ b ≤ 4*ε^2/3)
```

- Checked inside [C26.cfTwoExcesses / p](C26.lean#L3026) · `: 0 < 1-ε`
- Checked inside [C26.cfTwoExcesses / u](C26.lean#L3027) · `: ε^2 ≤ 1/4`
- Checked inside [C26.cfTwoExcesses / q](C26.lean#L3028) · `: 0 < 1-ε^2`
- Checked inside [C26.cfTwoExcesses / first](C26.lean#L3029) · `: a = 2*ε/(1-ε)`
- Checked inside [C26.cfTwoExcesses / second](C26.lean#L3033) · `: b = ε^2/(1-ε^2)`
- Checked inside [C26.cfTwoExcesses / z](C26.lean#L3038) · `:= sq_nonneg ε`
- Checked inside [C26.cfTwoExcesses / r](C26.lean#L3039) · `:= mul_le_mul_of_nonneg_left u z`

## Exercise 7.11 · Build the extremal sketch by hand. ★★★

For the matrix G of this chapter with rows (16,12)/25 and (12,34)/25, check its action on the orthogonal directions (2,−1) and (1,2). Construct a real symmetric square root and check it on an arbitrary input.

Checked inline · 7. The angle that improves the loss bound · PDF code p. 42 · EPUB c7.xhtml · [C26.cfExtremalRoot](C26.lean#L3053)

```lean
theorem cfExtremalRoot (x y : ℝ) :
    let G := fun a b : ℝ => ((16*a+12*b)/25,(12*a+34*b)/25)
    let t := Real.sqrt 10 / 25
    let S := fun a b : ℝ => (t*(6*a+2*b),t*(2*a+9*b))
    G 2 (-1) = (2/5*2,2/5*(-1)) ∧ G 1 2 = (8/5*1,8/5*2) ∧
    S (S x y).1 (S x y).2 = G x y
```

- Checked inside [C26.cfExtremalRoot / h](C26.lean#L3061) · `: t^2 = 10/625`

## Lemma 8.1 · Four places and two labels.

For a two-coordinate vector the sum of fourth powers over all sign choices is four times the sum of the two fourth powers and six mixed products.

Checked inline · 8. A sketch made of fair signs · PDF code p. 43 · EPUB c8.xhtml · [C26.cfFourth](C26.lean#L3099)

```lean
theorem cfFourth (x y : Int) :
    2*(x+y)^4+2*(x-y)^4 = 4*(x^4+y^4+6*x^2*y^2)
```


## Exercise 8.2 · Check the variance failure. ★★

Compute the second moment and the variance of the squared row output in the dependent experiment. Does the independent upper bound still hold?

Checked inline · 8. A sketch made of fair signs · PDF code p. 43 · EPUB c8.xhtml · [C26.cfDependent](C26.lean#L3115)

```lean
theorem cfDependent :
    2*4^2 = 8*4 ∧ 2*4^4 = 8*64 ∧
    64-4^2 = 48 ∧ 2*4^2 < 48
```


## Proposition 8.3 · Averaging a variance bound.

Suppose the variance V of the sum is at most m times a common bound B, and the variance W of the average satisfies m²W = V. For positive m the inequality mW ≤ B follows.

Checked inline · 8. A sketch made of fair signs · PDF code p. 43 · EPUB c8.xhtml · [C26.cfAverage](C26.lean#L3130)

```lean
theorem cfAverage (m V W B : Nat) (h : 0 < m)
    (s : V ≤ m*B) (g : m^2*W = V) : m*W ≤ B
```


## Exercise 8.4 · Reuse one row. ★★★

Let x have two unit entries. Use one sign row and copy it m times before scaling. For which m does the estimated squared norm lie within one half of its true value with positive probability?

Checked inline · 8. A sketch made of fair signs · PDF code p. 44 · EPUB c8.xhtml · [C26.cfRepeat](C26.lean#L3145)

```lean
theorem cfRepeat (m : Nat) (h : 0 < m) :
    ¬ (m ≤ 0 ∧ 0 ≤ 3*m) ∧ ¬ (m ≤ 4*m ∧ 4*m ≤ 3*m)
```


## Lemma 8.5 · One fair coordinate.

A real sign with probabilities one half at one and minus one is integrable. Its mean is zero, its square is integrable and its second moment is one.

Checked inline · 8. A sketch made of fair signs · PDF code p. 44 · EPUB c8.xhtml · [C26.cfFairCoordinate](C26.lean#L3168)

```lean
theorem cfFairCoordinate (S : Ω → ℝ)
    (law : HasLaw S (bernoulliMeasure 1 (-1) cfFairHalf) μ) :
    Integrable S μ ∧ (∫ ω, S ω ∂μ) = 0 ∧
    Integrable (fun ω => S ω * S ω) μ ∧
    (∫ ω, S ω * S ω ∂μ) = 1
```

- Checked inside [C26.cfFairCoordinate / hf](C26.lean#L3174) · `:= integrable_bernoulliMeasure (1 : ℝ) (-1) cfFairHalf f`

## Theorem 8.6 · A row made from pairs.

Let the signs of one row be fair and pairwise independent. For a fixed finite vector a, the squared signed sum is integrable and its expectation equals the sum of the squares of the coordinates of a.

Checked inline · 8. A sketch made of fair signs · PDF code p. 44 · EPUB c8.xhtml · [C26.cfTwoWiseEnergy](C26.lean#L3190)

```lean
theorem cfTwoWiseEnergy (S : ι → Ω → ℝ)
    (law : ∀ i, HasLaw (S i) (bernoulliMeasure 1 (-1) cfFairHalf) μ)
    (pairs : Pairwise fun i j => IndepFun (S i) (S j) μ) (a : ι → ℝ) :
    Integrable (fun ω => (∑ i, a i * S i ω)^2) μ ∧
    (∫ ω, (∑ i, a i * S i ω)^2 ∂μ) = ∑ i, (a i)^2
```

- Checked inside [C26.cfTwoWiseEnergy / one](C26.lean#L3195) · `:= fun i => cfFairCoordinate (S i) (law i)`
- Checked inside [C26.cfTwoWiseEnergy / terms](C26.lean#L3196) · `(i j : ι) : Integrable (fun ω => S i ω * S j ω) μ`
- Checked inside [C26.cfTwoWiseEnergy / cov](C26.lean#L3201) · `(i j : ι) : (∫ ω, S i ω * S j ω ∂μ) = if i = j then 1 else 0`

## Exercise 8.7 · Can a biased generator spoil one axis? ★

Fix one label k. Suppose every coordinate of a outside k is zero. Determine the squared signed sum for any assignment of signs. Allow the assignment to be selected after seeing a.

Checked inline · 8. A sketch made of fair signs · PDF code p. 44 · EPUB c8.xhtml · [C26.cfAxisExact](C26.lean#L3224)

```lean
omit [DecidableEq ι] in
theorem cfAxisExact (k : ι) (a s : ι → ℝ)
    (axis : ∀ i, i ≠ k → a i = 0) (sign : ∀ i, s i = 1 ∨ s i = -1) :
    (∑ i, a i * s i)^2 = ∑ i, (a i)^2
```

- Checked inside [C26.cfAxisExact / lin](C26.lean#L3227) · `: (∑ i, a i * s i) = a k * s k`
- Checked inside [C26.cfAxisExact / quad](C26.lean#L3231) · `: (∑ i, (a i)^2) = (a k)^2`

## Lemma 9.1 · Count a costly event.

For nonnegative integer certificates in a list, the count at or above a threshold times that threshold is bounded by the total.

Checked inline · 9. Buying confidence with repetitions · PDF code p. 45 · EPUB c9.xhtml · [C26.cfMarkov](C26.lean#L3266)

```lean
theorem cfMarkov (xs : List Nat) (q : Nat) :
    cfBad q xs*q ≤ xs.sum
```


## Exercise 9.2 · An explicit budget. ★★★

Use ε equal to one quarter and require failure at most one in 1024. Compare the direct second moment row count with the median construction using the displayed bound. Take the smallest odd k certified by that bound.

Checked inline · 9. Buying confidence with repetitions · PDF code p. 45 · EPUB c9.xhtml · [C26.cfRepeatBudget](C26.lean#L3290)

```lean
theorem cfRepeatBudget :
    2*16*1024 = 32768 ∧ 17*256 = 4352 ∧
    2^17*1024 = 8^9 ∧ 2^15*1024 > 8^8
```


## Proposition 9.3 · Median robustness.

In a sorted list of 2h+1 values, if the median is below the target interval then at least h+1 values lie below the lower endpoint. If the median is above the interval, at least h+1 lie above the upper endpoint. In either case at most h values can be good.

Checked inline · 9. Buying confidence with repetitions · PDF code p. 45 · EPUB c9.xhtml · [C26.cfMedian](C26.lean#L3302)

```lean
theorem cfMedian (h below above good : Nat)
    (count : below+above+good = 2*h+1)
    (bad : h+1 ≤ below ∨ h+1 ≤ above) : good ≤ h
```


## Exercise 9.4 · A failure of quadratic structure. ★★★

On a plane take the median of three readings x², y² and (x+y)². Show that this function cannot be ‖S(x,y)‖² for any fixed real linear S.

Checked inline · 9. Buying confidence with repetitions · PDF code p. 46 · EPUB c9.xhtml · [C26.cfNotLinear](C26.lean#L3321)

```lean
theorem cfNotLinear :
    cfReading 1 1 + cfReading 1 (-1) ≠
      2*(cfReading 1 0 + cfReading 0 1)
```


## Proposition 9.5 · What a ceiling costs.

Let a nonempty finite set of outcomes have nonnegative costs x. Write C for the sum of the rounded certificates. For any positive threshold q, the number of outcomes with cost at least q, multiplied by Lq, is at most C. Further, C is strictly below L times the true total plus the number of outcomes.

Checked inline · 9. Buying confidence with repetitions · PDF code p. 46 · EPUB c9.xhtml · [C26.cfCeilingCost](C26.lean#L3339)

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

- Checked inside [C26.cfCeilingCost / lower](C26.lean#L3348) · `: (A.card : ℝ)*(L*q) ≤ C`

## Exercise 9.6 · A threshold between machine values. ★★

Use scale one and consider one outcome with cost 7/5. Mark it at threshold 4/3. Compare rounding to nearest and rounding upward. Could nearest rounding miss an exceedance at an integer threshold?

Checked inline · 9. Buying confidence with repetitions · PDF code p. 46 · EPUB c9.xhtml · [C26.cfNearestThreshold](C26.lean#L3376)

```lean
theorem cfNearestThreshold (y : ℝ) (n : ℕ) (h : (n : ℝ) ≤ y) :
    4/3 < (7/5 : ℝ) ∧ ⌊(7/5 : ℝ)+1/2⌋₊ = 1 ∧
    ⌈(7/5 : ℝ)⌉₊ = 2 ∧ n ≤ ⌊y+1/2⌋₊
```


## Corollary 9.7 · The exact repetition threshold.

Write the number of batches as 2r+1 and let δ be positive. The certificate 1/(4·2ʳ) is at most δ precisely when r is at least log(1/(4δ))/log 2. Thus for δ at least one quarter the choice r equal to zero already suffices for this certificate.

Checked inline · 9. Buying confidence with repetitions · PDF code p. 46 · EPUB c9.xhtml · [C26.cfRepeatCutoff](C26.lean#L3390)

```lean
theorem cfRepeatCutoff (r : ℕ) (δ : ℝ) (hd : 0 < δ) :
    (1 / (4 * (2 : ℝ)^r) ≤ δ ↔ Real.log (1/(4*δ)) / Real.log 2 ≤ r) ∧
    (1 / (4 * (2 : ℝ)^0) ≤ δ ↔ 1/4 ≤ δ)
```

- Checked inside [C26.cfRepeatCutoff / h2](C26.lean#L3394) · `: 0 < Real.log 2`

## Lemma 10.1 · Two tilted precisions.

With ε = p/q, the upper tilt satisfies (1−2λ)(q+p) = q and the lower tilt satisfies (1−2λ)(q−p) = q. Both tilted precisions are positive.

Checked inline · 10. A Gaussian calculation with constants · PDF code p. 47 · EPUB c10.xhtml · [C26.cfTilts](C26.lean#L3420)

```lean
theorem cfTilts (p q : Int) (h : 0 < p) (k : p < q) :
    (q+p)-p = q ∧ (q-p)-(-p) = q ∧
    0 < q+p ∧ 0 < q-p ∧ 0 < q
```


## Proposition 10.2 · A common integrand estimate.

For 0 ≤ t < 1 both integrands dominate t/2. In integer coordinates t = a/b this follows from a(b+a) ≤ 2ab and a(b−a) ≤ 2ab.

Checked inline · 10. A Gaussian calculation with constants · PDF code p. 47 · EPUB c10.xhtml · [C26.cfIntegrands](C26.lean#L3439)

```lean
theorem cfIntegrands (a b : Int) (ha : 0 ≤ a) (h : a < b) :
    a*(b+a) ≤ a*(2*b) ∧ a*(b-a) ≤ a*(2*b)
```


## Exercise 10.3 · A confidence in bits. ★★

Use the common exponent to guarantee failure at most 2 raised to −20 for one vector, with ε = 1/4. Give a sufficient integer row count using log 2 less than 7/10.

Checked inline · 10. A Gaussian calculation with constants · PDF code p. 47 · EPUB c10.xhtml · [C26.cfGaussianBudget](C26.lean#L3453)

```lean
theorem cfGaussianBudget :
    6000+4200+1470+343 > 2*6000 ∧
    10*1881 < 128*21*7 ∧ 128*21*7 ≤ 10*1882
```


## Exercise 10.4 · Spend a factor of four. ★

If ε is halved, find a row multiplier that keeps the exponent unchanged. Does the same multiplier work for the direct variance bound of Chapter 9?

Checked inline · 10. A Gaussian calculation with constants · PDF code p. 48 · EPUB c10.xhtml · [C26.cfScaling](C26.lean#L3476)

```lean
theorem cfScaling (m p q : Nat) :
    (4*m)*p^2*q^2 = m*(2*p)^2*q^2
```


## Proposition 10.5 · Tilt one normal square.

For every real t < 1/2, exp(tZ²) is integrable and its expectation is 1/√(1−2t).

Checked inline · 10. A Gaussian calculation with constants · PDF code p. 48 · EPUB c10.xhtml · [C26.cfSquareGaussian](C26.lean#L3490)

```lean
theorem cfSquareGaussian (t : ℝ) (ht : t < 1/2) :
    Integrable (fun x : ℝ => Real.exp (t*x^2)) (gaussianReal 0 1) ∧
    mgf (fun x : ℝ => x^2) (gaussianReal 0 1) t =
      (Real.sqrt (1-2*t))⁻¹
```

- Checked inside [C26.cfSquareGaussian / hb](C26.lean#L3494) · `: 0 < (1/2:ℝ)-t`
- Checked inside [C26.cfSquareGaussian / hv](C26.lean#L3495) · `: (1 : NNReal) ≠ 0`
- Checked inside [C26.cfSquareGaussian / shape](C26.lean#L3496) · `(x : ℝ) : gaussianPDFReal 0 1 x * Real.exp (t*x^2) = (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-((1/2:ℝ)-t)*x^2)`

## Proposition 10.6 · Multiply the tilted moments.

Let Z₁,…,Zₘ be independent measurable standard normal random variables on a common probability space, and let Y be the sum of their squares. For t < 1/2, exp(tY) is integrable and its expectation is (1/√(1−2t)) raised to the m-th power. An empty sum has Y=0 and gives expectation one.

Checked inline · 10. A Gaussian calculation with constants · PDF code p. 48 · EPUB c10.xhtml · [C26.cfIndependentSquares](C26.lean#L3528)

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

- Checked inside [C26.cfIndependentSquares / hX](C26.lean#L3538) · `: iIndepFun X μ`
- Checked inside [C26.cfIndependentSquares / hmeas](C26.lean#L3540) · `(i : Fin m) : Measurable (X i)`
- Checked inside [C26.cfIndependentSquares / hrow](C26.lean#L3542) · `:= cfSquareGaussian t ht`
- Checked inside [C26.cfIndependentSquares / h](C26.lean#L3549) · `(i : Fin m) : mgf (X i) μ t = (Real.sqrt (1-2*t))⁻¹`

## Lemma 10.7 · Lower bounds for the two rates.

If 0 ≤ ε < 1, then ε−log(1+ε) ≥ ε²/4 and −ε−log(1−ε) ≥ ε²/2.

Checked inline · 10. A Gaussian calculation with constants · PDF code p. 49 · EPUB c10.xhtml · [C26.cfGaussianRates](C26.lean#L3566)

```lean
theorem cfGaussianRates (e : ℝ) (he : 0 ≤ e) (hlt : e < 1) :
    e^2/4 ≤ e-Real.log (1+e) ∧
    e^2/2 ≤ -e-Real.log (1-e)
```

- Checked inside [C26.cfGaussianRates / up](C26.lean#L3569) · `(x : ℝ) (hx : x ∈ Set.uIcc 0 e) : 0 < 1+x`
- Checked inside [C26.cfGaussianRates / down](C26.lean#L3572) · `(x : ℝ) (hx : x ∈ Set.uIcc 0 e) : 0 < 1-x`
- Checked inside [C26.cfGaussianRates / iup](C26.lean#L3575) · `: IntervalIntegrable (fun x => x/(1+x)) volume 0 e`
- Checked inside [C26.cfGaussianRates / idown](C26.lean#L3579) · `: IntervalIntegrable (fun x => x/(1-x)) volume 0 e`
- Checked inside [C26.cfGaussianRates / eu](C26.lean#L3584) · `: (∫ x in 0..e, x/(1+x)) = e-Real.log (1+e)`
- Checked inside [C26.cfGaussianRates / h](C26.lean#L3585) · `:= intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => x-Real.log (1+x)) (f' := fun x => x/(1+x)) (fun x hx => by have d := ((hasDerivAt_id x).const_add 1).log (up x hx).ne' convert (hasDerivAt_id x).sub d using 1 · rfl · simp only [id_eq] field_simp [(up x hx).ne'] ring) iup`
- Checked inside [C26.cfGaussianRates / d](C26.lean#L3588) · `:= ((hasDerivAt_id x).const_add 1).log (up x hx).ne'`
- Checked inside [C26.cfGaussianRates / ed](C26.lean#L3595) · `: (∫ x in 0..e, x/(1-x)) = -e-Real.log (1-e)`
- Checked inside [C26.cfGaussianRates / h](C26.lean#L3596) · `:= intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -x-Real.log (1-x)) (f' := fun x => x/(1-x)) (fun x hx => by have d := ((hasDerivAt_id x).const_sub 1).log (down x hx).ne' convert (hasDerivAt_id x).neg.sub d using 1 · rfl · simp only [id_eq] field_simp [(down x hx).ne'] ring) idown`
- Checked inside [C26.cfGaussianRates / d](C26.lean#L3599) · `:= ((hasDerivAt_id x).const_sub 1).log (down x hx).ne'`
- Checked inside [C26.cfGaussianRates / small](C26.lean#L3608) · `:= intervalIntegral.integral_mono_on he ((continuous_id.div_const 2).intervalIntegrable 0 e) iup (fun x hx => by have hx' : x < 1 := hx.2.trans_lt hlt have hp : 0 < 1+x := by linarith [hx.1] apply (le_div_iff₀ hp).2 simp only [id_eq] nlinarith [mul_nonneg hx.1 (show 0 ≤ 1-x by linarith)])`
- Checked inside [C26.cfGaussianRates / hp](C26.lean#L3612) · `: 0 < 1+x`
- Checked inside [C26.cfGaussianRates / small](C26.lean#L3620) · `:= intervalIntegral.integral_mono_on he (continuous_id.intervalIntegrable 0 e) idown (fun x hx => by have hp : 0 < 1-x := by linarith [hx.2] apply (le_div_iff₀ hp).2 simp only [id_eq] nlinarith [sq_nonneg x])`
- Checked inside [C26.cfGaussianRates / hp](C26.lean#L3623) · `: 0 < 1-x`

## Theorem 10.8 · Two tails for normalized Gaussian energy.

With the independent normals and Y from Proposition 10.6, assume m>0 and 0<ε<1. The probability of |Y/m−1| ≥ ε is at most 2 exp(−mε²/8).

Checked inline · 10. A Gaussian calculation with constants · PDF code p. 49 · EPUB c10.xhtml · [C26.cfGaussianTail](C26.lean#L3638)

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

- Checked inside [C26.cfGaussianTail / hp](C26.lean#L3650) · `: 0 < 1+e`
- Checked inside [C26.cfGaussianTail / hn](C26.lean#L3651) · `: 0 < 1-e`
- Checked inside [C26.cfGaussianTail / mass](C26.lean#L3652) · `: 0 < (m:ℝ)`
- Checked inside [C26.cfGaussianTail / up](C26.lean#L3654) · `: 1-2*u = (1+e)⁻¹`
- Checked inside [C26.cfGaussianTail / lo](C26.lean#L3658) · `: 1-2*l = (1-e)⁻¹`
- Checked inside [C26.cfGaussianTail / ut](C26.lean#L3662) · `: u < 1/2`
- Checked inside [C26.cfGaussianTail / pos](C26.lean#L3663) · `: 0 < (1+e)⁻¹`
- Checked inside [C26.cfGaussianTail / lt](C26.lean#L3665) · `: l < 1/2`
- Checked inside [C26.cfGaussianTail / pos](C26.lean#L3666) · `: 0 < (1-e)⁻¹`
- Checked inside [C26.cfGaussianTail / zu](C26.lean#L3668) · `: 0 ≤ u`
- Checked inside [C26.cfGaussianTail / zl](C26.lean#L3670) · `: l ≤ 0`
- Checked inside [C26.cfGaussianTail / hu](C26.lean#L3672) · `:= cfIndependentSquares Z meas independent law u ut`
- Checked inside [C26.cfGaussianTail / hl](C26.lean#L3673) · `:= cfIndependentSquares Z meas independent law l lt`
- Checked inside [C26.cfGaussianTail / rate](C26.lean#L3674) · `:= cfGaussianRates e he.le hlt`
- Checked inside [C26.cfGaussianTail / gu](C26.lean#L3675) · `: cgf Y μ u = (m:ℝ)/2 * Real.log (1+e)`
- Checked inside [C26.cfGaussianTail / gl](C26.lean#L3679) · `: cgf Y μ l = (m:ℝ)/2 * Real.log (1-e)`
- Checked inside [C26.cfGaussianTail / ux](C26.lean#L3683) · `: -u*((m:ℝ)*(1+e)) = -(m:ℝ)*e/2`
- Checked inside [C26.cfGaussianTail / lx](C26.lean#L3686) · `: -l*((m:ℝ)*(1-e)) = (m:ℝ)*e/2`
- Checked inside [C26.cfGaussianTail / upper](C26.lean#L3689) · `: μ.real {ω | (m:ℝ)*(1+e) ≤ Y ω} ≤ Real.exp (-(m:ℝ)*e^2/8)`
- Checked inside [C26.cfGaussianTail / h](C26.lean#L3691) · `:= measure_ge_le_exp_cgf ((m:ℝ)*(1+e)) zu hu.1`
- Checked inside [C26.cfGaussianTail / lower](C26.lean#L3695) · `: μ.real {ω | Y ω ≤ (m:ℝ)*(1-e)} ≤ Real.exp (-(m:ℝ)*e^2/8)`
- Checked inside [C26.cfGaussianTail / h](C26.lean#L3697) · `:= measure_le_le_exp_cgf ((m:ℝ)*(1-e)) zl hl.1`
- Checked inside [C26.cfGaussianTail / event](C26.lean#L3702) · `: {ω | e ≤ |Y ω/(m:ℝ)-1|} = {ω | (m:ℝ)*(1+e) ≤ Y ω} ∪ {ω | Y ω ≤ (m:ℝ)*(1-e)}`

## Corollary 10.9 · A fixed unit vector through a Gaussian sketch.

Let the m unscaled rows be independent measurable standard Gaussian vectors in d-dimensional Euclidean space. Let x be a fixed unit vector and form S by dividing every row by √m, where m>0. If 0<ε<1, the probability of |‖Sx‖²−1| ≥ ε is at most 2 exp(−mε²/8).

Checked inline · 10. A Gaussian calculation with constants · PDF code p. 50 · EPUB c10.xhtml · [C26.cfGaussianProjection](C26.lean#L3736)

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

- Checked inside [C26.cfGaussianProjection / projected](C26.lean#L3749) · `: (stdGaussian _).map L = gaussianReal 0 1`
- Checked inside [C26.cfGaussianProjection / result](C26.lean#L3755) · `:= cfGaussianTail hm (fun i => L ∘ row i) (fun i => L.continuous.measurable.comp (meas i)) (independent.comp _ (fun _ => L.continuous.measurable)) (fun i => HasLaw.comp ⟨L.continuous.aemeasurable, projected⟩ (law i)) e he hlt`

## Lemma 10.10 · The objective per row.

In the setting of Proposition 10.6 and for t below one half, the logarithm of the moment generating function of Y minus tma equals m times L(a,t).

Checked inline · 10. A Gaussian calculation with constants · PDF code p. 51 · EPUB c10.xhtml · [C26.cfPerRowObjective](C26.lean#L3786)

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

- Checked inside [C26.cfPerRowObjective / hp](C26.lean#L3795) · `: 0 < 1-2*t`

## Lemma 10.11 · The cost of a mistuned weight.

Suppose a is positive and t is below one half. Put u = a(1−2t). Then twice the difference between L(a,t) and (1−a+log a)/2 is u−1−log u.

Checked inline · 10. A Gaussian calculation with constants · PDF code p. 51 · EPUB c10.xhtml · [C26.cfTiltGap](C26.lean#L3808)

```lean
theorem cfTiltGap (a t : ℝ) (ha : 0 < a) (ht : t < 1/2) :
    let u := a*(1-2*t)
    2*(cfLogEnvelope a t - (1-a+Real.log a)/2) =
      u-1-Real.log u
```

- Checked inside [C26.cfTiltGap / hp](C26.lean#L3812) · `: 0 < 1-2*t`

## Theorem 10.12 · A unique optimum.

For positive a the candidate tilt is below one half. Among all t below one half the minimum of L(a,t) is (1−a+log a)/2, attained exactly at the candidate.

Checked inline · 10. A Gaussian calculation with constants · PDF code p. 51 · EPUB c10.xhtml · [C26.cfTiltOptimal](C26.lean#L3824)

```lean
theorem cfTiltOptimal (a : ℝ) (ha : 0 < a) :
    cfBestTilt a < 1/2 ∧
    ∀ t : ℝ, t < 1/2 →
      (1-a+Real.log a)/2 ≤ cfLogEnvelope a t ∧
      (cfLogEnvelope a t = (1-a+Real.log a)/2 ↔ t = cfBestTilt a)
```

- Checked inside [C26.cfTiltOptimal / d](C26.lean#L3829) · `: 0 < 2*a`
- Checked inside [C26.cfTiltOptimal / hp](C26.lean#L3832) · `: 0 < a*(1-2*t)`
- Checked inside [C26.cfTiltOptimal / gap](C26.lean#L3833) · `:= cfTiltGap a t ha ht`
- Checked inside [C26.cfTiltOptimal / unique](C26.lean#L3835) · `: a*(1-2*t) = 1 ↔ t = cfBestTilt a`

## Exercise 10.13 · Same objective, opposite tests. ★★

For 0 < ε < 1 compute the minimizing tilts at 1+ε and 1−ε. Check that each has the sign required by the corresponding tail, and compare the two minimum values with the rate functions in Lemma 10.7.

Checked inline · 10. A Gaussian calculation with constants · PDF code p. 52 · EPUB c10.xhtml · [C26.cfBothTilts](C26.lean#L3858)

```lean
theorem cfBothTilts (ε : ℝ) (he : 0 < ε) (lt : ε < 1) :
    let p := ε/(2*(1+ε))
    let q := -ε/(2*(1-ε))
    0 < p ∧ q < 0 ∧ p < 1/2 ∧ q < 1/2 ∧
    cfLogEnvelope (1+ε) p = -(ε-Real.log (1+ε))/2 ∧
    cfLogEnvelope (1-ε) q = -(-ε-Real.log (1-ε))/2
```

- Checked inside [C26.cfBothTilts / up](C26.lean#L3865) · `: 0 < 1+ε`
- Checked inside [C26.cfBothTilts / low](C26.lean#L3866) · `: 0 < 1-ε`
- Checked inside [C26.cfBothTilts / a](C26.lean#L3867) · `: p = cfBestTilt (1+ε)`
- Checked inside [C26.cfBothTilts / b](C26.lean#L3868) · `: q = cfBestTilt (1-ε)`

## Proposition 10.14 · Two scales in the same subtraction.

Let zero be less than e and let e be at most one half. The positive rate e − log(1 + e) lies between e squared over four and e squared. The other positive rate −e − log(1 − e) lies between e squared over two and twice e squared. Meanwhile log(1 + e) is at least e over two and the magnitude of log(1 − e) is at least e.

Checked inline · 10. A Gaussian calculation with constants · PDF code p. 52 · EPUB c10.xhtml · [C26.cfRateScales](C26.lean#L3898)

```lean
theorem cfRateScales (e : ℝ) (he : 0 < e) (cap : e ≤ 1/2) :
    (e^2/4 ≤ e-Real.log (1+e) ∧ e-Real.log (1+e) ≤ e^2) ∧
    (e^2/2 ≤ -e-Real.log (1-e) ∧ -e-Real.log (1-e) ≤ 2*e^2) ∧
      e/2 ≤ Real.log (1+e) ∧ e ≤ -Real.log (1-e)
```

- Checked inside [C26.cfRateScales / plus](C26.lean#L3903) · `: 0 < 1+e`
- Checked inside [C26.cfRateScales / minus](C26.lean#L3904) · `: 0 < 1-e`
- Checked inside [C26.cfRateScales / up](C26.lean#L3905) · `: e-Real.log (1+e) ≤ e^2`
- Checked inside [C26.cfRateScales / down](C26.lean#L3911) · `: -e-Real.log (1-e) ≤ 2*e^2`

## Counterexample 10.15 · A relative error model for the logarithms.

Given any positive relative error budget d, there exists a positive e at most one half and a pair of approximate logarithms, each within that relative error, for which both computed rates vanish although the true rates are strictly positive. This is a worst case statement about permitted errors. It predicts no particular library's rounding behavior.

Checked inline · 10. A Gaussian calculation with constants · PDF code p. 52 · EPUB c10.xhtml · [C26.cfRateLoss](C26.lean#L3927)

```lean
theorem cfRateLoss (d : ℝ) (hd : 0 < d) :
    ∃ e a b : ℝ, 0 < e ∧ e ≤ 1/2 ∧
      |a-Real.log (1+e)| ≤ d*|Real.log (1+e)| ∧
      |b-Real.log (1-e)| ≤ d*|Real.log (1-e)| ∧
      0 < e-Real.log (1+e) ∧ 0 < -e-Real.log (1-e) ∧
      e-a = 0 ∧ -e-b = 0
```

- Checked inside [C26.cfRateLoss / pos](C26.lean#L3934) · `: 0 < e`
- Checked inside [C26.cfRateLoss / small](C26.lean#L3935) · `: e ≤ d/2`
- Checked inside [C26.cfRateLoss / cap](C26.lean#L3936) · `: e ≤ 1/2`
- Checked inside [C26.cfRateLoss / h](C26.lean#L3938) · `: 0 < e-Real.log (1+e)`
- Checked inside [C26.cfRateLoss / g](C26.lean#L3939) · `: 0 < -e-Real.log (1-e)`

## Proposition 11.1 · Count unordered pairs.

Index N locations from zero through N−1, keeping separate indices even for coincident locations. The list obtained by comparing each new location with each earlier one contains exactly the pairs (i,j) with i < j < N, without repetitions. If L is its length, then 2L+N=N². Thus the test budget before discarding zero or repeated directions is N(N−1)/2.

Checked inline · 11. How many lengths must survive? · PDF code p. 53 · EPUB c11.xhtml · [C26.cfPairsFormula](C26.lean#L3977)

```lean
theorem cfPairsFormula (n : Nat) :
    2*(cfPairs n).length+n = n^2 ∧
    (∀ i j, (i,j) ∈ cfPairs n ↔ i < j ∧ j < n) ∧
    (cfPairs n).Nodup
```

- Checked inside [C26.cfPairsFormula / newMember](C26.lean#L3986) · `(i j : Nat) : (i,j) ∈ (List.range n).map (fun v => (v,n)) ↔ i < n ∧ j = n`
- Checked inside [C26.cfPairsFormula / step](C26.lean#L3992) · `: (n+1)^2 = n^2+2*n+1`
- Checked inside [C26.cfPairsFormula / oldBound](C26.lean#L4007) · `:= ((members i j).mp hp).2`
- Checked inside [C26.cfPairsFormula / newIndex](C26.lean#L4008) · `:= ((newMember i j).mp hq).2`

## Exercise 11.2 · The vertices of a simplex. ★★

Take one hundred and one locations, ε equal to one half and δ equal to 1/100. Bound the Gaussian row count by a multiple of log 2 using a nearby power of two. Would the result compress a simplex in one hundred dimensions?

Checked inline · 11. How many lengths must survive? · PDF code p. 53 · EPUB c11.xhtml · [C26.cfSimplex](C26.lean#L4020)

```lean
theorem cfSimplex :
    101*100*100 ≤ 2^20 ∧
    32*20*7 = 10*448 ∧ 100 < 448
```


## Lemma 11.3 · A margin preserves order.

Let f and g be original squared distances and u and v their sketched squared distances. Fix 0 ≤ ε < 1. Suppose u ≤ (1+ε)f, (1−ε)g ≤ v and (1+ε)f < (1−ε)g. Then u < v. For identifying a unique nearest candidate, use the smallest original squared distance for f and apply the lemma to each competing candidate as g.

Checked inline · 11. How many lengths must survive? · PDF code p. 54 · EPUB c11.xhtml · [C26.cfMargin](C26.lean#L4047)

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

Checked inline · 11. How many lengths must survive? · PDF code p. 54 · EPUB c11.xhtml · [C26.cfLostDirection](C26.lean#L4067)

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

Checked inline · 11. How many lengths must survive? · PDF code p. 55 · EPUB c11.xhtml · [C26.cfFailureUnion](C26.lean#L4098)

```lean
theorem cfFailureUnion {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (events : List (Set Ω)) :
    μ (events.foldr (· ∪ ·) ∅) ≤ (events.map μ).sum
```


## Corollary 11.6 · A uniform budget for different tests.

If each event in L has measure at most p, where p is an extended nonnegative real number, then μ(U(L)) ≤ |L|p. In particular, a finite test schedule whose per-test bound is p meets any allowed failure budget δ with |L|p ≤ δ.

Checked inline · 11. How many lengths must survive? · PDF code p. 55 · EPUB c11.xhtml · [C26.cfUniformFailure](C26.lean#L4118)

```lean
theorem cfUniformFailure {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (events : List (Set Ω))
    (p δ : ENNReal) (each : ∀ s ∈ events, μ s ≤ p) :
    μ (events.foldr (· ∪ ·) ∅) ≤ (events.length : ENNReal)*p ∧
    ((events.length : ENNReal)*p ≤ δ →
      μ (events.foldr (· ∪ ·) ∅) ≤ δ)
```

- Checked inside [C26.cfUniformFailure / totals](C26.lean#L4124) · `: (events.map μ).sum ≤ (events.length : ENNReal)*p`
- Checked inside [C26.cfUniformFailure / head](C26.lean#L4129) · `:= each event (by simp)`
- Checked inside [C26.cfUniformFailure / rest](C26.lean#L4130) · `:= ih fun s hs => each s (List.mem_cons_of_mem _ hs)`
- Checked inside [C26.cfUniformFailure / union](C26.lean#L4133) · `:= le_trans (cfFailureUnion μ events) totals`

## Proposition 11.7 · Apply the budget to unordered pairs.

For N labelled locations, assign an event Aᵢⱼ to each pair i < j < N. Suppose μ(Aᵢⱼ) ≤ 2p for every such pair. Then the measure of their union is at most N(N−1)p. A coincident pair may be assigned the empty event. The bound holds for N=0 and N=1, when the union is empty.

Checked inline · 11. How many lengths must survive? · PDF code p. 56 · EPUB c11.xhtml · [C26.cfPairFailure](C26.lean#L4143)

```lean
theorem cfPairFailure {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (n : Nat)
    (failure : Nat × Nat → Set Ω) (p : ENNReal)
    (bound : ∀ i j, i < j → j < n → μ (failure (i,j)) ≤ 2*p) :
    μ (((cfPairs n).map failure).foldr (· ∪ ·) ∅) ≤
      (↑(n*(n-1)) : ENNReal)*p
```

- Checked inside [C26.cfPairFailure / each](C26.lean#L4149) · `: ∀ s ∈ (cfPairs n).map failure, μ s ≤ 2*p`
- Checked inside [C26.cfPairFailure / pair](C26.lean#L4152) · `:= (cfPairsFormula n).2.1 i j`
- Checked inside [C26.cfPairFailure / budget](C26.lean#L4155) · `:= (cfUniformFailure μ _ (2*p) 0 each).1`
- Checked inside [C26.cfPairFailure / sq](C26.lean#L4157) · `: 2*(cfPairs n).length+n = n*n`
- Checked inside [C26.cfPairFailure / count](C26.lean#L4159) · `: n*(n-1) = 2*(cfPairs n).length`

## Lemma 11.8 · Remove the unit-length restriction.

Let the m unscaled rows be independent measurable standard Gaussian vectors and let m>0. For a fixed vector v, write E(v) for the sum of its squared row readings divided by m. If 0<ε<1, the probability of |E(v)−‖v‖²| > ε‖v‖² is at most 2 exp(−mε²/8).

Checked inline · 11. How many lengths must survive? · PDF code p. 56 · EPUB c11.xhtml · [C26.cfGaussianRelative](C26.lean#L4184)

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

- Checked inside [C26.cfGaussianRelative / hu](C26.lean#L4198) · `: ‖u‖ = 1`
- Checked inside [C26.cfGaussianRelative / scale](C26.lean#L4199) · `: ‖v‖ • u = v`
- Checked inside [C26.cfGaussianRelative / energy](C26.lean#L4200) · `(ω : Ω) : cfSketchEnergy row v ω = ‖v‖^2*cfSketchEnergy row u ω`
- Checked inside [C26.cfGaussianRelative / sumEq](C26.lean#L4203) · `: (∑ i, (innerSL ℝ v (row i ω))^2) = ‖v‖^2 * (∑ i, (innerSL ℝ u (row i ω))^2)`
- Checked inside [C26.cfGaussianRelative / lin](C26.lean#L4208) · `: innerSL ℝ v (row i ω) = ‖v‖ * innerSL ℝ u (row i ω)`
- Checked inside [C26.cfGaussianRelative / cut](C26.lean#L4215) · `: {ω | e*‖v‖^2 < |cfSketchEnergy row v ω - ‖v‖^2|} ⊆ {ω | e ≤ |cfSketchEnergy row u ω - 1|}`
- Checked inside [C26.cfGaussianRelative / tail](C26.lean#L4226) · `:= cfGaussianProjection hm u hu row meas independent law e he hlt`

## Theorem 11.9 · Simultaneous preservation of a fixed data set.

Fix N labelled points before drawing the Gaussian sketch from Lemma 11.8. The probability that there exist two labels in the data set whose squared distance changes by more than ε times that distance is at most N(N−1) exp(−mε²/8). Here the relative error is measured against the original squared distance.

Checked inline · 11. How many lengths must survive? · PDF code p. 57 · EPUB c11.xhtml · [C26.cfGaussianPairs](C26.lean#L4241)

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

- Checked inside [C26.cfGaussianPairs / unionMem](C26.lean#L4256) · `(ω : Ω) (pairs : List (Nat × Nat)) : ω ∈ (pairs.map fail).foldr (· ∪ ·) ∅ ↔ ∃ ij ∈ pairs, ω ∈ fail ij`
- Checked inside [C26.cfGaussianPairs / hset](C26.lean#L4262) · `: {ω | ∃ i j, i < n ∧ j < n ∧ e*‖x i-x j‖^2 < |cfSketchEnergy row (x i-x j) ω - ‖x i-x j‖^2|} = ((cfPairs n).map fail).foldr (· ∪ ·) ∅`
- Checked inside [C26.cfGaussianPairs / flip](C26.lean#L4273) · `: x i-x j = -(x j-x i)`
- Checked inside [C26.cfGaussianPairs / eneg](C26.lean#L4274) · `(v : EuclideanSpace ℝ (Fin d)) : cfSketchEnergy row (-v) ω = cfSketchEnergy row v ω`

## Corollary 11.10 · A sufficient row count at confidence 1−δ.

Assume N≥2 and δ>0. Under the previous hypotheses, if mε²/8 ≥ log(N(N−1)/δ), then the probability that any pair fails is at most δ. In the confidence interpretation take δ<1.

Checked inline · 11. How many lengths must survive? · PDF code p. 57 · EPUB c11.xhtml · [C26.cfGaussianPairBudget](C26.lean#L4296)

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

- Checked inside [C26.cfGaussianPairBudget / h](C26.lean#L4308) · `:= cfGaussianPairs hm n row meas independent law x e he hlt`
- Checked inside [C26.cfGaussianPairBudget / hk](C26.lean#L4315) · `: 0 < k`
- Checked inside [C26.cfGaussianPairBudget / hpos](C26.lean#L4316) · `: 0 < n * (n-1)`
- Checked inside [C26.cfGaussianPairBudget / hratio](C26.lean#L4319) · `: k/δ ≤ Real.exp t`
- Checked inside [C26.cfGaussianPairBudget / expNeg](C26.lean#L4323) · `: -(m:ℝ)*e^2/8 = -t`

## Corollary 11.11 · A deterministic choice exists.

Under Corollary 11.10 with 0<δ<1, some realization of the sketch preserves every squared distance in the data set to relative error at most ε.

Checked inline · 11. How many lengths must survive? · PDF code p. 58 · EPUB c11.xhtml · [C26.cfGaussianPairsExist](C26.lean#L4341)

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

- Checked inside [C26.cfGaussianPairsExist / hF](C26.lean#L4357) · `: μ F < 1`
- Checked inside [C26.cfGaussianPairsExist / every](C26.lean#L4361) · `(ω : Ω) : ω ∈ F`

## Lemma 11.12 · Row units.

Divide each inner product by the square root of the positive row count m, then sum the squares. The result is the sketch energy defined in this chapter.

Checked inline · 11. How many lengths must survive? · PDF code p. 58 · EPUB c11.xhtml · [C26.cfEnergyRows](C26.lean#L4389)

```lean
theorem cfEnergyRows (hm : 0 < m)
    (row : Fin m → Ω → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    (∑ i, (innerSL ℝ v (row i ω) / Real.sqrt (m : ℝ))^2) =
      cfSketchEnergy row v ω
```

- Checked inside [C26.cfEnergyRows / pos](C26.lean#L4394) · `: 0 < (m : ℝ)`

## Lemma 11.13 · One representative covers the whole line.

Fix a realization of all rows. If the relative squared error bound holds at v, it holds at every real multiple of v, including zero and negative multiples.

Checked inline · 11. How many lengths must survive? · PDF code p. 58 · EPUB c11.xhtml · [C26.cfWholeLine](C26.lean#L4404)

```lean
theorem cfWholeLine (row : Fin m → Ω → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (ω : Ω) (e c : ℝ)
    (h : |cfSketchEnergy row v ω - ‖v‖^2| ≤ e*‖v‖^2) :
    |cfSketchEnergy row (c • v) ω - ‖c • v‖^2| ≤ e*‖c • v‖^2
```

- Checked inside [C26.cfWholeLine / scale](C26.lean#L4408) · `: cfSketchEnergy row (c • v) ω = c^2 * cfSketchEnergy row v ω`

## Theorem 11.14 · A risk bound by the number of tested lines.

Take any family of vectors, possibly infinite, each of which is a multiple of one of r fixed representatives. For the Gaussian rows of Lemma 11.8, the probability of any relative squared error exceeding e is at most 2r exp(−me²/8) for zero less than e less than one. For an uncountable test family the measure on the left may be read as outer measure.

Checked inline · 11. How many lengths must survive? · PDF code p. 59 · EPUB c11.xhtml · [C26.cfLineBudget](C26.lean#L4422)

```lean
theorem cfLineBudget [MeasurableSpace Ω] {μ : Measure Ω}
    {I : Type*} {r : Nat} (hm : 0 < m)
    (row : Fin m → Ω → EuclideanSpace ℝ (Fin d))
    (meas : ∀ i, Measurable (row i))
    (independent : iIndepFun row μ)
    (law : ∀ i, HasLaw (row i) (stdGaussian _) μ)
    (v : I → EuclideanSpace ℝ (Fin d))
    (u : Fin r → EuclideanSpace ℝ (Fin d))
    (cover : ∀ i, ∃ j, ∃ c : ℝ, v i = c • u j)
    (e : ℝ) (he : 0 < e) (hlt : e < 1) :
    μ {ω | ∃ i, e*‖v i‖^2 <
        |cfSketchEnergy row (v i) ω - ‖v i‖^2|} ≤
      (r : ENNReal) * (2 * ENNReal.ofReal (Real.exp (-(m:ℝ)*e^2/8)))
```


## Corollary 11.15 · A query chosen before sampling.

For one fixed query and N fixed candidates, the same failure bound holds with r equal to N for the distances from that query alone.

Checked inline · 11. How many lengths must survive? · PDF code p. 59 · EPUB c11.xhtml · [C26.cfQueryOnly](C26.lean#L4459)

```lean
theorem cfQueryOnly [MeasurableSpace Ω] {μ : Measure Ω}
    {N : Nat} (hm : 0 < m)
    (row : Fin m → Ω → EuclideanSpace ℝ (Fin d))
    (meas : ∀ i, Measurable (row i))
    (independent : iIndepFun row μ)
    (law : ∀ i, HasLaw (row i) (stdGaussian _) μ)
    (v : Fin N → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d))
    (e : ℝ) (he : 0 < e) (hlt : e < 1) :
    μ {ω | ∃ i, e*‖v i-y‖^2 <
        |cfSketchEnergy row (v i-y) ω - ‖v i-y‖^2|} ≤
      (N : ENNReal) * (2 * ENNReal.ofReal (Real.exp (-(m:ℝ)*e^2/8))) :=
  cfLineBudget hm row meas independent law (fun i => v i-y)
    (fun i => v i-y) (fun i => ⟨i,1,(one_smul ℝ _).symm⟩) e he hlt

end

section


noncomputable def cfFirstWins (a b : ℝ) : Bool := decide (a < b)

noncomputable def cfPlanarCost (u : ℝ × ℝ) := u.1^2 + u.2^2
```


## Counterexample 11.16 · A tie for an actual linear map.

Use the origin as query. The two candidates are (1,0) and (0,2). There is a linear map of the real plane that preserves the squared length of every vector to relative tolerance three fifths and for which the rule “take the first candidate only on a strict win” changes its answer. The two margin endpoints in Lemma 11.3 coincide.

Checked inline · 11. How many lengths must survive? · PDF code p. 59 · EPUB c11.xhtml · [C26.cfWrongTie](C26.lean#L4491)

```lean
theorem cfWrongTie :
    ∃ S : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ),
      (∀ u, (1-3/5)*cfPlanarCost u ≤ cfPlanarCost (S u) ∧
        cfPlanarCost (S u) ≤ (1+3/5)*cfPlanarCost u) ∧
      let x : ℝ × ℝ := (1,0)
      let y : ℝ × ℝ := (0,2)
      (1+3/5)*cfPlanarCost x = (1-3/5)*cfPlanarCost y ∧
      cfPlanarCost (S x) = cfPlanarCost (S y) ∧
      cfFirstWins (cfPlanarCost x) (cfPlanarCost y) = true ∧
      cfFirstWins (cfPlanarCost (S x)) (cfPlanarCost (S y)) = false
```

- Checked inside [C26.cfWrongTie / eq](C26.lean#L4505) · `(u : ℝ × ℝ) : cfPlanarCost (S u) = (8/5)*u.1^2 + (2/5)*u.2^2`

## Proposition 12.1 · A net with integer radius ratio.

For ρ equal to one quarter the ratio of outer to inner radii is nine. If the volume argument yields k times t raised to r at most (9t) raised to r for a positive t, then k ≤ 9ʳ.

Checked inline · 12. From a finite net to an entire sphere · PDF code p. 60 · EPUB c12.xhtml · [C26.cfPacking](C26.lean#L4536)

```lean
theorem cfPacking (k t r : Nat) (ht : 0 < t)
    (h : k*t^r ≤ (9*t)^r) : k ≤ 9^r
```


## Lemma 12.2 · Absorb the unknown norm.

Let D be the unknown norm, α the bound on the tested values and E the desired bound. Express the net radius as ρ=a/b with b positive and 2a<b. If bD ≤ bα+2aD and bα ≤ (b−2a)E, then D ≤ E.

Checked inline · 12. From a finite net to an entire sphere · PDF code p. 60 · EPUB c12.xhtml · [C26.cfAbsorb](C26.lean#L4551)

```lean
theorem cfAbsorb {K : Type} [Lean.Grind.CommRing K]
     [LE K] [LT K]
    [Std.LawfulOrderLT K] [Std.IsLinearOrder K]
    [Lean.Grind.OrderedRing K]
    (a b D alpha E : K) (_hb : 0 < b) (gap : 2*a < b)
    (tested : b*D ≤ b*alpha+2*a*D)
    (budget : b*alpha ≤ (b-2*a)*E) : D ≤ E
```

- Checked inside [C26.cfAbsorb / absorbed](C26.lean#L4558) · `: (b-2*a)*D ≤ b*alpha`
- Checked inside [C26.cfAbsorb / combined](C26.lean#L4559) · `: (b-2*a)*D ≤ (b-2*a)*E`
- Checked inside [C26.cfAbsorb / other](C26.lean#L4563) · `:= Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left (show E < D by grind) (show 0 < b-2*a by grind)`

## Exercise 12.3 · Include the response. ★★

A design has rank twelve. Its response is outside the column space. For ε equal to one half and δ equal to 1/64, give a sufficient row count by bounding 9 by 16 and log 2 by 7/10. Round up after the last multiplication.

Checked inline · 12. From a finite net to an entire sphere · PDF code p. 61 · EPUB c12.xhtml · [C26.cfAugmentedCount](C26.lean#L4587)

```lean
theorem cfAugmentedCount :
    9^13*128 ≤ 2^59 ∧
    10*5286 < 128*59*7 ∧ 128*59*7 ≤ 10*5287
```


## Exercise 12.4 · A tradeoff in net radius. ★★★

Compare ρ equal to one eighth with one quarter at fixed ε. Which gives the smaller coefficient of r in the sufficient Gaussian dimension, ignoring the confidence term?

Checked inline · 12. From a finite net to an entire sphere · PDF code p. 61 · EPUB c12.xhtml · [C26.cfNetChoice](C26.lean#L4601)

```lean
theorem cfNetChoice : 17^4 < 9^9 ∧ 16 < 4*9
```


## Proposition 12.5 · Volume bound for a separated set.

Let F be an r-dimensional real normed space. If ρ>0 and s is a finite set of unit vectors with d(x,y)>ρ for distinct members x and y, then |s|≤(1+2/ρ)ʳ.

Checked inline · 12. From a finite net to an entire sphere · PDF code p. 61 · EPUB c12.xhtml · [C26.cfVolumePacking](C26.lean#L4622)

```lean
theorem cfVolumePacking (s : Finset E) (ρ : ℝ) (hρ : 0 < ρ)
    (sphere : ∀ x ∈ s, ‖x‖ = 1)
    (separated : (s : Set E).Pairwise fun x y => ρ < dist x y) :
    (s.card : ℝ) ≤ (1 + 2/ρ) ^ finrank ℝ E
```

- Checked inside [C26.cfVolumePacking / ht](C26.lean#L4631) · `: 0 < t`
- Checked inside [C26.cfVolumePacking / hR](C26.lean#L4632) · `: 0 < R`
- Checked inside [C26.cfVolumePacking / disjoint](C26.lean#L4634) · `: Set.PairwiseDisjoint (s : Set E) fun x => ball x t`
- Checked inside [C26.cfVolumePacking / h](C26.lean#L4638) · `:= separated hx hy hxy`
- Checked inside [C26.cfVolumePacking / inside](C26.lean#L4642) · `: U ⊆ ball (0 : E) R`
- Checked inside [C26.cfVolumePacking / scaling](C26.lean#L4649) · `(x : E) (r : ℝ) (hr : 0 < r) : μ (ball x r) = ENNReal.ofReal (r^k) * μ (ball 0 1)`
- Checked inside [C26.cfVolumePacking / budget](C26.lean#L4652) · `: (s.card : ℝ≥0∞) * ENNReal.ofReal (t^k) * μ (ball 0 1) ≤ ENNReal.ofReal (R^k) * μ (ball 0 1)`
- Checked inside [C26.cfVolumePacking / canceled](C26.lean#L4663) · `:= (ENNReal.mul_le_mul_iff_left (measure_ball_pos μ (0 : E) zero_lt_one).ne' measure_ball_lt_top.ne).1 budget`
- Checked inside [C26.cfVolumePacking / realBudget](C26.lean#L4667) · `:= ENNReal.toReal_le_of_le_ofReal (pow_nonneg hR.le _) canceled`

## Proposition 12.6 · Build a net at a prescribed radius.

In a finite-dimensional real normed space of dimension r, let ρ>0 and let the integer N be at least (1+2/ρ)ʳ. There is a finite set of at most N unit vectors within distance ρ of every unit vector.

Checked inline · 12. From a finite net to an entire sphere · PDF code p. 62 · EPUB c12.xhtml · [C26.cfRadiusNet](C26.lean#L4687)

```lean
theorem cfRadiusNet (ρ : ℝ) (hρ : 0 < ρ) (N : ℕ)
    (size : (1 + 2/ρ)^finrank ℝ E ≤ (N : ℝ)) :
    ∃ s : Finset E, s.card ≤ N ∧
      (∀ x ∈ s, ‖x‖ = 1) ∧
      ∀ x : E, ‖x‖ = 1 → ∃ y ∈ s, dist x y ≤ ρ
```

- Checked inside [C26.cfRadiusNet / cap](C26.lean#L4696) · `(s : Finset E) (hs : onSphere s) (ha : apart s) : s.card ≤ N`
- Checked inside [C26.cfRadiusNet / h](C26.lean#L4698) · `:= (C26.cfVolumePacking s ρ hρ hs ha).trans size`
- Checked inside [C26.cfRadiusNet / extend](C26.lean#L4700) · `(fuel : ℕ) : ∀ s : Finset E, onSphere s → apart s → N < s.card + fuel → ∃ t : Finset E, t.card ≤ N ∧ onSphere t ∧ ∀ x : E, ‖x‖ = 1 → ∃ y ∈ t, dist x y ≤ ρ`
- Checked inside [C26.cfRadiusNet / fresh](C26.lean#L4714) · `: x ∉ s`
- Checked inside [C26.cfRadiusNet / bad](C26.lean#L4716) · `:= distance x mem`
- Checked inside [C26.cfRadiusNet / largerSphere](C26.lean#L4719) · `: onSphere (insert x s)`
- Checked inside [C26.cfRadiusNet / largerApart](C26.lean#L4724) · `: apart (insert x s)`

## Corollary 12.7 · The quarter-net.

A sphere of dimension parameter r as in Proposition 12.6 has a quarter-net of at most 9ʳ points.

Checked inline · 12. From a finite net to an entire sphere · PDF code p. 62 · EPUB c12.xhtml · [C26.cfQuarterNet](C26.lean#L4750)

```lean
theorem cfQuarterNet :
    ∃ s : Finset E, s.card ≤ 9 ^ finrank ℝ E ∧
      (∀ x ∈ s, ‖x‖ = 1) ∧
      ∀ x : E, ‖x‖ = 1 → ∃ y ∈ s, dist x y ≤ 1/4
```


## Lemma 12.8 · Quarter-net controls the operator norm.

In a nonzero finite-dimensional real inner-product space let T be self-adjoint. If |q(y)|≤a for each point y of a quarter-net on the unit sphere, then ‖T‖≤2a.

Checked inline · 12. From a finite net to an entire sphere · PDF code p. 63 · EPUB c12.xhtml · [C26.cfQuarterCapture](C26.lean#L4779)

```lean
theorem cfQuarterCapture [Nontrivial F] (T : F →L[ℝ] F)
    (hT : IsSelfAdjoint T)
    (s : Finset F) (unit : ∀ y ∈ s, ‖y‖ = 1)
    (cover : ∀ x : F, ‖x‖ = 1 → ∃ y ∈ s, dist x y ≤ 1/4)
    (α : ℝ) (tested : ∀ y ∈ s, |⟪T y, y⟫_ℝ| ≤ α) : ‖T‖ ≤ 2*α
```

- Checked inside [C26.cfQuarterCapture / sphereNonempty](C26.lean#L4785) · `: (sphere (0:F) 1).Nonempty`
- Checked inside [C26.cfQuarterCapture / qcont](C26.lean#L4789) · `: Continuous q`
- Checked inside [C26.cfQuarterCapture / hx](C26.lean#L4793) · `: ‖x‖ = 1`
- Checked inside [C26.cfQuarterCapture / normAt](C26.lean#L4794) · `: ‖T‖ ≤ q x`
- Checked inside [C26.cfQuarterCapture / one](C26.lean#L4805) · `: ‖u‖ = 1`
- Checked inside [C26.cfQuarterCapture / hy1](C26.lean#L4810) · `:= unit y hy`
- Checked inside [C26.cfQuarterCapture / near](C26.lean#L4811) · `: ‖x-y‖ ≤ (4:ℝ)⁻¹`
- Checked inside [C26.cfQuarterCapture / first](C26.lean#L4813) · `: |⟪T (x-y), x⟫_ℝ| ≤ ‖T‖/4`
- Checked inside [C26.cfQuarterCapture / second](C26.lean#L4820) · `: |⟪T y, x-y⟫_ℝ| ≤ ‖T‖/4`
- Checked inside [C26.cfQuarterCapture / exactDifference](C26.lean#L4829) · `: ⟪T x,x⟫_ℝ = ⟪T y,y⟫_ℝ + ⟪T (x-y),x⟫_ℝ + ⟪T y,x-y⟫_ℝ`
- Checked inside [C26.cfQuarterCapture / expand](C26.lean#L4833) · `: q x ≤ q y + |⟪T (x-y),x⟫_ℝ| + |⟪T y,x-y⟫_ℝ|`
- Checked inside [C26.cfQuarterCapture / bound](C26.lean#L4837) · `: q y ≤ α`

## Lemma 12.9 · Self-adjointness of the error operator.

For any realized rows and a linear isometry Q, the operator T defined above is self-adjoint.

Checked inline · 12. From a finite net to an entire sphere · PDF code p. 64 · EPUB c12.xhtml · [C26.cfSubspaceSelfAdjoint](C26.lean#L4860)

```lean
theorem cfSubspaceSelfAdjoint (Q : F →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (row : Fin m → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    IsSelfAdjoint (cfSubspaceError Q row ω)
```


## Lemma 12.10 · Quadratic form of the error operator.

For every v in F, ⟨Tv,v⟩=E(Qv)−‖v‖².

Checked inline · 12. From a finite net to an entire sphere · PDF code p. 64 · EPUB c12.xhtml · [C26.cfSubspaceEnergy](C26.lean#L4874)

```lean
theorem cfSubspaceEnergy (Q : F →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (row : Fin m → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) (x : F) :
    ⟪cfSubspaceError Q row ω x, x⟫_ℝ =
      cfSketchEnergy row (Q x) ω - ‖x‖^2
```


## Lemma 12.11 · Measurability of uniform failure.

If every row is measurable, the event that some v in F has |E(Qv)−‖v‖²|>ε‖v‖² is measurable.

Checked inline · 12. From a finite net to an entire sphere · PDF code p. 64 · EPUB c12.xhtml · [C26.cfSubspaceFailureMeasurable](C26.lean#L4902)

```lean
theorem cfSubspaceFailureMeasurable
    (Q : F →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (row : Fin m → Ω → EuclideanSpace ℝ (Fin d))
    (meas : ∀ i, Measurable (row i)) (e : ℝ) :
    MeasurableSet {ω | ∃ v : F,
      e*‖v‖^2 < |cfSketchEnergy row (Q v) ω - ‖v‖^2|}
```

- Checked inside [C26.cfSubspaceFailureMeasurable / cont](C26.lean#L4912) · `(v) : Continuous (test v)`
- Checked inside [C26.cfSubspaceFailureMeasurable / openCut](C26.lean#L4915) · `(v) : IsOpen (cut v)`
- Checked inside [C26.cfSubspaceFailureMeasurable / openUnion](C26.lean#L4917) · `: IsOpen (⋃ v, cut v)`
- Checked inside [C26.cfSubspaceFailureMeasurable / measured](C26.lean#L4918) · `: Measurable (fun ω i => row i ω)`

## Theorem 12.12 · One draw for the whole subspace.

Let m>0 and 0<ε<1. Under the measurable independent standard Gaussian row model of Chapter 11, the probability of any v∈F for which |E(Qv)−‖v‖²|>ε‖v‖² is at most 2·9ʳ exp(−mε²/32).

Checked inline · 12. From a finite net to an entire sphere · PDF code p. 64 · EPUB c12.xhtml · [C26.cfGaussianSubspace](C26.lean#L4934)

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

- Checked inside [C26.cfGaussianSubspace / empty](C26.lean#L4946) · `: {ω | ∃ v : F, e*‖v‖^2 < |cfSketchEnergy row (Q v) ω - ‖v‖^2|} = (∅ : Set Ω)`
- Checked inside [C26.cfGaussianSubspace / containment](C26.lean#L4957) · `: {ω | ∃ v : F, e*‖v‖^2 < |cfSketchEnergy row (Q v) ω - ‖v‖^2|} ⊆ ⋃ y ∈ s, bad y`
- Checked inside [C26.cfGaussianSubspace / good](C26.lean#L4961) · `(y) (hy : y ∈ s) : |cfSketchEnergy row (Q y) ω - ‖Q y‖^2| ≤ (e/2)*‖Q y‖^2`
- Checked inside [C26.cfGaussianSubspace / tested](C26.lean#L4967) · `(y) (hy : y ∈ s) : |⟪T y, y⟫_ℝ| ≤ e/2`
- Checked inside [C26.cfGaussianSubspace / normLe](C26.lean#L4970) · `:= cfQuarterCapture T (cfSubspaceSelfAdjoint Q row ω) s unit cover (e/2) tested`
- Checked inside [C26.cfGaussianSubspace / check](C26.lean#L4974) · `: |cfSketchEnergy row (Q v) ω - ‖v‖^2| ≤ e*‖v‖^2`
- Checked inside [C26.cfGaussianSubspace / eventBound](C26.lean#L4986) · `(y : F) : μ (bad y) ≤ 2*p`
- Checked inside [C26.cfGaussianSubspace / tail](C26.lean#L4987) · `:= cfGaussianRelative hm row meas independent law (Q y) (e/2) (by positivity) (by linarith)`
- Checked inside [C26.cfGaussianSubspace / rate](C26.lean#L4989) · `: -(m:ℝ)*(e/2)^2/8 = -(m:ℝ)*e^2/32`

## Corollary 12.13 · A sufficient row threshold for a subspace.

Under Theorem 12.12, let δ>0. If mε²/32 ≥ r log 9 + log(2/δ), the probability of uniform failure is at most δ. For a confidence statement take δ<1.

Checked inline · 12. From a finite net to an entire sphere · PDF code p. 65 · EPUB c12.xhtml · [C26.cfGaussianSubspaceBudget](C26.lean#L5008)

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

- Checked inside [C26.cfGaussianSubspaceBudget / h](C26.lean#L5019) · `:= cfGaussianSubspace hm Q row meas independent law e he hlt`
- Checked inside [C26.cfGaussianSubspaceBudget / ratio](C26.lean#L5027) · `: (9:ℝ)^k*(2/δ) ≤ Real.exp t`
- Checked inside [C26.cfGaussianSubspaceBudget / expBudget](C26.lean#L5028) · `:= Real.exp_le_exp.mpr budget`
- Checked inside [C26.cfGaussianSubspaceBudget / opp](C26.lean#L5033) · `: -(m:ℝ)*e^2/32 = -t`

## Lemma 13.1 · The discarded odd factors.

The product of the positive even integers through 2k is no larger than the factorial of 2k.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 66 · EPUB c13.xhtml · [C26.cfCosh](C26.lean#L5072)

```lean
theorem cfCosh (k : Nat) : cfEvenProd k ≤ cfFact (2*k)
```


## Proposition 13.2 · Choose the lower tilt.

Six times the expression −λε+3λ²/2 is (3λ−ε)²−ε². The minimum at λ equal to ε/3 is therefore minus ε²/6 for positive ε.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 66 · EPUB c13.xhtml · [C26.cfLowerTilt](C26.lean#L5096)

```lean
theorem cfLowerTilt (l e : Int) :
    -6*l*e+9*l^2 = (3*l-e)^2-e^2
```


## Exercise 13.3 · The sparse input test. ★★★

For x a coordinate vector, compare the true lower-tail probability with the exponential estimate proved below. Which step in the derivation loses information even about a single row?

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 66 · EPUB c13.xhtml · [C26.cfMomentLoss](C26.lean#L5109)

```lean
theorem cfMomentLoss (l : Int) :
    (2-2*l+3*l^2)-(2-2*l+l^2) = 2*l^2
```


## Exercise 13.4 · Buy a subspace guarantee. ★★

Use the net radius one quarter for a rank-eight design and no additional response direction. With ε equal to one half and δ equal to one sixteenth, certify a sufficient row count using 9 < 16 and log 2 < 7/10.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 66 · EPUB c13.xhtml · [C26.cfSignRows](C26.lean#L5122)

```lean
theorem cfSignRows :
    32*9^8 < 2^37 ∧
    3315*10 < 128*37*7 ∧ 128*37*7 ≤ 3316*10
```


## Proposition 13.5 · Integrating one sign.

For one fair sign S and real a,t, E exp(taS)=cosh(ta).

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 67 · EPUB c13.xhtml · [C26.cfFairSignMGF](C26.lean#L5146)

```lean
theorem cfFairSignMGF (S : Ω → ℝ)
    (h : HasLaw S (bernoulliMeasure 1 (-1) cfFairHalf) μ)
    (a t : ℝ) :
    mgf (fun ω => a*S ω) μ t = Real.cosh (t*a)
```

- Checked inside [C26.cfFairSignMGF / hg](C26.lean#L5151) · `: Continuous g`

## Proposition 13.6 · Multiplication of moments.

For the independent signs above, M(Z,t)=∏ cosh(txᵢ), and exp(tZ) is integrable.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 67 · EPUB c13.xhtml · [C26.cfSignLinearMGF](C26.lean#L5164)

```lean
theorem cfSignLinearMGF {n : ℕ} (S : Fin n → Ω → ℝ)
    (meas : ∀ i, Measurable (S i)) (ind : iIndepFun S μ)
    (law : ∀ i, HasLaw (S i) (bernoulliMeasure 1 (-1) cfFairHalf) μ)
    (x : Fin n → ℝ) (t : ℝ) :
    (mgf (fun ω => ∑ i, x i * S i ω) μ t =
      ∏ i, Real.cosh (t*x i)) ∧
    Integrable (fun ω => Real.exp (t*(∑ i, x i*S i ω))) μ
```

- Checked inside [C26.cfSignLinearMGF / wMeas](C26.lean#L5172) · `(i) : Measurable (W i)`
- Checked inside [C26.cfSignLinearMGF / wInd](C26.lean#L5173) · `: iIndepFun W μ`
- Checked inside [C26.cfSignLinearMGF / hprob](C26.lean#L5175) · `: IsProbabilityMeasure μ`
- Checked inside [C26.cfSignLinearMGF / expInt](C26.lean#L5176) · `(i : Fin n) : Integrable (fun ω => Real.exp (t*W i ω)) μ`
- Checked inside [C26.cfSignLinearMGF / applySum](C26.lean#L5181) · `(ω : Ω) : (∑ i, W i) ω = ∑ i, x i*S i ω`
- Checked inside [C26.cfSignLinearMGF / hInt](C26.lean#L5187) · `:= iIndepFun.integrable_exp_mul_sum (t := t) (X := W) wInd wMeas (s := Finset.univ) (fun i _ => expInt i)`

## Lemma 13.7 · A Gaussian bound on the product.

The product is at most exp(t² ∑ xᵢ²/2).

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 67 · EPUB c13.xhtml · [C26.cfSignCoshProduct](C26.lean#L5198)

```lean
theorem cfSignCoshProduct {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    (∏ i, Real.cosh (t*x i)) ≤ Real.exp (t^2*(∑ i, (x i)^2)/2)
```

- Checked inside [C26.cfSignCoshProduct / prod](C26.lean#L5201) · `(u : Finset (Fin n)) : (∏ i ∈ u, Real.cosh (t*x i)) ≤ ∏ i ∈ u, Real.exp ((t*x i)^2/2)`

## Corollary 13.8 · Two one-sided tails.

If ∑ xᵢ²=1 and a>0, then each of P(Z≥a) and P(Z≤−a) is at most exp(−a²/2).

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 67 · EPUB c13.xhtml · [C26.cfSignLinearTails](C26.lean#L5224)

```lean
theorem cfSignLinearTails {n : ℕ} (S : Fin n → Ω → ℝ)
    (meas : ∀ i, Measurable (S i)) (ind : iIndepFun S μ)
    (law : ∀ i, HasLaw (S i) (bernoulliMeasure 1 (-1) cfFairHalf) μ)
    (x : Fin n → ℝ) (unit : ∑ i, (x i)^2 = 1)
    (a : ℝ) (ha : 0 < a) :
    μ.real {ω | a ≤ ∑ i, x i*S i ω} ≤ Real.exp (-(a^2)/2) ∧
    μ.real {ω | (∑ i, x i*S i ω) ≤ -a} ≤ Real.exp (-(a^2)/2)
```

- Checked inside [C26.cfSignLinearTails / hprob](C26.lean#L5231) · `: IsProbabilityMeasure μ`
- Checked inside [C26.cfSignLinearTails / h](C26.lean#L5234) · `:= measure_ge_le_exp_mul_mgf a ha.le int`
- Checked inside [C26.cfSignLinearTails / bound](C26.lean#L5237) · `:= cfSignCoshProduct x a`
- Checked inside [C26.cfSignLinearTails / h](C26.lean#L5244) · `:= measure_le_le_exp_mul_mgf (-a) (neg_nonpos.mpr ha.le) int`
- Checked inside [C26.cfSignLinearTails / bound](C26.lean#L5247) · `:= cfSignCoshProduct x (-a)`

## Theorem 13.9 · Gaussian averaging.

Suppose Z is measurable and every real exponential tilt exp(tZ) is integrable, with E exp(tZ)≤exp(t²/2). For 0≤λ<1/2, the function exp(λZ²) is integrable and has expectation at most (1−2λ) raised to minus one half.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 68 · EPUB c13.xhtml · [C26.cfSquareFromLinear](C26.lean#L5264)

```lean
theorem cfSquareFromLinear [IsProbabilityMeasure μ] (Z : Ω → ℝ)
    (meas : Measurable Z)
    (int : ∀ t : ℝ, Integrable (fun ω => Real.exp (t*Z ω)) μ)
    (bounded : ∀ t : ℝ, mgf Z μ t ≤ Real.exp (t^2/2))
    (l : ℝ) (hl : 0 ≤ l) (hlt : l < 1/2) :
    Integrable (fun ω => Real.exp (l*(Z ω)^2)) μ ∧
      mgf (fun ω => (Z ω)^2) μ l ≤ (Real.sqrt (1-2*l))⁻¹
```

- Checked inside [C26.cfSquareFromLinear / aSq](C26.lean#L5274) · `: a^2 = 2*l`
- Checked inside [C26.cfSquareFromLinear / exponent](C26.lean#L5275) · `(z : ℝ) : (a*z)^2/2 = l*z^2`
- Checked inside [C26.cfSquareFromLinear / row](C26.lean#L5278) · `(ω : Ω) : (∫⁻ g, f ω g ∂ν) = ENNReal.ofReal (Real.exp (l*(Z ω)^2))`
- Checked inside [C26.cfSquareFromLinear / shape](C26.lean#L5280) · `(g : ℝ) : (a*g)*Z ω = (a*Z ω)*g`
- Checked inside [C26.cfSquareFromLinear / col](C26.lean#L5288) · `(g : ℝ) : (∫⁻ ω, f ω g ∂μ) ≤ ENNReal.ofReal (Real.exp (l*g^2))`
- Checked inside [C26.cfSquareFromLinear / square](C26.lean#L5296) · `:= cfSquareGaussian l hlt`
- Checked inside [C26.cfSquareFromLinear / swapped](C26.lean#L5297) · `: AEMeasurable (Function.uncurry f) (μ.prod ν)`
- Checked inside [C26.cfSquareFromLinear / hbound](C26.lean#L5301) · `: (∫⁻ ω, ENNReal.ofReal (Real.exp (l*(Z ω)^2)) ∂μ) ≤ ENNReal.ofReal ((Real.sqrt (1-2*l))⁻¹)`
- Checked inside [C26.cfSquareFromLinear / hIntegrable](C26.lean#L5313) · `: Integrable (fun ω => Real.exp (l*(Z ω)^2)) μ`

## Theorem 13.10 · Independent rows.

Let Z₁,…,Zₘ be independent measurable real row readings, each satisfying the integrability and linear moment hypotheses in the preceding theorem. Write Y=∑ Zᵢ². For 0<ε<1, P(Y≥m(1+ε))≤exp(−mε²/8).

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 69 · EPUB c13.xhtml · [C26.cfSquareSumUpper](C26.lean#L5329)

```lean
theorem cfSquareSumUpper {m : ℕ} (Z : Fin m → Ω → ℝ)
    (meas : ∀ i, Measurable (Z i)) (ind : iIndepFun Z μ)
    (int : ∀ i (t : ℝ), Integrable (fun ω => Real.exp (t*Z i ω)) μ)
    (bounded : ∀ i (t : ℝ), mgf (Z i) μ t ≤ Real.exp (t^2/2))
    (e : ℝ) (he : 0 < e) (hlt : e < 1) :
    μ.real {ω | (m:ℝ)*(1+e) ≤ ∑ i, (Z i ω)^2} ≤
      Real.exp (-(m:ℝ)*e^2/8)
```

- Checked inside [C26.cfSquareSumUpper / prob](C26.lean#L5340) · `: IsProbabilityMeasure μ`
- Checked inside [C26.cfSquareSumUpper / hX](C26.lean#L5341) · `(i) : Measurable (X i)`
- Checked inside [C26.cfSquareSumUpper / iX](C26.lean#L5342) · `: iIndepFun X μ`
- Checked inside [C26.cfSquareSumUpper / hp](C26.lean#L5344) · `: 0 < 1+e`
- Checked inside [C26.cfSquareSumUpper / up](C26.lean#L5345) · `: 1-2*u = (1+e)⁻¹`
- Checked inside [C26.cfSquareSumUpper / zu](C26.lean#L5349) · `: 0 ≤ u`
- Checked inside [C26.cfSquareSumUpper / ut](C26.lean#L5350) · `: u < 1/2`
- Checked inside [C26.cfSquareSumUpper / pos](C26.lean#L5351) · `: 0 < (1+e)⁻¹`
- Checked inside [C26.cfSquareSumUpper / ha](C26.lean#L5353) · `: 0 < a`
- Checked inside [C26.cfSquareSumUpper / rows](C26.lean#L5354) · `(i : Fin m)`
- Checked inside [C26.cfSquareSumUpper / total](C26.lean#L5356) · `: Integrable (fun ω => Real.exp (u*Y ω)) μ`
- Checked inside [C26.cfSquareSumUpper / eachNonneg](C26.lean#L5358) · `(i : Fin m) : 0 ≤ mgf (X i) μ u`
- Checked inside [C26.cfSquareSumUpper / prod](C26.lean#L5360) · `(s : Finset (Fin m)) : (∏ i ∈ s, mgf (X i) μ u) ≤ ∏ _ ∈ s, a`
- Checked inside [C26.cfSquareSumUpper / mgfLe](C26.lean#L5369) · `: mgf Y μ u ≤ a^m`
- Checked inside [C26.cfSquareSumUpper / aEq](C26.lean#L5373) · `: a^m = Real.exp ((m:ℝ)/2 * Real.log (1+e))`
- Checked inside [C26.cfSquareSumUpper / ux](C26.lean#L5379) · `: -u*((m:ℝ)*(1+e)) = -(m:ℝ)*e/2`
- Checked inside [C26.cfSquareSumUpper / evalY](C26.lean#L5382) · `(ω : Ω) : Y ω = ∑ i, (Z i ω)^2`
- Checked inside [C26.cfSquareSumUpper / t](C26.lean#L5385) · `:= measure_ge_le_exp_mul_mgf ((m:ℝ)*(1+e)) zu total`
- Checked inside [C26.cfSquareSumUpper / rate](C26.lean#L5397) · `:= (cfGaussianRates e he.le hlt).1`
- Checked inside [C26.cfSquareSumUpper / mass](C26.lean#L5398) · `: 0 ≤ (m:ℝ)`

## Corollary 13.11 · The actual fair-sign row law.

Fix a unit coefficient vector x. Within each row let entries be independent measurable fair signs. Suppose also that the row vectors are independent of one another. Then Y=∑ⱼ(∑ᵢ xᵢ Sⱼᵢ)² obeys the independent-row upper bound.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 69 · EPUB c13.xhtml · [C26.cfFairSignUpper](C26.lean#L5407)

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

- Checked inside [C26.cfFairSignUpper / zMeas](C26.lean#L5418) · `(j) : Measurable (z j)`
- Checked inside [C26.cfFairSignUpper / zInd](C26.lean#L5421) · `: iIndepFun z μ`
- Checked inside [C26.cfFairSignUpper / zInt](C26.lean#L5423) · `(j) (t : ℝ) : Integrable (fun ω => Real.exp (t*z j ω)) μ`
- Checked inside [C26.cfFairSignUpper / zBound](C26.lean#L5427) · `(j) (t : ℝ) : mgf (z j) μ t ≤ Real.exp (t^2/2)`

## Proposition 13.12 · The law of one weighted sign.

If a real random variable S is a fair sign, then aS takes each of the values a and −a with mass one half, with both masses at the same point when a=0.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 70 · EPUB c13.xhtml · [C26.cfWeightedSignLaw](C26.lean#L5456)

```lean
theorem cfWeightedSignLaw (S : Ω → ℝ)
    (hs : HasLaw S (bernoulliMeasure 1 (-1) cfFairHalf) μ) (a : ℝ) :
    HasLaw (fun ω => a*S ω)
      (bernoulliMeasure a (-a) cfFairHalf) μ
```

- Checked inside [C26.cfWeightedSignLaw / scaleMeas](C26.lean#L5460) · `: Measurable (fun x : ℝ => a*x)`
- Checked inside [C26.cfWeightedSignLaw / ht](C26.lean#L5461) · `: (bernoulliMeasure (1:ℝ) (-1) cfFairHalf).map (fun x => a*x) = bernoulliMeasure a (-a) cfFairHalf`

## Proposition 13.13 · Adding an independent weighted sign.

Let U and V be independent measurable real variables on a probability space and suppose U has the fair law at a and −a. The law of U+V is the average of the laws of a+V and −a+V.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 70 · EPUB c13.xhtml · [C26.cfSignSumLaw](C26.lean#L5480)

```lean
theorem cfSignSumLaw [IsProbabilityMeasure μ] (U V : Ω → ℝ) (a : ℝ)
    (hs : HasLaw U (bernoulliMeasure a (-a) cfFairHalf) μ)
    (uMeas : Measurable U) (vMeas : Measurable V)
    (ind : IndepFun U V μ) :
    μ.map (fun ω => U ω + V ω) =
      (1/2:ℝ≥0) • μ.map (fun ω => a+V ω) +
        (1/2:ℝ≥0) • μ.map (fun ω => -a+V ω)
```

- Checked inside [C26.cfSignSumLaw / hp](C26.lean#L5490) · `: unitInterval.toNNReal cfFairHalf = (1/2:ℝ≥0)`
- Checked inside [C26.cfSignSumLaw / hn](C26.lean#L5494) · `: unitInterval.toNNReal (unitInterval.symm cfFairHalf) = (1/2:ℝ≥0)`
- Checked inside [C26.cfSignSumLaw / plus](C26.lean#L5504) · `: Measurable (fun t : ℝ => a+t)`
- Checked inside [C26.cfSignSumLaw / minus](C26.lean#L5505) · `: Measurable (fun t : ℝ => -a+t)`

## Corollary 13.14 · The expectation recurrence.

Under the preceding hypotheses, suppose f is measurable and both f(a+V) and f(−a+V) are integrable. Then f(U+V) is integrable and its expectation is the average of the two translated expectations.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 70 · EPUB c13.xhtml · [C26.cfSignExpectation](C26.lean#L5517)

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

- Checked inside [C26.cfSignExpectation / pMeas](C26.lean#L5531) · `: Measurable P`
- Checked inside [C26.cfSignExpectation / nMeas](C26.lean#L5532) · `: Measurable N`
- Checked inside [C26.cfSignExpectation / tMeas](C26.lean#L5533) · `: Measurable T`
- Checked inside [C26.cfSignExpectation / pInt](C26.lean#L5534) · `: Integrable f (μ.map P)`
- Checked inside [C26.cfSignExpectation / nInt](C26.lean#L5537) · `: Integrable f (μ.map N)`
- Checked inside [C26.cfSignExpectation / ht](C26.lean#L5540) · `: μ.map T = (1/2:ℝ≥0) • μ.map P + (1/2:ℝ≥0) • μ.map N`

## Lemma 13.15 · A partial row is measurable.

A finite sum of measurable weighted entries on the same probability space is measurable.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 71 · EPUB c13.xhtml · [C26.cfPartialRowMeas](C26.lean#L5582)

```lean
theorem cfPartialRowMeas (s : Finset (Fin n)) :
    Measurable (cfPartialRow U s)
```

- Checked inside [C26.cfPartialRowMeas / pointwise](C26.lean#L5584) · `(ω : Ω) : cfPartialRow U s ω = ∑ i ∈ s, U i ω`

## Lemma 13.16 · Integrability on a finite row.

Let Uᵢ be independent measurable weighted signs with the fair laws at xᵢ and −xᵢ. If V is their sum over a finite set and f is measurable and real-valued, then f(V) is integrable.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 71 · EPUB c13.xhtml · [C26.cfPartialRowIntegral](C26.lean#L5597)

```lean
theorem cfPartialRowIntegral (s : Finset (Fin n))
    (f : ℝ → ℝ) (hf : Measurable f) :
    Integrable (fun ω => f (cfPartialRow U s ω)) μ
```

- Checked inside [C26.cfPartialRowIntegral / prob](C26.lean#L5601) · `: IsProbabilityMeasure μ`
- Checked inside [C26.cfPartialRowIntegral / hmeas](C26.lean#L5606) · `:= cfPartialRowMeas U meas s`
- Checked inside [C26.cfPartialRowIntegral / hiDep](C26.lean#L5607) · `: IndepFun (U i) (cfPartialRow U s) μ`
- Checked inside [C26.cfPartialRowIntegral / p](C26.lean#L5609) · `:= ih (fun t => f (x i+t)) (hf.comp (measurable_const.add measurable_id))`
- Checked inside [C26.cfPartialRowIntegral / q](C26.lean#L5611) · `:= ih (fun t => f (-x i+t)) (hf.comp (measurable_const.add measurable_id))`
- Checked inside [C26.cfPartialRowIntegral / h](C26.lean#L5613) · `:= (cfSignExpectation (U i) (cfPartialRow U s) (x i) (law i) (meas i) hmeas hiDep f hf p q).1`

## Theorem 13.17 · Second and fourth moments of a sign row.

Under the preceding hypotheses, put H=∑ xᵢ² and K=∑ xᵢ⁴ over the partial row. Its sum V satisfies E V²=H and E V⁴=3H²−2K.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 71 · EPUB c13.xhtml · [C26.cfSignRowMoments](C26.lean#L5624)

```lean
theorem cfSignRowMoments (s : Finset (Fin n)) :
    (∫ ω, (cfPartialRow U s ω)^2 ∂μ) = ∑ i ∈ s, (x i)^2 ∧
    (∫ ω, (cfPartialRow U s ω)^4 ∂μ) =
      3*(∑ i ∈ s, (x i)^2)^2 - 2*(∑ i ∈ s, (x i)^4)
```

- Checked inside [C26.cfSignRowMoments / prob](C26.lean#L5629) · `: IsProbabilityMeasure μ`
- Checked inside [C26.cfSignRowMoments / hV](C26.lean#L5635) · `:= cfPartialRowMeas U meas s`
- Checked inside [C26.cfSignRowMoments / hInd](C26.lean#L5636) · `: IndepFun (U i) V μ`
- Checked inside [C26.cfSignRowMoments / ea](C26.lean#L5638) · `(k : ℕ) : (∫ ω, (U i ω+V ω)^k ∂μ) = ∫ ω, ((a+V ω)^k + (-a+V ω)^k)/2 ∂μ`
- Checked inside [C26.cfSignRowMoments / fp](C26.lean#L5641) · `: Measurable (fun t : ℝ => t^k)`
- Checked inside [C26.cfSignRowMoments / hplus](C26.lean#L5642) · `: Integrable (fun ω => (a+V ω)^k) μ`
- Checked inside [C26.cfSignRowMoments / hminus](C26.lean#L5645) · `: Integrable (fun ω => (-a+V ω)^k) μ`
- Checked inside [C26.cfSignRowMoments / p2](C26.lean#L5651) · `(ω : Ω) : ((a+V ω)^2 + (-a+V ω)^2)/2 = (V ω)^2+a^2`
- Checked inside [C26.cfSignRowMoments / p4](C26.lean#L5653) · `(ω : Ω) : ((a+V ω)^4 + (-a+V ω)^4)/2 = (V ω)^4 + 6*a^2*(V ω)^2 + a^4`
- Checked inside [C26.cfSignRowMoments / e2](C26.lean#L5655) · `: Integrable (fun ω => (V ω)^2) μ`
- Checked inside [C26.cfSignRowMoments / e4](C26.lean#L5658) · `: Integrable (fun ω => (V ω)^4) μ`
- Checked inside [C26.cfSignRowMoments / one](C26.lean#L5661) · `: μ.real Set.univ = 1`
- Checked inside [C26.cfSignRowMoments / mid](C26.lean#L5671) · `: Integrable (fun ω => 6*a^2*(V ω)^2) μ`
- Checked inside [C26.cfSignRowMoments / upper](C26.lean#L5673) · `: Integrable (fun ω => (V ω)^4 + 6*a^2*(V ω)^2) μ`

## Lemma 13.18 · A quadratic bound for a negative exponential.

For u≥0, exp(−u)≤1−u+u²/2.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 72 · EPUB c13.xhtml · [C26.cfNegativeExpQuadratic](C26.lean#L5695)

```lean
theorem cfNegativeExpQuadratic (u : ℝ) (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1-u+u^2/2
```

- Checked inside [C26.cfNegativeExpQuadratic / hp](C26.lean#L5697) · `: 0 ≤ 1-u+u^2/2`
- Checked inside [C26.cfNegativeExpQuadratic / h](C26.lean#L5698) · `:= mul_le_mul_of_nonneg_left (Real.quadratic_le_exp_of_nonneg hu) hp`
- Checked inside [C26.cfNegativeExpQuadratic / hprod](C26.lean#L5700) · `: (1-u+u^2/2)*(1+u+u^2/2) = 1+u^4/4`

## Proposition 13.19 · The negative square tilt.

Let Z be measurable on a probability space, with integrable second and fourth powers, E Z²=1 and E Z⁴≤3. For λ≥0, exp(−λZ²) is integrable and has expectation at most exp(−λ+3λ²/2).

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 72 · EPUB c13.xhtml · [C26.cfNegativeSquareTilt](C26.lean#L5712)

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

- Checked inside [C26.cfNegativeSquareTilt / bnd](C26.lean#L5722) · `(ω) : F ω ≤ 1`
- Checked inside [C26.cfNegativeSquareTilt / fInt](C26.lean#L5726) · `: Integrable F μ`
- Checked inside [C26.cfNegativeSquareTilt / gInt](C26.lean#L5731) · `: Integrable G μ`
- Checked inside [C26.cfNegativeSquareTilt / tangent](C26.lean#L5734) · `(ω) : F ω ≤ G ω`
- Checked inside [C26.cfNegativeSquareTilt / z](C26.lean#L5735) · `:= cfNegativeExpQuadratic (l*(Z ω)^2) (by positivity)`
- Checked inside [C26.cfNegativeSquareTilt / one](C26.lean#L5744) · `: μ.real Set.univ = 1`
- Checked inside [C26.cfNegativeSquareTilt / p2](C26.lean#L5745) · `: Integrable (fun ω => l*(Z ω)^2) μ`
- Checked inside [C26.cfNegativeSquareTilt / p4](C26.lean#L5746) · `: Integrable (fun ω => (l^2/2)*(Z ω)^4) μ`
- Checked inside [C26.cfNegativeSquareTilt / p](C26.lean#L5748) · `: Integrable (fun ω => 1-l*(Z ω)^2) μ`
- Checked inside [C26.cfNegativeSquareTilt / h](C26.lean#L5757) · `:= Real.add_one_le_exp (-l+3*l^2/2)`

## Theorem 13.20 · Independent readings with a negative tilt.

Suppose m independent measurable readings each satisfy the moment and integrability hypotheses of the preceding proposition. If Y is the sum of their squares and ε>0, then P(Y≤m(1−ε))≤exp(−mε²/6).

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 73 · EPUB c13.xhtml · [C26.cfIndependentSignLower](C26.lean#L5766)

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

- Checked inside [C26.cfIndependentSignLower / hl](C26.lean#L5779) · `: 0 ≤ l`
- Checked inside [C26.cfIndependentSignLower / prob](C26.lean#L5780) · `: IsProbabilityMeasure μ`
- Checked inside [C26.cfIndependentSignLower / hX](C26.lean#L5781) · `(i) : Measurable (X i)`
- Checked inside [C26.cfIndependentSignLower / iX](C26.lean#L5782) · `: iIndepFun X μ`
- Checked inside [C26.cfIndependentSignLower / tilted](C26.lean#L5784) · `(i : Fin m)`
- Checked inside [C26.cfIndependentSignLower / eInt](C26.lean#L5787) · `(i : Fin m) : Integrable (fun ω => Real.exp (-l*X i ω)) μ`
- Checked inside [C26.cfIndependentSignLower / total](C26.lean#L5790) · `: Integrable (fun ω => Real.exp (-l*Y ω)) μ`
- Checked inside [C26.cfIndependentSignLower / eachNonneg](C26.lean#L5792) · `(i : Fin m) : 0 ≤ mgf (X i) μ (-l)`
- Checked inside [C26.cfIndependentSignLower / prod](C26.lean#L5794) · `(s : Finset (Fin m)) : (∏ i ∈ s, mgf (X i) μ (-l)) ≤ ∏ _ ∈ s, Real.exp b`
- Checked inside [C26.cfIndependentSignLower / mgfLe](C26.lean#L5804) · `: mgf Y μ (-l) ≤ Real.exp ((m:ℝ)*b)`
- Checked inside [C26.cfIndependentSignLower / evalY](C26.lean#L5808) · `(ω : Ω) : Y ω = ∑ i, (Z i ω)^2`
- Checked inside [C26.cfIndependentSignLower / bound](C26.lean#L5811) · `:= measure_le_le_exp_mul_mgf ((m:ℝ)*(1-e)) (neg_nonpos.mpr hl) total`

## Corollary 13.21 · The lower tail for fair-sign rows.

Fix a unit coefficient vector x. Let signs be independent within each row, with fair marginal laws, and suppose the row vectors are independent of one another. If Y is the sum of the squared row readings and ε>0, then P(Y≤m(1−ε))≤exp(−mε²/6).

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 73 · EPUB c13.xhtml · [C26.cfFairSignLower](C26.lean#L5830)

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

- Checked inside [C26.cfFairSignLower / wMeas](C26.lean#L5842) · `(j i) : Measurable (W j i)`
- Checked inside [C26.cfFairSignLower / wInd](C26.lean#L5843) · `(j) : iIndepFun (W j) μ`
- Checked inside [C26.cfFairSignLower / wLaw](C26.lean#L5845) · `(j i) : HasLaw (W j i) (bernoulliMeasure (x i) (-x i) cfFairHalf) μ`
- Checked inside [C26.cfFairSignLower / eZ](C26.lean#L5848) · `(j ω) : Z j ω = ∑ i, x i*S j ω i`
- Checked inside [C26.cfFairSignLower / zMeas](C26.lean#L5850) · `(j) : Measurable (Z j)`
- Checked inside [C26.cfFairSignLower / zInd](C26.lean#L5852) · `: iIndepFun Z μ`
- Checked inside [C26.cfFairSignLower / eq](C26.lean#L5853) · `: Z = (fun j ω => ∑ i, x i*S j ω i)`
- Checked inside [C26.cfFairSignLower / zInt](C26.lean#L5857) · `(j) (k : ℕ) : Integrable (fun ω => (Z j ω)^k) μ`
- Checked inside [C26.cfFairSignLower / zMom](C26.lean#L5860) · `(j)`
- Checked inside [C26.cfFairSignLower / zTwo](C26.lean#L5862) · `(j) : (∫ ω, (Z j ω)^2 ∂μ) = 1`
- Checked inside [C26.cfFairSignLower / zFour](C26.lean#L5864) · `(j) : (∫ ω, (Z j ω)^4 ∂μ) ≤ 3`
- Checked inside [C26.cfFairSignLower / p](C26.lean#L5867) · `: 0 ≤ ∑ i, (x i)^4`

## Corollary 13.22 · The inclusive two-sided estimate.

In the fair-sign row model, for m>0 and 0<ε<1, the event ε≤|Y/m−1| has probability at most 2 exp(−mε²/8).

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 74 · EPUB c13.xhtml · [C26.cfFairSignTails](C26.lean#L5879)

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

- Checked inside [C26.cfFairSignTails / prob](C26.lean#L5892) · `: IsProbabilityMeasure μ`
- Checked inside [C26.cfFairSignTails / mass](C26.lean#L5893) · `: 0 < (m:ℝ)`
- Checked inside [C26.cfFairSignTails / upper](C26.lean#L5894) · `:= cfFairSignUpper S meas coord rows law x unit e he hlt`
- Checked inside [C26.cfFairSignTails / lower](C26.lean#L5895) · `:= cfFairSignLower S meas coord rows law x unit e he`
- Checked inside [C26.cfFairSignTails / lo](C26.lean#L5896) · `: Real.exp (-(m:ℝ)*e^2/6) ≤ Real.exp (-(m:ℝ)*e^2/8)`
- Checked inside [C26.cfFairSignTails / event](C26.lean#L5899) · `: {ω | e ≤ |Y ω/(m:ℝ)-1|} = {ω | (m:ℝ)*(1+e) ≤ Y ω} ∪ {ω | Y ω ≤ (m:ℝ)*(1-e)}`

## Theorem 13.23 · The quarter-net transfer.

Fix a linear isometry Q from a real r-dimensional inner-product space F into the ambient space. If a fixed ambient unit vector fails the strict energy test at tolerance ε/2 with measure at most p, then the event that some vector in F fails the strict relative energy test at tolerance ε has measure at most 9ʳp.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 74 · EPUB c13.xhtml · [C26.cfQuarterNetTransfer](C26.lean#L5936)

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

- Checked inside [C26.cfQuarterNetTransfer / empty](C26.lean#L5947) · `: {ω | ∃ v : F, e*‖v‖^2 < |cfSketchEnergy row (Q v) ω - ‖v‖^2|} = (∅ : Set Ω)`
- Checked inside [C26.cfQuarterNetTransfer / containment](C26.lean#L5957) · `: {ω | ∃ v : F, e*‖v‖^2 < |cfSketchEnergy row (Q v) ω - ‖v‖^2|} ⊆ ⋃ y ∈ s, bad y`
- Checked inside [C26.cfQuarterNetTransfer / good](C26.lean#L5962) · `(y) (hy : y ∈ s) : |cfSketchEnergy row (Q y) ω - ‖Q y‖^2| ≤ (e/2)*‖Q y‖^2`
- Checked inside [C26.cfQuarterNetTransfer / tested](C26.lean#L5968) · `(y) (hy : y ∈ s) : |⟪T y, y⟫_ℝ| ≤ e/2`
- Checked inside [C26.cfQuarterNetTransfer / normLe](C26.lean#L5971) · `:= cfQuarterCapture T (cfSubspaceSelfAdjoint Q row ω) s unit cover (e/2) tested`
- Checked inside [C26.cfQuarterNetTransfer / check](C26.lean#L5975) · `: |cfSketchEnergy row (Q v) ω - ‖v‖^2| ≤ e*‖v‖^2`
- Checked inside [C26.cfQuarterNetTransfer / eventBound](C26.lean#L5988) · `(y : F) (hy : y ∈ s) : μ (bad y) ≤ p`
- Checked inside [C26.cfQuarterNetTransfer / one](C26.lean#L5989) · `: ‖Q y‖ = 1`

## Lemma 13.24 · A single direction in Euclidean coordinates.

In the fair-sign row model, for a fixed Euclidean unit vector u, the measure of the strict energy error event ε<|E(u)−1| is at most 2 exp(−mε²/8), when m>0 and 0<ε<1.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 75 · EPUB c13.xhtml · [C26.cfSignUnitVector](C26.lean#L6006)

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

- Checked inside [C26.cfSignUnitVector / prob](C26.lean#L6018) · `: IsProbabilityMeasure μ`
- Checked inside [C26.cfSignUnitVector / unit](C26.lean#L6019) · `: ∑ i, (u i)^2 = 1`
- Checked inside [C26.cfSignUnitVector / energy](C26.lean#L6021) · `(ω : Ω) : cfSketchEnergy (fun j ω => WithLp.toLp 2 (S j ω)) u ω = (∑ j, (∑ i, u i * S j ω i)^2)/(m:ℝ)`
- Checked inside [C26.cfSignUnitVector / subset](C26.lean#L6036) · `: B ⊆ D`
- Checked inside [C26.cfSignUnitVector / tail](C26.lean#L6041) · `: μ.real D ≤ 2*Real.exp (-(m:ℝ)*e^2/8)`

## Theorem 13.25 · A fair-sign embedding of a fixed subspace.

In the preceding fair-sign model, fix an r-dimensional subspace before the draw. For m>0 and 0<ε<1, the chance that some vector violates the closed relative energy band at tolerance ε is at most 2·9ʳ exp(−mε²/32).

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 76 · EPUB c13.xhtml · [C26.cfSignEmbedding](C26.lean#L6056)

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

- Checked inside [C26.cfSignEmbedding / cut](C26.lean#L6070) · `(u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) : μ {ω | e/2 < |cfSketchEnergy (fun j ω => WithLp.toLp 2 (S j ω)) u ω - 1|} ≤ p`
- Checked inside [C26.cfSignEmbedding / h](C26.lean#L6073) · `:= cfSignUnitVector hm S meas coord rows law u hu (e/2) (by positivity) (by linarith)`
- Checked inside [C26.cfSignEmbedding / rate](C26.lean#L6075) · `: -(m:ℝ)*(e/2)^2/8 = -(m:ℝ)*e^2/32`

## Corollary 13.26 · A logarithmic row count.

With the preceding hypotheses and δ>0, if mε²/32≥r log 9+log(2/δ), the relative energy band fails with probability at most δ.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 76 · EPUB c13.xhtml · [C26.cfSignEmbeddingBudget](C26.lean#L6088)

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

- Checked inside [C26.cfSignEmbeddingBudget / ratio](C26.lean#L6109) · `: (9:ℝ)^k*(2/δ) ≤ Real.exp t`
- Checked inside [C26.cfSignEmbeddingBudget / expBudget](C26.lean#L6110) · `:= Real.exp_le_exp.mpr budget`
- Checked inside [C26.cfSignEmbeddingBudget / opp](C26.lean#L6115) · `: -(m:ℝ)*e^2/32 = -t`

## Corollary 13.27 · The eight-dimensional budget.

For a fixed eight-dimensional subspace, 3316 independent fair-sign rows suffice for tolerance one half and failure probability at most one sixteenth.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 76 · EPUB c13.xhtml · [C26.cfSign3316](C26.lean#L6133)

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

- Checked inside [C26.cfSign3316 / expGt](C26.lean#L6147) · `: (2:ℝ) < Real.exp (7/10)`
- Checked inside [C26.cfSign3316 / logTwo](C26.lean#L6151) · `: Real.log 2 < (7/10:ℝ)`
- Checked inside [C26.cfSign3316 / logNine](C26.lean#L6153) · `: Real.log 9 ≤ 4*Real.log 2`
- Checked inside [C26.cfSign3316 / h](C26.lean#L6154) · `: Real.log 9 ≤ Real.log ((2:ℝ)^4)`
- Checked inside [C26.cfSign3316 / log32](C26.lean#L6157) · `: Real.log ((2:ℝ)/(1/16)) = 5*Real.log 2`

## Lemma 13.28 · Count without enumerating arrays.

The number of sign arrays with exactly k agreements is the binomial coefficient choosing k out of m, times 2ᵐ. The conclusion includes k greater than m, when this count is zero.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 77 · EPUB c13.xhtml · [C26.cfAgreementCount](C26.lean#L6215)

```lean
theorem cfAgreementCount (m k : ℕ) :
    (Finset.univ.filter fun u : Fin m → Bool × Bool =>
      (cfAgreeing u).card = k).card = m.choose k * 2^m
```

- Checked inside [C26.cfAgreementCount / enc](C26.lean#L6220) · `: (Finset.univ.filter fun u : Fin m → Bool × Bool => (cfAgreeing u).card = k).card = (sets ×ˢ cols).card`

## Proposition 13.29 · The exact point mass.

Under the uniform law on all two-column sign arrays, the probability of k matches is the binomial coefficient choosing k out of m divided by 2ᵐ.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 77 · EPUB c13.xhtml · [C26.cfAgreementMass](C26.lean#L6235)

```lean
theorem cfAgreementMass (m k : ℕ) :
    (uniformOn (Set.univ : Set (Fin m → Bool × Bool))).real
      {u | (cfAgreeing u).card = k} = (m.choose k : ℝ) / 2^m
```

- Checked inside [C26.cfAgreementMass / eq](C26.lean#L6240) · `: (U : Set (Fin m → Bool × Bool)) ∩ {u | (cfAgreeing u).card = k} = (V : Set (Fin m → Bool × Bool))`
- Checked inside [C26.cfAgreementMass / ratio](C26.lean#L6244) · `: (uniformOn (U : Set (Fin m → Bool × Bool))).real {u | (cfAgreeing u).card = k} = (V.card : ℝ) / U.card`
- Checked inside [C26.cfAgreementMass / vs](C26.lean#L6250) · `: V.card = m.choose k * 2^m`
- Checked inside [C26.cfAgreementMass / us](C26.lean#L6251) · `: U.card = (2*2)^m`

## Lemma 13.30 · Separating the deterministic charge.

The total T is m(a−b)² + 4abk. This remains true if a or b is negative.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 78 · EPUB c13.xhtml · [C26.cfAgreementEnergy](C26.lean#L6276)

```lean
theorem cfAgreementEnergy {m : ℕ} (a b : ℝ) (u : Fin m → Bool × Bool) :
    cfTwoEnergy a b u =
      (m : ℝ)*(a-b)^2 + 4*a*b*((cfAgreeing u).card : ℝ)
```

- Checked inside [C26.cfAgreementEnergy / point](C26.lean#L6279) · `(p : Bool × Bool) : ((if p.1 then a else -a)+(if p.2 then b else -b))^2 = (a-b)^2+(if p.1 = p.2 then 4*a*b else 0)`

## Theorem 13.31 · An exact tie test.

Fix m, a and b. Some array has total energy equal to half of m(a²+b²) precisely when there is an integer k between zero and m inclusive satisfying 8abk = m(4ab−a²−b²).

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 78 · EPUB c13.xhtml · [C26.cfTieCriterion](C26.lean#L6296)

```lean
theorem cfTieCriterion (m : ℕ) (a b : ℝ) :
    (∃ u : Fin m → Bool × Bool,
      2 * cfTwoEnergy a b u = (m : ℝ)*(a^2+b^2)) ↔
    ∃ k : ℕ, k ≤ m ∧ 8*a*b*k = (m : ℝ)*(4*a*b-a^2-b^2)
```

- Checked inside [C26.cfTieCriterion / e](C26.lean#L6310) · `: cfAgreeing u = S`

## Exercise 13.32 · The missing atom. ★★★

For input (1,1) determine all row counts at which a tie can occur. Give its probability for twelve rows. Compare the mass with the difference between the two reported failure probabilities.

Checked inline · 13. Exponential accuracy from binary randomness · PDF code p. 78 · EPUB c13.xhtml · [C26.cfUnitPairBoundary](C26.lean#L6325)

```lean
theorem cfUnitPairBoundary (m : ℕ) :
    ((∃ u : Fin m → Bool × Bool,
      2 * cfTwoEnergy 1 1 u = (m : ℝ)*(1^2+1^2)) ↔ 4 ∣ m) ∧
    (uniformOn (Set.univ : Set (Fin 12 → Bool × Bool))).real
      {u | 2 * cfTwoEnergy 1 1 u = (12 : ℝ)*(1^2+1^2)} =
        299/4096 - 79/4096
```

- Checked inside [C26.cfUnitPairBoundary / e](C26.lean#L6335) · `: (m : ℝ) = 4*k`
- Checked inside [C26.cfUnitPairBoundary / eq](C26.lean#L6341) · `: {u : Fin 12 → Bool × Bool | 2 * cfTwoEnergy 1 1 u = (12 : ℝ)*(1^2+1^2)} = {u | (cfAgreeing u).card = 3}`
- Checked inside [C26.cfUnitPairBoundary / e](C26.lean#L6348) · `: ((cfAgreeing u).card : ℝ) = 3`

## Lemma 14.1 · Energy and inversion.

The two outputs of one unnormalized pair transformation have twice the incoming energy. Applying the operation a second time gives twice each original coordinate.

Checked inline · 14. Spread the mass before taking samples · PDF code p. 79 · EPUB c14.xhtml · [C26.cfPairStage](C26.lean#L6381)

```lean
theorem cfPairStage (a b : Int) :
    let p := cfButterfly a b
    p.1^2+p.2^2 = 2*(a^2+b^2) ∧
    cfButterfly p.1 p.2 = (2*a,2*b)
```


## Exercise 14.2 · Count additions exactly. ★★

For n equal to 2 raised to k, let C(k) count all the additions and subtractions performed by the complete recursion, with C(0) zero. Derive a closed formula and evaluate it for n equal to 1024.

Checked inline · 14. Spread the mass before taking samples · PDF code p. 79 · EPUB c14.xhtml · [C26.cfStageCost](C26.lean#L6401)

```lean
theorem cfStageCost (k : Nat) :
    cfStages k = k*2^k ∧ cfStages 10 = 10240
```


## Proposition 14.3 · From entries to a row.

If a row of r squared entries has each scaled entry bounded by B, its scaled row energy is at most rB. Thus a simultaneous entry event suffices for a row bound without further probability loss.

Checked inline · 14. Spread the mass before taking samples · PDF code p. 80 · EPUB c14.xhtml · [C26.cfMixedRow](C26.lean#L6423)

```lean
theorem cfMixedRow (xs : List Nat) (B r : Nat)
    (h : ∀ x ∈ xs, x ≤ B) (g : xs.length = r) :
    cfEnergy xs ≤ r*B
```


## Exercise 14.4 · An exactly flat family. ★★★

Take a subspace generated by r distinct coordinate axes. Compute every row energy of HₙDQ exactly for this Q, and compare with the all-ones input in the absence of D.

Checked inline · 14. Spread the mass before taking samples · PDF code p. 80 · EPUB c14.xhtml · [C26.cfPeak](C26.lean#L6441)

```lean
theorem cfPeak :
    cfEnergy [1,1,1,1,1,1,1,1] = cfEnergy [8,0,0,0,0,0,0,0] ∧
    1 < 8
```


## Lemma 14.5 · Control one mixed entry.

For n>0 let H be a flat real matrix of order n, so that every entry has square 1/n. Let Q have unit columns. For one row i and column j, the probability that nWᵢⱼ² exceeds a² is at most 2 exp(−a²/2) for a>0.

Checked inline · 14. Spread the mass before taking samples · PDF code p. 80 · EPUB c14.xhtml · [C26.cfMixEntryTail](C26.lean#L6475)

```lean
theorem cfMixEntryTail (hn : 0 < n) (i : Fin n) (j : Fin r)
    (a : ℝ) (ha : 0 < a) :
    μ.real {ω | a^2 < (n : ℝ) * (cfMixedEntry S H Q i j ω)^2}
      ≤ 2 * Real.exp (-(a^2) / 2)
```

- Checked inside [C26.cfMixEntryTail / npos](C26.lean#L6482) · `: (0 : ℝ) < n`
- Checked inside [C26.cfMixEntryTail / dsq](C26.lean#L6483) · `: d^2 = (n : ℝ)`
- Checked inside [C26.cfMixEntryTail / xsq](C26.lean#L6484) · `(k : Fin n) : (x k)^2 = (Q k j)^2`
- Checked inside [C26.cfMixEntryTail / xunit](C26.lean#L6487) · `: ∑ k, (x k)^2 = 1`
- Checked inside [C26.cfMixEntryTail / y_eq](C26.lean#L6491) · `(ω : Ω) : Y ω = d * cfMixedEntry S H Q i j ω`
- Checked inside [C26.cfMixEntryTail / y_sq](C26.lean#L6495) · `(ω : Ω) : (Y ω)^2 = (n : ℝ) * (cfMixedEntry S H Q i j ω)^2`
- Checked inside [C26.cfMixEntryTail / sub](C26.lean#L6500) · `: {ω | a^2 < (n : ℝ) * (cfMixedEntry S H Q i j ω)^2} ⊆ U ∪ L`
- Checked inside [C26.cfMixEntryTail / hU](C26.lean#L6506) · `: Y ω < a`
- Checked inside [C26.cfMixEntryTail / hL](C26.lean#L6507) · `: -a < Y ω`
- Checked inside [C26.cfMixEntryTail / habs](C26.lean#L6508) · `: |Y ω| < a`
- Checked inside [C26.cfMixEntryTail / hs](C26.lean#L6509) · `:= (sq_lt_sq₀ (abs_nonneg _) ha.le).2 habs`

## Proposition 14.6 · Control all entries on one draw.

In the model of Lemma 14.5 with r columns, the probability that at least one scaled square exceeds a² is at most 2nr exp(−a²/2).

Checked inline · 14. Spread the mass before taking samples · PDF code p. 81 · EPUB c14.xhtml · [C26.cfMixAllEntries](C26.lean#L6526)

```lean
theorem cfMixAllEntries (hn : 0 < n) (a : ℝ) (ha : 0 < a) :
    μ.real {ω | ∃ i j, a^2 < (n : ℝ) * (cfMixedEntry S H Q i j ω)^2}
      ≤ (2 * n * r : ℝ) * Real.exp (-(a^2) / 2)
```

- Checked inside [C26.cfMixAllEntries / eql](C26.lean#L6532) · `: {ω | ∃ i j, a^2 < (n : ℝ) * (cfMixedEntry S H Q i j ω)^2} = ⋃ p, E p`

## Theorem 14.7 · The largest mixed row.

If n,r>0 and 0<γ<1, the probability that any scaled row energy n∑ⱼWᵢⱼ² exceeds 2r log(2nr/γ) is at most γ.

Checked inline · 14. Spread the mass before taking samples · PDF code p. 81 · EPUB c14.xhtml · [C26.cfMixRowBudget](C26.lean#L6551)

```lean
theorem cfMixRowBudget (hn : 0 < n) (hr : 0 < r) (γ : ℝ) (hg : 0 < γ)
    (hg1 : γ < 1) :
    μ.real {ω | ∃ i, (2 * r : ℝ) * Real.log (2 * n * r / γ) <
      (n : ℝ) * ∑ j, (cfMixedEntry S H Q i j ω)^2} ≤ γ
```

- Checked inside [C26.cfMixRowBudget / npos](C26.lean#L6556) · `: (0 : ℝ) < n`
- Checked inside [C26.cfMixRowBudget / rpos](C26.lean#L6557) · `: (0 : ℝ) < r`
- Checked inside [C26.cfMixRowBudget / n1](C26.lean#L6558) · `: (1 : ℝ) ≤ n`
- Checked inside [C26.cfMixRowBudget / r1](C26.lean#L6559) · `: (1 : ℝ) ≤ r`
- Checked inside [C26.cfMixRowBudget / Npos](C26.lean#L6561) · `: 0 < N`
- Checked inside [C26.cfMixRowBudget / hN](C26.lean#L6562) · `: 1 < N / γ`
- Checked inside [C26.cfMixRowBudget / log_pos](C26.lean#L6569) · `:= Real.log_pos hN`
- Checked inside [C26.cfMixRowBudget / ha](C26.lean#L6570) · `: 0 < a`
- Checked inside [C26.cfMixRowBudget / ha_sq](C26.lean#L6571) · `: a^2 = 2 * Real.log (N / γ)`
- Checked inside [C26.cfMixRowBudget / sub](C26.lean#L6573) · `: {ω | ∃ i, (2 * r : ℝ) * Real.log (2 * n * r / γ) < (n : ℝ) * ∑ j, (cfMixedEntry S H Q i j ω)^2} ⊆ {ω | ∃ i j, a^2 < (n : ℝ) * (cfMixedEntry S H Q i j ω)^2}`
- Checked inside [C26.cfMixRowBudget / each](C26.lean#L6579) · `(j : Fin r) : (n : ℝ) * (cfMixedEntry S H Q i j ω)^2 ≤ a^2`
- Checked inside [C26.cfMixRowBudget / hsum](C26.lean#L6582) · `:= Finset.sum_le_sum (s := Finset.univ) (fun j _ => each j)`
- Checked inside [C26.cfMixRowBudget / Htail](C26.lean#L6590) · `:= cfMixAllEntries S meas ind law H Q flat unit hn a ha`
- Checked inside [C26.cfMixRowBudget / exp_eq](C26.lean#L6591) · `: Real.exp (-(a^2) / 2) = (N / γ)⁻¹`
- Checked inside [C26.cfMixRowBudget / exponent](C26.lean#L6592) · `: -(2 * Real.log (N / γ)) / 2 = -Real.log (N / γ)`

## Lemma 14.8 · The support of a fair sign.

A real random variable with the fair two-point law at 1 and −1 has square one almost surely.

Checked inline · 14. Spread the mass before taking samples · PDF code p. 82 · EPUB c14.xhtml · [C26.cfMixSignsSquare](C26.lean#L6618)

```lean
theorem cfMixSignsSquare {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (S : Ω → ℝ)
    (law : HasLaw S (bernoulliMeasure 1 (-1) cfFairHalf) μ) :
    ∀ᵐ ω ∂μ, (S ω)^2 = 1
```

- Checked inside [C26.cfMixSignsSquare / sq_meas](C26.lean#L6623) · `: Measurable (fun x : ℝ => x^2)`
- Checked inside [C26.cfMixSignsSquare / good](C26.lean#L6625) · `: MeasurableSet {x : ℝ | x^2 = 1}`

## Proposition 14.9 · Preserve all column inner products.

Let the columns of H be orthonormal and let every sign sₖ satisfy sₖ²=1. The column Gram matrix of H D Q is the column Gram matrix of Q. The claim holds for any real input matrix Q.

Checked inline · 14. Spread the mass before taking samples · PDF code p. 82 · EPUB c14.xhtml · [C26.cfMixGram](C26.lean#L6640)

```lean
theorem cfMixGram (H : Fin n → Fin n → ℝ) (Q : Fin n → Fin r → ℝ)
    (s : Fin n → ℝ) (sign : ∀ k, (s k)^2 = 1)
    (orth : ∀ a b : Fin n, ∑ i, H i a * H i b = if a = b then 1 else 0)
    (a b : Fin r) :
    let W := fun i j => ∑ k, H i k * (s k * Q k j)
    ∑ i, W i a * W i b = ∑ k, Q k a * Q k b
```

- Checked inside [C26.cfMixGram / diag](C26.lean#L6671) · `: (if k = k then (1 : ℝ) else 0) = 1`

## Corollary 14.10 · Isometry on the same random draw.

If every diagonal entry has the fair sign law and H has orthonormal columns, the mixed column Gram matrix equals the original one almost surely.

Checked inline · 14. Spread the mass before taking samples · PDF code p. 82 · EPUB c14.xhtml · [C26.cfMixGramAE](C26.lean#L6687)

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

- Checked inside [C26.cfMixGramAE / squares](C26.lean#L6696) · `: ∀ᵐ ω ∂μ, ∀ k, (S k ω)^2 = 1`

## Lemma 14.11 · The sum of squared readings.

If W has orthonormal columns, the sum of the squares of its readings on any real vector v equals the sum of the squares of the coordinates of v.

Checked inline · 14. Spread the mass before taking samples · PDF code p. 83 · EPUB c14.xhtml · [C26.cfSampleFrameEnergy](C26.lean#L6707)

```lean
theorem cfSampleFrameEnergy {n r : ℕ} (W : Fin n → Fin r → ℝ)
    (orth : ∀ a b : Fin r, ∑ i, W i a * W i b = if a = b then 1 else 0)
    (v : Fin r → ℝ) :
    ∑ i, (∑ j, W i j * v j)^2 = ∑ j, (v j)^2
```


## Proposition 14.12 · A deterministic cap.

Every row of a real matrix with orthonormal columns has squared length at most one.

Checked inline · 14. Spread the mass before taking samples · PDF code p. 83 · EPUB c14.xhtml · [C26.cfMixRowCap](C26.lean#L6746)

```lean
theorem cfMixRowCap (W : Fin n → Fin r → ℝ)
    (orth : ∀ a b : Fin r, ∑ i, W i a * W i b = if a = b then 1 else 0)
    (i : Fin n) : ∑ j, (W i j)^2 ≤ 1
```

- Checked inside [C26.cfMixRowCap / p_energy](C26.lean#L6753) · `: ∑ k, (p k)^2 = E`
- Checked inside [C26.cfMixRowCap / self](C26.lean#L6755) · `: p i = E`
- Checked inside [C26.cfMixRowCap / hsquare](C26.lean#L6757) · `: E^2 ≤ E`
- Checked inside [C26.cfMixRowCap / hE](C26.lean#L6765) · `: 1 < E`
- Checked inside [C26.cfMixRowCap / hmul](C26.lean#L6766) · `:= mul_pos (show 0 < E by linarith) (show 0 < E - 1 by linarith)`

## Corollary 14.13 · How much energy is available.

If W has r unit columns, the sum of the squared lengths of its rows is r.

Checked inline · 14. Spread the mass before taking samples · PDF code p. 83 · EPUB c14.xhtml · [C26.cfMixTotalEnergy](C26.lean#L6776)

```lean
theorem cfMixTotalEnergy (W : Fin n → Fin r → ℝ)
    (unit : ∀ j, ∑ i, (W i j)^2 = 1) :
    ∑ i, ∑ j, (W i j)^2 = (r : ℝ)
```


## Proposition 14.14 · Coordinate columns have constant row energy.

Let H have order n and every entry square 1/n. Select r distinct coordinate columns and multiply each selected column by a sign with square one. For every row the squared length is r/n.

Checked inline · 14. Spread the mass before taking samples · PDF code p. 83 · EPUB c14.xhtml · [C26.cfMixCoordinateFlat](C26.lean#L6789)

```lean
theorem cfMixCoordinateFlat (H : Fin n → Fin n → ℝ)
    (flat : ∀ i j, (H i j)^2 = 1 / (n : ℝ)) (pick : Fin r ↪ Fin n)
    (s : Fin n → ℝ) (sign : ∀ j, (s j)^2 = 1) (i : Fin n) :
    ∑ j, (H i (pick j) * s (pick j))^2 = (r : ℝ) / n
```


## Lemma 15.1 · A linear functional on a coarse net.

Suppose u,v are nonnegative reals and u−v≤u/2. Then u²≤4v². For a row reading, u is the row norm and v is the absolute reading in the chosen nearby direction.

Checked inline · 15. A complete transform followed by a short read · PDF code p. 84 · EPUB c15.xhtml · [C26.cfLinearNet](C26.lean#L6818)

```lean
theorem cfLinearNet (u v : ℝ) (hu : 0 ≤ u) (h : u-v ≤ u/2) :
    u^2 ≤ 4*v^2
```

- Checked inside [C26.cfLinearNet / hle](C26.lean#L6820) · `: u ≤ 2*v`
- Checked inside [C26.cfLinearNet / hsq](C26.lean#L6821) · `:= (sq_le_sq₀ hu (hu.trans hle)).2 hle`

## Exercise 15.2 · Catch a missing factor. ★

Let W have one column with four entries all equal to 1/2. For a positive number m of reads with replacement, compute the squared sketch norm on the unit coefficient 1, first with √(4/m) and then with √(1/m).

Checked inline · 15. A complete transform followed by a short read · PDF code p. 84 · EPUB c15.xhtml · [C26.cfNormalization](C26.lean#L6832)

```lean
theorem cfNormalization {m : ℕ} (hm : 0 < m) (pick : Fin m → Fin 4) :
    let row : Fin 4 → ℝ := fun _ => 1/2
    (∑ k, (Real.sqrt (4/(m:ℝ)) * row (pick k))^2) = 1 ∧
    (∑ k, (Real.sqrt (1/(m:ℝ)) * row (pick k))^2) = 1/4
```

- Checked inside [C26.cfNormalization / mh](C26.lean#L6836) · `: 0 < (m:ℝ)`
- Checked inside [C26.cfNormalization / constant](C26.lean#L6837) · `(c : ℝ) (hc : 0 ≤ c) : (∑ _k : Fin m, (Real.sqrt (c/(m:ℝ)) * (1/2))^2) = c/4`

## Proposition 15.3 · A conditional count.

Among q first-stage labels and t continuations per label, suppose h first-stage labels are bad. For each remaining label at most b of its continuations fail. The total count is at most ht+(q−h)b, which is at most ht+qb.

Checked inline · 15. A complete transform followed by a short read · PDF code p. 84 · EPUB c15.xhtml · [C26.cfConditional](C26.lean#L6852)

```lean
theorem cfConditional {q t : ℕ} (bad : Finset (Fin q)) (b : ℕ)
    (F : Fin q → Finset (Fin t)) (good : ∀ i ∉ bad, (F i).card ≤ b) :
    (∑ i, (F i).card) ≤ bad.card*t+(q-bad.card)*b ∧
      bad.card*t+(q-bad.card)*b ≤ bad.card*t+q*b
```

- Checked inside [C26.cfConditional / hsub](C26.lean#L6857) · `: bad ⊆ Finset.univ`
- Checked inside [C26.cfConditional / bad_sum](C26.lean#L6858) · `: (∑ i ∈ bad, (F i).card) ≤ bad.card*t`
- Checked inside [C26.cfConditional / good_sum](C26.lean#L6863) · `: (∑ i ∈ Finset.univ \ bad, (F i).card) ≤ (q-bad.card)*b`

## Exercise 15.4 · Compare two confidence budgets. ★

For γ=β=1/100 compute γ+(1−γ)β and compare it with 1/50.

Checked inline · 15. A complete transform followed by a short read · PDF code p. 84 · EPUB c15.xhtml · [C26.cfTwoFailures](C26.lean#L6883)

```lean
theorem cfTwoFailures :
    (1/100:ℝ)+(1-(1/100:ℝ))*(1/100:ℝ) = 199/10000 ∧
      (199/10000:ℝ) < 1/50
```


## Lemma 15.5 · The scale of the largest row.

If W has n>0 rows and r orthonormal columns, a row attains the maximum squared length. Write B for n times this maximum. Then r≤B≤n.

Checked inline · 15. A complete transform followed by a short read · PDF code p. 85 · EPUB c15.xhtml · [C26.cfSampleMaximumNormalizedRow](C26.lean#L6900)

```lean
theorem cfSampleMaximumNormalizedRow {n r : ℕ} (hn : 0 < n)
    (W : Fin n → Fin r → ℝ)
    (orth : ∀ a b : Fin r, ∑ i, W i a * W i b = if a = b then 1 else 0)
      :
    ∃ i : Fin n, (∀ k : Fin n, (∑ j, (W k j)^2) ≤ ∑ j, (W i j)^2) ∧
      (r:ℝ) ≤ (n:ℝ)*∑ j, (W i j)^2 ∧ (n:ℝ)*∑ j, (W i j)^2 ≤ n
```

- Checked inside [C26.cfSampleMaximumNormalizedRow / nonempty](C26.lean#L6907) · `: (Finset.univ : Finset (Fin n)).Nonempty`
- Checked inside [C26.cfSampleMaximumNormalizedRow / columns](C26.lean#L6912) · `(j : Fin r) : ∑ i, (W i j)^2 = 1`
- Checked inside [C26.cfSampleMaximumNormalizedRow / cap](C26.lean#L6918) · `:= C26.cfMixRowCap W orth i`

## Corollary 15.6 · A half-net of controlled size.

In an r-dimensional real normed space a half-net on the unit sphere exists with at most 5ʳ members.

Checked inline · 15. A complete transform followed by a short read · PDF code p. 85 · EPUB c15.xhtml · [C26.cfHalfNet](C26.lean#L6935)

```lean
theorem cfHalfNet :
    ∃ s : Finset E, s.card ≤ 5 ^ finrank ℝ E ∧
      (∀ x ∈ s, ‖x‖ = 1) ∧
      ∀ x : E, ‖x‖ = 1 → ∃ y ∈ s, dist x y ≤ 1/2
```


## Lemma 15.7 · A nearby unit vector.

If x and y are unit vectors in a real inner-product space and d(x,y)≤1/2, then ⟨x,y⟩≥7/8.

Checked inline · 15. A complete transform followed by a short read · PDF code p. 85 · EPUB c15.xhtml · [C26.cfSampleUnitInner](C26.lean#L6956)

```lean
theorem cfSampleUnitInner (x y : F) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (near : dist x y ≤ 1/2) : 7/8 ≤ ⟪x,y⟫_ℝ
```

- Checked inside [C26.cfSampleUnitInner / h](C26.lean#L6958) · `:= norm_sub_sq_real x y`
- Checked inside [C26.cfSampleUnitInner / hsq](C26.lean#L6961) · `:= (sq_le_sq₀ (norm_nonneg (x-y)) (by norm_num)).2 near`

## Proposition 15.8 · Capture a row by one reading.

For each nonzero vector w and each half-net on the unit sphere, a member y has 49‖w‖²≤64⟨w,y⟩².

Checked inline · 15. A complete transform followed by a short read · PDF code p. 85 · EPUB c15.xhtml · [C26.cfSampleHalfCapture](C26.lean#L6970)

```lean
theorem cfSampleHalfCapture (v : F) (hv : v ≠ 0) (s : Finset F)
    (unit : ∀ y ∈ s, ‖y‖ = 1)
    (cover : ∀ x : F, ‖x‖ = 1 → ∃ y ∈ s, dist x y ≤ 1/2) :
    ∃ y ∈ s, 49 * ‖v‖^2 ≤ 64 * ⟪v,y⟫_ℝ^2
```

- Checked inside [C26.cfSampleHalfCapture / hx](C26.lean#L6975) · `: ‖x‖ = 1`
- Checked inside [C26.cfSampleHalfCapture / h](C26.lean#L6978) · `:= cfSampleUnitInner x y hx (unit y hy) hxy`
- Checked inside [C26.cfSampleHalfCapture / scale](C26.lean#L6979) · `: ‖v‖ • x = v`
- Checked inside [C26.cfSampleHalfCapture / inner_scale](C26.lean#L6980) · `: ⟪v,y⟫_ℝ = ‖v‖ * ⟪x,y⟫_ℝ`
- Checked inside [C26.cfSampleHalfCapture / lower](C26.lean#L6984) · `: (7/8)*‖v‖ ≤ ‖v‖ * ⟪x,y⟫_ℝ`
- Checked inside [C26.cfSampleHalfCapture / left_nonneg](C26.lean#L6987) · `: 0 ≤ (7/8:ℝ)*‖v‖`
- Checked inside [C26.cfSampleHalfCapture / hs](C26.lean#L6988) · `:= (sq_le_sq₀ left_nonneg (left_nonneg.trans lower)).2 lower`

## Example 15.9 · Equality for a pair.

In five dimensions there are two unit vectors at distance 1/2 whose inner product is 7/8.

Checked inline · 15. A complete transform followed by a short read · PDF code p. 85 · EPUB c15.xhtml · [C26.cfSampleHalfCaptureSharp](C26.lean#L6997)

```lean
theorem cfSampleHalfCaptureSharp :
    ∃ x y : EuclideanSpace ℝ (Fin 5),
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ dist x y = 1/2 ∧ ⟪x,y⟫_ℝ = 7/8
```

- Checked inside [C26.cfSampleHalfCaptureSharp / hx](C26.lean#L7006) · `: ‖x‖ = 1`
- Checked inside [C26.cfSampleHalfCaptureSharp / hy](C26.lean#L7010) · `: ‖y‖ = 1`
- Checked inside [C26.cfSampleHalfCaptureSharp / hin](C26.lean#L7014) · `: ⟪x,y⟫_ℝ = 7/8`

## Theorem 15.10 · A directional bound for all mixed rows.

Let n>0. Let H be flat with entry squares 1/n, let Q have r orthonormal columns, and form W=HDQ with the independent fair signs of Chapter 14. For 0<γ<1 the probability that some scaled row energy exceeds (128/49)log(2n5ʳ/γ) is at most γ.

Checked inline · 15. A complete transform followed by a short read · PDF code p. 86 · EPUB c15.xhtml · [C26.cfSampleMixedRowsHalfnet](C26.lean#L7038)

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

- Checked inside [C26.cfSampleMixedRowsHalfnet / prob](C26.lean#L7053) · `: IsProbabilityMeasure μ`
- Checked inside [C26.cfSampleMixedRowsHalfnet / card](C26.lean#L7056) · `: s.card ≤ 5^r`
- Checked inside [C26.cfSampleMixedRowsHalfnet / n1](C26.lean#L7058) · `: (1:ℝ) ≤ n`
- Checked inside [C26.cfSampleMixedRowsHalfnet / p1](C26.lean#L7059) · `: (1:ℝ) ≤ 5^r`
- Checked inside [C26.cfSampleMixedRowsHalfnet / hD](C26.lean#L7060) · `: 1 < D/γ`
- Checked inside [C26.cfSampleMixedRowsHalfnet / d2](C26.lean#L7062) · `: (2:ℝ) ≤ D`
- Checked inside [C26.cfSampleMixedRowsHalfnet / logpos](C26.lean#L7066) · `:= Real.log_pos hD`
- Checked inside [C26.cfSampleMixedRowsHalfnet / a0](C26.lean#L7068) · `: 0 < a`
- Checked inside [C26.cfSampleMixedRowsHalfnet / asq](C26.lean#L7069) · `: a^2 = 2 * Real.log (D/γ)`
- Checked inside [C26.cfSampleMixedRowsHalfnet / reading](C26.lean#L7073) · `(x i y) : ⟪w x i,y⟫_ℝ = C26.cfMixedEntry S H (coeff y) i 0 x`
- Checked inside [C26.cfSampleMixedRowsHalfnet / each](C26.lean#L7088) · `(i) (y) (hy : y ∈ s) : μ.real (A i y) ≤ 2*Real.exp (-(a^2)/2)`
- Checked inside [C26.cfSampleMixedRowsHalfnet / single](C26.lean#L7090) · `(_ : Fin 1) : ∑ k, (coeff y k 0)^2 = 1`
- Checked inside [C26.cfSampleMixedRowsHalfnet / h](C26.lean#L7094) · `:= C26.cfMixEntryTail S sm si sl H (coeff y) flat single hn i 0 a a0`
- Checked inside [C26.cfSampleMixedRowsHalfnet / sub](C26.lean#L7097) · `: {x | ∃ i, (128/49:ℝ)*Real.log (2*n*5^r/γ) < (n:ℝ) * ∑ j, (C26.cfMixedEntry S H Q i j x)^2} ⊆ ⋃ i, ⋃ y ∈ s, A i y`
- Checked inside [C26.cfSampleMixedRowsHalfnet / energy](C26.lean#L7103) · `: ‖w x i‖^2 = ∑ j, (C26.cfMixedEntry S H Q i j x)^2`
- Checked inside [C26.cfSampleMixedRowsHalfnet / wn](C26.lean#L7110) · `: w x i ≠ 0`
- Checked inside [C26.cfSampleMixedRowsHalfnet / h](C26.lean#L7115) · `:= mul_le_mul_of_nonneg_left hyn (Nat.cast_nonneg n : (0:ℝ) ≤ n)`
- Checked inside [C26.cfSampleMixedRowsHalfnet / exp_eq](C26.lean#L7120) · `: Real.exp (-(a^2)/2) = (D/γ)⁻¹`
- Checked inside [C26.cfSampleMixedRowsHalfnet / castcard](C26.lean#L7136) · `: (s.card:ℝ) ≤ (5:ℝ)^r`
- Checked inside [C26.cfSampleMixedRowsHalfnet / Dne](C26.lean#L7142) · `: D ≠ 0`

## Lemma 15.11 · Integrate a uniform row index.

For a uniformly distributed index I among n labels, the expectation of any real reading f(I) is the sum of the n readings divided by n. The formal identity also uses zero for both sides under the zero measure at n=0.

Checked inline · 15. A complete transform followed by a short read · PDF code p. 87 · EPUB c15.xhtml · [C26.cfSampleUniformAverage](C26.lean#L7157)

```lean
theorem cfSampleUniformAverage {n : ℕ}
    (I : Ω → Fin n) (law : HasLaw I (uniformOn Set.univ) μ)
    (f : Fin n → ℝ) :
    (∫ ω, f (I ω) ∂μ) = (∑ i, f i) / (n:ℝ)
```

- Checked inside [C26.cfSampleUniformAverage / fmeas](C26.lean#L7161) · `: Measurable f`
- Checked inside [C26.cfSampleUniformAverage / law_eq](C26.lean#L7162) · `: (uniformOn (Set.univ : Set (Fin n))) = (n:ENNReal)⁻¹ • Measure.count`

## Lemma 15.12 · The sample scale.

For m reads fₖ, the sum of the squares of √(n/m)fₖ equals the sum of n fₖ² divided by m. Here n and m are nonnegative integers, and at m=0 the empty sum is zero.

Checked inline · 15. A complete transform followed by a short read · PDF code p. 87 · EPUB c15.xhtml · [C26.cfSampleNormalizedSampleEnergy](C26.lean#L7178)

```lean
theorem cfSampleNormalizedSampleEnergy {n m : ℕ}
    (f : Fin m → ℝ) :
    ∑ k, (Real.sqrt ((n:ℝ)/m) * f k)^2 =
      (∑ k, (n:ℝ)*(f k)^2)/(m:ℝ)
```


## Lemma 15.13 · A bounded exponential chord.

For B>0, 0≤y≤B and real s, exp(sy/B)≤1+(exp(s)−1)y/B.

Checked inline · 15. A complete transform followed by a short read · PDF code p. 87 · EPUB c15.xhtml · [C26.cfSampleChord](C26.lean#L7194)

```lean
theorem cfSampleChord (B : ℝ) (hB : 0 < B) (s y : ℝ)
    (hy : 0 ≤ y) (hyB : y ≤ B) :
    Real.exp (s*y/B) ≤ 1 + (Real.exp s - 1)/B*y
```

- Checked inside [C26.cfSampleChord / hu](C26.lean#L7198) · `: 0 ≤ u`
- Checked inside [C26.cfSampleChord / huv](C26.lean#L7199) · `: u ≤ 1`
- Checked inside [C26.cfSampleChord / h](C26.lean#L7200) · `:= convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ s) (show 0 ≤ 1-u by linarith) hu (show 1-u+u = 1 by ring)`

## Proposition 15.14 · One bounded reading.

If Y is measurable, lies between zero and B almost surely with B>0, and has expectation one on a probability space, then exp(sY/B) is integrable and its expectation is at most exp((exp(s)−1)/B) for every real s.

Checked inline · 15. A complete transform followed by a short read · PDF code p. 88 · EPUB c15.xhtml · [C26.cfSampleBoundedMgf](C26.lean#L7221)

```lean
theorem cfSampleBoundedMgf [IsProbabilityMeasure μ] (B : ℝ) (hB : 0 <
  B)
    (Y : Ω → ℝ) (meas : Measurable Y)
    (aeb : ∀ᵐ ω ∂μ, 0 ≤ Y ω ∧ Y ω ≤ B)
    (mean : ∫ ω, Y ω ∂μ = 1) (s : ℝ) :
    Integrable (fun ω => Real.exp (s*Y ω/B)) μ ∧
      (∫ ω, Real.exp (s*Y ω/B) ∂μ) ≤ Real.exp ((Real.exp s-1)/B)
```

- Checked inside [C26.cfSampleBoundedMgf / Fmeas](C26.lean#L7230) · `: Measurable F`
- Checked inside [C26.cfSampleBoundedMgf / intY](C26.lean#L7233) · `: Integrable Y μ`
- Checked inside [C26.cfSampleBoundedMgf / intF](C26.lean#L7238) · `: Integrable F μ`
- Checked inside [C26.cfSampleBoundedMgf / b](C26.lean#L7241) · `:= cfSampleChord B hB s (Y ω) hw.1 hw.2`
- Checked inside [C26.cfSampleBoundedMgf / u0](C26.lean#L7242) · `: 0 ≤ Y ω/B`
- Checked inside [C26.cfSampleBoundedMgf / u1](C26.lean#L7243) · `: Y ω/B ≤ 1`
- Checked inside [C26.cfSampleBoundedMgf / p](C26.lean#L7244) · `:= mul_le_mul_of_nonneg_right u1 (Real.exp_pos s).le`
- Checked inside [C26.cfSampleBoundedMgf / intc](C26.lean#L7251) · `: Integrable (fun ω => c*Y ω) μ`

## Proposition 15.15 · Independent readings.

For m independent measurable readings satisfying the preceding range and mean assumptions with the same B, the exponential tilt of their sum at s/B is integrable and has expectation at most exp(m(exp(s)−1)/B).

Checked inline · 15. A complete transform followed by a short read · PDF code p. 88 · EPUB c15.xhtml · [C26.cfSampleBoundedSumMgf](C26.lean#L7270)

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

- Checked inside [C26.cfSampleBoundedSumMgf / prob](C26.lean#L7278) · `: IsProbabilityMeasure μ`
- Checked inside [C26.cfSampleBoundedSumMgf / one](C26.lean#L7280) · `(i : Fin m)`
- Checked inside [C26.cfSampleBoundedSumMgf / integral](C26.lean#L7282) · `(i : Fin m) : Integrable (fun ω => Real.exp ((s/B)*Y i ω)) μ`
- Checked inside [C26.cfSampleBoundedSumMgf / bound](C26.lean#L7286) · `(u : Finset (Fin m)) : (∏ i ∈ u, mgf (Y i) μ (s/B)) ≤ ∏ _ ∈ u, Real.exp cap`
- Checked inside [C26.cfSampleBoundedSumMgf / single](C26.lean#L7293) · `: mgf (Y i) μ (s/B) ≤ Real.exp cap`

## Lemma 15.16 · The logarithmic tilt maximizes the rate.

For d>−1, the rate s(1+d)−(exp(s)−1) is at most (1+d)log(1+d)−d, attained when s=log(1+d).

Checked inline · 15. A complete transform followed by a short read · PDF code p. 88 · EPUB c15.xhtml · [C26.cfSampleLogTilt](C26.lean#L7308)

```lean
theorem cfSampleLogTilt (d : ℝ) (hd : -1 < d) (s : ℝ) :
    s*(1+d)-(Real.exp s-1) ≤ (1+d)*Real.log (1+d)-d ∧
      Real.log (1+d)*(1+d)-(Real.exp (Real.log (1+d))-1) =
        (1+d)*Real.log (1+d)-d
```

- Checked inside [C26.cfSampleLogTilt / hp](C26.lean#L7312) · `: 0 < 1+d`
- Checked inside [C26.cfSampleLogTilt / et](C26.lean#L7314) · `: Real.exp t = 1+d`
- Checked inside [C26.cfSampleLogTilt / h](C26.lean#L7315) · `:= mul_le_mul_of_nonneg_left (Real.add_one_le_exp (s-t)) (Real.exp_pos t).le`

## Lemma 15.17 · A lower bound for log(1+d).

If 0≤d≤1, then log(1+d)≥d/2.

Checked inline · 15. A complete transform followed by a short read · PDF code p. 89 · EPUB c15.xhtml · [C26.cfSampleLogOnePlusLower](C26.lean#L7335)

```lean
theorem cfSampleLogOnePlusLower (d : ℝ) (d0 : 0 ≤ d) (d1 : d ≤ 1) :
    d/2 ≤ Real.log (1+d)
```

- Checked inside [C26.cfSampleLogOnePlusLower / xpos](C26.lean#L7337) · `: 0 < 1+d`
- Checked inside [C26.cfSampleLogOnePlusLower / hinv](C26.lean#L7338) · `:= Real.log_le_sub_one_of_pos (inv_pos.mpr xpos)`
- Checked inside [C26.cfSampleLogOnePlusLower / bound](C26.lean#L7340) · `: d/2 ≤ d/(1+d)`
- Checked inside [C26.cfSampleLogOnePlusLower / eq](C26.lean#L7343) · `: d/(1+d) = 1-(1+d)⁻¹`

## Lemma 15.18 · Differentiate the logarithmic rate.

For d>−1 the derivative of the function t ↦ (1+t)log(1+t)−t at d is log(1+d).

Checked inline · 15. A complete transform followed by a short read · PDF code p. 89 · EPUB c15.xhtml · [C26.cfSampleLogRateDeriv](C26.lean#L7355)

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

- Checked inside [C26.cfSampleLogRateDeriv / l](C26.lean#L7358) · `: HasDerivAt (fun t : ℝ => 1+t) 1 d`
- Checked inside [C26.cfSampleLogRateDeriv / logD](C26.lean#L7360) · `:= (Real.hasDerivAt_log hd.ne').comp d l`
- Checked inside [C26.cfSampleLogRateDeriv / h](C26.lean#L7361) · `:= (l.mul logD).sub (hasDerivAt_id d)`
- Checked inside [C26.cfSampleLogRateDeriv / eq](C26.lean#L7362) · `: Real.log (1+d) + (1+d)*(1+d)⁻¹ - 1 = Real.log (1+d)`
- Checked inside [C26.cfSampleLogRateDeriv / form](C26.lean#L7364) · `: (fun t : ℝ => (1+t)*Real.log (1+t)-t) = (fun t : ℝ => 1+t) * (Real.log ∘ fun t : ℝ => 1+t) - id`

## Lemma 15.19 · Differentiate the quadratic comparison.

The derivative of t ↦ t²/4 at d equals d/2.

Checked inline · 15. A complete transform followed by a short read · PDF code p. 89 · EPUB c15.xhtml · [C26.cfSampleSquareQuarterDeriv](C26.lean#L7377)

```lean
theorem cfSampleSquareQuarterDeriv (d : ℝ) :
    HasDerivAt (fun t : ℝ => t^2/4) (d/2) d
```

- Checked inside [C26.cfSampleSquareQuarterDeriv / h](C26.lean#L7379) · `:= ((hasDerivAt_id d).pow 2).div_const 4`
- Checked inside [C26.cfSampleSquareQuarterDeriv / eq](C26.lean#L7380) · `: (2:ℝ)*d/4 = d/2`

## Corollary 15.20 · The upper logarithmic rate.

For 0≤a≤1, the expression (1+a)log(1+a)−a is at least a²/4.

Checked inline · 15. A complete transform followed by a short read · PDF code p. 89 · EPUB c15.xhtml · [C26.cfSampleLogUpperRate](C26.lean#L7389)

```lean
theorem cfSampleLogUpperRate (a : ℝ) (a0 : 0 ≤ a) (a1 : a ≤ 1) :
    a^2/4 ≤ (1+a)*Real.log (1+a)-a
```

- Checked inside [C26.cfSampleLogUpperRate / fd](C26.lean#L7392) · `(t : ℝ) (ht : t ∈ Icc 0 a) : HasDerivAt f (Real.log (1+t)-t/2) t`
- Checked inside [C26.cfSampleLogUpperRate / diff](C26.lean#L7396) · `: DifferentiableOn ℝ f (Icc 0 a)`
- Checked inside [C26.cfSampleLogUpperRate / mono](C26.lean#L7398) · `:= monotoneOn_of_deriv_nonneg (convex_Icc 0 a) diff.continuousOn (diff.mono interior_subset) (by intro t ht have h : t ∈ Icc 0 a := interior_subset ht rw [(fd t h).deriv] exact sub_nonneg.2 (cfSampleLogOnePlusLower t h.1 (h.2.trans a1)))`
- Checked inside [C26.cfSampleLogUpperRate / h](C26.lean#L7401) · `: t ∈ Icc 0 a`
- Checked inside [C26.cfSampleLogUpperRate / h](C26.lean#L7405) · `:= mono (left_mem_Icc.2 a0) (right_mem_Icc.2 a0) a0`
- Checked inside [C26.cfSampleLogUpperRate / zero](C26.lean#L7406) · `: f 0 = 0`

## Corollary 15.21 · The lower logarithmic rate.

For 0≤a<1, the expression (1−a)log(1−a)+a is at least a²/4.

Checked inline · 15. A complete transform followed by a short read · PDF code p. 89 · EPUB c15.xhtml · [C26.cfSampleLogLowerRate](C26.lean#L7416)

```lean
theorem cfSampleLogLowerRate (a : ℝ) (a0 : 0 ≤ a) (a1 : a < 1) :
    a^2/4 ≤ (1-a)*Real.log (1-a)+a
```

- Checked inside [C26.cfSampleLogLowerRate / pos](C26.lean#L7419) · `(t : ℝ) (ht : t ∈ Icc 0 a) : 0 < 1-t`
- Checked inside [C26.cfSampleLogLowerRate / fd](C26.lean#L7420) · `(t : ℝ) (ht : t ∈ Icc 0 a) : HasDerivAt f (-Real.log (1-t)-t/2) t`
- Checked inside [C26.cfSampleLogLowerRate / hpos](C26.lean#L7422) · `: 0 < 1 + -t`
- Checked inside [C26.cfSampleLogLowerRate / D](C26.lean#L7423) · `:= (cfSampleLogRateDeriv (-t) hpos).comp t (hasDerivAt_id t).neg`
- Checked inside [C26.cfSampleLogLowerRate / diff](C26.lean#L7429) · `: DifferentiableOn ℝ f (Icc 0 a)`
- Checked inside [C26.cfSampleLogLowerRate / mono](C26.lean#L7431) · `:= monotoneOn_of_deriv_nonneg (convex_Icc 0 a) diff.continuousOn (diff.mono interior_subset) (by intro t ht have h : t ∈ Icc 0 a := interior_subset ht rw [(fd t h).deriv] linarith [Real.log_le_sub_one_of_pos (pos t h), h.1])`
- Checked inside [C26.cfSampleLogLowerRate / h](C26.lean#L7434) · `: t ∈ Icc 0 a`
- Checked inside [C26.cfSampleLogLowerRate / h](C26.lean#L7437) · `:= mono (left_mem_Icc.2 a0) (right_mem_Icc.2 a0) a0`
- Checked inside [C26.cfSampleLogLowerRate / zero](C26.lean#L7438) · `: f 0 = 0`

## Lemma 15.22 · A polynomial bound for the fixed tilt.

For −1≤d≤1 we have exp(d/2)≤1+d/2+d²/4.

Checked inline · 15. A complete transform followed by a short read · PDF code p. 90 · EPUB c15.xhtml · [C26.cfSampleTiltPolynomial](C26.lean#L7448)

```lean
theorem cfSampleTiltPolynomial (d : ℝ) (lo : -1 ≤ d) (hi : d ≤ 1) :
    Real.exp (d/2) ≤ 1+d/2+d^2/4
```

- Checked inside [C26.cfSampleTiltPolynomial / hP](C26.lean#L7451) · `: 0 ≤ P`
- Checked inside [C26.cfSampleTiltPolynomial / base](C26.lean#L7452) · `: 0 ≤ 1-d/6`
- Checked inside [C26.cfSampleTiltPolynomial / tangent](C26.lean#L7453) · `: 1-d/6 ≤ Real.exp (-d/6)`
- Checked inside [C26.cfSampleTiltPolynomial / cube](C26.lean#L7455) · `:= pow_le_pow_left₀ base tangent 3`
- Checked inside [C26.cfSampleTiltPolynomial / scale](C26.lean#L7457) · `: (3:ℕ) * (-d/6) = -(d/2)`
- Checked inside [C26.cfSampleTiltPolynomial / hu](C26.lean#L7460) · `: 0 ≤ u`
- Checked inside [C26.cfSampleTiltPolynomial / identity](C26.lean#L7461) · `: P * (1-d/6)^3 - 1 = d^2 * (11+47*u+13*u^2+u^3)/864`
- Checked inside [C26.cfSampleTiltPolynomial / nonneg](C26.lean#L7465) · `: 0 ≤ d^2 * (11+47*u+13*u^2+u^3)/864`
- Checked inside [C26.cfSampleTiltPolynomial / lower](C26.lean#L7466) · `: 1 ≤ P * (1-d/6)^3`
- Checked inside [C26.cfSampleTiltPolynomial / h](C26.lean#L7467) · `:= lower.trans (mul_le_mul_of_nonneg_left cube hP)`

## Corollary 15.23 · The rate at the fixed tilt.

For −1≤d≤1, putting s=d/2 gives s(1+d)−(exp(s)−1)≥d²/4.

Checked inline · 15. A complete transform followed by a short read · PDF code p. 90 · EPUB c15.xhtml · [C26.cfSampleTiltRate](C26.lean#L7477)

```lean
theorem cfSampleTiltRate (d : ℝ) (lo : -1 ≤ d) (hi : d ≤ 1) :
    d^2/4 ≤ d/2*(1+d)-(Real.exp (d/2)-1)
```


## Theorem 15.24 · Both inclusive tails.

If m independent measurable readings lie almost surely between zero and B, with B>0 and each of mean one, then for 0<a<1 each of the events ∑Yᵢ≥m(1+a) and ∑Yᵢ≤m(1−a) has probability at most exp(−ma²/(4B)).

Checked inline · 15. A complete transform followed by a short read · PDF code p. 90 · EPUB c15.xhtml · [C26.cfSampleBoundedSumTails](C26.lean#L7493)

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

- Checked inside [C26.cfSampleBoundedSumTails / prob](C26.lean#L7503) · `: IsProbabilityMeasure μ`
- Checked inside [C26.cfSampleBoundedSumTails / eval](C26.lean#L7504) · `(ω : Ω) : (∑ i, Y i) ω = ∑ i, Y i ω`
- Checked inside [C26.cfSampleBoundedSumTails / exp_bound](C26.lean#L7506) · `(d : ℝ) (lo : -1 ≤ d) (hi : d ≤ 1) : Real.exp (-(d/2/B)*((m:ℝ)*(1+d))) * Real.exp ((m:ℝ)*((Real.exp (d/2)-1)/B)) ≤ Real.exp (-(m:ℝ)*d^2/(4*B))`
- Checked inside [C26.cfSampleBoundedSumTails / factor](C26.lean#L7512) · `: 0 ≤ (m:ℝ)/B`
- Checked inside [C26.cfSampleBoundedSumTails / h](C26.lean#L7513) · `:= mul_le_mul_of_nonneg_left (cfSampleTiltRate d lo hi) factor`
- Checked inside [C26.cfSampleBoundedSumTails / pos](C26.lean#L7523) · `: 0 ≤ ε/2/B`
- Checked inside [C26.cfSampleBoundedSumTails / neg](C26.lean#L7529) · `: -ε/2/B ≤ 0`
- Checked inside [C26.cfSampleBoundedSumTails / bound](C26.lean#L7533) · `:= (measure_le_le_exp_mul_mgf ((m:ℝ)*(1-ε)) neg int).trans (mul_le_mul_of_nonneg_left cap (Real.exp_pos _).le)`

## Theorem 15.25 · Uniform reads of a fixed frame.

Fix n,m>0 and a matrix W with orthonormal columns and scaled row energies at most B>0. Draw m independent uniform rows with replacement. For a unit coefficient vector and 0<a<1, the probability of absolute squared sketch error at least a is at most 2 exp(−ma²/(4B)). The sketch scales each read by √(n/m).

Checked inline · 15. A complete transform followed by a short read · PDF code p. 91 · EPUB c15.xhtml · [C26.cfSampleFixedSamplingTails](C26.lean#L7545)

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

- Checked inside [C26.cfSampleFixedSamplingTails / prob](C26.lean#L7558) · `: IsProbabilityMeasure μ`
- Checked inside [C26.cfSampleFixedSamplingTails / gmeas](C26.lean#L7561) · `: Measurable g`
- Checked inside [C26.cfSampleFixedSamplingTails / mx](C26.lean#L7562) · `: ∀ k, Measurable (X k)`
- Checked inside [C26.cfSampleFixedSamplingTails / ix](C26.lean#L7563) · `: iIndepFun X μ`
- Checked inside [C26.cfSampleFixedSamplingTails / bounds](C26.lean#L7564) · `(k : Fin m) : ∀ᵐ ω ∂μ, 0 ≤ X k ω ∧ X k ω ≤ B`
- Checked inside [C26.cfSampleFixedSamplingTails / c](C26.lean#L7567) · `:= Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (W (I k ω)) z`
- Checked inside [C26.cfSampleFixedSamplingTails / avg](C26.lean#L7572) · `(k : Fin m) : (∫ ω, X k ω ∂μ) = 1`
- Checked inside [C26.cfSampleFixedSamplingTails / npos](C26.lean#L7573) · `: (0:ℝ) < n`
- Checked inside [C26.cfSampleFixedSamplingTails / mpos](C26.lean#L7582) · `: (0:ℝ) < m`
- Checked inside [C26.cfSampleFixedSamplingTails / sub](C26.lean#L7585) · `: {ω | ε ≤ |(∑ k, (Real.sqrt ((n:ℝ)/m) * (∑ j, W (I k ω) j * z j))^2) - 1|} ⊆ U ∪ L`

## Theorem 15.26 · One sample for every coefficient vector.

Under the fixed-frame model with n,m>0, bound B>0 and 0<ε<1, the probability that any vector violates the closed relative squared-energy band is at most 2·9ʳ exp(−mε²/(16B)).

Checked inline · 15. A complete transform followed by a short read · PDF code p. 91 · EPUB c15.xhtml · [C26.cfSampleFixedSamplingUniform](C26.lean#L7612)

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

- Checked inside [C26.cfSampleFixedSamplingUniform / prob](C26.lean#L7627) · `: IsProbabilityMeasure μ`
- Checked inside [C26.cfSampleFixedSamplingUniform / energy](C26.lean#L7630) · `(u : EuclideanSpace ℝ (Fin r)) (ω : Ω) : C26.cfSketchEnergy row u ω = ∑ k, (Real.sqrt ((n:ℝ)/m) * (∑ j, W (I k ω) j * u j))^2`
- Checked inside [C26.cfSampleFixedSamplingUniform / reading](C26.lean#L7637) · `: innerSL ℝ u (row k ω) = Real.sqrt (n:ℝ) * ∑ j, W (I k ω) j * u j`
- Checked inside [C26.cfSampleFixedSamplingUniform / cut](C26.lean#L7646) · `(u : EuclideanSpace ℝ (Fin r)) (h : ‖u‖ = 1) : μ {ω | ε/2 < |C26.cfSketchEnergy row u ω - 1|} ≤ P`
- Checked inside [C26.cfSampleFixedSamplingUniform / unit](C26.lean#L7648) · `: ∑ j, (u j)^2 = 1`
- Checked inside [C26.cfSampleFixedSamplingUniform / tail](C26.lean#L7650) · `:= cfSampleFixedSamplingTails hn hm B hB W orth rows I meas ind law (fun j => u j) unit (ε/2) (by positivity) (by linarith)`
- Checked inside [C26.cfSampleFixedSamplingUniform / sub](C26.lean#L7655) · `: {ω | ε/2 < |C26.cfSketchEnergy row u ω - 1|} ⊆ D`
- Checked inside [C26.cfSampleFixedSamplingUniform / rate](C26.lean#L7661) · `: -(m:ℝ)*(ε/2)^2/(4*B) = -(m:ℝ)*ε^2/(16*B)`
- Checked inside [C26.cfSampleFixedSamplingUniform / q](C26.lean#L7666) · `:= C26.cfQuarterNetTransfer (μ := μ) (LinearIsometry.id : EuclideanSpace ℝ (Fin r) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r)) row ε P cut`

## Lemma 15.27 · Translate a tail bound into a row budget.

For β>0, if t≥r log 9+log(2/β), then 2·9ʳ exp(−t)≤β.

Checked inline · 15. A complete transform followed by a short read · PDF code p. 92 · EPUB c15.xhtml · [C26.cfSampleLogBudget](C26.lean#L7677)

```lean
theorem cfSampleLogBudget (r : ℕ) (t β : ℝ) (β0 : 0 < β)
    (budget : (r:ℝ)*Real.log 9 + Real.log (2/β) ≤ t) :
    (9:ℝ)^r*(2*Real.exp (-t)) ≤ β
```

- Checked inside [C26.cfSampleLogBudget / h](C26.lean#L7680) · `:= Real.exp_le_exp.mpr budget`

## Proposition 15.28 · Combine two randomness budgets.

On a product of probability spaces let E be a measurable failure event. If the first-stage good set G is measurable with complement of measure at most γ, and every fiber of E over G has measure at most β with 0≤β≤1, then E has measure at most γ+(1−γ)β.

Checked inline · 15. A complete transform followed by a short read · PDF code p. 92 · EPUB c15.xhtml · [C26.cfSampleCombinedBudget](C26.lean#L7700)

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

- Checked inside [C26.cfSampleCombinedBudget / mbad](C26.lean#L7711) · `: Measurable bad`
- Checked inside [C26.cfSampleCombinedBudget / bound](C26.lean#L7712) · `: μ.prod ν E ≤ μ Gᶜ + b*μ G`
- Checked inside [C26.cfSampleCombinedBudget / hbad](C26.lean#L7729) · `: μ Gᶜ ≠ ∞`
- Checked inside [C26.cfSampleCombinedBudget / hgood](C26.lean#L7730) · `: b * μ G ≠ ∞`
- Checked inside [C26.cfSampleCombinedBudget / real_bound](C26.lean#L7732) · `:= ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hbad,hgood⟩) bound`
- Checked inside [C26.cfSampleCombinedBudget / good_eq](C26.lean#L7736) · `: μ.real G = 1-μ.real Gᶜ`
- Checked inside [C26.cfSampleCombinedBudget / h](C26.lean#L7737) · `:= measureReal_compl (μ := μ) Gmeas.compl`

## Theorem 15.29 · A measurable two-stage sampling model.

Let W be a random matrix with measurable entries, n>0 rows and r columns that are orthonormal almost surely. Suppose the chance that any scaled row energy exceeds B>0 is at most γ. On a separate probability space draw m>0 independent uniform row indices, and give the two stages their product law. If 0<ε<1, 0<β≤1 and mε²/(16B)≥r log 9+log(2/β), the probability of uniform strict failure is at most γ+(1−γ)β.

Checked inline · 15. A complete transform followed by a short read · PDF code p. 93 · EPUB c15.xhtml · [C26.cfSampleSampleAfterMixing](C26.lean#L7751)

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

- Checked inside [C26.cfSampleSampleAfterMixing / Gmeas](C26.lean#L7779) · `: MeasurableSet G`
- Checked inside [C26.cfSampleSampleAfterMixing / mrow](C26.lean#L7788) · `: Measurable (fun x => ∑ j : Fin r, (W x i j)^2)`
- Checked inside [C26.cfSampleSampleAfterMixing / row_meas](C26.lean#L7793) · `(k) : Measurable (row k)`
- Checked inside [C26.cfSampleSampleAfterMixing / eq](C26.lean#L7798) · `: (fun p : X × Y => W p.1 (I k p.2) j) = (fun p => ∑ i : Fin n, if I k p.2 = i then W p.1 i j else 0)`
- Checked inside [C26.cfSampleSampleAfterMixing / Emeas](C26.lean#L7810) · `: MeasurableSet E`
- Checked inside [C26.cfSampleSampleAfterMixing / null_bad](C26.lean#L7815) · `: μ.real {x | ¬ isFrame x} = 0`
- Checked inside [C26.cfSampleSampleAfterMixing / sub](C26.lean#L7818) · `: Gᶜ ⊆ F ∪ {x | ¬isFrame x}`
- Checked inside [C26.cfSampleSampleAfterMixing / first_le](C26.lean#L7826) · `: μ.real Gᶜ ≤ γ`
- Checked inside [C26.cfSampleSampleAfterMixing / βbound](C26.lean#L7830) · `: (↑(9^r : ℕ):ENNReal) * ENNReal.ofReal (2 * Real.exp (-(m:ℝ)*ε^2/(16*B))) ≤ ENNReal.ofReal β`
- Checked inside [C26.cfSampleSampleAfterMixing / section_bound](C26.lean#L7838) · `(x : X) (hx : x ∈ G) : ν.real (Prod.mk x ⁻¹' E) ≤ β`
- Checked inside [C26.cfSampleSampleAfterMixing / h](C26.lean#L7840) · `:= cfSampleFixedSamplingUniform hn hm B hB (W x) hx.1 hx.2 I im ind law ε he hlt`

## Theorem 15.30 · Mix, then sample with the smaller budget.

Let n,r,m>0, let Q have orthonormal columns and let H be a flat orthogonal matrix of order n. Use an independent fair sign diagonal on the first probability space and independent uniform row indices on the second. Choose B as the smaller of 2r log(2nr/γ) and (128/49)log(2n5ʳ/γ) before either draw, with 0<γ<1. If 0<ε<1, 0<β≤1 and mε²/(16B)≥r log 9+log(2/β), some coefficient vector fails the closed relative squared-energy band with probability at most γ+(1−γ)β.

Checked inline · 15. A complete transform followed by a short read · PDF code p. 93 · EPUB c15.xhtml · [C26.cfSampleSignedMixingAndSamplingBest](C26.lean#L7853)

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

- Checked inside [C26.cfSampleSignedMixingAndSamplingBest / logpos](C26.lean#L7887) · `(u : ℝ) (hu : 1 ≤ u) : 0 < Real.log (2*n*u/γ)`
- Checked inside [C26.cfSampleSignedMixingAndSamplingBest / n1](C26.lean#L7890) · `: (1:ℝ) ≤ n`
- Checked inside [C26.cfSampleSignedMixingAndSamplingBest / two](C26.lean#L7891) · `: (2:ℝ) ≤ 2*n*u`
- Checked inside [C26.cfSampleSignedMixingAndSamplingBest / r1](C26.lean#L7895) · `: (1:ℝ) ≤ r`
- Checked inside [C26.cfSampleSignedMixingAndSamplingBest / rpos](C26.lean#L7896) · `: (0:ℝ) < r`
- Checked inside [C26.cfSampleSignedMixingAndSamplingBest / p1](C26.lean#L7897) · `: (1:ℝ) ≤ 5^r`
- Checked inside [C26.cfSampleSignedMixingAndSamplingBest / entry_pos](C26.lean#L7898) · `: 0 < entry`
- Checked inside [C26.cfSampleSignedMixingAndSamplingBest / net_pos](C26.lean#L7901) · `: 0 < net`
- Checked inside [C26.cfSampleSignedMixingAndSamplingBest / hB](C26.lean#L7904) · `: 0 < B`
- Checked inside [C26.cfSampleSignedMixingAndSamplingBest / wm](C26.lean#L7905) · `(i j) : Measurable (fun x => W x i j)`
- Checked inside [C26.cfSampleSignedMixingAndSamplingBest / orth](C26.lean#L7909) · `: ∀ᵐ x ∂μ, ∀ a b : Fin r, ∑ i, W x i a * W x i b = if a = b then 1 else 0`
- Checked inside [C26.cfSampleSignedMixingAndSamplingBest / unit](C26.lean#L7913) · `(j : Fin r) : ∑ k, (Q k j)^2 = 1`
- Checked inside [C26.cfSampleSignedMixingAndSamplingBest / first](C26.lean#L7915) · `: μ.real {x | ∃ i, B < (n:ℝ) * ∑ j, (W x i j)^2} ≤ γ`

## Example 15.31 · An exact two-stage count.

With 100 labels at each stage, declare the first row bad and all its outcomes failures. In every other row let the continuation fail exactly when its label matches the row label. There are 199 failures.

Checked inline · 15. A complete transform followed by a short read · PDF code p. 94 · EPUB c15.xhtml · [C26.cfSampleAttainCount](C26.lean#L7931)

```lean
theorem cfSampleAttainCount :
    (∑ i : Fin 100, ((if i = 0 then Finset.univ else {i}) : Finset (Fin
      100)).card)
      = 199
```

- Checked inside [C26.cfSampleAttainCount / hsub](C26.lean#L7936) · `: ({0} : Finset (Fin 100)) ⊆ Finset.univ`
- Checked inside [C26.cfSampleAttainCount / h](C26.lean#L7940) · `: (∑ i ∈ (Finset.univ : Finset (Fin 100)) \ {0}, ((if i = 0 then Finset.univ else {i}) : Finset (Fin 100)).card) = 99`
- Checked inside [C26.cfSampleAttainCount / ne](C26.lean#L7947) · `: i ≠ 0`

## Lemma 16.1 · Two coordinates of sensitivity.

For a row (a,b) and a coefficient direction (x,y), the deficit in the squared Cauchy–Schwarz bound equals the square of ay−bx. Verify the identity over integers, which also checks the cleared formula on a rational grid.

Checked inline · 16. A row seen from the column space · PDF code p. 95 · EPUB c16.xhtml · [C26.rsPlane](C26.lean#L7976)

```lean
theorem rsPlane (a b x y : Int) :
    (a*x+b*y)*(a*x+b*y) + (a*y-b*x)*(a*y-b*x) =
      (a*a+b*b)*(x*x+y*y)
```


## Theorem 16.2 · The sharp coordinate constant.

For an orthonormal-column frame W the least admissible constant at row i is ℓᵢ.

Checked inline · 16. A row seen from the column space · PDF code p. 95 · EPUB c16.xhtml · [C26.rsLeastScore](C26.lean#L8011)

```lean
theorem rsLeastScore (W : Fin n → Fin r → ℝ)
    (orth : ∀ a b : Fin r, ∑ i, W i a * W i b = if a = b then 1 else 0)
    (i : Fin n) : IsLeast (rsAdmissible (Set.range (rsEval W)) i)
      (rsScore W i)
```

- Checked inside [C26.rsLeastScore / ss](C26.lean#L8015) · `: 0 ≤ rsScore W i`
- Checked inside [C26.rsLeastScore / energy](C26.lean#L8016) · `(z : Fin r → ℝ) : ∑ k, (rsEval W z k)^2 = ∑ j, (z j)^2`
- Checked inside [C26.rsLeastScore / reading](C26.lean#L8028) · `: rsEval W (W i) i = rsScore W i`
- Checked inside [C26.rsLeastScore / v](C26.lean#L8030) · `:= h (rsEval W (W i)) ⟨W i, rfl⟩`

## Corollary 16.3 · The largest visible fraction.

If W has at least one column and its columns are orthonormal, the largest ratio yᵢ²/‖y‖² for nonzero range vectors y is ℓᵢ.

Checked inline · 16. A row seen from the column space · PDF code p. 96 · EPUB c16.xhtml · [C26.rsGreatestRatio](C26.lean#L8043)

```lean
theorem rsGreatestRatio (W : Fin n → Fin r → ℝ)
    (orth : ∀ a b : Fin r, ∑ i, W i a * W i b = if a = b then 1 else 0)
    (hr : 0 < r) (i : Fin n) :
    IsGreatest {q | ∃ y ∈ Set.range (rsEval W), y ≠ 0 ∧
      q = (y i)^2 / (∑ k, (y k)^2)} (rsScore W i)
```

- Checked inside [C26.rsGreatestRatio / cap](C26.lean#L8049) · `:= (rsLeastScore W orth i).1`
- Checked inside [C26.rsGreatestRatio / energy](C26.lean#L8050) · `(z : Fin r → ℝ) : ∑ k, (rsEval W z k)^2 = ∑ j, (z j)^2`
- Checked inside [C26.rsGreatestRatio / eu](C26.lean#L8057) · `: ∑ k, (rsEval W z k)^2 = 1`
- Checked inside [C26.rsGreatestRatio / le](C26.lean#L8063) · `:= cap.2 (rsEval W z) ⟨z, rfl⟩`
- Checked inside [C26.rsGreatestRatio / at_i](C26.lean#L8067) · `: rsEval W (W i) i = rsScore W i`
- Checked inside [C26.rsGreatestRatio / at_zero](C26.lean#L8071) · `: rsEval W (W i) i = 0`
- Checked inside [C26.rsGreatestRatio / pos](C26.lean#L8079) · `: 0 < ∑ k, (y k)^2`

## Proposition 16.4 · Nested ranges.

If two orthonormal frames U and V have nested ranges, with the range of U contained in that of V, then ℓᵢ(U) ≤ ℓᵢ(V) at every row i.

Checked inline · 16. A row seen from the column space · PDF code p. 96 · EPUB c16.xhtml · [C26.rsNestedScore](C26.lean#L8091)

```lean
theorem rsNestedScore {s : ℕ} (U : Fin n → Fin r → ℝ)
    (V : Fin n → Fin s → ℝ)
    (uo : ∀ a b : Fin r, ∑ i, U i a * U i b = if a = b then 1 else 0)
    (vo : ∀ a b : Fin s, ∑ i, V i a * V i b = if a = b then 1 else 0)
    (h : Set.range (rsEval U) ⊆ Set.range (rsEval V)) (i : Fin n) :
    rsScore U i ≤ rsScore V i
```

- Checked inside [C26.rsNestedScore / bv](C26.lean#L8097) · `:= (rsLeastScore V vo i).1`

## Corollary 16.5 · Equal ranges.

Two orthonormal frames with the same range have the same score in every row.

Checked inline · 16. A row seen from the column space · PDF code p. 96 · EPUB c16.xhtml · [C26.rsEqualRangeScore](C26.lean#L8107)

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

Checked inline · 16. A row seen from the column space · PDF code p. 96 · EPUB c16.xhtml · [C26.rsProjectionDiagonal](C26.lean#L8123)

```lean
theorem rsProjectionDiagonal (W : Fin n → Fin r → ℝ) (i : Fin n) :
    rsEval W (fun a => ∑ j, W j a * (if j = i then 1 else 0)) i =
      rsScore W i
```


## Lemma 16.7 · Two disjoint regions.

For m > 0 the two normalized columns form an orthonormal frame.

Checked inline · 16. A row seen from the column space · PDF code p. 97 · EPUB c16.xhtml · [C26.rsRegionGram](C26.lean#L8148)

```lean
theorem rsRegionGram (m : ℕ) (hm : 0 < m) (a b : Fin 2) :
    ∑ i, rsTwoRegion m i a * rsTwoRegion m i b = if a = b then 1 else 0
```

- Checked inside [C26.rsRegionGram / hmR](C26.lean#L8151) · `: 0 < (m:ℝ)`
- Checked inside [C26.rsRegionGram / hs](C26.lean#L8152) · `: Real.sqrt (m:ℝ) ≠ 0`
- Checked inside [C26.rsRegionGram / eq](C26.lean#L8153) · `: (m:ℝ) * ((Real.sqrt (m:ℝ))⁻¹ * (Real.sqrt (m:ℝ))⁻¹) = 1`

## Proposition 16.8 · The two regional scores.

For m > 0 the solitary row has score one and the ordinary rows have score 1/m.

Checked inline · 16. A row seen from the column space · PDF code p. 97 · EPUB c16.xhtml · [C26.rsRegionScores](C26.lean#L8167)

```lean
theorem rsRegionScores (m : ℕ) (hm : 0 < m) (i : Fin (m+1)) :
    rsScore (rsTwoRegion m) i = if i = 0 then 1 else (m:ℝ)⁻¹
```

- Checked inside [C26.rsRegionScores / h](C26.lean#L8169) · `: 0 < (m:ℝ)`

## Lemma 16.9 · An explicit change of units.

For m > 0 the raw design and the normalized frame have the same range.

Checked inline · 16. A row seen from the column space · PDF code p. 97 · EPUB c16.xhtml · [C26.rsRegionRange](C26.lean#L8192)

```lean
theorem rsRegionRange (m : ℕ) (hm : 0 < m) :
    Set.range (rsEval (rsTwoRegionDesign m)) = Set.range (rsEval
      (rsTwoRegion m))
```

- Checked inside [C26.rsRegionRange / h](C26.lean#L8195) · `: Real.sqrt (m:ℝ) ≠ 0`

## Exercise 16.10 · A small entry with a large vote. ★★

Take m = 1000 in the raw design. Compare the probabilities of choosing its solitary row by squared raw row lengths and by leverage.

Checked inline · 16. A row seen from the column space · PDF code p. 97 · EPUB c16.xhtml · [C26.rsRareRow](C26.lean#L8229)

```lean
theorem rsRareRow :
    rsScore (rsTwoRegionDesign 1000) 0 / (∑ i, rsScore
      (rsTwoRegionDesign 1000) i) =
        1/10000001 ∧
    rsScore (rsTwoRegion 1000) 0 / (∑ i, rsScore (rsTwoRegion 1000) i)
      = 1/2
```

- Checked inside [C26.rsRareRow / trace](C26.lean#L8235) · `: (∑ i, rsScore (rsTwoRegion 1000) i) = 2`
- Checked inside [C26.rsRareRow / norms](C26.lean#L8238) · `(i : Fin (1000+1)) : rsScore (rsTwoRegionDesign 1000) i = if i = 0 then 1/10000 else 1`

## Lemma 16.11 · The Gram entries after deletion.

For an orthonormal-column frame, the entry at a,b of the Gram matrix after deleting row i is the corresponding identity entry minus WᵢₐWᵢᵦ.

Checked inline · 16. A row seen from the column space · PDF code p. 98 · EPUB c16.xhtml · [C26.rsDeletionGram](C26.lean#L8262)

```lean
theorem rsDeletionGram (W : Fin n → Fin r → ℝ)
    (orth : ∀ a b : Fin r, ∑ j, W j a * W j b = if a = b then 1 else 0)
    (i : Fin n) (a b : Fin r) :
    ∑ j ∈ Finset.univ.erase i, W j a * W j b =
      (if a = b then 1 else 0) - W i a * W i b
```

- Checked inside [C26.rsDeletionGram / h](C26.lean#L8267) · `:= Finset.sum_erase_add Finset.univ (fun j => W j a * W j b) (Finset.mem_univ i)`

## Proposition 16.12 · The action of the Gram downdate.

Under the same frame hypothesis, the action of the new Gram matrix on z has coordinate a equal to zₐ minus Wᵢₐ times the i-th reading of Wz.

Checked inline · 16. A row seen from the column space · PDF code p. 98 · EPUB c16.xhtml · [C26.rsDeletionAction](C26.lean#L8279)

```lean
theorem rsDeletionAction (W : Fin n → Fin r → ℝ)
    (orth : ∀ a b : Fin r, ∑ j, W j a * W j b = if a = b then 1 else 0)
    (i : Fin n) (z : Fin r → ℝ) (a : Fin r) :
    ∑ b, (∑ j ∈ Finset.univ.erase i, W j a * W j b) * z b =
      z a - W i a * rsEval W z i
```


## Corollary 16.13 · The row and its perpendicular directions.

The new Gram matrix maps wᵢ to (1−ℓᵢ)wᵢ and fixes every coefficient vector whose i-th reading vanishes.

Checked inline · 16. A row seen from the column space · PDF code p. 98 · EPUB c16.xhtml · [C26.rsDeletionDirections](C26.lean#L8297)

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

- Checked inside [C26.rsDeletionDirections / reading](C26.lean#L8305) · `: rsEval W (W i) i = rsScore W i`

## Proposition 16.14 · A deletion determinant.

In two dimensions the determinant of the rank one downdate with diagonal base tI and vector (a,b) is t times t−a²−b² in parentheses.

Checked inline · 16. A row seen from the column space · PDF code p. 98 · EPUB c16.xhtml · [C26.rsDeletion](C26.lean#L8320)

```lean
theorem rsDeletion (t a b : Int) :
    (t-a*a)*(t-b*b) - (a*b)*(a*b) = t*(t-a*a-b*b)
```


## Theorem 16.15 · An output supported on the deleted row.

For an orthonormal-column frame the range contains a nonzero output supported only at i exactly when ℓᵢ = 1.

Checked inline · 16. A row seen from the column space · PDF code p. 98 · EPUB c16.xhtml · [C26.rsDeletionSupport](C26.lean#L8334)

```lean
theorem rsDeletionSupport (W : Fin n → Fin r → ℝ)
    (orth : ∀ a b : Fin r, ∑ i, W i a * W i b = if a = b then 1 else 0)
    (i : Fin n) :
    (∃ y ∈ Set.range (rsEval W), y ≠ 0 ∧ ∀ j, j ≠ i → y j = 0) ↔
      rsScore W i = 1
```

- Checked inside [C26.rsDeletionSupport / cap](C26.lean#L8340) · `: rsScore W i ≤ 1`
- Checked inside [C26.rsDeletionSupport / nz](C26.lean#L8343) · `: y i ≠ 0`
- Checked inside [C26.rsDeletionSupport / e](C26.lean#L8351) · `: (∑ j, (y j)^2) = (y i)^2`
- Checked inside [C26.rsDeletionSupport / h](C26.lean#L8356) · `:= (rsLeastScore W orth i).1.2 y hy`
- Checked inside [C26.rsDeletionSupport / c](C26.lean#L8358) · `: 1 ≤ rsScore W i`
- Checked inside [C26.rsDeletionSupport / yi](C26.lean#L8364) · `: y i = 1`
- Checked inside [C26.rsDeletionSupport / e](C26.lean#L8365) · `: ∑ j, (y j)^2 = 1`
- Checked inside [C26.rsDeletionSupport / rest](C26.lean#L8367) · `: ∑ j ∈ Finset.univ.erase i, (y j)^2 = 0`
- Checked inside [C26.rsDeletionSupport / sum](C26.lean#L8368) · `:= Finset.sum_erase_add Finset.univ (fun j => (y j)^2) (Finset.mem_univ i)`
- Checked inside [C26.rsDeletionSupport / zero](C26.lean#L8374) · `: y i = 0`
- Checked inside [C26.rsDeletionSupport / nonneg](C26.lean#L8377) · `: ∀ k ∈ Finset.univ.erase i, 0 ≤ (y k)^2`
- Checked inside [C26.rsDeletionSupport / hj](C26.lean#L8379) · `:= Finset.single_le_sum nonneg (Finset.mem_erase.mpr ⟨ne, Finset.mem_univ j⟩)`

## Corollary 16.16 · Indistinguishable retained readings.

For an orthonormal-column frame two distinct outputs agree on every retained coordinate exactly when ℓᵢ = 1.

Checked inline · 16. A row seen from the column space · PDF code p. 99 · EPUB c16.xhtml · [C26.rsRestrictionLoses](C26.lean#L8391)

```lean
theorem rsRestrictionLoses (W : Fin n → Fin r → ℝ)
    (orth : ∀ a b : Fin r, ∑ i, W i a * W i b = if a = b then 1 else 0)
    (i : Fin n) :
    (∃ x ∈ Set.range (rsEval W), ∃ y ∈ Set.range (rsEval W),
        x ≠ y ∧ ∀ j, j ≠ i → x j = y j) ↔ rsScore W i = 1
```

- Checked inside [C26.rsRestrictionLoses / sub](C26.lean#L8397) · `(a b : Fin r → ℝ) : rsEval W (a - b) = rsEval W a - rsEval W b`
- Checked inside [C26.rsRestrictionLoses / zero](C26.lean#L8402) · `: rsEval W 0 = 0`

## Theorem 16.17 · When deleting a row lowers rank.

Suppose the linear design A and the orthonormal-column frame W have the same output range. The rank of D composed with A is strictly less than the rank of A exactly when ℓᵢ = 1.

Checked inline · 16. A row seen from the column space · PDF code p. 99 · EPUB c16.xhtml · [C26.rsColumnRankDrop](C26.lean#L8441)

```lean
theorem rsColumnRankDrop {d : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (W : Fin n → Fin r → ℝ)
    (orth : ∀ a b : Fin r, ∑ j, W j a * W j b = if a = b then 1 else 0)
    (same : LinearMap.range A = LinearMap.range (rsFrame W)) (i : Fin
      n) :
    (Module.finrank ℝ (LinearMap.range ((rsDelete i).comp A)) <
      Module.finrank ℝ (LinearMap.range A)) ↔ rsScore W i = 1
```

- Checked inside [C26.rsColumnRankDrop / images](C26.lean#L8449) · `: LinearMap.range F = LinearMap.range ((rsDelete i).comp A)`
- Checked inside [C26.rsColumnRankDrop / loss](C26.lean#L8455) · `: (Module.finrank ℝ (LinearMap.range F) < Module.finrank ℝ (LinearMap.range A)) ↔ LinearMap.ker F ≠ ⊥`
- Checked inside [C26.rsColumnRankDrop / relation](C26.lean#L8457) · `:= F.finrank_range_add_finrank_ker`
- Checked inside [C26.rsColumnRankDrop / pos](C26.lean#L8463) · `: 0 < Module.finrank ℝ (LinearMap.ker F)`
- Checked inside [C26.rsColumnRankDrop / supported](C26.lean#L8467) · `: LinearMap.ker F ≠ ⊥ ↔ ∃ y ∈ Set.range (rsEval W), y ≠ 0 ∧ ∀ j, j ≠ i → y j = 0`
- Checked inside [C26.rsColumnRankDrop / hx0](C26.lean#L8473) · `: F x = 0`
- Checked inside [C26.rsColumnRankDrop / frame](C26.lean#L8474) · `: x.val ∈ LinearMap.range (rsFrame W)`
- Checked inside [C26.rsColumnRankDrop / frame](C26.lean#L8480) · `: y ∈ LinearMap.range (rsFrame W)`

## Exercise 16.18 · An obligation to several rows. ★★★

Suppose three scores, scaled by a common denominator d, have numerators a,b,c summing to twice d. Show that removing two designated rows leaves a total score at most d in the remaining row. Deduce a lower bound for the removed mass. Does this assert that the two rows span?

Checked inline · 16. A row seen from the column space · PDF code p. 100 · EPUB c16.xhtml · [C26.rsRemoved](C26.lean#L8497)

```lean
theorem rsRemoved (a b c d : Nat)
    (h : a+b+c = 2*d) (hc : c ≤ d) :
    d ≤ a+b
```


## Lemma 16.19 · The repeated-row frame.

The two columns of this three-row example are orthonormal.

Checked inline · 16. A row seen from the column space · PDF code p. 100 · EPUB c16.xhtml · [C26.rsRepeatedGram](C26.lean#L8518)

```lean
theorem rsRepeatedGram (a b : Fin 2) :
    ∑ i, rsRepeatedPair i a * rsRepeatedPair i b = if a = b then 1 else
      0
```

- Checked inside [C26.rsRepeatedGram / h](C26.lean#L8521) · `: Real.sqrt (2:ℝ) * Real.sqrt 2 = 2`
- Checked inside [C26.rsRepeatedGram / q](C26.lean#L8523) · `: (Real.sqrt (2:ℝ))⁻¹ * (Real.sqrt 2)⁻¹ = 1/2`

## Counterexample 16.20 · A full unit of mass can miss a direction.

The first two rows carry leverage mass one but have a common nonzero vector in their nullspace.

Checked inline · 16. A row seen from the column space · PDF code p. 100 · EPUB c16.xhtml · [C26.rsMassCounterexample](C26.lean#L8535)

```lean
theorem rsMassCounterexample :
    rsScore rsRepeatedPair 0 = 1/2 ∧ rsScore rsRepeatedPair 1 = 1/2 ∧
      rsScore rsRepeatedPair 2 = 1 ∧
    ∃ z : Fin 2 → ℝ, z ≠ 0 ∧ rsEval rsRepeatedPair z 0 = 0 ∧ rsEval
      rsRepeatedPair z 1 = 0
```

- Checked inside [C26.rsMassCounterexample / h](C26.lean#L8540) · `: (Real.sqrt (2:ℝ))^2 = 2`
- Checked inside [C26.rsMassCounterexample / eq](C26.lean#L8546) · `:= congrFun hzero 1`

## Theorem 17.1 · Coherence controls a single read.

For positive n, r and s and an orthonormal-column frame, a maximizing row exists. Its normalized coherence lies between 1 and n/r. For each unit output in the range and each row k, the scaled squared reading is at most μr/s.

Checked inline · 17. Uniform sampling and coherence · PDF code p. 101 · EPUB c17.xhtml · [C26.rsUniformCoherence](C26.lean#L8581)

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

- Checked inside [C26.rsUniformCoherence / r0](C26.lean#L8593) · `: 0 < (r:ℝ)`
- Checked inside [C26.rsUniformCoherence / visible](C26.lean#L8600) · `:= (rsLeastScore W orth k).1.2 y hy`
- Checked inside [C26.rsUniformCoherence / dom](C26.lean#L8602) · `: (y k)^2 ≤ rsScore W i`
- Checked inside [C26.rsUniformCoherence / sn](C26.lean#L8607) · `: (s:ℝ) ≠ 0`

## Proposition 17.2 · The sampled energy has mean one.

Let each of the s positive draws have the uniform law on the n positive rows. For a fixed unit vector y, the expected sum of its scaled squared readings equals one.

Checked inline · 17. Uniform sampling and coherence · PDF code p. 101 · EPUB c17.xhtml · [C26.rsUniformEnergy](C26.lean#L8617)

```lean
theorem rsUniformEnergy {n s : ℕ} (hn : 0 < n) (hs : 0 < s)
    (I : Fin s → Ω → Fin n) (law : ∀ i, HasLaw (I i) (uniformOn
      Set.univ) μ)
    (y : Fin n → ℝ) (unit : (∑ j, (y j)^2) = 1) :
    (∫ ω, ∑ k, (n:ℝ)/s * (y (I k ω))^2 ∂μ) = 1
```

- Checked inside [C26.rsUniformEnergy / gi](C26.lean#L8624) · `: Integrable g (uniformOn (Set.univ : Set (Fin n)))`
- Checked inside [C26.rsUniformEnergy / each](C26.lean#L8627) · `(k) : Integrable (fun ω => (n:ℝ)/s * (y (I k ω))^2) μ`
- Checked inside [C26.rsUniformEnergy / value](C26.lean#L8629) · `(k) : (∫ ω, (n:ℝ)/s * (y (I k ω))^2 ∂μ) = 1/(s:ℝ)`
- Checked inside [C26.rsUniformEnergy / hnr](C26.lean#L8635) · `: (n:ℝ) ≠ 0`
- Checked inside [C26.rsUniformEnergy / hsr](C26.lean#L8636) · `: (s:ℝ) ≠ 0`

## Lemma 17.3 · Charging an exceptional row.

For positive s and d, a single scaled contribution (n/s)(h/d) is at most b/d exactly when nh ≤ sb.

Checked inline · 17. Uniform sampling and coherence · PDF code p. 101 · EPUB c17.xhtml · [C26.rsChargeReal](C26.lean#L8650)

```lean
theorem rsChargeReal (n s d h b : ℝ) (hs : 0 < s) (hd : 0 < d) :
    n/s*(h/d) ≤ b/d ↔ n*h ≤ s*b
```

- Checked inside [C26.rsChargeReal / eq](C26.lean#L8652) · `: n/s*(h/d) = (n*h/s)/d`

## Corollary 17.4 · The rounded budget.

For a positive natural b the integer feasibility test is equivalent to s being at least the integer floor of (nh+b−1)/b.

Checked inline · 17. Uniform sampling and coherence · PDF code p. 102 · EPUB c17.xhtml · [C26.rsDrawCutoff](C26.lean#L8670)

```lean
theorem rsDrawCutoff (n h s b : Nat) (hb : 0 < b) :
    rsDrawFits n h s b ↔ (n*h+b-1)/b ≤ s
```


## Lemma 17.5 · All draws in a fixed subset.

For s independent draws, each uniform on n labels, the probability that all draws fall in a subset Q is (|Q|/n)ˢ. The assertion applies to a nonempty set of labels when draws are made, and the empty product equals one.

Checked inline · 17. Uniform sampling and coherence · PDF code p. 102 · EPUB c17.xhtml · [C26.rsAllReadsIn](C26.lean#L8688)

```lean
theorem rsAllReadsIn {n s : ℕ} (I : Fin s → Ω → Fin n)
    (ind : iIndepFun I μ) (law : ∀ i, HasLaw (I i) (uniformOn Set.univ)
      μ)
    (Q : Finset (Fin n)) :
    μ.real {ω | ∀ i, I i ω ∈ Q} = ((Q.card : ℝ) / n)^s
```

- Checked inside [C26.rsAllReadsIn / sets_eq](C26.lean#L8694) · `: {ω | ∀ i, I i ω ∈ Q} = ⋂ i ∈ (Finset.univ : Finset (Fin s)), I i ⁻¹' (Q : Set (Fin n))`
- Checked inside [C26.rsAllReadsIn / one_draw](C26.lean#L8699) · `(i : Fin s) : μ (I i ⁻¹' (Q : Set (Fin n))) = (Q.card : ℝ≥0∞) / n`

## Theorem 17.6 · Both regions are necessary and sufficient.

When m is positive, the sampled two-region design has rank two exactly when it samples both kinds of rows.

Checked inline · 17. Uniform sampling and coherence · PDF code p. 102 · EPUB c17.xhtml · [C26.rsRegionSampleRank](C26.lean#L8734)

```lean
theorem rsRegionSampleRank {m s : ℕ} (hm : 0 < m) (I : Fin s → Fin
  (m+1)) :
    Module.finrank ℝ (LinearMap.range (rsRegionSample I)) = 2 ↔
      ((∃ i, I i = 0) ∧ ∃ i, I i ≠ 0)
```

- Checked inside [C26.rsRegionSampleRank / fz](C26.lean#L8739) · `(z : Fin 2 → ℝ) (i : Fin s) (h : I i = 0) : (F z) i = z 0`
- Checked inside [C26.rsRegionSampleRank / fn](C26.lean#L8743) · `(z : Fin 2 → ℝ) (i : Fin s) (h : I i ≠ 0) : (F z) i = (Real.sqrt (m:ℝ))⁻¹ * z 1`
- Checked inside [C26.rsRegionSampleRank / rn](C26.lean#L8747) · `:= F.finrank_range_add_finrank_ker`
- Checked inside [C26.rsRegionSampleRank / fd](C26.lean#L8748) · `: Module.finrank ℝ (Fin 2 → ℝ) = 2`
- Checked inside [C26.rsRegionSampleRank / step](C26.lean#L8751) · `: Module.finrank ℝ (LinearMap.range F) = 2 ↔ Function.Injective F`
- Checked inside [C26.rsRegionSampleRank / killed](C26.lean#L8768) · `: F e = F 0`
- Checked inside [C26.rsRegionSampleRank / z](C26.lean#L8772) · `:= congrFun (hinj killed) 0`
- Checked inside [C26.rsRegionSampleRank / killed](C26.lean#L8776) · `: F e = F 0`
- Checked inside [C26.rsRegionSampleRank / z](C26.lean#L8780) · `:= congrFun (hinj killed) 1`
- Checked inside [C26.rsRegionSampleRank / x0](C26.lean#L8783) · `:= congrFun h i`
- Checked inside [C26.rsRegionSampleRank / x1](C26.lean#L8785) · `:= congrFun h j`
- Checked inside [C26.rsRegionSampleRank / nz](C26.lean#L8787) · `: (Real.sqrt (m:ℝ))⁻¹ ≠ 0`

## Lemma 17.7 · Common row scaling preserves injectivity.

Multiplying the sampled reading map by a nonzero common scalar preserves injectivity on the coefficient space.

Checked inline · 17. Uniform sampling and coherence · PDF code p. 103 · EPUB c17.xhtml · [C26.rsRegionSampleScale](C26.lean#L8801)

```lean
theorem rsRegionSampleScale {m s : ℕ} (I : Fin s → Fin (m+1))
    (c : ℝ) (hc : c ≠ 0) :
    Function.Injective (fun z => c • rsRegionSample I z) ↔
      Function.Injective (rsRegionSample I)
```


## Lemma 17.8 · Two disjoint monochromatic events.

For a positive number s of independent uniform draws, the probability that they are all ordinary or all solitary is (mˢ+1)/(m+1)ˢ.

Checked inline · 17. Uniform sampling and coherence · PDF code p. 103 · EPUB c17.xhtml · [C26.rsRegionFailureUnion](C26.lean#L8820)

```lean
theorem rsRegionFailureUnion {m s : ℕ} (hs : 0 < s)
    (I : Fin s → Ω → Fin (m+1)) (meas : ∀ i, Measurable (I i))
    (ind : iIndepFun I μ) (law : ∀ i, HasLaw (I i) (uniformOn Set.univ)
      μ) :
    μ.real ({ω | ∀ i, I i ω ≠ 0} ∪ {ω | ∀ i, I i ω = 0}) =
      ((m:ℝ)^s + 1) / (m+1:ℝ)^s
```

- Checked inside [C26.rsRegionFailureUnion / hp](C26.lean#L8827) · `: IsProbabilityMeasure μ`
- Checked inside [C26.rsRegionFailureUnion / dis](C26.lean#L8828) · `: Disjoint {ω | ∀ i, I i ω ≠ 0} {ω | ∀ i, I i ω = 0}`
- Checked inside [C26.rsRegionFailureUnion / sm](C26.lean#L8830) · `: MeasurableSet {ω | ∀ i, I i ω = 0}`
- Checked inside [C26.rsRegionFailureUnion / eq](C26.lean#L8831) · `: {ω | ∀ i, I i ω = 0} = ⋂ i, I i ⁻¹' ({0} : Set (Fin (m+1)))`
- Checked inside [C26.rsRegionFailureUnion / out_eq](C26.lean#L8838) · `: {ω | ∀ i, I i ω ≠ 0} = {ω | ∀ i, I i ω ∈ (Finset.univ.erase 0 : Finset (Fin (m+1)))}`
- Checked inside [C26.rsRegionFailureUnion / in_eq](C26.lean#L8843) · `: {ω | ∀ i, I i ω = 0} = {ω | ∀ i, I i ω ∈ ({0} : Finset (Fin (m+1)))}`

## Corollary 17.9 · The exact rank-failure probability.

For positive m and s under the independent uniform law, the probability that the sampled design has rank different from two is (mˢ+1)/(m+1)ˢ.

Checked inline · 17. Uniform sampling and coherence · PDF code p. 104 · EPUB c17.xhtml · [C26.rsRegionRankFailure](C26.lean#L8858)

```lean
theorem rsRegionRankFailure {m s : ℕ} (hm : 0 < m) (hs : 0 < s)
    (I : Fin s → Ω → Fin (m+1)) (meas : ∀ i, Measurable (I i))
    (ind : iIndepFun I μ) (law : ∀ i, HasLaw (I i) (uniformOn Set.univ)
      μ) :
    μ.real {ω | Module.finrank ℝ (LinearMap.range
      (rsRegionSample (fun i => I i ω))) ≠ 2} =
      ((m:ℝ)^s + 1) / (m+1:ℝ)^s
```

- Checked inside [C26.rsRegionRankFailure / events](C26.lean#L8865) · `: {ω | Module.finrank ℝ (LinearMap.range (rsRegionSample (fun i => I i ω))) ≠ 2} = {ω | ∀ i, I i ω ≠ 0} ∪ {ω | ∀ i, I i ω = 0}`

## Exercise 17.10 · Four rows. ★★

For three ordinary rows and one solitary row, determine whether eight independent uniform draws meet a failure tolerance of one tenth. Find the first successful positive sample count.

Checked inline · 17. Uniform sampling and coherence · PDF code p. 104 · EPUB c17.xhtml · [C26.rsFourRowsFirst](C26.lean#L8886)

```lean
theorem rsFourRowsFirst (s : ℕ) :
    ((3:ℝ)^s + 1) / 4^s ≤ 1/10 ↔ 9 ≤ s
```

- Checked inside [C26.rsFourRowsFirst / form](C26.lean#L8889) · `(k : ℕ) : ((3:ℝ)^k + 1)/4^k = miss k`
- Checked inside [C26.rsFourRowsFirst / anti](C26.lean#L8891) · `: Antitone miss`
- Checked inside [C26.rsFourRowsFirst / miss8](C26.lean#L8896) · `: (1/10:ℝ) < miss 8`
- Checked inside [C26.rsFourRowsFirst / miss9](C26.lean#L8897) · `: miss 9 ≤ (1/10:ℝ)`
- Checked inside [C26.rsFourRowsFirst / e](C26.lean#L8902) · `:= anti (show s ≤ 8 by omega)`

## Theorem 17.11 · A uniformly chosen subset.

Among N = n+1 rows choose uniformly a subset of size s ≤ N. The probability of missing a designated row is (N−s)/N.

Checked inline · 17. Uniform sampling and coherence · PDF code p. 104 · EPUB c17.xhtml · [C26.rsUniformSubsetMiss](C26.lean#L8917)

```lean
theorem rsUniformSubsetMiss {n s : ℕ}
    [MeasurableSpace (Finset (Fin (n+1)))] [MeasurableSingletonClass
      (Finset (Fin (n+1)))]
    (a : Fin (n+1)) (hs : s ≤ n+1) :
    (uniformOn ((Finset.univ.powersetCard s :
      Finset (Finset (Fin (n+1)))) : Set (Finset (Fin (n+1))))).real
        {Q | a ∉ Q} = ((n+1:ℝ)-s) / (n+1)
```

- Checked inside [C26.rsUniformSubsetMiss / inter](C26.lean#L8928) · `: space.filter (a ∉ ·) = miss`
- Checked inside [C26.rsUniformSubsetMiss / measured](C26.lean#L8937) · `: (uniformOn (space : Set (Finset (Fin (n+1))))).real {Q | a ∉ Q} = (miss.card : ℝ) / space.card`
- Checked inside [C26.rsUniformSubsetMiss / eq](C26.lean#L8939) · `: (space : Set (Finset (Fin (n+1)))) ∩ {Q | a ∉ Q} = (miss : Set (Finset (Fin (n+1))))`
- Checked inside [C26.rsUniformSubsetMiss / count₀](C26.lean#L8952) · `: space.card = (n+1).choose s`
- Checked inside [C26.rsUniformSubsetMiss / count₁](C26.lean#L8954) · `: miss.card = n.choose s`
- Checked inside [C26.rsUniformSubsetMiss / p](C26.lean#L8957) · `: (0:ℝ) < ((n+1).choose s : ℝ)`
- Checked inside [C26.rsUniformSubsetMiss / b](C26.lean#L8959) · `: (0:ℝ) < (n:ℝ)+1`
- Checked inside [C26.rsUniformSubsetMiss / eq](C26.lean#L8961) · `:= congrArg (fun x : ℕ => (x : ℝ)) (Nat.choose_mul_succ_eq n s)`

## Corollary 17.12 · The finite population threshold.

For a nonempty population of n rows and an allowed size s ≤ n, risk at most one twentieth is equivalent to the cleared bound 19n ≤ 20s.

Checked inline · 17. Uniform sampling and coherence · PDF code p. 105 · EPUB c17.xhtml · [C26.rsWithout](C26.lean#L8973)

```lean
theorem rsWithout (s n : Nat) (h : s ≤ n) :
    20*(n-s) ≤ n ↔ 19*n ≤ 20*s
```


## Lemma 17.13 · A designated row is missed.

With s independent uniform draws on n+1 labels, the probability of missing a fixed label is (n/(n+1))ˢ.

Checked inline · 17. Uniform sampling and coherence · PDF code p. 105 · EPUB c17.xhtml · [C26.rsDesignatedMiss](C26.lean#L8986)

```lean
theorem rsDesignatedMiss {n s : ℕ} (I : Fin s → Ω → Fin (n+1))
    (ind : iIndepFun I μ) (law : ∀ i, HasLaw (I i) (uniformOn Set.univ)
      μ)
    (a : Fin (n+1)) :
    μ.real {ω | ∀ i, I i ω ≠ a} = ((n:ℝ)/(n+1))^s
```

- Checked inside [C26.rsDesignatedMiss / eq](C26.lean#L8992) · `: {ω | ∀ i, I i ω ≠ a} = {ω | ∀ i, I i ω ∈ (Finset.univ.erase a : Finset (Fin (n+1)))}`

## Lemma 17.14 · Bounding the logarithm by integration.

For real n>1, the logarithm L = log(n/(n−1)) lies between 1/n and 1/(n−1).

Checked inline · 17. Uniform sampling and coherence · PDF code p. 105 · EPUB c17.xhtml · [C26.rsMissLogIntegral](C26.lean#L9007)

```lean
theorem rsMissLogIntegral (n : ℝ) (hn : 1 < n) :
    1/n ≤ Real.log (n/(n-1)) ∧ Real.log (n/(n-1)) ≤ 1/(n-1)
```

- Checked inside [C26.rsMissLogIntegral / le](C26.lean#L9009) · `: n-1 ≤ n`
- Checked inside [C26.rsMissLogIntegral / h₁](C26.lean#L9010) · `: 0 < n-1`
- Checked inside [C26.rsMissLogIntegral / h₂](C26.lean#L9011) · `: 0 < n`
- Checked inside [C26.rsMissLogIntegral / pos](C26.lean#L9012) · `(x : ℝ) (hx : x ∈ Set.Icc (n-1) n) : 0 < x`
- Checked inside [C26.rsMissLogIntegral / integ](C26.lean#L9014) · `: IntervalIntegrable (fun x : ℝ => x⁻¹) volume (n-1) n`
- Checked inside [C26.rsMissLogIntegral / exactLog](C26.lean#L9019) · `:= integral_inv_of_pos h₁ h₂`
- Checked inside [C26.rsMissLogIntegral / lower](C26.lean#L9020) · `:= intervalIntegral.integral_mono_on le (intervalIntegrable_const (c := (1/n:ℝ))) integ (fun x hx => by simpa only [one_div] using inv_anti₀ (pos x hx) hx.2)`
- Checked inside [C26.rsMissLogIntegral / upper](C26.lean#L9024) · `:= intervalIntegral.integral_mono_on le integ (intervalIntegrable_const (c := (1/(n-1):ℝ))) (fun x hx => by simpa only [one_div] using inv_anti₀ h₁ hx.1)`
- Checked inside [C26.rsMissLogIntegral / width](C26.lean#L9027) · `: n-(n-1)=1`

## Lemma 17.15 · A strict lower endpoint.

For n>1, the same logarithm L satisfies 1/n < L ≤ 1/(n−1).

Checked inline · 17. Uniform sampling and coherence · PDF code p. 106 · EPUB c17.xhtml · [C26.rsMissLogTangent](C26.lean#L9043)

```lean
theorem rsMissLogTangent (n : ℝ) (hn : 1 < n) :
    let L := Real.log (n/(n-1))
    1/n < L ∧ L ≤ 1/(n-1)
```

- Checked inside [C26.rsMissLogTangent / d](C26.lean#L9047) · `: 0 < n-1`
- Checked inside [C26.rsMissLogTangent / n0](C26.lean#L9048) · `: 0 < n`
- Checked inside [C26.rsMissLogTangent / r](C26.lean#L9049) · `: 1 < n/(n-1)`
- Checked inside [C26.rsMissLogTangent / L0](C26.lean#L9050) · `: 0 < L`
- Checked inside [C26.rsMissLogTangent / p](C26.lean#L9051) · `: Real.exp L = n/(n-1)`
- Checked inside [C26.rsMissLogTangent / q](C26.lean#L9052) · `: Real.exp (-L) = (n-1)/n`
- Checked inside [C26.rsMissLogTangent / strict](C26.lean#L9053) · `: 1-L < Real.exp (-L)`
- Checked inside [C26.rsMissLogTangent / l](C26.lean#L9055) · `: 0 ≤ 1 - L/2`
- Checked inside [C26.rsMissLogTangent / b](C26.lean#L9056) · `: 1 - L/2 ≤ Real.exp (-L/2)`
- Checked inside [C26.rsMissLogTangent / square](C26.lean#L9058) · `:= mul_le_mul b b l (Real.exp_pos _).le`
- Checked inside [C26.rsMissLogTangent / ee](C26.lean#L9059) · `: Real.exp (-L/2) * Real.exp (-L/2) = Real.exp (-L)`
- Checked inside [C26.rsMissLogTangent / d₁](C26.lean#L9067) · `: (1-L)*n < n-1`
- Checked inside [C26.rsMissLogTangent / d₂](C26.lean#L9070) · `: (L+1)*(n-1) ≤ n`

## Proposition 17.16 · The exact feasibility test.

For n>1 and δ>0, write D=log(1/δ). The test ((n−1)/n)ˢ ≤ δ is equivalent to D ≤ sL.

Checked inline · 17. Uniform sampling and coherence · PDF code p. 106 · EPUB c17.xhtml · [C26.rsMissLogTest](C26.lean#L9082)

```lean
theorem rsMissLogTest (n δ : ℝ) (hn : 1 < n) (hd : 0 < δ) (s : ℕ) :
    ((n-1)/n)^s ≤ δ ↔ Real.log (1/δ) ≤ (s:ℝ) * Real.log (n/(n-1))
```

- Checked inside [C26.rsMissLogTest / n0](C26.lean#L9084) · `: 0 < n`
- Checked inside [C26.rsMissLogTest / h](C26.lean#L9085) · `: 0 < n/(n-1)`
- Checked inside [C26.rsMissLogTest / hx](C26.lean#L9086) · `: (n-1)/n = Real.exp (-Real.log (n/(n-1)))`
- Checked inside [C26.rsMissLogTest / e](C26.lean#L9090) · `:= Real.exp_le_exp (x := (s:ℝ) * -Real.log (n/(n-1))) (y := Real.log δ)`

## Corollary 17.17 · Necessary and sufficient budget bounds.

For n>1 and 0<δ<1, passing the exact test requires s ≥ (n−1)D. The stronger budget s ≥ nD gives miss probability strictly less than δ.

Checked inline · 17. Uniform sampling and coherence · PDF code p. 106 · EPUB c17.xhtml · [C26.rsMissLogBudget](C26.lean#L9105)

```lean
theorem rsMissLogBudget (n δ : ℝ) (hn : 1 < n) (hd : 0 < δ)
    (hd1 : δ < 1) (s : ℕ) :
    (((n-1)/n)^s ≤ δ → (n-1) * Real.log (1/δ) ≤ (s:ℝ)) ∧
      (n * Real.log (1/δ) ≤ (s:ℝ) → ((n-1)/n)^s < δ)
```

- Checked inside [C26.rsMissLogBudget / n0](C26.lean#L9111) · `: 0 < n`
- Checked inside [C26.rsMissLogBudget / d0](C26.lean#L9112) · `: 0 < n-1`
- Checked inside [C26.rsMissLogBudget / D0](C26.lean#L9113) · `: 0 < D`
- Checked inside [C26.rsMissLogBudget / bound](C26.lean#L9118) · `:= h'.trans (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg s))`
- Checked inside [C26.rsMissLogBudget / sp](C26.lean#L9123) · `: 0 < (s:ℝ)`
- Checked inside [C26.rsMissLogBudget / b](C26.lean#L9124) · `: D < (s:ℝ)*L`
- Checked inside [C26.rsMissLogBudget / e](C26.lean#L9125) · `: D ≤ (s:ℝ)/n`
- Checked inside [C26.rsMissLogBudget / h](C26.lean#L9130) · `: 0 < n/(n-1)`
- Checked inside [C26.rsMissLogBudget / hx](C26.lean#L9131) · `: (n-1)/n = Real.exp (-L)`
- Checked inside [C26.rsMissLogBudget / Deq](C26.lean#L9133) · `: D = -Real.log δ`

## Proposition 17.18 · A coordinate under a flat matrix.

If every matrix entry has square 1/n, applying the matrix to any unit coordinate vector produces an output with each squared entry equal to 1/n.

Checked inline · 17. Uniform sampling and coherence · PDF code p. 107 · EPUB c17.xhtml · [C26.rsFlatRotationCoordinate](C26.lean#L9150)

```lean
theorem rsFlatRotationCoordinate {n : ℕ} (H : Fin n → Fin n → ℝ)
    (flat : ∀ i j, (H i j)^2 = 1/(n:ℝ)) (a : Fin n) (i : Fin n) :
    (rsEval H (fun j => if j = a then 1 else 0) i)^2 = 1/(n:ℝ)
```

- Checked inside [C26.rsFlatRotationCoordinate / entry](C26.lean#L9153) · `: rsEval H (fun j => if j = a then 1 else 0) i = H i a`

## Counterexample 17.19 · A unit input concentrated by a fixed rotation.

For any square real matrix with orthonormal rows and any chosen row a, there is a unit input whose output is the coordinate vector at a.

Checked inline · 17. Uniform sampling and coherence · PDF code p. 107 · EPUB c17.xhtml · [C26.rsFixedRotationConcentrates](C26.lean#L9166)

```lean
theorem rsFixedRotationConcentrates {n : ℕ} (H : Fin n → Fin n → ℝ)
    (orth : ∀ i j, ∑ k, H i k * H j k = if i = j then 1 else 0)
    (a : Fin n) :
    ∃ z : Fin n → ℝ, (∑ j, (z j)^2) = 1 ∧
      ∀ i, rsEval H z i = if i = a then 1 else 0
```


## Exercise 17.20 · A two-row rotation. ★

Verify that dividing the output of (a,b) ↦ (a+b,a−b) by √2 preserves squared length. Compute the normalized readings for the input (1,1).

Checked inline · 17. Uniform sampling and coherence · PDF code p. 107 · EPUB c17.xhtml · [C26.rsRotationReal](C26.lean#L9184)

```lean
theorem rsRotationReal (a b : ℝ) :
    ((a+b)/Real.sqrt 2)^2+((a-b)/Real.sqrt 2)^2 = a^2+b^2 ∧
      (1+1:ℝ)/Real.sqrt 2 = Real.sqrt 2 ∧ (1-1:ℝ)/Real.sqrt 2 = 0
```

- Checked inside [C26.rsRotationReal / v](C26.lean#L9187) · `: (Real.sqrt (2:ℝ))^2 = 2`
- Checked inside [C26.rsRotationReal / nz](C26.lean#L9188) · `: Real.sqrt (2:ℝ) ≠ 0`

## Exercise 17.21 · How often can the observer tell? ★★

Choose a size-s subset uniformly without replacement. Compute the probability of seeing identical data on the two files. Does it suffice to examine the responses alone?

Checked inline · 17. Uniform sampling and coherence · PDF code p. 107 · EPUB c17.xhtml · [C26.cfSameSample](C26.lean#L9220)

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

- Checked inside [C26.cfSameSample / miss](C26.lean#L9231) · `(S : Finset (Fin (n+1))) (h : ∀ i ∈ S, (cfRow j i).2 = 0) : j ∉ S`
- Checked inside [C26.cfSameSample / eq](C26.lean#L9234) · `: (n : ℝ)+1 = 0`
- Checked inside [C26.cfSameSample / same](C26.lean#L9237) · `:= (cfTwoFiles j 0).2.2`
- Checked inside [C26.cfSameSample / responses](C26.lean#L9238) · `(S : Finset (Fin (n+1))) (h : ∀ i ∈ S, cfRow j i = (1,0)) : ∀ i ∈ S, (cfRow j i).2 = 0`
- Checked inside [C26.cfSameSample / eq](C26.lean#L9243) · `: {S : Finset (Fin (n+1)) | ∀ i ∈ S, (cfRow j i).2 = 0} = {S | j ∉ S}`

## Lemma 18.1 · A normalized law on labels.

Nonnegative weights with sum one define a probability measure on the labels.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 108 · EPUB c18.xhtml · [C26.rsCategoricalProbability](C26.lean#L9280)

```lean
theorem rsCategoricalProbability {n : ℕ} (p : Fin n → ℝ)
    (nonneg : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1) :
    IsProbabilityMeasure (rsCategorical p)
```


## Lemma 18.2 · Finite readings are integrable.

Every real reading on the finite labels is integrable for the categorical measure built from real weights.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 108 · EPUB c18.xhtml · [C26.rsCategoricalIntegrable](C26.lean#L9297)

```lean
theorem rsCategoricalIntegrable {n : ℕ} (p f : Fin n → ℝ) :
    Integrable f (rsCategorical p)
```


## Proposition 18.3 · Integrate by weighting the readings.

Under nonnegative weights, the integral of a reading f is the sum of pᵢf(i).

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 108 · EPUB c18.xhtml · [C26.rsCategoricalAverage](C26.lean#L9310)

```lean
theorem rsCategoricalAverage {n : ℕ} (p f : Fin n → ℝ)
    (nonneg : ∀ i, 0 ≤ p i) :
    (∫ i, f i ∂rsCategorical p) = ∑ i, p i * f i
```


## Lemma 18.4 · One weighted Gram entry.

The product of entries a and b of one weighted row is WᵢₐWᵢᵦ/(spᵢ), using zero at a zero denominator.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 108 · EPUB c18.xhtml · [C26.rsWeightedEntry](C26.lean#L9342)

```lean
theorem rsWeightedEntry {n r : ℕ} (s : ℕ)
    (W : Fin n → Fin r → ℝ) (p : Fin n → ℝ) (nonneg : ∀ i, 0 ≤ p i)
    (i : Fin n) (a b : Fin r) :
    rsWeightedRow s W p i a * rsWeightedRow s W p i b = W i a * W i b /
      (s*p i)
```


## Theorem 18.5 · Group all repeated labels.

Fix the sampled labels and let cᵢ count the reads of label i. Replacing the cᵢ copies by one row of weight √(cᵢ/(spᵢ)) preserves every Gram entry.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 109 · EPUB c18.xhtml · [C26.rsGroupWeightedRows](C26.lean#L9362)

```lean
theorem rsGroupWeightedRows {n r s : ℕ} (W : Fin n → Fin r → ℝ)
    (p : Fin n → ℝ) (nonneg : ∀ i, 0 ≤ p i)
    (I : Fin s → Fin n) (a b : Fin r) :
    let c (i : Fin n) := (Finset.univ.filter fun k => I k = i).card
    let u (i : Fin n) := Real.sqrt ((c i:ℝ)/((s:ℝ)*p i))
    (∑ k, rsWeightedRow s W p (I k) a * rsWeightedRow s W p (I k) b) =
      ∑ i, (u i * W i a) * (u i * W i b)
```

- Checked inside [C26.rsGroupWeightedRows / grouping](C26.lean#L9373) · `: (∑ i : Fin n, ∑ k ∈ Finset.univ with I k = i, f i) = ∑ k, f (I k)`

## Theorem 18.6 · The expected sampled Gram matrix is the identity.

If s>0, columns of W are orthonormal, every zero-probability row vanishes and every read has the law p, the expected product sum in entry a,b is the corresponding identity entry.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 109 · EPUB c18.xhtml · [C26.rsWeightedGramMean](C26.lean#L9404)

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

- Checked inside [C26.rsWeightedGramMean / fi](C26.lean#L9416) · `: Integrable f (rsCategorical p)`
- Checked inside [C26.rsWeightedGramMean / each](C26.lean#L9418) · `k : Integrable (fun ω => f (I k ω)) μ`
- Checked inside [C26.rsWeightedGramMean / m](C26.lean#L9422) · `: Measurable f`
- Checked inside [C26.rsWeightedGramMean / eq](C26.lean#L9423) · `(k : Fin s) : (∫ ω, f (I k ω) ∂μ) = (if a = b then 1 else 0) / (s:ℝ)`
- Checked inside [C26.rsWeightedGramMean / s0](C26.lean#L9435) · `: (s:ℝ) ≠ 0`
- Checked inside [C26.rsWeightedGramMean / sn](C26.lean#L9439) · `: (s:ℝ) ≠ 0`

## Lemma 18.7 · Zero score means a zero row.

A row whose score vanishes has every coordinate zero.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 110 · EPUB c18.xhtml · [C26.rsZeroScoreRow](C26.lean#L9449)

```lean
theorem rsZeroScoreRow {n r : ℕ} (W : Fin n → Fin r → ℝ)
    (i : Fin n) (hz : rsScore W i = 0) (a : Fin r) : W i a = 0
```

- Checked inside [C26.rsZeroScoreRow / sqz](C26.lean#L9452) · `:= (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz a (Finset.mem_univ _)`

## Corollary 18.8 · Positive scores are enough for support.

The same Gram expectation holds if every positive-score row has positive proposal weight.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 110 · EPUB c18.xhtml · [C26.rsWeightedGramSupport](C26.lean#L9464)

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

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 110 · EPUB c18.xhtml · [C26.rsBlindResponse](C26.lean#L9491)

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

- Checked inside [C26.rsBlindResponse / sn](C26.lean#L9505) · `: (s:ℝ) ≠ 0`

## Lemma 18.10 · Quadratic readings of the weighted row.

The quadratic reading of a weighted row on z is the square of its row reading divided by sp.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 110 · EPUB c18.xhtml · [C26.rsWeightedOperatorForm](C26.lean#L9529)

```lean
theorem rsWeightedOperatorForm {n r : ℕ} (W : Fin n → Fin r → ℝ)
    (i : Fin n) (s p : ℝ) (z : EuclideanSpace ℝ (Fin r)) :
    let v : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (W i)
    ⟪z,rsWeightedOuter v s p z⟫_ℝ = (∑ a, W i a*z a)^2/(s*p)
```

- Checked inside [C26.rsWeightedOperatorForm / read](C26.lean#L9534) · `: ⟪v,z⟫_ℝ = ∑ a, W i a*z a`
- Checked inside [C26.rsWeightedOperatorForm / flip](C26.lean#L9536) · `: ⟪z,v⟫_ℝ = ⟪v,z⟫_ℝ`

## Proposition 18.11 · One weighted row is positive.

The rank-one operator for v with nonnegative s and p is positive.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 111 · EPUB c18.xhtml · [C26.rsWeightedOuterPositive](C26.lean#L9549)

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

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 111 · EPUB c18.xhtml · [C26.rsWeightedOuterAction](C26.lean#L9563)

```lean
theorem rsWeightedOuterAction {r : ℕ} (v : EuclideanSpace ℝ (Fin r)) (s
  p : ℝ) :
    rsWeightedOuter v s p v = (‖v‖^2/(s*p)) • v ∧
      ∀ z, ⟪v,z⟫_ℝ = 0 → rsWeightedOuter v s p z = 0
```


## Lemma 18.13 · Exact norm of one weighted row.

For nonnegative s and p the operator norm is ‖v‖²/(sp).

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 111 · EPUB c18.xhtml · [C26.rsWeightedOuterNorm](C26.lean#L9581)

```lean
theorem rsWeightedOuterNorm {r : ℕ} (v : EuclideanSpace ℝ (Fin r)) (s p
  : ℝ)
    (hs : 0 ≤ s) (hp : 0 ≤ p) :
    ‖rsWeightedOuter v s p‖ = ‖v‖^2/(s*p)
```


## Proposition 18.14 · A scalar budget bounds every quadratic reading.

For positive s and p, if ℓᵢ≤Bp, the quadratic reading of the weighted row lies between zero and (B/s) times the squared coefficient norm.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 111 · EPUB c18.xhtml · [C26.rsWeightedDirectionalCap](C26.lean#L9596)

```lean
theorem rsWeightedDirectionalCap {n r : ℕ} (W : Fin n → Fin r → ℝ)
    (i : Fin n) (p s B : ℝ) (hp : 0 < p) (hs : 0 < s)
    (budget : rsScore W i ≤ B*p) (z : Fin r → ℝ) :
    let q := (∑ a, W i a * z a)^2 / (s*p)
    0 ≤ q ∧ q ≤ (B/s) * ∑ a, (z a)^2
```

- Checked inside [C26.rsWeightedDirectionalCap / den](C26.lean#L9602) · `: 0 < s*p`

## Theorem 18.15 · From the score budget to the operator norm.

For a selected row i with p>0 and s>0, if ℓᵢ≤Bp, its Gram operator is positive and has norm ℓᵢ/(sp)≤B/s.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 111 · EPUB c18.xhtml · [C26.rsWeightedOperatorCap](C26.lean#L9628)

```lean
theorem rsWeightedOperatorCap {n r : ℕ} (W : Fin n → Fin r → ℝ)
    (i : Fin n) (s p B : ℝ) (hs : 0 < s) (hp : 0 < p)
    (budget : rsScore W i ≤ B*p) :
    let v : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (W i)
    let T := rsWeightedOuter v s p
    T.IsPositive ∧ ‖T‖ = rsScore W i/(s*p) ∧ ‖T‖ ≤ B/s
```

- Checked inside [C26.rsWeightedOperatorCap / score](C26.lean#L9635) · `: ‖v‖^2 = rsScore W i`

## Corollary 18.16 · Every eigenvalue obeys the same bound.

Under the same assumptions, the absolute value of a real eigenvalue with a nonzero eigenvector is at most B/s.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 112 · EPUB c18.xhtml · [C26.rsWeightedEigenvalueCap](C26.lean#L9656)

```lean
theorem rsWeightedEigenvalueCap {n r : ℕ} (W : Fin n → Fin r → ℝ)
    (i : Fin n) (s p B : ℝ) (hs : 0 < s) (hp : 0 < p)
    (budget : rsScore W i ≤ B*p) (z : EuclideanSpace ℝ (Fin r))
    (hz : z ≠ 0) (eigenvalue : ℝ)
    (he : rsWeightedOuter (WithLp.toLp 2 (W i)) s p z = eigenvalue • z)
      :
    |eigenvalue| ≤ B/s
```

- Checked inside [C26.rsWeightedEigenvalueCap / action](C26.lean#L9664) · `:= (rsWeightedOuter v s p).le_opNorm z`

## Lemma 18.17 · Add the budget constraints.

For any finite real scores and weights with sum one, feasibility gives ∑ℓᵢ≤B. At equality every individual constraint is tight.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 112 · EPUB c18.xhtml · [C26.rsScoreBudget](C26.lean#L9682)

```lean
theorem rsScoreBudget {n : ℕ} (l p : Fin n → ℝ) (B : ℝ)
    (psum : ∑ i, p i = 1) (dom : ∀ i, l i ≤ B*p i) :
    (∑ i, l i) ≤ B ∧ ((∑ i, l i) = B → ∀ i, l i = B*p i)
```

- Checked inside [C26.rsScoreBudget / bsum](C26.lean#L9685) · `: ∑ i, B*p i = B`
- Checked inside [C26.rsScoreBudget / zero](C26.lean#L9690) · `: ∑ j, (B*p j - l j) = 0`

## Theorem 18.18 · The unique optimal law is normalized leverage.

For r>0 and an orthonormal-column frame, the weights ℓᵢ/r are nonnegative, sum to one and attain B=r. Every feasible proposal has B≥r, and attaining r forces these weights on every label.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 112 · EPUB c18.xhtml · [C26.rsLeverageOptimal](C26.lean#L9703)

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

- Checked inside [C26.rsLeverageOptimal / R](C26.lean#L9712) · `: 0 < (r:ℝ)`
- Checked inside [C26.rsLeverageOptimal / total](C26.lean#L9713) · `: ∑ i, rsScore W i = (r:ℝ)`
- Checked inside [C26.rsLeverageOptimal / h](C26.lean#L9732) · `:= tight eq.symm i`

## Exercise 18.19 · Two attempts at balance. ★★

Take a table with one solitary row and nine ordinary rows. Compare the least feasible budget when the solitary probability is 1/10, 1/2 or 1/4 and the ordinary probability is divided equally among the nine rows.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 113 · EPUB c18.xhtml · [C26.rsTwoMassesReal](C26.lean#L9750)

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

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 113 · EPUB c18.xhtml · [C26.rsUniformSafeguard](C26.lean#L9776)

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

- Checked inside [C26.rsUniformSafeguard / n0](C26.lean#L9785) · `: (0:ℝ) < n`
- Checked inside [C26.rsUniformSafeguard / g0](C26.lean#L9786) · `: 0 < 1-γ`

## Exercise 18.21 · One quarter for insurance. ★★★

Use one quarter uniform. Show that six as an old budget implies eight as a new budget. Give a new bound without assuming the old budget.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 113 · EPUB c18.xhtml · [C26.rsMixQuarter](C26.lean#L9819)

```lean
theorem rsMixQuarter {n : ℕ} (hn : 0 < n) (p l : Fin n → ℝ)
    (p0 : ∀ i, 0 ≤ p i) (p1 : ∑ i, p i = 1)
    (cap : ∀ i, l i ≤ 1) :
    let q : Fin n → ℝ := fun i => (1-1/4)*p i + (1/4)/(n:ℝ)
    (∀ i, l i ≤ (4*(n:ℝ))*q i) ∧
      ((∀ i, l i ≤ 6*p i) → ∀ i, l i ≤ 8*q i)
```

- Checked inside [C26.rsMixQuarter / res](C26.lean#L9825) · `:= rsUniformSafeguard hn p l p0 p1 cap (1/4) (by norm_num) (by norm_num)`

## Theorem 18.22 · The weight of a single label.

The categorical measure of a singleton is the nonnegative part of the weight at its label.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 114 · EPUB c18.xhtml · [C26.categorical_singleton](C26.lean#L9858)

```lean
theorem categorical_singleton {n : ℕ} (p : Fin n → ℝ) (i : Fin n) :
    rsCategorical p {i} = ENNReal.ofReal (p i)
```


## Theorem 18.23 · Uniform treatment of labels.

Uniform weights assign equal singleton masses to any two labels in a table with m+1 rows.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 114 · EPUB c18.xhtml · [C26.uniform_region_label](C26.lean#L9874)

```lean
theorem uniform_region_label {m : ℕ} (i j : Fin (m+1)) :
    let p : Fin (m+1) → ℝ := fun _ => 1/(m+1:ℝ)
    rsCategorical p {i} = rsCategorical p {j}
```


## Theorem 18.24 · Equal treatment of the two regions.

For m>0, the half-region weights give a probability law that puts mass one half on the solitary label.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 114 · EPUB c18.xhtml · [C26.half_region_law](C26.lean#L9897)

```lean
theorem half_region_law {m : ℕ} (hm : 0 < m) :
    let p := halfRegionWeights m
    IsProbabilityMeasure (rsCategorical p) ∧ rsCategorical p {0} = 1/2
```

- Checked inside [C26.half_region_law / mpos](C26.lean#L9902) · `: (0:ℝ) < m`

## Counterexample 18.25 · Changing the law can change the Gram mean.

Take the one-column frame (1,0). Use a single draw concentrated on the first row and keep the scale from the uniform two-row law. The original Gram entry is one and the expected sampled entry is two.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 114 · EPUB c18.xhtml · [C26.stale_uniform_scaling_bias](C26.lean#L9924)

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

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 114 · EPUB c18.xhtml · [C26.weighted_row_for_zero_probability](C26.lean#L9945)

```lean
theorem weighted_row_for_zero_probability {n r s : ℕ} (p : Fin n → ℝ)
    (W : Fin n → Fin r → ℝ) (i : Fin n) (a : Fin r) (h : p i = 0) :
    rsWeightedRow s W p i a = 0
```


## Theorem 18.27 · Realized labels have positive weights almost surely.

For a finite tuple of reads with the given categorical marginal, almost surely every observed label has positive weight.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 115 · EPUB c18.xhtml · [C26.draws_in_support](C26.lean#L9958)

```lean
theorem draws_in_support {n s : ℕ} (p : Fin n → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (I : Fin s → Ω → Fin n) (law : ∀ k, HasLaw (I k) (rsCategorical p)
      μ) :
    ∀ᵐ ω ∂μ, ∀ k, 0 < p (I k ω)
```


## Theorem 18.28 · The sample matrix implements the read.

Row k of SW has precisely the scaled entries at label I(k).

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 115 · EPUB c18.xhtml · [C26.sampling_matrix_apply](C26.lean#L9994)

```lean
theorem sampling_matrix_apply {n r s : ℕ} (W : Matrix (Fin n) (Fin r)
  ℝ)
    (p : Fin n → ℝ) (I : Fin s → Fin n) (k : Fin s) (a : Fin r) :
    (samplingMatrix p I * W) k a = rsWeightedRow s W p (I k) a
```


## Theorem 18.29 · The sample matrix gives the claimed Gram.

Every entry of (SW)ᵀ(SW) is the sum of the products of the two corresponding returned entries.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 115 · EPUB c18.xhtml · [C26.sampling_matrix_gram](C26.lean#L10010)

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

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 115 · EPUB c18.xhtml · [C26.feasible_at_label](C26.lean#L10028)

```lean
theorem feasible_at_label {l p B : ℝ} (hl : 0 ≤ l) (hp : 0 ≤ p) :
    l ≤ B*p ↔ (p = 0 ∧ l = 0) ∨ (0 < p ∧ l/p ≤ B)
```


## Theorem 18.31 · Mixing proposals mixes their laws.

For nonnegative weights and 0≤γ≤1, the categorical measure of the mixed weights is the corresponding mixture of the original and uniform measures.

Checked inline · 18. Which sampling law buys the smallest bound? · PDF code p. 115 · EPUB c18.xhtml · [C26.categorical_mix](C26.lean#L10043)

```lean
theorem categorical_mix {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i) (γ : ℝ) (hg : 0 ≤ γ) (hg1 : γ ≤ 1) :
    rsCategorical (fun i => (1-γ)*p i + γ/n) =
      ENNReal.ofReal (1-γ) • rsCategorical p +
      ENNReal.ofReal γ • rsCategorical (fun _ => 1/(n:ℝ))
```

- Checked inside [C26.categorical_mix / hc](C26.lean#L10048) · `: 0 ≤ 1-γ`

## Lemma 19.1 · Center two equally likely values.

Four times the centered second moment of an equally likely pair a,b equals (a−b)².

Checked inline · 19. The variance of a sampled Gram matrix · PDF code p. 116 · EPUB c19.xhtml · [C26.rsTwoVariance](C26.lean#L10087)

```lean
theorem rsTwoVariance (a b : Int) :
    2*(a*a+b*b) - (a+b)*(a+b) = (a-b)*(a-b)
```


## Theorem 19.2 · Mean and variance of an independent sample average.

With identical categorical marginals and independent draws, the sample average has the population mean. Its variance is the population second moment minus the squared mean, divided by s.

Checked inline · 19. The variance of a sampled Gram matrix · PDF code p. 116 · EPUB c19.xhtml · [C26.categorical_sample_average_variance](C26.lean#L10100)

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

- Checked inside [C26.categorical_sample_average_variance / probability](C26.lean#L10110) · `: IsProbabilityMeasure μ`
- Checked inside [C26.categorical_sample_average_variance / m](C26.lean#L10114) · `: Measurable f`
- Checked inside [C26.categorical_sample_average_variance / msq](C26.lean#L10115) · `: Measurable (fun i => (f i)^2)`
- Checked inside [C26.categorical_sample_average_variance / eachMean](C26.lean#L10116) · `(k : Fin s) : (∫ ω, reads k ω ∂μ) = first`
- Checked inside [C26.categorical_sample_average_variance / eachSecond](C26.lean#L10120) · `(k : Fin s) : (∫ ω, (reads k ω)^2 ∂μ) = second`
- Checked inside [C26.categorical_sample_average_variance / eachInt](C26.lean#L10124) · `(k : Fin s) : Integrable (reads k) μ`
- Checked inside [C26.categorical_sample_average_variance / eachLp](C26.lean#L10126) · `(k : Fin s) : MemLp (reads k) 2 μ`
- Checked inside [C26.categorical_sample_average_variance / independentReads](C26.lean#L10130) · `: iIndepFun reads μ`
- Checked inside [C26.categorical_sample_average_variance / eachVar](C26.lean#L10132) · `(k : Fin s) : Var[reads k; μ] = second-first^2`
- Checked inside [C26.categorical_sample_average_variance / s0](C26.lean#L10136) · `: (s:ℝ) ≠ 0`
- Checked inside [C26.categorical_sample_average_variance / swap](C26.lean#L10144) · `: (fun ω => ∑ k, reads k ω) = ∑ k, reads k`

## Theorem 19.3 · The centered loss is integrable.

If u is the population mean, the squared difference between the sample average and u is integrable. Its integral equals the variance from the preceding theorem.

Checked inline · 19. The variance of a sampled Gram matrix · PDF code p. 117 · EPUB c19.xhtml · [C26.categorical_centered_square](C26.lean#L10164)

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

- Checked inside [C26.categorical_centered_square / each](C26.lean#L10176) · `(k) : MemLp (read k) 2 μ`
- Checked inside [C26.categorical_centered_square / h](C26.lean#L10177) · `: Integrable (read k) μ`
- Checked inside [C26.categorical_centered_square / hsum](C26.lean#L10182) · `: MemLp (fun ω => ∑ k, read k ω) 2 μ`
- Checked inside [C26.categorical_centered_square / havg](C26.lean#L10184) · `: MemLp avg 2 μ`
- Checked inside [C26.categorical_centered_square / hdiff](C26.lean#L10185) · `: MemLp (fun ω => avg ω-u) 2 μ`
- Checked inside [C26.categorical_centered_square / hz](C26.lean#L10186) · `:= (memLp_two_iff_integrable_sq hdiff.aestronglyMeasurable).mp hdiff`
- Checked inside [C26.categorical_centered_square / res](C26.lean#L10188) · `:= categorical_sample_average_variance hs p f np I ind law`

## Theorem 19.4 · The mean of the reads is the weighted Gram entry.

For nonnegative proposal weights, every entry of G is the sum of the corresponding weighted products of Chapter 18.

Checked inline · 19. The variance of a sampled Gram matrix · PDF code p. 117 · EPUB c19.xhtml · [C26.mean_gram_entry_eq_scaled](C26.lean#L10222)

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

Checked inline · 19. The variance of a sampled Gram matrix · PDF code p. 117 · EPUB c19.xhtml · [C26.actual_gram_eq_mean](C26.lean#L10244)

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

Checked inline · 19. The variance of a sampled Gram matrix · PDF code p. 117 · EPUB c19.xhtml · [C26.gram_second_frob](C26.lean#L10262)

```lean
theorem gram_second_frob {n r : ℕ} (W : Fin n → Fin r → ℝ) (p : Fin n →
  ℝ) :
    (∑ a, ∑ b, ∑ i, p i*(gramRead W p a b i)^2) =
      ∑ i, (rsScore W i)^2/(p i)
```

- Checked inside [C26.gram_second_frob / flip](C26.lean#L10266) · `: (∑ a, ∑ b, ∑ i, p i*(gramRead W p a b i)^2) = ∑ i, ∑ a, ∑ b, p i*(gramRead W p a b i)^2`
- Checked inside [C26.gram_second_frob / scalar](C26.lean#L10275) · `(a b : Fin r) : p i*(gramRead W p a b i)^2 = (W i a*W i b)^2/p i`

## Theorem 19.7 · Exact expected squared Frobenius loss.

Assume s>0, the columns of W are orthonormal, and positive-score rows have positive weight. With independent draws of the categorical law and nonnegative weights, the loss ‖G−I‖² in Frobenius norm is integrable and has expectation (∑ᵢℓᵢ²/pᵢ−r)/s.

Checked inline · 19. The variance of a sampled Gram matrix · PDF code p. 118 · EPUB c19.xhtml · [C26.expected_gram_frobenius_error](C26.lean#L10294)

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

- Checked inside [C26.expected_gram_frobenius_error / first](C26.lean#L10309) · `(a b : Fin r) : ∑ i, p i*Z a b i = δ a b`
- Checked inside [C26.expected_gram_frobenius_error / score](C26.lean#L10314) · `: rsScore W i = 0`
- Checked inside [C26.expected_gram_frobenius_error / centered](C26.lean#L10320) · `(a b : Fin r) : Integrable (L a b) μ ∧ (∫ ω, L a b ω ∂μ) = ((∑ i, p i*(Z a b i)^2) - (δ a b)^2)/(s:ℝ)`
- Checked inside [C26.expected_gram_frobenius_error / innerInt](C26.lean#L10325) · `(a : Fin r) : Integrable (fun ω => ∑ b, L a b ω) μ`
- Checked inside [C26.expected_gram_frobenius_error / integrated](C26.lean#L10331) · `(a : Fin r) : (∫ ω, ∑ b, L a b ω ∂μ) = ∑ b, ((∑ i, p i*(Z a b i)^2) - (δ a b)^2)/(s:ℝ)`
- Checked inside [C26.expected_gram_frobenius_error / count](C26.lean#L10338) · `: (∑ a : Fin r, ∑ b : Fin r, (δ a b)^2) = (r:ℝ)`

## Proposition 19.8 · Two blocks.

For positive relative weights p,q on two blocks with scores a,b, the excess second moment multiplied by pq equals (aq−bp)².

Checked inline · 19. The variance of a sampled Gram matrix · PDF code p. 118 · EPUB c19.xhtml · [C26.rsImbalance](C26.lean#L10354)

```lean
theorem rsImbalance (a b p q : Int) :
    (p+q)*(a*a*q+b*b*p) - p*q*((a+b)*(a+b)) =
      (a*q-b*p)*(a*q-b*p)
```


## Theorem 19.9 · The excess is a sum of squared slacks.

Let L be the score sum. For normalized weights and zero scores at zero weights, the difference ∑ᵢℓᵢ²/pᵢ−L² equals ∑ᵢ(ℓᵢ−Lpᵢ)²/pᵢ.

Checked inline · 19. The variance of a sampled Gram matrix · PDF code p. 118 · EPUB c19.xhtml · [C26.moment_excess](C26.lean#L10374)

```lean
theorem moment_excess {n : ℕ} (l p : Fin n → ℝ)
    (one : ∑ i, p i = 1) (support : ∀ i, p i = 0 → l i = 0) :
    let L := ∑ i, l i
    (∑ i, (l i)^2/(p i)) - L^2 = ∑ i, (l i - L*p i)^2/(p i)
```

- Checked inside [C26.moment_excess / expand](C26.lean#L10379) · `(i : Fin n) : (l i - L*p i)^2/(p i) = (l i)^2/(p i)-2*L*l i+L^2*p i`

## Theorem 19.10 · The lowest second moment and equality.

Under the preceding support and normalization conditions, nonnegative weights give second moment at least L². Equality holds exactly when every score equals L times its weight.

Checked inline · 19. The variance of a sampled Gram matrix · PDF code p. 119 · EPUB c19.xhtml · [C26.moment_minimum](C26.lean#L10399)

```lean
theorem moment_minimum {n : ℕ} (l p : Fin n → ℝ)
    (nonneg : ∀ i, 0 ≤ p i) (one : ∑ i, p i = 1)
    (support : ∀ i, p i = 0 → l i = 0) :
    let L := ∑ i, l i
    L^2 ≤ ∑ i, (l i)^2/(p i) ∧
      ((∑ i, (l i)^2/(p i)) = L^2 ↔ ∀ i, l i = L*p i)
```

- Checked inside [C26.moment_minimum / id](C26.lean#L10406) · `: (∑ i, (l i)^2/(p i)) - L^2 = ∑ i, (l i-L*p i)^2/(p i)`
- Checked inside [C26.moment_minimum / each](C26.lean#L10408) · `(i : Fin n) : 0 ≤ (l i-L*p i)^2/(p i)`
- Checked inside [C26.moment_minimum / s0](C26.lean#L10415) · `: ∑ i, (l i-L*p i)^2/(p i) = 0`
- Checked inside [C26.moment_minimum / sel](C26.lean#L10419) · `:= (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => each`
- Checked inside [C26.moment_minimum / zz](C26.lean#L10422) · `:= (div_eq_zero_iff.mp sel).resolve_right z`
- Checked inside [C26.moment_minimum / zero](C26.lean#L10426) · `(i : Fin n) : (l i-L*p i)^2/(p i) = 0`

## Theorem 19.11 · Normalized scores attain the minimum.

If scores are nonnegative and L>0, weights ℓᵢ/L are nonnegative, sum to one, satisfy the support condition and give second moment L².

Checked inline · 19. The variance of a sampled Gram matrix · PDF code p. 119 · EPUB c19.xhtml · [C26.leverage_moment_attained](C26.lean#L10440)

```lean
theorem leverage_moment_attained {n : ℕ} (l : Fin n → ℝ)
    (nonneg : ∀ i, 0 ≤ l i) (pos : 0 < ∑ i, l i) :
    let L := ∑ i, l i
    let p (i : Fin n) := l i/L
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
      (∀ i, p i = 0 → l i = 0) ∧ (∑ i, (l i)^2/p i) = L^2
```

- Checked inside [C26.leverage_moment_attained / pn](C26.lean#L10448) · `i : 0 ≤ p i`
- Checked inside [C26.leverage_moment_attained / p1](C26.lean#L10449) · `: ∑ i, p i = 1`
- Checked inside [C26.leverage_moment_attained / ps](C26.lean#L10452) · `i (h : p i = 0) : l i = 0`

## Theorem 19.12 · The sum of the frame scores is the rank.

For an orthonormal-column frame with r columns the score sum is r.

Checked inline · 19. The variance of a sampled Gram matrix · PDF code p. 119 · EPUB c19.xhtml · [C26.frame_score_total](C26.lean#L10467)

```lean
theorem frame_score_total {n r : ℕ} (W : Fin n → Fin r → ℝ)
    (orth : ∀ a b, ∑ i, W i a * W i b = if a = b then 1 else 0) :
    ∑ i, rsScore W i = (r:ℝ)
```


## Theorem 19.13 · A lower bound for every supported law.

For the independent draws of the exact loss theorem, assume also normalized proposal weights. Then the expected squared Frobenius loss is at least r(r−1)/s.

Checked inline · 19. The variance of a sampled Gram matrix · PDF code p. 119 · EPUB c19.xhtml · [C26.gram_frobenius_loss_minimum_bound](C26.lean#L10498)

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

- Checked inside [C26.gram_frobenius_loss_minimum_bound / zero](C26.lean#L10509) · `(i) (z : p i = 0) : rsScore W i = 0`
- Checked inside [C26.gram_frobenius_loss_minimum_bound / low](C26.lean#L10513) · `:= (moment_minimum (rsScore W) p np one zero).1`
- Checked inside [C26.gram_frobenius_loss_minimum_bound / eq](C26.lean#L10515) · `:= (expected_gram_frobenius_error hs W p np orth support I ind law).2`
- Checked inside [C26.gram_frobenius_loss_minimum_bound / same](C26.lean#L10517) · `(ω) : frobSquare (meanGram W p I ω - 1) = ∑ a, ∑ b, (meanGram W p I ω a b - (if a = b then 1 else 0))^2`

## Theorem 19.14 · The exact loss at leverage sampling.

When r,s are positive and the proposal uses normalized leverage, the squared Frobenius loss is integrable and has expectation r(r−1)/s.

Checked inline · 19. The variance of a sampled Gram matrix · PDF code p. 120 · EPUB c19.xhtml · [C26.leverage_gram_moments](C26.lean#L10534)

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

- Checked inside [C26.leverage_gram_moments / r0](C26.lean#L10547) · `: 0 < (r:ℝ)`
- Checked inside [C26.leverage_gram_moments / nscore](C26.lean#L10548) · `(i) : 0 ≤ rsScore W i`
- Checked inside [C26.leverage_gram_moments / np](C26.lean#L10550) · `(i) : 0 ≤ p i`
- Checked inside [C26.leverage_gram_moments / support](C26.lean#L10551) · `(i) (h : 0 < rsScore W i) : 0 < p i`
- Checked inside [C26.leverage_gram_moments / total](C26.lean#L10552) · `:= frame_score_total W orth`
- Checked inside [C26.leverage_gram_moments / pos](C26.lean#L10553) · `: 0 < ∑ i, rsScore W i`
- Checked inside [C26.leverage_gram_moments / opt](C26.lean#L10554) · `:= (leverage_moment_attained (rsScore W) nscore pos).2.2.2`
- Checked inside [C26.leverage_gram_moments / same](C26.lean#L10557) · `(ω) : frobSquare (meanGram W p I ω - 1) = ∑ a, ∑ b, (meanGram W p I ω a b - (if a = b then 1 else 0))^2`
- Checked inside [C26.leverage_gram_moments / eq](C26.lean#L10561) · `:= expected_gram_frobenius_error hs W p np orth support I ind law`

## Theorem 19.15 · Rank one is exact almost surely.

For independent leverage samples of a one-column frame and s>0, the sampled Gram equals the identity almost surely.

Checked inline · 19. The variance of a sampled Gram matrix · PDF code p. 120 · EPUB c19.xhtml · [C26.rank_one_leverage_gram_exact](C26.lean#L10579)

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

- Checked inside [C26.rank_one_leverage_gram_exact / moments](C26.lean#L10591) · `:= leverage_gram_moments (r:=1) (by decide) hs W orth I ind (by simpa using law')`
- Checked inside [C26.rank_one_leverage_gram_exact / intAndZero](C26.lean#L10594) · `: Integrable (fun ω => frobSquare (E ω)) μ ∧ (∫ ω, frobSquare (E ω) ∂μ) = 0`
- Checked inside [C26.rank_one_leverage_gram_exact / nonneg](C26.lean#L10597) · `: 0 ≤ (fun ω => frobSquare (E ω))`
- Checked inside [C26.rank_one_leverage_gram_exact / ae0](C26.lean#L10600) · `:= (integral_eq_zero_iff_of_nonneg nonneg intAndZero.1).mp intAndZero.2`
- Checked inside [C26.rank_one_leverage_gram_exact / E0](C26.lean#L10604) · `: E ω = 0`
- Checked inside [C26.rank_one_leverage_gram_exact / hrow](C26.lean#L10606) · `:= (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp h a (Finset.mem_univ a)`
- Checked inside [C26.rank_one_leverage_gram_exact / hab](C26.lean#L10609) · `:= (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hrow b (Finset.mem_univ b)`

## Theorem 19.16 · Rank two has positive expected error.

For an orthonormal two-column frame and any supported normalized proposal, finitely many positive independent draws have strictly positive expected squared Frobenius loss.

Checked inline · 19. The variance of a sampled Gram matrix · PDF code p. 121 · EPUB c19.xhtml · [C26.rank_two_gram_positive_loss](C26.lean#L10623)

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

- Checked inside [C26.rank_two_gram_positive_loss / bound](C26.lean#L10632) · `:= gram_frobenius_loss_minimum_bound hs W p np one orth support I ind law`

## Exercise 19.17 · When the positive-rank bound vanishes. ★

For a positive natural rank, the numerator r(r−1) is zero precisely when r=1.

Checked inline · 19. The variance of a sampled Gram matrix · PDF code p. 121 · EPUB c19.xhtml · [C26.rsNoVariance](C26.lean#L10647)

```lean
theorem rsNoVariance (r : Nat) (h : 0 < r) :
    r*(r-1) = 0 ↔ r = 1
```


## Theorem 19.18 · Operator norm is bounded by Frobenius norm.

For a real matrix the norm of its Euclidean operator is at most the square root of its squared Frobenius norm.

Checked inline · 19. The variance of a sampled Gram matrix · PDF code p. 121 · EPUB c19.xhtml · [C26.matrix_operator_le_frobenius](C26.lean#L10664)

```lean
theorem matrix_operator_le_frobenius {m n : ℕ} (A : Matrix (Fin m) (Fin
  n) ℝ) :
    ‖matrixOp A‖ ≤ Real.sqrt (frobSquare A)
```

- Checked inside [C26.matrix_operator_le_frobenius / f0](C26.lean#L10667) · `: 0 ≤ frobSquare A`

## Theorem 19.19 · Markov control of operator error.

On a finite measure space with integrable squared Frobenius loss, the measure of operator error greater than ε>0 is at most the integral of that loss divided by ε².

Checked inline · 19. The variance of a sampled Gram matrix · PDF code p. 121 · EPUB c19.xhtml · [C26.matrix_operator_markov](C26.lean#L10692)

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

- Checked inside [C26.matrix_operator_markov / nonneg](C26.lean#L10700) · `(ω : Ω) : 0 ≤ frobSquare (A ω)`
- Checked inside [C26.matrix_operator_markov / incl](C26.lean#L10703) · `: {ω | ε < ‖matrixOp (A ω)‖} ⊆ {ω | ε^2 ≤ frobSquare (A ω)}`
- Checked inside [C26.matrix_operator_markov / up](C26.lean#L10706) · `: ε ≤ Real.sqrt (frobSquare (A ω))`
- Checked inside [C26.matrix_operator_markov / squared](C26.lean#L10709) · `:= (sq_le_sq₀ he.le (Real.sqrt_nonneg _)).mpr up`
- Checked inside [C26.matrix_operator_markov / m](C26.lean#L10712) · `:= mul_meas_ge_le_integral_of_nonneg (ae_of_all μ nonneg) int (ε^2)`
- Checked inside [C26.matrix_operator_markov / eps2](C26.lean#L10714) · `: 0 < ε^2`

## Theorem 19.20 · Failure probability at the optimal proposal.

With positive rank and draw count and independent leverage sampling, the probability of operator error greater than ε>0 is at most r(r−1)/(sε²).

Checked inline · 19. The variance of a sampled Gram matrix · PDF code p. 122 · EPUB c19.xhtml · [C26.leverage_gram_operator_risk](C26.lean#L10726)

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

- Checked inside [C26.leverage_gram_operator_risk / moments](C26.lean#L10741) · `:= leverage_gram_moments hr hs W orth I ind law`
- Checked inside [C26.leverage_gram_operator_risk / bound](C26.lean#L10744) · `:= matrix_operator_markov E moments.1 ε he`

## Exercise 19.21 · The elementary bill. ★★

For r=100, ε=1/4 and risk tolerance 1/100, find the least integer sample count certified by this estimate.

Checked inline · 19. The variance of a sampled Gram matrix · PDF code p. 122 · EPUB c19.xhtml · [C26.rsMarkov](C26.lean#L10758)

```lean
theorem rsMarkov (s : Nat) :
    100*(100-1)*16*100 ≤ s ↔ 15840000 ≤ s
```


## Example 19.22 · The same mean and different risks.

Consider the unit column with two equal positive entries. Draw one row with probabilities p and q, both positive and adding to one. The sampled Gram scalar has mean one and expected squared error (p−q)²/(4pq). The error vanishes exactly for equal weights.

Checked inline · 19. The variance of a sampled Gram matrix · PDF code p. 122 · EPUB c19.xhtml · [C26.cfEqualColumn](C26.lean#L10779)

```lean
theorem cfEqualColumn {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (mass : p+q = 1) :
    let a := 1/(2*p)
    let b := 1/(2*q)
    let risk := p*(a-1)^2 + q*(b-1)^2
    p*a+q*b = 1 ∧ risk = (p-q)^2/(4*p*q) ∧ (risk = 0 ↔ p = q)
```

- Checked inside [C26.cfEqualColumn / ea](C26.lean#L10786) · `: a-1 = (q-p)/(2*p)`
- Checked inside [C26.cfEqualColumn / eb](C26.lean#L10790) · `: b-1 = (p-q)/(2*q)`
- Checked inside [C26.cfEqualColumn / eq](C26.lean#L10794) · `: risk = (p-q)^2/(4*p*q)`

## Exercise 19.23 · Miss a risk target by as much as you wish. ★★★

Given D ≥ 0, choose positive p and q as in Example 19.22 for which the expected squared error is strictly greater than D. Keep the same unit column and the same number of samples.

Checked inline · 19. The variance of a sampled Gram matrix · PDF code p. 122 · EPUB c19.xhtml · [C26.cfUnboundedRowRisk](C26.lean#L10815)

```lean
theorem cfUnboundedRowRisk (D : ℝ) (hd : 0 ≤ D) :
    ∃ p q : ℝ, 0 < p ∧ 0 < q ∧ p+q = 1 ∧
      D < (p-q)^2/(4*p*q)
```

- Checked inside [C26.cfUnboundedRowRisk / hp](C26.lean#L10820) · `: 0 < p`
- Checked inside [C26.cfUnboundedRowRisk / hs](C26.lean#L10821) · `: p ≤ 1/4`
- Checked inside [C26.cfUnboundedRowRisk / hq](C26.lean#L10825) · `: 0 < q`
- Checked inside [C26.cfUnboundedRowRisk / eq](C26.lean#L10826) · `: 4*p*(D+1) = 1`
- Checked inside [C26.cfUnboundedRowRisk / mass](C26.lean#L10827) · `: p+q = 1`
- Checked inside [C26.cfUnboundedRowRisk / id](C26.lean#L10828) · `: (p-q)^2 = 1-4*p*q`

## Theorem 20.1 · The scalar exponential chord.

For any real tilt θ, positive R, and 0≤x≤R, exp(θx)≤1+x(exp(θR)−1)/R.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 123 · EPUB c20.xhtml · [C26.exp_chord](C26.lean#L10860)

```lean
theorem exp_chord (θ R x : ℝ) (hR : 0 < R) (hx0 : 0 ≤ x) (hxR : x ≤ R)
  :
    Real.exp (θ*x) ≤ 1 + ((Real.exp (θ*R) - 1)/R)*x
```

- Checked inside [C26.exp_chord / b0](C26.lean#L10864) · `: 0 ≤ b`
- Checked inside [C26.exp_chord / b1](C26.lean#L10865) · `: b ≤ 1`
- Checked inside [C26.exp_chord / hb](C26.lean#L10866) · `: b*R = x`
- Checked inside [C26.exp_chord / h](C26.lean#L10867) · `:= convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (θ*R)) (sub_nonneg.mpr b1) b0 (sub_add_cancel 1 b)`
- Checked inside [C26.exp_chord / arg](C26.lean#L10871) · `: b*(θ*R) = θ*x`

## Theorem 20.2 · Exponentiate in an eigenbasis.

For a real symmetric matrix A, the matrix exponential of θA is diagonal in an orthonormal eigenbasis of A, with entries exp(θλᵢ).

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 123 · EPUB c20.xhtml · [C26.exp_in_eigenbasis](C26.lean#L10885)

```lean
theorem exp_in_eigenbasis {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (h : A.IsHermitian) (θ : ℝ) :
    NormedSpace.exp (θ • A) =
      conjStarAlgAut ℝ _ h.eigenvectorUnitary
        (diagonal (fun i => Real.exp (θ*h.eigenvalues i)))
```

- Checked inside [C26.exp_in_eigenbasis / diag](C26.lean#L10891) · `: F (diagonal h.eigenvalues) = A`
- Checked inside [C26.exp_in_eigenbasis / sd](C26.lean#L10897) · `: θ • A = F (diagonal (fun i => θ*h.eigenvalues i))`

## Theorem 20.3 · The trace is the sum of exponentials.

The trace of exp(θA) is ∑ᵢ exp(θλᵢ).

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 123 · EPUB c20.xhtml · [C26.trace_exp_eigenvalues](C26.lean#L10920)

```lean
theorem trace_exp_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (h : A.IsHermitian) (θ : ℝ) :
    (NormedSpace.exp (θ • A)).trace = ∑ i, Real.exp (θ*h.eigenvalues i)
```


## Theorem 20.4 · One eigenvalue detects a violation.

If θt≤θλᵢ for one eigenvalue, then exp(θt)≤tr exp(θA).

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 124 · EPUB c20.xhtml · [C26.trace_exp_bounds_eigenvalue](C26.lean#L10935)

```lean
theorem trace_exp_bounds_eigenvalue {n : Type*} [Fintype n]
  [DecidableEq n]
    (A : Matrix n n ℝ) (h : A.IsHermitian) (θ threshold : ℝ)
    (i : n) (hi : θ*threshold ≤ θ*h.eigenvalues i) :
    Real.exp (θ*threshold) ≤ (NormedSpace.exp (θ • A)).trace
```


## Theorem 20.5 · Lift the chord to symmetric matrices.

If A is real symmetric with eigenvalues between 0 and R, the difference I+(exp(θR)−1)A/R−exp(θA) is positive semidefinite.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 124 · EPUB c20.xhtml · [C26.exp_chord_psd](C26.lean#L10953)

```lean
theorem exp_chord_psd {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (h : A.IsHermitian) (θ R : ℝ) (hR : 0 < R)
    (lo : ∀ i, 0 ≤ h.eigenvalues i) (hi : ∀ i, h.eigenvalues i ≤ R) :
    (1 + ((Real.exp (θ*R)-1)/R) • A - NormedSpace.exp (θ •
      A)).PosSemidef
```

- Checked inside [C26.exp_chord_psd / diag](C26.lean#L10961) · `: F (diagonal h.eigenvalues) = A`
- Checked inside [C26.exp_chord_psd / hed](C26.lean#L10965) · `:= exp_in_eigenbasis A h θ`
- Checked inside [C26.exp_chord_psd / form](C26.lean#L10968) · `: 1 + c • A - NormedSpace.exp (θ • A) = F (diagonal d)`
- Checked inside [C26.exp_chord_psd / hd](C26.lean#L10981) · `: (diagonal d).PosSemidef`

## Theorem 20.6 · Positivity of the matrix exponential.

The exponential of any real multiple of a real symmetric matrix is positive semidefinite.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 124 · EPUB c20.xhtml · [C26.exp_is_psd](C26.lean#L10997)

```lean
theorem exp_is_psd {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (h : A.IsHermitian) (θ : ℝ) :
    (NormedSpace.exp (θ • A)).PosSemidef
```

- Checked inside [C26.exp_is_psd / hp](C26.lean#L11001) · `: (diagonal (fun i => Real.exp (θ*h.eigenvalues i))).PosSemidef`

## Theorem 20.7 · Trace of a product of two positive matrices.

For positive semidefinite A and B, tr(AB)≥0.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 124 · EPUB c20.xhtml · [C26.trace_product_nonneg](C26.lean#L11016)

```lean
theorem trace_product_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A*B).trace
```

- Checked inside [C26.trace_product_nonneg / hC](C26.lean#L11022) · `: C.PosSemidef`
- Checked inside [C26.trace_product_nonneg / spectral](C26.lean#L11025) · `: A = U*D*star U`

## Theorem 20.8 · Compare traces against a positive factor.

If A and C−B are positive semidefinite, then tr(AB)≤tr(AC).

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 125 · EPUB c20.xhtml · [C26.trace_product_mono](C26.lean#L11049)

```lean
theorem trace_product_mono {n : Type*} [Fintype n] [DecidableEq n]
    (A B C : Matrix n n ℝ) (hA : A.PosSemidef) (h : (C-B).PosSemidef) :
    (A*B).trace ≤ (A*C).trace
```

- Checked inside [C26.trace_product_mono / lower](C26.lean#L11052) · `:= trace_product_nonneg A (C-B) hA h`

## Theorem 20.9 · Average the exponential chord.

For a finite table of symmetric matrices with spectrum between 0 and R, take nonnegative weights summing to one. If their weighted mean is mI, the weighted mean of exp(θX) is bounded in quadratic form order by (1+m(exp(θR)−1)/R)I.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 125 · EPUB c20.xhtml · [C26.weighted_exponential_chord](C26.lean#L11064)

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

- Checked inside [C26.weighted_exponential_chord / total](C26.lean#L11075) · `: (∑ i, w i • (1 + c • X i - NormedSpace.exp (θ • X i))).PosSemidef`
- Checked inside [C26.weighted_exponential_chord / const](C26.lean#L11080) · `: (∑ i, w i • (1 : Matrix n n ℝ)) = 1`
- Checked inside [C26.weighted_exponential_chord / lin](C26.lean#L11082) · `: (∑ i, w i • (c • X i)) = (c*mean) • (1 : Matrix n n ℝ)`

## Theorem 20.10 · One trace step.

For fixed symmetric H, assume the weighted exponential mean is at most αI in quadratic form order. Assume also the Golden–Thompson trace comparison for H and each θXᵢ. The weighted trace after one draw is at most α tr exp(H).

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 125 · EPUB c20.xhtml · [C26.trace_step_of_exponential_chord](C26.lean#L11101)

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

- Checked inside [C26.trace_step_of_exponential_chord / epos](C26.lean#L11112) · `: E.PosSemidef`
- Checked inside [C26.trace_step_of_exponential_chord / h](C26.lean#L11113) · `:= trace_product_mono E _ _ epos moment`

## Theorem 20.11 · Iterate the trace step.

For symmetric summands, nonnegative weights, α≥0 and the preceding one-step hypotheses at each symmetric partial sum, the depth-k recursive average is at most αᵏ tr exp(H).

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 125 · EPUB c20.xhtml · [C26.trace_read_average_bound](C26.lean#L11144)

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

- Checked inside [C26.trace_read_average_bound / hh](C26.lean#L11158) · `(i) : (H+θ • X i).IsHermitian`

## Theorem 20.12 · Bound the scalar multiplier.

For a positive sample count s and R>0 with sR≥1, α=1+(exp(θR)−1)/(sR) is positive and αˢ≤exp((exp(θR)−1)/R).

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 126 · EPUB c20.xhtml · [C26.trace_growth_scalar_bound](C26.lean#L11181)

```lean
theorem trace_growth_scalar_bound (θ R : ℝ) (s : ℕ)
    (hR : 0 < R) (hs : 0 < s) (hsize : 1 ≤ (s:ℝ)*R) :
    let α := 1+(Real.exp (θ*R)-1)/((s:ℝ)*R)
    0 < α ∧ α^s ≤ Real.exp ((Real.exp (θ*R)-1)/R)
```

- Checked inside [C26.trace_growth_scalar_bound / sp](C26.lean#L11187) · `: 0 < (s:ℝ)`
- Checked inside [C26.trace_growth_scalar_bound / den](C26.lean#L11188) · `: 0 < (s:ℝ)*R`
- Checked inside [C26.trace_growth_scalar_bound / qp](C26.lean#L11189) · `: 0 < 1+q`
- Checked inside [C26.trace_growth_scalar_bound / ex](C26.lean#L11195) · `: 1+q ≤ Real.exp q`
- Checked inside [C26.trace_growth_scalar_bound / move](C26.lean#L11197) · `: (s:ℝ)*q = t/R`

## Theorem 20.13 · Each weighted outer product is positive.

The row contribution formed from the square-root-scaled row is positive semidefinite.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 126 · EPUB c20.xhtml · [C26.row_psd](C26.lean#L11225)

```lean
theorem row_psd {n r : ℕ} (s : ℕ) (W : Fin n → Fin r → ℝ)
    (p : Fin n → ℝ) (i : Fin n) :
    (rowContribution s W p i).PosSemidef
```


## Theorem 20.14 · The sum is the sampled Gram.

For a fixed tuple of row labels, the sum of their row contribution matrices is (SW)ᵀ(SW).

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 126 · EPUB c20.xhtml · [C26.sum_rows_is_gram](C26.lean#L11239)

```lean
theorem sum_rows_is_gram {n r s : ℕ} (W : Matrix (Fin n) (Fin r) ℝ)
    (p : Fin n → ℝ) (I : Fin s → Fin n) :
    let A := C26.samplingMatrix p I * W
    ∑ k, rowContribution s W p (I k) = A.transpose * A
```


## Theorem 20.15 · The mean of one contribution.

With orthonormal columns, a positive draw count s, nonnegative weights and support on every positive-score row, the weighted mean of one row contribution is I/s.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 126 · EPUB c20.xhtml · [C26.mean_single_row](C26.lean#L11256)

```lean
theorem mean_single_row {n r s : ℕ} (hs : 0 < s)
    (W : Fin n → Fin r → ℝ) (p : Fin n → ℝ)
    (np : ∀ i, 0 ≤ p i)
    (support : ∀ i, 0 < C26.rsScore W i → 0 < p i)
    (orth : ∀ a b, ∑ i, W i a * W i b = if a=b then 1 else 0) :
    ∑ i, p i • rowContribution s W p i =
      ((s:ℝ)⁻¹) • (1 : Matrix (Fin r) (Fin r) ℝ)
```

- Checked inside [C26.mean_single_row / score](C26.lean#L11271) · `: C26.rsScore W i=0`
- Checked inside [C26.mean_single_row / spos](C26.lean#L11276) · `: (s:ℝ) ≠ 0`

## Theorem 20.16 · The trace reads the row score.

With nonnegative weights, the trace of one row contribution is ℓᵢ/(spᵢ), using the total inverse convention.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 127 · EPUB c20.xhtml · [C26.row_trace](C26.lean#L11287)

```lean
theorem row_trace {n r : ℕ} (s : ℕ) (W : Fin n → Fin r → ℝ)
    (p : Fin n → ℝ) (np : ∀ i, 0 ≤ p i) (i : Fin n) :
    (rowContribution s W p i).trace = C26.rsScore W i/((s:ℝ)*p i)
```


## Theorem 20.17 · Every row eigenvalue obeys the budget.

If s>0, B≥0 and ℓᵢ≤Bpᵢ, each eigenvalue of the row contribution is at most B/s.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 127 · EPUB c20.xhtml · [C26.row_eigenvalue_cap](C26.lean#L11304)

```lean
theorem row_eigenvalue_cap {n r s : ℕ} (hs : 0 < s)
    (W : Fin n → Fin r → ℝ) (p : Fin n → ℝ) (np : ∀ i, 0 ≤ p i)
    (B : ℝ) (hB : 0 ≤ B) (i : Fin n) (bound : C26.rsScore W i ≤ B*p i)
    (j : Fin r) :
    (row_psd s W p i).isHermitian.eigenvalues j ≤ B/(s:ℝ)
```

- Checked inside [C26.row_eigenvalue_cap / one](C26.lean#L11310) · `: h.isHermitian.eigenvalues j ≤ (rowContribution s W p i).trace`
- Checked inside [C26.row_eigenvalue_cap / sp](C26.lean#L11320) · `: 0 < (s:ℝ)`

## Theorem 20.18 · The joint law is a product.

A finite tuple of independent measurable reads with categorical marginals has their product law.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 127 · EPUB c20.xhtml · [C26.independent_tuple_law](C26.lean#L11338)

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

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 127 · EPUB c20.xhtml · [C26.product_atom_mass](C26.lean#L11358)

```lean
theorem product_atom_mass {n s : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i=1) (x : Fin s → Fin n) :
    (Measure.pi (fun _ : Fin s => C26.rsCategorical p)) {x} =
      ∏ k, ENNReal.ofReal (p (x k))
```


## Theorem 20.20 · Integrate over finite atoms.

On a finite space with measurable singletons and finite measure, the integral of any real function is the sum of its values times the singleton masses.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 128 · EPUB c20.xhtml · [C26.finite_integral_atoms](C26.lean#L11375)

```lean
theorem finite_integral_atoms {E : Type*} [Fintype E] [MeasurableSpace
  E]
    [MeasurableSingletonClass E] (ν : Measure E) [IsFiniteMeasure ν] (f
      : E → ℝ) :
    (∫ x, f x ∂ν) = ∑ x, (ν {x}).toReal * f x
```

- Checked inside [C26.finite_integral_atoms / whole](C26.lean#L11381) · `: ν = ∑ x : E, ν {x} • Measure.dirac x`
- Checked inside [C26.finite_integral_atoms / int](C26.lean#L11384) · `(x : E) : Integrable f (ν {x} • Measure.dirac x)`

## Theorem 20.21 · Integrate a function of actual reads.

For independent reads with normalized categorical weights, the integral of a real function of the read tuple equals its finite sum with product weights.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 128 · EPUB c20.xhtml · [C26.integrate_independent_tuple](C26.lean#L11401)

```lean
theorem integrate_independent_tuple {n s : ℕ}
    (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i=1)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (I : Fin s → Ω → Fin n) (ind : iIndepFun I μ)
    (law : ∀ k, HasLaw (I k) (C26.rsCategorical p) μ) (F : (Fin s → Fin
      n) → ℝ) :
    (∫ ω, F (fun k => I k ω) ∂μ) = ∑ x, (∏ k, p (x k)) * F x
```

- Checked inside [C26.integrate_independent_tuple / joint](C26.lean#L11410) · `:= independent_tuple_law p I ind law`
- Checked inside [C26.integrate_independent_tuple / fm](C26.lean#L11411) · `: Measurable F`

## Theorem 20.22 · Identify the recursive expectation.

The recursive trace average equals the finite sum over complete read tuples weighted by the product of their weights.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 128 · EPUB c20.xhtml · [C26.trace_read_average_eq_sum](C26.lean#L11426)

```lean
theorem trace_read_average_eq_sum {n r : ℕ} (w : Fin n → ℝ)
    (X : Fin n → Matrix (Fin r) (Fin r) ℝ) (θ : ℝ) (s : ℕ)
    (H : Matrix (Fin r) (Fin r) ℝ) :
    traceReadAverage w X θ s H =
      ∑ labels : Fin s → Fin n, (∏ k, w (labels k)) *
        (NormedSpace.exp (H + θ • ∑ k, X (labels k))).trace
```

- Checked inside [C26.trace_read_average_eq_sum / reidx](C26.lean#L11438) · `:= (Fin.consEquiv (fun _ : Fin (s+1) => Fin n)).sum_comp F`

## Lemma 20.23 · The numerator after clearing denominators.

For integer x, the expression (2+x)²−4(1+x) is x².

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 128 · EPUB c20.xhtml · [C26.rsDerivative](C26.lean#L11464)

```lean
theorem rsDerivative (x : Int) :
    (2+x)*(2+x)-4*(1+x) = x*x
```


## Theorem 20.24 · The upper logarithmic comparison.

For x≥0, log(1+x)≥2x/(2+x).

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 129 · EPUB c20.xhtml · [C26.upper_log_by_derivative](C26.lean#L11477)

```lean
theorem upper_log_by_derivative (e : ℝ) (he : 0 ≤ e) :
    2*e/(2+e) ≤ Real.log (1+e)
```

- Checked inside [C26.upper_log_by_derivative / p₁](C26.lean#L11481) · `(x : ℝ) (hx : x ∈ Set.uIcc 0 e) : 0 < 1+x`
- Checked inside [C26.upper_log_by_derivative / p₂](C26.lean#L11484) · `(x : ℝ) (hx : x ∈ Set.uIcc 0 e) : 0 < 2+x`
- Checked inside [C26.upper_log_by_derivative / deriv](C26.lean#L11486) · `(x : ℝ) (hx : x ∈ Set.uIcc 0 e) : HasDerivAt f (g x) x`
- Checked inside [C26.upper_log_by_derivative / a](C26.lean#L11488) · `:= ((hasDerivAt_id x).const_add 1).log (p₁ x hx).ne'`
- Checked inside [C26.upper_log_by_derivative / b](C26.lean#L11489) · `:= ((hasDerivAt_id x).const_mul (2:ℝ)).div ((hasDerivAt_id x).const_add 2) (p₂ x hx).ne'`
- Checked inside [C26.upper_log_by_derivative / cont](C26.lean#L11496) · `: ContinuousOn g (Set.uIcc 0 e)`
- Checked inside [C26.upper_log_by_derivative / fundamental](C26.lean#L11502) · `:= intervalIntegral.integral_eq_sub_of_hasDerivAt deriv cont.intervalIntegrable`
- Checked inside [C26.upper_log_by_derivative / nonneg](C26.lean#L11505) · `: 0 ≤ ∫ x in 0..e, g x`
- Checked inside [C26.upper_log_by_derivative / hu](C26.lean#L11508) · `: x ∈ Set.uIcc (0:ℝ) e`

## Theorem 20.25 · Simplify the two scalar rates.

For 0≤ε<1, the lower-tail rate ε+(1−ε)log(1−ε) is at least ε²/2, and the upper-tail rate (1+ε)log(1+ε)−ε is at least ε²/3.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 129 · EPUB c20.xhtml · [C26.chernoff_rates](C26.lean#L11523)

```lean
theorem chernoff_rates (e : ℝ) (he : 0 ≤ e) (h1 : e < 1) :
    e^2/2 ≤ e+(1-e)*Real.log (1-e) ∧
      e^2/3 ≤ (1+e)*Real.log (1+e)-e
```

- Checked inside [C26.chernoff_rates / plus](C26.lean#L11526) · `(x : ℝ) (hx : x ∈ Set.uIcc 0 e) : 0 < 1+x`
- Checked inside [C26.chernoff_rates / minus](C26.lean#L11529) · `(x : ℝ) (hx : x ∈ Set.uIcc 0 e) : 0 < 1-x`
- Checked inside [C26.chernoff_rates / ip](C26.lean#L11532) · `: IntervalIntegrable (fun x => Real.log (1+x)) volume 0 e`
- Checked inside [C26.chernoff_rates / im](C26.lean#L11535) · `: IntervalIntegrable (fun x => -Real.log (1-x)) volume 0 e`
- Checked inside [C26.chernoff_rates / ep](C26.lean#L11538) · `:= intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => (1+x)*Real.log (1+x)-x) (fun x hx => by have a := (hasDerivAt_id x).const_add 1 have b := a.log (plus x hx).ne' convert (a.mul b).sub (hasDerivAt_id x) using 1 · rfl · simp only [id_eq, one_mul] field_simp [(plus x hx).ne'] ring) ip`
- Checked inside [C26.chernoff_rates / a](C26.lean#L11541) · `:= (hasDerivAt_id x).const_add 1`
- Checked inside [C26.chernoff_rates / b](C26.lean#L11542) · `:= a.log (plus x hx).ne'`
- Checked inside [C26.chernoff_rates / em](C26.lean#L11548) · `:= intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => x+(1-x)*Real.log (1-x)) (fun x hx => by have a := (hasDerivAt_id x).const_sub 1 have b := a.log (minus x hx).ne' convert (hasDerivAt_id x).add (a.mul b) using 1 · rfl · simp only [id_eq] field_simp [(minus x hx).ne'] ring) im`
- Checked inside [C26.chernoff_rates / a](C26.lean#L11551) · `:= (hasDerivAt_id x).const_sub 1`
- Checked inside [C26.chernoff_rates / b](C26.lean#L11552) · `:= a.log (minus x hx).ne'`
- Checked inside [C26.chernoff_rates / h](C26.lean#L11559) · `:= intervalIntegral.integral_mono_on he (continuous_id.intervalIntegrable 0 e) im (fun x hx => by have hu : x ∈ Set.uIcc (0:ℝ) e := by simpa [Set.uIcc_of_le he] using hx exact show x ≤ -Real.log (1-x) by linarith [Real.log_le_sub_one_of_pos (minus x hu)])`
- Checked inside [C26.chernoff_rates / hu](C26.lean#L11561) · `: x ∈ Set.uIcc (0:ℝ) e`
- Checked inside [C26.chernoff_rates / h](C26.lean#L11566) · `:= intervalIntegral.integral_mono_on he ((continuous_id.const_mul (2:ℝ)).div_const 3 |>.intervalIntegrable 0 e) ip (fun x hx => by have denom : 0 < 2+x := by linarith [hx.1] have le : 2*x/3 ≤ 2*x/(2+x) := by apply (le_div_iff₀ denom).2 nlinarith [mul_nonneg hx.1 (show 0 ≤ 1-x by linarith [hx.2])] exact le.trans (upper_log_by_derivative x hx.1))`
- Checked inside [C26.chernoff_rates / denom](C26.lean#L11570) · `: 0 < 2+x`
- Checked inside [C26.chernoff_rates / le](C26.lean#L11571) · `: 2*x/3 ≤ 2*x/(2+x)`
- Checked inside [C26.chernoff_rates / twice](C26.lean#L11575) · `: (∫ x : ℝ in 0..e, 2*x) = e^2`

## Theorem 20.26 · Combine the two events.

Given the two spectral-rate bounds with common positive R and nonnegative dimension factor r, the union has measure at most 2r exp(−ε²/(3R)).

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 130 · EPUB c20.xhtml · [C26.combine_chernoff_tails](C26.lean#L11593)

```lean
theorem combine_chernoff_tails {Ω : Type*} [MeasurableSpace Ω] {μ :
  Measure Ω}
    (L U : Set Ω) (r R e : ℝ) (hr : 0 ≤ r) (hR : 0 < R) (he : 0 ≤ e)
      (he1 : e < 1)
    (lower : μ.real L ≤ r * Real.exp (-(e+(1-e)*Real.log (1-e))/R))
    (upper : μ.real U ≤ r * Real.exp (-((1+e)*Real.log (1+e)-e)/R)) :
    μ.real (L ∪ U) ≤ 2*r*Real.exp (-e^2/(3*R))
```

- Checked inside [C26.combine_chernoff_tails / a](C26.lean#L11601) · `: μ.real L ≤ r*Real.exp (-e^2/(3*R))`
- Checked inside [C26.combine_chernoff_tails / b](C26.lean#L11606) · `: μ.real U ≤ r*Real.exp (-e^2/(3*R))`

## Theorem 20.27 · Solve the draw-count inequality.

For positive r, B, δ and ε, a draw count at least 3B log(2r/δ)/ε² makes 2r exp(−sε²/(3B)) at most δ.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 130 · EPUB c20.xhtml · [C26.chernoff_budget](C26.lean#L11623)

```lean
theorem chernoff_budget (r B s e δ : ℝ) (hr : 0 < r) (hB : 0 < B)
    (he : 0 < e) (hd : 0 < δ)
    (hs : 3*B*Real.log (2*r/δ)/e^2 ≤ s) :
    2*r*Real.exp (-(s*e^2)/(3*B)) ≤ δ
```

- Checked inside [C26.chernoff_budget / ep](C26.lean#L11627) · `: 0 < e^2`
- Checked inside [C26.chernoff_budget / den](C26.lean#L11628) · `: 0 < 3*B`
- Checked inside [C26.chernoff_budget / er](C26.lean#L11629) · `: 0 < 2*r/δ`
- Checked inside [C26.chernoff_budget / h](C26.lean#L11630) · `:= (div_le_iff₀ ep).mp hs`
- Checked inside [C26.chernoff_budget / logBound](C26.lean#L11631) · `: Real.log (2*r/δ) ≤ s*e^2/(3*B)`
- Checked inside [C26.chernoff_budget / negBound](C26.lean#L11634) · `: -(s*e^2)/(3*B) ≤ -Real.log (2*r/δ)`

## Theorem 20.28 · A strict logarithmic check.

The natural logarithm of 20,000 is less than 10.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 130 · EPUB c20.xhtml · [C26.log_twenty_thousand_lt_ten](C26.lean#L11651)

```lean
theorem log_twenty_thousand_lt_ten : Real.log (20000:ℝ) < 10
```

- Checked inside [C26.log_twenty_thousand_lt_ten / lowerSeries](C26.lean#L11652) · `:= Real.sum_le_exp_of_nonneg (x:=1) (by positivity) 6`
- Checked inside [C26.log_twenty_thousand_lt_ten / h](C26.lean#L11655) · `: (27/10:ℝ) < Real.exp 1`
- Checked inside [C26.log_twenty_thousand_lt_ten / h10](C26.lean#L11656) · `: (27/10:ℝ)^10 ≤ (Real.exp 1)^10`
- Checked inside [C26.log_twenty_thousand_lt_ten / exp10](C26.lean#L11658) · `: Real.exp 10 = (Real.exp 1)^10`

## Theorem 20.29 · Read quadratic values in the eigenbasis.

If every eigenvalue of a symmetric operator lies between 1−ε and 1+ε, every quadratic reading differs from the vector's squared norm by at most ε times that norm.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 130 · EPUB c20.xhtml · [C26.spectral_band_controls_quadratic](C26.lean#L11673)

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

- Checked inside [C26.spectral_band_controls_quadratic / energy](C26.lean#L11684) · `: (∑ i, (c i)^2) = ‖z‖^2`
- Checked inside [C26.spectral_band_controls_quadratic / h](C26.lean#L11685) · `:= PiLp.norm_sq_eq_of_L2 (fun _ : Fin n => ℝ) (b.repr z)`
- Checked inside [C26.spectral_band_controls_quadratic / quad](C26.lean#L11688) · `: ⟪z,T z⟫_ℝ = ∑ i, eigenvalues i * (c i)^2`
- Checked inside [C26.spectral_band_controls_quadratic / eq](C26.lean#L11692) · `: b.repr (T z) i = eigenvalues i * c i`

## Theorem 20.30 · A Gram matrix is symmetric.

The Euclidean linear map associated with AᵀA is symmetric.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 131 · EPUB c20.xhtml · [C26.gram_symmetric](C26.lean#L11720)

```lean
theorem gram_symmetric {m r : ℕ} (A : Matrix (Fin m) (Fin r) ℝ) :
    (Aᵀ*A).toEuclideanLin.IsSymmetric
```

- Checked inside [C26.gram_symmetric / h](C26.lean#L11723) · `: Aᴴ = Aᵀ`

## Theorem 20.31 · A spectral band embeds the column range.

For a frame W with orthonormal columns and sketch S, the closed spectral band from 1−ε to 1+ε for (SW)ᵀ(SW) implies the same squared-length factors for every vector in the column range of W.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 131 · EPUB c20.xhtml · [C26.gram_band_embeds_range](C26.lean#L11734)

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

- Checked inside [C26.gram_band_embeds_range / energy](C26.lean#L11749) · `: ‖u‖^2 = ∑ j, ((W.mulVec z) j)^2`
- Checked inside [C26.gram_band_embeds_range / form](C26.lean#L11753) · `: ⟪u,(Aᵀ*A).toEuclideanLin u⟫_ℝ = ∑ i, ((S.mulVec (W.mulVec z)) i)^2`
- Checked inside [C26.gram_band_embeds_range / c](C26.lean#L11761) · `:= spectral_band_controls_quadratic finrank_euclideanSpace_fin (Aᵀ*A).toEuclideanLin (gram_symmetric A) e band u`

## Theorem 20.32 · A spectral band controls operator error.

A symmetric operator with all eigenvalues between 1−ε and 1+ε and ε≥0 differs from the identity by at most ε in operator norm.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 131 · EPUB c20.xhtml · [C26.spectral_band_controls_operator](C26.lean#L11774)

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

- Checked inside [C26.spectral_band_controls_operator / energy](C26.lean#L11783) · `(z : E) : ‖z‖^2 = ∑ i, (b.repr z i)^2`
- Checked inside [C26.spectral_band_controls_operator / h](C26.lean#L11784) · `:= PiLp.norm_sq_eq_of_L2 (fun _ : Fin n => ℝ) (b.repr z)`
- Checked inside [C26.spectral_band_controls_operator / eq](C26.lean#L11794) · `: b.repr (T z) i = sym.eigenvalues dim i * b.repr z i`
- Checked inside [C26.spectral_band_controls_operator / h](C26.lean#L11796) · `: |sym.eigenvalues dim i-1| ≤ e`
- Checked inside [C26.spectral_band_controls_operator / hs](C26.lean#L11798) · `: (sym.eigenvalues dim i-1)^2 ≤ e^2`

## Theorem 20.33 · Failure is in one of the two tails.

For a random sampled matrix with the stated strict spectral-tail bounds, operator error greater than ε has measure at most 2r exp(−ε²/(3R)).

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 132 · EPUB c20.xhtml · [C26.gram_operator_risk_from_spectral_tails](C26.lean#L11813)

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

- Checked inside [C26.gram_operator_risk_from_spectral_tails / incl](C26.lean#L11833) · `: {ω | e < ‖(((A ω)ᵀ*(A ω)).toEuclideanLin).toContinuousLinearMap - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin r))‖} ⊆ L ∪ U`
- Checked inside [C26.gram_operator_risk_from_spectral_tails / band](C26.lean#L11839) · `(i) : 1-e ≤ (gram_symmetric (A ω)).eigenvalues finrank_euclideanSpace_fin i ∧ (gram_symmetric (A ω)).eigenvalues finrank_euclideanSpace_fin i ≤ 1+e`

## Theorem 20.34 · A dominated proposal buys a score budget.

If r,β>0 and βℓ/r≤p, then ℓ≤(r/β)p.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 132 · EPUB c20.xhtml · [C26.coverage_implies_budget](C26.lean#L11862)

```lean
theorem coverage_implies_budget (r β l p : ℝ) (hr : 0 < r) (hb : 0 < β)
    (h : β*l/r ≤ p) : l ≤ (r/β)*p
```


## Theorem 20.35 · The coherence budget for uniform reads.

For a nonempty orthonormal-column frame of positive rank, uniform weights satisfy the score budget B=cr, where c=n times the maximum score divided by rank.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 132 · EPUB c20.xhtml · [C26.uniform_law_score_budget](C26.lean#L11877)

```lean
theorem uniform_law_score_budget {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (W : Fin n → Fin r → ℝ)
    (orth : ∀ a b, ∑ i, W i a * W i b = if a = b then 1 else 0) :
    ∃ i : Fin n, (∀ k, C26.rsScore W k ≤ C26.rsScore W i) ∧
      let c := (n:ℝ)*C26.rsScore W i/r
      ∀ k, C26.rsScore W k ≤ (c*r)*(1/(n:ℝ))
```

- Checked inside [C26.uniform_law_score_budget / n0](C26.lean#L11888) · `: (n:ℝ) ≠ 0`
- Checked inside [C26.uniform_law_score_budget / r0](C26.lean#L11889) · `: (r:ℝ) ≠ 0`

## Theorem 20.36 · Evaluate the exponential certificate.

At r=B=100, ε=1/4, and s=48,000, the upper risk bound is at most 1/100.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 132 · EPUB c20.xhtml · [C26.forty_eight_thousand_budget](C26.lean#L11902)

```lean
theorem forty_eight_thousand_budget :
    2*(100:ℝ)*Real.exp (-(48000*(1/4)^2)/(3*100)) ≤ 1/100
```


## Theorem 20.37 · Use a target failure tolerance.

If a random sampled Gram satisfies the two rate bounds with R=B/s and s meets the logarithmic budget, operator error greater than ε has measure at most δ.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 133 · EPUB c20.xhtml · [C26.gram_target_risk_given_matrix_tails](C26.lean#L11915)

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

- Checked inside [C26.gram_target_risk_given_matrix_tails / q](C26.lean#L11932) · `:= gram_operator_risk_from_spectral_tails A e (B/s) he.le he1 (div_pos hB hs) lower upper`
- Checked inside [C26.gram_target_risk_given_matrix_tails / algebra](C26.lean#L11934) · `: -e^2/(3*(B/s)) = -(s*e^2)/(3*B)`

## Theorem 20.38 · Markov at an exponential threshold.

Let μ be a finite measure. If a nonnegative integrable f is at least exp(a) on a set A and its integral is at most r exp(b), then μ(A)≤r exp(b−a).

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 133 · EPUB c20.xhtml · [C26.bounded_trace_moment_event](C26.lean#L11947)

```lean
theorem bounded_trace_moment_event {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {A : Set Ω} (f : Ω → ℝ)
    (nonneg : ∀ ω, 0 ≤ f ω) (fi : Integrable f μ) (a b r : ℝ)
    (major : ∀ ω ∈ A, Real.exp a ≤ f ω)
    (moment : (∫ ω, f ω ∂μ) ≤ r*Real.exp b) :
    μ.real A ≤ r*Real.exp (b-a)
```

- Checked inside [C26.bounded_trace_moment_event / sub](C26.lean#L11953) · `: A ⊆ {ω | Real.exp a ≤ f ω}`
- Checked inside [C26.bounded_trace_moment_event / m](C26.lean#L11954) · `:= mul_meas_ge_le_integral_of_nonneg (ae_of_all μ nonneg) fi (Real.exp a)`

## Theorem 20.39 · Optimize the upper tilt.

Let μ be finite, with R>0 and ε≥0. For each real θ suppose fθ is nonnegative and integrable, and its integral is at most r exp((exp(θR)−1)/R). On a set U suppose fθ≥exp(θ(1+ε)) for θ≥0. Then μ(U)≤r exp(−((1+ε)log(1+ε)−ε)/R).

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 133 · EPUB c20.xhtml · [C26.optimized_trace_upper](C26.lean#L11973)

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

- Checked inside [C26.optimized_trace_upper / p](C26.lean#L11982) · `: 0 < 1+e`
- Checked inside [C26.optimized_trace_upper / θ0](C26.lean#L11983) · `: 0 ≤ θ`
- Checked inside [C26.optimized_trace_upper / q](C26.lean#L11985) · `:= bounded_trace_moment_event (f θ) (nonneg θ) (integ θ) (θ*(1+e)) ((Real.exp (θ*R)-1)/R) r (major θ θ0) (moment θ)`
- Checked inside [C26.optimized_trace_upper / exp](C26.lean#L11987) · `: Real.exp (θ*R) = 1+e`
- Checked inside [C26.optimized_trace_upper / exponent](C26.lean#L11991) · `: ((1+e-1)/R)-θ*(1+e) = -((1+e)*Real.log (1+e)-e)/R`

## Theorem 20.40 · Optimize the lower tilt.

Keep the hypotheses of Theorem 20.39 on μ, R and the family fθ. Take 0≤ε<1. On a set L suppose fθ≥exp(θ(1−ε)) for every θ≤0. Then μ(L)≤r exp(−(ε+(1−ε)log(1−ε))/R).

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 133 · EPUB c20.xhtml · [C26.optimized_trace_lower](C26.lean#L12006)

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

- Checked inside [C26.optimized_trace_lower / p](C26.lean#L12015) · `: 0 < 1-e`
- Checked inside [C26.optimized_trace_lower / θ0](C26.lean#L12016) · `: θ ≤ 0`
- Checked inside [C26.optimized_trace_lower / q](C26.lean#L12019) · `:= bounded_trace_moment_event (f θ) (nonneg θ) (integ θ) (θ*(1-e)) ((Real.exp (θ*R)-1)/R) r (major θ θ0) (moment θ)`
- Checked inside [C26.optimized_trace_lower / exp](C26.lean#L12021) · `: Real.exp (θ*R) = 1-e`
- Checked inside [C26.optimized_trace_lower / exponent](C26.lean#L12025) · `: ((1-e-1)/R)-θ*(1-e) = -(e+(1-e)*Real.log (1-e))/R`

## Theorem 20.41 · The moment of the actual Gram trace.

Under the independent supported sampling law, positive rank and draw count, and the score budget, assume Golden–Thompson for each partial sum and possible row. For R=B/s the integral of the trace of the tilted Gram exponential is at most r exp((exp(θR)−1)/R).

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 134 · EPUB c20.xhtml · [C26.trace_moment_of_weighted_gram](C26.lean#L12044)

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

- Checked inside [C26.trace_moment_of_weighted_gram / sp](C26.lean#L12064) · `: 0 < (s:ℝ)`
- Checked inside [C26.trace_moment_of_weighted_gram / rb](C26.lean#L12065) · `: (r:ℝ) ≤ B`
- Checked inside [C26.trace_moment_of_weighted_gram / hB](C26.lean#L12067) · `: 0 < B`
- Checked inside [C26.trace_moment_of_weighted_gram / R0](C26.lean#L12068) · `: 0 < R`
- Checked inside [C26.trace_moment_of_weighted_gram / size](C26.lean#L12069) · `: 1 ≤ (s:ℝ)*R`
- Checked inside [C26.trace_moment_of_weighted_gram / hX](C26.lean#L12073) · `(i) : (X i).IsHermitian`
- Checked inside [C26.trace_moment_of_weighted_gram / lo](C26.lean#L12074) · `(i j) : 0 ≤ (hX i).eigenvalues j`
- Checked inside [C26.trace_moment_of_weighted_gram / hi](C26.lean#L12076) · `(i j) : (hX i).eigenvalues j ≤ R`
- Checked inside [C26.trace_moment_of_weighted_gram / iso](C26.lean#L12078) · `: ∑ i, p i • X i = ((s:ℝ)⁻¹) • (1 : Matrix (Fin r) (Fin r) ℝ)`
- Checked inside [C26.trace_moment_of_weighted_gram / mgf](C26.lean#L12081) · `:= weighted_exponential_chord X p θ R ((s:ℝ)⁻¹) R0 np p1 hX lo hi iso`
- Checked inside [C26.trace_moment_of_weighted_gram / coefficient](C26.lean#L12083) · `: 1+(Real.exp (θ*R)-1)/R * (s:ℝ)⁻¹ = α`
- Checked inside [C26.trace_moment_of_weighted_gram / ag](C26.lean#L12089) · `:= trace_growth_scalar_bound θ R s R0 hs size`
- Checked inside [C26.trace_moment_of_weighted_gram / htree](C26.lean#L12091) · `:= trace_read_average_bound p X θ α ag.1.le np hX mgf gt s (0 : Matrix (Fin r) (Fin r) ℝ) isHermitian_zero`
- Checked inside [C26.trace_moment_of_weighted_gram / trace0](C26.lean#L12093) · `: (NormedSpace.exp (0 : Matrix (Fin r) (Fin r) ℝ)).trace = (r:ℝ)`
- Checked inside [C26.trace_moment_of_weighted_gram / agree](C26.lean#L12099) · `(ω : Ω) : C26.meanGram W p I ω = ∑ k, X (I k ω)`
- Checked inside [C26.trace_moment_of_weighted_gram / joint](C26.lean#L12102) · `:= integrate_independent_tuple p np p1 I ind law F`
- Checked inside [C26.trace_moment_of_weighted_gram / recover](C26.lean#L12103) · `:= trace_read_average_eq_sum p X θ s (0 : Matrix (Fin r) (Fin r) ℝ)`

## Theorem 20.42 · Finite real readings are integrable.

Every real function on a finite space with measurable singletons is integrable for a finite measure.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 135 · EPUB c20.xhtml · [C26.finite_integrable_atoms](C26.lean#L12124)

```lean
theorem finite_integrable_atoms {E : Type*} [Fintype E]
  [MeasurableSpace E]
    [MeasurableSingletonClass E] (ν : Measure E) [IsFiniteMeasure ν]
    (f : E → ℝ) : Integrable f ν
```

- Checked inside [C26.finite_integrable_atoms / whole](C26.lean#L12129) · `: ν = ∑ x : E, ν {x} • Measure.dirac x`

## Theorem 20.43 · The sampled Gram is positive.

The actual Gram for the specified nonnegative weights is positive semidefinite on every realized draw tuple.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 135 · EPUB c20.xhtml · [C26.mean_gram_psd](C26.lean#L12144)

```lean
theorem mean_gram_psd {n r s : ℕ} (W : Matrix (Fin n) (Fin r) ℝ)
    (p : Fin n → ℝ) (np : ∀ i, 0 ≤ p i) {Ω : Type*}
    (I : Fin s → Ω → Fin n) (ω : Ω) : (C26.meanGram W p I ω).PosSemidef
```

- Checked inside [C26.mean_gram_psd / sum](C26.lean#L12148) · `:= (sum_rows_is_gram W p (fun k => I k ω)).trans (C26.actual_gram_eq_mean W p np I ω)`

## Theorem 20.44 · Both tails for the actual draw.

Assume the hypotheses of Theorem 20.41 for all real tilts. For 0≤ε<1, the probability that the minimum eigenvalue of the sampled Gram is at most 1−ε is bounded by r exp(−(ε+(1−ε)log(1−ε))/R). The probability that its maximum eigenvalue is at least 1+ε is bounded by r exp(−((1+ε)log(1+ε)−ε)/R).

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 135 · EPUB c20.xhtml · [C26.conditional_weighted_gram_spectral_tails](C26.lean#L12161)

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

- Checked inside [C26.conditional_weighted_gram_spectral_tails / R0](C26.lean#L12192) · `: 0 < R`
- Checked inside [C26.conditional_weighted_gram_spectral_tails / nonneg](C26.lean#L12195) · `(θ ω) : 0 ≤ f θ ω`
- Checked inside [C26.conditional_weighted_gram_spectral_tails / integ](C26.lean#L12197) · `(θ) : Integrable (f θ) μ`
- Checked inside [C26.conditional_weighted_gram_spectral_tails / moment](C26.lean#L12204) · `(θ) : (∫ ω, f θ ω ∂μ) ≤ (r:ℝ)*Real.exp ((Real.exp (θ*R)-1)/R)`

## Theorem 20.45 · Equal symmetric matrices have equal spectra.

When symmetric matrices are equal, their eigenvalue functions agree at each index.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 136 · EPUB c20.xhtml · [C26.matrix_eigenvalues_congr](C26.lean#L12229)

```lean
theorem matrix_eigenvalues_congr {r : ℕ} {A B : Matrix (Fin r) (Fin r)
  ℝ}
    (same : A=B) (ha : A.IsHermitian) (hb : B.IsHermitian) (i : Fin r)
      :
    ha.eigenvalues i = hb.eigenvalues i
```


## Theorem 20.46 · Transfer an eigenvalue to matrix indexing.

Every real eigenvalue in the Euclidean map's indexed list occurs in the Hermitian matrix's indexed list.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 136 · EPUB c20.xhtml · [C26.euclidean_eigenvalues_correspond](C26.lean#L12245)

```lean
theorem euclidean_eigenvalues_correspond {r : ℕ} (A : Matrix (Fin r)
  (Fin r) ℝ)
    (h : A.toEuclideanLin.IsSymmetric) (i : Fin r) :
    ∃ j, (isSymmetric_toEuclideanLin_iff.mp h).eigenvalues j =
      h.eigenvalues finrank_euclideanSpace_fin i
```

- Checked inside [C26.euclidean_eigenvalues_correspond / heig](C26.lean#L12252) · `:= h.hasEigenvalue_eigenvalues finrank_euclideanSpace_fin i`

## Theorem 20.47 · Operator risk with the matrix comparison supplied.

Under the independent supported sampling model and Golden–Thompson comparison, the operator error above ε has probability at most 2r exp(−sε²/(3B)).

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 136 · EPUB c20.xhtml · [C26.conditional_weighted_gram_operator_risk](C26.lean#L12267)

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

- Checked inside [C26.conditional_weighted_gram_operator_risk / sp](C26.lean#L12291) · `: 0 < (s:ℝ)`
- Checked inside [C26.conditional_weighted_gram_operator_risk / B0](C26.lean#L12292) · `: 0 < B`
- Checked inside [C26.conditional_weighted_gram_operator_risk / R0](C26.lean#L12294) · `: 0 < R`
- Checked inside [C26.conditional_weighted_gram_operator_risk / eqeigs](C26.lean#L12295) · `(ω) (i : Fin r) : ∃ j, (mean_gram_psd W p np I ω).isHermitian.eigenvalues j = (gram_symmetric (A ω)).eigenvalues finrank_euclideanSpace_fin i`
- Checked inside [C26.conditional_weighted_gram_operator_risk / L](C26.lean#L12308) · `: μ.real {ω | ∃ j, (gram_symmetric (A ω)).eigenvalues finrank_euclideanSpace_fin j < 1-ε} ≤ (r:ℝ)*Real.exp (-(ε+(1-ε)*Real.log (1-ε))/R)`
- Checked inside [C26.conditional_weighted_gram_operator_risk / U](C26.lean#L12317) · `: μ.real {ω | ∃ j, 1+ε < (gram_symmetric (A ω)).eigenvalues finrank_euclideanSpace_fin j} ≤ (r:ℝ)*Real.exp (-((1+ε)*Real.log (1+ε)-ε)/R)`
- Checked inside [C26.conditional_weighted_gram_operator_risk / risk](C26.lean#L12326) · `:= gram_operator_risk_from_spectral_tails (μ:=μ) A ε R he he1 R0 L U`
- Checked inside [C26.conditional_weighted_gram_operator_risk / ex](C26.lean#L12328) · `: -ε^2/(3*R) = -(s:ℝ)*ε^2/(3*B)`

## Theorem 20.48 · The sampling certificate with the comparison supplied.

For rank 100 and 48,000 independent leverage draws, the probability of Gram operator error above 1/4 is at most 1/100 under the same matrix comparison.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 137 · EPUB c20.xhtml · [C26.conditional_leverage_risk_48000](C26.lean#L12342)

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

- Checked inside [C26.conditional_leverage_risk_48000 / rp](C26.lean#L12364) · `: 0 < (r:ℝ)`
- Checked inside [C26.conditional_leverage_risk_48000 / hr](C26.lean#L12365) · `: 0 < r`
- Checked inside [C26.conditional_leverage_risk_48000 / opt](C26.lean#L12366) · `:= C26.rsLeverageOptimal hr W orth`
- Checked inside [C26.conditional_leverage_risk_48000 / np](C26.lean#L12367) · `: ∀ i, 0 ≤ p i`
- Checked inside [C26.conditional_leverage_risk_48000 / p1](C26.lean#L12368) · `: ∑ i, p i=1`
- Checked inside [C26.conditional_leverage_risk_48000 / covered](C26.lean#L12369) · `(i) (hi : 0 < C26.rsScore W i) : 0 < p i`
- Checked inside [C26.conditional_leverage_risk_48000 / bound](C26.lean#L12371) · `(i) : C26.rsScore W i ≤ (r:ℝ)*p i`
- Checked inside [C26.conditional_leverage_risk_48000 / hs](C26.lean#L12373) · `: 0 < s`
- Checked inside [C26.conditional_leverage_risk_48000 / q](C26.lean#L12377) · `:= conditional_weighted_gram_operator_risk hr hs W p np p1 orth covered (r:ℝ) bound I ind law gt (1/4) (by norm_num) (by norm_num)`

## Theorem 20.49 · Golden–Thompson over the reals.

For real symmetric A and B, tr exp(A+B)≤tr(exp(A)exp(B)).

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 137 · EPUB c20.xhtml · [C26.real_golden_thompson](C26.lean#L12397)

```lean
theorem real_golden_thompson {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (NormedSpace.exp (A+B)).trace ≤ (NormedSpace.exp A *
      NormedSpace.exp B).trace
```

- Checked inside [C26.real_golden_thompson / hc](C26.lean#L12402) · `: Continuous f`
- Checked inside [C26.real_golden_thompson / herm](C26.lean#L12404) · `(M : Matrix n n ℝ) (hM : M.IsHermitian) : (f M).IsHermitian`
- Checked inside [C26.real_golden_thompson / eq](C26.lean#L12408) · `: star (M j i) = M i j`
- Checked inside [C26.real_golden_thompson / h](C26.lean#L12410) · `:= golden_thompson (herm A hA) (herm B hB)`
- Checked inside [C26.real_golden_thompson / exp_map](C26.lean#L12412) · `(M : Matrix n n ℝ) : f (NormedSpace.exp M) = NormedSpace.exp (f M)`
- Checked inside [C26.real_golden_thompson / trace_cast](C26.lean#L12418) · `(M : Matrix n n ℝ) : (f M).trace = (M.trace : ℂ)`

## Theorem 20.50 · The weighted Gram concentration theorem.

Let W have r>0 orthonormal columns and sample s>0 rows independently with common probabilities pᵢ. Assume pᵢ>0 at each positive row score ℓᵢ and ℓᵢ≤Bpᵢ at every index. For 0≤ε<1, the probability that the Euclidean operator norm of (SW)ᵀ(SW)−I exceeds ε is at most 2r exp(−sε²/(3B)).

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 137 · EPUB c20.xhtml · [C26.weighted_gram_operator_risk](C26.lean#L12431)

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

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 138 · EPUB c20.xhtml · [C26.leverage_risk_48000](C26.lean#L12461)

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

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 138 · EPUB c20.xhtml · [C26.gram_operator_band_embeds_range](C26.lean#L12489)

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

- Checked inside [C26.gram_operator_band_embeds_range / energy](C26.lean#L12504) · `: ‖u‖^2 = ∑ j, (W.mulVec z j)^2`
- Checked inside [C26.gram_operator_band_embeds_range / form](C26.lean#L12508) · `: ⟪u,(Aᵀ*A).toEuclideanLin u⟫_ℝ = ∑ i, ((S.mulVec (W.mulVec z)) i)^2`
- Checked inside [C26.gram_operator_band_embeds_range / dh](C26.lean#L12516) · `: ‖d u‖ ≤ ε*‖u‖`
- Checked inside [C26.gram_operator_band_embeds_range / dform](C26.lean#L12519) · `: ⟪u,d u⟫_ℝ = (∑ i, (S.mulVec (W.mulVec z) i)^2) - ∑ j, (W.mulVec z j)^2`
- Checked inside [C26.gram_operator_band_embeds_range / bound](C26.lean#L12523) · `: |⟪u,d u⟫_ℝ| ≤ ε*‖u‖^2`

## Theorem 20.53 · The probability of any range violation.

Under the hypotheses of Theorem 20.50, the probability that there exists a vector y in the column range of W with ‖Sy‖² strictly below (1−ε)‖y‖² or strictly above (1+ε)‖y‖² is at most 2r exp(−sε²/(3B)).

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 139 · EPUB c20.xhtml · [C26.weighted_embedding_failure](C26.lean#L12539)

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

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 139 · EPUB c20.xhtml · [C26.rsDominance](C26.lean#L12576)

```lean
theorem rsDominance (a d r l p : Nat)
    (h : a*l ≤ d*(r*p)) : l*a ≤ d*r*p
```


## Exercise 20.55 · Reproduce the numerical comparison. ★★

Check the exact arithmetic behind the logarithm test, the 48,000-row certificate and its ratio to 15,840,000.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 139 · EPUB c20.xhtml · [C26.rsChernoffCount](C26.lean#L12591)

```lean
theorem rsChernoffCount :
    20000*10^10 < 27^10 ∧
    3*100*10*16 = 48000 ∧ 48000*330 = 15840000
```


## Theorem 20.56 · The selected weighted row is measurable.

Let each pilot weight pᵢ(x) be measurable and each label Iₖ(x,y) be jointly measurable. For a fixed frame W, the resulting scaled row of the second-stage sample is a measurable Euclidean vector.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 139 · EPUB c20.xhtml · [C26.weightedRead_measurable](C26.lean#L12614)

```lean
theorem weightedRead_measurable {n r s : ℕ} (W : Matrix (Fin n) (Fin r)
  ℝ)
    (p : X → Fin n → ℝ) (pm : ∀ i, Measurable (fun x => p x i))
    (I : Fin s → X × Y → Fin n) (im : ∀ k, Measurable (I k)) (k : Fin
      s) :
    Measurable (fun z : X × Y =>
      WithLp.toLp 2 (C26.rsWeightedRow s W (p z.1) (I k z)))
```

- Checked inside [C26.weightedRead_measurable / rewrite](C26.lean#L12625) · `: (fun z : X × Y => C26.rsWeightedRow s W (p z.1) (I k z) j) = (fun z => ∑ i : Fin n, if I k z = i then C26.rsWeightedRow s W (p z.1) i j else 0)`

## Theorem 20.57 · The two readings of strict range failure.

For an orthonormal frame and a fixed tuple of weighted reads, a coefficient vector with absolute squared-energy error greater than ε times its squared norm exists exactly when some vector in the column range violates the closed band with multipliers 1−ε and 1+ε.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 140 · EPUB c20.xhtml · [C26.weightedRangeFailure_iff](C26.lean#L12648)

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

- Checked inside [C26.weightedRangeFailure_iff / energy](C26.lean#L12660) · `(z : Fin r → ℝ) : ‖WithLp.toLp 2 z‖^2 = ∑ j, (W.mulVec z j)^2`
- Checked inside [C26.weightedRangeFailure_iff / sampled](C26.lean#L12665) · `(u : EuclideanSpace ℝ (Fin r)) : (∑ k, ⟪u, WithLp.toLp 2 (C26.rsWeightedRow s W p (I k))⟫_ℝ^2) = ∑ i, ((C26.samplingMatrix p I).mulVec (W.mulVec u.ofLp) i)^2`
- Checked inside [C26.weightedRangeFailure_iff / eq](C26.lean#L12684) · `:= h (W.mulVec u.ofLp) ⟨u.ofLp,rfl⟩`
- Checked inside [C26.weightedRangeFailure_iff / hz](C26.lean#L12692) · `:= le_of_not_gt (fun bad => nh ⟨WithLp.toLp 2 z,bad⟩)`

## Theorem 20.58 · The joint range failure event is measurable.

Under the measurability hypotheses of Theorem 20.56 and orthonormality of W, the joint event of strict range failure is measurable on the product of the pilot and fresh randomness spaces.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 140 · EPUB c20.xhtml · [C26.weightedRangeFailure_measurable](C26.lean#L12704)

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

- Checked inside [C26.weightedRangeFailure_measurable / isOpen](C26.lean#L12719) · `(u) : IsOpen (cut u)`
- Checked inside [C26.weightedRangeFailure_measurable / openUnion](C26.lean#L12723) · `: IsOpen (⋃ u, cut u)`
- Checked inside [C26.weightedRangeFailure_measurable / measured](C26.lean#L12724) · `: Measurable row`

## Theorem 20.59 · Use the selected proposal on a fresh pass.

Let 0<δ≤1 and 0<ε<1, take positive rank r and s>0, and suppose all pilot proposals are supported on the positive row scores. On each fixed pilot history let the fresh draws be independent with the selected common law. Require the proposal weights and the draw labels to be measurable as in Theorem 20.56. If the pilot probability of violating any inequality ℓᵢ≤2rpᵢ is at most δ/3 and s≥6r log(3r/δ)/ε², the probability of strict range failure on the product space is at most δ.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 140 · EPUB c20.xhtml · [C26.weightedTwoPassBudget](C26.lean#L12741)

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

- Checked inside [C26.weightedTwoPassBudget / gm](C26.lean#L12765) · `: MeasurableSet G`
- Checked inside [C26.weightedTwoPassBudget / em](C26.lean#L12769) · `: MeasurableSet E`
- Checked inside [C26.weightedTwoPassBudget / fg](C26.lean#L12771) · `: μ.real Gᶜ ≤ δ/3`
- Checked inside [C26.weightedTwoPassBudget / pr](C26.lean#L12777) · `: 0 < (r:ℝ)`
- Checked inside [C26.weightedTwoPassBudget / target](C26.lean#L12778) · `:= C26.chernoff_budget r (2*(r:ℝ)) s ε (2*δ/3) pr (by positivity) he (by positivity) budget`
- Checked inside [C26.weightedTwoPassBudget / sectionBound](C26.lean#L12780) · `(x) (hx : x ∈ G) : ν.real (Prod.mk x ⁻¹' E) ≤ 2*δ/3`
- Checked inside [C26.weightedTwoPassBudget / all](C26.lean#L12786) · `:= C26.cfSampleCombinedBudget μ ν E em G gm (δ/3) (2*δ/3) (by positivity) (by linarith) fg sectionBound`

## Exercise 20.60 · Allocate risk after a random first pass. ★★★

A first pass selects a proposal of budget at most 2r except with probability δ/3. What conditional failure allowance on that good event suffices for total failure at most δ?

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 141 · EPUB c20.xhtml · [C26.rsAllocate](C26.lean#L12800)

```lean
theorem rsAllocate (bad good d : Nat)
    (h : 3*bad ≤ d) (k : 3*good ≤ 2*d) : bad+good ≤ d
```


## Counterexample 20.61 · A bad direction for each draw.

Map the plane to the line by (x,y) ↦ x+σy with a fair sign σ. Both coordinate vectors retain their lengths on every draw. For every fixed input the expected squared output is exactly its squared length. Nevertheless, for either sign some nonzero input is erased and another has its squared length doubled.

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 141 · EPUB c20.xhtml · [C26.cfFairBadDirection](C26.lean#L12821)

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

Checked inline · 20. A simultaneous bound from matrix Chernoff · PDF code p. 141 · EPUB c20.xhtml · [C26.cfPlaneMixed](C26.lean#L12839)

```lean
theorem cfPlaneMixed (c ε : ℝ) (he : 0 ≤ ε) :
    (∀ x y : ℝ, |(x^2+2*c*x*y+y^2)-(x^2+y^2)| ≤ ε*(x^2+y^2))
      ↔ |c| ≤ ε
```

- Checked inside [C26.cfPlaneMixed / eq](C26.lean#L12844) · `: (1:ℝ)^2 + 2*c*1*1+1^2-(1^2+1^2) = 2*c`
- Checked inside [C26.cfPlaneMixed / a](C26.lean#L12845) · `:= h 1 1`
- Checked inside [C26.cfPlaneMixed / test](C26.lean#L12851) · `: 2 * abs x * abs y ≤ x^2+y^2`

## Exercise 21.1 · Coverage without accuracy. ★★

For four blocks and twelve samples with tolerance one quarter determine every acceptable individual integer count. Give a list covering all blocks but failing the embedding.

Checked inline · 21. The price of seeing every direction · PDF code p. 142 · EPUB c21.xhtml · [C26.rsBands](C26.lean#L12882)

```lean
theorem rsBands (k : Nat) :
    (rsBand 4 12 k ↔ k = 3) ∧ 1+3+4+4 = 12 ∧
    ¬ rsBand 4 12 1 ∧ ¬ rsBand 4 12 4
```


## Lemma 21.2 · Pairwise misses.

The one-draw comparison after clearing denominators is r(r−2) ≤ (r−1)². It remains valid after taking the same natural power of both sides.

Checked inline · 21. The price of seeing every direction · PDF code p. 142 · EPUB c21.xhtml · [C26.rsMissPair](C26.lean#L12902)

```lean
theorem rsMissPair (r s : Nat) (h : 2 ≤ r) :
    (r*(r-2))^s ≤ ((r-1)*(r-1))^s
```


## Proposition 21.3 · Inverting a rational risk.

Suppose the expected missing count is represented by a/b and the permitted risk is 1/d. The lower bound a/(a+b) fits that risk precisely when (d−1)a ≤ b for positive denominators.

Checked inline · 21. The price of seeing every direction · PDF code p. 142 · EPUB c21.xhtml · [C26.rsMissBudget](C26.lean#L12923)

```lean
theorem rsMissBudget (a b d : Nat) (h : 0 < d) :
    d*a ≤ a+b ↔ (d-1)*a ≤ b
```

- Checked inside [C26.rsMissBudget / e](C26.lean#L12926) · `:= Nat.mul_le_mul_right a h`

## Exercise 21.4 · Six independent labels. ★★

At s=r=6 compute the exact probability of full rank and compare with one fiftieth. Would drawing the six distinct indices of a six-row identity without replacement give the same answer?

Checked inline · 21. The price of seeing every direction · PDF code p. 143 · EPUB c21.xhtml · [C26.rsSixLabels](C26.lean#L12944)

```lean
theorem rsSixLabels :
    1*2*3*4*5*6 = 720 ∧ 50*720 < 6^6
```


## Theorem 21.5 · The probability of a finite block.

Let every draw have the uniform law on a finite alphabet and let the draws be mutually independent. For a finite set of draw indices T and a set of labels A, the probability that all those draws land in A is (card(A)/r) raised to card(T).

Checked inline · 21. The price of seeing every direction · PDF code p. 143 · EPUB c21.xhtml · [C26.uniformFiniteBlock](C26.lean#L12980)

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

- Checked inside [C26.uniformFiniteBlock / marginal](C26.lean#L12990) · `(j : ι) : μ (E j) = (A.card : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞)`
- Checked inside [C26.uniformFiniteBlock / intersection](C26.lean#L12998) · `:= ind.meas_biInter (S := T) (s := E) (fun j _ => ⟨(A : Set α), A.measurableSet, rfl⟩)`
- Checked inside [C26.uniformFiniteBlock / sets](C26.lean#L13000) · `: {ω | ∀ j ∈ T, I j ω ∈ A} = ⋂ j ∈ T, E j`

## Theorem 21.6 · Read the block probability as a real number.

In the same model the real-valued probability of the block event is (card(A)/r) raised to card(T).

Checked inline · 21. The price of seeing every direction · PDF code p. 144 · EPUB c21.xhtml · [C26.uniformFiniteBlockReal](C26.lean#L13014)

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

Checked inline · 21. The price of seeing every direction · PDF code p. 144 · EPUB c21.xhtml · [C26.uniformBlockAfterHistory](C26.lean#L13035)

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

- Checked inside [C26.uniformBlockAfterHistory / km](C26.lean#L13048) · `: MeasurableSet K`
- Checked inside [C26.uniformBlockAfterHistory / pullback](C26.lean#L13052) · `: (fun ω (j : T) => I j ω) ⁻¹' K = {ω | ∀ j ∈ T, I j ω ∈ A}`

## Theorem 21.8 · The next k draws.

For a prefix of length n, the probability of a measurable history and of remaining in A for the next k draws is the mass of the history times (card(A)/r) raised to k.

Checked inline · 21. The price of seeing every direction · PDF code p. 144 · EPUB c21.xhtml · [C26.uniformWindowAfterPrefix](C26.lean#L13069)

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

- Checked inside [C26.uniformWindowAfterPrefix / apart](C26.lean#L13082) · `: Disjoint (Finset.range n) (Finset.Ico n (n+k))`
- Checked inside [C26.uniformWindowAfterPrefix / a](C26.lean#L13084) · `:= Finset.mem_range.mp h₁`
- Checked inside [C26.uniformWindowAfterPrefix / b](C26.lean#L13085) · `:= (Finset.mem_Ico.mp h₂).1`

## Theorem 21.9 · The real draw-count inequality.

Let r>1 and 0<δ<1. If r(1−1/r) raised to s is at most δ/(1−δ), then s is at least log(r(1−δ)/δ) divided by log(r/(r−1)). It is also at least (r−1) log(r(1−δ)/δ).

Checked inline · 21. The price of seeing every direction · PDF code p. 144 · EPUB c21.xhtml · [C26.necessaryLogarithmicRows](C26.lean#L13099)

```lean
theorem necessaryLogarithmicRows (r δ : ℝ) (s : ℕ) (hr : 1 < r)
    (hδ : 0 < δ) (hδ1 : δ < 1)
    (miss : r * (1-1/r)^s ≤ δ/(1-δ)) :
    Real.log (r*(1-δ)/δ)/Real.log (r/(r-1)) ≤ (s:ℝ) ∧
      (r-1)*Real.log (r*(1-δ)/δ) ≤ (s:ℝ)
```

- Checked inside [C26.necessaryLogarithmicRows / r0](C26.lean#L13104) · `: 0 < r`
- Checked inside [C26.necessaryLogarithmicRows / rm](C26.lean#L13105) · `: 0 < r - 1`
- Checked inside [C26.necessaryLogarithmicRows / dm](C26.lean#L13106) · `: 0 < 1 - δ`
- Checked inside [C26.necessaryLogarithmicRows / hq](C26.lean#L13107) · `: 0 < 1 - 1/r`
- Checked inside [C26.necessaryLogarithmicRows / rr](C26.lean#L13109) · `: 1 < r/(r-1)`
- Checked inside [C26.necessaryLogarithmicRows / diff](C26.lean#L13110) · `: 1-1/r = (r/(r-1))⁻¹`
- Checked inside [C26.necessaryLogarithmicRows / cleaned](C26.lean#L13113) · `: (1-1/r)^s ≤ δ/(r*(1-δ))`
- Checked inside [C26.necessaryLogarithmicRows / logged](C26.lean#L13117) · `:= Real.log_le_log (pow_pos hq s) cleaned`
- Checked inside [C26.necessaryLogarithmicRows / inverse](C26.lean#L13118) · `: δ/(r*(1-δ)) = (r*(1-δ)/δ)⁻¹`
- Checked inside [C26.necessaryLogarithmicRows / rearranged](C26.lean#L13121) · `: Real.log (r*(1-δ)/δ) ≤ (s:ℝ)*Real.log (r/(r-1))`
- Checked inside [C26.necessaryLogarithmicRows / cap](C26.lean#L13126) · `: Real.log (r/(r-1)) ≤ 1/(r-1)`
- Checked inside [C26.necessaryLogarithmicRows / h](C26.lean#L13127) · `:= Real.log_le_sub_one_of_pos (div_pos r0 rm)`
- Checked inside [C26.necessaryLogarithmicRows / product](C26.lean#L13131) · `:= mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg s)`
- Checked inside [C26.necessaryLogarithmicRows / result](C26.lean#L13132) · `:= (le_div_iff₀ rm).1 (show Real.log (r*(1-δ)/δ) ≤ (s:ℝ)/(r-1) from rearranged.trans (by simpa [div_eq_mul_inv] using product))`

## Theorem 21.10 · The number of failed windows plus the first success.

If the first draw outside A after a prefix of length n occurs at offset q, the sum of the indicators of staying in A for the next k draws is q+1.

Checked inline · 21. The price of seeing every direction · PDF code p. 145 · EPUB c21.xhtml · [C26.geometricWaiting_find](C26.lean#L13160)

```lean
theorem geometricWaiting_find {α Ω : Type*} [DecidableEq α] (I : ℕ → Ω
  → α)
    (n : ℕ) (A : Finset α) (ω : Ω) (eventual : ∃ k, I (n+k) ω ∉ A) :
    geometricWaiting I n A ω = (Nat.find eventual + 1 : ℕ)
```

- Checked inside [C26.geometricWaiting_find / eq](C26.lean#L13166) · `(k : ℕ) : (∀ j ∈ Finset.Ico n (n+k), I j ω ∈ A) ↔ k ≤ q`
- Checked inside [C26.geometricWaiting_find / h₁](C26.lean#L13173) · `:= (Finset.mem_Ico.mp hj).1`
- Checked inside [C26.geometricWaiting_find / h₂](C26.lean#L13174) · `:= (Finset.mem_Ico.mp hj).2`
- Checked inside [C26.geometricWaiting_find / smaller](C26.lean#L13175) · `: j-n < q`
- Checked inside [C26.geometricWaiting_find / a](C26.lean#L13176) · `: I (n+(j-n)) ω ∈ A`

## Theorem 21.11 · A path that stays in A forever.

If all subsequent draws belong to A, the waiting variable equals infinity.

Checked inline · 21. The price of seeing every direction · PDF code p. 145 · EPUB c21.xhtml · [C26.geometricWaiting_never](C26.lean#L13202)

```lean
theorem geometricWaiting_never {α Ω : Type*} (I : ℕ → Ω → α)
    (n : ℕ) (A : Finset α) (ω : Ω) (never : ∀ k, I (n+k) ω ∈ A) :
    geometricWaiting I n A ω = ∞
```

- Checked inside [C26.geometricWaiting_never / keep](C26.lean#L13207) · `k : ∀ j ∈ Finset.Ico n (n+k), I j ω ∈ A`

## Theorem 21.12 · Integrate the wait over a prefix history.

For any measurable history of the first n draws, the integral of the waiting variable over that history is its probability times the reciprocal of 1−card(A)/r, with the extended nonnegative convention at zero.

Checked inline · 21. The price of seeing every direction · PDF code p. 146 · EPUB c21.xhtml · [C26.geometricWaiting_average](C26.lean#L13226)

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

- Checked inside [C26.geometricWaiting_average / em](C26.lean#L13241) · `(k : ℕ) : MeasurableSet (E k)`
- Checked inside [C26.geometricWaiting_average / hf](C26.lean#L13246) · `(k : ℕ) : AEMeasurable ((E k).indicator (1 : Ω → ℝ≥0∞)) (μ.restrict past)`

## Theorem 21.13 · Measurability of a wait.

If the draws are measurable and label singletons are measurable, the waiting variable is measurable.

Checked inline · 21. The price of seeing every direction · PDF code p. 146 · EPUB c21.xhtml · [C26.geometricWaiting_measurable](C26.lean#L13269)

```lean
theorem geometricWaiting_measurable {α Ω : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace Ω] (I : ℕ → Ω → α)
    (im : ∀ j, Measurable (I j)) (n : ℕ) (A : Finset α) :
    Measurable (geometricWaiting I n A)
```


## Theorem 21.14 · Every proper seen set is left almost surely.

If A has uniform mass strictly below one, almost surely a later draw lies outside A.

Checked inline · 21. The price of seeing every direction · PDF code p. 146 · EPUB c21.xhtml · [C26.geometricWaiting_eventual](C26.lean#L13289)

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

- Checked inside [C26.geometricWaiting_eventual / ave](C26.lean#L13300) · `:= geometricWaiting_average I ind im law n A Set.univ MeasurableSet.univ`
- Checked inside [C26.geometricWaiting_eventual / finite](C26.lean#L13304) · `: (∫⁻ ω, geometricWaiting I n A ω ∂μ) ≠ ∞`
- Checked inside [C26.geometricWaiting_eventual / never](C26.lean#L13310) · `(k) : I (n+k) ω ∈ A`

## Theorem 21.15 · A finite prefix covers the alphabet almost surely.

With independent uniform draws from a finite alphabet, almost surely some finite prefix contains every label.

Checked inline · 21. The price of seeing every direction · PDF code p. 146 · EPUB c21.xhtml · [C26.uniformCoverage_eventual](C26.lean#L13323)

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

- Checked inside [C26.uniformCoverage_eventual / hitEach](C26.lean#L13332) · `(a : α) : ∀ᵐ ω ∂μ, ∃ k, I k ω = a`
- Checked inside [C26.uniformCoverage_eventual / card0](C26.lean#L13334) · `: 0 < Fintype.card α`
- Checked inside [C26.uniformCoverage_eventual / hcard](C26.lean#L13335) · `: A.card < Fintype.card α`
- Checked inside [C26.uniformCoverage_eventual / hA](C26.lean#L13338) · `: (A.card : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞) < 1`
- Checked inside [C26.uniformCoverage_eventual / ne](C26.lean#L13339) · `: (Fintype.card α : ℝ≥0∞) ≠ 0`

## Theorem 21.16 · Express the wait by the number seen.

If j<r, the real value of the geometric factor 1/(1−j/r) is r/(r−j).

Checked inline · 21. The price of seeing every direction · PDF code p. 147 · EPUB c21.xhtml · [C26.geometricWaiting_factor](C26.lean#L13362)

```lean
theorem geometricWaiting_factor {j r : ℕ} (hj : j < r) :
    ((1 - ((j : ℝ≥0∞) / (r : ℝ≥0∞)))⁻¹).toReal = (r : ℝ) / ((r : ℝ) -
      j)
```

- Checked inside [C26.geometricWaiting_factor / rn](C26.lean#L13365) · `: r ≠ 0`
- Checked inside [C26.geometricWaiting_factor / r0](C26.lean#L13366) · `: (r : ℝ≥0∞) ≠ 0`
- Checked inside [C26.geometricWaiting_factor / hq](C26.lean#L13367) · `: (j : ℝ≥0∞) / (r : ℝ≥0∞) ≤ 1`
- Checked inside [C26.geometricWaiting_factor / hr](C26.lean#L13375) · `: (r : ℝ) ≠ 0`
- Checked inside [C26.geometricWaiting_factor / identity](C26.lean#L13376) · `: 1-(j : ℝ)/(r : ℝ) = ((r : ℝ)-j)/(r : ℝ)`

## Theorem 21.17 · Sum the stage means.

Summing r/(r−j) over j from zero through r−1 gives r times the rth harmonic number.

Checked inline · 21. The price of seeing every direction · PDF code p. 147 · EPUB c21.xhtml · [C26.clockMeans_sum](C26.lean#L13388)

```lean
theorem clockMeans_sum (r : ℕ) :
    (∑ j ∈ Finset.range r, (r:ℝ)/((r:ℝ)-j)) = (r:ℝ)*(harmonic r : ℝ) :=
      by
  let f (j : ℕ) := (r:ℝ)*(((j+1:ℕ):ℝ)⁻¹)
  calc
    _ = ∑ j ∈ Finset.range r, f (r-1-j)
```

- Checked inside [C26.clockMeans_sum / bound](C26.lean#L13396) · `:= Finset.mem_range.mp hj`
- Checked inside [C26.clockMeans_sum / reverse](C26.lean#L13397) · `: r-1-j+1 = r-j`

## Theorem 21.18 · Compare the sum with logarithms.

For r≥1 the sum of the stage means lies between r log(r+1) and r(1+log r). At r=0 the sum and the scaled bounds are defined to be zero.

Checked inline · 21. The price of seeing every direction · PDF code p. 147 · EPUB c21.xhtml · [C26.clockMeans_bounds](C26.lean#L13413)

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

Checked inline · 21. The price of seeing every direction · PDF code p. 147 · EPUB c21.xhtml · [C26.seenLabels_mono](C26.lean#L13457)

```lean
theorem seenLabels_mono (I : ℕ → Ω → α) (ω : Ω) :
    Monotone (seenLabels I ω)
```


## Theorem 21.20 · Append a single draw.

Appending draw n to the prefix of length n inserts its label in the seen set.

Checked inline · 21. The price of seeing every direction · PDF code p. 148 · EPUB c21.xhtml · [C26.seenLabels_step](C26.lean#L13470)

```lean
theorem seenLabels_step (I : ℕ → Ω → α) (ω : Ω) (n : ℕ) :
    seenLabels I ω (n+1) = insert (I n ω) (seenLabels I ω n)
```


## Theorem 21.21 · A first hit is unique.

Two prefix lengths that both satisfy the first-hit condition for j must be equal.

Checked inline · 21. The price of seeing every direction · PDF code p. 148 · EPUB c21.xhtml · [C26.clockHit_unique](C26.lean#L13491)

```lean
theorem clockHit_unique {I : ℕ → Ω → α} {ω : Ω} {j m n : ℕ}
    (hm : ClockHit I ω j m) (hn : ClockHit I ω j n) : m = n
```


## Theorem 21.22 · A first hit sees exactly j labels.

At the first prefix length reaching j labels, the seen set has cardinality j.

Checked inline · 21. The price of seeing every direction · PDF code p. 148 · EPUB c21.xhtml · [C26.clockHit_card](C26.lean#L13505)

```lean
theorem clockHit_card {I : ℕ → Ω → α} {ω : Ω} {j n : ℕ}
    (h : ClockHit I ω j n) : (seenLabels I ω n).card = j
```

- Checked inside [C26.clockHit_card / lower](C26.lean#L13512) · `:= h.2 n (Nat.lt_succ_self n)`
- Checked inside [C26.clockHit_card / upper](C26.lean#L13513) · `:= Finset.card_insert_le (a := I n ω) (s := seenLabels I ω n)`

## Theorem 21.23 · The least eligible prefix realizes the first hit.

If a prefix containing at least j labels exists, the defined clock time satisfies the first-hit condition.

Checked inline · 21. The price of seeing every direction · PDF code p. 148 · EPUB c21.xhtml · [C26.clockTime_hit](C26.lean#L13535)

```lean
theorem clockTime_hit {I : ℕ → Ω → α} {ω : Ω} {j : ℕ}
    (h : ∃ n, j ≤ (seenLabels I ω n).card) :
    ClockHit I ω j (clockTime I ω j)
```


## Theorem 21.24 · The clock starts at zero.

The first prefix reaching zero distinct labels has length zero.

Checked inline · 21. The price of seeing every direction · PDF code p. 148 · EPUB c21.xhtml · [C26.clockTime_zero](C26.lean#L13550)

```lean
theorem clockTime_zero (I : ℕ → Ω → α) (ω : Ω) :
    clockTime I ω 0 = 0 :=
  clockHit_unique (clockTime_hit ⟨0, Nat.zero_le _⟩) ⟨Nat.zero_le _, by
    simp⟩
```


## Theorem 21.25 · A stage wait equals the difference of two hit times.

If n is the first hit of j and m is the first hit of j+1, the waiting variable starting at n with the labels already seen equals m−n.

Checked inline · 21. The price of seeing every direction · PDF code p. 148 · EPUB c21.xhtml · [C26.clockWait_eq](C26.lean#L13563)

```lean
theorem clockWait_eq {I : ℕ → Ω → α} {ω : Ω} {j n m : ℕ}
    (hn : ClockHit I ω j n) (hm : ClockHit I ω (j+1) m) :
    geometricWaiting I n (seenLabels I ω n) ω = (m-n : ℕ)
```

- Checked inside [C26.clockWait_eq / lt](C26.lean#L13566) · `: n < m`
- Checked inside [C26.clockWait_eq / sub](C26.lean#L13568) · `:= Finset.card_le_card (seenLabels_mono I ω c)`
- Checked inside [C26.clockWait_eq / card](C26.lean#L13569) · `:= clockHit_card hn`
- Checked inside [C26.clockWait_eq / upper](C26.lean#L13570) · `:= hm.1`
- Checked inside [C26.clockWait_eq / hnt](C26.lean#L13574) · `: n ≤ t`
- Checked inside [C26.clockWait_eq / same](C26.lean#L13575) · `(q : ℕ) (hq : n ≤ q) (ht : q ≤ t) : seenLabels I ω q = seenLabels I ω n`
- Checked inside [C26.clockWait_eq / u](C26.lean#L13579) · `:= Finset.card_le_card (seenLabels_mono I ω ht)`
- Checked inside [C26.clockWait_eq / v](C26.lean#L13580) · `:= hm.2 t (Nat.lt_succ_self t)`
- Checked inside [C26.clockWait_eq / w](C26.lean#L13581) · `:= clockHit_card hn`
- Checked inside [C26.clockWait_eq / fresh](C26.lean#L13583) · `: I t ω ∉ seenLabels I ω n`
- Checked inside [C26.clockWait_eq / eq](C26.lean#L13585) · `:= clockHit_card hm`
- Checked inside [C26.clockWait_eq / exit](C26.lean#L13589) · `: ∃ k, I (n+k) ω ∉ seenLabels I ω n`
- Checked inside [C26.clockWait_eq / exactFind](C26.lean#L13591) · `: Nat.find exit = t-n`
- Checked inside [C26.clockWait_eq / iq](C26.lean#L13597) · `: n + Nat.find exit + 1 ≤ t`
- Checked inside [C26.clockWait_eq / eq](C26.lean#L13598) · `:= same (n + Nat.find exit + 1) (by omega) iq`
- Checked inside [C26.clockWait_eq / member](C26.lean#L13600) · `: I (n + Nat.find exit) ω ∈ seenLabels I ω (n + Nat.find exit + 1)`

## Theorem 21.26 · Prefix agreement determines every earlier seen set.

If two paths agree at every index less than n, their seen sets agree at every prefix length m≤n.

Checked inline · 21. The price of seeing every direction · PDF code p. 149 · EPUB c21.xhtml · [C26.seenLabels_prefix](C26.lean#L13635)

```lean
theorem seenLabels_prefix {I : ℕ → Ω → α} {ω η : Ω} {n m : ℕ}
    (agree : ∀ k < n, I k ω = I k η) (hm : m ≤ n) :
    seenLabels I ω m = seenLabels I η m
```


## Theorem 21.27 · A first-hit history depends on its finite prefix.

For a length n and a set A of size j, the event of first reaching j at n with seen set A is the inverse image of a subset of the prefix tuple space.

Checked inline · 21. The price of seeing every direction · PDF code p. 149 · EPUB c21.xhtml · [C26.clockHistory_prefix](C26.lean#L13669)

```lean
theorem clockHistory_prefix (I : ℕ → Ω → α) (j : ℕ) (p : ClockIndex α
  j) :
    ∃ H : Set (↥(Finset.range p.1) → α),
      clockHistory I j p = (fun ω (k : Finset.range p.1) => I k ω) ⁻¹'
        H
```

- Checked inside [C26.clockHistory_prefix / agree](C26.lean#L13681) · `(m : ℕ) (hm : m ≤ p.1) : seenLabels I η m = seenLabels I ω m`
- Checked inside [C26.clockHistory_prefix / h](C26.lean#L13685) · `:= agree p.1 le_rfl`

## Theorem 21.28 · Histories at a given stage form disjoint events.

At a fixed stage j, different pairs of first-hit length and seen set have disjoint histories.

Checked inline · 21. The price of seeing every direction · PDF code p. 149 · EPUB c21.xhtml · [C26.clockHistory_disjoint](C26.lean#L13698)

```lean
theorem clockHistory_disjoint (I : ℕ → Ω → α) (j : ℕ) :
    Pairwise (fun p q => Disjoint (clockHistory I j p) (clockHistory I
      j q))
```

- Checked inside [C26.clockHistory_disjoint / hn](C26.lean#L13705) · `:= clockHit_unique hp.1 hq.1`

## Theorem 21.29 · The stage variable on its own history.

On a specified history the stage variable equals the waiting variable for that history's prefix and seen set.

Checked inline · 21. The price of seeing every direction · PDF code p. 150 · EPUB c21.xhtml · [C26.clockStage_on](C26.lean#L13729)

```lean
theorem clockStage_on [Fintype α] {I : ℕ → Ω → α} {j : ℕ} {ω : Ω}
    {p : ClockIndex α j} (h : ω ∈ clockHistory I j p) :
    clockStage I j ω = geometricWaiting I p.1 p.2.val ω
```


## Theorem 21.30 · Coverage supplies all earlier hits.

On any path with a finite covering prefix, each threshold j≤r is reached by some prefix.

Checked inline · 21. The price of seeing every direction · PDF code p. 150 · EPUB c21.xhtml · [C26.covered_hit](C26.lean#L13746)

```lean
theorem covered_hit [Fintype α] {I : ℕ → Ω → α} {ω : Ω}
    (covers : ∃ n : ℕ, ∀ a, ∃ k < n, I k ω = a) {j : ℕ} (hj : j ≤
      Fintype.card α) :
    ∃ n, j ≤ (seenLabels I ω n).card
```

- Checked inside [C26.covered_hit / eq](C26.lean#L13752) · `: seenLabels I ω n = Finset.univ`

## Theorem 21.31 · First-hit histories are measurable.

With measurable draws on a finite alphabet with measurable singletons, each first-hit history is measurable.

Checked inline · 21. The price of seeing every direction · PDF code p. 150 · EPUB c21.xhtml · [C26.clockHistory_measurable](C26.lean#L13774)

```lean
theorem clockHistory_measurable (I : ℕ → Ω → α) (im : ∀ k, Measurable
  (I k))
    (j : ℕ) (p : ClockIndex α j) : MeasurableSet (clockHistory I j p)
```


## Theorem 21.32 · The stage variable is measurable.

With measurable draws, the stage waiting variable is measurable.

Checked inline · 21. The price of seeing every direction · PDF code p. 150 · EPUB c21.xhtml · [C26.clockStage_measurable](C26.lean#L13791)

```lean
theorem clockStage_measurable (I : ℕ → Ω → α) (im : ∀ k, Measurable (I
  k)) (j : ℕ) :
    Measurable (clockStage I j)
```


## Theorem 21.33 · Average over the actual hit history.

For stage j≤r, the nonnegative integral of the stage variable is the reciprocal of 1−j/r. We use the finite values for j<r.

Checked inline · 21. The price of seeing every direction · PDF code p. 150 · EPUB c21.xhtml · [C26.clockStage_average](C26.lean#L13813)

```lean
theorem clockStage_average {μ : Measure Ω} (I : ℕ → Ω → α)
    (ind : iIndepFun I μ) (im : ∀ k, Measurable (I k))
    (law : ∀ k, HasLaw (I k) (uniformOn Set.univ) μ)
    (j : ℕ) (hj : j ≤ Fintype.card α) :
    (∫⁻ ω, clockStage I j ω ∂μ) =
      (1 - ((j : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞)))⁻¹
```

- Checked inside [C26.clockStage_average / all](C26.lean#L13820) · `: ∀ᵐ ω ∂μ, ω ∈ ⋃ p, clockHistory I j p`
- Checked inside [C26.clockStage_average / hit](C26.lean#L13823) · `: ClockHit I ω j n`
- Checked inside [C26.clockStage_average / mass](C26.lean#L13826) · `: (∑' p, μ (clockHistory I j p)) = 1`
- Checked inside [C26.clockStage_average / ae](C26.lean#L13829) · `: (⋃ p, clockHistory I j p) =ᵐ[μ] (Set.univ : Set Ω)`
- Checked inside [C26.clockStage_average / mf](C26.lean#L13834) · `(p : ClockIndex α j) : AEMeasurable (f p) μ`

## Theorem 21.34 · Add the actual waits along a path.

On a path with a finite covering prefix, summing the first j stage waits for j≤r yields the time of the first j-label hit.

Checked inline · 21. The price of seeing every direction · PDF code p. 151 · EPUB c21.xhtml · [C26.clockStage_telescope](C26.lean#L13884)

```lean
theorem clockStage_telescope {I : ℕ → Ω → α} {ω : Ω}
    (h : ∃ n : ℕ, ∀ a, ∃ k < n, I k ω = a) (j : ℕ) (hj : j ≤
      Fintype.card α) :
    (∑ k ∈ Finset.range j, clockStage I k ω) = (clockTime I ω j : ℝ≥0∞)
```

- Checked inside [C26.clockStage_telescope / hn](C26.lean#L13895) · `: ClockHit I ω j n`
- Checked inside [C26.clockStage_telescope / hm](C26.lean#L13897) · `: ClockHit I ω (j+1) m`
- Checked inside [C26.clockStage_telescope / onPart](C26.lean#L13899) · `: ω ∈ clockHistory I j p`
- Checked inside [C26.clockStage_telescope / waiting](C26.lean#L13900) · `:= clockStage_on onPart`
- Checked inside [C26.clockStage_telescope / le](C26.lean#L13903) · `: n ≤ m`

## Theorem 21.35 · The full clock is measurable up to a null set.

Under the stated measurable independent uniform draws, the first covering time is almost everywhere measurable as a nonnegative extended variable.

Checked inline · 21. The price of seeing every direction · PDF code p. 151 · EPUB c21.xhtml · [C26.coverageClock_aemeasurable](C26.lean#L13926)

```lean
theorem coverageClock_aemeasurable {μ : Measure Ω} (I : ℕ → Ω → α)
    (ind : iIndepFun I μ) (im : ∀ k, Measurable (I k))
    (law : ∀ k, HasLaw (I k) (uniformOn Set.univ) μ) :
    AEMeasurable (fun ω => (clockTime I ω (Fintype.card α) : ℝ≥0∞)) μ
```

- Checked inside [C26.coverageClock_aemeasurable / sumMeas](C26.lean#L13931) · `: Measurable (fun ω => ∑ j ∈ Finset.range (Fintype.card α), clockStage I j ω)`

## Theorem 21.36 · The full coverage clock has mean r times the harmonic number.

For independent uniform draws from a finite alphabet with r labels, the expected first covering time is r times the rth harmonic number.

Checked inline · 21. The price of seeing every direction · PDF code p. 151 · EPUB c21.xhtml · [C26.coverageClock_mean](C26.lean#L13951)

```lean
theorem coverageClock_mean {μ : Measure Ω} (I : ℕ → Ω → α)
    (ind : iIndepFun I μ) (im : ∀ k, Measurable (I k))
    (law : ∀ k, HasLaw (I k) (uniformOn Set.univ) μ) :
    let r := Fintype.card α
    (∫⁻ ω, (clockTime I ω r : ℝ≥0∞) ∂μ).toReal = (r:ℝ)*(harmonic r : ℝ)
```

- Checked inside [C26.coverageClock_mean / formula](C26.lean#L13958) · `: (∫⁻ ω, (clockTime I ω r : ℝ≥0∞) ∂μ) = ∑ j ∈ Finset.range r, (1 - ((j : ℝ≥0∞)/(r : ℝ≥0∞)))⁻¹`
- Checked inside [C26.coverageClock_mean / lt](C26.lean#L13978) · `: j < r`
- Checked inside [C26.coverageClock_mean / r0](C26.lean#L13979) · `: (r : ℝ≥0∞) ≠ 0`
- Checked inside [C26.coverageClock_mean / q](C26.lean#L13980) · `: (j : ℝ≥0∞)/(r : ℝ≥0∞) < 1`

## Theorem 21.37 · Logarithmic bounds for the actual clock.

The mean time to cover r labels is at least r log(r+1) and at most r(1+log r).

Checked inline · 21. The price of seeing every direction · PDF code p. 152 · EPUB c21.xhtml · [C26.coverageClock_bounds](C26.lean#L13994)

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

Checked inline · 21. The price of seeing every direction · PDF code p. 152 · EPUB c21.xhtml · [C26.absent_measurable](C26.lean#L14040)

```lean
theorem absent_measurable (I : ℕ → Ω → α) (im : ∀ j, Measurable (I j))
    (s : ℕ) (a : α) : MeasurableSet (absent I s a)
```

- Checked inside [C26.absent_measurable / ev](C26.lean#L14042) · `: absent I s a = ⋂ j ∈ Finset.range s, ((I j) ⁻¹' ({a} : Set α))ᶜ`

## Lemma 21.39 · The chance of missing one specified label.

Under independent uniform draws the probability of Aₐ is p=(1−1/r) raised to s.

Checked inline · 21. The price of seeing every direction · PDF code p. 152 · EPUB c21.xhtml · [C26.absent_mass](C26.lean#L14060)

```lean
theorem absent_mass (I : ℕ → Ω → α) (ind : iIndepFun I μ)
    (law : ∀ j, HasLaw (I j) (uniformOn Set.univ) μ)
    (s : ℕ) (a : α) :
    μ.real (absent I s a) = (1 - 1 / (Fintype.card α : ℝ)) ^ s
```

- Checked inside [C26.absent_mass / hr](C26.lean#L14066) · `: r ≠ 0`
- Checked inside [C26.absent_mass / ev](C26.lean#L14070) · `: absent I s a = {ω | ∀ j ∈ Finset.range s, I j ω ∈ A}`
- Checked inside [C26.absent_mass / count](C26.lean#L14073) · `: (A.card : ℝ) = r - 1`
- Checked inside [C26.absent_mass / size](C26.lean#L14074) · `: A.card + 1 = Fintype.card α`
- Checked inside [C26.absent_mass / sizeR](C26.lean#L14077) · `: (A.card : ℝ) + 1 = r`

## Lemma 21.40 · The chance of missing a pair.

For different labels a and b the probability of Aₐ intersected with Aᵦ is (1−2/r) raised to s.

Checked inline · 21. The price of seeing every direction · PDF code p. 153 · EPUB c21.xhtml · [C26.double_absent_mass](C26.lean#L14093)

```lean
theorem double_absent_mass (I : ℕ → Ω → α) (ind : iIndepFun I μ)
    (law : ∀ j, HasLaw (I j) (uniformOn Set.univ) μ)
    (s : ℕ) (a b : α) (ab : a ≠ b) :
    μ.real (absent I s a ∩ absent I s b) = (1 - 2 /
      (Fintype.card α : ℝ)) ^ s
```

- Checked inside [C26.double_absent_mass / hr](C26.lean#L14100) · `: r ≠ 0`
- Checked inside [C26.double_absent_mass / ev](C26.lean#L14104) · `: absent I s a ∩ absent I s b = {ω | ∀ j ∈ Finset.range s, I j ω ∈ A}`
- Checked inside [C26.double_absent_mass / hb](C26.lean#L14112) · `: b ∈ (Finset.univ : Finset α).erase a`
- Checked inside [C26.double_absent_mass / count](C26.lean#L14113) · `: (A.card : ℝ) = r - 2`
- Checked inside [C26.double_absent_mass / size₁](C26.lean#L14114) · `: ((Finset.univ : Finset α).erase a).card + 1 = Fintype.card α`
- Checked inside [C26.double_absent_mass / size₂](C26.lean#L14118) · `: A.card + 1 = ((Finset.univ : Finset α).erase a).card`
- Checked inside [C26.double_absent_mass / sizeR₁](C26.lean#L14121) · `: (((Finset.univ : Finset α).erase a).card : ℝ) + 1 = r`
- Checked inside [C26.double_absent_mass / sizeR₂](C26.lean#L14125) · `: (A.card : ℝ) + 1 = (((Finset.univ : Finset α).erase a).card : ℝ)`

## Lemma 21.41 · The lower indicator bound.

The real indicator of any event is nonnegative at every outcome.

Checked inline · 21. The price of seeing every direction · PDF code p. 153 · EPUB c21.xhtml · [C26.oneOn_nonneg](C26.lean#L14147)

```lean
theorem oneOn_nonneg (E : Set Ω) (ω : Ω) : 0 ≤ oneOn E ω
```


## Lemma 21.42 · The upper indicator bound.

The indicator of any event is at most one at every outcome.

Checked inline · 21. The price of seeing every direction · PDF code p. 153 · EPUB c21.xhtml · [C26.oneOn_le_one](C26.lean#L14162)

```lean
theorem oneOn_le_one (E : Set Ω) (ω : Ω) : oneOn E ω ≤ 1
```


## Lemma 21.43 · Where two indicators contribute.

The product of two event indicators equals the indicator of their intersection, including when both events coincide.

Checked inline · 21. The price of seeing every direction · PDF code p. 153 · EPUB c21.xhtml · [C26.oneOn_mul](C26.lean#L14177)

```lean
theorem oneOn_mul (E F : Set Ω) (ω : Ω) :
    oneOn E ω * oneOn F ω = oneOn (E ∩ F) ω
```


## Lemma 21.44 · Finite mass and summable readings.

The indicator of a measurable set is integrable under any finite measure.

Checked inline · 21. The price of seeing every direction · PDF code p. 153 · EPUB c21.xhtml · [C26.oneOn_integrable](C26.lean#L14190)

```lean
theorem oneOn_integrable [IsFiniteMeasure μ] {E : Set Ω}
    (mE : MeasurableSet E) :
    Integrable (oneOn E) μ :=
  (integrable_const (1 : ℝ)).indicator mE
```


## Lemma 21.45 · The mass read by an indicator.

The integral of a measurable event indicator under a finite measure is the real mass of that event.

Checked inline · 21. The price of seeing every direction · PDF code p. 154 · EPUB c21.xhtml · [C26.oneOn_mean](C26.lean#L14202)

```lean
theorem oneOn_mean {E : Set Ω} (mE : MeasurableSet E) :
    (∫ ω, oneOn E ω ∂μ) = μ.real E :=
  integral_indicator_one mE

noncomputable def missingCount (I : ℕ → Ω → α) (s : ℕ) (ω : Ω) : ℝ :=
  ∑ a : α, oneOn (absent I s a) ω
```


## Proposition 21.46 · The first moment counts labels.

With measurable independent uniform draws, the expected missing count is m=rp.

Checked inline · 21. The price of seeing every direction · PDF code p. 154 · EPUB c21.xhtml · [C26.missingCount_mean](C26.lean#L14216)

```lean
theorem missingCount_mean (I : ℕ → Ω → α) (im : ∀ j, Measurable (I j))
    (ind : iIndepFun I μ) (law : ∀ j, HasLaw (I j)
      (uniformOn Set.univ) μ) (s : ℕ) :
    (∫ ω, missingCount I s ω ∂μ) =
      (Fintype.card α : ℝ) * (1 - 1 / (Fintype.card α : ℝ)) ^ s
```


## Lemma 21.47 · A negative correlation estimate.

For r at least two and distinct a and b, the probability of missing both is at most p².

Checked inline · 21. The price of seeing every direction · PDF code p. 154 · EPUB c21.xhtml · [C26.double_absent_bound](C26.lean#L14236)

```lean
theorem double_absent_bound (I : ℕ → Ω → α) (ind : iIndepFun I μ)
    (law : ∀ j, HasLaw (I j) (uniformOn Set.univ) μ) (s : ℕ)
    (hr : 2 ≤ Fintype.card α) (a b : α) (ab : a ≠ b) :
    μ.real (absent I s a ∩ absent I s b) ≤ ((1 - 1 /
      (Fintype.card α : ℝ)) ^ s)^2
```

- Checked inside [C26.double_absent_bound / r2](C26.lean#L14242) · `: 2 ≤ r`
- Checked inside [C26.double_absent_bound / rp](C26.lean#L14245) · `: 0 < r`
- Checked inside [C26.double_absent_bound / hnon](C26.lean#L14246) · `: 0 ≤ 1 - 2/r`
- Checked inside [C26.double_absent_bound / hcompare](C26.lean#L14249) · `: 1 - 2/r ≤ (1 - 1/r)^2`
- Checked inside [C26.double_absent_bound / hsq](C26.lean#L14250) · `:= sq_nonneg (1/r)`

## Proposition 21.48 · The diagonal costs just one mean.

For r at least two the second moment of W is at most m+m².

Checked inline · 21. The price of seeing every direction · PDF code p. 154 · EPUB c21.xhtml · [C26.missingCount_second](C26.lean#L14264)

```lean
theorem missingCount_second (I : ℕ → Ω → α) (im : ∀ j, Measurable
    (I j))
    (ind : iIndepFun I μ) (law : ∀ j, HasLaw (I j)
      (uniformOn Set.univ) μ)
    (s : ℕ) (hr : 2 ≤ Fintype.card α) :
    let m := (Fintype.card α : ℝ) * (1 - 1 / (Fintype.card α : ℝ)) ^ s
    (∫ ω, (missingCount I s ω)^2 ∂μ) ≤ m + m^2
```

- Checked inside [C26.missingCount_second / product](C26.lean#L14275) · `(a b : α) : Integrable (oneOn (absent I s a ∩ absent I s b)) μ`
- Checked inside [C26.missingCount_second / point](C26.lean#L14279) · `(ω : Ω) : (missingCount I s ω)^2 = ∑ a : α, ∑ b : α, oneOn (absent I s a ∩ absent I s b) ω`
- Checked inside [C26.missingCount_second / boundRow](C26.lean#L14291) · `(a : α) : (∑ b : α, μ.real (absent I s a ∩ absent I s b)) ≤ p + (r-1)*p^2`
- Checked inside [C26.missingCount_second / eqRow](C26.lean#L14294) · `:= Finset.sum_erase_add (s := (Finset.univ : Finset α)) (f := fun b => μ.real (absent I s a ∩ absent I s b)) (Finset.mem_univ a)`
- Checked inside [C26.missingCount_second / eqDiag](C26.lean#L14297) · `: μ.real (absent I s a ∩ absent I s a) = p`
- Checked inside [C26.missingCount_second / hcard](C26.lean#L14308) · `: (((Finset.univ : Finset α).erase a).card : ℝ) + 1 = r`
- Checked inside [C26.missingCount_second / r0](C26.lean#L14321) · `: 0 ≤ r`

## Lemma 21.49 · Justifying the squared comparison.

The square of the missing count is integrable for every finite measure and every measurable sequence on the finite alphabet.

Checked inline · 21. The price of seeing every direction · PDF code p. 155 · EPUB c21.xhtml · [C26.missingCount_square_integrable](C26.lean#L14334)

```lean
theorem missingCount_square_integrable [IsFiniteMeasure μ]
    (I : ℕ → Ω → α) (im : ∀ j, Measurable (I j)) (s : ℕ) :
    Integrable (fun ω => (missingCount I s ω)^2) μ
```

- Checked inside [C26.missingCount_square_integrable / point](C26.lean#L14337) · `(ω : Ω) : (missingCount I s ω)^2 = ∑ a : α, ∑ b : α, oneOn (absent I s a ∩ absent I s b) ω`

## Theorem 21.50 · Price of a support set.

Let an integrable real W with integrable square vanish off a measurable set E in a finite measure space. Suppose its integral is m≥0 and the integral of W² is at most m+m². Then E has mass at least m/(1+m).

Checked inline · 21. The price of seeing every direction · PDF code p. 155 · EPUB c21.xhtml · [C26.riskFromSquare](C26.lean#L14361)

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

- Checked inside [C26.riskFromSquare / pos](C26.lean#L14369) · `: 0 < 1 + m`
- Checked inside [C26.riskFromSquare / bound](C26.lean#L14370) · `(ω : Ω) : (2*(1+m))*W ω ≤ (W ω)^2 + (1+m)^2 * oneOn E ω`
- Checked inside [C26.riskFromSquare / he](C26.lean#L14373) · `: oneOn E ω = 1`
- Checked inside [C26.riskFromSquare / ie](C26.lean#L14377) · `:= (oneOn_integrable (μ := μ) mE).const_mul ((1+m)^2)`
- Checked inside [C26.riskFromSquare / hi](C26.lean#L14378) · `:= integral_mono (hW.const_mul (2*(1+m))) (h2.add ie) bound`

## Corollary 21.51 · Turn a failure allowance into a mean allowance.

Let r≥2. Suppose the draws are measurable, independent and uniform. Outside a measurable exception set E of probability at most δ<1, every label occurs in the first s draws. Then the expected number of missing labels, r times (1−1/r) raised to s, is at most δ/(1−δ).

Checked inline · 21. The price of seeing every direction · PDF code p. 155 · EPUB c21.xhtml · [C26.missBudgetFromFailure](C26.lean#L14396)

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

- Checked inside [C26.missBudgetFromFailure / r2](C26.lean#L14409) · `: 2 ≤ r`
- Checked inside [C26.missBudgetFromFailure / rp](C26.lean#L14412) · `: 0 < r`
- Checked inside [C26.missBudgetFromFailure / hm](C26.lean#L14413) · `: 0 ≤ m`
- Checked inside [C26.missBudgetFromFailure / integ](C26.lean#L14415) · `: Integrable (missingCount I s) μ`
- Checked inside [C26.missBudgetFromFailure / vanish](C26.lean#L14418) · `(ω : Ω) (hω : ω ∉ E) : missingCount I s ω = 0`
- Checked inside [C26.missBudgetFromFailure / hn](C26.lean#L14421) · `: ω ∉ absent I s a`
- Checked inside [C26.missBudgetFromFailure / lower](C26.lean#L14423) · `:= riskFromSquare mE integ (missingCount_square_integrable I im s) vanish hm (missingCount_mean I im ind law s) (missingCount_second I im ind law s hr)`
- Checked inside [C26.missBudgetFromFailure / upper](C26.lean#L14427) · `:= (div_le_iff₀ (show 0 < 1 + m by linarith)).1 (lower.trans risk)`

## Theorem 21.52 · A necessary budget for the balanced block embedding.

Suppose r≥2 and the block labels are independent, uniform and measurable. On the complement of a measurable event of probability at most δ, assume that for every vector x the rescaled sampled energy r/s times the sum of its sampled coordinate squares is at least (1−ε) times its squared norm. For s positive, ε<1 and 0<δ<1, both lower bounds of Theorem 21.9 follow.

Checked inline · 21. The price of seeing every direction · PDF code p. 156 · EPUB c21.xhtml · [C26.blockSampleNecessary](C26.lean#L14440)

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

- Checked inside [C26.blockSampleNecessary / hit](C26.lean#L14454) · `(ω : Ω) (hω : ω ∉ E) (a : α) : ∃ j ∈ Finset.range s, I j ω = a`
- Checked inside [C26.blockSampleNecessary / miss](C26.lean#L14457) · `(j : ℕ) (hj : j ∈ Finset.range s) : I j ω ≠ a`
- Checked inside [C26.blockSampleNecessary / zero](C26.lean#L14460) · `: (∑ j ∈ Finset.range s, (x (I j ω))^2) = 0`
- Checked inside [C26.blockSampleNecessary / unit](C26.lean#L14462) · `: (∑ b, (x b)^2) = 1`
- Checked inside [C26.blockSampleNecessary / g](C26.lean#L14463) · `:= good ω hω x`
- Checked inside [C26.blockSampleNecessary / two](C26.lean#L14466) · `: (2:ℝ) ≤ (Fintype.card α : ℝ)`

## Lemma 21.53 · Column inner products.

With m positive copies per label, the inner product of columns a and b is one if the labels agree and zero otherwise.

Checked inline · 21. The price of seeing every direction · PDF code p. 156 · EPUB c21.xhtml · [C26.repeatedAxisGram](C26.lean#L14491)

```lean
theorem repeatedAxisGram {m : ℕ} (hm : 0 < m) (a b : α) :
    (∑ u : α × Fin m, repeatedAxis u a * repeatedAxis u b) =
      if a = b then (1:ℝ) else 0
```

- Checked inside [C26.repeatedAxisGram / hp](C26.lean#L14494) · `: (0:ℝ) < m`
- Checked inside [C26.repeatedAxisGram / e](C26.lean#L14495) · `: (1 / Real.sqrt (m:ℝ))^2 = 1 / (m:ℝ)`
- Checked inside [C26.repeatedAxisGram / per](C26.lean#L14498) · `(j : Fin m) : (∑ i : α, repeatedAxis (i,j) a * repeatedAxis (i,j) b) = if a = b then 1 / (m:ℝ) else 0`

## Lemma 21.54 · The law of one row.

Suppose r and m are positive. Every row has squared length 1/m. Its length squared divided by r equals the uniform row mass 1/(rm). Its length squared multiplied by the number of rows and divided by r equals one.

Checked inline · 21. The price of seeing every direction · PDF code p. 157 · EPUB c21.xhtml · [C26.repeatedAxisWeights](C26.lean#L14521)

```lean
theorem repeatedAxisWeights {m : ℕ} (hm : 0 < m)
    (hr : 0 < Fintype.card α) (u : α × Fin m) :
    let r : ℝ := Fintype.card α
    let l := ∑ a : α, (repeatedAxis u a)^2
    l = 1 / (m:ℝ) ∧ l / r = 1 / (r * m) ∧
      (r * m) * l / r = 1
```

- Checked inside [C26.repeatedAxisWeights / hp](C26.lean#L14527) · `: (0:ℝ) < m`
- Checked inside [C26.repeatedAxisWeights / rp](C26.lean#L14528) · `: (0:ℝ) < Fintype.card α`
- Checked inside [C26.repeatedAxisWeights / val](C26.lean#L14529) · `: (∑ a : α, (repeatedAxis u a)^2) = 1 / (m:ℝ)`

## Theorem 21.55 · Energy of the actual sample.

For any list of s sampled rows, the squared response energy rescaled by rm/s equals r/s times the sum of the squared coordinates at the chosen labels. The sample may contain repetitions.

Checked inline · 21. The price of seeing every direction · PDF code p. 157 · EPUB c21.xhtml · [C26.repeatedAxisEnergy](C26.lean#L14546)

```lean
theorem repeatedAxisEnergy {m s : ℕ} (hm : 0 < m) (hs : 0 < s)
    (J : Fin s → α × Fin m) (x : α → ℝ) :
    let r : ℝ := Fintype.card α
    r * m / s *
      (∑ j, (∑ a : α, repeatedAxis (J j) a * x a)^2) =
      r / s * ∑ j, (x (J j).1)^2
```

- Checked inside [C26.repeatedAxisEnergy / hp](C26.lean#L14552) · `: (0:ℝ) < m`
- Checked inside [C26.repeatedAxisEnergy / sp](C26.lean#L14553) · `: (0:ℝ) < s`
- Checked inside [C26.repeatedAxisEnergy / read](C26.lean#L14554) · `(j : Fin s) : (∑ a : α, repeatedAxis (J j) a * x a)^2 = (x (J j).1)^2 / (m:ℝ)`

## Lemma 21.56 · Cauchy–Schwarz on the support.

In a finite measure space suppose W and its square are integrable. If W vanishes outside a measurable set E, the square of its integral is at most the mass of E times the integral of W².

Checked inline · 21. The price of seeing every direction · PDF code p. 157 · EPUB c21.xhtml · [C26.supportCauchy](C26.lean#L14586)

```lean
theorem supportCauchy [IsFiniteMeasure μ] {E : Set Ω}
    (mE : MeasurableSet E) {W : Ω → ℝ} (hW : Integrable W μ)
    (h2 : Integrable (fun ω => (W ω)^2) μ)
    (hs : ∀ ω ∉ E, W ω = 0) :
    (∫ ω, W ω ∂μ)^2 ≤ μ.real E * ∫ ω, (W ω)^2 ∂μ
```

- Checked inside [C26.supportCauchy / null](C26.lean#L14594) · `: μ E = 0`
- Checked inside [C26.supportCauchy / ae](C26.lean#L14596) · `: W =ᵐ[μ] fun _ => (0:ℝ)`
- Checked inside [C26.supportCauchy / point](C26.lean#L14604) · `(ω : Ω) : 2*b*m*W ω ≤ b^2 * (W ω)^2 + m^2 * oneOn E ω`
- Checked inside [C26.supportCauchy / he](C26.lean#L14607) · `: oneOn E ω = 1`
- Checked inside [C26.supportCauchy / hw](C26.lean#L14611) · `:= h2.const_mul (b^2)`
- Checked inside [C26.supportCauchy / he](C26.lean#L14612) · `:= (oneOn_integrable (μ := μ) mE).const_mul (m^2)`
- Checked inside [C26.supportCauchy / H](C26.lean#L14613) · `:= integral_mono (hW.const_mul (2*b*m)) (hw.add he) point`

## Theorem 21.57 · The chance of a missing direction.

Take s independent uniform draws on r≥2 labels. Write a for r times (1−1/r) raised to s. The probability of missing at least one label lies between a/(1+a) and a.

Checked inline · 21. The price of seeing every direction · PDF code p. 158 · EPUB c21.xhtml · [C26.missingSandwich](C26.lean#L14630)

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

- Checked inside [C26.missingSandwich / r2](C26.lean#L14644) · `: 2 ≤ r`
- Checked inside [C26.missingSandwich / rp](C26.lean#L14647) · `: 0 < r`
- Checked inside [C26.missingSandwich / ha](C26.lean#L14648) · `: 0 < a`
- Checked inside [C26.missingSandwich / mE](C26.lean#L14650) · `: MeasurableSet E`
- Checked inside [C26.missingSandwich / integrable](C26.lean#L14652) · `: Integrable (missingCount I s) μ`
- Checked inside [C26.missingSandwich / support](C26.lean#L14655) · `(ω : Ω) (hω : ω ∉ E) : missingCount I s ω = 0`
- Checked inside [C26.missingSandwich / hi](C26.lean#L14658) · `: ω ∉ absent I s i`
- Checked inside [C26.missingSandwich / cs](C26.lean#L14661) · `:= supportCauchy mE integrable (missingCount_square_integrable I im s) support`
- Checked inside [C26.missingSandwich / bound](C26.lean#L14664) · `: a^2 ≤ μ.real E * (a + a^2)`
- Checked inside [C26.missingSandwich / h](C26.lean#L14672) · `:= measureReal_iUnion_fintype_le (μ := μ) (absent I s)`

## Corollary 21.58 · Quantifying agreement at small risk.

If a is nonnegative, the gap between the two bounds is a²/(1+a) and is at most a².

Checked inline · 21. The price of seeing every direction · PDF code p. 158 · EPUB c21.xhtml · [C26.missingBoundGap](C26.lean#L14684)

```lean
theorem missingBoundGap (a : ℝ) (ha : 0 ≤ a) :
    a - a/(1+a) = a^2/(1+a) ∧ a - a/(1+a) ≤ a^2
```

- Checked inside [C26.missingBoundGap / hp](C26.lean#L14686) · `: 0 < 1 + a`
- Checked inside [C26.missingBoundGap / e](C26.lean#L14687) · `: a - a/(1+a) = a^2/(1+a)`

## Theorem 21.59 · Rank and coverage.

For a positive copy count, the unscaled rectangular sample has trivial kernel if and only if every label is present. This includes a sample of length zero.

Checked inline · 21. The price of seeing every direction · PDF code p. 159 · EPUB c21.xhtml · [C26.repeatedAxisRank](C26.lean#L14710)

```lean
theorem repeatedAxisRank {m s : ℕ} (hm : 0 < m)
    (J : Fin s → α × Fin m) :
    (∀ x : α → ℝ,
      (∀ j, (∑ a, repeatedAxis (J j) a * x a) = 0) → x = 0) ↔
      ∀ a : α, ∃ j, (J j).1 = a
```

- Checked inside [C26.repeatedAxisRank / hp](C26.lean#L14715) · `:= Real.sqrt_pos.2 (show (0:ℝ) < m by exact_mod_cast hm)`
- Checked inside [C26.repeatedAxisRank / hz](C26.lean#L14720) · `(j : Fin s) : (∑ b, repeatedAxis (J j) b * x b) = 0`
- Checked inside [C26.repeatedAxisRank / ne](C26.lean#L14721) · `: (J j).1 ≠ a`
- Checked inside [C26.repeatedAxisRank / eq](C26.lean#L14723) · `:= congrFun (test x hz) a`
- Checked inside [C26.repeatedAxisRank / eq](C26.lean#L14728) · `:= hx j`

## Proposition 21.60 · The sampled Gram entries.

Suppose the copy count and sample size are both positive. The inner product of two sample columns, multiplied by the number of rows of the original table divided by the sample size, is zero off the diagonal. At a diagonal label a it equals the number of occurrences of a times the rank divided by the sample size.

Checked inline · 21. The price of seeing every direction · PDF code p. 159 · EPUB c21.xhtml · [C26.repeatedAxisSampleGram](C26.lean#L14738)

```lean
theorem repeatedAxisSampleGram {m s : ℕ} (hm : 0 < m) (hs : 0 < s)
    (J : Fin s → α × Fin m) (a b : α) :
    let r : ℝ := Fintype.card α
    let N := (Finset.univ.filter fun j => (J j).1 = a).card
    r * m / s *
        (∑ j, repeatedAxis (J j) a * repeatedAxis (J j) b) =
      if a = b then r * N / s else 0
```

- Checked inside [C26.repeatedAxisSampleGram / hp](C26.lean#L14745) · `: (0:ℝ) < m`
- Checked inside [C26.repeatedAxisSampleGram / sp](C26.lean#L14746) · `: (0:ℝ) < s`
- Checked inside [C26.repeatedAxisSampleGram / per](C26.lean#L14751) · `(j : Fin s) : repeatedAxis (J j) a * repeatedAxis (J j) a = if (J j).1 = a then 1 / (m:ℝ) else 0`
- Checked inside [C26.repeatedAxisSampleGram / per](C26.lean#L14762) · `(j : Fin s) : repeatedAxis (J j) a * repeatedAxis (J j) b = 0`

## Corollary 21.61 · An explicit rank threshold.

Suppose 0 < δ < 1 and r is at least two and at least the square of δ/(1−δ). Then the necessary bound from Theorem 21.52 implies a sample size of at least r log r divided by four.

Checked inline · 21. The price of seeing every direction · PDF code p. 159 · EPUB c21.xhtml · [C26.fixedRiskThreshold](C26.lean#L14780)

```lean
theorem fixedRiskThreshold (r δ : ℝ) (s : ℕ)
    (hr : 2 ≤ r) (hd : 0 < δ) (hd1 : δ < 1)
    (size : (δ / (1-δ))^2 ≤ r)
    (lower : (r-1)*Real.log (r*(1-δ)/δ) ≤ (s:ℝ)) :
    r * Real.log r / 4 ≤ (s:ℝ)
```

- Checked inside [C26.fixedRiskThreshold / rp](C26.lean#L14785) · `: 0 < r`
- Checked inside [C26.fixedRiskThreshold / dm](C26.lean#L14786) · `: 0 < 1-δ`
- Checked inside [C26.fixedRiskThreshold / qp](C26.lean#L14788) · `: 0 < q`
- Checked inside [C26.fixedRiskThreshold / bound](C26.lean#L14789) · `: r ≤ (r/q)^2`
- Checked inside [C26.fixedRiskThreshold / log](C26.lean#L14793) · `:= Real.log_le_log rp bound`
- Checked inside [C26.fixedRiskThreshold / u](C26.lean#L14798) · `: 0 ≤ Real.log r`

## Lemma 21.62 · Locating the deadline.

Almost surely at least one label is absent from the first s draws exactly when the covering time is at least s+1.

Checked inline · 21. The price of seeing every direction · PDF code p. 160 · EPUB c21.xhtml · [C26.deadlineEvent](C26.lean#L14823)

```lean
theorem deadlineEvent (I : ℕ → Ω → α) (ind : iIndepFun I μ)
    (im : ∀ j, Measurable (I j))
    (law : ∀ j, HasLaw (I j) (uniformOn Set.univ) μ)
    (s : ℕ) :
    (⋃ a, absent I s a) =ᵐ[μ]
      {ω | s+1 ≤ clockTime I ω (Fintype.card α)}
```

- Checked inside [C26.deadlineEvent / hit](C26.lean#L14832) · `: ClockHit I ω r T`
- Checked inside [C26.deadlineEvent / le](C26.lean#L14838) · `: T ≤ s`
- Checked inside [C26.deadlineEvent / eq](C26.lean#L14839) · `: seenLabels I ω T = Finset.univ`
- Checked inside [C26.deadlineEvent / mem](C26.lean#L14842) · `: a ∈ seenLabels I ω s`
- Checked inside [C26.deadlineEvent / eq](C26.lean#L14848) · `: seenLabels I ω s = Finset.univ`
- Checked inside [C26.deadlineEvent / small](C26.lean#L14855) · `:= hit.2 s ht`

## Theorem 21.63 · Using the mean clock.

For a nonempty finite alphabet the probability of missing a label in the first s draws is at most r(1+log r)/(s+1).

Checked inline · 21. The price of seeing every direction · PDF code p. 160 · EPUB c21.xhtml · [C26.coverageByMarkov](C26.lean#L14866)

```lean
theorem coverageByMarkov (I : ℕ → Ω → α) (ind : iIndepFun I μ)
    (im : ∀ j, Measurable (I j))
    (law : ∀ j, HasLaw (I j) (uniformOn Set.univ) μ)
    (s : ℕ) (hr : 0 < Fintype.card α) :
    let r : ℝ := Fintype.card α
    μ.real (⋃ a, absent I s a) ≤ r*(1+Real.log r)/((s:ℝ)+1)
```

- Checked inside [C26.coverageByMarkov / rp](C26.lean#L14874) · `: (0:ℝ) < r`
- Checked inside [C26.coverageByMarkov / lp](C26.lean#L14875) · `: 0 < Real.log ((r+1:ℕ):ℝ)`
- Checked inside [C26.coverageByMarkov / b](C26.lean#L14879) · `:= coverageClock_bounds I ind im law`
- Checked inside [C26.coverageByMarkov / finite](C26.lean#L14880) · `: (∫⁻ ω, f ω ∂μ) ≠ ∞`
- Checked inside [C26.coverageByMarkov / pos](C26.lean#L14881) · `: 0 < (∫⁻ ω, f ω ∂μ).toReal`
- Checked inside [C26.coverageByMarkov / hf](C26.lean#L14886) · `: AEMeasurable f μ`
- Checked inside [C26.coverageByMarkov / t](C26.lean#L14888) · `:= mul_meas_ge_le_lintegral₀ hf ((s+1:ℕ):ℝ≥0∞)`
- Checked inside [C26.coverageByMarkov / m](C26.lean#L14889) · `:= (ENNReal.toReal_mono finite t).trans b.2`
- Checked inside [C26.coverageByMarkov / event](C26.lean#L14890) · `: {ω | ((s+1:ℕ):ℝ≥0∞) ≤ f ω} = {ω | s+1 ≤ clockTime I ω r}`

## Theorem 21.64 · Two sufficient budgets for coverage.

Take r at least two and 0 < δ < 1. Each of the following conditions suffices to make the probability of at least one missing label at most δ. The clock condition is s+1 ≥ r(1+log r)/δ. The counting condition is s ≥ r log(r/δ).

Checked inline · 21. The price of seeing every direction · PDF code p. 161 · EPUB c21.xhtml · [C26.eitherCoverageBudget](C26.lean#L14909)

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

- Checked inside [C26.eitherCoverageBudget / two](C26.lean#L14919) · `: 2 ≤ r`
- Checked inside [C26.eitherCoverageBudget / rp](C26.lean#L14922) · `: 0 < r`
- Checked inside [C26.eitherCoverageBudget / dp](C26.lean#L14929) · `:= div_pos hd rp`
- Checked inside [C26.eitherCoverageBudget / du](C26.lean#L14930) · `: δ/r < 1`
- Checked inside [C26.eitherCoverageBudget / h](C26.lean#L14931) · `:= (rsMissLogBudget r (δ/r) (by linarith) dp du s).2`
- Checked inside [C26.eitherCoverageBudget / miss](C26.lean#L14933) · `: (1-1/r)^s < δ/r`
- Checked inside [C26.eitherCoverageBudget / bound](C26.lean#L14937) · `:= (lt_div_iff₀ rp).mp miss`

## Lemma 21.65 · Coherence of the repeated frame.

On a nonempty alphabet with a positive copy count, the supremum of the normalized leverage scores is one.

Checked inline · 21. The price of seeing every direction · PDF code p. 161 · EPUB c21.xhtml · [C26.repeatedAxisCoherence](C26.lean#L14957)

```lean
theorem repeatedAxisCoherence {m : ℕ} (hm : 0 < m)
    (hr : 0 < Fintype.card α) :
    let r : ℝ := Fintype.card α
    (⨆ u : α × Fin m, r*m*(∑ a, (repeatedAxis u a)^2)/r) = 1
```

- Checked inside [C26.repeatedAxisCoherence / point](C26.lean#L14963) · `(u : α × Fin m) : (Fintype.card α : ℝ)*m*(∑ a, (repeatedAxis u a)^2) / Fintype.card α = 1`

## Theorem 21.66 · Rescaling and the kernel.

For any nonzero real multiplier c, the sample with all rows multiplied by c has full column rank if and only if every label is present.

Checked inline · 21. The price of seeing every direction · PDF code p. 161 · EPUB c21.xhtml · [C26.scaledAxisRank](C26.lean#L14978)

```lean
theorem scaledAxisRank {m s : ℕ} (hm : 0 < m)
    (J : Fin s → α × Fin m) {c : ℝ} (hc : c ≠ 0) :
    (∀ x : α → ℝ,
      (∀ j, (∑ a, c * repeatedAxis (J j) a * x a) = 0) → x = 0) ↔
      ∀ a : α, ∃ j, (J j).1 = a
```

- Checked inside [C26.scaledAxisRank / point](C26.lean#L14984) · `(x : α → ℝ) (j : Fin s) : (∑ a, c * repeatedAxis (J j) a * x a) = 0 ↔ (∑ a, repeatedAxis (J j) a * x a) = 0`

## Lemma 21.67 · A projected uniform row.

A row drawn uniformly among all pairs projects to a uniform label if the label type is nonempty and the copy count is positive.

Checked inline · 21. The price of seeing every direction · PDF code p. 161 · EPUB c21.xhtml · [C26.uniformRowLabel](C26.lean#L15002)

```lean
theorem uniformRowLabel {m : ℕ} (hm : 0 < m)
    (hr : 0 < Fintype.card α) :
    HasLaw (Prod.fst : α × Fin m → α)
      (uniformOn Set.univ) (uniformOn Set.univ)
```

- Checked inside [C26.uniformRowLabel / hp](C26.lean#L15009) · `: (0:ℝ) < m`
- Checked inside [C26.uniformRowLabel / rp](C26.lean#L15010) · `: (0:ℝ) < Fintype.card α`
- Checked inside [C26.uniformRowLabel / fibre](C26.lean#L15016) · `: (Prod.fst : α × Fin m → α) ⁻¹' {a} = (S : Set (α × Fin m))`

## Theorem 21.68 · The experiment after forgetting the copy.

For independent measurable uniform row draws, the sequence of first coordinates consists of independent measurable uniform labels.

Checked inline · 21. The price of seeing every direction · PDF code p. 162 · EPUB c21.xhtml · [C26.projectedRows](C26.lean#L15039)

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

Checked inline · 21. The price of seeing every direction · PDF code p. 162 · EPUB c21.xhtml · [C26.exactSupportImprovement](C26.lean#L15062)

```lean
theorem exactSupportImprovement (a q b : ℝ)
    (ha : 0 < a) (hq : 0 < q) (sharp : q < a+a^2)
    (support : a^2 ≤ b*q) :
    a/(1+a) < a^2/q ∧ a^2/q ≤ b
```


## Theorem 21.70 · The logarithm survives perfect balance.

Take r at least two and a positive number m of copies of each scaled coordinate row. Take the first s draws of an independent sequence of uniform rows, with s positive. Each draw uses replacement. Fix 0 < δ < 1 and ε < 1. Outside a measurable exceptional event of probability at most δ, suppose that for every x the observed squared energy multiplied by rm/s is at least (1−ε) times its original squared norm. If r is at least the square of δ/(1−δ), then s is at least r log r divided by four.

Checked inline · 21. The price of seeing every direction · PDF code p. 162 · EPUB c21.xhtml · [C26.balancedFrameLowerBound](C26.lean#L15079)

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

- Checked inside [C26.balancedFrameLowerBound / transfer](C26.lean#L15099) · `(ω : Ω) (hω : ω ∉ E) (x : α → ℝ) : (1-ε)*(∑ a, (x a)^2) ≤ (Fintype.card α : ℝ)/s * ∑ j ∈ Finset.range s, (x (I j ω))^2`
- Checked inside [C26.balancedFrameLowerBound / e](C26.lean#L15102) · `:= repeatedAxisEnergy hm hs (fun j => J j ω) x`
- Checked inside [C26.balancedFrameLowerBound / index](C26.lean#L15103) · `:= Fin.sum_univ_eq_sum_range (fun j => (x (I j ω))^2) s`
- Checked inside [C26.balancedFrameLowerBound / lower](C26.lean#L15107) · `:= (blockSampleNecessary I meas iid marginal s hr mE he hd hd1 risk transfer).2`

## Lemma 22.1 · From a rough basis to safe weights.

With θ at most one third, each squared row norm lies between three quarters and three halves of its score. If a second map preserves these squared row norms within one third, the final weights lie between one half and twice the scores.

Checked inline · 22. Estimating leverage before sampling · PDF code p. 163 · EPUB c22.xhtml · [C26.rsTwoMaps](C26.lean#L15131)

```lean
theorem rsTwoMaps (l b w : Nat) (a : 3*l ≤ 4*b)
    (c : 2*b ≤ 3*l) (e : 2*b ≤ 3*w) (f : 3*w ≤ 4*b) :
    l ≤ 2*w ∧ w ≤ 2*l
```


## Proposition 22.2 · Normalize after taking both bounds.

If every score is between zero and one, the scores sum to a positive d, and the weights satisfy the conclusion of Lemma 22.1, sampling proportional to the weights yields B at most 4d in the notation of Chapter 18.

Checked inline · 22. Estimating leverage before sampling · PDF code p. 163 · EPUB c22.xhtml · [C26.rsNormalize](C26.lean#L15148)

```lean
theorem rsNormalize (l w d W : Nat) (a : l ≤ 2*w)
    (b : W ≤ 2*d) : l*W ≤ 4*d*w
```


## Exercise 22.3 · A hidden dependence. ★★★

Suppose k is less than d. Can a fixed realization of the right map preserve the squared norm of every row chosen after seeing it, with relative error γ strictly below one? Give the two-dimensional version.

Checked inline · 22. Estimating leverage before sampling · PDF code p. 163 · EPUB c22.xhtml · [C26.rsNullRow](C26.lean#L15164)

```lean
theorem rsNullRow (a b : Int) (h : a ≠ 0 ∨ b ≠ 0) :
    (-b)*a+a*b = 0 ∧ (-b ≠ 0 ∨ a ≠ 0)
```


## Exercise 22.4 · Counting the work. ★★

In an idealized model charge nd² for forming the full transformed table and (d²+nd)k for the compressed alternative. For n equal to ten thousand and d equal to two hundred, determine the greatest integer k with a strict saving. Which costs are being held fixed?

Checked inline · 22. Estimating leverage before sampling · PDF code p. 164 · EPUB c22.xhtml · [C26.rsCompressWork](C26.lean#L15184)

```lean
theorem rsCompressWork (k : Nat) :
    (200^2+10000*200)*k < 10000*200^2 ↔ k ≤ 196
```


## Theorem 22.5 · Why the triangular solve is legitimate.

Let A be injective with finite-dimensional domain. Suppose the squared-length band holds on its range for a linear map T with distortion θ below one. Suppose TA = QR with R a square linear map on the domain. Then R is bijective. No assumption on the diagonal of R is needed.

Checked inline · 22. Estimating leverage before sampling · PDF code p. 164 · EPUB c22.xhtml · [C26.cfPilotFactor](C26.lean#L15211)

```lean
theorem cfPilotFactor [FiniteDimensional ℝ X]
    (A : X →ₗ[ℝ] Y) (T : Y →ₗ[ℝ] Z)
    (Q : X →ₗ[ℝ] Z) (R : X →ₗ[ℝ] X)
    (inj : Function.Injective A)
    {θ : ℝ} (small : θ < 1) (band : cfBandOn T A.range θ)
    (qr : ∀ x, T (A x) = Q (R x)) :
    Function.Bijective R
```

- Checked inside [C26.cfPilotFactor / it](C26.lean#L15218) · `: Function.Injective (T ∘ₗ A)`
- Checked inside [C26.cfPilotFactor / ir](C26.lean#L15223) · `: Function.Injective R`

## Theorem 22.6 · A basis calibrated by the sketch.

Now regard the invertible factor R as a linear equivalence and suppose Q is an isometry. Put B = AR⁻¹. The ranges of B and A coincide. For every z, the squared length of z lies between (1−θ) and (1+θ) times the squared length of Bz.

Checked inline · 22. Estimating leverage before sampling · PDF code p. 164 · EPUB c22.xhtml · [C26.cfPilotCoordinates](C26.lean#L15237)

```lean
theorem cfPilotCoordinates (A : X →ₗ[ℝ] Y) (T : Y →ₗ[ℝ] Z)
    (Q : X →ₗᵢ[ℝ] Z) (R : X ≃ₗ[ℝ] X)
    {θ : ℝ} (band : cfBandOn T A.range θ)
    (qr : ∀ x, T (A x) = Q (R x)) :
    let B := A ∘ₗ R.symm.toLinearMap
    B.range = A.range ∧ ∀ z, (1-θ)*‖B z‖^2 ≤ ‖z‖^2 ∧
      ‖z‖^2 ≤ (1+θ)*‖B z‖^2
```

- Checked inside [C26.cfPilotCoordinates / eq](C26.lean#L15255) · `: T (B z) = Q z`
- Checked inside [C26.cfPilotCoordinates / h](C26.lean#L15258) · `:= band (B z) ⟨R.symm z,rfl⟩`

## Lemma 22.7 · Cancel only after checking for zero.

Let a and b be nonnegative real numbers. Suppose x² ≤ yz and ay² ≤ bx². Then ax² ≤ bz².

Checked inline · 22. Estimating leverage before sampling · PDF code p. 165 · EPUB c22.xhtml · [C26.cfDualCancel](C26.lean#L15269)

```lean
theorem cfDualCancel {a b x y z : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (test : x^2 ≤ y*z) (control : a*y^2 ≤ b*x^2) :
    a*x^2 ≤ b*z^2
```


## Lemma 22.8 · Test the adjoint on one preimage.

Let B and D be linear maps between the same two finite-dimensional real inner product spaces. Write Bᵀ and Dᵀ for their adjoints. If Dz = B(Bᵀy), then ‖Bᵀy‖² ≤ ‖z‖ ‖Dᵀy‖.

Checked inline · 22. Estimating leverage before sampling · PDF code p. 165 · EPUB c22.xhtml · [C26.cfDualTest](C26.lean#L15291)

```lean
theorem cfDualTest [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (B D : X →ₗ[ℝ] Y) (y : Y) (z : X)
    (eq : D z = B (LinearMap.adjoint B y)) :
    ‖LinearMap.adjoint B y‖^2 ≤ ‖z‖ * ‖LinearMap.adjoint D y‖
```


## Theorem 22.9 · Relative accuracy for every row.

Suppose B satisfies the inequalities of Theorem 22.6 with 0 ≤ θ < 1 and U is an isometry with the same range as B. For every y the squared norm of Bᵀy lies between the squared norm of Uᵀy divided by 1+θ and that same quantity divided by 1−θ.

Checked inline · 22. Estimating leverage before sampling · PDF code p. 165 · EPUB c22.xhtml · [C26.cfRelativeRows](C26.lean#L15312)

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

- Checked inside [C26.cfRelativeRows / test](C26.lean#L15326) · `:= cfDualTest U.toLinearMap B y z hz`
- Checked inside [C26.cfRelativeRows / h](C26.lean#L15327) · `:= (cal z).2`
- Checked inside [C26.cfRelativeRows / bound](C26.lean#L15331) · `:= cfDualCancel (a:=1) (b:=1+θ) zero_le_one (by positivity) test (by simpa only [one_mul] using h)`
- Checked inside [C26.cfRelativeRows / test](C26.lean#L15337) · `:= cfDualTest B U.toLinearMap y w hw`
- Checked inside [C26.cfRelativeRows / h](C26.lean#L15339) · `:= (cal v).1`
- Checked inside [C26.cfRelativeRows / bound](C26.lean#L15343) · `:= cfDualCancel (a:=1-θ) (b:=1) (sub_nonneg.mpr small.le) zero_le_one test (by simpa only [one_mul] using h)`

## Exercise 22.10 · A zero row and a right solve. ★★

Suppose the hypotheses of Theorem 22.9 hold. Prove that the two adjoint readings vanish together. In the setting of Theorem 22.6, if RW = Ω, show that AW = BΩ for any number of right sides.

Checked inline · 22. Estimating leverage before sampling · PDF code p. 165 · EPUB c22.xhtml · [C26.cfRowsAndSolve](C26.lean#L15357)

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

- Checked inside [C26.cfRowsAndSolve / h](C26.lean#L15373) · `:= (div_le_iff₀ (show 0 < 1+θ by positivity)).mp lo`

## Theorem 22.11 · The budget for unequal factors.

Suppose nonnegative scores ℓᵢ have positive sum D and aℓᵢ ≤ wᵢ ≤ bℓᵢ with 0 < a ≤ b. The sum W of the weights is positive. The numbers pᵢ = wᵢ/W are probabilities and ℓᵢ ≤ (b/a)Dpᵢ at every index.

Checked inline · 22. Estimating leverage before sampling · PDF code p. 166 · EPUB c22.xhtml · [C26.cfUnequalBudget](C26.lean#L15398)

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

- Checked inside [C26.cfUnequalBudget / low](C26.lean#L15407) · `: a*D ≤ W`
- Checked inside [C26.cfUnequalBudget / high](C26.lean#L15411) · `: W ≤ b*D`
- Checked inside [C26.cfUnequalBudget / hp](C26.lean#L15415) · `:= (mul_pos ha pos).trans_le low`
- Checked inside [C26.cfUnequalBudget / hw](C26.lean#L15419) · `:= (mul_nonneg ha.le (hl i)).trans (bounds i).1`
- Checked inside [C26.cfUnequalBudget / h](C26.lean#L15421) · `:= mul_le_mul (bounds i).1 high hp.le hw`

## Theorem 22.12 · No smaller universal multiplier.

For 0 < a < b and any c < b/a there are two positive scores of sum one and permitted weights such that the first score exceeds c times its normalized probability.

Checked inline · 22. Estimating leverage before sampling · PDF code p. 166 · EPUB c22.xhtml · [C26.cfBudgetSharp](C26.lean#L15435)

```lean
theorem cfBudgetSharp {a b c : ℝ} (ha : 0 < a)
    (lt : a < b) (target : c < b/a) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      c * (a*t/(a*t+b*(1-t))) < t
```

- Checked inside [C26.cfBudgetSharp / ca](C26.lean#L15440) · `:= (lt_div_iff₀ ha).mp target`
- Checked inside [C26.cfBudgetSharp / dp](C26.lean#L15441) · `: 0 < d`
- Checked inside [C26.cfBudgetSharp / ht](C26.lean#L15443) · `: 0 < t`
- Checked inside [C26.cfBudgetSharp / h1](C26.lean#L15444) · `: t < 1`
- Checked inside [C26.cfBudgetSharp / hd](C26.lean#L15445) · `: t < d`
- Checked inside [C26.cfBudgetSharp / aux](C26.lean#L15446) · `:= (lt_div_iff₀ (sub_pos.mpr lt)).mp hd`
- Checked inside [C26.cfBudgetSharp / gap](C26.lean#L15447) · `: c*a < a*t+b*(1-t)`
- Checked inside [C26.cfBudgetSharp / hp](C26.lean#L15448) · `:= add_pos (mul_pos ha ht) (mul_pos (ha.trans lt) (sub_pos.mpr h1))`

## Exercise 22.13 · Make the bad pair a genuine frame. ★★★

For the scores in Theorem 22.12, construct a real two-row, one-column orthonormal frame. Give a numerical example for a = 1/2, b = 2 and c = 7/2.

Checked inline · 22. Estimating leverage before sampling · PDF code p. 166 · EPUB c22.xhtml · [C26.cfFrameWitness](C26.lean#L15463)

```lean
theorem cfFrameWitness {t : ℝ} (ht : 0 < t) (h1 : t < 1) :
    (∃ x y : ℝ, x^2 = t ∧ y^2 = 1-t ∧ x^2+y^2 = 1) ∧
    let p : ℝ := (1/2*(1/8))/(1/2*(1/8)+2*(1-1/8))
    p = 1/29 ∧ 7/2 < (1/8)/p ∧ (1/8)/p = 29/8
```


## Proposition 22.14 · Two accuracy parameters.

Suppose 0 ≤ θ,γ < 1 and a score ℓ ≥ 0 is transformed into an energy u between ℓ/(1+θ) and ℓ/(1−θ). If w lies between (1−γ)u and (1+γ)u, then aℓ ≤ w ≤ bℓ. Moreover the multiplier b/a equals (1+θ)(1+γ) divided by (1−θ)(1−γ).

Checked inline · 22. Estimating leverage before sampling · PDF code p. 167 · EPUB c22.xhtml · [C26.cfAccuracyFactors](C26.lean#L15489)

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

- Checked inside [C26.cfAccuracyFactors / hp](C26.lean#L15498) · `:= sub_pos.mpr lt`
- Checked inside [C26.cfAccuracyFactors / hq](C26.lean#L15499) · `:= sub_pos.mpr lg`
- Checked inside [C26.cfAccuracyFactors / h](C26.lean#L15501) · `:= mul_le_mul_of_nonneg_left pilot.1 hq.le`
- Checked inside [C26.cfAccuracyFactors / h](C26.lean#L15505) · `:= mul_le_mul_of_nonneg_left pilot.2 (show 0 ≤ 1+γ by positivity)`

## Exercise 22.15 · Spend a fixed factor of four. ★★★

For a specified θ, determine all 0 ≤ γ < 1 for which the preceding multiplier is at most four. Recover Lemma 22.1 and find when even a perfect second pass cannot certify the target.

Checked inline · 22. Estimating leverage before sampling · PDF code p. 167 · EPUB c22.xhtml · [C26.cfFourBudget](C26.lean#L15522)

```lean
theorem cfFourBudget {θ γ : ℝ} (ht : θ < 1) (hg : 0 ≤ γ)
    (lg : γ < 1) :
    let c := (3-5*θ)/(5-3*θ)
    (((1+θ)*(1+γ))/((1-θ)*(1-γ)) ≤ 4 ↔ γ ≤ c) ∧
    (θ = 1/3 → c = 1/3) ∧ (θ = 3/5 → c = 0) ∧
    (3/5 < θ → ¬ γ ≤ c)
```

- Checked inside [C26.cfFourBudget / d](C26.lean#L15529) · `: 0 < 5-3*θ`

## Theorem 22.16 · A balanced split.

Among pairs of nonnegative tolerances below one having the same sum, the multiplier in Proposition 22.14 is smallest at the equal split. Equality holds only at that split.

Checked inline · 22. Estimating leverage before sampling · PDF code p. 167 · EPUB c22.xhtml · [C26.cfBalancedSplit](C26.lean#L15549)

```lean
theorem cfBalancedSplit {θ γ : ℝ} (ht : 0 ≤ θ) (lt : θ < 1)
    (hg : 0 ≤ γ) (lg : γ < 1) :
    let m := (θ+γ)/2
    let x := ((1+m)^2)/((1-m)^2)
    let y := ((1+θ)*(1+γ))/((1-θ)*(1-γ))
    x ≤ y ∧ (x = y ↔ θ = γ)
```

- Checked inside [C26.cfBalancedSplit / hm](C26.lean#L15556) · `: 0 < 1-m`
- Checked inside [C26.cfBalancedSplit / d](C26.lean#L15557) · `:= sq_pos_of_pos hm`
- Checked inside [C26.cfBalancedSplit / e](C26.lean#L15558) · `:= mul_pos (sub_pos.mpr lt) (sub_pos.mpr lg)`
- Checked inside [C26.cfBalancedSplit / gap](C26.lean#L15559) · `: (1+θ)*(1+γ)*(1-m)^2 - (1+m)^2*((1-θ)*(1-γ)) = (θ+γ)*(θ-γ)^2/2`
- Checked inside [C26.cfBalancedSplit / hp](C26.lean#L15570) · `: 0 < θ+γ`
- Checked inside [C26.cfBalancedSplit / hs](C26.lean#L15572) · `:= sq_pos_of_ne_zero (sub_ne_zero.mpr ne)`

## Lemma 23.1 · Curvature and tilt.

For a scalar quadratic Gu²−2gu with Gh=g, the excess over its value at h is G times the square of u−h.

Checked inline · 23. The cross term the embedding misses · PDF code p. 168 · EPUB c23.xhtml · [C26.rsTilt](C26.lean#L15612)

```lean
theorem rsTilt (G g h u : Int) (a : G*h = g) :
    G*u*u-2*g*u-(G*h*h-2*g*h) = G*(u-h)*(u-h)
```


## Proposition 23.2 · A weighted energy test.

In a two-block model suppose the two sampling ratios are bounded by B. Then their residual-weighted sum is at most B times the total residual energy for any nonnegative block energies.

Checked inline · 23. The cross term the embedding misses · PDF code p. 168 · EPUB c23.xhtml · [C26.rsResidualMass](C26.lean#L15634)

```lean
theorem rsResidualMass (x y u v B : Nat) (h : u ≤ B) (j : v ≤ B) :
    u*x + v*y ≤ B*(x+y)
```


## Exercise 23.3 · Several draws in the same example. ★★

Let s be positive and k the number of first-row draws. Find the fitted coordinate and characterize when its square is at most one quarter.

Checked inline · 23. The cross term the embedding misses · PDF code p. 169 · EPUB c23.xhtml · [C26.rsSignBalance](C26.lean#L15652)

```lean
theorem rsSignBalance (s k : Int) :
    (-s ≤ 2*(2*k-s) ∧ 2*(2*k-s) ≤ s) ↔
      (s ≤ 4*k ∧ 4*k ≤ 3*s)
```


## Exercise 23.4 · An adaptive response. ★★★

Return to the uniform draws in Exercise 23.3 and set s equal to two. Write down the three possible fitted coordinates and their probabilities for the fixed residual. Then explain why selecting a response after observing a general sketch is outside the preceding moment proof.

Checked inline · 23. The cross term the embedding misses · PDF code p. 169 · EPUB c23.xhtml · [C26.rsPairEnergy](C26.lean#L15681)

```lean
theorem rsPairEnergy (x : Int) :
    (x+x)*(x+x)+(x-x)*(x-x)+(x-x)*(x-x)+(-x-x)*(-x-x) =
      8*(x*x)
```


## Proposition 23.5 · Two limits on the same sequence of draws.

Suppose the first-row indicators are pairwise independent and identically distributed with first-row probability p strictly between zero and one. Almost surely Gₙ tends to one, gₙ tends to zero, the pooled displacement gₙ/Gₙ tends to zero and the average 2tₙ−1 of the one-draw fits tends to 2p−1.

Checked inline · 23. The cross term the embedding misses · PDF code p. 170 · EPUB c23.xhtml · [C26.rsStrongLaw](C26.lean#L15725)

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

- Checked inside [C26.rsStrongLaw / hx](C26.lean#L15746) · `: Integrable (X 0) μ`
- Checked inside [C26.rsStrongLaw / mean](C26.lean#L15748) · `: (∫ x, X 0 x ∂μ) = p`
- Checked inside [C26.rsStrongLaw / freq](C26.lean#L15750) · `: ∀ᵐ ω ∂μ, Tendsto (fun n => rsFrequency A n ω) atTop (nhds p)`
- Checked inside [C26.rsStrongLaw / q](C26.lean#L15752) · `:= strong_law_ae_real X hx (fun {i j} hij => ind i j hij) law`
- Checked inside [C26.rsStrongLaw / t](C26.lean#L15757) · `: Tendsto (fun n => rsFrequency A n ω / (2*p)) atTop (nhds (1/2))`
- Checked inside [C26.rsStrongLaw / h](C26.lean#L15759) · `:= hω.div_const (2*p)`
- Checked inside [C26.rsStrongLaw / z](C26.lean#L15762) · `: Tendsto (fun n => (1-rsFrequency A n ω) / (2*(1-p))) atTop (nhds (1/2))`
- Checked inside [C26.rsStrongLaw / nz](C26.lean#L15765) · `: 0 < 1-p`
- Checked inside [C26.rsStrongLaw / h](C26.lean#L15766) · `:= (tendsto_const_nhds (x := (1:ℝ))).sub hω`
- Checked inside [C26.rsStrongLaw / q](C26.lean#L15767) · `:= h.div_const (2*(1-p))`
- Checked inside [C26.rsStrongLaw / g](C26.lean#L15770) · `:= t.add z`
- Checked inside [C26.rsStrongLaw / b](C26.lean#L15771) · `:= t.sub z`
- Checked inside [C26.rsStrongLaw / ratio](C26.lean#L15774) · `:= b.div g (by norm_num)`

## Theorem 23.6 · A strict reduction in bias.

Let p and q be positive and sum to one. The two-draw pooled fit has mean (2p−1)(1−2pq). Its absolute bias is strictly smaller than that of the average of the two one-draw fits if and only if p differs from q.

Checked inline · 23. The cross term the embedding misses · PDF code p. 171 · EPUB c23.xhtml · [C26.cfPooledBias](C26.lean#L15796)

```lean
theorem cfPooledBias {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (mass : p+q = 1) :
    let m := p^2-q^2+2*p*q*(q-p)
    m = (2*p-1)*(1-2*p*q) ∧ (|m| < |2*p-1| ↔ p ≠ q)
```

- Checked inside [C26.cfPooledBias / eq](C26.lean#L15801) · `: m = (2*p-1)*(1-2*p*q)`
- Checked inside [C26.cfPooledBias / low](C26.lean#L15805) · `: 0 < 1-2*p*q`
- Checked inside [C26.cfPooledBias / high](C26.lean#L15807) · `: 1-2*p*q < 1`
- Checked inside [C26.cfPooledBias / z](C26.lean#L15812) · `: 2*p-1 = 0`
- Checked inside [C26.cfPooledBias / z](C26.lean#L15815) · `: 2*p-1 ≠ 0`

## Theorem 23.7 · Merge summaries by curvature.

For a finite set of workers, let Gᵢ be their total curvatures, gᵢ their total tilts and xᵢ their local fits. Suppose Gᵢxᵢ = gᵢ and the summed curvature is positive. The pooled solution is the curvature-weighted average of the local fits. It uniquely minimizes the summed scalar objective, even when some of the curvatures vanish.

Checked inline · 23. The cross term the embedding misses · PDF code p. 171 · EPUB c23.xhtml · [C26.cfPoolWorkers](C26.lean#L15827)

```lean
theorem cfPoolWorkers {ι : Type} [Fintype ι]
    (G g x : ι → ℝ) (fit : ∀ i, G i*x i = g i)
    (pos : 0 < ∑ i, G i) :
    let h := (∑ i, G i*x i)/(∑ i, G i)
    let L := fun z : ℝ => ∑ i, (G i*z^2-2*g i*z)
    (∑ i, G i)*h = ∑ i, g i ∧
    ∀ z, L h ≤ L z ∧ (L z = L h ↔ z = h)
```

- Checked inside [C26.cfPoolWorkers / normal](C26.lean#L15835) · `: (∑ i, G i)*h = ∑ i, g i`
- Checked inside [C26.cfPoolWorkers / calcL](C26.lean#L15839) · `(z : ℝ) : L z = (∑ i, G i)*z^2-2*(∑ i, g i)*z`
- Checked inside [C26.cfPoolWorkers / gap](C26.lean#L15845) · `: L z-L h = (∑ i, G i)*(z-h)^2`

## Exercise 23.8 · A report with the wrong weight. ★★

Take p = 3/4 and q = 1/4. One worker observes the first row and another observes the second row. Compare a vote with the pooled solution. Now let the first worker observe three copies of the first row. What if the coordinator averages the two local first-row frequencies without using their sample counts?

Checked inline · 23. The cross term the embedding misses · PDF code p. 172 · EPUB c23.xhtml · [C26.cfUnequalWorkers](C26.lean#L15864)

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

Checked inline · 23. The cross term the embedding misses · PDF code p. 172 · EPUB c23.xhtml · [C26.cfWorkerCounts](C26.lean#L15883)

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

- Checked inside [C26.cfWorkerCounts / hits](C26.lean#L15893) · `: (∑ i, s i*t i) = K`
- Checked inside [C26.cfWorkerCounts / first](C26.lean#L15895) · `: (∑ i, a i) = K*q`
- Checked inside [C26.cfWorkerCounts / second](C26.lean#L15898) · `: (∑ i, b i) = (N-K)*p`

## Exercise 23.10 · A test that cannot detect selection. ★★★

Let xᵢ be scalar outputs with probability weights wᵢ on a finite space. After observing the outcome, reverse the sign on a chosen subset A. Find the change in the mean. Show that even knowing the average of every function of the squared output cannot detect this operation. Recover Exercise 23.4.

Checked inline · 23. The cross term the embedding misses · PDF code p. 172 · EPUB c23.xhtml · [C26.cfFlipDetection](C26.lean#L15914)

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

Checked inline · 24. Two tolerances for least squares · PDF code p. 173 · EPUB c24.xhtml · [C26.rsFit](C26.lean#L15948)

```lean
theorem rsFit (E H D a d : Nat)
    (h : H ≤ 4*D) (g : 4*d*D ≤ a*E) :
    d*(E+H) ≤ (d+a)*E
```

- Checked inside [C26.rsFit / m](C26.lean#L15951) · `:= Nat.mul_le_mul_left d h`

## Exercise 24.2 · A budget for a fixed response. ★★

Let r and B be 50, τ equal to 0.01 and δ equal to 0.1. Use the bound log 2000 less than eight. Which term dominates and by how much does the sufficient count change if τ halves?

Checked inline · 24. Two tolerances for least squares · PDF code p. 173 · EPUB c24.xhtml · [C26.rsFitBudget](C26.lean#L15976)

```lean
theorem rsFitBudget :
    2000 * 10^8 < 27^8 ∧
    max (12*50*8) (8*50*100*10) = 400000 ∧
    max (12*50*8) (8*50*200*10) = 800000
```


## Proposition 24.3 · A minimum preserves one success.

If some energy in a list is at most a threshold, the running minimum initialized with any energy finishes at most that threshold.

Checked inline · 24. Two tolerances for least squares · PDF code p. 174 · EPUB c24.xhtml · [C26.rsWitness](C26.lean#L16000)

```lean
theorem rsWitness (b t : Nat) (xs : List Nat)
    (h : b ≤ t ∨ ∃ x ∈ xs, x ≤ t) : rsBest b xs ≤ t
```


## Exercise 24.4 · The cost of a shared pilot. ★★★

Suppose a common pilot for estimating the probabilities fails with probability at most one thousandth. Given a good pilot, each of five independent trials fails with probability at most one quarter. Is total risk at most two thousandths certified?

Checked inline · 24. Two tolerances for least squares · PDF code p. 174 · EPUB c24.xhtml · [C26.rsSharedPilot](C26.lean#L16024)

```lean
theorem rsSharedPilot :
    4^5 + 1000 < 2*4^5
```


## Theorem 24.5 · The equation residual uses part of the budget.

Let G be a linear operator on a real inner product space. Suppose ⟨x,Gx⟩ ≥ κ‖x‖² for every x, where κ is positive. For any proposed displacement h and tilt g put r = Gh−g. Then ‖h‖ ≤ (‖g‖+‖r‖)/κ.

Checked inline · 24. Two tolerances for least squares · PDF code p. 175 · EPUB c24.xhtml · [C26.cfFitDefect](C26.lean#L16056)

```lean
theorem cfFitDefect (G : X →ₗ[ℝ] X) {κ : ℝ} (pos : 0 < κ)
    (curve : ∀ x, κ*‖x‖^2 ≤ ⟪x,G x⟫_ℝ) (g h : X) :
    ‖h‖ ≤ (‖g‖+‖G h-g‖)/κ
```


## Theorem 24.6 · A budget split between solver and sketch.

Under the hypotheses of Theorem 24.5 let U be an isometry, and let the original residual e be perpendicular to its image. Suppose the tilt is at most α‖e‖ in norm and the equation residual at most β‖e‖. For α,β ≥ 0, the full squared loss is at most (1+((α+β)/κ)²)‖e‖².

Checked inline · 24. Two tolerances for least squares · PDF code p. 175 · EPUB c24.xhtml · [C26.cfFitSplit](C26.lean#L16080)

```lean
theorem cfFitSplit (U : X →ₗᵢ[ℝ] Y) (e : Y)
    (perp : ∀ x, ⟪U x,e⟫_ℝ = 0)
    (G : X →ₗ[ℝ] X) {κ : ℝ} (pos : 0 < κ)
    (curve : ∀ x, κ*‖x‖^2 ≤ ⟪x,G x⟫_ℝ) (g h : X)
    {α β : ℝ} (_ha : 0 ≤ α) (_hb : 0 ≤ β)
    (tilt : ‖g‖ ≤ α*‖e‖) (defect : ‖G h-g‖ ≤ β*‖e‖) :
    ‖U h-e‖^2 ≤ (1+((α+β)/κ)^2)*‖e‖^2
```

- Checked inside [C26.cfFitSplit / bound](C26.lean#L16087) · `: ‖h‖ ≤ ((α+β)/κ)*‖e‖`
- Checked inside [C26.cfFitSplit / hs](C26.lean#L16091) · `:= pow_le_pow_left₀ (norm_nonneg _) bound 2`

## Example 24.7 · The constant is attained.

In a single coefficient dimension take G to be multiplication by κ > 0. For a nonnegative tilt g and a prescribed error ρ ≥ 0, there exists h with |κh−g| = ρ and |h| = (|g|+ρ)/κ.

Checked inline · 24. Two tolerances for least squares · PDF code p. 175 · EPUB c24.xhtml · [C26.cfFitAttain](C26.lean#L16103)

```lean
theorem cfFitAttain {κ g ρ : ℝ} (pos : 0 < κ)
    (hg : 0 ≤ g) (hr : 0 ≤ ρ) :
    ∃ h : ℝ, |κ*h-g| = ρ ∧ |h| = (|g|+ρ)/κ
```


## Exercise 24.8 · A one percent allowance. ★★

Suppose κ = 1/2 and the sketch uses α = 3/100. What is the largest nonnegative β for which Theorem 24.6 certifies a squared loss factor at most 101/100? Would allocating β = 3/100 still certify this target?

Checked inline · 24. Two tolerances for least squares · PDF code p. 175 · EPUB c24.xhtml · [C26.cfFitOnePercent](C26.lean#L16121)

```lean
theorem cfFitOnePercent (β : ℝ) (hb : 0 ≤ β) :
    (1+((3/100+β)/(1/2))^2 ≤ 101/100 ↔ β ≤ 1/50) ∧
    ((3/100+3/100)/(1/2) : ℝ)^2 = 9/625 ∧
    (1/100 : ℝ) < 9/625
```


## Proposition 25.1 · Designing for a condition number.

To guarantee a condition number for B of at most K by this bound, it suffices that ε ≤ (K²−1)/(K²+1). Under the stated estimate these tests are equivalent after clearing the positive denominators.

Checked inline · 25. A sketch as a change of coordinates · PDF code p. 176 · EPUB c25.xhtml · [C26.rsCondition](C26.lean#L16153)

```lean
theorem rsCondition (h d M : Int) :
    d+h ≤ M*(d-h) ↔ (M+1)*h ≤ (M-1)*d
```


## Exercise 25.2 · Two distortions. ★★

Compare ε equal to three fifths with ε equal to one third. Determine the smallest certified integer bound for the condition number of H in each case, and say what this implies for B.

Checked inline · 25. A sketch as a change of coordinates · PDF code p. 176 · EPUB c25.xhtml · [C26.rsConditionTargets](C26.lean#L16167)

```lean
theorem rsConditionTargets (M : Nat) :
    (5+3 ≤ M*(5-3) ↔ 4 ≤ M) ∧
    (3+1 ≤ M*(3-1) ↔ 2 ≤ M)
```


## Lemma 25.3 · The adjoint order in two dimensions.

Let R have rows (1,t) and (0,1). For a row (a,b) of A and a vector (x,y), applying the row after the triangular solve equals applying the transformed row directly.

Checked inline · 25. A sketch as a change of coordinates · PDF code p. 177 · EPUB c25.xhtml · [C26.rsRightSolve](C26.lean#L16184)

```lean
theorem rsRightSolve (t a b x y : Int) :
    a*(x-t*y)+b*y = a*x+(b-a*t)*y
```


## Exercise 25.4 · Reusing a factor. ★

A setup costs 120 time units. Each transformed solve costs 15 and a direct alternative costs 39 per response. At how many responses is the setup strictly profitable? State the assumption on the design.

Checked inline · 25. A sketch as a change of coordinates · PDF code p. 177 · EPUB c25.xhtml · [C26.rsAmortize](C26.lean#L16201)

```lean
theorem rsAmortize (m : Nat) :
    120+15*m < 39*m ↔ 6 ≤ m
```


## Lemma 26.1 · Equioscillation.

For positive a ≤ c, after clearing the denominator a+c the two optimal endpoint multipliers are c−a and a−c. A trial step whose cleared endpoint magnitudes are both at most this radius must equal the balancing step.

Checked inline · 26. Refinement with the true residual · PDF code p. 178 · EPUB c26.xhtml · [C26.rsBalance](C26.lean#L16233)

```lean
theorem rsBalance (a c D w h : Int)
    (p : c*(D-w*a) ≤ c*h) (q : a*(w*c-D) ≤ a*h) :
    D*(c-a) ≤ (a+c)*h
```


## Exercise 26.2 · The undamped correction. ★★★

With ω equal to one, derive the worst contraction factor as a function of ε. At which distortion does the bound cease to guarantee strict contraction? Construct a scalar example showing the boundary can occur.

Checked inline · 26. Refinement with the true residual · PDF code p. 178 · EPUB c26.xhtml · [C26.rsUndamped](C26.lean#L16251)

```lean
theorem rsUndamped (h d : Nat) (u : h < d) :
    (h < d-h ↔ 2*h < d) ∧ (1-2 : Int) = -1
```


## Proposition 26.3 · A geometric certificate.

Suppose the initial error is at most E, and every certified output error times m is bounded by the preceding error. After k steps the error times m raised to k is at most E.

Checked inline · 26. Refinement with the true residual · PDF code p. 179 · EPUB c26.xhtml · [C26.rsGeometric](C26.lean#L16287)

```lean
theorem rsGeometric (x : Nat → Nat) (m E : Nat) (h : x 0 ≤ E)
    (d : ∀ k, m*x (k+1) ≤ x k) (k : Nat) : m^k*x k ≤ E
```


## Exercise 26.4 · Norm versus objective. ★★

With ε equal to one third and the optimal constant step, determine the first iteration at which the bound certifies a reduction by a million in the excess over the minimum squared loss. Does the same count suffice for a millionfold reduction of the fitted error norm?

Checked inline · 26. Refinement with the true residual · PDF code p. 179 · EPUB c26.xhtml · [C26.rsPrecision](C26.lean#L16304)

```lean
theorem rsPrecision :
    9^6 < 1000000 ∧ 1000000 ≤ 9^7 ∧
    3^12 < 1000000 ∧ 1000000 ≤ 3^13
```


## Proposition 27.1 · Contract the excess.

In integer units take a contraction factor one third and a noise budget two thirds of F. The excess of the new error over F, capped below by zero, times three is bounded by the previous capped excess.

Checked inline · 27. What a small computed residual certifies · PDF code p. 180 · EPUB c27.xhtml · [C26.rsPlateau](C26.lean#L16327)

```lean
theorem rsPlateau (v w F : Nat) (h : 3*w ≤ v+2*F) :
    3*(w-F) ≤ v-F
```


## Exercise 27.2 · A safe stop. ★★

Suppose a is at least one half. The computed gradient norm is three units and its evaluation error is at most one. Can one certify squared fitted error at most thirty? What if the error bound drops to one half?

Checked inline · 27. What a small computed residual certifies · PDF code p. 180 · EPUB c27.xhtml · [C26.rsStop](C26.lean#L16347)

```lean
theorem rsStop :
    30 < 2*(3+1)^2 ∧ 2*7^2 ≤ 30*4
```


## Lemma 27.3 · Relative stopping test.

If J equals the optimal value O plus D, and D is at most U while J is at least L, the cleared comparison 101U ≤ L guarantees 100D ≤ O.

Checked inline · 27. What a small computed residual certifies · PDF code p. 181 · EPUB c27.xhtml · [C26.rsRelativeStop](C26.lean#L16373)

```lean
theorem rsRelativeStop (J O D U L : Nat)
    (h : J = O+D) (u : D ≤ U) (l : L ≤ J)
    (e : 101*U ≤ L) : 100*D ≤ O
```


## Exercise 27.4 · A residual that drifts. ★★

Suppose exact scalar residual updates subtract a correction c, while stored updates subtract the same c and introduce an additive perturbation h. Show how the discrepancy evolves and decide whether a fixed positive h can accumulate even if the exact residual stays fixed.

Checked inline · 27. What a small computed residual certifies · PDF code p. 181 · EPUB c27.xhtml · [C26.rsDrift](C26.lean#L16390)

```lean
theorem rsDrift (saved actual c h : Int) :
    (saved-c+h)-(actual-c) = saved-actual+h
```


## Lemma 28.1 · The direction of monotonicity.

A squared singular value t contributes t/(t+λ) to a quantity studied below. Increasing λ from a to b with 0 < a ≤ b decreases this fraction. Determine when equality can occur.

Checked inline · 28. Leverage at a chosen resolution · PDF code p. 182 · EPUB c28.xhtml · [C26.rsShrink](C26.lean#L16416)

```lean
theorem rsShrink (t a b : Nat) (h : a ≤ b) :
    t*(t+a) ≤ t*(t+b) ∧
    (t*(t+a) = t*(t+b) ↔ t = 0 ∨ a = b)
```

- Checked inside [C26.rsShrink / ht](C26.lean#L16423) · `: 0 < t`
- Checked inside [C26.rsShrink / e](C26.lean#L16426) · `:= Nat.eq_of_mul_eq_mul_left ht k`
- Checked inside [C26.rsShrink / e](C26.lean#L16429) · `: a = b`

## Exercise 28.2 · A direction made cheap to ignore. ★★

Revisit Chapter 16 with one solitary observation, 100 ordinary observations, first-column entry 1/10 and all nonzero second-column entries one. Set λ equal to one. Compare the ridge score of the solitary row with that of a single ordinary row.

Checked inline · 28. Leverage at a chosen resolution · PDF code p. 183 · EPUB c28.xhtml · [C26.rsRidgePair](C26.lean#L16446)

```lean
theorem rsRidgePair :
    (100+1)*1 = 101 ∧ (100+1)*100 = 101*100 ∧
    1+100 = 101
```


## Proposition 28.3 · A local ceiling.

Suppose the unregularized energy is at least the measured row energy h, and h ≤ tc with t an upper bound on squared row norm and c the squared coefficient norm. Show that the regularized fraction cannot exceed t/(t+λ).

Checked inline · 28. Leverage at a chosen resolution · PDF code p. 183 · EPUB c28.xhtml · [C26.rsCeiling](C26.lean#L16465)

```lean
theorem rsCeiling (h D c t l : Nat) (a : h ≤ D) (b : h ≤ t*c) :
    h*(t+l) ≤ t*(D+l*c)
```

- Checked inside [C26.rsCeiling / z](C26.lean#L16468) · `:= Nat.mul_le_mul_right l b`

## Exercise 28.4 · A row of many copies. ★★

For m identical scalar rows of value one and penalty λ, find the total ridge leverage of the data and the leverage of the single added penalty row.

Checked inline · 28. Leverage at a chosen resolution · PDF code p. 183 · EPUB c28.xhtml · [C26.rsPenalty](C26.lean#L16481)

```lean
theorem rsPenalty (m p q : Nat) :
    m*q+p = p+q*m
```


## Lemma 29.1 · A coarse tail estimate.

Suppose the scale λ is represented indirectly by a positive estimate E of T and λ=E/k. If E is at least half the true T then the bound becomes D ≤ 3k.

Checked inline · 29. An effective dimension for sampling · PDF code p. 184 · EPUB c29.xhtml · [C26.rsTailScale](C26.lean#L16503)

```lean
theorem rsTailScale (E T k : Nat) (h : T ≤ 2*E) :
    k*E+k*T ≤ 3*k*E
```

- Checked inside [C26.rsTailScale / a](C26.lean#L16505) · `:= Nat.mul_le_mul_left k h`

## Proposition 29.2 · A penalty does not cancel from a relative error.

If the sampled regularized energy lies within one quarter of the original regularized energy then the absolute data error times four is at most the sum of the data energy and the penalty.

Checked inline · 29. An effective dimension for sampling · PDF code p. 185 · EPUB c29.xhtml · [C26.rsPenaltyError](C26.lean#L16524)

```lean
theorem rsPenaltyError (f g p : Int)
    (l : 3*(f+p) ≤ 4*(g+p)) (u : 4*(g+p) ≤ 5*(f+p)) :
    4*(f-g) ≤ f+p ∧ 4*(g-f) ≤ f+p
```


## Exercise 29.3 · A hidden large error. ★★★

Give a nonnegative scalar example where a sampled energy vanishes and the regularized comparison with distortion one quarter still holds. Find the smallest penalty relative to the nonzero original energy permitting this.

Checked inline · 29. An effective dimension for sampling · PDF code p. 185 · EPUB c29.xhtml · [C26.rsHidden](C26.lean#L16538)

```lean
theorem rsHidden (f p : Nat) :
    (3*(f+p) ≤ 4*p ∧ 4*p ≤ 5*(f+p)) ↔ 3*f ≤ p
```


## Exercise 29.4 · A one-sided regularization path. ★★★

A certificate controls both signs of the data discrepancy at penalty p. Transfer the guarantee to a larger penalty q with the same tolerance. Why can the direction not be reversed?

Checked inline · 29. An effective dimension for sampling · PDF code p. 185 · EPUB c29.xhtml · [C26.rsPath](C26.lean#L16554)

```lean
theorem rsPath (f g p q : Int) (a : p ≤ q)
    (h : 4*(g-f) ≤ f+p) (e : 4*(f-g) ≤ f+p) :
    4*(g-f) ≤ f+q ∧ 4*(f-g) ≤ f+q
```


## Lemma 30.1 · Exchanging captured mass.

Two weights x and y are attached to values a ≥ b. Moving h from y to x increases the captured sum by h(a−b). For h nonnegative this is nonnegative.

Checked inline · 30. From one direction to a projection cost · PDF code p. 186 · EPUB c30.xhtml · [C26.rsExchange](C26.lean#L16573)

```lean
theorem rsExchange (a b x y h : Int) (p : b ≤ a) (q : 0 ≤ h) :
    a*x+b*y ≤ a*(x+h)+b*(y-h)
```

- Checked inside [C26.rsExchange / e](C26.lean#L16575) · `:= Int.mul_le_mul_of_nonneg_right p q`

## Exercise 30.2 · Two poor estimates on one instance. ★★

Let k equal one, d equal 101, the top squared singular value equal 10000 and the remaining hundred values each equal one. At λ = T/k and the optimal P, compare the two bounds after removing the common factor ε.

Checked inline · 30. From one direction to a projection cost · PDF code p. 186 · EPUB c30.xhtml · [C26.rsTwoCosts](C26.lean#L16595)

```lean
theorem rsTwoCosts :
    100 + 100*(101-1) = 101*100 ∧
    10000+100*1 = 101*100
```


## Proposition 30.3 · Allowance for an inexact search.

Suppose a candidate has sampled cost at most the sampled cost of P⋆ plus η. With α = 1/40 and hence ε = 1/10, the above assumptions give nine times its true cost at most eleven times T plus ten times η.

Checked inline · 30. From one direction to a projection cost · PDF code p. 187 · EPUB c30.xhtml · [C26.rsOffset](C26.lean#L16632)

```lean
theorem rsOffset (f g t u c e : Int)
    (a : 9*f ≤ 10*(g+c)) (b : g ≤ u+e)
    (d : 10*(u+c) ≤ 11*t) :
    9*f ≤ 11*t+10*e
```


## Exercise 30.4 · A selection trap. ★★★

Two candidates have true costs 1 and 100. Their sampled costs are 2 and 1 respectively. Find separate corrections making both corrected costs exact. Show that no single correction even gives ten percent accuracy for both.

Checked inline · 30. From one direction to a projection cost · PDF code p. 187 · EPUB c30.xhtml · [C26.rsSelectionTrap](C26.lean#L16647)

```lean
theorem rsSelectionTrap (z : Int) :
    2+(-1 : Int) = 1 ∧ 1+(99 : Int) = 100 ∧
    ¬ (900 ≤ 10+z ∧ 20+z ≤ 11)
```


## Lemma 31.1 · No hidden coefficient error.

If the sum of the projection error and a list of nonnegative coefficient errors equals the projection error, every listed coefficient error is zero.

Checked inline · 31. Finding the range before finding the factors · PDF code p. 188 · EPUB c31.xhtml · [C26.rfNoSlack](C26.lean#L16689)

```lean
theorem rfNoSlack (xs : List Nat) (e : Nat)
    (h : e + rfEnergy xs = e) : ∀ x ∈ xs, x = 0
```


## Exercise 31.2 · A second spectral minimizer. ★★★

Let A be diagonal with entries three and two. Restrict the approximation to have columns in the first coordinate line. Exhibit two distinct diagonal minimizers for the spectral norm and compare their squared Frobenius errors.

Checked inline · 31. Finding the range before finding the factors · PDF code p. 189 · EPUB c31.xhtml · [C26.rfNonunique](C26.lean#L16709)

```lean
theorem rfNonunique :
    max 0 2 = max 1 2 ∧ 0^2+2^2 < 1^2+2^2
```


## Proposition 31.3 · The storage threshold.

Suppose n = r+a and d = r+b. The two factors take strictly less space than the original exactly when ab exceeds r squared.

Checked inline · 31. Finding the range before finding the factors · PDF code p. 189 · EPUB c31.xhtml · [C26.rfStorage](C26.lean#L16737)

```lean
theorem rfStorage (r a b : Nat) :
    r*((r+a)+(r+b)) < (r+a)*(r+b) ↔ r*r < a*b
```


## Exercise 31.4 · The last useful width. ★★

For a matrix with 120 rows and 80 columns determine the largest integer width giving a strict saving in this storage model. What if the target is forty and the extra width is eight?

Checked inline · 31. Finding the range before finding the factors · PDF code p. 189 · EPUB c31.xhtml · [C26.rfLastWidth](C26.lean#L16751)

```lean
theorem rfLastWidth (r : Nat) :
    (r*(120+80) < 120*80 ↔ r ≤ 47) ∧
    (40+8)*(120+80) = 120*80
```


## Lemma 32.1 · Cancellation before norm bounds.

In one leading coordinate and one tail coordinate, a trial map whose leading action is the identity leaves only the weighted tail discrepancy.

Checked inline · 32. A graph inside the sampled space · PDF code p. 190 · EPUB c32.xhtml · [C26.rfTrialResidual](C26.lean#L16782)

```lean
theorem rfTrialResidual (s t h z a b : Int) (e : h = 1) :
    rfTrial s t h z a b = (0,t*(b-z*a))
```


## Proposition 32.2 · A cheap relative guarantee.

Given a squared optimal tail T and a certified leakage bound D, suppose the error e satisfies e ≤ T+D and vD ≤ uT with v positive. Then ve ≤ (v+u)T.

Checked inline · 32. A graph inside the sampled space · PDF code p. 190 · EPUB c32.xhtml · [C26.rfTransfer](C26.lean#L16800)

```lean
theorem rfTransfer (e t d u v : Nat) (h : e ≤ t+d)
    (b : v*d ≤ u*t) : v*e ≤ (v+u)*t
```

- Checked inside [C26.rfTransfer / q](C26.lean#L16802) · `:= Nat.mul_le_mul_left v h`

## Exercise 32.3 · A tilted line. ★★★

Let A have diagonal (4,1) and Ω be the column (1,2). Compute the deterministic squared bound and the actual squared Frobenius projection error. Use only integers after clearing the common denominator.

Checked inline · 32. A graph inside the sampled space · PDF code p. 190 · EPUB c32.xhtml · [C26.rfTilted](C26.lean#L16816)

```lean
theorem rfTilted :
    let a := 2^2+4^2
    8^2+4^2 = 4*a ∧ 4*a < (1+2^2)*a
```


## Exercise 32.4 · A missing leading coordinate. ★★★

For diagonal entries s and t with s larger, take Ω equal to the second coordinate vector. Show that the squared error to squared optimal tail ratio can exceed any fixed positive integer B even when the sampled column is perfectly conditioned on its own span.

Checked inline · 32. A graph inside the sampled space · PDF code p. 190 · EPUB c32.xhtml · [C26.rfMissLeading](C26.lean#L16830)

```lean
theorem rfMissLeading (B : Nat) : B < (B+1)^2
```


## Lemma 33.1 · The dimension that controls the pole.

After removing the span of the other k−1 independent rows from k+p coordinates, the remaining dimension exceeds two exactly when p exceeds one.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 191 · EPUB c33.xhtml · [C26.rfReciprocal](C26.lean#L16857)

```lean
theorem rfReciprocal (k p : Nat) (h : 0 < k) :
    rfComplementDim k p = p+1 ∧
    (2 < rfComplementDim k p ↔ 1 < p)
```


## Proposition 33.2 · Budget conversion.

For integer k, p with p at least two, a sufficient condition for a squared error factor at most 1+1/m, where m is positive, is p ≥ mk+1. It is necessary for this particular bound.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 191 · EPUB c33.xhtml · [C26.rfWidth](C26.lean#L16877)

```lean
theorem rfWidth (m k p : Nat) (hp : 2 ≤ p) :
    m*((p-1)+k) ≤ (m+1)*(p-1) ↔ m*k+1 ≤ p
```


## Exercise 33.3 · Expected norm or squared norm? ★★

With k = 12 and p = 10, certify an expected Frobenius norm at most eight fifths of the optimal tail norm. Can the same numerical factor be certified for its square by this estimate?

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 191 · EPUB c33.xhtml · [C26.rfTwoScales](C26.lean#L16891)

```lean
theorem rfTwoScales :
    21*5^2 ≤ 8^2*9 ∧ 21*5 > 8*9
```


## Exercise 33.4 · Cost of a conditioning failure. ★★

Suppose a researcher discards all trials with residual energy above five times the certified expected upper bound. How small is the chance that four independent trials all fail this test when the bound is positive?

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 191 · EPUB c33.xhtml · [C26.rfRepeated](C26.lean#L16904)

```lean
theorem rfRepeated (x y : Nat) (h : 5*x ≤ y) :
    625*x^4 ≤ y^4
```


## Lemma 33.5 · The area of one slice.

For positive x the kernel exp((1−t)x/2) is integrable over t greater than one, with integral twice the reciprocal of x.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 192 · EPUB c33.xhtml · [C26.rfSlice](C26.lean#L16921)

```lean
theorem rfSlice (x : ℝ) (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => Real.exp ((1-t)/2*x))
      (Set.Ioi 1) ∧
    (∫ t : ℝ in Set.Ioi 1, Real.exp ((1-t)/2*x)) =
      2 * x⁻¹
```

- Checked inside [C26.rfSlice / ha](C26.lean#L16926) · `: -x/2 < 0`
- Checked inside [C26.rfSlice / split](C26.lean#L16927) · `(t : ℝ) : Real.exp ((1-t)/2*x) = Real.exp (x/2) * Real.exp ((-x/2)*t)`

## Lemma 33.6 · A nonempty Gaussian row misses zero.

A sum of squares with at least one standard Gaussian coordinate and all other entries real is positive almost surely. Independence is unnecessary here.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 192 · EPUB c33.xhtml · [C26.rfPositive](C26.lean#L16947)

```lean
theorem rfPositive {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : Nat} (Z : Fin n → Ω → ℝ)
    (j : Fin n) (law : HasLaw (Z j) (gaussianReal 0 1) μ) :
    ∀ᵐ ω ∂μ, 0 < (∑ i, (fun a => (Z i a)^2)) ω
```

- Checked inside [C26.rfPositive / hz](C26.lean#L16951) · `: ∀ᵐ ω ∂μ, Z j ω ≠ 0`

## Proposition 33.7 · The other slice.

Fix t greater than one. Replace x by the sum of n independent standard Gaussian squares. The kernel now has expectation t raised to the power −n/2.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 192 · EPUB c33.xhtml · [C26.rfLaplace](C26.lean#L16972)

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

- Checked inside [C26.rfLaplace / h](C26.lean#L16982) · `:= cfIndependentSquares Z meas ind law ((1-t)/2) (by linarith)`
- Checked inside [C26.rfLaplace / ht0](C26.lean#L16986) · `: 0 ≤ t`

## Theorem 33.8 · Exact threshold and reciprocal moment.

Let X be the sum of n independent standard Gaussian squares, with n positive. The reciprocal is integrable if and only if n exceeds two. In that case its expectation is 1/(n−2).

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 192 · EPUB c33.xhtml · [C26.rfMoment](C26.lean#L17002)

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

- Checked inside [C26.rfMoment / mx](C26.lean#L17015) · `: Measurable X`
- Checked inside [C26.rfMoment / e](C26.lean#L17016) · `: X = fun ω => ∑ i, Z i ω ^ 2`
- Checked inside [C26.rfMoment / mk](C26.lean#L17021) · `: AEStronglyMeasurable K (μ.prod ν)`
- Checked inside [C26.rfMoment / norm](C26.lean#L17023) · `(p : Ω × ℝ) : ‖K p‖ = K p`
- Checked inside [C26.rfMoment / slices](C26.lean#L17025) · `: ∀ᵐ ω ∂μ, Integrable (fun t => K (ω,t)) ν ∧ (∫ t, K (ω,t) ∂ν) = 2 * (X ω)⁻¹`
- Checked inside [C26.rfMoment / means](C26.lean#L17030) · `: ∀ᵐ t ∂ν, Integrable (fun ω => K (ω,t)) μ ∧ (∫ ω, K (ω,t) ∂μ) = t ^ a`
- Checked inside [C26.rfMoment / left](C26.lean#L17035) · `: Integrable K (μ.prod ν) ↔ Integrable (fun ω => (X ω)⁻¹) μ`
- Checked inside [C26.rfMoment / right](C26.lean#L17043) · `: Integrable K (μ.prod ν) ↔ a < -1`
- Checked inside [C26.rfMoment / crit](C26.lean#L17049) · `: a < -1 ↔ 2 < n`
- Checked inside [C26.rfMoment / ha](C26.lean#L17055) · `:= crit.mpr h`
- Checked inside [C26.rfMoment / hk](C26.lean#L17056) · `:= right.mpr ha`
- Checked inside [C26.rfMoment / iden](C26.lean#L17057) · `: 2 * (∫ ω, (X ω)⁻¹ ∂μ) = -1/(a+1)`
- Checked inside [C26.rfMoment / h2](C26.lean#L17068) · `: (n : ℝ) - 2 ≠ 0`
- Checked inside [C26.rfMoment / h1](C26.lean#L17071) · `: a + 1 ≠ 0`

## Lemma 33.9 · All the coordinates at once.

Express a standard Gaussian vector in any fixed orthonormal basis. Its coordinates have the product of the standard normal laws, including when the index set is empty.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 193 · EPUB c33.xhtml · [C26.rfTuple](C26.lean#L17094)

```lean
theorem rfTuple {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E)
    (Y : Ω → E) (law : HasLaw Y (stdGaussian E) μ) :
    HasLaw (fun ω i => b.repr (Y ω) i)
      (Measure.pi fun _ : ι => gaussianReal 0 1) μ
```

- Checked inside [C26.rfTuple / rot](C26.lean#L17100) · `: MeasurePreserving b.repr (stdGaussian E) (stdGaussian (EuclideanSpace ℝ ι))`
- Checked inside [C26.rfTuple / forget](C26.lean#L17103) · `: MeasurePreserving V (stdGaussian (EuclideanSpace ℝ ι)) (Measure.pi fun _ : ι => gaussianReal 0 1)`

## Theorem 33.10 · Reciprocal squared length in an inner product space.

Suppose a measurable vector Y has standard Gaussian law in a space of positive dimension n. Its squared length is positive almost surely. The reciprocal is integrable exactly for n greater than two and then has mean 1/(n−2).

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 194 · EPUB c33.xhtml · [C26.rfLength](C26.lean#L17121)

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

- Checked inside [C26.rfLength / joint](C26.lean#L17133) · `:= rfTuple b Y law`
- Checked inside [C26.rfLength / mz](C26.lean#L17136) · `(i : Fin n) : Measurable (Z i)`
- Checked inside [C26.rfLength / hz](C26.lean#L17139) · `(i : Fin n) : HasLaw (Z i) (gaussianReal 0 1) μ`
- Checked inside [C26.rfLength / ind](C26.lean#L17141) · `: iIndepFun Z μ`
- Checked inside [C26.rfLength / sq](C26.lean#L17146) · `: (∑ i, (fun ω => (Z i ω)^2)) = fun ω => ‖Y ω‖^2`
- Checked inside [C26.rfLength / hp](C26.lean#L17151) · `:= rfPositive Z ⟨0, hn⟩ (hz _)`
- Checked inside [C26.rfLength / he](C26.lean#L17152) · `:= rfMoment hn Z mz ind hz`

## Lemma 33.11 · The law inside a fixed subspace.

The orthogonal projection of a standard Gaussian vector onto a fixed subspace S has standard Gaussian law on S.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 194 · EPUB c33.xhtml · [C26.rfProjectLaw](C26.lean#L17163)

```lean
theorem rfProjectLaw (S : Submodule ℝ E) :
    MeasurePreserving S.orthogonalProjectionOnto
      (stdGaussian E) (stdGaussian S)
```

- Checked inside [C26.rfProjectLaw / h](C26.lean#L17166) · `:= S.orthogonalProjectionOnto.continuous.measurable`

## Exercise 33.12 · Test the oversampling rule. ★★

A fixed subspace has dimension p+1. For a standard Gaussian draw, find precisely when the inverse squared length of its projection is integrable, and find its mean in that case.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 194 · EPUB c33.xhtml · [C26.rfProjected](C26.lean#L17186)

```lean
theorem rfProjected (S : Submodule ℝ E)
    (p : Nat) (dim : Module.finrank ℝ S = p+1) :
    let Q := fun x : E => ‖S.orthogonalProjectionOnto x‖^2
    (∀ᵐ x ∂stdGaussian E, 0 < Q x) ∧
    (Integrable (fun x => (Q x)⁻¹) (stdGaussian E) ↔ 1 < p) ∧
    (1 < p → (∫ x, (Q x)⁻¹ ∂stdGaussian E) =
      ((p : ℝ)-1)⁻¹)
```

- Checked inside [C26.rfProjected / h](C26.lean#L17194) · `:= rfLength S.orthogonalProjectionOnto (rfProjectLaw S).measurable (rfProjectLaw S).hasLaw (by omega)`

## Lemma 33.13 · Remove any specified row.

Consider n+1 independent draws from the standard Gaussian law. Putting the other n draws in their inherited order first and the specified row last gives the product of those two laws.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 195 · EPUB c33.xhtml · [C26.rfSplit](C26.lean#L17221)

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

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 195 · EPUB c33.xhtml · [C26.rfFull](C26.lean#L17242)

```lean
theorem rfFull (n : Nat) (room : n ≤ Module.finrank ℝ E) :
    ∀ᵐ z ∂Measure.pi (fun _ : Fin n => stdGaussian E),
      LinearIndependent ℝ z
```

- Checked inside [C26.rfFull / cont](C26.lean#L17250) · `: Continuous U`
- Checked inside [C26.rfFull / op](C26.lean#L17258) · `: IsOpen {v : Fin (n+1) → E | LinearIndependent ℝ v}`
- Checked inside [C26.rfFull / joint](C26.lean#L17263) · `: ∀ᵐ p ∂ν.prod γ, LinearIndependent ℝ (U p)`
- Checked inside [C26.rfFull / dim](C26.lean#L17268) · `: Module.finrank ℝ S = n`
- Checked inside [C26.rfFull / total](C26.lean#L17270) · `:= S.finrank_add_finrank_orthogonal`
- Checked inside [C26.rfFull / outside](C26.lean#L17271) · `:= rfProjected S.orthogonal (Module.finrank ℝ E - (n+1)) (by omega)`
- Checked inside [C26.rfFull / zero](C26.lean#L17277) · `: S.orthogonal.orthogonalProjectionOnto x = 0`
- Checked inside [C26.rfFull / split](C26.lean#L17281) · `:= rfSplit (E := E) (0 : Fin (n+1))`

## Lemma 33.15 · A measurable cost even where the rank changes.

The function D is upper semicontinuous in all its inputs. In particular R is measurable.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 196 · EPUB c33.xhtml · [C26.rfCostMeasurable](C26.lean#L17314)

```lean
theorem rfCostMeasurable :
    UpperSemicontinuous (rfDist (E := E) (n := n)) ∧
    Measurable (rfCost (E := E) (n := n))
```

- Checked inside [C26.rfCostMeasurable / up](C26.lean#L17317) · `: UpperSemicontinuous (rfDist (E`
- Checked inside [C26.rfCostMeasurable / hc](C26.lean#L17331) · `: Continuous f`
- Checked inside [C26.rfCostMeasurable / mem](C26.lean#L17332) · `: f ⁻¹' Set.Iio t ∈ nhds a`
- Checked inside [C26.rfCostMeasurable / h](C26.lean#L17336) · `: (∑ i, c i • b.1 i) ∈ Submodule.span ℝ (Set.range b.1)`

## Lemma 33.16 · Freeze the other rows.

Suppose z consists of n linearly independent rows in dimension n+1+p. For a fresh Gaussian row x, D(z,x) is positive almost surely. The cost is integrable exactly for p greater than one and then has mean 1/(p−1). The answer does not depend on the conditioning tuple.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 196 · EPUB c33.xhtml · [C26.rfFrozen](C26.lean#L17350)

```lean
theorem rfFrozen (z : Fin n → E) (hz : LinearIndependent ℝ z)
    (p : Nat) (dim : Module.finrank ℝ E = n+1+p) :
    (∀ᵐ x ∂stdGaussian E, 0 < rfDist (z,x)) ∧
    (Integrable (fun x => rfCost (z,x)) (stdGaussian E) ↔
      1 < p) ∧
    (1 < p → (∫ x, rfCost (z,x) ∂stdGaussian E) =
      ((p : ℝ)-1)⁻¹)
```

- Checked inside [C26.rfFrozen / size](C26.lean#L17358) · `: Module.finrank ℝ S = n`
- Checked inside [C26.rfFrozen / total](C26.lean#L17360) · `:= S.finrank_add_finrank_orthogonal`
- Checked inside [C26.rfFrozen / h](C26.lean#L17361) · `:= rfProjected S.orthogonal p (by omega)`
- Checked inside [C26.rfFrozen / eq](C26.lean#L17362) · `(x : E) : rfDist (z,x) = ‖S.orthogonal.orthogonalProjectionOnto x‖`

## Theorem 33.17 · Average over the other rows.

For n+1 independent standard Gaussian rows in dimension n+1+p, every individual charge is measurable. It is integrable if and only if p exceeds one. In that case its expectation is 1/(p−1).

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 196 · EPUB c33.xhtml · [C26.rfRowAverage](C26.lean#L17401)

```lean
theorem rfRowAverage (j : Fin (n+1)) (p : Nat)
    (dim : Module.finrank ℝ E = n+1+p) :
    let μ := Measure.pi fun _ : Fin (n+1) => stdGaussian E
    Measurable (rfCharge (E := E) j) ∧
    (Integrable (rfCharge j) μ ↔ 1 < p) ∧
    (1 < p → (∫ z, rfCharge j z ∂μ) = ((p : ℝ)-1)⁻¹)
```

- Checked inside [C26.rfRowAverage / mr](C26.lean#L17411) · `: Measurable R`
- Checked inside [C26.rfRowAverage / ae](C26.lean#L17412) · `: ∀ᵐ z ∂ν, LinearIndependent ℝ z`
- Checked inside [C26.rfRowAverage / split](C26.lean#L17414) · `:= rfSplit (E := E) j`
- Checked inside [C26.rfRowAverage / pull](C26.lean#L17415) · `: Integrable (rfCharge j) μ ↔ Integrable R (ν.prod γ)`
- Checked inside [C26.rfRowAverage / each](C26.lean#L17418) · `(h : 1 < p) : (∀ᵐ z ∂ν, Integrable (fun x => R (z,x)) γ) ∧ (fun z => ∫ x, R (z,x) ∂γ) =ᵐ[ν] (fun _ => ((p : ℝ)-1)⁻¹)`
- Checked inside [C26.rfRowAverage / crit](C26.lean#L17424) · `: Integrable R (ν.prod γ) ↔ 1 < p`
- Checked inside [C26.rfRowAverage / pos](C26.lean#L17432) · `(b) : ‖R b‖ = R b`

## Exercise 33.18 · What if the columns are dependent? ★★★

For the sum of all n+1 charges, find the threshold for integrability and its mean when finite. Do we need independence between charges?

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 197 · EPUB c33.xhtml · [C26.rfTotal](C26.lean#L17454)

```lean
theorem rfTotal (n p : Nat)
    (dim : Module.finrank ℝ E = n+1+p) :
    let μ := Measure.pi fun _ : Fin (n+1) => stdGaussian E
    let C := fun z : Fin (n+1) → E => ∑ j, rfCharge j z
    (Integrable C μ ↔ 1 < p) ∧
    (1 < p → (∫ z, C z ∂μ) = ((n : ℝ)+1)/(p-1 : ℝ))
```

- Checked inside [C26.rfTotal / row](C26.lean#L17461) · `:= fun j => rfRowAverage j p dim`
- Checked inside [C26.rfTotal / all](C26.lean#L17462) · `(h : 1 < p) (j : Fin (n+1)) (_ : j ∈ Finset.univ) : Integrable (rfCharge j) μ`
- Checked inside [C26.rfTotal / pos](C26.lean#L17469) · `(j) : 0 ≤ rfCharge j z`

## Lemma 33.19 · The cost is a squared norm.

For every z and x, the squared length of h is R(z,x). If x is outside S then h is perpendicular to S and its inner product with x is one.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 197 · EPUB c33.xhtml · [C26.rfDualCost](C26.lean#L17512)

```lean
theorem rfDualCost (z : Fin n → E) (x : E) :
    let S := Submodule.span ℝ (Set.range z)
    ‖rfDual z x‖^2 = rfCost (z,x) ∧
    (x ∉ S → rfDual z x ∈ S.orthogonal ∧
      ⟪x,rfDual z x⟫_ℝ = 1)
```

- Checked inside [C26.rfDualCost / hw](C26.lean#L17519) · `: w ∈ S.orthogonal`
- Checked inside [C26.rfDualCost / dist](C26.lean#L17521) · `: rfDist (z,x) = ‖w‖`
- Checked inside [C26.rfDualCost / sub](C26.lean#L17526) · `: w = x - S.starProjection x`
- Checked inside [C26.rfDualCost / ne](C26.lean#L17537) · `: w ≠ 0`
- Checked inside [C26.rfDualCost / nz](C26.lean#L17541) · `: ‖w‖^2 ≠ 0`
- Checked inside [C26.rfDualCost / pair](C26.lean#L17542) · `: ⟪x,w⟫_ℝ = ‖w‖^2`
- Checked inside [C26.rfDualCost / hh](C26.lean#L17543) · `: ⟪S.starProjection x,w⟫_ℝ = 0`

## Theorem 33.20 · Exact price of any other solution.

Suppose x lies outside S. For every vector y perpendicular to S with inner product one against x, its squared length is R(z,x) plus the squared length of y−h. Thus h is the unique shortest solution.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 198 · EPUB c33.xhtml · [C26.rfDualMinimum](C26.lean#L17560)

```lean
theorem rfDualMinimum (z : Fin n → E) (x y : E)
    (hx : x ∉ Submodule.span ℝ (Set.range z))
    (hy : y ∈ (Submodule.span ℝ (Set.range z)).orthogonal)
    (unit : ⟪x,y⟫_ℝ = 1) :
    ‖y‖^2 = rfCost (z,x) + ‖y-rfDual z x‖^2 ∧
    rfCost (z,x) ≤ ‖y‖^2 ∧
    (‖y‖^2 = rfCost (z,x) ↔ y = rfDual z x)
```

- Checked inside [C26.rfDualMinimum / perp](C26.lean#L17570) · `: d ∈ S.orthogonal`
- Checked inside [C26.rfDualMinimum / proj](C26.lean#L17571) · `: ⟪S.starProjection x,d⟫_ℝ = 0`
- Checked inside [C26.rfDualMinimum / cross](C26.lean#L17573) · `: ⟪rfDual z x,d⟫_ℝ = 0`
- Checked inside [C26.rfDualMinimum / van](C26.lean#L17574) · `: ⟪x,d⟫_ℝ = 0`
- Checked inside [C26.rfDualMinimum / w](C26.lean#L17577) · `: rfPerp z x = x - S.starProjection x`
- Checked inside [C26.rfDualMinimum / e](C26.lean#L17581) · `:= norm_add_sq_real (rfDual z x) d`

## Lemma 33.21 · Read a residual by polarization.

Fix u. The inner product of u with the residual of x against the rows z equals half the squared distance at x+u minus half the sum of the squared distances at x and at u. The residual and the normalized column depend measurably on the rows and x.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 198 · EPUB c33.xhtml · [C26.rfPerpMeasurable](C26.lean#L17609)

```lean
theorem rfPerpMeasurable :
    (∀ (z : Fin n → E) (x u : E), ⟪u,rfPerp z x⟫_ℝ =
      (rfDist (z,u+x)^2 - rfDist (z,u)^2 - rfDist (z,x)^2)/2) ∧
    Measurable (fun a : (Fin n → E) × E => rfPerp a.1 a.2) ∧
    Measurable (fun a : (Fin n → E) × E => rfDual a.1 a.2)
```

- Checked inside [C26.rfPerpMeasurable / polar](C26.lean#L17614) · `(z : Fin n → E) (x u : E) : ⟪u,rfPerp z x⟫_ℝ = (rfDist (z,u+x)^2 - rfDist (z,u)^2 - rfDist (z,x)^2)/2`
- Checked inside [C26.rfPerpMeasurable / d](C26.lean#L17618) · `(v : E) : rfDist (z,v) = ‖T.starProjection v‖`
- Checked inside [C26.rfPerpMeasurable / fixed](C26.lean#L17623) · `: T.starProjection (T.starProjection x) = T.starProjection x`
- Checked inside [C26.rfPerpMeasurable / md](C26.lean#L17631) · `:= (rfCostMeasurable (E := E) (n := n)).1.measurable`
- Checked inside [C26.rfPerpMeasurable / coord](C26.lean#L17634) · `(i) : Measurable (fun a => b.repr (W a) i)`
- Checked inside [C26.rfPerpMeasurable / m1](C26.lean#L17636) · `:= md.comp (measurable_fst.prodMk (measurable_const.add measurable_snd) : Measurable (fun a : (Fin n → E) × E => (a.1,b i+a.2)))`
- Checked inside [C26.rfPerpMeasurable / m2](C26.lean#L17639) · `:= md.comp (measurable_fst.prodMk measurable_const : Measurable (fun a : (Fin n → E) × E => (a.1,b i)))`
- Checked inside [C26.rfPerpMeasurable / mw](C26.lean#L17643) · `: Measurable W`
- Checked inside [C26.rfPerpMeasurable / eq](C26.lean#L17644) · `: W = fun a => ∑ i, b.repr (W a) i • b i`

## Theorem 33.22 · The unique minimum right inverse.

Suppose the rows are independent in the linear algebra sense. Then H₀ is a right inverse. For every right inverse H, F(H) = F(H₀) + F(H−H₀). In particular H₀ is the unique minimizer.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 199 · EPUB c33.xhtml · [C26.rfBest](C26.lean#L17685)

```lean
theorem rfBest (z : Fin (n+1) → E) (hz : LinearIndependent ℝ z) :
    rfIsRight z (rfInverse z) ∧
    ∀ H, rfIsRight z H →
      rfFrob H = rfFrob (rfInverse z) + rfFrob (H - rfInverse z) ∧
      rfFrob (rfInverse z) ≤ rfFrob H ∧
      (rfFrob H = rfFrob (rfInverse z) ↔ H = rfInverse z)
```

- Checked inside [C26.rfBest / out](C26.lean#L17693) · `(j) : z j ∉ S j`
- Checked inside [C26.rfBest / column](C26.lean#L17699) · `(j)`
- Checked inside [C26.rfBest / one](C26.lean#L17711) · `(j) : ‖H j‖^2 = ‖rfInverse z j‖^2 + ‖H j - rfInverse z j‖^2`
- Checked inside [C26.rfBest / orth](C26.lean#L17713) · `: H j ∈ (S j).orthogonal`
- Checked inside [C26.rfBest / unit](C26.lean#L17723) · `: ⟪z j,H j⟫_ℝ = 1`
- Checked inside [C26.rfBest / opt](C26.lean#L17724) · `:= (rfDualMinimum (row j) (z j) (H j) (out j) orth unit).1`
- Checked inside [C26.rfBest / split](C26.lean#L17728) · `: rfFrob H = rfFrob (rfInverse z) + rfFrob (H - rfInverse z)`
- Checked inside [C26.rfBest / pos](C26.lean#L17733) · `: 0 ≤ rfFrob (H - rfInverse z)`
- Checked inside [C26.rfBest / zero](C26.lean#L17738) · `:= (add_eq_left.mp (split.symm.trans eq))`
- Checked inside [C26.rfBest / bound](C26.lean#L17740) · `: ‖H j - rfInverse z j‖^2 ≤ rfFrob (H - rfInverse z)`
- Checked inside [C26.rfBest / h](C26.lean#L17743) · `:= le_antisymm (bound.trans zero.le) (sq_nonneg ‖H j - rfInverse z j‖)`

## Theorem 33.23 · The inverse moment for the actual experiment.

Take k = n+1 and draw k standard Gaussian rows independently in dimension k+p. The array H₀ is measurable and is the unique minimum right inverse almost surely. Its squared Frobenius norm is integrable precisely when p exceeds one. When finite its expectation is k/(p−1).

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 200 · EPUB c33.xhtml · [C26.rfInverseLaw](C26.lean#L17760)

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

- Checked inside [C26.rfInverseLaw / split](C26.lean#L17775) · `:= rfSplit (E := E) j`
- Checked inside [C26.rfInverseLaw / md](C26.lean#L17776) · `:= (rfPerpMeasurable (E := E) (n := n)).2.2`
- Checked inside [C26.rfInverseLaw / pull](C26.lean#L17777) · `:= md.comp split.measurable`
- Checked inside [C26.rfInverseLaw / eq](C26.lean#L17781) · `(z : Fin (n+1) → E) : rfFrob (H z) = ∑ j, rfCharge j z`

## Lemma 33.24 · A probe in an arbitrary direction.

For a standard Gaussian row x and any fixed h the square of their inner product is integrable with mean ‖h‖².

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 200 · EPUB c33.xhtml · [C26.rfScalar](C26.lean#L17810)

```lean
theorem rfScalar (h : E) :
    Integrable (fun x => ⟪h,x⟫_ℝ^2) (stdGaussian E) ∧
    (∫ x, ⟪h,x⟫_ℝ^2 ∂stdGaussian E) = ‖h‖^2
```

- Checked inside [C26.rfScalar / sq](C26.lean#L17814) · `:= IsGaussian.memLp_dual (stdGaussian E) L 2 (by simp)`

## Proposition 33.25 · Average the leakage.

For a fixed column array H and a fresh block of independent standard Gaussian rows, the leakage is integrable and has mean T F(H).

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 201 · EPUB c33.xhtml · [C26.rfLeakFixed](C26.lean#L17838)

```lean
theorem rfLeakFixed (s : Fin m → ℝ) (H : Fin (n+1) → E) :
    let ν := Measure.pi fun _ : Fin m => stdGaussian E
    Integrable (rfLeak s H) ν ∧
    (∫ Z, rfLeak s H Z ∂ν) = (∑ i, (s i)^2) * rfFrob H
```

- Checked inside [C26.rfLeakFixed / row](C26.lean#L17845) · `(i : Fin m)`
- Checked inside [C26.rfLeakFixed / each](C26.lean#L17847) · `(i j) : Integrable (f i j) ν`
- Checked inside [C26.rfLeakFixed / mean](C26.lean#L17849) · `(i j) : (∫ Z, f i j Z ∂ν) = ‖H j‖^2`
- Checked inside [C26.rfLeakFixed / part](C26.lean#L17853) · `(i) : Integrable (fun Z => (s i)^2 * ∑ j, f i j Z) ν`

## Theorem 33.26 · The two blocks together.

Give the first block k = n+1 standard Gaussian rows in dimension k+p and the second block m standard Gaussian rows in that dimension, all independent. Use H₀ from the first block in the leakage from the second. The leakage is integrable if and only if T is zero or p exceeds one. When p exceeds one its expectation is Tk/(p−1).

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 201 · EPUB c33.xhtml · [C26.rfLeakLaw](C26.lean#L17883)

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

- Checked inside [C26.rfLeakLaw / ih](C26.lean#L17895) · `:= rfInverseLaw n p dim`
- Checked inside [C26.rfLeakLaw / invM](C26.lean#L17896) · `: Measurable (rfInverse (n`
- Checked inside [C26.rfLeakLaw / md](C26.lean#L17897) · `: Measurable D`
- Checked inside [C26.rfLeakLaw / pos](C26.lean#L17907) · `(b) : ‖D b‖ = D b`
- Checked inside [C26.rfLeakLaw / mean](C26.lean#L17912) · `(z) : (∫ Z, D (z,Z) ∂ν) = T * F z`
- Checked inside [C26.rfLeakLaw / slices](C26.lean#L17914) · `: ∀ᵐ z ∂μ, Integrable (fun Z => D (z,Z)) ν`
- Checked inside [C26.rfLeakLaw / crit](C26.lean#L17916) · `: Integrable D (μ.prod ν) ↔ T = 0 ∨ 1 < p`

## Exercise 33.27 · An infinite estimate and a bounded error. ★★★

Take any measurable squared error Q on these same draws. Assume it is nonnegative and at most T plus the leakage. For p greater than one derive the bound in squared Frobenius units. Does divergence of the leakage prevent Q from having finite mean?

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 202 · EPUB c33.xhtml · [C26.rfErrorMean](C26.lean#L17940)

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

- Checked inside [C26.rfErrorMean / norm](C26.lean#L17954) · `(b)`
- Checked inside [C26.rfErrorMean / leakage](C26.lean#L17957) · `:= rfLeakLaw s n p dim`
- Checked inside [C26.rfErrorMean / hd](C26.lean#L17958) · `: Integrable D (μ.prod ν)`
- Checked inside [C26.rfErrorMean / hc](C26.lean#L17959) · `: Integrable (fun _ => T) (μ.prod ν)`
- Checked inside [C26.rfErrorMean / h](C26.lean#L17960) · `: Integrable (fun b => T + D b) (μ.prod ν)`
- Checked inside [C26.rfErrorMean / hq](C26.lean#L17961) · `: Integrable Q (μ.prod ν)`

## Lemma 33.28 · Flatten a table of independent draws.

Suppose each of the entries has probability law ρ. Drawing the rows independently, each from the product law over its entries, gives the product law on pairs of indices when we remove the row grouping. Conversely grouping those pairs into rows recovers the original law.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 202 · EPUB c33.xhtml · [C26.rfFlatten](C26.lean#L17984)

```lean
theorem rfFlatten {A : Type} [MeasurableSpace A]
    (ρ : Measure A) [IsProbabilityMeasure ρ]
    (I J : Type) [Fintype I] [Fintype J] :
    let μ := Measure.pi fun _ : I => Measure.pi fun _ : J => ρ
    let ν := Measure.pi fun _ : I × J => ρ
    let e := MeasurableEquiv.curry I J A
    MeasurePreserving e.symm μ ν ∧ MeasurePreserving e ν μ
```

- Checked inside [C26.rfFlatten / forward](C26.lean#L17992) · `: MeasurePreserving e.symm μ ν`
- Checked inside [C26.rfFlatten / pre](C26.lean#L17995) · `: e.symm ⁻¹' Set.univ.pi s = Set.univ.pi R`

## Lemma 33.29 · Exchange rows and columns.

Transposing a rectangular array of independent samples of law ρ produces independent rows with the expected product law.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 202 · EPUB c33.xhtml · [C26.rfTranspose](C26.lean#L18018)

```lean
theorem rfTranspose {A : Type} [MeasurableSpace A]
    (ρ : Measure A) [IsProbabilityMeasure ρ]
    (I J : Type) [Fintype I] [Fintype J] :
    MeasurePreserving (fun z : I → J → A => fun j i => z i j)
      (Measure.pi fun _ : I => Measure.pi fun _ : J => ρ)
      (Measure.pi fun _ : J => Measure.pi fun _ : I => ρ)
```

- Checked inside [C26.rfTranspose / swap](C26.lean#L18024) · `:= measurePreserving_piCongrLeft (fun _ : I × J => ρ) (Equiv.prodComm J I)`
- Checked inside [C26.rfTranspose / rev](C26.lean#L18026) · `:= MeasurePreserving.symm _ swap`

## Theorem 33.30 · Rotate, transpose and split.

Draw l independent standard Gaussian columns in X. For the fixed basis b, the pair (W,Z) has the product law of two independent row blocks with respectively k and m rows. Each row has standard Gaussian law in l dimensions.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 203 · EPUB c33.xhtml · [C26.rfBlocksLaw](C26.lean#L18060)

```lean
theorem rfBlocksLaw
    (b : OrthonormalBasis (Fin k ⊕ Fin m) ℝ X) (l : Nat) :
    let γ := stdGaussian (EuclideanSpace ℝ (Fin l))
    MeasurePreserving (rfBlocks b (l := l))
      (Measure.pi fun _ : Fin l => stdGaussian X)
      ((Measure.pi fun _ : Fin k => γ).prod
        (Measure.pi fun _ : Fin m => γ))
```

- Checked inside [C26.rfBlocksLaw / one](C26.lean#L18070) · `: MeasurePreserving coord (stdGaussian X) (Measure.pi fun _ : Fin k ⊕ Fin m => ρ)`
- Checked inside [C26.rfBlocksLaw / cols](C26.lean#L18074) · `:= measurePreserving_pi (fun _ : Fin l => stdGaussian X) (fun _ : Fin l => Measure.pi fun _ : Fin k ⊕ Fin m => ρ) (f := fun _ => coord) (fun _ => one)`
- Checked inside [C26.rfBlocksLaw / trans](C26.lean#L18078) · `:= rfTranspose ρ (Fin l) (Fin k ⊕ Fin m)`
- Checked inside [C26.rfBlocksLaw / pack](C26.lean#L18079) · `: MeasurePreserving (fun x : Fin l → ℝ => WithLp.toLp 2 x) (Measure.pi fun _ : Fin l => ρ) γ`
- Checked inside [C26.rfBlocksLaw / rows](C26.lean#L18083) · `:= measurePreserving_pi (fun _ : Fin k ⊕ Fin m => Measure.pi fun _ : Fin l => ρ) (fun _ : Fin k ⊕ Fin m => γ) (f := fun _ => WithLp.toLp 2) (fun _ => pack)`
- Checked inside [C26.rfBlocksLaw / split](C26.lean#L18087) · `:= measurePreserving_sumPiEquivProdPi (fun _ : Fin k ⊕ Fin m => γ)`

## Lemma 33.31 · All the trial vectors belong to the sample.

Given any coefficients h in the l-dimensional Euclidean space, the image under A of the combination of sampled inputs with coefficients h lies in the sample span. Its coefficient on each basis image in the resulting expansion is the inner product of the corresponding coordinate row with h.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 203 · EPUB c33.xhtml · [C26.rfInSpan](C26.lean#L18113)

```lean
theorem rfInSpan (A : X →ₗ[ℝ] Y)
    (b : OrthonormalBasis (Fin (n+1) ⊕ Fin m) ℝ X)
    (Ω : Fin l → X) (h : EuclideanSpace ℝ (Fin l)) :
    let v := ∑ t, h t • Ω t
    A v ∈ Submodule.span ℝ (Set.range fun t => A (Ω t)) ∧
    A v = ∑ i, ⟪rfCoordRow b Ω i,h⟫_ℝ • A (b i)
```

- Checked inside [C26.rfInSpan / eq](C26.lean#L18121) · `: A v = ∑ t, h t • A (Ω t)`
- Checked inside [C26.rfInSpan / read](C26.lean#L18127) · `(i) : b.repr v i = ⟪rfCoordRow b Ω i,h⟫_ℝ`
- Checked inside [C26.rfInSpan / eq](C26.lean#L18136) · `:= congrArg A (b.sum_repr v)`

## Proposition 33.32 · Cancel a leading basis image.

Let H be any right inverse of W. For each leading label j the sample span contains the image of the j-th leading basis vector plus a sum of trailing basis images. The coefficient on trailing image i is the inner product of Hⱼ with Zᵢ.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 204 · EPUB c33.xhtml · [C26.rfCancel](C26.lean#L18147)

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

- Checked inside [C26.rfCancel / head](C26.lean#L18158) · `: (∑ i, ⟪rfCoordRow b Ω (Sum.inl i),H j⟫_ℝ • A (b (Sum.inl i))) = A (b (Sum.inl j))`
- Checked inside [C26.rfCancel / flip](C26.lean#L18168) · `(i : Fin m) : ⟪rfCoordRow b Ω (Sum.inr i),H j⟫_ℝ = ⟪H j,(rfBlocks b Ω).2 i⟫_ℝ`

## Lemma 33.33 · Weighted orthogonal images.

If the trailing images are pairwise orthogonal and their squared lengths are the numbers sᵢ², then the squared length of their combination with weights cᵢ is the sum of sᵢ²cᵢ². Zero images are allowed.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 204 · EPUB c33.xhtml · [C26.rfOrthogonalSum](C26.lean#L18201)

```lean
theorem rfOrthogonalSum (y : Fin m → Y) (s c : Fin m → ℝ)
    (orth : ∀ i j, i ≠ j → ⟪y i,y j⟫_ℝ = 0)
    (size : ∀ i, ‖y i‖^2 = (s i)^2) :
    ‖∑ i, c i • y i‖^2 = ∑ i, (s i)^2 * (c i)^2
```


## Theorem 33.34 · The deterministic comparison in the actual sample space.

Assume the trailing basis images are pairwise orthogonal with squared lengths sᵢ², and H is any right inverse of W. Then Q is bounded above by T plus the leakage from Z through H.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 204 · EPUB c33.xhtml · [C26.rfComparison](C26.lean#L18224)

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

- Checked inside [C26.rfComparison / near](C26.lean#L18239) · `(x v : Y) (hv : v ∈ S) : rfDist (samples,x)^2 ≤ dist x v ^ 2`
- Checked inside [C26.rfComparison / head](C26.lean#L18243) · `(j) : rfDist (samples,A (b (Sum.inl j)))^2 ≤ ∑ i, (s i)^2 * ⟪H j,Z i⟫_ℝ^2`
- Checked inside [C26.rfComparison / mem](C26.lean#L18248) · `: x + v ∈ S`
- Checked inside [C26.rfComparison / tail](C26.lean#L18252) · `(i) : rfDist (samples,y i)^2 ≤ (s i)^2`
- Checked inside [C26.rfComparison / h](C26.lean#L18253) · `:= near (y i) 0 S.zero_mem`

## Lemma 33.35 · A measurable and bounded loss.

The range error Q is measurable in the sampled columns and integrable under any probability law on those columns. Its values lie between zero and the total squared length of the basis images.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 205 · EPUB c33.xhtml · [C26.rfLoss](C26.lean#L18282)

```lean
theorem rfLoss (A : X →ₗ[ℝ] Y)
    (b : OrthonormalBasis (Fin (n+1) ⊕ Fin m) ℝ X)
    {l : Nat} (μ : Measure (Fin l → X)) [IsProbabilityMeasure μ] :
    Measurable (rfRangeError A b (l := l)) ∧
    (∀ Ω : Fin l → X, 0 ≤ rfRangeError A b Ω ∧
      rfRangeError A b Ω ≤ ∑ i, ‖A (b i)‖^2) ∧
    Integrable (rfRangeError A b) μ
```

- Checked inside [C26.rfLoss / mg](C26.lean#L18290) · `: Measurable g`
- Checked inside [C26.rfLoss / md](C26.lean#L18293) · `:= (rfCostMeasurable (E := Y) (n := l)).1.measurable`
- Checked inside [C26.rfLoss / mq](C26.lean#L18294) · `: Measurable (rfRangeError A b (l`
- Checked inside [C26.rfLoss / bound](C26.lean#L18300) · `(Ω : Fin l → X) : 0 ≤ rfRangeError A b Ω ∧ rfRangeError A b Ω ≤ ∑ i, ‖A (b i)‖^2`
- Checked inside [C26.rfLoss / h](C26.lean#L18305) · `: rfDist (g Ω,A (b i)) ≤ dist (A (b i)) 0`

## Theorem 33.36 · The expected range error for Gaussian columns.

Let b be a fixed orthonormal basis with k = n+1 leading vectors and m trailing vectors. Suppose the trailing images under A are pairwise orthogonal and have squared lengths sᵢ². Set T to their sum. For k+p independent standard Gaussian columns with p greater than one, the expected squared Frobenius projection error is at most (1+k/(p−1))T.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 205 · EPUB c33.xhtml · [C26.rfGaussianRange](C26.lean#L18325)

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

- Checked inside [C26.rfGaussianRange / dim](C26.lean#L18345) · `: Module.finrank ℝ E = n+1+p`
- Checked inside [C26.rfGaussianRange / joint](C26.lean#L18346) · `: MeasurePreserving U μ (ν.prod ξ)`
- Checked inside [C26.rfGaussianRange / leading](C26.lean#L18348) · `: MeasurePreserving (fun Ω => (U Ω).1) μ ν`
- Checked inside [C26.rfGaussianRange / right](C26.lean#L18350) · `: ∀ᵐ Ω ∂μ, rfIsRight (U Ω).1 (rfInverse (U Ω).1)`
- Checked inside [C26.rfGaussianRange / mean](C26.lean#L18354) · `:= rfLeakLaw s n p dim`
- Checked inside [C26.rfGaussianRange / hd](C26.lean#L18355) · `: Integrable D (ν.prod ξ)`
- Checked inside [C26.rfGaussianRange / pull](C26.lean#L18356) · `: Integrable (D ∘ U) μ`
- Checked inside [C26.rfGaussianRange / bound](C26.lean#L18358) · `: ∀ᵐ Ω ∂μ, rfRangeError A b Ω ≤ T + (D ∘ U) Ω`
- Checked inside [C26.rfGaussianRange / hq](C26.lean#L18362) · `:= (rfLoss A b μ).2.2`
- Checked inside [C26.rfGaussianRange / hc](C26.lean#L18363) · `: Integrable (fun _ => T) μ`

## Lemma 33.37 · Reading a change of weight.

Suppose multiplying g(a,r,x) by a real function f gives C times g(b,s,x) almost everywhere for Lebesgue measure. All four parameters are positive. Then f is integrable under the first law with mean C.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 206 · EPUB c33.xhtml · [C26.rfGammaChange](C26.lean#L18391)

```lean
theorem rfGammaChange {a r b s : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hb : 0 < b) (hs : 0 < s) (f : ℝ → ℝ) (C : ℝ)
    (h : ∀ᵐ x ∂(volume : Measure ℝ),
      gammaPDFReal a r x * f x = C * gammaPDFReal b s x) :
    Integrable f (gammaMeasure a r) ∧
    (∫ x, f x ∂gammaMeasure a r) = C
```

- Checked inside [C26.rfGammaChange / pm](C26.lean#L18397) · `:= isProbabilityMeasure_gammaMeasure hb hs`
- Checked inside [C26.rfGammaChange / ma](C26.lean#L18398) · `: Measurable (gammaPDF a r)`
- Checked inside [C26.rfGammaChange / mb](C26.lean#L18400) · `: Measurable (gammaPDF b s)`
- Checked inside [C26.rfGammaChange / fa](C26.lean#L18402) · `: ∀ᵐ x ∂(volume : Measure ℝ), gammaPDF a r x < ∞`
- Checked inside [C26.rfGammaChange / fb](C26.lean#L18404) · `: ∀ᵐ x ∂(volume : Measure ℝ), gammaPDF b s x < ∞`
- Checked inside [C26.rfGammaChange / w](C26.lean#L18406) · `: (fun x => (gammaPDF a r x).toReal • f x) =ᵐ[volume] fun x => (gammaPDF b s x).toReal • C`

## Proposition 33.38 · An exponential tilt changes the rate.

For t below r the moment generating function at t is (r/(r−t))ᵃ. In particular the integral defining it is finite.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 206 · EPUB c33.xhtml · [C26.rfGammaTilt](C26.lean#L18432)

```lean
theorem rfGammaTilt {a r t : ℝ} (ha : 0 < a) (hr : 0 < r)
    (ht : t < r) :
    Integrable (fun x => Real.exp (t*x)) (gammaMeasure a r) ∧
    mgf id (gammaMeasure a r) t = (r/(r-t))^a
```

- Checked inside [C26.rfGammaTilt / hp](C26.lean#L18436) · `:= sub_pos.mpr ht`
- Checked inside [C26.rfGammaTilt / hn](C26.lean#L18443) · `:= (Real.rpow_pos_of_pos hp a).ne'`
- Checked inside [C26.rfGammaTilt / hg](C26.lean#L18444) · `:= (Real.Gamma_pos_of_pos ha).ne'`

## Lemma 33.39 · Uniqueness from a half-line.

Let X be a measurable real reading on a probability space and ν a probability law on the line. Suppose their exponential moments are finite and agree for every real t below 1/2. Then X has law ν.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 207 · EPUB c33.xhtml · [C26.rfMgfDetermines](C26.lean#L18464)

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

- Checked inside [C26.rfMgfDetermines / ax](C26.lean#L18474) · `: AnalyticOnNhd ℂ (complexMGF X μ) S`
- Checked inside [C26.rfMgfDetermines / ay](C26.lean#L18479) · `: AnalyticOnNhd ℂ (complexMGF id ν) S`
- Checked inside [C26.rfMgfDetermines / approach](C26.lean#L18484) · `: Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] ((0 : ℝ) : ℂ))`
- Checked inside [C26.rfMgfDetermines / same](C26.lean#L18490) · `: Set.EqOn (complexMGF X μ) (complexMGF id ν) S`
- Checked inside [C26.rfMgfDetermines / low](C26.lean#L18496) · `: ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), t < 1/2`

## Theorem 33.40 · The chi-squared density.

For n positive the sum of n independent standard Gaussian squares has the gamma law of shape n/2 and rate 1/2. This is the chi-squared law with n degrees of freedom.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 207 · EPUB c33.xhtml · [C26.rfChiSquared](C26.lean#L18513)

```lean
theorem rfChiSquared {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : Nat} (hn : 0 < n)
    (Z : Fin n → Ω → ℝ) (meas : ∀ i, Measurable (Z i))
    (ind : iIndepFun Z μ)
    (law : ∀ i, HasLaw (Z i) (gaussianReal 0 1) μ) :
    HasLaw (∑ i, (fun ω => (Z i ω)^2))
      (gammaMeasure ((n : ℝ)/2) (1/2)) μ
```

- Checked inside [C26.rfChiSquared / ha](C26.lean#L18521) · `: 0 < (n : ℝ)/2`
- Checked inside [C26.rfChiSquared / hr](C26.lean#L18522) · `: (0 : ℝ) < 1/2`
- Checked inside [C26.rfChiSquared / mx](C26.lean#L18524) · `: Measurable (∑ i, (fun ω => (Z i ω)^2))`
- Checked inside [C26.rfChiSquared / e](C26.lean#L18525) · `: (∑ i, (fun ω => (Z i ω)^2)) = fun ω => ∑ i, Z i ω ^ 2`
- Checked inside [C26.rfChiSquared / left](C26.lean#L18532) · `:= cfIndependentSquares Z meas ind law t ht`
- Checked inside [C26.rfChiSquared / right](C26.lean#L18533) · `:= rfGammaTilt ha hr ht`
- Checked inside [C26.rfChiSquared / h0](C26.lean#L18535) · `: 0 < 1-2*t`
- Checked inside [C26.rfChiSquared / h1](C26.lean#L18536) · `: (1/2)/(1/2-t) = (1-2*t)⁻¹`
- Checked inside [C26.rfChiSquared / hp](C26.lean#L18537) · `: 0 < 1/2-t`

## Proposition 33.41 · Lowering the shape by integration by parts.

If the shape a exceeds one, the reciprocal is integrable with mean r/(a−1).

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 208 · EPUB c33.xhtml · [C26.rfGammaReciprocal](C26.lean#L18560)

```lean
theorem rfGammaReciprocal {a r : ℝ} (ha : 1 < a) (hr : 0 < r) :
    Integrable (fun x : ℝ => x⁻¹) (gammaMeasure a r) ∧
    (∫ x, x⁻¹ ∂gammaMeasure a r) = r/(a-1)
```

- Checked inside [C26.rfGammaReciprocal / hb](C26.lean#L18563) · `: 0 < a-1`
- Checked inside [C26.rfGammaReciprocal / recu](C26.lean#L18564) · `: Real.Gamma a = (a-1) * Real.Gamma (a-1)`
- Checked inside [C26.rfGammaReciprocal / hg](C26.lean#L18572) · `:= (Real.Gamma_pos_of_pos hb).ne'`

## Lemma 33.42 · The obstruction is local.

For any positive shape and rate, integrability of the reciprocal forces a strictly greater than one.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 208 · EPUB c33.xhtml · [C26.rfGammaNecessary](C26.lean#L18583)

```lean
theorem rfGammaNecessary {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (h : Integrable (fun x : ℝ => x⁻¹) (gammaMeasure a r)) :
    1 < a
```

- Checked inside [C26.rfGammaNecessary / hc](C26.lean#L18587) · `: 0 < c`
- Checked inside [C26.rfGammaNecessary / mf](C26.lean#L18588) · `: Measurable (gammaPDF a r)`
- Checked inside [C26.rfGammaNecessary / hf](C26.lean#L18590) · `: ∀ᵐ x ∂(volume : Measure ℝ), gammaPDF a r x < ∞`
- Checked inside [C26.rfGammaNecessary / localBound](C26.lean#L18594) · `: IntegrableOn (fun x : ℝ => c*x^(a-1-1)) (Set.Ioo 0 1)`
- Checked inside [C26.rfGammaNecessary / hx0](C26.lean#L18598) · `: 0 < x`
- Checked inside [C26.rfGammaNecessary / e](C26.lean#L18599) · `: Real.exp (-r) ≤ Real.exp (-(r*x))`
- Checked inside [C26.rfGammaNecessary / test](C26.lean#L18610) · `: IntegrableOn (fun x : ℝ => x^(a-1-1)) (Set.Ioo 0 1)`

## Exercise 33.43 · Two proofs, one threshold. ★★

Recover Theorem 33.8 without auxiliary integration in the tilt. Explain why n must be positive.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 208 · EPUB c33.xhtml · [C26.rfDensityMoment](C26.lean#L18627)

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

- Checked inside [C26.rfDensityMoment / dist](C26.lean#L18636) · `: HasLaw X (gammaMeasure ((n : ℝ)/2) (1/2)) μ`
- Checked inside [C26.rfDensityMoment / hr](C26.lean#L18638) · `: (0 : ℝ) < 1/2`
- Checked inside [C26.rfDensityMoment / ha](C26.lean#L18639) · `: 0 < (n : ℝ)/2`
- Checked inside [C26.rfDensityMoment / cast](C26.lean#L18640) · `: 2 < n ↔ 1 < (n : ℝ)/2`
- Checked inside [C26.rfDensityMoment / m](C26.lean#L18643) · `: Measurable (fun x : ℝ => x⁻¹)`
- Checked inside [C26.rfDensityMoment / v](C26.lean#L18651) · `:= rfGammaReciprocal (cast.mp h) hr`

## Proposition 33.44 · Two formulas for the same columns.

Let z consist of k linearly independent rows. Its Gram matrix G has entries ⟪zᵢ,zⱼ⟫. The j-th column of the minimum right inverse is the linear combination of the rows with coefficients from column j of G⁻¹. Its squared length is the j-th diagonal entry of G⁻¹.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 209 · EPUB c33.xhtml · [C26.rfNormalColumns](C26.lean#L18679)

```lean
theorem rfNormalColumns (z : Fin (n+1) → E)
    (hz : LinearIndependent ℝ z) :
    let G := Matrix.gram ℝ z
    G.det ≠ 0 ∧
    ∀ j, rfInverse z j = ∑ i, G⁻¹ i j • z i ∧
      ‖rfInverse z j‖^2 = G⁻¹ j j
```

- Checked inside [C26.rfNormalColumns / det](C26.lean#L18687) · `: G.det ≠ 0`
- Checked inside [C26.rfNormalColumns / inv](C26.lean#L18689) · `: G * G⁻¹ = 1`
- Checked inside [C26.rfNormalColumns / right](C26.lean#L18691) · `: rfIsRight z V`
- Checked inside [C26.rfNormalColumns / read](C26.lean#L18702) · `(u) (hu : rfIsRight z u) (j) : ⟪V j,u j⟫_ℝ = G⁻¹ j j`
- Checked inside [C26.rfNormalColumns / best](C26.lean#L18712) · `:= rfBest z hz`
- Checked inside [C26.rfNormalColumns / lower](C26.lean#L18713) · `: rfFrob V ≤ rfFrob (rfInverse z)`
- Checked inside [C26.rfNormalColumns / orth](C26.lean#L18716) · `: ⟪V j,rfInverse z j - V j⟫_ℝ = 0`
- Checked inside [C26.rfNormalColumns / eq](C26.lean#L18718) · `:= norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ orth`
- Checked inside [C26.rfNormalColumns / eq](C26.lean#L18722) · `:= ((best.2 V right).2.2).mp (le_antisymm lower (best.2 V right).2.1)`

## Corollary 33.45 · The displayed matrix formula.

With the rows written as the real matrix W, the residual construction equals Wᵀ(WWᵀ)⁻¹ entry by entry.

Checked inline · 33. What the extra Gaussian columns buy · PDF code p. 209 · EPUB c33.xhtml · [C26.rfNormalEntries](C26.lean#L18735)

```lean
theorem rfNormalEntries {d : ℕ}
    (z : Fin (n+1) → EuclideanSpace ℝ (Fin d))
    (hz : LinearIndependent ℝ z) :
    let W := Matrix.of fun i t => z i t
    ∀ j t, rfInverse z j t = (Wᵀ * (W * Wᵀ)⁻¹) t j
```

- Checked inside [C26.rfNormalEntries / gram](C26.lean#L18741) · `: W * Wᵀ = Matrix.gram ℝ z`

## Proposition 34.1 · What was saved.

For tail energy T at least a² and extra width p at least two, the numerator saved by bounding only the leakage with its Frobenius norm is (p−1)(T−a²). This is a valid improvement even when the leakage estimate itself is loose.

Checked inline · 34. Spectral error and the shape of a tail · PDF code p. 210 · EPUB c34.xhtml · [C26.rfSaved](C26.lean#L18782)

```lean
theorem rfSaved (p k t a : Nat) (h : a*a ≤ t) :
    (p-1)*t+k*t = (p-1)*(a*a)+k*t+(p-1)*(t-a*a)
```

- Checked inside [C26.rfSaved / e](C26.lean#L18784) · `:= congrArg (fun z => (p-1)*z) (Nat.add_sub_of_le h)`

## Lemma 34.2 · Distance from the limiting ratio.

In the sign example the difference between m+1 and the squared residual is m(m+1) divided by L²+m.

Checked inline · 34. Spectral error and the shape of a tail · PDF code p. 210 · EPUB c34.xhtml · [C26.rfTiltLimit](C26.lean#L18828)

```lean
theorem rfTiltLimit (l m : Nat) :
    rfTiltDen l m * (m+1) = rfTiltNum l m + m*(m+1)
```


## Exercise 34.3 · Which diagnostic fails? ★★

Set L = 100 and m = 99. Show that the spectral norm of the residual exceeds nine while the absolute inner product between the sampled unit vector and the leading direction exceeds 99 hundredths.

Checked inline · 34. Spectral error and the shape of a tail · PDF code p. 211 · EPUB c34.xhtml · [C26.rfTwoDiagnostics](C26.lean#L18841)

```lean
theorem rfTwoDiagnostics :
    rfTiltNum 100 99 > 81*rfTiltDen 100 99 ∧
    100^2*10000 > 9801*rfTiltDen 100 99
```


## Exercise 34.4 · A flat tail with more samples. ★★★

Let the tail have m equal singular values a. If the sampled space contains all leading directions and exactly b independent directions in that tail, with b less than m, compute both residual norms. Explain the discrepancy with the large stable rank bound.

Checked inline · 34. Spectral error and the shape of a tail · PDF code p. 211 · EPUB c34.xhtml · [C26.rfTailSplit](C26.lean#L18855)

```lean
theorem rfTailSplit (m b a : Nat) (h : b ≤ m) :
    rfFlat b a + rfFlat (m-b) a = rfFlat m a
```


## Lemma 34.5 · Measurable columns and the worst error.

Let M be a random linear operator between finite-dimensional real inner product spaces. Suppose the image of each vector of a fixed orthonormal basis is measurable and that every realization has operator norm at most a fixed constant. Then M itself is measurable and its squared operator norm is integrable for every probability law on the draws.

Checked inline · 34. Spectral error and the shape of a tail · PDF code p. 211 · EPUB c34.xhtml · [C26.rfColumnsToNorm](C26.lean#L18886)

```lean
theorem rfColumnsToNorm {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι]
    (M : Ω → X →L[ℝ] Y) (b : OrthonormalBasis ι ℝ X)
    (col : ∀ i, Measurable (fun ω => M ω (b i)))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {C : ℝ} (bound : ∀ ω, ‖M ω‖ ≤ C) :
    Measurable M ∧ Integrable (fun ω => ‖M ω‖^2) μ
```

- Checked inside [C26.rfColumnsToNorm / measurable](C26.lean#L18894) · `: Measurable M`
- Checked inside [C26.rfColumnsToNorm / eq](C26.lean#L18895) · `: M = fun ω => ∑ i, L i (M ω (b i))`
- Checked inside [C26.rfColumnsToNorm / e](C26.lean#L18899) · `:= congrArg (M ω) (b.sum_repr x)`

## Theorem 34.6 · Pay for the head and the tail differently.

Let M be a linear operator on a domain with a fixed orthonormal basis split into two blocks. Suppose the sum of the squared lengths of its leading columns is at most L. Suppose every combination of its trailing columns has squared length at most R times the sum of the squared coefficients, with R nonnegative. Then the squared operator norm is at most L+R.

Checked inline · 34. Spectral error and the shape of a tail · PDF code p. 212 · EPUB c34.xhtml · [C26.rfSplitOperator](C26.lean#L18931)

```lean
theorem rfSplitOperator (M : X →L[ℝ] Y)
    (b : OrthonormalBasis (Fin (n+1) ⊕ Fin m) ℝ X)
    {L R : ℝ} (pos : 0 ≤ R)
    (head : (∑ j, ‖M (b (Sum.inl j))‖^2) ≤ L)
    (tail : ∀ c : Fin m → ℝ,
      ‖∑ i, c i • M (b (Sum.inr i))‖^2 ≤ R * ∑ i, (c i)^2) :
    ‖M‖^2 ≤ L + R
```

- Checked inside [C26.rfSplitOperator / lp](C26.lean#L18938) · `: 0 ≤ L`
- Checked inside [C26.rfSplitOperator / p](C26.lean#L18939) · `:= add_nonneg lp pos`
- Checked inside [C26.rfSplitOperator / pu](C26.lean#L18948) · `: 0 ≤ u`
- Checked inside [C26.rfSplitOperator / pv](C26.lean#L18949) · `: 0 ≤ v`
- Checked inside [C26.rfSplitOperator / uv](C26.lean#L18950) · `: u+v = ‖x‖^2`
- Checked inside [C26.rfSplitOperator / d](C26.lean#L18951) · `:= b.sum_sq_inner_right x`
- Checked inside [C26.rfSplitOperator / eq](C26.lean#L18957) · `: M x = w + z`
- Checked inside [C26.rfSplitOperator / e](C26.lean#L18958) · `:= congrArg M (b.sum_repr x)`
- Checked inside [C26.rfSplitOperator / hw](C26.lean#L18962) · `: ‖w‖^2 ≤ L*u`
- Checked inside [C26.rfSplitOperator / tri](C26.lean#L18963) · `: ‖w‖ ≤ ∑ j, ‖H j‖*|a j|`
- Checked inside [C26.rfSplitOperator / d](C26.lean#L18967) · `:= Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖H j‖) (fun j => |a j|)`
- Checked inside [C26.rfSplitOperator / hz](C26.lean#L18971) · `: ‖z‖^2 ≤ R*v`
- Checked inside [C26.rfSplitOperator / e](C26.lean#L18972) · `: ‖M x‖ ≤ Real.sqrt L * Real.sqrt u + Real.sqrt R * Real.sqrt v`
- Checked inside [C26.rfSplitOperator / ident](C26.lean#L18981) · `(a b c d : ℝ) : (a^2+b^2)*(c^2+d^2) - (a*c+b*d)^2 = (a*d-b*c)^2`
- Checked inside [C26.rfSplitOperator / gap](C26.lean#L18983) · `:= ident (Real.sqrt L) (Real.sqrt R) (Real.sqrt u) (Real.sqrt v)`

## Lemma 34.7 · Charge only the excess.

On a probability space let the integrable readings F and D satisfy D ≥ 0 and F ≤ R+D almost surely for a constant R. The mean of the positive part of F−R is at most the mean of D. The mean of F is at most R plus the mean of D. For any t positive the probability of F ≥ R+t is at most the mean of D divided by t, provided the event is measurable.

Checked inline · 34. Spectral error and the shape of a tail · PDF code p. 212 · EPUB c34.xhtml · [C26.rfShiftedTail](C26.lean#L19002)

```lean
theorem rfShiftedTail {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F D : Ω → ℝ} (fi : Integrable F μ) (di : Integrable D μ)
    (dn : ∀ᵐ ω ∂μ, 0 ≤ D ω)
    {R : ℝ} (cmp : ∀ᵐ ω ∂μ, F ω ≤ R + D ω) :
    (∫ ω, max (F ω-R) 0 ∂μ) ≤ (∫ ω, D ω ∂μ) ∧
    (∫ ω, F ω ∂μ) ≤ R + (∫ ω, D ω ∂μ) ∧
    ∀ t : ℝ, 0 < t →
      μ.real {ω | R+t ≤ F ω} ≤ (∫ ω, D ω ∂μ)/t
```

- Checked inside [C26.rfShiftedTail / ci](C26.lean#L19012) · `: Integrable (fun _ : Ω => R) μ`
- Checked inside [C26.rfShiftedTail / gi](C26.lean#L19013) · `: Integrable G μ`
- Checked inside [C26.rfShiftedTail / gd](C26.lean#L19014) · `: ∀ᵐ ω ∂μ, G ω ≤ D ω`
- Checked inside [C26.rfShiftedTail / eg](C26.lean#L19017) · `:= integral_mono_ae gi di gd`
- Checked inside [C26.rfShiftedTail / e](C26.lean#L19019) · `:= integral_mono_ae fi (ci.add di) cmp`
- Checked inside [C26.rfShiftedTail / inc](C26.lean#L19024) · `: {ω | R+t ≤ F ω} ⊆ {ω | t ≤ G ω}`
- Checked inside [C26.rfShiftedTail / mark](C26.lean#L19027) · `:= mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun ω => show 0 ≤ G ω from le_max_right _ _) gi t`

## Theorem 34.8 · A pointwise spectral comparison.

Suppose the trailing images of the basis under A are pairwise orthogonal with squared lengths sᵢ² ≤ R, where R is nonnegative. If H is a right inverse of W for this sample, the squared operator norm of M is at most R+D, using that very H.

Checked inline · 34. Spectral error and the shape of a tail · PDF code p. 213 · EPUB c34.xhtml · [C26.rfPointwiseWorst](C26.lean#L19062)

```lean
theorem rfPointwiseWorst
    (A : X →ₗ[ℝ] Y)
    (b : OrthonormalBasis (Fin (n+1) ⊕ Fin m) ℝ X)
    (s : Fin m → ℝ)
    (orth : ∀ i j, i ≠ j →
      ⟪A (b (Sum.inr i)),A (b (Sum.inr j))⟫_ℝ = 0)
    (size : ∀ i, ‖A (b (Sum.inr i))‖^2 = (s i)^2)
    {R : ℝ} (pos : 0 ≤ R) (cap : ∀ i, (s i)^2 ≤ R)
    (Ω : Fin l → X)
    (H : Fin (n+1) → EuclideanSpace ℝ (Fin l))
    (right : rfIsRight (rfBlocks b Ω).1 H) :
    ‖rfMiss A Ω‖^2 ≤ R + rfLeak s H (rfBlocks b Ω).2
```

- Checked inside [C26.rfPointwiseWorst / one](C26.lean#L19080) · `(j) : ‖rfMiss A Ω (b (Sum.inl j))‖^2 ≤ ∑ i, (s i)^2 * ⟪H j,Z i⟫_ℝ^2`
- Checked inside [C26.rfPointwiseWorst / mem](C26.lean#L19085) · `: x + v ∈ S`
- Checked inside [C26.rfPointwiseWorst / h](C26.lean#L19089) · `:= Metric.infDist_le_dist_of_mem (x := x) (show x + v ∈ (S : Set Y) from mem)`
- Checked inside [C26.rfPointwiseWorst / eq](C26.lean#L19101) · `: (∑ i, c i • P (y i)) = P (∑ i, c i • y i)`

## Theorem 34.9 · Spectral error from Gaussian columns.

Keep the trailing-image hypotheses of Theorem 34.8. For k = n+1 and p greater than one take k+p independent standard Gaussian input columns. Put T = Σsᵢ² and B = Tk/(p−1). Then M is measurable, its squared norm is integrable, the mean excess above R is at most B and the mean squared norm is at most R+B. For every t positive the probability of squared norm at least R+t is at most B/t.

Checked inline · 34. Spectral error and the shape of a tail · PDF code p. 214 · EPUB c34.xhtml · [C26.rfGaussianSpectral](C26.lean#L19123)

```lean
theorem rfGaussianSpectral
    (A : X →ₗ[ℝ] Y)
    (b : OrthonormalBasis (Fin (n+1) ⊕ Fin m) ℝ X)
    (s : Fin m → ℝ)
    (orth : ∀ i j, i ≠ j →
      ⟪A (b (Sum.inr i)),A (b (Sum.inr j))⟫_ℝ = 0)
    (size : ∀ i, ‖A (b (Sum.inr i))‖^2 = (s i)^2)
    {R : ℝ} (pos : 0 ≤ R) (cap : ∀ i, (s i)^2 ≤ R)
    (p : Nat) (hp : 1 < p) :
    let μ := Measure.pi fun _ : Fin (n+1+p) => stdGaussian X
    let B := (∑ i, (s i)^2) * (((n : ℝ)+1)/(p-1 : ℝ))
    let F := fun Ω : Fin (n+1+p) → X => ‖rfMiss A Ω‖^2
    Measurable (rfMiss A (l := n+1+p)) ∧ Integrable F μ ∧
    (∫ Ω, max (F Ω-R) 0 ∂μ) ≤ B ∧
    (∫ Ω, F Ω ∂μ) ≤ R + B ∧
    ∀ t : ℝ, 0 < t → μ.real {Ω | R+t ≤ F Ω} ≤ B/t
```

- Checked inside [C26.rfGaussianSpectral / mg](C26.lean#L19140) · `: Measurable (fun Ω : Fin (n+1+p) → X => fun t => A (Ω t))`
- Checked inside [C26.rfGaussianSpectral / col](C26.lean#L19145) · `(i : Fin (n+1) ⊕ Fin m) : Measurable (fun Ω : Fin (n+1+p) → X => rfMiss A Ω (b i))`
- Checked inside [C26.rfGaussianSpectral / pair](C26.lean#L19149) · `: Measurable (fun Ω : Fin (n+1+p) → X => ((fun t => A (Ω t)),A (b i)))`
- Checked inside [C26.rfGaussianSpectral / readout](C26.lean#L19151) · `:= (rfPerpMeasurable (E := Y) (n := n+1+p)).2.1`
- Checked inside [C26.rfGaussianSpectral / combined](C26.lean#L19152) · `:= readout.comp pair`
- Checked inside [C26.rfGaussianSpectral / bd](C26.lean#L19154) · `(Ω : Fin (n+1+p) → X) : ‖rfMiss A Ω‖ ≤ ‖A.toContinuousLinearMap‖`
- Checked inside [C26.rfGaussianSpectral / dim](C26.lean#L19171) · `: Module.finrank ℝ E = n+1+p`
- Checked inside [C26.rfGaussianSpectral / joint](C26.lean#L19172) · `: MeasurePreserving U μ (ν.prod ξ)`
- Checked inside [C26.rfGaussianSpectral / leading](C26.lean#L19174) · `: MeasurePreserving (fun Ω => (U Ω).1) μ ν`
- Checked inside [C26.rfGaussianSpectral / right](C26.lean#L19176) · `: ∀ᵐ Ω ∂μ, rfIsRight (U Ω).1 (rfInverse (U Ω).1)`
- Checked inside [C26.rfGaussianSpectral / law](C26.lean#L19180) · `:= rfLeakLaw s n p dim`
- Checked inside [C26.rfGaussianSpectral / hd](C26.lean#L19181) · `: Integrable D (ν.prod ξ)`
- Checked inside [C26.rfGaussianSpectral / pull](C26.lean#L19182) · `: Integrable (D ∘ U) μ`
- Checked inside [C26.rfGaussianSpectral / dn](C26.lean#L19183) · `: ∀ᵐ Ω ∂μ, 0 ≤ (D ∘ U) Ω`
- Checked inside [C26.rfGaussianSpectral / cmp](C26.lean#L19190) · `: ∀ᵐ Ω ∂μ, F Ω ≤ R + (D ∘ U) Ω`
- Checked inside [C26.rfGaussianSpectral / mean](C26.lean#L19193) · `: (∫ Ω, (D ∘ U) Ω ∂μ) = B`
- Checked inside [C26.rfGaussianSpectral / res](C26.lean#L19196) · `:= rfShiftedTail (μ := μ) (F := F) (D := D ∘ U) (R := R) fi pull dn cmp`

## Example 34.10 · A target missed by the unshifted test.

Take six leading columns and tail energy five times the positive squared tail scale R. Ask for a probability at most one tenth that the residual norm is at least twice the square root of R. The excess test certifies this for every p ≥ 101. The direct Markov test using the displayed upper bound on the mean squared norm cannot certify it for any p.

Checked inline · 34. Spectral error and the shape of a tail · PDF code p. 214 · EPUB c34.xhtml · [C26.rfExampleThreshold](C26.lean#L19214)

```lean
theorem rfExampleThreshold {R : ℝ} (h : 0 < R)
    (p : ℕ) (hp : 1 < p) :
    let B := (5*R)*(6/((p : ℝ)-1))
    (2*Real.sqrt R)^2 = R+3*R ∧
    (B/(3*R) ≤ 1/10 ↔ 101 ≤ p) ∧
    1/4 < (R+B)/(4*R)
```

- Checked inside [C26.rfExampleThreshold / pos](C26.lean#L19221) · `: 0 < (p : ℝ)-1`
- Checked inside [C26.rfExampleThreshold / cut](C26.lean#L19222) · `: B/(3*R) = 10/((p : ℝ)-1)`
- Checked inside [C26.rfExampleThreshold / eq](C26.lean#L19230) · `: (10:ℝ) ≤ 1/10*((p : ℝ)-1) ↔ 101 ≤ (p : ℝ)`
- Checked inside [C26.rfExampleThreshold / hb](C26.lean#L19234) · `: 0 < B`

## Exercise 34.11 · Can a smaller factor follow from the mean alone? ★★★

Take 0 ≤ B ≤ t with t positive. On a two-point space construct nonnegative excess D of mean B and loss F = R+D with R nonnegative. Make the probability of F ≥ R+t exactly B/t. What changes if the event uses a strict inequality?

Checked inline · 34. Spectral error and the shape of a tail · PDF code p. 215 · EPUB c34.xhtml · [C26.rfTwoPointExcess](C26.lean#L19247)

```lean
theorem rfTwoPointExcess {R B t : ℝ} (h : 0 ≤ R) (b : 0 ≤ B)
    (cap : B ≤ t) (p : 0 < t) :
    ∃ q : ℝ, 0 ≤ q ∧ 0 ≤ 1-q ∧ q+(1-q) = 1 ∧
      0 ≤ R+t ∧ q*t + (1-q)*0 = B ∧
      (if R+t ≤ R+t then q else 0) +
        (if R+t ≤ R then 1-q else 0) = B/t ∧
      (if R+t < R+t then q else 0) +
        (if R+t < R then 1-q else 0) = 0
```

- Checked inside [C26.rfTwoPointExcess / lt](C26.lean#L19255) · `: R < R+t`

## Lemma 34.12 · Reading the plane.

In these coordinates inner products are ordinary dot products. The sampled direction Le+ru and its quarter turn −re+Lu are orthogonal and both have squared length L²+r².

Checked inline · 34. Spectral error and the shape of a tail · PDF code p. 215 · EPUB c34.xhtml · [C26.rfPlaneDot](C26.lean#L19287)

```lean
theorem rfPlaneDot (L r : ℝ) :
    (∀ a b c d : ℝ, ⟪a • e + b • u,c • e + d • u⟫_ℝ = a*c+b*d) ∧
    ⟪L • e + r • u,(-r) • e + L • u⟫_ℝ = 0 ∧
    ‖L • e + r • u‖^2 = L^2+r^2 ∧ ‖(-r) • e + L • u‖^2 = L^2+r^2
```

- Checked inside [C26.rfPlaneDot / dot](C26.lean#L19291) · `(a b c d : ℝ) : ⟪a • e + b • u,c • e + d • u⟫_ℝ = a*c+b*d`
- Checked inside [C26.rfPlaneDot / rev](C26.lean#L19293) · `: ⟪u,e⟫_ℝ = 0`

## Proposition 34.13 · Projecting on the complementary line.

Put d = L²+r² and suppose L is positive. For plane input ae+bu the diagonal map gives Lae+bu. Its orthogonal projection off the sampled direction equals the rank-one map with output vector −re+Lu and row vector (−Lr/d)e+(L/d)u applied to the original input.

Checked inline · 34. Spectral error and the shape of a tail · PDF code p. 215 · EPUB c34.xhtml · [C26.rfPlaneProject](C26.lean#L19314)

```lean
theorem rfPlaneProject (L r a b : ℝ) (pos : 0 < L) :
    let d := L^2+r^2
    let v := L • e + r • u
    let w := (-r) • e + L • u
    let z := (-L*r/d) • e + (L/d) • u
    (Submodule.span ℝ ({v} : Set X)).orthogonal.starProjection
        ((L*a) • e + b • u) = rankOne ℝ w z (a • e + b • u)
```

- Checked inside [C26.rfPlaneProject / hd](C26.lean#L19323) · `: 0 < L^2+r^2`

## Theorem 34.14 · The nonzero gain.

For L positive the squared norm of this rank-one operator is L²(1+r²)/(L²+r²). The perpendicular direction becomes a unit vector on division by √(L²+r²). If L > 1 and r is positive, the squared norm strictly exceeds one.

Checked inline · 34. Spectral error and the shape of a tail · PDF code p. 216 · EPUB c34.xhtml · [C26.rfPlaneGain](C26.lean#L19342)

```lean
theorem rfPlaneGain (L r : ℝ) (pos : 0 < L) :
    let d := L^2+r^2
    let w := (-r) • e + L • u
    let z := (-L*r/d) • e + (L/d) • u
    ‖rankOne ℝ w z‖^2 = L^2*(1+r^2)/d ∧
    ‖(Real.sqrt d)⁻¹ • w‖ = 1 ∧
    (1 < L → 0 < r → 1 < ‖rankOne ℝ w z‖^2)
```

- Checked inside [C26.rfPlaneGain / hd](C26.lean#L19350) · `: 0 < d`
- Checked inside [C26.rfPlaneGain / hw](C26.lean#L19352) · `: ‖w‖^2 = d`
- Checked inside [C26.rfPlaneGain / nz](C26.lean#L19353) · `: ‖z‖^2 = L^2*(1+r^2)/d^2`
- Checked inside [C26.rfPlaneGain / gain](C26.lean#L19358) · `: ‖rankOne ℝ w z‖^2 = L^2*(1+r^2)/d`
- Checked inside [C26.rfPlaneGain / h](C26.lean#L19363) · `: ‖w‖ = Real.sqrt d`

## Lemma 34.15 · Why only one singular value survives.

Let w and z be nonzero. The map sending x to its inner product with z times w has range exactly the line through w. Its Gram operator sends z to the product of the two squared lengths times z and kills every vector orthogonal to z. This identifies the single nonzero squared singular value.

Checked inline · 34. Spectral error and the shape of a tail · PDF code p. 216 · EPUB c34.xhtml · [C26.rfRowSingular](C26.lean#L19380)

```lean
theorem rfRowSingular [CompleteSpace X] (w z : X) (hw : w ≠ 0) (hz : z ≠ 0) :
    let M := rankOne ℝ w z
    LinearMap.range M.toLinearMap = Submodule.span ℝ ({w} : Set X) ∧
    0 < ‖w‖^2 * ‖z‖^2 ∧ adjoint M (M z) = (‖w‖^2 * ‖z‖^2) • z ∧
    ∀ x, ⟪z,x⟫_ℝ = 0 → adjoint M (M x) = 0
```

- Checked inside [C26.rfRowSingular / n](C26.lean#L19385) · `:= norm_pos_iff.mpr hz`
- Checked inside [C26.rfRowSingular / m](C26.lean#L19386) · `:= norm_pos_iff.mpr hw`
- Checked inside [C26.rfRowSingular / eq](C26.lean#L19394) · `: y = w`

## Lemma 34.16 · A change of signs in the coordinates.

On a finite real coordinate space let D multiply coordinate i by sᵢ with sᵢ² = 1. Then D is its own inverse and preserves both inner products and norms. It commutes with every diagonal map A.

Checked inline · 34. Spectral error and the shape of a tail · PDF code p. 217 · EPUB c34.xhtml · [C26.rfSignAxes](C26.lean#L19436)

```lean
theorem rfSignAxes (s : I → ℝ) (hs : ∀ i, s i ^ 2 = 1) :
    let D := rfScaleAxes s
    (∀ x, D (D x) = x) ∧ (∀ x y, ⟪D x,D y⟫_ℝ = ⟪x,y⟫_ℝ) ∧
    (∀ x, ‖D x‖ = ‖x‖) ∧ (∀ a x, rfScaleAxes a (D x) = D (rfScaleAxes a x))
```

- Checked inside [C26.rfSignAxes / inv](C26.lean#L19441) · `(x) : D (D x) = x`
- Checked inside [C26.rfSignAxes / dot](C26.lean#L19445) · `(x y) : ⟪D x,D y⟫_ℝ = ⟪x,y⟫_ℝ`

## Proposition 34.17 · Projection after a change of signs.

For a diagonal A write Eᵥ for A followed by projection onto the orthogonal complement of the line spanned by v. Then E at Dv applied to Dx equals D applied to Eᵥx. No assumption that v is nonzero is required.

Checked inline · 34. Spectral error and the shape of a tail · PDF code p. 217 · EPUB c34.xhtml · [C26.rfMoveLine](C26.lean#L19471)

```lean
theorem rfMoveLine (s : I → ℝ) (hs : ∀ i, s i ^ 2 = 1)
    (a : I → ℝ) (v x : EuclideanSpace ℝ I) :
    let D := rfScaleAxes s
    rfLineMiss a (D v) (D x) = D (rfLineMiss a v x)
```


## Theorem 34.18 · Spectral error is unchanged.

With this notation the residual operators for Dv and v have equal operator norm. In particular take v to be the image of the all-ones vector under A. The sampled image of the signs is Dv, so every realized sign column has the same spectral loss.

Checked inline · 34. Spectral error and the shape of a tail · PDF code p. 217 · EPUB c34.xhtml · [C26.rfSignSpectral](C26.lean#L19488)

```lean
theorem rfSignSpectral (s : I → ℝ) (hs : ∀ i, s i ^ 2 = 1)
    (a : I → ℝ) (v : EuclideanSpace ℝ I) :
    ‖rfLineMiss a (rfScaleAxes s v)‖ = ‖rfLineMiss a v‖ ∧
    rfScaleAxes a (toLp 2 s) = rfScaleAxes s (rfScaleAxes a (toLp 2 fun _ => 1))
```

- Checked inside [C26.rfSignSpectral / le](C26.lean#L19494) · `(w) : ‖rfLineMiss a (D w)‖ ≤ ‖rfLineMiss a w‖`
- Checked inside [C26.rfSignSpectral / e](C26.lean#L19497) · `: rfLineMiss a (D w) x = D (rfLineMiss a w (D x))`
- Checked inside [C26.rfSignSpectral / h](C26.lean#L19498) · `:= rfMoveLine s hs a w (D x)`
- Checked inside [C26.rfSignSpectral / h](C26.lean#L19505) · `:= le (D v)`

## Exercise 34.19 · Frobenius error. ★★

Show that the sum of squared residual lengths over all standard basis vectors is unchanged when v becomes Dv.

Checked inline · 34. Spectral error and the shape of a tail · PDF code p. 217 · EPUB c34.xhtml · [C26.rfSignFrobenius](C26.lean#L19521)

```lean
theorem rfSignFrobenius [DecidableEq I] (s : I → ℝ) (hs : ∀ i, s i ^ 2 = 1)
    (a : I → ℝ) (v : EuclideanSpace ℝ I) :
    (∑ i, ‖rfLineMiss a (rfScaleAxes s v) (EuclideanSpace.single i 1)‖^2) =
    ∑ i, ‖rfLineMiss a v (EuclideanSpace.single i 1)‖^2
```

- Checked inside [C26.rfSignFrobenius / e](C26.lean#L19528) · `: rfScaleAxes s b = s i • b`
- Checked inside [C26.rfSignFrobenius / h](C26.lean#L19534) · `:= congrArg (fun w => ‖w‖^2) (rfMoveLine s hs a v b)`

## Lemma 34.20 · A unit vector along the tail.

Let m be positive. In dimension m+1 let e be the first standard basis vector. Let t have zero leading entry and m ones after it. Then t has length √m. Dividing it by √m gives a unit vector u orthogonal to e. Multiplying the all-ones input by the diagonal with entries L,1,…,1 gives Le+√m u.

Checked inline · 34. Spectral error and the shape of a tail · PDF code p. 218 · EPUB c34.xhtml · [C26.rfTailCoordinates](C26.lean#L19565)

```lean
theorem rfTailCoordinates (hm : 0 < m) (L : ℝ) :
    let e := rfLeadingAxis m
    let u := rfTailAxis m
    let r := Real.sqrt m
    ‖e‖ = 1 ∧ ‖u‖ = 1 ∧ ⟪e,u⟫_ℝ = 0 ∧ r^2 = (m:ℝ) ∧
    rfScaleAxes (rfTiltScale m L) (toLp 2 fun _ => 1) = L • e + r • u
```

- Checked inside [C26.rfTailCoordinates / hr](C26.lean#L19573) · `: 0 < r`
- Checked inside [C26.rfTailCoordinates / length](C26.lean#L19574) · `: ‖t‖^2 = (m:ℝ)`
- Checked inside [C26.rfTailCoordinates / lt](C26.lean#L19577) · `: ‖t‖ = r`
- Checked inside [C26.rfTailCoordinates / et](C26.lean#L19585) · `: r • u = t`

## Theorem 34.21 · The exceptional plane and its complement.

Keep m positive and take L positive. Put r = √m and d = L²+r². For the all-ones sample the residual restricted to the plane of e and u is the rank-one map in Proposition 34.13. Its squared gain is L²(1+m)/(L²+m). Every vector perpendicular to both e and u is fixed by the residual.

Checked inline · 34. Spectral error and the shape of a tail · PDF code p. 218 · EPUB c34.xhtml · [C26.rfActualPlane](C26.lean#L19598)

```lean
theorem rfActualPlane (hm : 0 < m) (L : ℝ) (hL : 0 < L) :
    let e := rfLeadingAxis m
    let u := rfTailAxis m
    let r := Real.sqrt m
    let d := L^2+r^2
    let w := (-r) • e + L • u
    let z := (-L*r/d) • e + (L/d) • u
    let a := rfTiltScale m L
    let M := rfLineMiss a (rfScaleAxes a (toLp 2 fun _ => 1))
    (∀ x y : ℝ, M (x • e + y • u) = InnerProductSpace.rankOne ℝ w z (x • e + y • u)) ∧
    ‖InnerProductSpace.rankOne ℝ w z‖^2 = L^2*(1+(m:ℝ))/(L^2+(m:ℝ)) ∧
    ∀ x, ⟪e,x⟫_ℝ = 0 → ⟪u,x⟫_ℝ = 0 → M x = x
```

- Checked inside [C26.rfActualPlane / fix](C26.lean#L19612) · `(x : EuclideanSpace ℝ (Fin (m+1))) (hx : ⟪e,x⟫_ℝ = 0) : rfScaleAxes a x = x`
- Checked inside [C26.rfActualPlane / zero](C26.lean#L19614) · `: x 0 = 0`
- Checked inside [C26.rfActualPlane / first](C26.lean#L19621) · `: rfScaleAxes a e = L • e`
- Checked inside [C26.rfActualPlane / eq](C26.lean#L19632) · `:= (rfPlaneGain he hu perp L r hL).1`

## Lemma 34.22 · Attaching a fixed complement.

Let E and M be bounded operators on a real inner product space with ‖M‖² at least one. Suppose each input can be split as an orthogonal sum a+b. On a the operators agree. On b the first acts by the identity and the second by zero. If Ma is perpendicular to b in each such split, the two operators have the same norm.

Checked inline · 34. Spectral error and the shape of a tail · PDF code p. 219 · EPUB c34.xhtml · [C26.rfAddComplement](C26.lean#L19654)

```lean
theorem rfAddComplement {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (E M : X →L[ℝ] X) (h : 1 ≤ ‖M‖^2)
    (parts : ∀ x, ∃ a b, x = a+b ∧ ⟪a,b⟫_ℝ = 0 ∧ M b = 0 ∧
        E a = M a ∧ E b = b ∧ ⟪M a,b⟫_ℝ = 0) : ‖E‖ = ‖M‖
```

- Checked inside [C26.rfAddComplement / py](C26.lean#L19658) · `(x y : X) (orth : ⟪x,y⟫_ℝ = 0) : ‖x+y‖^2 = ‖x‖^2 + ‖y‖^2`

## Theorem 34.23 · Exact spectral error for every sign pattern.

For a diagonal with leading entry L ≥ 1 and m positive unit tail entries, sample one column with every component equal to −1 or 1. After projection off its image, the squared operator norm of the residual is L²(1+m)/(L²+m). The formula includes ties at L = 1.

Checked inline · 34. Spectral error and the shape of a tail · PDF code p. 219 · EPUB c34.xhtml · [C26.rfSignLoss](C26.lean#L19687)

```lean
theorem rfSignLoss {m : Nat} (hm : 0 < m) (L : ℝ) (hL : 1 ≤ L)
    (s : Fin (m+1) → ℝ) (hs : ∀ i, s i ^ 2 = 1) :
    let a := rfTiltScale m L
    ‖rfLineMiss a (rfScaleAxes a (toLp 2 s))‖^2 =
      L^2*(1+(m:ℝ))/(L^2+(m:ℝ))
```

- Checked inside [C26.rfSignLoss / pos](C26.lean#L19701) · `: 0 < L`
- Checked inside [C26.rfSignLoss / capacity](C26.lean#L19704) · `: 1 ≤ ‖M‖^2`
- Checked inside [C26.rfSignLoss / same](C26.lean#L19709) · `:= rfSignSpectral s hs a (rfScaleAxes a (toLp 2 fun _ => 1))`
- Checked inside [C26.rfSignLoss / rev](C26.lean#L19716) · `: ⟪u,e⟫_ℝ = 0`
- Checked inside [C26.rfSignLoss / pe](C26.lean#L19717) · `: ⟪e,b⟫_ℝ = 0`
- Checked inside [C26.rfSignLoss / pu](C26.lean#L19720) · `: ⟪u,b⟫_ℝ = 0`

## Lemma 35.1 · Why averaging before squaring helps.

For two values with equal weights the square of their sum plus their squared difference equals twice the sum of their squares.

Checked inline · 35. Power iteration without forming a large power · PDF code p. 220 · EPUB c35.xhtml · [C26.rfJensenPair](C26.lean#L19754)

```lean
theorem rfJensenPair (x y : Int) :
    (x+y)*(x+y)+rfMomentGap x y = 2*(x*x+y*y)
```


## Proposition 35.2 · A root budget.

Suppose an upper bound for the dimensionless moment factor is F ≥ 1. A proposed norm factor a/b with positive b suffices for this estimate if b raised to 2h times F is at most a raised to 2h. Prove the corresponding implication after clearing the scale σ.

Checked inline · 35. Power iteration without forming a large power · PDF code p. 220 · EPUB c35.xhtml · [C26.rfMomentBudget](C26.lean#L19774)

```lean
theorem rfMomentBudget (a b h f s e : Nat)
    (he : e ≤ s^(2*h)*f) (hf : b^(2*h)*f ≤ a^(2*h)) :
    b^(2*h)*e ≤ (s*a)^(2*h)
```


## Exercise 35.3 · A concrete choice of q. ★★

Let F = 256. Find the smallest q for which the root test certifies norm factor at most two. Count all block products including the factor extraction.

Checked inline · 35. Power iteration without forming a large power · PDF code p. 221 · EPUB c35.xhtml · [C26.rfSixProducts](C26.lean#L19795)

```lean
theorem rfSixProducts :
    2^(4*1+2) < 256 ∧ 256 ≤ 2^(4*2+2) ∧ 2*2+2 = 6
```


## Exercise 35.4 · A relative scale. ★★

A wanted direction has singular value one eighth of the leading value. With q = 9, compare its relative magnitude after one unbroken power with two to the power minus 53. What does this test establish?

Checked inline · 35. Power iteration without forming a large power · PDF code p. 221 · EPUB c35.xhtml · [C26.rfUnbroken](C26.lean#L19808)

```lean
theorem rfUnbroken : 2^53 < (8 : Nat)^(2*9+1)
```


## Lemma 35.5 · A gain survives reversal.

Let T be a bounded operator. If t‖x‖ ≤ ‖Tx‖, then t‖Tx‖ ≤ ‖TᵀTx‖.

Checked inline · 35. Power iteration without forming a large power · PDF code p. 221 · EPUB c35.xhtml · [C26.rfGainStep](C26.lean#L19835)

```lean
theorem rfGainStep (T : X →L[ℝ] Y) (x : X) {t : ℝ}
    (gain : t * ‖x‖ ≤ ‖T x‖) :
    t * ‖T x‖ ≤ ‖adjoint T (T x)‖
```


## Theorem 35.6 · An odd power without singular coordinates.

Define B₀ = A and form each next B by composing the preceding B on the right with AᵀA. For any z of norm at most one put t = ‖Aᵀz‖. Then the norm of the q-th adjoint output at z is at least t raised to 2q+1.

Checked inline · 35. Power iteration without forming a large power · PDF code p. 221 · EPUB c35.xhtml · [C26.rfOddGain](C26.lean#L19859)

```lean
theorem rfOddGain (A : X →L[ℝ] Y) (z : Y) (hz : ‖z‖ ≤ 1) (q : Nat) :
    let t := ‖adjoint A z‖
    let w := adjoint (rfFiltered A q) z
    t^(2*q+1) ≤ ‖w‖ ∧ t * ‖w‖ ≤ ‖A w‖
```

- Checked inside [C26.rfOddGain / step](C26.lean#L19865) · `:= rfGainStep (adjoint A) z (t := ‖adjoint A z‖) (mul_le_of_le_one_right (norm_nonneg _) hz)`
- Checked inside [C26.rfOddGain / d](C26.lean#L19872) · `: t * ‖A w‖ ≤ ‖adjoint A (A w)‖`
- Checked inside [C26.rfOddGain / e](C26.lean#L19873) · `:= rfGainStep (adjoint A) (A w) d`
- Checked inside [C26.rfOddGain / hi](C26.lean#L19875) · `: t^(2*(q+1)+1) ≤ ‖adjoint A (A w)‖`
- Checked inside [C26.rfOddGain / ht](C26.lean#L19877) · `: 0 ≤ t`

## Theorem 35.7 · The same contraction on both sides.

Let R be any bounded linear map on the output space with operator norm at most one. For B obtained after q rounds as in Theorem 35.6, the operator norm of RA raised to 2q+1 is at most that of RB. The map R may depend on B.

Checked inline · 35. Power iteration without forming a large power · PDF code p. 222 · EPUB c35.xhtml · [C26.rfPowerComparison](C26.lean#L19892)

```lean
theorem rfPowerComparison (A : X →L[ℝ] Y) (R : Y →L[ℝ] Y)
    (small : ‖R‖ ≤ 1) (q : Nat) :
    ‖R.comp A‖^(2*q+1) ≤ ‖R.comp (rfFiltered A q)‖
```

- Checked inside [C26.rfPowerComparison / dn](C26.lean#L19898) · `: 0 ≤ d`
- Checked inside [C26.rfPowerComparison / dh](C26.lean#L19899) · `: d^h = ‖R.comp B‖`
- Checked inside [C26.rfPowerComparison / test](C26.lean#L19901) · `(u : Y) (hu : ‖u‖ = 1) : ‖adjoint (R.comp A) u‖ ≤ d`
- Checked inside [C26.rfPowerComparison / hz](C26.lean#L19903) · `: ‖adjoint R u‖ ≤ 1`
- Checked inside [C26.rfPowerComparison / bound](C26.lean#L19910) · `:= (adjoint (R.comp B)).le_opNorm u`
- Checked inside [C26.rfPowerComparison / finalBound](C26.lean#L19913) · `:= opNorm_le_of_unit_norm dn test`

## Theorem 35.8 · A root after integration.

On a probability space let X be a measurable nonnegative loss. Suppose its n-th power is bounded almost surely by an integrable function U, with n a positive integer. Then X and its n-th power are integrable. The n-th power of the mean of X is bounded by the mean of its n-th power. If the mean of U is at most C, the mean of X is at most the nonnegative n-th root of C.

Checked inline · 35. Power iteration without forming a large power · PDF code p. 222 · EPUB c35.xhtml · [C26.rfIntegralPower](C26.lean#L19932)

```lean
theorem rfIntegralPower {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X U : Ω → ℝ}
    (xm : Measurable X) (xn : ∀ ω, 0 ≤ X ω)
    {n : Nat} (hn : 0 < n) (ui : Integrable U μ)
    (bound : ∀ᵐ ω ∂μ, X ω ^ n ≤ U ω)
    {C : ℝ} (mean : (∫ ω, U ω ∂μ) ≤ C) :
    Integrable X μ ∧ Integrable (fun ω => X ω ^ n) μ ∧
    (∫ ω, X ω ∂μ)^n ≤ (∫ ω, X ω ^ n ∂μ) ∧
    (∫ ω, X ω ^ n ∂μ) ≤ C ∧
    (∫ ω, X ω ∂μ) ≤ C ^ ((n : ℝ)⁻¹)
```

- Checked inside [C26.rfIntegralPower / pi](C26.lean#L19942) · `: Integrable (fun ω => X ω^n) μ`
- Checked inside [C26.rfIntegralPower / xi](C26.lean#L19947) · `: Integrable X μ`
- Checked inside [C26.rfIntegralPower / step](C26.lean#L19956) · `: X ω ≤ X ω^n`
- Checked inside [C26.rfIntegralPower / convex](C26.lean#L19959) · `: ConvexOn ℝ (Set.Ici (0:ℝ)) (fun t => t^n)`
- Checked inside [C26.rfIntegralPower / j](C26.lean#L19961) · `: (∫ ω, X ω ∂μ)^n ≤ ∫ ω, X ω^n ∂μ`
- Checked inside [C26.rfIntegralPower / m](C26.lean#L19964) · `:= (integral_mono_ae pi ui bound).trans mean`
- Checked inside [C26.rfIntegralPower / hc](C26.lean#L19965) · `: 0 ≤ C`

## Proposition 35.9 · Which side holds the power?

Applying q rounds of the right-hand recurrence to x produces the same vector as applying A once followed by q pairs Aᵀ, A. In particular, if AᵀAx = s²x then Bx = s raised to 2q times Ax. If also ‖Ax‖ = s, the length becomes s raised to 2q+1.

Checked inline · 35. Power iteration without forming a large power · PDF code p. 223 · EPUB c35.xhtml · [C26.rfFilterLeft](C26.lean#L19992)

```lean
theorem rfFilterLeft (A : X →L[ℝ] Y) (q : Nat) (x : X) :
    rfFiltered A q x = (A.comp (adjoint A) ^ q) (A x) ∧
    ∀ s : ℝ, adjoint A (A x) = s^2 • x →
      rfFiltered A q x = s^(2*q) • A x ∧
        (‖A x‖ = s → ‖rfFiltered A q x‖ = s^(2*q+1))
```

- Checked inside [C26.rfFilterLeft / move](C26.lean#L19997) · `(n : Nat) (u : X) : rfFiltered A n u = (A.comp (adjoint A) ^ n) (A u)`
- Checked inside [C26.rfFilterLeft / act](C26.lean#L20006) · `(n : Nat) : rfFiltered A n x = s^(2*n) • A x`

## Theorem 35.10 · A single random contraction.

Suppose each outcome determines a contraction R, the norm of RA is measurable and the squared norm of RB is integrable with mean at most C. Set h = 2q+1. The ordinary residual norm and its power of order 2h are integrable. The latter has mean at most C, and the mean of the ordinary residual norm is at most the nonnegative root of order 2h of C.

Checked inline · 35. Power iteration without forming a large power · PDF code p. 223 · EPUB c35.xhtml · [C26.rfSampleMoment](C26.lean#L20023)

```lean
theorem rfSampleMoment {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : X →L[ℝ] Y) (q : Nat) (R : Ω → Y →L[ℝ] Y)
    (small : ∀ ω, ‖R ω‖ ≤ 1)
    (ordinary : Measurable (fun ω => ‖(R ω).comp A‖))
    (powered : Integrable (fun ω => ‖(R ω).comp (rfFiltered A q)‖^2) μ)
    {C : ℝ}
    (avg : (∫ ω, ‖(R ω).comp (rfFiltered A q)‖^2 ∂μ) ≤ C) :
    let F := fun ω => ‖(R ω).comp A‖
    let n := 2*(2*q+1)
    Integrable F μ ∧ Integrable (fun ω => F ω^n) μ ∧
      (∫ ω, F ω^n ∂μ) ≤ C ∧
      (∫ ω, F ω ∂μ) ≤ C ^ ((n : ℝ)⁻¹)
```

- Checked inside [C26.rfSampleMoment / cmp](C26.lean#L20037) · `(ω) : F ω^n ≤ ‖(R ω).comp (rfFiltered A q)‖^2`

## Lemma 35.11 · The missing weight.

Let b be an orthonormal basis in the output space, and z a vector of norm at most one. Give index i weight equal to the square of its coordinate in z. For nonnegative numbers aᵢ and any positive integer h, the weighted sum of the aᵢ, raised to h, is at most the weighted sum of their h-th powers.

Checked inline · 35. Power iteration without forming a large power · PDF code p. 223 · EPUB c35.xhtml · [C26.rfAddZeroWeight](C26.lean#L20068)

```lean
omit [CompleteSpace Y] in
theorem rfAddZeroWeight (b : OrthonormalBasis ι ℝ Y) (z : Y)
    (hz : ‖z‖ ≤ 1) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (h : Nat) (hh : 0 < h) :
    (∑ i, ⟪b i,z⟫_ℝ^2 * a i)^h ≤
      ∑ i, ⟪b i,z⟫_ℝ^2 * (a i)^h
```

- Checked inside [C26.rfAddZeroWeight / mass](C26.lean#L20074) · `: (1-‖z‖^2) + ∑ i, w i = 1`
- Checked inside [C26.rfAddZeroWeight / rest](C26.lean#L20076) · `: 0 ≤ 1-‖z‖^2`
- Checked inside [C26.rfAddZeroWeight / convex](C26.lean#L20078) · `: ConvexOn ℝ (Set.Ici (0:ℝ)) (fun t => t^h)`
- Checked inside [C26.rfAddZeroWeight / j](C26.lean#L20080) · `:= convex.map_add_sum_le (w := w) (p := a) (q := 0) (fun i _ => sq_nonneg _) mass (fun i _ => ha i) rest le_rfl`

## Lemma 35.12 · Reading a squared length from the left.

Suppose TTᵀ acts on an orthonormal basis b by scalar multipliers aᵢ. The squared length of Tᵀz is the sum of aᵢ times the squared coordinates of z.

Checked inline · 35. Power iteration without forming a large power · PDF code p. 224 · EPUB c35.xhtml · [C26.rfLeftLength](C26.lean#L20091)

```lean
theorem rfLeftLength (T : X →L[ℝ] Y) (b : OrthonormalBasis ι ℝ Y)
    (a : ι → ℝ) (eig : ∀ i, T (adjoint T (b i)) = a i • b i)
    (z : Y) :
    ‖adjoint T z‖^2 = ∑ i, ⟪b i,z⟫_ℝ^2 * a i
```


## Theorem 35.13 · Two Rayleigh quotients.

Suppose AAᵀ and BBᵀ act on the same orthonormal basis by nonnegative multipliers aᵢ and their h-th powers, where h is a positive integer. For any z of norm at most one the h-th power of ‖Aᵀz‖² is at most ‖Bᵀz‖².

Checked inline · 35. Power iteration without forming a large power · PDF code p. 224 · EPUB c35.xhtml · [C26.rfRayleighPair](C26.lean#L20113)

```lean
theorem rfRayleighPair (A B : X →L[ℝ] Y) (b : OrthonormalBasis ι ℝ Y)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (h : Nat) (hh : 0 < h)
    (ea : ∀ i, A (adjoint A (b i)) = a i • b i)
    (eb : ∀ i, B (adjoint B (b i)) = (a i)^h • b i)
    (z : Y) (hz : ‖z‖ ≤ 1) :
    (‖adjoint A z‖^2)^h ≤ ‖adjoint B z‖^2
```


## Exercise 35.14 · Identifying the powered axes. ★★★

Let B start at A and append AᵀA on the right at every step. Assume AAᵀy = ay. Prove that the q-th output map composed with its adjoint acts on y by a raised to 2q+1. Use this to check the second basis assumption in Theorem 35.13.

Checked inline · 35. Power iteration without forming a large power · PDF code p. 224 · EPUB c35.xhtml · [C26.rfEigenCycle](C26.lean#L20131)

```lean
theorem rfEigenCycle (A : X →L[ℝ] Y) (B : Nat → X →L[ℝ] Y)
    (start : B 0 = A) (step : ∀ q, B (q+1) = (B q).comp ((adjoint A).comp A))
    (y : Y) (a : ℝ) (eig : A (adjoint A y) = a • y) (q : Nat) :
    B q (adjoint (B q) y) = a^(2*q+1) • y
```

- Checked inside [C26.rfEigenCycle / pair](C26.lean#L20135) · `(n : Nat) : adjoint (B n) y = a^n • adjoint A y ∧ B n (adjoint A y) = a^(n+1) • y`

## Corollary 35.15 · The powered comparison in the given basis.

If AAᵀ is diagonal with nonnegative entries in the given orthonormal basis, and B follows the recurrence of Exercise 35.14, then for every z of norm at most one the squared norm of Aᵀz raised to 2q+1 is at most the squared norm of the q-th adjoint output at z.

Checked inline · 35. Power iteration without forming a large power · PDF code p. 224 · EPUB c35.xhtml · [C26.rfRayleighFromCycle](C26.lean#L20157)

```lean
theorem rfRayleighFromCycle (A : X →L[ℝ] Y) (B : Nat → X →L[ℝ] Y)
    (start : B 0 = A) (step : ∀ q, B (q+1) = (B q).comp ((adjoint A).comp A))
    (b : OrthonormalBasis ι ℝ Y) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (eig : ∀ i, A (adjoint A (b i)) = a i • b i)
    (z : Y) (hz : ‖z‖ ≤ 1) (q : Nat) :
    (‖adjoint A z‖^2)^(2*q+1) ≤ ‖adjoint (B q) z‖^2 :=
  rfRayleighPair A (B q) b a ha _ (Nat.succ_pos _) eig
    (fun i => rfEigenCycle A B start step (b i) (a i) (eig i) q) z hz
```


## Counterexample 35.16 · A vector too long.

The conclusion can fail if we drop the length restriction on z, even when both operators are identities on the real line.

Checked inline · 35. Power iteration without forming a large power · PDF code p. 224 · EPUB c35.xhtml · [C26.rfLongInput](C26.lean#L20173)

```lean
theorem rfLongInput :
    let T := ContinuousLinearMap.id ℝ ℝ
    (‖adjoint T (2 : ℝ)‖^2)^3 = 64 ∧ ‖adjoint T (2 : ℝ)‖^2 = 4 ∧
      (1 : ℝ) - ‖(2 : ℝ)‖^2 = -3
```

- Checked inside [C26.rfLongInput / eq](C26.lean#L20178) · `: adjoint T = T`

## Lemma 35.17 · An exact normalization.

For any natural h and any real weight w, the sum of σ²ʰ and w times the sum of the squares of the powered singular values equals σ²ʰ times one plus the weighted normalized tail in parentheses.

Checked inline · 35. Power iteration without forming a large power · PDF code p. 225 · EPUB c35.xhtml · [C26.rfNormalizeMoment](C26.lean#L20202)

```lean
theorem rfNormalizeMoment (s : I → ℝ) (σ : ℝ) (h : Nat)
    (w : ℝ) (positive : 0 < σ) :
    σ^(2*h) + (∑ i, (s i ^ h)^2) * w =
      σ^(2*h) * (1 + rfNormalizedTail s σ h * w)
```

- Checked inside [C26.rfNormalizeMoment / e](C26.lean#L20206) · `: σ^(2*h) * rfNormalizedTail s σ h = ∑ i, (s i ^ h)^2`

## Proposition 35.18 · How the tail contracts.

Suppose each sᵢ lies between zero and σ. For any two natural orders h ≤ g, the normalized tail at g lies between zero and the tail at h. Both are bounded by the number of trailing indices.

Checked inline · 35. Power iteration without forming a large power · PDF code p. 225 · EPUB c35.xhtml · [C26.rfTailContracts](C26.lean#L20221)

```lean
theorem rfTailContracts (s : I → ℝ) (σ : ℝ) (positive : 0 < σ)
    (lo : ∀ i, 0 ≤ s i) (hi : ∀ i, s i ≤ σ)
    {h g : Nat} (order : h ≤ g) :
    0 ≤ rfNormalizedTail s σ g ∧
    rfNormalizedTail s σ g ≤ rfNormalizedTail s σ h ∧
    rfNormalizedTail s σ h ≤ Fintype.card I
```

- Checked inside [C26.rfTailContracts / a](C26.lean#L20227) · `(i)`
- Checked inside [C26.rfTailContracts / b](C26.lean#L20228) · `(i)`

## Example 35.19 · A completely flat tail.

When every trailing singular value equals σ, the normalized tail is exactly its cardinality for every order. Thus the bound in Proposition 35.18 cannot be improved without further data.

Checked inline · 35. Power iteration without forming a large power · PDF code p. 225 · EPUB c35.xhtml · [C26.rfFlatTail](C26.lean#L20245)

```lean
theorem rfFlatTail (σ : ℝ) (pos : 0 < σ) (h : Nat) :
    rfNormalizedTail (fun _ : I => σ) σ h = Fintype.card I
```


## Exercise 35.20 · One direction at half strength. ★★

There are two trailing directions with values σ and σ/2 where σ is positive. Compare the normalized tails for h equal to one and three. How much does the excess over one shrink?

Checked inline · 35. Power iteration without forming a large power · PDF code p. 225 · EPUB c35.xhtml · [C26.rfTwoTail](C26.lean#L20258)

```lean
theorem rfTwoTail (σ : ℝ) (pos : 0 < σ) :
    let s := fun b : Bool => if b then σ else σ/2
    rfNormalizedTail s σ 1 = 5/4 ∧ rfNormalizedTail s σ 3 = 65/64 ∧
      16*(rfNormalizedTail s σ 3-1) = rfNormalizedTail s σ 1-1
```

- Checked inside [C26.rfTwoTail / half](C26.lean#L20262) · `: σ/2/σ = 1/2`

## Lemma 35.21 · Sending an entire span through a map.

If two sets span the same subspace, their images under any linear map span the same subspace in the target.

Checked inline · 35. Power iteration without forming a large power · PDF code p. 225 · EPUB c35.xhtml · [C26.rfTransportBasis](C26.lean#L20282)

```lean
theorem rfTransportBasis (A : X →ₗ[ℝ] Y) {S T : Set X}
    (eq : Submodule.span ℝ S = Submodule.span ℝ T) :
    Submodule.span ℝ (A '' S) = Submodule.span ℝ (A '' T)
```


## Theorem 35.22 · All intermediate changes of basis.

Begin with test vectors S. Suppose the first stored block spans the image of S under A. In each round take a spanning set for the image of the stored block under B, then one for the image of that intermediate set under A. After q rounds the stored span equals that obtained by applying the q-th power of AB to the original image of S.

Checked inline · 35. Power iteration without forming a large power · PDF code p. 226 · EPUB c35.xhtml · [C26.rfAllBasisChanges](C26.lean#L20294)

```lean
theorem rfAllBasisChanges (A : X →ₗ[ℝ] Y) (B : Y →ₗ[ℝ] X)
    (S : Set X) (U : Nat → Set Y) (V : Nat → Set X)
    (initial : Submodule.span ℝ (U 0) = Submodule.span ℝ (A '' S))
    (back : ∀ r, Submodule.span ℝ (V r) = Submodule.span ℝ (B '' U r))
    (forth : ∀ r, Submodule.span ℝ (U (r+1)) = Submodule.span ℝ (A '' V r))
    (q : Nat) :
    Submodule.span ℝ (U q) =
      (Submodule.span ℝ (A '' S)).map ((A.comp B : Module.End ℝ Y)^q)
```


## Lemma 35.23 · A countable norm test.

Let T be a bounded operator between real normed spaces, and let d be a sequence with dense range in the source space. For a nonnegative c the operator norm is at most c if and only if ‖T(dⱼ)‖ ≤ c‖dⱼ‖ holds at every index.

Checked inline · 35. Power iteration without forming a large power · PDF code p. 226 · EPUB c35.xhtml · [C26.rfCountableTest](C26.lean#L20328)

```lean
theorem rfCountableTest (T : X →L[ℝ] Y) (d : Nat → X) (dense : DenseRange d)
    {c : ℝ} (hc : 0 ≤ c) :
    ‖T‖ ≤ c ↔ ∀ j, ‖T (d j)‖ ≤ c*‖d j‖
```


## Theorem 35.24 · Measurable norms from a single sequence.

Let T vary with the outcome. Suppose the length of its output at each point of a fixed dense sequence is a measurable function of the outcome. Then the operator norm is measurable.

Checked inline · 35. Power iteration without forming a large power · PDF code p. 226 · EPUB c35.xhtml · [C26.rfMeasuredNorm](C26.lean#L20347)

```lean
theorem rfMeasuredNorm (T : Ω → X →L[ℝ] Y) (d : Nat → X) (dense : DenseRange d)
    (test : ∀ j, Measurable (fun ω => ‖T ω (d j)‖)) :
    Measurable (fun ω => ‖T ω‖)
```

- Checked inside [C26.rfMeasuredNorm / eq](C26.lean#L20353) · `: (fun ω => ‖T ω‖) ⁻¹' Set.Iic c = ⋂ j, {ω | ‖T ω (d j)‖ ≤ c * ‖d j‖}`
- Checked inside [C26.rfMeasuredNorm / empty](C26.lean#L20360) · `: (fun ω => ‖T ω‖) ⁻¹' Set.Iic c = ∅`

## Proposition 35.25 · Two integrability checks at once.

Let A be fixed with separable source. Let R be an outcome-dependent contraction of its target. Assume the length ‖R y‖ is measurable for each fixed y. On a probability space the norm of RA is measurable, and its square is integrable.

Checked inline · 35. Power iteration without forming a large power · PDF code p. 226 · EPUB c35.xhtml · [C26.rfMeasuredProduct](C26.lean#L20373)

```lean
theorem rfMeasuredProduct [SeparableSpace X]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (A : X →L[ℝ] Y)
    (R : Ω → Y →L[ℝ] Y) (small : ∀ ω, ‖R ω‖ ≤ 1)
    (test : ∀ y, Measurable (fun ω => ‖R ω y‖)) :
    Measurable (fun ω => ‖(R ω).comp A‖) ∧
    Integrable (fun ω => ‖(R ω).comp A‖^2) μ
```

- Checked inside [C26.rfMeasuredProduct / meas](C26.lean#L20379) · `:= rfMeasuredNorm (fun ω => (R ω).comp A) (denseSeq X) (denseRange_denseSeq X) (fun j => test (A (denseSeq X j)))`

## Theorem 35.26 · From pointwise tests to a mean bound.

In the Hilbert space setting of Theorem 35.10 suppose the source is separable. It suffices to check measurability of the length ‖R y‖ for each fixed y, contraction of R, and the upper bound C for the squared filtered mean. These imply the ordinary moment estimate of order 2(2q+1) and the corresponding mean bound.

Checked inline · 35. Power iteration without forming a large power · PDF code p. 227 · EPUB c35.xhtml · [C26.rfMeasuredMoment](C26.lean#L20401)

```lean
theorem rfMeasuredMoment {X Y Ω : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [SeparableSpace X] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : X →L[ℝ] Y) (q : Nat) (R : Ω → Y →L[ℝ] Y)
    (small : ∀ ω, ‖R ω‖ ≤ 1) (test : ∀ y, Measurable (fun ω => ‖R ω y‖))
    {C : ℝ} (avg : (∫ ω, ‖(R ω).comp (rfFiltered A q)‖^2 ∂μ) ≤ C) :
    let F := fun ω => ‖(R ω).comp A‖
    let n := 2*(2*q+1)
    Integrable F μ ∧ Integrable (fun ω => F ω^n) μ ∧
      (∫ ω, F ω^n ∂μ) ≤ C ∧
      (∫ ω, F ω ∂μ) ≤ C ^ ((n : ℝ)⁻¹) :=
  rfSampleMoment A q R small (rfMeasuredProduct (μ := μ) A R small test).1
    (rfMeasuredProduct (rfFiltered A q) R small test).2 avg

end

section

open ContinuousLinearMap
open scoped InnerProductSpace

variable {X Y : Type}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    {n m l : Nat}
```


## Lemma 35.27 · Carrying the trailing data through the power.

Use a split orthonormal basis with k = n+1 leading vectors and m trailing vectors. Suppose each trailing vector is an eigenvector of AᵀA with eigenvalue sᵢ² and its image has length sᵢ. Assume the trailing images under A are pairwise orthogonal. Under the powered map of order h = 2q+1 they remain pairwise orthogonal, with lengths sᵢʰ. If sᵢ ≤ σ then their squared lengths are at most σ²ʰ.

Checked inline · 35. Power iteration without forming a large power · PDF code p. 227 · EPUB c35.xhtml · [C26.rfPoweredData](C26.lean#L20438)

```lean
theorem rfPoweredData (A : X →L[ℝ] Y) (q : Nat)
    (b : OrthonormalBasis (Fin (n+1) ⊕ Fin m) ℝ X) (s : Fin m → ℝ)
    (eig : ∀ i, adjoint A (A (b (Sum.inr i))) = (s i)^2 • b (Sum.inr i))
    (orth : ∀ i j, i ≠ j → ⟪A (b (Sum.inr i)),A (b (Sum.inr j))⟫_ℝ = 0)
    (size : ∀ i, ‖A (b (Sum.inr i))‖ = s i)
    {σ : ℝ} (hi : ∀ i, s i ≤ σ) :
    let B := rfFiltered A q
    let h := 2*q+1
    (∀ i j, i ≠ j → ⟪B (b (Sum.inr i)),B (b (Sum.inr j))⟫_ℝ = 0) ∧
    (∀ i, ‖B (b (Sum.inr i))‖^2 = (s i ^ h)^2) ∧
    (∀ i, (s i ^ h)^2 ≤ σ^(2*h))
```

- Checked inside [C26.rfPoweredData / data](C26.lean#L20450) · `(i)`
- Checked inside [C26.rfPoweredData / low](C26.lean#L20457) · `: 0 ≤ s i`

## Lemma 35.28 · Testing the random complement.

Fix a map B and sample a block of l inputs. Write R for orthogonal projection onto the complement of the span of their B-images. For every sample R is a contraction. For every fixed y the length ‖Ry‖ is measurable as a function of the input block.

Checked inline · 35. Power iteration without forming a large power · PDF code p. 227 · EPUB c35.xhtml · [C26.rfComplementTests](C26.lean#L20475)

```lean
omit [FiniteDimensional ℝ X] in
theorem rfComplementTests (B : X →L[ℝ] Y) (l : Nat) :
    (∀ Ω : Fin l → X, ‖rfSampleComplement B Ω‖ ≤ 1) ∧
    ∀ y, Measurable (fun Ω : Fin l → X => ‖rfSampleComplement B Ω y‖)
```

- Checked inside [C26.rfComplementTests / mg](C26.lean#L20486) · `: Measurable (fun Ω : Fin l → X => fun j => B (Ω j))`
- Checked inside [C26.rfComplementTests / pair](C26.lean#L20488) · `: Measurable (fun Ω : Fin l → X => ((fun t => B (Ω t)),y))`
- Checked inside [C26.rfComplementTests / readout](C26.lean#L20490) · `:= (rfPerpMeasurable (E := Y) (n := l)).2.1`
- Checked inside [C26.rfComplementTests / combined](C26.lean#L20491) · `:= (readout.comp pair).norm`

## Theorem 35.29 · A moment of the original residual.

Under the hypotheses of Lemma 35.27 take σ nonnegative and p greater than one. Draw k+p independent standard Gaussian input columns. Build R using the powered map B on those columns and let F = ‖RA‖. Write C for σ²ʰ plus k/(p−1) times the sum of sᵢ²ʰ. The mean of F²ʰ is at most C and the mean of F is at most its nonnegative root of order 2h. Both integrands are integrable.

Checked inline · 35. Power iteration without forming a large power · PDF code p. 228 · EPUB c35.xhtml · [C26.rfGaussianPower](C26.lean#L20505)

```lean
theorem rfGaussianPower (A : X →L[ℝ] Y) (q : Nat)
    (b : OrthonormalBasis (Fin (n+1) ⊕ Fin m) ℝ X) (s : Fin m → ℝ)
    (eig : ∀ i, adjoint A (A (b (Sum.inr i))) = (s i)^2 • b (Sum.inr i))
    (orth : ∀ i j, i ≠ j → ⟪A (b (Sum.inr i)),A (b (Sum.inr j))⟫_ℝ = 0)
    (size : ∀ i, ‖A (b (Sum.inr i))‖ = s i)
    {σ : ℝ} (pos : 0 ≤ σ) (hi : ∀ i, s i ≤ σ) (p : Nat) (hp : 1 < p) :
    let h := 2*q+1
    let μ := Measure.pi fun _ : Fin (n+1+p) => stdGaussian X
    let C := σ^(2*h) + (∑ i, (s i ^ h)^2) * (((n:ℝ)+1)/(p-1:ℝ))
    let F := fun Ω : Fin (n+1+p) → X => ‖(rfSampleComplement (rfFiltered A q) Ω).comp A‖
    Integrable F μ ∧ Integrable (fun Ω => F Ω^(2*h)) μ ∧
    (∫ Ω, F Ω^(2*h) ∂μ) ≤ C ∧ (∫ Ω, F Ω ∂μ) ≤ C ^ (((2*h:Nat):ℝ)⁻¹)
```

- Checked inside [C26.rfGaussianPower / bound](C26.lean#L20520) · `: (∫ Ω, ‖rfMiss B.toLinearMap Ω‖^2 ∂μ) ≤ C`
- Checked inside [C26.rfGaussianPower / equal](C26.lean#L20524) · `(Ω : Fin (n+1+p) → X) : rfMiss B.toLinearMap Ω = (rfSampleComplement B Ω).comp B`

## Corollary 35.30 · No residual at zero scale.

If the nonnegative length of a random residual has an integrable strictly positive integer power with mean at most zero, then the residual length vanishes almost surely. This applies to Theorem 35.29 at σ = 0.

Checked inline · 35. Power iteration without forming a large power · PDF code p. 228 · EPUB c35.xhtml · [C26.rfNoMoment](C26.lean#L20540)

```lean
theorem rfNoMoment {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Ω → ℝ} (pos : ∀ ω, 0 ≤ F ω) {d : Nat} (hd : 0 < d)
    (fi : Integrable (fun ω => F ω^d) μ)
    (mean : (∫ ω, F ω^d ∂μ) ≤ 0) : ∀ᵐ ω ∂μ, F ω = 0
```

- Checked inside [C26.rfNoMoment / nn](C26.lean#L20544) · `: 0 ≤ (fun ω => F ω^d)`
- Checked inside [C26.rfNoMoment / eq](C26.lean#L20545) · `:= le_antisymm mean (integral_nonneg nn)`

## Corollary 35.31 · Exact capture at zero scale.

Under the hypotheses of Theorem 35.29, suppose every trailing length is bounded by zero. With probability one the single sampled space obtained after q rounds contains every image of the original map. Equivalently, on that event the entire residual operator vanishes.

Checked inline · 35. Power iteration without forming a large power · PDF code p. 228 · EPUB c35.xhtml · [C26.rfGaussianCapture](C26.lean#L20572)

```lean
theorem rfGaussianCapture (A : X →L[ℝ] Y) (q : Nat)
    (b : OrthonormalBasis (Fin (n+1) ⊕ Fin m) ℝ X) (s : Fin m → ℝ)
    (eig : ∀ i, adjoint A (A (b (Sum.inr i))) = (s i)^2 • b (Sum.inr i))
    (orth : ∀ i j, i ≠ j → ⟪A (b (Sum.inr i)),A (b (Sum.inr j))⟫_ℝ = 0)
    (size : ∀ i, ‖A (b (Sum.inr i))‖ = s i)
    (hi : ∀ i, s i ≤ 0) (p : Nat) (hp : 1 < p) :
    let μ := Measure.pi fun _ : Fin (n+1+p) => stdGaussian X
    ∀ᵐ Ω ∂μ, (rfSampleComplement (rfFiltered A q) Ω).comp A = 0 ∧
      ∀ x, A x ∈ Submodule.span ℝ (Set.range fun j => rfFiltered A q (Ω j))
```

- Checked inside [C26.rfGaussianCapture / hh](C26.lean#L20584) · `: 0 < h`
- Checked inside [C26.rfGaussianCapture / hd](C26.lean#L20585) · `: 0 < 2*h`
- Checked inside [C26.rfGaussianCapture / vanish](C26.lean#L20586) · `(i) : s i = 0`
- Checked inside [C26.rfGaussianCapture / upper](C26.lean#L20589) · `: (∫ Ω, F Ω^(2*h) ∂μ) ≤ 0`
- Checked inside [C26.rfGaussianCapture / z](C26.lean#L20594) · `: (rfSampleComplement (rfFiltered A q) Ω).comp A = 0`
- Checked inside [C26.rfGaussianCapture / miss](C26.lean#L20597) · `: S.orthogonal.starProjection (A x) = 0`

## Corollary 35.32 · Factoring out a positive scale.

Now let σ be a positive upper bound on the same lengths. Write Tₕ for their normalized tail sum from Lemma 35.17 and w = k/(p−1). The expected spectral error on the original map is at most σ times the root of order 2h of 1+wTₕ.

Checked inline · 35. Power iteration without forming a large power · PDF code p. 229 · EPUB c35.xhtml · [C26.rfGaussianScaled](C26.lean#L20610)

```lean
theorem rfGaussianScaled (A : X →L[ℝ] Y) (q : Nat)
    (b : OrthonormalBasis (Fin (n+1) ⊕ Fin m) ℝ X) (s : Fin m → ℝ)
    (eig : ∀ i, adjoint A (A (b (Sum.inr i))) = (s i)^2 • b (Sum.inr i))
    (orth : ∀ i j, i ≠ j → ⟪A (b (Sum.inr i)),A (b (Sum.inr j))⟫_ℝ = 0)
    (size : ∀ i, ‖A (b (Sum.inr i))‖ = s i)
    {σ : ℝ} (pos : 0 < σ) (hi : ∀ i, s i ≤ σ) (p : Nat) (hp : 1 < p) :
    let h := 2*q+1
    let μ := Measure.pi fun _ : Fin (n+1+p) => stdGaussian X
    let w := ((n:ℝ)+1)/(p-1:ℝ)
    let F := fun Ω : Fin (n+1+p) → X => ‖(rfSampleComplement (rfFiltered A q) Ω).comp A‖
    (∫ Ω, F Ω ∂μ) ≤ σ * (1 + rfNormalizedTail s σ h * w)^(((2*h:Nat):ℝ)⁻¹)
```

- Checked inside [C26.rfGaussianScaled / lo](C26.lean#L20622) · `(i) : 0 ≤ s i`
- Checked inside [C26.rfGaussianScaled / tail](C26.lean#L20623) · `:= (rfTailContracts s σ pos lo hi (h := h) (g := h) le_rfl).1`
- Checked inside [C26.rfGaussianScaled / hw](C26.lean#L20625) · `: 0 ≤ w`
- Checked inside [C26.rfGaussianScaled / hd](C26.lean#L20627) · `: 0 < 2*h`

## Lemma 35.33 · How many terms can contribute?

Use zero-based indices for the singular values of a finite-dimensional real linear map A of rank ρ. Skip the first k entries and read the next m, extending by zeros if necessary. The entry at offset i is positive exactly when i is less than ρ−k, with subtraction in the natural numbers. At every positive integer order h the normalized tail over the m slots is unchanged if we stop at the smaller of m and ρ−k.

Checked inline · 35. Power iteration without forming a large power · PDF code p. 229 · EPUB c35.xhtml · [C26.rfTailSupport](C26.lean#L20655)

```lean
theorem rfTailSupport (A : X →ₗ[ℝ] Y) (k m h : Nat)
    (hh : 0 < h) (σ : ℝ) :
    let r := Module.finrank ℝ A.range - k
    (∀ i : Nat, 0 < A.singularValues (k+i) ↔ i < r) ∧
    rfNormalizedTail (fun i : Fin m => A.singularValues (k+i.val)) σ h =
      ∑ i ∈ Finset.range (min m r), (A.singularValues (k+i) / σ)^(2*h)
```

- Checked inside [C26.rfTailSupport / e](C26.lean#L20668) · `:= Fin.sum_univ_eq_sum_range (fun i => (A.singularValues (k+i) / σ)^(2*h)) m`
- Checked inside [C26.rfTailSupport / hz](C26.lean#L20675) · `: Module.finrank ℝ A.range ≤ k+i`

## Theorem 35.34 · Rank in place of storage.

Let σ be the first retained tail value, the singular value at index k. Suppose it is positive, m is nonzero and h is a positive integer. The normalized tail is between one and the smaller of m and ρ−k. The upper bound by ρ−k is independent of the number of padded zeros.

Checked inline · 35. Power iteration without forming a large power · PDF code p. 229 · EPUB c35.xhtml · [C26.rfRankTail](C26.lean#L20686)

```lean
theorem rfRankTail (A : X →ₗ[ℝ] Y) (k m h : Nat)
    (pos : 0 < A.singularValues k) (hm : 0 < m) (hh : 0 < h) :
    let r := Module.finrank ℝ A.range - k
    let s := rfNormalizedTail (fun i : Fin m => A.singularValues (k+i.val))
      (A.singularValues k) h
    1 ≤ s ∧ s ≤ (min m r : Nat) ∧ s ≤ r
```

- Checked inside [C26.rfRankTail / hr](C26.lean#L20693) · `: 0 < r`
- Checked inside [C26.rfRankTail / e](C26.lean#L20696) · `: s = ∑ i ∈ Finset.range (min m r), (f i)^(2*h)`
- Checked inside [C26.rfRankTail / lo](C26.lean#L20698) · `(i) : 0 ≤ f i`
- Checked inside [C26.rfRankTail / hi](C26.lean#L20699) · `(i) : f i ≤ 1`
- Checked inside [C26.rfRankTail / cap](C26.lean#L20701) · `: s ≤ (min m r : Nat)`
- Checked inside [C26.rfRankTail / hz](C26.lean#L20708) · `: f 0 = 1`
- Checked inside [C26.rfRankTail / z](C26.lean#L20710) · `: 0 ∈ Finset.range (min m r)`

## Counterexample 35.35 · Why exclude order zero?

A tail with values one and zero has one positive entry. Normalize at one. Its order-zero sum is two, while its order-one sum is one.

Checked inline · 35. Power iteration without forming a large power · PDF code p. 230 · EPUB c35.xhtml · [C26.rfOrderZero](C26.lean#L20722)

```lean
theorem rfOrderZero :
    let s := fun i : Fin 2 => if i = 0 then (1:ℝ) else 0
    rfNormalizedTail s 1 0 = 2 ∧ rfNormalizedTail s 1 1 = 1
```


## Corollary 35.36 · An estimate using only rank and scale.

Take the Gaussian experiment of Theorem 35.29 with k = n+1, p ≥ 2 and a nonempty trailing block. Use the actual ordered singular values beyond the first k as the trailing lengths. If the first of them has positive value σ and A has rank ρ, the expected spectral error is at most σ times the 2h-th root of 1 + k(ρ−k)/(p−1), where h = 2q+1.

Checked inline · 35. Power iteration without forming a large power · PDF code p. 230 · EPUB c35.xhtml · [C26.rfGaussianRank](C26.lean#L20749)

```lean
theorem rfGaussianRank (A : X →L[ℝ] Y) (q : Nat)
    (b : OrthonormalBasis (Fin (n+1) ⊕ Fin m) ℝ X) (s : Fin m → ℝ)
    (eig : ∀ i, adjoint A (A (b (Sum.inr i))) = (s i)^2 • b (Sum.inr i))
    (orth : ∀ i j, i ≠ j → ⟪A (b (Sum.inr i)),A (b (Sum.inr j))⟫_ℝ = 0)
    (size : ∀ i, ‖A (b (Sum.inr i))‖ = s i)
    (order : ∀ i, s i = A.toLinearMap.singularValues (n+1+i.val))
    (pos : 0 < A.toLinearMap.singularValues (n+1)) (hm : 0 < m)
    (p : Nat) (hp : 1 < p) :
    let h := 2*q+1
    let μ := Measure.pi fun _ : Fin (n+1+p) => stdGaussian X
    let w := ((n:ℝ)+1)/(p-1:ℝ)
    let σ := A.toLinearMap.singularValues (n+1)
    let r := Module.finrank ℝ A.toLinearMap.range - (n+1)
    let F := fun Ω : Fin (n+1+p) → X => ‖(rfSampleComplement (rfFiltered A q) Ω).comp A‖
    (∫ Ω, F Ω ∂μ) ≤ σ * (1 + (r:ℝ) * w)^(((2*h:Nat):ℝ)⁻¹)
```

- Checked inside [C26.rfGaussianRank / hi](C26.lean#L20765) · `(i) : s i ≤ σ`
- Checked inside [C26.rfGaussianRank / hw](C26.lean#L20769) · `: 0 ≤ w`
- Checked inside [C26.rfGaussianRank / lo](C26.lean#L20770) · `(i) : 0 ≤ s i`
- Checked inside [C26.rfGaussianRank / hh](C26.lean#L20771) · `: 0 < h`
- Checked inside [C26.rfGaussianRank / small](C26.lean#L20772) · `: rfNormalizedTail s σ h ≤ (r:ℝ)`
- Checked inside [C26.rfGaussianRank / lower](C26.lean#L20775) · `:= (rfTailContracts s σ pos lo hi (h := h) (g := h) le_rfl).1`

## Exercise 35.37 · Choosing the number of passes. ★★

Suppose k = 6, ρ = 21 and p = 4. With only the information in Corollary 35.36, find the least q for which its factor is at most two. Count all block products including extraction.

Checked inline · 35. Power iteration without forming a large power · PDF code p. 230 · EPUB c35.xhtml · [C26.rfRankPasses](C26.lean#L20790)

```lean
theorem rfRankPasses :
    let f : ℝ := 1 + (21-6) * (6/(4-1))
    f = 31 ∧ (∀ q : Nat, f ≤ 2^(2*(2*q+1)) ↔ 1 ≤ q) ∧
      (2*1+2 : Nat) = 4
```

- Checked inside [C26.rfRankPasses / val](C26.lean#L20795) · `: f = 31`

## Lemma 36.1 · No loss at the endpoint.

All the filters have value one at x equal to one in the scaled variable.

Checked inline · 36. Keeping the Krylov history · PDF code p. 231 · EPUB c36.xhtml · [C26.rfAtOne](C26.lean#L20832)

```lean
theorem rfAtOne (n : Nat) :
    rfCheb 1 n = 1 ∧ rfCheb 1 (n+1) = 1
```


## Proposition 36.2 · A leakage target.

Suppose the squared correction under the square root is at most δ. Then the root is at most 1+δ for nonnegative δ. Verify the comparison after writing δ = a/b with a and b nonnegative and b positive.

Checked inline · 36. Keeping the Krylov history · PDF code p. 232 · EPUB c36.xhtml · [C26.rfLeakRoot](C26.lean#L20877)

```lean
theorem rfLeakRoot (a b : Nat) :
    b*b+a*b ≤ (b+a)*(b+a)
```


## Exercise 36.3 · See acceleration at a fixed point. ★★

Evaluate T₅ at two. Compare with the fifth power there. Does this gain come with growth at the endpoint one?

Checked inline · 36. Keeping the Krylov history · PDF code p. 232 · EPUB c36.xhtml · [C26.rfFilter](C26.lean#L20891)

```lean
theorem rfFilter :
    rfCheb 2 5 = 362 ∧ 2^5 = 32 ∧ rfCheb 1 5 = 1
```


## Exercise 36.4 · Price the history. ★★

If each block has width ℓ and no direction is discarded, how many candidate columns are stored? Compare this with storing just the last block under a capacity of 192 columns for ℓ = 24.

Checked inline · 36. Keeping the Krylov history · PDF code p. 232 · EPUB c36.xhtml · [C26.rfHistory](C26.lean#L20904)

```lean
theorem rfHistory (q : Nat) :
    (q+1)*24 ≤ 192 ↔ q ≤ 7
```


## Proposition 36.5 · The same polynomial on two intervals.

For any nonnegative integer n, the first-kind Chebyshev polynomial has degree n. Its absolute value is at most one between minus one and one. At x ≥ 1 it equals the hyperbolic cosine of n times the inverse hyperbolic cosine of x.

Checked inline · 36. Keeping the Krylov history · PDF code p. 232 · EPUB c36.xhtml · [C26.rfChebZones](C26.lean#L20925)

```lean
theorem rfChebZones (n : Nat) :
    (T ℝ n).degree = n ∧
    (∀ x : ℝ, -1 ≤ x → x ≤ 1 → |(T ℝ n).eval x| ≤ 1) ∧
    (∀ x : ℝ, 1 ≤ x →
      (T ℝ n).eval x = Real.cosh ((n:ℝ) * Real.arcosh x))
```

- Checked inside [C26.rfChebZones / e](C26.lean#L20933) · `:= T_real_cos (Real.arccos x) (n : ℤ)`
- Checked inside [C26.rfChebZones / e](C26.lean#L20938) · `:= T_real_cosh (Real.arcosh x) (n : ℤ)`

## Lemma 36.6 · A series estimate with its constant.

For 0 ≤ v ≤ 1, we have cosh v − 1 ≤ v²(cosh 1 − 1). Consequently cosh v ≤ 1+v².

Checked inline · 36. Keeping the Krylov history · PDF code p. 232 · EPUB c36.xhtml · [C26.rfCoshSmall](C26.lean#L20949)

```lean
theorem rfCoshSmall (v : ℝ) (hv : 0 ≤ v) (one : v ≤ 1) :
    Real.cosh v - 1 ≤ v^2 * (Real.cosh 1 - 1) ∧
      Real.cosh v ≤ 1 + v^2
```

- Checked inside [C26.rfCoshSmall / tail](C26.lean#L20952) · `(x : ℝ) : HasSum (fun j : Nat => x^(2*(j+1)) / (Nat.factorial (2*(j+1)) : ℝ)) (Real.cosh x - 1)`
- Checked inside [C26.rfCoshSmall / cmp](C26.lean#L20956) · `: Real.cosh v - 1 ≤ v^2 * (Real.cosh 1 - 1)`
- Checked inside [C26.rfCoshSmall / small](C26.lean#L20962) · `: Real.cosh 1 - 1 ≤ 1`
- Checked inside [C26.rfCoshSmall / h](C26.lean#L20965) · `:= cmp.trans (mul_le_of_le_one_right (sq_nonneg v) small)`

## Theorem 36.7 · Growth past a prescribed threshold.

For 0 ≤ δ ≤ 1 and x ≥ 1+δ, the inverse hyperbolic cosine of x is at least √δ. At such x the filter of degree n has value at least half the exponential of n√δ.

Checked inline · 36. Keeping the Krylov history · PDF code p. 233 · EPUB c36.xhtml · [C26.rfEdgeGrowth](C26.lean#L20975)

```lean
theorem rfEdgeGrowth (n : Nat) (δ x : ℝ)
    (low : 0 ≤ δ) (high : δ ≤ 1) (past : 1+δ ≤ x) :
    Real.sqrt δ ≤ Real.arcosh x ∧
      Real.exp ((n:ℝ)*Real.sqrt δ)/2 ≤ (T ℝ n).eval x
```

- Checked inside [C26.rfEdgeGrowth / hh](C26.lean#L20979) · `: 1 ≤ x`
- Checked inside [C26.rfEdgeGrowth / small](C26.lean#L20980) · `:= (rfCoshSmall _ (Real.sqrt_nonneg δ) (Real.sqrt_le_one.mpr high)).2`
- Checked inside [C26.rfEdgeGrowth / base](C26.lean#L20983) · `:= (Real.arcosh_le_arcosh (Real.cosh_pos _) (zero_lt_one.trans_le hh)).mpr (small.trans past)`

## Lemma 36.8 · Skipping the even steps.

For any integer n the polynomial with index n+4 equals the polynomial with index n+2 multiplied by 4X²−2, less the one with index n.

Checked inline · 36. Keeping the Krylov history · PDF code p. 233 · EPUB c36.xhtml · [C26.rfSkipEven](C26.lean#L21008)

```lean
theorem rfSkipEven (n : ℤ) :
    T ℝ (n+4) = (4*X^2-2) * T ℝ (n+2) - T ℝ n
```

- Checked inside [C26.rfSkipEven / h](C26.lean#L21010) · `:= T_mul_T ℝ (n+2) 2`

## Theorem 36.9 · Factor first, then evaluate.

Let D₀ = 1, D₁ = 4X−3 and D at the next step be 4X−2 times the current polynomial less the preceding polynomial. Then the filter of index 2q+1 equals X times D at index q composed with X². In particular the identity still holds at zero.

Checked inline · 36. Keeping the Krylov history · PDF code p. 233 · EPUB c36.xhtml · [C26.rfOddFactor](C26.lean#L21027)

```lean
theorem rfOddFactor (q : Nat) :
    T ℝ ((2*q+1:Nat) : ℤ) = X * (rfOddPoly q).comp (X^2)
```


## Corollary 36.10 · Counting applications of the Gram operator.

The polynomial D at index q has degree exactly q. For each real t, the odd filter at t equals t times D evaluated at t².

Checked inline · 36. Keeping the Krylov history · PDF code p. 234 · EPUB c36.xhtml · [C26.rfOddDegree](C26.lean#L21059)

```lean
theorem rfOddDegree (q : Nat) :
    (rfOddPoly q).natDegree = q ∧
    ∀ t : ℝ, (T ℝ ((2*q+1:Nat):ℤ)).eval t = t * (rfOddPoly q).eval (t^2)
```

- Checked inside [C26.rfOddDegree / h](C26.lean#L21063) · `:= natDegree_T ℝ ((2*q+1:Nat):ℤ)`
- Checked inside [C26.rfOddDegree / ne](C26.lean#L21065) · `: (rfOddPoly q).comp (X^2) ≠ 0`

## Lemma 36.11 · Comparing two runs of a recurrence.

Suppose 1 ≤ s ≤ u. The values of D at step q are at least one at s and at least as large at u. The forward differences at s and u are nonnegative and ordered too.

Checked inline · 36. Keeping the Krylov history · PDF code p. 234 · EPUB c36.xhtml · [C26.rfOddOrdered](C26.lean#L21081)

```lean
theorem rfOddOrdered (q : Nat) (s u : ℝ) (hs : 1 ≤ s) (hu : s ≤ u) :
    let d := fun j x => (rfOddPoly j).eval x
    1 ≤ d q s ∧ d q s ≤ d q u ∧ 0 ≤ d (q+1) s - d q s ∧
    d (q+1) s - d q s ≤ d (q+1) u - d q u
```

- Checked inside [C26.rfOddOrdered / step](C26.lean#L21086) · `(j : Nat) (x : ℝ) : d (j+2) x - d (j+1) x = d (j+1) x - d j x + 4*(x-1)*d (j+1) x`
- Checked inside [C26.rfOddOrdered / low](C26.lean#L21099) · `: 1 ≤ d (q+1) s`
- Checked inside [C26.rfOddOrdered / cmp](C26.lean#L21100) · `: d (q+1) s ≤ d (q+1) u`

## Proposition 36.12 · A coefficient decreases beyond the edge.

Normalize the singular value by writing x = σt with σ positive and t ≥ 1. The filter is positive. The coefficient σt divided by the odd filter at t equals σ divided by D at t². As t increases, the coefficient cannot increase.

Checked inline · 36. Keeping the Krylov history · PDF code p. 234 · EPUB c36.xhtml · [C26.rfOddRatio](C26.lean#L21118)

```lean
theorem rfOddRatio (q : Nat) (σ t u : ℝ)
    (hσ : 0 < σ) (ht : 1 ≤ t) (hu : t ≤ u) :
    let f := fun x => (T ℝ ((2*q+1:Nat):ℤ)).eval x
    0 < f t ∧ σ*t / f t = σ / (rfOddPoly q).eval (t^2) ∧
    σ*u / f u ≤ σ*t / f t
```

- Checked inside [C26.rfOddRatio / pos](C26.lean#L21124) · `:= zero_lt_one.trans_le ht`
- Checked inside [C26.rfOddRatio / pp](C26.lean#L21125) · `:= pos.trans_le hu`
- Checked inside [C26.rfOddRatio / reduce](C26.lean#L21128) · `(y : ℝ) (hy : 0 < y) : σ*y / f y = σ / (rfOddPoly q).eval (y^2)`

## Theorem 36.13 · The largest correction above a cutoff.

For σ positive, 0 ≤ δ ≤ 1 and x ≥ σ(1+δ), the coefficient x divided by the filter at x/σ is at most 2σ(1+δ) times the exponential of −(2q+1)√δ.

Checked inline · 36. Keeping the Krylov history · PDF code p. 234 · EPUB c36.xhtml · [C26.rfOddCutoff](C26.lean#L21145)

```lean
theorem rfOddCutoff (q : Nat) (σ δ x : ℝ) (hσ : 0 < σ)
    (lo : 0 ≤ δ) (hi : δ ≤ 1) (large : σ*(1+δ) ≤ x) :
    x / (T ℝ ((2*q+1:Nat):ℤ)).eval (x/σ) ≤
      2*σ*(1+δ)*Real.exp (-(((2*q+1:Nat):ℝ)*Real.sqrt δ))
```

- Checked inside [C26.rfOddCutoff / past](C26.lean#L21149) · `:= (le_div_iff₀ hσ).mpr ((mul_comm (1+δ) σ).le.trans large)`
- Checked inside [C26.rfOddCutoff / cmp](C26.lean#L21150) · `:= (rfOddRatio q σ (1+δ) (x/σ) hσ (le_add_of_nonneg_right lo) past).2.2`
- Checked inside [C26.rfOddCutoff / growth](C26.lean#L21152) · `:= (rfEdgeGrowth (2*q+1) δ (1+δ) lo hi le_rfl).2`

## Exercise 36.14 · Two filters at the same endpoint. ★★

Compute the coefficients for degree five at x = 2 and σ = 1 for the Chebyshev and power filters. Which is smaller?

Checked inline · 36. Keeping the Krylov history · PDF code p. 235 · EPUB c36.xhtml · [C26.rfCompareFifth](C26.lean#L21167)

```lean
theorem rfCompareFifth :
    2 / (T ℝ 5).eval 2 = 1/181 ∧ (2:ℝ) / 2^5 = 1/16 ∧
    (1:ℝ)/181 < 1/16
```

- Checked inside [C26.rfCompareFifth / e](C26.lean#L21170) · `:= (rfOddDegree 2).2 2`

## Lemma 36.15 · A sign from a subtraction formula.

The hyperbolic tangent is increasing in the weak sense on the entire real line. If h ≥ 1 and u ≥ 0, the quantity h tanh(hu) − tanh u is nonnegative.

Checked inline · 36. Keeping the Krylov history · PDF code p. 235 · EPUB c36.xhtml · [C26.rfTanhSign](C26.lean#L21190)

```lean
theorem rfTanhSign (h u : ℝ) (hh : 1 ≤ h) (hu : 0 ≤ u) :
    Monotone Real.tanh ∧ 0 ≤ h * tanh (h*u) - tanh u
```

- Checked inside [C26.rfTanhSign / cmp](C26.lean#L21192) · `: Monotone Real.tanh`
- Checked inside [C26.rfTanhSign / d](C26.lean#L21196) · `:= sinh_nonneg_iff.mpr (sub_nonneg.mpr le)`
- Checked inside [C26.rfTanhSign / order](C26.lean#L21199) · `:= le_mul_of_one_le_left hu hh`
- Checked inside [C26.rfTanhSign / nn](C26.lean#L21200) · `: 0 ≤ tanh (h*u)`

## Proposition 36.16 · A logarithmic derivative.

For any real h, the derivative of log cosh(hu) minus log cosh u is h tanh(hu) minus tanh u. The derivative is nonnegative on the positive half-line, including zero, when h ≥ 1.

Checked inline · 36. Keeping the Krylov history · PDF code p. 235 · EPUB c36.xhtml · [C26.rfLogFilter](C26.lean#L21212)

```lean
theorem rfLogFilter (h u : ℝ) :
    HasDerivAt (fun z => log (cosh (h*z)) - log (cosh z))
      (h*tanh (h*u) - tanh u) u ∧
    (1 ≤ h → 0 ≤ u → 0 ≤ h*tanh (h*u) - tanh u)
```

- Checked inside [C26.rfLogFilter / a](C26.lean#L21217) · `: HasDerivAt (fun z => h*z) h u`
- Checked inside [C26.rfLogFilter / b](C26.lean#L21219) · `:= (a.cosh.log (cosh_pos _).ne').sub ((hasDerivAt_cosh u).log (cosh_pos _).ne')`

## Theorem 36.17 · Growth without a polynomial.

For any real h ≥ 1 the response ratio cosh(hu)/cosh u is nondecreasing for u ≥ 0. No integrality assumption on h is needed for this comparison.

Checked inline · 36. Keeping the Krylov history · PDF code p. 235 · EPUB c36.xhtml · [C26.rfContinuousOrder](C26.lean#L21232)

```lean
theorem rfContinuousOrder (h : ℝ) (hh : 1 ≤ h) :
    MonotoneOn (fun u => cosh (h*u) / cosh u) (Set.Ici (0:ℝ))
```

- Checked inside [C26.rfContinuousOrder / diff](C26.lean#L21235) · `: Differentiable ℝ f`
- Checked inside [C26.rfContinuousOrder / m](C26.lean#L21236) · `: MonotoneOn f (Set.Ici (0:ℝ))`
- Checked inside [C26.rfContinuousOrder / d](C26.lean#L21240) · `:= rfLogFilter h u`

## Proposition 36.18 · One polynomial for every column.

Take any polynomial p of degree at most q and any real numbers a and b. The history contains the column whose i-th coordinate is a times sᵢWⱼᵢ times p evaluated at b times sᵢ².

Checked inline · 36. Keeping the Krylov history · PDF code p. 236 · EPUB c36.xhtml · [C26.rfHistoryFilter](C26.lean#L21273)

```lean
theorem rfHistoryFilter (q : Nat) (s : I → ℝ) (W : J → I → ℝ) (j : J)
    (p : Polynomial ℝ) (hp : p.natDegree ≤ q) (a b : ℝ) :
    (fun i => a * (s i * W j i) * p.eval (b * s i ^ 2)) ∈
      rfColumnHistory q s W
```

- Checked inside [C26.rfHistoryFilter / eq](C26.lean#L21278) · `: (fun i => a * (s i * W j i) * p.eval (b * s i ^ 2)) = ∑ r ∈ Finset.range (q+1), (a * p.coeff r * b^r) • V r`

## Theorem 36.19 · The odd filter needs no extra stored stage.

For σ positive, replace every singular value sᵢ by the Chebyshev filter of degree 2q+1 evaluated at sᵢ/σ. The entire column span of this new sample lies in the history through stage q.

Checked inline · 36. Keeping the Krylov history · PDF code p. 236 · EPUB c36.xhtml · [C26.rfHistoryCheb](C26.lean#L21299)

```lean
theorem rfHistoryCheb (q : Nat) (s : I → ℝ) (W : J → I → ℝ)
    (σ : ℝ) (pos : 0 < σ) :
    Submodule.span ℝ (Set.range fun j => fun i =>
      (T ℝ ((2*q+1:Nat):ℤ)).eval (s i / σ) * W j i) ≤
      rfColumnHistory q s W
```

- Checked inside [C26.rfHistoryCheb / eq](C26.lean#L21306) · `: (fun i => (T ℝ ((2*q+1:Nat):ℤ)).eval (s i / σ) * W j i) = fun i => σ⁻¹ * (s i * W j i) * (rfOddPoly q).eval ((σ^2)⁻¹ * s i ^ 2)`

## Exercise 36.20 · Changing coordinates. ★★

Suppose the columns are mapped to a real vector space by a linear synthesis map U. Prove the inclusion of the synthesized filtered span in the synthesized history. Must the synthesis map be injective?

Checked inline · 36. Keeping the Krylov history · PDF code p. 236 · EPUB c36.xhtml · [C26.rfHistoryCoordinates](C26.lean#L21324)

```lean
theorem rfHistoryCoordinates {Y : Type} [AddCommGroup Y] [Module ℝ Y]
    (q : Nat) (s : I → ℝ) (W : J → I → ℝ) (σ : ℝ) (pos : 0 < σ)
    (U : (I → ℝ) →ₗ[ℝ] Y) :
    Submodule.span ℝ (U '' Set.range fun j => fun i =>
      (T ℝ ((2*q+1:Nat):ℤ)).eval (s i / σ) * W j i) ≤
        (rfColumnHistory q s W).map U
```


## Exercise 36.21 · Reflect the input. ★★

How does replacing t by −t change the Chebyshev response at any natural order n? Include n = 0.

Checked inline · 36. Keeping the Krylov history · PDF code p. 237 · EPUB c36.xhtml · [C26.rfChebReflect](C26.lean#L21351)

```lean
theorem rfChebReflect (n : Nat) (t : ℝ) :
    (T ℝ n).eval (-t) = (-1:ℝ)^n * (T ℝ n).eval t
```


## Lemma 36.22 · The price of adding two errors.

For nonnegative a, b and r, the sum ra+b is at most the square root of 1+r² times the square root of a²+b².

Checked inline · 36. Keeping the Krylov history · PDF code p. 237 · EPUB c36.xhtml · [C26.rfSumErrors](C26.lean#L21362)

```lean
theorem rfSumErrors (a b r : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    r*a + b ≤ Real.sqrt (1+r^2) * Real.sqrt (a^2+b^2)
```

- Checked inside [C26.rfSumErrors / pos](C26.lean#L21364) · `: 0 ≤ r*a + b`

## Theorem 36.23 · A spectral estimate from two blocks.

Let E be the residual map. For each input z suppose there is an orthogonal decomposition z = x+y such that ‖Ex‖ ≤ Lr‖x‖ and ‖Ey‖ ≤ L‖y‖, with L and r nonnegative. Then ‖E‖ ≤ L√(1+r²). The two output vectors need not be orthogonal.

Checked inline · 36. Keeping the Krylov history · PDF code p. 237 · EPUB c36.xhtml · [C26.rfBlockOutput](C26.lean#L21380)

```lean
theorem rfBlockOutput (E : X →L[ℝ] Y) (L r : ℝ) (hL : 0 ≤ L) (hr : 0 ≤ r)
    (blocks : ∀ z, ∃ x y, z = x + y ∧ ⟪x,y⟫_ℝ = 0 ∧
      ‖E x‖ ≤ L*r*‖x‖ ∧ ‖E y‖ ≤ L*‖y‖) :
    ‖E‖ ≤ L * Real.sqrt (1+r^2)
```

- Checked inside [C26.rfBlockOutput / e](C26.lean#L21387) · `: Real.sqrt (‖x‖^2+‖y‖^2) = ‖x+y‖`

## Corollary 36.24 · The exponential correction.

Let d be the exponent in the decay bound and M a nonnegative upper bound on the coupling norm. If the leading block has factor L times 2 exp(−d) M and the other block has factor L as in Theorem 36.23, then the operator norm is at most L√(1+4 exp(−2d) M²).

Checked inline · 36. Keeping the Krylov history · PDF code p. 237 · EPUB c36.xhtml · [C26.rfExpBlocks](C26.lean#L21406)

```lean
theorem rfExpBlocks (E : X →L[ℝ] Y) (L M d : ℝ) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (blocks : ∀ z, ∃ x y, z = x + y ∧ ⟪x,y⟫_ℝ = 0 ∧
      ‖E x‖ ≤ L*(2*Real.exp (-d)*M)*‖x‖ ∧ ‖E y‖ ≤ L*‖y‖) :
    ‖E‖ ≤ L * Real.sqrt (1 + 4*Real.exp (-2*d)*M^2)
```

- Checked inside [C26.rfExpBlocks / eq](C26.lean#L21410) · `: (2*Real.exp (-d)*M)^2 = 4*Real.exp (-2*d)*M^2`

## Theorem 36.25 · Trial vectors in the retained space.

Let A act between finite-dimensional real inner product spaces. Choose an input subspace H and a retained output subspace K. Suppose the norm of A on the orthogonal complement of H is bounded by L. For every x in H suppose some vector in K approximates Ax within Lr times the length of x. For nonnegative L and r, projection off K after applying A has operator norm at most L√(1+r²).

Checked inline · 36. Keeping the Krylov history · PDF code p. 237 · EPUB c36.xhtml · [C26.rfTrialBound](C26.lean#L21433)

```lean
theorem rfTrialBound (A : X →L[ℝ] Y) (H : Submodule ℝ X) (K : Submodule ℝ Y)
    (L r : ℝ) (hL : 0 ≤ L) (hr : 0 ≤ r)
    (low : ∀ y ∈ H.orthogonal, ‖A y‖ ≤ L*‖y‖)
    (trial : ∀ x ∈ H, ∃ t ∈ K, ‖A x-t‖ ≤ L*r*‖x‖) :
    ‖K.orthogonal.starProjection.comp A‖ ≤ L * Real.sqrt (1+r^2)
```

- Checked inside [C26.rfTrialBound / hx](C26.lean#L21441) · `: x ∈ H`
- Checked inside [C26.rfTrialBound / hy](C26.lean#L21442) · `: z-x ∈ H.orthogonal`
- Checked inside [C26.rfTrialBound / comp](C26.lean#L21445) · `:= K.orthogonal.norm_starProjection_apply_le (A x-t)`

## Lemma 36.26 · A coordinate test for the complement.

If a vector is perpendicular to the coordinate subspace on D then it vanishes at every index in D.

Checked inline · 36. Keeping the Krylov history · PDF code p. 238 · EPUB c36.xhtml · [C26.rfOnRowsPerp](C26.lean#L21482)

```lean
theorem rfOnRowsPerp (D : Set I) (y : EuclideanSpace ℝ I)
    (hy : y ∈ (rfOnRows D).orthogonal) (i : I) (hi : i ∈ D) :
    y i = 0
```

- Checked inside [C26.rfOnRowsPerp / inside](C26.lean#L21486) · `: EuclideanSpace.single i (1:ℝ) ∈ rfOnRows D`
- Checked inside [C26.rfOnRowsPerp / ne](C26.lean#L21488) · `: j ≠ i`
- Checked inside [C26.rfOnRowsPerp / orth](C26.lean#L21490) · `:= hy _ inside`

## Lemma 36.27 · A coordinate bound gives a norm bound.

Suppose that, for each coordinate i, the absolute value of yᵢ is at most c times the absolute value of xᵢ. If c is nonnegative then ‖y‖ ≤ c‖x‖.

Checked inline · 36. Keeping the Krylov history · PDF code p. 238 · EPUB c36.xhtml · [C26.rfRowsNorm](C26.lean#L21501)

```lean
theorem rfRowsNorm (x y : EuclideanSpace ℝ I) {c : ℝ} (hc : 0 ≤ c)
    (bound : ∀ i, |y i| ≤ c * |x i|) : ‖y‖ ≤ c * ‖x‖
```


## Lemma 36.28 · Building a column combination.

Let K contain the columns with entries fᵢWᵢⱼ. For a coefficient vector a, the vector with entries fᵢ times the sum over j of aⱼWᵢⱼ belongs to K.

Checked inline · 36. Keeping the Krylov history · PDF code p. 238 · EPUB c36.xhtml · [C26.rfColumnMix](C26.lean#L21517)

```lean
omit [Fintype I] in
theorem rfColumnMix (K : Submodule ℝ (EuclideanSpace ℝ I))
    (W : J → I → ℝ) (f : I → ℝ)
    (mem : ∀ j, toLp 2 (fun i => f i * W j i) ∈ K)
    (a : EuclideanSpace ℝ J) :
    toLp 2 (fun i => f i * ∑ j, a j * W j i) ∈ K
```

- Checked inside [C26.rfColumnMix / e](C26.lean#L21522) · `: toLp 2 (fun i => f i * ∑ j, a j * W j i) = ∑ j, a j • (toLp 2 (fun i => f i * W j i) : EuclideanSpace ℝ I)`

## Lemma 36.29 · The filtered tail.

If the absolute filter response is at most one outside B, multiplying the entries of Cx by their filter responses gives a vector of length at most ‖C‖‖x‖. No restriction is needed on the response in the middle band inside B.

Checked inline · 36. Keeping the Krylov history · PDF code p. 239 · EPUB c36.xhtml · [C26.rfTailThroughBound](C26.lean#L21571)

```lean
theorem rfTailThroughBound (B : Set I) (W : J → I → ℝ)
    (H : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ J)
    (f : I → ℝ) (small : ∀ i, i ∉ B → |f i| ≤ 1) (x : EuclideanSpace ℝ I) :
    let C := rfTailThrough B W H
    ‖(toLp 2 (fun i => f i * C x i) : EuclideanSpace ℝ I)‖ ≤ ‖C‖ * ‖x‖
```

- Checked inside [C26.rfTailThroughBound / e](C26.lean#L21584) · `: C x i = 0`

## Proposition 36.30 · The price of matching just the high rows.

Take D inside B. On D suppose fᵢ is nonzero and the absolute ratio |sᵢ/fᵢ| is at most c, with c nonnegative. For an input x supported on D, put dᵢ = (sᵢ/fᵢ)xᵢ. Then d is supported on B, its length is at most c‖x‖, and fᵢdᵢ equals sᵢxᵢ everywhere.

Checked inline · 36. Keeping the Krylov history · PDF code p. 239 · EPUB c36.xhtml · [C26.rfPriceHigh](C26.lean#L21606)

```lean
theorem rfPriceHigh (D B : Set I) (sub : D ⊆ B)
    (s f : I → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (ratio : ∀ i ∈ D, f i ≠ 0 ∧ |s i / f i| ≤ c)
    (x : EuclideanSpace ℝ I) (hx : x ∈ rfOnRows D) :
    ∃ d ∈ rfOnRows B, ‖d‖ ≤ c * ‖x‖ ∧
      ∀ i, f i * d i = s i * x i
```

- Checked inside [C26.rfPriceHigh / off](C26.lean#L21613) · `(i) (hi : i ∉ D) : d i = 0`

## Theorem 36.31 · No contribution from the middle rows.

Take D, B and the ratio bound of Proposition 36.30. Let A be diagonal with entries sᵢ. Assume WHd equals d on every row in B for every d supported on B. Outside B assume |fᵢ| ≤ 1. If K contains the filtered sample columns, each input x supported on D admits t in K with ‖Ax−t‖ at most c‖C‖‖x‖. Here C is the coupling in Lemma 36.29.

Checked inline · 36. Keeping the Krylov history · PDF code p. 239 · EPUB c36.xhtml · [C26.rfMatchHigh](C26.lean#L21637)

```lean
theorem rfMatchHigh (D B : Set I) (sub : D ⊆ B)
    (s f : I → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (ratio : ∀ i ∈ D, f i ≠ 0 ∧ |s i / f i| ≤ c)
    (small : ∀ i, i ∉ B → |f i| ≤ 1)
    (A : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I)
    (diag : ∀ x i, A x i = s i * x i)
    (W : J → I → ℝ) (H : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ J)
    (right : ∀ d ∈ rfOnRows B, ∀ i ∈ B, (∑ j, H d j * W j i) = d i)
    (K : Submodule ℝ (EuclideanSpace ℝ I))
    (mem : ∀ j, toLp 2 (fun i => f i * W j i) ∈ K)
    (x : EuclideanSpace ℝ I) (hx : x ∈ rfOnRows D) :
    ∃ t ∈ K, ‖A x-t‖ ≤ c * ‖rfTailThrough B W H‖ * ‖x‖
```

- Checked inside [C26.rfMatchHigh / residual](C26.lean#L21654) · `: t - A x = toLp 2 (fun i => f i * C d i)`

## Lemma 36.32 · Unmatched directions.

Suppose A multiplies coordinate i by sᵢ. If |sᵢ| ≤ L outside D, with L nonnegative, the norm of A on the orthogonal complement of the coordinate space on D is at most L.

Checked inline · 36. Keeping the Krylov history · PDF code p. 240 · EPUB c36.xhtml · [C26.rfLowRows](C26.lean#L21683)

```lean
theorem rfLowRows (D : Set I) (s : I → ℝ)
    (A : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I)
    (diag : ∀ x i, A x i = s i * x i)
    {L : ℝ} (pos : 0 ≤ L) (low : ∀ i, i ∉ D → |s i| ≤ L) :
    ∀ x ∈ (rfOnRows D).orthogonal, ‖A x‖ ≤ L * ‖x‖
```


## Proposition 36.33 · The two tests for one polynomial.

Let sᵢ be nonnegative and at most σ outside B. Assume σ is positive and 0 ≤ δ ≤ 1. Put L = σ(1+δ), h = 2q+1, and D equal to the indices where sᵢ exceeds L. Then D lies inside B. On D the degree h Chebyshev response at sᵢ/σ is positive and the absolute correction ratio is at most 2L exp(−h√δ). Outside B the response has absolute value at most one.

Checked inline · 36. Keeping the Krylov history · PDF code p. 240 · EPUB c36.xhtml · [C26.rfFilterTests](C26.lean#L21704)

```lean
omit [Fintype I] in
theorem rfFilterTests (q : Nat) (B : Set I) (s : I → ℝ)
    (nn : ∀ i, 0 ≤ s i) {σ δ : ℝ} (pos : 0 < σ)
    (lo : 0 ≤ δ) (hi : δ ≤ 1) (tail : ∀ i, i ∉ B → s i ≤ σ) :
    let L := σ*(1+δ)
    let h := 2*q+1
    let D := {i | L < s i}
    let f := fun i => (T ℝ (h:ℤ)).eval (s i / σ)
    D ⊆ B ∧ (∀ i ∈ D, 0 < f i ∧
        |s i / f i| ≤ L * (2 * Real.exp (-((h:ℝ)*Real.sqrt δ)))) ∧
      ∀ i, i ∉ B → |f i| ≤ 1
```

- Checked inside [C26.rfFilterTests / low](C26.lean#L21718) · `: σ ≤ L`
- Checked inside [C26.rfFilterTests / past](C26.lean#L21721) · `: 1+δ ≤ s i / σ`
- Checked inside [C26.rfFilterTests / strong](C26.lean#L21723) · `: 0 < f i`

## Theorem 36.34 · Spectral error of the whole history.

Take the assumptions of Proposition 36.33. Suppose H solves all the leading rows as in Theorem 36.31. Write C for the coupling there, and K for the stored span through round q in Euclidean coordinates. Then the operator obtained by applying A and projecting off K has norm at most

L √(1 + 4 exp(−2h√δ) ‖C‖²).

Checked inline · 36. Keeping the Krylov history · PDF code p. 241 · EPUB c36.xhtml · [C26.rfHistorySpectral](C26.lean#L21746)

```lean
theorem rfHistorySpectral (q : Nat) (B : Set I) (s : I → ℝ)
    (nn : ∀ i, 0 ≤ s i) {σ δ : ℝ} (pos : 0 < σ)
    (lo : 0 ≤ δ) (hi : δ ≤ 1) (tail : ∀ i, i ∉ B → s i ≤ σ)
    (A : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I)
    (diag : ∀ x i, A x i = s i * x i)
    (W : J → I → ℝ) (H : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ J)
    (right : ∀ d ∈ rfOnRows B, ∀ i ∈ B, (∑ j, H d j * W j i) = d i) :
    let h := 2*q+1
    let C := rfTailThrough B W H
    let K := rfKept q s W
    ‖K.orthogonal.starProjection.comp A‖ ≤
      σ*(1+δ) * Real.sqrt (1 + 4*Real.exp (-2*((h:ℝ)*Real.sqrt δ))*‖C‖^2)
```

- Checked inside [C26.rfHistorySpectral / cols](C26.lean#L21764) · `(j : J) : toLp 2 (fun i => f i * W j i) ∈ K`
- Checked inside [C26.rfHistorySpectral / nonneg](C26.lean#L21767) · `: 0 ≤ L`
- Checked inside [C26.rfHistorySpectral / low](C26.lean#L21768) · `:= rfLowRows D s A diag nonneg (by intro i off rw [abs_of_nonneg (nn i)] exact le_of_not_gt off)`
- Checked inside [C26.rfHistorySpectral / eq](C26.lean#L21773) · `: r^2 = 4*Real.exp (-2*d)*‖C‖^2`

## Exercise 36.35 · One uncontrolled row. ★★★

Let σ = 1 and δ = 1. Take singular values 3, 2, 1 and two test columns with coordinates (1,1,0) and (0,1,0). Use the cubic Chebyshev filter. Reproduce (3,0,0) first by matching only its high row using the first column and then by solving both leading rows. Compare the trial errors when the coupling vanishes.

Checked inline · 36. Keeping the Krylov history · PDF code p. 241 · EPUB c36.xhtml · [C26.rfMiddleExample](C26.lean#L21801)

```lean
theorem rfMiddleExample :
    let a : ℝ := 1/33
    let trial := fun b : ℝ =>
      ((T ℝ 3).eval 3 * a, (T ℝ 3).eval 2 * (a+b), (T ℝ 3).eval 1 * 0)
    trial 0 = (3,26/33,0) ∧ (0:ℝ) < 26/33 ∧ trial (-a) = (3,0,0)
```

- Checked inside [C26.rfMiddleExample / high](C26.lean#L21806) · `:= (rfOddDegree 1).2 3`
- Checked inside [C26.rfMiddleExample / mid](C26.lean#L21807) · `:= (rfOddDegree 1).2 2`

## Corollary 36.36 · Checking a degree budget.

Write d = h√δ and M for the nonnegative coupling norm. If 2M ≤ √δ exp(d), then the multiplier of σ in Theorem 36.34 is at most (1+δ)². This permits testing a proposed degree without dividing by the coupling.

Checked inline · 36. Keeping the Krylov history · PDF code p. 241 · EPUB c36.xhtml · [C26.rfCheckDegree](C26.lean#L21820)

```lean
theorem rfCheckDegree (δ M d : ℝ) (lo : 0 ≤ δ) (pos : 0 ≤ M)
    (budget : 2*M ≤ Real.sqrt δ * Real.exp d) :
    (1+δ) * Real.sqrt (1 + 4*Real.exp (-2*d)*M^2) ≤ (1+δ)^2
```

- Checked inside [C26.rfCheckDegree / step](C26.lean#L21823) · `: 2*M * Real.exp (-d) ≤ Real.sqrt δ`
- Checked inside [C26.rfCheckDegree / corr](C26.lean#L21826) · `:= pow_le_pow_left₀ (by positivity) step 2`
- Checked inside [C26.rfCheckDegree / bound](C26.lean#L21828) · `: 1 + 4*Real.exp (-2*d)*M^2 ≤ (1+δ)^2`

## Lemma 37.1 · Compare two feasible truncations.

Suppose the selected coefficient tail is no larger than the coefficient error of a feasible competitor. If the competitor has total energy equal to the optimal tail plus leakage, the selected energy is bounded by that same sum.

Checked inline · 37. Return exactly k directions · PDF code p. 242 · EPUB c37.xhtml · [C26.rfCompare](C26.lean#L21862)

```lean
theorem rfCompare (miss tail alt t leak : Nat) (h : tail ≤ alt)
    (e : miss+alt = t+leak) : rfExtract miss tail ≤ t+leak
```


## Exercise 37.2 · A hidden factor of two. ★★★

Take A diagonal with entries five, four, three. Let Q contain the first and third coordinate vectors and let k be one. Compute the spectral residual of the projection, that of the small truncation on its domain and the final error. Locate the slack in adding squared maxima.

Checked inline · 37. Return exactly k directions · PDF code p. 242 · EPUB c37.xhtml · [C26.rfSeparateMax](C26.lean#L21897)

```lean
theorem rfSeparateMax :
    max (4^2) (3^2) = 16 ∧ 4^2+3^2 = 25 ∧
    (4 : Nat)^2 + 3^2 > max (4^2) (3^2)
```


## Proposition 37.3 · A score that survives truncation.

Suppose E is the energy of A and s is the sum of the first k squared singular values of B. The squared Frobenius residual e satisfies e+s = E. Hence an implementation can certify a budget b by the comparison E ≤ s+b.

Checked inline · 37. Return exactly k directions · PDF code p. 243 · EPUB c37.xhtml · [C26.rfScore](C26.lean#L21909)

```lean
theorem rfScore (e s t E miss : Nat) (a : E = miss+(s+t))
    (b : e = miss+t) (budget : Nat) :
    e+s = E ∧ (e ≤ budget ↔ E ≤ s+budget)
```


## Exercise 37.4 · Choose the first affordable rank. ★★

An array has energy 200 and the squared singular values of the small matrix start with 81, 64, 25 and 9. The budget for squared residual is 30. Determine the minimum number of triples to keep.

Checked inline · 37. Return exactly k directions · PDF code p. 243 · EPUB c37.xhtml · [C26.rfBudgetChoice](C26.lean#L21923)

```lean
theorem rfBudgetChoice :
    81+64+30 < 200 ∧ 81+64+25+30 = 200 ∧
    81+64+25+9+21 = 200
```


## Lemma 37.5 · Placing a fixed amount of weight.

Suppose a finite set S of indices contains the entries of a list a below a nonnegative threshold c, with ties distributed arbitrarily. Thus a is at most c inside S and at least c outside it. Give each index a weight between zero and one. If the total weight is at least the size of S, then the weighted sum of a is at least the sum of a over S.

Checked inline · 37. Return exactly k directions · PDF code p. 243 · EPUB c37.xhtml · [C26.rfLowestWeights](C26.lean#L21945)

```lean
theorem rfLowestWeights {I : Type} [Fintype I] (S : Finset I)
    (a w : I → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (below : ∀ i ∈ S, a i ≤ c) (above : ∀ i ∉ S, c ≤ a i)
    (lo : ∀ i, 0 ≤ w i) (hi : ∀ i, w i ≤ 1)
    (mass : (S.card : ℝ) ≤ ∑ i, w i) :
    ∑ i ∈ S, a i ≤ ∑ i, a i * w i
```

- Checked inside [C26.rfLowestWeights / shift](C26.lean#L21952) · `: ∑ i ∈ S, (a i - c) ≤ ∑ i, (a i - c) * w i`

## Proposition 37.6 · Energy on a family of test vectors.

Fix an orthonormal family u of m inputs. For each right singular axis of A sum the squares of its inner products with the members of u. Each resulting weight belongs to the unit interval, the weights sum to m, and weighting the squared singular values gives the sum of the squared lengths of the images of u under A.

Checked inline · 37. Return exactly k directions · PDF code p. 243 · EPUB c37.xhtml · [C26.rfTestMass](C26.lean#L21976)

```lean
theorem rfTestMass (A : X →ₗ[ℝ] Y) {J : Type} [Fintype J]
    (u : J → X) (hu : Orthonormal ℝ u) :
    let v := cfRightBasis A
    let w := fun i => ∑ j, ⟪v i,u j⟫_ℝ^2
    (∀ i, 0 ≤ w i) ∧ (∀ i, w i ≤ 1) ∧
    (∑ i, w i) = (Fintype.card J : ℝ) ∧
    ∑ j, ‖A (u j)‖^2 = ∑ i, A.singularValues (Fin.val i) ^ 2 * w i
```

- Checked inside [C26.rfTestMass / e](C26.lean#L21986) · `:= hu.sum_inner_products_le (s := Finset.univ) (v i)`

## Lemma 37.7 · A partial frame can only lower the energy.

The squared Frobenius norm is the sum of all squared singular values, including zeros up to the input dimension. The sum of squared lengths on an orthonormal family is at most this norm squared. On a complete orthonormal basis equality holds.

Checked inline · 37. Return exactly k directions · PDF code p. 244 · EPUB c37.xhtml · [C26.rfPartialEnergy](C26.lean#L22018)

```lean
theorem rfPartialEnergy (A : X →ₗ[ℝ] Y) {J : Type} [Fintype J] :
    (∀ u : J → X, Orthonormal ℝ u → ∑ j, ‖A (u j)‖^2 ≤ rfTotalSq A) ∧
    ∀ b : OrthonormalBasis J ℝ X, ∑ j, ‖A (b j)‖^2 = rfTotalSq A
```


## Theorem 37.8 · A lower bound for every rank constraint.

Let k be smaller than the input dimension d. For any map C with rank at most k the squared Frobenius error of approximating A by C is at least the sum of the squared singular values of A from zero-based index k through index d−1. No rank or gap condition on A is required.

Checked inline · 37. Return exactly k directions · PDF code p. 244 · EPUB c37.xhtml · [C26.rfShortLower](C26.lean#L22039)

```lean
theorem rfShortLower (A C : X →ₗ[ℝ] Y) (k : Fin (Module.finrank ℝ X))
    (short : Module.finrank ℝ C.range ≤ k.val) :
    ∑ i ∈ Finset.Ici k, A.singularValues i ^ 2 ≤ rfTotalSq (A-C)
```

- Checked inside [C26.rfShortLower / hu](C26.lean#L22045) · `: Orthonormal ℝ u`
- Checked inside [C26.rfShortLower / dimension](C26.lean#L22051) · `: ((Finset.Ici k).card : ℝ) ≤ ∑ i, w i`
- Checked inside [C26.rfShortLower / rn](C26.lean#L22055) · `:= C.finrank_range_add_finrank_ker`
- Checked inside [C26.rfShortLower / d](C26.lean#L22056) · `: (Finset.Ici k).card ≤ Fintype.card J`
- Checked inside [C26.rfShortLower / ge](C26.lean#L22068) · `: k ≤ i`
- Checked inside [C26.rfShortLower / lt](C26.lean#L22072) · `: i < k`
- Checked inside [C26.rfShortLower / kill](C26.lean#L22079) · `: C (u j) = 0`

## Theorem 37.9 · Truncation attains the lower bound.

For k smaller than the input dimension, choose a right singular basis of A in decreasing singular value order. There is a map C agreeing with A on the first k axes and vanishing on the remaining axes. Its rank is at most k, its squared Frobenius error is exactly the tail in Theorem 37.8 and no competitor of rank at most k improves on it.

Checked inline · 37. Return exactly k directions · PDF code p. 245 · EPUB c37.xhtml · [C26.rfShortBest](C26.lean#L22101)

```lean
theorem rfShortBest (A : X →ₗ[ℝ] Y) (k : Fin (Module.finrank ℝ X)) :
    ∃ C : X →ₗ[ℝ] Y, Module.finrank ℝ C.range ≤ k.val ∧
      (∀ i, C (cfRightBasis A i) =
        if i < k then A (cfRightBasis A i) else 0) ∧
      rfTotalSq (A-C) = ∑ i ∈ Finset.Ici k, A.singularValues i ^ 2 ∧
      ∀ D : X →ₗ[ℝ] Y, Module.finrank ℝ D.range ≤ k.val →
        rfTotalSq (A-C) ≤ rfTotalSq (A-D)
```

- Checked inside [C26.rfShortBest / axes](C26.lean#L22111) · `(i) : C (v i) = f i`
- Checked inside [C26.rfShortBest / short](C26.lean#L22112) · `: Module.finrank ℝ C.range ≤ k.val`
- Checked inside [C26.rfShortBest / sub](C26.lean#L22114) · `: C.range ≤ Submodule.span ℝ (Set.range u)`
- Checked inside [C26.rfShortBest / cost](C26.lean#L22127) · `: rfTotalSq (A-C) = ∑ i ∈ Finset.Ici k, A.singularValues i ^ 2`
- Checked inside [C26.rfShortBest / same](C26.lean#L22129) · `: Finset.Ici k = Finset.univ.filter (fun i => k ≤ i)`
- Checked inside [C26.rfShortBest / le](C26.lean#L22138) · `:= le_of_not_gt h`

## Lemma 37.10 · A coordinate-free small problem.

Regard the sampled subspace S as a Euclidean space in its own right. Write J for the inclusion of S into the output space, P for orthogonal projection in that space and B for the map PA with codomain restricted to S. For every map C into S, the rank of JC equals the rank of C. Moreover the squared Frobenius error of JC as an approximation to A is the sum of the squared Frobenius norms of A−PA and B−C.

Checked inline · 37. Return exactly k directions · PDF code p. 245 · EPUB c37.xhtml · [C26.rfSplitShort](C26.lean#L22161)

```lean
theorem rfSplitShort (S : Submodule ℝ Y) (A : X →ₗ[ℝ] Y) (C : X →ₗ[ℝ] S) :
    let B := S.orthogonalProjectionOnto.toLinearMap.comp A
    Module.finrank ℝ (S.subtype.comp C).range = Module.finrank ℝ C.range ∧
    rfTotalSq (A - S.subtype.comp C) =
      rfTotalSq (A - S.subtype.comp B) + rfTotalSq (B-C)
```

- Checked inside [C26.rfSplitShort / sep](C26.lean#L22175) · `:= cfProjectionGap S (A (b i)) (C (b i)) (C (b i)).property`

## Theorem 37.11 · The minimum inside the sampled space.

For k smaller than the input dimension and any sampled space S there exists a rank at most k map into S whose lift minimizes squared Frobenius error among all maps of rank at most k taking values in S. The minimum equals the projection loss plus the squared singular tail of B. The dimension of S may be smaller than k.

Checked inline · 37. Return exactly k directions · PDF code p. 246 · EPUB c37.xhtml · [C26.rfBestInSpace](C26.lean#L22186)

```lean
theorem rfBestInSpace (S : Submodule ℝ Y) (A : X →ₗ[ℝ] Y)
    (k : Fin (Module.finrank ℝ X)) :
    let B := S.orthogonalProjectionOnto.toLinearMap.comp A
    ∃ C : X →ₗ[ℝ] S, Module.finrank ℝ (S.subtype.comp C).range ≤ k.val ∧
      rfTotalSq (A - S.subtype.comp C) =
        rfTotalSq (A - S.subtype.comp B) +
          ∑ i ∈ Finset.Ici k, B.singularValues i ^ 2 ∧
      ∀ D : X →ₗ[ℝ] Y, D.range ≤ S → Module.finrank ℝ D.range ≤ k.val →
        rfTotalSq (A - S.subtype.comp C) ≤ rfTotalSq (A-D)
```

- Checked inside [C26.rfBestInSpace / eq](C26.lean#L22201) · `: S.subtype.comp E = D`

## Corollary 37.12 · A sample narrower than the budget.

If S has dimension at most k, the projected map PA is admissible and optimal. No second singular value calculation is necessary.

Checked inline · 37. Return exactly k directions · PDF code p. 246 · EPUB c37.xhtml · [C26.rfShortSpace](C26.lean#L22214)

```lean
theorem rfShortSpace (S : Submodule ℝ Y) (A : X →ₗ[ℝ] Y)
    (k : Nat) (room : Module.finrank ℝ S ≤ k) :
    let B := S.orthogonalProjectionOnto.toLinearMap.comp A
    let P := S.subtype.comp B
    P.range ≤ S ∧ Module.finrank ℝ P.range ≤ k ∧
      ∀ D : X →ₗ[ℝ] Y, D.range ≤ S → rfTotalSq (A-P) ≤ rfTotalSq (A-D)
```

- Checked inside [C26.rfShortSpace / inside](C26.lean#L22221) · `: P.range ≤ S`
- Checked inside [C26.rfShortSpace / eq](C26.lean#L22227) · `: S.subtype.comp E = D`
- Checked inside [C26.rfShortSpace / split](C26.lean#L22228) · `:= (rfSplitShort S A E).2`

## Proposition 37.13 · Spend only the leading columns.

Write k = n + 1 and split an orthonormal input basis b into k leading and m trailing axes. Suppose the trailing images are pairwise orthogonal with squared lengths sᵢ². Let H be any right inverse of the leading sample block. There is a map of rank at most k taking values in the sampled span whose squared Frobenius error equals the sum of the sᵢ² plus the leakage from Chapter 33. In particular, no rank assumption on the trailing block is needed.

Checked inline · 37. Return exactly k directions · PDF code p. 246 · EPUB c37.xhtml · [C26.rfShortTrial](C26.lean#L22254)

```lean
theorem rfShortTrial (A : X →ₗ[ℝ] Y)
    (b : OrthonormalBasis (Fin (n+1) ⊕ Fin m) ℝ X)
    (s : Fin m → ℝ)
    (orth : ∀ i j, i ≠ j →
      ⟪A (b (Sum.inr i)),A (b (Sum.inr j))⟫_ℝ = 0)
    (size : ∀ i, ‖A (b (Sum.inr i))‖^2 = (s i)^2)
    (Ω : Fin l → X)
    (H : Fin (n+1) → EuclideanSpace ℝ (Fin l))
    (right : rfIsRight (rfBlocks b Ω).1 H) :
    ∃ D : X →ₗ[ℝ] Y, Module.finrank ℝ D.range ≤ n+1 ∧
      D.range ≤ Submodule.span ℝ (Set.range fun t => A (Ω t)) ∧
      rfTotalSq (A-D) = (∑ i, (s i)^2) + rfLeak s H (rfBlocks b Ω).2
```

- Checked inside [C26.rfShortTrial / axes](C26.lean#L22271) · `(i) : D (b i) = f i`
- Checked inside [C26.rfShortTrial / sub](C26.lean#L22272) · `: D.range ≤ Submodule.span ℝ (Set.range u)`
- Checked inside [C26.rfShortTrial / front](C26.lean#L22285) · `(j) : ‖(A-D) (b (Sum.inl j))‖^2 = ∑ i, (s i)^2 * ⟪H j,Z i⟫_ℝ^2`
- Checked inside [C26.rfShortTrial / back](C26.lean#L22292) · `(i) : ‖(A-D) (b (Sum.inr i))‖^2 = (s i)^2`

## Theorem 37.14 · Attainment for every budget.

The infimum is a minimum, including when k vanishes or exceeds the input dimension. It lies between zero and the squared Frobenius norm of A.

Checked inline · 37. Return exactly k directions · PDF code p. 247 · EPUB c37.xhtml · [C26.rfFitMinimum](C26.lean#L22326)

```lean
theorem rfFitMinimum (A : X →ₗ[ℝ] Y) (k : Nat) (S : Submodule ℝ Y) :
    (∃ D : X →ₗ[ℝ] Y, D.range ≤ S ∧ Module.finrank ℝ D.range ≤ k ∧
      rfTotalSq (A-D) = rfFitPrice A k S) ∧
    (∀ D : X →ₗ[ℝ] Y, D.range ≤ S → Module.finrank ℝ D.range ≤ k →
      rfFitPrice A k S ≤ rfTotalSq (A-D)) ∧
    0 ≤ rfFitPrice A k S ∧ rfFitPrice A k S ≤ rfTotalSq A
```

- Checked inside [C26.rfFitMinimum / att](C26.lean#L22332) · `: ∃ C : X →ₗ[ℝ] Y, C.range ≤ S ∧ Module.finrank ℝ C.range ≤ k ∧ ∀ D : X →ₗ[ℝ] Y, D.range ≤ S → Module.finrank ℝ D.range ≤ k → rfTotalSq (A-C) ≤ rfTotalSq (A-D)`
- Checked inside [C26.rfFitMinimum / eq](C26.lean#L22347) · `: S.subtype.comp E = D`
- Checked inside [C26.rfFitMinimum / split](C26.lean#L22348) · `:= (rfSplitShort S A E).2`
- Checked inside [C26.rfFitMinimum / eq](C26.lean#L22353) · `: rfFitPrice A k S = rfTotalSq (A-C)`

## Lemma 37.15 · Keep coefficients fixed when columns move.

Let z be a list of output vectors. Every map D into their span factors through the column map for z with a coefficient map of rank at most the rank of D. If we change z and keep this coefficient map, the new output map still meets the original rank budget and takes its values in the new span.

Checked inline · 37. Return exactly k directions · PDF code p. 248 · EPUB c37.xhtml · [C26.rfLiftFit](C26.lean#L22370)

```lean
omit [FiniteDimensional ℝ Y] in
theorem rfLiftFit (z : Fin l → Y) (D : X →ₗ[ℝ] Y)
    (sub : D.range ≤ Submodule.span ℝ (Set.range z)) :
    ∃ C : X →ₗ[ℝ] (Fin l → ℝ), (Fintype.linearCombination ℝ z).comp C = D ∧
      Module.finrank ℝ C.range ≤ Module.finrank ℝ D.range ∧
      ∀ w : Fin l → Y,
        let F := (Fintype.linearCombination ℝ w).comp C
        F.range ≤ Submodule.span ℝ (Set.range w) ∧
          Module.finrank ℝ F.range ≤ Module.finrank ℝ C.range
```

- Checked inside [C26.rfLiftFit / eq](C26.lean#L22386) · `: L.range.subtype.comp E = D`
- Checked inside [C26.rfLiftFit / same](C26.lean#L22387) · `: Module.finrank ℝ D.range = Module.finrank ℝ E.range`

## Theorem 37.16 · A measurable optimal value through rank changes.

For fixed A and k the minimum squared error in the span of a list z is upper semicontinuous in z. It is measurable for the Borel structure and integrable under any probability distribution of the list.

Checked inline · 37. Return exactly k directions · PDF code p. 248 · EPUB c37.xhtml · [C26.rfFitLaw](C26.lean#L22420)

```lean
theorem rfFitLaw [MeasurableSpace Y] [BorelSpace Y]
    (A : X →ₗ[ℝ] Y) (k : Nat) (μ : Measure (Fin l → Y))
    [IsProbabilityMeasure μ] :
    UpperSemicontinuous (rfColumnPrice A k (l := l)) ∧
    Measurable (rfColumnPrice A k (l := l)) ∧
    Integrable (rfColumnPrice A k) μ
```

- Checked inside [C26.rfFitLaw / up](C26.lean#L22426) · `: UpperSemicontinuous (rfColumnPrice A k (l`
- Checked inside [C26.rfFitLaw / cont](C26.lean#L22436) · `: Continuous cost`
- Checked inside [C26.rfFitLaw / price](C26.lean#L22438) · `(w) : cost w = ∑ i, ‖A (b i) - ∑ j, C (b i) j • w j‖^2`
- Checked inside [C26.rfFitLaw / low](C26.lean#L22446) · `: cost z < t`
- Checked inside [C26.rfFitLaw / mem](C26.lean#L22450) · `: cost ⁻¹' Set.Iio t ∈ nhds z`
- Checked inside [C26.rfFitLaw / bounds](C26.lean#L22462) · `:= (rfFitMinimum A k (Submodule.span ℝ (Set.range z))).2.2`

## Theorem 37.17 · An enlarged space and a fixed rank budget.

Split a fixed orthonormal basis into k = n + 1 leading vectors and m trailing vectors. Suppose the trailing images under A are pairwise orthogonal and have squared lengths sᵢ² with sum T. Draw k + p independent standard Gaussian input vectors, where p exceeds one. A measurable list W of output vectors may depend on all these draws. Assume its span almost surely contains the sampled images. The minimum squared Frobenius error at rank at most k inside this span is integrable. Its expectation is at most (1 + k/(p − 1))T.

Checked inline · 37. Return exactly k directions · PDF code p. 249 · EPUB c37.xhtml · [C26.rfGaussianFit](C26.lean#L22490)

```lean
theorem rfGaussianFit (A : X →ₗ[ℝ] Y)
    (b : OrthonormalBasis (Fin (n+1) ⊕ Fin m) ℝ X)
    (s : Fin m → ℝ)
    (orth : ∀ i j, i ≠ j →
      ⟪A (b (Sum.inr i)),A (b (Sum.inr j))⟫_ℝ = 0)
    (size : ∀ i, ‖A (b (Sum.inr i))‖^2 = (s i)^2)
    (p : Nat) (hp : 1 < p)
    (W : (Fin (n+1+p) → X) → Fin r → Y) (mw : Measurable W)
    (inside : ∀ᵐ Ω ∂Measure.pi (fun _ : Fin (n+1+p) => stdGaussian X),
      Submodule.span ℝ (Set.range fun t => A (Ω t)) ≤
        Submodule.span ℝ (Set.range (W Ω))) :
    let μ := Measure.pi fun _ : Fin (n+1+p) => stdGaussian X
    Integrable (rfColumnPrice A (n+1) ∘ W) μ ∧
    (∫ Ω, rfColumnPrice A (n+1) (W Ω) ∂μ) ≤
      (1+((n : ℝ)+1)/(p-1 : ℝ)) * (∑ i, (s i)^2)
```

- Checked inside [C26.rfGaussianFit / hi](C26.lean#L22508) · `:= (rfFitLaw A (n+1) (μ.map W)).2.2.comp_measurable mw`
- Checked inside [C26.rfGaussianFit / dim](C26.lean#L22517) · `: Module.finrank ℝ E = n+1+p`
- Checked inside [C26.rfGaussianFit / joint](C26.lean#L22518) · `: MeasurePreserving U μ (ν.prod ξ)`
- Checked inside [C26.rfGaussianFit / leading](C26.lean#L22519) · `: MeasurePreserving (fun Ω => (U Ω).1) μ ν`
- Checked inside [C26.rfGaussianFit / right](C26.lean#L22521) · `: ∀ᵐ Ω ∂μ, rfIsRight (U Ω).1 (rfInverse (U Ω).1)`
- Checked inside [C26.rfGaussianFit / mean](C26.lean#L22525) · `:= rfLeakLaw s n p dim`
- Checked inside [C26.rfGaussianFit / hd](C26.lean#L22526) · `: Integrable D (ν.prod ξ)`
- Checked inside [C26.rfGaussianFit / pull](C26.lean#L22527) · `: Integrable (D ∘ U) μ`
- Checked inside [C26.rfGaussianFit / bound](C26.lean#L22529) · `: ∀ᵐ Ω ∂μ, rfColumnPrice A (n+1) (W Ω) ≤ T + (D ∘ U) Ω`
- Checked inside [C26.rfGaussianFit / hc](C26.lean#L22535) · `: Integrable (fun _ => T) μ`

## Exercise 37.18 · ★★ · Return only k directions.

Deduce the estimate of Theorem 37.17 for the space spanned by the sampled images themselves. Justify why no condition on their linear independence occurs.

Checked inline · 37. Return exactly k directions · PDF code p. 249 · EPUB c37.xhtml · [C26.rfGaussianShort](C26.lean#L22552)

```lean
theorem rfGaussianShort (A : X →ₗ[ℝ] Y)
    (b : OrthonormalBasis (Fin (n+1) ⊕ Fin m) ℝ X)
    (s : Fin m → ℝ)
    (orth : ∀ i j, i ≠ j →
      ⟪A (b (Sum.inr i)),A (b (Sum.inr j))⟫_ℝ = 0)
    (size : ∀ i, ‖A (b (Sum.inr i))‖^2 = (s i)^2)
    (p : Nat) (hp : 1 < p) :
    let μ := Measure.pi fun _ : Fin (n+1+p) => stdGaussian X
    let W := fun Ω : Fin (n+1+p) → X => fun t => A (Ω t)
    Integrable (rfColumnPrice A (n+1) ∘ W) μ ∧
    (∫ Ω, rfColumnPrice A (n+1) (W Ω) ∂μ) ≤
      (1+((n : ℝ)+1)/(p-1 : ℝ)) * (∑ i, (s i)^2)
```

- Checked inside [C26.rfGaussianShort / mw](C26.lean#L22565) · `: Measurable W`

## Lemma 38.1 · The misplaced mass.

Express all weights in units of a common denominator. When the leading captured mass and the trailing mass sum to the prescribed total, the missing leading mass equals the trailing mass.

Checked inline · 38. Principal components and ambiguous directions · PDF code p. 250 · EPUB c38.xhtml · [C26.rfMissMass](C26.lean#L22600)

```lean
theorem rfMissMass (total hit outside : Nat)
    (h : hit+outside = total) : rfMassGap total hit = outside
```


## Theorem 38.2 · The gap inequality.

Suppose the missed leading energy is at least λ times m and the captured trailing energy is at most ν times m. Then the positive difference of these energies is at least (λ−ν)m when λ ≥ ν.

Checked inline · 38. Principal components and ambiguous directions · PDF code p. 250 · EPUB c38.xhtml · [C26.rfGap](C26.lean#L22612)

```lean
theorem rfGap (a b m hi lo : Nat)
    (x : hi*m ≤ a) (y : b ≤ lo*m) : (hi-lo)*m ≤ a-b
```


## Exercise 38.3 · Orthogonal answers. ★★★

Take squared singular values 10001 and 10000. Compare the two coordinate lines as candidates for one principal component. Determine their relative squared reconstruction error and explain equality in the gap inequality.

Checked inline · 38. Principal components and ambiguous directions · PDF code p. 250 · EPUB c38.xhtml · [C26.rfNearTie](C26.lean#L22629)

```lean
theorem rfNearTie :
    10001*10000 = (10000+1)*10000 ∧
    (10001-10000)*1 = 1
```


## Exercise 38.4 · A centered scalar stream. ★★

Two batches have sizes two and three with respective means one and six. Each batch is constant. Compute the sum of squared deviations about the global mean and explain the error of adding just the within-batch deviations.

Checked inline · 38. Principal components and ambiguous directions · PDF code p. 250 · EPUB c38.xhtml · [C26.rfCenters](C26.lean#L22643)

```lean
theorem rfCenters :
    2*1+3*6 = (2+3)*4 ∧ 2*(4-1)^2+3*(6-4)^2 = 30
```


## Counterexample 39.1 · Symmetry without positivity.

Use the matrix with every entry one in dimension two, and let P project onto the first coordinate. The symmetrized left projection has a negative quadratic form.

Checked inline · 39. A positive approximation from one block of columns · PDF code p. 251 · EPUB c39.xhtml · [C26.rfSymFailure](C26.lean#L22678)

```lean
theorem rfSymFailure :
    (1+(-2) : Int)^2 = 1 ∧ rfSymForm 1 1 1 (-2) = -2
```


## Exercise 39.2 · An interval of completions. ★★

The first column is (4,6). If a positive semidefinite completion has trace at most seventeen, determine every allowed second diagonal value. What if the trace bound is removed?

Checked inline · 39. A positive approximation from one block of columns · PDF code p. 252 · EPUB c39.xhtml · [C26.rfCompletion](C26.lean#L22702)

```lean
theorem rfCompletion (c : Int) :
    4*c ≥ 6^2 ∧ 4+c ≤ 17 ↔ 9 ≤ c ∧ c ≤ 13
```


## Lemma 39.3 · Zero pivot.

A positive semidefinite two by two matrix with zero first diagonal must have zero off-diagonal entry. Verify the determinant implication for integer entries.

Checked inline · 39. A positive approximation from one block of columns · PDF code p. 252 · EPUB c39.xhtml · [C26.rfZeroPivot](C26.lean#L22713)

```lean
theorem rfZeroPivot (b c : Int) (h : 0*c-b*b ≥ 0) : b = 0
```

- Checked inside [C26.rfZeroPivot / he](C26.lean#L22714) · `: b*b = 0`
- Checked inside [C26.rfZeroPivot / hs](C26.lean#L22715) · `: 0 ≤ b*b`
- Checked inside [C26.rfZeroPivot / u](C26.lean#L22718) · `: 0 ≤ -b`

## Exercise 39.4 · A redundant query. ★★★

For the matrix with first column (4,6) and second diagonal thirteen, compare the Nyström answer from querying the first coordinate once with that from querying it twice. Why would using an ordinary inverse in the second calculation fail?

Checked inline · 39. A positive approximation from one block of columns · PDF code p. 252 · EPUB c39.xhtml · [C26.rfDuplicate](C26.lean#L22733)

```lean
theorem rfDuplicate :
    (4*4-4*4 : Int) = 0 ∧ 4*9 = 6^2 ∧ 4*13 > 6^2
```


## Proposition 40.1 · One loss in two languages.

Let E be the total energy of S, equal to the trace of A. Suppose e plus the retained singular energy of PS equals E and the retained energy equals the trace m of Nₖ. Then e is the trace deficit of Nₖ.

Checked inline · 40. A fixed rank trace guarantee · PDF code p. 253 · EPUB c40.xhtml · [C26.rfTraceBridge](C26.lean#L22784)

```lean
theorem rfTraceBridge (E kept m e : Nat) (h : e+kept = E)
    (g : kept = m) : rfDiscard E m = e
```


## Exercise 40.2 · A trace deficit can vanish in the wrong order. ★★★

Give two positive diagonal matrices of trace six whose difference has trace norm eight. Explain which assumption in the trace argument fails.

Checked inline · 40. A fixed rank trace guarantee · PDF code p. 254 · EPUB c40.xhtml · [C26.rfWrongOrder](C26.lean#L22798)

```lean
theorem rfWrongOrder :
    (5+1 : Int) = 1+5 ∧
    (5-1 : Int).natAbs + (1-5 : Int).natAbs = 8
```


## Lemma 40.3 · A robust decision.

If the true trace is at most U and the retained trace at least L, then U ≤ L+b certifies that the true nonnegative deficit is at most b.

Checked inline · 40. A fixed rank trace guarantee · PDF code p. 254 · EPUB c40.xhtml · [C26.rfTraceBox](C26.lean#L22815)

```lean
theorem rfTraceBox (E m U L b : Nat)
    (h : E ≤ U) (g : L ≤ m) (j : U ≤ L+b) :
    rfDiscard E m ≤ b
```


## Exercise 40.4 · Choose rank with rounding uncertainty. ★★

The measured total is 1000 with absolute uncertainty two. Three retained eigenvalues sum to 970 with absolute uncertainty three on the sum. A fourth is measured as eight with uncertainty one. Which ranks can be certified against a budget of thirty using just these intervals?

Checked inline · 40. A fixed rank trace guarantee · PDF code p. 254 · EPUB c40.xhtml · [C26.rfTraceRounding](C26.lean#L22830)

```lean
theorem rfTraceRounding :
    1002-967 = 35 ∧ 30 < 1002-967 ∧
    1002-(967+7) = 28 ∧ 1002-(967+7) ≤ 30
```


## Theorem 41.1 · A cleared quotient bound.

Let m be the denominator and a the residual quadratic form. If m ≥ λt and a ≤ et for a common squared length t, then λ(m+a) ≤ (λ+e)m.

Checked inline · 41. A shifted solve with a positive sketch · PDF code p. 255 · EPUB c41.xhtml · [C26.rfShifted](C26.lean#L22860)

```lean
theorem rfShifted (m a l t e : Nat) (h : l*t ≤ m)
    (g : a ≤ e*t) : l*rfQuotNum m a ≤ (l+e)*m
```


## Exercise 41.2 · A convergence certificate. ★★

Let e ≤ 3λ and λ positive. Assume the initial error norm is positive. Show that the energy error bound after seven steps is less than one thousandth of the initial norm.

Checked inline · 41. A shifted solve with a positive sketch · PDF code p. 256 · EPUB c41.xhtml · [C26.rfSevenSteps](C26.lean#L22884)

```lean
theorem rfSevenSteps (e l : Nat) (h : e ≤ 3*l) :
    l+e ≤ 4*l ∧ 2*1000 < (3 : Nat)^7
```


## Lemma 41.3 · The tail can be large in trace.

For m equal omitted eigenvalues λ, the trace certificate would give condition bound 1+m, while the spectral certificate gives two for m positive and λ positive.

Checked inline · 41. A shifted solve with a positive sketch · PDF code p. 256 · EPUB c41.xhtml · [C26.rfFlatShift](C26.lean#L22897)

```lean
theorem rfFlatShift (m l : Nat) :
    l+m*l = (1+m)*l ∧ l+l = 2*l
```


## Exercise 41.4 · A failure of a one-sided test. ★★★

Let A be zero and choose a candidate N diagonal with entries nine and zero. Take λ equal to one. Compute the preconditioned eigenvalues. What would go wrong with testing only the largest eigenvalue of A−N against zero?

Checked inline · 41. A shifted solve with a positive sketch · PDF code p. 256 · EPUB c41.xhtml · [C26.rfOverestimate](C26.lean#L22911)

```lean
theorem rfOverestimate :
    max (-9 : Int) 0 = 0 ∧ (9+1 : Nat) = 10*(0+1) ∧
    (1 : Nat) < 9+1
```


## Lemma 42.1 · A useful cancellation.

The numerator of the coefficient inflation factor over the denominator s−r−1 equals s−1 for every admissible r.

Checked inline · 42. Recovering coefficients in one pass · PDF code p. 257 · EPUB c42.xhtml · [C26.rfFactor](C26.lean#L22947)

```lean
theorem rfFactor (s r : Nat) (h : r+2 ≤ s) :
    rfExtra s r + r = s-1 ∧ 0 < rfExtra s r
```


## Proposition 42.2 · Uniform control over random rank.

Suppose r ≤ ℓ and ℓ+2 ≤ s. For every nonnegative target numerator t the comparison t/(s−r−1) ≤ t/(s−ℓ−1) follows by clearing the two positive denominators.

Checked inline · 42. Recovering coefficients in one pass · PDF code p. 258 · EPUB c42.xhtml · [C26.rfRankMonotone](C26.lean#L22972)

```lean
theorem rfRankMonotone (r l s t : Nat)
    (a : r ≤ l) (b : l+2 ≤ s) :
    0 < rfExtra s l ∧ t*rfExtra s l ≤ t*rfExtra s r
```


## Exercise 42.3 · Allocate a square budget. ★★

For k = 8 and ℓ+s = 64, compare ℓ equal to 12, 16 and 24 using the displayed product estimate. Which candidate wins?

Checked inline · 42. Recovering coefficients in one pass · PDF code p. 258 · EPUB c42.xhtml · [C26.rfAllocation](C26.lean#L22989)

```lean
theorem rfAllocation :
    47*15*(39*3) < 51*11*(31*7) ∧
    47*15*(15*15) < 39*23*(31*7)
```


## Exercise 42.4 · A reused observation can be blind. ★★

Let a row measurement select the second coordinate of a two-dimensional vector and suppose the chosen basis consists of the first coordinate vector. Show that this measurement cannot recover its coefficient, even for an exactly represented vector.

Checked inline · 42. Recovering coefficients in one pass · PDF code p. 258 · EPUB c42.xhtml · [C26.rfBlind](C26.lean#L23019)

```lean
theorem rfBlind :
    let observe := fun p : Int × Int => p.2
    ∀ a b : Int, a ≠ b →
      observe (a,0) = observe (b,0) ∧
      ((a,0) : Int × Int) ≠ (b,0)
```


## Lemma 43.1 · Which block is counted twice?

The sum of the two one-sided omitted energies exceeds the ideal two-sided residual by exactly the energy of the block outside both spaces.

Checked inline · 43. Two subspaces and a streaming core · PDF code p. 259 · EPUB c43.xhtml · [C26.rfBothSides](C26.lean#L23056)

```lean
theorem rfBothSides (c d e : Nat) :
    (d+e)+(c+e) = rfBlockLoss c d e + e
```


## Proposition 43.2 · A safe core size.

Suppose each second moment factor is at most one. Write them as x/u and y/v with positive denominators. After clearing uv, the expected extra core error is at most the exact-core error.

Checked inline · 43. Two subspaces and a streaming core · PDF code p. 260 · EPUB c43.xhtml · [C26.rfCore](C26.lean#L23077)

```lean
theorem rfCore (x y u v c d e : Nat) (h : x ≤ u) (g : y ≤ v) :
    u*y*c+x*v*d+x*y*e ≤ u*v*rfBlockLoss c d e
```


## Exercise 43.3 · Center without division. ★★

A linear measurement gives value z on the raw data and u on the outer product of the all-ones vector with the sum of the rows. If z₁,z₂ and u₁,u₂ are additive contributions, show how to form the measurement of n times the centered matrix.

Checked inline · 43. Two subspaces and a streaming core · PDF code p. 260 · EPUB c43.xhtml · [C26.rfMergedCenter](C26.lean#L23101)

```lean
theorem rfMergedCenter (n x y u v : Int) :
    n*(x+y)-(u+v) = (n*x-u)+(n*y-v)
```


## Exercise 43.4 · A mixed term matters. ★★★

Suppose both factors α and β equal two and the entire omitted energy lies in E. Compare the expected squared error factor against the ideal core with the factor one would obtain by considering only the LD and CRᵀ terms.

Checked inline · 43. Two subspaces and a streaming core · PDF code p. 260 · EPUB c43.xhtml · [C26.rfCoupled](C26.lean#L23115)

```lean
theorem rfCoupled (e : Nat) (h : 0 < e) :
    (1+2*2)*e = 5*e ∧ e < (1+2*2)*e
```


## Lemma 44.1 · An integer budget for the maximum test.

With α equal to ten and three independent probes, the miss probability bound is one in a thousand. Doubling the number of independent probes squares the bound.

Checked inline · 44. Measure a residual with fresh randomness · PDF code p. 261 · EPUB c44.xhtml · [C26.rfMissBudget](C26.lean#L23156)

```lean
theorem rfMissBudget (a m : Nat) :
    rfMisses 10 3 = 1000 ∧
    rfMisses a (m+m) = rfMisses a m * rfMisses a m
```


## Exercise 44.2 · A two-coordinate warning. ★★

Let an observation use just the first coordinate vector. Give a projection that passes the observation perfectly and fails on the second coordinate vector. Verify that its residual is idempotent on every integer pair.

Checked inline · 44. Measure a residual with fresh randomness · PDF code p. 262 · EPUB c44.xhtml · [C26.rfUnseen](C26.lean#L23179)

```lean
theorem rfUnseen (p : Int × Int) :
    rfOutside (1,0) = (0,0) ∧ rfOutside (0,1) = (0,1) ∧
    rfOutside (rfOutside p) = rfOutside p
```


## Proposition 44.3 · Equal weights reduce relative variance.

For r equal nonzero squared singular values a, the effective count is r. Verify the identity after clearing the sum of their squares.

Checked inline · 44. Measure a residual with fresh randomness · PDF code p. 262 · EPUB c44.xhtml · [C26.rfEffective](C26.lean#L23198)

```lean
theorem rfEffective (r a : Nat) :
    (r*a)*(r*a) = r*(r*(a*a))
```


## Exercise 44.4 · A variance budget. ★★

For r₂ at least ten, how many probes suffice by Chebyshev's inequality to make a relative error of at least one fifth have probability at most one tenth? Give the least count justified by this particular comparison.

Checked inline · 44. Measure a residual with fresh randomness · PDF code p. 262 · EPUB c44.xhtml · [C26.rfVarianceBudget](C26.lean#L23211)

```lean
theorem rfVarianceBudget (m : Nat) :
    2*25*10 ≤ 10*m ↔ 50 ≤ m
```


## Proposition 45.1 · Simultaneous budget.

If each candidate has a miss allowance at most a in units of a common probability denominator, the sum of the allowances is at most the number of candidates times a.

Checked inline · 45. Stopping on evidence · PDF code p. 263 · EPUB c45.xhtml · [C26.rfMenu](C26.lean#L23244)

```lean
theorem rfMenu (events : List Nat) (a : Nat)
    (h : ∀ x ∈ events, x ≤ a) :
    rfCap events ≤ events.length*a
```

- Checked inside [C26.rfMenu / hx](C26.lean#L23251) · `:= h x (by simp)`
- Checked inside [C26.rfMenu / ht](C26.lean#L23252) · `:= ih (by intro y hy exact h y (by simp [hy]))`

## Lemma 45.2 · Spending half the remainder.

In integer units choose a starting budget and let a round consume at most half of what is left. Define the next remainder by subtraction. Then accumulated spending plus the remainder stays equal to the initial amount and the next allowance fits.

Checked inline · 45. Stopping on evidence · PDF code p. 263 · EPUB c45.xhtml · [C26.rfReserve](C26.lean#L23270)

```lean
theorem rfReserve (total spent left take : Nat)
    (e : spent+left = total) (h : 2*take ≤ left) :
    spent+take+(left-take) = total ∧ take ≤ left-take
```


## Exercise 45.3 · A fixed menu with a shared batch. ★★

Budget a miss probability of at most one in ten thousand over 32 preselected candidates with α equal to ten. Find the smallest certified common batch size.

Checked inline · 45. Stopping on evidence · PDF code p. 264 · EPUB c45.xhtml · [C26.rfSharedBatch](C26.lean#L23284)

```lean
theorem rfSharedBatch :
    10^5 < 32*10000 ∧ 32*10000 ≤ 10^6
```


## Exercise 45.4 · A conservative stopping rule. ★★

A positive residual has trace bounded above by twelve, and a solver uses a shift of two. A fresh spectral test supplies an upper bound five on an event of the stated confidence. Compare the two upper bounds on condition number. May the solver certify a target of four on that event?

Checked inline · 45. Stopping on evidence · PDF code p. 264 · EPUB c45.xhtml · [C26.rfCertifiedShift](C26.lean#L23306)

```lean
theorem rfCertifiedShift :
    2+12 = 7*2 ∧ 2+5 < 4*2 ∧ 2+12 > 4*2
```


## Theorem 46.1 · An unbiased square.

For an arbitrary integral symmetric two by two matrix, the sum of the four sign measurements equals four times the trace.

Checked inline · 46. A trace from a quadratic form · PDF code p. 265 · EPUB c46.xhtml · [C26.trFour](C26.lean#L23346)

```lean
theorem trFour (a b d : Int) :
    trProbe a b d 1 1 + trProbe a b d 1 (-1) +
    trProbe a b d (-1) 1 + trProbe a b d (-1) (-1) =
      4*(a+d)
```


## Exercise 46.2 · The two samplers trade places. ★★

Compare the sign and coordinate estimators on the two matrices with diagonal pairs (2,0) and (1,1), with respective off-diagonal entries zero and one. Which is exact in each case?

Checked inline · 46. A trace from a quadratic form · PDF code p. 265 · EPUB c46.xhtml · [C26.trTrade](C26.lean#L23364)

```lean
theorem trTrade :
    trProbe 2 0 0 1 1 = 2 ∧ trProbe 2 0 0 1 (-1) = 2 ∧
    trProbe 1 1 1 1 1 = 4 ∧ trProbe 1 1 1 1 (-1) = 0 ∧
    (2*2,2*0) ≠ (2*1,2*1)
```


## Lemma 46.3 · A blind probe.

Take the two-dimensional sign vector (1,1). The integer matrix equal to twice the complementary projector gives a zero measurement on that vector and four on the orthogonal sign vector.

Checked inline · 46. A trace from a quadratic form · PDF code p. 266 · EPUB c46.xhtml · [C26.trBlind](C26.lean#L23380)

```lean
theorem trBlind :
    trProbe 1 (-1) 1 1 1 = 0 ∧
    trProbe 1 (-1) 1 1 (-1) = 4
```


## Exercise 46.4 · A nonsymmetric input. ★★★

Which portion of a real square matrix is visible in a quadratic measurement? Explain why estimating the trace of a nonsymmetric matrix is still possible.

Checked inline · 46. A trace from a quadratic form · PDF code p. 266 · EPUB c46.xhtml · [C26.trSkew](C26.lean#L23396)

```lean
theorem trSkew (b x y : Int) : b*x*y - b*y*x = 0
```


## Proposition 46.5 · A dependent isotropic probe.

In a nonempty finite coordinate set of size n, select i uniformly. Let the ith probe have entry √n at i and zero elsewhere. Its mean outer product is the identity. Its quadratic reading on a real square matrix A is n times the selected diagonal entry, and the mean reading is the trace.

Checked inline · 46. A trace from a quadratic form · PDF code p. 266 · EPUB c46.xhtml · [C26.trAxisCensus](C26.lean#L23419)

```lean
theorem trAxisCensus [Nonempty ι] (A : ι → ι → ℝ) :
    let n := (Fintype.card ι : ℝ)
    let z := trAxisSample (ι := ι)
    let q := fun i => ∑ j, ∑ k, z i j * A j k * z i k
    (∀ a b, (∑ i, z i a * z i b) / n = if a = b then 1 else 0) ∧
    (∀ i, q i = n * A i i) ∧ (∑ i, q i) / n = ∑ i, A i i
```

- Checked inside [C26.trAxisCensus / pos](C26.lean#L23426) · `: 0 < n`
- Checked inside [C26.trAxisCensus / sq](C26.lean#L23427) · `: Real.sqrt n * Real.sqrt n = n`
- Checked inside [C26.trAxisCensus / one](C26.lean#L23429) · `(i) : q i = n * A i i`

## Theorem 46.6 · A variance formula from the diagonal.

The variance of the coordinate reading is n times the sum of the squared diagonal entries less the square of the trace. In particular every matrix with the same diagonal has the same coordinate variance.

Checked inline · 46. A trace from a quadratic form · PDF code p. 267 · EPUB c46.xhtml · [C26.trAxisSpread](C26.lean#L23455)

```lean
theorem trAxisSpread [Nonempty ι] (A : ι → ι → ℝ) :
    let n := (Fintype.card ι : ℝ)
    let T := ∑ i, A i i
    let q := fun i => ∑ j, ∑ k, trAxisSample i j * A j k * trAxisSample i k
    (∑ i, (q i - T)^2) / n = n * (∑ i, (A i i)^2) - T^2
```

- Checked inside [C26.trAxisSpread / pos](C26.lean#L23461) · `: 0 < n`
- Checked inside [C26.trAxisSpread / term](C26.lean#L23462) · `(i : ι) : (q i - T)^2 = n^2 * (A i i)^2 - (2*n*T) * A i i + T^2`
- Checked inside [C26.trAxisSpread / readout](C26.lean#L23464) · `: q i = n * A i i`

## Exercise 46.7 · When almost every observation vanishes. ★★

Suppose a single diagonal entry at j is b and all other diagonal entries vanish. The off-diagonal entries are arbitrary. Determine the readings and their variance for any nonempty dimension, including dimension one.

Checked inline · 46. A trace from a quadratic form · PDF code p. 267 · EPUB c46.xhtml · [C26.trAxisNeedle](C26.lean#L23484)

```lean
theorem trAxisNeedle [Nonempty ι] (A : ι → ι → ℝ) (j : ι) (b : ℝ)
    (diag : ∀ i, A i i = if i = j then b else 0) :
    let n := (Fintype.card ι : ℝ)
    let q := fun i => ∑ a, ∑ c, trAxisSample i a * A a c * trAxisSample i c
    (∀ i, q i = if i = j then n*b else 0) ∧
    (∑ i, q i) / n = b ∧ (∑ i, (q i - b)^2) / n = (n-1)*b^2
```

- Checked inside [C26.trAxisNeedle / diagSum](C26.lean#L23491) · `: ∑ i, A i i = b`
- Checked inside [C26.trAxisNeedle / squares](C26.lean#L23492) · `: ∑ i, (A i i)^2 = b^2`
- Checked inside [C26.trAxisNeedle / readout](C26.lean#L23495) · `: q i = n * A i i`
- Checked inside [C26.trAxisNeedle / h](C26.lean#L23497) · `:= trAxisSpread A`

## Counterexample 46.8 · A whole missing trace.

In any positive dimension n fix a vector z with every coordinate equal to one or minus one. Put P = zzᵀ/n and B = I−P. Then P is symmetric and idempotent. The complementary matrix B kills z, so the reused sign has reading zero. Yet the trace of B is n−1. For n greater than one the two quantities differ for every possible initial sign vector.

Checked inline · 46. A trace from a quadratic form · PDF code p. 268 · EPUB c46.xhtml · [C26.trFittedBlind](C26.lean#L23519)

```lean
theorem trFittedBlind [Nonempty ι] (z : ι → ℝ) (hz : ∀ i, (z i)^2 = 1) :
    let n := (Fintype.card ι : ℝ)
    let P := fun i j => z i * z j / n
    let B := trFittedSign z
    (∀ i j, P i j = P j i) ∧
    (∀ i k, (∑ j, P i j * P j k) = P i k) ∧
    (∀ i, (∑ j, B i j * z j) = 0) ∧
    (∑ i, z i * (∑ j, B i j * z j)) = 0 ∧
    (∑ i, B i i) = n - 1
```

- Checked inside [C26.trFittedBlind / pos](C26.lean#L23529) · `: 0 < n`
- Checked inside [C26.trFittedBlind / kill](C26.lean#L23530) · `(i) : (∑ j, B i j * z j) = 0`
- Checked inside [C26.trFittedBlind / term](C26.lean#L23531) · `(j) : B i j * z j = (if i = j then z j else 0) - z i / n`
- Checked inside [C26.trFittedBlind / reduce](C26.lean#L23545) · `(j) : P i j * P j k = (z i * z k / n) / n`
- Checked inside [C26.trFittedBlind / entry](C26.lean#L23555) · `(i) : B i i = 1 - 1 / n`

## Exercise 46.9 · Which part of freshness is needed? ★★★

Keep the observed sign vector z fixed. Let a second probe w be drawn from a finite law with weights p. Assume that after observing z the second moments of w are still the identity. Show that its conditional mean reading on B is n−1. Would a statement about the marginal distribution alone justify this step?

Checked inline · 46. A trace from a quadratic form · PDF code p. 268 · EPUB c46.xhtml · [C26.trFittedFresh](C26.lean#L23572)

```lean
theorem trFittedFresh [Nonempty ι] (z : ι → ℝ) (hz : ∀ i, (z i)^2 = 1)
    {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (w : Ω → ι → ℝ)
    (after : ∀ i j, (∑ a, p a * w a i * w a j) =
      if i = j then 1 else 0) :
    (∑ a, p a * (∑ i, w a i * (∑ j, trFittedSign z i j * w a j))) =
      (Fintype.card ι : ℝ) - 1
```

- Checked inside [C26.trFittedFresh / term](C26.lean#L23584) · `(j) : (∑ a, p a * (w a i * (trFittedSign z i j * w a j))) = trFittedSign z i j * (if i = j then 1 else 0)`

## Lemma 47.1 · Three correlated characters.

On three independent signs, multiply the vector by its first sign to fix that coordinate at one. For off-diagonal entries a,b,c the four remaining errors have sum zero.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 269 · EPUB c47.xhtml · [C26.trThree](C26.lean#L23618)

```lean
theorem trThree (a b c : Int) :
    trErr3 a b c 1 1 + trErr3 a b c 1 (-1) +
      trErr3 a b c (-1) 1 + trErr3 a b c (-1) (-1) = 0
```


## Exercise 47.2 · The cost of a missing fourth moment. ★★★

Compute the variance for this matrix under fully independent signs and under the constrained signs.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 269 · EPUB c47.xhtml · [C26.trFourth](C26.lean#L23635)

```lean
theorem trFourth :
    (4 : Int)^2 + 0^2 + 0^2 + (-4)^2 = 4*8 ∧
    (4 : Int)^2 + (-4)^2 = 2*16
```


## Proposition 47.3 · A spectral budget.

For a finite list of nonnegative integer eigenvalue units, the sum of squares is bounded by the square of the sum.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 269 · EPUB c47.xhtml · [C26.trPositive](C26.lean#L23659)

```lean
theorem trPositive (xs : List Nat) : trMass xs ≤ xs.sum*xs.sum
```


## Exercise 47.4 · An ill-conditioned question. ★★

For a symmetric matrix with zero diagonal and off-diagonal k, compare the trace and the error of a single sign measurement. Can a fixed relative tolerance express the typical uncertainty?

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 270 · EPUB c47.xhtml · [C26.trZeroMean](C26.lean#L23675)

```lean
theorem trZeroMean (k : Int) :
    trProbe 0 k 0 1 1 = 2*k ∧ trProbe 0 k 0 1 (-1) = -2*k
```


## Lemma 47.5 · Counting the fibres.

Under the uniform law on triples of signs, reduction by the first sign gives each pair probability one quarter. Its two coordinates and their product give the three original pair products.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 270 · EPUB c47.xhtml · [C26.trReduction](C26.lean#L23691)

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

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 270 · EPUB c47.xhtml · [C26.trPairVariance](C26.lean#L23712)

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

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 270 · EPUB c47.xhtml · [C26.trZeroRelative](C26.lean#L23732)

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

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 271 · EPUB c47.xhtml · [C26.trToggleRules](C26.lean#L23765)

```lean
theorem trToggleRules (k : ι) (z : ι → Bool) :
    trToggle k (trToggle k z) = z ∧
    trCoordinate (trToggle k z) k = -trCoordinate z k ∧
    (∀ i, i ≠ k →
      trCoordinate (trToggle k z) i = trCoordinate z i) ∧
    ∀ p : ι × ι, (trCharacter z p)^2 = 1
```

- Checked inside [C26.trToggleRules / unit](C26.lean#L23777) · `(i : ι) : (trCoordinate z i)^2 = 1`

## Lemma 47.9 · Choosing the unpaired endpoint.

Given two distinct increasing pairs, there is a coordinate whose flip negates their character product at every vertex.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 271 · EPUB c47.xhtml · [C26.trOddEndpoint](C26.lean#L23789)

```lean
theorem trOddEndpoint (p q : ι × ι) (hp : p.1 < p.2)
    (hq : q.1 < q.2) (hne : p ≠ q) :
    ∃ k, ∀ z : ι → Bool,
      trCharacter (trToggle k z) p *
        trCharacter (trToggle k z) q =
      -(trCharacter z p * trCharacter z q)
```

- Checked inside [C26.trOddEndpoint / d](C26.lean#L23800) · `: q.2 ≠ p.2`
- Checked inside [C26.trOddEndpoint / l](C26.lean#L23801) · `: q.1 < p.2`

## Lemma 47.10 · Cancellation on the cube.

If flipping a fixed coordinate changes the sign of a real function at every vertex of the sign cube, its sum over the cube is zero.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 271 · EPUB c47.xhtml · [C26.trCancelFlip](C26.lean#L23820)

```lean
theorem trCancelFlip (k : ι) (f : (ι → Bool) → ℝ)
    (odd : ∀ z, f (trToggle k z) = -f z) :
    ∑ z, f z = 0
```

- Checked inside [C26.trCancelFlip / inv](C26.lean#L23823) · `: Function.Involutive (trToggle k)`
- Checked inside [C26.trCancelFlip / h](C26.lean#L23827) · `: (∑ z, f (trToggle k z)) = ∑ z, f z`

## Theorem 47.11 · Orthogonality with a common scale.

Each increasing pair has character sum zero. The sum of the product of the characters of two increasing pairs is zero for distinct pairs and is the size of the cube for equal pairs.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 271 · EPUB c47.xhtml · [C26.trCubeOrthogonal](C26.lean#L23839)

```lean
theorem trCubeOrthogonal (p q : ι × ι) (hp : p.1 < p.2)
    (hq : q.1 < q.2) :
    (∑ z : ι → Bool, trCharacter z p) = 0 ∧
    (∑ z : ι → Bool, trCharacter z p * trCharacter z q) =
      if p = q then (Fintype.card (ι → Bool) : ℝ) else 0
```

- Checked inside [C26.trCubeOrthogonal / one](C26.lean#L23852) · `(z : ι → Bool) : trCharacter z p * trCharacter z p = 1`

## Proposition 47.12 · No drift from the off-diagonal.

The sum over the sign cube of the weighted character sum is zero.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 272 · EPUB c47.xhtml · [C26.trNoDrift](C26.lean#L23879)

```lean
theorem trNoDrift (S : Finset (ι × ι)) (a : ι × ι → ℝ)
    (ord : ∀ p ∈ S, p.1 < p.2) :
    (∑ z : ι → Bool, ∑ p ∈ S, a p * trCharacter z p) = 0
```

- Checked inside [C26.trNoDrift / h](C26.lean#L23884) · `:= (trCubeOrthogonal p p (ord p hp) (ord p hp)).1`

## Theorem 47.13 · Summing the cross terms.

For the same weights and pairs, the sum of the squares of the weighted character sum over all vertices is the size of the cube times the sum of the squared weights.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 272 · EPUB c47.xhtml · [C26.trCubeEnergy](C26.lean#L23894)

```lean
theorem trCubeEnergy (S : Finset (ι × ι)) (a : ι × ι → ℝ)
    (ord : ∀ p ∈ S, p.1 < p.2) :
    (∑ z : ι → Bool, (∑ p ∈ S, a p * trCharacter z p)^2) =
      (Fintype.card (ι → Bool) : ℝ) * ∑ p ∈ S, (a p)^2
```

- Checked inside [C26.trCubeEnergy / pair](C26.lean#L23900) · `(p : ι × ι) (hp : p ∈ S) (q : ι × ι) (hq : q ∈ S) : (∑ z, f z p * f z q) = if p = q then N * (a p)^2 else 0`
- Checked inside [C26.trCubeEnergy / row](C26.lean#L23912) · `(p : ι × ι) (hp : p ∈ S) : (∑ z, f z p * ∑ q ∈ S, f z q) = N * (a p)^2`

## Lemma 47.14 · Summing a symmetric table.

The sum of all entries of a real symmetric table equals its diagonal sum plus twice the sum over the strictly upper triangle.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 272 · EPUB c47.xhtml · [C26.trSplitTable](C26.lean#L23945)

```lean
theorem trSplitTable (A : ι → ι → ℝ)
    (sym : ∀ i j, A i j = A j i) :
    (∑ i, ∑ j, A i j) = (∑ i, A i i) +
      2 * ∑ p ∈ trUpper ι, A p.1 p.2
```

- Checked inside [C26.trSplitTable / split](C26.lean#L23950) · `(i j : ι) : A i j = (if i = j then A i i else 0) + t i j + t j i`
- Checked inside [C26.trSplitTable / upper](C26.lean#L23958) · `: (∑ p ∈ trUpper ι, A p.1 p.2) = ∑ i, ∑ j, t i j`
- Checked inside [C26.trSplitTable / rev](C26.lean#L23961) · `: (∑ i, ∑ j, t j i) = ∑ i, ∑ j, t i j`

## Theorem 47.15 · The centered quadratic reading.

Subtract the trace from the quadratic reading of a sign vector on a real symmetric matrix. The result is twice the weighted character sum on the strictly upper triangle, with weights given by the corresponding matrix entries.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 273 · EPUB c47.xhtml · [C26.trRealDeviation](C26.lean#L23983)

```lean
theorem trRealDeviation (A : ι → ι → ℝ)
    (sym : ∀ i j, A i j = A j i) (z : ι → Bool) :
    trRealProbe A z - (∑ i, A i i) =
      2 * ∑ p ∈ trUpper ι, A p.1 p.2 * trCharacter z p
```

- Checked inside [C26.trRealDeviation / s](C26.lean#L23988) · `(i j) : B i j = B j i`
- Checked inside [C26.trRealDeviation / d](C26.lean#L23992) · `(i : ι) : B i i = A i i`

## Theorem 47.16 · The sign variance formula.

For a real symmetric matrix the average reading over the full sign cube equals the trace. The average squared error equals twice the difference between the sum of all squared entries and the sum of the squared diagonal entries.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 273 · EPUB c47.xhtml · [C26.trRealSignVariance](C26.lean#L24006)

```lean
theorem trRealSignVariance (A : ι → ι → ℝ)
    (sym : ∀ i j, A i j = A j i) :
    let N : ℝ := Fintype.card (ι → Bool)
    let T := ∑ i, A i i
    (∑ z, trRealProbe A z) / N = T ∧
    (∑ z, (trRealProbe A z - T)^2) / N =
      2 * ((∑ i, ∑ j, (A i j)^2) - ∑ i, (A i i)^2)
```

- Checked inside [C26.trRealSignVariance / pos](C26.lean#L24014) · `: 0 < N`
- Checked inside [C26.trRealSignVariance / ord](C26.lean#L24019) · `(p) (hp : p ∈ S) : p.1 < p.2`
- Checked inside [C26.trRealSignVariance / shift](C26.lean#L24021) · `(z : ι → Bool) : trRealProbe A z - T = 2 * ∑ p ∈ S, a p * trCharacter z p`
- Checked inside [C26.trRealSignVariance / h](C26.lean#L24026) · `: (∑ z, (trRealProbe A z - T)) = ∑ z, 2 * ∑ p ∈ S, a p * trCharacter z p`
- Checked inside [C26.trRealSignVariance / upper](C26.lean#L24035) · `: (∑ i, ∑ j, (A i j)^2) = (∑ i, (A i i)^2) + 2 * ∑ p ∈ S, (a p)^2`

## Lemma 47.17 · Grouping by an observation.

Let each outcome of a finite experiment have weight w. Observe a finite label b and score the observation by f. The weighted sum of scores equals the sum over labels of their total weights times their scores.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 274 · EPUB c47.xhtml · [C26.trByLabel](C26.lean#L24061)

```lean
theorem trByLabel {Ω B : Type} [Fintype Ω] [Fintype B]
    [DecidableEq B] (w : Ω → ℝ) (v : Ω → B) (f : B → ℝ) :
    (∑ o, w o * f (v o)) =
      ∑ b, (∑ o, if v o = b then w o else 0) * f b
```


## Proposition 47.18 · Transfer of a local score.

Suppose a generator is four-wise fair. If the score f of a vector is unchanged whenever two vectors agree on a fixed set S of at most four coordinates, its weighted sum agrees with its uniform mean on the cube.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 274 · EPUB c47.xhtml · [C26.trLocalScore](C26.lean#L24096)

```lean
theorem trLocalScore (w : Ω → ℝ) (x : Ω → ι → Bool)
    (fair : trFourFair w x) (S : Finset ι) (size : S.card ≤ 4)
    (f : (ι → Bool) → ℝ)
    (locality : ∀ u v : ι → Bool,
      (∀ i ∈ S, u i = v i) → f u = f v) :
    trAgrees w x f
```

- Checked inside [C26.trLocalScore / agree](C26.lean#L24105) · `(z : ι → Bool) : f z = g (trLook S z)`

## Lemma 47.19 · Adding scores.

If the seed experiment and the uniform cube agree on the mean of each score in a finite list indexed by a finite set K, they agree on the mean of the sum.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 274 · EPUB c47.xhtml · [C26.trAddScores](C26.lean#L24137)

```lean
theorem trAddScores {κ : Type} (w : Ω → ℝ)
    (x : Ω → ι → Bool) (K : Finset κ)
    (g : κ → (ι → Bool) → ℝ)
    (ok : ∀ k ∈ K, trAgrees w x (g k)) :
    trAgrees w x (fun z => ∑ k ∈ K, g k z)
```


## Theorem 47.20 · Why two moments ask for four bits.

Give each pair in a finite set of ordered pairs a score depending only on the two indicated bits. For a four-wise fair generator the mean of the sum of scores, and the mean of its square, equal the respective means on the cube. An index may be repeated in a pair or shared between pairs.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 275 · EPUB c47.xhtml · [C26.trTwoScores](C26.lean#L24155)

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

- Checked inside [C26.trTwoScores / two](C26.lean#L24163) · `(i j : ι) : ({i,j} : Finset ι).card ≤ 2`
- Checked inside [C26.trTwoScores / four](C26.lean#L24165) · `(i j k l : ι) : ({i,j,k,l} : Finset ι).card ≤ 4`

## Theorem 47.21 · Trace estimation with four-wise signs.

For every real symmetric matrix a four-wise fair generator has weighted mean reading equal to the trace and weighted mean squared error equal to twice the sum of squares of the entries outside the diagonal.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 275 · EPUB c47.xhtml · [C26.trFourVariance](C26.lean#L24200)

```lean
theorem trFourVariance (w : Ω → ℝ) (x : Ω → ι → Bool)
    (fair : trFourFair w x) (A : ι → ι → ℝ)
    (sym : ∀ i j, A i j = A j i) :
    let T := ∑ i, A i i
    (∑ o, w o * trRealProbe A (x o)) = T ∧
    (∑ o, w o * (trRealProbe A (x o) - T)^2) =
      2 * ((∑ i, ∑ j, (A i j)^2) - ∑ i, (A i i)^2)
```

- Checked inside [C26.trFourVariance / loc](C26.lean#L24210) · `(p : ι × ι) (u v : ι → Bool) (a : u p.1 = v p.1) (b : u p.2 = v p.2) : g p u = g p v`
- Checked inside [C26.trFourVariance / mean](C26.lean#L24216) · `:= (trTwoScores w x fair Finset.univ g loc).1`
- Checked inside [C26.trFourVariance / e](C26.lean#L24217) · `(z : ι → Bool) : (∑ p, g p z) = trRealProbe A z`
- Checked inside [C26.trFourVariance / sqr](C26.lean#L24221) · `:= (trTwoScores w x fair (trUpper ι) (fun p z => 2 * g p z) (fun p u v a b => congrArg (2 * ·) (loc p u v a b))).2`
- Checked inside [C26.trFourVariance / e](C26.lean#L24224) · `(z : ι → Bool) : (∑ p ∈ trUpper ι, 2 * g p z) = trRealProbe A z - T`

## Corollary 47.22 · The empty observation.

The pattern equations already force the weights to sum to one, even in dimension zero.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 275 · EPUB c47.xhtml · [C26.trWeightsTotal](C26.lean#L24242)

```lean
theorem trWeightsTotal {ι Ω : Type} [LinearOrder ι]
    [Fintype ι] [Fintype Ω] (w : Ω → ℝ) (x : Ω → ι → Bool)
    (fair : trFourFair w x) : ∑ o, w o = 1
```

- Checked inside [C26.trWeightsTotal / h](C26.lean#L24245) · `:= trLocalScore w x fair ∅ (by simp) (fun _ => 1) (fun _ _ _ => rfl)`
- Checked inside [C26.trWeightsTotal / pos](C26.lean#L24247) · `: 0 < (Fintype.card (ι → Bool) : ℝ)`

## Counterexample 47.23 · Even three bits can mislead.

For the three-bit generator of Proposition 47.6, every choice of three distinct output coordinates is uniform on the eight triples. Yet the four outputs are dependent.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 276 · EPUB c47.xhtml · [C26.trTripleFaces](C26.lean#L24259)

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

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 276 · EPUB c47.xhtml · [C26.trNormalDerivatives](C26.lean#L24286)

```lean
theorem trNormalDerivatives :
    let M := fun t : ℝ => Real.exp (t^2/2)
    iteratedDeriv 2 M 0 = 1 ∧ iteratedDeriv 4 M 0 = 3
```

- Checked inside [C26.trNormalDerivatives / d](C26.lean#L24290) · `(t : ℝ) : HasDerivAt M (t * M t) t`
- Checked inside [C26.trNormalDerivatives / h](C26.lean#L24291) · `:= (((hasDerivAt_id' t).pow 2).div_const 2).exp`
- Checked inside [C26.trNormalDerivatives / a](C26.lean#L24295) · `: deriv M = fun t => t * M t`
- Checked inside [C26.trNormalDerivatives / b](C26.lean#L24297) · `: iteratedDeriv 2 M = fun t => (1+t^2)*M t`
- Checked inside [C26.trNormalDerivatives / c](C26.lean#L24302) · `: iteratedDeriv 3 M = fun t => (3*t+t^3)*M t`
- Checked inside [C26.trNormalDerivatives / h](C26.lean#L24305) · `:= ((hasDerivAt_id' t).pow 2).const_add (1 : ℝ)`
- Checked inside [C26.trNormalDerivatives / h](C26.lean#L24313) · `:= ((hasDerivAt_id' (0 : ℝ)).const_mul 3).add ((hasDerivAt_id' (0 : ℝ)).pow 3)`

## Theorem 47.25 · Two moments of one standard normal.

Under the real normal law of mean zero and variance one, the second moment is one and the fourth is three.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 276 · EPUB c47.xhtml · [C26.trNormalMoments](C26.lean#L24325)

```lean
theorem trNormalMoments :
    (∫ x, x^2 ∂gaussianReal 0 1) = 1 ∧
    (∫ x, x^4 ∂gaussianReal 0 1) = 3
```

- Checked inside [C26.trNormalMoments / h](C26.lean#L24330) · `: (0 : ℝ) ∈ interior (integrableExpSet (fun x : ℝ => x) μ)`
- Checked inside [C26.trNormalMoments / mg](C26.lean#L24333) · `: mgf (fun x : ℝ => x) μ = M`
- Checked inside [C26.trNormalMoments / d](C26.lean#L24336) · `(n : ℕ) : iteratedDeriv n M 0 = ∫ x, x^n ∂μ`

## Corollary 47.26 · The variance of a squared normal.

The square of a standard normal is square integrable and has variance two.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 277 · EPUB c47.xhtml · [C26.trNormalSquare](C26.lean#L24350)

```lean
theorem trNormalSquare :
    MemLp (fun x : ℝ => x^2) 2 (gaussianReal 0 1) ∧
    variance (fun x : ℝ => x^2) (gaussianReal 0 1) = 2
```

- Checked inside [C26.trNormalSquare / h](C26.lean#L24354) · `: (0 : ℝ) ∈ interior (integrableExpSet (fun x : ℝ => x) μ)`
- Checked inside [C26.trNormalSquare / reduce](C26.lean#L24357) · `(x : ℝ) : (x^2)^2 = x^4`
- Checked inside [C26.trNormalSquare / sq](C26.lean#L24358) · `: MemLp (fun x : ℝ => x^2) 2 μ`

## Theorem 47.27 · Gaussian readings in diagonal coordinates.

Take independent standard normal variables indexed by a finite set. Multiply their squares by arbitrary fixed real numbers and add. The resulting reading has mean the sum of the weights and variance twice the sum of their squares.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 277 · EPUB c47.xhtml · [C26.trGaussianSpectrum](C26.lean#L24385)

```lean
theorem trGaussianSpectrum (a : ι → ℝ) :
    let μ := Measure.pi (fun _ : ι => gaussianReal 0 1)
    let T := fun x : ι → ℝ => ∑ i, a i * (x i)^2
    (∫ x, T x ∂μ) = ∑ i, a i ∧
    variance T μ = 2 * ∑ i, (a i)^2
```

- Checked inside [C26.trGaussianSpectrum / sq](C26.lean#L24393) · `(i : ι) : MemLp (f i) 2 (law i)`
- Checked inside [C26.trGaussianSpectrum / each](C26.lean#L24395) · `(i : ι) : Integrable (fun x : ι → ℝ => f i (x i)) μ`
- Checked inside [C26.trGaussianSpectrum / ev](C26.lean#L24404) · `:= measurePreserving_eval law i`
- Checked inside [C26.trGaussianSpectrum / pull](C26.lean#L24405) · `:= integral_map ev.aemeasurable (f := f i) (by rw [ev.map_eq]; exact (sq i).aestronglyMeasurable)`
- Checked inside [C26.trGaussianSpectrum / eq](C26.lean#L24411) · `: T = ∑ i, fun x : ι → ℝ => f i (x i)`

## Theorem 47.28 · Moving back to the original space.

Suppose a measurable real reading has the diagonal form of Theorem 47.27 in an orthonormal basis of a finite dimensional real inner product space. Its mean and variance under the standard Gaussian law are the same spectral sums.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 278 · EPUB c47.xhtml · [C26.trGaussianBasis](C26.lean#L24428)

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

- Checked inside [C26.trGaussianBasis / hm](C26.lean#L24438) · `: Measurable U`
- Checked inside [C26.trGaussianBasis / eq](C26.lean#L24440) · `: Q ∘ U = fun x => ∑ i, a i * (x i)^2`
- Checked inside [C26.trGaussianBasis / h](C26.lean#L24442) · `:= trGaussianSpectrum a`

## Lemma 47.29 · The quadratic reading in eigenvector coordinates.

Let A be real symmetric. Write a vector as a linear combination of the vectors in an orthonormal eigenbasis of A. Its quadratic reading is the sum of the eigenvalues times the squares of the corresponding coefficients.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 278 · EPUB c47.xhtml · [C26.trEigenReading](C26.lean#L24472)

```lean
theorem trEigenReading (A : Matrix ι ι ℝ) (h : A.IsHermitian)
    (x : ι → ℝ) :
    let b := h.eigenvectorBasis
    let z := ∑ i, x i • b i
    ⟪z, A.toEuclideanLin z⟫_ℝ = ∑ i, h.eigenvalues i * (x i)^2
```

- Checked inside [C26.trEigenReading / act](C26.lean#L24479) · `(i : ι) : T (b i) = h.eigenvalues i • b i`
- Checked inside [C26.trEigenReading / coord](C26.lean#L24482) · `(y : ι → ℝ) : b.repr (∑ i, y i • b i) = WithLp.toLp 2 y`
- Checked inside [C26.trEigenReading / image](C26.lean#L24486) · `: T z = ∑ i, (x i * h.eigenvalues i) • b i`

## Lemma 47.30 · Counting the squares in two ways.

The sum of the squared entries of a real symmetric matrix is the sum of the squares of its eigenvalues.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 278 · EPUB c47.xhtml · [C26.trEigenMass](C26.lean#L24507)

```lean
theorem trEigenMass (A : Matrix ι ι ℝ) (h : A.IsHermitian) :
    (∑ i, ∑ j, (A i j)^2) = ∑ i, (h.eigenvalues i)^2
```

- Checked inside [C26.trEigenMass / spec](C26.lean#L24510) · `: F (diagonal h.eigenvalues) = A`
- Checked inside [C26.trEigenMass / entries](C26.lean#L24513) · `(i j : ι) : A j i = A i j`

## Theorem 47.31 · The Gaussian trace law.

Let A be a real symmetric matrix. Its quadratic reading on a standard Gaussian vector has mean the trace and variance twice the sum of the squares of all entries.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 279 · EPUB c47.xhtml · [C26.trGaussianMatrix](C26.lean#L24540)

```lean
theorem trGaussianMatrix (A : Matrix ι ι ℝ) (h : A.IsHermitian) :
    let μ := stdGaussian (EuclideanSpace ℝ ι)
    let T := fun z => ⟪z, A.toEuclideanLin z⟫_ℝ
    (∫ z, T z ∂μ) = A.trace ∧
    variance T μ = 2 * ∑ i, ∑ j, (A i j)^2
```

- Checked inside [C26.trGaussianMatrix / cont](C26.lean#L24546) · `: Continuous T`
- Checked inside [C26.trGaussianMatrix / r](C26.lean#L24548) · `:= trGaussianBasis h.eigenvectorBasis h.eigenvalues T cont.measurable (trEigenReading A h)`

## Corollary 47.32 · What is saved by measuring signs?

For a real symmetric matrix the variance of a Gaussian reading minus the variance of a uniform sign reading is twice the sum of the squares of the diagonal entries. The saving is zero precisely when the whole diagonal is zero.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 279 · EPUB c47.xhtml · [C26.trDiagonalSaving](C26.lean#L24571)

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

- Checked inside [C26.trDiagonalSaving / sym](C26.lean#L24580) · `(i j : ι) : A i j = A j i`
- Checked inside [C26.trDiagonalSaving / gap](C26.lean#L24582) · `: V - S = 2 * ∑ i, (A i i)^2`

## Theorem 47.33 · The spectral budget in real units.

For a positive semidefinite real matrix, the square of the trace is the sum of the squares of all entries plus twice the sum of the products of eigenvalues at strictly increasing index pairs. In particular it bounds the sum of the squared entries from above.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 279 · EPUB c47.xhtml · [C26.trRealBudget](C26.lean#L24601)

```lean
theorem trRealBudget (A : Matrix ι ι ℝ) (h : A.PosSemidef) :
    let a := h.isHermitian.eigenvalues
    let B := ∑ i, ∑ j, (A i j)^2
    A.trace^2 = B + 2 * ∑ p ∈ trUpper ι, a p.1 * a p.2 ∧
    B ≤ A.trace^2
```

- Checked inside [C26.trRealBudget / tr](C26.lean#L24607) · `: A.trace = ∑ i, a i`
- Checked inside [C26.trRealBudget / mass](C26.lean#L24609) · `: B = ∑ i, (a i)^2`
- Checked inside [C26.trRealBudget / split](C26.lean#L24610) · `:= trSplitTable (fun i j => a i * a j) (fun i j => mul_comm (a i) (a j))`
- Checked inside [C26.trRealBudget / eq](C26.lean#L24612) · `: A.trace^2 = B + 2 * ∑ p ∈ trUpper ι, a p.1 * a p.2`

## Lemma 47.34 · When is the energy positive?

A real matrix has positive sum of squared entries if and only if it is nonzero.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 280 · EPUB c47.xhtml · [C26.trEnergyPos](C26.lean#L24631)

```lean
omit [LinearOrder ι] in
theorem trEnergyPos (A : Matrix ι ι ℝ) :
    0 < (∑ i, ∑ j, (A i j)^2) ↔ A ≠ 0
```

- Checked inside [C26.trEnergyPos / row](C26.lean#L24637) · `(i : ι) : 0 ≤ ∑ j, (A i j)^2`
- Checked inside [C26.trEnergyPos / r](C26.lean#L24643) · `:= (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => row i)).mp e.symm i (Finset.mem_univ _)`
- Checked inside [C26.trEnergyPos / z](C26.lean#L24645) · `:= (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp r j (Finset.mem_univ _)`

## Theorem 47.35 · An effective number of eigenvalues.

For a nonzero positive semidefinite real matrix let d be the square of its trace divided by the sum of its squared entries. Then d lies between one and the dimension. The variance of the Gaussian reading divided by the square of its mean is exactly two divided by d.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 280 · EPUB c47.xhtml · [C26.trEffectiveCount](C26.lean#L24656)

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

- Checked inside [C26.trEffectiveCount / pos](C26.lean#L24665) · `: 0 < B`
- Checked inside [C26.trEffectiveCount / le](C26.lean#L24666) · `: B ≤ A.trace^2`
- Checked inside [C26.trEffectiveCount / bound](C26.lean#L24667) · `: A.trace^2 ≤ Fintype.card ι * B`
- Checked inside [C26.trEffectiveCount / mean](C26.lean#L24674) · `: (∫ z, Q z ∂μ) = A.trace`
- Checked inside [C26.trEffectiveCount / var](C26.lean#L24676) · `: variance Q μ = 2 * B`

## Lemma 47.36 · The outer product.

For every sign string, the quadratic reading of the matrix with entries aᵢaⱼ equals R.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 280 · EPUB c47.xhtml · [C26.trOuterReading](C26.lean#L24708)

```lean
omit [LinearOrder ι] in
theorem trOuterReading (a : ι → ℝ) (z : ι → Bool) :
    trRealProbe (fun i j => a i * a j) z = trRowReading a z
```


## Lemma 47.37 · Two sums for a rank-one matrix.

The trace of the outer product is t. The sum of its squared entries is t² and the sum of its squared diagonal entries is d.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 281 · EPUB c47.xhtml · [C26.trOuterMass](C26.lean#L24727)

```lean
omit [LinearOrder ι] in
theorem trOuterMass (a : ι → ℝ) :
    (∑ i, a i * a i) = ∑ i, (a i)^2 ∧
    (∑ i, ∑ j, (a i * a j)^2) = (∑ i, (a i)^2)^2 ∧
    (∑ i, (a i * a i)^2) = ∑ i, (a i)^4
```


## Theorem 47.38 · Four observed labels suffice.

If the generator passes the four-way fairness test, the weighted mean of R is t. The weighted mean of (R−t)² is 2(t²−d).

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 281 · EPUB c47.xhtml · [C26.trSparseRowLaw](C26.lean#L24743)

```lean
theorem trSparseRowLaw (w : Ω → ℝ) (x : Ω → ι → Bool)
    (fair : trFourFair w x) (a : ι → ℝ) :
    let t := ∑ i, (a i)^2
    (∑ o, w o * trRowReading a (x o)) = t ∧
    (∑ o, w o * (trRowReading a (x o) - t)^2) =
      2 * (t^2 - ∑ i, (a i)^4)
```

- Checked inside [C26.trSparseRowLaw / h](C26.lean#L24750) · `:= trFourVariance w x fair (fun i j => a i * a j) (fun i j => mul_comm _ _)`

## Corollary 47.39 · The fourth moment without a recurrence.

Under the same pattern test, the weighted fourth moment of the signed sum equals 3t²−2d.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 281 · EPUB c47.xhtml · [C26.trSparseFourth](C26.lean#L24762)

```lean
theorem trSparseFourth (w : Ω → ℝ) (x : Ω → ι → Bool)
    (fair : trFourFair w x) (a : ι → ℝ) :
    let t := ∑ i, (a i)^2
    (∑ o, w o * (∑ i, a i * trCoordinate (x o) i)^4) =
      3*t^2 - 2*∑ i, (a i)^4
```


## Exercise 47.40 · Where does the variance vanish? ★★★

For a generator with the four-way property and nonnegative weights, characterize zero variance using only distinct pairs of nonzero coordinates of a. Include the zero vector and the empty index set.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 281 · EPUB c47.xhtml · [C26.trSparseZero](C26.lean#L24792)

```lean
theorem trSparseZero (w : Ω → ℝ) (x : Ω → ι → Bool)
    (fair : trFourFair w x) (a : ι → ℝ) :
    let t := ∑ i, (a i)^2
    (∑ o, w o * (trRowReading a (x o) - t)^2) = 0 ↔
      ∀ i j, i < j → a i = 0 ∨ a j = 0
```

- Checked inside [C26.trSparseZero / h](C26.lean#L24800) · `:= trSplitTable (fun i j => (a i * a j)^2) (fun i j => by rw [mul_comm (a i)])`
- Checked inside [C26.trSparseZero / eq](C26.lean#L24803) · `: (∑ o, w o * (trRowReading a (x o) - t)^2) = 4 * ∑ p ∈ trUpper ι, f p`
- Checked inside [C26.trSparseZero / hh](C26.lean#L24812) · `:= all (i,j) (by simp [trUpper,hij])`
- Checked inside [C26.trSparseZero / lt](C26.lean#L24815) · `: i < j`

## Corollary 47.41 · Why each unordered pair carries six.

For a list of real coordinates a and a weighted sign law passing the four-way test, the fourth moment of the signed sum equals the sum of fourth powers plus six times the sum of products of squared coordinates over strictly increasing pairs.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 282 · EPUB c47.xhtml · [C26.trUpperFourth](C26.lean#L24839)

```lean
theorem trUpperFourth (w : Ω → ℝ) (x : Ω → ι → Bool)
    (fair : trFourFair w x) (a : ι → ℝ) :
    (∑ o, w o * (∑ i, a i * trCoordinate (x o) i)^4) =
      (∑ i, (a i)^4) + 6 * ∑ p ∈ trUpper ι, (a p.1)^2 * (a p.2)^2
```

- Checked inside [C26.trUpperFourth / split](C26.lean#L24844) · `:= trSplitTable (fun i j => (a i * a j)^2) (fun i j => by rw [mul_comm (a i)])`

## Lemma 47.42 · Differentiation at every real tilt.

For a standard normal random variable and any natural number n, the derivative of the integral of the nth power times the exponential tilt is the corresponding integral with exponent n + 1. This holds at every real tilt, including zero.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 282 · EPUB c47.xhtml · [C26.trTiltStep](C26.lean#L24864)

```lean
theorem trTiltStep (n : ℕ) (t : ℝ) :
    HasDerivAt (fun u : ℝ =>
      ∫ x, x^n * Real.exp (u*x) ∂gaussianReal 0 1)
      (∫ x, x^(n+1) * Real.exp (t*x) ∂gaussianReal 0 1) t
```

- Checked inside [C26.trTiltStep / full](C26.lean#L24868) · `: t ∈ interior (integrableExpSet (fun x : ℝ => x) (gaussianReal 0 1))`

## Exercise 47.43 · ★★★ · Averaging squared Gaussian coordinates.

Under the product law of m standard normals, with m positive, find the mean and variance of the average of their squares. Relate the answer to Chapter 10.

Checked inline · 47. The price of an off-diagonal entry · PDF code p. 282 · EPUB c47.xhtml · [C26.trNormalRowMean](C26.lean#L24881)

```lean
theorem trNormalRowMean (m : ℕ) (hm : 0 < m) :
    let μ := Measure.pi (fun _ : Fin m => gaussianReal 0 1)
    let T := fun x : Fin m → ℝ => (∑ i, (x i)^2) / (m : ℝ)
    (∫ x, T x ∂μ) = 1 ∧ variance T μ = 2/(m : ℝ) ∧
      Real.sqrt (variance T μ) = Real.sqrt (2/(m : ℝ))
```

- Checked inside [C26.trNormalRowMean / mp](C26.lean#L24887) · `: 0 < (m : ℝ)`
- Checked inside [C26.trNormalRowMean / eq](C26.lean#L24889) · `: T = fun x : Fin m → ℝ => ∑ i, a i * (x i)^2`
- Checked inside [C26.trNormalRowMean / first](C26.lean#L24893) · `: (∑ i, a i) = 1`
- Checked inside [C26.trNormalRowMean / second](C26.lean#L24895) · `: 2 * (∑ i, a i ^ 2) = 2 / (m : ℝ)`
- Checked inside [C26.trNormalRowMean / law](C26.lean#L24898) · `:= trGaussianSpectrum a`
- Checked inside [C26.trNormalRowMean / result](C26.lean#L24900) · `:= law.2.trans second`

## Theorem 48.1 · An integer amplification rule.

For 2k+1 groups the union estimate with k+1 bad groups is at most one divided by two raised to k. In fact the displayed comparison has fourfold slack.

Checked inline · 48. Confidence is a separate resource · PDF code p. 283 · EPUB c48.xhtml · [C26.trAmplify](C26.lean#L24926)

```lean
theorem trAmplify (k : Nat) :
    4 * (2^k * 2^trGroups k) = 8^(k+1)
```


## Exercise 48.2 · A conservative budget. ★★

For ε equal to one quarter choose the group size and the number of groups with k equal to twenty. Verify that the failure estimate is below one millionth.

Checked inline · 48. Confidence is a separate resource · PDF code p. 283 · EPUB c48.xhtml · [C26.trBudget](C26.lean#L24943)

```lean
theorem trBudget : 16*4^2 * trGroups 20 = 10496 ∧
    1000000 < 2^20
```


## Lemma 48.3 · A median of three.

Given x at most y at most z, if at least two observations are in the closed integer interval from l to u, the middle one belongs to that interval.

Checked inline · 48. Confidence is a separate resource · PDF code p. 283 · EPUB c48.xhtml · [C26.trMedian](C26.lean#L24957)

```lean
theorem trMedian (l u x y z : Int) (a : x ≤ y) (b : y ≤ z)
    (h : (l ≤ x ∧ y ≤ u) ∨ (l ≤ y ∧ z ≤ u) ∨
      (l ≤ x ∧ z ≤ u)) : l ≤ y ∧ y ≤ u
```


## Exercise 48.4 · Repeated evidence. ★★★

Suppose all groups receive the same random response, which lies outside the requested interval with probability one eighth. For any odd group count find the probability of median failure. Compare with the independent estimate for nine groups.

Checked inline · 48. Confidence is a separate resource · PDF code p. 283 · EPUB c48.xhtml · [C26.trRepeat](C26.lean#L24971)

```lean
theorem trRepeat : 8^5 = 64 * 2^trGroups 4 ∧ 8 < 64
```


## Lemma 48.5 · One draw copied many times.

Let X be a real response and let A be its acceptance set. For any natural k, the median of 2k+1 copies of X is X on every outcome. The median fails on exactly the original failure event. In particular its failure probability remains one eighth when the initial risk is one eighth.

Checked inline · 48. Confidence is a separate resource · PDF code p. 284 · EPUB c48.xhtml · [C26.trSharedMedian](C26.lean#L24984)

```lean
theorem trSharedMedian {Ω : Type*} (k : ℕ)
    (X : Ω → ℝ) (A : Set ℝ) (P : Set Ω → ℝ)
    (h : P {ω | X ω ∉ A} = 1/8) :
    (∀ ω y, trIsMedian k (fun _ => X ω) y ↔ X ω = y) ∧
    P {ω | ∃ y, trIsMedian k (fun _ => X ω) y ∧ y ∉ A} = 1/8
```

- Checked inside [C26.trSharedMedian / median](C26.lean#L24989) · `(ω : Ω) (y : ℝ) : trIsMedian k (fun _ => X ω) y ↔ X ω = y`
- Checked inside [C26.trSharedMedian / same](C26.lean#L24997) · `: {ω | ∃ y, trIsMedian k (fun _ => X ω) y ∧ y ∉ A} = {ω | X ω ∉ A}`

## Theorem 48.6 · Averaging with only pairwise independence.

Take a positive number m of square integrable real readings of common mean t and common variance v. If every two distinct readings are independent, their average is square integrable, has mean t and has variance v divided by m.

Checked inline · 48. Confidence is a separate resource · PDF code p. 284 · EPUB c48.xhtml · [C26.trBatchLaw](C26.lean#L25020)

```lean
theorem trBatchLaw (X : Fin m → Ω → ℝ) (hm : 0 < m)
    (sq : ∀ i, MemLp (X i) 2 μ)
    (ind : Pairwise fun i j => IndepFun (X i) (X j) μ)
    {t v : ℝ} (mean : ∀ i, (∫ ω, X i ω ∂μ) = t)
    (var : ∀ i, variance (X i) μ = v) :
    MemLp (trBatch X) 2 μ ∧ (∫ ω, trBatch X ω ∂μ) = t ∧
    variance (trBatch X) μ = v / m
```

- Checked inside [C26.trBatchLaw / pos](C26.lean#L25027) · `: 0 < (m : ℝ)`
- Checked inside [C26.trBatchLaw / L](C26.lean#L25028) · `(i : Fin m) : Integrable (X i) μ`
- Checked inside [C26.trBatchLaw / total](C26.lean#L25037) · `: variance (∑ i, X i) μ = (m : ℝ) * v`
- Checked inside [C26.trBatchLaw / eq](C26.lean#L25042) · `: trBatch X = fun ω => (m : ℝ)⁻¹ * (∑ i, X i) ω`

## Theorem 48.7 · The price of a relative tolerance.

Suppose the readings in Theorem 48.6 have positive mean t and variance at most twice t squared. For any positive ε the probability of an error of the average of at least εt is at most two divided by mε².

Checked inline · 48. Confidence is a separate resource · PDF code p. 285 · EPUB c48.xhtml · [C26.trBatchRisk](C26.lean#L25057)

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

- Checked inside [C26.trBatchRisk / pos](C26.lean#L25065) · `: 0 < (m : ℝ)`
- Checked inside [C26.trBatchRisk / h](C26.lean#L25067) · `:= meas_ge_le_variance_div_sq ok (mul_pos he ht)`
- Checked inside [C26.trBatchRisk / bound](C26.lean#L25069) · `: v / m / (ε*t)^2 ≤ 2 / ((m : ℝ)*ε^2)`
- Checked inside [C26.trBatchRisk / tail](C26.lean#L25075) · `:= h.trans (ENNReal.ofReal_le_ofReal bound)`

## Corollary 48.8 · Failure probability at most one eighth.

Under the hypotheses of Theorem 48.7 take mε² at least sixteen. The chance of landing outside the closed interval from t minus εt to t plus εt is at most one eighth.

Checked inline · 48. Confidence is a separate resource · PDF code p. 285 · EPUB c48.xhtml · [C26.trBatchEighth](C26.lean#L25086)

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

- Checked inside [C26.trBatchEighth / bad](C26.lean#L25095) · `: {ω | trBatch X ω ∉ Set.Icc (t-ε*t) (t+ε*t)} ⊆ {ω | ε*t ≤ |trBatch X ω - t|}`

## Lemma 48.9 · Ties do not create different answers.

Every list of 2k+1 real readings has exactly one median in the sense of Section 48.5. Indices remain distinct even if several readings are equal.

Checked inline · 48. Confidence is a separate resource · PDF code p. 285 · EPUB c48.xhtml · [C26.trOneMedian](C26.lean#L25122)

```lean
theorem trOneMedian (x : Fin (2*k+1) → ℝ) :
    ∃! y, trIsMedian k x y
```


## Lemma 48.10 · A failing median identifies k+1 bad indices.

If the median is outside a closed interval, there exists a set of exactly k+1 distinct original indices whose readings all lie outside that interval.

Checked inline · 48. Confidence is a separate resource · PDF code p. 285 · EPUB c48.xhtml · [C26.trBadIndices](C26.lean#L25137)

```lean
theorem trBadIndices (x : Fin (2*k+1) → ℝ) {y l u : ℝ}
    (med : trIsMedian k x y) (bad : y ∉ Set.Icc l u) :
    ∃ s : Finset (Fin (2*k+1)), s.card = k+1 ∧
      ∀ i ∈ s, x i ∉ Set.Icc l u
```

- Checked inside [C26.trBadIndices / takeBlock](C26.lean#L25143) · `(f : Fin (k+1) → Fin (2*k+1)) (inj : Function.Injective f) (miss : ∀ i, x (σ (f i)) ∉ Set.Icc l u) : ∃ s : Finset (Fin (2*k+1)), s.card = k+1 ∧ ∀ i ∈ s, x i ∉ Set.Icc l u`
- Checked inside [C26.trBadIndices / le](C26.lean#L25161) · `: f i ≤ c`
- Checked inside [C26.trBadIndices / high](C26.lean#L25165) · `: u < x (σ c)`
- Checked inside [C26.trBadIndices / le](C26.lean#L25174) · `: c ≤ f i`

## Lemma 48.11 · The cost of a specified witness.

For mutually independent failure events of probability at most one eighth, the probability of simultaneous failure at every index of a given finite set s is at most one eighth raised to the size of s.

Checked inline · 48. Confidence is a separate resource · PDF code p. 286 · EPUB c48.xhtml · [C26.trWitnessRisk](C26.lean#L25191)

```lean
omit [IsProbabilityMeasure μ] in
theorem trWitnessRisk {ι : Type} (B : ι → Set Ω)
    (ind : iIndepSet B μ) (cap : ∀ i, μ.real (B i) ≤ 1/8)
    (s : Finset ι) :
    μ.real (⋂ i ∈ s, B i) ≤ (1/8 : ℝ)^s.card
```

- Checked inside [C26.trWitnessRisk / eq](C26.lean#L25195) · `: μ.real (⋂ i ∈ s, B i) = ∏ i ∈ s, μ.real (B i)`

## Theorem 48.12 · A bound for the returned reading.

Let 2k+1 real group responses target the same closed interval. Suppose their failure events are mutually independent and each has probability at most one eighth. The probability that the median misses the interval is at most 1/(4·2ᵏ).

Checked inline · 48. Confidence is a separate resource · PDF code p. 286 · EPUB c48.xhtml · [C26.trMedianRisk](C26.lean#L25208)

```lean
theorem trMedianRisk (Y : Fin (2*k+1) → Ω → ℝ) (l u : ℝ)
    (ind : iIndepSet (fun i => {ω | Y i ω ∉ Set.Icc l u}) μ)
    (cap : ∀ i, μ.real {ω | Y i ω ∉ Set.Icc l u} ≤ 1/8) :
    μ.real {ω | ∃ y, trIsMedian k (fun i => Y i ω) y ∧
      y ∉ Set.Icc l u} ≤ 1 / (4 * 2^k)
```

- Checked inside [C26.trMedianRisk / sub](C26.lean#L25217) · `: {ω | ∃ y, trIsMedian k (fun i => Y i ω) y ∧ y ∉ Set.Icc l u} ⊆ ⋃ s ∈ C, hit s`
- Checked inside [C26.trMedianRisk / card](C26.lean#L25223) · `: C.card ≤ 2^(2*k+1)`
- Checked inside [C26.trMedianRisk / le](C26.lean#L25224) · `: C ⊆ U.powerset`
- Checked inside [C26.trMedianRisk / cast](C26.lean#L25228) · `: (C.card : ℝ) ≤ 2^(2*k+1)`
- Checked inside [C26.trMedianRisk / h](C26.lean#L25235) · `:= trWitnessRisk B ind cap s`
- Checked inside [C26.trMedianRisk / h](C26.lean#L25242) · `: (4 : ℝ) * (2^k * 2^(2*k+1)) = 8^(k+1)`

## Theorem 48.13 · Median of group averages.

Within each of 2k+1 groups take m pairwise independent readings. Assume all readings are square integrable with the same positive mean t and the same variance at most 2t². Choose a positive tolerance ε with mε² at least sixteen. Assume the events that the individual averages miss the target interval are mutually independent. Then on each outcome the median is unique. The probability of a relative error strictly above ε is at most 1/(4·2ᵏ).

Checked inline · 48. Confidence is a separate resource · PDF code p. 287 · EPUB c48.xhtml · [C26.trMedianOfBatches](C26.lean#L25262)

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

- Checked inside [C26.trMedianOfBatches / hm](C26.lean#L25277) · `: 0 < m`
- Checked inside [C26.trMedianOfBatches / e](C26.lean#L25279) · `: m = 0`
- Checked inside [C26.trMedianOfBatches / one](C26.lean#L25281) · `:= fun i => trBatchEighth (X i) hm (sq i) (ind i) (mean i) (var i) ht he cap size`
- Checked inside [C26.trMedianOfBatches / event](C26.lean#L25284) · `(y : ℝ) : ε*t < |y-t| ↔ y ∉ Set.Icc (t-ε*t) (t+ε*t)`

## Corollary 48.14 · Spending the budget from Exercise 48.2.

Take 41 groups of 256 readings at relative tolerance one quarter. Under the moment and independence hypotheses of Theorem 48.13 the probability of exceeding that tolerance is strictly below one millionth.

Checked inline · 48. Confidence is a separate resource · PDF code p. 287 · EPUB c48.xhtml · [C26.trMillionth](C26.lean#L25300)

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

- Checked inside [C26.trMillionth / h](C26.lean#L25312) · `:= trMedianOfBatches (k := 20) (ε := 1/4) X sq ind mean var ht (by norm_num) cap (by norm_num) groups`

## Lemma 48.15 · From independent outputs to independent failures.

Suppose the real outputs of the groups are measurable and mutually independent. Fix one closed target interval. The events that the individual outputs miss this interval are mutually independent.

Checked inline · 48. Confidence is a separate resource · PDF code p. 288 · EPUB c48.xhtml · [C26.trIndependentMisses](C26.lean#L25329)

```lean
theorem trIndependentMisses {ι Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} (Y : ι → Ω → ℝ)
    (meas : ∀ i, Measurable (Y i)) (ind : iIndepFun Y μ)
    (l u : ℝ) :
    iIndepSet (fun i => {ω | Y i ω ∉ Set.Icc l u}) μ
```

- Checked inside [C26.trIndependentMisses / hb](C26.lean#L25335) · `: MeasurableSet B`

## Proposition 48.16 · The price of a single certificate.

At tolerance one quarter the upper bound of Theorem 48.7 for a single average is at most one millionth exactly when the positive integer number of readings is at least 32,000,000. The 10,496 readings in Corollary 48.14 are fewer than one three-thousandth of that budget.

Checked inline · 48. Confidence is a separate resource · PDF code p. 288 · EPUB c48.xhtml · [C26.trSingleBudget](C26.lean#L25352)

```lean
theorem trSingleBudget (m : ℕ) (hm : 0 < m) :
    (2 / ((m : ℝ)*(1/4)^2) ≤ 1/1000000 ↔
      32000000 ≤ m) ∧
    3000 * (16 * 4^2 * trGroups 20) < 32000000
```

- Checked inside [C26.trSingleBudget / pos](C26.lean#L25357) · `: 0 < (m : ℝ)`
- Checked inside [C26.trSingleBudget / threshold](C26.lean#L25358) · `: 32000000 ≤ m ↔ (32000000 : ℝ) ≤ m`

## Lemma 48.17 · Checking the one-probe hypotheses.

Let A be a nonzero real positive semidefinite matrix. Its trace is positive. Its quadratic reading on a standard Gaussian vector is square integrable, has mean the trace and has variance at most twice the squared trace.

Checked inline · 48. Confidence is a separate resource · PDF code p. 288 · EPUB c48.xhtml · [C26.trGaussianInputs](C26.lean#L25384)

```lean
theorem trGaussianInputs (A : Matrix ι ι ℝ)
    (h : A.PosSemidef) (ne : A ≠ 0) :
    let Q := fun z => ⟪z, A.toEuclideanLin z⟫_ℝ
    let ν := stdGaussian (EuclideanSpace ℝ ι)
    0 < A.trace ∧ MemLp Q 2 ν ∧
    (∫ z, Q z ∂ν) = A.trace ∧ variance Q ν ≤ 2*A.trace^2
```

- Checked inside [C26.trGaussianInputs / pos](C26.lean#L25392) · `: 0 < B`
- Checked inside [C26.trGaussianInputs / bound](C26.lean#L25393) · `: B ≤ A.trace^2`
- Checked inside [C26.trGaussianInputs / ht](C26.lean#L25394) · `: 0 < A.trace`
- Checked inside [C26.trGaussianInputs / e](C26.lean#L25397) · `: 0 < A.trace^2`
- Checked inside [C26.trGaussianInputs / cont](C26.lean#L25400) · `: Continuous Q`
- Checked inside [C26.trGaussianInputs / mean](C26.lean#L25403) · `: (∫ z, Q z ∂ν) = A.trace`
- Checked inside [C26.trGaussianInputs / var](C26.lean#L25405) · `: variance Q ν = 2*B`

## Theorem 48.18 · One Gaussian group from start to finish.

For the same matrix, take m pairwise independent standard Gaussian vectors on any common probability space. If ε is positive and mε² is at least sixteen, the probability that the average quadratic reading misses the closed relative tolerance interval is at most one eighth.

Checked inline · 48. Confidence is a separate resource · PDF code p. 289 · EPUB c48.xhtml · [C26.trGaussianEighth](C26.lean#L25422)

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

- Checked inside [C26.trGaussianEighth / cont](C26.lean#L25437) · `: Continuous Q`
- Checked inside [C26.trGaussianEighth / hm](C26.lean#L25440) · `: 0 < m`
- Checked inside [C26.trGaussianEighth / e](C26.lean#L25442) · `: m = 0`
- Checked inside [C26.trGaussianEighth / each](C26.lean#L25445) · `(i : Fin m) : MemLp (X i) 2 μ`
- Checked inside [C26.trGaussianEighth / pair](C26.lean#L25447) · `: Pairwise fun i j => IndepFun (X i) (X j) μ`
- Checked inside [C26.trGaussianEighth / e](C26.lean#L25449) · `(i : Fin m) : (∫ ω, X i ω ∂μ) = A.trace`
- Checked inside [C26.trGaussianEighth / v](C26.lean#L25454) · `(i : Fin m) : variance (X i) μ = variance Q ν`

## Counterexample 48.19 · Conditioning can destroy the guarantee.

Estimate the trace of the inverse of the one by one identity. Choose a uniform seed from zero through seven to set a scalar approximate inverse. Seed zero gives the multiplier two and the other seeds give one. Every group applies this same approximate inverse to a unit input and reports its output. Use the acceptance interval from three quarters to five quarters. For any odd number of groups the median has failure probability one eighth. Conditional on the exceptional seed, failure has probability one.

Checked inline · 48. Confidence is a separate resource · PDF code p. 289 · EPUB c48.xhtml · [C26.trSharedSeed](C26.lean#L25474)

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

- Checked inside [C26.trSharedSeed / event](C26.lean#L25483) · `: {s | X s ∉ A} = ({0} : Set (Fin 8))`
- Checked inside [C26.trSharedSeed / mass](C26.lean#L25486) · `: P {0} = 1/8`
- Checked inside [C26.trSharedSeed / risk](C26.lean#L25494) · `: P {s | X s ∉ A} = 1/8`
- Checked inside [C26.trSharedSeed / med](C26.lean#L25495) · `:= trSharedMedian k X A P risk`
- Checked inside [C26.trSharedSeed / same](C26.lean#L25496) · `: B = {0}`

## Proposition 49.1 · A rotated decomposition.

Compress an integral symmetric plane matrix to the diagonal line and its perpendicular. The two Rayleigh quotients add to the trace.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 290 · EPUB c49.xhtml · [C26.trRotated](C26.lean#L25532)

```lean
theorem trRotated (a b d : Int) :
    trCompression a b d + trComplement a b d = 2*(a+d)
```


## Exercise 49.2 · A smaller residual can have more noise. ★★★

Check the two full probe values and the two deflated values for this identity. Compute the resulting variance.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 290 · EPUB c49.xhtml · [C26.trMoreNoise](C26.lean#L25549)

```lean
theorem trMoreNoise :
    trProbe 1 0 1 1 1 = 2 ∧ trProbe 1 0 1 1 (-1) = 2 ∧
    2 + trProbe 1 (-1) 1 1 1 = 2 ∧
    2 + trProbe 1 (-1) 1 1 (-1) = 6
```


## Lemma 49.3 · Mixture with constant mean.

Two experiments have group totals mτ and nτ and are combined without rescaling their observations. The resulting total is exactly (m+n)τ.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 290 · EPUB c49.xhtml · [C26.trMix](C26.lean#L25565)

```lean
theorem trMix (m n t a b : Int) (ha : a = m*t) (hb : b = n*t) :
    a+b = (m+n)*t
```


## Exercise 49.4 · Count the passes. ★★

A pilot uses h products at once. It returns r columns. An exact compression and s independent corrections are required. How many further products and adaptive batches are necessary for the procedure above?

Checked inline · 49. Pay exactly for a subspace · PDF code p. 291 · EPUB c49.xhtml · [C26.trCost](C26.lean#L25578)

```lean
theorem trCost (h r s : Nat) (hr : r ≤ h) :
    h+r+s ≤ 2*h+s
```


## Example 49.5 · Losing the diagonal advantage.

In the plane identity example, diagonal-line deflation gives the values one and three with probability one half each, mean two and variance one. The original variance is zero. The squared Frobenius norm drops from two to one.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 291 · EPUB c49.xhtml · [C26.trPlaneLaw](C26.lean#L25597)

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

Checked inline · 49. Pay exactly for a subspace · PDF code p. 291 · EPUB c49.xhtml · [C26.trBatched](C26.lean#L25617)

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

Checked inline · 49. Pay exactly for a subspace · PDF code p. 292 · EPUB c49.xhtml · [C26.trProjectors](C26.lean#L25656)

```lean
theorem trProjectors (Q : Matrix ι κ ℝ) (h : Qᵀ * Q = 1) :
    let P := Q * Qᵀ
    let D := 1 - P
    Pᵀ = P ∧ Dᵀ = D ∧ P * P = P ∧ D * D = D ∧
      P * D = 0 ∧ D * P = 0 ∧ P + D = 1
```

- Checked inside [C26.trProjectors / pt](C26.lean#L25662) · `: Pᵀ = P`
- Checked inside [C26.trProjectors / dt](C26.lean#L25665) · `: Dᵀ = D`
- Checked inside [C26.trProjectors / pp](C26.lean#L25668) · `: P * P = P`
- Checked inside [C26.trProjectors / pd](C26.lean#L25672) · `: P * D = 0`
- Checked inside [C26.trProjectors / dp](C26.lean#L25675) · `: D * P = 0`

## Theorem 49.8 · Splitting the trace.

For any real square A on the row labels and Q as above, the two mixed blocks PAD and DAP have trace zero. The trace of A equals the trace of QᵀAQ plus the trace of DAD.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 292 · EPUB c49.xhtml · [C26.trTraceSplit](C26.lean#L25691)

```lean
theorem trTraceSplit (A : Matrix ι ι ℝ) (Q : Matrix ι κ ℝ)
    (h : Qᵀ * Q = 1) :
    let P := Q * Qᵀ
    let D := 1 - P
    (P * A * D).trace = 0 ∧ (D * A * P).trace = 0 ∧
    A.trace = (Qᵀ * A * Q).trace + (D * A * D).trace
```

- Checked inside [C26.trTraceSplit / x](C26.lean#L25699) · `: (P * A * D).trace = 0`
- Checked inside [C26.trTraceSplit / y](C26.lean#L25701) · `: (D * A * P).trace = 0`
- Checked inside [C26.trTraceSplit / left](C26.lean#L25703) · `: (P * A * P).trace = (Qᵀ * A * Q).trace`

## Proposition 49.9 · Paying for the columns.

For any real Q, the trace of the compression is the sum over its columns of their inner products with their images under A.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 292 · EPUB c49.xhtml · [C26.trPayColumns](C26.lean#L25722)

```lean
omit [DecidableEq ι] [DecidableEq κ] in
theorem trPayColumns (A : Matrix ι ι ℝ) (Q : Matrix ι κ ℝ) :
    (Qᵀ * A * Q).trace =
      ∑ j, dotProduct (fun i => Q i j) (A *ᵥ (fun i => Q i j))
```


## Proposition 49.10 · One product for a correction.

For Q as in Lemma 49.7 and any real vector z, the residual u = Dz equals z−Q(Qᵀz), and Du = u. The quadratic reading of DAD at z is the dot product of u with Au.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 292 · EPUB c49.xhtml · [C26.trOneRead](C26.lean#L25735)

```lean
theorem trOneRead (A : Matrix ι ι ℝ) (Q : Matrix ι κ ℝ)
    (h : Qᵀ * Q = 1) (z : ι → ℝ) :
    let D := 1 - Q * Qᵀ
    let u := D *ᵥ z
    u = z - Q *ᵥ (Qᵀ *ᵥ z) ∧ D *ᵥ u = u ∧
      dotProduct z ((D * A * D) *ᵥ z) = dotProduct u (A *ᵥ u)
```

- Checked inside [C26.trOneRead / move](C26.lean#L25748) · `: z ᵥ* D = D *ᵥ z`

## Lemma 49.11 · Row lengths as a trace.

For any real rectangular matrix M, E(M) is the trace of MMᵀ.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 293 · EPUB c49.xhtml · [C26.trEnergyTrace](C26.lean#L25777)

```lean
theorem trEnergyTrace (M : Matrix ι κ ℝ) :
    trEnergy M = (M * Mᵀ).trace
```


## Lemma 49.12 · A projected row length.

Let B be a symmetric idempotent on the column labels of M. The energy of MB is the trace of MBMᵀ.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 293 · EPUB c49.xhtml · [C26.trProjectedEnergy](C26.lean#L25793)

```lean
theorem trProjectedEnergy (M : Matrix ι κ ℝ)
    (B : Matrix κ κ ℝ) (sym : Bᵀ = B) (idem : B * B = B) :
    trEnergy (M * B) = (M * B * Mᵀ).trace
```


## Theorem 49.13 · The exact cost of the second projection.

With Q, P and D as in Lemma 49.7, the difference between E(DA) and E(DAD) is E(DAP). In particular E(DAD) is at most E(DA). Equality holds precisely when DAP vanishes.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 293 · EPUB c49.xhtml · [C26.trComplementLoss](C26.lean#L25808)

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

- Checked inside [C26.trComplementLoss / split](C26.lean#L25818) · `: trEnergy (M * P) + trEnergy (M * D) = trEnergy M`
- Checked inside [C26.trComplementLoss / nn](C26.lean#L25823) · `: 0 ≤ trEnergy (M * P)`
- Checked inside [C26.trComplementLoss / test](C26.lean#L25827) · `: 0 < trEnergy (M * P) ↔ M * P ≠ 0`
- Checked inside [C26.trComplementLoss / z](C26.lean#L25835) · `: trEnergy (M * P) = 0`

## Corollary 49.14 · Testing invariance with vectors.

The obstruction DAP vanishes if and only if D annihilates A applied to every vector of the form Px. In this case P fixes each such output.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 293 · EPUB c49.xhtml · [C26.trInvariant](C26.lean#L25845)

```lean
theorem trInvariant (A P : Matrix ι ι ℝ) :
    (1 - P) * A * P = 0 ↔
      ∀ x : ι → ℝ, P *ᵥ (A *ᵥ (P *ᵥ x)) =
        A *ᵥ (P *ᵥ x)
```

- Checked inside [C26.trInvariant / test](C26.lean#L25849) · `(x : ι → ℝ) : ((1 - P) * A * P) *ᵥ x = 0 ↔ P *ᵥ (A *ᵥ (P *ᵥ x)) = A *ᵥ (P *ᵥ x)`
- Checked inside [C26.trInvariant / v](C26.lean#L25860) · `:= congrFun ((test (Pi.single j 1)).mpr (h (Pi.single j 1))) i`

## Lemma 49.15 · Reading a matrix entry by entry.

For any real square B and vector x, the dot product of x with Bx is the sum of Bᵢⱼ xᵢ xⱼ over all ordered pairs. For a sign vector the formula agrees with the reading used in Chapter 47.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 294 · EPUB c49.xhtml · [C26.trExpandReading](C26.lean#L25884)

```lean
theorem trExpandReading (B : Matrix ι ι ℝ) :
    (∀ x : ι → ℝ, dotProduct x (B *ᵥ x) =
      ∑ i, ∑ j, B i j * (x i * x j)) ∧
    (∀ z : ι → Bool, dotProduct (trCoordinate z) (B *ᵥ trCoordinate z) =
      trRealProbe B z)
```

- Checked inside [C26.trExpandReading / expand](C26.lean#L25889) · `(x : ι → ℝ) : dotProduct x (B *ᵥ x) = ∑ i, ∑ j, B i j * (x i * x j)`

## Theorem 49.16 · A trace without symmetry.

For any fixed real square B and isotropic Z the reading ZᵀBZ is integrable and its expectation is the trace of B.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 294 · EPUB c49.xhtml · [C26.trIsotropicMean](C26.lean#L25907)

```lean
theorem trIsotropicMean (B : Matrix ι ι ℝ) (Z : Ω → ι → ℝ)
    (prod : ∀ i j, Integrable (fun ω => Z ω i * Z ω j) μ)
    (iso : ∀ i j, (∫ ω, Z ω i * Z ω j ∂μ) =
      if i = j then 1 else 0) :
    let T := fun ω => dotProduct (Z ω) (B *ᵥ Z ω)
    Integrable T μ ∧ (∫ ω, T ω ∂μ) = B.trace
```

- Checked inside [C26.trIsotropicMean / each](C26.lean#L25914) · `(i j) : Integrable (fun ω => B i j * (Z ω i * Z ω j)) μ`
- Checked inside [C26.trIsotropicMean / row](C26.lean#L25917) · `(i) : Integrable (fun ω => ∑ j, B i j * (Z ω i * Z ω j)) μ`

## Theorem 49.17 · An unbiased correction for every fixed pilot.

Let Q have orthonormal columns and let Z have the stated isotropic law with Q fixed. Add the trace of the compression to the dot product of DZ with its image under A. This estimate is integrable and has mean equal to the trace of A.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 294 · EPUB c49.xhtml · [C26.trFixedPilot](C26.lean#L25941)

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

- Checked inside [C26.trFixedPilot / both](C26.lean#L25955) · `: Integrable Y μ ∧ (∫ ω, Y ω ∂μ) = B.trace`
- Checked inside [C26.trFixedPilot / eq](C26.lean#L25957) · `: T = fun ω => c + Y ω`

## Example 49.18 · Isotropic with a nonzero mean.

In n positive dimensions choose j uniformly and use the jth coordinate vector scaled by the square root of n. Every coordinate has positive mean. The matrix of second moments is the identity.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 295 · EPUB c49.xhtml · [C26.trSpikeLaw](C26.lean#L25986)

```lean
theorem trSpikeLaw (hn : 0 < n) :
    (∀ i : Fin n, 0 < (∑ j, trSpike j i) / (n : ℝ)) ∧
    (∀ i k : Fin n, (∑ j, trSpike j i * trSpike j k) /
      (n : ℝ) = if i = k then 1 else 0)
```

- Checked inside [C26.trSpikeLaw / pos](C26.lean#L25990) · `: 0 < (n : ℝ)`
- Checked inside [C26.trSpikeLaw / e](C26.lean#L25993) · `: (∑ j, trSpike j i) = Real.sqrt (n : ℝ)`

## Counterexample 49.19 · An isotropic probe with zero residual.

Estimate the trace of the identity in dimension n greater than one. Use the same j to choose both the coordinate probe of Example 49.18 and the single unscaled basis column. The algorithm returns one for every j. The trace is n.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 295 · EPUB c49.xhtml · [C26.trSpikeBias](C26.lean#L26019)

```lean
theorem trSpikeBias (hn : 1 < n) (j : Fin n) :
    let Q := trPilotColumn j
    let A : Matrix (Fin n) (Fin n) ℝ := 1
    let u := (1 - Q * Qᵀ) *ᵥ trSpike j
    Qᵀ * Q = 1 ∧ u = 0 ∧
    (Qᵀ * A * Q).trace + dotProduct u (A *ᵥ u) = 1 ∧
    A.trace = (n : ℝ) ∧ 1 < A.trace
```

- Checked inside [C26.trSpikeBias / gram](C26.lean#L26027) · `: Qᵀ * Q = 1`
- Checked inside [C26.trSpikeBias / e](C26.lean#L26029) · `: a = b`
- Checked inside [C26.trSpikeBias / coeff](C26.lean#L26032) · `(k : Fin 1) : (Qᵀ *ᵥ trSpike j) k = Real.sqrt (n : ℝ)`
- Checked inside [C26.trSpikeBias / zero](C26.lean#L26035) · `: u = 0`
- Checked inside [C26.trSpikeBias / t](C26.lean#L26043) · `: A.trace = (n : ℝ)`

## Lemma 49.20 · Integrating any reading of the signs.

If Z has the uniform law on the full sign cube, the expectation of any real function of Z is its sum over the cube divided by the number of vertices.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 296 · EPUB c49.xhtml · [C26.trUniformCube](C26.lean#L26069)

```lean
theorem trUniformCube [DecidableEq ι] (Z : Ω → ι → Bool)
    (law : HasLaw Z (uniformOn Set.univ) μ)
    (f : (ι → Bool) → ℝ) :
    (∫ ω, f (Z ω) ∂μ) =
      (∑ z, f z) / (Fintype.card (ι → Bool) : ℝ)
```

- Checked inside [C26.trUniformCube / fm](C26.lean#L26074) · `: Measurable f`
- Checked inside [C26.trUniformCube / unif](C26.lean#L26075) · `: uniformOn (Set.univ : Set (ι → Bool)) = (Fintype.card (ι → Bool) : ENNReal)⁻¹ • Measure.count`

## Proposition 49.21 · Transporting the census.

For a fixed real symmetric matrix B, the quadratic reading of a uniform sign probe on any probability space is square integrable with mean the trace. Its variance is twice E(B) less twice the sum of its squared diagonal entries.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 296 · EPUB c49.xhtml · [C26.trSignsOnSpace](C26.lean#L26094)

```lean
theorem trSignsOnSpace (B : Matrix ι ι ℝ) (sym : Bᵀ = B)
    (Z : Ω → ι → Bool) (law : HasLaw Z (uniformOn Set.univ) μ) :
    let T := fun ω => trRealProbe B (Z ω)
    MemLp T 2 μ ∧ (∫ ω, T ω ∂μ) = B.trace ∧
    variance T μ = 2 * (trEnergy B - ∑ i, (B i i)^2)
```

- Checked inside [C26.trSignsOnSpace / bm](C26.lean#L26100) · `: Measurable (trRealProbe B)`
- Checked inside [C26.trSignsOnSpace / tm](C26.lean#L26101) · `: AEMeasurable T μ`
- Checked inside [C26.trSignsOnSpace / square](C26.lean#L26104) · `: MemLp T 2 μ`
- Checked inside [C26.trSignsOnSpace / entry](C26.lean#L26107) · `(i j) : B i j = B j i`
- Checked inside [C26.trSignsOnSpace / mean](C26.lean#L26109) · `: (∫ ω, T ω ∂μ) = B.trace`

## Theorem 49.22 · The conditional error of s corrections.

Fix real symmetric A and a basis Q with orthonormal columns. Take s positive, with pairwise independent uniform sign probes. Add the exact trace contribution to the average of the s complementary readings. This estimator is square integrable, its mean is the trace of A and its variance is at most twice E(DA) divided by s.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 296 · EPUB c49.xhtml · [C26.trSignCorrections](C26.lean#L26127)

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

- Checked inside [C26.trSignCorrections / dt](C26.lean#L26142) · `: Dᵀ = D`
- Checked inside [C26.trSignCorrections / bt](C26.lean#L26143) · `: Bᵀ = B`
- Checked inside [C26.trSignCorrections / eq](C26.lean#L26146) · `(i : Fin s) : X i = trRealProbe B ∘ Z i`
- Checked inside [C26.trSignCorrections / fm](C26.lean#L26150) · `: Measurable (trRealProbe B)`
- Checked inside [C26.trSignCorrections / pair](C26.lean#L26151) · `: Pairwise fun i j => IndepFun (X i) (X j) μ`
- Checked inside [C26.trSignCorrections / moments](C26.lean#L26156) · `(i : Fin s) : MemLp (X i) 2 μ ∧ (∫ ω, X i ω ∂μ) = B.trace ∧ variance (X i) μ = v`

## Proposition 49.23 · Finite pilot laws.

Suppose a pilot has finitely many possible outputs with nonnegative probabilities adding to one. For each output take a square-integrable estimate with mean t on its own probe space. The weighted mean of the estimates is t and the mean squared error of the two-stage procedure is the weighted sum of the probe variances.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 297 · EPUB c49.xhtml · [C26.trPilotRisk](C26.lean#L26192)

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

- Checked inside [C26.trPilotRisk / e](C26.lean#L26205) · `: MemLp (fun x => T j x - t) 2 (μ j)`

## Corollary 49.24 · Budget the average residual.

Suppose the hypotheses of Proposition 49.23 hold and the jth variance is at most twice a nonnegative amount eⱼ divided by a fixed positive probe count s. If the weighted average of these amounts is at most L then the unconditional mean squared error is at most 2L/s.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 297 · EPUB c49.xhtml · [C26.trAverageResidual](C26.lean#L26219)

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

- Checked inside [C26.trAverageResidual / pos](C26.lean#L26230) · `: 0 < (s : ℝ)`

## Theorem 49.25 · No between-pilot term.

Let T be a square-integrable estimate on a probability space. If its conditional mean given G equals a constant t almost surely, its mean is t and its variance equals the integral of its conditional variance. This is also its mean squared error about t.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 298 · EPUB c49.xhtml · [C26.trJointPilot](C26.lean#L26258)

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

- Checked inside [C26.trJointPilot / mean](C26.lean#L26269) · `: (∫ ω, T ω ∂μ) = t`
- Checked inside [C26.trJointPilot / agree](C26.lean#L26272) · `: E =ᵐ[μ] fun ω => (T ω - t)^2`
- Checked inside [C26.trJointPilot / centered](C26.lean#L26276) · `: MemLp (fun ω => T ω - t) 2 μ`
- Checked inside [C26.trJointPilot / int](C26.lean#L26278) · `: Integrable E μ`
- Checked inside [C26.trJointPilot / total](C26.lean#L26281) · `: (∫ ω, V ω ∂μ) = ∫ ω, (T ω - t)^2 ∂μ`

## Example 49.26 · A pilot returning no columns.

If the pilot fails, use the empty basis. The compression has trace zero and the complementary probe is the original probe. In particular no division by the number of columns is required.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 298 · EPUB c49.xhtml · [C26.trNoColumns](C26.lean#L26300)

```lean
theorem trNoColumns {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (z : ι → ℝ) :
    let Q : Matrix ι (Fin 0) ℝ := 0
    Qᵀ * Q = 1 ∧ Q * Qᵀ = 0 ∧ (Qᵀ * A * Q).trace = 0 ∧
      (1 - Q * Qᵀ) *ᵥ z = z
```


## Exercise 49.27 · What disappears with the failures? ★★★

A pilot returns the full basis or no basis with equal probabilities. The matrix has both diagonal entries zero and both off-diagonal entries one. Use one fresh uniform sign pair on the empty branch. What mean squared error does one obtain if only full-basis runs are reported? Compare it with the error of the procedure on all runs.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 298 · EPUB c49.xhtml · [C26.trDroppedRuns](C26.lean#L26322)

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

Checked inline · 49. Pay exactly for a subspace · PDF code p. 298 · EPUB c49.xhtml · [C26.trOneRowLaw](C26.lean#L26350)

```lean
theorem trOneRowLaw (a : ι → ℝ) (Z : Ω → ι → Bool)
    (law : HasLaw Z (uniformOn Set.univ) μ) :
    let U := trRowReading a ∘ Z
    let t := ∑ i, (a i)^2
    MemLp U 2 μ ∧ (∫ ω, U ω ∂μ) = t ∧
      variance U μ = 2*(t^2 - ∑ i, (a i)^4)
```

- Checked inside [C26.trOneRowLaw / sym](C26.lean#L26358) · `: Bᵀ = B`
- Checked inside [C26.trOneRowLaw / eq](C26.lean#L26361) · `: U = fun ω => trRealProbe B (Z ω)`
- Checked inside [C26.trOneRowLaw / ht](C26.lean#L26365) · `: B.trace = t`
- Checked inside [C26.trOneRowLaw / he](C26.lean#L26366) · `: trEnergy B = t^2`
- Checked inside [C26.trOneRowLaw / hd](C26.lean#L26367) · `: (∑ i, (B i i)^2) = ∑ i, (a i)^4`
- Checked inside [C26.trOneRowLaw / h](C26.lean#L26369) · `:= trSignsOnSpace B sym Z law`

## Theorem 49.29 · The exact cost of averaging sign rows.

For m positive, average the readings of m pairwise independent uniform rows. This average is square integrable, has mean t, and has variance 2(t²−d)/m. For positive t and positive ε, the probability of absolute error at least εt is at most 2/(mε²).

Checked inline · 49. Pay exactly for a subspace · PDF code p. 299 · EPUB c49.xhtml · [C26.trRowAverage](C26.lean#L26379)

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

- Checked inside [C26.trRowAverage / fm](C26.lean#L26392) · `: Measurable (trRowReading a)`
- Checked inside [C26.trRowAverage / pair](C26.lean#L26393) · `: Pairwise fun i j => IndepFun (X i) (X j) μ`
- Checked inside [C26.trRowAverage / sq](C26.lean#L26397) · `(i) : MemLp (X i) 2 μ`
- Checked inside [C26.trRowAverage / mean](C26.lean#L26398) · `(i) : (∫ ω, X i ω ∂μ) = t`
- Checked inside [C26.trRowAverage / vr](C26.lean#L26400) · `(i) : variance (X i) μ = v`
- Checked inside [C26.trRowAverage / d](C26.lean#L26406) · `: 0 ≤ ∑ i, (a i)^4`

## Proposition 49.30 · The normalization occurs before squaring.

Divide each signed row dot product by √m for m positive. At every outcome the sum of the resulting squares is exactly the average in Theorem 49.29.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 299 · EPUB c49.xhtml · [C26.trRowsScaled](C26.lean#L26418)

```lean
omit [LinearOrder ι] in
theorem trRowsScaled {Δ : Type} {m : ℕ} (hm : 0 < m) (a : ι → ℝ)
    (Z : Fin m → Δ → ι → Bool) (ω : Δ) :
    (∑ i, ((∑ j, a j * trCoordinate (Z i ω) j) /
      Real.sqrt (m : ℝ))^2) =
    trBatch (fun i => trRowReading a ∘ Z i) ω
```

- Checked inside [C26.trRowsScaled / h](C26.lean#L26423) · `: 0 < (m : ℝ)`

## Exercise 49.31 · Spending a failure budget. ★★

For positive ε and δ, show that the row count test m ≥ 2/(δε²) makes the probability of relative error exceeding ε at most δ. Use the same random rows. Explain why a strict error event causes no difficulty.

Checked inline · 49. Pay exactly for a subspace · PDF code p. 299 · EPUB c49.xhtml · [C26.trRowsBudget](C26.lean#L26437)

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

- Checked inside [C26.trRowsBudget / h](C26.lean#L26447) · `:= (trRowAverage hm a Z law ind).2.2.2 ht ε he`
- Checked inside [C26.trRowsBudget / step](C26.lean#L26452) · `:= (div_le_iff₀ (by positivity : 0 < δ*ε^2)).mp enough`

## Lemma 50.1 · A finite spectral tail estimate.

Suppose every member x of a finite list satisfies hx ≤ t and the sum is at most t. Then h times the sum of squares is at most t squared.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 300 · EPUB c50.xhtml · [C26.trTailBound](C26.lean#L26485)

```lean
theorem trTailBound (xs : List Nat) (h t : Nat)
    (a : ∀ x ∈ xs, h*x ≤ t) (b : xs.sum ≤ t) :
    h * trTail xs ≤ t*t
```


## Proposition 50.2 · Clear the probability bound.

With the stated k and s, nine times the numerator of the Chebyshev estimate is at most the denominator. The maximum product count is 30u+2.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 300 · EPUB c50.xhtml · [C26.trHutch](C26.lean#L26509)

```lean
theorem trHutch (u : Nat) :
    9*(4*(u*u)) ≤ (6*u)*(6*u+1) ∧
    2*(2*(6*u)+1)+6*u = 30*u+2
```

- Checked inside [C26.trHutch / h](C26.lean#L26513) · `: 6*u*(6*u) = 36*(u*u)`

## Exercise 50.3 · A break-even check. ★★

For reciprocal accuracy u compare this conservative budget with the single-group sign bound of Chapter 48. Determine when the displayed linear budget is no larger than the quadratic one for positive integer u.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 301 · EPUB c50.xhtml · [C26.trBreakEven](C26.lean#L26528)

```lean
theorem trBreakEven (u : Nat) (h : 2 ≤ u) :
    30*u+2 ≤ 16*(u*u)
```

- Checked inside [C26.trBreakEven / e](C26.lean#L26530) · `:= Nat.mul_le_mul_right u h`

## Exercise 50.4 · A fixed total budget. ★★★

Suppose the available count beyond two is 8k₀ and you can choose k and s with 4k+s = 8k₀. Show that the simplified variance denominator ks is maximized at k equal to k₀.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 301 · EPUB c50.xhtml · [C26.trBalance](C26.lean#L26542)

```lean
theorem trBalance (k s u : Int) (h : 4*k+s = 8*u) :
    k*s ≤ 4*(u*u)
```

- Checked inside [C26.trBalance / p](C26.lean#L26544) · `: 0 ≤ (k-u)*(k-u)`
- Checked inside [C26.trBalance / f](C26.lean#L26548) · `: 0 ≤ -(k-u)`
- Checked inside [C26.trBalance / q](C26.lean#L26550) · `:= congrArg (fun z => k*z) h`

## Corollary 50.5 · The complete crossover test.

For positive integer u, the linear count is no larger exactly for u at least two.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 301 · EPUB c50.xhtml · [C26.trCrossover](C26.lean#L26563)

```lean
theorem trCrossover (u : ℕ) (hu : 0 < u) :
    (30*u+2 ≤ 16*(u*u) ↔ 2 ≤ u) ∧
    30*1+2 = 32 ∧ 16*(1*1) = 16 ∧
    30*2+2 = 62 ∧ 16*(2*2) = 64
```

- Checked inside [C26.trCrossover / he](C26.lean#L26570) · `: u = 1`

## Proposition 50.6 · When the maximum is attained.

For a positive integer u and nonnegative integer counts satisfying 4k+s = 8u, the unique maximizer of ks is k = u and s = 4u. This pair also has strictly positive counts.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 301 · EPUB c50.xhtml · [C26.trOptimalSplit](C26.lean#L26581)

```lean
theorem trOptimalSplit (k s u : ℕ) (hu : 0 < u)
    (h : 4*k+s = 8*u) :
    4*(u:ℤ)^2 - (k:ℤ)*s = 4*((k:ℤ)-u)^2 ∧
    0 < 4*u ∧ 4*u+4*u = 8*u ∧ u*(4*u) = 4*u^2 ∧
    k*s ≤ 4*u^2 ∧ (k*s = 4*u^2 ↔ k = u ∧ s = 4*u)
```

- Checked inside [C26.trOptimalSplit / he](C26.lean#L26586) · `: (s:ℤ) = 8*u - 4*k`
- Checked inside [C26.trOptimalSplit / gap](C26.lean#L26587) · `: 4*(u:ℤ)^2 - (k:ℤ)*s = 4*((k:ℤ)-u)^2`
- Checked inside [C26.trOptimalSplit / hb](C26.lean#L26591) · `:= trBalance k s u (by omega)`
- Checked inside [C26.trOptimalSplit / hz](C26.lean#L26596) · `: (k:ℤ)*s = 4*(u:ℤ)^2`
- Checked inside [C26.trOptimalSplit / hk](C26.lean#L26599) · `:= sub_eq_zero.mp (sq_eq_zero_iff.mp hz')`

## Lemma 50.7 · The price of a place in line.

Let a be a decreasing list of n nonnegative real numbers, allowing ties, with sum t. At every index j at least k, the quantity (k+1)aⱼ is at most t. Hence k+1 times the sum of squares from index k onward is at most t².

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 302 · EPUB c50.xhtml · [C26.trSortedCap](C26.lean#L26619)

```lean
theorem trSortedCap {n : ℕ} (a : Fin n → ℝ)
    (nn : ∀ i, 0 ≤ a i) (ord : Antitone a) (k : ℕ) :
    let t := ∑ i, a i
    (∀ j : Fin n, k ≤ j.val → ((k : ℝ)+1) * a j ≤ t) ∧
    ((k : ℝ)+1) * (∑ j : Fin n with k ≤ j.val, (a j)^2) ≤ t^2
```

- Checked inside [C26.trSortedCap / sub](C26.lean#L26625) · `(S : Finset (Fin n)) : ∑ i ∈ S, a i ≤ t`
- Checked inside [C26.trSortedCap / cap](C26.lean#L26628) · `(j : Fin n) (hj : k ≤ j.val) : ((k : ℝ)+1) * a j ≤ t`

## Theorem 50.8 · A tail bound in trace units.

For a real positive semidefinite matrix let a be the list of its eigenvalues in decreasing order, with multiplicity. The squared tail after k entries is at most the squared trace divided by k+1.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 302 · EPUB c50.xhtml · [C26.trSpectralRemainder](C26.lean#L26664)

```lean
theorem trSpectralRemainder [DecidableEq ι] (A : Matrix ι ι ℝ)
    (h : A.PosSemidef) (k : ℕ) :
    let a := h.isHermitian.eigenvalues₀
    (∑ j : Fin (Fintype.card ι) with k ≤ j.val, (a j)^2) ≤
      A.trace^2 / ((k : ℝ)+1)
```

- Checked inside [C26.trSpectralRemainder / same](C26.lean#L26672) · `(i : ι) : h.isHermitian.eigenvalues i = a (e.symm i)`
- Checked inside [C26.trSpectralRemainder / nn](C26.lean#L26674) · `(j) : 0 ≤ a j`
- Checked inside [C26.trSpectralRemainder / le](C26.lean#L26675) · `:= h.eigenvalues_nonneg (e j)`
- Checked inside [C26.trSpectralRemainder / tot](C26.lean#L26677) · `: A.trace = ∑ j, a j`

## Corollary 50.9 · No relative scale.

A positive semidefinite real matrix has trace zero if and only if the matrix vanishes.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 302 · EPUB c50.xhtml · [C26.trNoScale](C26.lean#L26693)

```lean
theorem trNoScale [LinearOrder ι] (A : Matrix ι ι ℝ) (h : A.PosSemidef) :
    A.trace = 0 ↔ A = 0
```

- Checked inside [C26.trNoScale / cap](C26.lean#L26698) · `:= (trRealBudget A h).2`

## Proposition 50.10 · A dimension cap.

For any square matrix A the trace is the sum of the dot products of coordinate vectors with their images under A. In dimension at most 30u+2 this computation uses at most the stated budget of products even if positivity is unavailable.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 302 · EPUB c50.xhtml · [C26.trCoordinatesExact](C26.lean#L26711)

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

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 303 · EPUB c50.xhtml · [C26.trOneResidual](C26.lean#L26743)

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

- Checked inside [C26.trOneResidual / bound](C26.lean#L26754) · `:= integral_mono_ae int ((ok.const_mul (2 : ℝ)).div_const s) risk`

## Corollary 50.12 · Two factors in the denominator.

Under the preceding hypotheses with expected F at most 2t²/(k+1), the mean squared error is at most 4t² divided by s(k+1), for any natural k.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 303 · EPUB c50.xhtml · [C26.trTwoFactors](C26.lean#L26768)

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

- Checked inside [C26.trTwoFactors / hk](C26.lean#L26780) · `: 0 < (k : ℝ)+1`
- Checked inside [C26.trTwoFactors / pay](C26.lean#L26781) · `:= (le_div_iff₀ hk).mp pilot`

## Lemma 50.13 · Choosing a reciprocal.

Given positive real accuracy ε, take the least natural u at least 1/ε. Then u is positive, uε is at least one, and the budget 30u+2 is strictly less than 30/ε+32.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 303 · EPUB c50.xhtml · [C26.trReciprocal](C26.lean#L26796)

```lean
theorem trReciprocal (ε : ℝ) (he : 0 < ε) :
    let u := ⌈1/ε⌉₊
    0 < u ∧ 1 ≤ (u : ℝ)*ε ∧
      30*(u : ℝ)+2 < 30/ε+32
```

- Checked inside [C26.trReciprocal / p](C26.lean#L26801) · `: 0 < 1/ε`
- Checked inside [C26.trReciprocal / lo](C26.lean#L26802) · `: 1/ε ≤ (u : ℝ)`
- Checked inside [C26.trReciprocal / hi](C26.lean#L26803) · `: (u : ℝ) < 1/ε+1`

## Theorem 50.14 · One run at prescribed accuracy.

Suppose a square integrable estimate has mean t positive. Take u positive with uε at least one and ε positive. If its variance satisfies the bound of Corollary 50.12 with k and s both 6u, the probability of absolute error at least εt is at most one ninth.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 304 · EPUB c50.xhtml · [C26.trOneNinth](C26.lean#L26815)

```lean
theorem trOneNinth (T : Ω → ℝ) (sq : MemLp T 2 μ)
    {t ε : ℝ} (ht : 0 < t) (he : 0 < ε)
    (mean : (∫ ω, T ω ∂μ) = t) (u : ℕ) (hu : 0 < u)
    (rounds : 1 ≤ (u : ℝ)*ε)
    (cap : variance T μ ≤
      4*t^2 / (6*(u : ℝ)*(6*(u : ℝ)+1))) :
    μ.real {ω | ε*t ≤ |T ω - t|} ≤ 1/9
```

- Checked inside [C26.trOneNinth / pd](C26.lean#L26823) · `: 0 < d`
- Checked inside [C26.trOneNinth / den](C26.lean#L26824) · `: 36 ≤ d*ε^2`
- Checked inside [C26.trOneNinth / q](C26.lean#L26825) · `:= mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1) rounds`
- Checked inside [C26.trOneNinth / budget](C26.lean#L26829) · `: variance T μ / (ε*t)^2 ≤ 1/9`
- Checked inside [C26.trOneNinth / prob](C26.lean#L26837) · `:= meas_ge_le_variance_div_sq sq (mul_pos he ht)`
- Checked inside [C26.trOneNinth / fin](C26.lean#L26839) · `:= prob.trans (ENNReal.ofReal_le_ofReal budget)`

## Theorem 50.15 · Independent repetitions.

Take 2r+1 mutually independent measurable outputs with the same positive mean t. Make each run with the value of u in Theorem 50.14, requiring its second moment and variance hypotheses for each output. The median is unique at each outcome. Its probability of error greater than εt is at most 1/(4·2ʳ).

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 304 · EPUB c50.xhtml · [C26.trIndependentPilots](C26.lean#L26859)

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

- Checked inside [C26.trIndependentPilots / event](C26.lean#L26871) · `(y : ℝ) : ε*t < |y-t| ↔ y ∉ Set.Icc (t-ε*t) (t+ε*t)`
- Checked inside [C26.trIndependentPilots / tail](C26.lean#L26880) · `:= trOneNinth (Y i) (sq i) ht he (mean i) u hu rounds (cap i)`
- Checked inside [C26.trIndependentPilots / incl](C26.lean#L26882) · `: {ω | Y i ω ∉ Set.Icc (t-ε*t) (t+ε*t)} ⊆ {ω | ε*t ≤ |Y i ω - t|}`

## Exercise 50.16 · A nonintegral reciprocal. ★★★

A matrix of dimension 80,000 is tested at relative accuracy 3/40. You want the confidence estimate of Theorem 50.15 to give failure probability at most one thousandth. Find the smallest r justified by the displayed bound and count the maximum products using that r. Would a single exact sweep be cheaper?

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 304 · EPUB c50.xhtml · [C26.trRoundedExample](C26.lean#L26897)

```lean
theorem trRoundedExample :
    ⌈1/((3:ℝ)/40)⌉₊ = 14 ∧
    2*(6*14)+1 = (169 : ℕ) ∧
    169+169+84 = (422 : ℕ) ∧
    (∀ r : ℕ, 1 / (4 * (2:ℝ)^r) ≤ 1/1000 ↔ 8 ≤ r) ∧
    (2*8+1)*422 = (7174 : ℕ) ∧ (7174 : ℕ) < 80000
```

- Checked inside [C26.trRoundedExample / small](C26.lean#L26911) · `:= pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show r ≤ 7 by omega)`
- Checked inside [C26.trRoundedExample / big](C26.lean#L26915) · `:= pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) large`

## Lemma 50.17 · The cubic sum pays for the square.

If nonnegative lengths bᵢ sum to at most t and the sum of their squares is f, then f² is at most t times the sum of their cubes.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 305 · EPUB c50.xhtml · [C26.trCubicGain](C26.lean#L26937)

```lean
theorem trCubicGain {ι : Type} [Fintype ι] (b : ι → ℝ)
    (nn : ∀ i, 0 ≤ b i) {t : ℝ} (mass : ∑ i, b i ≤ t) :
    (∑ i, (b i)^2)^2 ≤ t * ∑ i, (b i)^3
```

- Checked inside [C26.trCubicGain / a](C26.lean#L26941) · `(i) : x i ^ 2 = b i`
- Checked inside [C26.trCubicGain / p](C26.lean#L26942) · `(i) : x i * (x i * b i) = b i ^ 2`
- Checked inside [C26.trCubicGain / q](C26.lean#L26944) · `(i) : (x i * b i)^2 = b i ^ 3`
- Checked inside [C26.trCubicGain / cs](C26.lean#L26947) · `:= Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (fun i => x i * b i)`

## Lemma 50.18 · A comparison that tolerates a zero column.

Let R be a linear contraction annihilating the new residual column w. For any vector x, scalar c and observed coordinate z, the squared length of Rx is at most

‖x‖² − 2c z⟪x,w⟫ + c² z²‖w‖².

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 305 · EPUB c50.xhtml · [C26.trPilotTrial](C26.lean#L26964)

```lean
theorem trPilotTrial (R : E →ₗ[ℝ] E)
    (contract : ∀ y, ‖R y‖ ≤ ‖y‖)
    (x w : E) (kill : R w = 0) (c z : ℝ) :
    ‖R x‖^2 ≤ ‖x‖^2 - (2*c)*(z*⟪x,w⟫_ℝ) +
      c^2*(z^2*‖w‖^2)
```

- Checked inside [C26.trPilotTrial / le](C26.lean#L26969) · `:= contract (x - (c*z) • w)`
- Checked inside [C26.trPilotTrial / h](C26.lean#L26971) · `:= pow_le_pow_left₀ (norm_nonneg _) le 2`

## Proposition 50.19 · An expected gain from two moments.

Let the old vector x have length b. Write w for a random new column and z for one random real coordinate. Suppose R is a random linear contraction annihilating w. Assume the output squared length is integrable. The two products z⟪x,w⟫ and z²‖w‖² must also be integrable, with first mean b² and second mean at most 3f. For t positive, three times t² times the expected squared length of Rx is at most 3t²b²−2tb³+fb².

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 305 · EPUB c50.xhtml · [C26.trColumnGain](C26.lean#L26986)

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

- Checked inside [C26.trColumnGain / e](C26.lean#L26998) · `:= (integrable_const (μ := μ) (‖x‖^2)).sub (ok1.const_mul (2*c))`
- Checked inside [C26.trColumnGain / b](C26.lean#L27000) · `:= ok2.const_mul (c^2)`
- Checked inside [C26.trColumnGain / le](C26.lean#L27001) · `:= integral_mono ok (e.add b) (fun ω => trPilotTrial (R ω) (contract ω) x (w ω) (kill ω) c (z ω))`
- Checked inside [C26.trColumnGain / ub](C26.lean#L27007) · `:= le.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left second (sq_nonneg c)))`

## Theorem 50.20 · A step for the whole energy.

Suppose the lengths bᵢ are nonnegative and sum to at most t. Let f be the sum of their squares. If each expected new squared length yᵢ satisfies the conclusion of Proposition 50.19, then 3t² times the sum of the yᵢ is at most 3t²f−f².

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 306 · EPUB c50.xhtml · [C26.trWholeGain](C26.lean#L27029)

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

- Checked inside [C26.trWholeGain / total](C26.lean#L27038) · `:= Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)`

## Lemma 50.21 · A stable reciprocal estimate.

Suppose a is positive, r is at least two, rx is at most a and ay is at most ax−x². Then (r+1)y is at most a.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 306 · EPUB c50.xhtml · [C26.trGainStep](C26.lean#L27053)

```lean
theorem trGainStep {a r x y : ℝ} (ha : 0 < a) (hr : 2 ≤ r)
    (now : r*x ≤ a) (step : a*y ≤ a*x-x^2) :
    (r+1)*y ≤ a
```

- Checked inside [C26.trGainStep / rp](C26.lean#L27056) · `: 0 < r`
- Checked inside [C26.trGainStep / bound](C26.lean#L27057) · `: r^2*(a*y) ≤ (r-1)*a^2`

## Lemma 50.22 · Averaging a conditional step.

Let X be a square integrable current energy and Y an integrable next energy. Suppose that a times the conditional mean of Y given the information G is at most aX−X² almost surely. Then the ordinary means obey the recurrence in Lemma 50.21.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 306 · EPUB c50.xhtml · [C26.trGainAverage](C26.lean#L27081)

```lean
theorem trGainAverage {G : MeasurableSpace Ω} (le : G ≤ m)
    (X Y : Ω → ℝ) (sq : MemLp X 2 μ) (_int : Integrable Y μ)
    (a : ℝ)
    (step : ∀ᵐ ω ∂μ, a * (μ[Y | G]) ω ≤ a * X ω - (X ω)^2) :
    a * (∫ ω, Y ω ∂μ) ≤
      a * (∫ ω, X ω ∂μ) - (∫ ω, X ω ∂μ)^2
```

- Checked inside [C26.trGainAverage / left](C26.lean#L27087) · `: Integrable (μ[Y | G]) μ`
- Checked inside [C26.trGainAverage / lin](C26.lean#L27088) · `:= (sq.integrable (by norm_num)).const_mul a`
- Checked inside [C26.trGainAverage / quad](C26.lean#L27089) · `:= (memLp_two_iff_integrable_sq sq.aestronglyMeasurable).mp sq`
- Checked inside [C26.trGainAverage / h](C26.lean#L27091) · `:= integral_mono_ae (left.const_mul a) (lin.sub quad) step`
- Checked inside [C26.trGainAverage / nonneg](C26.lean#L27095) · `:= variance_nonneg X μ`

## Theorem 50.23 · A trace budget without a rank test.

Suppose the energies Xⱼ are square integrable, their initial mean is at most t² with t positive, and each conditional update obeys the bound of Theorem 50.20 with current energy Xⱼ. Then the expected energy after j columns is at most 3t²/(j+3). At j equal to 2k+1 this implies the pilot hypothesis of Corollary 50.12.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 307 · EPUB c50.xhtml · [C26.trPilotSchedule](C26.lean#L27106)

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

- Checked inside [C26.trPilotSchedule / all](C26.lean#L27116) · `(j : ℕ) : ((j : ℝ)+3) * (∫ ω, X j ω ∂μ) ≤ 3*t^2`
- Checked inside [C26.trPilotSchedule / gain](C26.lean#L27123) · `:= trGainAverage (le j) _ _ (sq j) ((sq (j+1)).integrable (by norm_num)) _ (step j)`
- Checked inside [C26.trPilotSchedule / bound](C26.lean#L27125) · `:= trGainStep (by positivity : 0 < 3*t^2) (by linarith [Nat.cast_nonneg (α := ℝ) j] : 2 ≤ (j : ℝ)+3) ih gain`
- Checked inside [C26.trPilotSchedule / h](C26.lean#L27135) · `:= all (2*k+1)`
- Checked inside [C26.trPilotSchedule / pos](C26.lean#L27137) · `: 0 < 2*(k : ℝ)+1+3`

## Lemma 50.24 · Integrability even at zero.

For a real symmetric matrix A the Gaussian reading ⟪z,Az⟫ has finite second moment.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 307 · EPUB c50.xhtml · [C26.trGaussianL2](C26.lean#L27167)

```lean
theorem trGaussianL2 (A : Matrix ι ι ℝ) (h : A.IsHermitian) :
    MemLp (fun z => ⟪z, A.toEuclideanLin z⟫_ℝ) 2
      (stdGaussian (EuclideanSpace ℝ ι))
```

- Checked inside [C26.trGaussianL2 / cont](C26.lean#L27173) · `: Continuous (fun z => ⟪z, A.toEuclideanLin z⟫_ℝ)`

## Theorem 50.25 · Gaussian cross term.

For two real symmetric matrices A and B the product of their readings on the same standard Gaussian vector has mean tr(A) tr(B) + 2 ∑ᵢⱼ Aᵢⱼ Bᵢⱼ.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 307 · EPUB c50.xhtml · [C26.trGaussianPair](C26.lean#L27187)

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

- Checked inside [C26.trGaussianPair / hx](C26.lean#L27196) · `: MemLp X 2 μ`
- Checked inside [C26.trGaussianPair / hy](C26.lean#L27197) · `: MemLp Y 2 μ`
- Checked inside [C26.trGaussianPair / sum](C26.lean#L27199) · `: X + Y = fun z => ⟪z, (A+B).toEuclideanLin z⟫_ℝ`
- Checked inside [C26.trGaussianPair / add](C26.lean#L27204) · `: trEnergy (A+B) = trEnergy A + trEnergy B + 2 * ∑ i, ∑ j, A i j * B i j`
- Checked inside [C26.trGaussianPair / eq](C26.lean#L27210) · `:= variance_add hx hy`

## Lemma 50.26 · The coordinates of a reading.

Over the reals a matrix reading equals the dot product of the coefficient vector with its image. Transposing the matrix leaves the reading unchanged.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 308 · EPUB c50.xhtml · [C26.trPilotDot](C26.lean#L27237)

```lean
theorem trPilotDot (B : Matrix ι ι ℝ)
    (z : EuclideanSpace ℝ ι) :
    ⟪z, B.toEuclideanLin z⟫_ℝ = dotProduct z.ofLp (B *ᵥ z.ofLp) ∧
    ⟪z, Bᵀ.toEuclideanLin z⟫_ℝ = ⟪z, B.toEuclideanLin z⟫_ℝ
```

- Checked inside [C26.trPilotDot / asDot](C26.lean#L27241) · `(M : Matrix ι ι ℝ) : ⟪z, M.toEuclideanLin z⟫_ℝ = dotProduct z.ofLp (M *ᵥ z.ofLp)`

## Theorem 50.27 · Mean of a nonsymmetric reading.

For any real square matrix the Gaussian reading is integrable and has mean equal to the trace.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 308 · EPUB c50.xhtml · [C26.trPilotMean](C26.lean#L27256)

```lean
theorem trPilotMean (B : Matrix ι ι ℝ) :
    let μ := stdGaussian (EuclideanSpace ℝ ι)
    let X := fun z => ⟪z, B.toEuclideanLin z⟫_ℝ
    Integrable X μ ∧ (∫ z, X z ∂μ) = B.trace
```

- Checked inside [C26.trPilotMean / hs](C26.lean#L27261) · `: (B+Bᵀ).IsHermitian`
- Checked inside [C26.trPilotMean / eq](C26.lean#L27265) · `: X = fun z => ⟪z, (B+Bᵀ).toEuclideanLin z⟫_ℝ / 2`

## Theorem 50.28 · Two tests of a single coordinate.

For a real symmetric matrix B, the mean of zᵢ(Bz)ᵢ is Bᵢᵢ. The mean of zᵢ² times the full reading is tr(B)+2Bᵢᵢ. Both products are integrable.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 308 · EPUB c50.xhtml · [C26.trPilotCoordinate](C26.lean#L27283)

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

- Checked inside [C26.trPilotCoordinate / sym](C26.lean#L27293) · `: J.IsHermitian`
- Checked inside [C26.trPilotCoordinate / pick](C26.lean#L27296) · `(z : EuclideanSpace ℝ ι) (v : ι → ℝ) : dotProduct z.ofLp (J *ᵥ v) = z i * v i`
- Checked inside [C26.trPilotCoordinate / jz](C26.lean#L27301) · `(z : EuclideanSpace ℝ ι) : ⟪z, J.toEuclideanLin z⟫_ℝ = (z i)^2`
- Checked inside [C26.trPilotCoordinate / tr](C26.lean#L27304) · `: (J*B).trace = B i i`
- Checked inside [C26.trPilotCoordinate / single](C26.lean#L27310) · `: (∑ a, ∑ b, J a b * B a b) = B i i`
- Checked inside [C26.trPilotCoordinate / eq](C26.lean#L27317) · `: X = fun z => ⟪z,(J*B).toEuclideanLin z⟫_ℝ`
- Checked inside [C26.trPilotCoordinate / pair](C26.lean#L27322) · `:= trGaussianPair J B sym h`
- Checked inside [C26.trPilotCoordinate / unit](C26.lean#L27323) · `: J.trace = 1`

## Theorem 50.29 · The two moments for any residual matrix.

Let M have columns xᵢ with total squared length f. Put w = Mz for a standard Gaussian vector z. The mean of zᵢ⟪xᵢ,w⟫ is ‖xᵢ‖². The mean of zᵢ²‖w‖² is f+2‖xᵢ‖², at most 3f. Both products are integrable.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 309 · EPUB c50.xhtml · [C26.trPilotMoments](C26.lean#L27343)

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

- Checked inside [C26.trPilotMoments / sym](C26.lean#L27356) · `: B.IsHermitian`
- Checked inside [C26.trPilotMoments / d](C26.lean#L27359) · `(j : ι) : B j j = ‖x j‖^2`
- Checked inside [C26.trPilotMoments / tr](C26.lean#L27364) · `: B.trace = f`
- Checked inside [C26.trPilotMoments / ip](C26.lean#L27365) · `(u v : EuclideanSpace ℝ κ) : ⟪u,v⟫_ℝ = dotProduct u.ofLp v.ofLp`
- Checked inside [C26.trPilotMoments / atI](C26.lean#L27369) · `(z : EuclideanSpace ℝ ι) : (B *ᵥ z.ofLp) i = ⟪x i, w z⟫_ℝ`
- Checked inside [C26.trPilotMoments / readB](C26.lean#L27375) · `(z : EuclideanSpace ℝ ι) : ⟪z, B.toEuclideanLin z⟫_ℝ = ‖w z‖^2`
- Checked inside [C26.trPilotMoments / h](C26.lean#L27380) · `:= trPilotCoordinate B sym i`
- Checked inside [C26.trPilotMoments / cap](C26.lean#L27383) · `: ‖x i‖^2 ≤ f`

## Lemma 50.30 · The range and kernel of the update.

R(w) kills w, maps every vector into the perpendicular space and fixes that space. At zero it is the identity.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 310 · EPUB c50.xhtml · [C26.trRejectRange](C26.lean#L27420)

```lean
theorem trRejectRange (w : E) :
    trReject w w = 0 ∧
    (∀ x, ⟪trReject w x,w⟫_ℝ = 0) ∧
    (∀ x, ⟪x,w⟫_ℝ = 0 → trReject w x = x) ∧
    (w = 0 → ∀ x, trReject w x = x)
```

- Checked inside [C26.trRejectRange / nz](C26.lean#L27428) · `: ‖w‖^2 ≠ 0`

## Proposition 50.31 · No growth in any column.

The squared length of x splits into the squared lengths of R(w)x and x−R(w)x. The update is a contraction.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 310 · EPUB c50.xhtml · [C26.trRejectLength](C26.lean#L27446)

```lean
theorem trRejectLength (w x : E) :
    ‖x‖^2 = ‖trReject w x‖^2 + ‖x - trReject w x‖^2 ∧
    ‖trReject w x‖ ≤ ‖x‖
```

- Checked inside [C26.trRejectLength / diff](C26.lean#L27449) · `: x - trReject w x = (⟪x,w⟫_ℝ / ‖w‖^2) • w`
- Checked inside [C26.trRejectLength / orth](C26.lean#L27452) · `: ⟪trReject w x, x - trReject w x⟫_ℝ = 0`
- Checked inside [C26.trRejectLength / eq](C26.lean#L27455) · `:= norm_add_sq_real (trReject w x) (x - trReject w x)`
- Checked inside [C26.trRejectLength / split](C26.lean#L27456) · `: trReject w x + (x - trReject w x) = x`

## Lemma 50.32 · Measurable at a rank change.

For measurable old column and direction the updated column is measurable. For a fixed old column its new squared length is integrable on every probability space.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 310 · EPUB c50.xhtml · [C26.trRejectMeasurable](C26.lean#L27472)

```lean
theorem trRejectMeasurable (x w : Ω → E)
    (hx : Measurable x) (hw : Measurable w) :
    Measurable (fun ω => trReject (w ω) (x ω)) ∧
    ∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (a : E),
      Integrable (fun ω => ‖trReject (w ω) a‖^2) μ
```

- Checked inside [C26.trRejectMeasurable / update](C26.lean#L27477) · `(y : Ω → E) (m : Measurable y) : Measurable (fun ω => trReject (w ω) (y ω))`
- Checked inside [C26.trRejectMeasurable / ma](C26.lean#L27484) · `:= update (fun _ => a) measurable_const`

## Theorem 50.33 · The residual after one Gaussian product.

Suppose the sum of the lengths of the columns xᵢ is at most a positive number t. Write f for their total squared length. After one update with a standard Gaussian vector the total squared length is integrable. Its expectation multiplied by 3t² is at most 3t²f−f². The new sum of lengths is at most t on every outcome.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 311 · EPUB c50.xhtml · [C26.trOneGaussianStep](C26.lean#L27523)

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

- Checked inside [C26.trOneGaussianStep / hm](C26.lean#L27534) · `: Measurable (trFresh x)`
- Checked inside [C26.trOneGaussianStep / ok](C26.lean#L27536) · `(i) : Integrable (fun z => ‖trUpdated x z i‖^2) μ`
- Checked inside [C26.trOneGaussianStep / small](C26.lean#L27539) · `(z) (u : EuclideanSpace ℝ κ) : ‖step z u‖ ≤ ‖u‖`
- Checked inside [C26.trOneGaussianStep / kill](C26.lean#L27541) · `(z) : step z (trFresh x z) = 0`
- Checked inside [C26.trOneGaussianStep / bound](C26.lean#L27544) · `(i) : 3*t^2 * (∫ z, ‖trUpdated x z i‖^2 ∂μ) ≤ 3*t^2*‖x i‖^2 - 2*t*‖x i‖^3 + f*‖x i‖^2`
- Checked inside [C26.trOneGaussianStep / m](C26.lean#L27547) · `:= trPilotMoments M i`

## Lemma 50.34 · An envelope for the energy.

Both L and F are measurable. If L(x) ≤ t then F(x) is between zero and t². Under any probability law with this budget almost surely, F is square integrable.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 311 · EPUB c50.xhtml · [C26.trFuelBound](C26.lean#L27586)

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

- Checked inside [C26.trFuelBound / sm](C26.lean#L27594) · `: Continuous (trSize (ι`
- Checked inside [C26.trFuelBound / fm](C26.lean#L27597) · `: Continuous (trFuel (ι`
- Checked inside [C26.trFuelBound / bound](C26.lean#L27600) · `(x : ι → EuclideanSpace ℝ κ) (hx : trSize x ≤ t) : 0 ≤ trFuel x ∧ trFuel x ≤ t^2`
- Checked inside [C26.trFuelBound / pos](C26.lean#L27603) · `: 0 ≤ trSize x`

## Lemma 50.35 · Joint measurability of one draw.

The map taking the pair (x,z) to the entire updated family U(x,z) is measurable.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 312 · EPUB c50.xhtml · [C26.trPairMeasurable](C26.lean#L27630)

```lean
theorem trPairMeasurable :
    Measurable (fun p : (ι → EuclideanSpace ℝ κ) ×
      EuclideanSpace ℝ ι => trUpdated p.1 p.2)
```

- Checked inside [C26.trPairMeasurable / fresh](C26.lean#L27633) · `: Continuous (fun p : (ι → EuclideanSpace ℝ κ) × EuclideanSpace ℝ ι => trFresh p.1 p.2)`

## Theorem 50.36 · Averaging a fresh draw.

If the old state has budget L ≤ t almost surely for t positive, the next state has the same budget almost surely. Write m and m′ for the respective mean energies. Then 3t²m′ ≤ 3t²m−m².

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 312 · EPUB c50.xhtml · [C26.trAdvanceGain](C26.lean#L27673)

```lean
theorem trAdvanceGain
    (μ : Measure (ι → EuclideanSpace ℝ κ))
    [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 < t)
    (budget : ∀ᵐ x ∂μ, trSize x ≤ t) :
    (∀ᵐ x ∂trAdvance μ, trSize x ≤ t) ∧
    3*t^2 * (∫ x, trFuel x ∂trAdvance μ) ≤
      3*t^2 * (∫ x, trFuel x ∂μ) - (∫ x, trFuel x ∂μ)^2
```

- Checked inside [C26.trAdvanceGain / hm](C26.lean#L27683) · `: Measurable U`
- Checked inside [C26.trAdvanceGain / law](C26.lean#L27684) · `: trAdvance μ = (μ.prod γ).map U`
- Checked inside [C26.trAdvanceGain / prob](C26.lean#L27685) · `: IsProbabilityMeasure (trAdvance μ)`
- Checked inside [C26.trAdvanceGain / kept](C26.lean#L27689) · `: ∀ᵐ x ∂trAdvance μ, trSize x ≤ t`
- Checked inside [C26.trAdvanceGain / int](C26.lean#L27697) · `: Integrable trFuel (trAdvance μ)`
- Checked inside [C26.trAdvanceGain / joint](C26.lean#L27700) · `: Integrable (fun p => trFuel (U p)) (μ.prod γ)`
- Checked inside [C26.trAdvanceGain / lin](C26.lean#L27704) · `:= (sq.integrable (by norm_num)).const_mul (3*t^2)`
- Checked inside [C26.trAdvanceGain / quad](C26.lean#L27705) · `:= (memLp_two_iff_integrable_sq sq.aestronglyMeasurable).mp sq`
- Checked inside [C26.trAdvanceGain / lower](C26.lean#L27707) · `:= joint.integral_prod_left.const_mul (3*t^2)`
- Checked inside [C26.trAdvanceGain / gain](C26.lean#L27708) · `:= integral_mono_ae lower (lin.sub quad) (by filter_upwards [budget] with x hx exact (trOneGaussianStep x ht hx).2.1)`
- Checked inside [C26.trAdvanceGain / v](C26.lean#L27713) · `:= variance_nonneg trFuel μ`

## Theorem 50.37 · Energy after j independent draws.

For a deterministic initial family with L(x) ≤ t and t positive, μⱼ is a probability law supported on families of budget at most t. Its mean energy is at most 3t²/(j+3).

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 313 · EPUB c50.xhtml · [C26.trEvolutionBound](C26.lean#L27742)

```lean
theorem trEvolutionBound (x : ι → EuclideanSpace ℝ κ)
    {t : ℝ} (ht : 0 < t) (mass : trSize x ≤ t) (j : ℕ) :
    IsProbabilityMeasure (trEvolution x j) ∧
    (∀ᵐ y ∂trEvolution x j, trSize y ≤ t) ∧
    (∫ y, trFuel y ∂trEvolution x j) ≤ 3*t^2 / ((j : ℝ)+3)
```

- Checked inside [C26.trEvolutionBound / init](C26.lean#L27751) · `: ∀ᵐ y ∂Measure.dirac x, trSize y ≤ t`
- Checked inside [C26.trEvolutionBound / h](C26.lean#L27766) · `:= trGainStep (by positivity : 0 < 3*t^2) (by linarith [Nat.cast_nonneg (α := ℝ) j] : 2 ≤ (j : ℝ)+3) energy gain`

## Exercise 50.38 · Match the pilot width. ★★

With the same initial budget, take 2k+1 draws for a natural number k. Show that the resulting mean energy meets the target 2t²/(k+1) of Corollary 50.12. Does this include k equal to zero?

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 313 · EPUB c50.xhtml · [C26.trEvolutionWidth](C26.lean#L27781)

```lean
theorem trEvolutionWidth (x : ι → EuclideanSpace ℝ κ)
    {t : ℝ} (ht : 0 < t) (mass : trSize x ≤ t) (k : ℕ) :
    (∫ y, trFuel y ∂trEvolution x (2*k+1)) ≤
      2*t^2 / ((k : ℝ)+1)
```


## Proposition 50.39 · Count by rows in a moving basis.

For any real rectangular matrix M and orthonormal input basis b the sum of the squared lengths of M bᵢ equals the sum of the squares of all entries of M.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 313 · EPUB c50.xhtml · [C26.trBasisEnergy](C26.lean#L27811)

```lean
theorem trBasisEnergy (M : Matrix κ ι ℝ)
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) :
    trFuel (fun i => M.toEuclideanLin (b i)) = trEnergy M
```

- Checked inside [C26.trBasisEnergy / readRow](C26.lean#L27815) · `(i : ι) (a : κ) : M.toEuclideanLin (b i) a = ⟪b i,row a⟫_ℝ`

## Theorem 50.40 · Start from the trace.

Suppose A is real positive semidefinite, b is an orthonormal eigenbasis and xᵢ equals A bᵢ. The length of xᵢ equals its eigenvalue. Consequently L(x) equals the trace of A. If the trace is positive, after 2k+1 fresh Gaussian updates the mean energy is at most twice the squared trace divided by k+1.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 314 · EPUB c50.xhtml · [C26.trEigenStart](C26.lean#L27836)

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

- Checked inside [C26.trEigenStart / act](C26.lean#L27845) · `(i) : x i = h.isHermitian.eigenvalues i • b i`
- Checked inside [C26.trEigenStart / len](C26.lean#L27848) · `(i) : ‖x i‖ = h.isHermitian.eigenvalues i`
- Checked inside [C26.trEigenStart / sum](C26.lean#L27851) · `: trSize x = A.trace`

## Corollary 50.41 · The energy that the pilot controls.

For the same A and eigenbasis b, let D be any matrix whose action never increases a length. Write yᵢ for D acting on A bᵢ. Each length is at most the associated eigenvalue, L(y) is at most the trace of A and F(y) equals the squared Frobenius norm of DA.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 314 · EPUB c50.xhtml · [C26.trResidualBasis](C26.lean#L27864)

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

- Checked inside [C26.trResidualBasis / eq](C26.lean#L27877) · `: y = fun i => (D * A).toEuclideanLin (b i)`

## Lemma 50.42 · Insert one product into a span.

Let T be the sum of S and the line spanned by v. Put w = Dₛv. Then Dₜx = R(w)Dₛx for every x, including when v lies in S.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 314 · EPUB c50.xhtml · [C26.trInsertDirection](C26.lean#L27914)

```lean
theorem trInsertDirection (S : Submodule ℝ E) (x v : E) :
    trOutside (S ⊔ ℝ ∙ v) x =
      trReject (trOutside S v) (trOutside S x)
```

- Checked inside [C26.trInsertDirection / eq](C26.lean#L27921) · `: q = trOutside S x - c • w`
- Checked inside [C26.trInsertDirection / perp](C26.lean#L27922) · `(y : E) : trOutside S y ∈ S.orthogonal`
- Checked inside [C26.trInsertDirection / hq](C26.lean#L27924) · `: q ∈ S.orthogonal`
- Checked inside [C26.trInsertDirection / hs](C26.lean#L27927) · `: ∀ a ∈ S, ⟪q,a⟫_ℝ = 0`
- Checked inside [C26.trInsertDirection / hv](C26.lean#L27929) · `: ⟪q,v⟫_ℝ = 0`
- Checked inside [C26.trInsertDirection / hw](C26.lean#L27930) · `: ⟪q,v - S.starProjection v⟫_ℝ = 0`
- Checked inside [C26.trInsertDirection / ht](C26.lean#L27934) · `: ∀ y ∈ T, ⟪q,y⟫_ℝ = 0`
- Checked inside [C26.trInsertDirection / sub](C26.lean#L27940) · `: S ≤ T`
- Checked inside [C26.trInsertDirection / wt](C26.lean#L27941) · `: w ∈ T`
- Checked inside [C26.trInsertDirection / member](C26.lean#L27945) · `: x - q ∈ T`
- Checked inside [C26.trInsertDirection / diff](C26.lean#L27946) · `: x - q = S.starProjection x + c • w`
- Checked inside [C26.trInsertDirection / project](C26.lean#L27953) · `: T.starProjection x = x - q`

## Lemma 50.43 · Form the product before projecting.

The direction formed with coefficients z is the weighted sum of the columns. For any linear operator D on the output space, drawing from the columns Dxᵢ with the same z gives D applied to the original direction.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 315 · EPUB c50.xhtml · [C26.trFreshLinear](C26.lean#L27976)

```lean
omit [Fintype κ] in
theorem trFreshLinear (x : ι → EuclideanSpace ℝ κ)
    (z : EuclideanSpace ℝ ι) :
    trFresh x z = ∑ i, z i • x i ∧
    ∀ D : EuclideanSpace ℝ κ →ₗ[ℝ] EuclideanSpace ℝ κ,
      trFresh (fun i => D (x i)) z = D (trFresh x z)
```

- Checked inside [C26.trFreshLinear / explicitSum](C26.lean#L27981) · `(y : ι → EuclideanSpace ℝ κ) : trFresh y z = ∑ i, z i • y i`

## Theorem 50.44 · Any one column can come last.

With no products, the block residual equals x. For n+1 products choose any label j. Write z′ for the block obtained by omitting j in the inherited order. Then B(x,z) = U(B(x,z′),zⱼ).

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 315 · EPUB c50.xhtml · [C26.trBlockLast](C26.lean#L28017)

```lean
theorem trBlockLast (x : ι → EuclideanSpace ℝ κ) :
    (∀ z : Fin 0 → EuclideanSpace ℝ ι, trBlock x z = x) ∧
    (∀ (z : Fin (n+1) → EuclideanSpace ℝ ι) (j : Fin (n+1)),
      trBlock x z = trUpdated
        (trBlock x (fun i => z (j.succAbove i))) (z j))
```

- Checked inside [C26.trBlockLast / empty](C26.lean#L28024) · `: trSampleSpan x z = ⊥`
- Checked inside [C26.trBlockLast / joined](C26.lean#L28035) · `: trSampleSpan x z = S ⊔ ℝ ∙ v`
- Checked inside [C26.trBlockLast / col](C26.lean#L28049) · `: trFresh (trBlock x rest) (z j) = trOutside S v`

## Theorem 50.45 · From independent columns to the state law.

Take n independent standard Gaussian coefficient vectors. The block residual B(x,z) is a measurable function of the block, and its law is exactly μₙ of Theorem 50.37.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 316 · EPUB c50.xhtml · [C26.trBlockLaw](C26.lean#L28075)

```lean
theorem trBlockLaw (x : ι → EuclideanSpace ℝ κ) (n : ℕ) :
    MeasurePreserving (trBlock x)
      (Measure.pi fun _ : Fin n => stdGaussian (EuclideanSpace ℝ ι))
      (trEvolution x n)
```

- Checked inside [C26.trBlockLaw / eq](C26.lean#L28082) · `: trBlock x (n`
- Checked inside [C26.trBlockLaw / pairLaw](C26.lean#L28093) · `{α β : Type} [MeasurableSpace α] [MeasurableSpace β] (m : Measure α) [IsProbabilityMeasure m] (ν : Measure β) (g : (Fin n → α) → β) (hg : MeasurePreserving g (Measure.pi fun _ => m) ν) : MeasurePreserving (fun z : Fin (n+1) → α => (g (fun i => z (j.succAbove i)), z j)) (Measure.pi fun _ => m) (ν.prod m)`
- Checked inside [C26.trBlockLaw / split](C26.lean#L28101) · `:= measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => m) j`
- Checked inside [C26.trBlockLaw / swap](C26.lean#L28103) · `:= Measure.measurePreserving_swap.comp split`
- Checked inside [C26.trBlockLaw / both](C26.lean#L28104) · `:= hg.prod (MeasurePreserving.id m)`
- Checked inside [C26.trBlockLaw / join](C26.lean#L28105) · `:= both.comp swap`
- Checked inside [C26.trBlockLaw / old](C26.lean#L28107) · `: MeasurePreserving pair (Measure.pi fun _ : Fin (n+1) => γ) ((trEvolution x n).prod γ)`
- Checked inside [C26.trBlockLaw / applyU](C26.lean#L28113) · `: MeasurePreserving U ((trEvolution x n).prod γ) (trEvolution x (n+1))`
- Checked inside [C26.trBlockLaw / same](C26.lean#L28116) · `: trBlock x (n`

## Proposition 50.46 · Change the inputs, keep the products.

Fix any orthonormal basis b. Let xᵢ = A bᵢ and let uⱼ be the coordinate vector of zⱼ in b. The products made from x and u are exactly Azⱼ. The corresponding block residual consists of the images of bᵢ under M(A,z). Its energy equals the squared Frobenius norm of M(A,z).

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 317 · EPUB c50.xhtml · [C26.trRotateBlock](C26.lean#L28152)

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

- Checked inside [C26.trRotateBlock / act](C26.lean#L28162) · `(j) : trFresh x (u j) = A.toEuclideanLin (z j)`
- Checked inside [C26.trRotateBlock / eq](C26.lean#L28164) · `:= congrArg A.toEuclideanLin (b.sum_repr (z j))`
- Checked inside [C26.trRotateBlock / same](C26.lean#L28167) · `: trSampleSpan x u = trImageSpan A z`
- Checked inside [C26.trRotateBlock / result](C26.lean#L28170) · `: trBlock x u = fun i => (trPilotMatrix A z).toEuclideanLin (b i)`

## Lemma 50.47 · Rotate the entire experiment.

Taking coordinates in b separately for each input preserves the product of n standard Gaussian laws. The resulting block residual has exactly the law from Theorem 50.45.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 317 · EPUB c50.xhtml · [C26.trRotateLaw](C26.lean#L28186)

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

- Checked inside [C26.trRotateLaw / one](C26.lean#L28196) · `: MeasurePreserving b.repr γ γ`
- Checked inside [C26.trRotateLaw / all](C26.lean#L28198) · `: MeasurePreserving U μ μ`

## Theorem 50.48 · The Gaussian pilot estimate.

Suppose A is real positive semidefinite and k is a nonnegative integer. Draw 2k+1 independent standard Gaussian vectors in the original input space and project off the span of their images under A. The squared Frobenius norm of the remaining matrix is measurable, integrable and has mean at most 2 tr(A)²/(k+1).

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 317 · EPUB c50.xhtml · [C26.trActualPilot](C26.lean#L28222)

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

- Checked inside [C26.trActualPilot / eq](C26.lean#L28235) · `: F = trFuel ∘ Y`
- Checked inside [C26.trActualPilot / law](C26.lean#L28237) · `: MeasurePreserving Y μ (trEvolution x (2*k+1))`
- Checked inside [C26.trActualPilot / mass](C26.lean#L28239) · `: trSize x = A.trace`
- Checked inside [C26.trActualPilot / nn](C26.lean#L28240) · `: 0 ≤ A.trace`
- Checked inside [C26.trActualPilot / zero](C26.lean#L28244) · `(i) : x i = 0`
- Checked inside [C26.trActualPilot / none](C26.lean#L28251) · `: F = fun _ => 0`
- Checked inside [C26.trActualPilot / pull](C26.lean#L28268) · `:= integral_map (μ := μ) law.measurable.aemeasurable (f := trFuel) fm.aestronglyMeasurable`

## Lemma 50.49 · Coordinates of a complementary projection.

Let S be a subspace and let b be any orthonormal basis of S. Form Q by writing its vectors as columns in the ambient coordinates. Then QᵀQ is the identity on the column labels and the matrix of the projection off S equals I−QQᵀ. Both identities hold for S of dimension zero.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 318 · EPUB c50.xhtml · [C26.trFrame](C26.lean#L28300)

```lean
theorem trFrame (S : Submodule ℝ (EuclideanSpace ℝ ι))
    {κ : Type} [Fintype κ] [DecidableEq κ]
    (b : OrthonormalBasis κ ℝ S) :
    let Q := Matrix.of fun i j => (b j : EuclideanSpace ℝ ι) i
    Qᵀ * Q = 1 ∧ trOutsideMatrix S = 1 - Q * Qᵀ
```

- Checked inside [C26.trFrame / coeff](C26.lean#L28306) · `(j : κ) (v : EuclideanSpace ℝ ι) : (Qᵀ *ᵥ v.ofLp) j = ⟪(b j : EuclideanSpace ℝ ι),v⟫_ℝ`
- Checked inside [C26.trFrame / act](C26.lean#L28321) · `: S.starProjection v = WithLp.toLp 2 ((Q * Qᵀ) *ᵥ v.ofLp)`

## Lemma 50.50 · Reading a column without choosing a basis.

For every block z we have M(A,z) = D(z)A. Each entry of D(z) is measurable in the block, including on the set where the rank drops.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 319 · EPUB c50.xhtml · [C26.trDEntries](C26.lean#L28365)

```lean
theorem trDEntries (A : Matrix ι ι ℝ) (n : ℕ) :
    (∀ z : Fin n → EuclideanSpace ℝ ι,
      trPilotMatrix A z = trD A z * A) ∧
    ∀ i j, Measurable (fun z : Fin n → EuclideanSpace ℝ ι =>
      trD A z i j)
```

- Checked inside [C26.trDEntries / act](C26.lean#L28370) · `(z : Fin n → EuclideanSpace ℝ ι) : (trD A z).toEuclideanLin = trOutside (trImageSpan A z)`
- Checked inside [C26.trDEntries / gm](C26.lean#L28385) · `: Measurable g`
- Checked inside [C26.trDEntries / eq](C26.lean#L28390) · `(z : Fin n → EuclideanSpace ℝ ι) : trSampleSpan (fun r => e r) (g z) = trImageSpan A z`
- Checked inside [C26.trDEntries / read](C26.lean#L28392) · `(l : Fin n) : trFresh (fun r => e r) (g z l) = A.toEuclideanLin (z l)`
- Checked inside [C26.trDEntries / entry](C26.lean#L28398) · `(z : Fin n → EuclideanSpace ℝ ι) : trBlock (fun r => e r) (g z) j i = trD A z i j`

## Theorem 50.51 · Freeze any pilot.

Suppose A is symmetric and s is positive. For every fixed z, T(z,w) is square integrable in w with mean tr(A). Its mean squared error is at most twice the squared Frobenius norm of M(A,z) divided by s.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 319 · EPUB c50.xhtml · [C26.trFreeze](C26.lean#L28440)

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

- Checked inside [C26.trFreeze / frame](C26.lean#L28452) · `: Qᵀ * Q = 1 ∧ trD A z = 1 - Q * Qᵀ`
- Checked inside [C26.trFreeze / law](C26.lean#L28456) · `(l : Fin s) : HasLaw (Z l) ρ ν`
- Checked inside [C26.trFreeze / e](C26.lean#L28457) · `:= measurePreserving_eval (fun _ : Fin s => ρ) l`
- Checked inside [C26.trFreeze / all](C26.lean#L28459) · `: iIndepFun Z ν`
- Checked inside [C26.trFreeze / pair](C26.lean#L28462) · `: Pairwise fun i j => IndepFun (Z i) (Z j) ν`
- Checked inside [C26.trFreeze / main](C26.lean#L28464) · `: MemLp T 2 ν ∧ (∫ w, T w ∂ν) = A.trace ∧ variance T ν ≤ 2 * trEnergy (trPilotMatrix A z) / s`
- Checked inside [C26.trFreeze / pay](C26.lean#L28466) · `: ((1-trD A z)*A).trace = (Qᵀ*A*Q).trace`

## Lemma 50.52 · Joint measurability.

The reported value is measurable in the whole pair of random inputs.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 320 · EPUB c50.xhtml · [C26.trReportMeasurable](C26.lean#L28491)

```lean
theorem trReportMeasurable (A : Matrix ι ι ℝ) (n s : ℕ) :
    Measurable (fun p : (Fin n → EuclideanSpace ℝ ι) ×
      (Fin s → ι → Bool) => trReport A p.1 p.2)
```

- Checked inside [C26.trReportMeasurable / d](C26.lean#L28495) · `(i j : ι) : Measurable (fun p : X => trD A p.1 i j)`
- Checked inside [C26.trReportMeasurable / bit](C26.lean#L28498) · `(l : Fin s) (j : ι) : Measurable (fun p : X => trCoordinate (p.2 l) j)`
- Checked inside [C26.trReportMeasurable / coord](C26.lean#L28505) · `(l : Fin s) (i : ι) : Measurable (fun p : X => u l p i)`
- Checked inside [C26.trReportMeasurable / read](C26.lean#L28508) · `(l : Fin s) : Measurable (fun p : X => dotProduct (u l p) (A *ᵥ u l p))`
- Checked inside [C26.trReportMeasurable / pay](C26.lean#L28515) · `: Measurable (fun p : X => ((1-trD A p.1)*A).trace)`

## Proposition 50.53 · A product calculation with an envelope.

Let T be a jointly measurable real function on two probability spaces with the product law. Suppose that for each first input x, the function T(x,·) is square integrable with a common mean t. Suppose its mean squared error is bounded by g(x), where g is integrable under the first law. Then T is square integrable on the product, has mean t, and has variance at most the integral of g.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 320 · EPUB c50.xhtml · [C26.trProductRisk](C26.lean#L28543)

```lean
theorem trProductRisk (T : X × Y → ℝ) (m : Measurable T)
    (t : ℝ) (g : X → ℝ) (ok : Integrable g μ)
    (each : ∀ x, MemLp (fun y => T (x,y)) 2 ν ∧
      (∫ y, T (x,y) ∂ν) = t ∧
      (∫ y, (T (x,y) - t)^2 ∂ν) ≤ g x) :
    MemLp T 2 (μ.prod ν) ∧ (∫ p, T p ∂μ.prod ν) = t ∧
    variance T (μ.prod ν) ≤ ∫ x, g x ∂μ
```

- Checked inside [C26.trProductRisk / hm](C26.lean#L28551) · `: AEStronglyMeasurable H (μ.prod ν)`
- Checked inside [C26.trProductRisk / norm](C26.lean#L28553) · `(p : X × Y) : ‖H p‖ = H p`
- Checked inside [C26.trProductRisk / bound](C26.lean#L28555) · `: ∀ᵐ x ∂μ, (∫ y, H (x,y) ∂ν) ≤ g x`
- Checked inside [C26.trProductRisk / inner](C26.lean#L28557) · `: Integrable (fun x => ∫ y, H (x,y) ∂ν) μ`
- Checked inside [C26.trProductRisk / sectionInt](C26.lean#L28561) · `(x : X) : Integrable (fun y => H (x,y)) ν`
- Checked inside [C26.trProductRisk / e](C26.lean#L28562) · `:= (each x).1.sub (memLp_const t)`
- Checked inside [C26.trProductRisk / joint](C26.lean#L28564) · `: Integrable H (μ.prod ν)`
- Checked inside [C26.trProductRisk / diff](C26.lean#L28569) · `: MemLp (fun p => T p - t) 2 (μ.prod ν)`
- Checked inside [C26.trProductRisk / sq](C26.lean#L28572) · `: MemLp T 2 (μ.prod ν)`
- Checked inside [C26.trProductRisk / h](C26.lean#L28573) · `:= diff.add (memLp_const t)`
- Checked inside [C26.trProductRisk / mean](C26.lean#L28577) · `: (∫ p, T p ∂μ.prod ν) = t`

## Theorem 50.54 · Unconditional error of the trace estimate.

Take a real positive semidefinite matrix A, k a natural number and s a positive integer. With 2k+1 Gaussian inputs and s fresh sign probes the output is square integrable, has mean tr(A), and has variance at most 4 tr(A)² divided by s(k+1).

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 321 · EPUB c50.xhtml · [C26.trCompleteRisk](C26.lean#L28614)

```lean
theorem trCompleteRisk (A : Matrix ι ι ℝ)
    (h : A.PosSemidef) (k : ℕ) (hs : 0 < s) :
    let μ := trExperiment ι (2*k+1) s
    let T := fun p : (Fin (2*k+1) → EuclideanSpace ℝ ι) ×
      (Fin s → ι → Bool) => trReport A p.1 p.2
    MemLp T 2 μ ∧ (∫ p, T p ∂μ) = A.trace ∧
    variance T μ ≤ 4*A.trace^2 / (s*((k : ℝ)+1))
```

- Checked inside [C26.trCompleteRisk / sym](C26.lean#L28626) · `: Aᵀ = A`

## Exercise 50.55 · What does the instrument return at zero? ★★★

Let A be positive semidefinite with zero trace. Prove an identity for every output of the experiment, even for blocks of probability zero. Find the median of any odd collection of these outputs.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 322 · EPUB c50.xhtml · [C26.trZeroReport](C26.lean#L28662)

```lean
theorem trZeroReport (A : Matrix ι ι ℝ) (h : A.PosSemidef)
    (hz : A.trace = 0) (n s r : ℕ) :
    let T := fun p : (Fin n → EuclideanSpace ℝ ι) ×
      (Fin s → ι → Bool) => trReport A p.1 p.2
    (∀ p, T p = 0) ∧
    ∀ a : Fin (2*r+1) → (Fin n → EuclideanSpace ℝ ι) ×
      (Fin s → ι → Bool), ∀ y, trIsMedian r (T ∘ a) y ↔ y = 0
```

- Checked inside [C26.trZeroReport / zero](C26.lean#L28670) · `(p) : T p = 0`

## Corollary 50.56 · One actual run.

Suppose A is positive semidefinite with positive trace. Choose ε positive and a positive integer u with uε at least one. With k = s = 6u, the probability that the absolute error is at least ε tr(A) is at most one ninth.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 322 · EPUB c50.xhtml · [C26.trActualNinth](C26.lean#L28688)

```lean
theorem trActualNinth (A : Matrix ι ι ℝ) (h : A.PosSemidef)
    (ht : 0 < A.trace) {ε : ℝ} (he : 0 < ε)
    (u : ℕ) (hu : 0 < u) (rounds : 1 ≤ (u : ℝ)*ε) :
    let μ := trExperiment ι (2*(6*u)+1) (6*u)
    μ.real {p | ε*A.trace ≤ |trReport A p.1 p.2 - A.trace|} ≤
      1/9
```

- Checked inside [C26.trActualNinth / prob](C26.lean#L28695) · `: IsProbabilityMeasure μ`

## Theorem 50.57 · A median of complete experiments.

Under the assumptions of Corollary 50.56 take 2r+1 independent copies of the entire experiment. The median exists and is unique on each outcome. The probability that its absolute error exceeds ε tr(A) is at most 1 divided by 4·2ʳ.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 322 · EPUB c50.xhtml · [C26.trActualMedian](C26.lean#L28718)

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

- Checked inside [C26.trActualMedian / prob](C26.lean#L28729) · `: IsProbabilityMeasure μ`
- Checked inside [C26.trActualMedian / m](C26.lean#L28735) · `: Measurable T`
- Checked inside [C26.trActualMedian / meas](C26.lean#L28736) · `(i) : Measurable (Y i)`
- Checked inside [C26.trActualMedian / ind](C26.lean#L28738) · `: iIndepFun Y ν`
- Checked inside [C26.trActualMedian / copy](C26.lean#L28744) · `(i) : MemLp (Y i) 2 ν`
- Checked inside [C26.trActualMedian / center](C26.lean#L28747) · `(i) : (∫ a, Y i a ∂ν) = A.trace`
- Checked inside [C26.trActualMedian / eq](C26.lean#L28753) · `: variance (Y i) ν = variance T μ`

## Theorem 50.58 · What the query transcript computes.

When the oracle returns the image under A, the report of the transcript equals T on every input. Its query count is n plus the dimension of the observed span plus s, and is at most 2n+s.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 323 · EPUB c50.xhtml · [C26.trTranscriptLaw](C26.lean#L28797)

```lean
theorem trTranscriptLaw (A : Matrix ι ι ℝ)
    (z : Fin n → EuclideanSpace ℝ ι) (w : Fin s → ι → Bool) :
    let out := trTranscript (fun v => A *ᵥ v) z w
    out.2 = trReport A z w ∧
    out.1 = n + Module.finrank ℝ (trImageSpan A z) + s ∧
    out.1 ≤ 2*n+s
```

- Checked inside [C26.trTranscriptLaw / frame](C26.lean#L28807) · `: trD A z = 1 - Q * Qᵀ`
- Checked inside [C26.trTranscriptLaw / pay](C26.lean#L28808) · `: ((1-trD A z)*A).trace = ∑ j, dotProduct (fun i => Q i j) (A *ᵥ (fun i => Q i j))`
- Checked inside [C26.trTranscriptLaw / rank](C26.lean#L28815) · `: Module.finrank ℝ S ≤ n`
- Checked inside [C26.trTranscriptLaw / h](C26.lean#L28816) · `:= finrank_range_le_card (R := ℝ) (fun j => A.toEuclideanLin (z j))`

## Exercise 50.59 · Counting complete runs. ★★

With k = s = 6u, give a worst-case product bound for one run and for the 2r+1 runs in Theorem 50.57. Does choosing the median call the oracle again?

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 323 · EPUB c50.xhtml · [C26.trTranscriptBudget](C26.lean#L28832)

```lean
theorem trTranscriptBudget (A : Matrix ι ι ℝ) (u r : ℕ)
    (z : Fin (2*r+1) → Fin (2*(6*u)+1) → EuclideanSpace ℝ ι)
    (w : Fin (2*r+1) → Fin (6*u) → ι → Bool) :
    let cost := fun i =>
      (trTranscript (fun v => A *ᵥ v) (z i) (w i)).1
    (∀ i, cost i ≤ 30*u+2) ∧
      (∑ i, cost i) ≤ (2*r+1)*(30*u+2)
```

- Checked inside [C26.trTranscriptBudget / cap](C26.lean#L28840) · `(i) : cost i ≤ 30*u+2`

## Lemma 50.60 · One column of the pilot.

For any input vector x the length of M(A,z)x equals the distance of Ax from the span of the sampled products. For any orthonormal basis b the squared Frobenius norm is the sum of these squared distances over the vectors of b.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 324 · EPUB c50.xhtml · [C26.trRangeIdentity](C26.lean#L28867)

```lean
theorem trRangeIdentity (A : Matrix ι ι ℝ)
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι))
    (z : Fin l → EuclideanSpace ℝ ι) :
    let d := fun x => rfDist
      ((fun t => A.toEuclideanLin (z t)), A.toEuclideanLin x)
    (∀ x, ‖(trPilotMatrix A z).toEuclideanLin x‖ = d x) ∧
    trEnergy (trPilotMatrix A z) = ∑ i, d (b i)^2
```

- Checked inside [C26.trRangeIdentity / act](C26.lean#L28876) · `(x) : ‖(trPilotMatrix A z).toEuclideanLin x‖ = d x`

## Lemma 50.61 · Relabel the tail.

Suppose the d positions are divided into k leading and m trailing positions with k+m = d. For any list of weights on those positions, the sum from index k onward equals the sum over the m right-hand labels of the disjoint union.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 324 · EPUB c50.xhtml · [C26.trLastLabels](C26.lean#L28897)

```lean
theorem trLastLabels {k m d : ℕ} (size : k+m=d)
    (w : Fin d → ℝ) :
    let e : (Fin k ⊕ Fin m) ≃ Fin d :=
      finSumFinEquiv.trans (finCongr size)
    (∑ j : Fin d with k ≤ j.val, w j) =
      ∑ i : Fin m, w (e (Sum.inr i))
```

- Checked inside [C26.trLastLabels / left](C26.lean#L28904) · `(i : Fin k) : (e (Sum.inl i)).val < k`
- Checked inside [C26.trLastLabels / right](C26.lean#L28906) · `(i : Fin m) : k ≤ (e (Sum.inr i)).val`

## Theorem 50.62 · The pilot in tail units.

Let A be a real positive semidefinite matrix of dimension d. Take k = n+1 at most d and p greater than one. For k+p independent standard Gaussian probes the expected energy of M(A,z) is at most the sum of the squared eigenvalues from position k onward times 1+k/(p−1). Positions begin at zero in decreasing order.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 324 · EPUB c50.xhtml · [C26.trTailPilot](C26.lean#L28930)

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

- Checked inside [C26.trTailPilot / size](C26.lean#L28942) · `: n+1+m = Fintype.card ι`
- Checked inside [C26.trTailPilot / act](C26.lean#L28950) · `(i : Fin m) : A.toEuclideanLin (B (Sum.inr i)) = s i • B (Sum.inr i)`
- Checked inside [C26.trTailPilot / eig](C26.lean#L28952) · `(j : ι) : A.toEuclideanLin (b j) = h.isHermitian.eigenvalues j • b j`
- Checked inside [C26.trTailPilot / same](C26.lean#L28956) · `(j : ι) : h.isHermitian.eigenvalues j = a (f.symm j)`
- Checked inside [C26.trTailPilot / orth](C26.lean#L28961) · `(i j : Fin m) (hne : i ≠ j) : ⟪A.toEuclideanLin (B (Sum.inr i)), A.toEuclideanLin (B (Sum.inr j))⟫_ℝ = 0`
- Checked inside [C26.trTailPilot / leng](C26.lean#L28968) · `(i : Fin m) : ‖A.toEuclideanLin (B (Sum.inr i))‖^2 = (s i)^2`
- Checked inside [C26.trTailPilot / equal](C26.lean#L28972) · `: F = rfRangeError A.toEuclideanLin B`

## Exercise 50.63 · All the end cases at once. ★★

For every nonnegative k, prove that 2k+1 probes give expected energy at most twice the squared spectral tail after k positions. Include the empty matrix.

Checked inline · 50. An inverse accuracy law for positive matrices · PDF code p. 325 · EPUB c50.xhtml · [C26.trTwiceTail](C26.lean#L29002)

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

- Checked inside [C26.trTwiceTail / pos](C26.lean#L29013) · `: 0 ≤ T`
- Checked inside [C26.trTwiceTail / tail](C26.lean#L29020) · `: T = ∑ j : Fin (Fintype.card ι) with q ≤ j.val, (a j)^2`
- Checked inside [C26.trTwiceTail / total](C26.lean#L29029) · `: T = ∑ j : Fin (Fintype.card ι), (a j)^2`
- Checked inside [C26.trTwiceTail / cap](C26.lean#L29034) · `(z : Fin (2*k+1) → EuclideanSpace ℝ ι) : F z ≤ 2*T`
- Checked inside [C26.trTwiceTail / bound](C26.lean#L29041) · `:= Metric.infDist_le_dist_of_mem (x := A.toEuclideanLin (b i)) (trImageSpan A z).zero_mem`
- Checked inside [C26.trTwiceTail / c](C26.lean#L29045) · `: Integrable (fun _ => 2*T) μ`
- Checked inside [C26.trTwiceTail / room](C26.lean#L29050) · `: n+1 ≤ Fintype.card ι`
- Checked inside [C26.trTwiceTail / low](C26.lean#L29051) · `: n+1 ≤ k`
- Checked inside [C26.trTwiceTail / hp](C26.lean#L29052) · `: 1 < p`
- Checked inside [C26.trTwiceTail / budget](C26.lean#L29053) · `: (n : ℝ)+1 ≤ (p : ℝ)-1`
- Checked inside [C26.trTwiceTail / factor](C26.lean#L29056) · `: 1+((n : ℝ)+1)/(p-1 : ℝ) ≤ 2`
- Checked inside [C26.trTwiceTail / v](C26.lean#L29057) · `:= (div_le_one (by linarith [Nat.cast_nonneg (α := ℝ) n] : 0 < (p : ℝ)-1)).mpr budget`
- Checked inside [C26.trTwiceTail / bound](C26.lean#L29059) · `(l : ℕ) (hl : l = n+1+p) : (∫ z, trEnergy (trPilotMatrix A z) ∂Measure.pi (fun _ : Fin l => stdGaussian (EuclideanSpace ℝ ι))) ≤ 2*T`

## Theorem 51.1 · Symmetrization on a pair.

Four times the squared error of the average of x and y about t, expressed without fractions, plus the squared difference of x and y is twice the sum of their individual squared errors.

Checked inline · 51. Exchange the pilot and the test · PDF code p. 326 · EPUB c51.xhtml · [C26.trSymmetry](C26.lean#L29095)

```lean
theorem trSymmetry (x y t : Int) :
    trDev (x+y) (2*t) + trDev x y =
      2*(trDev x t + trDev y t)
```

- Checked inside [C26.trSymmetry / e](C26.lean#L29098) · `: x+y-2*t = (x-t)+(y-t)`
- Checked inside [C26.trSymmetry / f](C26.lean#L29099) · `: x-y = (x-t)-(y-t)`

## Exercise 51.2 · A deceptive error bar. ★★

Verify that rescaling the two equal estimates by subtracting the true trace gives a squared error of one in both cases. Compare with their squared difference.

Checked inline · 51. Exchange the pilot and the test · PDF code p. 326 · EPUB c51.xhtml · [C26.trPaired](C26.lean#L29127)

```lean
theorem trPaired (p : Bool) :
    trDev (trLeave p) 2 = 1 ∧
    trDev (trLeave p) (trLeave p) = 0
```


## Lemma 51.3 · Shared product accounting.

For m pilot columns whose joint image has rank r at most m, the initial sketch and the products with the joint basis fit in a budget of 2m.

Checked inline · 51. Exchange the pilot and the test · PDF code p. 327 · EPUB c51.xhtml · [C26.trShare](C26.lean#L29142)

```lean
theorem trShare (m r : Nat) (h : r ≤ m) : m+r ≤ 2*m
```


## Exercise 51.4 · A rank loss. ★★★

Supply three columns in a plane for which dropping one distinguished column changes the rank but dropping either other column does not. Why should a program hesitate before inverting all triangular factors?

Checked inline · 51. Exchange the pilot and the test · PDF code p. 327 · EPUB c51.xhtml · [C26.trRankLoss](C26.lean#L29154)

```lean
theorem trRankLoss :
    let det := fun a b c d : Int => a*d-b*c
    det 1 1 0 0 = 0 ∧ det 1 0 0 1 = 1
```


## Example 51.5 · Rank after each deletion.

Number the columns of the plane matrix from zero. If columns zero and one are the first unit vector and column two is the second unit vector, deleting zero, one or two gives ranks two, two and one respectively.

Checked inline · 51. Exchange the pilot and the test · PDF code p. 327 · EPUB c51.xhtml · [C26.trDeletedRanks](C26.lean#L29168)

```lean
theorem trDeletedRanks :
    let C : Fin 3 → ℝ × ℝ := fun i => if i = 2 then (0,1) else (1,0)
    trRankAfter C 0 = 2 ∧ trRankAfter C 1 = 2 ∧ trRankAfter C 2 =
      1
```

- Checked inside [C26.trDeletedRanks / full](C26.lean#L29173) · `(i : Fin 3) (h : i ≠ 2) : trRankAfter C i = 2`
- Checked inside [C26.trDeletedRanks / a](C26.lean#L29175) · `: ((1,0) : ℝ × ℝ) ∈ S`
- Checked inside [C26.trDeletedRanks / b](C26.lean#L29180) · `: ((0,1) : ℝ × ℝ) ∈ S`
- Checked inside [C26.trDeletedRanks / top](C26.lean#L29182) · `: S = ⊤`
- Checked inside [C26.trDeletedRanks / image](C26.lean#L29190) · `: C '' {j | j ≠ 2} = {((1,0) : ℝ × ℝ)}`

## Theorem 51.6 · Averaging all the held-out readings.

Fix the observed data. Write yᵢ for the reading obtained by reserving column i, and a for the average of these readings. For any target t the mean square error of a uniformly selected reading equals the squared error of a plus the average squared distance of the readings from a. Averaging cannot increase the error under this comparison, even if the readings use almost all the same data.

Checked inline · 51. Exchange the pilot and the test · PDF code p. 328 · EPUB c51.xhtml · [C26.trLeaveScatter](C26.lean#L29217)

```lean
theorem trLeaveScatter (y : ι → ℝ) (t : ℝ) :
    let m := (Fintype.card ι : ℝ)
    let a := (∑ i, y i) / m
    (∑ i, (y i - t)^2) / m =
      (a - t)^2 + (∑ i, (y i - a)^2) / m ∧
    (a - t)^2 ≤ (∑ i, (y i - t)^2) / m
```

- Checked inside [C26.trLeaveScatter / pos](C26.lean#L29224) · `: 0 < m`
- Checked inside [C26.trLeaveScatter / zero](C26.lean#L29225) · `: ∑ i, (y i - a) = 0`
- Checked inside [C26.trLeaveScatter / term](C26.lean#L29229) · `(i : ι) : (y i - t)^2 = (a-t)^2 + (y i - a)^2 + (2*(a-t)) * (y i - a)`
- Checked inside [C26.trLeaveScatter / eq](C26.lean#L29231) · `: (∑ i, (y i - t)^2) / m = (a - t)^2 + (∑ i, (y i - a)^2) / m`

## Corollary 51.7 · The risk of using every split.

Let the readings now be functions on a probability space. Suppose every reading is measurable up to null sets and has integrable squared error about t. Then the squared error of the average is integrable and its expectation is at most the average of the individual risks. This comparison still holds if the individual readings are biased.

Checked inline · 51. Exchange the pilot and the test · PDF code p. 328 · EPUB c51.xhtml · [C26.trLeaveRisk](C26.lean#L29258)

```lean
theorem trLeaveRisk (y : ι → Ω → ℝ) (t : ℝ)
    (meas : ∀ i, AEStronglyMeasurable (y i) μ)
    (finite : ∀ i, Integrable (fun ω => (y i ω - t)^2) μ) :
    let m := (Fintype.card ι : ℝ)
    let a := fun ω => (∑ i, y i ω) / m
    Integrable (fun ω => (a ω - t)^2) μ ∧
    (∫ ω, (a ω - t)^2 ∂μ) ≤ (∑ i, ∫ ω, (y i ω - t)^2 ∂μ) / m
```

- Checked inside [C26.trLeaveRisk / iv](C26.lean#L29267) · `: Integrable V μ`
- Checked inside [C26.trLeaveRisk / small](C26.lean#L29269) · `(ω) : (a ω - t)^2 ≤ V ω`
- Checked inside [C26.trLeaveRisk / ma](C26.lean#L29271) · `: AEStronglyMeasurable a μ`
- Checked inside [C26.trLeaveRisk / good](C26.lean#L29274) · `: Integrable (fun ω => (a ω - t)^2) μ`

## Theorem 51.8 · A common covariance survives averaging.

On a probability space write Xᵢ for the error of reading i about the target. Suppose every product XᵢXⱼ is integrable. Let its mean be v on the diagonal and c off the diagonal. Then the mean square of the average error is (v+(m−1)c)/m, where m is the number of readings. For centered errors this is the variance of the average, with v the common variance and c the common covariance.

Checked inline · 51. Exchange the pilot and the test · PDF code p. 329 · EPUB c51.xhtml · [C26.trLeaveCommon](C26.lean#L29300)

```lean
theorem trLeaveCommon (X : ι → Ω → ℝ) (v c : ℝ)
    (finite : ∀ i j, Integrable (fun ω => X i ω * X j ω) μ)
    (diag : ∀ i, (∫ ω, X i ω * X i ω ∂μ) = v)
    (cross : ∀ i j, i ≠ j → (∫ ω, X i ω * X j ω ∂μ) = c) :
    let m := (Fintype.card ι : ℝ)
    let e := fun ω => (∑ i, X i ω) / m
    Integrable (fun ω => (e ω)^2) μ ∧
    (∫ ω, (e ω)^2 ∂μ) = (v + (m-1)*c)/m
```

- Checked inside [C26.trLeaveCommon / pos](C26.lean#L29310) · `: 0 < m`
- Checked inside [C26.trLeaveCommon / row](C26.lean#L29311) · `(i) : Integrable (fun ω => ∑ j, X i ω * X j ω) μ`
- Checked inside [C26.trLeaveCommon / expand](C26.lean#L29313) · `: (fun ω => (e ω)^2) = fun ω => (∑ i, ∑ j, X i ω * X j ω) / m^2`
- Checked inside [C26.trLeaveCommon / entry](C26.lean#L29319) · `(i j) : (∫ ω, X i ω * X j ω ∂μ) = c + (if i = j then v-c else 0)`
- Checked inside [C26.trLeaveCommon / total](C26.lean#L29326) · `(i) : (∫ ω, ∑ j, X i ω * X j ω ∂μ) = v+(m-1)*c`

## Exercise 51.9 · Which common cross moments are possible? ★★★

In the setting of Theorem 51.8 with at least two readings, prove that c lies between −v/(m−1) and v. Identify exactly when the mean squared error of the average equals v and when it vanishes. Do not divide by v.

Checked inline · 51. Exchange the pilot and the test · PDF code p. 329 · EPUB c51.xhtml · [C26.trLeaveEndpoints](C26.lean#L29352)

```lean
theorem trLeaveEndpoints (X : ι → Ω → ℝ) (v c : ℝ)
    (many : 1 < Fintype.card ι)
    (finite : ∀ i j, Integrable (fun ω => X i ω * X j ω) μ)
    (diag : ∀ i, (∫ ω, X i ω * X i ω ∂μ) = v)
    (cross : ∀ i j, i ≠ j → (∫ ω, X i ω * X j ω ∂μ) = c) :
    let m := (Fintype.card ι : ℝ)
    let e := fun ω => (∑ i, X i ω) / m
    let r := ∫ ω, (e ω)^2 ∂μ
    (-v)/(m-1) ≤ c ∧ c ≤ v ∧
      (r = v ↔ c = v) ∧ (r = 0 ↔ c = -v/(m-1))
```

- Checked inside [C26.trLeaveEndpoints / large](C26.lean#L29363) · `: 1 < m`
- Checked inside [C26.trLeaveEndpoints / pos](C26.lean#L29364) · `: 0 < m`
- Checked inside [C26.trLeaveEndpoints / h](C26.lean#L29365) · `: 0 < m-1`
- Checked inside [C26.trLeaveEndpoints / upper](C26.lean#L29367) · `: c ≤ v`
- Checked inside [C26.trLeaveEndpoints / left](C26.lean#L29368) · `: Integrable (fun ω => X i ω * X j ω + X j ω * X i ω) μ`
- Checked inside [C26.trLeaveEndpoints / right](C26.lean#L29370) · `: Integrable (fun ω => X i ω * X i ω + X j ω * X j ω) μ`
- Checked inside [C26.trLeaveEndpoints / order](C26.lean#L29372) · `(ω) : X i ω * X j ω + X j ω * X i ω ≤ X i ω * X i ω + X j ω * X j ω`
- Checked inside [C26.trLeaveEndpoints / nonneg](C26.lean#L29375) · `:= integral_mono left right order`
- Checked inside [C26.trLeaveEndpoints / eq](C26.lean#L29379) · `: r = (v+(m-1)*c)/m`
- Checked inside [C26.trLeaveEndpoints / mass](C26.lean#L29380) · `:= (eq_div_iff pos.ne').mp eq`
- Checked inside [C26.trLeaveEndpoints / rn](C26.lean#L29381) · `: 0 ≤ r`

## Lemma 51.10 · Projecting a sign onto the other sign.

Use the identity on the plane. Write (a,b) for the pilot and (x,y) for the omitted vector. Each has squared length two. Set d = ax+by. The single held-out estimate is 3−d²/2. Swapping the vectors leaves it unchanged.

Checked inline · 51. Exchange the pilot and the test · PDF code p. 330 · EPUB c51.xhtml · [C26.trPlaneProjection](C26.lean#L29419)

```lean
theorem trPlaneProjection (a b x y : ℝ) (p : a^2+b^2 = 2)
    (q : x^2+y^2 = 2) :
    let d := a*x+b*y
    a*(x-d/2*a)+b*(y-d/2*b) = 0 ∧
    trPlaneReader a b x y = 3 - d^2/2 ∧
    trPlaneReader a b x y = trPlaneReader x y a b
```

- Checked inside [C26.trPlaneProjection / formula](C26.lean#L29426) · `(u v r s : ℝ) (hu : u^2+v^2 = 2) (hr : r^2+s^2 = 2) : trPlaneReader u v r s = 3-(u*r+v*s)^2/2`

## Exercise 51.11 · All sixteen pairs. ★★

Draw two independent uniform sign vectors in the plane. Using the projected lengths in Lemma 51.10, prove that the two estimates always agree, their common value has mean two and variance one, and their average has the very same variance. Compute the frequencies of both possible values.

Checked inline · 51. Exchange the pilot and the test · PDF code p. 330 · EPUB c51.xhtml · [C26.trPlaneAll](C26.lean#L29458)

```lean
theorem trPlaneAll :
    let f := trPlaneBits
    (∀ u v, f u v = f v u ∧ (f u v = 1 ∨ f u v = 3)) ∧
    (∑ u, ∑ v, (if f u v = 1 then 1 else 0 : ℕ)) = 8 ∧
    (∑ u, ∑ v, (if f u v = 3 then 1 else 0 : ℕ)) = 8 ∧
    (∑ u, ∑ v, f u v)/16 = 2 ∧
    (∑ u, ∑ v, (f u v - 2)^2)/16 = 1 ∧
    (∑ u, ∑ v, ((f u v + f v u)/2 - 2)^2)/16 = 1
```

- Checked inside [C26.trPlaneAll / table](C26.lean#L29467) · `(u v : Bool × Bool) : f u v = if (u.1 == u.2) = (v.1 == v.2) then 1 else 3`

## Lemma 52.1 · A rank one check.

If a matrix is the outer product of an integral vector with itself, using its two scalar test responses x and y gives a core xy. The crossed product of the response vectors equals the core times the original matrix.

Checked inline · 52. All questions in one batch · PDF code p. 331 · EPUB c52.xhtml · [C26.trOuterEntry](C26.lean#L29508)

```lean
theorem trOuterEntry (u v x y : Int) :
    (u*x)*(v*y) = (x*y)*(trOuter u v).2.1
```


## Exercise 52.2 · An unlucky sign sketch. ★★★

For A with all entries one on a plane, let both tests be independent pairs of signs. Find the probability that a scalar core vanishes. What does the pseudoinverse construction return for B in that event?

Checked inline · 52. All questions in one batch · PDF code p. 331 · EPUB c52.xhtml · [C26.trCoreFailure](C26.lean#L29523)

```lean
theorem trCoreFailure :
    let survives := fun a b : Int => a+b ≠ 0
    survives 1 1 ∧ survives (-1) (-1) ∧
    ¬ survives 1 (-1) ∧ ¬ survives (-1) 1 ∧
    4^2-2^2 = 12
```


## Proposition 52.3 · Two confidence regimes.

If v ≤ u, the sum uv+v² is at most 2uv. If u ≤ v, it is at most twice v².

Checked inline · 52. All questions in one batch · PDF code p. 332 · EPUB c52.xhtml · [C26.trRegimes](C26.lean#L29546)

```lean
theorem trRegimes (u v : Nat) :
    (v ≤ u → u*v+v*v ≤ 2*(u*v)) ∧
    (u ≤ v → u*v+v*v ≤ 2*(v*v))
```

- Checked inside [C26.trRegimes / e](C26.lean#L29550) · `:= Nat.mul_le_mul_right v h <;> omega`

## Exercise 52.4 · Exact fallback. ★★

Suppose n equals 5000, u equals 100 and v equals eight. Evaluate uv+v² and uv². Can you conclude that the nonadaptive method will beat exact recovery on this machine?

Checked inline · 52. All questions in one batch · PDF code p. 332 · EPUB c52.xhtml · [C26.trQueryScales](C26.lean#L29561)

```lean
theorem trQueryScales :
    100*8+8*8 = 864 ∧ 100*8*8 = 6400 ∧
    864 < 5000 ∧ 5000 < 6400
```


## Corollary 52.5 · Recovery at every coordinate.

For a real vector w and scalar test readings x and y, the outer product of xw and yw is xy times the outer product of w with itself. Division by a nonzero core recovers this last matrix.

Checked inline · 52. All questions in one batch · PDF code p. 332 · EPUB c52.xhtml · [C26.trCrossedMatrix](C26.lean#L29573)

```lean
theorem trCrossedMatrix {ι : Type*} (w : ι → ℝ) (x y : ℝ) :
    (fun i j => w i*x*(w j*y)) =
      (fun i j => x*y*(w i*w j)) ∧
    (x*y ≠ 0 → (fun i j => (w i*x*(w j*y))/(x*y)) =
      (fun i j => w i*w j))
```

- Checked inside [C26.trCrossedMatrix / h](C26.lean#L29578) · `(i j : ι) : w i*x*(w j*y) = x*y*(w i*w j)`

## Example 52.6 · The singular core event.

For the independent plane tests of Exercise 52.2, the chance of a zero core is three quarters. Every entry of the resulting rank one approximation vanishes on this event.

Checked inline · 52. All questions in one batch · PDF code p. 332 · EPUB c52.xhtml · [C26.trCoreLaw](C26.lean#L29594)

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

Checked inline · 53. The measure seen by a vector · PDF code p. 333 · EPUB c53.xhtml · [C26.trEqualMass](C26.lean#L29628)

```lean
theorem trEqualMass (a x y : Int) :
    trMoment a a x y = a*(x*x+y*y)
```


## Exercise 53.2 · Normalization bias. ★★★

In a plane choose the first axis with probability one quarter and the second with probability three quarters. Give the chosen vector squared length four or four thirds respectively, with a balanced sign. Check isotropy and evaluate the expected normalized Rayleigh quotient on the projector onto the first axis.

Checked inline · 53. The measure seen by a vector · PDF code p. 333 · EPUB c53.xhtml · [C26.trBiased](C26.lean#L29642)

```lean
theorem trBiased :
    3*12 = 12*3 ∧ 9*4 = 12*3 ∧ 3*2 ≠ 12
```


## Proposition 53.3 · Known nodes.

Two assignments of integer weights to the same pair of distinct integer nodes agree if their total and first moments agree.

Checked inline · 53. The measure seen by a vector · PDF code p. 333 · EPUB c53.xhtml · [C26.trTwoNodes](C26.lean#L29656)

```lean
theorem trTwoNodes (a b x y u v : Int) (hab : a ≠ b)
    (s : x+y = u+v) (r : a*x+b*y = a*u+b*v) :
    x = u ∧ y = v
```

- Checked inside [C26.trTwoNodes / e](C26.lean#L29659) · `:= congrArg (fun t => b*t) s`
- Checked inside [C26.trTwoNodes / p](C26.lean#L29661) · `: (a-b)*(x-u) = 0`

## Exercise 53.4 · Unknown nodes. ★★

Give two different symmetric pairs of nodes with equal weights whose first moments match and whose second moments differ. Explain the implication for one-step quadrature.

Checked inline · 53. The measure seen by a vector · PDF code p. 333 · EPUB c53.xhtml · [C26.trMomentTrap](C26.lean#L29675)

```lean
theorem trMomentTrap :
    (-1 : Int)+1 = -3+3 ∧
    (-1 : Int)^2+1^2 ≠ (-3 : Int)^2+3^2
```


## Lemma 53.5 · A repeated eigenvalue erases the coordinate split.

For the diagonal plane operator with real diagonal entries a and b, the quadratic form at (x,y) is ax²+by². For a=b it depends only on x²+y². Two vectors of equal squared length therefore have the same first moment in this case.

Checked inline · 53. The measure seen by a vector · PDF code p. 334 · EPUB c53.xhtml · [C26.trMomentReal](C26.lean#L29690)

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

- Checked inside [C26.trMomentReal / wgt](C26.lean#L29701) · `:= congrArg (fun t : ℝ => a*t) h`

## Counterexample 53.6 · Isotropy before normalization.

Use four equally likely axis tickets, one for the first axis and three for the second. Flip an independent fair sign. Use length two on the first axis and the square root of four thirds on the second. The resulting vector is centered with identity second moment, but its normalized first-axis reading has mean one quarter.

Checked inline · 53. The measure seen by a vector · PDF code p. 334 · EPUB c53.xhtml · [C26.trAxisIsotropy](C26.lean#L29720)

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

- Checked inside [C26.trAxisIsotropy / h](C26.lean#L29729) · `: Real.sqrt (4/3)^2 = 4/3`

## Counterexample 53.7 · Two measures that agree on all affine tests.

Put equal masses at minus t and t. Evaluation at zero equals integration for every affine function. For t equal to one and three the two second moments are one and nine. No single evaluation rule at a common node integrates every quadratic on both pairs.

Checked inline · 53. The measure seen by a vector · PDF code p. 334 · EPUB c53.xhtml · [C26.trOneNodeObstruction](C26.lean#L29746)

```lean
theorem trOneNodeObstruction :
    (∀ a b t : ℝ, trSymmetricMean t (fun x => a*x+b) = a*0+b) ∧
    trSymmetricMean 1 (fun x => x^2) = 1 ∧
    trSymmetricMean 3 (fun x => x^2) = 9 ∧
    ¬ ∃ y : ℝ, ∀ t ∈ ({1,3} : Set ℝ),
      ∀ a b c : ℝ, trSymmetricMean t (fun x => a*x^2+b*x+c) =
        a*y^2+b*y+c
```

- Checked inside [C26.trOneNodeObstruction / h1](C26.lean#L29759) · `:= h 1 (by simp) 1 0 0`
- Checked inside [C26.trOneNodeObstruction / h3](C26.lean#L29760) · `:= h 3 (by simp) 1 0 0`

## Lemma 54.1 · Splitting the degree.

For degree d no greater than twice n, the pair produced by taking the smaller of d and n and assigning the remainder to the other side sums to d and has both entries at most n.

Checked inline · 54. Why k steps buy nearly twice as many moments · PDF code p. 335 · EPUB c54.xhtml · [C26.trSplitIndex](C26.lean#L29789)

```lean
theorem trSplitIndex (d n : Nat) (h : d ≤ 2*n) :
    let p := trSplitDegree n d
    p.1+p.2 = d ∧ p.1 ≤ n ∧ p.2 ≤ n
```


## Proposition 54.2 · Two approximation errors.

Suppose two answers are each within e of the same exact polynomial integral. Then they are within 2e of each other.

Checked inline · 54. Why k steps buy nearly twice as many moments · PDF code p. 336 · EPUB c54.xhtml · [C26.trTwoErrors](C26.lean#L29812)

```lean
theorem trTwoErrors (a b p e : Int)
    (x : trNear a p e) (y : trNear b p e) :
    trNear a b (2*e)
```


## Exercise 54.3 · The first missing moment. ★★

Take a symmetric matrix with two diagonal entries 1,3 and start with equal squared weights. Compare the exact degree two moment with the one-node rule. Identify the difference as a variance.

Checked inline · 54. Why k steps buy nearly twice as many moments · PDF code p. 336 · EPUB c54.xhtml · [C26.trOneStep](C26.lean#L29827)

```lean
theorem trOneStep :
    (1 : Int)^2 + 3^2 - 2*2^2 =
      (1-2)^2 + (3-2)^2 ∧
    (1 : Int)^2+3^2 = 2*5
```


## Exercise 54.4 · A failure of an implementation test. ★★

A program checks only that the quadrature weights add to one and that the nodes lie in the spectral interval. Construct a rule on the preceding example passing both checks while failing already at degree one.

Checked inline · 54. Why k steps buy nearly twice as many moments · PDF code p. 336 · EPUB c54.xhtml · [C26.trBadRule](C26.lean#L29842)

```lean
theorem trBadRule :
    (1 : Nat) ≤ 3 ∧ 1+0 = 1 ∧ 2*1 ≠ 1+3
```


## Lemma 54.5 · The first residual.

In Exercise 54.3 the one-node error on the square function equals both the spectral variance and the squared norm of the first Lanczos residual.

Checked inline · 54. Why k steps buy nearly twice as many moments · PDF code p. 336 · EPUB c54.xhtml · [C26.trResidual](C26.lean#L29857)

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

Checked inline · 54. Why k steps buy nearly twice as many moments · PDF code p. 336 · EPUB c54.xhtml · [C26.trFalsePositive](C26.lean#L29874)

```lean
theorem trFalsePositive :
    trSingleNode 1 (fun _ => 1) = 1 ∧
    (1:ℝ) ∈ Set.Icc (1:ℝ) 3 ∧
    (∀ f : ℝ → ℝ, (∀ t, 0 ≤ f t) → 0 ≤ trSingleNode 1 f) ∧
    trSingleNode 1 id ≠ trTwoNode id
```


## Proposition 55.1 · A rational stopping test.

For ρ = p/q with p smaller than q, the condition that the displayed tail bound is at most the reciprocal of a positive scale is equivalent to the integer comparison above. Multiplying both sides by q leaves the test unchanged.

Checked inline · 55. The logarithm has two error budgets · PDF code p. 337 · EPUB c55.xhtml · [C26.trPolyTest](C26.lean#L29910)

```lean
theorem trPolyTest (p q d scale : Nat) (h : p < q) :
    trTailTest p q d scale ↔
    scale*p^(d+1)*q ≤ (d+1)*(q-p)*q^(d+1)
```


## Exercise 55.2 · A small interval. ★★

For b twice a and k equal to four, certify the scalar tail bound at degree seven. If n equals 64, what is the resulting two-sided quadrature allowance?

Checked inline · 55. The logarithm has two error budgets · PDF code p. 337 · EPUB c55.xhtml · [C26.trLogEight](C26.lean#L29931)

```lean
theorem trLogEight :
    trTailTest 1 2 7 1024 ∧ ¬ trTailTest 1 2 7 1025 ∧
    8*(2*64) = 1024
```


## Lemma 55.3 · Separate the two errors.

Suppose the computed average is within q units of the exact sample average, and the latter within s units of the true trace. The total error is at most q+s.

Checked inline · 55. The logarithm has two error budgets · PDF code p. 338 · EPUB c55.xhtml · [C26.trCombine](C26.lean#L29944)

```lean
theorem trCombine (x y t q s : Int)
    (a : trNear x y q) (b : trNear y t s) :
    trNear x t (q+s)
```


## Exercise 55.4 · A determinant of one. ★★★

Use a diagonal matrix with entries four and one quarter. Compare exact sign measurements of its logarithm with the single-node Lanczos answer on those signs.

Checked inline · 55. The logarithm has two error budgets · PDF code p. 338 · EPUB c55.xhtml · [C26.trLogBias](C26.lean#L29959)

```lean
theorem trLogBias : 16*1 = 4^2 ∧ 16+1 = 17 ∧ 17 > 8
```


## Theorem 55.5 · Passing from a tolerance to an integer test.

Let p, q and d be natural numbers with p smaller than q and s a positive integer. At ratio p/q the real tail estimate is at most 1/s exactly when the test of Proposition 55.1 succeeds.

Checked inline · 55. The logarithm has two error budgets · PDF code p. 338 · EPUB c55.xhtml · [C26.trBoundIff](C26.lean#L29972)

```lean
theorem trBoundIff (p q d s : ℕ) (hp : p < q) (hs : 0 < s) :
    trLogTailMajorant ((p:ℝ)/q) d ≤ 1/(s:ℝ) ↔ trTailTest p q d s
```

- Checked inside [C26.trBoundIff / hq](C26.lean#L29974) · `: (0:ℝ) < q`
- Checked inside [C26.trBoundIff / hlt](C26.lean#L29975) · `: (p:ℝ) < q`
- Checked inside [C26.trBoundIff / hpos](C26.lean#L29976) · `: 0 < 1 - (p:ℝ)/q`
- Checked inside [C26.trBoundIff / he](C26.lean#L29983) · `: ((d:ℝ)+1) * (1-(p:ℝ)/q) * ((q:ℝ)^d*q) = ((d:ℝ)+1) * ((q:ℝ)-p) * (q:ℝ)^d`

## Example 55.6 · Restoring the scale.

For the half ratio in Exercise 55.2 the real degree-seven formula equals 1/1024. The full allowance for dimension 64 is 1/8.

Checked inline · 55. The logarithm has two error budgets · PDF code p. 338 · EPUB c55.xhtml · [C26.trEightAllowance](C26.lean#L29996)

```lean
theorem trEightAllowance :
    trLogTailMajorant (1/2) 7 = 1/1024 ∧
    2*64*trLogTailMajorant (1/2) 7 = 1/8
```


## Proposition 55.7 · Bias on every sign vector.

In Exercise 55.4 every sign vector has zero exact logarithmic measurement and Rayleigh quotient 17/8 for the original matrix. The one-node answer is strictly positive.

Checked inline · 55. The logarithm has two error budgets · PDF code p. 338 · EPUB c55.xhtml · [C26.trSignedLog](C26.lean#L30008)

```lean
theorem trSignedLog (x y : ℝ) (hx : x^2 = 1) (hy : y^2 = 1) :
    Real.log 4 + Real.log (1/4) = 0 ∧
    x^2*Real.log 4 + y^2*Real.log (1/4) = 0 ∧
    (4*x^2 + (1/4)*y^2)/(x^2+y^2) = 17/8 ∧
    0 < 2 * Real.log (17/8)
```

- Checked inside [C26.trSignedLog / hz](C26.lean#L30013) · `: Real.log 4 + Real.log (1/4) = 0`

## Proposition 56.1 · Test a congruence.

For a symmetric two by two K and diagonal scaling with entries x and y, the determinant after congruence is the original determinant times x²y². No assumption relates the diagonal basis of the scaling to the eigenvectors of K.

Checked inline · 56. A preconditioner with a known determinant · PDF code p. 339 · EPUB c56.xhtml · [C26.trCongruence](C26.lean#L30044)

```lean
theorem trCongruence (a b d x y : Int) :
    trDet (x*x*a) (x*y*b) (x*y*b) (y*y*d) =
      (x*x*(y*y))*trDet a b b d
```


## Exercise 56.2 · A failure of simultaneous diagonalization. ★★

Take B diagonal with entries one and zero. Let A−B have all entries one. Compute the two products AB and BA and compare the determinant ratio of I+A to I+B.

Checked inline · 56. A preconditioner with a known determinant · PDF code p. 339 · EPUB c56.xhtml · [C26.trNoCommute](C26.lean#L30065)

```lean
theorem trNoCommute :
    (2 : Int)*0+1*0 ≠ 1*1+0*1 ∧
    trDet 3 1 1 2 = 5 ∧ trDet 2 0 0 1 = 2 ∧
    2+3 = 5
```


## Lemma 56.3 · Control by two residual summaries.

If a finite nonnegative list is bounded by r and its sum by t, its sum of squares is at most rt.

Checked inline · 56. A preconditioner with a known determinant · PDF code p. 340 · EPUB c56.xhtml · [C26.trMixedNorm](C26.lean#L30078)

```lean
theorem trMixedNorm (xs : List Nat) (r t : Nat)
    (h : ∀ a ∈ xs, a ≤ r) (g : xs.sum ≤ t) :
    trMass xs ≤ r*t
```


## Exercise 56.4 · A tail concentrated in one direction. ★★

At fixed trace six and norm bound four, compare the two residual spectra (4,2,0) and (2,2,2). Evaluate the common bound and the actual sums of squares.

Checked inline · 56. A preconditioner with a known determinant · PDF code p. 340 · EPUB c56.xhtml · [C26.trSummaries](C26.lean#L30100)

```lean
theorem trSummaries :
    trMass [4,2,0] = 20 ∧ trMass [2,2,2] = 12 ∧
    4*6 = 24 ∧ 2*6 = 12
```


## Example 56.5 · Inspecting the preconditioned residual.

For A with rows (2,1) and (1,1) and B with rows (1,0) and (0,0), AB and BA differ. The ratio of shifted determinants is five halves. With C diagonal of entries √(1/2) and one, the matrix E=C(A−B)C has rank one, trace three halves and shifted determinant five halves.

Checked inline · 56. A preconditioner with a known determinant · PDF code p. 340 · EPUB c56.xhtml · [C26.trFullCongruence](C26.lean#L30119)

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

- Checked inside [C26.trFullCongruence / h](C26.lean#L30130) · `: Real.sqrt (1/2)^2 = 1/2`

## Theorem 57.1 · More independent probes preserve the guarantee.

In the integer test for inverse failure probability h, if m probes suffice and m is at most n, then n probes also suffice with the same pilot and error budgets.

Checked inline · 57. When one probe can be justified · PDF code p. 341 · EPUB c57.xhtml · [C26.trMore](C26.lean#L30162)

```lean
theorem trMore (v a b m n h : Nat) (x : trAdequate v a b m h)
    (y : m ≤ n) : trAdequate v a b n h
```


## Exercise 57.2 · A threshold between one and two. ★★

Use thousandths as error units and their squares as variance units. Take total tolerance 50, quadrature allowance ten and inverse failure probability twenty. Where is the largest integral V for a single probe, and what happens at the next integer?

Checked inline · 57. When one probe can be justified · PDF code p. 341 · EPUB c57.xhtml · [C26.trOneOrTwo](C26.lean#L30175)

```lean
theorem trOneOrTwo :
    trAdequate 40 50 10 1 20 ∧
    ¬ trAdequate 41 50 10 1 20 ∧
    trAdequate 41 50 10 2 20
```


## Proposition 57.3 · A break-even rule.

With fixed k, compare a pilot enlarged by d products against a saving of j probes. The enlarged pilot costs no more precisely when d is at most kj.

Checked inline · 57. When one probe can be justified · PDF code p. 341 · EPUB c57.xhtml · [C26.trBuy](C26.lean#L30192)

```lean
theorem trBuy (r k m j d : Nat) :
    r+d+k*m ≤ r+k*(m+j) ↔ d ≤ k*j
```


## Exercise 57.4 · Changing both knobs. ★★

A pilot of width twenty leaves a requirement of five probes at twelve steps. A pilot of width fifty leaves a single probe at eight steps. Compare total products and determine the extra projection overhead, in product-time units, that would erase the advantage.

Checked inline · 57. When one probe can be justified · PDF code p. 341 · EPUB c57.xhtml · [C26.trTwoPilots](C26.lean#L30206)

```lean
theorem trTwoPilots (e : Nat) :
    50+1*8+e ≤ 20+5*12 ↔ e ≤ 22
```


## Proposition 58.1 · Two ways to obtain 196.

The mean squared deviation of the four distinct measurements is 196. The sum-of-squares formula of Chapter 47 gives the same answer.

Checked inline · 58. Enumerate every probe · PDF code p. 342 · EPUB c58.xhtml · [C26.trCensus](C26.lean#L30233)

```lean
theorem trCensus :
    40+20+8+4 = 4*18 ∧ trFourVar 18 40 20 8 4 = 4*196 ∧
    4*(6^2+3^2+2^2) = 196
```


## Lemma 58.2 · A rescaling of errors.

For every squared inner product s the two centered estimates, with the second multiplied by fourteen, are negatives of one another.

Checked inline · 58. Enumerate every probe · PDF code p. 342 · EPUB c58.xhtml · [C26.trPointwise](C26.lean#L30250)

```lean
theorem trPointwise (s : Int) :
    (4+s-18)+(14*19-s-14*18) = 0
```


## Exercise 58.3 · Check the intermediate strategy. ★★

Recover the two measurements after coordinate deflation by considering the product of the second and third signs. Compute the variance reduction factor with respect to an ordinary sign probe.

Checked inline · 58. Enumerate every probe · PDF code p. 342 · EPUB c58.xhtml · [C26.trAxis](C26.lean#L30263)

```lean
theorem trAxis :
    trDev 22 18 + trDev 14 18 = 2*16 ∧
    196*4 = 49*16
```


## Exercise 58.4 · Check the basis dependence. ★★

Replace u by the first coordinate vector, keeping the same rule A = I+uuᵀ. What does the sign estimator return? Compare the variance of the coordinate estimator.

Checked inline · 58. Enumerate every probe · PDF code p. 342 · EPUB c58.xhtml · [C26.trDiagonalCheck](C26.lean#L30277)

```lean
theorem trDiagonalCheck :
    8+4+4+4 = 4*5 ∧ trFourVar 5 8 4 4 4 = 4*3
```


## Example 58.5 · Deflation leaves one random product.

After removing the first coordinate in the four-dimensional experiment, the total estimate is 18+4bc for the second and third signs b and c. The values fourteen and twenty-two have equal probability. The variance is sixteen and the original variance divided by this one is 49/4.

Checked inline · 58. Enumerate every probe · PDF code p. 343 · EPUB c58.xhtml · [C26.trAxisLaw](C26.lean#L30297)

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

Checked inline · 58. Enumerate every probe · PDF code p. 343 · EPUB c58.xhtml · [C26.trDiagonalLaw](C26.lean#L30324)

```lean
theorem trDiagonalLaw :
    (∀ a b c d : ℝ, a^2 = 1 → b^2 = 1 → c^2 = 1 → d^2 = 1 →
      (a^2+b^2+c^2+d^2)+a^2 = 5) ∧
    trCoordinateMean id = 5 ∧
    trCoordinateMean (fun t => (t-5)^2) = 3 ∧
    trCoordinateMean (fun t => if t = 8 then 1 else 0) = 1/4 ∧
    trCoordinateMean (fun t => if t = 4 then 1 else 0) = 3/4
```


## Theorem 58.7 · Keep the spectrum fixed.

For a vector u in a real Euclidean space use the quadratic reading given by the squared norm of the probe plus the square of its inner product with u. Replacing u by any v of equal length gives an orthogonally equivalent reading. In particular the entire distribution under a standard Gaussian probe is unchanged.

Checked inline · 58. Enumerate every probe · PDF code p. 343 · EPUB c58.xhtml · [C26.trSameLength](C26.lean#L30357)

```lean
theorem trSameLength {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (u v : E) (h : ‖u‖ = ‖v‖) :
    (∃ R : E ≃ₗᵢ[ℝ] E, R u = v ∧
      ∀ z, trRankOneRead v (R z) = trRankOneRead u z) ∧
    (stdGaussian E).map (trRankOneRead u) =
      (stdGaussian E).map (trRankOneRead v)
```

- Checked inside [C26.trSameLength / eq](C26.lean#L30367) · `(z : E) : trRankOneRead v (R z) = trRankOneRead u z`
- Checked inside [C26.trSameLength / mc](C26.lean#L30371) · `: Continuous (trRankOneRead v)`
- Checked inside [C26.trSameLength / comp](C26.lean#L30372) · `: trRankOneRead v ∘ R = trRankOneRead u`

## Exercise 58.8 · ★★★ · Change just the basis.

Replace the original update vector (3,2,1,0) by the first axis vector multiplied by the square root of fourteen. Check equality of the two Gaussian laws. Show that every sign vector gives eighteen in the new basis and that the old sign census is different.

Checked inline · 58. Enumerate every probe · PDF code p. 344 · EPUB c58.xhtml · [C26.trAlignedExperiment](C26.lean#L30391)

```lean
theorem trAlignedExperiment :
    (stdGaussian _).map (trRankOneRead trCensusVector) =
      (stdGaussian _).map (trRankOneRead trAlignedVector) ∧
    (∀ z : EuclideanSpace ℝ (Fin 4), (∀ i, (z i)^2 = 1) →
      trRankOneRead trAlignedVector z = 18) ∧
    ∃ z : EuclideanSpace ℝ (Fin 4), (∀ i, (z i)^2 = 1) ∧
      trRankOneRead trCensusVector z = 40
```

- Checked inside [C26.trAlignedExperiment / sq](C26.lean#L30398) · `: (Real.sqrt 14)^2 = 14`
- Checked inside [C26.trAlignedExperiment / length](C26.lean#L30399) · `: ‖trCensusVector‖ = ‖trAlignedVector‖`
- Checked inside [C26.trAlignedExperiment / mass](C26.lean#L30405) · `: ‖z‖^2 = 4`

## Corollary 58.9 · A separating event.

Under the uniform law on the sixteen sign strings, the probability of observing forty is at least one sixteenth before alignment and zero afterwards.

Checked inline · 58. Enumerate every probe · PDF code p. 344 · EPUB c58.xhtml · [C26.trFortyContrast](C26.lean#L30432)

```lean
theorem trFortyContrast :
    1/16 ≤ trFortyMass trCensusVector ∧ trFortyMass trAlignedVector = 0
```

- Checked inside [C26.trFortyContrast / count](C26.lean#L30434) · `: (Fintype.card (Fin 4 → Bool) : ℝ) = 16`
- Checked inside [C26.trFortyContrast / full](C26.lean#L30440) · `: trRankOneRead trCensusVector (WithLp.toLp 2 (trCoordinate fun _ => false)) = 40`
- Checked inside [C26.trFortyContrast / pos](C26.lean#L30445) · `:= Finset.card_pos.mpr (show (Finset.univ.filter fun z : Fin 4 → Bool => trRankOneRead trCensusVector (WithLp.toLp 2 (trCoordinate z)) = 40).Nonempty from ⟨fun _ => false,Finset.mem_filter.mpr ⟨Finset.mem_univ _,full⟩⟩)`
- Checked inside [C26.trFortyContrast / none](C26.lean#L30451) · `: (Finset.univ.filter fun z : Fin 4 → Bool => trRankOneRead trAlignedVector (WithLp.toLp 2 (trCoordinate z)) = 40) = ∅`
- Checked inside [C26.trFortyContrast / unit](C26.lean#L30456) · `(i : Fin 4) : ((WithLp.toLp 2 (trCoordinate z) : EuclideanSpace ℝ (Fin 4)) i)^2 = 1`
- Checked inside [C26.trFortyContrast / h](C26.lean#L30461) · `:= (Finset.mem_filter.mp hz).2`

## Theorem 59.1 · Exact cancellation of the random part.

For any squared projection s the corrected error about eighteen is (1−α)(s−14). In particular the correction α equal to one gives zero error on every input.

Checked inline · 59. A control variate can beat deflation · PDF code p. 345 · EPUB c59.xhtml · [C26.trCorrect](C26.lean#L30490)

```lean
theorem trCorrect (s a : Int) :
    trControl s a - 18 = (1-a)*(s-14) ∧
    trControl s 1 = 18
```


## Exercise 59.2 · A fitted coefficient that changes the mean. ★★★

Evaluate the corrected mean in the two-outcome example. What would happen if the coefficient were the independent sign of a second experiment?

Checked inline · 59. A control variate can beat deflation · PDF code p. 345 · EPUB c59.xhtml · [C26.trFitted](C26.lean#L30511)

```lean
theorem trFitted :
    let f := fun a b : Int => 10-a*b
    f 1 1 + f (-1) (-1) = 18 ∧
    f 1 1 + f 1 (-1) + f (-1) 1 + f (-1) (-1) = 40
```


## Proposition 59.3 · A cleared square.

Adding the squared covariance to the scaled score gives exactly the squared residual of the normal equation.

Checked inline · 59. A control variate can beat deflation · PDF code p. 346 · EPUB c59.xhtml · [C26.trComplete](C26.lean#L30532)

```lean
theorem trComplete (v c a : Int) :
    v*trScore v c a + c*c = (v*a-c)*(v*a-c)
```

- Checked inside [C26.trComplete / p](C26.lean#L30534) · `: v*(v*(a*a)) = v*a*(v*a)`
- Checked inside [C26.trComplete / q](C26.lean#L30535) · `: v*(2*(c*a)) = 2*(v*a*c)`

## Exercise 59.4 · A zero-variance control. ★★

Can the optimal coefficient formula be used when W is already constant? Show what the correction does and determine the covariance.

Checked inline · 59. A control variate can beat deflation · PDF code p. 346 · EPUB c59.xhtml · [C26.trConstant](C26.lean#L30550)

```lean
theorem trConstant (x w a : Int) :
    x-a*(w-w) = x ∧ trScore 0 0 a = 0
```


## Counterexample 59.5 · A correct expectation can depend on who fits the coefficient.

For a balanced sign W, the correction 10−αW has mean nine when α=W. For a separately drawn independent fair sign α the values nine and eleven each have probability one half, with mean ten.

Checked inline · 59. A control variate can beat deflation · PDF code p. 346 · EPUB c59.xhtml · [C26.trFitLaw](C26.lean#L30563)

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

Checked inline · 59. A control variate can beat deflation · PDF code p. 346 · EPUB c59.xhtml · [C26.trConstantControl](C26.lean#L30584)

```lean
theorem trConstantControl {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T W : Ω → ℝ}
    (ht : MemLp T 2 μ) (w : ℝ) (hw : W =ᵐ[μ] fun _ => w) :
    Integrable T μ ∧ Integrable W μ ∧
    (∀ a : ℝ, (fun ω => T ω - a*(W ω-w)) =ᵐ[μ] T) ∧
    covariance T W μ = 0 ∧ variance W μ = 0
```

- Checked inside [C26.trConstantControl / mean](C26.lean#L30590) · `: (∫ ω, W ω ∂μ) = w`

## Theorem 60.1 · A persistent ordering.

For every budget at least three the leading-direction strategy has no larger risk than the coordinate strategy, which has no larger risk than the ordinary estimator under the given menu.

Checked inline · 60. A decision under a product budget · PDF code p. 347 · EPUB c60.xhtml · [C26.trOrdering](C26.lean#L30631)

```lean
theorem trOrdering (b : Nat) (h : 3 ≤ b) :
    trRiskLE 1 2 16 1 b ∧ trRiskLE 16 1 196 0 b
```


## Exercise 60.2 · Change the setup charge. ★★

A better pilot costs eleven products and achieves variance one per subsequent observation. The cheaper pilot still costs one with variance sixteen. Find the first admissible integer budget at which the more expensive method is at least as accurate.

Checked inline · 60. A decision under a product budget · PDF code p. 347 · EPUB c60.xhtml · [C26.trLate](C26.lean#L30645)

```lean
theorem trLate (b : Nat) :
    trRiskLE 1 11 16 1 b ↔ 12 ≤ b
```


## Proposition 60.3 · Optimal allocation on two pilot outcomes.

The cleared excess is the square of y−3x. It vanishes at counts two and six. This argument compares allocations with the same expected cost.

Checked inline · 60. A decision under a product budget · PDF code p. 347 · EPUB c60.xhtml · [C26.trAllocation](C26.lean#L30667)

```lean
theorem trAllocation (x y : Int) :
    trAlloc x y = (y-3*x)*(y-3*x) ∧ trAlloc 2 6 = 0
```

- Checked inside [C26.trAllocation / e](C26.lean#L30674) · `: 3*x*(3*x) = 9*(x*x)`

## Exercise 60.4 · Expected cost versus a hard cap. ★★

For the two allocations compare the average number of probes and the largest number on any run. Which one is allowed under a hard cap of four?

Checked inline · 60. A decision under a product budget · PDF code p. 348 · EPUB c60.xhtml · [C26.trHardCap](C26.lean#L30690)

```lean
theorem trHardCap (x y : Nat) (a : x ≤ 4) (b : y ≤ 4)
    (h : x+y = 8) : x = 4 ∧ y = 4
```


## Theorem 60.5 · Exact optimal risk.

On the positive real line, fix x+y = 8. The average risk of the two pilot outcomes is at least one, with equality only at (2,6). Equal allocation gives 5/4.

Checked inline · 60. A decision under a product budget · PDF code p. 348 · EPUB c60.xhtml · [C26.trRealAllocation](C26.lean#L30703)

```lean
theorem trRealAllocation (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (cost : x+y = 8) :
    (trRisk x y-1)*(16*x*y) = (y-3*x)^2 ∧
    1 ≤ trRisk x y ∧
    (trRisk x y = 1 ↔ x = 2 ∧ y = 6) ∧
    trRisk 4 4 = 5/4 ∧ trRisk 2 6 = 1
```

- Checked inside [C26.trRealAllocation / h](C26.lean#L30709) · `: (trRisk x y - 1)*(16*x*y) = (y-3*x)^2`
- Checked inside [C26.trRealAllocation / hp](C26.lean#L30713) · `: 0 < 16*x*y`
- Checked inside [C26.trRealAllocation / hmin](C26.lean#L30714) · `: 1 ≤ trRisk x y`
- Checked inside [C26.trRealAllocation / e](C26.lean#L30723) · `:= sub_eq_zero.mp (sq_eq_zero_iff.mp h.symm)`

## Example 60.6 · The mean conceals a peak.

Both allocations in Exercise 60.4 use four probes on average. Only the equal allocation meets the cap of four.

Checked inline · 60. A decision under a product budget · PDF code p. 348 · EPUB c60.xhtml · [C26.trCaps](C26.lean#L30735)

```lean
theorem trCaps :
    ((4:ℝ)+4)/2 = 4 ∧ ((2:ℝ)+6)/2 = 4 ∧
    max (4:ℕ) 4 ≤ 4 ∧ max (2:ℕ) 6 = 6 ∧ ¬ max (2:ℕ) 6 ≤ 4
```
