# F25 · Tensor Categories

Working draft. The English statements below include the assumptions. The Lean signatures use the variables declared in the linked source. Each numbered result is followed by its proof or solution and its complete code. Local steps are checked within the enclosing declaration.

[PDF](F25.pdf) · [EPUB](F25.epub) · [Dependencies](axioms.txt)

## Theorem 1.1 · The pentagon.

From the fully left-nested product of A, B, C and D to the fully right-nested one, two outer reassociations equal the route that reassociates the first three entries, then the outside, then the last three.

Checked inline · 1. Reading the pentagon · PDF code p. 13 · EPUB c1.xhtml · [F25.pentagon](F25.lean#L66)

```lean
theorem pentagon :
    (fun p : ((A × B) × C) × D => assoc (assoc p)) =
    (fun p => pairMap id assoc (assoc (pairMap assoc id p)))
```


## Exercise 1.2 · The triangle.

Use the one-element type Unit as the unit object. The left unitor drops the first entry of a pair beginning with Unit. The right unitor drops the last entry of a pair ending in Unit. For a triple with Unit in the middle and parentheses on the left, compare applying the right unitor inside with reassociating and then applying the left unitor inside.

Checked inline · 1. Reading the pentagon · PDF code p. 13 · EPUB c1.xhtml · [F25.triangle](F25.lean#L79)

```lean
theorem triangle :
    (fun p : (A × Unit) × B => pairMap Prod.fst id p) =
    (fun p => pairMap id Prod.snd (assoc p))
```


## Theorem 2.1 · Rigidity in the product model.

A and B form a dual pair for this tensor exactly when each is a singleton, meaning that it has a chosen element equal to every element.

Checked inline · 2. A string that will not straighten · PDF code p. 16 · EPUB c2.xhtml · [F25.rigidity](F25.lean#L114)

```lean
theorem rigidity : DualPair A B ↔ Singleton A ∧ Singleton B
```


## Exercise 2.2 · Two ways to fail.

Show that neither the empty type nor the type of Booleans can have a right partner in a dual pair. Which half of the singleton condition causes each failure?

Checked inline · 2. A string that will not straighten · PDF code p. 16 · EPUB c2.xhtml · [F25.noPartners](F25.lean#L130)

```lean
theorem noPartners (B : Type) :
    ¬ DualPair Empty B ∧ ¬ DualPair Bool B
```


## Proposition 3.1 · Reading the table.

Multiplying by I on either side fixes every multiplicity pair, and the square of X is the sum of I and X.

Checked inline · 3. Multiplicities and a fusion rule · PDF code p. 19 · EPUB c3.xhtml · [F25.table](F25.lean#L164)

```lean
theorem table (p : Mult) :
    fuse I p = p ∧ fuse p I = p ∧ fuse X X = add I X
```


## Theorem 3.2 · Associativity of multiplicities.

For any three multiplicity pairs the two associations of fusion are equal.

Checked inline · 3. Multiplicities and a fusion rule · PDF code p. 19 · EPUB c3.xhtml · [F25.associative](F25.lean#L176)

```lean
theorem associative (p q r : Mult) :
    fuse (fuse p q) r = fuse p (fuse q r)
```


## Exercise 3.3 · A recurrence from tensor powers.

Define the zeroth tensor power to be I and multiply on the right by X for each new power. Show that the second multiplicities at indices n, n plus one and n plus two satisfy the Fibonacci recurrence. Determine the two initial values as well.

Checked inline · 3. Multiplicities and a fusion rule · PDF code p. 20 · EPUB c3.xhtml · [F25.recurrence](F25.lean#L197)

```lean
theorem recurrence :
    (power 0).2 = 0 ∧ (power 1).2 = 1 ∧
    ∀ n, (power (n+2)).2 = (power n).2 + (power (n+1)).2
```


## Lemma 4.1 · The coordinate change.

For every pair with entries a and b, R returns the pair with entries b and a plus b.

Checked inline · 4. Recovering a missing factor · PDF code p. 22 · EPUB c4.xhtml · [F25.change](F25.lean#L221)

```lean
theorem change (a b : Nat) : R (a,b) = (b,a+b)
```


## Theorem 4.2 · The image and its fibers.

A pair with entries u and v has a preimage under R exactly when u is at most v. Whenever a preimage exists it is unique, with entries v minus u and u.

Checked inline · 4. Recovering a missing factor · PDF code p. 22 · EPUB c4.xhtml · [F25.fibers](F25.lean#L231)

```lean
theorem fibers (u v : Nat) :
    ((∃ p, R p = (u,v)) ↔ u ≤ v) ∧
    (∀ p, R p = (u,v) → p = (v-u,u))
```


## Exercise 4.3 · Cancellation without an inverse.

Prove that equal outputs under R force equal inputs, yet there is no multiplicity pair p whose fusion with X on the right equals I.

Checked inline · 4. Recovering a missing factor · PDF code p. 23 · EPUB c4.xhtml · [F25.cancelOnly](F25.lean#L253)

```lean
theorem cancelOnly :
    (∀ p q, R p = R q → p = q) ∧ ¬ ∃ p, fuse p X = I
```

- Checked inside [F25.cancelOnly / uniq](F25.lean#L257) · `:= (fibers (R q).1 (R q).2).2`
- Checked inside [F25.cancelOnly / impossible](F25.lean#L260) · `:= (fibers 1 0).1.mp h`

## Lemma 5.1 · The dimension equation.

If d satisfies the three requirements, the square of d at X is one plus d at X.

Checked inline · 5. Testing a proposed dimension · PDF code p. 25 · EPUB c5.xhtml · [F25.dimensionEquation](F25.lean#L283)

```lean
theorem dimensionEquation (d : Mult → Nat) (h : Dimension d) :
    d X * d X = 1 + d X
```


## Theorem 5.2 · An integral obstruction.

No natural-valued function on the multiplicity pairs satisfies all three dimension requirements.

Checked inline · 5. Testing a proposed dimension · PDF code p. 25 · EPUB c5.xhtml · [F25.noDimension](F25.lean#L294)

```lean
theorem noDimension : ¬ ∃ d, Dimension d
```

- Checked inside [F25.noDimension / eq](F25.lean#L296) · `:= dimensionEquation d h`
- Checked inside [F25.noDimension / options](F25.lean#L299) · `: n = 0 ∨ n = 1`
- Checked inside [F25.noDimension / lower](F25.lean#L305) · `:= Nat.mul_le_mul_right n (show 2 ≤ n by omega)`

## Exercise 5.3 · The cost of forgetting the unit.

Suppose an assignment respects sums and products but has value zero at I. Determine the assignment everywhere. Then show that the identically zero assignment really does respect these two operations.

Checked inline · 5. Testing a proposed dimension · PDF code p. 26 · EPUB c5.xhtml · [F25.zeroCase](F25.lean#L315)

```lean
theorem zeroCase :
    (∀ d : Mult → Nat, d I = 0 →
      (∀ p q, d (add p q) = d p + d q) →
      (∀ p q, d (fuse p q) = d p * d q) → ∀ p, d p = 0) ∧
    (let z := fun _ : Mult => 0
     z I = 0 ∧ (∀ p q, z (add p q) = z p + z q) ∧
       (∀ p q, z (fuse p q) = z p * z q))
```


## Proposition 6.1 · The independent changes.

For functions f from A to B and g from C to D, applying f to the first coordinate and g to the second in either order yields the product arrow.

Checked inline · 6. What a tensor must remember · PDF code p. 29 · EPUB c6.xhtml · [F25.linInterchange](F25.lean#L349)

```lean
theorem linInterchange (f : A → B) (g : C → D) :
    (fun p : A × C => pairMap id g (pairMap f id p)) =
      pairMap f g ∧
    (fun p : A × C => pairMap f id (pairMap id g p)) =
      pairMap f g
```


## Exercise 6.2 · Passing through a bracket.

Show that the associator for products is natural in all three variables simultaneously.

Checked inline · 6. What a tensor must remember · PDF code p. 30 · EPUB c6.xhtml · [F25.linNatAssoc](F25.lean#L372)

```lean
theorem linNatAssoc {U V W : Type}
    (f : A → U) (g : B → V) (h : C → W) :
    (fun p : (A × B) × C =>
      assoc (pairMap (pairMap f g) h p)) =
    (fun p => pairMap f (pairMap g h) (assoc p))
```


## Lemma 6.3 · Two products become one.

Suppose two operations have the same two-sided unit and satisfy the displayed interchange law. Then their values agree on every ordered pair.

Checked inline · 6. What a tensor must remember · PDF code p. 32 · EPUB c6.xhtml · [F25.linProducts](F25.lean#L404)

```lean
theorem linProducts {S : Type} (m : LinScalars S) (x y : S) :
    m.seq x y = m.par x y
```

- Checked inside [F25.linProducts / h](F25.lean#L406) · `:= m.grid x m.e m.e y`

## Theorem 6.4 · Eckmann and Hilton's argument.

Under the same assumptions sequential multiplication is commutative.

Checked inline · 6. What a tensor must remember · PDF code p. 33 · EPUB c6.xhtml · [F25.linScalarComm](F25.lean#L417)

```lean
theorem linScalarComm {S : Type} (m : LinScalars S) (x y : S) :
    m.seq x y = m.seq y x
```

- Checked inside [F25.linScalarComm / h](F25.lean#L419) · `:= m.grid m.e x y m.e`

## Exercise 6.5 · An impossible unit.

Can the full function monoid on a two-element set serve as the sequential scalar monoid in this argument?

Checked inline · 6. What a tensor must remember · PDF code p. 33 · EPUB c6.xhtml · [F25.linImpossible](F25.lean#L430)

```lean
theorem linImpossible :
    ¬ ∃ m : LinScalars (Bool → Bool),
      ∀ f g, m.seq f g = f ∘ g
```

- Checked inside [F25.linImpossible / bad](F25.lean#L434) · `:= linScalarComm m (fun _ => true) (fun _ => false)`

## Lemma 7.1 · Conservation of the word.

One forward move preserves the ordered list of leaves and their number.

Checked inline · 7. A proof by rotating trees · PDF code p. 35 · EPUB c7.xhtml · [F25.linWordLaw](F25.lean#L477)

```lean
theorem linWordLaw {u v : LinTree A} (h : LinTurn u v) :
    linWord u = linWord v ∧ linSize u = linSize v
```


## Exercise 7.2 · The choice of potential.

A fork contributes the number of leaves in its left child to a total weight. Compute the exact decrease at a root turn. Explain why simply counting internal vertices would fail.

Checked inline · 7. A proof by rotating trees · PDF code p. 36 · EPUB c7.xhtml · [F25.linDrop](F25.lean#L492)

```lean
theorem linDrop (u v w : LinTree A) :
    linWeight (.fork (.fork u v) w) =
      linWeight (.fork u (.fork v w)) + linSize u
```


## Lemma 7.3 · No empty left child.

Every tree in this grammar has positive size.

Checked inline · 7. A proof by rotating trees · PDF code p. 36 · EPUB c7.xhtml · [F25.linPositive](F25.lean#L505)

```lean
theorem linPositive (t : LinTree A) : 0 < linSize t
```


## Theorem 7.4 · Descent in context.

Every forward move strictly decreases total weight.

Checked inline · 7. A proof by rotating trees · PDF code p. 37 · EPUB c7.xhtml · [F25.linDescent](F25.lean#L519)

```lean
theorem linDescent {u v : LinTree A} (h : LinTurn u v) :
    linWeight v < linWeight u
```

- Checked inside [F25.linDescent / pos](F25.lean#L524) · `:= linPositive u`

## Exercise 7.5 · A bound before evaluating arrows.

A chain starts at a tree t of weight m and performs n forward turns. Bound n using m and the final weight. Model the recorded weights by a list in which each new entry is strictly smaller than the previous one.

Checked inline · 7. A proof by rotating trees · PDF code p. 40 · EPUB c7.xhtml · [F25.linBudget](F25.lean#L563)

```lean
theorem linBudget (ns : List Nat) (m : Nat)
    (h : LinDecreases m ns) : ns.length + linLast m ns ≤ m
```

- Checked inside [F25.linBudget / bound](F25.lean#L568) · `:= ih n h.2`
- Checked inside [F25.linBudget / lt](F25.lean#L569) · `: n < m`

## Lemma 8.1 · Detecting the missing source.

The only integer fixed by negation is zero, while every integer is fixed by multiplication by the product of two negative signs.

Checked inline · 8. Transporting a tensor · PDF code p. 43 · EPUB c8.xhtml · [F25.linSignTest](F25.lean#L612)

```lean
theorem linSignTest (n : Int) :
    (linSign n = n ↔ n = 0) ∧ (-1 : Int) * (-1) * n = n
```


## Exercise 8.2 · No surjection.

Can the coefficient one of the fixed tensor line be obtained as a product of two fixed sign coefficients? Explain why allowing sums of elementary fixed tensors does not repair the vector space example.

Checked inline · 8. Transporting a tensor · PDF code p. 44 · EPUB c8.xhtml · [F25.linSignGap](F25.lean#L626)

```lean
theorem linSignGap :
    ¬ ∃ a b : Int, linSign a = a ∧ linSign b = b ∧ a*b = 1
```


## Proposition 8.3 · Concatenating substitutions.

For every replacement rule r, substitution carries the empty word to the empty word and distributes over concatenation.

Checked inline · 8. Transporting a tensor · PDF code p. 45 · EPUB c8.xhtml · [F25.linSubstLaw](F25.lean#L649)

```lean
theorem linSubstLaw (r : A → List B) (xs ys : List A) :
    linSubst r [] = [] ∧
    linSubst r (xs ++ ys) = linSubst r xs ++ linSubst r ys
```


## Theorem 8.4 · A free source.

An operation on words that preserves concatenation and the empty word and agrees with r on singleton words equals substitution by r.

Checked inline · 8. Transporting a tensor · PDF code p. 46 · EPUB c8.xhtml · [F25.linFree](F25.lean#L665)

```lean
theorem linFree (r : A → List B) (F : List A → List B)
    (unit : F [] = [])
    (mul : ∀ x y, F (x ++ y) = F x ++ F y)
    (letters : ∀ a, F [a] = r a) :
    F = linSubst r
```


## Exercise 8.5 · Two stages of replacement.

First substitute r and then s. Find a single replacement rule giving their composite on every input.

Checked inline · 8. Transporting a tensor · PDF code p. 47 · EPUB c8.xhtml · [F25.linSubstComp](F25.lean#L684)

```lean
theorem linSubstComp (r : A → List B) (s : B → List C)
    (xs : List A) :
    linSubst s (linSubst r xs) = linSubst (linSubst s ∘ r) xs
```


## Lemma 9.1 · Cancellation from a retraction.

If p after i is the identity, then i takes distinct inputs to distinct outputs.

Checked inline · 9. What linearity adds · PDF code p. 50 · EPUB c9.xhtml · [F25.linRetract](F25.lean#L721)

```lean
theorem linRetract (i : A → B) (p : B → A)
    (h : ∀ a, p (i a) = a) (a b : A) (e : i a = i b) :
    a = b
```


## Proposition 9.2 · Testing both projections.

In this record two columns are equal exactly when their two projections agree.

Checked inline · 9. What linearity adds · PDF code p. 51 · EPUB c9.xhtml · [F25.linColumnEq](F25.lean#L745)

```lean
theorem linColumnEq (d : LinColumns A B C) (x y : C) :
    x = y ↔ d.fst x = d.fst y ∧ d.snd x = d.snd y
```


## Exercise 9.3 · Existence with all parameters.

Given two families of coordinates on D, construct the family of columns and prove that any family having those coordinates equals it.

Checked inline · 9. What linearity adds · PDF code p. 52 · EPUB c9.xhtml · [F25.linAssemble](F25.lean#L761)

```lean
theorem linAssemble (d : LinColumns A B C)
    (f : D → A) (g : D → B) :
    ∃ t : D → C,
      (∀ x, d.fst (t x) = f x ∧ d.snd (t x) = g x) ∧
      ∀ s : D → C,
        (∀ x, d.fst (s x) = f x ∧ d.snd (s x) = g x) → s = t
```


## Exercise 9.4 · Why reassembly matters.

Can a point be reconstructed uniquely from its first two Boolean coordinates if a third Boolean coordinate is allowed? Exhibit a choice of make with both projection laws but two different points over the same coordinates.

Checked inline · 9. What linearity adds · PDF code p. 53 · EPUB c9.xhtml · [F25.linThird](F25.lean#L783)

```lean
theorem linThird :
    ∃ m : Bool → Bool → Bool × Bool × Bool,
      (∀ x y, (m x y).1 = x ∧ (m x y).2.1 = y) ∧
      ∃ p, m p.1 p.2.1 ≠ (p : Bool × Bool × Bool)
```


## Lemma 10.1 · A relation in the quotient.

The outer array carries sums in either slot to the sum of the corresponding arrays.

Checked inline · 10. The universal property of a pure tensor · PDF code p. 57 · EPUB c10.xhtml · [F25.linOuterAdd](F25.lean#L836)

```lean
theorem linOuterAdd (u v w : LinVec) :
    linOuter (linPlus u v) w =
      linSum (linOuter u w) (linOuter v w) ∧
    linOuter u (linPlus v w) =
      linSum (linOuter u v) (linOuter u w)
```


## Proposition 10.2 · Two simple summands suffice.

Every tile is the sum of the outer array of the first basis vector with the first row and that of the second basis vector with the second row.

Checked inline · 10. The universal property of a pure tensor · PDF code p. 57 · EPUB c10.xhtml · [F25.linRows](F25.lean#L850)

```lean
theorem linRows (a : LinTile) :
    linSum (linOuter linE a.1) (linOuter linF a.2) = a
```


## Theorem 10.3 · Uniqueness of a readout.

Two additive integer-valued functions on tiles agreeing on all outer arrays agree on every tile.

Checked inline · 10. The universal property of a pure tensor · PDF code p. 58 · EPUB c10.xhtml · [F25.linReadout](F25.lean#L861)

```lean
theorem linReadout (f g : LinTile → Int)
    (hf : ∀ a b, f (linSum a b) = f a + f b)
    (hg : ∀ a b, g (linSum a b) = g a + g b)
    (h : ∀ x y, f (linOuter x y) = g (linOuter x y)) :
    f = g
```


## Exercise 10.4 · Extending an alternating form.

Construct an additive readout which on the outer array of x,y gives the determinant of the two input columns.

Checked inline · 10. The universal property of a pure tensor · PDF code p. 59 · EPUB c10.xhtml · [F25.linAlternator](F25.lean#L882)

```lean
theorem linAlternator :
    (∀ a b, linSkew (linSum a b) = linSkew a + linSkew b) ∧
    ∀ x y, linSkew (linOuter x y) = x.1*y.2 - x.2*y.1
```


## Exercise 10.5 · A tensor that cannot be pure.

Show that the identity tile cannot be the outer array of two integer vectors.

Checked inline · 10. The universal property of a pure tensor · PDF code p. 59 · EPUB c10.xhtml · [F25.linMixed](F25.lean#L898)

```lean
theorem linMixed : ¬ ∃ x y, linOuter x y = (linE,linF)
```

- Checked inside [F25.linMixed / cross](F25.lean#L900) · `: (linOuter x y).1.1 * (linOuter x y).2.2 = (linOuter x y).1.2 * (linOuter x y).2.1`

## Exercise 11.1 · Where does the identity sit?

Compute the tensor of the identity matrix with itself. Describe its support as a condition on ordered pairs.

Checked inline · 11. Reading a tensor of matrices · PDF code p. 61 · EPUB c11.xhtml · [F25.linKronId](F25.lean#L940)

```lean
theorem linKronId (i j a b : Bool) :
    linKron linDelta linDelta i j a b =
      if (i,j) = (a,b) then 1 else 0
```


## Theorem 11.2 · Interchange in coordinates.

Composing the two four by four operators gives the Kronecker product of the two separate composites.

Checked inline · 11. Reading a tensor of matrices · PDF code p. 62 · EPUB c11.xhtml · [F25.linKronMul](F25.lean#L961)

```lean
theorem linKronMul (m n p q : LinMat) (i j a b : Bool) :
    linThrough m n p q i j a b =
      linKron (linMul m p) (linMul n q) i j a b
```


## Proposition 11.3 · Multiplying an array on both sides.

Acting on a two by two array by the tensor of m and n gives the same entries as multiplying by m on the left and the transpose of n on the right.

Checked inline · 11. Reading a tensor of matrices · PDF code p. 63 · EPUB c11.xhtml · [F25.linArrayLaw](F25.lean#L986)

```lean
theorem linArrayLaw (m n t : LinMat) :
    linAct m n t = linMul (linMul m t) (linTrn n)
```


## Exercise 11.4 · A mistaken convention.

Take m and the input array to be identities. Let n have only an upper right entry, equal to one. Compute the two off-diagonal output coefficients. What error results from omitting the transpose?

Checked inline · 11. Reading a tensor of matrices · PDF code p. 64 · EPUB c11.xhtml · [F25.linOffDiagonal](F25.lean#L999)

```lean
theorem linOffDiagonal :
    let n := linAt ((0,1),(0,0))
    let o := linAct linDelta n linDelta
    o true false = 1 ∧ o false true = 0 ∧
      linMul linDelta n false true = 1
```


## Proposition 11.5 · Reversing a composite.

The transpose of the composite mn equals the composite of the transposes in reverse order.

Checked inline · 11. Reading a tensor of matrices · PDF code p. 64 · EPUB c11.xhtml · [F25.linBackwards](F25.lean#L1013)

```lean
theorem linBackwards (m n : LinMat) :
    linTrn (linMul m n) = linMul (linTrn n) (linTrn m)
```


## Lemma 12.1 · Two-sided identity.

Multiplication on either side of any matrix by the delta matrix leaves it unchanged.

Checked inline · 12. Which cup belongs to this cap? · PDF code p. 68 · EPUB c12.xhtml · [F25.linMatrixUnit](F25.lean#L1057)

```lean
theorem linMatrixUnit (m : LinMat) :
    linMul linDelta m = m ∧ linMul m linDelta = m
```


## Lemma 12.2 · Three contractions.

The matrix product defined in Chapter 11 is associative.

Checked inline · 12. Which cup belongs to this cap? · PDF code p. 68 · EPUB c12.xhtml · [F25.linMatrixAssoc](F25.lean#L1069)

```lean
theorem linMatrixAssoc (m n p : LinMat) :
    linMul (linMul m n) p = linMul m (linMul n p)
```


## Proposition 12.3 · The cup is forced.

For a fixed cap e, a cup c satisfying the first snake and a cup d satisfying the second snake coincide.

Checked inline · 12. Which cup belongs to this cap? · PDF code p. 69 · EPUB c12.xhtml · [F25.linCupUnique](F25.lean#L1082)

```lean
theorem linCupUnique (c d e : LinMat)
    (hc : linMul c e = linDelta)
    (hd : linMul e d = linDelta) : c = d
```


## Exercise 12.4 · A shear of the dual basis.

Suppose the cap matrix has diagonal entries one, upper right entry t and lower left entry zero. Choose the cup and verify both snakes for every integer t.

Checked inline · 12. Which cup belongs to this cap? · PDF code p. 70 · EPUB c12.xhtml · [F25.linShear](F25.lean#L1098)

```lean
theorem linShear (t : Int) :
    LinSnakes (linAt ((1,-t),(0,1))) (linAt ((1,t),(0,1)))
```


## Exercise 12.5 · A lost coordinate.

Suppose the cap has a zero second column. Prove that no cup can satisfy even the first snake.

Checked inline · 12. Which cup belongs to this cap? · PDF code p. 70 · EPUB c12.xhtml · [F25.linLost](F25.lean#L1110)

```lean
theorem linLost (e : LinMat) (h : ∀ i, e i true = 0) :
    ¬ ∃ c, linMul c e = linDelta
```

- Checked inside [F25.linLost / diag](F25.lean#L1113) · `:= congrFun (congrFun hc true) true`

## Proposition 13.1 · Transposing an equation.

For a pair of inverse moves, the equation Φ(f) = g holds exactly when f = Ψ(g).

Checked inline · 13. Moving an input across a Hom · PDF code p. 73 · EPUB c13.xhtml · [F25.linTransposeEq](F25.lean#L1147)

```lean
theorem linTransposeEq (m : LinMove A B) (f : A) (g : B) :
    m.go f = g ↔ f = m.back g
```


## Exercise 13.2 · Naturality backwards.

Suppose h and k carry the two sides of a Hom comparison to the sides of another, with kΦ = Φ′h. Prove hΨ = Ψ′k.

Checked inline · 13. Moving an input across a Hom · PDF code p. 73 · EPUB c13.xhtml · [F25.linSquare](F25.lean#L1162)

```lean
theorem linSquare (m : LinMove A B) (n : LinMove C D)
    (h : A → C) (k : B → D)
    (sq : ∀ f, k (m.go f) = n.go (h f)) (g : B) :
    h (m.back g) = n.back (k g)
```


## Lemma 13.3 · Transporting a cancellation test.

In the preceding square, if h is injective then k is injective.

Checked inline · 13. Moving an input across a Hom · PDF code p. 74 · EPUB c13.xhtml · [F25.linMono](F25.lean#L1176)

```lean
theorem linMono (m : LinMove A B) (n : LinMove C D)
    (h : A → C) (k : B → D)
    (sq : ∀ f, k (m.go f) = n.go (h f))
    (inj : ∀ x y, h x = h y → x = y)
    (p q : B) (eq : k p = k q) : p = q
```

- Checked inside [F25.linMono / e](F25.lean#L1181) · `: m.back p = m.back q`

## Exercise 13.4 · The inverse image of zero.

In the naturality square, assume the second move takes the distinguished zero in C to that in D. For a point p of B prove that k(p) is zero exactly when h(Ψ(p)) is zero.

Checked inline · 13. Moving an input across a Hom · PDF code p. 75 · EPUB c13.xhtml · [F25.linZeroFiber](F25.lean#L1198)

```lean
theorem linZeroFiber (m : LinMove A B) (n : LinMove C D)
    (h : A → C) (k : B → D)
    (sq : ∀ f, k (m.go f) = n.go (h f))
    (z : C) (w : D) (hz : n.go z = w) (p : B) :
    k p = w ↔ h (m.back p) = z
```

- Checked inside [F25.linZeroFiber / e](F25.lean#L1203) · `:= sq (m.back p)`

## Proposition 14.1 · Naturality of a composite move.

Two successive naturality squares give the outer square, with the composite move on each row.

Checked inline · 14. The order of two returning strands · PDF code p. 78 · EPUB c14.xhtml · [F25.linChainSquare](F25.lean#L1244)

```lean
theorem linChainSquare {P Q : Type}
    (m : LinMove A B) (n : LinMove B C)
    (r : LinMove D P) (s : LinMove P Q)
    (f : A → D) (g : B → P) (h : C → Q)
    (one : ∀ a, g (m.go a) = r.go (f a))
    (two : ∀ b, h (n.go b) = s.go (g b)) (a : A) :
    h ((linChain m n).go a) = (linChain r s).go (f a)
```


## Exercise 14.2 · Two choices of dual.

If m and n compare the same type of inputs with two possibly different types of outputs, construct an invertible comparison between the outputs carrying each m-image to the corresponding n-image. Show that its forward map is forced.

Checked inline · 14. The order of two returning strands · PDF code p. 79 · EPUB c14.xhtml · [F25.linCompare](F25.lean#L1261)

```lean
theorem linCompare (m : LinMove A B) (n : LinMove A C) :
    ∃ t : LinMove B C,
      (∀ a, t.go (m.go a) = n.go a) ∧
      ∀ u : B → C, (∀ a, u (m.go a) = n.go a) → u = t.go
```


## Lemma 14.3 · Reversing a seam.

Reflecting the concatenation of two labelled words gives the reflected second word followed by the reflected first word.

Checked inline · 14. The order of two returning strands · PDF code p. 82 · EPUB c14.xhtml · [F25.linMirrorJoin](F25.lean#L1299)

```lean
theorem linMirrorJoin (d : A → B) (xs ys : List A) :
    linMirror d (xs ++ ys) = linMirror d ys ++ linMirror d xs
```


## Exercise 14.4 · Two reflections.

Apply label changes d and e in successive reflections. What is their net effect on the order and on individual labels?

Checked inline · 14. The order of two returning strands · PDF code p. 82 · EPUB c14.xhtml · [F25.linMirrorTwice](F25.lean#L1310)

```lean
theorem linMirrorTwice (d : A → B) (e : B → C) (xs : List A) :
    linMirror e (linMirror d xs) = xs.map (e ∘ d)
```


## Proposition 15.1 · Cyclicity in the plane.

The trace of mn is the trace of nm.

Checked inline · 15. Closing a strand · PDF code p. 85 · EPUB c15.xhtml · [F25.linCyclic](F25.lean#L1343)

```lean
theorem linCyclic (m n : LinMat) :
    linTrace (linMul m n) = linTrace (linMul n m)
```


## Exercise 15.2 · Removing a change of coordinates.

If qp is the identity, show that p followed in the matrix expression by m and q gives a product pmq with the same trace as m. Use only the indicated one-sided identity.

Checked inline · 15. Closing a strand · PDF code p. 85 · EPUB c15.xhtml · [F25.linTraceBasis](F25.lean#L1355)

```lean
theorem linTraceBasis (m p q : LinMat)
    (h : linMul q p = linDelta) :
    linTrace (linMul (linMul p m) q) = linTrace m
```


## Theorem 15.3 · Two independent loops.

The diagonal sum of a Kronecker product of two plane matrices equals the product of their traces.

Checked inline · 15. Closing a strand · PDF code p. 86 · EPUB c15.xhtml · [F25.linLoopProduct](F25.lean#L1367)

```lean
theorem linLoopProduct (m n : LinMat) :
    let k := linKron m n
    k false false false false + k false true false true +
      k true false true false + k true true true true =
        linTrace m * linTrace n
```


## Exercise 15.4 · A nonzero object of dimension zero.

For the identity matrix on one even and one odd coordinate, compute the ordinary sum, the signed sum, and verify that the matrix is nonzero.

Checked inline · 15. Closing a strand · PDF code p. 88 · EPUB c15.xhtml · [F25.linSuper](F25.lean#L1387)

```lean
theorem linSuper :
    linTrace linDelta = 2 ∧
    linDelta false false - linDelta true true = 0 ∧
    linDelta ≠ (fun _ _ => 0)
```


## Exercise 15.5 · The role of naturality.

Can the same signed diagonal sum be cyclic for all endomorphisms of an ungraded plane? Test the two off-diagonal matrix units.

Checked inline · 15. Closing a strand · PDF code p. 88 · EPUB c15.xhtml · [F25.linSignedFailure](F25.lean#L1402)

```lean
theorem linSignedFailure :
    let u := linAt ((0,1),(0,0))
    let v := linAt ((0,0),(1,0))
    let t := fun m : LinMat => m false false - m true true
    t (linMul u v) = 1 ∧ t (linMul v u) = -1
```


## Lemma 16.1 · A product of symmetries.

Conjugating a map twice is conjugation by the products in the same order at the source and target.

Checked inline · 16. A group acts on a tensor · PDF code p. 92 · EPUB c16.xhtml · [F25.linConjComp](F25.lean#L1453)

```lean
theorem linConjComp (p r : LinPerm A) (q s : LinPerm B)
    (f : A → B) :
    linConj p q (linConj r s f) =
      linConj (linAfter p r) (linAfter q s) f
```


## Theorem 16.2 · Fixed maps.

The function f is fixed by conjugation with p and q exactly when it intertwines their forward actions.

Checked inline · 16. A group acts on a tensor · PDF code p. 92 · EPUB c16.xhtml · [F25.linFixed](F25.lean#L1466)

```lean
theorem linFixed (p : LinPerm A) (q : LinPerm B) (f : A → B) :
    linConj p q f = f ↔ ∀ x, q.act (f x) = f (p.act x)
```

- Checked inside [F25.linFixed / e](F25.lean#L1470) · `:= congrFun h (p.act x)`

## Exercise 16.3 · Composition stays fixed.

Suppose f and g are fixed under conjugation for consecutive pairs of symmetries, with the same symmetry on the middle object. Show that gf is fixed for the outer pair.

Checked inline · 16. A group acts on a tensor · PDF code p. 93 · EPUB c16.xhtml · [F25.linIntertwineComp](F25.lean#L1485)

```lean
theorem linIntertwineComp (p : LinPerm A) (q : LinPerm B)
    (r : LinPerm C) (f : A → B) (g : B → C)
    (hf : linConj p q f = f) (hg : linConj q r g = g) :
    linConj p r (g ∘ f) = g ∘ f
```


## Exercise 16.4 · Tensoring two intertwiners.

If f and g commute with their respective source and target symmetries, prove that their product map commutes with diagonal actions. Explain how the same test on pure tensors works for linear maps.

Checked inline · 16. A group acts on a tensor · PDF code p. 94 · EPUB c16.xhtml · [F25.linDiagonal](F25.lean#L1501)

```lean
theorem linDiagonal (p : LinPerm A) (q : LinPerm B)
    (r : LinPerm C) (s : LinPerm D) (f : A → B) (g : C → D)
    (hf : linConj p q f = f) (hg : linConj r s g = g)
    (x : A × C) :
    pairMap q.act s.act (pairMap f g x) =
      pairMap f g (pairMap p.act r.act x)
```


## Proposition 17.1 · The two-term average intertwines.

For two involutions and a compatible midpoint on the target, the average of any map intertwines the involutions.

Checked inline · 17. Averaging a projection · PDF code p. 97 · EPUB c17.xhtml · [F25.linAvgAction](F25.lean#L1549)

```lean
theorem linAvgAction (s : A → A) (t : B → B)
    (hs : ∀ x, s (s x) = x) (ht : ∀ y, t (t y) = y)
    (m : LinMid B t) (p : A → B) (x : A) :
    linAvg s t m p (s x) = t (linAvg s t m p x)
```


## Lemma 17.2 · Retaining the restriction.

Suppose i intertwines the target action with the source action and p retracts i. Then the average still retracts i provided the target action squares to the identity.

Checked inline · 17. Averaging a projection · PDF code p. 97 · EPUB c17.xhtml · [F25.linAvgRetract](F25.lean#L1563)

```lean
theorem linAvgRetract (s : A → A) (t : B → B)
    (ht : ∀ y, t (t y) = y)
    (m : LinMid B t) (p : A → B) (i : B → A)
    (sub : ∀ y, s (i y) = i (t y)) (ret : ∀ y, p (i y) = y)
    (y : B) : linAvg s t m p (i y) = y
```


## Exercise 17.3 · The Reynolds operator.

Show that averaging fixes an intertwining map. Conclude that averaging twice is equivalent to averaging once when both actions are involutions.

Checked inline · 17. Averaging a projection · PDF code p. 98 · EPUB c17.xhtml · [F25.linAvgStable](F25.lean#L1578)

```lean
theorem linAvgStable (s : A → A) (t : B → B)
    (hs : ∀ x, s (s x) = x) (ht : ∀ y, t (t y) = y)
    (m : LinMid B t) (p : A → B) :
    ((∀ x, p (s x) = t (p x)) → linAvg s t m p = p) ∧
    linAvg s t m (linAvg s t m p) = linAvg s t m p
```

- Checked inside [F25.linAvgStable / fixes](F25.lean#L1583) · `: ∀ q : A → B, (∀ x, q (s x) = t (q x)) → linAvg s t m q = q`

## Exercise 17.4 · Could we choose a midpoint without addition?

Let the target be a pair of points and t interchange them. Can it carry any compatible symmetric midpoint?

Checked inline · 17. Averaging a projection · PDF code p. 99 · EPUB c17.xhtml · [F25.linNoMid](F25.lean#L1598)

```lean
theorem linNoMid : ¬ Nonempty (LinMid Bool Bool.not)
```

- Checked inside [F25.linNoMid / e](F25.lean#L1600) · `:= m.compat false true`

## Lemma 18.1 · A representation and two intertwiners.

The shear is an involution. The inclusion of the first coordinate and projection onto the second intertwine it with the trivial action.

Checked inline · 18. A short exact sequence that refuses to split · PDF code p. 101 · EPUB c18.xhtml · [F25.linShearAction](F25.lean#L1638)

```lean
theorem linShearAction :
    (∀ x, linJordan (linJordan x) = x) ∧
    (∀ a, linJordan (linIncl a) = linIncl a) ∧
    ∀ x, linQuot (linJordan x) = linQuot x
```


## Proposition 18.2 · Exact underlying spaces.

The inclusion is injective, the quotient map is surjective, and the image of the former is the kernel of the latter.

Checked inline · 18. A short exact sequence that refuses to split · PDF code p. 102 · EPUB c18.xhtml · [F25.linExactPlane](F25.lean#L1655)

```lean
theorem linExactPlane :
    (∀ a b, linIncl a = linIncl b → a = b) ∧
    (∀ b, ∃ x, linQuot x = b) ∧
    ∀ x, (∃ a, linIncl a = x) ↔ linQuot x = false
```


## Lemma 18.3 · The entire fixed space.

A pair is fixed by the shear if and only if its quotient coordinate vanishes.

Checked inline · 18. A short exact sequence that refuses to split · PDF code p. 103 · EPUB c18.xhtml · [F25.linShearFixed](F25.lean#L1675)

```lean
theorem linShearFixed (x : LinPlane) :
    linJordan x = x ↔ linQuot x = false
```


## Theorem 18.4 · No section.

No equivariant function of the trivial quotient into the plane is a section of the quotient map.

Checked inline · 18. A short exact sequence that refuses to split · PDF code p. 103 · EPUB c18.xhtml · [F25.linNoSection](F25.lean#L1687)

```lean
theorem linNoSection :
    ¬ ∃ j : Bool → LinPlane,
      (∀ a, linJordan (j a) = j a) ∧
      ∀ a, linQuot (j a) = a
```

- Checked inside [F25.linNoSection / h](F25.lean#L1692) · `:= (linShearFixed _).mp (eq true)`

## Exercise 18.5 · A failed lifting property.

The identity of the quotient is a map from a trivial line into a quotient. Prove that every equivariant function from the trivial line into P has zero composite with projection. Explain the consequence for projectivity.

Checked inline · 18. A short exact sequence that refuses to split · PDF code p. 104 · EPUB c18.xhtml · [F25.linZeroLift](F25.lean#L1703)

```lean
theorem linZeroLift (j : Bool → LinPlane)
    (eq : ∀ a, linJordan (j a) = j a) :
    linQuot ∘ j = fun _ => false
```


## Exercise 18.6 · Labelling the two orbits.

Label e and f by the two Boolean values. Use an ordered pair consisting of the first label and the exclusive or of the labels as new coordinates. Prove that this relabelling is invertible and turns simultaneous exchange into exchange of the first coordinate alone.

Checked inline · 18. A short exact sequence that refuses to split · PDF code p. 105 · EPUB c18.xhtml · [F25.linOrbitChange](F25.lean#L1726)

```lean
theorem linOrbitChange (x : LinPlane) :
    linOrbit (linOrbit x) = x ∧
    linOrbit (!x.1,!x.2) = (!(linOrbit x).1,(linOrbit x).2)
```


## Proposition 19.1 · Testing by simples.

The two tests by I and X recover a pair. Testing by every object therefore separates multiplicity pairs.

Checked inline · 19. Counting copies without choosing them · PDF code p. 109 · EPUB c19.xhtml · [F25.fusSimpleTests](F25.lean#L1763)

```lean
theorem fusSimpleTests (p : Mult) :
    (fusHom I p, fusHom X p) = p ∧
    ∀ q, (∀ t, fusHom t p = fusHom t q) → p = q
```

- Checked inside [F25.fusSimpleTests / h₁](F25.lean#L1769) · `:= h I`
- Checked inside [F25.fusSimpleTests / h₂](F25.lean#L1770) · `:= h X`

## Exercise 19.2 · What one number forgets.

Find two different pairs of equal total length and equal endomorphism dimension which a test by I distinguishes. Require that both labels occur in each pair.

Checked inline · 19. Counting copies without choosing them · PDF code p. 110 · EPUB c19.xhtml · [F25.fusBlindSpot](F25.lean#L1781)

```lean
theorem fusBlindSpot :
    ∃ p q : Mult, 0 < p.1 ∧ 0 < p.2 ∧ 0 < q.1 ∧ 0 < q.2 ∧
      p.1 + p.2 = q.1 + q.2 ∧ fusHom p p = fusHom q q ∧
      fusHom I p ≠ fusHom I q
```


## Lemma 19.3 · Splitting the target.

The dimension of the space of maps into a sum is the sum of the two dimensions.

Checked inline · 19. Counting copies without choosing them · PDF code p. 110 · EPUB c19.xhtml · [F25.fusRows](F25.lean#L1794)

```lean
theorem fusRows (p q r : Mult) :
    fusHom p (add q r) = fusHom p q + fusHom p r
```


## Exercise 19.4 · Recognizing simplicity.

In this semisimple model recover the simple classes using only the dimension of the endomorphism space.

Checked inline · 19. Counting copies without choosing them · PDF code p. 111 · EPUB c19.xhtml · [F25.fusOneBlock](F25.lean#L1806)

```lean
theorem fusOneBlock (p : Mult) :
    fusHom p p = 1 ↔ p = I ∨ p = X
```

- Checked inside [F25.fusOneBlock / bound](F25.lean#L1808) · `(n : Nat) : n ≤ n * n`
- Checked inside [F25.fusOneBlock / ha](F25.lean#L1818) · `:= bound a`
- Checked inside [F25.fusOneBlock / hb](F25.lean#L1819) · `:= bound b`
- Checked inside [F25.fusOneBlock / aa](F25.lean#L1820) · `: a = 0 ∨ a = 1`
- Checked inside [F25.fusOneBlock / bb](F25.lean#L1821) · `: b = 0 ∨ b = 1`

## Theorem 20.1 · An integer coordinate.

Two records are equivalent precisely when their integer differences agree. In particular the relation is transitive.

Checked inline · 20. The positive cone and its completion · PDF code p. 114 · EPUB c20.xhtml · [F25.fusDifference](F25.lean#L1851)

```lean
theorem fusDifference (p q : Mult) :
    fusEq p q ↔ fusValue p = fusValue q
```


## Exercise 20.2 · Stabilization.

Show directly that equivalent pairs become identical after adding possibly different diagonal pairs to them. Establish the converse too.

Checked inline · 20. The positive cone and its completion · PDF code p. 114 · EPUB c20.xhtml · [F25.fusCommonLift](F25.lean#L1863)

```lean
theorem fusCommonLift (p q : Mult) :
    fusEq p q ↔ ∃ a b, add p (a,a) = add q (b,b)
```


## Proposition 20.3 · Multiplying records.

The integer value of the signed product is the product of the two values.

Checked inline · 20. The positive cone and its completion · PDF code p. 115 · EPUB c20.xhtml · [F25.fusSignedProduct](F25.lean#L1887)

```lean
theorem fusSignedProduct (p q : Mult) :
    fusValue (fusSigned p q) = fusValue p * fusValue q
```


## Exercise 20.4 · A virtual inverse.

In the Fibonacci ring find a virtual object whose product with X is the unit. Explain how this fits the image calculation in Chapter 4.

Checked inline · 20. The positive cone and its completion · PDF code p. 116 · EPUB c20.xhtml · [F25.fusOutside](F25.lean#L1900)

```lean
theorem fusOutside :
    fuse X X = add I (fuse I X) ∧ ¬ ∃ p, fuse p X = I
```


## Lemma 21.1 · Turn the vertex over.

Dualizing all three labels and reversing the two inputs preserves the coefficient read by this trace.

Checked inline · 21. Frobenius reciprocity · PDF code p. 119 · EPUB c21.xhtml · [F25.fusReflection](F25.lean#L1942)

```lean
theorem fusReflection {T : Type} (r : FusTrace T) (x y z : T) :
    fusN r x y z = fusN r (r.star y) (r.star x) (r.star z)
```


## Proposition 21.2 · Bend the left input.

The coefficient at x, y, z is the coefficient at the dual of x, z, y in that order.

Checked inline · 21. Frobenius reciprocity · PDF code p. 119 · EPUB c21.xhtml · [F25.fusBendLeft](F25.lean#L1954)

```lean
theorem fusBendLeft {T : Type} (r : FusTrace T) (x y z : T) :
    fusN r x y z = fusN r (r.star x) z y
```


## Exercise 21.3 · Bend the right input.

Find a direct trace derivation for the equality with the coefficient at z, the dual of y, x.

Checked inline · 21. Frobenius reciprocity · PDF code p. 120 · EPUB c21.xhtml · [F25.fusBendRight](F25.lean#L1967)

```lean
theorem fusBendRight {T : Type} (r : FusTrace T) (x y z : T) :
    fusN r x y z = fusN r z (r.star y) x
```


## Exercise 21.4 · An oriented triangle.

If the inputs are x and y and the output is the dual of z, rotate x, y, z cyclically and prove that the coefficient is unchanged. Explain why a transposition would require care.

Checked inline · 21. Frobenius reciprocity · PDF code p. 120 · EPUB c21.xhtml · [F25.fusCyclic](F25.lean#L1979)

```lean
theorem fusCyclic {T : Type} (r : FusTrace T) (x y z : T) :
    fusN r x y (r.star z) = fusN r y z (r.star x)
```


## Theorem 22.1 · Commuting actions.

Left multiplication by x commutes with right multiplication by y, including when xy and yx differ.

Checked inline · 22. Reading a fusion matrix · PDF code p. 122 · EPUB c22.xhtml · [F25.fusTwoHands](F25.lean#L2007)

```lean
theorem fusTwoHands {T : Type} (r : FusTrace T) (x y : T) :
    fusL r x ∘ fusR r y = fusR r y ∘ fusL r x
```


## Exercise 22.2 · The order of a composite.

Write both left and right action composition laws as function equalities. Which product appears on the right of each equation?

Checked inline · 22. Reading a fusion matrix · PDF code p. 123 · EPUB c22.xhtml · [F25.fusActionOrder](F25.lean#L2019)

```lean
theorem fusActionOrder {T : Type} (r : FusTrace T) (x y : T) :
    fusL r x ∘ fusL r y = fusL r (r.mul x y) ∧
    fusR r x ∘ fusR r y = fusR r (r.mul y x)
```


## Corollary 22.3 · The transpose test.

For a self-dual x the array with row z and column y given by the trace coefficient at x, y, z is symmetric.

Checked inline · 22. Reading a fusion matrix · PDF code p. 123 · EPUB c22.xhtml · [F25.fusSymmetry](F25.lean#L2035)

```lean
theorem fusSymmetry {T : Type} (r : FusTrace T) (x : T)
    (hx : r.star x = x) (y z : T) :
    fusN r x y z = fusN r x z y
```


## Exercise 22.4 · Recovering the label.

Suppose e is a right identity. Prove that knowing the left action on all inputs determines the element acting.

Checked inline · 22. Reading a fusion matrix · PDF code p. 124 · EPUB c22.xhtml · [F25.fusReadUnit](F25.lean#L2047)

```lean
theorem fusReadUnit {T : Type} (r : FusTrace T) (e : T)
    (he : ∀ a, r.mul a e = a) (x y : T)
    (h : fusL r x = fusL r y) : x = y
```

- Checked inside [F25.fusReadUnit / same](F25.lean#L2050) · `:= congrFun h e`

## Lemma 23.1 · No invisible constituent.

Every nonempty list of strictly positive natural dimensions has positive sum.

Checked inline · 23. A positive dimension for every simple · PDF code p. 128 · EPUB c23.xhtml · [F25.fusPositiveList](F25.lean#L2094)

```lean
theorem fusPositiveList (l : List Nat)
    (hp : ∀ n, n ∈ l → 0 < n) (h : l ≠ []) : 0 < l.sum
```

- Checked inside [F25.fusPositiveList / hx](F25.lean#L2099) · `:= hp x (by simp)`

## Proposition 23.2 · Detecting invertibility.

In an integral budget the size equals one precisely when there are no other constituents.

Checked inline · 23. A positive dimension for every simple · PDF code p. 128 · EPUB c23.xhtml · [F25.fusUnitBudget](F25.lean#L2110)

```lean
theorem fusUnitBudget (b : FusBudget) :
    b.size = 1 ↔ b.others = []
```

- Checked inside [F25.fusUnitBudget / eq](F25.lean#L2112) · `:= b.balance`
- Checked inside [F25.fusUnitBudget / strictly](F25.lean#L2118) · `:= fusPositiveList _ b.positive empty`
- Checked inside [F25.fusUnitBudget / low](F25.lean#L2123) · `: 1 ≤ b.size`
- Checked inside [F25.fusUnitBudget / high](F25.lean#L2127) · `:= Nat.mul_le_mul_right b.size low`

## Exercise 23.3 · The size of a decomposition.

Bound the number of extra summands, counting repeats, using the sum of their positive integral dimensions.

Checked inline · 23. A positive dimension for every simple · PDF code p. 129 · EPUB c23.xhtml · [F25.fusLengthBound](F25.lean#L2139)

```lean
theorem fusLengthBound (l : List Nat)
    (hp : ∀ n, n ∈ l → 0 < n) : l.length ≤ l.sum
```

- Checked inside [F25.fusLengthBound / hx](F25.lean#L2144) · `:= hp x (by simp)`
- Checked inside [F25.fusLengthBound / tail](F25.lean#L2145) · `:= ih (fun n h => hp n (List.mem_cons_of_mem x h))`

## Exercise 23.4 · A two-dimensional simple.

Its product with its dual already contains the unit and a simple of dimension two. Determine the remaining list of positive integer dimensions, assuming those specified summands have each been removed once.

Checked inline · 23. A positive dimension for every simple · PDF code p. 130 · EPUB c23.xhtml · [F25.fusTwoBudget](F25.lean#L2156)

```lean
theorem fusTwoBudget (l : List Nat)
    (hp : ∀ n, n ∈ l → 0 < n)
    (h : 2*2 = 1 + 2 + l.sum) : l = [1]
```

- Checked inside [F25.fusTwoBudget / limit](F25.lean#L2159) · `:= fusLengthBound l hp`
- Checked inside [F25.fusTwoBudget / hx](F25.lean#L2164) · `: x = 1`

## Lemma 24.1 · Left translation.

For each x the equation xy = z has a unique solution y. Its label is the inverse of x times z.

Checked inline · 24. When each column is a permutation · PDF code p. 133 · EPUB c24.xhtml · [F25.fusTranslation](F25.lean#L2202)

```lean
theorem fusTranslation {T : Type} (g : FusGroup T) (x y z : T) :
    g.prod x y = z ↔ y = g.prod (g.rev x) z
```


## Exercise 24.2 · Uniqueness of the inverse.

Show that a label on the right multiplying x to the unit is already forced to be its inverse. Deduce that inversion is involutive.

Checked inline · 24. When each column is a permutation · PDF code p. 134 · EPUB c24.xhtml · [F25.fusGroupDual](F25.lean#L2217)

```lean
theorem fusGroupDual {T : Type} (g : FusGroup T) (x : T) :
    (∀ y, g.prod x y = g.e → y = g.rev x) ∧
    g.rev (g.rev x) = x
```

- Checked inside [F25.fusGroupDual / one](F25.lean#L2220) · `(a b : T) (h : g.prod a b = g.e) : b = g.rev a`

## Theorem 24.3 · A necessary test for a braiding.

Suppose there is a map from the labels into the simple classes which distinguishes all labels and assigns equal classes to xy and yx for every pair. Then the label group is abelian.

Checked inline · 24. When each column is a permutation · PDF code p. 134 · EPUB c24.xhtml · [F25.fusPointedSwap](F25.lean#L2231)

```lean
theorem fusPointedSwap {T U : Type} (g : FusGroup T) (f : T → U)
    (hf : ∀ a b, f a = f b → a = b)
    (swap : ∀ a b, f (g.prod a b) = f (g.prod b a)) :
    ∀ a b, g.prod a b = g.prod b a
```


## Exercise 24.4 · Which vertex moved?

Let xy differ from yx. Find a third label z so that xyz is the unit while yxz is not.

Checked inline · 24. When each column is a permutation · PDF code p. 135 · EPUB c24.xhtml · [F25.fusOriented](F25.lean#L2245)

```lean
theorem fusOriented {T : Type} (g : FusGroup T) (x y : T)
    (hne : g.prod x y ≠ g.prod y x) :
    ∃ z, g.prod (g.prod x y) z = g.e ∧
      g.prod (g.prod y x) z ≠ g.e
```

- Checked inside [F25.fusOriented / k](F25.lean#L2251) · `:= congrArg (fun a => g.prod a (g.prod x y)) h`

## Example 25.1 · Orthogonality.

Each of the three diagonal numerators equals six and the three distinct off-diagonal pairs have numerator zero.

Checked inline · 25. The standard plane of the symmetric group · PDF code p. 138 · EPUB c25.xhtml · [F25.fusOrthogonal](F25.lean#L2292)

```lean
theorem fusOrthogonal :
    fusPair fusTriv fusTriv = 6 ∧ fusPair fusSign fusSign = 6 ∧
    fusPair fusPlane fusPlane = 6 ∧ fusPair fusTriv fusSign = 0 ∧
    fusPair fusTriv fusPlane = 0 ∧ fusPair fusSign fusPlane = 0
```


## Exercise 25.2 · The action of the sign.

Determine the products of the sign character with itself and with the plane character.

Checked inline · 25. The standard plane of the symmetric group · PDF code p. 139 · EPUB c25.xhtml · [F25.fusSignAction](F25.lean#L2306)

```lean
theorem fusSignAction :
    fusTimes fusSign fusSign = fusTriv ∧
    fusTimes fusSign fusPlane = fusPlane
```


## Proposition 25.3 · The square of the plane.

The three multiplicity numerators for the tensor square of V are all six.

Checked inline · 25. The standard plane of the symmetric group · PDF code p. 140 · EPUB c25.xhtml · [F25.fusPlaneChannels](F25.lean#L2318)

```lean
theorem fusPlaneChannels :
    let w := fusTimes fusPlane fusPlane
    fusPair fusTriv w = 6 ∧ fusPair fusSign w = 6 ∧
      fusPair fusPlane w = 6
```


## Exercise 25.4 · The exact information loss.

Multiply an arbitrary object by V. Which initial multiplicities can be reconstructed from the result?

Checked inline · 25. The standard plane of the symmetric group · PDF code p. 141 · EPUB c25.xhtml · [F25.fusPlaneFiber](F25.lean#L2340)

```lean
theorem fusPlaneFiber (p q : FusTriple) :
    fusPlaneStep p = fusPlaneStep q ↔
    p.2.2 = q.2.2 ∧ p.1 + p.2.1 = q.1 + q.2.1
```


## Example 25.5 · The regular representation.

The multiplicity vector with entries one, one, two is scaled by two under multiplication by the plane.

Checked inline · 25. The standard plane of the symmetric group · PDF code p. 141 · EPUB c25.xhtml · [F25.fusRegularPlane](F25.lean#L2353)

```lean
theorem fusRegularPlane :
    fusPlaneStep (1,1,2) = (2,2,4) ∧
    fusPlaneStep (1,0,0) = fusPlaneStep (0,1,0)
```


## Lemma 26.1 · The generator.

Left multiplication by X is the indicated transformation, and multiplication by I fixes every pair.

Checked inline · 26. An infinite list of rank two tables · PDF code p. 143 · EPUB c26.xhtml · [F25.fusBasisAction](F25.lean#L2383)

```lean
theorem fusBasisAction (m : Nat) (p : Mult) :
    fusRank m X p = fusStep m p ∧ fusRank m I p = p
```


## Theorem 26.2 · Associativity for every parameter.

Either grouping of three pairs gives the same pair for every natural number m.

Checked inline · 26. An infinite list of rank two tables · PDF code p. 144 · EPUB c26.xhtml · [F25.fusAnyParameter](F25.lean#L2394)

```lean
theorem fusAnyParameter (m : Nat) (p q r : Mult) :
    fusRank m (fusRank m p q) r = fusRank m p (fusRank m q r)
```


## Exercise 26.3 · Test the recurrence on any input.

Express two steps as the original input plus m times the result of one step.

Checked inline · 26. An infinite list of rank two tables · PDF code p. 144 · EPUB c26.xhtml · [F25.fusTwoSteps](F25.lean#L2406)

```lean
theorem fusTwoSteps (m : Nat) (p : Mult) :
    fusStep m (fusStep m p) =
      add p (m*(fusStep m p).1, m*(fusStep m p).2)
```


## Proposition 26.4 · An integer criterion.

A natural number n solves the dimension equation for a natural parameter m if and only if m is zero and n is one.

Checked inline · 26. An infinite list of rank two tables · PDF code p. 145 · EPUB c26.xhtml · [F25.fusIntegerTest](F25.lean#L2419)

```lean
theorem fusIntegerTest (m n : Nat) :
    n*n = 1 + m*n ↔ m = 0 ∧ n = 1
```

- Checked inside [F25.fusIntegerTest / hlow](F25.lean#L2424) · `:= Nat.mul_le_mul_right n low`
- Checked inside [F25.fusIntegerTest / high](F25.lean#L2426) · `:= Nat.mul_le_mul_right n (show m+1 ≤ n by omega)`

## Exercise 26.5 · The boundary of the image.

Characterize the possible outputs (u,v) for one step. Include the case m equal to zero.

Checked inline · 26. An infinite list of rank two tables · PDF code p. 146 · EPUB c26.xhtml · [F25.fusStepImage](F25.lean#L2440)

```lean
theorem fusStepImage (m u v : Nat) :
    (∃ p, fusStep m p = (u,v)) ↔ m*u ≤ v
```


## Lemma 27.1 · Passing to integers.

The same two-step recurrence holds for the integer sequence.

Checked inline · 27. Growth and the two roots · PDF code p. 148 · EPUB c27.xhtml · [F25.fusIntRec](F25.lean#L2479)

```lean
theorem fusIntRec (n : Nat) :
    fusB (n+2) = fusB n + fusB (n+1)
```


## Theorem 27.2 · A determinant changes sign.

At each step the new cross-product difference equals the negative of the preceding one.

Checked inline · 27. Growth and the two roots · PDF code p. 149 · EPUB c27.xhtml · [F25.fusAlternate](F25.lean#L2491)

```lean
theorem fusAlternate (n : Nat) :
    fusError (n+1) = -fusError n
```

- Checked inside [F25.fusAlternate / step](F25.lean#L2493) · `:= fusIntRec n`
- Checked inside [F25.fusAlternate / prod](F25.lean#L2494) · `:= congrArg (fun a => a * fusB (n+2)) step`

## Exercise 27.3 · No accidental equality.

Show that the difference is always one or negative one. What does this imply about two consecutive ratios with positive denominators?

Checked inline · 27. Growth and the two roots · PDF code p. 149 · EPUB c27.xhtml · [F25.fusCassini](F25.lean#L2510)

```lean
theorem fusCassini (n : Nat) :
    fusError n = 1 ∨ fusError n = -1
```


## Exercise 27.4 · The first eight powers.

Use the recurrence to compute the multiplicity pairs at exponents five through eight and the difference at exponent six.

Checked inline · 27. Growth and the two roots · PDF code p. 150 · EPUB c27.xhtml · [F25.fusPowerSample](F25.lean#L2525)

```lean
theorem fusPowerSample :
    power 5 = (3,5) ∧ power 6 = (5,8) ∧
    power 7 = (8,13) ∧ power 8 = (13,21) ∧
    fusError 6 = -1
```


## Lemma 28.1 · Three leaves.

The channel from three X inputs to the unit requires intermediate label X. For output X either intermediate label works.

Checked inline · 28. From multiplicity to a basis of paths · PDF code p. 153 · EPUB c28.xhtml · [F25.fusThreeLeaves](F25.lean#L2570)

```lean
theorem fusThreeLeaves (u : FusLabel) :
    (fusVertex u .x .i = true ↔ u = .x) ∧
    fusVertex u .x .x = true
```


## Exercise 28.2 · The unit sector.

Describe the pairs of internal labels for four X inputs with output I, both on the fully left-associated tree and on the balanced tree.

Checked inline · 28. From multiplicity to a basis of paths · PDF code p. 154 · EPUB c28.xhtml · [F25.fusUnitPaths](F25.lean#L2582)

```lean
theorem fusUnitPaths (u v : FusLabel) :
    (fusLeftPath .i u v = true ↔ v = .x) ∧
    (fusMiddlePath .i u v = true ↔ u = v)
```


## Proposition 28.3 · The three-dimensional sector.

For output X each of the two trees permits exactly the pairs other than (I,I).

Checked inline · 28. From multiplicity to a basis of paths · PDF code p. 154 · EPUB c28.xhtml · [F25.fusThreePaths](F25.lean#L2594)

```lean
theorem fusThreePaths (u v : FusLabel) :
    (fusLeftPath .x u v = true ↔ u = .x ∨ v = .x) ∧
    (fusMiddlePath .x u v = true ↔ u = .x ∨ v = .x)
```


## Exercise 28.4 · Reversing a tree.

Justify reading the same lists on trees reflected across a vertical axis. Identify the local symmetry of the table needed for this argument.

Checked inline · 28. From multiplicity to a basis of paths · PDF code p. 155 · EPUB c28.xhtml · [F25.fusMirrorVertex](F25.lean#L2606)

```lean
theorem fusMirrorVertex (u v z : FusLabel) :
    fusVertex u v z = fusVertex v u z
```


## Lemma 29.1 · Reducing powers.

Multiplying a coefficient twice by a and adding its first multiple recovers the original coefficient.

Checked inline · 29. A matrix for three Fibonacci labels · PDF code p. 158 · EPUB c29.xhtml · [F25.fusReduce](F25.lean#L2648)

```lean
theorem fusReduce (u : FusCoeff) :
    fusPlus (fusA (fusA u)) (fusA u) = u
```


## Exercise 29.2 · Two columns.

Compute the images of the two standard basis vectors. Explain the effect on an input path through the unit.

Checked inline · 29. A matrix for three Fibonacci labels · PDF code p. 159 · EPUB c29.xhtml · [F25.fusColumns](F25.lean#L2659)

```lean
theorem fusColumns :
    fusM (1,0) (0,0) = ((0,1),(0,1)) ∧
    fusM (0,0) (1,0) = ((1,0),(0,-1))
```


## Theorem 29.3 · The inverse move.

Applying the two-dimensional matrix twice returns the original pair of coefficients.

Checked inline · 29. A matrix for three Fibonacci labels · PDF code p. 159 · EPUB c29.xhtml · [F25.fusInvolution](F25.lean#L2671)

```lean
theorem fusInvolution (u v : FusCoeff) :
    fusM (fusM u v).1 (fusM u v).2 = (u,v)
```


## Exercise 29.4 · Changing the root.

The other root of the quadratic is negative one minus a. Give the corresponding substitution on pairs. Show that it is involutive and interchanges the two possible multiplication operators.

Checked inline · 29. A matrix for three Fibonacci labels · PDF code p. 160 · EPUB c29.xhtml · [F25.fusOtherRoot](F25.lean#L2687)

```lean
theorem fusOtherRoot (u : FusCoeff) :
    fusConj (fusConj u) = u ∧
    fusConj (fusA u) =
      fusMinus (0,0) (fusPlus (fusConj u) (fusA (fusConj u)))
```


## Exercise 30.1 · The second block.

Express B using only D and P. Identify the position untouched by the composite.

Checked inline · 30. The pentagon on four X inputs · PDF code p. 164 · EPUB c30.xhtml · [F25.fusConjugateBlock](F25.lean#L2734)

```lean
theorem fusConjugateBlock (s : FusState) :
    fusBlockB s = fusP (fusD (fusP s))
```


## Lemma 30.2 · The balanced route.

Starting at (x,y,z), the short route gives entries ay plus z, then ax plus a times the difference y minus z, then a times the difference of x and a times that same difference.

Checked inline · 30. The pentagon on four X inputs · PDF code p. 164 · EPUB c30.xhtml · [F25.fusBalanced](F25.lean#L2745)

```lean
theorem fusBalanced (x y z : FusCoeff) :
    fusD (fusP (fusD (x,y,z))) =
      (fusPlus (fusA y) z,
       fusPlus (fusA x) (fusA (fusMinus y z)),
       fusA (fusMinus x (fusA (fusMinus y z))))
```


## Theorem 30.3 · The three-channel pentagon.

The composite B D B agrees with D P D on every triple of coefficients.

Checked inline · 30. The pentagon on four X inputs · PDF code p. 165 · EPUB c30.xhtml · [F25.fusPentagon](F25.lean#L2759)

```lean
theorem fusPentagon (s : FusState) :
    fusBlockB (fusD (fusBlockB s)) =
      fusD (fusP (fusD s))
```


## Counterexample 30.4 · Identity matrices on every triple.

Replacing M by the identity in this path convention breaks the three-channel equation.

Checked inline · 30. The pentagon on four X inputs · PDF code p. 166 · EPUB c30.xhtml · [F25.fusWrongMove](F25.lean#L2774)

```lean
theorem fusWrongMove :
    ∃ s : FusState, fusP s ≠ s
```


## Proposition 31.1 · The two snake calculations.

Including the unit channel, applying M and scaling the projected channel by one plus a returns every input. Scaling the input before the move gives the same result.

Checked inline · 31. Rigidity and the realization question · PDF code p. 168 · EPUB c31.xhtml · [F25.fusBends](F25.lean#L2803)

```lean
theorem fusBends (u : FusCoeff) :
    fusCap (fusM u (0,0)).1 = u ∧
    (fusM (fusCap u) (0,0)).1 = u
```


## Exercise 31.2 · The closed loop.

Compute the value of a cup followed immediately by the normalized cap. Show why the unscaled projection would fail the preceding straightening test.

Checked inline · 31. Rigidity and the realization question · PDF code p. 169 · EPUB c31.xhtml · [F25.fusLoopValue](F25.lean#L2817)

```lean
theorem fusLoopValue :
    fusCap (1,0) = (1,1) ∧
    (fusM (1,0) (0,0)).1 ≠ (1,0)
```


## Lemma 31.3 · The discriminant gap.

For every natural m at least two, m squared plus four lies strictly between the squares of m and m plus one.

Checked inline · 31. Rigidity and the realization question · PDF code p. 171 · EPUB c31.xhtml · [F25.fusSquareGap](F25.lean#L2840)

```lean
theorem fusSquareGap (m : Nat) (h : 2 ≤ m) :
    m*m < m*m + 4 ∧ m*m + 4 < (m+1)*(m+1)
```


## Exercise 31.4 · The last inequality.

Complete the integer part of the obstruction by proving that no natural parameter at least two can have square strictly less than two. Identify which preceding assumptions are absent from this arithmetic statement.

Checked inline · 31. Rigidity and the realization question · PDF code p. 172 · EPUB c31.xhtml · [F25.fusFinalBound](F25.lean#L2852)

```lean
theorem fusFinalBound (m : Nat) (h : 2 ≤ m) :
    ¬ m*m < 2
```

- Checked inside [F25.fusFinalBound / lower](F25.lean#L2854) · `:= Nat.mul_le_mul h h`

## Lemma 32.1 · Matching the third summand.

Removing the prefix gh from a target degree t in one step gives the same remaining degree as removing g first and then h.

Checked inline · 32. A basis indexed by a group · PDF code p. 175 · EPUB c32.xhtml · [F25.brdMissing](F25.lean#L2892)

```lean
theorem brdMissing {G : Type} (m : BrdGroup G) (g h t : G) :
    m.op (m.inv (m.op g h)) t =
      m.op (m.inv h) (m.op (m.inv g) t)
```

- Checked inside [F25.brdMissing / p](F25.lean#L2896) · `: m.op (m.op g h) k = t`

## Proposition 32.2 · A dimension that survives forgetting.

The sum of the two coordinates after convolution equals the product of the two input sums.

Checked inline · 32. A basis indexed by a group · PDF code p. 176 · EPUB c32.xhtml · [F25.brdTotal](F25.lean#L2919)

```lean
theorem brdTotal (p q : Nat × Nat) :
    (brdConv p q).1 + (brdConv p q).2 =
      (p.1 + p.2) * (q.1 + q.2)
```


## Exercise 32.3 · Forgetful cancellation.

Can the multiplicity pair (1,1) distinguish the two simple lines by tensoring? Describe its entire fiber relation on pairs.

Checked inline · 32. A basis indexed by a group · PDF code p. 177 · EPUB c32.xhtml · [F25.brdRegular](F25.lean#L2932)

```lean
theorem brdRegular (p q : Nat × Nat) :
    brdConv (1,1) p = brdConv (1,1) q ↔
      p.1 + p.2 = q.1 + q.2
```


## Exercise 32.4 · An inverse before decategorification.

Show on multiplicities that tensoring twice by the odd line fixes every object. Give the corresponding isomorphism on spaces.

Checked inline · 32. A basis indexed by a group · PDF code p. 177 · EPUB c32.xhtml · [F25.brdShift](F25.lean#L2944)

```lean
theorem brdShift (p : Nat × Nat) :
    brdConv (0,1) (brdConv (0,1) p) = p
```


## Lemma 33.1 · Superposing solutions.

For integral exponents, the pointwise sum of two solutions of the pentagon is again a solution.

Checked inline · 33. Reading a scalar from the pentagon · PDF code p. 180 · EPUB c33.xhtml · [F25.brdSuperpose](F25.lean#L2987)

```lean
theorem brdSuperpose {G : Type} (m : BrdGroup G)
    (v w : BrdTriple G) (hv : BrdCocycle m v)
    (hw : BrdCocycle m w) :
    BrdCocycle m (fun a b c => v a b c + w a b c)
```

- Checked inside [F25.brdSuperpose / j](F25.lean#L2992) · `:= hv a b c d`
- Checked inside [F25.brdSuperpose / k](F25.lean#L2993) · `:= hw a b c d`

## Proposition 33.2 · One inverse value determines the other.

For a normalized integral solution the values at (g, inverse g, g) and (inverse g, g, inverse g) sum to zero.

Checked inline · 33. Reading a scalar from the pentagon · PDF code p. 181 · EPUB c33.xhtml · [F25.brdOpposite](F25.lean#L3004)

```lean
theorem brdOpposite {G : Type} (m : BrdGroup G)
    (w : BrdTriple G) (hw : BrdCocycle m w)
    (n : BrdNormal m w) (g : G) :
    w g (m.inv g) g + w (m.inv g) g (m.inv g) = 0
```

- Checked inside [F25.brdOpposite / h](F25.lean#L3008) · `:= hw g (m.inv g) g (m.inv g)`

## Exercise 33.3 · A constant rescaling.

A proposed exponent is the same integer s on every triple. Prove directly from the pentagon alone that s is zero.

Checked inline · 33. Reading a scalar from the pentagon · PDF code p. 182 · EPUB c33.xhtml · [F25.brdConstant](F25.lean#L3021)

```lean
theorem brdConstant {G : Type} (m : BrdGroup G)
    (s : Int) (h : BrdCocycle m (fun _ _ _ => s)) :
    s = 0
```

- Checked inside [F25.brdConstant / j](F25.lean#L3024) · `:= h m.e m.e m.e m.e`

## Exercise 33.4 · A shortcut for checking normalization.

Suppose the pentagon holds over integral exponents and every triple with e in the middle has value zero. Deduce both remaining normalization laws.

Checked inline · 33. Reading a scalar from the pentagon · PDF code p. 182 · EPUB c33.xhtml · [F25.brdNormalize](F25.lean#L3035)

```lean
theorem brdNormalize {G : Type} (m : BrdGroup G)
    (w : BrdTriple G) (hw : BrdCocycle m w)
    (mid : ∀ a b, w a m.e b = 0) : BrdNormal m w
```

- Checked inside [F25.brdNormalize / j](F25.lean#L3039) · `:= hw m.e m.e g h`
- Checked inside [F25.brdNormalize / k](F25.lean#L3040) · `:= hw g h m.e m.e`

## Theorem 34.1 · A boundary passes the pentagon.

For any assignment u of integral exponents to pairs, δu satisfies the additive 3-cocycle equation.

Checked inline · 34. Changing the chosen multiplication maps · PDF code p. 184 · EPUB c34.xhtml · [F25.brdBoundary](F25.lean#L3065)

```lean
theorem brdBoundary {G : Type} (m : BrdGroup G)
    (u : G → G → Int) : BrdCocycle m (brdDelta m u)
```


## Lemma 34.2 · Keeping the unit fixed.

If u vanishes on every pair containing e, then δu satisfies all three normalization conditions.

Checked inline · 34. Changing the chosen multiplication maps · PDF code p. 185 · EPUB c34.xhtml · [F25.brdUnitGauge](F25.lean#L3078)

```lean
theorem brdUnitGauge {G : Type} (m : BrdGroup G)
    (u : G → G → Int) (l : ∀ g, u m.e g = 0)
    (r : ∀ g, u g m.e = 0) :
    BrdNormal m (brdDelta m u)
```


## Exercise 34.3 · A change invisible on triples.

Compute the boundary of this pair assignment for any integral v, without requiring v(e) = 0.

Checked inline · 34. Changing the chosen multiplication maps · PDF code p. 187 · EPUB c34.xhtml · [F25.brdSecondDelta](F25.lean#L3104)

```lean
theorem brdSecondDelta {G : Type} (m : BrdGroup G)
    (v : G → Int) (g h k : G) :
    brdDelta m (brdLineChange m v) g h k = 0
```


## Exercise 34.4 · Composing tensorators.

Given integral tables a, b and c with differences a − b and b − c equal to the boundaries of u and v respectively, produce the gauge carrying a to c.

Checked inline · 34. Changing the chosen multiplication maps · PDF code p. 187 · EPUB c34.xhtml · [F25.brdCompose](F25.lean#L3117)

```lean
theorem brdCompose {G : Type} (m : BrdGroup G)
    (a b c : BrdTriple G) (u v : G → G → Int)
    (h : ∀ x y z, a x y z - b x y z = brdDelta m u x y z)
    (k : ∀ x y z, b x y z - c x y z = brdDelta m v x y z)
    (x y z : G) :
    a x y z - c x y z =
      brdDelta m (fun i j => u i j + v i j) x y z
```

- Checked inside [F25.brdCompose / p](F25.lean#L3124) · `:= h x y z`
- Checked inside [F25.brdCompose / q](F25.lean#L3125) · `:= k x y z`

## Proposition 35.1 · The sign test.

For a table of fourth roots as above, the pentagon is equivalent to twice the distinguished exponent being zero modulo four.

Checked inline · 35. Two associators on two lines · PDF code p. 190 · EPUB c35.xhtml · [F25.brdSignTest](F25.lean#L3156)

```lean
theorem brdSignTest : ∀ t : Fin 4,
    BrdPent t ↔ t + t = 0
```


## Corollary 35.2 · The complete list.

Exactly the exponents 0 and 2 pass the pentagon.

Checked inline · 35. Two associators on two lines · PDF code p. 190 · EPUB c35.xhtml · [F25.brdPentList](F25.lean#L3168)

```lean
theorem brdPentList (t : Fin 4) :
    BrdPent t ↔ t = 0 ∨ t = 2
```


## Exercise 35.3 · A unit constraint left free.

For a phase assignment j with j(1,0) = j(0,1), show that the gauge correction vanishes on three odd inputs.

Checked inline · 35. Two associators on two lines · PDF code p. 191 · EPUB c35.xhtml · [F25.brdGaugeOdd](F25.lean#L3190)

```lean
theorem brdGaugeOdd (j : Bool → Bool → Fin 4)
    (h : j true false = j false true) :
    brdChange j true true true = 0
```


## Exercise 35.4 · Detecting normalization indirectly.

Even without any unit requirement on j, show that its boundary cannot equal the twisted table with exponent 2 on all triples.

Checked inline · 35. Two associators on two lines · PDF code p. 192 · EPUB c35.xhtml · [F25.brdNoGauge](F25.lean#L3205)

```lean
theorem brdNoGauge :
    ¬ ∃ j : Bool → Bool → Fin 4,
      ∀ x y z, brdChange j x y z = brdW 2 x y z
```

- Checked inside [F25.brdNoGauge / u](F25.lean#L3209) · `:= h true false true`
- Checked inside [F25.brdNoGauge / v](F25.lean#L3212) · `:= brdGaugeOdd j (by omega)`

## Lemma 36.1 · Solving both triangles.

The two straightening equations hold exactly when twice t vanishes and u + v = t.

Checked inline · 36. Cups and the fiber functor obstruction · PDF code p. 194 · EPUB c36.xhtml · [F25.brdSnakeRule](F25.lean#L3236)

```lean
theorem brdSnakeRule (t u v : Fin 4) :
    BrdSnake t u v ↔ t + t = 0 ∧ u + v = t
```


## Proposition 36.2 · A corrected cup.

For every phase table satisfying the pentagon, fixing cap exponent zero allows exactly the cup exponent t.

Checked inline · 36. Cups and the fiber functor obstruction · PDF code p. 195 · EPUB c36.xhtml · [F25.brdCup](F25.lean#L3248)

```lean
theorem brdCup (t : Fin 4) (h : BrdPent t) (u : Fin 4) :
    BrdSnake t u 0 ↔ u = t
```

- Checked inside [F25.brdCup / e](F25.lean#L3251) · `:= (brdSignTest t).mp h`

## Exercise 36.3 · Rescaling a dual basis.

Add an arbitrary exponent a to the cup and subtract it from the cap. Show that the pair passes exactly the same tests as before.

Checked inline · 36. Cups and the fiber functor obstruction · PDF code p. 195 · EPUB c36.xhtml · [F25.brdRescale](F25.lean#L3261)

```lean
theorem brdRescale (t u v a : Fin 4) :
    BrdSnake t (u+a) (v-a) ↔ BrdSnake t u v
```


## Exercise 36.4 · The phase version of the obstruction.

Determine exactly when the coherence equation with fourth-root tensorators has any solution, even allowing unnormalized pair assignments.

Checked inline · 36. Cups and the fiber functor obstruction · PDF code p. 197 · EPUB c36.xhtml · [F25.brdForgetCriterion](F25.lean#L3287)

```lean
theorem brdForgetCriterion (t : Fin 4) :
    BrdForget t ↔ t = 0
```

- Checked inside [F25.brdForgetCriterion / u](F25.lean#L3291) · `:= h true false true`

## Proposition 37.1 · A double crossing splits.

In the additive hexagon equations the double crossing with y + z equals the sum of the double crossings with y and z.

Checked inline · 37. Two hexagons · PDF code p. 200 · EPUB c37.xhtml · [F25.brdSplitRight](F25.lean#L3331)

```lean
theorem brdSplitRight {G : Type} (m : BrdGroup G) (w : BrdTriple G)
    (r : G → G → Int) (h : BrdHex m w r) (x y z : G) :
    brdDouble r x (m.op y z) =
      brdDouble r x y + brdDouble r x z
```


## Corollary 37.2 · The other variable.

The double crossing with x + y in the first place also splits.

Checked inline · 37. Two hexagons · PDF code p. 200 · EPUB c37.xhtml · [F25.brdSplitLeft](F25.lean#L3346)

```lean
theorem brdSplitLeft {G : Type} (m : BrdGroup G)
    (w : BrdTriple G) (r : G → G → Int) (h : BrdHex m w r)
    (x y z : G) :
    brdDouble r (m.op x y) z =
      brdDouble r x z + brdDouble r y z
```

- Checked inside [F25.brdSplitLeft / k](F25.lean#L3351) · `:= brdSplitRight m w r h z x y`

## Exercise 37.3 · Reversing the crossings.

Show in additive coordinates that the negative transpose of the crossing table solves both hexagons with the same associator.

Checked inline · 37. Two hexagons · PDF code p. 201 · EPUB c37.xhtml · [F25.brdReverse](F25.lean#L3362)

```lean
theorem brdReverse {G : Type} (m : BrdGroup G) (w : BrdTriple G)
    (r : G → G → Int) (h : BrdHex m w r) :
    BrdHex m w (fun x y => -r y x)
```

- Checked inside [F25.brdReverse / j](F25.lean#L3367) · `:= h.left y z x`
- Checked inside [F25.brdReverse / j](F25.lean#L3370) · `:= h.right z x y`

## Exercise 37.4 · One test triple.

Determine the conditions on s and t supplied separately by the first and second hexagons.

Checked inline · 37. Two hexagons · PDF code p. 202 · EPUB c37.xhtml · [F25.brdHexTests](F25.lean#L3399)

```lean
theorem brdHexTests : ∀ t s : Fin 4,
    (BrdRight t s ↔ s+s = t) ∧ (BrdLeft t s ↔ s+s+t = 0)
```


## Proposition 38.1 · A symmetric solution.

With the ordinary associator, the super sign satisfies both hexagons and its double crossing is trivial on every pair.

Checked inline · 38. The super sign · PDF code p. 204 · EPUB c38.xhtml · [F25.brdSuperLaw](F25.lean#L3421)

```lean
theorem brdSuperLaw :
    BrdRight 0 2 ∧ BrdLeft 0 2 ∧
      ∀ x y, brdSuper x y + brdSuper y x = 0
```


## Exercise 38.2 · The degree-two relation.

Before passing to the quotient, record the integral coefficients of uv and vu as a pair. The signed exchange sends (a,b) to (−b,−a). Determine its fixed pairs and the image of such a pair in the quotient.

Checked inline · 38. The super sign · PDF code p. 206 · EPUB c38.xhtml · [F25.brdWord](F25.lean#L3444)

```lean
theorem brdWord (a b : Int) :
    (brdSwapWord (a,b) = (a,b) ↔ b = -a) ∧
    (brdSwapWord (a,b) = (a,b) → a-b = 2*a)
```


## Lemma 38.3 · Crossing an odd map.

Toggling the degree of the first factor negates the coefficient of the second operator. In particular the two mixed coefficients in D squared sum to zero.

Checked inline · 38. The super sign · PDF code p. 207 · EPUB c38.xhtml · [F25.brdMixed](F25.lean#L3465)

```lean
theorem brdMixed (x : Bool) :
    brdParitySign (!x) = -brdParitySign x ∧
    brdParitySign (!x) + brdParitySign x = 0
```


## Exercise 38.4 · Uniqueness of the correction.

A proposed rule gives integer coefficient f(x) to the second operator, with f(0) = 1. Suppose the two mixed coefficients cancel in every degree. Find f.

Checked inline · 38. The super sign · PDF code p. 207 · EPUB c38.xhtml · [F25.brdOnlySign](F25.lean#L3477)

```lean
theorem brdOnlySign (f : Bool → Int) (h : f false = 1)
    (cancel : ∀ x, f (!x) + f x = 0) :
    f = brdParitySign
```

- Checked inside [F25.brdOnlySign / j](F25.lean#L3480) · `:= cancel false`

## Theorem 39.1 · The four tables.

A pair (t,s) is a braided table precisely when t = s + s modulo four. For each of the four crossing exponents there is exactly one compatible associator exponent.

Checked inline · 39. The semion and its reverse · PDF code p. 209 · EPUB c39.xhtml · [F25.brdFour](F25.lean#L3506)

```lean
theorem brdFour (t s : Fin 4) :
    BrdTable t s ↔ t = s + s
```


## Proposition 39.2 · Detecting inequivalence.

For two of the above crossing tables the phase comparison equation admits a pair assignment exactly when the crossing exponents agree.

Checked inline · 39. The semion and its reverse · PDF code p. 211 · EPUB c39.xhtml · [F25.brdComparison](F25.lean#L3528)

```lean
theorem brdComparison (s u : Fin 4) :
    (∃ j, BrdCompare s u j) ↔ s = u
```

- Checked inside [F25.brdComparison / e](F25.lean#L3532) · `:= h true true`

## Exercise 39.3 · Which tables are symmetric?

Classify the braided tables for which every double crossing is trivial.

Checked inline · 39. The semion and its reverse · PDF code p. 212 · EPUB c39.xhtml · [F25.brdSymmetry](F25.lean#L3548)

```lean
theorem brdSymmetry (t s : Fin 4) (h : BrdTable t s) :
    (∀ x y, brdR s x y + brdR s y x = 0) ↔ t = 0
```


## Exercise 39.4 · A mirror calculation.

Replace the positive crossing by the inverse crossing with arguments reversed. Show that the new table still works with the original associator. When is the self-crossing unchanged?

Checked inline · 39. The semion and its reverse · PDF code p. 212 · EPUB c39.xhtml · [F25.brdMirror](F25.lean#L3564)

```lean
theorem brdMirror (t s : Fin 4) (h : BrdTable t s) :
    BrdTable t (0-s) ∧ (0-s = s ↔ t = 0)
```

- Checked inside [F25.brdMirror / e](F25.lean#L3566) · `:= (brdFour t s).mp h`

## Theorem 40.1 · A scalar braid relation.

Assume integral crossing and associator exponents satisfying the hexagons on a commutative group. The total exponent for LRL equals that for RLR, with the labels updated after each crossing.

Checked inline · 40. Exchanging three strands · PDF code p. 215 · EPUB c40.xhtml · [F25.brdBraid](F25.lean#L3595)

```lean
theorem brdBraid {G : Type} (m : BrdGroup G)
    (comm : ∀ a b, m.op a b = m.op b a)
    (w : BrdTriple G) (r : G → G → Int)
    (h : BrdHex m w r) (x y z : G) :
    r x y + brdLast w r y x z + r y z =
      brdLast w r x y z + r x z + brdLast w r z x y
```

- Checked inside [F25.brdBraid / j](F25.lean#L3601) · `:= h.right x y z`
- Checked inside [F25.brdBraid / k](F25.lean#L3602) · `:= h.right x z y`

## Lemma 40.2 · The special cancellation.

On the two-line tables the exponent for the last crossing reduces to the bare pair exponent for all degrees. This holds even before imposing a hexagon.

Checked inline · 40. Exchanging three strands · PDF code p. 216 · EPUB c40.xhtml · [F25.brdLastPair](F25.lean#L3614)

```lean
theorem brdLastPair (t s : Fin 4) (x y z : Bool) :
    brdW t x y z + brdR s y z - brdW t x z y =
      brdR s y z
```

- Checked inside [F25.brdLastPair / e](F25.lean#L3617) · `: brdW t x y z = brdW t x z y`

## Exercise 40.3 · A calculation with labels.

Check the braid relation on the whole state for any crossing parameter s. Describe the common answer.

Checked inline · 40. Exchanging three strands · PDF code p. 217 · EPUB c40.xhtml · [F25.brdMoves](F25.lean#L3641)

```lean
theorem brdMoves (s : Fin 4) (p : BrdState) :
    brdL s (brdRightMove s (brdL s p)) =
      brdRightMove s (brdL s (brdRightMove s p))
```


## Exercise 40.4 · When permutation data lose a phase.

For a semion crossing, apply the first generator twice and four times on a state with the first two degrees odd. Compare the results with the empty word.

Checked inline · 40. Exchanging three strands · PDF code p. 218 · EPUB c40.xhtml · [F25.brdPeriod](F25.lean#L3657)

```lean
theorem brdPeriod (z : Bool) (a : Fin 4) :
    let p : BrdState := (true,true,z,a)
    let q := brdL 1 (brdL 1 p)
    q ≠ p ∧ brdL 1 (brdL 1 q) = p
```


## Proposition 41.1 · A crossing on the plane.

The four-line crossing table is multiplicative separately in each argument. It therefore satisfies both untwisted hexagons.

Checked inline · 41. Transparent charges · PDF code p. 221 · EPUB c41.xhtml · [F25.brdPlaneHex](F25.lean#L3705)

```lean
theorem brdPlaneHex : ∀ x y z : BrdPlane,
    brdCross x (brdPlus y z) = (brdCross x y ^^ brdCross x z)
    ∧ brdCross (brdPlus x y) z =
      (brdCross x z ^^ brdCross y z)
```


## Theorem 41.2 · Two probes suffice.

A degree is transparent exactly when its monodromies against e and m are both trivial, and this happens only for the zero degree.

Checked inline · 41. Transparent charges · PDF code p. 222 · EPUB c41.xhtml · [F25.brdPlaneTest](F25.lean#L3718)

```lean
theorem brdPlaneTest : ∀ x : BrdPlane,
    ((∀ y, brdPol x y = false) ↔
      brdPol x brdE = false ∧ brdPol x brdM = false) ∧
    ((∀ y, brdPol x y = false) ↔ x = brdZero)
```


## Exercise 41.3 · Centralizing a smaller category.

The centralizer of a collection of objects consists of those with trivial monodromy against the collection. Find the degrees centralizing the subcategory supported on 0 and e. Repeat for the subcategory supported on 0 and f.

Checked inline · 41. Transparent charges · PDF code p. 223 · EPUB c41.xhtml · [F25.brdCentralizers](F25.lean#L3731)

```lean
theorem brdCentralizers : ∀ x : BrdPlane,
    (brdPol x brdE = false ↔ x = brdZero ∨ x = brdE) ∧
    (brdPol x brdF = false ↔ x = brdZero ∨ x = brdF)
```


## Exercise 41.4 · A missing distinction.

Can monodromy alone decide whether a simple line has positive self-crossing? Compare e with f in the four-line example using each as its own probe. Then compare the two-line symmetric theories using the entire monodromy table.

Checked inline · 41. Transparent charges · PDF code p. 223 · EPUB c41.xhtml · [F25.brdLost](F25.lean#L3743)

```lean
theorem brdLost :
    (brdPol brdE brdE = brdPol brdF brdF ∧
      brdCross brdE brdE ≠ brdCross brdF brdF) ∧
    ((∀ x y, brdR 0 x y + brdR 0 y x =
      brdR 2 x y + brdR 2 y x) ∧ brdR 0 true true ≠
      brdR 2 true true)
```


## Theorem 42.1 · Diagonal identity.

For integral exponents satisfying the pentagon and both hexagons on a commutative degree group, the diagonal exponent on a sum is the sum of the diagonal exponents plus the double-crossing exponent.

Checked inline · 42. Twists and quadratic forms · PDF code p. 225 · EPUB c42.xhtml · [F25.brdPolarize](F25.lean#L3765)

```lean
theorem brdPolarize {G : Type} (m : BrdGroup G)
    (comm : ∀ a b, m.op a b = m.op b a)
    (w : BrdTriple G) (r : G → G → Int)
    (p : BrdCocycle m w) (h : BrdHex m w r) (x y : G) :
    r (m.op x y) (m.op x y) =
      r x x + r y y + brdDouble r x y
```

- Checked inside [F25.brdPolarize / a](F25.lean#L3771) · `:= p x y x y`
- Checked inside [F25.brdPolarize / b](F25.lean#L3773) · `:= h.left x y (m.op x y)`
- Checked inside [F25.brdPolarize / c](F25.lean#L3774) · `:= h.right x x y`
- Checked inside [F25.brdPolarize / d](F25.lean#L3775) · `:= h.right y x y`

## Proposition 42.2 · The four-line polarization.

For the sign-valued quadratic form on P, the value on a sum is the product of the two values and the monodromy sign.

Checked inline · 42. Twists and quadratic forms · PDF code p. 226 · EPUB c42.xhtml · [F25.brdPlaneBalance](F25.lean#L3794)

```lean
theorem brdPlaneBalance : ∀ x y : BrdPlane,
    brdQuad (brdPlus x y) =
      ((brdQuad x ^^ brdQuad y) ^^ brdPol x y)
```


## Exercise 42.3 · Two twists on a semion.

Find all normalized twists with fourth-root values for a fixed two-line crossing s, and specialize to s = 1.

Checked inline · 42. Twists and quadratic forms · PDF code p. 228 · EPUB c42.xhtml · [F25.brdTwistList](F25.lean#L3819)

```lean
theorem brdTwistList : ∀ s a : Fin 4,
    BrdBalance s a ↔ a = s ∨ a = s + 2
```


## Exercise 42.4 · The ribbon dimension.

Evaluate a closed odd strand by creating an odd pair, applying the twist to one factor, crossing the two factors and capping. Use the cap exponent zero and the corrected cup of Chapter 36. Which twist gives positive dimension?

Checked inline · 42. Twists and quadratic forms · PDF code p. 228 · EPUB c42.xhtml · [F25.brdDimension](F25.lean#L3831)

```lean
theorem brdDimension (t s a : Fin 4)
    (h : BrdTable t s) (k : BrdBalance s a) :
    (t + a + s = 0 ↔ a = s) ∧ (t + a + s = 2 ↔ a = s+2)
```

- Checked inside [F25.brdDimension / p](F25.lean#L3834) · `:= (brdFour t s).mp h`
- Checked inside [F25.brdDimension / u](F25.lean#L3835) · `:= (brdTwistList s a).mp k`

## Lemma 43.1 · Row orthogonality.

On P the sum of the products of corresponding entries of rows x and z equals four if x = z, and zero otherwise.

Checked inline · 43. Fourier inversion from double crossings · PDF code p. 231 · EPUB c43.xhtml · [F25.brdRows](F25.lean#L3869)

```lean
theorem brdRows : ∀ x z : BrdPlane,
    brdSum (fun y => brdS x y * brdS z y) =
      if x = z then 4 else 0
```


## Theorem 43.2 · Inversion on four charges.

For every integer-valued h on P, applying its unnormalized transform twice gives four times h at each point.

Checked inline · 43. Fourier inversion from double crossings · PDF code p. 232 · EPUB c43.xhtml · [F25.brdInversion](F25.lean#L3881)

```lean
theorem brdInversion (h : BrdPlane → Int) (x : BrdPlane) :
    brdFourier (brdFourier h) x = 4 * h x
```


## Exercise 43.3 · An integer reconstruction.

Recover the four-line fusion coefficient from the three rows without any use of division in the calculation.

Checked inline · 43. Fourier inversion from double crossings · PDF code p. 233 · EPUB c43.xhtml · [F25.brdVerlinde](F25.lean#L3898)

```lean
theorem brdVerlinde : ∀ x y z : BrdPlane,
    brdSum (fun t => brdS x t * brdS y t * brdS z t) =
      if brdPlus x y = z then 4 else 0
```


## Exercise 43.4 · Translating an input.

Show that replacing h(y) by h(y+t) multiplies the transform at x by the corresponding sign S(x,t).

Checked inline · 43. Fourier inversion from double crossings · PDF code p. 233 · EPUB c43.xhtml · [F25.brdTranslate](F25.lean#L3910)

```lean
theorem brdTranslate (h : BrdPlane → Int) (x t : BrdPlane) :
    brdFourier (fun y => h (brdPlus y t)) x =
      brdS x t * brdFourier h x
```


## Proposition 44.1 · The four-line Gauss sum.

The sum of the four twist signs is two. Its Fourier transform as a function of the probe is twice the same sign table.

Checked inline · 44. Gauss sums and a modular relation · PDF code p. 236 · EPUB c44.xhtml · [F25.brdGaussPlane](F25.lean#L3944)

```lean
theorem brdGaussPlane :
    brdSum brdQSign = 2 ∧
    ∀ a, brdFourier brdQSign a = 2 * brdQSign a
```


## Lemma 44.2 · Scaling the column.

The square of S doubles both Gaussian entries of every column.

Checked inline · 44. Gauss sums and a modular relation · PDF code p. 237 · EPUB c44.xhtml · [F25.brdHadSquare](F25.lean#L3973)

```lean
theorem brdHadSquare (a b c d : Int) :
    brdHad (brdHad (a,b,c,d)) = (2*a,2*b,2*c,2*d)
```


## Theorem 44.3 · The semion modular relation.

Apply ST three times to any Gaussian integer column. The result is the same as applying S twice and multiplying both entries by 1 + i.

Checked inline · 44. Gauss sums and a modular relation · PDF code p. 238 · EPUB c44.xhtml · [F25.brdCube](F25.lean#L3985)

```lean
theorem brdCube (p : BrdColumn) :
    brdST (brdST (brdST p)) =
      brdTimesGauss (brdHad (brdHad p))
```


## Exercise 44.4 · A mirror in the calculation.

Show that complex conjugation before and after ST gives the matrix for the reverse semion. Explain how the scalar in the cubic relation changes.

Checked inline · 44. Gauss sums and a modular relation · PDF code p. 239 · EPUB c44.xhtml · [F25.brdConjugate](F25.lean#L3999)

```lean
theorem brdConjugate (a b c d : Int) :
    let bar : BrdColumn → BrdColumn :=
      fun (u,v,w,z) => (u,-v,w,-z)
    bar (brdST (bar (a,b,c,d))) = (a+d,b-c,a-d,b+c)
```


## Theorem 45.1 · A full support test.

For either choice of the odd square sign, this normalized multiplication satisfies associativity exactly when the associator sign on the odd triple is positive.

Checked inline · 45. Algebras inside a tensor category · PDF code p. 243 · EPUB c45.xhtml · [F25.algSupport](F25.lean#L4047)

```lean
theorem algSupport (w s : Bool) : modLaw w s ↔ w = false
```


## Exercise 45.2 · A basis change in signs.

Assign arbitrary signs to the odd basis vector and to its square coefficient. Keep the even basis vector fixed. Show that the new square coefficient equals the old one.

Checked inline · 45. Algebras inside a tensor category · PDF code p. 244 · EPUB c45.xhtml · [F25.algGaugeSign](F25.lean#L4059)

```lean
theorem algGaugeSign (a s : Bool) : xor a (xor a s) = s
```


## Proposition 45.3 · The sign on a square.

An integer unchanged by negation is zero.

Checked inline · 45. Algebras inside a tensor category · PDF code p. 245 · EPUB c45.xhtml · [F25.algOddSquare](F25.lean#L4072)

```lean
theorem algOddSquare (z : Int) (h : z = -z) : z = 0
```


## Exercise 45.4 · A surviving square in characteristic two.

Model addition in the prime field of order two by exclusive or. Show that the additive inverse of every element equals itself, and that this still holds for the nonzero element.

Checked inline · 45. Algebras inside a tensor category · PDF code p. 245 · EPUB c45.xhtml · [F25.algEvenField](F25.lean#L4082)

```lean
theorem algEvenField :
    (∀ x : Bool, xor x x = false) ∧
    (∀ y : Bool, xor true y = false → y = true)
```


## Lemma 46.1 · The action equation.

For every f the extension is equivariant with respect to right multiplication on the second input.

Checked inline · 46. Free modules and the unit test · PDF code p. 248 · EPUB c46.xhtml · [F25.algFreeLinear](F25.lean#L4123)

```lean
theorem algFreeLinear {R M V : Type} (d : ModAction R M)
    (f : V → M) : modLinear d (modExtend d f)
```


## Theorem 46.2 · Recovering the generator.

Restricting an extension to pairs whose last entry is the unit gives the original function. Extending the restriction of any equivariant map gives back that map.

Checked inline · 46. Free modules and the unit test · PDF code p. 249 · EPUB c46.xhtml · [F25.algFreeInverse](F25.lean#L4135)

```lean
theorem algFreeInverse {R M V : Type} (d : ModAction R M)
    (f : V → M) (g : V × R → M) (h : modLinear d g) :
    (fun v => modExtend d f (v,d.one)) = f ∧
    modExtend d (fun v => g (v,d.one)) = g
```


## Exercise 46.3 · Agreement on generators.

Suppose two equivariant maps out of the free object agree for all inputs with last component the unit. Prove equality and identify where the action law enters the calculation.

Checked inline · 46. Free modules and the unit test · PDF code p. 250 · EPUB c46.xhtml · [F25.algFreeUnique](F25.lean#L4155)

```lean
theorem algFreeUnique {R M V : Type} (d : ModAction R M)
    (g k : V × R → M) (h : modLinear d g) (j : modLinear d k)
    (e : ∀ v, g (v,d.one) = k (v,d.one)) : g = k
```


## Exercise 46.4 · Changing the parameter.

Show that the extension of the composite with u agrees pointwise with first changing the free parameter by u.

Checked inline · 46. Free modules and the unit test · PDF code p. 251 · EPUB c46.xhtml · [F25.algFreeNatural](F25.lean#L4175)

```lean
theorem algFreeNatural {R M V W : Type} (d : ModAction R M)
    (f : V → M) (u : W → V) (w : W) (a : R) :
    modExtend d (f ∘ u) (w,a) = modExtend d f (u w,a)
```


## Proposition 47.1 · A universal balanced map.

The action in the record is balanced, and every balanced function b is obtained by following the action with the function n sent to b at the unit and n.

Checked inline · 47. Sliding a factor across a tensor sign · PDF code p. 254 · EPUB c47.xhtml · [F25.algBalance](F25.lean#L4215)

```lean
theorem algBalance {R N T : Type} (d : ModLeft R N)
    (b : R → N → T) (h : modBalanced d b) :
    modBalanced d d.act ∧ ∀ a n, b a n = b d.one (d.act a n)
```

- Checked inside [F25.algBalance / e](F25.lean#L4220) · `:= h d.one a n`

## Exercise 47.2 · Uniqueness without surjectivity machinery.

If two functions on N agree after the action, prove they coincide.

Checked inline · 47. Sliding a factor across a tensor sign · PDF code p. 255 · EPUB c47.xhtml · [F25.algBalanceUnique](F25.lean#L4231)

```lean
theorem algBalanceUnique {R N T : Type} (d : ModLeft R N)
    (f g : N → T) (h : ∀ a n, f (d.act a n) = g (d.act a n)) :
    f = g
```


## Lemma 47.3 · A disappearing component.

Let a map b be balanced at one particular operator. If that operator acts as identity on the left input and as a fixed zero on every right input, and b vanishes there, then b vanishes everywhere.

Checked inline · 47. Sliding a factor across a tensor sign · PDF code p. 257 · EPUB c47.xhtml · [F25.algVanish](F25.lean#L4249)

```lean
theorem algVanish {M N T : Type} (p : M → M) (q : N → N)
    (b : M → N → T) (z : N) (o : T)
    (h : ∀ m n, b (p m) n = b m (q n))
    (l : ∀ m, p m = m) (r : ∀ n, q n = z)
    (v : ∀ m, b m z = o) (m : M) (n : N) : b m n = o
```


## Exercise 47.4 · Dimension lost in balancing.

The p and q parts of M have dimensions a and b, and those of N have dimensions c and d. Express the ordinary dimension as the surviving dimension plus the dimension lost.

Checked inline · 47. Sliding a factor across a tensor sign · PDF code p. 257 · EPUB c47.xhtml · [F25.algBalanceCount](F25.lean#L4263)

```lean
theorem algBalanceCount (a b c d : Nat) :
    (a+b)*(c+d) = (a*c+b*d) + (a*d+b*c)
```


## Lemma 48.1 · Bringing a label back.

Under the given product, inverse and action equations, moving by g and then its inverse fixes every label. The other order also fixes every label.

Checked inline · 48. When a category acts on another · PDF code p. 261 · EPUB c48.xhtml · [F25.algUndo](F25.lean#L4305)

```lean
theorem algUndo {G S : Type} (d : ModPerm G S) (g : G) (s : S) :
    d.move (d.inv g) (d.move g s) = s ∧
    d.move g (d.move (d.inv g) s) = s
```


## Exercise 48.2 · Avoiding a choice of inverse permutation.

Prove that two labels with equal images under the same action already agree.

Checked inline · 48. When a category acts on another · PDF code p. 261 · EPUB c48.xhtml · [F25.algMoveInjective](F25.lean#L4319)

```lean
theorem algMoveInjective {G S : Type} (d : ModPerm G S)
    (g : G) (s t : S) (h : d.move g s = d.move g t) : s = t
```


## Proposition 48.3 · The orbit relation.

The relation given by existence of a movement is reflexive, symmetric and transitive.

Checked inline · 48. When a category acts on another · PDF code p. 263 · EPUB c48.xhtml · [F25.algOrbits](F25.lean#L4343)

```lean
theorem algOrbits {G S : Type} (d : ModPerm G S) :
    Equivalence (modOrbit d)
```


## Exercise 48.4 · A test for a proposed splitting.

Suppose every label occurs in the orbit of a fixed label s. A coloring is unchanged by each movement. What color can any label have?

Checked inline · 48. When a category acts on another · PDF code p. 263 · EPUB c48.xhtml · [F25.algOrbitColor](F25.lean#L4360)

```lean
theorem algOrbitColor {G S T : Type} (d : ModPerm G S) (s : S)
    (h : ∀ t, modOrbit d s t) (f : S → T)
    (inv : ∀ g x, f (d.move g x) = f x) (t : S) : f t = f s
```


## Lemma 49.1 · Comparing representatives.

For two movements g and k, equality of the images of s is equivalent to the action of the inverse of k times g fixing s.

Checked inline · 49. A scalar at a stabilizer · PDF code p. 265 · EPUB c49.xhtml · [F25.algRepresentatives](F25.lean#L4378)

```lean
theorem algRepresentatives {G S : Type} (d : ModPerm G S)
    (g k : G) (s : S) :
    d.move g s = d.move k s ↔
    d.move (d.mul (d.inv k) g) s = s
```


## Proposition 49.2 · A forbidden stabilizer.

If a sign system alternates, the movement has no fixed point.

Checked inline · 49. A scalar at a stabilizer · PDF code p. 267 · EPUB c49.xhtml · [F25.algNoFixed](F25.lean#L4414)

```lean
theorem algNoFixed {S : Type} (t : S → S) (b : S → Bool)
    (h : modAlternates t b) (s : S) : t s ≠ s
```

- Checked inside [F25.algNoFixed / k](F25.lean#L4417) · `:= h s`

## Exercise 49.3 · The regular comparison.

On the two labels exchanged by negation take the comparison bit equal to the label itself. Check the alternating equation and determine all its solutions.

Checked inline · 49. A scalar at a stabilizer · PDF code p. 267 · EPUB c49.xhtml · [F25.algTwoChoices](F25.lean#L4428)

```lean
theorem algTwoChoices :
    modAlternates Bool.not id ∧
    ∀ b : Bool → Bool, modAlternates Bool.not b →
      b = id ∨ b = Bool.not
```

- Checked inside [F25.algTwoChoices / e](F25.lean#L4434) · `: b true = !(b false)`

## Exercise 49.4 · The rescaling.

Verify that the choice p(s) = s takes the identity comparison bit to its opposite at every label.

Checked inline · 49. A scalar at a stabilizer · PDF code p. 268 · EPUB c49.xhtml · [F25.algRephase](F25.lean#L4453)

```lean
theorem algRephase (s : Bool) : xor s (xor s (!s)) = !s
```


## Lemma 50.1 · Closing the support.

For the permutation data of Chapter 48 the set of movements fixing s contains the unit, is closed under multiplication and is closed under taking inverses.

Checked inline · 50. Internal endomorphisms · PDF code p. 271 · EPUB c50.xhtml · [F25.algEndSupport](F25.lean#L4478)

```lean
theorem algEndSupport {G S : Type} (d : ModPerm G S) (s : S) :
    d.move d.one s = s ∧
    (∀ g h, d.move g s = s → d.move h s = s →
      d.move (d.mul g h) s = s) ∧
    (∀ g, d.move g s = s → d.move (d.inv g) s = s)
```

- Checked inside [F25.algEndSupport / h](F25.lean#L4487) · `:= (algUndo d g s).1`

## Theorem 50.2 · Associativity detected by evaluation.

In the faithful action model the specified multiplication is associative.

Checked inline · 50. Internal endomorphisms · PDF code p. 272 · EPUB c50.xhtml · [F25.algEndAssoc](F25.lean#L4509)

```lean
theorem algEndAssoc {B M : Type} (d : ModEval B M) (a b c : B) :
    d.mul (d.mul a b) c = d.mul a (d.mul b c)
```


## Exercise 50.3 · The unit detected by evaluation.

Derive the left and right unit equations without assuming any multiplication law on B.

Checked inline · 50. Internal endomorphisms · PDF code p. 273 · EPUB c50.xhtml · [F25.algEndUnit](F25.lean#L4522)

```lean
theorem algEndUnit {B M : Type} (d : ModEval B M) (b : B) :
    d.mul d.one b = b ∧ d.mul b d.one = b
```


## Exercise 50.4 · A missing hypothesis.

Let two possible labels act on a single point. Find a multiplication for which the action respects products but associativity fails.

Checked inline · 50. Internal endomorphisms · PDF code p. 273 · EPUB c50.xhtml · [F25.algEndFailure](F25.lean#L4534)

```lean
theorem algEndFailure :
    let act := fun (_ : Bool) (_ : Unit) => ()
    let mul := fun (a _ : Bool) => !a
    (∀ a b m, act (mul a b) m = act a (act b m)) ∧
    mul (mul false false) false ≠ mul false (mul false false)
```


## Theorem 51.1 · The commutant of left multiplication.

A function commuting with all left translations is right multiplication by its value at the unit. Conversely right multiplication by any element commutes with all left translations.

Checked inline · 51. Why composition reverses the product · PDF code p. 277 · EPUB c51.xhtml · [F25.algRegular](F25.lean#L4574)

```lean
theorem algRegular {T : Type} (d : ModProduct T) (f : T → T) :
    (∀ x y, f (d.op x y) = d.op x (f y)) ↔
    f = modRight d (f d.e)
```

- Checked inside [F25.algRegular / k](F25.lean#L4580) · `:= h x d.e`

## Proposition 51.2 · Reversed order.

Right multiplication by v after right multiplication by w is right multiplication by the product wv.

Checked inline · 51. Why composition reverses the product · PDF code p. 277 · EPUB c51.xhtml · [F25.algReverse](F25.lean#L4595)

```lean
theorem algReverse {T : Type} (d : ModProduct T) (v w : T) :
    modRight d v ∘ modRight d w = modRight d (d.op w v)
```


## Exercise 51.3 · No two representatives.

Show that equality of two right translations forces their labels to agree.

Checked inline · 51. Why composition reverses the product · PDF code p. 278 · EPUB c51.xhtml · [F25.algFaithful](F25.lean#L4607)

```lean
theorem algFaithful {T : Type} (d : ModProduct T) (v w : T)
    (h : modRight d v = modRight d w) : v = w
```

- Checked inside [F25.algFaithful / k](F25.lean#L4609) · `:= congrFun h d.e`

## Exercise 51.4 · Exposing a reversal.

Give two functions on a two-element set whose products by composition disagree in the two orders. What will right translation by these functions do to the identity function?

Checked inline · 51. Why composition reverses the product · PDF code p. 278 · EPUB c51.xhtml · [F25.algOrderWitness](F25.lean#L4619)

```lean
theorem algOrderWitness :
    let n := Bool.not
    let k := fun _ : Bool => false
    n ∘ k ≠ k ∘ n
```

- Checked inside [F25.algOrderWitness / e](F25.lean#L4624) · `:= congrFun h false`

## Proposition 52.1 · Conversion by inversion.

Define the new operator at g to be the old operator at its inverse. Under the indicated two reversal laws the new operators respect left multiplication order.

Checked inline · 52. A module with just one simple · PDF code p. 281 · EPUB c52.xhtml · [F25.algLeftOrder](F25.lean#L4661)

```lean
theorem algLeftOrder {G W : Type} (d : ModRightAction G W)
    (g h : G) (w : W) :
    d.rho (d.inv (d.mul g h)) w =
      d.rho (d.inv g) (d.rho (d.inv h) w)
```


## Exercise 52.2 · The diagonal comparison.

Give a pair of labels the simultaneous right action on its two components. Assuming both actions obey the right action equation for the same product, prove the equation on pairs.

Checked inline · 52. A module with just one simple · PDF code p. 282 · EPUB c52.xhtml · [F25.algDiagonal](F25.lean#L4674)

```lean
theorem algDiagonal {G W U : Type} (m : G → G → G)
    (r : G → W → W) (s : G → U → U)
    (hr : ∀ g h w, r (m g h) w = r h (r g w))
    (hs : ∀ g h u, s (m g h) u = s h (s g u))
    (g h : G) (p : W × U) :
    let t := fun a (q : W × U) => (r a q.1, s a q.2)
    t (m g h) p = t h (t g p)
```


## Lemma 52.3 · One component suffices.

Suppose a map on pairs takes every pair formed from x and w to the pair formed from x and the second output of a fixed component at the singleton and w. Two maps satisfying this common requirement are equal.

Checked inline · 52. A module with just one simple · PDF code p. 283 · EPUB c52.xhtml · [F25.algAtPoint](F25.lean#L4694)

```lean
theorem algAtPoint {V W U : Type} (f g : V × W → V × U)
    (e : Unit × W → Unit × U)
    (hf : ∀ v w, f (v,w) = (v,(e ((),w)).2))
    (hg : ∀ v w, g (v,w) = (v,(e ((),w)).2)) : f = g
```


## Exercise 52.4 · Distinguishing the two duals.

Over the complex numbers use Chapter 25 and the symmetric group on three letters to compare the ranks of the two dual categories, and check their sums of squared ordinary dimensions.

Checked inline · 52. A module with just one simple · PDF code p. 283 · EPUB c52.xhtml · [F25.algRankWitness](F25.lean#L4708)

```lean
theorem algRankWitness :
    (6 : Nat) ≠ 3 ∧ 6 * 1^2 = 1^2 + 1^2 + 2^2
```


## Lemma 53.1 · Two consecutive tests.

Suppose a product of tests acts by composition. Moving the second test and then the first has the same effect on the label as moving the product.

Checked inline · 53. The Drinfeld center · PDF code p. 287 · EPUB c53.xhtml · [F25.ctrCombined](F25.lean#L4748)

```lean
theorem ctrCombined {T S : Type} (op : T → T → T) (r : T → S → S)
    (law : ∀ x y z, r (op x y) z = r x (r y z)) (x y : T) (z : S) :
    (ctrSlide r (x,(ctrSlide r (y,z)).1)).1 =
      (ctrSlide r (op x y,z)).1
```


## Exercise 53.2 · Which arrows are central?

For two such families show that a function on labels is equivariant precisely when changing the label before sliding is the same as changing it afterward.

Checked inline · 53. The Drinfeld center · PDF code p. 288 · EPUB c53.xhtml · [F25.ctrSquares](F25.lean#L4761)

```lean
theorem ctrSquares {T S U : Type} (r : T → S → S)
    (q : T → U → U) (f : S → U) :
    (∀ x z, f (r x z) = q x (f z)) ↔
    (∀ x z, pairMap f id (ctrSlide r (x,z)) =
      ctrSlide q (x,f z))
```


## Proposition 53.3 · Composition of central maps.

If two functions intertwine the corresponding tests in succession, their composite intertwines the first and the last.

Checked inline · 53. The Drinfeld center · PDF code p. 289 · EPUB c53.xhtml · [F25.ctrPasting](F25.lean#L4779)

```lean
theorem ctrPasting {T S U V : Type} (r : T → S → S)
    (q : T → U → U) (p : T → V → V) (f : S → U) (g : U → V)
    (a : ∀ x z, f (r x z) = q x (f z))
    (b : ∀ x z, g (q x z) = p x (g z)) (x : T) (z : S) :
    (g ∘ f) (r x z) = p x ((g ∘ f) z)
```


## Exercise 53.4 · A map that forgets too much.

Use a single test that flips the Boolean label. Does the constant false function commute with this test?

Checked inline · 53. The Drinfeld center · PDF code p. 289 · EPUB c53.xhtml · [F25.ctrBadMap](F25.lean#L4793)

```lean
theorem ctrBadMap :
    ¬ ∀ z : Bool, (fun _ : Bool => false) (!z) =
      !((fun _ : Bool => false) z)
```


## Theorem 54.1 · Forced output degree.

In any group, gh = ug holds exactly when u is the conjugate of h by g.

Checked inline · 54. Conjugation forced by a crossing · PDF code p. 292 · EPUB c54.xhtml · [F25.ctrForced](F25.lean#L4832)

```lean
theorem ctrForced {G : Type} (d : CtrGroup G) (g h u : G) :
    d.op g h = d.op u g ↔ u = ctrConj d g h
```


## Lemma 54.2 · Conjugation respects products.

The conjugate of hk by g is the product of the two conjugates by g.

Checked inline · 54. Conjugation forced by a crossing · PDF code p. 293 · EPUB c54.xhtml · [F25.ctrMult](F25.lean#L4849)

```lean
theorem ctrMult {G : Type} (d : CtrGroup G) (g h k : G) :
    ctrConj d g (d.op h k) =
      d.op (ctrConj d g h) (ctrConj d g k)
```


## Exercise 54.3 · Two crossing labels.

Prove that conjugating first by k and then by g gives conjugation by gk. Avoid using a formula for the inverse of a product.

Checked inline · 54. Conjugation forced by a crossing · PDF code p. 294 · EPUB c54.xhtml · [F25.ctrActionLaw](F25.lean#L4864)

```lean
theorem ctrActionLaw {G : Type} (d : CtrGroup G) (g k h : G) :
    ctrConj d g (ctrConj d k h) = ctrConj d (d.op g k) h
```


## Exercise 54.4 · The stabilizer of a degree.

Show that g fixes h under conjugation exactly when g commutes with h. Deduce what the action does to the grading of a central object when G is abelian.

Checked inline · 54. Conjugation forced by a crossing · PDF code p. 294 · EPUB c54.xhtml · [F25.ctrStabilizer](F25.lean#L4877)

```lean
theorem ctrStabilizer {G : Type} (d : CtrGroup G) (g h : G) :
    ctrConj d g h = h ↔ d.op g h = d.op h g
```


## Lemma 55.1 · Putting back the target representative.

The product of b with the transition from a to b under g is ga.

Checked inline · 55. One fiber per conjugacy class · PDF code p. 297 · EPUB c55.xhtml · [F25.ctrRestore](F25.lean#L4915)

```lean
theorem ctrRestore {G : Type} (d : CtrGroup G) (a b g : G) :
    d.op b (ctrChange d a b g) = d.op g a
```


## Theorem 55.2 · Composing the transitions.

The transition from b to c under g times the transition from a to b under h is the transition from a to c under gh.

Checked inline · 55. One fiber per conjugacy class · PDF code p. 298 · EPUB c55.xhtml · [F25.ctrCocycle](F25.lean#L4927)

```lean
theorem ctrCocycle {G : Type} (d : CtrGroup G) (a b c g h : G) :
    d.op (ctrChange d b c g) (ctrChange d a b h) =
      ctrChange d a c (d.op g h)
```


## Exercise 55.3 · Changing representatives.

Keep the source a fixed and replace the target b by bu. Determine the new transition without using the inverse-of-product formula.

Checked inline · 55. One fiber per conjugacy class · PDF code p. 298 · EPUB c55.xhtml · [F25.ctrNewTarget](F25.lean#L4941)

```lean
theorem ctrNewTarget {G : Type} (d : CtrGroup G) (a b u g : G) :
    d.op u (ctrChange d a (d.op b u) g) = ctrChange d a b g
```

- Checked inside [F25.ctrNewTarget / k](F25.lean#L4943) · `:= ctrRestore d a (d.op b u) g`
- Checked inside [F25.ctrNewTarget / p](F25.lean#L4945) · `:= congrArg (d.op (d.inv b)) k`

## Exercise 55.4 · The contribution of an orbit.

Let m be its size and h its stabilizer order. Assuming the orbit formula mh = n, reduce the contribution m squared times h to m times n.

Checked inline · 55. One fiber per conjugacy class · PDF code p. 299 · EPUB c55.xhtml · [F25.ctrOrbitSize](F25.lean#L4959)

```lean
theorem ctrOrbitSize (m h n : Nat) (e : m*h = n) :
    m^2*h = m*n
```


## Exercise 56.1 · Verify the inventory.

Group the contributions to the squared dimension by support. Check both the number of simple classes and the total squared dimension.

Checked inline · 56. Eight simple objects from six elements · PDF code p. 301 · EPUB c56.xhtml · [F25.ctrInventory](F25.lean#L4979)

```lean
theorem ctrInventory :
    (3+2+3 : Nat) = 8 ∧
    1^2 + 1^2 + 2^2 + 2*3^2 + 3*2^2 = (6:Nat)^2
```


## Proposition 56.2 · All pairs above one degree.

A pair lies above exponent k exactly when its first index is its second index plus k. In particular each choice of second index gives one pair in the fiber.

Checked inline · 56. Eight simple objects from six elements · PDF code p. 303 · EPUB c56.xhtml · [F25.ctrPairFiber](F25.lean#L5005)

```lean
theorem ctrPairFiber :
    ∀ i j k : Fin 3, ctrPairDegree i j = k ↔ i = j + k
```


## Exercise 56.3 · The centralizer action.

Conjugation by r adds two to each transposition index. Check that this preserves the degree of every pair and fixes none.

Checked inline · 56. Eight simple objects from six elements · PDF code p. 303 · EPUB c56.xhtml · [F25.ctrPairAction](F25.lean#L5016)

```lean
theorem ctrPairAction :
    ∀ i j : Fin 3, ctrPairDegree (i+2) (j+2) = ctrPairDegree i j ∧
      (i+2,j+2) ≠ (i,j)
```


## Exercise 56.4 · A dimension test with a blind spot.

Compare the dimension of the square and the mixed product with the sum of dimensions of their constituents. Can this count distinguish A from B?

Checked inline · 56. Eight simple objects from six elements · PDF code p. 304 · EPUB c56.xhtml · [F25.ctrBlindSpot](F25.lean#L5035)

```lean
theorem ctrBlindSpot (a b : Nat) (ha : a = 1) (hb : b = 1) :
    a+4*2 = 3*3 ∧ b+4*2 = 3*3
```


## Theorem 57.1 · Reading the two probes.

The ordered report with the character probe first and the degree probe second returns the original simple label.

Checked inline · 57. Detecting a central object by double crossings · PDF code p. 306 · EPUB c57.xhtml · [F25.ctrRead](F25.lean#L5066)

```lean
theorem ctrRead (x : CtrBit) : ctrReport x = x
```


## Exercise 57.2 · Degeneracy of one probe.

Exhibit two distinct labels that the pure degree probe cannot separate. Check that adding the character probe distinguishes them.

Checked inline · 57. Detecting a central object by double crossings · PDF code p. 307 · EPUB c57.xhtml · [F25.ctrOneProbe](F25.lean#L5077)

```lean
theorem ctrOneProbe :
    let u : CtrBit := (false,false)
    let t : CtrBit := (true,false)
    u ≠ t ∧ ctrAnswer u t = ctrAnswer t t ∧
      ctrAnswer u (false,true) ≠ ctrAnswer t (false,true)
```


## Proposition 57.3 · Inverting the readings.

Applying this four-coordinate transform twice multiplies each integer coordinate by four.

Checked inline · 57. Detecting a central object by double crossings · PDF code p. 308 · EPUB c57.xhtml · [F25.ctrInversion](F25.lean#L5104)

```lean
theorem ctrInversion (p q r s : Int) :
    let v := ctrScans p q r s
    ctrScans v.1 v.2.1 v.2.2.1 v.2.2.2 =
      (4*p,4*q,4*r,4*s)
```


## Exercise 57.4 · A spurious experiment.

A proposed object has readings 2, 2, 2, 0. Show that every reading separately is plausible for a sum of two lines, yet no integer multiplicities realize them together.

Checked inline · 57. Detecting a central object by double crossings · PDF code p. 308 · EPUB c57.xhtml · [F25.ctrImpossible](F25.lean#L5118)

```lean
theorem ctrImpossible :
    ¬ ∃ p q r s : Int, ctrScans p q r s = (2,2,2,0)
```


## Lemma 58.1 · Multiplication on the diagonal.

For any binary operation, copying a product is the same as multiplying the two pairs componentwise after copying.

Checked inline · 58. How an algebra acts twice · PDF code p. 312 · EPUB c58.xhtml · [F25.linCopyLaw](F25.lean#L5161)

```lean
theorem linCopyLaw (mul : A → A → A) (x y : A) :
    linCopy (mul x y) =
      (mul (linCopy x).1 (linCopy y).1,
       mul (linCopy x).2 (linCopy y).2)
```


## Proposition 58.2 · The two triple maps.

After reassociation, copying the left or right label of a diagonal pair gives the same triple. Both coordinate projections retract copying.

Checked inline · 58. How an algebra acts twice · PDF code p. 313 · EPUB c58.xhtml · [F25.linCopyTriple](F25.lean#L5174)

```lean
theorem linCopyTriple (x : A) :
    assoc (pairMap linCopy id (linCopy x)) =
      pairMap id linCopy (linCopy x) ∧
    (linCopy x).1 = x ∧ (linCopy x).2 = x
```


## Exercise 58.3 · Copying a sum.

Take two different basis vectors in a plane over the integers. Compare the linear extension of copying on their sum with the outer array of the sum with itself. Exhibit an entry distinguishing them.

Checked inline · 58. How an algebra acts twice · PDF code p. 313 · EPUB c58.xhtml · [F25.linCopySum](F25.lean#L5187)

```lean
theorem linCopySum :
    let d := linSum (linOuter linE linE) (linOuter linF linF)
    let v := linPlus linE linF
    d.1.2 = 0 ∧ (linOuter v v).1.2 = 1
```


## Exercise 58.4 · The absorbing action.

For an intertwiner out of a set with identity action into a set where the chosen label acts by a constant c, prove the intertwiner is constant c.

Checked inline · 58. How an algebra acts twice · PDF code p. 314 · EPUB c58.xhtml · [F25.linAbsorb](F25.lean#L5203)

```lean
theorem linAbsorb (f : A → B) (c : B)
    (h : ∀ x, f (id x) = (fun _ : B => c) (f x)) :
    f = fun _ => c
```


## Lemma 59.1 · A one-sided test on each candidate.

If f is a left inverse and g a right inverse of p under an associative unital operation, f equals g.

Checked inline · 59. The antipode as a convolution inverse · PDF code p. 316 · EPUB c59.xhtml · [F25.linConvUnique](F25.lean#L5241)

```lean
theorem linConvUnique (m : LinConv A) (f p g : A)
    (l : m.star f p = m.unit) (r : m.star p g = m.unit) :
    f = g
```


## Proposition 59.2 · Reversal of products.

Suppose x and y have two-sided inverses a and b. Then b ⋆ a is a two-sided inverse of x ⋆ y.

Checked inline · 59. The antipode as a convolution inverse · PDF code p. 317 · EPUB c59.xhtml · [F25.linConvReverse](F25.lean#L5257)

```lean
theorem linConvReverse (m : LinConv A) (x y a b : A)
    (ax : m.star a x = m.unit) (xa : m.star x a = m.unit)
    (by' : m.star b y = m.unit) (yb : m.star y b = m.unit) :
    m.star (m.star b a) (m.star x y) = m.unit ∧
    m.star (m.star x y) (m.star b a) = m.unit
```


## Exercise 59.3 · Comparing the two inverses.

In an abstract convolution monoid suppose t is only known to be a left inverse to the product x ⋆ y. Deduce its value when both factors have specified two-sided inverses.

Checked inline · 59. The antipode as a convolution inverse · PDF code p. 318 · EPUB c59.xhtml · [F25.linConvIdentify](F25.lean#L5278)

```lean
theorem linConvIdentify (m : LinConv A) (x y a b t : A)
    (ax : m.star a x = m.unit) (xa : m.star x a = m.unit)
    (by' : m.star b y = m.unit) (yb : m.star y b = m.unit)
    (ht : m.star t (m.star x y) = m.unit) :
    t = m.star b a
```


## Proposition 59.4 · The action on a functional.

If an operator family T reverses products, precomposition by T carries a product gh to the action of g after the action of h.

Checked inline · 59. The antipode as a convolution inverse · PDF code p. 319 · EPUB c59.xhtml · [F25.linAntiAction](F25.lean#L5296)

```lean
theorem linAntiAction (mul : A → A → A) (T : A → B → B)
    (rev : ∀ g h v, T (mul g h) v = T h (T g v))
    (g h : A) (f : B → C) :
    f ∘ T (mul g h) = (f ∘ T h) ∘ T g
```


## Lemma 60.1 · The weight matrix.

The commutator of E with F is the weight matrix. The commutators of that matrix with E and F are respectively twice E and minus twice F.

Checked inline · 60. Primitive elements and the Lie algebra rule · PDF code p. 323 · EPUB c60.xhtml · [F25.linSlTwo](F25.lean#L5345)

```lean
theorem linSlTwo :
    linBracket linRaising linLowering = linWeightMat ∧
    linBracket linWeightMat linRaising =
      (fun i j => 2 * linRaising i j) ∧
    linBracket linWeightMat linLowering =
      (fun i j => -2 * linLowering i j)
```


## Exercise 60.2 · What survives the trace?

Show that every commutator of two plane matrices has trace zero.

Checked inline · 60. Primitive elements and the Lie algebra rule · PDF code p. 324 · EPUB c60.xhtml · [F25.linCommutatorTrace](F25.lean#L5361)

```lean
theorem linCommutatorTrace (m n : LinMat) :
    linTrace (linBracket m n) = 0
```

- Checked inside [F25.linCommutatorTrace / h](F25.lean#L5363) · `:= linCyclic m n`

## Proposition 60.3 · The determinant line.

Acting on the antisymmetric tensor by any plane matrix m under the primitive rule multiplies it by the trace of m.

Checked inline · 60. Primitive elements and the Lie algebra rule · PDF code p. 324 · EPUB c60.xhtml · [F25.linWedgeTrace](F25.lean#L5384)

```lean
theorem linWedgeTrace (m : LinMat) :
    linLieAct m linWedge =
      (fun i j => linTrace m * linWedge i j)
```


## Exercise 60.4 · A trivial subrepresentation.

Deduce that every commutator acts by zero on the antisymmetric tensor. Why does this give a nonzero invariant for the Lie algebra of trace-zero plane matrices?

Checked inline · 60. Primitive elements and the Lie algebra rule · PDF code p. 325 · EPUB c60.xhtml · [F25.linWedgeKilled](F25.lean#L5399)

```lean
theorem linWedgeKilled (m n : LinMat) :
    linLieAct (linBracket m n) linWedge = (fun _ _ => 0) ∧
      linWedge false true = 1
```


## Lemma 61.1 · The arrow through a point.

For any action p and point x, the map from the regular action sending a to a acting on x is equivariant and sends the unit to x.

Checked inline · 61. Recovering an algebra from what was forgotten · PDF code p. 328 · EPUB c61.xhtml · [F25.linOrbitArrow](F25.lean#L5449)

```lean
theorem linOrbitArrow {M : Type} (m : LinConv M)
    (p : LinAction m A) (x : A) :
    let f := fun a => p.act a x
    (∀ b a, f (m.star b a) = p.act b (f a)) ∧ f m.unit = x
```


## Theorem 61.2 · Recovering all values.

For a natural family t, its operator at every action is the action of its regular value at the unit.

Checked inline · 61. Recovering an algebra from what was forgotten · PDF code p. 329 · EPUB c61.xhtml · [F25.linRecover](F25.lean#L5462)

```lean
theorem linRecover {M : Type} (m : LinConv M) (t : LinFamily m)
    (p : LinAction m A) (x : A) :
    t.op A p x = p.act (t.op M (linRegular m) m.unit) x
```

- Checked inside [F25.linRecover / h](F25.lean#L5465) · `:= t.natural (linRegular m) p (fun a => p.act a x) (linOrbitArrow m p x).1 m.unit`

## Exercise 61.3 · Which element?

Suppose two elements act alike on every point of every action. Prove that they are equal.

Checked inline · 61. Recovering an algebra from what was forgotten · PDF code p. 329 · EPUB c61.xhtml · [F25.linDistinguish](F25.lean#L5477)

```lean
theorem linDistinguish {M : Type} (m : LinConv M) (a b : M)
    (h : ∀ U (p : LinAction m U) x, p.act a x = p.act b x) :
    a = b
```

- Checked inside [F25.linDistinguish / eq](F25.lean#L5480) · `:= h M (linRegular m) m.unit`

## Exercise 61.4 · The product test.

Evaluate the composite of the operations of a and b, with b acting first, on the unit of the regular action. Which order of multiplication do you recover?

Checked inline · 61. Recovering an algebra from what was forgotten · PDF code p. 330 · EPUB c61.xhtml · [F25.linRegularProduct](F25.lean#L5501)

```lean
theorem linRegularProduct {M : Type} (m : LinConv M) (a b : M) :
    let r := linRegular m
    (linOperation m a).op M r
      ((linOperation m b).op M r m.unit) = m.star a b
```


## Proposition 62.1 · The defining relations.

The weight and lowering matrices satisfy all three relations of the algebra.

Checked inline · 62. Four dimensions and a nonsplit extension · PDF code p. 335 · EPUB c62.xhtml · [F25.linSweedlerRep](F25.lean#L5547)

```lean
theorem linSweedlerRep :
    linMul linWeightMat linWeightMat = linDelta ∧
    linMul linLowering linLowering = linHZero ∧
    linMul linWeightMat linLowering =
      (fun i j => -linMul linLowering linWeightMat i j)
```


## Exercise 62.2 · Detecting the square of the antipode.

Compute the action of gxg and distinguish it from the original action of x by a single entry.

Checked inline · 62. Four dimensions and a nonsplit extension · PDF code p. 335 · EPUB c62.xhtml · [F25.linTwistedAction](F25.lean#L5562)

```lean
theorem linTwistedAction :
    let t := linMul (linMul linWeightMat linLowering) linWeightMat
    t = (fun i j => -linLowering i j) ∧
    t true false ≠ linLowering true false
```


## Lemma 62.3 · The obstruction in coordinates.

With lower-left matrix unit acting on integer columns, no column of first coordinate one is killed by the action.

Checked inline · 62. Four dimensions and a nonsplit extension · PDF code p. 336 · EPUB c62.xhtml · [F25.linNoLiftSweedler](F25.lean#L5579)

```lean
theorem linNoLiftSweedler (a : Int) :
    linLowering true false * 1 + linLowering true true * a ≠ 0
```


## Exercise 62.4 · A coefficient of the failed square.

Use false for u and true for v. Compute the coefficient of v ⊗ v after the skew action on the two mixed basis inputs.

Checked inline · 62. Four dimensions and a nonsplit extension · PDF code p. 337 · EPUB c62.xhtml · [F25.linFlipFails](F25.lean#L5600)

```lean
theorem linFlipFails :
    linSkewTensor true true true false = -1 ∧
    linSkewTensor true true false true = 1
```


## Proposition 62.5 · A square-zero tensor operator.

The four by four matrix of the skew action has square zero.

Checked inline · 62. Four dimensions and a nonsplit extension · PDF code p. 338 · EPUB c62.xhtml · [F25.linSkewNil](F25.lean#L5612)

```lean
theorem linSkewNil (i j a b : Bool) :
    let t := fun r s =>
      linSkewTensor i j r s * linSkewTensor r s a b
    t false false + t false true + t true false + t true true =
      0
```


## Exercise 63.1 · The second projection.

Compute F on (x,y). Locate its image line, and compare the kernel with that of E.

Checked inline · 63. A seminar on adjacent projections · PDF code p. 341 · EPUB c63.xhtml · [F25.fusRightProjector](F25.lean#L5652)

```lean
theorem fusRightProjector (x y : FusCoeff) :
    fusF (x,y) =
      let t := fusA (fusPlus (fusA x) y)
      (t,t)
```


## Lemma 63.2 · Idempotence.

Applying either projection twice gives its original action.

Checked inline · 63. A seminar on adjacent projections · PDF code p. 341 · EPUB c63.xhtml · [F25.fusTwoIdempotents](F25.lean#L5669)

```lean
theorem fusTwoIdempotents (v : FusTwo) :
    fusE (fusE v) = fusE v ∧ fusF (fusF v) = fusF v
```

- Checked inside [F25.fusTwoIdempotents / twice](F25.lean#L5671) · `(w : FusTwo) : fusSwitch (fusSwitch w) = w`

## Proposition 63.3 · Compression to the image.

E F E equals a squared times E, and F E F equals a squared times F.

Checked inline · 63. A seminar on adjacent projections · PDF code p. 342 · EPUB c63.xhtml · [F25.fusAdjacentTwo](F25.lean#L5686)

```lean
theorem fusAdjacentTwo (v : FusTwo) :
    fusE (fusF (fusE v)) = fusScaleTwo (fusScaleTwo (fusE v)) ∧
    fusF (fusE (fusF v)) = fusScaleTwo (fusScaleTwo (fusF v))
```


## Exercise 63.4 · Order matters.

Find an input that distinguishes E F from F E. Explain the choice using the two kernels.

Checked inline · 63. A seminar on adjacent projections · PDF code p. 342 · EPUB c63.xhtml · [F25.fusOrderWitness](F25.lean#L5701)

```lean
theorem fusOrderWitness :
    ∃ v : FusTwo, fusE (fusF v) ≠ fusF (fusE v)
```


## Proposition 64.1 · Recovering the formulas.

Conjugating the first coordinate projection by B and by the short route gives the displayed second and third projections respectively.

Checked inline · 64. Four strands and two matrix blocks · PDF code p. 346 · EPUB c64.xhtml · [F25.fusRotateProjectors](F25.lean#L5745)

```lean
theorem fusRotateProjectors (v : FusState) :
    fusBlockB (fusPone (fusBlockB v)) = fusPtwo v ∧
    fusRoute (fusPone (fusRoute v)) = fusPthree v
```


## Exercise 64.2 · Disjoint pairs.

Show that the first and third projections annihilate one another in the three-dimensional block. Why does the same assertion fail on the whole object?

Checked inline · 64. Four strands and two matrix blocks · PDF code p. 346 · EPUB c64.xhtml · [F25.fusDisjoint](F25.lean#L5761)

```lean
theorem fusDisjoint (v : FusState) :
    fusPone (fusPthree v) = ((0,0),(0,0),(0,0)) ∧
    fusPthree (fusPone v) = ((0,0),(0,0),(0,0))
```


## Lemma 64.3 · The two new idempotents.

The second and third projections square to themselves on the three-dimensional block.

Checked inline · 64. Four strands and two matrix blocks · PDF code p. 347 · EPUB c64.xhtml · [F25.fusSquareLocal](F25.lean#L5773)

```lean
theorem fusSquareLocal (v : FusState) :
    fusPtwo (fusPtwo v) = fusPtwo v ∧
    fusPthree (fusPthree v) = fusPthree v
```


## Exercise 64.4 · Overlapping pairs.

Verify the two compression identities for positions two and three. Describe the significance of the common third coordinate.

Checked inline · 64. Four strands and two matrix blocks · PDF code p. 348 · EPUB c64.xhtml · [F25.fusAdjacentThree](F25.lean#L5788)

```lean
theorem fusAdjacentThree (v : FusState) :
    fusPtwo (fusPthree (fusPtwo v)) =
      fusScaleThree (fusScaleThree (fusPtwo v)) ∧
    fusPthree (fusPtwo (fusPthree v)) =
      fusScaleThree (fusScaleThree (fusPthree v))
```


## Exercise 65.1 · The smaller block disappears.

Compute the image of q3 on the block of output I.

Checked inline · 65. The missing four-strand projector · PDF code p. 352 · EPUB c65.xhtml · [F25.fusThirdVanishes](F25.lean#L5848)

```lean
theorem fusThirdVanishes (v : FusTwo) :
    fusThirdSmall v = ((0,0),(0,0))
```


## Proposition 65.2 · The last surviving line.

On the block of output X the image of q3 keeps the second coordinate alone.

Checked inline · 65. The missing four-strand projector · PDF code p. 353 · EPUB c65.xhtml · [F25.fusThirdLine](F25.lean#L5863)

```lean
theorem fusThirdLine (v : FusState) :
    fusThirdLarge v = ((0,0),v.2.1,(0,0))
```


## Exercise 65.3 · The last compression.

Compute q3 P3 q3 on the large block, using q3 here for its image.

Checked inline · 65. The missing four-strand projector · PDF code p. 354 · EPUB c65.xhtml · [F25.fusLastCompression](F25.lean#L5877)

```lean
theorem fusLastCompression (v : FusState) :
    fusThirdLarge (fusPthree (fusThirdLarge v)) =
      fusScaleThree (fusScaleThree (fusThirdLarge v))
```


## Lemma 65.4 · Cancellation at the fourth step.

Multiplying the compressed coefficient a squared times y twice by d restores y. Consequently the two terms of q4 agree on the remaining line.

Checked inline · 65. The missing four-strand projector · PDF code p. 354 · EPUB c65.xhtml · [F25.fusFourthZero](F25.lean#L5893)

```lean
theorem fusFourthZero (y : FusCoeff) :
    fusCap (fusCap (fusA (fusA y))) = y ∧
    fusMinus y (fusCap (fusCap (fusA (fusA y)))) = (0,0)
```


## Exercise 66.1 · Testing isotropy.

Determine the nonzero degrees x of P for which L(x) is isotropic. Include the zero input in the calculation to see which part uses the nonzero requirement.

Checked inline · 66. Which charges can become invisible? · PDF code p. 359 · EPUB c66.xhtml · [F25.brdIsoList](F25.lean#L5941)

```lean
theorem brdIsoList : ∀ x : BrdPlane,
    BrdIsoLine x ↔ x = brdZero ∨ x = brdE ∨ x = brdM
```


## Proposition 66.2 · Three orthogonal complements.

Every subgroup L(x) for x nonzero in P is its own orthogonal complement.

Checked inline · 66. Which charges can become invisible? · PDF code p. 359 · EPUB c66.xhtml · [F25.brdPerpLine](F25.lean#L5953)

```lean
theorem brdPerpLine : ∀ x : BrdPlane, x ≠ brdZero →
    ∀ y : BrdPlane,
      (∀ h, BrdLine x h → brdPol y h = false) ↔ BrdLine x y
```


## Exercise 66.3 · The cost of dropping the twist.

Exhibit two representatives in the zero coset of L(f) inside its orthogonal complement whose twists differ.

Checked inline · 66. Which charges can become invisible? · PDF code p. 360 · EPUB c66.xhtml · [F25.brdBadCoset](F25.lean#L5966)

```lean
theorem brdBadCoset :
    brdPol brdZero brdF = false ∧ brdPol brdF brdF = false ∧
    BrdLine brdF (brdPlus brdZero brdF) ∧
    brdQuad brdZero ≠ brdQuad brdF
```


## Lemma 66.4 · Surviving charges.

The subgroup generated by u is isotropic. A charge survives the monodromy test exactly when its two magnetic bits agree.

Checked inline · 66. Which charges can become invisible? · PDF code p. 361 · EPUB c66.xhtml · [F25.brdSurvive](F25.lean#L6008)

```lean
theorem brdSurvive :
    brdQPair (brdZero,brdZero) = false ∧ brdQPair brdU = false ∧
    ∀ x : BrdPair, BrdKeep x ↔ x.1.2 = x.2.2
```


## Lemma 67.1 · A split projection.

The projection preserves sums and every chosen representative survives and projects back to its input.

Checked inline · 67. From a metric quotient to local modules · PDF code p. 364 · EPUB c67.xhtml · [F25.brdSection](F25.lean#L6039)

```lean
theorem brdSection :
    (∀ x y, brdProject (brdSumPair x y) =
      brdPlus (brdProject x) (brdProject y)) ∧
    (∀ v, BrdKeep (brdLift v) ∧ brdProject (brdLift v) = v)
```


## Theorem 67.2 · Exact fibers.

Two surviving charges project to the same point if and only if they are equal or one is the other plus u.

Checked inline · 67. From a metric quotient to local modules · PDF code p. 364 · EPUB c67.xhtml · [F25.brdCosets](F25.lean#L6053)

```lean
theorem brdCosets : ∀ x y : BrdPair, BrdKeep x → BrdKeep y →
    (brdProject x = brdProject y ↔
      y = x ∨ y = brdSumPair x brdU)
```


## Proposition 67.3 · A stronger descent.

On the surviving charges even the chosen single crossing agrees with the crossing of the projected labels. In particular the quadratic signs agree.

Checked inline · 67. From a metric quotient to local modules · PDF code p. 365 · EPUB c67.xhtml · [F25.brdDescend](F25.lean#L6066)

```lean
theorem brdDescend : ∀ x y : BrdPair, BrdKeep x → BrdKeep y →
    brdCrossPair x y = brdCross (brdProject x) (brdProject y) ∧
    brdQPair x = brdQuad (brdProject x)
```


## Exercise 67.4 · Checking the representative calculation.

Verify on degrees that the tensor product of chosen generators, shifted independently by U, belongs to the degree of the chosen sum shifted by the total parity.

Checked inline · 67. From a metric quotient to local modules · PDF code p. 368 · EPUB c67.xhtml · [F25.brdBalanceDegree](F25.lean#L6096)

```lean
theorem brdBalanceDegree : ∀ v w : BrdPlane, ∀ i j : Bool,
    brdSumPair (brdShiftBy (brdLift v) i)
      (brdShiftBy (brdLift w) j) =
    brdShiftBy (brdLift (brdPlus v w)) (i ^^ j)
```


## Theorem 68.1 · The two preimages.

On the surviving subgroup, projection to the electric line is equivalent to having both magnetic bits zero. Projection to the magnetic line is equivalent to lying on the diagonal of the two planes.

Checked inline · 68. Two ways to finish the condensation · PDF code p. 371 · EPUB c68.xhtml · [F25.brdTwoLifts](F25.lean#L6128)

```lean
theorem brdTwoLifts : ∀ x : BrdPair,
    ((BrdKeep x ∧ BrdLine brdE (brdProject x)) ↔
      BrdElectric x) ∧
    ((BrdKeep x ∧ BrdLine brdM (brdProject x)) ↔
      BrdDiagonal x)
```


## Exercise 68.2 · Verifying the Lagrangian property directly.

Check that the diagonal has trivial quadratic form and that a charge pairs trivially with every diagonal charge exactly when it is diagonal.

Checked inline · 68. Two ways to finish the condensation · PDF code p. 372 · EPUB c68.xhtml · [F25.brdDiagonalTest](F25.lean#L6143)

```lean
theorem brdDiagonalTest :
    (∀ x : BrdPlane, brdQPair (x,x) = false) ∧
    ∀ p : BrdPair,
      ((∀ z : BrdPlane, brdBPair p (z,z) = false) ↔
        BrdDiagonal p)
```


## Example 68.3 · A nontrivial crossing on an isotropic graph.

The graph has positive twists but the crossing of the two stated generators is negative.

Checked inline · 68. Two ways to finish the condensation · PDF code p. 374 · EPUB c68.xhtml · [F25.brdGraphTest](F25.lean#L6168)

```lean
theorem brdGraphTest :
    (∀ x, brdQPair (brdGraph x) = false) ∧
    brdCrossPair (brdGraph brdE) (brdGraph brdM) = true
```


## Exercise 68.4 · Repairing multiplication.

Verify associativity of this signed product and show that applying the graph crossing before multiplication leaves the product unchanged.

Checked inline · 68. Two ways to finish the condensation · PDF code p. 375 · EPUB c68.xhtml · [F25.brdGraphProduct](F25.lean#L6181)

```lean
theorem brdGraphProduct : ∀ x y z : BrdPlane,
    (brdCross x y ^^ brdCross (brdPlus x y) z) =
      (brdCross y z ^^ brdCross x (brdPlus y z)) ∧
    brdCross x y =
      (brdCrossPair (brdGraph x) (brdGraph y) ^^ brdCross y x)
```


## Lemma 69.1 · The nilpotent part.

Adding the input to its translate gives the indicated operator, and applying that operator twice gives zero.

Checked inline · 69. Projective covers for a group of order two · PDF code p. 379 · EPUB c69.xhtml · [F25.fusShearDifference](F25.lean#L6223)

```lean
theorem fusShearDifference (x : LinPlane) :
    (xor (linJordan x).1 x.1, xor (linJordan x).2 x.2) =
      fusRad x ∧ fusRad (fusRad x) = (false,false)
```


## Exercise 69.2 · A compulsory vector.

Let H be a predicate on the plane stable under T. Suppose H holds on a vector mapping to one in the quotient. Prove that H contains the first basis vector.

Checked inline · 69. Projective covers for a group of order two · PDF code p. 380 · EPUB c69.xhtml · [F25.fusMustContain](F25.lean#L6241)

```lean
theorem fusMustContain (H : LinPlane → Prop)
    (stable : ∀ x, H x → H (fusRad x))
    (hit : ∃ x, H x ∧ linQuot x = true) :
    H (linIncl true)
```

- Checked inside [F25.fusMustContain / image](F25.lean#L6246) · `:= stable x hx`

## Proposition 69.3 · Two automorphisms over S.

For either coefficient c the indicated shear commutes with T, preserves the quotient and is its own inverse.

Checked inline · 69. Projective covers for a group of order two · PDF code p. 382 · EPUB c69.xhtml · [F25.fusOverSimple](F25.lean#L6267)

```lean
theorem fusOverSimple (c : Bool) (x : LinPlane) :
    fusRad (fusLiftBit c x) = fusLiftBit c (fusRad x) ∧
    linQuot (fusLiftBit c x) = linQuot x ∧
    fusLiftBit c (fusLiftBit c x) = x
```


## Exercise 69.4 · Failure of uniqueness.

Separate the two automorphisms by one input and show that they agree on the entire kernel of the quotient.

Checked inline · 69. Projective covers for a group of order two · PDF code p. 382 · EPUB c69.xhtml · [F25.fusTwoLifts](F25.lean#L6281)

```lean
theorem fusTwoLifts :
    fusLiftBit false ≠ fusLiftBit true ∧
    ∀ x, linQuot x = false →
      fusLiftBit false x = fusLiftBit true x
```

- Checked inside [F25.fusTwoLifts / e](F25.lean#L6287) · `:= congrFun h (false,true)`

## Proposition 70.1 · Recovering the summands.

Knowing both probe dimensions determines the pair of multiplicities.

Checked inline · 70. A Cartan matrix with one entry · PDF code p. 384 · EPUB c70.xhtml · [F25.fusBothProbes](F25.lean#L6319)

```lean
theorem fusBothProbes (m n : Mult)
    (h : fusSocle m = fusSocle n)
    (k : fusLength m = fusLength n) : m = n
```


## Exercise 70.2 · A Hom table.

Read the dimensions of all four Hom spaces between S and P. Locate the Cartan entry and explain why the other three are one.

Checked inline · 70. A Cartan matrix with one entry · PDF code p. 385 · EPUB c70.xhtml · [F25.fusHomTable](F25.lean#L6333)

```lean
theorem fusHomTable :
    fusMaps (1,0) (1,0) = 1 ∧ fusMaps (1,0) (0,1) = 1 ∧
    fusMaps (0,1) (1,0) = 1 ∧ fusMaps (0,1) (0,1) = 2
```


## Exercise 70.3 · Which readings are possible?

Given natural numbers u and v, find the necessary and sufficient inequalities for them to be the first and second readings of one object.

Checked inline · 70. A Cartan matrix with one entry · PDF code p. 385 · EPUB c70.xhtml · [F25.fusProbeRange](F25.lean#L6345)

```lean
theorem fusProbeRange (u v : Nat) :
    (∃ m, fusSocle m = u ∧ fusLength m = v) ↔
      u ≤ v ∧ v ≤ 2*u
```


## Lemma 70.4 · Exactness in every positive degree.

A vector is hit by T precisely when it is killed by T.

Checked inline · 70. A Cartan matrix with one entry · PDF code p. 386 · EPUB c70.xhtml · [F25.fusPeriodic](F25.lean#L6368)

```lean
theorem fusPeriodic (x : LinPlane) :
    (∃ y, fusRad y = x) ↔ fusRad x = (false,false)
```

- Checked inside [F25.fusPeriodic / hb](F25.lean#L6375) · `: b = false`

## Proposition 71.1 · Untwisting the swap.

For any involution s, the change of coordinates is its own inverse and intertwines the diagonal operation with the plain swap.

Checked inline · 71. Two rings for one tensor category · PDF code p. 389 · EPUB c71.xhtml · [F25.fusAbsorptionLaw](F25.lean#L6410)

```lean
theorem fusAbsorptionLaw {U : Type} (s : U → U)
    (hs : ∀ x, s (s x) = x) (p : U × U) :
    fusAbsorb s (fusAbsorb s p) = p ∧
    fusAbsorb s (fusDiagonal s p) = Prod.swap (fusAbsorb s p)
```


## Exercise 71.2 · All projective tests.

Multiply a sum of b projective planes by an arbitrary object. Show that two objects give identical answers for every b exactly when their lengths agree.

Checked inline · 71. Two rings for one tensor category · PDF code p. 391 · EPUB c71.xhtml · [F25.fusProjectiveTests](F25.lean#L6431)

```lean
theorem fusProjectiveTests (m n : Mult) :
    (∀ b, fusModuleProduct (0,b) m =
        fusModuleProduct (0,b) n) ↔ fusLength m = fusLength n
```

- Checked inside [F25.fusProjectiveTests / formula](F25.lean#L6434) · `(b : Nat) (p : Mult) : fusModuleProduct (0,b) p = (0,b * fusLength p)`
- Checked inside [F25.fusProjectiveTests / test](F25.lean#L6441) · `:= h 1`

## Proposition 71.3 · The dimension survives.

The length of the product equals the product of the lengths.

Checked inline · 71. Two rings for one tensor category · PDF code p. 391 · EPUB c71.xhtml · [F25.fusLengthProduct](F25.lean#L6454)

```lean
theorem fusLengthProduct (m n : Mult) :
    fusLength (fusModuleProduct m n) = fusLength m * fusLength n
```


## Theorem 71.4 · The image of the two readings.

The combined function on virtual classes is injective. Its image consists of exactly the pairs whose entries differ by an even integer.

Checked inline · 71. Two rings for one tensor category · PDF code p. 393 · EPUB c71.xhtml · [F25.fusSplitImage](F25.lean#L6479)

```lean
theorem fusSplitImage (x y : Int) :
    ((∃ m, fusReadings m = (x,y)) ↔ ∃ b, y - x = 2*b) ∧
    (∀ p q, fusReadings p = fusReadings q → p = q)
```


## Exercise 71.5 · A distinction that cannot descend.

Compare the two readings on a plane and two trivial lines. Which reading can be computed solely from the projective tests?

Checked inline · 71. Two rings for one tensor category · PDF code p. 394 · EPUB c71.xhtml · [F25.fusTestLimit](F25.lean#L6500)

```lean
theorem fusTestLimit :
    fusReadings (0,1) = (0,2) ∧ fusReadings (2,0) = (2,2) ∧
    ∀ b, fusModuleProduct (0,b) (0,1) =
      fusModuleProduct (0,b) (2,0)
```
