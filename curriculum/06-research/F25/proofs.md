# F25 · Tensor Categories

Working draft. The English statements below include the assumptions. The Lean signatures use the variables declared in the linked source. Each numbered result is followed by its proof or solution and its complete code. Local steps are checked within the enclosing declaration.

[PDF](F25.pdf) · [EPUB](F25.epub) · [Dependencies](axioms.txt)

## Theorem 1.1 · The pentagon.

From the fully left-nested product of A, B, C and D to the fully right-nested one, two outer reassociations equal the route that reassociates the first three entries, then the outside, then the last three.

Checked inline · 1. Reading the pentagon · PDF code p. 5 · EPUB c1.xhtml · [F25.pentagon](F25.lean#L37)

```lean
theorem pentagon :
    (fun p : ((A × B) × C) × D => assoc (assoc p)) =
    (fun p => pairMap id assoc (assoc (pairMap assoc id p)))
```


## Exercise 1.2 · The triangle.

Use the one-element type Unit as the unit object. The left unitor drops the first entry of a pair beginning with Unit. The right unitor drops the last entry of a pair ending in Unit. For a triple with Unit in the middle and parentheses on the left, compare applying the right unitor inside with reassociating and then applying the left unitor inside.

Checked inline · 1. Reading the pentagon · PDF code p. 5 · EPUB c1.xhtml · [F25.triangle](F25.lean#L49)

```lean
theorem triangle :
    (fun p : (A × Unit) × B => pairMap Prod.fst id p) =
    (fun p => pairMap id Prod.snd (assoc p))
```


## Theorem 2.1 · Rigidity in the product model.

A and B form a dual pair for this tensor exactly when each is a singleton, meaning that it has a chosen element equal to every element.

Checked inline · 2. A string that will not straighten · PDF code p. 7 · EPUB c2.xhtml · [F25.rigidity](F25.lean#L84)

```lean
theorem rigidity : DualPair A B ↔ Singleton A ∧ Singleton B
```


## Exercise 2.2 · Two ways to fail.

Show that neither the empty type nor the type of Booleans can have a right partner in a dual pair. Which half of the singleton condition causes each failure?

Checked inline · 2. A string that will not straighten · PDF code p. 7 · EPUB c2.xhtml · [F25.noPartners](F25.lean#L99)

```lean
theorem noPartners (B : Type) : ¬ DualPair Empty B ∧ ¬ DualPair Bool B
```


## Proposition 3.1 · Reading the table.

Multiplying by I on either side fixes every multiplicity pair, and the square of X is the sum of I and X.

Checked inline · 3. Multiplicities and a fusion rule · PDF code p. 8 · EPUB c3.xhtml · [F25.table](F25.lean#L129)

```lean
theorem table (p : Mult) :
    fuse I p = p ∧ fuse p I = p ∧ fuse X X = add I X
```


## Theorem 3.2 · Associativity of multiplicities.

For any three multiplicity pairs the two associations of fusion are equal.

Checked inline · 3. Multiplicities and a fusion rule · PDF code p. 9 · EPUB c3.xhtml · [F25.associative](F25.lean#L140)

```lean
theorem associative (p q r : Mult) :
    fuse (fuse p q) r = fuse p (fuse q r)
```


## Exercise 3.3 · A recurrence from tensor powers.

Define the zeroth tensor power to be I and multiply on the right by X for each new power. Show that the second multiplicities at indices n, n plus one and n plus two satisfy the Fibonacci recurrence. Determine the two initial values as well.

Checked inline · 3. Multiplicities and a fusion rule · PDF code p. 9 · EPUB c3.xhtml · [F25.recurrence](F25.lean#L159)

```lean
theorem recurrence :
    (power 0).2 = 0 ∧ (power 1).2 = 1 ∧
    ∀ n, (power (n+2)).2 = (power n).2 + (power (n+1)).2
```


## Lemma 4.1 · The coordinate change.

For every pair with entries a and b, R returns the pair with entries b and a plus b.

Checked inline · 4. Recovering a missing factor · PDF code p. 10 · EPUB c4.xhtml · [F25.change](F25.lean#L183)

```lean
theorem change (a b : Nat) : R (a,b) = (b,a+b)
```


## Theorem 4.2 · The image and its fibers.

A pair with entries u and v has a preimage under R exactly when u is at most v. Whenever a preimage exists it is unique, with entries v minus u and u.

Checked inline · 4. Recovering a missing factor · PDF code p. 11 · EPUB c4.xhtml · [F25.fibers](F25.lean#L192)

```lean
theorem fibers (u v : Nat) :
    ((∃ p, R p = (u,v)) ↔ u ≤ v) ∧
    (∀ p, R p = (u,v) → p = (v-u,u))
```


## Exercise 4.3 · Cancellation without an inverse.

Prove that equal outputs under R force equal inputs, yet there is no multiplicity pair p whose fusion with X on the right equals I.

Checked inline · 4. Recovering a missing factor · PDF code p. 11 · EPUB c4.xhtml · [F25.cancelOnly](F25.lean#L213)

```lean
theorem cancelOnly :
    (∀ p q, R p = R q → p = q) ∧ ¬ ∃ p, fuse p X = I
```

- Checked inside [F25.cancelOnly / uniq](F25.lean#L217) · `:= (fibers (R q).1 (R q).2).2`
- Checked inside [F25.cancelOnly / impossible](F25.lean#L220) · `:= (fibers 1 0).1.mp h`

## Lemma 5.1 · The dimension equation.

If d satisfies the three requirements, the square of d at X is one plus d at X.

Checked inline · 5. Testing a proposed dimension · PDF code p. 12 · EPUB c5.xhtml · [F25.dimensionEquation](F25.lean#L243)

```lean
theorem dimensionEquation (d : Mult → Nat) (h : Dimension d) :
    d X * d X = 1 + d X
```


## Theorem 5.2 · An integral obstruction.

No natural-valued function on the multiplicity pairs satisfies all three dimension requirements.

Checked inline · 5. Testing a proposed dimension · PDF code p. 13 · EPUB c5.xhtml · [F25.noDimension](F25.lean#L253)

```lean
theorem noDimension : ¬ ∃ d, Dimension d
```

- Checked inside [F25.noDimension / eq](F25.lean#L255) · `:= dimensionEquation d h`
- Checked inside [F25.noDimension / options](F25.lean#L258) · `: n = 0 ∨ n = 1`
- Checked inside [F25.noDimension / lower](F25.lean#L264) · `:= Nat.mul_le_mul_right n (show 2 ≤ n by omega)`

## Exercise 5.3 · The cost of forgetting the unit.

Suppose an assignment respects sums and products but has value zero at I. Determine the assignment everywhere. Then show that the identically zero assignment really does respect these two operations.

Checked inline · 5. Testing a proposed dimension · PDF code p. 13 · EPUB c5.xhtml · [F25.zeroCase](F25.lean#L273)

```lean
theorem zeroCase :
    (∀ d : Mult → Nat, d I = 0 →
      (∀ p q, d (add p q) = d p + d q) →
      (∀ p q, d (fuse p q) = d p * d q) → ∀ p, d p = 0) ∧
    (let z := fun _ : Mult => 0
     z I = 0 ∧ (∀ p q, z (add p q) = z p + z q) ∧
       (∀ p q, z (fuse p q) = z p * z q))
```

