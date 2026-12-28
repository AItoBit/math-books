# A12 · Geometric Representation Theory

Working draft. The English statements below include the assumptions. The Lean signatures use the variables declared in the linked source. Each numbered result is followed by its proof or solution and its complete code. Local steps are checked within the enclosing declaration.

[PDF](A12.pdf) · [EPUB](A12.epub) · [Dependencies](axioms.txt)

## Theorem 1.1 · Two readings suffice.

If K is invariant, every diagonal entry equals K at the pair a,a and every off-diagonal entry equals K at a,b.

Checked inline · 1. What survives relabeling? · PDF code p. 5 · EPUB c1.xhtml · [A12.positions](A12.lean#L42)

```lean
theorem positions (K : Kernel) (h : Invariant K) (i j : X) :
    K i j = if i = j then K a a else K a b
```

- Checked inside [A12.positions / bb](A12.lean#L44) · `: K b b = K a a`
- Checked inside [A12.positions / cc](A12.lean#L45) · `: K c c = K b b`
- Checked inside [A12.positions / ba](A12.lean#L46) · `: K b a = K a b`
- Checked inside [A12.positions / ac](A12.lean#L47) · `: K a c = K a b`
- Checked inside [A12.positions / ca](A12.lean#L48) · `: K c a = K b a`
- Checked inside [A12.positions / bc](A12.lean#L49) · `: K b c = K a c`
- Checked inside [A12.positions / cb](A12.lean#L50) · `: K c b = K c a`

## Exercise 1.2 · Are the readings independent?

Given arbitrary natural numbers d and e, construct an invariant kernel whose readings at a,a and a,b are respectively d and e.

Checked inline · 1. What survives relabeling? · PDF code p. 5 · EPUB c1.xhtml · [A12.realize](A12.lean#L59)

```lean
theorem realize (d e : Nat) :
    ∃ K, Invariant K ∧ K a a = d ∧ K a b = e
```


## Lemma 2.1 · A short line.

If v is nonzero, its line contains exactly O and v, and these points are distinct.

Checked inline · 2. The three flags · PDF code p. 7 · EPUB c2.xhtml · [A12.shortLine](A12.lean#L84)

```lean
theorem shortLine (v : Vec) (h : v ≠ O) :
    O ≠ v ∧ ∀ w, OnLine v w ↔ w = O ∨ w = v
```


## Theorem 2.2 · Coordinates for flags.

Every representative is nonzero. Each nonzero vector occurs as the representative of exactly one of the three labels.

Checked inline · 2. The three flags · PDF code p. 8 · EPUB c2.xhtml · [A12.coordinates](A12.lean#L112)

```lean
theorem coordinates :
    (∀ i, rep i ≠ O) ∧ ∀ v, v ≠ O →
      ∃ i, rep i = v ∧ ∀ j, rep j = v → j = i
```


## Exercise 2.3 · Find the two matrices.

Show that interchanging coordinates realizes s on representatives, and adding the second coordinate to the first while retaining the second realizes t. Check that both operations undo themselves on the entire plane.

Checked inline · 2. The three flags · PDF code p. 8 · EPUB c2.xhtml · [A12.actions](A12.lean#L138)

```lean
theorem actions :
    (∀ i, swap (rep i) = rep (s i) ∧ shear (rep i) = rep (t i)) ∧
    (∀ v, swap (swap v) = v ∧ shear (shear v) = v)
```


## Theorem 3.1 · Closure.

The convolution of any two invariant kernels is invariant.

Checked inline · 3. Counting intermediate flags · PDF code p. 10 · EPUB c3.xhtml · [A12.closed](A12.lean#L167)

```lean
theorem closed (K L : Kernel) (h : Invariant K) (k : Invariant L) :
    Invariant (conv K L)
```


## Exercise 3.2 · The rank-one Hecke relation.

Express the convolution of T with itself as a combination of I and T. Use the answer to count the two-step walks from a to c.

Checked inline · 3. Counting intermediate flags · PDF code p. 10 · EPUB c3.xhtml · [A12.quadratic](A12.lean#L189)

```lean
theorem quadratic :
    (∀ i j, conv T T i j = 2 * I i j + T i j) ∧ conv T T a c = 1 ∧
    (∀ j, T a j * T j c = 1 ↔ j = b)
```


## Lemma 4.1 · Recovering a column.

Place weight one at j and zero elsewhere. The output at i of the operator associated to K is the entry in row i and column j.

Checked inline · 4. From a table to an operator · PDF code p. 12 · EPUB c4.xhtml · [A12.readEntry](A12.lean#L223)

```lean
theorem readEntry (K : Kernel) (i j : X) : act K (spike j) i = K i j
```


## Theorem 4.2 · The commuting operators.

A kernel is invariant exactly when its operator is equivariant for both s and t.

Checked inline · 4. From a table to an operator · PDF code p. 12 · EPUB c4.xhtml · [A12.correspondence](A12.lean#L234)

```lean
theorem correspondence (K : Kernel) :
    Invariant K ↔ Commutes K s ∧ Commutes K t
```

- Checked inside [A12.correspondence / pull](A12.lean#L252) · `: (fun k => spike (s j) (s k)) = spike j`
- Checked inside [A12.correspondence / pull](A12.lean#L257) · `: (fun k => spike (t j) (t k)) = spike j`

## Exercise 4.3 · Hearing the table.

Two operators commute with both exchanges. When applied to the spike at a, their outputs agree at a and b. Prove that the two underlying kernels are equal everywhere.

Checked inline · 4. From a table to an operator · PDF code p. 13 · EPUB c4.xhtml · [A12.hearing](A12.lean#L268)

```lean
theorem hearing (K L : Kernel) (hs : Commutes K s) (ht : Commutes K t)
    (ls : Commutes L s) (lt : Commutes L t)
    (d : act K (spike a) a = act L (spike a) a)
    (e : act K (spike a) b = act L (spike a) b) : K = L
```

- Checked inside [A12.hearing / hk](A12.lean#L272) · `:= (correspondence K).mpr ⟨hs,ht⟩`
- Checked inside [A12.hearing / hl](A12.lean#L273) · `:= (correspondence L).mpr ⟨ls,lt⟩`
- Checked inside [A12.hearing / off](A12.lean#L275) · `: K a b = L a b`

## Theorem 5.1 · Two kinds of response.

The neighbor operator doubles a column exactly when it is constant. It negates a column exactly when its mass is zero.

Checked inline · 5. Separating the constant direction · PDF code p. 15 · EPUB c5.xhtml · [A12.responses](A12.lean#L303)

```lean
theorem responses (w : Weights) :
    ((∀ i, N w i = 2 * w i) ↔ ∃ k, ∀ i, w i = k) ∧
    ((∀ i, N w i = -w i) ↔ mass w = 0)
```

- Checked inside [A12.responses / balance](A12.lean#L306) · `(i : X) : N w i + w i = mass w`
- Checked inside [A12.responses / atA](A12.lean#L313) · `:= balance a`
- Checked inside [A12.responses / atI](A12.lean#L314) · `:= balance i`
- Checked inside [A12.responses / atA](A12.lean#L321) · `:= balance a`
- Checked inside [A12.responses / atI](A12.lean#L325) · `:= balance i`

## Theorem 5.2 · The divisibility criterion.

A splitting exists exactly when the mass is three times some integer.

Checked inline · 5. Separating the constant direction · PDF code p. 16 · EPUB c5.xhtml · [A12.criterion](A12.lean#L343)

```lean
theorem criterion (w : Weights) : Splits w ↔ ∃ k : Int, mass w = 3 * k
```


## Exercise 5.3 · A failed projection.

Give a column that does not split, then show that tripling any integer column always gives one that splits.

Checked inline · 5. Separating the constant direction · PDF code p. 16 · EPUB c5.xhtml · [A12.obstruction](A12.lean#L364)

```lean
theorem obstruction :
    (∃ w, ¬ Splits w) ∧ ∀ w : Weights, Splits (fun i => 3 * w i)
```

