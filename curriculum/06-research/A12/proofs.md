# A12 · Geometric Representation Theory

Working draft. The English statements below include the assumptions. The Lean signatures use the variables declared in the linked source. Each numbered result is followed by its proof or solution and its complete code. Local steps are checked within the enclosing declaration.

[PDF](A12.pdf) · [EPUB](A12.epub) · [Dependencies](axioms.txt)

## Theorem 1.1 · Two readings suffice.

If K is invariant, every diagonal entry equals K at the pair a,a and every off-diagonal entry equals K at a,b.

Checked inline · 1. What survives relabeling? · PDF code p. 13 · EPUB c1.xhtml · [A12.positions](A12.lean#L71)

```lean
theorem positions (K : Kernel) (h : Invariant K) (i j : X) :
    K i j = if i = j then K a a else K a b
```

- Checked inside [A12.positions / bb](A12.lean#L73) · `: K b b = K a a`
- Checked inside [A12.positions / cc](A12.lean#L74) · `: K c c = K b b`
- Checked inside [A12.positions / ba](A12.lean#L75) · `: K b a = K a b`
- Checked inside [A12.positions / ac](A12.lean#L76) · `: K a c = K a b`
- Checked inside [A12.positions / ca](A12.lean#L77) · `: K c a = K b a`
- Checked inside [A12.positions / bc](A12.lean#L78) · `: K b c = K a c`
- Checked inside [A12.positions / cb](A12.lean#L79) · `: K c b = K c a`

## Exercise 1.2 · Are the readings independent?

Given arbitrary natural numbers d and e, construct an invariant kernel whose readings at a,a and a,b are respectively d and e.

Checked inline · 1. What survives relabeling? · PDF code p. 14 · EPUB c1.xhtml · [A12.realize](A12.lean#L89)

```lean
theorem realize (d e : Nat) :
    ∃ K, Invariant K ∧ K a a = d ∧ K a b = e
```


## Lemma 2.1 · A short line.

If v is nonzero, its line contains exactly O and v, and these points are distinct.

Checked inline · 2. The three flags · PDF code p. 16 · EPUB c2.xhtml · [A12.shortLine](A12.lean#L114)

```lean
theorem shortLine (v : Vec) (h : v ≠ O) :
    O ≠ v ∧ ∀ w, OnLine v w ↔ w = O ∨ w = v
```


## Theorem 2.2 · Coordinates for flags.

Every representative is nonzero. Each nonzero vector occurs as the representative of exactly one of the three labels.

Checked inline · 2. The three flags · PDF code p. 17 · EPUB c2.xhtml · [A12.coordinates](A12.lean#L143)

```lean
theorem coordinates :
    (∀ i, rep i ≠ O) ∧ ∀ v, v ≠ O →
      ∃ i, rep i = v ∧ ∀ j, rep j = v → j = i
```


## Exercise 2.3 · Find the two matrices.

Show that interchanging coordinates realizes s on representatives, and adding the second coordinate to the first while retaining the second realizes t. Check that both operations undo themselves on the entire plane.

Checked inline · 2. The three flags · PDF code p. 18 · EPUB c2.xhtml · [A12.actions](A12.lean#L170)

```lean
theorem actions :
    (∀ i, swap (rep i) = rep (s i) ∧ shear (rep i) = rep (t i)) ∧
    (∀ v, swap (swap v) = v ∧ shear (shear v) = v)
```


## Theorem 3.1 · Closure.

The convolution of any two invariant kernels is invariant.

Checked inline · 3. Counting intermediate flags · PDF code p. 20 · EPUB c3.xhtml · [A12.closed](A12.lean#L202)

```lean
theorem closed (K L : Kernel) (h : Invariant K) (k : Invariant L) :
    Invariant (conv K L)
```


## Exercise 3.2 · The rank-one Hecke relation.

Express the convolution of T with itself as a combination of I and T. Use the answer to count the two-step walks from a to c.

Checked inline · 3. Counting intermediate flags · PDF code p. 21 · EPUB c3.xhtml · [A12.quadratic](A12.lean#L225)

```lean
theorem quadratic :
    (∀ i j, conv T T i j = 2 * I i j + T i j) ∧ conv T T a c = 1 ∧
    (∀ j, T a j * T j c = 1 ↔ j = b)
```


## Lemma 4.1 · Recovering a column.

Place weight one at j and zero elsewhere. The output at i of the operator associated to K is the entry in row i and column j.

Checked inline · 4. From a table to an operator · PDF code p. 23 · EPUB c4.xhtml · [A12.readEntry](A12.lean#L259)

```lean
theorem readEntry (K : Kernel) (i j : X) :
    act K (spike j) i = K i j
```


## Theorem 4.2 · The commuting operators.

A kernel is invariant exactly when its operator is equivariant for both s and t.

Checked inline · 4. From a table to an operator · PDF code p. 24 · EPUB c4.xhtml · [A12.correspondence](A12.lean#L272)

```lean
theorem correspondence (K : Kernel) :
    Invariant K ↔ Commutes K s ∧ Commutes K t
```

- Checked inside [A12.correspondence / pull](A12.lean#L290) · `: (fun k => spike (s j) (s k)) = spike j`
- Checked inside [A12.correspondence / pull](A12.lean#L295) · `: (fun k => spike (t j) (t k)) = spike j`

## Exercise 4.3 · Hearing the table.

Two operators commute with both exchanges. When applied to the spike at a, their outputs agree at a and b. Prove that the two underlying kernels are equal everywhere.

Checked inline · 4. From a table to an operator · PDF code p. 25 · EPUB c4.xhtml · [A12.hearing](A12.lean#L307)

```lean
theorem hearing (K L : Kernel) (hs : Commutes K s) (ht : Commutes K t)
    (ls : Commutes L s) (lt : Commutes L t)
    (d : act K (spike a) a = act L (spike a) a)
    (e : act K (spike a) b = act L (spike a) b) : K = L
```

- Checked inside [A12.hearing / hk](A12.lean#L311) · `:= (correspondence K).mpr ⟨hs,ht⟩`
- Checked inside [A12.hearing / hl](A12.lean#L312) · `:= (correspondence L).mpr ⟨ls,lt⟩`
- Checked inside [A12.hearing / off](A12.lean#L314) · `: K a b = L a b`

## Theorem 5.1 · Two kinds of response.

The neighbor operator doubles a column exactly when it is constant. It negates a column exactly when its mass is zero.

Checked inline · 5. Separating the constant direction · PDF code p. 27 · EPUB c5.xhtml · [A12.responses](A12.lean#L343)

```lean
theorem responses (w : Weights) :
    ((∀ i, N w i = 2 * w i) ↔ ∃ k, ∀ i, w i = k) ∧
    ((∀ i, N w i = -w i) ↔ mass w = 0)
```

- Checked inside [A12.responses / balance](A12.lean#L346) · `(i : X) : N w i + w i = mass w`
- Checked inside [A12.responses / atA](A12.lean#L353) · `:= balance a`
- Checked inside [A12.responses / atI](A12.lean#L354) · `:= balance i`
- Checked inside [A12.responses / atA](A12.lean#L361) · `:= balance a`
- Checked inside [A12.responses / atI](A12.lean#L365) · `:= balance i`

## Theorem 5.2 · The divisibility criterion.

A splitting exists exactly when the mass is three times some integer.

Checked inline · 5. Separating the constant direction · PDF code p. 28 · EPUB c5.xhtml · [A12.criterion](A12.lean#L384)

```lean
theorem criterion (w : Weights) :
    Splits w ↔ ∃ k : Int, mass w = 3 * k
```


## Exercise 5.3 · A failed projection.

Give a column that does not split, then show that tripling any integer column always gives one that splits.

Checked inline · 5. Separating the constant direction · PDF code p. 29 · EPUB c5.xhtml · [A12.obstruction](A12.lean#L407)

```lean
theorem obstruction :
    (∃ w, ¬ Splits w) ∧ ∀ w : Weights, Splits (fun i => 3 * w i)
```


## Lemma 6.1 · A test for a coset.

Two movements g and h have the same effect on o precisely when the inverse of h times g fixes o.

Checked inline · 6. What can a stabilizer see? · PDF code p. 32 · EPUB c6.xhtml · [A12.flCoset](A12.lean#L455)

```lean
theorem flCoset {G Y : Type} (d : FlMoves G Y) (g h : G) (o : Y) :
    d.act g o = d.act h o ↔ d.act (d.mul (d.inv h) g) o = o
```


## Proposition 6.2 · The ambiguity is a stabilizer movement.

Suppose g and h send o to the same point. There exists one movement fixing o which takes the second entry transported home by g to the entry transported home by h, simultaneously for all second entries.

Checked inline · 6. What can a stabilizer see? · PDF code p. 33 · EPUB c6.xhtml · [A12.flAmbiguity](A12.lean#L472)

```lean
theorem flAmbiguity {G Y : Type} (d : FlMoves G Y)
    (g h : G) (o : Y) (e : d.act g o = d.act h o) :
    ∃ k, d.act k o = o ∧
      ∀ y, d.act k (flHome d g y) = flHome d h y
```


## Exercise 6.3 · Recover a missing row.

For an invariant kernel K and x equal to go, express K(x,y) by its row at o without making a global choice of transporters.

Checked inline · 6. What can a stabilizer see? · PDF code p. 34 · EPUB c6.xhtml · [A12.flReadRow](A12.lean#L491)

```lean
theorem flReadRow {G Y R : Type} (d : FlMoves G Y)
    (K : Y → Y → R) (h : ∀ g x y, K (d.act g x) (d.act g y) = K x y)
    (o y : Y) (g : G) : K (d.act g o) y = K o (flHome d g y)
```

- Checked inside [A12.flReadRow / p](A12.lean#L494) · `:= h (d.inv g) (d.act g o) y`

## Exercise 6.4 · How much transitivity suffices?

Let two invariant kernels agree at row o. Prove that they agree on all rows indexed by the orbit of o, even if the second index is outside that orbit.

Checked inline · 6. What can a stabilizer see? · PDF code p. 34 · EPUB c6.xhtml · [A12.flRows](A12.lean#L505)

```lean
theorem flRows {G Y R : Type} (d : FlMoves G Y)
    (K L : Y → Y → R)
    (h : ∀ g x y, K (d.act g x) (d.act g y) = K x y)
    (k : ∀ g x y, L (d.act g x) (d.act g y) = L x y)
    (o : Y) (p : ∀ y, K o y = L o y)
    (x y : Y) (e : ∃ g, d.act g o = x) : K x y = L x y
```


## Proposition 7.1 · Associativity in a chart.

Multiplication of these triples is associative.

Checked inline · 7. A flag remembers an ordered basis imperfectly · PDF code p. 38 · EPUB c7.xhtml · [A12.flChartAssoc](A12.lean#L547)

```lean
theorem flChartAssoc (x y z : FlLower) :
    flProduct (flProduct x y) z = flProduct x (flProduct y z)
```


## Exercise 7.2 · Undo a change of chart coordinates.

Find a two-sided inverse in this law. Why is coordinatewise negation inadequate?

Checked inline · 7. A flag remembers an ordered basis imperfectly · PDF code p. 39 · EPUB c7.xhtml · [A12.flChartInverse](A12.lean#L559)

```lean
theorem flChartInverse (x : FlLower) :
    flProduct x (flOpposite x) = (0,0,0) ∧
    flProduct (flOpposite x) x = (0,0,0)
```


## Exercise 7.3 · Detect the order of two small moves.

Multiply the unit shear in position (3,2) by the unit shear in position (2,1), then reverse the order. Determine the discrepancy.

Checked inline · 7. A flag remembers an ordered basis imperfectly · PDF code p. 39 · EPUB c7.xhtml · [A12.flShears](A12.lean#L573)

```lean
theorem flShears :
    flProduct (0,1,0) (1,0,0) = (1,1,1) ∧
    flProduct (1,0,0) (0,1,0) = (1,1,0)
```


## Lemma 7.4 · Dimension accounting.

Write n as r plus m. The twice-dimension count for a complete flag splits into the contributions of the two smaller flags and twice the graph chart dimension rm.

Checked inline · 7. A flag remembers an ordered basis imperfectly · PDF code p. 40 · EPUB c7.xhtml · [A12.flFlagCount](A12.lean#L588)

```lean
theorem flFlagCount (r m : Nat) :
    (r+m)*(r+m) = r*r + m*m + 2*(r*m)
```


## Lemma 8.1 · Symmetry of the increment.

The mixed difference is both the change in the horizontal increment and the change in the vertical increment.

Checked inline · 8. Reading an intersection table · PDF code p. 43 · EPUB c8.xhtml · [A12.flBothWays](A12.lean#L622)

```lean
theorem flBothWays (nw ne sw se : Int) :
    flMixed nw ne sw se = (se-sw)-(ne-nw) ∧
    flMixed nw ne sw se = (se-ne)-(sw-nw)
```


## Proposition 8.2 · A test for a mark.

Assume the two horizontal increments in a square are nondecreasing from top to bottom and both lie in the unit interval. The mixed difference is zero or one. It is one exactly at a rise from zero to one.

Checked inline · 8. Reading an intersection table · PDF code p. 43 · EPUB c8.xhtml · [A12.flMark](A12.lean#L635)

```lean
theorem flMark (nw ne sw se : Int) (h : 0 ≤ ne-nw)
    (k : ne-nw ≤ se-sw) (j : se-sw ≤ 1) :
    (flMixed nw ne sw se = 0 ∨ flMixed nw ne sw se = 1) ∧
    (flMixed nw ne sw se = 1 ↔ ne-nw = 0 ∧ se-sw = 1)
```


## Exercise 8.3 · A tempting invalid table.

A proposed square has entries 0,1 in the top row and 1,1 in the bottom row. All horizontal and vertical increments lie between zero and one. Could it occur?

Checked inline · 8. Reading an intersection table · PDF code p. 44 · EPUB c8.xhtml · [A12.flFalseTable](A12.lean#L649)

```lean
theorem flFalseTable :
    flMixed 0 1 1 1 = -1 ∧ ¬ (1: Int)-0 ≤ 1-1
```


## Exercise 8.4 · Join two rectangles.

Two adjacent rectangles have upper row of corner values u,v,w and lower row x,y,z. Show that the sum of their mixed differences equals the mixed difference on the outer corners. Which entries of the shared edge were needed?

Checked inline · 8. Reading an intersection table · PDF code p. 45 · EPUB c8.xhtml · [A12.flJoin](A12.lean#L665)

```lean
theorem flJoin (u v w x y z : Int) :
    flMixed u v x y + flMixed v w y z = flMixed u w x z
```


## Lemma 9.1 · Cutting the list.

The rank count of a concatenation is the sum of the two separate counts.

Checked inline · 9. A permutation classifies a pair · PDF code p. 48 · EPUB c9.xhtml · [A12.flRankAdd](A12.lean#L697)

```lean
theorem flRankAdd (i : Nat) (xs ys : List Nat) :
    flRank i (xs ++ ys) = flRank i xs + flRank i ys
```


## Theorem 9.2 · Locate a new mark.

Upon appending a single letter a, the count at i rises precisely when a is at most i.

Checked inline · 9. A permutation classifies a pair · PDF code p. 48 · EPUB c9.xhtml · [A12.flRankRise](A12.lean#L710)

```lean
theorem flRankRise (i a : Nat) (xs : List Nat) :
    flRank i xs < flRank i (xs ++ [a]) ↔ a ≤ i
```


## Exercise 9.3 · Recover a letter from its observations.

Let two prefixes, possibly distinct, be extended by a and b respectively. Suppose the rises occur at the same set of row thresholds. Show that a and b agree.

Checked inline · 9. A permutation classifies a pair · PDF code p. 49 · EPUB c9.xhtml · [A12.flLetter](A12.lean#L724)

```lean
theorem flLetter (xs ys : List Nat) (a b : Nat)
    (e : ∀ i, flRank i xs < flRank i (xs ++ [a]) ↔
      flRank i ys < flRank i (ys ++ [b])) : a = b
```


## Exercise 9.4 · A noninvolutive example.

Take the word 231 in one-line notation, so the moving flag begins with the second coordinate line and continues with the plane generated by the second and third basis vectors. Find the interior two by two table of ranks and compare it with that for 312.

Checked inline · 9. A permutation classifies a pair · PDF code p. 50 · EPUB c9.xhtml · [A12.flRankExample](A12.lean#L738)

```lean
theorem flRankExample :
    flRank 1 [2] = 0 ∧ flRank 1 [2,3] = 0 ∧
    flRank 2 [2] = 1 ∧ flRank 2 [2,3] = 1 ∧
    flRank 1 [3] = 0 ∧ flRank 1 [3,1] = 1 ∧
    flRank 2 [3] = 0 ∧ flRank 2 [3,1] = 1
```


## Lemma 10.1 · A swap in the first two positions.

Interchanging an increasing adjacent pair at the front increases the inversion count by one.

Checked inline · 10. The free entries of a Schubert cell · PDF code p. 54 · EPUB c10.xhtml · [A12.flSwapFront](A12.lean#L786)

```lean
theorem flSwapFront (a b : Nat) (xs : List Nat) (h : a < b) :
    flLength (b::a::xs) = flLength (a::b::xs) + 1
```

- Checked inside [A12.flSwapFront / k](A12.lean#L788) · `: ¬ b < a`

## Exercise 10.2 · What an earlier column sees.

Prove that an arbitrary initial block followed by a swapped pair and a suffix has the same number of letters smaller than a fixed threshold as before the swap.

Checked inline · 10. The free entries of a Schubert cell · PDF code p. 55 · EPUB c10.xhtml · [A12.flLookAhead](A12.lean#L799)

```lean
theorem flLookAhead (x a b : Nat) (p z : List Nat) :
    flSmaller x (p ++ a::b::z) =
      flSmaller x (p ++ b::a::z)
```


## Theorem 10.3 · Right multiplication by a simple reflection.

Let a be smaller than b. In any context swapping the consecutive letters a,b to b,a increases the inversion count by one.

Checked inline · 10. The free entries of a Schubert cell · PDF code p. 55 · EPUB c10.xhtml · [A12.flSwapLength](A12.lean#L815)

```lean
theorem flSwapLength (a b : Nat) (p z : List Nat) (h : a < b) :
    flLength (p ++ b::a::z) = flLength (p ++ a::b::z) + 1
```


## Exercise 10.4 · Two routes to the open cell.

Compute the inversion counts along 123, 213, 231, 321 and along 123, 132, 312, 321. Are both words of moves reduced?

Checked inline · 10. The free entries of a Schubert cell · PDF code p. 56 · EPUB c10.xhtml · [A12.flTwoRoutes](A12.lean#L831)

```lean
theorem flTwoRoutes :
    [flLength [1,2,3], flLength [2,1,3], flLength [2,3,1],
      flLength [3,2,1]] = [0,1,2,3] ∧
    [flLength [1,2,3], flLength [1,3,2], flLength [3,1,2],
      flLength [3,2,1]] = [0,1,2,3]
```


## Lemma 11.1 · Width of the jump.

For c less than b, replacing b by c changes its indicator at threshold i by one on the half-open interval from c to b and by zero elsewhere.

Checked inline · 11. How cells meet their boundary · PDF code p. 59 · EPUB c11.xhtml · [A12.flThreshold](A12.lean#L861)

```lean
theorem flThreshold (c b i : Nat) (h : c < b) :
    flHit i c = flHit i b + (if c ≤ i ∧ i < b then 1 else 0)
```


## Exercise 11.2 · Past the second position.

Show that the prefix rank count is unchanged when both exchanged letters occur, with arbitrary lists before, between and after them.

Checked inline · 11. How cells meet their boundary · PDF code p. 59 · EPUB c11.xhtml · [A12.flBothLetters](A12.lean#L873)

```lean
theorem flBothLetters (p m z : List Nat) (x y i : Nat) :
    flRank i (p ++ x::(m ++ y::z)) =
      flRank i (p ++ y::(m ++ x::z))
```


## Proposition 11.3 · The unit of slack.

Write x and y for the two prefix counts below a in w and u, with x at most y. Let d be the common earlier count in the interval and let z be the contribution there from the rest of u, with z positive. Then the raised count in w stays below or equal to the count in u.

Checked inline · 11. How cells meet their boundary · PDF code p. 61 · EPUB c11.xhtml · [A12.flSlack](A12.lean#L891)

```lean
theorem flSlack (x y d z : Nat) (h : x ≤ y) (k : 0 < z) :
    x+d+1 ≤ y+d+z
```


## Exercise 11.4 · Incomparable cells of the same dimension.

Find rank witnesses proving that 231 and 312 are incomparable, even though both have length two.

Checked inline · 11. How cells meet their boundary · PDF code p. 61 · EPUB c11.xhtml · [A12.flIncomparable](A12.lean#L903)

```lean
theorem flIncomparable :
    flRank 2 [2] > flRank 2 [3] ∧
    flRank 1 [2,3] < flRank 1 [3,1] ∧
    flLength [2,3,1] = flLength [3,1,2]
```


## Proposition 12.1 · Two rows of boxes.

For valid p and q, the partition parts q−2 and p−1 are weakly decreasing, nonnegative and at most n−2. The dimension reaches twice n−2 precisely at the final pair.

Checked inline · 12. One subspace and two coordinate systems · PDF code p. 64 · EPUB c12.xhtml · [A12.flTwoRows](A12.lean#L932)

```lean
theorem flTwoRows (p q n : Int) (h : 1 ≤ p) (k : p < q)
    (j : q ≤ n) :
    0 ≤ p-1 ∧ p-1 ≤ q-2 ∧ q-2 ≤ n-2 ∧
    (flPairDim p q = 2*(n-2) ↔ p = n-1 ∧ q = n)
```


## Exercise 12.2 · Switch conventions.

Reverse the two positions and reflect each through the midpoint of the ordered indices. Show that the new dimension is the old codimension.

Checked inline · 12. One subspace and two coordinate systems · PDF code p. 64 · EPUB c12.xhtml · [A12.flComplement](A12.lean#L946)

```lean
theorem flComplement (p q n : Int) :
    flPairDim (n+1-q) (n+1-p) + flPairDim p q = 2*(n-2)
```


## Lemma 12.3 · The chart relation.

The six displayed entries satisfy the quadratic equation for every integer choice of a,b,c,d.

Checked inline · 12. One subspace and two coordinate systems · PDF code p. 66 · EPUB c12.xhtml · [A12.flPlucker](A12.lean#L965)

```lean
theorem flPlucker (a b c d : Int) :
    1*(a*d-b*c)-b*(-c)+d*(-a) = 0
```


## Exercise 12.4 · List the six cells.

Read the cell dimensions of Gr(2,4) in lexicographic order of pivot pairs and locate the two different cells of dimension two.

Checked inline · 12. One subspace and two coordinate systems · PDF code p. 66 · EPUB c12.xhtml · [A12.flSixCells](A12.lean#L977)

```lean
theorem flSixCells :
    [flPairDim 1 2, flPairDim 1 3, flPairDim 1 4,
      flPairDim 2 3, flPairDim 2 4, flPairDim 3 4] =
      [0,1,2,2,3,4]
```


## Theorem 13.1 · Detect the singular matrices.

Over this field the determinant vanishes exactly when at least one of the three nonzero test vectors is killed.

Checked inline · 13. A singularity visible from a graph chart · PDF code p. 70 · EPUB c13.xhtml · [A12.flDetect](A12.lean#L1024)

```lean
theorem flDetect :
    ∀ u v : Vec, flMinor u v = false ↔ 0 < flFiber u v
```


## Exercise 13.2 · Locate the exceptional fiber.

Determine exactly when there are three choices of a kernel line. Can two choices occur?

Checked inline · 13. A singularity visible from a graph chart · PDF code p. 71 · EPUB c13.xhtml · [A12.flExceptional](A12.lean#L1036)

```lean
theorem flExceptional :
    ∀ u v : Vec, (flFiber u v = 3 ↔ u = O ∧ v = O) ∧
      flFiber u v ≠ 2
```


## Proposition 13.3 · The regular part.

Every nonzero matrix on the determinant locus has a unique kernel line in this two-element model.

Checked inline · 13. A singularity visible from a graph chart · PDF code p. 71 · EPUB c13.xhtml · [A12.flUniqueLine](A12.lean#L1049)

```lean
theorem flUniqueLine :
    ∀ u v : Vec, flMinor u v = false → ¬ (u = O ∧ v = O) →
      flFiber u v = 1
```


## Exercise 13.4 · Count the discrepancy.

Verify the polynomial identity for arbitrary natural q. At q equal to two, compare the totals with the three choices at the exceptional point.

Checked inline · 13. A singularity visible from a graph chart · PDF code p. 72 · EPUB c13.xhtml · [A12.flCorrection](A12.lean#L1065)

```lean
theorem flCorrection (q : Nat) :
    (1+q)*(1+q+q*q) = (1+q+2*(q*q)+q*q*q) + q ∧
    (1+2)*(1+2+2*2) = (19+2 : Nat)
```


## Proposition 14.1 · Count the nonzero vectors again.

For natural q and n the product q times L at n, plus one, equals q to the power n plus L at n.

Checked inline · 14. The point count as a length polynomial · PDF code p. 75 · EPUB c14.xhtml · [A12.flVectors](A12.lean#L1105)

```lean
theorem flVectors (q n : Nat) :
    q * flLines q n + 1 = q^n + flLines q n
```

- Checked inside [A12.flVectors / h](A12.lean#L1110) · `:= congrArg (q * ·) ih`

## Exercise 14.2 · Specialize the parameter to one.

Compute L at one and hence determine the value of the flag polynomial there.

Checked inline · 14. The point count as a length polynomial · PDF code p. 75 · EPUB c14.xhtml · [A12.flAtOne](A12.lean#L1123)

```lean
theorem flAtOne (n : Nat) : flLines 1 n = n
```


## Corollary 14.3 · The unweighted count.

The flag polynomial at one equals the factorial at every size.

Checked inline · 14. The point count as a length polynomial · PDF code p. 76 · EPUB c14.xhtml · [A12.flAtOneProduct](A12.lean#L1143)

```lean
theorem flAtOneProduct (n : Nat) :
    flFlags 1 n = flFactorial n
```


## Exercise 14.4 · The smallest projective plane.

At q equal to two compute the number of full flags in dimension three and in dimension four. Check the second count by projecting onto the planes in dimension four. Use the six cells of Chapter 12.

Checked inline · 14. The point count as a length polynomial · PDF code p. 77 · EPUB c14.xhtml · [A12.flFiniteCounts](A12.lean#L1159)

```lean
theorem flFiniteCounts :
    flFlags 2 3 = 21 ∧ flFlags 2 4 = 315 ∧
    flFlags 2 4 = (1+2+4+4+8+16) * flFlags 2 2 * flFlags 2 2
```


## Lemma 15.1 · Add two lists of weights.

Summing pointwise sums gives the sum of the separate totals on the same list.

Checked inline · 15. Composition by counting a middle object · PDF code p. 80 · EPUB c15.xhtml · [A12.flTotalAdd](A12.lean#L1196)

```lean
theorem flTotalAdd {U : Type} (xs : List U) (f g : U → Nat) :
    flTotal xs (fun x => f x + g x) =
      flTotal xs f + flTotal xs g
```


## Exercise 15.2 · Move a weight past a summation.

Pull out a constant on the left and on the right of every term.

Checked inline · 15. Composition by counting a middle object · PDF code p. 80 · EPUB c15.xhtml · [A12.flTotalMul](A12.lean#L1212)

```lean
theorem flTotalMul {U : Type} (xs : List U) (f : U → Nat) (k : Nat) :
    flTotal xs (fun x => k * f x) = k * flTotal xs f ∧
    flTotal xs (fun x => f x * k) = flTotal xs f * k
```


## Proposition 15.3 · Exchange two finite sums.

For lists of arbitrary types and a function on pairs with natural values, the row total of column totals equals the column total of row totals.

Checked inline · 15. Composition by counting a middle object · PDF code p. 81 · EPUB c15.xhtml · [A12.flFubini](A12.lean#L1228)

```lean
theorem flFubini {U V : Type} (xs : List U) (ys : List V)
    (f : U → V → Nat) :
    flTotal xs (fun x => flTotal ys (f x)) =
      flTotal ys (fun y => flTotal xs (fun x => f x y))
```


## Theorem 15.4 · Associative convolution.

For three compatible kernels and two lists of middle indices, the two ways of composing give the same kernel.

Checked inline · 15. Composition by counting a middle object · PDF code p. 82 · EPUB c15.xhtml · [A12.flAssoc](A12.lean#L1248)

```lean
theorem flAssoc {U V W Z : Type} (ys : List V) (zs : List W)
    (K : U → V → Nat) (L : V → W → Nat) (M : W → Z → Nat) :
    flConv zs (flConv ys K L) M =
      flConv ys K (flConv zs L M)
```


## Exercise 15.5 · Repeated middle indices.

A singleton middle list gives a product of entries. What happens if that one index occurs twice? Explain why this matters in counting representatives of a quotient.

Checked inline · 15. Composition by counting a middle object · PDF code p. 83 · EPUB c15.xhtml · [A12.flRepeated](A12.lean#L1274)

```lean
theorem flRepeated {U V W : Type} (K : U → V → Nat)
    (L : V → W → Nat) (x : U) (y : V) (z : W) :
    flConv [y,y] K L x z = 2 * flConv [y] K L x z
```


## Proposition 16.1 · Reading powers in the panel algebra.

The generator square has coordinates (q,q−1). The square of the full panel sum has both coordinates q+1.

Checked inline · 16. A panel of neighboring flags · PDF code p. 86 · EPUB c16.xhtml · [A12.flPanelSquares](A12.lean#L1313)

```lean
theorem flPanelSquares (q : Int) :
    flMul q (0,1) (0,1) = (q,q-1) ∧
    flMul q (1,1) (1,1) = (q+1,q+1)
```


## Lemma 16.2 · A universal evaluation.

If an integer u satisfies the quadratic relation, evaluation at u is multiplicative on all coefficient pairs.

Checked inline · 16. A panel of neighboring flags · PDF code p. 87 · EPUB c16.xhtml · [A12.flEvaluate](A12.lean#L1326)

```lean
theorem flEvaluate (q u : Int) (p r : FlPair)
    (h : u*u = q + u*(q-1)) :
    flValue u (flMul q p r) = flValue u p * flValue u r
```


## Exercise 16.3 · Both eigenvalues.

Verify the quadratic relation for q and for minus one over the integers. Identify the two eigenspaces of the operator on a complex panel.

Checked inline · 16. A panel of neighboring flags · PDF code p. 88 · EPUB c16.xhtml · [A12.flTwoRoots](A12.lean#L1343)

```lean
theorem flTwoRoots (q : Int) :
    q*q = q + q*(q-1) ∧ (-1)*(-1) = q + (-1)*(q-1)
```


## Exercise 16.4 · An integral projection test.

Suppose a vector of total m on a panel of size q+1 is to be written as an integral constant k plus a vector of total zero. Find the exact divisibility condition on the total and explain why it suffices.

Checked inline · 16. A panel of neighboring flags · PDF code p. 88 · EPUB c16.xhtml · [A12.flPanelSplit](A12.lean#L1355)

```lean
theorem flPanelSplit (m q : Int) :
    (∃ k, m - (q+1)*k = 0) ↔ (q+1) ∣ m
```


## Theorem 17.1 · The middle point.

For incident endpoint pairs, an sts gallery exists precisely when each endpoint point lies outside the other endpoint line.

Checked inline · 17. Galleries and a braid in a projective plane · PDF code p. 92 · EPUB c17.xhtml · [A12.flMeetTest](A12.lean#L1403)

```lean
theorem flMeetTest {P L : Type} (D : FlPlane P L)
    (p r : P) (u v : L) (h : D.lies p u) (k : D.lies r v) :
    (∃ x, flSTS D p r u v x) ↔ ¬D.lies p v ∧ ¬D.lies r u
```

- Checked inside [A12.flMeetTest / a1](A12.lean#L1408) · `:= (D.inter u v ne x).mp ⟨f,g⟩`
- Checked inside [A12.flMeetTest / ne](A12.lean#L1412) · `: u ≠ v`
- Checked inside [A12.flMeetTest / a1](A12.lean#L1413) · `:= (D.inter u v ne (D.meet u v)).mpr rfl`

## Exercise 17.2 · The middle line.

Derive the corresponding existence criterion for tst using the join of the two points.

Checked inline · 17. Galleries and a braid in a projective plane · PDF code p. 93 · EPUB c17.xhtml · [A12.flJoinTest](A12.lean#L1424)

```lean
theorem flJoinTest {P L : Type} (D : FlPlane P L)
    (p r : P) (u v : L) (h : D.lies p u) (k : D.lies r v) :
    (∃ l, flTST D p r u v l) ↔ ¬D.lies p v ∧ ¬D.lies r u
```

- Checked inside [A12.flJoinTest / a1](A12.lean#L1429) · `:= (D.span p r ne l).mp ⟨f,g⟩`
- Checked inside [A12.flJoinTest / ne](A12.lean#L1433) · `: p ≠ r`
- Checked inside [A12.flJoinTest / a1](A12.lean#L1434) · `:= (D.span p r ne (D.join p r)).mpr rfl`

## Lemma 17.3 · No hidden multiplicity.

Any two witnesses for the middle point agree, and likewise any two witnesses for the middle line agree.

Checked inline · 17. Galleries and a braid in a projective plane · PDF code p. 94 · EPUB c17.xhtml · [A12.flWitnesses](A12.lean#L1445)

```lean
theorem flWitnesses {P L : Type} (D : FlPlane P L)
    (p r : P) (u v : L) :
    (∀ x y, flSTS D p r u v x → flSTS D p r u v y → x = y) ∧
    (∀ l m, flTST D p r u v l → flTST D p r u v m → l = m)
```


## Exercise 17.4 · Compare the supports.

Combine the two criteria to show that the existence of one gallery is equivalent to the existence of the other. Is this alone a proof of equality for the counting kernels?

Checked inline · 17. Galleries and a braid in a projective plane · PDF code p. 94 · EPUB c17.xhtml · [A12.flBraidSupport](A12.lean#L1464)

```lean
theorem flBraidSupport {P L : Type} (D : FlPlane P L)
    (p r : P) (u v : L) (h : D.lies p u) (k : D.lies r v) :
    (∃ x, flSTS D p r u v x) ↔ ∃ l, flTST D p r u v l
```


## Proposition 18.1 · The two multiplication rules.

Acting on the indicator of the shorter position yields the longer indicator. Acting on the longer yields q times the shorter and q−1 times the longer.

Checked inline · 18. Multiplying any orbit by a panel · PDF code p. 97 · EPUB c18.xhtml · [A12.flStepBasis](A12.lean#L1500)

```lean
theorem flStepBasis (q : Int) :
    flStep q (1,0) = (0,1) ∧ flStep q (0,1) = (q,q-1)
```


## Exercise 18.2 · Check the quadratic identity on all readings.

Apply the two-coordinate transformation twice. Compare it with q times the input plus q−1 times its first output.

Checked inline · 18. Multiplying any orbit by a panel · PDF code p. 97 · EPUB c18.xhtml · [A12.flStepTwice](A12.lean#L1511)

```lean
theorem flStepTwice (q : Int) (p : FlPair) :
    flStep q (flStep q p) =
      (q*p.1+(q-1)*(flStep q p).1,
       q*p.2+(q-1)*(flStep q p).2)
```


## Lemma 18.3 · A short segment loses no steps.

Suppose a route of length m+n has total distance m+n, with first and second segments contributing at most m and n respectively and their sum bounding total distance from above. Then both bounds are attained.

Checked inline · 18. Multiplying any orbit by a panel · PDF code p. 99 · EPUB c18.xhtml · [A12.flNoLoss](A12.lean#L1533)

```lean
theorem flNoLoss (m n x y : Nat) (u : x ≤ m) (v : y ≤ n)
    (w : m+n ≤ x+y) : x = m ∧ y = n
```


## Exercise 18.4 · Counting all galleries in a row.

Suppose the current orbit weights x and y are constant on a short and long panel class. Verify that the total after a step is q times the former total, using multiplicities one and q.

Checked inline · 18. Multiplying any orbit by a panel · PDF code p. 99 · EPUB c18.xhtml · [A12.flPanelMass](A12.lean#L1544)

```lean
theorem flPanelMass (q : Int) (p : FlPair) :
    (flStep q p).1 + q*(flStep q p).2 = q*(p.1 + q*p.2)
```


## Lemma 19.1 · The other composite.

Under the splitting hypothesis, applying the projection twice gives the same result as applying it once.

Checked inline · 19. Forgetful maps become projections · PDF code p. 101 · EPUB c19.xhtml · [A12.flIdempotent](A12.lean#L1572)

```lean
theorem flIdempotent {U V : Type} (u : U → V) (v : V → U)
    (e : ∀ y, v (u y) = y) (x : V) :
    flProject u v (flProject u v x) = flProject u v x
```


## Proposition 19.2 · Identifying the image.

A point is fixed exactly when it has the form u(y).

Checked inline · 19. Forgetful maps become projections · PDF code p. 102 · EPUB c19.xhtml · [A12.flFixed](A12.lean#L1585)

```lean
theorem flFixed {U V : Type} (u : U → V) (v : V → U)
    (e : ∀ y, v (u y) = y) (x : V) :
    flProject u v x = x ↔ ∃ y, u y = x
```


## Exercise 19.3 · Compress an operator.

For an endomorphism f downstairs consider the map ufv upstairs. Show that this construction preserves composition and sends the identity to the projection.

Checked inline · 19. Forgetful maps become projections · PDF code p. 103 · EPUB c19.xhtml · [A12.flCorner](A12.lean#L1602)

```lean
theorem flCorner {U V : Type} (u : U → V) (v : V → U)
    (e : ∀ y, v (u y) = y) (f g : U → U) :
    (u ∘ f ∘ v) ∘ (u ∘ g ∘ v) = u ∘ (f ∘ g) ∘ v ∧
    u ∘ id ∘ v = flProject u v
```


## Exercise 19.4 · Two levels of averaging.

Suppose each coarse fiber is a union of m fine fibers of size d. A function constant on each fine fiber takes values y₁ through yₘ there. Check the counting identity for recovering its total from the sum of the fine values. Explain the implication for the two normalized projections.

Checked inline · 19. Forgetful maps become projections · PDF code p. 104 · EPUB c19.xhtml · [A12.flFineTotals](A12.lean#L1622)

```lean
theorem flFineTotals {U : Type} (xs : List U) (f : U → Nat)
    (d : Nat) :
    flTotal xs (fun x => d*f x) = d * flTotal xs f
```


## Lemma 20.1 · Vanishing on panels.

A short value with parameter h+1 and a long value with parameter h in this row satisfy the zero sum equation.

Checked inline · 20. Finding the Steinberg representation · PDF code p. 106 · EPUB c20.xhtml · [A12.flSignPanel](A12.lean#L1652)

```lean
theorem flSignPanel (q : Int) (h : Nat) :
    flSignRow q (h+1) + q * flSignRow q h = 0
```


## Exercise 20.2 · Uniqueness along a chain.

If an integer sequence f satisfies this panel equation at every height, express f(h) using f(0).

Checked inline · 20. Finding the Steinberg representation · PDF code p. 107 · EPUB c20.xhtml · [A12.flSignChain](A12.lean#L1665)

```lean
theorem flSignChain (q : Int) (f : Nat → Int)
    (e : ∀ h, f (h+1) + q*f h = 0) (h : Nat) :
    f h = flSignRow q h * f 0
```

- Checked inside [A12.flSignChain / k](A12.lean#L1671) · `:= e n`

## Exercise 20.3 · Clearing the denominators in dimension three.

In the normalization with value one on the longest cell, compute the squared norm from the six cells. Show it is q cubed times the flag count.

Checked inline · 20. Finding the Steinberg representation · PDF code p. 109 · EPUB c20.xhtml · [A12.flSignNorm](A12.lean#L1696)

```lean
theorem flSignNorm (q : Nat) :
    q^6 + 2*q^5 + 2*q^4 + q^3 =
      q^3*(q^3 + 2*q^2 + 2*q + 1)
```


## Exercise 20.4 · The rank two shadow.

In dimension two the only panel contains the entire projective line. Compare the predicted dimension with the kernel of summation and recover the case of Chapter 5.

Checked inline · 20. Finding the Steinberg representation · PDF code p. 109 · EPUB c20.xhtml · [A12.flRankTwo](A12.lean#L1712)

```lean
theorem flRankTwo (q : Nat) :
    flFlags q 2 = q+1 ∧ flFlags 2 2 - 1 = 2
```


## Proposition 21.1 · The braid for every integral specialization.

Applying the operators in order s,t,s gives the same six outputs as applying them in order t,s,t, for arbitrary integer q and arbitrary input.

Checked inline · 21. A product with a variable parameter · PDF code p. 113 · EPUB c21.xhtml · [A12.flBraid](A12.lean#L1751)

```lean
theorem flBraid (q : Int) (p : FlSix) :
    flS q (flT q (flS q p)) = flT q (flS q (flT q p))
```


## Exercise 21.2 · At q equal to one.

Determine the two actions on the six entries. What algebra is obtained for general n?

Checked inline · 21. A product with a variable parameter · PDF code p. 114 · EPUB c21.xhtml · [A12.flSymmetric](A12.lean#L1766)

```lean
theorem flSymmetric (u v w x y z : Int) :
    flS 1 (u,v,w,x,y,z) = (v,u,y,z,w,x) ∧
    flT 1 (u,v,w,x,y,z) = (w,x,u,v,z,y)
```


## Exercise 21.3 · A lost inverse.

At zero show that the s operator composed with itself is its negative. Exhibit a nonzero six-entry vector killed by it.

Checked inline · 21. A product with a variable parameter · PDF code p. 115 · EPUB c21.xhtml · [A12.flZeroParameter](A12.lean#L1781)

```lean
theorem flZeroParameter (p : FlSix) :
    flS 0 (flS 0 p) =
      (let (u,v,w,x,y,z) := flS 0 p
       (-u,-v,-w,-x,-y,-z)) ∧
    flS 0 (1,1,0,0,0,0) = (0,0,0,0,0,0) ∧
    ((1,1,0,0,0,0) : FlSix) ≠ (0,0,0,0,0,0)
```


## Lemma 21.4 · The determinant obstruction in a pair.

If the parameter is a nonzero integer, the only coefficient pair sent to zero by the step is zero.

Checked inline · 21. A product with a variable parameter · PDF code p. 115 · EPUB c21.xhtml · [A12.flKernelTest](A12.lean#L1797)

```lean
theorem flKernelTest (q : Int) (h : q ≠ 0) (p : FlPair)
    (e : flStep q p = (0,0)) : p = (0,0)
```

- Checked inside [A12.flKernelTest / z](A12.lean#L1801) · `:= (Int.mul_eq_zero.mp e.1).resolve_left h`

## Lemma 22.1 · A two-sided inverse.

In the law at d the element with coordinates (−d,1) is inverse on both sides to the generator (0,1).

Checked inline · 22. Reversing the parameter · PDF code p. 118 · EPUB c22.xhtml · [A12.flInverse](A12.lean#L1841)

```lean
theorem flInverse (d : Int) :
    flNormMul d (0,1) (-d,1) = (1,0) ∧
    flNormMul d (-d,1) (0,1) = (1,0)
```


## Proposition 22.2 · A ring comparison.

The coordinate change from d to its negative preserves the product of any two integer pairs.

Checked inline · 22. Reversing the parameter · PDF code p. 119 · EPUB c22.xhtml · [A12.flCompareSigns](A12.lean#L1854)

```lean
theorem flCompareSigns (d : Int) (p r : FlPair) :
    flChange d (flNormMul d p r) =
      flNormMul (-d) (flChange d p) (flChange d r)
```


## Exercise 22.3 · Return to the original parameter.

Show that applying the comparison at d and then the comparison at −d gives the identity.

Checked inline · 22. Reversing the parameter · PDF code p. 119 · EPUB c22.xhtml · [A12.flReturn](A12.lean#L1874)

```lean
theorem flReturn (d : Int) (p : FlPair) :
    flChange (-d) (flChange d p) = p
```


## Exercise 22.4 · An involution on a two-term word.

In the algebra generated by one H, classify the integer pairs that are unchanged by the comparison at a fixed nonzero d when compared as coordinate lists.

Checked inline · 22. Reversing the parameter · PDF code p. 121 · EPUB c22.xhtml · [A12.flStatic](A12.lean#L1895)

```lean
theorem flStatic (d : Int) (h : d ≠ 0) (x y : Int) :
    flChange d (x,y) = (x,y) ↔ y = 0
```

- Checked inside [A12.flStatic / k](A12.lean#L1900) · `: d*y = 0`

## Lemma 23.1 · The largest allowed degree.

Let the length gap be g positive. A term with q-degree j contributes a strictly negative power after normalization exactly when j is at most the integer part of (g−1)/2.

Checked inline · 23. A self-dual basis and a surplus term · PDF code p. 124 · EPUB c23.xhtml · [A12.flKLdegree](A12.lean#L1926)

```lean
theorem flKLdegree (g j : Nat) (h : 0 < g) :
    2*j < g ↔ j ≤ (g-1)/2
```


## Proposition 23.2 · The full panel products.

Starting at the identity, the orders sts and tst give the two coordinate lists just described for every integral q.

Checked inline · 23. A self-dual basis and a surplus term · PDF code p. 126 · EPUB c23.xhtml · [A12.flFullPanels](A12.lean#L1956)

```lean
theorem flFullPanels (q : Int) :
    flJS q (flJT q (flJS q flStart)) = (1+q,1+q,1,1,1,1) ∧
    flJT q (flJS q (flJT q flStart)) = (1+q,1,1+q,1,1,1)
```


## Exercise 23.3 · A failed braid.

For which integral values of q are the two expanded full panel products equal?

Checked inline · 23. A self-dual basis and a surplus term · PDF code p. 126 · EPUB c23.xhtml · [A12.flPanelTest](A12.lean#L1969)

```lean
theorem flPanelTest (q : Int) :
    flJS q (flJT q (flJS q flStart)) =
      flJT q (flJS q (flJT q flStart)) ↔ q = 0
```

- Checked inside [A12.flPanelTest / k](A12.lean#L1975) · `: 1 + q = 1`

## Exercise 23.4 · Solve the panel correction.

Suppose one subtracts a scalar multiple of the two-term s panel by writing the sts product as the uniform vector plus a pair of equal extra entries in positions e and s. Determine that scalar and check uniqueness.

Checked inline · 23. A self-dual basis and a surplus term · PDF code p. 127 · EPUB c23.xhtml · [A12.flCorrectionUnique](A12.lean#L1988)

```lean
theorem flCorrectionUnique (q k : Int) :
    flJS q (flJT q (flJS q flStart)) =
      flPlus (1,1,1,1,1,1) (k,k,0,0,0,0) ↔ k = q
```


## Lemma 24.1 · A universal restriction.

Suppose maps u and v from a space of parameters P to U and V have equal restrictions at every parameter. Then there is a map to matching pairs with those two components.

Checked inline · 24. From an open cover to an obstruction · PDF code p. 132 · EPUB c24.xhtml · [A12.shMatchExists](A12.lean#L2037)

```lean
theorem shMatchExists {P U V W : Type} (a : U → W) (b : V → W)
    (u : P → U) (v : P → V) (h : ∀ p, a (u p) = b (v p)) :
    ∃ f : P → ShMatch a b,
      (∀ p, (f p).val.1 = u p) ∧ (∀ p, (f p).val.2 = v p)
```


## Exercise 24.2 · The separatedness check.

Show that two maps from P to the space of matching pairs with equal first and second components at each parameter are equal.

Checked inline · 24. From an open cover to an obstruction · PDF code p. 132 · EPUB c24.xhtml · [A12.shMatchUnique](A12.lean#L2050)

```lean
theorem shMatchUnique {P U V W : Type} {a : U → W} {b : V → W}
    (f g : P → ShMatch a b)
    (u : ∀ p, (f p).val.1 = (g p).val.1)
    (v : ∀ p, (f p).val.2 = (g p).val.2) : f = g
```


## Proposition 24.3 · Which differences come from the opens?

An integer pair on the overlap is a difference of two restrictions exactly when its jump is zero.

Checked inline · 24. From an open cover to an obstruction · PDF code p. 133 · EPUB c24.xhtml · [A12.shZeroJump](A12.lean#L2076)

```lean
theorem shZeroJump (p : Int × Int) :
    (∃ u v, shDiff u v = p) ↔ shJump p = 0
```


## Exercise 24.4 · Classifying the obstruction.

Show that two overlap pairs have the same jump exactly when adding a common restriction difference to both entries of the first gives the second. Show also that every integer occurs as a jump.

Checked inline · 24. From an open cover to an obstruction · PDF code p. 134 · EPUB c24.xhtml · [A12.shJumpClasses](A12.lean#L2093)

```lean
theorem shJumpClasses (p q : Int × Int) :
    (shJump p = shJump q ↔
      ∃ u v, q.1 = p.1 + (v-u) ∧ q.2 = p.2 + (v-u)) ∧
    (∀ k, ∃ r, shJump r = k)
```


## Proposition 25.1 · The transport law.

Applying the shear for n turns and then m turns is the shear for m plus n turns. In particular transport for the opposite number of turns undoes the first transport.

Checked inline · 25. Local systems and a circuit around zero · PDF code p. 137 · EPUB c25.xhtml · [A12.shComposeTurns](A12.lean#L2132)

```lean
theorem shComposeTurns (m n : Int) (p : Int × Int) :
    shTurn m (shTurn n p) = shTurn (m+n) p ∧
    shTurn (-n) (shTurn n p) = p
```


## Exercise 25.2 · The global sections.

Determine the lattice vectors fixed by one turn. Show that those vectors are fixed by every integer number of turns.

Checked inline · 25. Local systems and a circuit around zero · PDF code p. 138 · EPUB c25.xhtml · [A12.shTurnFixed](A12.lean#L2146)

```lean
theorem shTurnFixed (p : Int × Int) :
    (shTurn 1 p = p ↔ p.2 = 0) ∧
    (p.2 = 0 → ∀ n, shTurn n p = p)
```


## Lemma 25.3 · Projecting the orbit.

Every integer y has a lift through the second projection. The second projection is unchanged by the shear. Still, no lift of one is fixed by a single turn.

Checked inline · 25. Local systems and a circuit around zero · PDF code p. 139 · EPUB c25.xhtml · [A12.shLiftFails](A12.lean#L2167)

```lean
theorem shLiftFails :
    (∀ y : Int, ∃ p : Int × Int, p.2 = y) ∧
    (∀ n p, (shTurn n p).2 = p.2) ∧
    ¬ ∃ p : Int × Int, p.2 = 1 ∧ shTurn 1 p = p
```

- Checked inside [A12.shLiftFails / e](A12.lean#L2173) · `:= (shTurnFixed p).1.mp k`

## Exercise 25.4 · The connecting obstruction.

Lift a quotient value y by choosing any first coordinate x. Measure the difference in the first coordinate after one circuit. Show it is independent of x and identify the resulting map on quotient values.

Checked inline · 25. Local systems and a circuit around zero · PDF code p. 139 · EPUB c25.xhtml · [A12.shDefect](A12.lean#L2183)

```lean
theorem shDefect (x x' y : Int) :
    (shTurn 1 (x,y)).1 - x = y ∧
    (shTurn 1 (x',y)).1 - x' = (shTurn 1 (x,y)).1 - x
```


## Lemma 26.1 · Two shifts.

For any integer-indexed dimension profile, shifting first by d and then by e gives the profile shifted by d plus e.

Checked inline · 26. What a complex remembers · PDF code p. 142 · EPUB c26.xhtml · [A12.shShiftLaw](A12.lean#L2214)

```lean
theorem shShiftLaw (p : Int → Nat) (d e : Int) :
    shShift (shShift p d) e = shShift p (d+e)
```


## Exercise 26.2 · A moving degree.

A profile has value one at degree a and zero elsewhere. Determine exactly which degree has value one after shifting by d.

Checked inline · 26. What a complex remembers · PDF code p. 143 · EPUB c26.xhtml · [A12.shShiftPoint](A12.lean#L2227)

```lean
theorem shShiftPoint (a d i : Int) :
    shShift (fun j => if j = a then 1 else 0) d i = 1 ↔
      i = a-d
```


## Proposition 26.3 · Vanishing of the cone square.

Suppose l times k and j times h vanish, and l times u equals v times h. The two cone steps with coefficients (k,h,u) and (l,j,v) then compose to zero.

Checked inline · 26. What a complex remembers · PDF code p. 145 · EPUB c26.xhtml · [A12.shConeSquare](A12.lean#L2251)

```lean
theorem shConeSquare (k l h j u v : Int) (p : Int × Int)
    (bk : l*k = 0) (ah : j*h = 0) (map : l*u = v*h) :
    shConeStep l j v (shConeStep k h u p) = (0,0)
```


## Exercise 26.4 · Trying the other sign.

Keep both differentials positive in the definition of the cone. Take k and j zero and l, h, u, v all one. Check that the original hypotheses hold and the new square on (0,1) has first entry two.

Checked inline · 26. What a complex remembers · PDF code p. 145 · EPUB c26.xhtml · [A12.shConeWrongSign](A12.lean#L2265)

```lean
theorem shConeWrongSign :
    let step := fun (k h u : Int) (p : Int × Int) =>
      (k*p.1 + u*p.2,h*p.2)
    (1: Int)*0 = 0 ∧ (0: Int)*1 = 0 ∧ (1: Int)*1 = 1*1 ∧
    step 1 0 1 (step 0 1 1 (0,1)) = (2,0)
```


## Lemma 27.1 · Eliminating the contractible pair.

Take input (x,x+y), then subtract the first output from the second. The new output is (y,(1−m)x).

Checked inline · 27. Deriving global sections · PDF code p. 149 · EPUB c27.xhtml · [A12.shEliminate](A12.lean#L2306)

```lean
theorem shEliminate (m x y : Int) :
    let p := shCoverMap m (x,x+y)
    (p.1,p.2-p.1) = (y,(1-m)*x)
```


## Exercise 27.2 · Lifting an overlap pair.

Given two integers a and b, find a criterion for (a,b) to lie in the image of the cover map.

Checked inline · 27. Deriving global sections · PDF code p. 150 · EPUB c27.xhtml · [A12.shImage](A12.lean#L2319)

```lean
theorem shImage (m a b : Int) :
    (∃ p, shCoverMap m p = (a,b)) ↔
    ∃ x, b-a = (1-m)*x
```


## Proposition 27.3 · A torsion obstruction.

For sign monodromy on the integer lattice the pair (0,1) is outside the image but twice that pair is in the image.

Checked inline · 27. Deriving global sections · PDF code p. 150 · EPUB c27.xhtml · [A12.shSignTorsion](A12.lean#L2341)

```lean
theorem shSignTorsion :
    (¬ ∃ p, shCoverMap (-1) p = (0,1)) ∧
    (∃ p, shCoverMap (-1) p = (0,2))
```


## Exercise 27.4 · Cancellation by ranks.

For a two-term complex with term dimensions a and b and differential of rank r, let k and c be the kernel and cokernel dimensions. Assuming the two rank formulas, show that the alternating difference k minus c agrees with a minus b as an integer.

Checked inline · 27. Deriving global sections · PDF code p. 151 · EPUB c27.xhtml · [A12.shEulerTwo](A12.lean#L2357)

```lean
theorem shEulerTwo (a b r k c : Nat) (h : a = k+r)
    (l : b = c+r) : (k : Int) - c = (a : Int) - b
```


## Lemma 28.1 · The two profiles.

In a smooth complex ball of dimension n, encode the ordinary and supported cohomology just computed by their rank profiles. After shifting by d their nonzero degrees are minus d and twice n minus d respectively.

Checked inline · 28. A stalk and a costalk at the same point · PDF code p. 155 · EPUB c28.xhtml · [A12.shDegrees](A12.lean#L2399)

```lean
theorem shDegrees (n d i : Int) :
    (shBallStalk d i = 1 ↔ i = -d) ∧
    (shBallCostalk n d i = 1 ↔ i = 2*n-d)
```


## Exercise 28.2 · Centering the two profiles.

Find the unique shift making those two degrees negatives of one another.

Checked inline · 28. A stalk and a costalk at the same point · PDF code p. 155 · EPUB c28.xhtml · [A12.shCenterDegrees](A12.lean#L2414)

```lean
theorem shCenterDegrees (n d : Int) :
    -d + (2*n-d) = 0 ↔ d = n
```


## Proposition 28.3 · Pointwise reflection.

Shift by the complex dimension n. The costalk dimension at degree i equals the stalk dimension at degree minus i.

Checked inline · 28. A stalk and a costalk at the same point · PDF code p. 156 · EPUB c28.xhtml · [A12.shBallReflection](A12.lean#L2425)

```lean
theorem shBallReflection (n i : Int) :
    shBallCostalk n n i = shBallStalk n (-i)
```


## Exercise 28.4 · Distinguishing two extensions.

On a punctured disk start with Q. Over the missing point compare the zero stalk of extension by zero with the stalk of Rj star. Encode the punctured disk groups by the sum of the degree-zero and degree-one indicators. Show that this sum differs from zero but its alternating sum vanishes.

Checked inline · 28. A stalk and a costalk at the same point · PDF code p. 156 · EPUB c28.xhtml · [A12.shPunctureTest](A12.lean#L2437)

```lean
theorem shPunctureTest :
    let p := fun i => shConcentrated 0 i + shConcentrated 1 i
    p 0 ≠ 0 ∧ (p 0 : Int) - p 1 = 0
```


## Theorem 29.1 · The fiber identification.

Forgetting the fixed base coordinate and reinserting it are inverse maps between these two fibers.

Checked inline · 29. Correspondences in six operations · PDF code p. 161 · EPUB c29.xhtml · [A12.shBaseChange](A12.lean#L2488)

```lean
theorem shBaseChange {A B C : Type} (f : A → C) (g : B → C)
    (b : B) :
    (∀ p, shForgetBase (shAddBase f g b p) = p) ∧
    (∀ p, shAddBase f g b (shForgetBase p) = p)
```


## Exercise 29.2 · A pulled back weight.

On a fiber of f over c, prove that a weight w pulled back from C takes the constant value w(c).

Checked inline · 29. Correspondences in six operations · PDF code p. 161 · EPUB c29.xhtml · [A12.shFiberWeight](A12.lean#L2505)

```lean
theorem shFiberWeight {A C V : Type} (f : A → C) (c : C)
    (w : C → V) (x : ShOver f c) : w (f x.val) = w c
```


## Proposition 29.3 · A finite projection formula.

Multiplying each weight on a list by the same integer c multiplies the sum by c.

Checked inline · 29. Correspondences in six operations · PDF code p. 162 · EPUB c29.xhtml · [A12.shProjection](A12.lean#L2523)

```lean
theorem shProjection {A : Type} (xs : List A) (w : A → Int)
    (c : Int) :
    shSum xs (fun x => w x * c) = shSum xs w * c
```


## Exercise 29.4 · Interchanging two finite fibers.

Take integer weights on two Boolean indices. Prove equality of the two orders of summation without any symmetry assumption on the weights.

Checked inline · 29. Correspondences in six operations · PDF code p. 162 · EPUB c29.xhtml · [A12.shSumSwap](A12.lean#L2538)

```lean
theorem shSumSwap (w : Bool → Bool → Int) :
    let xs := [false,true]
    shSum xs (fun x => shSum xs (w x)) =
      shSum xs (fun y => shSum xs (fun x => w x y))
```


## Lemma 30.1 · Numerical biduality.

Dualizing a profile twice recovers it.

Checked inline · 30. Duality exchanges the two tests · PDF code p. 165 · EPUB c30.xhtml · [A12.shTwice](A12.lean#L2581)

```lean
theorem shTwice (p : ShData) : shDual (shDual p) = p
```


## Exercise 30.2 · Sliding a shift through duality.

Show that the dual of a shifted profile is the oppositely shifted dual profile.

Checked inline · 30. Duality exchanges the two tests · PDF code p. 165 · EPUB c30.xhtml · [A12.shDualShift](A12.lean#L2592)

```lean
theorem shDualShift (p : ShData) (d : Int) :
    shDual (shMove p d) = shMove (shDual p) (-d)
```


## Proposition 30.3 · A smooth normalized profile.

For a smooth complex ball of dimension n with the constant sheaf shifted by n, the point profile is self-dual.

Checked inline · 30. Duality exchanges the two tests · PDF code p. 166 · EPUB c30.xhtml · [A12.shSmoothDual](A12.lean#L2606)

```lean
theorem shSmoothDual (n : Int) :
    let p : ShData := ⟨shBallStalk n,shBallCostalk n n⟩
    shDual p = p
```


## Exercise 30.4 · A pairing on the local system.

Let a generator of the fundamental group act by a scalar m on a rational line. A nonzero invariant bilinear form forces m squared to equal one. Verify the corresponding criterion for an integer scalar and a nonzero integer pairing coefficient c.

Checked inline · 30. Duality exchanges the two tests · PDF code p. 167 · EPUB c30.xhtml · [A12.shScalarPair](A12.lean#L2626)

```lean
theorem shScalarPair (m c : Int) (h : c ≠ 0) :
    c*(m*m) = c ↔ m = 1 ∨ m = -1
```

- Checked inside [A12.shScalarPair / q](A12.lean#L2630) · `: m*m = 1`
- Checked inside [A12.shScalarPair / k](A12.lean#L2633) · `: (m-1)*(m+1) = 0`

## Proposition 31.1 · Folding degrees by parity.

If a pair stores the even and odd totals, form a product pair by collecting equal parities in the first entry and opposite parities in the second. The Euler number of the product is the product of Euler numbers.

Checked inline · 31. From a sheaf to a function · PDF code p. 171 · EPUB c31.xhtml · [A12.shEulerProduct](A12.lean#L2671)

```lean
theorem shEulerProduct (p q : Int × Int) :
    shEuler (shTensorParity p q) = shEuler p * shEuler q
```


## Exercise 31.2 · An invisible change.

Show that adding r in each parity leaves the Euler number fixed and that this operation accounts for every pair of integer profiles with equal Euler number.

Checked inline · 31. From a sheaf to a function · PDF code p. 172 · EPUB c31.xhtml · [A12.shEulerLoss](A12.lean#L2683)

```lean
theorem shEulerLoss (p q : Int × Int) :
    shEuler p = shEuler q ↔
    ∃ r, q.1 = p.1+r ∧ q.2 = p.2+r
```


## Lemma 31.3 · Removing the forbidden lines.

Encode the total as q plus one. The two remainders are q and q minus one, and at q equal to one the pair is the coefficient vector of the identity.

Checked inline · 31. From a sheaf to a function · PDF code p. 173 · EPUB c31.xhtml · [A12.shRankOne](A12.lean#L2703)

```lean
theorem shRankOne (q : Int) :
    let cut := fun z : Int => (z+1-1,z+1-2)
    cut q = (q,q-1) ∧ cut 1 = (1,0)
```


## Exercise 31.4 · A lost parameter.

Compare the polynomials 1 plus q and 2. Determine all integer specializations at which they agree, and explain the consequence for Euler functions.

Checked inline · 31. From a sheaf to a function · PDF code p. 173 · EPUB c31.xhtml · [A12.shSpecialize](A12.lean#L2718)

```lean
theorem shSpecialize (q : Int) : 1+q = 2 ↔ q = 1
```


## Lemma 32.1 · Reflecting one inequality.

The support test on the dual profile is equivalent to the cosupport test on the given profile.

Checked inline · 32. Support and the perverse heart · PDF code p. 176 · EPUB c32.xhtml · [A12.shReflectBound](A12.lean#L2757)

```lean
theorem shReflectBound (s : Int) (p : ShData) :
    ShUpper s (shDual p) ↔ ShLower s p
```

- Checked inside [A12.shReflectBound / k](A12.lean#L2761) · `:= h (-i) (by simpa [shDual] using e)`
- Checked inside [A12.shReflectBound / k](A12.lean#L2764) · `:= h (-i) e`

## Proposition 32.2 · Self-duality of the conditions.

Both bounds hold for a profile exactly when they hold for its dual.

Checked inline · 32. Support and the perverse heart · PDF code p. 177 · EPUB c32.xhtml · [A12.shPerverseDual](A12.lean#L2774)

```lean
theorem shPerverseDual (s : Int) (p : ShData) :
    ShPerverse s (shDual p) ↔ ShPerverse s p
```

- Checked inside [A12.shPerverseDual / k](A12.lean#L2777) · `:= shReflectBound s (shDual p)`

## Exercise 32.3 · Finding the shift from vanishing.

In the single-rank smooth profile, prove directly that the perverse tests in dimension d force the shift e to be d.

Checked inline · 32. Support and the perverse heart · PDF code p. 178 · EPUB c32.xhtml · [A12.shForceShift](A12.lean#L2791)

```lean
theorem shForceShift (d e : Int)
    (h : ShPerverse d ⟨shBallStalk e,shBallCostalk d e⟩) :
    e = d
```

- Checked inside [A12.shForceShift / u](A12.lean#L2794) · `:= h.1 (-e) (by change shBallStalk e (-e) ≠ 0 rw [((shDegrees d e (-e)).1).mpr rfl] decide)`
- Checked inside [A12.shForceShift / l](A12.lean#L2798) · `:= h.2 (2*d-e) (by change shBallCostalk d e (2*d-e) ≠ 0 rw [((shDegrees d e (2*d-e)).2).mpr rfl] decide)`

## Exercise 32.4 · Restriction to a smaller stratum.

A smooth stratum of dimension s lies inside a smooth d-fold, with s at most d. Test the two degrees of the normalized constant sheaf against s. When are both inequalities strict?

Checked inline · 32. Support and the perverse heart · PDF code p. 178 · EPUB c32.xhtml · [A12.shSmoothBounds](A12.lean#L2811)

```lean
theorem shSmoothBounds (s d : Int) (h : s ≤ d) :
    (-d ≤ -s ∧ s ≤ 2*d-d) ∧
    ((-d < -s ∧ s < 2*d-d) ↔ s < d)
```


## Lemma 33.1 · The image of the composite.

If f is onto and g can be composed after it, a point is in the image of the composite exactly when it is in the image of g.

Checked inline · 33. Extending through a boundary · PDF code p. 181 · EPUB c33.xhtml · [A12.shImageFactor](A12.lean#L2848)

```lean
theorem shImageFactor {A B C : Type} (f : A → B) (g : B → C)
    (h : ShOnto f) (c : C) :
    (∃ a, g (f a) = c) ↔ ∃ b, g b = c
```


## Exercise 33.2 · Uniqueness of the comparison.

If g embeds B in C and two maps to B agree after composition with g, prove that they agree. How does this enter an image argument?

Checked inline · 33. Extending through a boundary · PDF code p. 182 · EPUB c33.xhtml · [A12.shImageUnique](A12.lean#L2865)

```lean
theorem shImageUnique {A B C : Type} (g : B → C) (h : ShEmb g)
    (f k : A → B) (e : g ∘ f = g ∘ k) : f = k
```


## Proposition 33.3 · The strict test is dual.

Strict bounds for a point profile imply the strict bounds for its dual.

Checked inline · 33. Extending through a boundary · PDF code p. 184 · EPUB c33.xhtml · [A12.shStrictDual](A12.lean#L2889)

```lean
theorem shStrictDual (s : Int) (p : ShData) (h : ShStrict s p) :
    ShStrict s (shDual p)
```

- Checked inside [A12.shStrictDual / k](A12.lean#L2893) · `:= h.2 (-i) e`
- Checked inside [A12.shStrictDual / k](A12.lean#L2896) · `:= h.1 (-i) e`

## Exercise 33.4 · The extra zero.

On a zero-dimensional boundary show that adding one stalk generator in degree zero to any profile prevents strictness, regardless of its costalk.

Checked inline · 33. Extending through a boundary · PDF code p. 184 · EPUB c33.xhtml · [A12.shExtraZero](A12.lean#L2906)

```lean
theorem shExtraZero (p : ShData) :
    ¬ ShStrict 0 ⟨fun i => p.stalk i + shConcentrated 0 i,
      p.costalk⟩
```

- Checked inside [A12.shExtraZero / k](A12.lean#L2910) · `:= h.1 0 (by simp [shConcentrated])`

## Proposition 34.1 · The support budget.

If a fiber cohomology degree j is at most twice r and the numerical slack is nonnegative, the shifted degree passes the support bound. It passes strictly if the slack is positive.

Checked inline · 34. How small must a resolution be? · PDF code p. 187 · EPUB c34.xhtml · [A12.shBudget](A12.lean#L2940)

```lean
theorem shBudget (n s r j : Int) (u : j ≤ 2*r)
    (h : 0 ≤ shSlack n s r) :
    j-n ≤ -s ∧ (0 < shSlack n s r → j-n < -s)
```


## Exercise 34.2 · Recovering the geometric inequality.

Assume that the top fiber degree really occurs. Show that its shifted support test is equivalent to semismallness on this stratum, and that attaining equality detects zero slack.

Checked inline · 34. How small must a resolution be? · PDF code p. 188 · EPUB c34.xhtml · [A12.shBudgetConverse](A12.lean#L2953)

```lean
theorem shBudgetConverse (n s r : Int) :
    (2*r-n ≤ -s ↔ 0 ≤ shSlack n s r) ∧
    (2*r-n = -s ↔ shSlack n s r = 0)
```


## Lemma 34.3 · Detecting relevance by a product.

The deficit of the dimension s plus r plus r from n is the slack. The stratum is relevant precisely when that dimension equals n.

Checked inline · 34. How small must a resolution be? · PDF code p. 189 · EPUB c34.xhtml · [A12.shFiberPair](A12.lean#L2969)

```lean
theorem shFiberPair (n s r : Int) :
    n-(s+r+r) = shSlack n s r ∧
    (s+r+r = n ↔ shSlack n s r = 0)
```


## Exercise 34.4 · A blowup at a point.

Blow up the origin of complex affine n-space, with n positive. Its exceptional fiber parametrizes lines through the origin and thus has dimension n minus one. Determine when the inequality is weak and when it is strict.

Checked inline · 34. How small must a resolution be? · PDF code p. 189 · EPUB c34.xhtml · [A12.shBlowup](A12.lean#L2982)

```lean
theorem shBlowup (n : Int) (h : 1 ≤ n) :
    (0 ≤ shSlack n 0 (n-1) ↔ n ≤ 2) ∧
    (0 < shSlack n 0 (n-1) ↔ n = 1)
```


## Lemma 35.1 · Legal subtraction.

A nonnegative missing contribution exists exactly when the known contribution is at most the total. In that case the missing contribution is unique and equals the ordinary natural-number difference.

Checked inline · 35. What the decomposition theorem supplies · PDF code p. 193 · EPUB c35.xhtml · [A12.shRemainder](A12.lean#L3017)

```lean
theorem shRemainder (total known : Nat) :
    ((∃ extra, ShBalance total known extra) ↔ known ≤ total) ∧
    (∀ extra, ShBalance total known extra →
      extra = total-known)
```


## Exercise 35.2 · The special stalk of a blowup.

In degrees minus two and zero, the normalized total stalk at the blown-up point has ranks (1,1). The smooth base contribution has ranks (1,0). Determine the missing pair under a direct sum decomposition.

Checked inline · 35. What the decomposition theorem supplies · PDF code p. 194 · EPUB c35.xhtml · [A12.shSurfaceExtra](A12.lean#L3038)

```lean
theorem shSurfaceExtra (a b : Nat) :
    (ShBalance 1 1 a ∧ ShBalance 1 0 b) ↔ (a,b) = (0,1)
```


## Proposition 35.3 · Two eigenlines.

In integer coordinates exchange fixes the sum vector and negates the difference vector. Twice any pair is the sum coefficient times the sum vector plus the difference coefficient times the difference vector, where the coefficients are the sum and difference of the input entries.

Checked inline · 35. What the decomposition theorem supplies · PDF code p. 195 · EPUB c35.xhtml · [A12.shSwapLines](A12.lean#L3053)

```lean
theorem shSwapLines (a b : Int) :
    Prod.swap ((1,1) : Int × Int) = (1,1) ∧
    Prod.swap ((1,-1) : Int × Int) = (-1,1) ∧
    (a+b+(a-b),a+b-(a-b)) = (2*a,2*b)
```


## Exercise 35.4 · A coefficient warning.

Is the first coordinate vector an integral combination of the two generators? Identify the obstruction.

Checked inline · 35. What the decomposition theorem supplies · PDF code p. 195 · EPUB c35.xhtml · [A12.shNoHalf](A12.lean#L3068)

```lean
theorem shNoHalf : ¬ ∃ x y : Int, x+y = 1 ∧ x-y = 0
```


## Lemma 36.1 · The image lies in the cone.

The determinant vanishes on both chart parametrizations.

Checked inline · 36. A threefold with two small resolutions · PDF code p. 198 · EPUB c36.xhtml · [A12.shRankOneCharts](A12.lean#L3102)

```lean
theorem shRankOneCharts (t x y : Int) :
    shDet (shNorth t x y) = 0 ∧ shDet (shSouth t x y) = 0
```


## Exercise 36.2 · Gluing the chart formulas.

With integer parameters satisfying ut = 1, evaluate the second chart at tx and ty and compare with the first. State which part of the complex geometry this calculation checks.

Checked inline · 36. A threefold with two small resolutions · PDF code p. 198 · EPUB c36.xhtml · [A12.shChartChange](A12.lean#L3114)

```lean
theorem shChartChange (u t x y : Int) (h : u*t = 1) :
    shSouth u (t*x) (t*y) = shNorth t x y
```


## Proposition 36.3 · Strictness of the two-generator stalk.

Suppose a stalk profile vanishes outside degrees minus three and minus one, with costalk given by reflection. Then the strict boundary test at a point holds.

Checked inline · 36. A threefold with two small resolutions · PDF code p. 199 · EPUB c36.xhtml · [A12.shConeStrict](A12.lean#L3128)

```lean
theorem shConeStrict (p : ShData)
    (h : ∀ i, p.stalk i ≠ 0 → i = -3 ∨ i = -1)
    (e : ∀ i, p.costalk i = p.stalk (-i)) : ShStrict 0 p
```

- Checked inside [A12.shConeStrict / r](A12.lean#L3133) · `:= h i k`
- Checked inside [A12.shConeStrict / r](A12.lean#L3137) · `:= h (-i) k`

## Exercise 36.4 · General rectangular rank one.

For maps from a source of dimension a to a target of dimension b, the image-line incidence space has dimension a plus b minus one. Over zero the fiber has dimension b minus one. Assuming both dimensions positive, determine precisely when the strict inequality holds and when it becomes equality.

Checked inline · 36. A threefold with two small resolutions · PDF code p. 200 · EPUB c36.xhtml · [A12.shRectangular](A12.lean#L3147)

```lean
theorem shRectangular (a b : Int) :
    (0 < shSlack (a+b-1) 0 (b-1) ↔ b ≤ a) ∧
    (shSlack (a+b-1) 0 (b-1) = 0 ↔ b = a+1)
```


## Lemma 37.1 · Normal forms for even monomials.

Every pair of natural exponents with even sum is uniquely of the form (2a+r,2b+r), with r zero or one.

Checked inline · 37. The exceptional curve of a surface · PDF code p. 203 · EPUB c37.xhtml · [A12.shEvenPowers](A12.lean#L3171)

```lean
theorem shEvenPowers (m n : Nat) (h : (m+n)%2 = 0) :
    ∃ a b r : Nat, r ≤ 1 ∧ m = 2*a+r ∧ n = 2*b+r ∧
      ∀ c d s : Nat, s ≤ 1 → m = 2*c+s → n = 2*d+s →
        a = c ∧ b = d ∧ r = s
```


## Proposition 37.2 · The integral form.

The integer map given by multiplication by minus two is injective. Its image consists of the even integers.

Checked inline · 37. The exceptional curve of a surface · PDF code p. 204 · EPUB c37.xhtml · [A12.shFormImage](A12.lean#L3191)

```lean
theorem shFormImage (x y z : Int) :
    (-2*x = -2*y → x = y) ∧
    ((∃ a : Int, -2*a = z) ↔ ∃ b : Int, z = 2*b)
```


## Exercise 37.3 · Integral idempotent obstruction.

Can any integer rescaling of the exceptional generator yield pairing one with the original generator? Can two independent integer rescalings of the two inputs do so?

Checked inline · 37. The exceptional curve of a surface · PDF code p. 205 · EPUB c37.xhtml · [A12.shNoIntegralDual](A12.lean#L3208)

```lean
theorem shNoIntegralDual (a b : Int) :
    -2*a ≠ 1 ∧ (-2*a)*b ≠ 1
```


## Exercise 37.4 · Reduction of the form.

Use Boolean exclusive or for addition in the field of two elements. Model the reduced coefficient by adding the unit to itself. Show the resulting pairing vanishes for every pair, while the space still contains a nonzero vector.

Checked inline · 37. The exceptional curve of a surface · PDF code p. 205 · EPUB c37.xhtml · [A12.shReducedForm](A12.lean#L3220)

```lean
theorem shReducedForm :
    (∀ a b : Bool, ((xor true true) && a && b) = false) ∧
    (∃ a : Bool, a ≠ false)
```


## Proposition 38.1 · Removing the record.

A gallery record with first line d exists exactly when that line lies in both specified planes.

Checked inline · 38. Recording every intermediate flag · PDF code p. 209 · EPUB c38.xhtml · [A12.shGalleryExists](A12.lean#L3257)

```lean
theorem shGalleryExists {L P : Type} (inc : L → P → Prop)
    (e p : P) (d : L) :
    (∃ r : ShGallery inc e p, shGalleryLine r = d) ↔
    inc d e ∧ inc d p
```


## Exercise 38.2 · No hidden choices.

Show that the first line determines the gallery record uniquely.

Checked inline · 38. Recording every intermediate flag · PDF code p. 210 · EPUB c38.xhtml · [A12.shGalleryInjective](A12.lean#L3279)

```lean
theorem shGalleryInjective {L P : Type} {inc : L → P → Prop}
    {e p : P} (r k : ShGallery inc e p)
    (h : shGalleryLine r = shGalleryLine k) : r = k
```


## Lemma 38.3 · The relevant curve.

In this dimension-three example the curve with a one-dimensional fiber has zero slack. The zero-dimensional fibers away from the curve have positive slack on every stratum of dimension less than three.

Checked inline · 38. Recording every intermediate flag · PDF code p. 210 · EPUB c38.xhtml · [A12.shGallerySlack](A12.lean#L3301)

```lean
theorem shGallerySlack (s : Int) (h : s < 3) :
    shSlack 3 1 1 = 0 ∧ 0 < shSlack 3 s 0
```


## Exercise 38.4 · The count that sees the extra summand.

Over a field of q elements the three-letter gallery has (q plus one) cubed choices. The number of endpoints is (q squared plus q plus one) times (q plus one). Express the surplus in terms of the exceptional curve.

Checked inline · 38. Recording every intermediate flag · PDF code p. 211 · EPUB c38.xhtml · [A12.shGalleryCount](A12.lean#L3314)

```lean
theorem shGalleryCount (q : Nat) :
    (q+1)^3 = (q*q+q+1)*(q+1) + q*(q+1)
```


## Lemma 39.1 · The closed relation.

Multiplying the pair (1,1) by itself gives (1+q,1+q).

Checked inline · 39. The geometric Hecke category · PDF code p. 215 · EPUB c39.xhtml · [A12.shClosedSquare](A12.lean#L3352)

```lean
theorem shClosedSquare (q : Int) :
    shHeckeMul q (1,1) (1,1) = (1+q,1+q)
```


## Exercise 39.2 · Arbitrary coefficients.

Multiply (a,b) by (1,1). Explain why the result has identical components.

Checked inline · 39. The geometric Hecke category · PDF code p. 215 · EPUB c39.xhtml · [A12.shClosedStep](A12.lean#L3364)

```lean
theorem shClosedStep (q a b : Int) :
    shHeckeMul q (a,b) (1,1) = (a+q*b,a+q*b)
```


## Proposition 39.3 · The normalization factor.

On substituting q = v squared and clearing the two inverse powers of v in the doubled step, the coefficient 1 plus q equals v times the sum of v and its inverse. Verify the cleared equation assuming a specified inverse u.

Checked inline · 39. The geometric Hecke category · PDF code p. 216 · EPUB c39.xhtml · [A12.shCleared](A12.lean#L3376)

```lean
theorem shCleared (v u : Int) (h : v*u = 1) :
    1+v*v = v*(v+u)
```


## Exercise 39.4 · Why parity matters.

Model a connecting map by a function preserving a specified zero. Suppose every source element is zero unless its degree has parity p, while the target in the next degree vanishes when the source degree has parity p. Prove the map is zero.

Checked inline · 39. The geometric Hecke category · PDF code p. 217 · EPUB c39.xhtml · [A12.shParityKills](A12.lean#L3388)

```lean
theorem shParityKills {A B : Type} (f : A → B) (a : A) (b : B)
    (h : f a = b) (p : Prop) (l : ¬p → ∀ x, x = a)
    (r : p → ∀ y, y = b) (x : A) : f x = b
```


## Theorem 40.1 · The degree budget.

The strict support test on the candidate degree indexed by j is equivalent to the bound 2j at most d minus l minus one. In the H basis the corresponding exponent is then negative.

Checked inline · 40. Reading a Kazhdan–Lusztig polynomial · PDF code p. 220 · EPUB c40.xhtml · [A12.shKLBound](A12.lean#L3422)

```lean
theorem shKLBound (d l j : Int) :
    (shICDegree d j < -l ↔ 2*j ≤ d-l-1) ∧
    (2*j ≤ d-l-1 → shICDegree d j+l < 0)
```


## Exercise 40.2 · Near the top.

Suppose the length drop is one or two. Show that only the constant term can occur among nonnegative j satisfying the strict bound. What changes at a drop of three?

Checked inline · 40. Reading a Kazhdan–Lusztig polynomial · PDF code p. 221 · EPUB c40.xhtml · [A12.shNearTop](A12.lean#L3435)

```lean
theorem shNearTop (d l j : Int) (u : 0 ≤ j) :
    (d-l ≤ 2 → shICDegree d j < -l → j = 0) ∧
    (d-l = 3 → (shICDegree d j < -l ↔ j = 0 ∨ j = 1))
```


## Lemma 40.3 · No collisions.

At a fixed normalization d two candidate degrees coincide exactly when their indices coincide. Conversely an integer i at least minus d with i plus d even has such an index.

Checked inline · 40. Reading a Kazhdan–Lusztig polynomial · PDF code p. 221 · EPUB c40.xhtml · [A12.shKLRecover](A12.lean#L3448)

```lean
theorem shKLRecover (d j k i : Int) :
    (shICDegree d j = shICDegree d k ↔ j = k) ∧
    (-d ≤ i → (i+d)%2 = 0 →
      ∃ a : Int, 0 ≤ a ∧ shICDegree d a = i)
```


## Exercise 40.4 · The shifted subtraction.

Let r be the candidate multiplicity in degree minus one of the top IC on the exceptional curve. The total multiplicity there is one, and the smaller support contributes one. Determine r. Compare this with a small resolution where the same total occurs without a smaller summand.

Checked inline · 40. Reading a Kazhdan–Lusztig polynomial · PDF code p. 222 · EPUB c40.xhtml · [A12.shTwoReadings](A12.lean#L3468)

```lean
theorem shTwoReadings (r t : Nat)
    (a : ShBalance 1 1 r) (b : ShBalance 1 0 t) :
    r = 0 ∧ t = 1
```


## Lemma 41.1 · When the choice can vary.

Encode equality L = E₁ by a Boolean p, and equality R = E₃ by a Boolean q. The dimension of the sum is then one or two, while the dimension of the intersection is three or two. Show that there is strict room around dimension two exactly when both equalities hold.

Checked inline · 41. A linear term at the flag 3412 · PDF code p. 225 · EPUB c41.xhtml · [A12.shAuxPlane](A12.lean#L3500)

```lean
theorem shAuxPlane (p q : Bool) :
    let lo : Nat := if p then 1 else 2
    let hi : Nat := if q then 3 else 2
    (lo < 2 ∧ 2 < hi) ↔ (p = true ∧ q = true)
```


## Exercise 41.2 · Testing both cells.

On the exceptional curve check the smallness deficit separately for its two cells and identify the two polynomial indices contributing to the stalk.

Checked inline · 41. A linear term at the flag 3412 · PDF code p. 226 · EPUB c41.xhtml · [A12.shExceptionalCurve](A12.lean#L3513)

```lean
theorem shExceptionalCurve :
    shSlack 4 0 1 = 2 ∧ shSlack 4 1 1 = 1 ∧
    shICDegree 4 0 = -4 ∧ shICDegree 4 1 = -2
```


## Proposition 41.3 · Eliminating the column coefficients.

With c already zero, the second and third entries of the proposed combination vanish. The negative of its fourth entry equals the determinant after the coordinate change.

Checked inline · 41. A linear term at the flag 3412 · PDF code p. 227 · EPUB c41.xhtml · [A12.shLocalEquation](A12.lean#L3532)

```lean
theorem shLocalEquation (a b d e f : Int) :
    a + (-a) = 0 ∧ b+(-a)*d+(a*d-b) = 0 ∧
    -((-a)*e+(a*d-b)*f) = shDet ((a,-f),(b-a*d,e))
```


## Exercise 41.4 · A reversible coordinate change.

Check that replacing b by b minus ad leaves a polynomial inverse. Then determine the old b coordinate at a point with a and the new coordinate both zero.

Checked inline · 41. A linear term at the flag 3412 · PDF code p. 227 · EPUB c41.xhtml · [A12.shChartInverse](A12.lean#L3545)

```lean
theorem shChartInverse (a b d u : Int) :
    b-a*d+a*d = b ∧ u+a*d-a*d = u ∧
    (a = 0 → b-a*d = 0 → b = 0)
```


## Lemma 42.1 · Testing for a retract.

Suppose a map f from A to B factors the identity on a set V through maps from V to A and from B to V. If f is constant then all elements of V are equal.

Checked inline · 42. What changes after reduction? · PDF code p. 230 · EPUB c42.xhtml · [A12.shRetract](A12.lean#L3570)

```lean
theorem shRetract {A B V : Type} (f : A → B)
    (u : V → A) (r : B → V)
    (h : ∀ x, r (f (u x)) = x) (k : ∀ a b, f a = f b)
    (x y : V) : x = y
```


## Exercise 42.2 · An impossible splitting.

Model both one-dimensional spaces over the field of two elements by Booleans. Prove that no pair of functions can exhibit the identity of that field as a retract through the zero map.

Checked inline · 42. What changes after reduction? · PDF code p. 231 · EPUB c42.xhtml · [A12.shNoRetraction](A12.lean#L3584)

```lean
theorem shNoRetraction :
    ¬ ∃ u r : Bool → Bool,
      ∀ x, r ((fun _ : Bool => false) (u x)) = x
```

- Checked inside [A12.shNoRetraction / k](A12.lean#L3588) · `:= shRetract (fun _ : Bool => false) u r h (fun _ _ => rfl) false true`

## Proposition 42.3 · A point correction preserves parity.

For any integer cohomological degree i and stratum dimension s, passing from exceptional restriction on the stratum to its point degrees by adding 2s preserves parity. A subsequent shift by one reverses it.

Checked inline · 42. What changes after reduction? · PDF code p. 232 · EPUB c42.xhtml · [A12.shParityAtPoint](A12.lean#L3604)

```lean
theorem shParityAtPoint (i s : Int) :
    (i+2*s)%2 = i%2 ∧ (i+2*s-1)%2 = 1-i%2
```


## Exercise 42.4 · Perversity allows the extra degree.

Suppose a stalk is supported in degrees minus two and zero and a costalk in degrees zero and two. Assume the stalk has a nonzero degree-zero group. Verify the perverse tests at a point and the failure of the strict test.

Checked inline · 42. What changes after reduction? · PDF code p. 233 · EPUB c42.xhtml · [A12.shWeakOnly](A12.lean#L3615)

```lean
theorem shWeakOnly (p : ShData)
    (h : ∀ i, p.stalk i ≠ 0 → i = -2 ∨ i = 0)
    (k : ∀ i, p.costalk i ≠ 0 → i = 0 ∨ i = 2)
    (e : p.stalk 0 ≠ 0) :
    ShPerverse 0 p ∧ ¬ ShStrict 0 p
```

- Checked inside [A12.shWeakOnly / a](A12.lean#L3622) · `:= h i z`
- Checked inside [A12.shWeakOnly / a](A12.lean#L3625) · `:= k i z`
- Checked inside [A12.shWeakOnly / u](A12.lean#L3628) · `:= a.1 0 e`

## Theorem 43.1 · Recovering a column.

For every list of lengths, the kernel count at j+1 equals the count at j plus the height of column j+1.

Checked inline · 43. Reading a nilpotent matrix through its kernels · PDF code p. 237 · EPUB c43.xhtml · [A12.sprColumn](A12.lean#L3664)

```lean
theorem sprColumn (rs : List Nat) (j : Nat) :
    sprKernel rs (j+1) = sprKernel rs j + sprHeight rs j
```


## Exercise 43.2 · The second difference.

Show that the sequence of new contributions is weakly decreasing. What exactly does the difference of two successive contributions count?

Checked inline · 43. Reading a nilpotent matrix through its kernels · PDF code p. 237 · EPUB c43.xhtml · [A12.sprColumnOrder](A12.lean#L3679)

```lean
theorem sprColumnOrder (rs : List Nat) (j : Nat) :
    sprHeight rs (j+1) ≤ sprHeight rs j
```


## Example 43.3 · A seven-dimensional orbit.

Verify that the partition with rows four, two and one has kernel dimensions three, five, six and seven at exponents one through four.

Checked inline · 43. Reading a nilpotent matrix through its kernels · PDF code p. 238 · EPUB c43.xhtml · [A12.sprSeven](A12.lean#L3695)

```lean
theorem sprSeven :
    let k := sprKernel [4,2,1]
    (k 1,k 2,k 3,k 4) = (3,5,6,7)
```


## Exercise 43.4 · Impossible ranks.

Could the kernel dimensions at exponents one, two and three be three, four and six?

Checked inline · 43. Reading a nilpotent matrix through its kernels · PDF code p. 239 · EPUB c43.xhtml · [A12.sprImpossible](A12.lean#L3707)

```lean
theorem sprImpossible (rs : List Nat) (a₁ : sprKernel rs 1 = 3)
    (a₂ : sprKernel rs 2 = 4) : sprKernel rs 3 ≠ 6
```

- Checked inside [A12.sprImpossible / p](A12.lean#L3709) · `: sprKernel rs 2 = sprKernel rs 1 + sprHeight rs 1`
- Checked inside [A12.sprImpossible / q](A12.lean#L3711) · `: sprKernel rs 3 = sprKernel rs 2 + sprHeight rs 2`
- Checked inside [A12.sprImpossible / h](A12.lean#L3713) · `: sprHeight rs 2 ≤ sprHeight rs 1`

## Proposition 44.1 · Which ranks change?

Under a transfer from a to b as above, the new kernel contribution of the two rows is the old one plus the indicator of b less than j less than a.

Checked inline · 44. Moving one box into a lower row · PDF code p. 242 · EPUB c44.xhtml · [A12.sprTransfer](A12.lean#L3747)

```lean
theorem sprTransfer (a b j : Nat) (h : b+2 ≤ a) :
    sprTwo (a-1) (b+1) j =
      sprTwo a b j + (if b < j ∧ j < a then 1 else 0)
```


## Exercise 44.2 · Room for the move.

At the two differing rows let the lengths of λ be a,b and the target lengths be u,v with a greater than u, u at least v and v greater than b. Check the gap condition and the decrease in total error on these entries.

Checked inline · 44. Moving one box into a lower row · PDF code p. 243 · EPUB c44.xhtml · [A12.sprError](A12.lean#L3763)

```lean
theorem sprError (a b u v : Nat) (h : u < a) (k : v ≤ u)
    (l : b < v) : b+2 ≤ a ∧
    (a-u)+(v-b) = (a-1-u)+(v-(b+1))+2
```


## Lemma 44.3 · Recovering the remaining block.

Given total length a+b, if there are at most two rows, the largest has length at least a and every row has length at most a, then the two lengths with zero padding are a,b.

Checked inline · 44. Moving one box into a lower row · PDF code p. 245 · EPUB c44.xhtml · [A12.sprRemainder](A12.lean#L3780)

```lean
theorem sprRemainder (a b r s : Nat) (h : r+s = a+b)
    (u : a ≤ r) (v : r ≤ a) : r = a ∧ s = b
```


## Exercise 44.4 · Two incomparable orbits.

Compare types (4,1,1) and (3,3) by their first and third kernel dimensions. Can either orbit specialize to the other?

Checked inline · 44. Moving one box into a lower row · PDF code p. 245 · EPUB c44.xhtml · [A12.sprCrossing](A12.lean#L3791)

```lean
theorem sprCrossing :
    sprKernel [3,3] 1 < sprKernel [4,1,1] 1 ∧
    sprKernel [4,1,1] 3 < sprKernel [3,3] 3
```


## Lemma 45.1 · Adding a target chain.

Appending a new chain at the front of the target list adds the kernel count of the source list at the new length to the ordered-pair sum.

Checked inline · 45. Counting the directions of an orbit · PDF code p. 248 · EPUB c45.xhtml · [A12.sprTarget](A12.lean#L3823)

```lean
theorem sprTarget (rs ss : List Nat) (b : Nat) :
    sprPairs rs (b :: ss) = sprKernel rs b + sprPairs rs ss
```


## Proposition 45.2 · Enlarging the centralizer.

When a block of length b is added, the commuting dimension grows by b plus twice the old kernel dimension at b.

Checked inline · 45. Counting the directions of an orbit · PDF code p. 249 · EPUB c45.xhtml · [A12.sprEnlarge](A12.lean#L3838)

```lean
theorem sprEnlarge (rs : List Nat) (b : Nat) :
    sprPairs (b :: rs) (b :: rs) =
      sprPairs rs rs + b + 2 * sprKernel rs b
```


## Exercise 45.3 · A recurrence for pairs of boxes.

Define the triangular number recursively by adding h when the column height increases from h to h+1. Derive the ordered-pair identity h² = h plus twice the triangular number.

Checked inline · 45. Counting the directions of an orbit · PDF code p. 250 · EPUB c45.xhtml · [A12.sprSquare](A12.lean#L3862)

```lean
theorem sprSquare (h : Nat) :
    h*h = h + 2*sprTriangle h
```


## Exercise 45.4 · Equal dimensions can hide distinct orbits.

Compute the commuting dimensions for the incomparable partitions from Exercise 44.4 and determine their common orbit dimension.

Checked inline · 45. Counting the directions of an orbit · PDF code p. 250 · EPUB c45.xhtml · [A12.sprEqualSize](A12.lean#L3877)

```lean
theorem sprEqualSize :
    sprPairs [4,1,1] [4,1,1] = 12 ∧
    sprPairs [3,3] [3,3] = 12 ∧ (6:Nat)^2 - 12 = 24
```


## Lemma 46.1 · Reversed indices.

A matrix passes every transposed entry test for upper triangular units exactly when it is strictly upper triangular.

Checked inline · 46. Why the cotangent bundle contains nilpotent matrices · PDF code p. 253 · EPUB c46.xhtml · [A12.sprTraceCriterion](A12.lean#L3909)

```lean
theorem sprTraceCriterion {n : Nat} (x : Fin n → Fin n → Int) :
    sprAnnihilates x ↔ sprLower x
```


## Theorem 46.2 · Iterating a lowering map.

Suppose x sends every point in level i to level i−1, with subtraction truncated at zero. After k iterations a point starting in level i belongs to level i−k.

Checked inline · 46. Why the cotangent bundle contains nilpotent matrices · PDF code p. 254 · EPUB c46.xhtml · [A12.sprDrop](A12.lean#L3932)

```lean
theorem sprDrop {U : Type} (x : U → U) (F : Nat → U → Prop)
    (step : ∀ i v, F i v → F (i-1) (x v))
    (v : U) (i : Nat) (hv : F i v) (k : Nat) :
    F (i-k) (sprIter x k v)
```

- Checked inside [A12.sprDrop / h](A12.lean#L3939) · `:= step (i-k) _ ih`

## Exercise 46.3 · A uniform exponent.

Assume the bottom consists only of a point z and all inputs lie in level n. Prove that the nth iterate is constant at z.

Checked inline · 46. Why the cotangent bundle contains nilpotent matrices · PDF code p. 255 · EPUB c46.xhtml · [A12.sprVanish](A12.lean#L3950)

```lean
theorem sprVanish {U : Type} (x : U → U) (F : Nat → U → Prop)
    (n : Nat) (z : U) (top : ∀ v, F n v)
    (bot : ∀ v, F 0 v → v = z)
    (step : ∀ i v, F i v → F (i-1) (x v)) (v : U) :
    sprIter x n v = z
```


## Exercise 46.4 · A dimension ledger.

If m is the triangular number at n, check that the two equal halves plus n diagonal entries account for all matrix coefficients.

Checked inline · 46. Why the cotangent bundle contains nilpotent matrices · PDF code p. 255 · EPUB c46.xhtml · [A12.sprHalf](A12.lean#L3968)

```lean
theorem sprHalf (n : Nat) :
    sprTriangle n + sprTriangle n + n = n*n
```

- Checked inside [A12.sprHalf / h](A12.lean#L3970) · `:= sprSquare n`

## Lemma 47.1 · Moving the observer.

For any cyclic function on an associative product, testing gxh against A gives the same value as testing x against hAg. No inverse relation is required for this identity.

Checked inline · 47. The matrix recovered by the moment map · PDF code p. 257 · EPUB c47.xhtml · [A12.sprRotate](A12.lean#L3998)

```lean
theorem sprRotate {M S : Type} (d : SprTrace M S) (g x h A : M) :
    d.tr (d.mul (d.mul (d.mul g x) h) A) =
      d.tr (d.mul x (d.mul (d.mul h A) g))
```


## Proposition 47.2 · A nondegenerate block.

If the alternating form on u against every integral coordinate pair vanishes, u is zero.

Checked inline · 47. The matrix recovered by the moment map · PDF code p. 259 · EPUB c47.xhtml · [A12.sprAreaTest](A12.lean#L4026)

```lean
theorem sprAreaTest (u : Int × Int)
    (h : ∀ v, sprArea u v = 0) : u = (0,0)
```

- Checked inside [A12.sprAreaTest / a₁](A12.lean#L4028) · `:= h (1,0)`
- Checked inside [A12.sprAreaTest / a₂](A12.lean#L4029) · `:= h (0,1)`

## Exercise 47.3 · A lifted dilation.

The infinitesimal dilation of the base coordinate q lifts to (q,−p). The response function is qp. Verify that contraction with the lifted field on the test vector (c,d) gives the differential pc + qd of this function.

Checked inline · 47. The matrix recovered by the moment map · PDF code p. 260 · EPUB c47.xhtml · [A12.sprDilation](A12.lean#L4040)

```lean
theorem sprDilation (q p c₁ d : Int) :
    sprArea (q,-p) (c₁,d) = p*c₁ + q*d
```


## Exercise 47.4 · An invisible infinitesimal motion.

A scalar change of basis fixes every flag, hence its infinitesimal response is zero. Check directly on two by two upper triangular matrices that the trace pairing with a strictly upper triangular matrix vanishes.

Checked inline · 47. The matrix recovered by the moment map · PDF code p. 260 · EPUB c47.xhtml · [A12.sprBorelTest](A12.lean#L4052)

```lean
theorem sprBorelTest (u a₁ b₁ d : Int) :
    (0*a₁ + u*0) + (0*b₁ + 0*d) = 0
```


## Lemma 48.1 · The one-block counts.

For a single row of length n the ith kernel count is i for every i at most n.

Checked inline · 48. Resolving the cone by remembering a flag · PDF code p. 263 · EPUB c48.xhtml · [A12.sprRegularCount](A12.lean#L4076)

```lean
theorem sprRegularCount (n i : Nat) (h : i ≤ n) :
    sprKernel [n] i = i
```


## Exercise 48.2 · The last possible step.

Suppose the list of positive lengths sums to n and some row has length n. If that row comes first, prove that the list has no remaining rows. Explain why the regular orbit is open when n is positive.

Checked inline · 48. Resolving the cone by remembering a flag · PDF code p. 264 · EPUB c48.xhtml · [A12.sprSingle](A12.lean#L4087)

```lean
theorem sprSingle (n : Nat) (rs : List Nat)
    (total : (n :: rs).sum = n) (pos : ∀ r ∈ rs, 0 < r) :
    rs = []
```

- Checked inside [A12.sprSingle / h](A12.lean#L4093) · `:= pos r (by simp)`

## Proposition 48.3 · Landing on the quadratic cone.

The integral chart coordinates satisfy the quadratic equation at all values of u and z.

Checked inline · 48. Resolving the cone by remembering a flag · PDF code p. 265 · EPUB c48.xhtml · [A12.sprConeChart](A12.lean#L4114)

```lean
theorem sprConeChart (u z : Int) :
    let p := sprChart u z
    p.1*p.1 + p.2.1*p.2.2 = 0
```


## Exercise 48.4 · Transition without division.

If uv = 1 in the integers and w = −u²z, verify that changing charts back gives −v²w = z. Identify which step would be invalid at the missing chart point.

Checked inline · 48. Resolving the cone by remembering a flag · PDF code p. 266 · EPUB c48.xhtml · [A12.sprChartReturn](A12.lean#L4130)

```lean
theorem sprChartReturn (u v z w : Int)
    (h : v*u = 1) (e : w = -(u*(u*z))) : -(v*(v*w)) = z
```


## Proposition 49.1 · The two branches.

If equality of H with K is decidable, the implication from H different from K to D equal to L is equivalent to membership in the union defined by p or q.

Checked inline · 49. Two projective lines in a Springer fiber · PDF code p. 269 · EPUB c49.xhtml · [A12.sprBranches](A12.lean#L4161)

```lean
theorem sprBranches (p q : Prop) [Decidable q] :
    sprAllowed p q ↔ p ∨ q
```


## Exercise 49.2 · The local crossing.

Check in the integer coordinate model that the product equation cuts out exactly the two axes. Indicate what property of the scalars matters.

Checked inline · 49. Two projective lines in a Springer fiber · PDF code p. 270 · EPUB c49.xhtml · [A12.sprNode](A12.lean#L4180)

```lean
theorem sprNode (u v : Int) : u*v = 0 ↔ u = 0 ∨ v = 0
```


## Lemma 49.3 · Gluing constants.

The difference map on integer pairs has kernel the diagonal and attains every integer.

Checked inline · 49. Two projective lines in a Springer fiber · PDF code p. 271 · EPUB c49.xhtml · [A12.sprDifference](A12.lean#L4195)

```lean
theorem sprDifference :
    (∀ x y : Int, x-y = 0 ↔ x = y) ∧
    (∀ z : Int, ∃ x y : Int, x-y = z)
```


## Exercise 49.4 · A finite field check.

Verify the point count and evaluate it at q equal to two. Compare with the count of all full flags in dimension three over the same field.

Checked inline · 49. Two projective lines in a Springer fiber · PDF code p. 272 · EPUB c49.xhtml · [A12.sprFive](A12.lean#L4211)

```lean
theorem sprFive :
    (∀ q : Nat, (q+1)+(q+1)-1 = 1+2*q) ∧
    (1+2*2 = (5:Nat) ∧ 7*3 = (21:Nat))
```


## Lemma 50.1 · A change of pivot.

Evaluation by the new functional after the shear equals the old pivot coordinate. Applying the shear with opposite parameter inverts the operation.

Checked inline · 50. Cutting the fiber by its last hyperplane · PDF code p. 276 · EPUB c50.xhtml · [A12.sprShearLaws](A12.lean#L4247)

```lean
theorem sprShearLaws (a₁ : Int) (v : Int × Int) :
    a₁*(sprShear a₁ v).1 + (sprShear a₁ v).2 = v.2 ∧
    sprShear (-a₁) (sprShear a₁ v) = v
```


## Exercise 50.2 · The reason for sorting.

Let d applications of x kill the new summand uᵢ. If the old generator is killed by the jth power and d is at most j, verify that the jth power also kills the summand. Is it safe to add a generator from a longer chain?

Checked inline · 50. Cutting the fiber by its last hyperplane · PDF code p. 277 · EPUB c50.xhtml · [A12.sprStillZero](A12.lean#L4265)

```lean
theorem sprStillZero {U : Type} (x : U → U) (z v : U)
    (hz : x z = z) (d j : Nat) (h : d ≤ j)
    (e : sprIter x d v = z) : sprIter x j v = z
```


## Proposition 50.3 · The complement test.

Given an earlier subset A inside a current set, suppose the complement of A is U and C is a condition on points of U. The complement of the enlarged step A together with the points of U satisfying C is exactly U with C removed.

Checked inline · 50. Cutting the fiber by its last hyperplane · PDF code p. 278 · EPUB c50.xhtml · [A12.sprComplement](A12.lean#L4285)

```lean
theorem sprComplement (A U C : Prop) (e : U ↔ ¬ A) :
    ¬ (A ∨ (U ∧ C)) ↔ U ∧ ¬ C
```

- Checked inside [A12.sprComplement / u](A12.lean#L4289) · `:= e.mpr (fun a => h (Or.inl a))`

## Exercise 50.4 · Equal rows, different cells.

For λ = (2,2), identify the two smaller diagrams and verify equality of their kernel counts at every exponent. How are their contributions to a paving distinguished?

Checked inline · 50. Cutting the fiber by its last hyperplane · PDF code p. 278 · EPUB c50.xhtml · [A12.sprRowSwap](A12.lean#L4302)

```lean
theorem sprRowSwap (i j k : Nat) :
    sprKernel [i,j] k = sprKernel [j,i] k
```


## Proposition 51.1 · The defect of a pivot.

If the positive row index i is at most k, the largest contribution formed from a smaller dimension d lies at most at (k−1)+d. Equality holds exactly when i is k.

Checked inline · 51. The top cells know standard tableaux · PDF code p. 281 · EPUB c51.xhtml · [A12.sprTopCell](A12.lean#L4336)

```lean
theorem sprTopCell (i k d : Nat) (h : 1 ≤ i) (e : i ≤ k) :
    sprCellDim i d ≤ k-1+d ∧
    (sprCellDim i d = k-1+d ↔ i = k)
```


## Example 51.2 · Recovering the two lines.

The recursion for (2,1) takes smaller polynomials 1+u and 1 to 1+2u. Applying the equal-row recurrence to that result gives 1+3u+2u² for (2,2).

Checked inline · 51. The top cells know standard tableaux · PDF code p. 283 · EPUB c51.xhtml · [A12.sprTwoRows](A12.lean#L4365)

```lean
theorem sprTwoRows :
    let p := sprDoubleRow [1,1] [1]
    p = [1,2] ∧ sprDoubleRow p p = [1,3,2]
```


## Exercise 51.3 · The hook with one short row.

Show that if the polynomial of (a−1,1) is 1+(a−1)u with a at least two, then the polynomial of (a,1) is 1+au. Determine the initial value for this induction.

Checked inline · 51. The top cells know standard tableaux · PDF code p. 283 · EPUB c51.xhtml · [A12.sprHookStep](A12.lean#L4377)

```lean
theorem sprHookStep (a₁ : Nat) (h : 2 ≤ a₁) :
    sprDoubleRow [1,a₁-1] [1] = [1,a₁]
```


## Exercise 51.4 · The number of all cells.

Prove that the sum of coefficients of the two-row recurrence is the sum of the two input sums. Why need this count differ from the number of tableaux?

Checked inline · 51. The top cells know standard tableaux · PDF code p. 284 · EPUB c51.xhtml · [A12.sprPolyTotal](A12.lean#L4389)

```lean
theorem sprPolyTotal (p q : List Nat) :
    (sprDoubleRow p q).sum = p.sum + q.sum
```

- Checked inside [A12.sprPolyTotal / h](A12.lean#L4391) · `: ∀ a₁ b₁ : List Nat, (sprPolyAdd a₁ b₁).sum = a₁.sum + b₁.sum`

## Theorem 52.1 · Matching the two counts.

Suppose the ambient dimension is n², the orbit dimension s plus its centralizer dimension c equals n², and c = n+2d. Then the stratum is relevant for a map of dimension n²−n.

Checked inline · 52. A map exactly at the semismall bound · PDF code p. 286 · EPUB c52.xhtml · [A12.sprEquality](A12.lean#L4424)

```lean
theorem sprEquality (n s₁ c₁ d : Nat)
    (orbit : s₁+c₁ = n*n) (pairs : c₁ = n+2*d) :
    sprRelevant (n*n-n) s₁ d
```


## Exercise 52.2 · A refinement cannot create a second equality.

Replace a relevant stratum by a smooth piece of strictly smaller dimension, keeping fiber dimension unchanged. Prove the semismall bound becomes strict.

Checked inline · 52. A map exactly at the semismall bound · PDF code p. 287 · EPUB c52.xhtml · [A12.sprRefine](A12.lean#L4437)

```lean
theorem sprRefine (D s₁ r d : Nat)
    (e : sprRelevant D s₁ d) (h : r < s₁) :
    r+2*d < D
```


## Proposition 52.3 · The degree that survives.

For a relevant stratum the stalk shift sends degree −s to degree 2d. Every larger stalk degree lands strictly above the fiber range.

Checked inline · 52. A map exactly at the semismall bound · PDF code p. 289 · EPUB c52.xhtml · [A12.sprStalkDegree](A12.lean#L4457)

```lean
theorem sprStalkDegree (D s₁ d : Nat) (e : sprRelevant D s₁ d) :
    -(s₁ : Int)+D = 2*(d : Int) ∧
    ∀ j : Int, -(s₁ : Int) < j → 2*(d : Int) < j+D
```


## Exercise 52.4 · Dimension three in full.

For n equal to three verify the relevance equations for the regular, subregular and zero orbits. Compute the sum of the squares of the three IC multiplicities.

Checked inline · 52. A map exactly at the semismall bound · PDF code p. 289 · EPUB c52.xhtml · [A12.sprThreeStrata](A12.lean#L4473)

```lean
theorem sprThreeStrata :
    sprRelevant 6 6 0 ∧ sprRelevant 6 4 1 ∧
    sprRelevant 6 0 3 ∧ (1:Nat)^2 + 2^2 + 1^2 = 6
```


## Lemma 53.1 · The first letter.

For two positive multiplicities the number of interleavings in the recurrence is the sum of the numbers after using a letter of the first or the second kind. With zero copies of the second kind there is one possibility.

Checked inline · 53. Letting the eigenvalues separate · PDF code p. 293 · EPUB c53.xhtml · [A12.sprFirstLetter](A12.lean#L4508)

```lean
theorem sprFirstLetter (i j : Nat) :
    sprShuffle (i+1) (j+1) =
      sprShuffle i (j+1) + sprShuffle (i+1) j ∧
    sprShuffle i 0 = 1
```


## Exercise 53.2 · Collision of two eigenvalues.

Suppose a matrix on a space of dimension four has two generalized eigenspaces of dimension two. Count their possible words and compare with the distinct-eigenvalue count. What if each part has a single Jordan block?

Checked inline · 53. Letting the eigenvalues separate · PDF code p. 294 · EPUB c53.xhtml · [A12.sprCollision](A12.lean#L4523)

```lean
theorem sprCollision :
    sprShuffle 2 2 = 6 ∧ (4:Nat)*3*2*1 = 24
```


## Proposition 53.3 · Measuring strictness.

If c = n+2d and r is strictly less than n, then c−r exceeds twice d by exactly n−r.

Checked inline · 53. Letting the eigenvalues separate · PDF code p. 295 · EPUB c53.xhtml · [A12.sprSmall](A12.lean#L4539)

```lean
theorem sprSmall (c₁ n d r : Nat) (h : c₁ = n+2*d) (k : r < n) :
    c₁-r = 2*d+(n-r) ∧ 2*d < c₁-r
```


## Exercise 53.4 · Returning to the nilpotent cone.

For a fixed nilpotent orbit compare its codimension in g to its codimension in N. Why can smallness become equality after restriction?

Checked inline · 53. Letting the eigenvalues separate · PDF code p. 295 · EPUB c53.xhtml · [A12.sprRestrict](A12.lean#L4550)

```lean
theorem sprRestrict (D n s₁ d : Nat) (h : s₁ + 2*d = D) :
    D+n-s₁ = n+2*d ∧ D-s₁ = 2*d
```


## Theorem 54.1 · Independent actions.

Changing the labels of a list and changing its positions in either order produce exactly the same list.

Checked inline · 54. Two actions on an ordering · PDF code p. 298 · EPUB c54.xhtml · [A12.sprInterchange](A12.lean#L4579)

```lean
theorem sprInterchange {P L : Type} (f : L → L) (g : P → P)
    (w : P → L) :
    sprOnLabels f (sprOnPlaces g w) =
    sprOnPlaces g (sprOnLabels f w)
```


## Exercise 54.2 · Which product is reversed?

Compute the result of changing the positions by g and then by h. Which composite of positions does it use?

Checked inline · 54. Two actions on an ordering · PDF code p. 298 · EPUB c54.xhtml · [A12.sprRightOrder](A12.lean#L4593)

```lean
theorem sprRightOrder {P L : Type} (g h : P → P) (w : P → L) :
    sprOnPlaces h (sprOnPlaces g w) = sprOnPlaces (g ∘ h) w
```


## Lemma 54.3 · A value at one point determines the rest.

Suppose every point of a set is obtained by a movement of one point z. If two maps intertwine all movements with the same operators on their target and agree at z, they agree everywhere.

Checked inline · 54. Two actions on an ordering · PDF code p. 300 · EPUB c54.xhtml · [A12.sprAtOne](A12.lean#L4609)

```lean
theorem sprAtOne {W U V : Type} (m : W → U → U) (r : W → V → V)
    (z : U) (orbit : ∀ u, ∃ w, m w z = u) (f g : U → V)
    (hf : ∀ w u, f (m w u) = r w (f u))
    (hg : ∀ w u, g (m w u) = r w (g u)) (e : f z = g z) :
    f = g
```


## Exercise 54.4 · The two-sheet matrix.

Find all integral two by two matrices commuting with the exchange of the two coordinates. Interpret the two parameters in the regular representation of the group of order two.

Checked inline · 54. Two actions on an ordering · PDF code p. 300 · EPUB c54.xhtml · [A12.sprCommuteSwap](A12.lean#L4625)

```lean
theorem sprCommuteSwap (a₁ b₁ c₁ d : Int) :
    ((c₁,d,a₁,b₁) = (b₁,a₁,d,c₁)) ↔
      a₁ = d ∧ b₁ = c₁
```


## Lemma 55.1 · The two shifts.

In signed cohomological degree j the corrected Grothendieck shift gives the same ordinary degree as the Springer shift.

Checked inline · 55. How the symmetric group reaches the nilpotent cone · PDF code p. 302 · EPUB c55.xhtml · [A12.sprShift](A12.lean#L4647)

```lean
theorem sprShift (j n : Int) :
    j-n+n*n = j+(n*n-n)
```


## Proposition 55.2 · Relations extend uniquely.

If the restrictions of three endomorphisms satisfy a product equation, the corresponding equation holds before restriction in the faithful model.

Checked inline · 55. How the symmetric group reaches the nilpotent cone · PDF code p. 303 · EPUB c55.xhtml · [A12.sprExtendLaw](A12.lean#L4669)

```lean
theorem sprExtendLaw {E F : Type} (d : SprLift E F) (x y z : E)
    (h : d.prod (d.read x) (d.read y) = d.read z) :
    d.comp x y = z
```


## Exercise 55.3 · The longer braid.

Prove the same assertion for a braid equation between the restrictions of two chosen generators. Spell out the placements of parentheses.

Checked inline · 55. How the symmetric group reaches the nilpotent cone · PDF code p. 304 · EPUB c55.xhtml · [A12.sprExtendBraid](A12.lean#L4682)

```lean
theorem sprExtendBraid {E F : Type} (d : SprLift E F) (x y : E)
    (h : d.prod (d.prod (d.read x) (d.read y)) (d.read x) =
         d.prod (d.prod (d.read y) (d.read x)) (d.read y)) :
    d.comp (d.comp x y) x = d.comp (d.comp y x) y
```


## Exercise 55.4 · Fixed constants.

Suppose a map f from a space of constant sections onto a target is fixed after composition with a given operator. Show that this operator fixes every target element.

Checked inline · 55. How the symmetric group reaches the nilpotent cone · PDF code p. 305 · EPUB c55.xhtml · [A12.sprFixedImage](A12.lean#L4701)

```lean
theorem sprFixedImage {U V : Type} (f : U → V) (T₁ : V → V)
    (onto : ∀ v, ∃ u, f u = v) (h : ∀ u, T₁ (f u) = f u) :
    ∀ v, T₁ v = v
```


## Lemma 56.1 · Separating two blocks.

Suppose an endomorphism acts identically on the source and constantly at zero on the target. Every intertwiner for these actions is the zero map.

Checked inline · 56. From top cohomology to a partition representation · PDF code p. 308 · EPUB c56.xhtml · [A12.sprSeparate](A12.lean#L4726)

```lean
theorem sprSeparate {U V : Type} (A : U → U) (B₁ : V → V)
    (z : V) (f : U → V) (h : ∀ u, f (A u) = B₁ (f u))
    (one : ∀ u, A u = u) (zero : ∀ v, B₁ v = z) :
    ∀ u, f u = z
```

- Checked inside [A12.sprSeparate / k](A12.lean#L4731) · `:= h u`

## Proposition 56.2 · Two reflections.

Both operators square to the identity and their two alternating products of length three agree.

Checked inline · 56. From top cohomology to a partition representation · PDF code p. 310 · EPUB c56.xhtml · [A12.sprReflections](A12.lean#L4761)

```lean
theorem sprReflections (p : SprPlane) :
    sprS (sprS p) = p ∧ sprT (sprT p) = p ∧
    sprS (sprT (sprS p)) = sprT (sprS (sprT p))
```


## Exercise 56.3 · Testing the invariant line.

Show that no nonzero vector of this lattice is fixed by both generators. Why would a permutation basis on the components of the subregular fiber fail?

Checked inline · 56. From top cohomology to a partition representation · PDF code p. 311 · EPUB c56.xhtml · [A12.sprNoConstant](A12.lean#L4775)

```lean
theorem sprNoConstant (p : SprPlane) (h : sprS p = p)
    (k : sprT p = p) : p = (0,0)
```


## Exercise 56.4 · Detecting a three-cycle.

Verify that a vector and its first two images under the product of the two generators sum to zero.

Checked inline · 56. From top cohomology to a partition representation · PDF code p. 311 · EPUB c56.xhtml · [A12.sprCycleSum](A12.lean#L4788)

```lean
theorem sprCycleSum (p : SprPlane) :
    let q := sprS (sprT p)
    let r := sprS (sprT q)
    p.1+q.1+r.1 = 0 ∧ p.2+q.2+r.2 = 0
```


## Lemma 57.1 · A first-row bound.

The number of later labels greater than a fixed label is at most the length of the list of later labels.

Checked inline · 57. The components of the Steinberg variety · PDF code p. 314 · EPUB c57.xhtml · [A12.sprBeforeBound](A12.lean#L4836)

```lean
theorem sprBeforeBound (a₁ : Nat) (xs : List Nat) :
    sprBefore a₁ xs ≤ xs.length
```


## Theorem 57.2 · All pairs accounted for.

The two pair counts sum to the triangular number of the list length.

Checked inline · 57. The components of the Steinberg variety · PDF code p. 315 · EPUB c57.xhtml · [A12.sprAllPairs](A12.lean#L4851)

```lean
theorem sprAllPairs (xs : List Nat) :
    sprAgree xs + sprDisagree xs = sprTriangle xs.length
```

- Checked inside [A12.sprAllPairs / h](A12.lean#L4856) · `:= sprBeforeBound x xs`

## Exercise 57.3 · A four-letter pair of flags.

For the order 3,1,4,2 determine the dimension of the common lowering space, the dimension of the orbit and the total dimension.

Checked inline · 57. The components of the Steinberg variety · PDF code p. 315 · EPUB c57.xhtml · [A12.sprFourLetters](A12.lean#L4867)

```lean
theorem sprFourLetters :
    let w := [3,1,4,2]
    sprAgree w = 3 ∧ sprTriangle 4 + sprDisagree w = 9 ∧
    sprTriangle 4 + sprDisagree w + sprAgree w = 12
```


## Exercise 57.4 · Testing the extremes.

Compute both pair counts in the two opposite orders on four letters. Which order can support a nonzero common lowering map?

Checked inline · 57. The components of the Steinberg variety · PDF code p. 316 · EPUB c57.xhtml · [A12.sprOpposite](A12.lean#L4885)

```lean
theorem sprOpposite :
    let a₁ := [1,2,3,4]
    let b₁ := [4,3,2,1]
    (sprAgree a₁,sprDisagree a₁) = (6,0) ∧
    (sprAgree b₁,sprDisagree b₁) = (0,6)
```


## Lemma 58.1 · Regrading the product.

Measuring a class by its defect from degree 2D turns the degree rule for convolution into addition. In particular two top-degree inputs give a top-degree output.

Checked inline · 58. Composing cycles rather than counting points · PDF code p. 320 · EPUB c58.xhtml · [A12.sprDegreeRule](A12.lean#L4921)

```lean
theorem sprDegreeRule (D a₁ b₁ : Int) :
    2*D - sprDegree D a₁ b₁ = (2*D-a₁)+(2*D-b₁) ∧
    sprDegree D (2*D) (2*D) = 2*D
```


## Exercise 58.2 · Two intermediate flags.

Verify that both orders of applying the degree rule to three kernels give the same degree. What else must be checked to conclude associativity of convolution?

Checked inline · 58. Composing cycles rather than counting points · PDF code p. 321 · EPUB c58.xhtml · [A12.sprDegreeAssoc](A12.lean#L4934)

```lean
theorem sprDegreeAssoc (D a₁ b₁ c₁ : Int) :
    sprDegree D (sprDegree D a₁ b₁) c₁ =
    sprDegree D a₁ (sprDegree D b₁ c₁)
```


## Proposition 58.3 · Keeping track of the dualizing shift.

In the calculation on Z, cohomological degree zero after a shift by −2D reads homology degree 2D. Replacing the target by a further shift of j gives homology degree 2D−j.

Checked inline · 58. Composing cycles rather than counting points · PDF code p. 323 · EPUB c58.xhtml · [A12.sprDualShift](A12.lean#L4952)

```lean
theorem sprDualShift (D j : Int) :
    -(j-2*D) = 2*D-j ∧ -(0-2*D) = 2*D
```


## Exercise 58.4 · Checking the diagonal at the level of supports.

Define the composite of two relations by existence of a middle element. Verify both unit laws for the equality relation.

Checked inline · 58. Composing cycles rather than counting points · PDF code p. 323 · EPUB c58.xhtml · [A12.sprRelUnit](A12.lean#L4963)

```lean
theorem sprRelUnit {U : Type} (R : U → U → Prop) (x y : U) :
    ((∃ z, x = z ∧ R z y) ↔ R x y) ∧
    ((∃ z, R x z ∧ z = y) ↔ R x y)
```


## Proposition 59.1 · A reflection from an exceptional curve.

The element S = Δ+C squares to Δ, and C multiplied by S in either order gives −C.

Checked inline · 59. The coefficient minus two · PDF code p. 326 · EPUB c59.xhtml · [A12.sprSurfaceLaw](A12.lean#L5000)

```lean
theorem sprSurfaceLaw :
    sprSurface (1,1) (1,1) = (1,0) ∧
    sprSurface (0,1) (1,1) = (0,-1) ∧
    sprSurface (1,1) (0,1) = (0,-1)
```


## Theorem 59.2 · Two scalar readings.

The map taking (a,b) to the two eigenvalues a and a−2b carries multiplication to coordinatewise multiplication.

Checked inline · 59. The coefficient minus two · PDF code p. 327 · EPUB c59.xhtml · [A12.sprValueProduct](A12.lean#L5014)

```lean
theorem sprValueProduct (u v : SprPlane) :
    sprValues (sprSurface u v) =
      ((sprValues u).1*(sprValues v).1,
        (sprValues u).2*(sprValues v).2)
```


## Exercise 59.3 · An integral obstruction.

Characterize the possible pairs of integer readings and prove that they determine the coefficient pair uniquely.

Checked inline · 59. The coefficient minus two · PDF code p. 328 · EPUB c59.xhtml · [A12.sprSurfaceImage](A12.lean#L5030)

```lean
theorem sprSurfaceImage (p q : Int) :
    ((∃ u, sprValues u = (p,q)) ↔ ∃ k : Int, p-q = 2*k) ∧
    (∀ u v, sprValues u = sprValues v → u = v)
```


## Exercise 59.4 · The denominator is necessary.

Exclude an integer element with readings (0,1) and find an element with readings (0,2).

Checked inline · 59. The coefficient minus two · PDF code p. 329 · EPUB c59.xhtml · [A12.sprHalfObstruction](A12.lean#L5052)

```lean
theorem sprHalfObstruction :
    (¬ ∃ u, sprValues u = (0,1)) ∧ sprValues (0,-1) = (0,2)
```


## Proposition 60.1 · Eliminating the extra coordinate.

For integral values of the four parameters, the two equations from the trace of the square and determinant are equivalent to the displayed reduced equations.

Checked inline · 60. A surface slice and two reflections · PDF code p. 332 · EPUB c60.xhtml · [A12.sprSlice](A12.lean#L5084)

```lean
theorem sprSlice (a₁ b₁ c₁ d : Int) :
    (6*a₁*a₁ + 2*b₁ = 0 ∧
      -2*a₁*a₁*a₁ + 2*a₁*b₁ + c₁*d = 0) ↔
    (b₁ = -3*a₁*a₁ ∧ c₁*d = 8*a₁*a₁*a₁)
```

- Checked inside [A12.sprSlice / e](A12.lean#L5090) · `: b₁ = -3*a₁*a₁`

## Theorem 60.2 · The intersection reflections.

The two reflections obtained from the component basis are the two operators of Chapter 56 in the same order.

Checked inline · 60. A surface slice and two reflections · PDF code p. 334 · EPUB c60.xhtml · [A12.sprRootOperators](A12.lean#L5123)

```lean
theorem sprRootOperators (p : SprPlane) :
    sprReflect p (1,0) = sprS p ∧
    sprReflect p (0,1) = sprT p
```


## Exercise 60.3 · Preserving the pairing.

Verify that simultaneous application of either reflection to the two arguments preserves their intersection number.

Checked inline · 60. A surface slice and two reflections · PDF code p. 335 · EPUB c60.xhtml · [A12.sprIsometry](A12.lean#L5136)

```lean
theorem sprIsometry (u v : SprPlane) :
    sprForm (sprS u) (sprS v) = sprForm u v ∧
    sprForm (sprT u) (sprT v) = sprForm u v
```


## Exercise 60.4 · A denominator of three.

Find the kernel of the signed intersection matrix over the integers. Then determine which multiples of the first coordinate vector can be obtained as a column of intersection readings.

Checked inline · 60. A surface slice and two reflections · PDF code p. 335 · EPUB c60.xhtml · [A12.sprIndex](A12.lean#L5149)

```lean
theorem sprIndex (z : Int) :
    ((∃ x y : Int, -2*x+y = z ∧ x-2*y = 0) ↔
      ∃ k : Int, z = 3*k) ∧
    (∀ x y : Int, -2*x+y = 0 → x-2*y = 0 → x = 0 ∧ y = 0)
```


## Lemma 61.1 · The arrow behind a square.

Suppose g has a specified right inverse b. If f after g equals h after m at each input, then f is the transported map constructed using b.

Checked inline · 61. When the arrow is the variable · PDF code p. 339 · EPUB c61.xhtml · [A12.qrSquare](A12.lean#L5194)

```lean
theorem qrSquare {U V : Type} (g b : U → U) (h : V → V)
    (m f : U → V) (e : ∀ x, g (b x) = x)
    (c : ∀ x, f (g x) = h (m x)) : f = qrTransport b h m
```

- Checked inside [A12.qrSquare / p](A12.lean#L5198) · `:= c (b x)`

## Theorem 61.2 · Recovering the three counts.

For every r bounded by both dimensions the triple of multiplicities just given has the required data. It is the only such triple.

Checked inline · 61. When the arrow is the variable · PDF code p. 340 · EPUB c61.xhtml · [A12.qrCoordinates](A12.lean#L5223)

```lean
theorem qrCoordinates (m n r : Nat) (u : r ≤ m) (v : r ≤ n) :
    qrData (m-r,r,n-r) = (m,n,r) ∧
    ∀ x, qrData x = (m,n,r) → x = (m-r,r,n-r)
```


## Exercise 61.3 · A dimension vector forgets an extension.

Compare P with S plus T. Check that their first two data agree although their last entries differ. Why does a splitting of the displayed extension fail?

Checked inline · 61. When the arrow is the variable · PDF code p. 341 · EPUB c61.xhtml · [A12.qrDifferent](A12.lean#L5239)

```lean
theorem qrDifferent :
    qrData (0,1,0) = (1,1,1) ∧ qrData (1,0,1) = (1,1,0)
```


## Exercise 61.4 · The diagonal action of scalars.

Multiplying a vector by a scalar before applying a linear map agrees with multiplying its image afterward. For a one-dimensional arrow modeled by integer multiplication, show that the two scalar actions in the square agree. What does this say about the kernel of the change of basis action?

Checked inline · 61. When the arrow is the variable · PDF code p. 341 · EPUB c61.xhtml · [A12.qrScalar](A12.lean#L5250)

```lean
theorem qrScalar (a m x : Int) : m*(a*x) = a*(m*x)
```


## Proposition 62.1 · Two dimension counts.

The chart count equals the dimension of the space of surjections with specified image plus the dimension of the choice of image. Adding the unused rectangle recovers the ambient dimension.

Checked inline · 62. Orbit dimension without a quotient · PDF code p. 343 · EPUB c62.xhtml · [A12.qrChart](A12.lean#L5274)

```lean
theorem qrChart (r u v : Nat) :
    qrOrbit r u v = r*(r+u)+v*r ∧
    qrOrbit r u v+v*u = (r+v)*(r+u)
```


## Exercise 62.2 · The chart with one pivot.

For the integer matrix with rows (1,b) and (c,d), prove that vanishing determinant is equivalent to d = cb. If d is chosen accordingly, verify that the second row is c times the first.

Checked inline · 62. Orbit dimension without a quotient · PDF code p. 345 · EPUB c62.xhtml · [A12.qrPivot](A12.lean#L5294)

```lean
theorem qrPivot (b c d : Int) :
    (d-b*c = 0 ↔ d = c*b) ∧
    (d = c*b → (c,d) = (c*1,c*b))
```


## Lemma 62.3 · The missing linear term.

Under simultaneous scaling of the four entries by t the determinant scales by t squared.

Checked inline · 62. Orbit dimension without a quotient · PDF code p. 346 · EPUB c62.xhtml · [A12.qrQuadratic](A12.lean#L5310)

```lean
theorem qrQuadratic (a b c d t : Int) :
    (t*a)*(t*d)-(t*b)*(t*c) = (t*t)*(a*d-b*c)
```


## Exercise 62.4 · A codimension jump.

When rank falls from r+1 to r, with m = r+1+u and n = r+1+v, find the increase in codimension.

Checked inline · 62. Orbit dimension without a quotient · PDF code p. 346 · EPUB c62.xhtml · [A12.qrJump](A12.lean#L5322)

```lean
theorem qrJump (u v : Nat) :
    (v+1)*(u+1) = v*u+(u+v+1)
```


## Lemma 63.1 · The dimension balance.

The total lower-rank rectangle has area uv plus the stratum codimension, and the stratum codimension splits into dv plus d(u+d).

Checked inline · 63. Resolving a matrix by its image · PDF code p. 348 · EPUB c63.xhtml · [A12.qrBalance](A12.lean#L5350)

```lean
theorem qrBalance (d u v : Nat) :
    (u+d)*(v+d) = u*v+qrCodim d u v ∧
    qrCodim d u v = d*v+d*(u+d)
```


## Theorem 63.2 · Smallness on the image side.

For a positive rank bound the strict dimension inequalities at all lower ranks hold precisely when m is at least n. In the variables above this means u is at least v.

Checked inline · 63. Resolving a matrix by its image · PDF code p. 349 · EPUB c63.xhtml · [A12.qrSmall](A12.lean#L5363)

```lean
theorem qrSmall (r u v : Nat) (hr : 0 < r) :
    (∀ d, 0 < d → d ≤ r → 2*(d*v) < qrCodim d u v) ↔
      v ≤ u
```

- Checked inside [A12.qrSmall / e](A12.lean#L5368) · `:= h 1 (by decide) hr`
- Checked inside [A12.qrSmall / e](A12.lean#L5372) · `:= Nat.mul_lt_mul_of_pos_left (show v < u+d by omega) hd`

## Exercise 63.3 · A shift that can be checked.

Verify the dimension of Dᵣ for this example and translate all five distinct even cohomology degrees of the fiber over zero into stalk degrees.

Checked inline · 63. Resolving a matrix by its image · PDF code p. 351 · EPUB c63.xhtml · [A12.qrExample](A12.lean#L5387)

```lean
theorem qrExample :
    qrOrbit 2 3 2 = 14 ∧
    ([0,2,4,6,8] : List Int).map (fun n => n-14) =
      [-14,-12,-10,-8,-6]
```


## Exercise 63.4 · The borderline case.

Take v = u+1. Show that the comparison is equality at d=1 and strict at every d larger than one. What kind of map does the dimension criterion give?

Checked inline · 63. Resolving a matrix by its image · PDF code p. 351 · EPUB c63.xhtml · [A12.qrBorder](A12.lean#L5400)

```lean
theorem qrBorder (u : Nat) :
    qrCodim 1 u (u+1) = 2*(u+1) ∧
    ∀ d, 1 < d → 2*(d*(u+1)) < qrCodim d u (u+1)
```

- Checked inside [A12.qrBorder / k](A12.lean#L5407) · `:= Nat.mul_lt_mul_of_pos_left (show u+1 < u+d by omega) (show 0 < d by omega)`

## Theorem 64.1 · Reading all six intervals.

Decoding the data of an interval list recovers the list, including all three one-vertex counts.

Checked inline · 64. Two arrows and a hidden intersection · PDF code p. 355 · EPUB c64.xhtml · [A12.qrDecode](A12.lean#L5449)

```lean
theorem qrDecode (x : QrSix) : qrIntervals (qrRanks x) = x
```


## Proposition 64.2 · Feasible rank data.

Suppose a ≤ m, b ≤ p, c is bounded by both a and b, and a+b ≤ n+c. The decoded list has precisely the proposed dimensions and ranks.

Checked inline · 64. Two arrows and a hidden intersection · PDF code p. 355 · EPUB c64.xhtml · [A12.qrEncode](A12.lean#L5461)

```lean
theorem qrEncode (m n p a b c : Nat) (h : a ≤ m)
    (k : b ≤ p) (l : c ≤ a) (j : c ≤ b) (r : a+b ≤ n+c) :
    qrRanks (qrIntervals (m,n,p,a,b,c)) = (m,n,p,a,b,c)
```


## Exercise 64.3 · Find the two decompositions.

Compute the interval counts for the two line-plane-line examples with different composite ranks.

Checked inline · 64. Two arrows and a hidden intersection · PDF code p. 356 · EPUB c64.xhtml · [A12.qrPlaneList](A12.lean#L5474)

```lean
theorem qrPlaneList :
    qrIntervals (1,2,1,1,1,1) = (0,1,0,0,0,1) ∧
    qrIntervals (1,2,1,1,1,0) = (0,0,0,1,1,0)
```


## Exercise 64.4 · A forced composite.

Let both arrows have rank four and the middle dimension be five. Bound the rank of the composite, then produce examples attaining both endpoints with source and target dimension four.

Checked inline · 64. Two arrows and a hidden intersection · PDF code p. 356 · EPUB c64.xhtml · [A12.qrForced](A12.lean#L5486)

```lean
theorem qrForced :
    (∀ c : Nat, c ≤ 4 → 4+4 ≤ 5+c → 3 ≤ c) ∧
    qrRanks (0,0,0,1,1,3) = (4,5,4,4,4,3) ∧
    qrRanks (0,1,0,0,0,4) = (4,5,4,4,4,4)
```


## Lemma 65.1 · Repeated changes of splitting.

Two changes are the single change obtained by adding the two pairs of vertex maps.

Checked inline · 65. Extension spaces as a quotient · PDF code p. 359 · EPUB c65.xhtml · [A12.qrSuccessive](A12.lean#L5516)

```lean
theorem qrSuccessive (A B C f g u v : Int) :
    qrShift A B (qrShift A B C f g) u v =
      qrShift A B C (f+u) (g+v)
```


## Exercise 65.2 · Killing the extension block.

In scalar coordinates show how to kill C if B is one, and how to do it if A is one. If both are zero, what can a change accomplish?

Checked inline · 65. Extension spaces as a quotient · PDF code p. 359 · EPUB c65.xhtml · [A12.qrZeroClass](A12.lean#L5529)

```lean
theorem qrZeroClass (A B C f g : Int) :
    qrShift A 1 C (-C) 0 = 0 ∧ qrShift 1 B C 0 C = 0 ∧
    qrShift 0 0 C f g = C
```


## Proposition 65.3 · Cancellation of the differential rank.

If r is the common rank bounded by the two space dimensions, subtracting it from both dimensions leaves their difference unchanged. Express this as an equality of natural sums.

Checked inline · 65. Extension spaces as a quotient · PDF code p. 360 · EPUB c65.xhtml · [A12.qrEuler](A12.lean#L5549)

```lean
theorem qrEuler (m n u v r : Nat)
    (a : r ≤ m*u+n*v) (b : r ≤ m*v) :
    (m*u+n*v-r)+m*v = (m*v-r)+(m*u+n*v)
```


## Exercise 65.4 · Reversal and a quadratic form.

Add the two Euler forms obtained by interchanging the arguments, and evaluate the original form on a single vector twice. Check that twice this latter value is the sum of the squares of the two coordinates and the square of their difference.

Checked inline · 65. Extension spaces as a quotient · PDF code p. 361 · EPUB c65.xhtml · [A12.qrQuadraticForm](A12.lean#L5567)

```lean
theorem qrQuadraticForm (m n u v : Int) :
    qrForm m n u v + qrForm u v m n =
      2*(m*u+n*v)-m*v-u*n ∧
    2*qrForm m n m n = m*m+n*n+(m-n)*(m-n)
```


## Theorem 66.1 · The two inverse operations.

The image of the inverse image of a predicate along a surjection is the original predicate. The inverse image of the image of a saturated predicate equals that predicate.

Checked inline · 66. Multiplication by counting subobjects · PDF code p. 364 · EPUB c66.xhtml · [A12.qrCorrespondence](A12.lean#L5607)

```lean
theorem qrCorrespondence {U V : Type} (p : U → V)
    (onto : ∀ v, ∃ x, p x = v) (d : U → Prop) (k : V → Prop)
    (h : qrSat p d) :
    (∀ v, qrImage p (fun x => k (p x)) v ↔ k v) ∧
    (∀ x, qrImage p d (p x) ↔ d x)
```


## Exercise 66.2 · Isomorphism counts would overcount.

Suppose a subobject U is isomorphic to N and choose one isomorphism f from N to U. Show that composing f with distinct endomorphisms of N gives distinct maps. Explain how this affects a count by embeddings.

Checked inline · 66. Multiplication by counting subobjects · PDF code p. 365 · EPUB c66.xhtml · [A12.qrCancelEmb](A12.lean#L5634)

```lean
theorem qrCancelEmb {U V : Type} (f : U → V) (back : V → U)
    (h : ∀ x, back (f x) = x) (a b : U → U)
    (e : f ∘ a = f ∘ b) : a = b
```

- Checked inside [A12.qrCancelEmb / k](A12.lean#L5638) · `:= congrArg back (congrFun e x)`

## Lemma 66.3 · The subobject test.

Encode the two possible arrow ranks by a bit. With a full source line and zero target, the arrow respects the chosen subspaces exactly when the rank bit is false. The opposite subspace choice is always allowed.

Checked inline · 66. Multiplication by counting subobjects · PDF code p. 367 · EPUB c66.xhtml · [A12.qrSubtest](A12.lean#L5655)

```lean
theorem qrSubtest (r : Bool) :
    let allowed := fun (x y : Bool) => !(x && r && !y)
    (allowed true false = true ↔ r = false) ∧
    allowed false true = true
```


## Exercise 66.4 · Recover a coefficient by subtraction.

In the free abelian group on Z and P take the two coefficient pairs just computed. Show that an arbitrary combination of the two products determines both coefficients of the combination.

Checked inline · 66. Multiplication by counting subobjects · PDF code p. 367 · EPUB c66.xhtml · [A12.qrHallBasis](A12.lean#L5668)

```lean
theorem qrHallBasis (a b : Int) :
    let read := (a+b,a)
    (read.2,read.1-read.2) = (a,b)
```


## Theorem 67.1 · The relation in degree (2,1).

The first word minus q+1 times the middle word plus q times the last word has both coefficients zero.

Checked inline · 67. Counting a flag in two orders · PDF code p. 370 · EPUB c67.xhtml · [A12.qrSerre](A12.lean#L5709)

```lean
theorem qrSerre (q : Int) :
    qrCombination q 1 (-(q+1)) q = (0,0)
```


## Exercise 67.2 · Is there another relation?

At positive integral q characterize the coefficients x,y,z of all vanishing combinations.

Checked inline · 67. Counting a flag in two orders · PDF code p. 370 · EPUB c67.xhtml · [A12.qrAllRelations](A12.lean#L5723)

```lean
theorem qrAllRelations (q x y z : Int) (h : 0 < q)
    (e : qrCombination q x y z = (0,0)) :
    y = -(x*(q+1)) ∧ z = x*q
```

- Checked inside [A12.qrAllRelations / k](A12.lean#L5728) · `: (x+y+z)*(q+1) = 0`
- Checked inside [A12.qrAllRelations / a](A12.lean#L5731) · `:= Int.mul_eq_zero.mp k`

## Proposition 67.3 · Associativity of the twist.

The exponents on the two products of three dimension vectors agree.

Checked inline · 67. Counting a flag in two orders · PDF code p. 372 · EPUB c67.xhtml · [A12.qrTwistLaw](A12.lean#L5751)

```lean
theorem qrTwistLaw (a b c : Int × Int) :
    qrTw a b + qrTw (qrSum a b) c =
      qrTw b c + qrTw a (qrSum b c)
```


## Exercise 67.4 · The symmetric coefficient.

Compute the three exponents for SST, STS and TSS. Use them to write the twisted relation.

Checked inline · 67. Counting a flag in two orders · PDF code p. 372 · EPUB c67.xhtml · [A12.qrThreePowers](A12.lean#L5764)

```lean
theorem qrThreePowers :
    let s : Int × Int := (1,0)
    let t : Int × Int := (0,1)
    let exponent := fun a b c => qrTw a b + qrTw (qrSum a b) c
    (exponent s s t,exponent s t s,exponent t s s) =
      (-1,0,1)
```


## Proposition 68.1 · The line polynomial.

For every natural n, q times the line count plus one equals the line count plus q to the power n.

Checked inline · 68. A basis ordered by extensions · PDF code p. 375 · EPUB c68.xhtml · [A12.qrGeometric](A12.lean#L5807)

```lean
theorem qrGeometric (q n : Nat) :
    q*qrLines q n+1 = qrLines q n+q^n
```

- Checked inside [A12.qrGeometric / k](A12.lean#L5812) · `:= congrArg (fun a => q*a) ih`

## Lemma 68.2 · Safe division.

Each flag count is strictly positive at every natural q, hence so is the coefficient obtained by multiplying three of them.

Checked inline · 68. A basis ordered by extensions · PDF code p. 376 · EPUB c68.xhtml · [A12.qrCoefficient](A12.lean#L5825)

```lean
theorem qrCoefficient (q a b c : Nat) :
    0 < qrFlags q a * qrFlags q b * qrFlags q c
```

- Checked inside [A12.qrCoefficient / pos](A12.lean#L5827) · `: ∀ n, 0 < qrFlags q n`

## Exercise 68.3 · A factor that counts more than one flag.

Compute the ordered word coefficient for two copies of each of S,P,T over the field with two elements. Explain why using a basis rather than a flag in a two-dimensional space would change the count.

Checked inline · 68. A basis ordered by extensions · PDF code p. 377 · EPUB c68.xhtml · [A12.qrTwentySeven](A12.lean#L5843)

```lean
theorem qrTwentySeven :
    qrFlags 2 2 * qrFlags 2 2 * qrFlags 2 2 = 27 ∧
    (4-1)*(4-2) = 2*qrFlags 2 2
```


## Exercise 68.4 · Specialize to one.

Formally put q equal to one in the line recurrence. Show the line polynomial becomes n. What does this do to the ordered word coefficient?

Checked inline · 68. A basis ordered by extensions · PDF code p. 377 · EPUB c68.xhtml · [A12.qrAtOne](A12.lean#L5855)

```lean
theorem qrAtOne (n : Nat) : qrLines 1 n = n
```


## Proposition 69.1 · The two axes.

The scalar moment pair vanishes precisely on the union of the two coordinate axes.

Checked inline · 69. The reverse arrow in the cotangent space · PDF code p. 379 · EPUB c69.xhtml · [A12.qrAxes](A12.lean#L5885)

```lean
theorem qrAxes (a b : Int) :
    qrMoment a b = (0,0) ↔ a = 0 ∨ b = 0
```


## Exercise 69.2 · Why characteristic is a distraction here.

Test the zero-product implication on the nonzero residue two modulo four. What algebraic assumption breaks?

Checked inline · 69. The reverse arrow in the cotangent space · PDF code p. 380 · EPUB c69.xhtml · [A12.qrResidue](A12.lean#L5899)

```lean
theorem qrResidue :
    (2 : Nat) % 4 ≠ 0 ∧ 2*2 % 4 = 0
```


## Lemma 69.3 · The reverse rank constraint.

For fixed nonnegative dimensions m,n and forward rank r, a number s is at most both remaining dimensions exactly when r+s fits into each space, assuming r fits.

Checked inline · 69. The reverse arrow in the cotangent space · PDF code p. 381 · EPUB c69.xhtml · [A12.qrReverseRank](A12.lean#L5913)

```lean
theorem qrReverseRank (m n r s : Nat) (a : r ≤ m) (b : r ≤ n) :
    (s ≤ m-r ∧ s ≤ n-r) ↔ (r+s ≤ m ∧ r+s ≤ n)
```


## Exercise 69.4 · Dimension of a component.

Use the previous orbit formula to prove that adding the reverse fiber dimension gives the ambient dimension of the forward arrow space, independent of rank.

Checked inline · 69. The reverse arrow in the cotangent space · PDF code p. 381 · EPUB c69.xhtml · [A12.qrConormal](A12.lean#L5924)

```lean
theorem qrConormal (r u v : Nat) :
    qrOrbit r u v + u*v = (r+v)*(r+u)
```


## Proposition 70.1 · A line counted twice.

Summing the two family sizes counts the common flag twice. Removing one copy yields 2q+1. The three-dimensional full flag count factors as the number of possible first lines times q+1.

Checked inline · 70. One loop and two kinds of counting · PDF code p. 384 · EPUB c70.xhtml · [A12.qrLoopCount](A12.lean#L5947)

```lean
theorem qrLoopCount (q : Nat) :
    (q+1)+(q+1)-1 = 2*q+1 ∧
    qrFlags q 3 = qrLines q 3*(q+1)
```


## Exercise 70.2 · Locate the restriction of a power.

Abstract the argument on an extension. If an iterate carries every point into a subset and a second iterate kills every member of that subset, show that the combined operation is constant at the chosen zero.

Checked inline · 70. One loop and two kinds of counting · PDF code p. 385 · EPUB c70.xhtml · [A12.qrKill](A12.lean#L5961)

```lean
theorem qrKill {U : Type} (f g : U → U) (s : U → Prop) (z : U)
    (a : ∀ x, s (f x)) (b : ∀ y, s y → g y = z) (x : U) :
    (g ∘ f) x = z
```


## Lemma 70.3 · Fibers of the same shape.

For positive q, the three counts in dimension three, namely one, 2q+1 and the full flag count, are strictly increasing.

Checked inline · 70. One loop and two kinds of counting · PDF code p. 386 · EPUB c70.xhtml · [A12.qrLoopOrder](A12.lean#L5976)

```lean
theorem qrLoopOrder (q : Nat) (h : 0 < q) :
    1 < 2*q+1 ∧ 2*q+1 < qrFlags q 3
```

- Checked inside [A12.qrLoopOrder / p](A12.lean#L5978) · `:= Nat.mul_pos h h`

## Exercise 70.4 · Specialization at zero and one.

Substitute zero and one into the three polynomials. What is measured by the second specialization for these paved proper examples?

Checked inline · 70. One loop and two kinds of counting · PDF code p. 386 · EPUB c70.xhtml · [A12.qrLoopSpecial](A12.lean#L5990)

```lean
theorem qrLoopSpecial :
    (1,2*0+1,qrFlags 0 3) = (1,1,1) ∧
    (1,2*1+1,qrFlags 1 3) = (1,3,6)
```


## Lemma 71.1 · Length in a window.

For exponents l ≤ s ≤ u, the quotient of the lattice at s by the one at u has nonnegative length u−s. Its complement in the length of the full window is s−l.

Checked inline · 71. Lattices in a space of Laurent series · PDF code p. 389 · EPUB c71.xhtml · [A12.saSplit](A12.lean#L6024)

```lean
theorem saSplit (s l u : Int) (h : saInside s l u) :
    0 ≤ saWindow s u ∧ 0 ≤ saWindow l s ∧
    saWindow s u + saWindow l s = saWindow l u
```


## Exercise 71.2 · Enlarging the window.

Move each endpoint one unit outward, keeping s fixed. Show the length occupied by the lattice increases by one and the ambient length increases by two.

Checked inline · 71. Lattices in a space of Laurent series · PDF code p. 390 · EPUB c71.xhtml · [A12.saEnlarge](A12.lean#L6038)

```lean
theorem saEnlarge (s l u : Int) :
    saWindow s (u+1) = saWindow s u+1 ∧
    saWindow (l-1) (u+1) = saWindow l u+2
```


## Proposition 71.3 · The defect is stable.

For a pair of exponents the defect computed in any symmetric window has the same value a+b.

Checked inline · 71. Lattices in a space of Laurent series · PDF code p. 391 · EPUB c71.xhtml · [A12.saIndex](A12.lean#L6054)

```lean
theorem saIndex (a b n : Int) :
    2*n-(saWindow a n+saWindow b n) = a+b
```


## Exercise 71.4 · What multiplication by t loses.

In rank n, shifting every exponent up by one raises the determinant valuation by n. Prove the sum identity for an arbitrary finite list of integer exponents.

Checked inline · 71. Lattices in a space of Laurent series · PDF code p. 391 · EPUB c71.xhtml · [A12.saUniform](A12.lean#L6066)

```lean
theorem saUniform (xs : List Int) :
    (xs.map (fun x => x+1)).sum = xs.sum + xs.length
```


## Theorem 72.1 · The two invariants suffice.

For ordered integer pairs, equality of the smaller entries and of the sums forces equality of the two pairs.

Checked inline · 72. Two integers for a lattice orbit · PDF code p. 393 · EPUB c72.xhtml · [A12.saTwoInvariants](A12.lean#L6091)

```lean
theorem saTwoInvariants (a b c d : Int) (p : b ≤ a) (q : d ≤ c)
    (h : min a b = min c d) (k : a+b = c+d) :
    (a,b) = (c,d)
```


## Exercise 72.2 · The first three shells.

For q = 3 compute the point counts at d equal to one, two and three. Show that the positive shells grow by the factor q.

Checked inline · 72. Two integers for a lattice orbit · PDF code p. 395 · EPUB c72.xhtml · [A12.saShellSizes](A12.lean#L6117)

```lean
theorem saShellSizes (q n : Nat) :
    (saShell 3 0,saShell 3 1,saShell 3 2) = (4,12,36) ∧
    saShell q (n+1) = saShell q n*q
```


## Proposition 72.3 · One inward step.

For an ordered gap at least two, transferring a unit from first coordinate to second preserves the sum and the order and decreases the dimension by two.

Checked inline · 72. Two integers for a lattice orbit · PDF code p. 397 · EPUB c72.xhtml · [A12.saInward](A12.lean#L6137)

```lean
theorem saInward (a b : Int) (h : 2 ≤ a-b) :
    a-1+(b+1) = a+b ∧ b+1 ≤ a-1 ∧
    a-1-(b+1) = a-b-2
```


## Exercise 72.4 · No missing step.

Suppose a ≥ b, c ≥ d, the sums agree and d ≥ b. Show that the target is reached by exactly d−b transfers. Verify that each intermediate positive step is allowed.

Checked inline · 72. Two integers for a lattice orbit · PDF code p. 397 · EPUB c72.xhtml · [A12.saReach](A12.lean#L6149)

```lean
theorem saReach (a b c d : Int) (p : d ≤ c)
    (h : a+b = c+d) (k : b ≤ d) :
    0 ≤ d-b ∧ c = a-(d-b) ∧
    ∀ i : Int, 0 ≤ i → i < d-b → 2 ≤ (a-i)-(b+i)
```


## Proposition 73.1 · Double count the chains.

The total from the two endpoint types equals the product of the numbers of choices at the two successive steps.

Checked inline · 73. Convolving two elementary modifications · PDF code p. 400 · EPUB c73.xhtml · [A12.saTotal](A12.lean#L6185)

```lean
theorem saTotal (q : Nat) :
    saShell q 1 * saWays q true + saWays q false =
      (q+1)*(q+1)
```


## Exercise 73.2 · Check the smallest field.

Over the field of two elements compare the numbers of chains ending at cyclic and noncyclic quotients. Identify the set from the first five chapters that occurs twice.

Checked inline · 73. Convolving two elementary modifications · PDF code p. 401 · EPUB c73.xhtml · [A12.saBinary](A12.lean#L6199)

```lean
theorem saBinary :
    saShell 2 1 = 6 ∧ saWays 2 false = 3 ∧
    saShell 2 1 + saWays 2 false = 9
```


## Lemma 73.3 · The cyclic kernel.

The vector with coordinates a,b in the binary model belongs to the kernel exactly when b is zero.

Checked inline · 73. Convolving two elementary modifications · PDF code p. 402 · EPUB c73.xhtml · [A12.saJordan](A12.lean#L6214)

```lean
theorem saJordan (p : Bool × Bool) :
    (p.2,false) = (false,false) ↔ p.2 = false
```


## Exercise 73.4 · A codimension test.

Check the semismall inequality on both strata using their dimensions and fiber dimensions. Does the strict boundary condition for a small resolution hold?

Checked inline · 73. Convolving two elementary modifications · PDF code p. 402 · EPUB c73.xhtml · [A12.saRelevant](A12.lean#L6225)

```lean
theorem saRelevant :
    let dim := fun b : Bool => if b then 2 else 0
    let fiber := fun b : Bool => if b then 0 else 1
    (∀ b, dim b + 2*fiber b = 2) ∧
    ¬ 2*fiber false < 2
```


## Lemma 74.1 · Remove the point contribution.

If a graded dimension function d together with one point in degree zero realizes the computed stalk, then d is the indicator of degree −2.

Checked inline · 74. Where did the other class go? · PDF code p. 404 · EPUB c74.xhtml · [A12.saSubtract](A12.lean#L6253)

```lean
theorem saSubtract (d : Int → Nat)
    (h : ∀ i, d i + (if i = 0 then 1 else 0) = saAtOrigin i) :
    ∀ i, d i = if i = -2 then 1 else 0
```


## Proposition 74.2 · A graded splitting.

In the variable that counts ordinary degree two before shifting, the product series is the sum of the three-term series and one copy of the middle monomial.

Checked inline · 74. Where did the other class go? · PDF code p. 406 · EPUB c74.xhtml · [A12.saSeries](A12.lean#L6277)

```lean
theorem saSeries (z : Nat) :
    saSquareSeries z = saWideSeries z + z
```


## Exercise 74.3 · A misleading evaluation.

Evaluate both sides of the splitting at z equal to one. Give a different decomposition with the same total dimensions three and one. How does the grading distinguish them?

Checked inline · 74. Where did the other class go? · PDF code p. 406 · EPUB c74.xhtml · [A12.saWrongSeries](A12.lean#L6290)

```lean
theorem saWrongSeries :
    saSquareSeries 1 = 4 ∧ saWideSeries 1 = 3 ∧
    2*1 + 1*1 = 3 ∧ saWideSeries 2 ≠ 2*2 + 2*2
```


## Exercise 74.4 · A factor of two.

In the mixed two-dimensional space take the sum and the difference of the two coordinates. Compute the effect of applying this change again and explain why the calculation warns us about characteristic two.

Checked inline · 74. Where did the other class go? · PDF code p. 407 · EPUB c74.xhtml · [A12.saMixed](A12.lean#L6305)

```lean
theorem saMixed (x y : Int) :
    (x+y)+(x-y) = 2*x ∧ (x+y)-(x-y) = 2*y
```


## Theorem 75.1 · Every two-row stratum is relevant.

For a at least b, the sum of the orbit dimension a−b and twice the fiber dimension b equals the length of the chain.

Checked inline · 75. Longer chains and two-row tableaux · PDF code p. 409 · EPUB c75.xhtml · [A12.saAllRelevant](A12.lean#L6330)

```lean
theorem saAllRelevant (a b : Nat) (h : b ≤ a) :
    saOrbitDim a b + 2*b = a+b
```


## Lemma 75.2 · Last step at the wall.

A nonnegative path of positive length ending at zero must have ended its previous step at height one. A path ending at positive height h+1 has two possible predecessor heights.

Checked inline · 75. Longer chains and two-row tableaux · PDF code p. 411 · EPUB c75.xhtml · [A12.saRecursion](A12.lean#L6355)

```lean
theorem saRecursion (n h : Nat) :
    saPaths (n+1) 0 = saPaths n 1 ∧
    saPaths (n+1) (h+1) = saPaths n h + saPaths n (h+2)
```


## Exercise 75.3 · Four changes.

Determine the multiplicities at the three possible endpoints for length four. Identify the two tableaux contributing at height zero.

Checked inline · 75. Longer chains and two-row tableaux · PDF code p. 412 · EPUB c75.xhtml · [A12.saFourth](A12.lean#L6367)

```lean
theorem saFourth :
    (saPaths 4 4,saPaths 4 2,saPaths 4 0) = (1,3,2)
```


## Exercise 75.4 · An impossible endpoint.

Show that the recurrence assigns zero to any final height larger than the length even if the parity agrees.

Checked inline · 75. Longer chains and two-row tableaux · PDF code p. 412 · EPUB c75.xhtml · [A12.saTooHigh](A12.lean#L6378)

```lean
theorem saTooHigh (n h : Nat) (hh : n < h) : saPaths n h = 0
```


## Proposition 76.1 · The two strings.

For positive degree d+1, multiplying the symmetric character by the standard character gives the next symmetric character plus xy times the character of degree d.

Checked inline · 76. The character calculation · PDF code p. 415 · EPUB c76.xhtml · [A12.saPieri](A12.lean#L6409)

```lean
theorem saPieri (x y d : Nat) :
    (x+y)*saString x y (d+1) =
    saString x y (d+2) + x*y*saString x y d
```


## Exercise 76.2 · The determinant wall.

Verify the degree zero boundary of the multiplication rule. Explain why blindly using a second copy at this wall would spoil the next step of the walk.

Checked inline · 76. The character calculation · PDF code p. 415 · EPUB c76.xhtml · [A12.saPieriBoundary](A12.lean#L6426)

```lean
theorem saPieriBoundary (x y : Nat) :
    (x+y)*saString x y 0 = saString x y 1
```


## Lemma 76.3 · Subtraction at a weight.

Suppose the outer strings contributing to a weight have total multiplicity m. If the full dimension is u and each new string contributes once, the new multiplicity is u−m.

Checked inline · 76. The character calculation · PDF code p. 417 · EPUB c76.xhtml · [A12.saNewStrings](A12.lean#L6442)

```lean
theorem saNewStrings (m u fresh : Nat) (h : u = m+fresh) :
    u-m = fresh
```


## Exercise 76.4 · A dimension audit.

Compute the four multiplicities for six changes. Verify the total dimension after weighting by the length of each string.

Checked inline · 76. The character calculation · PDF code p. 417 · EPUB c76.xhtml · [A12.saSixth](A12.lean#L6453)

```lean
theorem saSixth :
    (saPaths 6 6,saPaths 6 4,saPaths 6 2,saPaths 6 0) =
      (1,5,9,5) ∧
    1*7 + 5*5 + 9*3 + 5*1 = 2^6
```


## Lemma 77.1 · Exchange of coordinates.

In dual coordinate bases of rank two, reversing the roles of a character and a cocharacter leaves their integer pairing unchanged.

Checked inline · 77. What geometric Satake asserts · PDF code p. 420 · EPUB c77.xhtml · [A12.saDualPair](A12.lean#L6482)

```lean
theorem saDualPair (w c : Int × Int) :
    saPair w c = saPair c w
```


## Proposition 77.2 · Forestalling a loss of duals.

Translation by a central modification is invertible on pairs of exponents and preserves their difference.

Checked inline · 77. What geometric Satake asserts · PDF code p. 422 · EPUB c77.xhtml · [A12.saCentral](A12.lean#L6504)

```lean
theorem saCentral (r : Int) (p : Int × Int) :
    saShift (-r) (saShift r p) = p ∧
    (saShift r p).1 - (saShift r p).2 = p.1-p.2
```


## Exercise 77.3 · Locate the dual.

The highest weight of the dual of the standard GL₂ representation is (0,−1). Realize this by a central translation. Verify that the translated weight remains dominant.

Checked inline · 77. What geometric Satake asserts · PDF code p. 422 · EPUB c77.xhtml · [A12.saStdDual](A12.lean#L6518)

```lean
theorem saStdDual :
    saShift (-1) (1,0) = (0,-1) ∧
    (saShift (-1) (1,0)).2 ≤ (saShift (-1) (1,0)).1
```


## Exercise 77.4 · Two odd factors.

On the four pairs of homogeneous basis vectors of the one-step cohomology compute the graded exchange sign, then the result after the parity correction.

Checked inline · 77. What geometric Satake asserts · PDF code p. 423 · EPUB c77.xhtml · [A12.saOddExchange](A12.lean#L6533)

```lean
theorem saOddExchange :
    let deg := fun b : Bool => if b then (1 : Int) else -1
    ∀ i j : Bool, (deg i * deg j) % 2 = 1 ∧
      (-1 : Int) * (-1) = 1
```


## Lemma 78.1 · Exhaustion of the weights.

Two nonnegative integral exponents of sum one have just two orders. Their pairings with the sum of positive roots have opposite signs.

Checked inline · 78. A weight functor under a microscope · PDF code p. 426 · EPUB c78.xhtml · [A12.saFirstWeights](A12.lean#L6561)

```lean
theorem saFirstWeights (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a+b = 1) :
    (a = 1 ∧ b = 0 ∧ saWeightDegree a b = 1) ∨
    (a = 0 ∧ b = 1 ∧ saWeightDegree a b = -1)
```


## Proposition 78.2 · Degrees in a paved example.

Suppose a cell has complex dimension j and carries a constant sheaf shifted by d. If twice j equals d plus the prescribed weight degree k, its compactly supported class is in the prescribed degree.

Checked inline · 78. A weight functor under a microscope · PDF code p. 427 · EPUB c78.xhtml · [A12.saCompact](A12.lean#L6580)

```lean
theorem saCompact (j d k : Int) (h : 2*j = d+k) :
    2*j-d = k
```


## Exercise 78.3 · Can the degree identify the weight?

In a fixed determinant component of GL₂ show that equal prescribed degrees force equal weights. Give an example of different weights with the same degree in different components.

Checked inline · 78. A weight functor under a microscope · PDF code p. 428 · EPUB c78.xhtml · [A12.saComponent](A12.lean#L6591)

```lean
theorem saComponent (a b c d : Int)
    (h : a+b = c+d) (g : saWeightDegree a b = saWeightDegree c d) :
    a = c ∧ b = d
```


## Exercise 78.4 · Failure in rank two of the root system.

For GL₃ the sum of positive roots has coordinates (2,0,−2). Find two distinct dominant triples with the same sum and the same degree.

Checked inline · 78. A weight functor under a microscope · PDF code p. 428 · EPUB c78.xhtml · [A12.saCollision](A12.lean#L6604)

```lean
theorem saCollision :
    (4 : Int)+1+1 = 3+3+0 ∧ 2*(4-1 : Int) = 2*(3-0) ∧
    ((4,1,1) : Nat × Nat × Nat) ≠ (3,3,0)
```


## Proposition 79.1 · A pairing with two realizations.

For either choice of group the root times the coroot coordinate gives two, and swapping the group exchanges the two sizes.

Checked inline · 79. Which rank one group? · PDF code p. 430 · EPUB c79.xhtml · [A12.saTwoData](A12.lean#L6631)

```lean
theorem saTwoData (sc : Bool) :
    saRootSize sc * saCorootSize sc = 2 ∧
    saRootSize sc = saCorootSize (!sc)
```


## Exercise 79.2 · Detect a component.

Show that determinant exponent modulo two is well defined on a homothety class. Is the standard PGL₂ modification in the component of the identity?

Checked inline · 79. Which rank one group? · PDF code p. 432 · EPUB c79.xhtml · [A12.saParity](A12.lean#L6648)

```lean
theorem saParity (a b r : Int) :
    (a+r+(b+r)) % 2 = (a+b) % 2 ∧
    (1+0 : Int) % 2 ≠ (0+0 : Int) % 2
```


## Lemma 79.3 · Descending a symmetric power.

On a symmetric power of degree d of the standard SL₂ representation the scalar negative identity acts trivially exactly when d is even.

Checked inline · 79. Which rank one group? · PDF code p. 433 · EPUB c79.xhtml · [A12.saDescend](A12.lean#L6660)

```lean
theorem saDescend (d : Nat) :
    (-1 : Int)^d = 1 ↔ d % 2 = 0
```


## Exercise 79.4 · Use the wrong dual on purpose.

Try to send the first positive PGL₂ cocharacter to a PGL₂ representation by treating it as the highest weight of an SL₂ module of degree one and then descending. Where does the attempt fail?

Checked inline · 79. Which rank one group? · PDF code p. 433 · EPUB c79.xhtml · [A12.saFirstObstruction](A12.lean#L6679)

```lean
theorem saFirstObstruction :
    (-1 : Int)^1 ≠ 1 ∧ (-1 : Int)^2 = 1 ∧
    saString 1 1 1 = 2 ∧ saString 1 1 2 = 3
```


## Proposition 80.1 · One short block.

With short length one and positive long length a, the count is one plus aq. In particular the formula is consistent with both the wall initial condition and the off-wall step.

Checked inline · 80. Read a multiplicity from the leading term · PDF code p. 436 · EPUB c80.xhtml · [A12.saShort](A12.lean#L6709)

```lean
theorem saShort (q a : Nat) :
    saOnWall q 1 = 1+1*q ∧
    saOffWall q (1+a*q) 1 = 1+(a+1)*q
```


## Exercise 80.2 · A square partition.

Find H(2,2) explicitly. Test it at q equal to two and compare with the projection of each of the two components to the last hyperplane.

Checked inline · 80. Read a multiplicity from the leading term · PDF code p. 437 · EPUB c80.xhtml · [A12.saTwoSquare](A12.lean#L6728)

```lean
theorem saTwoSquare (q : Nat) :
    saOnWall q (1+2*q) = 1+3*q+2*(q*q) ∧
    saOnWall 2 (1+2*2) = 15
```


## Lemma 80.3 · The next coefficient.

At type (3,2) the polynomial has coefficients one, four and five in ascending order. In particular the leading coefficient recovers the five standard tableaux.

Checked inline · 80. Read a multiplicity from the leading term · PDF code p. 438 · EPUB c80.xhtml · [A12.saLeading](A12.lean#L6745)

```lean
theorem saLeading (q : Nat) :
    saOffWall q (1+3*q+2*(q*q)) (1+3*q) =
      1+4*q+5*(q*q) ∧ saPaths 5 1 = 5
```


## Exercise 80.4 · Why leading terms need normalization.

For the split length-two fiber compare H(1,1) with the constant multiplicity one. For which positive integers q is H itself equal to that multiplicity? Show that dividing by the largest power returns a ratio approaching one.

Checked inline · 80. Read a multiplicity from the leading term · PDF code p. 438 · EPUB c80.xhtml · [A12.saAsymptotic](A12.lean#L6762)

```lean
theorem saAsymptotic (q m : Nat) (h : m < q) :
    1 < saOnWall q 1 ∧ m*saOnWall q 1 < m*q+q
```


## Proposition 81.1 · A fourfold commutant.

The dimension computed from the three multiplicities equals the count of length eight returns to zero.

Checked inline · 81. The commutant of four modifications · PDF code p. 440 · EPUB c81.xhtml · [A12.saFourBlocks](A12.lean#L6788)

```lean
theorem saFourBlocks :
    saBlocks (saPaths 4 4) (saPaths 4 2) (saPaths 4 0) =
      saPaths 8 0 ∧ saPaths 8 0 = 14
```


## Exercise 81.2 · Separate two kinds of multiplication.

In a two by two matrix block choose an off-diagonal unit. Compare its square with the square of a cup followed by a cap under diagram stacking when the loop value is two.

Checked inline · 81. The commutant of four modifications · PDF code p. 442 · EPUB c81.xhtml · [A12.saNoMatch](A12.lean#L6812)

```lean
theorem saNoMatch (i j : Nat) (h : i ≠ j) :
    saMatch i j = 0 ∧ saMatch i j ≠ 2
```


## Lemma 81.3 · A loop operator on the mixed weight.

In coordinates on the two mixed words, applying the difference of identity and interchange twice gives twice the first result.

Checked inline · 81. The commutant of four modifications · PDF code p. 444 · EPUB c81.xhtml · [A12.saLoop](A12.lean#L6833)

```lean
theorem saLoop (x y : Int) :
    let p := saAltOp x y
    saAltOp p.1 p.2 = (2*p.1,2*p.2)
```


## Exercise 81.4 · The six terms.

Write the alternating sum for a triple of binary symbols applied to an arbitrary integer-valued function of a word. Check it vanishes on all words. Why does this suffice for the linear operator identity?

Checked inline · 81. The commutant of four modifications · PDF code p. 444 · EPUB c81.xhtml · [A12.saAltThree](A12.lean#L6846)

```lean
theorem saAltThree (f : Bool → Bool → Bool → Int)
    (i j k : Bool) :
    f i j k + f j k i + f k i j =
    f k j i + f j i k + f i k j
```
