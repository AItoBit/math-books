# A23 · Orderable Groups

Working draft. The English statements below include the assumptions. The Lean signatures use the variables declared in the linked source. Each numbered result is followed by its proof or solution and its complete code. Local steps are checked within the enclosing declaration.

[PDF](A23.pdf) · [EPUB](A23.epub) · [Dependencies](axioms.txt)

## Theorem 1.1 · Order from differences.

If P is a cone, the comparison Before is irreflexive, transitive, asymmetric and total on distinct integers. It is invariant under every translation.

Checked inline · 1. A cone determines an order · PDF code p. 4 · EPUB c1.xhtml · [A23.fromCone](A23.lean#L33)

```lean
theorem fromCone (P : Int → Prop) (h : Cone P) :
    (∀ x, ¬ Before P x x) ∧
    (∀ x y z, Before P x y → Before P y z → Before P x z) ∧
    (∀ x y, Before P x y → ¬ Before P y x) ∧
    (∀ x y, x ≠ y → Before P x y ∨ Before P y x) ∧
    (∀ x y t, Before P (x+t) (y+t) ↔ Before P x y)
```

- Checked inside [A23.fromCone / sum](A23.lean#L45) · `:= add (y-x) (z-y) xy yz`
- Checked inside [A23.fromCone / sum](A23.lean#L48) · `:= add (y-x) (x-y) xy yx`
- Checked inside [A23.fromCone / side](A23.lean#L52) · `:= sign (y-x) (by omega)`

## Exercise 1.2 · Read the line backwards.

Use the negative integers as P. Check the cone conditions and identify the resulting comparison in terms of the usual integer order.

Checked inline · 1. A cone determines an order · PDF code p. 5 · EPUB c1.xhtml · [A23.reverseCone](A23.lean#L63)

```lean
theorem reverseCone :
    Cone (fun d => d < 0) ∧
      ∀ x y, Before (fun d => d < 0) x y ↔ y < x
```


## Lemma 2.1 · Strict advance.

If a transitive comparison is preserved by adding g on the right, and the first point strictly precedes the next point, then each point of the walk precedes its successor. Every positive step number lies strictly above the start.

Checked inline · 2. An obstruction from periodicity · PDF code p. 7 · EPUB c2.xhtml · [A23.advances](A23.lean#L97)

```lean
theorem advances {G : Type} (add : G → G → G) (zero g : G)
    (lt : G → G → Prop) (trans : ∀ x y z, lt x y → lt y z → lt x z)
    (shift : ∀ x y, lt x y → lt (add x g) (add y g))
    (start : lt zero (add zero g)) :
    (∀ n, lt (travel add zero g n) (travel add zero g (n+1))) ∧
    (∀ n, lt zero (travel add zero g (n+1)))
```

- Checked inside [A23.advances / adjacent](A23.lean#L103) · `: ∀ n, lt (travel add zero g n) (travel add zero g (n+1))`

## Exercise 2.2 · A switch cannot be increasing in a total invariant order.

On the Booleans use exclusive or as addition and false as zero. Assume an irreflexive transitive comparison, a comparison in one direction between the two distinct values, and preservation by right addition of true. Derive a contradiction.

Checked inline · 2. An obstruction from periodicity · PDF code p. 7 · EPUB c2.xhtml · [A23.toggleObstruction](A23.lean#L120)

```lean
theorem toggleObstruction (lt : Bool → Bool → Prop)
    (refl : ∀ x, ¬ lt x x) (trans : ∀ x y z, lt x y → lt y z → lt x z)
    (total : lt false true ∨ lt true false)
    (shift : ∀ x y, lt x y → lt (x ^^ true) (y ^^ true)) : False
```


## Theorem 3.1 · The comparison at zero determines the order.

Suppose R is irreflexive, transitive, total on distinct points and invariant under translations. Then the predicate R zero is a cone and Before for that cone agrees with R at every pair.

Checked inline · 3. The order is recoverable from its cone · PDF code p. 8 · EPUB c3.xhtml · [A23.recover](A23.lean#L138)

```lean
theorem recover (R : Int → Int → Prop)
    (irrefl : ∀ x, ¬ R x x) (trans : ∀ x y z, R x y → R y z → R x z)
    (total : ∀ x y, x ≠ y → R x y ∨ R y x)
    (shift : ∀ x y t, R (x+t) (y+t) ↔ R x y) :
    Cone (R 0) ∧ ∀ x y, Before (R 0) x y ↔ R x y
```

- Checked inside [A23.recover / h](A23.lean#L145) · `:= (shift 0 b a).mpr hb`
- Checked inside [A23.recover / h](A23.lean#L156) · `:= shift x y (-x)`

## Exercise 3.2 · Testing equality of orders.

Suppose R and S are translation invariant. If their cones at zero agree pointwise, prove that every comparison in R agrees with its counterpart in S. The argument requires no totality or transitivity.

Checked inline · 3. The order is recoverable from its cone · PDF code p. 9 · EPUB c3.xhtml · [A23.sameComparison](A23.lean#L165)

```lean
theorem sameComparison (R S : Int → Int → Prop)
    (r : ∀ x y t, R (x+t) (y+t) ↔ R x y)
    (s : ∀ x y t, S (x+t) (y+t) ↔ S x y)
    (base : ∀ d, R 0 d ↔ S 0 d) (x y : Int) : R x y ↔ S x y
```

- Checked inside [A23.sameComparison / hr](A23.lean#L169) · `:= r x y (-x)`
- Checked inside [A23.sameComparison / hs](A23.lean#L170) · `:= s x y (-x)`
