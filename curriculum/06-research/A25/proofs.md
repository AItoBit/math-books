# A25 · Hyperbolic and Cubulated Groups

Working draft. The English statements below include the assumptions. The Lean signatures use the variables declared in the linked source. Each numbered result is followed by its proof or solution and its complete code. Local steps are checked within the enclosing declaration.

[PDF](A25.pdf) · [EPUB](A25.epub) · [Dependencies](axioms.txt)

## Theorem 1.1 · Thinness on the line.

For any three integers x, y and z, every point of the interval from x to z lies in the interval from x to y or the interval from y to z.

Checked inline · 1. Thin triangles and a square · PDF code p. 4 · EPUB c1.xhtml · [A25.lineThin](A25.lean#L29)

```lean
theorem lineThin (x y z p : Int) (h : Between x z p) :
    Between x y p ∨ Between y z p
```


## Exercise 1.2 · Choose the far corner.

Put x at the origin, y one step above it and z one step to the right of y. Show that the two-step path from x to z through the remaining corner is shortest. Check that this corner is outside the metric intervals of the two other sides.

Checked inline · 1. Thin triangles and a square · PDF code p. 5 · EPUB c1.xhtml · [A25.farCorner](A25.lean#L52)

```lean
theorem farCorner :
    let x : Point := (0,0)
    let y : Point := (0,1)
    let z : Point := (1,1)
    let p : Point := (1,0)
    dist x p = 1 ∧ dist p z = 1 ∧ dist x z = 2 ∧
      OnInterval x z p ∧ ¬ OnInterval x y p ∧ ¬ OnInterval y z p
```


## Lemma 2.1 · A side stays on its line.

If q belongs to the metric interval from the origin to the point at height n on the vertical axis, its first coordinate is zero. If q belongs to the interval from that point to the top right corner of the square, its second coordinate is n.

Checked inline · 2. Width grows with the square · PDF code p. 7 · EPUB c2.xhtml · [A25.sides](A25.lean#L76)

```lean
theorem sides (n : Nat) (q : Point) :
    (OnInterval (0,0) (0,n) q → q.1 = 0) ∧
    (OnInterval (0,n) (n,n) q → q.2 = n)
```


## Exercise 2.2 · No uniform bound for these triangles.

Given any integer radius R measured in nonnegative edge lengths, find a triangle and a point on one metric interval more than R away from every point of both of the other intervals.

Checked inline · 2. Width grows with the square · PDF code p. 7 · EPUB c2.xhtml · [A25.unbounded](A25.lean#L88)

```lean
theorem unbounded (radius : Nat) :
    ∃ x y z p : Point, OnInterval x z p ∧
      ∀ q, OnInterval x y q ∨ OnInterval y z q → radius < dist p q
```

- Checked inside [A25.unbounded / eq](A25.lean#L95) · `:= (sides n (a,b)).1 left`
- Checked inside [A25.unbounded / eq](A25.lean#L98) · `:= (sides n (a,b)).2 top`
