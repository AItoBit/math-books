# F23 · Univalent Foundations

Working draft. The English statements below include the assumptions. The Lean signatures use the variables declared in the linked source. Each numbered result is followed by its proof or solution and its complete code. Local steps are checked within the enclosing declaration.

[PDF](F23.pdf) · [EPUB](F23.epub) · [Dependencies](axioms.txt)

## Theorem 1.1 · Following a section.

For any family B, section s and identification p from x to y, transporting s at x along p yields s at y.

Checked inline · 1. Moving between fibers · PDF code p. 5 · EPUB c1.xhtml · [F23.sectionLaw](F23.lean#L38)

```lean
theorem sectionLaw (B : A → Type v) (s : (a : A) → B a)
    (p : x = y) : move B p (s x) = s y
```


## Exercise 1.2 · Two tickets.

Let p go from x to y and q from y to z. Show that moving any element first along p and then along q gives the same result as moving along their composite. Which ticket should be eliminated first if the route is read from the left?

Checked inline · 1. Moving between fibers · PDF code p. 5 · EPUB c1.xhtml · [F23.itinerary](F23.lean#L49)

```lean
theorem itinerary (B : A → Type v) (p : x = y) (q : y = z)
    (b : B x) : move B q (move B p b) = move B (p.trans q) b
```


## Proposition 2.1 · A canonical comparison.

For every equality p of types U and V there is an isomorphism with forward function carry p and backward function carry along the reversed equality.

Checked inline · 2. A loop and a swap · PDF code p. 6 · EPUB c2.xhtml · [F23.comparison](F23.lean#L79)

```lean
theorem comparison {U V : Type u} (p : U = V) :
    ∃ e : Iso U V, e.go = carry p ∧ e.back = carry p.symm
```


## Lemma 2.2 · What Lean forgets.

For any type U and any proof p of U equal to U, carry p equals the identity function.

Checked inline · 2. A loop and a swap · PDF code p. 7 · EPUB c2.xhtml · [F23.forget](F23.lean#L95)

```lean
theorem forget (U : Type u) (p : U = U) : carry p = id
```

- Checked inside [F23.forget / h](F23.lean#L96) · `: p = (rfl : U = U)`

## Exercise 2.3 · An obstruction at two points.

A Boolean has two possible values, false and true. Negation exchanges them. Construct a Boolean isomorphism whose forward function differs from carry p for every proof p of Bool equal to Bool.

Checked inline · 2. A loop and a swap · PDF code p. 7 · EPUB c2.xhtml · [F23.missing](F23.lean#L106)

```lean
theorem missing :
    ∃ e : Iso Bool Bool, ∀ p : Bool = Bool, e.go ≠ carry p
```

- Checked inside [F23.missing / twice](F23.lean#L108) · `(b : Bool) : (!(!b)) = b`
- Checked inside [F23.missing / absurdity](F23.lean#L112) · `: true = false`

## Theorem 3.1 · Transporting a singleton.

For an isomorphism e and points a and b, e is pointed exactly when the push of the predicate of equality to a holds precisely at b.

Checked inline · 3. Keeping track of a point · PDF code p. 9 · EPUB c3.xhtml · [F23.singleton](F23.lean#L137)

```lean
theorem singleton (e : Iso U V) (a : U) (b : V) :
    Pointed e a b ↔ ∀ v, push e (fun x => x = a) v ↔ v = b
```


## Exercise 3.2 · Chaining comparisons.

Suppose e identifies U with V and d identifies V with W by isomorphisms. Build a composite whose forward map is d after e and for which every predicate pushed once along the composite agrees pointwise with the result of pushing first along e and then along d.

Checked inline · 3. Keeping track of a point · PDF code p. 9 · EPUB c3.xhtml · [F23.compose](F23.lean#L156)

```lean
theorem compose (e : Iso U V) (d : Iso V W) :
    ∃ c : Iso U W, c.go = d.go ∘ e.go ∧
      ∀ P w, push c P w ↔ push d (push e P) w
```


## Theorem 4.1 · Equality on a fixed base.

For predicates P and Q on U, equality of the predicates is equivalent to logical equivalence of their values at every input.

Checked inline · 4. An identity principle for predicates · PDF code p. 10 · EPUB c4.xhtml · [F23.predicateIdentity](F23.lean#L179)

```lean
theorem predicateIdentity (P Q : U → Prop) :
    P = Q ↔ ∀ x, P x ↔ Q x
```


## Theorem 4.2 · Changing the base.

Let e be an isomorphism from U to V, P a predicate on U and Q a predicate on V. The push of P along e equals Q exactly when P at each x agrees logically with Q at the forward image of x.

Checked inline · 4. An identity principle for predicates · PDF code p. 11 · EPUB c4.xhtml · [F23.changeBase](F23.lean#L195)

```lean
theorem changeBase (e : Iso U V) (P : U → Prop) (Q : V → Prop) :
    push e P = Q ↔ ∀ x, P x ↔ Q (e.go x)
```

- Checked inside [F23.changeBase / atImage](F23.lean#L201) · `:= h (e.go x)`
- Checked inside [F23.changeBase / atPreimage](F23.lean#L205) · `:= h (e.back v)`

## Exercise 4.3 · Which predicates survive the swap?

Let e be any Boolean isomorphism with forward map negation. Show that pushing a predicate P along e returns P exactly when P false and P true are logically equivalent.

Checked inline · 4. An identity principle for predicates · PDF code p. 11 · EPUB c4.xhtml · [F23.survives](F23.lean#L215)

```lean
theorem survives (e : Iso Bool Bool) (swap : e.go = Bool.not)
    (P : Bool → Prop) : push e P = P ↔ (P false ↔ P true)
```


## Theorem 5.1 · Extracting the return trip.

Given a function f and a specified contraction of each fiber, there exists an isomorphism with forward map f.

Checked inline · 5. When every fiber is contractible · PDF code p. 13 · EPUB c5.xhtml · [F23.fromFibers](F23.lean#L246)

```lean
theorem fromFibers (f : U → V) (c : ∀ y, Contraction (Fiber f y)) :
    ∃ e : Iso U V, e.go = f
```


## Proposition 5.2 · Contracting the fiber of an isomorphism.

For any isomorphism e and point y, the fiber of its forward map over y has a contraction centered at the backward image of y with the right inverse certificate.

Checked inline · 5. When every fiber is contractible · PDF code p. 13 · EPUB c5.xhtml · [F23.toFibers](F23.lean#L260)

```lean
theorem toFibers (e : Iso U V) (y : V) :
    ∃ c : Contraction (Fiber e.go y), c.center = ⟨e.back y, e.right y⟩
```


## Exercise 5.3 · The total space.

A dependent pair consists of an index and an element of the fiber at that index. Suppose a type U has a contraction and every type B x has a contraction. Build a contraction of the type of all dependent pairs with first coordinate in U and second coordinate in B at that first coordinate.

Checked inline · 5. When every fiber is contractible · PDF code p. 14 · EPUB c5.xhtml · [F23.total](F23.lean#L274)

```lean
theorem total (B : U → Type v) (c : Contraction U)
    (d : ∀ x, Contraction (B x)) :
    ∃ t : Contraction (Sigma B), t.center = ⟨c.center,(d c.center).center⟩
```

- Checked inside [F23.total / h](F23.lean#L279) · `:= c.reach x`
