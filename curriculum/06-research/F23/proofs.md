# F23 · Univalent Foundations

Working draft. The English statements below include the assumptions. The Lean signatures use the variables declared in the linked source. Each numbered result is followed by its proof or solution and its complete code. Local steps are checked within the enclosing declaration.

[PDF](F23.pdf) · [EPUB](F23.epub) · [Dependencies](axioms.txt)

## Theorem 1.1 · Following a section.

For any family B, section s and identification p from x to y, transporting s at x along p yields s at y.

Checked inline · 1. Moving between fibers · PDF code p. 11 · EPUB c1.xhtml · [F23.sectionLaw](F23.lean#L58)

```lean
theorem sectionLaw (B : A → Type v) (s : (a : A) → B a)
    (p : x = y) : move B p (s x) = s y
```


## Exercise 1.2 · Two tickets.

Let p go from x to y and q from y to z. Show that moving any element first along p and then along q gives the same result as moving along their composite. Which ticket should be eliminated first if the route is read from the left?

Checked inline · 1. Moving between fibers · PDF code p. 11 · EPUB c1.xhtml · [F23.itinerary](F23.lean#L69)

```lean
theorem itinerary (B : A → Type v) (p : x = y) (q : y = z)
    (b : B x) : move B q (move B p b) = move B (p.trans q) b
```


## Proposition 2.1 · A canonical comparison.

For every equality p of types U and V there is an isomorphism with forward function carry p and backward function carry along the reversed equality.

Checked inline · 2. A loop and a swap · PDF code p. 13 · EPUB c2.xhtml · [F23.comparison](F23.lean#L98)

```lean
theorem comparison {U V : Type u} (p : U = V) :
    ∃ e : Iso U V, e.go = carry p ∧ e.back = carry p.symm
```


## Lemma 2.2 · What Lean forgets.

For any type U and any proof p of U equal to U, carry p equals the identity function.

Checked inline · 2. A loop and a swap · PDF code p. 14 · EPUB c2.xhtml · [F23.forget](F23.lean#L114)

```lean
theorem forget (U : Type u) (p : U = U) : carry p = id
```

- Checked inside [F23.forget / h](F23.lean#L115) · `: p = (rfl : U = U)`

## Exercise 2.3 · An obstruction at two points.

A Boolean has two possible values, false and true. Negation exchanges them. Construct a Boolean isomorphism whose forward function differs from carry p for every proof p of Bool equal to Bool.

Checked inline · 2. A loop and a swap · PDF code p. 14 · EPUB c2.xhtml · [F23.missing](F23.lean#L125)

```lean
theorem missing :
    ∃ e : Iso Bool Bool, ∀ p : Bool = Bool, e.go ≠ carry p
```

- Checked inside [F23.missing / twice](F23.lean#L127) · `(b : Bool) : (!(!b)) = b`
- Checked inside [F23.missing / absurdity](F23.lean#L131) · `: true = false`

## Theorem 3.1 · Transporting a singleton.

For an isomorphism e and points a and b, e is pointed exactly when the push of the predicate of equality to a holds precisely at b.

Checked inline · 3. Keeping track of a point · PDF code p. 16 · EPUB c3.xhtml · [F23.singleton](F23.lean#L156)

```lean
theorem singleton (e : Iso U V) (a : U) (b : V) :
    Pointed e a b ↔ ∀ v, push e (fun x => x = a) v ↔ v = b
```


## Exercise 3.2 · Chaining comparisons.

Suppose e identifies U with V and d identifies V with W by isomorphisms. Build a composite whose forward map is d after e and for which every predicate pushed once along the composite agrees pointwise with the result of pushing first along e and then along d.

Checked inline · 3. Keeping track of a point · PDF code p. 16 · EPUB c3.xhtml · [F23.compose](F23.lean#L175)

```lean
theorem compose (e : Iso U V) (d : Iso V W) :
    ∃ c : Iso U W, c.go = d.go ∘ e.go ∧
      ∀ P w, push c P w ↔ push d (push e P) w
```


## Theorem 4.1 · Equality on a fixed base.

For predicates P and Q on U, equality of the predicates is equivalent to logical equivalence of their values at every input.

Checked inline · 4. An identity principle for predicates · PDF code p. 18 · EPUB c4.xhtml · [F23.predicateIdentity](F23.lean#L197)

```lean
theorem predicateIdentity (P Q : U → Prop) :
    P = Q ↔ ∀ x, P x ↔ Q x
```


## Theorem 4.2 · Changing the base.

Let e be an isomorphism from U to V, P a predicate on U and Q a predicate on V. The push of P along e equals Q exactly when P at each x agrees logically with Q at the forward image of x.

Checked inline · 4. An identity principle for predicates · PDF code p. 19 · EPUB c4.xhtml · [F23.changeBase](F23.lean#L213)

```lean
theorem changeBase (e : Iso U V) (P : U → Prop) (Q : V → Prop) :
    push e P = Q ↔ ∀ x, P x ↔ Q (e.go x)
```

- Checked inside [F23.changeBase / atImage](F23.lean#L219) · `:= h (e.go x)`
- Checked inside [F23.changeBase / atPreimage](F23.lean#L223) · `:= h (e.back v)`

## Exercise 4.3 · Which predicates survive the swap?

Let e be any Boolean isomorphism with forward map negation. Show that pushing a predicate P along e returns P exactly when P false and P true are logically equivalent.

Checked inline · 4. An identity principle for predicates · PDF code p. 19 · EPUB c4.xhtml · [F23.survives](F23.lean#L233)

```lean
theorem survives (e : Iso Bool Bool) (swap : e.go = Bool.not)
    (P : Bool → Prop) : push e P = P ↔ (P false ↔ P true)
```


## Theorem 5.1 · Extracting the return trip.

Given a function f and a specified contraction of each fiber, there exists an isomorphism with forward map f.

Checked inline · 5. When every fiber is contractible · PDF code p. 21 · EPUB c5.xhtml · [F23.fromFibers](F23.lean#L263)

```lean
theorem fromFibers (f : U → V) (c : ∀ y, Contraction (Fiber f y)) :
    ∃ e : Iso U V, e.go = f
```


## Proposition 5.2 · Contracting the fiber of an isomorphism.

For any isomorphism e and point y, the fiber of its forward map over y has a contraction centered at the backward image of y with the right inverse certificate.

Checked inline · 5. When every fiber is contractible · PDF code p. 22 · EPUB c5.xhtml · [F23.toFibers](F23.lean#L277)

```lean
theorem toFibers (e : Iso U V) (y : V) :
    ∃ c : Contraction (Fiber e.go y), c.center = ⟨e.back y, e.right y⟩
```


## Exercise 5.3 · The total space.

A dependent pair consists of an index and an element of the fiber at that index. Suppose a type U has a contraction and every type B x has a contraction. Build a contraction of the type of all dependent pairs with first coordinate in U and second coordinate in B at that first coordinate.

Checked inline · 5. When every fiber is contractible · PDF code p. 22 · EPUB c5.xhtml · [F23.total](F23.lean#L291)

```lean
theorem total (B : U → Type v) (c : Contraction U)
    (d : ∀ x, Contraction (B x)) :
    ∃ t : Contraction (Sigma B), t.center = ⟨c.center,(d c.center).center⟩
```

- Checked inside [F23.total / h](F23.lean#L296) · `:= c.reach x`

## Lemma 6.1 · Turning around.

A path from b to c over p exists exactly when a path from c to b over the reverse of p exists.

Checked inline · 6. Paths in a total space · PDF code p. 24 · EPUB c6.xhtml · [F23.depReverse](F23.lean#L321)

```lean
theorem depReverse (B : A → Type v) (p : x = y)
    (b : B x) (c : B y) : depOver B p b c ↔ depOver B p.symm c b
```


## Lemma 6.2 · Joining two lifts.

Suppose b is joined to c over p and c to d over q. Then b is joined to d over the composite of p and q.

Checked inline · 6. Paths in a total space · PDF code p. 24 · EPUB c6.xhtml · [F23.depJoin](F23.lean#L332)

```lean
theorem depJoin (B : A → Type v) (p : x = y) (q : y = z)
    {b : B x} {c : B y} {d : B z}
    (h : depOver B p b c) (k : depOver B q c d) :
    depOver B (p.trans q) b d
```


## Exercise 6.3 · The end of a lift.

Fix x, y, p and b. Prove that there is a unique possible endpoint c of a path starting at b over p. Which part of the argument uses fixed p?

Checked inline · 6. Paths in a total space · PDF code p. 25 · EPUB c6.xhtml · [F23.depLiftEnd](F23.lean#L344)

```lean
theorem depLiftEnd (B : A → Type v) (p : x = y) (b : B x) :
    ∃ c : B y, depOver B p b c ∧ ∀ d, depOver B p b d → d = c
```


## Theorem 6.4 · Equality of dependent pairs.

For s and t in the total space of B, the pairs are equal if and only if there exists a path p between their first coordinates with a path between their second coordinates over p.

Checked inline · 6. Paths in a total space · PDF code p. 25 · EPUB c6.xhtml · [F23.depPairCriterion](F23.lean#L358)

```lean
theorem depPairCriterion (B : A → Type v) (s t : Sigma B) :
    s = t ↔ ∃ p : s.1 = t.1, depOver B p s.2 t.2
```


## Corollary 6.5 · Returning to one fiber.

For b and c in B x, equality of the pairs with first coordinate x is equivalent to equality of b and c in Lean.

Checked inline · 6. Paths in a total space · PDF code p. 26 · EPUB c6.xhtml · [F23.depOneFiber](F23.lean#L382)

```lean
theorem depOneFiber (B : A → Type v) (b c : B x) :
    (⟨x,b⟩ : Sigma B) = ⟨x,c⟩ ↔ b = c
```

- Checked inside [F23.depOneFiber / e](F23.lean#L387) · `: p = (rfl : x = x)`

## Exercise 6.6 · Recover a record from its key.

Let s be a section of B. Prove that a record r equals the record built from y and s at y if and only if its key equals y and its stored value already agrees with s at its own key.

Checked inline · 6. Paths in a total space · PDF code p. 27 · EPUB c6.xhtml · [F23.depRecord](F23.lean#L398)

```lean
theorem depRecord (B : A → Type v) (s : (a : A) → B a) (r : Sigma B)
    (y : A) : r = ⟨y,s y⟩ ↔ r.1 = y ∧ r.2 = s r.1
```


## Exercise 6.7 · A misleading projection.

A colleague claims that equal keys always identify two records. Find a counterexample even with a contractible base.

Checked inline · 6. Paths in a total space · PDF code p. 27 · EPUB c6.xhtml · [F23.depLostEntry](F23.lean#L414)

```lean
theorem depLostEntry :
    ∃ (_ : Contraction Unit) (s t : Sigma (fun _ : Unit => Bool)),
      s.1 = t.1 ∧ s ≠ t
```

- Checked inside [F23.depLostEntry / k](F23.lean#L419) · `:= (depOneFiber (x := ()) (fun _ => Bool) false true).mp h`

## Lemma 7.1 · Action on a composite.

For f on A and composable paths p and q in A, the action of f on their composite is the composite of its actions on p and q, in that order.

Checked inline · 7. Naturality and homotopy · PDF code p. 29 · EPUB c7.xhtml · [F23.depMapChain](F23.lean#L444)

```lean
theorem depMapChain (f : A → V) (p : x = y) (q : y = z) :
    congrArg f (p.trans q) = (congrArg f p).trans (congrArg f q)
```


## Theorem 7.2 · Naturality of a homotopy.

Given a homotopy H from f to g and a path p from x to y, the action of f on p followed by H y agrees with H x followed by the action of g on p.

Checked inline · 7. Naturality and homotopy · PDF code p. 30 · EPUB c7.xhtml · [F23.depNatural](F23.lean#L456)

```lean
theorem depNatural (f g : A → V) (H : depHom f g) (p : x = y) :
    (congrArg f p).trans (H y) = (H x).trans (congrArg g p)
```

- Checked inside [F23.depNatural / unitLaw](F23.lean#L458) · `{a b : V} (r : a = b) : rfl.trans r = r.trans rfl`

## Exercise 7.3 · Recovering the lower edge.

In the preceding square express the action of g on p using the upper edge and the two vertical edges. Verify the order by writing the starting vertex of each factor.

Checked inline · 7. Naturality and homotopy · PDF code p. 31 · EPUB c7.xhtml · [F23.depReadEdge](F23.lean#L470)

```lean
theorem depReadEdge (f g : A → V) (H : depHom f g) (p : x = y) :
    congrArg g p = (H x).symm.trans ((congrArg f p).trans (H y))
```

- Checked inside [F23.depReadEdge / cancel](F23.lean#L472) · `{a b c : V} (r : a = b) (s : b = c) : s = r.symm.trans (r.trans s)`

## Proposition 7.4 · Substitution into a context.

Given H from f to g, an input map k and an output map l, the composites that first apply k, then f or g, then l are homotopic.

Checked inline · 7. Naturality and homotopy · PDF code p. 32 · EPUB c7.xhtml · [F23.depContext](F23.lean#L493)

```lean
theorem depContext (f g : U → V) (H : depHom f g) (k : A → U) (l : V → W) :
    depHom (l ∘ f ∘ k) (l ∘ g ∘ k)
```


## Theorem 7.5 · Comparing two returns.

Suppose f goes from U to V, r goes back with r after f homotopic to the identity, and s goes back with f after s homotopic to the identity. Then r is homotopic to s.

Checked inline · 7. Naturality and homotopy · PDF code p. 32 · EPUB c7.xhtml · [F23.depTwoReturns](F23.lean#L504)

```lean
theorem depTwoReturns (f : U → V) (r s : V → U)
    (L : depHom (r ∘ f) id) (R : depHom (f ∘ s) id) : depHom r s
```


## Exercise 7.6 · Patching one-sided inverses.

With the hypotheses of Theorem 7.5 construct an isomorphism using r as the actual return function. Which inverse law still needs proof?

Checked inline · 7. Naturality and homotopy · PDF code p. 33 · EPUB c7.xhtml · [F23.depPatch](F23.lean#L515)

```lean
theorem depPatch (f : U → V) (r s : V → U)
    (L : depHom (r ∘ f) id) (R : depHom (f ∘ s) id) :
    ∃ e : Iso U V, e.go = f ∧ e.back = r
```


## Exercise 7.7 · Why the sides matter.

Give a function with two left inverses which are not homotopic.

Checked inline · 7. Naturality and homotopy · PDF code p. 33 · EPUB c7.xhtml · [F23.depUnequalReturns](F23.lean#L528)

```lean
theorem depUnequalReturns :
    ∃ r s : Option Bool → Bool,
      depHom (r ∘ some) id ∧ depHom (s ∘ some) id ∧ ¬ depHom r s
```

- Checked inside [F23.depUnequalReturns / fail](F23.lean#L534) · `: false = true`

## Theorem 8.1 · Sections determined by values.

Two sections of the same family are equal exactly when their values at every index are equal.

Checked inline · 8. Extensionality for sections · PDF code p. 34 · EPUB c8.xhtml · [F23.depByValues](F23.lean#L551)

```lean
theorem depByValues (B : A → Type v) (s t : (a : A) → B a) :
    s = t ↔ ∀ a, s a = t a
```


## Proposition 8.2 · The round trips.

Start with pointwise comparison h of two sections. Apply function extensionality and evaluate at any a. The resulting proof equals h at a. Conversely evaluating an equality p everywhere and reassembling the answers gives p.

Checked inline · 8. Extensionality for sections · PDF code p. 35 · EPUB c8.xhtml · [F23.depExtRound](F23.lean#L563)

```lean
theorem depExtRound (B : A → Type v) (s t : (a : A) → B a)
    (h : ∀ a, s a = t a) (p : s = t) :
    (∀ a, congrFun (funext h) a = h a) ∧
    funext (fun a => congrFun p a) = p
```


## Theorem 8.3 · Weak function extensionality.

A dependent product of types equipped with contractions has a contraction centered at the section of centers.

Checked inline · 8. Extensionality for sections · PDF code p. 36 · EPUB c8.xhtml · [F23.depWeakExt](F23.lean#L581)

```lean
theorem depWeakExt (B : A → Type v) (c : ∀ a, Contraction (B a)) :
    ∃ d : Contraction ((a : A) → B a), d.center = fun a => (c a).center
```


## Exercise 8.4 · Translating every answer.

Suppose B and C have the same keys, and for each key a an isomorphism e at a relates B a to C a. Construct an isomorphism of section types whose forward action uses these translations pointwise.

Checked inline · 8. Extensionality for sections · PDF code p. 36 · EPUB c8.xhtml · [F23.depTranslate](F23.lean#L593)

```lean
theorem depTranslate (B C : A → Type v) (e : ∀ a, Iso (B a) (C a)) :
    ∃ d : Iso ((a : A) → B a) ((a : A) → C a),
      ∀ s a, d.go s a = (e a).go (s a)
```


## Exercise 8.5 · Changing the keys.

Given an isomorphism e from U to V and a fixed answer type W, compare the tables from U to W with those from V to W. Find the forward and backward maps and prove they are inverse. Why should the forward map use the backward direction of e?

Checked inline · 8. Extensionality for sections · PDF code p. 37 · EPUB c8.xhtml · [F23.depReindex](F23.lean#L609)

```lean
theorem depReindex (e : Iso U V) (W : Type v) :
    ∃ d : Iso (U → W) (V → W),
      d.go = (fun s => s ∘ e.back) ∧ d.back = (fun t => t ∘ e.go)
```


## Proposition 8.6 · Transport in the domain.

Given an equality p from U to V, transport of a function s from U to W in the family of maps into W gives s precomposed with carry along the reverse of p.

Checked inline · 8. Extensionality for sections · PDF code p. 38 · EPUB c8.xhtml · [F23.depTransportDomain](F23.lean#L624)

```lean
theorem depTransportDomain (p : U = V) (s : U → W) :
    move (fun T => T → W) p s = s ∘ carry p.symm
```


## Exercise 8.7 · Transport at both ends.

Calculate transport of an endomorphism s of U in the family assigning each T the maps from T to itself, along p from U to V. Use the result to give a pointwise test for the transported map to agree with an endomorphism t of V.

Checked inline · 8. Extensionality for sections · PDF code p. 38 · EPUB c8.xhtml · [F23.depTransportEndo](F23.lean#L635)

```lean
theorem depTransportEndo (p : U = V) (s : U → U) (t : V → V) :
    move (fun T => T → T) p s = carry p ∘ s ∘ carry p.symm ∧
    (move (fun T => T → T) p s = t ↔ ∀ x, carry p (s x) = t (carry p x))
```


## Proposition 9.1 · Adding a witness.

For a fixed point a of T, the type T is a mere proposition exactly when it has a contraction centered at a.

Checked inline · 9. How much information survives? · PDF code p. 40 · EPUB c9.xhtml · [F23.depWithPoint](F23.lean#L663)

```lean
theorem depWithPoint (a : A) :
    depThin A ↔ ∃ c : Contraction A, c.center = a
```


## Proposition 9.2 · Where the hierarchy stops in Lean.

With the native equality of Lean every type satisfies the set condition.

Checked inline · 9. How much information survives? · PDF code p. 40 · EPUB c9.xhtml · [F23.depNativeLevel](F23.lean#L676)

```lean
theorem depNativeLevel (T : Type u) : depSet T
```


## Exercise 9.3 · Separating levels.

Give a mere proposition without a center and a set that fails to be a mere proposition.

Checked inline · 9. How much information survives? · PDF code p. 40 · EPUB c9.xhtml · [F23.depSeparate](F23.lean#L686)

```lean
theorem depSeparate :
    (depThin Empty ∧ ¬ Nonempty (Contraction Empty)) ∧
    (depSet Bool ∧ ¬ depThin Bool)
```

- Checked inside [F23.depSeparate / fail](F23.lean#L693) · `:= h false true`

## Lemma 9.4 · Indistinguishable successes.

The support of A is a mere proposition.

Checked inline · 9. How much information survives? · PDF code p. 41 · EPUB c9.xhtml · [F23.depAllSealed](F23.lean#L714)

```lean
theorem depAllSealed (A : Type u) : depThin (depSupport A)
```


## Theorem 9.5 · Universal property of support.

Given any mere proposition D and map f from A to D, there is a unique map g from the support of A to D whose value on each sealed a is f a.

Checked inline · 9. How much information survives? · PDF code p. 42 · EPUB c9.xhtml · [F23.depSupportRule](F23.lean#L735)

```lean
theorem depSupportRule {D : Type v} (h : depThin D) (f : A → D) :
    ∃ g : depSupport A → D, (∀ a, g (depSeal a) = f a) ∧
      ∀ k, (∀ a, k (depSeal a) = f a) → k = g
```


## Exercise 9.6 · A precise loss test.

Allow any target D. Characterize those functions f from A to D for which the prescribed computation on sealed inputs can still be satisfied.

Checked inline · 9. How much information survives? · PDF code p. 43 · EPUB c9.xhtml · [F23.depConstantTest](F23.lean#L750)

```lean
theorem depConstantTest {D : Type v} (f : A → D) :
    (∃ g : depSupport A → D, ∀ a, g (depSeal a) = f a) ↔
    ∀ a b, f a = f b
```


## Exercise 9.7 · Recovery and selection.

Show that a map from the support of Bool to Bool can be given, yet no such map recovers every original Boolean after sealing.

Checked inline · 9. How much information survives? · PDF code p. 43 · EPUB c9.xhtml · [F23.depNoRecovery](F23.lean#L768)

```lean
theorem depNoRecovery :
    Nonempty (depSupport Bool → Bool) ∧
    ¬ ∃ g : depSupport Bool → Bool, ∀ a, g (depSeal a) = a
```

- Checked inside [F23.depNoRecovery / fail](F23.lean#L773) · `: false = true`

## Theorem 9.8 · Support of a pair.

There is an isomorphism from the support of the product of U and V to the product of their supports. On a sealed pair the forward map returns the pair of sealed entries.

Checked inline · 9. How much information survives? · PDF code p. 44 · EPUB c9.xhtml · [F23.depPairSeal](F23.lean#L782)

```lean
theorem depPairSeal (U V : Type u) :
    ∃ e : Iso (depSupport (U × V)) (depSupport U × depSupport V),
      ∀ a b, e.go (depSeal (a,b)) = (depSeal a,depSeal b)
```

- Checked inside [F23.depPairSeal / thin](F23.lean#L785) · `: depThin (depSupport U × depSupport V)`
- Checked inside [F23.depPairSeal / maps](F23.lean#L788) · `: depThin (depSupport V → depSupport (U × V))`

## Theorem 10.1 · Embeddings and cancellation.

In the native setting, f is an embedding exactly when equality of f a and f b implies equality of a and b for every pair of inputs.

Checked inline · 10. Embeddings and images · PDF code p. 46 · EPUB c10.xhtml · [F23.depCancellation](F23.lean#L818)

```lean
theorem depCancellation (f : U → V) :
    depEmbed f ↔ ∀ a b, f a = f b → a = b
```


## Theorem 10.2 · Recovering unique preimages.

Given an embedding f and a certificate of surjectivity for f, an isomorphism with forward map f exists.

Checked inline · 10. Embeddings and images · PDF code p. 46 · EPUB c10.xhtml · [F23.depUniquePreimage](F23.lean#L835)

```lean
theorem depUniquePreimage (f : U → V) (e : depEmbed f) (s : depCover f) :
    ∃ i : Iso U V, i.go = f
```


## Exercise 10.3 · A certificate with no preference.

Give a map with a certificate of surjectivity which fails to be an embedding. Describe two different ways to make the certificate and prove the certificates equal.

Checked inline · 10. Embeddings and images · PDF code p. 47 · EPUB c10.xhtml · [F23.depTwoCertificates](F23.lean#L848)

```lean
theorem depTwoCertificates :
    let f := fun _ : Bool => ()
    (∃ s t : depCover f, s = t) ∧ ¬ depEmbed f
```

- Checked inside [F23.depTwoCertificates / fail](F23.lean#L857) · `:= (depCancellation f).mp e false true rfl`

## Lemma 10.4 · The second factor is an embedding.

For every f the projection from its image to V is an embedding.

Checked inline · 10. Embeddings and images · PDF code p. 48 · EPUB c10.xhtml · [F23.depImageProjection](F23.lean#L879)

```lean
theorem depImageProjection (f : U → V) : depEmbed (depInclude f)
```


## Theorem 10.5 · The first factor hits its image.

The map sending x to its canonical point of the image has a certificate of surjectivity, and the composite with projection equals f.

Checked inline · 10. Embeddings and images · PDF code p. 49 · EPUB c10.xhtml · [F23.depImageFactor](F23.lean#L891)

```lean
theorem depImageFactor (f : U → V) :
    Nonempty (depCover (depHit f)) ∧ depInclude f ∘ depHit f = f
```

- Checked inside [F23.depImageFactor / cancel](F23.lean#L897) · `:= (depCancellation _).mp (depImageProjection f)`

## Theorem 10.6 · The diagonal exists.

In such a square, if s has a certificate of surjectivity and m is an embedding, there is a diagonal d satisfying both d after s equals f and m after d equals g.

Checked inline · 10. Embeddings and images · PDF code p. 50 · EPUB c10.xhtml · [F23.depDiagonal](F23.lean#L910)

```lean
theorem depDiagonal (s : U → V) (m : W → A) (f : U → W) (g : V → A)
    (c : depCover s) (e : depEmbed m) (square : ∀ x, m (f x) = g (s x)) :
    ∃ d : V → W, d ∘ s = f ∧ m ∘ d = g
```


## Exercise 10.7 · Is the diagonal forced?

Show that either triangle alone determines d among maps with the same boundary. For the first triangle use only the certificate for s. For the second use only the embedding condition on m.

Checked inline · 10. Embeddings and images · PDF code p. 50 · EPUB c10.xhtml · [F23.depForced](F23.lean#L927)

```lean
theorem depForced (s : U → V) (m : W → A) (d k : V → W) :
    (depCover s → d ∘ s = k ∘ s → d = k) ∧
    (depEmbed m → m ∘ d = m ∘ k → d = k)
```

- Checked inside [F23.depForced / fromClass](F23.lean#L933) · `(q : depSupport (Fiber s y)) : d y = k y`
- Checked inside [F23.depForced / atX](F23.lean#L936) · `: d (s x.val) = k (s x.val)`

## Theorem 11.1 · The based path space.

For any x the total space of endpoints y equipped with a wrapped path from x to y has a contraction with center the pair of x and its reflexive path.

Checked inline · 11. The singleton criterion · PDF code p. 52 · EPUB c11.xhtml · [F23.depBased](F23.lean#L969)

```lean
theorem depBased (x : A) :
    ∃ c : Contraction (Sigma (depToken.{u,v} x)),
      c.center = ⟨x,depReflexive x⟩
```


## Lemma 11.2 · Moving the center.

Suppose the total space of B has a contraction c with arbitrary center. Then for every y and every d in B y there is a path from the pair ⟨x, b⟩ to ⟨y, d⟩.

Checked inline · 11. The singleton criterion · PDF code p. 53 · EPUB c11.xhtml · [F23.depRecenter](F23.lean#L985)

```lean
theorem depRecenter (B : A → Type v) (b : B x) (c : Contraction (Sigma B))
    (y : A) (d : B y) : (⟨x,b⟩ : Sigma B) = ⟨y,d⟩
```


## Lemma 11.3 · The projected path works.

For any path h from a dependent pair s to a pair t, transporting the second coordinate of s along the projection of h yields the second coordinate of t.

Checked inline · 11. The singleton criterion · PDF code p. 53 · EPUB c11.xhtml · [F23.depProjected](F23.lean#L1005)

```lean
theorem depProjected (B : A → Type v) (s t : Sigma B) (h : s = t) :
    move B (congrArg Sigma.fst h) s.2 = t.2
```


## Theorem 11.4 · A comparison from a contraction.

Given a contraction of the total space of B, for every y there is an isomorphism from the wrapped paths starting at x and ending at y to B y, with forward function depEncode and return function depDecode.

Checked inline · 11. The singleton criterion · PDF code p. 54 · EPUB c11.xhtml · [F23.depComparison](F23.lean#L1016)

```lean
theorem depComparison (B : A → Type v) (b : B x) (c : Contraction (Sigma B))
    (y : A) :
    ∃ e : Iso (depToken.{u,v} x y) (B y),
      e.go = depEncode B b y ∧ e.back = depDecode B b c y
```


## Exercise 11.5 · The converse with less data.

Assume only that for each y and d in B y some wrapped path from x to y encodes to d. Prove that the total space of B has a contraction at ⟨x, b⟩. Where does the logical sort of the target matter?

Checked inline · 11. The singleton criterion · PDF code p. 55 · EPUB c11.xhtml · [F23.depEnough](F23.lean#L1033)

```lean
theorem depEnough (B : A → Type v) (b : B x)
    (hit : ∀ y (d : B y), ∃ p, depEncode B b y p = d) :
    ∃ c : Contraction (Sigma B), c.center = ⟨x,b⟩
```


## Theorem 11.6 · The singleton criterion.

For a family B and distinguished b in B x, its total space admits a contraction exactly when, at every endpoint y, encoding from wrapped paths is the forward map of an isomorphism onto B y.

Checked inline · 11. The singleton criterion · PDF code p. 56 · EPUB c11.xhtml · [F23.depCriterion](F23.lean#L1047)

```lean
theorem depCriterion (B : A → Type v) (b : B x) :
    Nonempty (Contraction (Sigma B)) ↔
    ∀ y, ∃ e : Iso (depToken.{u,v} x y) (B y), e.go = depEncode B b y
```

- Checked inside [F23.depCriterion / hit](F23.lean#L1055) · `(y : A) (d : B y) : ∃ p, depEncode B b y p = d`

## Exercise 11.7 · A diagnostic using one fiber.

Suppose there exist two distinct comparisons at the same endpoint. Prove that no contraction of the total space exists in this native setting. Can one reuse the proof without proof irrelevance?

Checked inline · 11. The singleton criterion · PDF code p. 56 · EPUB c11.xhtml · [F23.depObstruction](F23.lean#L1067)

```lean
theorem depObstruction (B : A → Type v) (b d : B x) (h : b ≠ d) :
    ¬ Nonempty (Contraction (Sigma B))
```


## Lemma 12.1 · Computation at the seed.

The extension of a along a contraction evaluates at o to a.

Checked inline · 12. Induction from a distinguished witness · PDF code p. 58 · EPUB c12.xhtml · [F23.depAtOrigin](F23.lean#L1094)

```lean
theorem depAtOrigin (o : A) (c : Contraction A) (P : A → Type v) (a : P o) :
    depExtend o c P a o = a
```

- Checked inside [F23.depAtOrigin / cancel](F23.lean#L1096) · `{x y : A} (p : x = y) : p.symm.trans p = rfl`

## Lemma 12.2 · Recovering a section.

Given a section s of P, extending its value at o gives back s as a section.

Checked inline · 12. Induction from a distinguished witness · PDF code p. 58 · EPUB c12.xhtml · [F23.depRecoverSection](F23.lean#L1107)

```lean
theorem depRecoverSection (o : A) (c : Contraction A) (P : A → Type v)
    (s : (t : A) → P t) : depExtend o c P (s o) = s
```


## Exercise 12.3 · Eliminating dependence on the contraction.

For two contractions c and d of the same type and the same seed data, show that their extensions are equal as sections. Use only the two preceding laws after naming the section produced by d.

Checked inline · 12. Induction from a distinguished witness · PDF code p. 59 · EPUB c12.xhtml · [F23.depIndependent](F23.lean#L1118)

```lean
theorem depIndependent (o : A) (c d : Contraction A)
    (P : A → Type v) (a : P o) :
    depExtend o c P a = depExtend o d P a
```


## Theorem 12.4 · Induction detects contraction.

For any o in T, the existence of an induction operation based at o for all motives of a fixed universe is equivalent to the existence of a contraction of T.

Checked inline · 12. Induction from a distinguished witness · PDF code p. 60 · EPUB c12.xhtml · [F23.depDetect](F23.lean#L1139)

```lean
theorem depDetect (o : A) :
    Nonempty (depInduction.{u,v} o) ↔ Nonempty (Contraction A)
```


## Corollary 12.5 · Induction for comparisons.

Take o to be the pair of x and b in the total space of B. Induction at o for all type-valued motives in the lowest universe is available exactly when the canonical encoding map from wrapped paths to comparisons at every y is the forward map of an isomorphism.

Checked inline · 12. Induction from a distinguished witness · PDF code p. 60 · EPUB c12.xhtml · [F23.depCombinedRule](F23.lean#L1154)

```lean
theorem depCombinedRule (B : A → Type v) (b : B x) :
    Nonempty (depInduction.{max u v,0} (⟨x,b⟩ : Sigma B)) ↔
    ∀ y, ∃ e : Iso (depToken.{u,v} x y) (B y), e.go = depEncode B b y
```


## Theorem 12.6 · Induction on logical equivalences.

The total space of propositions Q equipped with a lifted logical equivalence from a fixed P admits induction based at the reflexive comparison, for motives in any given universe.

Checked inline · 12. Induction from a distinguished witness · PDF code p. 61 · EPUB c12.xhtml · [F23.depPropositional](F23.lean#L1176)

```lean
theorem depPropositional (P : Prop) :
    Nonempty (depInduction.{0,v} (depLogicOrigin P))
```

- Checked inside [F23.depPropositional / thin](F23.lean#L1183) · `(a b : depLogic P Q) : a = b`

## Exercise 12.7 · Testing a false principle.

Replace P by Bool, the endpoints by small types, and a comparison by an isomorphism from Bool. Disprove induction based at the identity isomorphism by using a comparison at just one endpoint.

Checked inline · 12. Induction from a distinguished witness · PDF code p. 62 · EPUB c12.xhtml · [F23.depBooleanFailure](F23.lean#L1195)

```lean
theorem depBooleanFailure :
    let e : Iso Bool Bool := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
    ¬ Nonempty (depInduction.{1,0} (⟨Bool,e⟩ : Sigma (Iso Bool)))
```

- Checked inside [F23.depBooleanFailure / twice](F23.lean#L1199) · `(b : Bool) : (!(!b)) = b`
- Checked inside [F23.depBooleanFailure / distinct](F23.lean#L1201) · `: e ≠ s`
- Checked inside [F23.depBooleanFailure / fail](F23.lean#L1203) · `: false = true`

## Example 13.1 · Two reports of one outcome.

Even with only one possible input and one possible output, there can be two distinct members of the displayed fiber if a comparison carries a Boolean label.

Checked inline · 13. What does univalence assert? · PDF code p. 66 · EPUB c13.xhtml · [F23.uaTwoReports](F23.lean#L1256)

```lean
theorem uaTwoReports :
    ∃ a b : UaFiber (id : Unit → Unit) (fun _ _ => Bool) (),
      a.1 = b.1 ∧ a ≠ b
```

- Checked inside [F23.uaTwoReports / bad](F23.lean#L1261) · `: false = true`

## Exercise 13.2 · What would make projection safe?

If every comparison R s t is a subsingleton in Lean, prove that equality of the first coordinates suffices for equality in the displayed fiber.

Checked inline · 13. What does univalence assert? · PDF code p. 66 · EPUB c13.xhtml · [F23.uaThinProjection](F23.lean#L1271)

```lean
theorem uaThinProjection {P : Type uf} {E : Type ug}
    {f : P → E} {R : E → E → Type uh} {e : E}
    (thin : ∀ s t, Subsingleton (R s t)) (a b : UaFiber f R e)
    (h : a.1 = b.1) : a = b
```

- Checked inside [F23.uaThinProjection / k](F23.lean#L1279) · `:= (thin (f p) e).elim r s`

## Exercise 13.3 · A map between fibers.

Given a way of converting any report in R to one in S at the same endpoints, construct a map of the two fibers over e preserving the input. Prove that the identity conversion gives the identity on the fiber.

Checked inline · 13. What does univalence assert? · PDF code p. 67 · EPUB c13.xhtml · [F23.uaKeepInput](F23.lean#L1298)

```lean
theorem uaKeepInput {P : Type uf} {E : Type ug}
    {f : P → E} {R S : E → E → Type uh} {e : E}
    (k : ∀ a b, R a b → S a b) (t : UaFiber f R e) :
    (uaChangeReport k t).1 = t.1 ∧
      uaChangeReport (R := R) (S := R) (fun _ _ => id) t = t
```


## Theorem 14.1 · Uniqueness against a given comparison.

In a chart over f, suppose p is any input and r compares f p to e. There is a D-comparison from the selected input over e to p. In particular the choice is independent up to D of the procedure that produced p.

Checked inline · 14. The center over an equivalence · PDF code p. 69 · EPUB c14.xhtml · [F23.uaAgainst](F23.lean#L1343)

```lean
theorem uaAgainst (c : UaChart f D R) (p : P) (e : E)
    (r : R (f p) e) : Nonempty (D (uaRead c e) p)
```


## Corollary 14.2 · Comparing two choices of centers.

Two charts over the same data f, D and R select D-related inputs over every e, even if they use different notions of comparison inside their fibers.

Checked inline · 14. The center over an equivalence · PDF code p. 70 · EPUB c14.xhtml · [F23.uaTwoChoices](F23.lean#L1353)

```lean
theorem uaTwoChoices (c d : UaChart f D R) (e : E) :
    Nonempty (D (uaRead c e) (uaRead d e))
```


## Example 14.3 · Reading a discrete chart.

When the forward map is an isomorphism between Lean types and comparisons are lifted equalities, the displayed chart selects its given inverse function.

Checked inline · 14. The center over an equivalence · PDF code p. 70 · EPUB c14.xhtml · [F23.uaDiscreteValue](F23.lean#L1381)

```lean
theorem uaDiscreteValue (e : Iso U V) : uaRead (uaDiscrete e) = e.back
```


## Exercise 14.4 · A section without uniqueness.

Find a map of Lean types with a chosen preimage for each output but no inverse that returns every input after applying the map.

Checked inline · 14. The center over an equivalence · PDF code p. 71 · EPUB c14.xhtml · [F23.uaSectionOnly](F23.lean#L1390)

```lean
theorem uaSectionOnly :
    ∃ k : Bool → Unit, (∃ s : Unit → Bool, ∀ y, k (s y) = y) ∧
      ¬ ∃ t : Unit → Bool, ∀ x, t (k x) = x
```

- Checked inside [F23.uaSectionOnly / bad](F23.lean#L1395) · `: false = true`

## Exercise 14.5 · Detecting an extra loop.

For a chart with D-comparisons implying ordinary equality, prove that the comparison map reflects equality. Derive this even if R has many reports between two outputs.

Checked inline · 14. The center over an equivalence · PDF code p. 71 · EPUB c14.xhtml · [F23.uaDetect](F23.lean#L1404)

```lean
theorem uaDetect (c : UaChart f D R) (sep : ∀ a b, D a b → a = b)
    {p q : P} (h : f p = f q) : p = q
```


## Theorem 15.1 · The special triangle.

For a chart with the stated coherence, the action of f on eta at p is the beta report over f p.

Checked inline · 15. The triangle hidden in a fiber · PDF code p. 74 · EPUB c15.xhtml · [F23.uaTriangleAt](F23.lean#L1444)

```lean
theorem uaTriangleAt (c : UaChart f D R) (t : UaTriangle c) (p : P) :
    t.act (uaEta c p) = uaBeta c (f p)
```

- Checked inside [F23.uaTriangleAt / h](F23.lean#L1446) · `:= t.face (f p) _ _ (c.reach (f p) ⟨p, c.refl (f p)⟩)`

## Exercise 15.2 · Test the orientation.

At fixed endpoints let reports form a group written additively, with the action on comparisons the identity. For incoming report r and outgoing report s, solve the face equation for the comparison h in the integer case. Does reversing the path of pairs change the sign?

Checked inline · 15. The triangle hidden in a fiber · PDF code p. 74 · EPUB c15.xhtml · [F23.uaIntegerFace](F23.lean#L1455)

```lean
theorem uaIntegerFace (h r s : Int) :
    (h + s = r ↔ h = r - s) ∧ s - r = -(r - s)
```


## Exercise 15.3 · A local repair.

In the integer calculation let a and b be reports for the same loop. Replace b by the composite of its inverse, a, and b. Show both that the correction returns a and that it leaves b unchanged precisely when the original triangle held.

Checked inline · 15. The triangle hidden in a fiber · PDF code p. 76 · EPUB c15.xhtml · [F23.uaRepair](F23.lean#L1477)

```lean
theorem uaRepair (a b : Int) :
    -b + a + b = a ∧ (-b + a + b = b ↔ a = b)
```


## Exercise 15.4 · One missing hypothesis.

Give two integer reports over the same input for which the special triangle fails when the action is the identity. Can the mere existence of both reports force their coherence?

Checked inline · 15. The triangle hidden in a fiber · PDF code p. 76 · EPUB c15.xhtml · [F23.uaIncompatible](F23.lean#L1487)

```lean
theorem uaIncompatible : ∃ a b : Int, id a ≠ b
```


## Theorem 16.1 · Computation on presented paths.

Suppose j respects each D-comparison by transport along its image under the action in a coherent triangle. Then extending j and evaluating at f p recovers j p.

Checked inline · 16. Induction on an equivalence · PDF code p. 79 · EPUB c16.xhtml · [F23.uaExtensionLaw](F23.lean#L1521)

```lean
theorem uaExtensionLaw (c : UaChart f D R) (t : UaTriangle c)
    (C : E → Type v) (act : ∀ a b, R a b → C a → C b)
    (j : ∀ p, C (f p))
    (law : ∀ a b (h : D a b), act _ _ (t.act h) (j a) = j b)
    (p : P) : uaExtend c C act j (f p) = j p
```


## Proposition 16.2 · Uniqueness among compatible extensions.

Let s be a section of C respecting the action of every output report. If s agrees with j at every f p, then s is the extension above.

Checked inline · 16. Induction on an equivalence · PDF code p. 80 · EPUB c16.xhtml · [F23.uaUniqueExtension](F23.lean#L1536)

```lean
theorem uaUniqueExtension (c : UaChart f D R) (C : E → Type v)
    (act : ∀ a b, R a b → C a → C b)
    (j : ∀ p, C (f p)) (s : ∀ e, C e)
    (nat : ∀ a b (r : R a b), act a b r (s a) = s b)
    (onPath : ∀ p, s (f p) = j p) :
    s = uaExtend c C act j
```


## Exercise 16.3 · The logical version.

If a predicate L on E is preserved by output reports, prove that L holds everywhere precisely when it holds on every f p. How much of the triangle calculation is needed?

Checked inline · 16. Induction on an equivalence · PDF code p. 80 · EPUB c16.xhtml · [F23.uaLogical](F23.lean#L1553)

```lean
theorem uaLogical (c : UaChart f D R) (L : E → Prop)
    (step : ∀ a b, R a b → L a → L b) :
    (∀ e, L e) ↔ ∀ p, L (f p)
```


## Exercise 16.4 · Detecting a false generalization.

Show that a property of Boolean automorphisms can hold at the identity yet fail at another automorphism. Choose a property whose failure is visible at a single point.

Checked inline · 16. Induction on an equivalence · PDF code p. 81 · EPUB c16.xhtml · [F23.uaFixedTarget](F23.lean#L1566)

```lean
theorem uaFixedTarget :
    ∃ L : Iso Bool Bool → Prop,
      (∀ e, e.go = id → L e) ∧ ∃ e, ¬ L e
```

- Checked inside [F23.uaFixedTarget / inv](F23.lean#L1569) · `(b : Bool) : (!(!b)) = b`

## Lemma 17.1 · One inverse law suffices.

Let i send U into V and let r return from V to U with r after i the identity pointwise. A contraction of V supplies a contraction of U with center the image under r of the old center.

Checked inline · 17. Why functions are determined pointwise · PDF code p. 84 · EPUB c17.xhtml · [F23.uaRetract](F23.lean#L1603)

```lean
theorem uaRetract (i : U → V) (r : V → U) (ret : ∀ x, r (i x) = x)
    (c : Contraction V) :
    ∃ d : Contraction U, d.center = r c.center
```


## Theorem 17.2 · The return calculation.

Extracting a section from its inserted splitting returns the given section.

Checked inline · 17. Why functions are determined pointwise · PDF code p. 84 · EPUB c17.xhtml · [F23.uaReturnSection](F23.lean#L1628)

```lean
theorem uaReturnSection (B : A → Type v) (s : ∀ a, B a) :
    uaExtract B (uaInsert B s) = s
```


## Exercise 17.3 · The weak conclusion.

Starting from an actual contraction of the type of splittings, obtain a contraction of the section type without invoking function extensionality.

Checked inline · 17. Why functions are determined pointwise · PDF code p. 85 · EPUB c17.xhtml · [F23.uaWeakConclusion](F23.lean#L1638)

```lean
theorem uaWeakConclusion (B : A → Type v) (c : Contraction (UaSplitting B)) :
    Nonempty (Contraction (∀ a, B a))
```


## Exercise 17.4 · Splitting paired outputs.

In Lean let two sections vary together as a pair of functions. Give the corresponding function to pointwise pairs and its inverse, with both inverse laws.

Checked inline · 17. Why functions are determined pointwise · PDF code p. 86 · EPUB c17.xhtml · [F23.uaPairOutputs](F23.lean#L1655)

```lean
theorem uaPairOutputs (B C : A → Type u) :
    ∃ e : Iso ((∀ a, B a) × (∀ a, C a)) (∀ a, B a × C a),
      ∀ s t a, e.go (s,t) a = (s a,t a)
```


## Lemma 18.1 · No point survives.

For any labeling e of B₀ by the Booleans, the induced toggle on B₀ has no fixed point.

Checked inline · 18. The symmetries of a uniform choice · PDF code p. 89 · EPUB c18.xhtml · [F23.uaNoFixed](F23.lean#L1697)

```lean
theorem uaNoFixed (e : Iso B₀ Bool) (x : B₀) : uaToggle e x ≠ x
```

- Checked inside [F23.uaNoFixed / k](F23.lean#L1699) · `:= congrArg e.go h`

## Theorem 18.2 · Labeling independence is impossible.

A rule selecting a point of B₀ from each Boolean labeling cannot be both insensitive to the choice of labeling and equivariant under reversing the two labels, provided at least one labeling exists.

Checked inline · 18. The symmetries of a uniform choice · PDF code p. 89 · EPUB c18.xhtml · [F23.uaNoChoice](F23.lean#L1719)

```lean
theorem uaNoChoice (e : Iso B₀ Bool) (s : Iso B₀ Bool → B₀)
    (indep : ∀ a b, s a = s b)
    (equiv : ∀ a, s (uaReverseLabels a) = uaToggle a (s a)) : False
```


## Exercise 18.3 · A rule that does use the labels.

Select the point labeled false. Check the reversal equation and exhibit failure of independence.

Checked inline · 18. The symmetries of a uniform choice · PDF code p. 90 · EPUB c18.xhtml · [F23.uaLabelledChoice](F23.lean#L1730)

```lean
theorem uaLabelledChoice (e : Iso B₀ Bool) :
    (uaReverseLabels e).back false = uaToggle e (e.back false) ∧
    (uaReverseLabels e).back false ≠ e.back false
```

- Checked inside [F23.uaLabelledChoice / h](F23.lean#L1733) · `: (uaReverseLabels e).back false = uaToggle e (e.back false)`

## Proposition 18.4 · The centralizer on two points.

An endomorphism of Bool commutes with negation exactly when it is the identity or negation.

Checked inline · 18. The symmetries of a uniform choice · PDF code p. 91 · EPUB c18.xhtml · [F23.uaCentralizer](F23.lean#L1749)

```lean
theorem uaCentralizer (g : Bool → Bool) :
    (∀ b, g (!b) = !(g b)) ↔ g = id ∨ g = Bool.not
```

- Checked inside [F23.uaCentralizer / k](F23.lean#L1753) · `: g true = !(g false)`

## Exercise 18.5 · Isomorphisms or all functions?

Require an endomorphism g of Bool to commute with every self-map, even a constant map. Determine g.

Checked inline · 18. The symmetries of a uniform choice · PDF code p. 91 · EPUB c18.xhtml · [F23.uaAllMaps](F23.lean#L1773)

```lean
theorem uaAllMaps (g : Bool → Bool) :
    (∀ (k : Bool → Bool) x, g (k x) = k (g x)) ↔ g = id
```


## Theorem 19.1 · Projection for proof fields.

The map taking an equality of subtype elements to equality of underlying points, in the lifted presentation, is an isomorphism.

Checked inline · 19. Subuniverses and the loss of information · PDF code p. 95 · EPUB c19.xhtml · [F23.uaSubtypeLaw](F23.lean#L1817)

```lean
theorem uaSubtypeLaw {L : U → Prop} (a b : Subtype L) :
    ∃ e : Iso (PLift (a = b)) (PLift (a.val = b.val)),
      e.go = uaForgetMark a b
```


## Exercise 19.2 · An inclusion on underlying carriers.

For a predicate L on U, send each subtype element to its underlying point. If two such functions into a subtype agree after projection, show that the functions already agree.

Checked inline · 19. Subuniverses and the loss of information · PDF code p. 95 · EPUB c19.xhtml · [F23.uaMapLift](F23.lean#L1832)

```lean
theorem uaMapLift {L : U → Prop} (s t : A → Subtype L)
    (h : ∀ x, (s x).val = (t x).val) : s = t
```


## Exercise 19.3 · An inclusion on objects with a chosen point.

Show that the Boolean interchange has no lift from the pointed set with mark false to itself. Give a change of target mark for which it lifts.

Checked inline · 19. Subuniverses and the loss of information · PDF code p. 96 · EPUB c19.xhtml · [F23.uaMarkMatters](F23.lean#L1843)

```lean
theorem uaMarkMatters :
    ¬ Pointed uaSwap false false ∧ Pointed uaSwap false true
```


## Proposition 19.4 · Lifting a restricted isomorphism.

Suppose e from U to V identifies membership in L with membership in M at the corresponding point. There is an isomorphism of subtypes lying over e.

Checked inline · 19. Subuniverses and the loss of information · PDF code p. 96 · EPUB c19.xhtml · [F23.uaRestrictIso](F23.lean#L1857)

```lean
theorem uaRestrictIso (e : Iso U V) (L : U → Prop) (M : V → Prop)
    (h : ∀ x, L x ↔ M (e.go x)) :
    ∃ k : Iso (Subtype L) (Subtype M), ∀ x, (k.go x).val = e.go x.val
```


## Lemma 20.1 · Cancel a final leg.

If two parallel arrows followed by the same arrow r give equal composites, the original arrows are equal.

Checked inline · 20. Paths as arrows · PDF code p. 99 · EPUB c20.xhtml · [F23.grpCancelTail](F23.lean#L1910)

```lean
theorem grpCancelTail (G : GrpBase O) (p q : G.Hom i j)
    (r : G.Hom j k) (h : G.seq p r = G.seq q r) : p = q
```

- Checked inside [F23.grpCancelTail / e](F23.lean#L1912) · `:= congrArg (fun t => G.seq t (G.inv r)) h`

## Exercise 20.2 · Cancel an initial leg.

Prove the corresponding cancellation for a common first arrow. Decide which way associativity has to be read.

Checked inline · 20. Paths as arrows · PDF code p. 99 · EPUB c20.xhtml · [F23.grpCancelHead](F23.lean#L1921)

```lean
theorem grpCancelHead (G : GrpBase O) (p : G.Hom i j)
    (q r : G.Hom j k) (h : G.seq p q = G.seq p r) : q = r
```

- Checked inside [F23.grpCancelHead / e](F23.lean#L1923) · `:= congrArg (fun t => G.seq (G.inv p) t) h`

## Proposition 20.3 · A single test for reversal.

If following p by q gives the stationary arrow at the source of p, then q is the specified inverse of p.

Checked inline · 20. Paths as arrows · PDF code p. 99 · EPUB c20.xhtml · [F23.grpReverseUnique](F23.lean#L1932)

```lean
theorem grpReverseUnique (G : GrpBase O) (p : G.Hom i j)
    (q : G.Hom j i) (h : G.seq p q = G.unit i) : q = G.inv p
```


## Corollary 20.4 · Turning twice.

Inverting an arrow twice returns the original arrow.

Checked inline · 20. Paths as arrows · PDF code p. 100 · EPUB c20.xhtml · [F23.grpDoubleTurn](F23.lean#L1942)

```lean
theorem grpDoubleTurn (G : GrpBase O) (p : G.Hom i j) :
    G.inv (G.inv p) = p
```


## Exercise 20.5 · Return from a composite.

Express the inverse of p then q using just the two individual inverses.

Checked inline · 20. Paths as arrows · PDF code p. 100 · EPUB c20.xhtml · [F23.grpReverseOrder](F23.lean#L1952)

```lean
theorem grpReverseOrder (G : GrpBase O) (p : G.Hom i j)
    (q : G.Hom j k) : G.inv (G.seq p q) = G.seq (G.inv q) (G.inv p)
```


## Theorem 20.6 · Multiplication seen from another station.

Conjugating a composite of loops has the same effect as composing their conjugates.

Checked inline · 20. Paths as arrows · PDF code p. 101 · EPUB c20.xhtml · [F23.grpConjProduct](F23.lean#L1973)

```lean
theorem grpConjProduct (G : GrpBase O) (p : G.Hom i j)
    (s t : G.Hom i i) :
    grpConj G p (G.seq s t) = G.seq (grpConj G p s) (grpConj G p t)
```


## Exercise 20.7 · No loss of loops.

Prove that conjugating along the reversed route undoes conjugation along the original route.

Checked inline · 20. Paths as arrows · PDF code p. 101 · EPUB c20.xhtml · [F23.grpConjUndo](F23.lean#L1986)

```lean
theorem grpConjUndo (G : GrpBase O) (p : G.Hom i j) (r : G.Hom i i) :
    grpConj G (G.inv p) (grpConj G p r) = r
```


## Lemma 21.1 · Reverse action.

Acting by p and then by its inverse restores every element of the source fiber.

Checked inline · 21. Families that remember a journey · PDF code p. 103 · EPUB c21.xhtml · [F23.grpActReturn](F23.lean#L2019)

```lean
theorem grpActReturn (F : GrpFamily G E) (p : G.Hom i j) (a : E i) :
    F.act (G.inv p) (F.act p a) = a
```


## Exercise 21.2 · Recover a target.

Begin in the target fiber instead. Verify the other inverse law without using double reversal.

Checked inline · 21. Families that remember a journey · PDF code p. 103 · EPUB c21.xhtml · [F23.grpActRecover](F23.lean#L2029)

```lean
theorem grpActRecover (F : GrpFamily G E) (p : G.Hom i j) (b : E j) :
    F.act p (F.act (G.inv p) b) = b
```


## Proposition 21.3 · Solve a transport equation.

Transport of a along p equals b if and only if transport of b along the inverse equals a.

Checked inline · 21. Families that remember a journey · PDF code p. 104 · EPUB c21.xhtml · [F23.grpActSolve](F23.lean#L2046)

```lean
theorem grpActSolve (F : GrpFamily G E) (p : G.Hom i j)
    (a : E i) (b : E j) :
    F.act p a = b ↔ F.act (G.inv p) b = a
```


## Theorem 21.4 · The difference loop.

For any two parallel arrows p and q and input a, the two outputs agree exactly when the loop p then the inverse of q fixes a.

Checked inline · 21. Families that remember a journey · PDF code p. 104 · EPUB c21.xhtml · [F23.grpDifference](F23.lean#L2065)

```lean
theorem grpDifference (F : GrpFamily G E) (p q : G.Hom i j) (a : E i) :
    F.act p a = F.act q a ↔ F.act (G.seq p (G.inv q)) a = a
```


## Exercise 21.5 · Route independence.

Show that the action depends only on endpoints for all possible trips exactly when all loops fix all inputs. Does the proof require that the base be connected?

Checked inline · 21. Families that remember a journey · PDF code p. 105 · EPUB c21.xhtml · [F23.grpRoutes](F23.lean#L2076)

```lean
theorem grpRoutes (F : GrpFamily G E) :
    (∀ (a b : O) (p q : G.Hom a b) (x : E a), F.act p x = F.act q x) ↔
    (∀ (a : O) (r : G.Hom a a) (x : E a), F.act r x = x)
```


## Proposition 21.6 · A change of labels.

If a section of F is coherent and a map from F to H is natural, applying that map in every fiber produces a coherent section of H.

Checked inline · 21. Families that remember a journey · PDF code p. 106 · EPUB c21.xhtml · [F23.grpMapSection](F23.lean#L2104)

```lean
theorem grpMapSection (F : GrpFamily G E) (H : GrpFamily G D)
    (s : ∀ a, E a) (hs : grpCoherent F s) (f : ∀ a, E a → D a)
    (hf : grpNatural F H f) : grpCoherent H (fun a => f a (s a))
```


## Exercise 21.7 · Reflecting coherence.

Suppose each component of a natural map is injective. Show that a choice is coherent if its image is coherent.

Checked inline · 21. Families that remember a journey · PDF code p. 106 · EPUB c21.xhtml · [F23.grpReflectSection](F23.lean#L2116)

```lean
theorem grpReflectSection (F : GrpFamily G E) (H : GrpFamily G D)
    (s : ∀ a, E a) (f : ∀ a, E a → D a) (hf : grpNatural F H f)
    (inj : ∀ a (x y : E a), f a x = f a y → x = y)
    (hs : grpCoherent H (fun a => f a (s a))) : grpCoherent F s
```


## Proposition 22.1 · Existence of paths.

Every univalent family is full.

Checked inline · 22. Which families can serve as universes? · PDF code p. 108 · EPUB c22.xhtml · [F23.grpOnto](F23.lean#L2155)

```lean
theorem grpOnto (F : GrpFamily G L) (uF : grpUnivalent F) :
    grpFull F
```

- Checked inside [F23.grpOnto / h](F23.lean#L2160) · `:= d.right e`

## Proposition 22.2 · Detection of paths.

Every univalent family is faithful.

Checked inline · 22. Which families can serve as universes? · PDF code p. 109 · EPUB c22.xhtml · [F23.grpDetect](F23.lean#L2170)

```lean
theorem grpDetect (F : GrpFamily G L) (uF : grpUnivalent F) :
    grpFaithful F
```

- Checked inside [F23.grpDetect / g](F23.lean#L2174) · `: d.go p = d.go q`

## Theorem 22.3 · Fullness and faithfulness suffice.

In Lean with classical choice, a full and faithful family is univalent in the stated sense.

Checked inline · 22. Which families can serve as universes? · PDF code p. 110 · EPUB c22.xhtml · [F23.grpCriterion](F23.lean#L2187)

```lean
theorem grpCriterion (F : GrpFamily G L) (onto : grpFull F)
    (inj : grpFaithful F) : grpUnivalent F
```

- Checked inside [F23.grpCriterion / hs](F23.lean#L2191) · `(e) : grpTransport F (s e) = e`

## Exercise 22.4 · The fiber test with data.

Suppose for every pair of objects and every isomorphism of their fibers we are given a contraction of the corresponding fiber of the comparison. Establish univalence by the extraction of Chapter 5.

Checked inline · 22. Which families can serve as universes? · PDF code p. 110 · EPUB c22.xhtml · [F23.grpGivenCenters](F23.lean#L2202)

```lean
theorem grpGivenCenters (F : GrpFamily G L)
    (h : ∀ a b (e : Iso (L a) (L b)),
      Contraction (Fiber (fun p : G.Hom a b => grpTransport F p) e)) :
    grpUnivalent F
```


## Lemma 22.5 · Extensionality of isomorphisms.

Two isomorphisms of sets agree if their forward functions give the same value at every input.

Checked inline · 22. Which families can serve as universes? · PDF code p. 111 · EPUB c22.xhtml · [F23.grpIsoExt](F23.lean#L2219)

```lean
theorem grpIsoExt (e d : Iso U V) (h : ∀ x, e.go x = d.go x) :
    e = d
```

- Checked inside [F23.grpIsoExt / hf](F23.lean#L2221) · `:= funext h`
- Checked inside [F23.grpIsoExt / hb](F23.lean#L2222) · `: e.back = d.back`
- Checked inside [F23.grpIsoExt / k](F23.lean#L2224) · `: d.go (e.back y) = y`

## Exercise 22.6 · Read a path from its action.

In a univalent family show that two parallel arrows agree if and only if every element gives identical outputs under them.

Checked inline · 22. Which families can serve as universes? · PDF code p. 112 · EPUB c22.xhtml · [F23.grpReadPath](F23.lean#L2238)

```lean
theorem grpReadPath (F : GrpFamily G L) (uF : grpUnivalent F)
    (p q : G.Hom i j) :
    p = q ↔ ∀ x, F.act p x = F.act q x
```


## Exercise 22.7 · When is a loop stationary?

Give a criterion involving only elements of the fiber for a loop of a univalent family to be stationary.

Checked inline · 22. Which families can serve as universes? · PDF code p. 112 · EPUB c22.xhtml · [F23.grpStationary](F23.lean#L2253)

```lean
theorem grpStationary (F : GrpFamily G L) (uF : grpUnivalent F)
    (p : G.Hom i i) :
    p = G.unit i ↔ ∀ x, F.act p x = x
```


## Lemma 23.1 · Identity and associativity.

Both unit laws and associativity hold for these composites.

Checked inline · 23. The groupoid of small sets · PDF code p. 114 · EPUB c23.xhtml · [F23.grpIsoLaws](F23.lean#L2287)

```lean
theorem grpIsoLaws {T : Type u} (e : Iso U V) (d : Iso V W)
    (c : Iso W T) :
    grpSeq (grpId U) e = e ∧ grpSeq e (grpId V) = e ∧
    grpSeq (grpSeq e d) c = grpSeq e (grpSeq d c)
```


## Exercise 23.2 · Reversal.

Verify the two inverse laws as equalities of isomorphisms. Which cancellation is used in each direction?

Checked inline · 23. The groupoid of small sets · PDF code p. 114 · EPUB c23.xhtml · [F23.grpIsoReturns](F23.lean#L2300)

```lean
theorem grpIsoReturns (e : Iso U V) :
    grpSeq e (grpInv e) = grpId U ∧ grpSeq (grpInv e) e = grpId V
```


## Proposition 23.3 · Compute the comparison.

For every isomorphism e of small sets, regarding it as an arrow and then taking its transport under decoding gives e itself.

Checked inline · 23. The groupoid of small sets · PDF code p. 115 · EPUB c23.xhtml · [F23.grpBeta](F23.lean#L2334)

```lean
theorem grpBeta (e : Iso U V) :
    grpTransport grpDecode (i := U) (j := V) e = e
```


## Theorem 23.4 · A univalent decoding.

The family of small sets over their groupoid of isomorphisms is univalent in the sense of Chapter 22.

Checked inline · 23. The groupoid of small sets · PDF code p. 116 · EPUB c23.xhtml · [F23.grpUniverse](F23.lean#L2344)

```lean
theorem grpUniverse : grpUnivalent grpDecode.{u}
```


## Example 23.5 · A path to a different representation.

The path given by the tag encoding takes true to the right injection. Reversing that path takes the left injection to false.

Checked inline · 23. The groupoid of small sets · PDF code p. 117 · EPUB c23.xhtml · [F23.grpTagRun](F23.lean#L2368)

```lean
theorem grpTagRun :
    grpDecode.act (a := Bool) (b := Sum Unit Unit) grpTag true =
      Sum.inr () ∧
    grpDecode.act (a := Sum Unit Unit) (b := Bool)
      (grpInv grpTag) (.inl ()) = false
```


## Exercise 23.6 · A pointed comparison.

Suppose e is a path between two codes and a and b are chosen points of their decodings. Reformulate compatibility of the chosen points as an assertion about every point in the target, using the singleton predicate.

Checked inline · 23. The groupoid of small sets · PDF code p. 117 · EPUB c23.xhtml · [F23.grpTagPoint](F23.lean#L2381)

```lean
theorem grpTagPoint (e : Iso U V) (a : U) (b : V) :
    grpDecode.act (a := U) (b := V) e a = b ↔
      ∀ y, e.back y = a ↔ y = b
```


## Lemma 24.1 · Composing certificates.

For two successive arrows of pairs, the composite of their base arrows satisfies the point condition between the outer pairs.

Checked inline · 24. The groupoid of elements · PDF code p. 119 · EPUB c24.xhtml · [F23.grpJoinCert](F23.lean#L2407)

```lean
theorem grpJoinCert (F : GrpFamily G E) {s t z : Sigma E}
    (p : grpAbove F s t) (q : grpAbove F t z) :
    F.act (G.seq p.val q.val) s.2 = z.2
```


## Exercise 24.2 · Reversing a certificate.

Show that the inverse of the underlying arrow carries the marked target back to the marked source.

Checked inline · 24. The groupoid of elements · PDF code p. 119 · EPUB c24.xhtml · [F23.grpReturnCert](F23.lean#L2418)

```lean
theorem grpReturnCert (F : GrpFamily G E) {s t : Sigma E}
    (p : grpAbove F s t) :
    F.act (G.inv p.val) t.2 = s.2
```


## Theorem 24.3 · Lift a route.

Given a base arrow p from i to j and a starting point x over i, there exists a point y over j and an arrow of pairs over p from the marked i to the marked j. Every such target point is the transport of x along p.

Checked inline · 24. The groupoid of elements · PDF code p. 121 · EPUB c24.xhtml · [F23.grpLiftRoute](F23.lean#L2448)

```lean
theorem grpLiftRoute (F : GrpFamily G E) (p : G.Hom i j) (x : E i) :
    (∃ y : E j, ∃ r : grpAbove F ⟨i,x⟩ ⟨j,y⟩, r.val = p) ∧
    ∀ (y : E j) (r : grpAbove F ⟨i,x⟩ ⟨j,y⟩),
      r.val = p → y = F.act p x
```


## Corollary 24.4 · Faithful projection.

For given endpoint pairs, arrows with equal projections agree.

Checked inline · 24. The groupoid of elements · PDF code p. 121 · EPUB c24.xhtml · [F23.grpProjectInjective](F23.lean#L2463)

```lean
theorem grpProjectInjective (F : GrpFamily G E) {s t : Sigma E}
    (p q : grpAbove F s t) (h : p.val = q.val) : p = q
```


## Exercise 24.5 · The stabilizer.

Which loops at i lift to loops at the pair formed from i and x?

Checked inline · 24. The groupoid of elements · PDF code p. 122 · EPUB c24.xhtml · [F23.grpStabilizer](F23.lean#L2473)

```lean
theorem grpStabilizer (F : GrpFamily G E) (x : E i) (p : G.Hom i i) :
    (∃ q : grpAbove F ⟨i,x⟩ ⟨i,x⟩, q.val = p) ↔ F.act p x = x
```


## Example 24.6 · The groupoid of pointed sets.

In the groupoid of elements of the decoding of Chapter 23, the arrows between two marked codes correspond bijectively to the isomorphisms that preserve the chosen points.

Checked inline · 24. The groupoid of elements · PDF code p. 122 · EPUB c24.xhtml · [F23.grpPointedUniverse](F23.lean#L2487)

```lean
theorem grpPointedUniverse (a : U) (b : V) :
    ∃ e : Iso ((grpElements grpDecode).Hom ⟨U,a⟩ ⟨V,b⟩)
      {p : Iso U V // Pointed p a b}, ∀ p, (e.go p).val = p.val
```


## Theorem 25.1 · Evaluation at one arrow.

Given a natural transformation from the representable at i to a set-valued family F, its value at any arrow p from i to j is obtained by transporting its value at the stationary arrow of i along p.

Checked inline · 25. How path induction works in the model · PDF code p. 124 · EPUB c25.xhtml · [F23.grpYonedaEval](F23.lean#L2514)

```lean
theorem grpYonedaEval (F : GrpFamily G L)
    (f : ∀ b, G.Hom i b → L b) (h : grpNatural (grpPaths G i) F f)
    (p : G.Hom i j) : f j p = F.act p (f i (G.unit i))
```

- Checked inside [F23.grpYonedaEval / w](F23.lean#L2517) · `:= h p (G.unit i)`

## Exercise 25.2 · Prescribe the value.

Given any x over i, construct a natural transformation with value x at the stationary arrow.

Checked inline · 25. How path induction works in the model · PDF code p. 124 · EPUB c25.xhtml · [F23.grpYonedaBuild](F23.lean#L2528)

```lean
theorem grpYonedaBuild (F : GrpFamily G L) (x : L i) :
    ∃ f : ∀ b, G.Hom i b → L b,
      grpNatural (grpPaths G i) F f ∧ f i (G.unit i) = x
```


## Corollary 25.3 · The uniqueness clause.

Two such natural transformations taking the same value at the stationary arrow are equal as families of functions.

Checked inline · 25. How path induction works in the model · PDF code p. 125 · EPUB c25.xhtml · [F23.grpYonedaUnique](F23.lean#L2541)

```lean
theorem grpYonedaUnique (F : GrpFamily G L)
    (f g : ∀ b, G.Hom i b → L b)
    (hf : grpNatural (grpPaths G i) F f)
    (hg : grpNatural (grpPaths G i) F g)
    (h : f i (G.unit i) = g i (G.unit i)) : f = g
```


## Proposition 25.4 · A unique route between diaries.

For any two diaries s and t with the same starting object, the type of arrows from s to t in the groupoid of diaries has a specified contraction.

Checked inline · 25. How path induction works in the model · PDF code p. 126 · EPUB c25.xhtml · [F23.grpDiaryCenter](F23.lean#L2567)

```lean
theorem grpDiaryCenter (G : GrpBase O) {i : O}
    (s t : Sigma (fun b => G.Hom i b)) :
    ∃ c : Contraction ((grpDiaries G i).Hom s t),
      c.center.val = G.seq (G.inv s.2) t.2
```

- Checked inside [F23.grpDiaryCenter / h](F23.lean#L2571) · `: G.seq s.2 (G.seq (G.inv s.2) t.2) = t.2`

## Exercise 25.5 · A shorter journey from the origin.

Construct the route from the stationary diary to a diary t without using an inverse.

Checked inline · 25. How path induction works in the model · PDF code p. 126 · EPUB c25.xhtml · [F23.grpFromOrigin](F23.lean#L2583)

```lean
theorem grpFromOrigin (G : GrpBase O) {i : O}
    (t : Sigma (fun b => G.Hom i b)) :
    ∃ p : (grpDiaries G i).Hom (grpOrigin G i) t, p.val = t.2
```


## Theorem 25.6 · Based elimination for set-valued motives.

Given such a family M and an output at the stationary diary, there exists a coherent section of M whose value there equals the given output.

Checked inline · 25. How path induction works in the model · PDF code p. 127 · EPUB c25.xhtml · [F23.grpBasedElim](F23.lean#L2598)

```lean
theorem grpBasedElim (G : GrpBase O) (i : O)
    {B : Sigma (fun b => G.Hom i b) → Type gw}
    (M : GrpFamily (grpDiaries G i) B) (d : B (grpOrigin G i)) :
    ∃ s : ∀ t, B t, grpCoherent M s ∧ s (grpOrigin G i) = d
```

- Checked inside [F23.grpBasedElim / h](F23.lean#L2606) · `: (grpDiaries G i).seq (r a) q = r b`

## Exercise 25.7 · Uniqueness from the computation at the origin.

Two coherent sections with the same origin value agree everywhere.

Checked inline · 25. How path induction works in the model · PDF code p. 128 · EPUB c25.xhtml · [F23.grpBasedUnique](F23.lean#L2616)

```lean
theorem grpBasedUnique (G : GrpBase O) (i : O)
    {B : Sigma (fun b => G.Hom i b) → Type gw}
    (M : GrpFamily (grpDiaries G i) B) (s t : ∀ a, B a)
    (hs : grpCoherent M s) (ht : grpCoherent M t)
    (h : s (grpOrigin G i) = t (grpOrigin G i)) : s = t
```


## Lemma 26.1 · Opposite images.

For any Boolean isomorphism, the image of true is the negation of the image of false.

Checked inline · 26. The two loops of a bit · PDF code p. 130 · EPUB c26.xhtml · [F23.grpOpposite](F23.lean#L2652)

```lean
theorem grpOpposite (p : Iso Bool Bool) : p.go true = !(p.go false)
```

- Checked inside [F23.grpOpposite / ne](F23.lean#L2653) · `: p.go false ≠ p.go true`
- Checked inside [F23.grpOpposite / e](F23.lean#L2655) · `: false = true`

## Proposition 26.2 · A complete measurement.

For any Boolean isomorphism p, the candidate selected by its value on false is p.

Checked inline · 26. The two loops of a bit · PDF code p. 130 · EPUB c26.xhtml · [F23.grpBitClass](F23.lean#L2667)

```lean
theorem grpBitClass (p : Iso Bool Bool) : grpBitLoop (p.go false) = p
```


## Exercise 26.3 · Count the loops.

Exhibit an isomorphism from the loop set at Bool in the groupoid of small sets to Bool, whose forward function records the result of transporting false.

Checked inline · 26. The two loops of a bit · PDF code p. 131 · EPUB c26.xhtml · [F23.grpLoopCount](F23.lean#L2681)

```lean
theorem grpLoopCount :
    ∃ e : Iso (grpSet.Hom Bool Bool) Bool,
      ∀ p, e.go p = grpDecode.act p false
```


## Theorem 26.4 · The parity law.

The bit measured on p then q is the exclusive disjunction of the bits measured on p and on q.

Checked inline · 26. The two loops of a bit · PDF code p. 132 · EPUB c26.xhtml · [F23.grpParity](F23.lean#L2700)

```lean
theorem grpParity (p q : Iso Bool Bool) :
    (grpSeq p q).go false = Bool.xor (p.go false) (q.go false)
```

- Checked inside [F23.grpParity / h](F23.lean#L2702) · `(a b : Bool) : (grpSeq (grpBitLoop a) (grpBitLoop b)).go false = Bool.xor a b`

## Exercise 26.5 · Pointing removes the ambiguity.

Show that every loop at the Boolean code marked by false is stationary in the groupoid of elements.

Checked inline · 26. The two loops of a bit · PDF code p. 132 · EPUB c26.xhtml · [F23.grpMarkedLoop](F23.lean#L2713)

```lean
theorem grpMarkedLoop (p : (grpElements grpDecode).Hom
    ⟨Bool,false⟩ ⟨Bool,false⟩) :
    p = (grpElements grpDecode).unit ⟨Bool,false⟩
```

- Checked inside [F23.grpMarkedLoop / h](F23.lean#L2717) · `: p.val.go false = false`
- Checked inside [F23.grpMarkedLoop / k](F23.lean#L2718) · `:= grpBitClass p.val`

## Counterexample 26.6 · No invariant label.

There is no Boolean fixed by every Boolean automorphism.

Checked inline · 26. The two loops of a bit · PDF code p. 133 · EPUB c26.xhtml · [F23.grpNoLabel](F23.lean#L2732)

```lean
theorem grpNoLabel : ¬ ∃ b : Bool, ∀ p : Iso Bool Bool, p.go b = b
```

- Checked inside [F23.grpNoLabel / k](F23.lean#L2734) · `:= h grpSwap`

## Exercise 26.7 · A precise comparison with native equality.

Show that none of the native equalities from Bool to Bool acts on false as the swap loop does.

Checked inline · 26. The two loops of a bit · PDF code p. 133 · EPUB c26.xhtml · [F23.grpDifferentInputs](F23.lean#L2743)

```lean
theorem grpDifferentInputs (h : Bool = Bool) :
    carry h false ≠ grpDecode.act (a := Bool) (b := Bool) grpSwap false
```


## Lemma 27.1 · The singleton automorphism.

Every isomorphism from Unit to itself is the identity.

Checked inline · 27. Breaking the comparison · PDF code p. 135 · EPUB c27.xhtml · [F23.grpUnitAuto](F23.lean#L2781)

```lean
theorem grpUnitAuto (p : Iso Unit Unit) : p = grpId Unit
```


## Proposition 27.2 · Too few paths.

For the trivial family with T a singleton and S the Booleans, the comparison is faithful and fails to be full.

Checked inline · 27. Breaking the comparison · PDF code p. 135 · EPUB c27.xhtml · [F23.grpTooFew](F23.lean#L2790)

```lean
theorem grpTooFew :
    grpFaithful (grpTrivial Unit Bool) ∧ ¬ grpFull (grpTrivial Unit Bool)
```

- Checked inside [F23.grpTooFew / k](F23.lean#L2797) · `: false = true`

## Exercise 27.3 · Too many paths.

Interchange T and S. Prove fullness and disprove faithfulness.

Checked inline · 27. Breaking the comparison · PDF code p. 136 · EPUB c27.xhtml · [F23.grpTooMany](F23.lean#L2806)

```lean
theorem grpTooMany :
    grpFull (grpTrivial Bool Unit) ∧ ¬ grpFaithful (grpTrivial Bool Unit)
```

- Checked inside [F23.grpTooMany / bad](F23.lean#L2812) · `:= h () () (grpId Bool) grpSwap rfl`
- Checked inside [F23.grpTooMany / k](F23.lean#L2813) · `: false = true`

## Counterexample 27.4 · Equal sizes, wrong action.

For every pair of objects in this last example there exists an isomorphism from the arrow set to the set of isomorphisms of the fibers. Yet the trivial family is not univalent.

Checked inline · 27. Breaking the comparison · PDF code p. 137 · EPUB c27.xhtml · [F23.grpCountTrap](F23.lean#L2826)

```lean
theorem grpCountTrap :
    (∀ a b, ∃ e : Iso ((grpOne Bool).Hom a b) (Iso Bool Bool),
      ∀ p, e.go p = p) ∧ ¬ grpUnivalent (grpTrivial Bool Bool)
```

- Checked inside [F23.grpCountTrap / k](F23.lean#L2834) · `: false = true`

## Theorem 27.5 · Repair by evaluation.

For every T, the family with the evaluation action is univalent.

Checked inline · 27. Breaking the comparison · PDF code p. 138 · EPUB c27.xhtml · [F23.grpEvaluationWorks](F23.lean#L2852)

```lean
theorem grpEvaluationWorks (T : Type) : grpUnivalent (grpEvaluate T)
```


## Exercise 27.6 · Detect the change by sections.

Give a coherent section for the trivial Boolean family and prove that the evaluation family on the same base has none.

Checked inline · 27. Breaking the comparison · PDF code p. 138 · EPUB c27.xhtml · [F23.grpSectionTest](F23.lean#L2862)

```lean
theorem grpSectionTest :
    (∃ s : Unit → Bool, grpCoherent (grpTrivial Bool Bool) s) ∧
    ¬ ∃ s : Unit → Bool, grpCoherent (grpEvaluate Bool) s
```


## Lemma 28.1 · The necessary condition.

Evaluation of a coherent section at any i is an invariant element of the fiber at i.

Checked inline · 28. Descent from a single fiber · PDF code p. 140 · EPUB c28.xhtml · [F23.grpEvalFixed](F23.lean#L2894)

```lean
theorem grpEvalFixed (F : GrpFamily G E) (s : ∀ a, E a)
    (hs : grpCoherent F s) (i : O) : grpFixed F i (s i)
```


## Exercise 28.2 · Independence of choices.

Given two route systems from i and an invariant x, show that the two extensions are equal as functions.

Checked inline · 28. Descent from a single fiber · PDF code p. 140 · EPUB c28.xhtml · [F23.grpRouteChoices](F23.lean#L2905)

```lean
theorem grpRouteChoices (F : GrpFamily G E) (r t : ∀ j, G.Hom i j)
    (x : E i) (hx : grpFixed F i x) :
    grpExtend F r x = grpExtend F t x
```


## Proposition 28.3 · The sufficient condition.

Given routes from i to every object, the extension of an invariant label is a coherent section taking that label at i.

Checked inline · 28. Descent from a single fiber · PDF code p. 141 · EPUB c28.xhtml · [F23.grpGlue](F23.lean#L2917)

```lean
theorem grpGlue (F : GrpFamily G E) (r : ∀ j, G.Hom i j)
    (x : E i) (hx : grpFixed F i x) :
    grpCoherent F (grpExtend F r x) ∧ grpExtend F r x i = x
```


## Lemma 28.4 · Reconstruct a section.

Evaluating a coherent section at the base and extending along any given routes from the base returns the original section.

Checked inline · 28. Descent from a single fiber · PDF code p. 141 · EPUB c28.xhtml · [F23.grpReglue](F23.lean#L2932)

```lean
theorem grpReglue (F : GrpFamily G E) (r : ∀ j, G.Hom i j)
    (s : ∀ a, E a) (hs : grpCoherent F s) : grpExtend F r (s i) = s
```


## Theorem 28.5 · Descent along a connected groupoid.

Given routes from a fixed base to all objects, evaluation at the base is an isomorphism between the set of coherent sections and the set of invariant elements in the base fiber, under the size convention just stated.

Checked inline · 28. Descent from a single fiber · PDF code p. 142 · EPUB c28.xhtml · [F23.grpDescent](F23.lean#L2947)

```lean
theorem grpDescent {B : O → Type gv} (F : GrpFamily G B)
    (r : ∀ j, G.Hom i j) :
    ∃ e : Iso {s : ∀ a, B a // grpCoherent F s}
      {x : B i // grpFixed F i x}, ∀ s, (e.go s).val = s.val i
```


## Exercise 28.6 · Moving the test.

If x is fixed by every loop at i, show that its transport along any p from i to j is fixed by every loop at j. Avoid choosing routes to the other objects.

Checked inline · 28. Descent from a single fiber · PDF code p. 143 · EPUB c28.xhtml · [F23.grpShiftFixed](F23.lean#L2965)

```lean
theorem grpShiftFixed (F : GrpFamily G E) (p : G.Hom i j)
    (x : E i) (hx : grpFixed F i x) : grpFixed F j (F.act p x)
```


## Exercise 28.7 · Intertwiners.

Suppose two natural transformations from F to H agree on the entire fiber at i. Given routes from i to every object, prove they agree everywhere. Explain why comparing their values only at the invariant elements of that fiber would leave a gap.

Checked inline · 28. Descent from a single fiber · PDF code p. 144 · EPUB c28.xhtml · [F23.grpDetermine](F23.lean#L2977)

```lean
theorem grpDetermine (F : GrpFamily G E) (H : GrpFamily G D)
    (r : ∀ j, G.Hom i j) (f g : ∀ j, E j → D j)
    (hf : grpNatural F H f) (hg : grpNatural F H g)
    (h : ∀ x, f i x = g i x) : f = g
```

- Checked inside [F23.grpDetermine / e](F23.lean#L2983) · `: F.act (r j) x = y`

## Lemma 29.1 · Cancellation.

For a relabeling e and old readings x and y, equality of their new labels is equivalent to equality of the readings.

Checked inline · 29. The commuting square determines transport · PDF code p. 146 · EPUB c29.xhtml · [F23.strCancel](F23.lean#L3028)

```lean
theorem strCancel (e : Iso U V) (x y : U) :
    e.go x = e.go y ↔ x = y
```


## Lemma 29.2 · The encoder determines the record.

Two isomorphisms from U to V whose forward functions agree at every input are equal.

Checked inline · 29. The commuting square determines transport · PDF code p. 147 · EPUB c29.xhtml · [F23.strIsoExt](F23.lean#L3041)

```lean
theorem strIsoExt (e d : Iso U V) (h : ∀ x, e.go x = d.go x) :
    e = d
```

- Checked inside [F23.strIsoExt / k](F23.lean#L3043) · `: e.back = d.back`
- Checked inside [F23.strIsoExt / l](F23.lean#L3047) · `: e.go = d.go`

## Theorem 29.3 · The square criterion.

Conjugating f by e gives g exactly when encoding after f agrees at every reading with applying g after encoding.

Checked inline · 29. The commuting square determines transport · PDF code p. 148 · EPUB c29.xhtml · [F23.strSquare](F23.lean#L3063)

```lean
theorem strSquare (e : Iso U V) (f : U → U) (g : V → V) :
    strConj e f = g ↔ ∀ x, e.go (f x) = g (e.go x)
```


## Exercise 29.4 · A missing label.

Use the constant function from the one-element type Unit to false. Give two distinct updates on Bool that both commute across this function with the identity update on Unit.

Checked inline · 29. The commuting square determines transport · PDF code p. 149 · EPUB c29.xhtml · [F23.strMissingLabel](F23.lean#L3082)

```lean
theorem strMissingLabel :
    ∃ g h : Bool → Bool, g ≠ h ∧
      ∀ x : Unit, let k := fun _ : Unit => false
                  k (id x) = g (k x) ∧ k (id x) = h (k x)
```

- Checked inside [F23.strMissingLabel / ht](F23.lean#L3088) · `: true = false`

## Proposition 29.5 · Changing scales twice.

Conjugation by a composite agrees with successive conjugations in travel order.

Checked inline · 29. The commuting square determines transport · PDF code p. 149 · EPUB c29.xhtml · [F23.strScale](F23.lean#L3097)

```lean
theorem strScale (e : Iso U V) (d : Iso V W) (f : U → U) :
    strConj (strThen e d) f = strConj d (strConj e f)
```


## Exercise 29.6 · A change of units for an entire library.

Construct an isomorphism from the type of all updates on U to the type of all updates on V whose forward map is conjugation by e.

Checked inline · 29. The commuting square determines transport · PDF code p. 150 · EPUB c29.xhtml · [F23.strLibrary](F23.lean#L3107)

```lean
theorem strLibrary (e : Iso U V) :
    ∃ a : Iso (U → U) (V → V), a.go = strConj e
```


## Theorem 29.7 · Fixed points correspond.

When the square of f and g commutes over a relabeling e, the two subtypes of fixed points are isomorphic via the given encoder.

Checked inline · 29. The commuting square determines transport · PDF code p. 150 · EPUB c29.xhtml · [F23.strFixed](F23.lean#L3127)

```lean
theorem strFixed (e : Iso U V) (f : U → U) (g : V → V)
    (h : ∀ x, e.go (f x) = g (e.go x)) :
    ∃ a : Iso {x // f x = x} {y // g y = y},
      ∀ x, (a.go x).val = e.go x.val
```


## Theorem 30.1 · The table criterion.

The table transported from m along e is n exactly when the encoder preserves the operation.

Checked inline · 30. Binary operations and their laws · PDF code p. 152 · EPUB c30.xhtml · [F23.strTableTest](F23.lean#L3170)

```lean
theorem strTableTest (e : Iso U V) (m : U → U → U)
    (n : V → V → V) : strTable e m = n ↔ strPres e.go m n
```


## Exercise 30.2 · Recover the decoder law.

If the encoder e preserves m and n, prove that the decoder preserves n and m.

Checked inline · 30. Binary operations and their laws · PDF code p. 152 · EPUB c30.xhtml · [F23.strDecoder](F23.lean#L3186)

```lean
theorem strDecoder (e : Iso U V) (m : U → U → U)
    (n : V → V → V) (h : strPres e.go m n) :
    strPres e.back n m
```


## Proposition 30.3 · Associativity descends along a relabeling.

If e preserves m and n and m is associative, then n is associative.

Checked inline · 30. Binary operations and their laws · PDF code p. 153 · EPUB c30.xhtml · [F23.strRebracket](F23.lean#L3204)

```lean
theorem strRebracket (e : Iso U V) (m : U → U → U)
    (n : V → V → V) (h : strPres e.go m n) (a : strAssoc m) :
    strAssoc n
```

- Checked inside [F23.strRebracket / k](F23.lean#L3207) · `:= strDecoder e m n h`

## Theorem 30.4 · Equality of transported semigroups.

Transport of a semigroup s along e gives t if and only if the encoder preserves the underlying products.

Checked inline · 30. Binary operations and their laws · PDF code p. 154 · EPUB c30.xhtml · [F23.strSemiTest](F23.lean#L3230)

```lean
theorem strSemiTest (e : Iso U V) (s : strSemi U) (t : strSemi V) :
    strCarrySemi e s = t ↔ strPres e.go s.val t.val
```


## Lemma 30.5 · Uniqueness of the unit.

Two elements a and b satisfying both unit laws for a single binary operation are equal, even without associativity.

Checked inline · 30. Binary operations and their laws · PDF code p. 154 · EPUB c30.xhtml · [F23.strOneUnit](F23.lean#L3245)

```lean
theorem strOneUnit (m : U → U → U) (a b : U)
    (ha : strUnit m a) (hb : strUnit m b) : a = b
```


## Exercise 30.6 · Is a unitality condition necessary?

Let e be an isomorphism of carriers preserving m and n. If a and b are their respective units, show that e sends a to b.

Checked inline · 30. Binary operations and their laws · PDF code p. 155 · EPUB c30.xhtml · [F23.strUnitImage](F23.lean#L3255)

```lean
theorem strUnitImage (e : Iso U V) (m : U → U → U)
    (n : V → V → V) (h : strPres e.go m n)
    (a : U) (b : V) (ha : strUnit m a) (hb : strUnit n b) :
    e.go a = b
```


## Counterexample 30.7 · A multiplicative map can miss the unit.

There is a multiplicative map from a one-element semigroup with unit to a Boolean semigroup with unit that fails to preserve the unit.

Checked inline · 30. Binary operations and their laws · PDF code p. 155 · EPUB c30.xhtml · [F23.strNonunital](F23.lean#L3272)

```lean
theorem strNonunital :
    ∃ (m : Unit → Unit → Unit) (n : Bool → Bool → Bool)
      (k : Unit → Bool), strAssoc m ∧ strAssoc n ∧ strUnit m () ∧
      strUnit n true ∧ strPres k m n ∧ k () ≠ true
```


## Proposition 31.1 · Round trips of carriers.

Composing e with its reverse in either order gives the identity relabeling of the appropriate carrier.

Checked inline · 31. Structures over a changing carrier · PDF code p. 157 · EPUB c31.xhtml · [F23.strRoundTrips](F23.lean#L3306)

```lean
theorem strRoundTrips (e : Iso U V) :
    strThen e (strRev e) = strId U ∧
    strThen (strRev e) e = strId V
```


## Theorem 31.2 · Choices also travel reversibly.

An action sends every relabeling e to an isomorphism of sets of choices, with inverse given by its action on the reverse of e.

Checked inline · 31. Structures over a changing carrier · PDF code p. 157 · EPUB c31.xhtml · [F23.strActionIso](F23.lean#L3317)

```lean
theorem strActionIso {S : Type u → Type v} (a : strAction S)
    (e : Iso U V) :
    ∃ k : Iso (S U) (S V), k.go = a.send e ∧
      k.back = a.send (strRev e)
```


## Exercise 31.3 · Two independent fields.

Given actions on S and T, construct an action on pairs of choices whose projections are the two prescribed actions.

Checked inline · 31. Structures over a changing carrier · PDF code p. 158 · EPUB c31.xhtml · [F23.strProduct](F23.lean#L3333)

```lean
theorem strProduct {S T : Type u → Type v}
    (a : strAction S) (b : strAction T) :
    ∃ c : strAction (fun X => S X × T X),
      ∀ {X Y} (e : Iso X Y) p, c.send e p =
        (a.send e p.1, b.send e p.2)
```


## Proposition 31.4 · Lifting an itinerary.

Given a total arrow from s to t and one from t to r, there is a unique total arrow from s to r over the specified composite.

Checked inline · 31. Structures over a changing carrier · PDF code p. 159 · EPUB c31.xhtml · [F23.strLiftComp](F23.lean#L3362)

```lean
theorem strLiftComp {S : Type u → Type v} (a : strAction S)
    {s : S U} {t : S V} {r : S W}
    (p : strArrow a s t) (q : strArrow a t r) :
    ∃ z : strArrow a s r, z.val = strThen p.val q.val ∧
      ∀ w : strArrow a s r, w.val = strThen p.val q.val → w = z
```

- Checked inside [F23.strLiftComp / h](F23.lean#L3367) · `: a.send (strThen p.val q.val) s = r`

## Exercise 31.5 · Reversing a total arrow.

Show that a relabeling sends s to t if and only if its reverse sends t to s.

Checked inline · 31. Structures over a changing carrier · PDF code p. 160 · EPUB c31.xhtml · [F23.strReverseTest](F23.lean#L3377)

```lean
theorem strReverseTest {S : Type u → Type v} (a : strAction S)
    (e : Iso U V) (s : S U) (t : S V) :
    a.send e s = t ↔ a.send (strRev e) t = s
```


## Theorem 31.6 · Independence of the chosen route.

Fix one relabeling e from U to V. All relabelings from U to V send s to the same choice as e exactly when every automorphism of U fixes s.

Checked inline · 31. Structures over a changing carrier · PDF code p. 161 · EPUB c31.xhtml · [F23.strDescent](F23.lean#L3398)

```lean
theorem strDescent {S : Type u → Type v} (a : strAction S)
    (e : Iso U V) (s : S U) :
    (∀ d : Iso U V, a.send d s = a.send e s) ↔
      ∀ k : Iso U U, a.send k s = s
```


## Lemma 32.1 · Restricting an isomorphism.

Let b be an isomorphism from P to Q. Suppose A holds at p exactly when B holds at the image of p. There is an isomorphism between the two subtypes whose forward map projects to b.

Checked inline · 32. The structure identity principle · PDF code p. 164 · EPUB c32.xhtml · [F23.strRestrict](F23.lean#L3438)

```lean
theorem strRestrict {P Q : Type u} (b : Iso P Q) (L : P → Prop)
    (R : Q → Prop) (h : ∀ p, L p ↔ R (b.go p)) :
    ∃ c : Iso {p // L p} {q // R q}, ∀ p, (c.go p).val = b.go p.val
```


## Exercise 32.2 · Why reflection?

Even for the identity on Unit, show that forward preservation alone need not give an isomorphism between the certified types.

Checked inline · 32. The structure identity principle · PDF code p. 164 · EPUB c32.xhtml · [F23.strOnlyForward](F23.lean#L3454)

```lean
theorem strOnlyForward :
    ∃ L R : Unit → Prop, (∀ x, L x → R (id x)) ∧
      ¬ Nonempty (Iso {x // L x} {y // R y})
```


## Theorem 32.3 · Structure identity for a set-valued action.

Let b identify a path type P with the isomorphisms from U to V. Suppose R on these isomorphisms characterizes exactly when the action sends s to t. Structured paths are isomorphic to the type of relabelings satisfying R. The forward comparison sends each path to its specified underlying relabeling.

Checked inline · 32. The structure identity principle · PDF code p. 165 · EPUB c32.xhtml · [F23.strPrinciple](F23.lean#L3477)

```lean
theorem strPrinciple {P : Type u} {S : Type u → Type v}
    (b : Iso P (Iso U V)) (a : strAction S) (s : S U) (t : S V)
    (R : Iso U V → Prop) (h : ∀ e, a.send e s = t ↔ R e) :
    ∃ c : Iso (strPath b a s t) {e // R e},
      ∀ p, (c.go p).val = b.go p.val
```


## Proposition 32.4 · Semigroup transport acts.

There is an action on semigroup structures whose transport along e is precisely strCarrySemi.

Checked inline · 32. The structure identity principle · PDF code p. 166 · EPUB c32.xhtml · [F23.strSemiAction](F23.lean#L3497)

```lean
theorem strSemiAction :
    ∃ a : strAction (fun X : Type u => strSemi X),
      ∀ {X Y} (e : Iso X Y) s, a.send e s = strCarrySemi e s
```


## Corollary 32.5 · Semigroup paths.

Given a comparison b as in Theorem 32.3 and semigroups s and t, paths certified by semigroup transport are isomorphic to multiplicative relabelings. The comparison projects to b.

Checked inline · 32. The structure identity principle · PDF code p. 167 · EPUB c32.xhtml · [F23.strSemiPaths](F23.lean#L3514)

```lean
theorem strSemiPaths {P : Type u} (b : Iso P (Iso U V))
    (s : strSemi U) (t : strSemi V) :
    ∃ c : Iso {p : P // strCarrySemi (b.go p) s = t}
      {e : Iso U V // strPres e.go s.val t.val},
      ∀ p, (c.go p).val = b.go p.val
```

- Checked inside [F23.strSemiPaths / cond](F23.lean#L3520) · `(e : Iso U V) : a.send e s = t ↔ strPres e.go s.val t.val`
- Checked inside [F23.strSemiPaths / hh](F23.lean#L3524) · `: (fun p => a.send (b.go p) s = t) = (fun p => strCarrySemi (b.go p) s = t)`

## Exercise 32.6 · The size of a loop type.

Consider the semigroup on Bool whose product returns its first input. Show that the type of multiplicative self-relabelings has two distinct elements.

Checked inline · 32. The structure identity principle · PDF code p. 168 · EPUB c32.xhtml · [F23.strTwoLoops](F23.lean#L3538)

```lean
theorem strTwoLoops :
    ∃ s : strSemi Bool,
      s.val = (fun x _ => x) ∧
      ∃ p q : {e : Iso Bool Bool // strPres e.go s.val s.val}, p ≠ q
```

- Checked inside [F23.strTwoLoops / k](F23.lean#L3542) · `(x : Bool) : (!(!x)) = x`
- Checked inside [F23.strTwoLoops / bad](F23.lean#L3548) · `: false = true`

## Theorem 33.1 · A displayed clock.

The relabeling of clocks defines an action, and its transport equation from c to d over e holds exactly when the forward map of e is a clock map.

Checked inline · 33. A clock with a chosen origin · PDF code p. 170 · EPUB c33.xhtml · [F23.strClockAction](F23.lean#L3591)

```lean
theorem strClockAction :
    ∃ a : strAction (fun X : Type u => strClock X),
      (∀ {X Y} (e : Iso X Y) c, a.send e c = strRelabel e c) ∧
      ∀ {X Y} (e : Iso X Y) c d,
        a.send e c = d ↔ strMap c d e.go
```


## Exercise 33.2 · Two successful tests that do not combine.

Find two Boolean clocks whose origins can be matched by a relabeling and whose updates can be intertwined by a relabeling, but for which there is no clock isomorphism.

Checked inline · 33. A clock with a chosen origin · PDF code p. 171 · EPUB c33.xhtml · [F23.strSeparate](F23.lean#L3617)

```lean
theorem strSeparate :
    ∃ c d : strClock Bool, (∃ e : Iso Bool Bool, e.go c.zero = d.zero)
      ∧ (∃ e : Iso Bool Bool, strInter c d e.go)
      ∧ ¬ Nonempty (strClockIso c d)
```

- Checked inside [F23.strSeparate / k](F23.lean#L3621) · `(x : Bool) : (!(!x)) = x`
- Checked inside [F23.strSeparate / bad](F23.lean#L3626) · `: false = true`

## Proposition 33.3 · Maps agree with the orbit.

Any clock map from c to d sends the reading of c at time n to the reading of d at time n.

Checked inline · 33. A clock with a chosen origin · PDF code p. 172 · EPUB c33.xhtml · [F23.strOrbit](F23.lean#L3647)

```lean
theorem strOrbit (c : strClock U) (d : strClock V) (f : U → V)
    (h : strMap c d f) (n : Nat) : f (strAt c n) = strAt d n
```


## Theorem 33.4 · Initiality.

For every clock d on a small set V in the lowest universe, there is exactly one clock map from strNat to d, namely the orbit function.

Checked inline · 33. A clock with a chosen origin · PDF code p. 173 · EPUB c33.xhtml · [F23.strInitial](F23.lean#L3660)

```lean
theorem strInitial {X : Type} (d : strClock X) :
    strMap strNat d (strAt d) ∧ ∀ f, strMap strNat d f → f = strAt d
```

- Checked inside [F23.strInitial / hn](F23.lean#L3665) · `: strAt strNat n = n`
- Checked inside [F23.strInitial / eq](F23.lean#L3669) · `:= strOrbit _ _ _ h n`

## Theorem 33.5 · Rigidity from an origin.

If c is generated, any two intertwiners from c to d agreeing at the origin agree as functions.

Checked inline · 33. A clock with a chosen origin · PDF code p. 174 · EPUB c33.xhtml · [F23.strRigid](F23.lean#L3688)

```lean
theorem strRigid (c : strClock U) (d : strClock V)
    (gen : strGenerated c) (f g : U → V)
    (hf : strInter c d f) (hg : strInter c d g)
    (h : f c.zero = g c.zero) : f = g
```

- Checked inside [F23.strRigid / agree](F23.lean#L3692) · `(n : Nat) : f (strAt c n) = g (strAt c n)`

## Exercise 33.6 · An invisible state.

Give two distinct endomorphisms of one clock which agree at every reading of its orbit.

Checked inline · 33. A clock with a chosen origin · PDF code p. 174 · EPUB c33.xhtml · [F23.strInvisible](F23.lean#L3706)

```lean
theorem strInvisible :
    ∃ (c : strClock Bool) (f g : Bool → Bool),
      strMap c c f ∧ strMap c c g ∧ f ≠ g ∧
        ∀ n, f (strAt c n) = g (strAt c n)
```

- Checked inside [F23.strInvisible / hf](F23.lean#L3711) · `: strMap c c id`
- Checked inside [F23.strInvisible / hg](F23.lean#L3712) · `: strMap c c (fun _ => false)`
- Checked inside [F23.strInvisible / bad](F23.lean#L3715) · `: true = false`

## Proposition 34.1 · Time translation.

If m and n are related in the kernel of c, then adding any common delay k on the right leaves the times related.

Checked inline · 34. The kernel of an orbit · PDF code p. 176 · EPUB c34.xhtml · [F23.strFuture](F23.lean#L3742)

```lean
theorem strFuture (c : strClock U) (m n : Nat)
    (h : strK c m n) (k : Nat) : strK c (m+k) (n+k)
```


## Exercise 34.2 · Equal futures with unequal pasts.

Find a generated clock where cancellation of a one-tick delay fails.

Checked inline · 34. The kernel of an orbit · PDF code p. 176 · EPUB c34.xhtml · [F23.strLostBit](F23.lean#L3754)

```lean
theorem strLostBit :
    ∃ c : strClock Bool, strGenerated c ∧ strK c 1 2 ∧ ¬ strK c 0 1
```

- Checked inside [F23.strLostBit / bad](F23.lean#L3762) · `: false = true`

## Proposition 34.3 · Maps can only add coincidences.

If there is a clock map from c to d, then the kernel of c is contained in the kernel of d.

Checked inline · 34. The kernel of an orbit · PDF code p. 177 · EPUB c34.xhtml · [F23.strKernelMap](F23.lean#L3771)

```lean
theorem strKernelMap (c : strClock U) (d : strClock V)
    (f : U → V) (h : strMap c d f) : strFiner c d
```


## Lemma 34.4 · The factorization equation.

For a schedule r on c and an inclusion of its kernel in the kernel of d, the reading map strRead sends the reading at n to the reading of d at n.

Checked inline · 34. The kernel of an orbit · PDF code p. 178 · EPUB c34.xhtml · [F23.strFactor](F23.lean#L3800)

```lean
theorem strFactor {c : strClock U} (r : strSchedule c)
    (d : strClock V) (h : strFiner c d) (n : Nat) :
    strRead r d (strAt c n) = strAt d n
```


## Theorem 34.5 · The reading map respects the clock.

Under the hypotheses of Lemma 34.4, the function strRead is a clock map.

Checked inline · 34. The kernel of an orbit · PDF code p. 178 · EPUB c34.xhtml · [F23.strReadMap](F23.lean#L3811)

```lean
theorem strReadMap {c : strClock U} (r : strSchedule c)
    (d : strClock V) (h : strFiner c d) :
    strMap c d (strRead r d)
```


## Exercise 34.6 · Remove the schedule from the conclusion.

With kernel inclusion as above show that any two schedules for the source yield equal reading maps into d.

Checked inline · 34. The kernel of an orbit · PDF code p. 179 · EPUB c34.xhtml · [F23.strIndependent](F23.lean#L3826)

```lean
theorem strIndependent {c : strClock U} (r s : strSchedule c)
    (d : strClock V) (h : strFiner c d) :
    strRead r d = strRead s d
```


## Corollary 34.7 · A homomorphism test.

For a generated clock c, the existence of a clock map to d is equivalent to inclusion of its kernel in the kernel of d. Such maps agree whenever they exist.

Checked inline · 34. The kernel of an orbit · PDF code p. 179 · EPUB c34.xhtml · [F23.strExistence](F23.lean#L3838)

```lean
theorem strExistence (c : strClock U) (d : strClock V)
    (gen : strGenerated c) :
    ((∃ f, strMap c d f) ↔ strFiner c d) ∧
    ∀ f g, strMap c d f → strMap c d g → f = g
```


## Lemma 35.1 · A pointed inverse.

If e is a carrier isomorphism and its forward map is a clock map from c to d, then its backward map is a clock map from d to c.

Checked inline · 35. Classifying generated clocks · PDF code p. 180 · EPUB c35.xhtml · [F23.strClockInverse](F23.lean#L3866)

```lean
theorem strClockInverse (c : strClock U) (d : strClock V)
    (e : Iso U V) (h : strMap c d e.go) :
    strMap d c e.back
```


## Exercise 35.2 · No nontrivial return map.

Let f map c to d and g map d to c as clocks. Prove that applying g after f returns every state of c if c is generated. Do we need generation of d?

Checked inline · 35. Classifying generated clocks · PDF code p. 181 · EPUB c35.xhtml · [F23.strReturnMap](F23.lean#L3881)

```lean
theorem strReturnMap (c : strClock U) (d : strClock V)
    (gen : strGenerated c) (f : U → V) (g : V → U)
    (hf : strMap c d f) (hg : strMap d c g) :
    ∀ x, g (f x) = x
```


## Theorem 35.3 · Classification by coincidences.

For generated clocks c and d there is a clock isomorphism precisely when the kernel relations agree at every pair of times.

Checked inline · 35. Classifying generated clocks · PDF code p. 181 · EPUB c35.xhtml · [F23.strClassify](F23.lean#L3895)

```lean
theorem strClassify (c : strClock U) (d : strClock V)
    (gc : strGenerated c) (gd : strGenerated d) :
    Nonempty (strClockIso c d) ↔ ∀ m n, strK c m n ↔ strK d m n
```


## Proposition 35.4 · The comparison is unique.

If c is generated then any two clock isomorphisms from c to d agree.

Checked inline · 35. Classifying generated clocks · PDF code p. 182 · EPUB c35.xhtml · [F23.strUniqueClock](F23.lean#L3918)

```lean
theorem strUniqueClock (c : strClock U) (d : strClock V)
    (gc : strGenerated c) (p q : strClockIso c d) : p = q
```

- Checked inside [F23.strUniqueClock / h](F23.lean#L3920) · `:= (strExistence c d gc).2 _ _ p.property q.property`

## Lemma 35.5 · Reading a class.

At time n the quotient clock displays the class of n.

Checked inline · 35. Classifying generated clocks · PDF code p. 183 · EPUB c35.xhtml · [F23.strQuotReading](F23.lean#L3944)

```lean
theorem strQuotReading (r : Setoid Nat) (h : strStable r) (n : Nat) :
    strAt (strQuot r h) n = Quotient.mk r n
```


## Theorem 35.6 · Realization.

The quotient clock is generated, and its kernel agrees with the prescribed relation on every pair of times.

Checked inline · 35. Classifying generated clocks · PDF code p. 184 · EPUB c35.xhtml · [F23.strRealize](F23.lean#L3958)

```lean
theorem strRealize (r : Setoid Nat) (h : strStable r) :
    strGenerated (strQuot r h) ∧
      ∀ i j, strK (strQuot r h) i j ↔ r.r i j
```


## Exercise 35.7 · The boundary of the classification.

Show that two clocks can have identical coincidence records even though their carriers are not isomorphic.

Checked inline · 35. Classifying generated clocks · PDF code p. 184 · EPUB c35.xhtml · [F23.strHiddenState](F23.lean#L3977)

```lean
theorem strHiddenState :
    ∃ (c : strClock Unit) (d : strClock Bool),
      (∀ m n, strK c m n ↔ strK d m n) ∧ ¬ Nonempty (Iso Unit Bool)
```

- Checked inside [F23.strHiddenState / still](F23.lean#L3980) · `{X : Type} (x : X) (n : Nat) : strAt ⟨x, id⟩ n = x`
- Checked inside [F23.strHiddenState / hb](F23.lean#L3990) · `: e.back false = e.back true`
- Checked inside [F23.strHiddenState / bad](F23.lean#L3991) · `: false = true`

## Lemma 36.1 · Iteration from the origin.

Every delay commutes with a tick and takes the origin to the orbit reading at that delay.

Checked inline · 36. Forgetting the origin · PDF code p. 186 · EPUB c36.xhtml · [F23.strIterate](F23.lean#L4019)

```lean
theorem strIterate (c : strClock U) (n : Nat) :
    strInter c c (strDelay c n) ∧ strDelay c n c.zero = strAt c n
```


## Proposition 36.2 · A local return gives a global period.

Suppose c is generated and its reading at time n is the origin. The delay by n is the identity function on all states.

Checked inline · 36. Forgetting the origin · PDF code p. 186 · EPUB c36.xhtml · [F23.strPeriod](F23.lean#L4032)

```lean
theorem strPeriod (c : strClock U) (gen : strGenerated c)
    (n : Nat) (h : strAt c n = c.zero) : strDelay c n = id
```


## Exercise 36.3 · A reversible step.

Suppose c is generated and returns to the origin after k plus one ticks. Construct a relabeling whose forward function is the tick.

Checked inline · 36. Forgetting the origin · PDF code p. 187 · EPUB c36.xhtml · [F23.strStepIso](F23.lean#L4043)

```lean
theorem strStepIso (c : strClock U) (gen : strGenerated c)
    (k : Nat) (h : strAt c (k+1) = c.zero) :
    ∃ e : Iso U U, e.go = c.tick
```

- Checked inside [F23.strStepIso / r](F23.lean#L4046) · `(x : U) : c.tick (strDelay c k x) = x`

## Lemma 36.4 · Realizing a destination.

Suppose c is generated and the tick is the forward map of a relabeling e. For each state x there exists an automorphism of the update taking the origin to x.

Checked inline · 36. Forgetting the origin · PDF code p. 187 · EPUB c36.xhtml · [F23.strReachSym](F23.lean#L4059)

```lean
theorem strReachSym (c : strClock U) (gen : strGenerated c)
    (e : Iso U U) (he : e.go = c.tick) (x : U) :
    ∃ p : strSym c, p.val.go c.zero = x
```


## Theorem 36.5 · A state for each symmetry.

For a generated clock with a positive return time, evaluation at the origin gives an isomorphism from the type of automorphisms of the update to the type of states.

Checked inline · 36. Forgetting the origin · PDF code p. 188 · EPUB c36.xhtml · [F23.strSymmetry](F23.lean#L4080)

```lean
theorem strSymmetry (c : strClock U) (gen : strGenerated c)
    (k : Nat) (h : strAt c (k+1) = c.zero) :
    ∃ b : Iso (strSym c) U, ∀ p, b.go p = p.val.go c.zero
```

- Checked inside [F23.strSymmetry / r](F23.lean#L4084) · `:= strReachSym c gen e he`
- Checked inside [F23.strSymmetry / hf](F23.lean#L4086) · `(x : U) : (f x).val.go c.zero = x`

## Theorem 36.6 · Commuting endomorphisms.

On a generated clock, any two functions f and g commuting with the tick commute with one another. A positive return time is unnecessary.

Checked inline · 36. Forgetting the origin · PDF code p. 189 · EPUB c36.xhtml · [F23.strAbelian](F23.lean#L4104)

```lean
theorem strAbelian (c : strClock U) (gen : strGenerated c)
    (f g : U → U) (hf : strInter c c f) (hg : strInter c c g)
    (x : U) : f (g x) = g (f x)
```

- Checked inside [F23.strAbelian / eq](F23.lean#L4108) · `:= strRigid c c gen _ _ hf (strIterate c n).1 (((strIterate c n).2.trans hn).symm)`
- Checked inside [F23.strAbelian / movePast](F23.lean#L4110) · `(m : Nat) : strDelay c m (g x) = g (strDelay c m x)`

## Exercise 36.7 · A direction that cannot be reversed.

The natural number clock is generated. Can a symmetry of its update take zero to one?

Checked inline · 36. Forgetting the origin · PDF code p. 190 · EPUB c36.xhtml · [F23.strNoShift](F23.lean#L4123)

```lean
theorem strNoShift :
    strGenerated strNat ∧ ¬ ∃ p : strSym strNat, p.val.go 0 = 1
```

- Checked inside [F23.strNoShift / gen](F23.lean#L4125) · `: strGenerated strNat`
- Checked inside [F23.strNoShift / eq](F23.lean#L4133) · `: p.val.go = Nat.succ`
- Checked inside [F23.strNoShift / bad](F23.lean#L4135) · `:= p.val.right 0`

## Lemma 37.1 · Reading a joined record.

Running the concatenation of two words u and v acts by running u first and then running v on its output.

Checked inline · 37. A circle given by its eliminator · PDF code p. 193 · EPUB c37.xhtml · [F23.cirJoin](F23.lean#L4178)

```lean
theorem cirJoin (e : Iso U U) (u v : List Bool) (a : U) :
    cirRun e (u ++ v) a = cirRun e v (cirRun e u a)
```


## Lemma 37.2 · Immediate reversal.

Inserting a sign d followed by its opposite before any word w leaves the result unchanged for every initial state.

Checked inline · 37. A circle given by its eliminator · PDF code p. 193 · EPUB c37.xhtml · [F23.cirCancel](F23.lean#L4190)

```lean
theorem cirCancel (e : Iso U U) (d : Bool) (w : List Bool) (a : U) :
    cirRun e (d :: (!d) :: w) a = cirRun e w a
```


## Exercise 37.3 · Erasing a detour.

Suppose an arbitrary prefix u precedes an immediate reversal and an arbitrary suffix v follows it. Prove that the whole word acts just like u followed by v.

Checked inline · 37. A circle given by its eliminator · PDF code p. 194 · EPUB c37.xhtml · [F23.cirDetour](F23.lean#L4202)

```lean
theorem cirDetour (e : Iso U U) (u v : List Bool) (d : Bool) (a : U) :
    cirRun e (u ++ d :: (!d) :: v) a = cirRun e (u ++ v) a
```


## Theorem 37.4 · Undoing a journey.

For every word w, running its return word after w restores the initial state.

Checked inline · 37. A circle given by its eliminator · PDF code p. 194 · EPUB c37.xhtml · [F23.cirUndo](F23.lean#L4219)

```lean
theorem cirUndo (e : Iso U U) (w : List Bool) (a : U) :
    cirRun e (cirReturn w) (cirRun e w a) = a
```

- Checked inside [F23.cirUndo / h](F23.lean#L4224) · `: cirReturn (d :: w) = cirReturn w ++ [!d]`

## Exercise 37.5 · Recover the initial state.

If two states give the same output after the same itinerary, prove that they were equal. Must the itinerary be reduced?

Checked inline · 37. A circle given by its eliminator · PDF code p. 195 · EPUB c37.xhtml · [F23.cirRecover](F23.lean#L4240)

```lean
theorem cirRecover (e : Iso U U) (w : List Bool) (a b : U)
    (h : cirRun e w a = cirRun e w b) : a = b
```

- Checked inside [F23.cirRecover / k](F23.lean#L4242) · `:= congrArg (cirRun e (cirReturn w)) h`

## Exercise 37.6 · A detector that misses two turns.

Use a two-point state space to distinguish a single forward step from the empty word. Show that the same detector cannot distinguish a pair of forward steps from the empty word, even when one can choose either initial state.

Checked inline · 37. A circle given by its eliminator · PDF code p. 195 · EPUB c37.xhtml · [F23.cirParityTest](F23.lean#L4252)

```lean
theorem cirParityTest :
    ∃ e : Iso Bool Bool, cirRun e [true] false ≠ cirRun e [] false ∧
      ∀ a, cirRun e [true,true] a = cirRun e [] a
```

- Checked inside [F23.cirParityTest / twice](F23.lean#L4255) · `(a : Bool) : (!(!a)) = a`

## Theorem 38.1 · Translation formula.

Starting at height k, the lift of w under the shift ends at k plus the displacement of w.

Checked inline · 38. The integer cover · PDF code p. 198 · EPUB c38.xhtml · [F23.cirTranslation](F23.lean#L4298)

```lean
theorem cirTranslation (w : List Bool) (k : Int) :
    cirRun cirShift w k = k + cirWind w
```

- Checked inside [F23.cirTranslation / step](F23.lean#L4303) · `: cirStep cirShift d k = k + cirDelta d`

## Lemma 38.2 · Displacement of a composite.

The displacement of u followed by v is the sum of their displacements.

Checked inline · 38. The integer cover · PDF code p. 199 · EPUB c38.xhtml · [F23.cirAdditive](F23.lean#L4313)

```lean
theorem cirAdditive (u v : List Bool) :
    cirWind (u ++ v) = cirWind u + cirWind v
```

- Checked inside [F23.cirAdditive / h](F23.lean#L4315) · `:= cirJoin cirShift u v 0`

## Exercise 38.3 · Sign of the return journey.

Determine the displacement of the return word using only the action of the integer cover and the fact that the return journey undoes the original one.

Checked inline · 38. The integer cover · PDF code p. 199 · EPUB c38.xhtml · [F23.cirNegative](F23.lean#L4325)

```lean
theorem cirNegative (w : List Bool) :
    cirWind (cirReturn w) = -cirWind w
```

- Checked inside [F23.cirNegative / h](F23.lean#L4327) · `:= cirUndo cirShift w 0`

## Exercise 38.4 · Two observers.

If lifts of u and v from one common height have equal endpoints, must they have equal endpoints from every common height? Give an exact criterion.

Checked inline · 38. The integer cover · PDF code p. 200 · EPUB c38.xhtml · [F23.cirObservers](F23.lean#L4337)

```lean
theorem cirObservers (u v : List Bool) (k : Int) :
    cirRun cirShift u k = cirRun cirShift v k ↔
    cirWind u = cirWind v ∧
    ∀ j, cirRun cirShift u j = cirRun cirShift v j
```

- Checked inside [F23.cirObservers / same](F23.lean#L4344) · `: cirWind u = cirWind v`

## Theorem 38.5 · Unique recorded lift.

A list of heights is a valid lift of w from k exactly when it equals the list computed by cirTrace.

Checked inline · 38. The integer cover · PDF code p. 201 · EPUB c38.xhtml · [F23.cirUniqueTrace](F23.lean#L4369)

```lean
theorem cirUniqueTrace (w : List Bool) (k : Int) (t : List Int) :
    cirFollows w k t ↔ t = cirTrace w k
```


## Example 38.6 · A corrupted record.

Take a forward step, a backward step and another forward step from height three. The correct list of heights is four, three, four. A record giving four, five, four has the correct final height but fails the lift test.

Checked inline · 38. The integer cover · PDF code p. 201 · EPUB c38.xhtml · [F23.cirBadTrace](F23.lean#L4390)

```lean
theorem cirBadTrace :
    cirTrace [true,false,true] 3 = [4,3,4] ∧
    ¬ cirFollows [true,false,true] 3 [4,5,4]
```


## Lemma 39.1 · Repeated steps.

The displacement of n copies of a fixed sign is n for the forward sign and minus n for the backward sign, interpreted as integers.

Checked inline · 39. Encoding paths by their endpoints · PDF code p. 204 · EPUB c39.xhtml · [F23.cirCopies](F23.lean#L4432)

```lean
theorem cirCopies (d : Bool) (n : Nat) :
    cirWind (List.replicate n d) = if d then (n : Int) else -(n : Int)
```


## Theorem 39.2 · Every code is attained.

The displacement of the normal word for k is k, for every integer k.

Checked inline · 39. Encoding paths by their endpoints · PDF code p. 205 · EPUB c39.xhtml · [F23.cirAttain](F23.lean#L4446)

```lean
theorem cirAttain (k : Int) : cirWind (cirPower k) = k
```


## Exercise 39.3 · Connecting two heights.

Find a normal word taking a given height i to j, and prove that the integer specifying such a normal word is unique.

Checked inline · 39. Encoding paths by their endpoints · PDF code p. 205 · EPUB c39.xhtml · [F23.cirHeights](F23.lean#L4459)

```lean
theorem cirHeights (i j k : Int) :
    cirRun cirShift (cirPower k) i = j ↔ k = j - i
```


## Lemma 39.4 · Every reversible detector respects the relation.

If two words are related by cirRel, they act identically at every state for every isomorphism e.

Checked inline · 39. Encoding paths by their endpoints · PDF code p. 207 · EPUB c39.xhtml · [F23.cirSound](F23.lean#L4483)

```lean
theorem cirSound (e : Iso U U) {u v : List Bool} (h : cirRel u v) (a : U) :
    cirRun e u a = cirRun e v a
```


## Corollary 39.5 · Displacement survives cancellation.

Related words have the same displacement.

Checked inline · 39. Encoding paths by their endpoints · PDF code p. 207 · EPUB c39.xhtml · [F23.cirInvariant](F23.lean#L4498)

```lean
theorem cirInvariant {u v : List Bool} (h : cirRel u v) :
    cirWind u = cirWind v
```

- Checked inside [F23.cirInvariant / test](F23.lean#L4500) · `:= cirSound cirShift h 0`

## Exercise 39.6 · Distinct normal forms.

Show that two normal words are related precisely when their integer codes agree.

Checked inline · 39. Encoding paths by their endpoints · PDF code p. 207 · EPUB c39.xhtml · [F23.cirSeparate](F23.lean#L4509)

```lean
theorem cirSeparate (i j : Int) :
    cirRel (cirPower i) (cirPower j) ↔ i = j
```

- Checked inside [F23.cirSeparate / k](F23.lean#L4513) · `:= cirInvariant h`

## Lemma 40.1 · One step of normalization.

Prepending d to the normal word for k gives a word related to the normal word for the contribution of d plus k.

Checked inline · 40. Decoding and the fundamental group · PDF code p. 210 · EPUB c40.xhtml · [F23.cirOneStep](F23.lean#L4545)

```lean
theorem cirOneStep (d : Bool) (k : Int) :
    cirRel (d :: cirPower k) (cirPower (cirDelta d + k))
```

- Checked inside [F23.cirOneStep / h](F23.lean#L4553) · `: cirDelta false + Int.ofNat (n+1) = Int.ofNat n`
- Checked inside [F23.cirOneStep / h](F23.lean#L4558) · `: cirDelta true + Int.ofNat n = Int.ofNat (n+1)`
- Checked inside [F23.cirOneStep / h](F23.lean#L4565) · `: cirDelta false + Int.negSucc n = Int.negSucc (n+1)`
- Checked inside [F23.cirOneStep / h](F23.lean#L4573) · `: cirDelta true + Int.negSucc (n+1) = Int.negSucc n`

## Theorem 40.2 · Existence of normal form.

Every word is related to the normal word for its displacement.

Checked inline · 40. Decoding and the fundamental group · PDF code p. 211 · EPUB c40.xhtml · [F23.cirNormal](F23.lean#L4585)

```lean
theorem cirNormal (w : List Bool) : cirRel w (cirPower (cirWind w))
```


## Corollary 40.3 · Classification of records.

Two words are related by local cancellation exactly when their displacements are equal.

Checked inline · 40. Decoding and the fundamental group · PDF code p. 212 · EPUB c40.xhtml · [F23.cirClassify](F23.lean#L4596)

```lean
theorem cirClassify (u v : List Bool) : cirRel u v ↔ cirWind u = cirWind v
```

- Checked inside [F23.cirClassify / h](F23.lean#L4600) · `:= cirNormal u`

## Exercise 40.4 · The universal test.

Prove that two words are related if and only if they give equal results in every reversible detector with state type in the lowest universe, for every initial state.

Checked inline · 40. Decoding and the fundamental group · PDF code p. 212 · EPUB c40.xhtml · [F23.cirAllTests](F23.lean#L4610)

```lean
theorem cirAllTests (u v : List Bool) :
    cirRel u v ↔ ∀ (D : Type) (e : Iso D D) (a : D),
      cirRun e u a = cirRun e v a
```


## Theorem 40.5 · Integer coordinates on the quotient.

The index and representative maps are inverse, so they specify an isomorphism from the quotient of words to the integers.

Checked inline · 40. Decoding and the fundamental group · PDF code p. 213 · EPUB c40.xhtml · [F23.cirCoordinates](F23.lean#L4639)

```lean
theorem cirCoordinates :
    ∃ e : Iso cirLoops Int, e.go = cirIndex ∧ e.back = cirRepresent
```


## Exercise 40.6 · Checking multiplication.

Show that multiplying the classes of u and v gives the class of their concatenation.

Checked inline · 40. Decoding and the fundamental group · PDF code p. 214 · EPUB c40.xhtml · [F23.cirProduct](F23.lean#L4658)

```lean
theorem cirProduct (u v : List Bool) :
    cirMultiply (cirClass u) (cirClass v) = cirClass (u ++ v)
```


## Exercise 40.7 · Why can we exchange the words?

Show that u followed by v and v followed by u always give the same class. Exhibit two words for which the corresponding lists differ.

Checked inline · 40. Decoding and the fundamental group · PDF code p. 214 · EPUB c40.xhtml · [F23.cirExchange](F23.lean#L4670)

```lean
theorem cirExchange (u v : List Bool) :
    cirClass (u ++ v) = cirClass (v ++ u) ∧
    ([true] ++ [false] : List Bool) ≠ [false] ++ [true]
```


## Theorem 41.1 · Action law.

The integer zero acts as the identity, and acting first by i and then by j gives the action of i plus j.

Checked inline · 41. Monodromy and sections · PDF code p. 216 · EPUB c41.xhtml · [F23.cirActionLaw](F23.lean#L4705)

```lean
theorem cirActionLaw (e : Iso U U) (i j : Int) (a : U) :
    cirAct e 0 a = a ∧ cirAct e (i+j) a = cirAct e j (cirAct e i a)
```

- Checked inside [F23.cirActionLaw / h](F23.lean#L4708) · `: cirRel (cirPower (i+j)) (cirPower i ++ cirPower j)`

## Exercise 41.2 · Testing one step.

Show that the equivariance condition for the forward generators also implies commutation with the backward generators.

Checked inline · 41. Monodromy and sections · PDF code p. 217 · EPUB c41.xhtml · [F23.cirBackwards](F23.lean#L4719)

```lean
theorem cirBackwards {V : Type v} (e : Iso U U) (d : Iso V V) (f : U → V)
    (h : cirEquivariant e d f) (a : U) :
    f (e.back a) = d.back (f a)
```

- Checked inside [F23.cirBackwards / k](F23.lean#L4722) · `:= congrArg d.back (h (e.back a))`

## Proposition 41.3 · Equivariance along a record.

If f commutes with the two forward generators, applying f after running any word in the first detector yields the same state as running that word in the second detector starting at the image under f.

Checked inline · 41. Monodromy and sections · PDF code p. 217 · EPUB c41.xhtml · [F23.cirEquivRun](F23.lean#L4732)

```lean
theorem cirEquivRun {V : Type v} (e : Iso U U) (d : Iso V V) (f : U → V)
    (h : cirEquivariant e d f) (w : List Bool) (a : U) :
    f (cirRun e w a) = cirRun d w (f a)
```

- Checked inside [F23.cirEquivRun / step](F23.lean#L4738) · `: f (cirStep e b a) = cirStep d b (f a)`

## Theorem 41.4 · Evaluation at zero.

For every a in U there is a unique equivariant function from the integer shift to e taking zero to a.

Checked inline · 41. Monodromy and sections · PDF code p. 218 · EPUB c41.xhtml · [F23.cirFreeOrbit](F23.lean#L4754)

```lean
theorem cirFreeOrbit (e : Iso U U) (a : U) :
    ∃ f : Int → U, cirEquivariant cirShift e f ∧ f 0 = a ∧
      ∀ g, cirEquivariant cirShift e g → g 0 = a → g = f
```

- Checked inside [F23.cirFreeOrbit / h](F23.lean#L4762) · `:= cirEquivRun cirShift e g hg (cirPower k) 0`

## Corollary 41.5 · Symmetries of the integer cover.

A function from the integers to themselves commutes with successor precisely when it translates each k by its value at zero.

Checked inline · 41. Monodromy and sections · PDF code p. 219 · EPUB c41.xhtml · [F23.cirDeck](F23.lean#L4772)

```lean
theorem cirDeck (f : Int → Int) :
    cirEquivariant cirShift cirShift f ↔ ∀ k, f k = f 0 + k
```

- Checked inside [F23.cirDeck / run](F23.lean#L4776) · `:= cirEquivRun cirShift cirShift f h (cirPower k) 0`

## Exercise 41.6 · Fixed for one step or for all?

Prove that an entry a fixed by the forward map of e is fixed by the action of every recorded word, and conversely.

Checked inline · 41. Monodromy and sections · PDF code p. 220 · EPUB c41.xhtml · [F23.cirFixed](F23.lean#L4789)

```lean
theorem cirFixed (e : Iso U U) (a : U) :
    e.go a = a ↔ ∀ w, cirRun e w a = a
```

- Checked inside [F23.cirFixed / inv](F23.lean#L4793) · `: e.back a = a`
- Checked inside [F23.cirFixed / step](F23.lean#L4797) · `: cirStep e b a = a`

## Exercise 41.7 · Where the putative section breaks.

A proposed section of the integer cover chooses a height at b and tries to extend it around the generator. Show that no choice of height meets the required condition. Explain why this is compatible with Theorem 41.4.

Checked inline · 41. Monodromy and sections · PDF code p. 220 · EPUB c41.xhtml · [F23.cirNoSection](F23.lean#L4810)

```lean
theorem cirNoSection :
    (¬ ∃ k, cirShift.go k = k) ∧ cirEquivariant cirShift cirShift id
```


## Lemma 42.1 · Returning to a representative.

Reducing the underlying integer of a sheet yields the original sheet.

Checked inline · 42. Finite covers and winding · PDF code p. 222 · EPUB c42.xhtml · [F23.cirInRange](F23.lean#L4837)

```lean
theorem cirInRange {m : Int} (hm : 0 < m) (x : cirSheet m) :
    cirReduce hm x.val = x
```


## Lemma 42.2 · Reduction is equivariant.

Reduction modulo m takes the integer shift to the rotation on m sheets.

Checked inline · 42. Finite covers and winding · PDF code p. 223 · EPUB c42.xhtml · [F23.cirReductionLaw](F23.lean#L4868)

```lean
theorem cirReductionLaw {m : Int} (hm : 0 < m) :
    cirEquivariant cirShift (cirRotate hm) (cirReduce hm)
```


## Theorem 42.3 · Finite lifting formula.

A word w starting at sheet x ends at the reduction of the integer x plus the displacement of w.

Checked inline · 42. Finite covers and winding · PDF code p. 223 · EPUB c42.xhtml · [F23.cirFiniteLift](F23.lean#L4879)

```lean
theorem cirFiniteLift {m : Int} (hm : 0 < m) (w : List Bool) (x : cirSheet m) :
    cirRun (cirRotate hm) w x = cirReduce hm (x.val + cirWind w)
```

- Checked inside [F23.cirFiniteLift / h](F23.lean#L4881) · `:= cirEquivRun _ _ _ (cirReductionLaw hm) w x.val`

## Theorem 42.4 · Closing criterion.

The lift of w from x closes on the same sheet exactly when m divides the displacement of w.

Checked inline · 42. Finite covers and winding · PDF code p. 223 · EPUB c42.xhtml · [F23.cirClosed](F23.lean#L4891)

```lean
theorem cirClosed {m : Int} (hm : 0 < m) (w : List Bool) (x : cirSheet m) :
    cirRun (cirRotate hm) w x = x ↔ m ∣ cirWind w
```

- Checked inside [F23.cirClosed / same](F23.lean#L4894) · `: ∀ a b : cirSheet m, a = b ↔ a.val = b.val`
- Checked inside [F23.cirClosed / h](F23.lean#L4900) · `: x.val + cirWind w - x.val = cirWind w`

## Exercise 42.5 · Reaching a chosen sheet.

Find an explicit word joining any initial sheet x to any target sheet y on the same dial. Is it necessary to travel only forward?

Checked inline · 42. Finite covers and winding · PDF code p. 224 · EPUB c42.xhtml · [F23.cirReach](F23.lean#L4909)

```lean
theorem cirReach {m : Int} (hm : 0 < m) (x y : cirSheet m) :
    cirRun (cirRotate hm) (cirPower (y.val - x.val)) x = y
```

- Checked inside [F23.cirReach / h](F23.lean#L4912) · `: x.val + (y.val - x.val) = y.val`

## Proposition 42.6 · A necessary period.

If an equivariant function from the m-sheet rotation to the n-sheet rotation exists, n divides m.

Checked inline · 42. Finite covers and winding · PDF code p. 225 · EPUB c42.xhtml · [F23.cirNecessary](F23.lean#L4925)

```lean
theorem cirNecessary {m n : Int} (hm : 0 < m) (hn : 0 < n)
    (f : cirSheet m → cirSheet n)
    (h : cirEquivariant (cirRotate hm) (cirRotate hn) f) : n ∣ m
```

- Checked inside [F23.cirNecessary / start](F23.lean#L4929) · `:= (cirClosed hm (cirPower m) x).mpr (by rw [cirAttain]; exact Int.dvd_refl m)`
- Checked inside [F23.cirNecessary / finish](F23.lean#L4931) · `:= cirEquivRun _ _ _ h (cirPower m) x`
- Checked inside [F23.cirNecessary / divides](F23.lean#L4933) · `:= (cirClosed hn (cirPower m) (f x)).mp finish.symm`

## Lemma 42.7 · Forgetting an intermediate dial.

For n dividing m, reducing an integer modulo m and then modulo n gives just its remainder modulo n.

Checked inline · 42. Finite covers and winding · PDF code p. 225 · EPUB c42.xhtml · [F23.cirNested](F23.lean#L4942)

```lean
theorem cirNested {m n : Int} (h : n ∣ m) (k : Int) :
    k % m % n = k % n
```

- Checked inside [F23.cirNested / first](F23.lean#L4944) · `: m ∣ k % m - k`

## Theorem 42.8 · Comparing cyclic covers.

An equivariant function from the m-sheet dial to the n-sheet dial exists exactly when n divides m.

Checked inline · 42. Finite covers and winding · PDF code p. 226 · EPUB c42.xhtml · [F23.cirDialMap](F23.lean#L4956)

```lean
theorem cirDialMap {m n : Int} (hm : 0 < m) (hn : 0 < n) :
    (∃ f, cirEquivariant (cirRotate hm) (cirRotate hn) f) ↔ n ∣ m
```


## Exercise 42.9 · Four, six and three.

Decide whether a three-position reading exists from each of the four-position and six-position dials. Explain why counting positions alone could lead to a wrong answer.

Checked inline · 42. Finite covers and winding · PDF code p. 227 · EPUB c42.xhtml · [F23.cirTwoDials](F23.lean#L4974)

```lean
theorem cirTwoDials :
    (∃ f, cirEquivariant (cirRotate (m := 6) (by decide))
      (cirRotate (m := 3) (by decide)) f) ∧
    ¬ ∃ f, cirEquivariant (cirRotate (m := 4) (by decide))
      (cirRotate (m := 3) (by decide)) f
```


## Exercise 42.10 · The three-position detector.

Two recorded journeys have displacements minus five and seven. Prove that the same initial sheet on a three-position dial gives the same final position for both journeys, but starting at zero in the integer cover distinguishes them.

Checked inline · 42. Finite covers and winding · PDF code p. 227 · EPUB c42.xhtml · [F23.cirResidueTest](F23.lean#L4988)

```lean
theorem cirResidueTest (u v : List Bool) (hu : cirWind u = -5)
    (hv : cirWind v = 7) (x : cirSheet 3) :
    cirRun (cirRotate (by decide)) u x = cirRun (cirRotate (by decide)) v x ∧
    cirRun cirShift u 0 ≠ cirRun cirShift v 0
```


## Lemma 43.1 · An inverse is forced.

Isomorphisms with the same forward morphism agree.

Checked inline · 43. When an isomorphism identifies objects · PDF code p. 230 · EPUB c43.xhtml · [F23.catIsomExt](F23.lean#L5046)

```lean
theorem catIsomExt (p q : CatIsom C a b) (h : p.fwd = q.fwd) : p = q
```

- Checked inside [F23.catIsomExt / k](F23.lean#L5047) · `: p.rev = q.rev`

## Proposition 43.2 · A consequence for objects.

A category passing the native test is skeletal.

Checked inline · 43. When an isomorphism identifies objects · PDF code p. 231 · EPUB c43.xhtml · [F23.catNativeSkeletal](F23.lean#L5078)

```lean
theorem catNativeSkeletal (h : catNative C) : catSkeletal C
```


## Proposition 43.3 · A consequence for arrows.

If the native test holds, any two parallel isomorphisms are equal.

Checked inline · 43. When an isomorphism identifies objects · PDF code p. 231 · EPUB c43.xhtml · [F23.catNativeUnique](F23.lean#L5089)

```lean
theorem catNativeUnique (h : catNative C) (p q : CatIsom C a b) :
    p = q
```

- Checked inside [F23.catNativeUnique / w](F23.lean#L5092) · `: e.back p = e.back q`

## Exercise 43.4 · Reassemble the test.

Suppose the category is skeletal and any two parallel isomorphisms agree. Show that the native comparison is invertible.

Checked inline · 43. When an isomorphism identifies objects · PDF code p. 232 · EPUB c43.xhtml · [F23.catNativeBuild](F23.lean#L5101)

```lean
theorem catNativeBuild (s : catSkeletal C)
    (u : ∀ a b (p q : CatIsom C a b), p = q) : catNative C
```


## Counterexample 43.5 · One object can be too few.

The category of Boolean permutations with one object is skeletal but fails the native comparison test.

Checked inline · 43. When an isomorphism identifies objects · PDF code p. 233 · EPUB c43.xhtml · [F23.catOneObject](F23.lean#L5130)

```lean
theorem catOneObject : catSkeletal catBits ∧ ¬ catNative catBits
```

- Checked inside [F23.catOneObject / e](F23.lean#L5135) · `:= catNativeUnique h (catBitIso (grpId Bool)) (catBitIso grpSwap)`
- Checked inside [F23.catOneObject / k](F23.lean#L5136) · `: false = true`

## Exercise 43.6 · Transport on a hom set.

If h identifies a with b and f goes from a to c, show that changing the domain of f along h amounts to precomposing with the inverse of the comparison isomorphism. Why does the inverse occur?

Checked inline · 43. When an isomorphism identifies objects · PDF code p. 233 · EPUB c43.xhtml · [F23.catMoveDomain](F23.lean#L5146)

```lean
theorem catMoveDomain (C : CatData X) (h : a = b) (f : C.Hom a c) :
    move (fun x => C.Hom x c) h f = C.seq (catFromEq C h).rev f
```


## Lemma 44.1 · Extensionality for natural transformations.

If all component functions of two transformations agree pointwise, the transformations agree.

Checked inline · 44. Yoneda and the use of all probes · PDF code p. 235 · EPUB c44.xhtml · [F23.catNatExt](F23.lean#L5187)

```lean
theorem catNatExt {P Q : CatPresheaf C} (s t : CatNat P Q)
    (h : ∀ x u, s.app x u = t.app x u) : s = t
```

- Checked inside [F23.catNatExt / e](F23.lean#L5189) · `:= funext (fun x => funext (h x))`

## Theorem 44.2 · The evaluation equation.

If t maps the presheaf represented by b naturally to P, its value on any f from a to b is the restriction along f of its value on the identity of b.

Checked inline · 44. Yoneda and the use of all probes · PDF code p. 236 · EPUB c44.xhtml · [F23.catGeneric](F23.lean#L5205)

```lean
theorem catGeneric (P : CatPresheaf C) (t : CatNat (catRep C b) P)
    (f : C.Hom a b) :
    t.app a f = P.pull f (t.app b (C.unit b))
```

- Checked inside [F23.catGeneric / h](F23.lean#L5208) · `:= t.law f (C.unit b)`

## Theorem 44.3 · The presheaf Yoneda lemma.

Evaluation on the identity of b is an isomorphism from the set of natural transformations out of the representable at b into P to the set P at b.

Checked inline · 44. Yoneda and the use of all probes · PDF code p. 237 · EPUB c44.xhtml · [F23.catYoneda](F23.lean#L5228)

```lean
theorem catYoneda (P : CatPresheaf C) (b : X) :
    ∃ e : Iso (CatNat (catRep C b) P) (P.val b),
      ∀ t, e.go t = t.app b (C.unit b)
```


## Exercise 44.4 · Naturality in the presheaf.

Given a transformation from P to Q, compare applying it after restricting the element v with inducing a transformation from its value at v.

Checked inline · 44. Yoneda and the use of all probes · PDF code p. 237 · EPUB c44.xhtml · [F23.catInduceMap](F23.lean#L5242)

```lean
theorem catInduceMap {P Q : CatPresheaf C} (s : CatNat P Q)
    (v : P.val b) (f : C.Hom a b) :
    s.app a ((catInduce P v).app a f) =
      (catInduce Q (s.app b v)).app a f
```


## Proposition 44.5 · Full faithfulness.

Every natural transformation between two representables is postcomposition by a unique arrow between the representing objects.

Checked inline · 44. Yoneda and the use of all probes · PDF code p. 238 · EPUB c44.xhtml · [F23.catEmbedding](F23.lean#L5263)

```lean
theorem catEmbedding (t : CatNat (catRep C a) (catRep C b)) :
    ∃ f : C.Hom a b, catPost f = t ∧ ∀ g, catPost g = t → g = f
```


## Exercise 44.6 · Recover an inverse.

Suppose postcomposition by f followed by postcomposition by g returns every probe of the source, and the reverse process returns every probe of the target. Construct an isomorphism with forward arrow f and reverse arrow g.

Checked inline · 44. Yoneda and the use of all probes · PDF code p. 239 · EPUB c44.xhtml · [F23.catRecoverIso](F23.lean#L5277)

```lean
theorem catRecoverIso (f : C.Hom a b) (g : C.Hom b a)
    (h : ∀ x (p : C.Hom x a), C.seq (C.seq p f) g = p)
    (k : ∀ x (p : C.Hom x b), C.seq (C.seq p g) f = p) :
    ∃ e : CatIsom C a b, e.fwd = f ∧ e.rev = g
```


## Lemma 45.1 · Mutual comparison.

In a preorder two objects are mutually comparable in both directions exactly when there exists an isomorphism between them in the associated thin category.

Checked inline · 45. Thin categories and indistinguishable objects · PDF code p. 241 · EPUB c45.xhtml · [F23.catThinIso](F23.lean#L5325)

```lean
theorem catThinIso (R : CatPre X) (x y : X) :
    catSame R x y ↔ Nonempty (CatIsom (catThin R) x y)
```


## Theorem 45.2 · Univalence for a thin category.

The category associated with a preorder passes the native comparison test exactly when the preorder is antisymmetric.

Checked inline · 45. Thin categories and indistinguishable objects · PDF code p. 242 · EPUB c45.xhtml · [F23.catAntiTest](F23.lean#L5339)

```lean
theorem catAntiTest (R : CatPre X) : catNative (catThin R) ↔ catAnti R
```


## Exercise 45.3 · The equivalence relation to remove.

Check directly that mutual comparison is reflexive, symmetric and transitive.

Checked inline · 45. Thin categories and indistinguishable objects · PDF code p. 242 · EPUB c45.xhtml · [F23.catMutualLaws](F23.lean#L5357)

```lean
theorem catMutualLaws (R : CatPre X) :
    (∀ x, catSame R x x) ∧ (∀ x y, catSame R x y → catSame R y x) ∧
    ∀ x y z, catSame R x y → catSame R y z → catSame R x z
```


## Example 45.4 · Exactly which names agree?

Two tagged ranks are mutually comparable in both directions if and only if their numbers agree.

Checked inline · 45. Thin categories and indistinguishable objects · PDF code p. 243 · EPUB c45.xhtml · [F23.catRankSame](F23.lean#L5380)

```lean
theorem catRankSame (x y : Nat × Bool) :
    catSame catRanks x y ↔ x.1 = y.1
```


## Exercise 45.5 · Failure at the least rank.

Show that the associated category fails the native comparison test by using only the objects of rank zero.

Checked inline · 45. Thin categories and indistinguishable objects · PDF code p. 243 · EPUB c45.xhtml · [F23.catRankFailure](F23.lean#L5393)

```lean
theorem catRankFailure : ¬ catNative (catThin catRanks)
```

- Checked inside [F23.catRankFailure / k](F23.lean#L5395) · `:= (catAntiTest _).mp h (0,false) (0,true) (Nat.le_refl _) (Nat.le_refl _)`
- Checked inside [F23.catRankFailure / w](F23.lean#L5397) · `: false = true`

## Proposition 45.6 · Invariance of observations.

If S is antisymmetric and f is monotone from R to S, then f takes equal values on mutually comparable inputs.

Checked inline · 45. Thin categories and indistinguishable objects · PDF code p. 244 · EPUB c45.xhtml · [F23.catObserve](F23.lean#L5415)

```lean
theorem catObserve (R : CatPre X) (S : CatPre Y) (s : catAnti S)
    (f : X → Y) (h : catMono R S f) (k : catSame R a b) :
    f a = f b
```


## Exercise 45.7 · A test for a proposed report.

A report sends each tagged rank to its Boolean tag alone. Could it be monotone for some partial order on Bool?

Checked inline · 45. Thin categories and indistinguishable objects · PDF code p. 244 · EPUB c45.xhtml · [F23.catBadReport](F23.lean#L5426)

```lean
theorem catBadReport (S : CatPre Bool) (s : catAnti S) :
    ¬ catMono catRanks S Prod.snd
```

- Checked inside [F23.catBadReport / e](F23.lean#L5429) · `: false = true`

## Lemma 46.1 · Closure under smaller tests.

Every principal lower set really is lower.

Checked inline · 46. A Rezk completion by principal lower sets · PDF code p. 246 · EPUB c46.xhtml · [F23.catClosed](F23.lean#L5456)

```lean
theorem catClosed (R : CatPre X) (x : X) :
    catLower R (catProfile R x)
```


## Theorem 46.2 · Yoneda for lower sets.

If P is lower, inclusion of the principal lower set of x in P is equivalent to membership of x in P.

Checked inline · 46. A Rezk completion by principal lower sets · PDF code p. 246 · EPUB c46.xhtml · [F23.catLowerYoneda](F23.lean#L5466)

```lean
theorem catLowerYoneda (R : CatPre X) (P : X → Prop)
    (h : catLower R P) (x : X) :
    catIncl (catProfile R x) P ↔ P x
```


## Exercise 46.3 · Preserve and reflect order.

Show that inclusion of the profile of x in the profile of y is equivalent to x being below y.

Checked inline · 46. A Rezk completion by principal lower sets · PDF code p. 246 · EPUB c46.xhtml · [F23.catProfileOrder](F23.lean#L5479)

```lean
theorem catProfileOrder (R : CatPre X) (x y : X) :
    catIncl (catProfile R x) (catProfile R y) ↔ R.rel x y
```


## Proposition 46.4 · Equal profiles.

Two objects have equal profiles if and only if they are mutually comparable in both directions.

Checked inline · 46. A Rezk completion by principal lower sets · PDF code p. 247 · EPUB c46.xhtml · [F23.catProfileEqual](F23.lean#L5489)

```lean
theorem catProfileEqual (R : CatPre X) (x y : X) :
    catProfile R x = catProfile R y ↔ catSame R x y
```


## Theorem 46.5 · Univalence of the completion.

The completed preorder is antisymmetric, so its associated category passes the native comparison test.

Checked inline · 46. A Rezk completion by principal lower sets · PDF code p. 248 · EPUB c46.xhtml · [F23.catCompleteAnti](F23.lean#L5530)

```lean
theorem catCompleteAnti (R : CatPre X) :
    catAnti (catCompleted R) ∧ catNative (catThin (catCompleted R))
```

- Checked inside [F23.catCompleteAnti / h](F23.lean#L5532) · `: catAnti (catCompleted R)`

## Exercise 46.6 · A weak equivalence.

Prove that the unit both preserves and reflects the order, and that every element in the completion is equal to an image.

Checked inline · 46. A Rezk completion by principal lower sets · PDF code p. 249 · EPUB c46.xhtml · [F23.catWeak](F23.lean#L5544)

```lean
theorem catWeak (R : CatPre X) :
    (∀ x y, (catCompleted R).rel (catEta R x) (catEta R y) ↔ R.rel x y) ∧
    ∀ P : CatCompletion R, ∃ x, catEta R x = P
```


## Counterexample 46.7 · Why the image restriction matters.

The empty predicate is lower in every preorder but cannot equal any principal lower set.

Checked inline · 46. A Rezk completion by principal lower sets · PDF code p. 250 · EPUB c46.xhtml · [F23.catExtraObject](F23.lean#L5560)

```lean
theorem catExtraObject (R : CatPre X) :
    catLower R (fun _ => False) ∧ ¬ ∃ x, catProfile R x = fun _ => False
```

- Checked inside [F23.catExtraObject / k](F23.lean#L5565) · `: catProfile R x x`

## Exercise 46.8 · The two names coalesce.

Show that the images of two tagged ranks under the unit agree exactly when the ranks agree numerically.

Checked inline · 46. A Rezk completion by principal lower sets · PDF code p. 250 · EPUB c46.xhtml · [F23.catRankImage](F23.lean#L5579)

```lean
theorem catRankImage (x y : Nat × Bool) :
    catEta catRanks x = catEta catRanks y ↔ x.1 = y.1
```


## Lemma 47.1 · Independence of the generator.

Suppose S is antisymmetric and f is monotone from R to S. For any P in the completion of R there exists a value y in S such that f takes the value y at every generator of P.

Checked inline · 47. The universal property of completion · PDF code p. 251 · EPUB c47.xhtml · [F23.catWellDefined](F23.lean#L5598)

```lean
theorem catWellDefined (R : CatPre X) (S : CatPre Y) (s : catAnti S)
    (f : X → Y) (hf : catMono R S f) (P : CatCompletion R) :
    ∃ y, ∀ z, catEta R z = P → f z = y
```


## Exercise 47.2 · Uniqueness before existence.

Suppose g and h are arbitrary functions on the completion into the same type. Show that agreement on all unit images implies equality. Which properties of the target matter here?

Checked inline · 47. The universal property of completion · PDF code p. 252 · EPUB c47.xhtml · [F23.catOnImages](F23.lean#L5614)

```lean
theorem catOnImages (R : CatPre X) (g h : CatCompletion R → Y)
    (k : ∀ x, g (catEta R x) = h (catEta R x)) : g = h
```


## Proposition 47.3 · Test the order on generators.

A pointwise inequality of functions on the completion holds if and only if it holds on unit images.

Checked inline · 47. The universal property of completion · PDF code p. 253 · EPUB c47.xhtml · [F23.catOrderOnImages](F23.lean#L5630)

```lean
theorem catOrderOnImages (R : CatPre X) (S : CatPre Y)
    (g h : CatCompletion R → Y) :
    (∀ P, S.rel (g P) (h P)) ↔
    ∀ x, S.rel (g (catEta R x)) (h (catEta R x))
```


## Exercise 47.4 · Test monotonicity on generators.

Prove that a function g from the completed order to S is monotone exactly when its restriction along the unit is monotone.

Checked inline · 47. The universal property of completion · PDF code p. 253 · EPUB c47.xhtml · [F23.catCheckMono](F23.lean#L5646)

```lean
theorem catCheckMono (R : CatPre X) (S : CatPre Y)
    (g : CatCompletion R → Y) :
    catMono (catCompleted R) S g ↔ catMono R S (fun x => g (catEta R x))
```


## Lemma 47.5 · Agreement on the unit.

The selected function agrees with the original observation on each generator.

Checked inline · 47. The universal property of completion · PDF code p. 254 · EPUB c47.xhtml · [F23.catDescendBeta](F23.lean#L5673)

```lean
theorem catDescendBeta (R : CatPre X) (S : CatPre Y) (s : catAnti S)
    (f : X → Y) (hf : catMono R S f) (x : X) :
    catDescend R S s f hf (catEta R x) = f x
```


## Theorem 47.6 · Extension.

Every monotone map from R into a partial order S has a monotone extension along the unit. It is the unique function agreeing on the unit.

Checked inline · 47. The universal property of completion · PDF code p. 255 · EPUB c47.xhtml · [F23.catExtension](F23.lean#L5684)

```lean
theorem catExtension (R : CatPre X) (S : CatPre Y) (s : catAnti S)
    (f : X → Y) (hf : catMono R S f) :
    ∃ g : CatCompletion R → Y, catMono (catCompleted R) S g ∧
      (∀ x, g (catEta R x) = f x) ∧
      ∀ h, (∀ x, h (catEta R x) = f x) → h = g
```

- Checked inside [F23.catExtension / e](F23.lean#L5689) · `:= catDescendBeta R S s f hf`

## Theorem 47.7 · The thin universal property.

Restriction along the unit is an isomorphism from the set of monotone maps on the completion to the set of monotone maps on the original preorder, for any partially ordered target.

Checked inline · 47. The universal property of completion · PDF code p. 256 · EPUB c47.xhtml · [F23.catUniversal](F23.lean#L5718)

```lean
theorem catUniversal (R : CatPre X) (S : CatPre Y) (s : catAnti S) :
    ∃ e : Iso (CatMaps (catCompleted R) S) (CatMaps R S),
      e.go = catRestrict R S
```

- Checked inside [F23.catUniversal / h](F23.lean#L5721) · `(f : CatMaps R S)`
- Checked inside [F23.catUniversal / k](F23.lean#L5724) · `(f : CatMaps R S) (x : X) : (g f).val (catEta R x) = f.val x`

## Exercise 47.8 · The target condition matters.

Show that even as a function the identity on tagged ranks has no extension along the unit to the completed order with values in the original tagged ranks.

Checked inline · 47. The universal property of completion · PDF code p. 256 · EPUB c47.xhtml · [F23.catNoRetraction](F23.lean#L5738)

```lean
theorem catNoRetraction :
    ¬ ∃ g : CatCompletion catRanks → Nat × Bool,
      ∀ x, g (catEta catRanks x) = x
```

- Checked inside [F23.catNoRetraction / e](F23.lean#L5742) · `:= (catRankImage (0,false) (0,true)).mpr rfl`
- Checked inside [F23.catNoRetraction / k](F23.lean#L5743) · `:= congrArg g e`
- Checked inside [F23.catNoRetraction / w](F23.lean#L5745) · `: false = true`

## Lemma 48.1 · When the unit is injective.

The unit of completion is injective precisely when its domain preorder is antisymmetric.

Checked inline · 48. The replete image and the general theorem · PDF code p. 263 · EPUB c48.xhtml · [F23.catUnitTest](F23.lean#L5800)

```lean
theorem catUnitTest (R : CatPre X) :
    (∀ x y, catEta R x = catEta R y → x = y) ↔ catAnti R
```

- Checked inside [F23.catUnitTest / e](F23.lean#L5806) · `:= (catProfileEqual R x y).mp (congrArg Subtype.val k)`

## Exercise 48.2 · An inverse without a new selection.

Given antisymmetry, use the extension theorem on the identity to obtain a monotone map back to the original preorder which is inverse on both sides.

Checked inline · 48. The replete image and the general theorem · PDF code p. 264 · EPUB c48.xhtml · [F23.catOrderInverse](F23.lean#L5815)

```lean
theorem catOrderInverse (R : CatPre X) (h : catAnti R) :
    ∃ g : CatCompletion R → X, catMono (catCompleted R) R g ∧
      (∀ x, g (catEta R x) = x) ∧ ∀ P, catEta R (g P) = P
```

- Checked inside [F23.catOrderInverse / e](F23.lean#L5820) · `: (fun P => catEta R (g P)) = id`

## Corollary 48.3 · Idempotence.

The unit from the completed order to its own completion is an isomorphism of sets with monotone inverse.

Checked inline · 48. The replete image and the general theorem · PDF code p. 264 · EPUB c48.xhtml · [F23.catTwice](F23.lean#L5832)

```lean
theorem catTwice (R : CatPre X) :
    ∃ e : Iso (CatCompletion R) (CatCompletion (catCompleted R)),
      e.go = catEta (catCompleted R) ∧
      catMono (catCompleted (catCompleted R)) (catCompleted R) e.back
```


## Exercise 48.4 · Extend a comparison of catalogues.

Given a monotone map between two preorders, construct a monotone map on their completions that takes each generated profile to the profile generated by its image.

Checked inline · 48. The replete image and the general theorem · PDF code p. 265 · EPUB c48.xhtml · [F23.catMapComplete](F23.lean#L5845)

```lean
theorem catMapComplete (R : CatPre X) (S : CatPre Y)
    (f : X → Y) (hf : catMono R S f) :
    ∃ g, catMono (catCompleted R) (catCompleted S) g ∧
      ∀ x, g (catEta R x) = catEta S (f x)
```

- Checked inside [F23.catMapComplete / h](F23.lean#L5849) · `: catMono R (catCompleted S) (fun x => catEta S (f x))`

## Exercise 48.5 · Composition without inspecting a profile.

Suppose maps of completions extend f, g and their composite in the sense of the preceding exercise. Prove that the composite of the first two extensions is the third.

Checked inline · 48. The replete image and the general theorem · PDF code p. 265 · EPUB c48.xhtml · [F23.catComposeComplete](F23.lean#L5861)

```lean
theorem catComposeComplete (R : CatPre X) (S : CatPre Y) (T : CatPre Z)
    (f : X → Y) (g : Y → Z)
    (p : CatCompletion R → CatCompletion S)
    (q : CatCompletion S → CatCompletion T)
    (r : CatCompletion R → CatCompletion T)
    (hp : ∀ x, p (catEta R x) = catEta S (f x))
    (hq : ∀ y, q (catEta S y) = catEta T (g y))
    (hr : ∀ x, r (catEta R x) = catEta T (g (f x))) :
    q ∘ p = r
```


## Theorem 49.1 · Coordinates at a point.

Fix x in a torsor X. The function taking a displacement a to a · x is an isomorphism of the underlying sets of displacements and points. Its inverse takes the difference from x.

Checked inline · 49. A space of possible origins · PDF code p. 268 · EPUB c49.xhtml · [F23.torCoordinates](F23.lean#L5908)

```lean
theorem torCoordinates (t : torTorsor TH to₀ U) (x : U) :
    ∃ e : Iso (TH.Hom to₀ to₀) U, e.go = (fun a => t.act a x)
      ∧ e.back = t.diff x
```


## Lemma 49.2 · Freeness.

If two displacements have equal effects at one point, then they are equal.

Checked inline · 49. A space of possible origins · PDF code p. 268 · EPUB c49.xhtml · [F23.torFree](F23.lean#L5919)

```lean
theorem torFree (t : torTorsor TH to₀ U) (x : U)
    (a b : TH.Hom to₀ to₀) (h : t.act a x = t.act b x) : a = b
```


## Exercise 49.3 · The stationary displacement.

Show that a displacement fixing even one point equals the unit. Deduce the value of the difference from any point to itself.

Checked inline · 49. A space of possible origins · PDF code p. 269 · EPUB c49.xhtml · [F23.torStationary](F23.lean#L5929)

```lean
theorem torStationary (t : torTorsor TH to₀ U) (x : U) :
    (∀ a, t.act a x = x → a = TH.unit to₀) ∧
      t.diff x x = TH.unit to₀
```

- Checked inside [F23.torStationary / f](F23.lean#L5932) · `(a : TH.Hom to₀ to₀) (h : t.act a x = x) : a = TH.unit to₀`

## Proposition 49.4 · The triangle of differences.

For points x, y and z, the difference from x to z is the product of the difference from y to z and the difference from x to y, in that order.

Checked inline · 49. A space of possible origins · PDF code p. 269 · EPUB c49.xhtml · [F23.torTriangle](F23.lean#L5946)

```lean
theorem torTriangle (t : torTorsor TH to₀ U) (x y z : U) :
    t.diff x z = TH.seq (t.diff y z) (t.diff x y)
```


## Exercise 49.5 · Reversal.

Express the difference from y back to x as an inverse.

Checked inline · 49. A space of possible origins · PDF code p. 270 · EPUB c49.xhtml · [F23.torReversal](F23.lean#L5957)

```lean
theorem torReversal (t : torTorsor TH to₀ U) (x y : U) :
    t.diff y x = TH.inv (t.diff x y)
```


## Example 49.6 · The regular torsor.

Multiplication on the left makes the loop group a torsor. The difference from x to y is y times the inverse of x.

Checked inline · 49. A space of possible origins · PDF code p. 270 · EPUB c49.xhtml · [F23.torRegularLaws](F23.lean#L5982)

```lean
theorem torRegularLaws (H : GrpBase.{u,u} TB) (o : TB) :
    ∃ t : torTorsor H o (H.Hom o o),
      (∀ a x, t.act a x = H.seq a x) ∧
      ∀ x y, t.diff x y = H.seq y (H.inv x)
```


## Lemma 50.1 · Measuring after a move.

The difference from x to the result of moving z by a is a times the difference from x to z.

Checked inline · 50. Equivariant maps and moving origins · PDF code p. 272 · EPUB c50.xhtml · [F23.torAfter](F23.lean#L6017)

```lean
theorem torAfter (s : torTorsor TH to₀ U) (x z : U)
    (a : TH.Hom to₀ to₀) :
    s.diff x (s.act a z) = TH.seq a (s.diff x z)
```


## Proposition 50.2 · Reproducing a displacement.

The function torSend based at x and y is equivariant and takes x to y.

Checked inline · 50. Equivariant maps and moving origins · PDF code p. 272 · EPUB c50.xhtml · [F23.torBasedMap](F23.lean#L6028)

```lean
theorem torBasedMap (s : torTorsor TH to₀ U) (t : torTorsor TH to₀ V)
    (x : U) (y : V) :
    torEquiv s t (torSend s t x y) ∧ torSend s t x y x = y
```


## Theorem 50.3 · One value determines an equivariant map.

For any equivariant f and any point x in the source, f equals the map torSend based at x and the image of x.

Checked inline · 50. Equivariant maps and moving origins · PDF code p. 273 · EPUB c50.xhtml · [F23.torReconstruct](F23.lean#L6044)

```lean
theorem torReconstruct (s : torTorsor TH to₀ U) (t : torTorsor TH to₀ V)
    (f : U → V) (hf : torEquiv s t f) (x : U) :
    f = torSend s t x (f x)
```


## Exercise 50.4 · Does translation preserve differences?

Show that measuring the difference of two translated points always returns their old displacement, provided the translation is equivariant.

Checked inline · 50. Equivariant maps and moving origins · PDF code p. 273 · EPUB c50.xhtml · [F23.torMeasure](F23.lean#L6056)

```lean
theorem torMeasure (s : torTorsor TH to₀ U) (t : torTorsor TH to₀ V)
    (f : U → V) (hf : torEquiv s t f) (x z : U) :
    t.diff (f x) (f z) = s.diff x z
```

- Checked inside [F23.torMeasure / h](F23.lean#L6059) · `: f z = t.act (s.diff x z) (f x)`

## Theorem 50.5 · Every equivariant map of torsors is invertible.

Given an equivariant f from s to t, there is a carrier isomorphism with forward map f and equivariant backward map.

Checked inline · 50. Equivariant maps and moving origins · PDF code p. 274 · EPUB c50.xhtml · [F23.torAutomatic](F23.lean#L6071)

```lean
theorem torAutomatic (s : torTorsor TH to₀ U) (t : torTorsor TH to₀ V)
    (f : U → V) (hf : torEquiv s t f) :
    ∃ e : Iso U V, e.go = f ∧ torEquiv t s e.back
```


## Exercise 50.6 · Inverting a specified arrow.

Suppose e is already given as a carrier isomorphism and its encoder is equivariant. Prove equivariance of the decoder directly, without choosing an origin.

Checked inline · 50. Equivariant maps and moving origins · PDF code p. 275 · EPUB c50.xhtml · [F23.torBackward](F23.lean#L6092)

```lean
theorem torBackward (s : torTorsor TH to₀ U) (t : torTorsor TH to₀ V)
    (e : Iso U V) (h : torEquiv s t e.go) :
    torEquiv t s e.back
```


## Theorem 50.7 · Conjugation under a change of origin.

Let f be an equivariant self-map. If the difference from x to f x is a, then the difference from b · x to its image under f is b times a times the inverse of b.

Checked inline · 50. Equivariant maps and moving origins · PDF code p. 275 · EPUB c50.xhtml · [F23.torConjugate](F23.lean#L6109)

```lean
theorem torConjugate (s : torTorsor TH to₀ U) (f : U → U)
    (hf : torEquiv s s f) (x : U) (b : TH.Hom to₀ to₀) :
    s.diff (s.act b x) (f (s.act b x)) =
      TH.seq (TH.seq b (s.diff x (f x))) (TH.inv b)
```

- Checked inside [F23.torConjugate / h](F23.lean#L6113) · `:= torTriangle s x (s.act b x) (f (s.act b x))`

## Lemma 51.1 · Arrow extensionality.

If two torsor arrows have equal values at every point, the arrows are equal.

Checked inline · 51. The classifying groupoid · PDF code p. 277 · EPUB c51.xhtml · [F23.torArrowExt](F23.lean#L6140)

```lean
theorem torArrowExt {s : torTorsor TH to₀ U} {t : torTorsor TH to₀ V}
    (p q : torArrow s t) (h : ∀ x, p.val.go x = q.val.go x) :
    p = q
```


## Proposition 51.2 · Connectedness.

The torsor groupoid contains the regular torsor and has an arrow between any two objects.

Checked inline · 51. The classifying groupoid · PDF code p. 278 · EPUB c51.xhtml · [F23.torConnected](F23.lean#L6171)

```lean
theorem torConnected (H : GrpBase.{u,u} TB) (o : TB) :
    Nonempty (torObject H o) ∧
      ∀ s t, Nonempty ((torBG H o).Hom s t)
```

- Checked inside [F23.torConnected / h](F23.lean#L6178) · `:= (torBasedMap s.2 t.2 x y).1`

## Exercise 51.3 · Pointed torsors.

Fix an origin in each of two torsors. Show that there exists exactly one equivariant isomorphism taking the first origin to the second.

Checked inline · 51. The classifying groupoid · PDF code p. 278 · EPUB c51.xhtml · [F23.torChosenOrigin](F23.lean#L6188)

```lean
theorem torChosenOrigin (s : torTorsor TH to₀ U) (t : torTorsor TH to₀ V)
    (x : U) (y : V) :
    ∃ p : torArrow s t, p.val.go x = y ∧
      ∀ q : torArrow s t, q.val.go x = y → q = p
```

- Checked inside [F23.torChosenOrigin / eq](F23.lean#L6199) · `:= torReconstruct _ _ _ q.property x`

## Lemma 51.4 · Right translation.

Every equivariant self-map of the regular torsor sends x to x times its value at the unit.

Checked inline · 51. The classifying groupoid · PDF code p. 279 · EPUB c51.xhtml · [F23.torTranslation](F23.lean#L6213)

```lean
theorem torTranslation (H : GrpBase.{u,u} TB) (o : TB)
    (f : H.Hom o o → H.Hom o o)
    (hf : torEquiv (torRegular H o) (torRegular H o) f) (x : H.Hom o o) :
    f x = H.seq x (f (H.unit o))
```


## Theorem 51.5 · Recovering the loop group.

Sending a group element to right translation gives an isomorphism of sets from K to the loops at the regular torsor. It preserves multiplication in traversal order.

Checked inline · 51. The classifying groupoid · PDF code p. 280 · EPUB c51.xhtml · [F23.torDeloop](F23.lean#L6236)

```lean
theorem torDeloop (H : GrpBase.{u,u} TB) (o : TB) :
    ∃ e : Iso (H.Hom o o) ((torBG H o).Hom (torBase H o) (torBase H o)),
      e.go = torLoop H o ∧
      ∀ a b, e.go (H.seq a b) = (torBG H o).seq (e.go a) (e.go b)
```


## Exercise 51.6 · The pointed loop.

Which of these translations preserve the specified origin of the regular torsor?

Checked inline · 51. The classifying groupoid · PDF code p. 280 · EPUB c51.xhtml · [F23.torPointedLoop](F23.lean#L6255)

```lean
theorem torPointedLoop (H : GrpBase.{u,u} TB) (o : TB)
    (a : H.Hom o o) :
    (torLoop H o a).val.go (H.unit o) = H.unit o ↔ a = H.unit o
```


## Theorem 52.1 · A transfer in coordinates.

A point with coordinate a at i is taken along p to a point with coordinate a times c of p at j.

Checked inline · 52. Transport in a family of torsors · PDF code p. 283 · EPUB c52.xhtml · [F23.torTransfer](F23.lean#L6304)

```lean
theorem torTransfer (P : torBundle TJ TH to₀ TX) (x : ∀ i, TX i)
    (p : TJ.Hom ti tj) (a : TH.Hom to₀ to₀) :
    P.fam.act p ((P.part ti).act a (x ti)) =
      (P.part tj).act (TH.seq a (torLabel P x p)) (x tj)
```


## Proposition 52.2 · Transport produces a cocycle.

For a bundle P and any choice x of origins, the labels torLabel form a cocycle.

Checked inline · 52. Transport in a family of torsors · PDF code p. 284 · EPUB c52.xhtml · [F23.torCocycleLaw](F23.lean#L6328)

```lean
theorem torCocycleLaw (P : torBundle TJ TH to₀ TX) (x : ∀ i, TX i) :
    ∃ c : torCocycle TJ TH to₀, ∀ {i j} (p : TJ.Hom i j),
      c.val p = torLabel P x p
```

- Checked inside [F23.torCocycleLaw / m](F23.lean#L6336) · `:= torTransfer P x q (torLabel P x p)`

## Exercise 52.3 · The return ticket.

Show that the label of the reverse route is the inverse of the label of the route.

Checked inline · 52. Transport in a family of torsors · PDF code p. 285 · EPUB c52.xhtml · [F23.torReverseRoute](F23.lean#L6347)

```lean
theorem torReverseRoute (c : torCocycle TJ TH to₀) (p : TJ.Hom ti tj) :
    c.val (TJ.inv p) = TH.inv (c.val p)
```


## Proposition 52.4 · Recovering the labels.

Reading the coordinate bundle at the unit origins returns the original cocycle on each arrow.

Checked inline · 52. Transport in a family of torsors · PDF code p. 286 · EPUB c52.xhtml · [F23.torReadBack](F23.lean#L6374)

```lean
theorem torReadBack (c : torCocycle TJ TH to₀) (p : TJ.Hom ti tj) :
    torLabel (torGlue c) (fun _ => TH.unit to₀) p = c.val p
```


## Exercise 52.5 · Detecting coherent origins.

With origins x fixed in a bundle P, show that x is a coherent section exactly when every measured label is the unit.

Checked inline · 52. Transport in a family of torsors · PDF code p. 286 · EPUB c52.xhtml · [F23.torZeroTest](F23.lean#L6388)

```lean
theorem torZeroTest (P : torBundle TJ TH to₀ TX) (x : ∀ i, TX i) :
    grpCoherent P.fam x ↔
      ∀ {i j} (p : TJ.Hom i j), torLabel P x p = TH.unit to₀
```

- Checked inside [F23.torZeroTest / k](F23.lean#L6396) · `:= (P.part j).hit (x j) (P.fam.act p (x i))`
- Checked inside [F23.torZeroTest / hp](F23.lean#L6397) · `:= h p`

## Theorem 52.6 · The origin correction.

In the coordinate bundle of c, a family of points r is coherent precisely when for each p from i to j, the label of p is the inverse of r at i times r at j.

Checked inline · 52. Transport in a family of torsors · PDF code p. 287 · EPUB c52.xhtml · [F23.torCorrection](F23.lean#L6408)

```lean
theorem torCorrection (c : torCocycle TJ TH to₀)
    (r : TI → TH.Hom to₀ to₀) :
    grpCoherent (torGlue c).fam r ↔
      ∀ {i j} (p : TJ.Hom i j), c.val p = TH.seq (TH.inv (r i)) (r j)
```

- Checked inside [F23.torCorrection / k](F23.lean#L6414) · `: TH.seq (r i) (c.val p) = r j`

## Theorem 53.1 · Coordinate reconstruction.

Given a bundle P and a choice x of origins, there exist a cocycle c and a bundle isomorphism from its coordinate bundle to P. At each i the component sends a to a acting on the chosen origin at i.

Checked inline · 53. Classification by changes of coordinates · PDF code p. 289 · EPUB c53.xhtml · [F23.torModels](F23.lean#L6447)

```lean
theorem torModels (P : torBundle TJ TH to₀ TX) (x : ∀ i, TX i) :
    ∃ (c : torCocycle TJ TH to₀) (f : torBundleArrow (torGlue c) P),
      ∀ i a, (f.val i).val.go a = (P.part i).act a (x i)
```


## Corollary 53.2 · Existence of a coordinate description.

In classical Lean, every such bundle is isomorphic to a coordinate bundle.

Checked inline · 53. Classification by changes of coordinates · PDF code p. 289 · EPUB c53.xhtml · [F23.torChooseModel](F23.lean#L6467)

```lean
theorem torChooseModel (P : torBundle TJ TH to₀ TX) :
    ∃ c : torCocycle TJ TH to₀, Nonempty (torBundleArrow (torGlue c) P)
```


## Proposition 53.3 · Extending a gauge.

Every gauge from c to d defines a bundle isomorphism whose components multiply on the right by the gauge elements.

Checked inline · 53. Classification by changes of coordinates · PDF code p. 291 · EPUB c53.xhtml · [F23.torExtendGauge](F23.lean#L6493)

```lean
theorem torExtendGauge (c d : torCocycle TJ TH to₀) (r : torGauge c d) :
    ∃ f : torBundleArrow (torGlue c) (torGlue d),
      ∀ i a, (f.val i).val.go a = TH.seq a (r.val i)
```


## Proposition 53.4 · Extracting a gauge.

Given a bundle arrow between the coordinate bundles c and d, its component values at the units form a gauge. The components are right multiplication by these values.

Checked inline · 53. Classification by changes of coordinates · PDF code p. 291 · EPUB c53.xhtml · [F23.torReadGauge](F23.lean#L6508)

```lean
theorem torReadGauge (c d : torCocycle TJ TH to₀)
    (f : torBundleArrow (torGlue c) (torGlue d)) :
    ∃ r : torGauge c d,
      (∀ i, r.val i = (f.val i).val.go (TH.unit to₀)) ∧
      ∀ i a, (f.val i).val.go a = TH.seq a (r.val i)
```

- Checked inside [F23.torReadGauge / h](F23.lean#L6514) · `(i : TI) (a : TH.Hom to₀ to₀) : (f.val i).val.go a = TH.seq a (r i)`
- Checked inside [F23.torReadGauge / k](F23.lean#L6519) · `: (f.val j).val.go (TH.seq (TH.unit to₀) (c.val p)) = TH.seq (r i) (d.val p)`

## Exercise 53.5 · Uniqueness after extraction.

Prove that two bundle arrows between coordinate bundles with the same value at the unit in each fiber are equal.

Checked inline · 53. Classification by changes of coordinates · PDF code p. 292 · EPUB c53.xhtml · [F23.torUnitValues](F23.lean#L6530)

```lean
theorem torUnitValues (c d : torCocycle TJ TH to₀)
    (f g : torBundleArrow (torGlue c) (torGlue d))
    (h : ∀ i, (f.val i).val.go (TH.unit to₀) =
      (g.val i).val.go (TH.unit to₀)) : f = g
```


## Theorem 53.6 · Classification including all comparisons.

The type of gauge transformations from c to d is isomorphic to the type of bundle arrows between their coordinate bundles. A gauge element at i is recovered by evaluating its component at the unit.

Checked inline · 53. Classification by changes of coordinates · PDF code p. 292 · EPUB c53.xhtml · [F23.torGaugeIso](F23.lean#L6548)

```lean
theorem torGaugeIso (c d : torCocycle TJ TH to₀) :
    ∃ e : Iso (torGauge c d) (torBundleArrow (torGlue c) (torGlue d)),
      ∀ r i, ((e.go r).val i).val.go (TH.unit to₀) = r.val i
```

- Checked inside [F23.torGaugeIso / fe](F23.lean#L6554) · `(r : torGauge c d) (i : TI) : ((F r).val i).val.go (TH.unit to₀) = r.val i`
- Checked inside [F23.torGaugeIso / re](F23.lean#L6557) · `(f : torBundleArrow (torGlue c) (torGlue d)) (i : TI) : (R f).val i = (f.val i).val.go (TH.unit to₀)`

## Exercise 53.7 · Compose the changes.

Given a gauge r from c to d and a gauge s from d to e, construct a gauge from c to e. Specify the order of multiplication.

Checked inline · 53. Classification by changes of coordinates · PDF code p. 293 · EPUB c53.xhtml · [F23.torComposeGauge](F23.lean#L6572)

```lean
theorem torComposeGauge (c d e : torCocycle TJ TH to₀)
    (r : torGauge c d) (s : torGauge d e) :
    ∃ t : torGauge c e, ∀ i, t.val i = TH.seq (r.val i) (s.val i)
```


## Lemma 54.1 · Simultaneous conjugacy.

The loop test on r holds exactly when every loop label of d is the conjugate of the corresponding label of c by the same r, with inverse of r on the left.

Checked inline · 54. One room detects all comparisons · PDF code p. 295 · EPUB c54.xhtml · [F23.torMatching](F23.lean#L6603)

```lean
theorem torMatching (c d : torCocycle TJ TH to₀) (b : TI)
    (r : TH.Hom to₀ to₀) :
    torMatch c d b r ↔
      ∀ p : TJ.Hom b b, d.val p = grpConj TH r (c.val p)
```


## Exercise 54.2 · Propagation along one route.

If a gauge has value r at b, determine its value at i along any specified route p from b to i.

Checked inline · 54. One room detects all comparisons · PDF code p. 295 · EPUB c54.xhtml · [F23.torPropagate](F23.lean#L6620)

```lean
theorem torPropagate (c d : torCocycle TJ TH to₀) (r : torGauge c d)
    (p : TJ.Hom ti tj) :
    r.val tj = TH.seq (TH.inv (c.val p)) (TH.seq (r.val ti) (d.val p))
```


## Theorem 54.3 · A loop comparison extends.

Given the chosen routes w, every r satisfying the loop test extends by torSpread to a gauge with value r at b.

Checked inline · 54. One room detects all comparisons · PDF code p. 296 · EPUB c54.xhtml · [F23.torSpreadLaw](F23.lean#L6641)

```lean
theorem torSpreadLaw (c d : torCocycle TJ TH to₀) (b : TI)
    (w : ∀ i, TJ.Hom b i) (r : TH.Hom to₀ to₀)
    (test : torMatch c d b r) :
    ∃ g : torGauge c d, g.val = torSpread c d b w r ∧ g.val b = r
```

- Checked inside [F23.torSpreadLaw / h](F23.lean#L6647) · `:= test (TJ.seq (w i) (TJ.seq p (TJ.inv (w j))))`
- Checked inside [F23.torSpreadLaw / k](F23.lean#L6649) · `:= congrArg (fun a => TH.seq a (d.val (w j))) h`

## Proposition 54.4 · The extension is unique.

If two gauges have the same value at b and routes w are given to all rooms, the gauges are equal.

Checked inline · 54. One room detects all comparisons · PDF code p. 297 · EPUB c54.xhtml · [F23.torSingleRoom](F23.lean#L6666)

```lean
theorem torSingleRoom (c d : torCocycle TJ TH to₀) (b : TI)
    (w : ∀ i, TJ.Hom b i) (g h : torGauge c d)
    (eq : g.val b = h.val b) : g = h
```


## Corollary 54.5 · Classification over a connected base with routes.

Two coordinate bundles over J are isomorphic exactly when their loop homomorphisms at b are simultaneously conjugate.

Checked inline · 54. One room detects all comparisons · PDF code p. 298 · EPUB c54.xhtml · [F23.torHolonomy](F23.lean#L6679)

```lean
theorem torHolonomy (c d : torCocycle TJ TH to₀) (b : TI)
    (w : ∀ i, TJ.Hom b i) :
    Nonempty (torBundleArrow (torGlue c) (torGlue d)) ↔
      ∃ r, ∀ p : TJ.Hom b b, d.val p = grpConj TH r (c.val p)
```


## Exercise 54.6 · Obstruction to a compatible zero.

Show that the bundle of the second cocycle has no coherent section.

Checked inline · 54. One room detects all comparisons · PDF code p. 299 · EPUB c54.xhtml · [F23.torNoSection](F23.lean#L6713)

```lean
theorem torNoSection :
    ¬ ∃ r, grpCoherent (torGlue torTwisted).fam r
```

- Checked inside [F23.torNoSection / hs](F23.lean#L6716) · `:= (torCorrection torTwisted r).mp h (i := ()) (j := ()) grpSwap`
- Checked inside [F23.torNoSection / bad](F23.lean#L6718) · `: true = false`

## Counterexample 54.7 · The same fiber is insufficient.

The two Boolean systems have the same regular torsor at the unique object and admit no bundle isomorphism from the first to the second.

Checked inline · 54. One room detects all comparisons · PDF code p. 300 · EPUB c54.xhtml · [F23.torDistinctBundles](F23.lean#L6727)

```lean
theorem torDistinctBundles :
    let c := torTrivial (grpOne Bool) (grpOne Bool) ()
    (torGlue c).part () = (torGlue torTwisted).part () ∧
      ¬ Nonempty (torBundleArrow (torGlue c) (torGlue torTwisted))
```

- Checked inside [F23.torDistinctBundles / eq](F23.lean#L6736) · `:= hr grpSwap`
- Checked inside [F23.torDistinctBundles / bad](F23.lean#L6740) · `: true = false`

## Theorem 55.1 · Constructive choice.

For any B and R the type of local tables is isomorphic to the type of global tables. The forward map takes the first component at each index for its section.

Checked inline · 55. Choosing witnesses · PDF code p. 302 · EPUB c55.xhtml · [F23.logiRearrange](F23.lean#L6771)

```lean
theorem logiRearrange {I : Type} (B : I → Type) (R : (i : I) → B i → Type) :
    ∃ e : Iso (logiLocal B R) (logiGlobal B R),
      ∀ t i, (e.go t).1 i = (t i).1
```


## Exercise 55.2 · Can the certificates matter?

Give an example in which the sections of candidates agree but the global tables are different. Then identify a hypothesis on the certificate types under which the candidate section determines the whole table.

Checked inline · 55. Choosing witnesses · PDF code p. 303 · EPUB c55.xhtml · [F23.logiEvidence](F23.lean#L6788)

```lean
theorem logiEvidence :
    (∃ p q : logiGlobal (fun _ : Unit => Unit) (fun _ _ => Bool),
      p.1 = q.1 ∧ p ≠ q) ∧
    ∀ (I : Type) (B : I → Type) (R : (i : I) → B i → Type),
      (∀ i x (s t : R i x), s = t) →
      ∀ p q : logiGlobal B R, p.1 = q.1 → p = q
```

- Checked inside [F23.logiEvidence / fail](F23.lean#L6798) · `: false = true`

## Proposition 55.3 · A uniform picker would suffice.

If a uniform picker is given, then logiChoice holds.

Checked inline · 55. Choosing witnesses · PDF code p. 304 · EPUB c55.xhtml · [F23.logiFromPicker](F23.lean#L6827)

```lean
theorem logiFromPicker (pick : logiPicker) : logiChoice
```


## Exercise 55.4 · Two independent assertions.

Prove the choice statement for a family indexed by Bool without invoking general choice. Locate the point where finiteness is used.

Checked inline · 55. Choosing witnesses · PDF code p. 305 · EPUB c55.xhtml · [F23.logiTwoKeys](F23.lean#L6839)

```lean
theorem logiTwoKeys (B : Bool → Type) (h : ∀ i, Nonempty (B i)) :
    Nonempty ((i : Bool) → B i)
```


## Lemma 55.5 · Choice splits surjections.

Under logiChoice every small surjection splits.

Checked inline · 55. Choosing witnesses · PDF code p. 306 · EPUB c55.xhtml · [F23.logiChooseFiber](F23.lean#L6865)

```lean
theorem logiChooseFiber (ac : logiChoice) : logiSplit
```

- Checked inside [F23.logiChooseFiber / each](F23.lean#L6867) · `(i : I) : Nonempty {x // p x = i}`

## Theorem 55.6 · Choice and splitting are equivalent.

The two propositions logiChoice and logiSplit imply each other.

Checked inline · 55. Choosing witnesses · PDF code p. 307 · EPUB c55.xhtml · [F23.logiChoiceIff](F23.lean#L6879)

```lean
theorem logiChoiceIff : logiChoice ↔ logiSplit
```

- Checked inside [F23.logiChoiceIff / surj](F23.lean#L6882) · `(i : I) : ∃ p : Sigma B, p.1 = i`

## Exercise 55.7 · The empty family of keys.

Show that a family over Empty has an inhabited type of sections, and that any two sections agree, with no hypotheses on the fibers.

Checked inline · 55. Choosing witnesses · PDF code p. 307 · EPUB c55.xhtml · [F23.logiNoKeys](F23.lean#L6894)

```lean
theorem logiNoKeys (B : Empty → Type) :
    Nonempty ((i : Empty) → B i) ∧
    ∀ f g : (i : Empty) → B i, f = g
```


## Lemma 56.1 · Correctness of the answer bit.

For any given decision of P, its answer is true exactly when P holds.

Checked inline · 56. Decisions, stability and finite search · PDF code p. 309 · EPUB c56.xhtml · [F23.logiBit](F23.lean#L6927)

```lean
theorem logiBit {P : Prop} (d : Decidable P) : logiAnswer d = true ↔ P
```


## Proposition 56.2 · Three stable classes.

Negations are stable. Any proposition with a given decision is stable. A universally quantified family of stable propositions is stable.

Checked inline · 56. Decisions, stability and finite search · PDF code p. 309 · EPUB c56.xhtml · [F23.logiStableLaws](F23.lean#L6939)

```lean
theorem logiStableLaws (P : Prop) (R : A → Prop) :
    logiStable (¬ P) ∧ (Decidable P → logiStable P) ∧
      ((∀ a, logiStable (R a)) → logiStable (∀ a, R a))
```


## Exercise 56.3 · Double negation of the alternatives.

Give a proof without cases on P that the disjunction of P and its negation cannot be refuted. Deduce that stability of this particular disjunction implies the disjunction itself.

Checked inline · 56. Decisions, stability and finite search · PDF code p. 310 · EPUB c56.xhtml · [F23.logiTwice](F23.lean#L6956)

```lean
theorem logiTwice (P : Prop) :
    (¬ ¬ (P ∨ ¬ P)) ∧ (logiStable (P ∨ ¬ P) → P ∨ ¬ P)
```

- Checked inside [F23.logiTwice / nn](F23.lean#L6958) · `: ¬ ¬ (P ∨ ¬ P)`
- Checked inside [F23.logiTwice / np](F23.lean#L6960) · `: ¬ P`

## Corollary 56.4 · A global change of logic.

Stability of all propositions is equivalent to the law of excluded middle for all propositions.

Checked inline · 56. Decisions, stability and finite search · PDF code p. 311 · EPUB c56.xhtml · [F23.logiClassicalIff](F23.lean#L6970)

```lean
theorem logiClassicalIff :
    (∀ P : Prop, logiStable P) ↔ ∀ P : Prop, P ∨ ¬ P
```


## Lemma 56.5 · Positive evidence.

If the search returns some a, then a is a member of the list and its test is true.

Checked inline · 56. Decisions, stability and finite search · PDF code p. 311 · EPUB c56.xhtml · [F23.logiFound](F23.lean#L6995)

```lean
theorem logiFound (test : A → Bool) (xs : List A) (a : A)
    (h : logiFind test xs = some a) : a ∈ xs ∧ test a = true
```


## Theorem 56.6 · A negative answer has a specification.

The search returns none exactly when every member of the list fails the test.

Checked inline · 56. Decisions, stability and finite search · PDF code p. 312 · EPUB c56.xhtml · [F23.logiAbsent](F23.lean#L7015)

```lean
theorem logiAbsent (test : A → Bool) (xs : List A) :
    logiFind test xs = none ↔ ∀ a ∈ xs, test a = false
```


## Exercise 56.7 · Recovering a witness from double negation.

Given a list, a Boolean test and the double negation of existence of a passing member, prove that the search returns a witness with both certificates. Where does the argument use the bound on the search?

Checked inline · 56. Decisions, stability and finite search · PDF code p. 313 · EPUB c56.xhtml · [F23.logiBounded](F23.lean#L7030)

```lean
theorem logiBounded (test : A → Bool) (xs : List A)
    (nn : ¬ ¬ ∃ a, a ∈ xs ∧ test a = true) :
    ∃ a, logiFind test xs = some a ∧ a ∈ xs ∧ test a = true
```

- Checked inside [F23.logiBounded / fail](F23.lean#L7039) · `:= (logiAbsent test xs).mp h a mem`

## Exercise 56.8 · A list is extra information.

Give two lists with exactly the same members such that searching them with the same test returns different answers.

Checked inline · 56. Decisions, stability and finite search · PDF code p. 313 · EPUB c56.xhtml · [F23.logiOrder](F23.lean#L7049)

```lean
theorem logiOrder :
    (∀ b : Bool, b ∈ [false,true] ↔ b ∈ [true,false]) ∧
    logiFind (fun _ => true) [false,true] ≠
      logiFind (fun _ => true) [true,false]
```


## Lemma 57.1 · Ignoring the input.

Every decision of T gives a weakly constant endomap of T via logiCollapse.

Checked inline · 57. Decidable identity and Hedberg’s argument · PDF code p. 315 · EPUB c57.xhtml · [F23.logiIgnore](F23.lean#L7085)

```lean
theorem logiIgnore {T : Type u} (d : logiDecision T) :
    logiWeak (logiCollapse d)
```


## Exercise 57.2 · A weaker input suffices.

Suppose one is given a function taking any proof of double negation of inhabitation of T to an actual element of T. Produce a weakly constant endomap.

Checked inline · 57. Decidable identity and Hedberg’s argument · PDF code p. 316 · EPUB c57.xhtml · [F23.logiWeaker](F23.lean#L7098)

```lean
theorem logiWeaker {T : Type u} (s : (¬ ¬ Nonempty T) → T) :
    ∃ f : T → T, logiWeak f
```


## Proposition 57.3 · One loop determines every value.

For natural F, its value on an arrow p is the composite of its value at the unit with p.

Checked inline · 57. Decidable identity and Hedberg’s argument · PDF code p. 317 · EPUB c57.xhtml · [F23.logiAtUnit](F23.lean#L7132)

```lean
theorem logiAtUnit (G : GrpBase LO) (x : LO)
    (F : ∀ y, G.Hom x y → G.Hom x y) (h : logiNatural G x F)
    (y : LO) (p : G.Hom x y) :
    F y p = G.seq (F x (G.unit x)) p
```

- Checked inside [F23.logiAtUnit / r](F23.lean#L7136) · `:= h x y (G.unit x) p`

## Exercise 57.4 · The converse.

Construct a natural endomap family from an arbitrary loop a at x and calculate its value on the unit.

Checked inline · 57. Decidable identity and Hedberg’s argument · PDF code p. 318 · EPUB c57.xhtml · [F23.logiPrepend](F23.lean#L7146)

```lean
theorem logiPrepend (G : GrpBase LO) (x : LO) (a : G.Hom x x) :
    ∃ F : ∀ y, G.Hom x y → G.Hom x y,
      logiNatural G x F ∧ F x (G.unit x) = a
```


## Theorem 57.5 · Cancellation after collapse.

Suppose F is natural from x and weakly constant at each target. Then any two parallel arrows starting at x are equal.

Checked inline · 57. Decidable identity and Hedberg’s argument · PDF code p. 318 · EPUB c57.xhtml · [F23.logiHedberg](F23.lean#L7158)

```lean
theorem logiHedberg (G : GrpBase LO) (x : LO)
    (F : ∀ y, G.Hom x y → G.Hom x y) (h : logiNatural G x F)
    (w : ∀ y, logiWeak (F y)) (y : LO) (p q : G.Hom x y) : p = q
```

- Checked inside [F23.logiHedberg / r](F23.lean#L7161) · `:= w y p q`

## Corollary 57.6 · A test for naturality.

For any supplied decisions of the arrows from x to every target, the associated collapse maps are natural exactly when all parallel arrows from x agree.

Checked inline · 57. Decidable identity and Hedberg’s argument · PDF code p. 319 · EPUB c57.xhtml · [F23.logiDecisions](F23.lean#L7171)

```lean
theorem logiDecisions (G : GrpBase LO) (x : LO)
    (d : ∀ y, logiDecision (G.Hom x y)) :
    logiNatural G x (fun y => logiCollapse (d y)) ↔
      ∀ y (p q : G.Hom x y), p = q
```


## Exercise 57.7 · Spot the missing hypothesis.

Suppose some loop a at x is different from the unit. Prove that no decisions at the targets can make the resulting collapse maps natural. Explain how an individual arrow type at x can still have a decision.

Checked inline · 57. Decidable identity and Hedberg’s argument · PDF code p. 319 · EPUB c57.xhtml · [F23.logiLoopTest](F23.lean#L7187)

```lean
theorem logiLoopTest (G : GrpBase LO) (x : LO) (a : G.Hom x x)
    (ne : a ≠ G.unit x) :
    Nonempty (logiDecision (G.Hom x x)) ∧
    ∀ d : ∀ y, logiDecision (G.Hom x y),
      ¬ logiNatural G x (fun y => logiCollapse (d y))
```


## Lemma 58.1 · Reading the intersection.

The two subsets have a common member exactly when P holds.

Checked inline · 58. Two subsets and the price of choice · PDF code p. 321 · EPUB c58.xhtml · [F23.logiMeet](F23.lean#L7216)

```lean
theorem logiMeet (P : Prop) :
    (∃ b, logiLeft P b ∧ logiRight P b) ↔ P
```

- Checked inside [F23.logiMeet / fail](F23.lean#L7226) · `: false = true`

## Lemma 58.2 · Reading equality.

The two predicates are equal exactly when P holds.

Checked inline · 58. Two subsets and the price of choice · PDF code p. 321 · EPUB c58.xhtml · [F23.logiCoincide](F23.lean#L7236)

```lean
theorem logiCoincide (P : Prop) : logiLeft P = logiRight P ↔ P
```


## Theorem 58.3 · A Boolean decision procedure.

Given compatible choices a and b, the proposition P holds exactly when a equals b.

Checked inline · 58. Two subsets and the price of choice · PDF code p. 322 · EPUB c58.xhtml · [F23.logiRead](F23.lean#L7262)

```lean
theorem logiRead {P : Prop} {a b : Bool} (h : logiCompatible P a b) :
    P ↔ a = b
```


## Exercise 58.4 · The exact local principle.

Show that the mere existence of a compatible pair for a fixed P is equivalent to the disjunction of P and its negation.

Checked inline · 58. Two subsets and the price of choice · PDF code p. 323 · EPUB c58.xhtml · [F23.logiPairIff](F23.lean#L7276)

```lean
theorem logiPairIff (P : Prop) :
    (∃ a b, logiCompatible P a b) ↔ P ∨ ¬ P
```


## Proposition 58.5 · Selection from inhabited Boolean subsets.

The principle logiChoice implies logiSelect.

Checked inline · 58. Two subsets and the price of choice · PDF code p. 324 · EPUB c58.xhtml · [F23.logiSubsetChoice](F23.lean#L7309)

```lean
theorem logiSubsetChoice (ac : logiChoice) : logiSelect
```

- Checked inside [F23.logiSubsetChoice / inhabited](F23.lean#L7311) · `(S : logiSubset) : Nonempty (B S)`

## Lemma 58.6 · Selection respects overlap.

If logiSelect holds, then for every proposition P a compatible pair of choices exists.

Checked inline · 58. Two subsets and the price of choice · PDF code p. 325 · EPUB c58.xhtml · [F23.logiOverlap](F23.lean#L7323)

```lean
theorem logiOverlap (s : logiSelect) (P : Prop) :
    ∃ a b, logiCompatible P a b
```


## Theorem 58.7 · Diaconescu’s implication.

The set-level choice principle logiChoice implies excluded middle for every proposition.

Checked inline · 58. Two subsets and the price of choice · PDF code p. 325 · EPUB c58.xhtml · [F23.logiDiaconescu](F23.lean#L7338)

```lean
theorem logiDiaconescu (ac : logiChoice) (P : Prop) : P ∨ ¬ P
```


## Exercise 58.8 · A split map with surprising strength.

Consider the projection from pairs consisting of an inhabited Boolean subset and one of its members to the subset itself. Show that it is surjective. Prove directly that its having a right inverse implies excluded middle, without using the general choice principle.

Checked inline · 58. Two subsets and the price of choice · PDF code p. 326 · EPUB c58.xhtml · [F23.logiSingleMap](F23.lean#L7347)

```lean
theorem logiSingleMap :
    let B := fun S : logiSubset => {b : Bool // S.val b}
    (∀ S, ∃ x : Sigma B, x.1 = S) ∧
    ((∃ s : logiSubset → Sigma B, ∀ S, (s S).1 = S) →
      ∀ P : Prop, P ∨ ¬ P)
```

- Checked inside [F23.logiSingleMap / selector](F23.lean#L7358) · `: logiSelect`
- Checked inside [F23.logiSingleMap / e](F23.lean#L7361) · `:= congrArg Subtype.val (h S)`

## Exercise 58.9 · When a direct algorithm is legitimate.

Suppose a decision is supplied for membership of false in every inhabited Boolean subset. Construct a selector and explain why this does not prove an unconditional version of Proposition 58.5.

Checked inline · 58. Two subsets and the price of choice · PDF code p. 327 · EPUB c58.xhtml · [F23.logiWithTest](F23.lean#L7371)

```lean
theorem logiWithTest (d : ∀ S : logiSubset, Decidable (S.val false)) :
    logiSelect ∧ ∀ P : Prop, logiRight P false ↔ P
```


## Theorem 59.1 · Sort after assembly.

For every family F and index b, the fiber of its assembly over b is isomorphic to F at b. Its forward function transports the second coordinate along the supplied certificate.

Checked inline · 59. From a family to a map and back · PDF code p. 330 · EPUB c59.xhtml · [F23.clsSortPack](F23.lean#L7431)

```lean
theorem clsSortPack (F : B → Type cu) (b : B) :
    ∃ e : Iso (clsSort (clsPack F) b) (F b),
      ∀ x, e.go x = move F x.property x.val.2
```


## Lemma 59.2 · The inverse stays over the base.

For any isomorphism over B, the backward map preserves projections too.

Checked inline · 59. From a family to a map and back · PDF code p. 331 · EPUB c59.xhtml · [F23.clsBackOver](F23.lean#L7457)

```lean
theorem clsBackOver (e : ClsIso P Q) (y : Q.dom) :
    P.pr (e.maps.back y) = Q.pr y
```


## Theorem 59.3 · Assemble after sorting.

The assembly of the fibers of an object E over B is isomorphic over B to E. The forward map forgets both the requested index and the certificate.

Checked inline · 59. From a family to a map and back · PDF code p. 331 · EPUB c59.xhtml · [F23.clsPackSort](F23.lean#L7467)

```lean
theorem clsPackSort (E : ClsOver B) :
    ∃ e : ClsIso (clsPack (clsSort E)) E,
      ∀ b (x : clsSort E b), e.maps.go ⟨b,x⟩ = x.val
```


## Exercise 59.4 · Equality over a base.

Prove that two morphisms over B agree whenever their functions agree on every input.

Checked inline · 59. From a family to a map and back · PDF code p. 332 · EPUB c59.xhtml · [F23.clsMapExt](F23.lean#L7486)

```lean
theorem clsMapExt (f g : ClsMap P Q) (h : ∀ x, f.act x = g.act x) :
    f = g
```

- Checked inside [F23.clsMapExt / k](F23.lean#L7488) · `:= funext h`

## Lemma 59.5 · Repairing an index.

Given a dependent pair with index a and a proof that a equals b, replacing the index by b and transporting the payload along that proof gives the original pair.

Checked inline · 59. From a family to a map and back · PDF code p. 333 · EPUB c59.xhtml · [F23.clsRepair](F23.lean#L7515)

```lean
theorem clsRepair (F : B → Type cu) (x : Sigma F) (b : B) (h : x.1 = b) :
    Sigma.mk b (move F h x.2) = x
```


## Theorem 59.6 · Full faithfulness on maps.

Assembly induces an isomorphism from the type of fiberwise functions between two families to the type of maps between their assemblies over B.

Checked inline · 59. From a family to a map and back · PDF code p. 334 · EPUB c59.xhtml · [F23.clsMapEquiv](F23.lean#L7526)

```lean
theorem clsMapEquiv (F H : B → Type cu) :
    ∃ e : Iso (∀ b, F b → H b) (ClsMap (clsPack F) (clsPack H)),
      e.go = clsAssembleMap
```


## Exercise 59.7 · Two corrections.

Suppose corrections f and g are performed successively in each fiber. Compare the assembly of their composite with successively applying their assemblies.

Checked inline · 59. From a family to a map and back · PDF code p. 334 · EPUB c59.xhtml · [F23.clsComposeMaps](F23.lean#L7544)

```lean
theorem clsComposeMaps (f : ∀ b, F b → H b) (g : ∀ b, H b → M b)
    (x : Sigma F) :
    (clsAssembleMap (F := F) (H := M) (fun b u => g b (f b u))).act x =
    (clsAssembleMap g).act ((clsAssembleMap f).act x)
```


## Lemma 60.1 · The square commutes.

Projecting the original point of an element of the new total type gives the same result as applying f to its new index.

Checked inline · 60. Changing the base by pullback · PDF code p. 336 · EPUB c60.xhtml · [F23.clsSquare](F23.lean#L7585)

```lean
theorem clsSquare (E : ClsOver B) (f : J → B) (x : (clsPull E f).dom) :
    E.pr (clsTop E f x) = f ((clsPull E f).pr x)
```


## Exercise 60.2 · Two projections determine a point.

Prove that an element in this square is determined by its two projections to J and E.

Checked inline · 60. Changing the base by pullback · PDF code p. 336 · EPUB c60.xhtml · [F23.clsPullPoint](F23.lean#L7595)

```lean
theorem clsPullPoint (E : ClsOver B) (f : J → B)
    (x y : (clsPull E f).dom)
    (h : (clsPull E f).pr x = (clsPull E f).pr y)
    (k : clsTop E f x = clsTop E f y) : x = y
```


## Theorem 60.3 · The pullback universal property.

For every test type K the projection of functions into the square is an isomorphism onto the type of cones.

Checked inline · 60. Changing the base by pullback · PDF code p. 337 · EPUB c60.xhtml · [F23.clsPullback](F23.lean#L7627)

```lean
theorem clsPullback (E : ClsOver B) (f : J → B) (K : Type cu) :
    ∃ e : Iso (K → (clsPull E f).dom) (ClsCone E f K),
      e.go = clsProject E f
```


## Exercise 60.4 · Uniqueness with explicit equations.

Let t be any proposed mediating function for a cone s. Assume both projected functions agree pointwise with its legs. Show t is the canonical mediating function.

Checked inline · 60. Changing the base by pullback · PDF code p. 338 · EPUB c60.xhtml · [F23.clsLiftUnique](F23.lean#L7644)

```lean
theorem clsLiftUnique (E : ClsOver B) (f : J → B) (s : ClsCone E f K)
    (t : K → (clsPull E f).dom)
    (h : ∀ k, (clsPull E f).pr (t k) = s.index k)
    (d : ∀ k, clsTop E f (t k) = s.point k) : t = clsLift s
```


## Lemma 60.5 · The original fiber reappears.

In the pullback of E along f, the fiber over j is isomorphic to the fiber of E over f of j.

Checked inline · 60. Changing the base by pullback · PDF code p. 339 · EPUB c60.xhtml · [F23.clsPullFiber](F23.lean#L7661)

```lean
theorem clsPullFiber (E : ClsOver B) (f : J → B) (j : J) :
    ∃ e : Iso (clsSort (clsPull E f) j) (clsSort E (f j)),
      ∀ x, e.go x =
        move (fun t => clsSort E (f t)) x.property x.val.2
```


## Theorem 60.6 · Composition of base changes.

The pullback first along f and then along g is isomorphic over K to the pullback along their composite. The comparison preserves the original point of E as well.

Checked inline · 60. Changing the base by pullback · PDF code p. 339 · EPUB c60.xhtml · [F23.clsPaste](F23.lean#L7673)

```lean
theorem clsPaste (E : ClsOver B) (f : J → B) (g : K → J) :
    ∃ e : ClsIso (clsPull (clsPull E f) g) (clsPull E (f ∘ g)),
      ∀ x, clsTop E (f ∘ g) (e.maps.go x) =
        clsTop E f (clsTop (clsPull E f) g x)
```


## Exercise 60.7 · Pulling back along the identity.

Produce the unit comparison over B and identify its forward map.

Checked inline · 60. Changing the base by pullback · PDF code p. 340 · EPUB c60.xhtml · [F23.clsPullId](F23.lean#L7696)

```lean
theorem clsPullId (E : ClsOver B) :
    ∃ e : ClsIso (clsPull E id) E, e.maps.go = clsTop E id
```


## Lemma 61.1 · The generic square.

Sending a pair to its marked set and forgetting the mark has the same effect as projecting its index and applying the family.

Checked inline · 61. The generic family of pointed sets · PDF code p. 342 · EPUB c61.xhtml · [F23.clsGenericSquare](F23.lean#L7739)

```lean
theorem clsGenericSquare (F : B → Type cu) (x : Sigma F) :
    clsForget (clsMark F x) = F ((clsPack F).pr x)
```


## Lemma 61.2 · Changing the displayed set.

If the underlying set of a marked set s is equal to T, displaying T with the transported mark gives s again.

Checked inline · 61. The generic family of pointed sets · PDF code p. 343 · EPUB c61.xhtml · [F23.clsDisplay](F23.lean#L7761)

```lean
theorem clsDisplay (s : ClsMarked.{cu}) (T : Type cu) (h : clsForget s = T) :
    (⟨T,carry h s.2⟩ : ClsMarked.{cu}) = s
```


## Exercise 61.3 · A request is determined by two functions.

Show that two requests agree if their indices and marked sets agree pointwise.

Checked inline · 61. The generic family of pointed sets · PDF code p. 343 · EPUB c61.xhtml · [F23.clsRequestExt](F23.lean#L7772)

```lean
theorem clsRequestExt (s t : ClsRequest F K)
    (h : ∀ k, s.index k = t.index k) (d : ∀ k, s.mark k = t.mark k) :
    s = t
```

- Checked inside [F23.clsRequestExt / p](F23.lean#L7775) · `:= funext h`
- Checked inside [F23.clsRequestExt / q](F23.lean#L7776) · `:= funext d`

## Theorem 61.4 · Pulling back the generic projection.

For every family F and small test type K, the canonical map sending functions into the assembly to requests is an isomorphism.

Checked inline · 61. The generic family of pointed sets · PDF code p. 344 · EPUB c61.xhtml · [F23.clsGenericPull](F23.lean#L7791)

```lean
theorem clsGenericPull (F : B → Type cu) (K : Type cu) :
    ∃ e : Iso (ULift.{cu+1} (K → Sigma F)) (ClsRequest F K),
      ∀ t, e.go t = clsRequest F t.down
```


## Exercise 61.5 · What is the classifying square of a given object?

For an object E over B exhibit a classifying function and an isomorphism over B from its assembly to E. Show that the fiber at any b in this proposed function really is the type of points of E with projection b.

Checked inline · 61. The generic family of pointed sets · PDF code p. 345 · EPUB c61.xhtml · [F23.clsClassify](F23.lean#L7812)

```lean
theorem clsClassify (E : ClsOver B) :
    ∃ F : B → Type cu, Nonempty (ClsIso (clsPack F) E) ∧
      ∀ b, F b = Fiber E.pr b
```


## Counterexample 61.6 · Genericity without univalence.

No native loop of the two-element family over Unit induces the exchange of its two labels.

Checked inline · 61. The generic family of pointed sets · PDF code p. 347 · EPUB c61.xhtml · [F23.clsNativeGap](F23.lean#L7842)

```lean
theorem clsNativeGap (p : clsBits = clsBits) :
    clsAlong p ≠ clsExchange.maps.go
```

- Checked inside [F23.clsNativeGap / k](F23.lean#L7847) · `: false = true`

## Lemma 62.1 · Determine an isomorphism over B.

Two isomorphisms over B agree if their forward maps on total types agree at each point.

Checked inline · 62. What the classifier remembers · PDF code p. 349 · EPUB c62.xhtml · [F23.clsIsoExt](F23.lean#L7895)

```lean
theorem clsIsoExt (e d : ClsIso P Q) (h : ∀ x, e.maps.go x = d.maps.go x) :
    e = d
```

- Checked inside [F23.clsIsoExt / k](F23.lean#L7897) · `:= grpIsoExt e.maps d.maps h`

## Exercise 62.2 · Detect a fiber element.

If two pairs have the same specified index b and are equal, show that their payloads agree.

Checked inline · 62. What the classifier remembers · PDF code p. 350 · EPUB c62.xhtml · [F23.clsPayload](F23.lean#L7909)

```lean
theorem clsPayload (F : B → Type cu) (b : B) (x y : F b)
    (h : Sigma.mk b x = Sigma.mk b y) : x = y
```


## Lemma 62.3 · Recover the output pair.

At a fixed b the pair formed from b and the forward reading of x is the forward image of the pair formed from b and x. The reverse reading has the corresponding property.

Checked inline · 62. What the classifier remembers · PDF code p. 351 · EPUB c62.xhtml · [F23.clsRecoverPair](F23.lean#L7931)

```lean
theorem clsRecoverPair (e : ClsIso (clsPack F) (clsPack H)) (b : B) :
    (∀ x, Sigma.mk b (clsForward e b x) = e.maps.go ⟨b,x⟩) ∧
    (∀ y, Sigma.mk b (clsReverse e b y) = e.maps.back ⟨b,y⟩)
```


## Proposition 62.4 · The recovered functions are inverse.

At every b, the reverse reading undoes the forward reading and the forward reading undoes the reverse reading.

Checked inline · 62. What the classifier remembers · PDF code p. 351 · EPUB c62.xhtml · [F23.clsRecoverInv](F23.lean#L7943)

```lean
theorem clsRecoverInv (e : ClsIso (clsPack F) (clsPack H)) (b : B) :
    (∀ x, clsReverse e b (clsForward e b x) = x) ∧
    (∀ y, clsForward e b (clsReverse e b y) = y)
```


## Theorem 62.5 · Paths classify isomorphisms over the base.

For any F and H over a discrete small base, the canonical action of paths of codes on their assemblies is an isomorphism from the arrow set between the codes to the set of isomorphisms of assemblies over the base.

Checked inline · 62. What the classifier remembers · PDF code p. 353 · EPUB c62.xhtml · [F23.clsPathComparison](F23.lean#L7974)

```lean
theorem clsPathComparison (F H : B → Type cu) :
    ∃ d : Iso ((clsCodes B).Hom F H) (ClsIso (clsPack F) (clsPack H)),
      ∀ p, d.go p = clsPathAct (F := F) (H := H) p
```


## Exercise 62.6 · Compatibility with composition.

Prove that the action of two successive paths is the composite of their actions on the total types.

Checked inline · 62. What the classifier remembers · PDF code p. 353 · EPUB c62.xhtml · [F23.clsPathCompose](F23.lean#L7992)

```lean
theorem clsPathCompose (p : ∀ b, Iso (F b) (H b))
    (q : ∀ b, Iso (H b) (M b)) (x : Sigma F) :
    (clsPathAct (F := F) (H := M) (fun b => grpSeq (p b) (q b))).maps.go x =
      (clsPathAct q).maps.go ((clsPathAct p).maps.go x)
```


## Exercise 62.7 · Recover the missing exchange.

Exhibit a loop of codes over the one-point base that acts as the exchange of Chapter 61.

Checked inline · 62. What the classifier remembers · PDF code p. 354 · EPUB c62.xhtml · [F23.clsExchangeFound](F23.lean#L8004)

```lean
theorem clsExchangeFound :
    ∃ p : (clsCodes Unit).Hom clsBits clsBits,
      clsPathAct (F := clsBits) (H := clsBits) p = clsExchange
```


## Theorem 62.8 · Substitution is pullback.

Assembly after substitution along f is isomorphic over J to pulling the assembly back along f. The top projection of this comparison sends a point at j to the same payload at f of j.

Checked inline · 62. What the classifier remembers · PDF code p. 355 · EPUB c62.xhtml · [F23.clsSubstitution](F23.lean#L8021)

```lean
theorem clsSubstitution (F : B → Type cu) (f : J → B) :
    ∃ e : ClsIso (clsPack (fun j => F (f j))) (clsPull (clsPack F) f),
      ∀ j x, clsTop (clsPack F) f (e.maps.go ⟨j,x⟩) = ⟨f j,x⟩
```


## Theorem 63.1 · Testing by mapping types.

For any reflector L, domain X and local codomain Y, precomposition by the unit is an isomorphism from functions on L X with values in Y to functions on X with values in Y.

Checked inline · 63. Reflection and modal types · PDF code p. 358 · EPUB c63.xhtml · [F23.modlMapping](F23.lean#L8075)

```lean
theorem modlMapping (L : modlReflector.{u}) (X Y : Type u)
    (h : L.localType Y) :
    ∃ e : Iso (L.obj X → Y) (X → Y), ∀ g, e.go g = g ∘ L.eta
```


## Lemma 63.2 · Agreement on generators.

Two maps from L X into a local type agreeing on every unit value are equal.

Checked inline · 63. Reflection and modal types · PDF code p. 359 · EPUB c63.xhtml · [F23.modlGenerators](F23.lean#L8090)

```lean
theorem modlGenerators (L : modlReflector.{u}) (h : L.localType V)
    (f g : L.obj U → V) (eq : ∀ x, f (L.eta x) = g (L.eta x)) : f = g
```


## Proposition 63.3 · Naturality and composition.

Applying L f to the unit at x gives the unit at f x. Furthermore, reflection of a composite is the composite of the reflected maps.

Checked inline · 63. Reflection and modal types · PDF code p. 360 · EPUB c63.xhtml · [F23.modlCompose](F23.lean#L8112)

```lean
theorem modlCompose (L : modlReflector.{u}) (f : U → V) (g : V → W) :
    (∀ x, modlMap L f (L.eta x) = L.eta (f x)) ∧
      modlMap L (g ∘ f) = modlMap L g ∘ modlMap L f
```


## Exercise 63.4 · Identity preservation.

Verify that reflection sends the identity of U to the identity of L U.

Checked inline · 63. Reflection and modal types · PDF code p. 360 · EPUB c63.xhtml · [F23.modlIdentity](F23.lean#L8126)

```lean
theorem modlIdentity (L : modlReflector.{u}) (U : Type u) :
    modlMap L (@id U) = id
```


## Theorem 63.5 · Recognition by the unit.

A type X is local exactly when its unit is the forward map of an isomorphism from X to L X.

Checked inline · 63. Reflection and modal types · PDF code p. 361 · EPUB c63.xhtml · [F23.modlRecognize](F23.lean#L8137)

```lean
theorem modlRecognize (L : modlReflector.{u}) (X : Type u) :
    L.localType X ↔ ∃ e : Iso X (L.obj X), e.go = L.eta
```

- Checked inside [F23.modlRecognize / a](F23.lean#L8142) · `(x : X) : r (L.eta x) = x`
- Checked inside [F23.modlRecognize / b](F23.lean#L8143) · `: L.eta ∘ r = id`

## Exercise 63.6 · Dependent sums of local types.

Prove that the support reflector is closed under the stated dependent sums.

Checked inline · 63. Reflection and modal types · PDF code p. 362 · EPUB c63.xhtml · [F23.modlSupportClosure](F23.lean#L8178)

```lean
theorem modlSupportClosure : modlSigmaClosed modlSupport.{u}
```


## Example 63.7 · A one-step locality test.

A type U is local for support exactly when every map from Bool into U factors through the unique function from Bool to Unit.

Checked inline · 63. Reflection and modal types · PDF code p. 362 · EPUB c63.xhtml · [F23.modlTwoPoint](F23.lean#L8189)

```lean
theorem modlTwoPoint (U : Type u) :
    modlSupport.localType U ↔
      ∀ f : Bool → U, ∃ g : Unit → U, ∀ b, g () = f b
```


## Proposition 64.1 · Orthogonality of the factors.

If s has a cover certificate and m is an embedding, then s is left orthogonal to m.

Checked inline · 64. Detecting a map by lifting problems · PDF code p. 364 · EPUB c64.xhtml · [F23.modlLift](F23.lean#L8222)

```lean
theorem modlLift (s : U → V) (m : W → A)
    (c : depCover s) (e : depEmbed m) : modlOrth s m
```


## Lemma 64.2 · A single square detects coverage.

If s is left orthogonal to its own image inclusion, then it has a cover certificate.

Checked inline · 64. Detecting a map by lifting problems · PDF code p. 364 · EPUB c64.xhtml · [F23.modlCoverTest](F23.lean#L8234)

```lean
theorem modlCoverTest (s : U → V)
    (h : modlOrth s (depInclude s)) : Nonempty (depCover s)
```

- Checked inside [F23.modlCoverTest / p](F23.lean#L8238) · `: (d y).1 = y`

## Exercise 64.3 · The dual square.

Suppose the canonical map from W to the image of m is left orthogonal to m. Prove that m is an embedding.

Checked inline · 64. Detecting a map by lifting problems · PDF code p. 365 · EPUB c64.xhtml · [F23.modlEmbeddingTest](F23.lean#L8247)

```lean
theorem modlEmbeddingTest (m : W → A)
    (h : modlOrth (depHit m) m) : depEmbed m
```

- Checked inside [F23.modlEmbeddingTest / p](F23.lean#L8252) · `: depHit m x = depHit m y`

## Theorem 64.4 · The left class.

A map s is a cover exactly when it is left orthogonal to all embeddings between small types.

Checked inline · 64. Detecting a map by lifting problems · PDF code p. 365 · EPUB c64.xhtml · [F23.modlLeftClass](F23.lean#L8266)

```lean
theorem modlLeftClass (s : U → V) :
    Nonempty (depCover s) ↔
      ∀ {X Y : Type u} (m : X → Y), depEmbed m → modlOrth s m
```


## Theorem 64.5 · The right class.

A map m is an embedding exactly when every cover between small types is left orthogonal to m.

Checked inline · 64. Detecting a map by lifting problems · PDF code p. 366 · EPUB c64.xhtml · [F23.modlRightClass](F23.lean#L8281)

```lean
theorem modlRightClass (m : W → A) :
    depEmbed m ↔
      ∀ {X Y : Type u} (s : X → Y), depCover s → modlOrth s m
```


## Exercise 64.6 · The unique comparison.

Construct the comparison and show that every map commuting with the projection triangle equals it.

Checked inline · 64. Detecting a map by lifting problems · PDF code p. 367 · EPUB c64.xhtml · [F23.modlCompare](F23.lean#L8303)

```lean
theorem modlCompare (s : U → V) (t : U → W) (m : V → A) (n : W → A)
    (c : depCover s) (e : depEmbed n) (eq : m ∘ s = n ∘ t) :
    ∃ d : V → W, d ∘ s = t ∧ n ∘ d = m ∧ ∀ k, n ∘ k = m → k = d
```


## Theorem 64.7 · Uniqueness of image factorizations.

Two cover and embedding factorizations of the same map admit an isomorphism of their intermediate types commuting with both triangles. Its forward map is uniquely determined by the projection triangle.

Checked inline · 64. Detecting a map by lifting problems · PDF code p. 367 · EPUB c64.xhtml · [F23.modlImageUnique](F23.lean#L8315)

```lean
theorem modlImageUnique (s : U → V) (t : U → W) (m : V → A) (n : W → A)
    (cs : depCover s) (ct : depCover t) (em : depEmbed m)
    (en : depEmbed n) (eq : m ∘ s = n ∘ t) :
    ∃ e : Iso V W, e.go ∘ s = t ∧ n ∘ e.go = m ∧
      ∀ k, n ∘ k = m → k = e.go
```


## Lemma 65.1 · Two coordinates suffice.

Two points of the pullback with equal projections to U and W are equal.

Checked inline · 65. Changing the base of an image · PDF code p. 369 · EPUB c65.xhtml · [F23.modlPullExt](F23.lean#L8355)

```lean
theorem modlPullExt (f : U → V) (g : W → V) (p q : modlPull f g)
    (h : modlFirst f g p = modlFirst f g q)
    (k : modlBase f g p = modlBase f g q) : p = q
```


## Theorem 65.2 · The universal square.

The pullback projections commute after applying f and g. Given maps a to U and b to W from a common type A making the analogous square commute, there is a unique map from A to the pullback with projections a and b.

Checked inline · 65. Changing the base of an image · PDF code p. 369 · EPUB c65.xhtml · [F23.modlUniversal](F23.lean#L8370)

```lean
theorem modlUniversal (f : U → V) (g : W → V) (a : A → U) (b : A → W)
    (h : ∀ z, f (a z) = g (b z)) :
    (∀ p, f (modlFirst f g p) = g (modlBase f g p)) ∧
      ∃ d : A → modlPull f g, modlFirst f g ∘ d = a ∧
        modlBase f g ∘ d = b ∧
        ∀ k, modlFirst f g ∘ k = a → modlBase f g ∘ k = b → k = d
```


## Lemma 65.3 · The fiber comparison.

For each w the fiber of the changed map over w is isomorphic to the fiber of f over g w by a map that preserves the compatible input coordinate.

Checked inline · 65. Changing the base of an image · PDF code p. 371 · EPUB c65.xhtml · [F23.modlFiberChange](F23.lean#L8401)

```lean
theorem modlFiberChange (f : U → V) (g : W → V) (w : W) :
    ∃ e : Iso (Fiber (modlBase f g) w) (Fiber f (g w)),
      ∀ p, (e.go p).val = modlFirst f g p.val
```


## Proposition 65.4 · Stability of covers.

Every base change of a cover is a cover.

Checked inline · 65. Changing the base of an image · PDF code p. 371 · EPUB c65.xhtml · [F23.modlPullCover](F23.lean#L8412)

```lean
theorem modlPullCover (f : U → V) (g : W → V) (c : depCover f) :
    Nonempty (depCover (modlBase f g))
```


## Exercise 65.5 · Stability of embeddings.

If f is an embedding, prove that its base change along any g is an embedding.

Checked inline · 65. Changing the base of an image · PDF code p. 371 · EPUB c65.xhtml · [F23.modlPullEmbed](F23.lean#L8424)

```lean
theorem modlPullEmbed (f : U → V) (g : W → V) (h : depEmbed f) :
    depEmbed (modlBase f g)
```


## Lemma 65.6 · Covering the restricted image.

The map modlHitOver is a cover.

Checked inline · 65. Changing the base of an image · PDF code p. 372 · EPUB c65.xhtml · [F23.modlHitCover](F23.lean#L8446)

```lean
theorem modlHitCover (f : U → V) (g : W → V) :
    Nonempty (depCover (modlHitOver f g))
```

- Checked inside [F23.modlHitCover / h](F23.lean#L8448) · `:= modlPullEmbed (depInclude f) g (depImageProjection f)`
- Checked inside [F23.modlHitCover / eq](F23.lean#L8453) · `: modlHitOver f g p = t`

## Theorem 65.7 · Images commute with base change.

The image of the changed map is isomorphic over W to the pullback of the original image inclusion. This comparison takes each canonical image point to the point obtained by modlHitOver.

Checked inline · 65. Changing the base of an image · PDF code p. 373 · EPUB c65.xhtml · [F23.modlImageChange](F23.lean#L8462)

```lean
theorem modlImageChange (f : U → V) (g : W → V) :
    ∃ e : Iso (depImage (modlBase f g)) (modlPull (depInclude f) g),
      e.go ∘ depHit (modlBase f g) = modlHitOver f g ∧
      modlBase (depInclude f) g ∘ e.go = depInclude (modlBase f g)
```


## Exercise 65.8 · Uniqueness over the base.

Prove that any two candidate comparison maps in the direction of Theorem 65.7 which agree over W are equal, without assuming either one is invertible.

Checked inline · 65. Changing the base of an image · PDF code p. 373 · EPUB c65.xhtml · [F23.modlComparisonUnique](F23.lean#L8478)

```lean
theorem modlComparisonUnique (f : U → V) (g : W → V)
    (a b : depImage (modlBase f g) → modlPull (depInclude f) g)
    (h : modlBase (depInclude f) g ∘ a = modlBase (depInclude f) g ∘ b) :
    a = b
```


## Theorem 66.1 · The global test.

A map f from U to V is inverted by support if and only if there exists a function from V to the support of U.

Checked inline · 66. Local tests for invisible maps · PDF code p. 375 · EPUB c66.xhtml · [F23.modlGlobalTest](F23.lean#L8507)

```lean
theorem modlGlobalTest (f : U → V) :
    modlInverted modlSupport f ↔ Nonempty (V → depSupport U)
```


## Proposition 66.2 · Every cover passes the global test.

A cover is inverted by support.

Checked inline · 66. Local tests for invisible maps · PDF code p. 376 · EPUB c66.xhtml · [F23.modlCoverInverted](F23.lean#L8522)

```lean
theorem modlCoverInverted (f : U → V) (c : depCover f) :
    modlInverted modlSupport f
```


## Counterexample 66.3 · A missing output is invisible globally.

The map from Unit to Bool selecting false is inverted by support but has no cover certificate.

Checked inline · 66. Local tests for invisible maps · PDF code p. 376 · EPUB c66.xhtml · [F23.modlBlind](F23.lean#L8534)

```lean
theorem modlBlind :
    let f := fun _ : Unit => false
    modlInverted modlSupport f ∧ ¬ Nonempty (depCover f)
```

- Checked inside [F23.modlBlind / impossible](F23.lean#L8540) · `(q : depSupport (Fiber f true)) : False`
- Checked inside [F23.modlBlind / bad](F23.lean#L8543) · `: false = true`

## Lemma 66.4 · Constant probes suffice.

Suppose for every y the pullback of f along the constant function on V with value y is inverted by support. Then f is a cover.

Checked inline · 66. Local tests for invisible maps · PDF code p. 377 · EPUB c66.xhtml · [F23.modlProbe](F23.lean#L8557)

```lean
theorem modlProbe (f : U → V)
    (h : ∀ y, modlInverted modlSupport (modlBase f (fun _ : V => y))) :
    Nonempty (depCover f)
```


## Theorem 66.5 · Stable inversion detects covers.

The map f admits a cover certificate exactly when every base change of f along a small type is inverted by support.

Checked inline · 66. Local tests for invisible maps · PDF code p. 378 · EPUB c66.xhtml · [F23.modlStableTest](F23.lean#L8572)

```lean
theorem modlStableTest (f : U → V) :
    Nonempty (depCover f) ↔
      ∀ {X : Type u} (g : X → V),
        modlInverted modlSupport (modlBase f g)
```


## Exercise 66.6 · An embedding under stable inversion.

Prove that an embedding passing every base change test is itself an isomorphism of sets in the sense of admitting a two-sided inverse.

Checked inline · 66. Local tests for invisible maps · PDF code p. 378 · EPUB c66.xhtml · [F23.modlRecover](F23.lean#L8589)

```lean
theorem modlRecover (f : U → V) (e : depEmbed f)
    (h : ∀ {X : Type u} (g : X → V),
      modlInverted modlSupport (modlBase f g)) :
    ∃ i : Iso U V, i.go = f
```


## Exercise 66.7 · Disjoint points.

Pull back the constant false and constant true maps from Unit to Bool against each other. Show that the support of their pullback is empty but that the pullback of their reflected maps has a point.

Checked inline · 66. Local tests for invisible maps · PDF code p. 379 · EPUB c66.xhtml · [F23.modlDisjoint](F23.lean#L8606)

```lean
theorem modlDisjoint :
    let f := fun _ : Unit => false
    let g := fun _ : Unit => true
    (¬ Nonempty (depSupport (modlPull f g))) ∧
      Nonempty (modlPull (modlMap modlSupport f) (modlMap modlSupport g))
```

- Checked inside [F23.modlDisjoint / bad](F23.lean#L8616) · `: false = true`

## Corollary 66.8 · Failure of left exactness.

For some pair of maps into a common codomain no isomorphism exists between the support of their pullback and the pullback of their reflected maps.

Checked inline · 66. Local tests for invisible maps · PDF code p. 380 · EPUB c66.xhtml · [F23.modlNotLex](F23.lean#L8626)

```lean
theorem modlNotLex :
    ∃ f g : Unit → Bool, ¬ Nonempty
      (Iso (depSupport (modlPull f g))
        (modlPull (modlMap modlSupport f) (modlMap modlSupport g)))
```


## Theorem 67.1 · The missing edge.

In a groupoid there is a unique lower edge s for which travelling along q then s equals travelling along p then r.

Checked inline · 67. Three sides of a square · PDF code p. 383 · EPUB c67.xhtml · [F23.boxUnique](F23.lean#L8669)

```lean
theorem boxUnique (G : GrpBase O) (p : G.Hom i j)
    (q : G.Hom i k) (r : G.Hom j l) :
    ∃ s : G.Hom k l, G.seq q s = G.seq p r ∧
      ∀ t, G.seq q t = G.seq p r → t = s
```

- Checked inside [F23.boxUnique / fit](F23.lean#L8673) · `: G.seq q (boxBottom G p q r) = G.seq p r`

## Lemma 67.2 · The edge in a family.

Let a family of sets act on the groupoid. Carrying an element from the upper left down and across the computed edge gives exactly its value after travelling across the top and down the right.

Checked inline · 67. Three sides of a square · PDF code p. 383 · EPUB c67.xhtml · [F23.boxAct](F23.lean#L8684)

```lean
theorem boxAct {T : O → Type gw} (F : GrpFamily G T)
    (p : G.Hom i j) (q : G.Hom i k) (r : G.Hom j l) (a : T i) :
    F.act (boxBottom G p q r) (F.act q a) = F.act r (F.act p a)
```


## Exercise 67.3 · Paste two open squares.

Suppose p and t are successive top edges. The outer sides are q and u and the shared vertical edge is r. Compare the composite of the separately computed lower edges with the lower edge computed after erasing the shared side.

Checked inline · 67. Three sides of a square · PDF code p. 384 · EPUB c67.xhtml · [F23.boxPaste](F23.lean#L8697)

```lean
theorem boxPaste {m n : O} (G : GrpBase O) (p : G.Hom i j)
    (t : G.Hom j m) (q : G.Hom i k) (r : G.Hom j l) (u : G.Hom m n) :
    G.seq (boxBottom G p q r) (boxBottom G t r u) =
    boxBottom G (G.seq p t) q u
```


## Exercise 67.4 · A square with unchanged endpoints.

In the groupoid of small sets, take the top edge to be the identity of Bool. Take both vertical edges to be the interchange. Find the lower edge. What happens if only the left edge is changed to the identity?

Checked inline · 67. Three sides of a square · PDF code p. 384 · EPUB c67.xhtml · [F23.boxTwoBits](F23.lean#L8711)

```lean
theorem boxTwoBits :
    boxBottom (grpSet.{0}) (i := Bool) (j := Bool) (k := Bool) (l := Bool)
      (grpId Bool) uaSwap uaSwap = grpId Bool ∧
    boxBottom (grpSet.{0}) (i := Bool) (j := Bool) (k := Bool) (l := Bool)
      (grpId Bool) (grpId Bool) uaSwap = uaSwap
```


## Theorem 68.1 · The comparison over a common type.

An output y has the same image under b as the input x has under a exactly when y is the result of crossing the span.

Checked inline · 68. Gluing a change of representation · PDF code p. 387 · EPUB c68.xhtml · [F23.glueObservation](F23.lean#L8753)

```lean
theorem glueObservation (a : Iso U W) (b : Iso V W) (x : U) (y : V) :
    b.go y = a.go x ↔ y = (glueCross a b).go x
```


## Corollary 68.2 · The right face is the identity.

When the target already is the common type and uses the identity comparison, crossing the span recovers the given isomorphism.

Checked inline · 68. Gluing a change of representation · PDF code p. 388 · EPUB c68.xhtml · [F23.glueEnd](F23.lean#L8768)

```lean
theorem glueEnd (a : Iso U V) : glueCross a (grpId V) = a
```


## Exercise 68.3 · A second common type.

Relabel W by any isomorphism d. Prove that changing both observation maps by d leaves the crossing unchanged.

Checked inline · 68. Gluing a change of representation · PDF code p. 388 · EPUB c68.xhtml · [F23.glueCommon](F23.lean#L8779)

```lean
theorem glueCommon {Z' : Type u} (a : Iso U W) (b : Iso V W) (d : Iso W Z') :
    glueCross (grpSeq a d) (grpSeq b d) = glueCross a b
```


## Exercise 68.4 · Eliminate an intermediate representation.

Given three observations a, b and d into W, show that crossing from a to b and then from b to d agrees with the direct crossing.

Checked inline · 68. Gluing a change of representation · PDF code p. 388 · EPUB c68.xhtml · [F23.glueMiddle](F23.lean#L8791)

```lean
theorem glueMiddle {Z' : Type u} (a : Iso U W) (b : Iso V W) (d : Iso Z' W) :
    grpSeq (glueCross a b) (glueCross b d) = glueCross a d
```


## Theorem 69.1 · Detecting an isomorphism.

Suppose observations separate points of V. Two isomorphisms from U to V agree exactly when every observation gives identical answers on their images of every input.

Checked inline · 69. Which measurements detect a path? · PDF code p. 390 · EPUB c69.xhtml · [F23.seenIso](F23.lean#L8818)

```lean
theorem seenIso {J R₀ : Type} (obs : J → V → R₀) (sep : seesPoints obs)
    (a b : Iso U V) :
    a = b ↔ ∀ x z, obs z (a.go x) = obs z (b.go x)
```


## Corollary 69.2 · A test of paths.

For a faithful groupoid family, if a separating collection of observations at the target cannot distinguish the actions of two parallel paths on any input, those paths agree.

Checked inline · 69. Which measurements detect a path? · PDF code p. 390 · EPUB c69.xhtml · [F23.seenArrow](F23.lean#L8833)

```lean
theorem seenArrow {J R₀ : Type} (F : GrpFamily G L) (hF : grpFaithful F)
    (obs : J → L j → R₀) (sep : seesPoints obs) (p q : G.Hom i j)
    (h : ∀ x z, obs z (F.act p x) = obs z (F.act q x)) : p = q
```


## Exercise 69.3 · The cheapest Boolean experiment.

For a Boolean automorphism, show that observing only the image of false determines the automorphism. This time we are restricting the input, in addition to taking the identity observation at the output.

Checked inline · 69. Which measurements detect a path? · PDF code p. 391 · EPUB c69.xhtml · [F23.seenBit](F23.lean#L8845)

```lean
theorem seenBit (a b : Iso Bool Bool) (h : a.go false = b.go false) :
    a = b
```

- Checked inside [F23.seenBit / diff](F23.lean#L8847) · `(e : Iso Bool Bool) : e.go true ≠ e.go false`
- Checked inside [F23.seenBit / bad](F23.lean#L8849) · `: true = false`
- Checked inside [F23.seenBit / ha](F23.lean#L8856) · `:= diff a`
- Checked inside [F23.seenBit / hb](F23.lean#L8857) · `:= diff b`

## Exercise 69.4 · The third box.

On a three-element carrier find two distinct isomorphisms that give the same answer on the first box. The first box is represented by none, and the others by the two Boolean values inside some.

Checked inline · 69. Which measurements detect a path? · PDF code p. 392 · EPUB c69.xhtml · [F23.seenThree](F23.lean#L8869)

```lean
theorem seenThree :
    ∃ a b : Iso (Option Bool) (Option Bool),
      a.go none = b.go none ∧ a ≠ b
```

- Checked inside [F23.seenThree / inv](F23.lean#L8873) · `: ∀ x, k (k x) = x`
- Checked inside [F23.seenThree / bad](F23.lean#L8877) · `: some true = some false`

## Theorem 69.5 · All but one.

Fix x in U. Given isomorphisms a and b from U to V which agree away from x, and a decision procedure for equality to x, the two isomorphisms coincide.

Checked inline · 69. Which measurements detect a path? · PDF code p. 393 · EPUB c69.xhtml · [F23.seenOmitOne](F23.lean#L8890)

```lean
theorem seenOmitOne (a b : Iso U V) (x : U)
    (test : ∀ y, Decidable (y = x)) (h : ∀ y, y ≠ x → a.go y = b.go y) :
    a = b
```

- Checked inside [F23.seenOmitOne / ey](F23.lean#L8894) · `: b.go y = a.go x`
- Checked inside [F23.seenOmitOne / yx](F23.lean#L8895) · `: y = x`
- Checked inside [F23.seenOmitOne / k](F23.lean#L8899) · `:= (h y ne).trans ey`

## Exercise 69.6 · A hidden swap survives processing.

Suppose an experiment on Option Bool only ever asks for the value at none. It may apply any function to that output. Prove that the two isomorphisms from the three-box experiment still evade every such attempt to distinguish them.

Checked inline · 69. Which measurements detect a path? · PDF code p. 394 · EPUB c69.xhtml · [F23.seenPostprocess](F23.lean#L8913)

```lean
theorem seenPostprocess :
    ∃ a b : Iso (Option Bool) (Option Bool), a ≠ b ∧
      ∀ g : Option Bool → Bool, g (a.go none) = g (b.go none)
```
