# F24 · Large-Scale Formalization

Working draft. The English statements below include the assumptions. The Lean signatures use the variables declared in the linked source. Each numbered result is followed by its proof or solution and its complete code. Local steps are checked within the enclosing declaration.

[PDF](F24.pdf) · [EPUB](F24.epub) · [Dependencies](axioms.txt)

## Theorem 1.1 · Least propagation.

Let R contain every edit. Suppose that whenever x uses y and y belongs to R, x also belongs to R. Then every affected declaration belongs to R.

Checked inline · 1. From edit to rebuild · PDF code p. 5 · EPUB c1.xhtml · [F24.least](F24.lean#L37)

```lean
theorem least (R : D → Prop) (base : ∀ x, edit x → R x)
    (closed : ∀ x y, uses x y → R y → R x) :
    ∀ x, Affected uses edit x → R x
```


## Exercise 1.2 · The clean boundary.

Call a declaration clean if it is unaffected. Prove that a clean declaration is unedited and all its immediate prerequisites are clean. Give a direct argument that remains valid in the presence of cycles.

Checked inline · 1. From edit to rebuild · PDF code p. 5 · EPUB c1.xhtml · [F24.boundary](F24.lean#L51)

```lean
theorem boundary (x : D) (clean : ¬ Affected uses edit x) :
    ¬ edit x ∧ ∀ y, uses x y → ¬ Affected uses edit y
```


## Theorem 2.1 · Reuse under a local contract.

Given a ranking and local agreement, the old and fresh assignments agree at every clean declaration.

Checked inline · 2. What a clean certificate needs · PDF code p. 7 · EPUB c2.xhtml · [F24.reuse](F24.lean#L81)

```lean
theorem reuse (old fresh : D → V) (r : D → Nat) (order : Ranked uses r)
    (contract : Local uses edit old fresh) (x : D)
    (clean : ¬ Affected uses edit x) : old x = fresh x
```

- Checked inside [F24.reuse / lt](F24.lean#L90) · `:= order x y edge`

## Exercise 2.2 · Circular reassurance.

Construct a one-node graph with no edits and a local contract in which a clean node has different old and fresh Boolean values. Identify the precise failure of the rank assumption.

Checked inline · 2. What a clean certificate needs · PDF code p. 7 · EPUB c2.xhtml · [F24.circular](F24.lean#L100)

```lean
theorem circular :
    ∃ (u : Unit → Unit → Prop) (e : Unit → Prop) (f g : Unit → Bool),
      (∀ x, ¬ e x) ∧ Local u e f g ∧ ¬ Affected u e () ∧
      f () ≠ g () ∧ ¬ ∃ r, Ranked u r
```


## Proposition 3.1 · No spurious marks.

At any round, every marked node is affected, even without a ranking.

Checked inline · 3. A finite rebuild schedule · PDF code p. 9 · EPUB c3.xhtml · [F24.sound](F24.lean#L132)

```lean
theorem sound (n : Nat) (x : D) :
    marked uses edit n x → Affected uses edit x
```


## Theorem 3.2 · The rank deadline.

If r ranks the edges, then at every node whose rank is at most the round number, being marked is equivalent to being affected.

Checked inline · 3. A finite rebuild schedule · PDF code p. 9 · EPUB c3.xhtml · [F24.deadline](F24.lean#L147)

```lean
theorem deadline (r : D → Nat) (order : Ranked uses r)
    (n : Nat) (x : D) (limit : r x ≤ n) :
    marked uses edit n x ↔ Affected uses edit x
```

- Checked inside [F24.deadline / lt](F24.lean#L159) · `:= order _ _ edge`

## Exercise 3.3 · A shortcut that misses a client.

On the natural numbers let a user depend exactly on its immediate predecessor, with zero having no dependency. Edit only zero. Exhibit a declaration that is clean according to a one-round test but affected according to the history definition.

Checked inline · 3. A finite rebuild schedule · PDF code p. 10 · EPUB c3.xhtml · [F24.missed](F24.lean#L170)

```lean
theorem missed :
    let u := fun x y : Nat => x = y+1
    let e := fun x : Nat => x = 0
    ¬ marked u e 1 2 ∧ Affected u e 2
```


## Theorem 4.1 · Simulation of histories.

Suppose every edge of small occurs in big. For the same edits, every declaration affected according to small is affected according to big.

Checked inline · 4. Auditing a conservative dependency graph · PDF code p. 11 · EPUB c4.xhtml · [F24.simulate](F24.lean#L196)

```lean
theorem simulate (small big : D → D → Prop)
    (covers : ∀ x y, small x y → big x y) (x : D) :
    Affected small edit x → Affected big edit x
```


## Corollary 4.2 · Safe overestimation.

Assume that the actual graph is ranked and satisfies the local contract for the old and fresh assignments. If the scanner is conservative and a node is clean according to the scanner, then its two values agree. No ranking of the reported graph is required.

Checked inline · 4. Auditing a conservative dependency graph · PDF code p. 12 · EPUB c4.xhtml · [F24.conservative](F24.lean#L211)

```lean
theorem conservative (small big : D → D → Prop)
    (covers : ∀ x y, small x y → big x y) (r : D → Nat)
    (hr : Ranked small r) (old fresh : D → V)
    (ok : Local small edit old fresh) (x : D)
    (clean : ¬ Affected big edit x) : old x = fresh x
```


## Exercise 4.3 · The cost of one extra edge.

Use two declarations labeled false and true. Edit only false. Construct a conservative graph with exactly one extra edge that marks true even though the actual graph leaves it clean.

Checked inline · 4. Auditing a conservative dependency graph · PDF code p. 12 · EPUB c4.xhtml · [F24.extra](F24.lean#L225)

```lean
theorem extra :
    let e := fun x : Bool => x = false
    let u := fun _ _ : Bool => False
    let v := fun x y : Bool => x = true ∧ y = false
    (∀ x y, u x y → v x y) ∧ ¬ Affected u e true ∧ Affected v e true
```

- Checked inside [F24.extra / conflict](F24.lean#L232) · `:= least (fun x => x = false) (fun _ z => z) (fun _ _ edge _ => False.elim edge) true h`

## Theorem 5.1 · Union of reports.

For a fixed dependency relation and any two edit predicates, a declaration is affected by their union exactly when it is affected by at least one of the two edits separately.

Checked inline · 5. Combining independent edits · PDF code p. 14 · EPUB c5.xhtml · [F24.reports](F24.lean#L249)

```lean
theorem reports (u : D → D → Prop) (e f : D → Prop) (x : D) :
    Affected u (fun y => e y ∨ f y) x ↔ Affected u e x ∨ Affected u f x
```


## Proposition 5.2 · Restarting at the report.

On the same graph, starting a new propagation with all affected nodes as seeds gives exactly the original affected region.

Checked inline · 5. Combining independent edits · PDF code p. 14 · EPUB c5.xhtml · [F24.restart](F24.lean#L272)

```lean
theorem restart (u : D → D → Prop) (e : D → Prop) (x : D) :
    Affected u (Affected u e) x ↔ Affected u e x
```


## Exercise 5.3 · The graph changes too.

Give two graphs on the natural numbers with the same single edit at zero. Find a node missed by both separate reports and reached when the edge relations are united.

Checked inline · 5. Combining independent edits · PDF code p. 15 · EPUB c5.xhtml · [F24.mixed](F24.lean#L284)

```lean
theorem mixed :
    let u := fun x y : Nat => x = 1 ∧ y = 0
    let v := fun x y : Nat => x = 2 ∧ y = 1
    let e := fun x : Nat => x = 0
    ¬ Affected u e 2 ∧ ¬ Affected v e 2 ∧
      Affected (fun x y => u x y ∨ v x y) e 2
```

- Checked inside [F24.mixed / bound](F24.lean#L293) · `:= least (fun x => x ≤ 1) (fun x (hx : x = 0) => by omega) (fun x y (edge : u x y) _ => Nat.le_of_eq edge.1) 2 h`
- Checked inside [F24.mixed / eq](F24.lean#L299) · `:= least e (fun _ hx => hx) (fun _ y (edge : v _ y) (hy : y = 0) => False.elim (Nat.zero_ne_one (hy.symm.trans edge.2))) 2 h`
