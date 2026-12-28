# F24 · Large-Scale Formalization

Working draft. The English statements below include the assumptions. The Lean signatures use the variables declared in the linked source. Each numbered result is followed by its proof or solution and its complete code. Local steps are checked within the enclosing declaration.

[PDF](F24.pdf) · [EPUB](F24.epub) · [Dependencies](axioms.txt)

## Theorem 1.1 · Least propagation.

Let R contain every edit. Suppose that whenever x uses y and y belongs to R, x also belongs to R. Then every affected declaration belongs to R.

Checked inline · 1. From edit to rebuild · PDF code p. 13 · EPUB c1.xhtml · [F24.least](F24.lean#L75)

```lean
theorem least (R : D → Prop) (base : ∀ x, edit x → R x)
    (closed : ∀ x y, uses x y → R y → R x) :
    ∀ x, Affected uses edit x → R x
```


## Exercise 1.2 · The clean boundary.

Call a declaration clean if it is unaffected. Prove that a clean declaration is unedited and all its immediate prerequisites are clean. Give a direct argument that remains valid in the presence of cycles.

Checked inline · 1. From edit to rebuild · PDF code p. 13 · EPUB c1.xhtml · [F24.boundary](F24.lean#L89)

```lean
theorem boundary (x : D) (clean : ¬ Affected uses edit x) :
    ¬ edit x ∧ ∀ y, uses x y → ¬ Affected uses edit y
```


## Theorem 2.1 · Reuse under a local contract.

Given a ranking and local agreement, the old and fresh assignments agree at every clean declaration.

Checked inline · 2. What a clean certificate needs · PDF code p. 15 · EPUB c2.xhtml · [F24.reuse](F24.lean#L118)

```lean
theorem reuse (old fresh : D → V) (r : D → Nat) (order : Ranked uses r)
    (contract : Local uses edit old fresh) (x : D)
    (clean : ¬ Affected uses edit x) : old x = fresh x
```

- Checked inside [F24.reuse / lt](F24.lean#L127) · `:= order x y edge`

## Exercise 2.2 · Circular reassurance.

Construct a one-node graph with no edits and a local contract in which a clean node has different old and fresh Boolean values. Identify the precise failure of the rank assumption.

Checked inline · 2. What a clean certificate needs · PDF code p. 16 · EPUB c2.xhtml · [F24.circular](F24.lean#L137)

```lean
theorem circular :
    ∃ (u : Unit → Unit → Prop) (e : Unit → Prop) (f g : Unit → Bool),
      (∀ x, ¬ e x) ∧ Local u e f g ∧ ¬ Affected u e () ∧
      f () ≠ g () ∧ ¬ ∃ r, Ranked u r
```


## Proposition 3.1 · No spurious marks.

At any round, every marked node is affected, even without a ranking.

Checked inline · 3. A finite rebuild schedule · PDF code p. 18 · EPUB c3.xhtml · [F24.sound](F24.lean#L169)

```lean
theorem sound (n : Nat) (x : D) :
    marked uses edit n x → Affected uses edit x
```


## Theorem 3.2 · The rank deadline.

If r ranks the edges, then at every node whose rank is at most the round number, being marked is equivalent to being affected.

Checked inline · 3. A finite rebuild schedule · PDF code p. 18 · EPUB c3.xhtml · [F24.deadline](F24.lean#L184)

```lean
theorem deadline (r : D → Nat) (order : Ranked uses r)
    (n : Nat) (x : D) (limit : r x ≤ n) :
    marked uses edit n x ↔ Affected uses edit x
```

- Checked inside [F24.deadline / lt](F24.lean#L196) · `:= order _ _ edge`

## Exercise 3.3 · A shortcut that misses a client.

On the natural numbers let a user depend exactly on its immediate predecessor, with zero having no dependency. Edit only zero. Exhibit a declaration that is clean according to a one-round test but affected according to the history definition.

Checked inline · 3. A finite rebuild schedule · PDF code p. 19 · EPUB c3.xhtml · [F24.missed](F24.lean#L207)

```lean
theorem missed :
    let u := fun x y : Nat => x = y+1
    let e := fun x : Nat => x = 0
    ¬ marked u e 1 2 ∧ Affected u e 2
```


## Theorem 4.1 · Simulation of histories.

Suppose every edge of small occurs in big. For the same edits, every declaration affected according to small is affected according to big.

Checked inline · 4. Auditing a conservative dependency graph · PDF code p. 21 · EPUB c4.xhtml · [F24.simulate](F24.lean#L232)

```lean
theorem simulate (small big : D → D → Prop)
    (covers : ∀ x y, small x y → big x y) (x : D) :
    Affected small edit x → Affected big edit x
```


## Corollary 4.2 · Safe overestimation.

Assume that the actual graph is ranked and satisfies the local contract for the old and fresh assignments. If the scanner is conservative and a node is clean according to the scanner, then its two values agree. No ranking of the reported graph is required.

Checked inline · 4. Auditing a conservative dependency graph · PDF code p. 21 · EPUB c4.xhtml · [F24.conservative](F24.lean#L247)

```lean
theorem conservative (small big : D → D → Prop)
    (covers : ∀ x y, small x y → big x y) (r : D → Nat)
    (hr : Ranked small r) (old fresh : D → V)
    (ok : Local small edit old fresh) (x : D)
    (clean : ¬ Affected big edit x) : old x = fresh x
```


## Exercise 4.3 · The cost of one extra edge.

Use two declarations labeled false and true. Edit only false. Construct a conservative graph with exactly one extra edge that marks true even though the actual graph leaves it clean.

Checked inline · 4. Auditing a conservative dependency graph · PDF code p. 22 · EPUB c4.xhtml · [F24.extra](F24.lean#L261)

```lean
theorem extra :
    let e := fun x : Bool => x = false
    let u := fun _ _ : Bool => False
    let v := fun x y : Bool => x = true ∧ y = false
    (∀ x y, u x y → v x y) ∧ ¬ Affected u e true ∧ Affected v e true
```

- Checked inside [F24.extra / conflict](F24.lean#L268) · `:= least (fun x => x = false) (fun _ z => z) (fun _ _ edge _ => False.elim edge) true h`

## Theorem 5.1 · Union of reports.

For a fixed dependency relation and any two edit predicates, a declaration is affected by their union exactly when it is affected by at least one of the two edits separately.

Checked inline · 5. Combining independent edits · PDF code p. 24 · EPUB c5.xhtml · [F24.reports](F24.lean#L286)

```lean
theorem reports (u : D → D → Prop) (e f : D → Prop) (x : D) :
    Affected u (fun y => e y ∨ f y) x ↔ Affected u e x ∨ Affected u f x
```


## Proposition 5.2 · Restarting at the report.

On the same graph, starting a new propagation with all affected nodes as seeds gives exactly the original affected region.

Checked inline · 5. Combining independent edits · PDF code p. 25 · EPUB c5.xhtml · [F24.restart](F24.lean#L309)

```lean
theorem restart (u : D → D → Prop) (e : D → Prop) (x : D) :
    Affected u (Affected u e) x ↔ Affected u e x
```


## Exercise 5.3 · The graph changes too.

Give two graphs on the natural numbers with the same single edit at zero. Find a node missed by both separate reports and reached when the edge relations are united.

Checked inline · 5. Combining independent edits · PDF code p. 26 · EPUB c5.xhtml · [F24.mixed](F24.lean#L321)

```lean
theorem mixed :
    let u := fun x y : Nat => x = 1 ∧ y = 0
    let v := fun x y : Nat => x = 2 ∧ y = 1
    let e := fun x : Nat => x = 0
    ¬ Affected u e 2 ∧ ¬ Affected v e 2 ∧
      Affected (fun x y => u x y ∨ v x y) e 2
```

- Checked inside [F24.mixed / bound](F24.lean#L330) · `:= least (fun x => x ≤ 1) (fun x (hx : x = 0) => by omega) (fun x y (edge : u x y) _ => Nat.le_of_eq edge.1) 2 h`
- Checked inside [F24.mixed / eq](F24.lean#L336) · `:= least e (fun _ hx => hx) (fun _ y (edge : v _ y) (hy : y = 0) => False.elim (Nat.zero_ne_one (hy.symm.trans edge.2))) 2 h`

## Lemma 6.1 · Splicing histories.

If s has been affected and there is a route from s to x, then x has been affected.

Checked inline · 6. Which edit reached this proof? · PDF code p. 28 · EPUB c6.xhtml · [F24.splice](F24.lean#L361)

```lean
theorem splice {s x : D} (start : Affected uses edit s)
    (path : Route uses s x) : Affected uses edit x
```


## Theorem 6.2 · Provenance.

A declaration is affected exactly when there exists an edited declaration with a route to it.

Checked inline · 6. Which edit reached this proof? · PDF code p. 28 · EPUB c6.xhtml · [F24.origin](F24.lean#L374)

```lean
theorem origin (x : D) :
    Affected uses edit x ↔ ∃ s, edit s ∧ Route uses s x
```


## Corollary 6.3 · Arbitrary unions.

For any family of edit predicates, a node is affected by the combined edits if and only if some member of the family affects that node.

Checked inline · 6. Which edit reached this proof? · PDF code p. 29 · EPUB c6.xhtml · [F24.manyReports](F24.lean#L396)

```lean
theorem manyReports {I : Type} (u : D → D → Prop)
    (edits : I → D → Prop) (x : D) :
    Affected u (fun s => ∃ i, edits i s) x ↔
      ∃ i, Affected u (edits i) x
```


## Exercise 6.4 · Two owners.

Can the same argument be used for an intersection? Construct disjoint seeds whose individual reports intersect. Exhibit a particular declaration in the intersection and exclude it from the report for the common seeds.

Checked inline · 6. Which edit reached this proof? · PDF code p. 30 · EPUB c6.xhtml · [F24.twoOwners](F24.lean#L414)

```lean
theorem twoOwners :
    let u := fun x y : Bool => x = true ∧ y = false
    let a := fun x : Bool => x = false
    let b := fun x : Bool => x = true
    Affected u a true ∧ Affected u b true ∧
      ¬ Affected u (fun x => a x ∧ b x) true
```


## Lemma 7.1 · Chaining demands.

If z is demanded by y and y is demanded by t, then z is demanded by t.

Checked inline · 7. A build for one client · PDF code p. 31 · EPUB c7.xhtml · [F24.chainRoute](F24.lean#L444)

```lean
theorem chainRoute {z y t : D} (a : Route uses z y)
    (b : Route uses y t) : Route uses z t :=
  splice a b
```


## Proposition 7.2 · The edge of the slice.

If x is in the slice for t and x reads y, then y is demanded by t. Moreover y belongs to the slice if and only if it is affected.

Checked inline · 7. A build for one client · PDF code p. 32 · EPUB c7.xhtml · [F24.sliceEdge](F24.lean#L454)

```lean
theorem sliceEdge {x y t : D} (h : Slice uses edit t x)
    (edge : uses x y) :
    Route uses y t ∧ (Slice uses edit t y ↔ Affected uses edit y)
```

- Checked inside [F24.sliceEdge / p](F24.lean#L457) · `: Route uses y t`

## Theorem 7.3 · Exact pruning.

Restrict the edits to demand and replace the graph by the restricted edges just defined. The resulting report is exactly the slice for t at every node.

Checked inline · 7. A build for one client · PDF code p. 34 · EPUB c7.xhtml · [F24.prune](F24.lean#L478)

```lean
theorem prune (t x : D) :
    Affected (withinDemand uses t)
      (fun a => edit a ∧ Route uses a t) x ↔ Slice uses edit t x
```

- Checked inside [F24.prune / r](F24.lean#L492) · `:= chainRoute (.step edge (.seed rfl)) q`

## Exercise 7.4 · A cheaper boundary.

Assume the ranking and agreement contract of Chapter 2. Show that any immediate prerequisite outside the slice of a member has equal old and fresh values. Do this without testing all the edits again.

Checked inline · 7. A build for one client · PDF code p. 34 · EPUB c7.xhtml · [F24.sliceReuse](F24.lean#L501)

```lean
theorem sliceReuse (old fresh : D → V) (r : D → Nat)
    (ord : Ranked uses r) (ok : Local uses edit old fresh)
    {t x y : D} (h : Slice uses edit t x) (a : uses x y)
    (outside : ¬ Slice uses edit t y) : old y = fresh y
```


## Theorem 8.1 · The file bound.

Every affected declaration lies in a file affected by the projected edits and edges.

Checked inline · 8. Files as an abstraction · PDF code p. 36 · EPUB c8.xhtml · [F24.liftFile](F24.lean#L531)

```lean
theorem liftFile (file : D → F) (x : D) (h : Affected uses edit x) :
    Affected (Imports file uses) (Project file edit) (file x)
```


## Corollary 8.2 · A negative answer.

Under the declaration ranking and local contract, if a file is clean in the projected analysis then old and fresh values agree on every member.

Checked inline · 8. Files as an abstraction · PDF code p. 37 · EPUB c8.xhtml · [F24.fileClean](F24.lean#L543)

```lean
theorem fileClean (file : D → F) (a : F) (r : D → Nat)
    (ord : Ranked uses r) (old fresh : D → V)
    (ok : Local uses edit old fresh)
    (clean : ¬ Affected (Imports file uses) (Project file edit) a)
    (x : D) (atFile : file x = a) : old x = fresh x
```


## Proposition 8.3 · Loop erasure.

If equality on the domain can be decided, then discarding all self-edges leaves the affected predicate unchanged.

Checked inline · 8. Files as an abstraction · PDF code p. 37 · EPUB c8.xhtml · [F24.eraseLoops](F24.lean#L561)

```lean
theorem eraseLoops [DecidableEq D] (u : D → D → Prop)
    (e : D → Prop) (x : D) :
    Affected (fun a b => u a b ∧ a ≠ b) e x ↔ Affected u e x
```


## Exercise 8.4 · Two files in a cycle.

Take declarations numbered by natural numbers, each successor reading its predecessor. Group by parity. Exhibit two opposite projected edges and show that even after removing self-edges no strict file ranking is possible. Check that the original graph does admit a rank.

Checked inline · 8. Files as an abstraction · PDF code p. 38 · EPUB c8.xhtml · [F24.crossFiles](F24.lean#L580)

```lean
theorem crossFiles :
    let u := fun x y : Nat => x = y + 1
    let f := fun x : Nat => x % 2
    Ranked u id ∧ ¬ ∃ r,
      Ranked (fun a b => Imports f u a b ∧ a ≠ b) r
```

- Checked inside [F24.crossFiles / a](F24.lean#L592) · `:= h 1 0 ⟨⟨1, 0, rfl, rfl, rfl⟩, by decide⟩`
- Checked inside [F24.crossFiles / b](F24.lean#L593) · `:= h 0 1 ⟨⟨2, 1, rfl, rfl, rfl⟩, by decide⟩`

## Lemma 9.1 · Recovering a member.

For a saturated predicate p, projecting it onto files and testing the file of x gives exactly p x.

Checked inline · 9. Recovering precision after grouping · PDF code p. 39 · EPUB c9.xhtml · [F24.recoverMember](F24.lean#L613)

```lean
theorem recoverMember (f : D → F) (p : D → Prop)
    (h : Saturated f p) (x : D) : Project f p (f x) ↔ p x
```


## Theorem 9.2 · Exactness criterion.

Every file prediction at the file of a declaration implies actual affectedness of that declaration if and only if the actual report is saturated.

Checked inline · 9. Recovering precision after grouping · PDF code p. 40 · EPUB c9.xhtml · [F24.exactFiles](F24.lean#L626)

```lean
theorem exactFiles (f : D → F) (u : D → D → Prop) (e : D → Prop) :
    (∀ x, Affected (Imports f u) (Project f e) (f x) →
      Affected u e x) ↔ Saturated f (Affected u e)
```


## Proposition 9.3 · Uniformity for all edits.

A file assignment makes the affected predicate saturated for every edit set if and only if there is a route from x to y whenever x and y lie in the same file.

Checked inline · 9. Recovering precision after grouping · PDF code p. 41 · EPUB c9.xhtml · [F24.allSaturated](F24.lean#L650)

```lean
theorem allSaturated (f : D → F) (u : D → D → Prop) :
    (∀ e, Saturated f (Affected u e)) ↔
      ∀ x y, f x = f y → Route u x y
```


## Exercise 9.4 · A severe restriction.

Prove that on a ranked graph a partition satisfying Proposition 9.3 can put only equal declarations together. Begin by proving that along any route either the endpoints are equal or the rank strictly increases.

Checked inline · 9. Recovering precision after grouping · PDF code p. 42 · EPUB c9.xhtml · [F24.singletonFiles](F24.lean#L665)

```lean
theorem singletonFiles (f : D → F) (r : D → Nat)
    (ord : Ranked uses r) (ok : ∀ e, Saturated f (Affected uses e))
    (x y : D) (same : f x = f y) : x = y
```

- Checked inside [F24.singletonFiles / cmp](F24.lean#L668) · `: ∀ a b, Route uses a b → a = b ∨ r a < r b`
- Checked inside [F24.singletonFiles / lt](F24.lean#L674) · `:= ord _ _ edge`
- Checked inside [F24.singletonFiles / routes](F24.lean#L678) · `:= (allSaturated f uses).mp ok`

## Theorem 10.1 · Review of an external report.

Let p contain the edits, be stable, and consist entirely of justified entries. Then membership in p is equivalent to being affected, point by point.

Checked inline · 10. A stopping certificate · PDF code p. 44 · EPUB c10.xhtml · [F24.reviewReport](F24.lean#L704)

```lean
theorem reviewReport (p : D → Prop) (contains : ∀ x, edit x → p x)
    (stable : Stable uses p) (valid : ∀ x, p x → Affected uses edit x)
    (x : D) : p x ↔ Affected uses edit x
```


## Lemma 10.2 · Retention from the start.

Every edit is marked at every round.

Checked inline · 10. A stopping certificate · PDF code p. 44 · EPUB c10.xhtml · [F24.kept](F24.lean#L716)

```lean
theorem kept (n : Nat) (x : D) (e : edit x) :
    marked uses edit n x
```


## Corollary 10.3 · The quiet round.

If the report at round n + 1 is contained in the report at round n, the latter already answers every query exactly.

Checked inline · 10. A stopping certificate · PDF code p. 44 · EPUB c10.xhtml · [F24.quietRound](F24.lean#L728)

```lean
theorem quietRound (u : D → D → Prop) (e : D → Prop) (n : Nat)
    (stop : ∀ x, marked u e (n+1) x → marked u e n x) (x : D) :
    marked u e n x ↔ Affected u e x
```


## Exercise 10.4 · A perfectly stable mistake.

With no edits, construct a nonempty report p satisfying the stronger equation that x belongs to p exactly when x is edited or reads some member of p. Prove that the actual report is empty.

Checked inline · 10. A stopping certificate · PDF code p. 45 · EPUB c10.xhtml · [F24.localExcuses](F24.lean#L743)

```lean
theorem localExcuses :
    let u := fun _ _ : Unit => True
    let e := fun _ : Unit => False
    ∃ p : Unit → Prop, p () ∧
      (∀ x, p x ↔ e x ∨ ∃ y, u x y ∧ p y) ∧
      ∀ x, ¬ Affected u e x
```


## Lemma 11.1 · A successful probe.

The Boolean scan at x returns true exactly when a pass over the list relation includes x, starting with the predicate that paint returns true.

Checked inline · 11. Compiling a pass to a Boolean test · PDF code p. 47 · EPUB c11.xhtml · [F24.scanLaw](F24.lean#L778)

```lean
theorem scanLaw (deps : D → List D) (paint : D → Bool) (x : D) :
    scan deps paint x = true ↔
      Pass (readsList deps) (fun y => paint y = true) x
```


## Proposition 11.2 · Replacing the input table.

If for every y the test paint y = true is equivalent to p y, the scan implements one pass starting at p.

Checked inline · 11. Compiling a pass to a Boolean test · PDF code p. 47 · EPUB c11.xhtml · [F24.scanSpec](F24.lean#L790)

```lean
theorem scanSpec (deps : D → List D) (paint : D → Bool)
    (p : D → Prop) (ok : ∀ y, paint y = true ↔ p y) (x : D) :
    scan deps paint x = true ↔ Pass (readsList deps) p x
```


## Theorem 11.3 · Executable rounds.

At every depth and declaration the program returns true exactly for the corresponding mathematical mark, interpreting the initial Boolean table as the edit predicate.

Checked inline · 11. Compiling a pass to a Boolean test · PDF code p. 49 · EPUB c11.xhtml · [F24.runSpec](F24.lean#L819)

```lean
theorem runSpec (deps : D → List D) (start : D → Bool)
    (n : Nat) (x : D) :
    runScan deps start n x = true ↔
      marked (readsList deps) (fun y => start y = true) n x
```


## Exercise 11.4 · A repeated import.

Edit zero. Give one two copies of the dependency zero and give two the list containing just one. Calculate the results at two for depths one and two, and use the specification to certify affectedness.

Checked inline · 11. Compiling a pass to a Boolean test · PDF code p. 49 · EPUB c11.xhtml · [F24.duplicateRead](F24.lean#L842)

```lean
theorem duplicateRead :
    let b := fun x : Nat => x == 0
    runScan littleDeps b 1 2 = false ∧
    runScan littleDeps b 2 2 = true ∧
    Affected (readsList littleDeps) (fun y => b y = true) 2
```


## Lemma 12.1 · Counting retained entries.

If every success of p is a success of q, then the number of successes of p in any list is at most the number for q.

Checked inline · 12. A deadline on a cyclic graph · PDF code p. 50 · EPUB c12.xhtml · [F24.countRetained](F24.lean#L863)

```lean
theorem countRetained {p q : D → Bool}
    (keep : ∀ x, p x = true → q x = true) (xs : List D) :
    xs.countP p ≤ xs.countP q
```


## Lemma 12.2 · Charging a new entry.

In the same situation, suppose that a member z of the list fails p and passes q. Then the count increases strictly.

Checked inline · 12. A deadline on a cyclic graph · PDF code p. 51 · EPUB c12.xhtml · [F24.countNew](F24.lean#L882)

```lean
theorem countNew {p q : D → Bool} (keep : ∀ x, p x = true → q x = true)
    (xs : List D) (z : D) (mem : z ∈ xs)
    (miss : p z ≠ true) (hit : q z = true) :
    xs.countP p < xs.countP q
```

- Checked inside [F24.countNew / weak](F24.lean#L892) · `:= countRetained keep xs`
- Checked inside [F24.countNew / lt](F24.lean#L895) · `:= ih inside`

## Exercise 12.3 · Running out of room.

Prove that a sequence of naturals bounded above by m has some index n at most m where the next value is at most the current one. You may reason classically.

Checked inline · 12. A deadline on a cyclic graph · PDF code p. 52 · EPUB c12.xhtml · [F24.room](F24.lean#L912)

```lean
theorem room (v : Nat → Nat) (m : Nat) (cap : ∀ i, v i ≤ m) :
    ∃ n, n ≤ m ∧ v (n+1) ≤ v n
```

- Checked inside [F24.room / growth](F24.lean#L916) · `: ∀ k, k ≤ m+1 → k ≤ v k`
- Checked inside [F24.room / prev](F24.lean#L922) · `:= ih (by omega)`
- Checked inside [F24.room / up](F24.lean#L923) · `: ¬ v (k+1) ≤ v k`
- Checked inside [F24.room / lower](F24.lean#L926) · `:= growth (m+1) (by omega)`
- Checked inside [F24.room / upper](F24.lean#L927) · `:= cap (m+1)`

## Theorem 12.4 · A finite deadline without a rank.

Suppose xs lists every declaration. Given any lists of dependencies and any initial Boolean table, some round at most the length of xs computes the exact affected predicate everywhere.

Checked inline · 12. A deadline on a cyclic graph · PDF code p. 53 · EPUB c12.xhtml · [F24.finiteRound](F24.lean#L938)

```lean
theorem finiteRound (deps : D → List D) (b : D → Bool)
    (xs : List D) (cover : ∀ x, x ∈ xs) :
    ∃ n, n ≤ xs.length ∧ ∀ x, runScan deps b n x = true ↔
      Affected (readsList deps) (fun y => b y = true) x
```

- Checked inside [F24.finiteRound / keep](F24.lean#L945) · `: ∀ x, runScan deps b n x = true → runScan deps b (n+1) x = true`
- Checked inside [F24.finiteRound / hit](F24.lean#L956) · `:= (runSpec deps b (n+1) z).mpr hz`

## Theorem 13.1 · Duplicate work.

At depth n and height at least n the expanded search makes exactly two to the power n initial probes.

Checked inline · 13. Why the first implementation is expensive · PDF code p. 55 · EPUB c13.xhtml · [F24.probeLaw](F24.lean#L978)

```lean
theorem probeLaw (n h : Nat) (enough : n ≤ h) :
    probes n h = 2 ^ n
```


## Example 13.2 · A short chain.

At depth ten with starting height ten, compare the leaf count with the number of entries in a full rectangular table for heights and depths zero through ten.

Checked inline · 13. Why the first implementation is expensive · PDF code p. 56 · EPUB c13.xhtml · [F24.tenHigh](F24.lean#L995)

```lean
theorem tenHigh : probes 10 10 = 1024 ∧ (10+1)*(10+1) = 121
```


## Proposition 13.3 · Replacing the evaluator.

Under these two row laws, reading row n at any x agrees with runScan at depth n.

Checked inline · 13. Why the first implementation is expensive · PDF code p. 57 · EPUB c13.xhtml · [F24.rowLaw](F24.lean#L1008)

```lean
theorem rowLaw (deps : D → List D) (b : D → Bool)
    (table : Nat → D → Bool) (init : ∀ x, table 0 x = b x)
    (next : ∀ n x, table (n+1) x = scan deps (table n) x)
    (n : Nat) : ∀ x, table n x = runScan deps b n x
```


## Exercise 13.4 · A tempting in-place update.

In littleDeps, initially mark only zero. Write the new value for one into the old table and then use this modified table to compute two. Compare with the synchronous first row at two. What part of the row argument breaks?

Checked inline · 13. Why the first implementation is expensive · PDF code p. 57 · EPUB c13.xhtml · [F24.earlyWrite](F24.lean#L1025)

```lean
theorem earlyWrite :
    let b := fun x : Nat => x == 0
    let patched := fun x => if x = 1 then scan littleDeps b 1 else b x
    scan littleDeps patched 2 = true ∧
      scan littleDeps b 2 = false
```


## Theorem 14.1 · Checking a shield.

Every member of a shield is clean.

Checked inline · 14. Certificates of absence · PDF code p. 58 · EPUB c14.xhtml · [F24.shieldSound](F24.lean#L1049)

```lean
theorem shieldSound {p : D → Prop} (s : Shield uses edit p)
    (x : D) (hx : p x) : ¬ Affected uses edit x
```


## Proposition 14.2 · Completeness.

A node is clean exactly when some shield contains it.

Checked inline · 14. Certificates of absence · PDF code p. 59 · EPUB c14.xhtml · [F24.hasShield](F24.lean#L1061)

```lean
theorem hasShield (x : D) :
    (¬ Affected uses edit x) ↔ ∃ p, Shield uses edit p ∧ p x
```


## Lemma 14.3 · The unavoidable part.

Every shield containing t contains each x with a route from x to t.

Checked inline · 14. Certificates of absence · PDF code p. 60 · EPUB c14.xhtml · [F24.unavoidable](F24.lean#L1081)

```lean
theorem unavoidable {p : D → Prop} (s : Shield uses edit p)
    (x t : D) (route : Route uses x t) : p t → p x
```


## Exercise 14.4 · The smallest shield.

For a clean t prove that the predicate of having a route to t is a shield containing t. Explain the minimality statement that follows.

Checked inline · 14. Certificates of absence · PDF code p. 60 · EPUB c14.xhtml · [F24.minimumShield](F24.lean#L1093)

```lean
theorem minimumShield (t : D) (ok : ¬ Affected uses edit t) :
    Shield uses edit (fun x => Route uses x t) ∧ Route uses t t
```


## Lemma 15.1 · Rank supplies accessibility.

If a strict ranking exists, then every declaration is accessible.

Checked inline · 15. Ranking only the proof under review · PDF code p. 62 · EPUB c15.xhtml · [F24.rankReady](F24.lean#L1116)

```lean
theorem rankReady (r : D → Nat) (ord : Ranked uses r) (x : D) :
    Ready uses x
```

- Checked inside [F24.rankReady / lt](F24.lean#L1123) · `:= ord x y edge`

## Theorem 15.2 · Local review.

Given a local agreement contract, the old and fresh assignments agree at a clean accessible declaration.

Checked inline · 15. Ranking only the proof under review · PDF code p. 62 · EPUB c15.xhtml · [F24.localReview](F24.lean#L1133)

```lean
theorem localReview (old fresh : D → V)
    (contract : Local uses edit old fresh) (x : D)
    (ready : Ready uses x) : ¬ Affected uses edit x →
      old x = fresh x
```


## Example 15.3 · A ready collector.

Every vertex of the fan is accessible.

Checked inline · 15. Ranking only the proof under review · PDF code p. 63 · EPUB c15.xhtml · [F24.fanReady](F24.lean#L1160)

```lean
theorem fanReady (a : Option Nat) : Ready fan a
```

- Checked inside [F24.fanReady / numbered](F24.lean#L1161) · `: ∀ n, Ready fan (some n)`

## Exercise 15.4 · No natural rank.

Prove that the graph of Example 15.3 admits no strict natural ranking.

Checked inline · 15. Ranking only the proof under review · PDF code p. 64 · EPUB c15.xhtml · [F24.fanUnranked](F24.lean#L1187)

```lean
theorem fanUnranked : ¬ ∃ r, Ranked fan r
```

- Checked inside [F24.fanUnranked / lower](F24.lean#L1189) · `: ∀ n, n ≤ r (some n)`
- Checked inside [F24.fanUnranked / lt](F24.lean#L1194) · `:= h (some (n+1)) (some n) rfl`

## Theorem 16.1 · Reuse of observations.

Given the preservation rule for a comparison, the comparison holds at every clean accessible declaration.

Checked inline · 16. What a client can observe · PDF code p. 66 · EPUB c16.xhtml · [F24.compareClean](F24.lean#L1215)

```lean
theorem compareClean {same : D → Prop} (law : Preserved uses edit same)
    (x : D) (ready : Ready uses x) :
    ¬ Affected uses edit x → same x
```


## Lemma 16.2 · Pairing comparisons.

If two comparisons each obey a preservation rule on the same inputs, their conjunction does too.

Checked inline · 16. What a client can observe · PDF code p. 67 · EPUB c16.xhtml · [F24.compareBoth](F24.lean#L1230)

```lean
theorem compareBoth {a b : D → Prop} (p : Preserved uses edit a)
    (q : Preserved uses edit b) :
    Preserved uses edit (fun x => a x ∧ b x)
```


## Proposition 16.3 · A change of language.

If two comparisons are equivalent at every vertex, preservation of the first gives preservation of the second.

Checked inline · 16. What a client can observe · PDF code p. 67 · EPUB c16.xhtml · [F24.compareIff](F24.lean#L1247)

```lean
theorem compareIff {a b : D → Prop} (p : Preserved uses edit a)
    (change : ∀ x, a x ↔ b x) : Preserved uses edit b
```


## Exercise 16.4 · Weakening the prerequisite.

On two vertices with one edge find comparisons a and b such that a implies b everywhere, preservation holds for a and fails for b. Arrange for the prerequisite to be edited.

Checked inline · 16. What a client can observe · PDF code p. 68 · EPUB c16.xhtml · [F24.weakerFails](F24.lean#L1258)

```lean
theorem weakerFails :
    let u := fun x y : Bool => x = true ∧ y = false
    let e := fun x : Bool => x = false
    let a := fun _ : Bool => False
    let b := fun x : Bool => x = false
    (∀ x, a x → b x) ∧ Preserved u e a ∧ ¬ Preserved u e b
```


## Lemma 17.1 · Two bounds on a live mark.

A live mark is an ordinary affected declaration and lies outside the stopping set.

Checked inline · 17. Stopping at a verified interface · PDF code p. 70 · EPUB c17.xhtml · [F24.liveBound](F24.lean#L1296)

```lean
theorem liveBound {s : D → Prop} (x : D) (h : Live uses edit s x) :
    Affected uses edit x ∧ ¬ s x
```


## Theorem 17.2 · A justified cut.

Suppose membership in the stopping set is decidable. Assume a preservation rule and a proof of the comparison at every stop. At every accessible declaration without a live mark the comparison holds.

Checked inline · 17. Stopping at a verified interface · PDF code p. 71 · EPUB c17.xhtml · [F24.verifiedCut](F24.lean#L1310)

```lean
theorem verifiedCut {s same : D → Prop} [DecidablePred s]
    (p : Preserved uses edit same) (checked : ∀ x, s x → same x)
    (x : D) (r : Ready uses x) (ok : ¬ Live uses edit s x) :
    same x
```

- Checked inside [F24.verifiedCut / sub](F24.lean#L1314) · `: Ready (Through uses s) x`

## Proposition 17.3 · Adding stops.

If every stop in s is also in t, every live mark under t remains live under s.

Checked inline · 17. Stopping at a verified interface · PDF code p. 71 · EPUB c17.xhtml · [F24.moreStops](F24.lean#L1336)

```lean
theorem moreStops {s t : D → Prop} (inc : ∀ x, s x → t x)
    (x : D) (h : Live uses edit t x) : Live uses edit s x
```


## Exercise 17.4 · The bypass.

Use declarations numbered zero to three. Edit zero. Let one and two read zero and let three read both branches. Verify one. Exhibit a live history to three. Then verify both branches and prove that three ceases to be live.

Checked inline · 17. Stopping at a verified interface · PDF code p. 72 · EPUB c17.xhtml · [F24.bypass](F24.lean#L1349)

```lean
theorem bypass :
    let u := fun x y : Nat =>
      ((x = 1 ∨ x = 2) ∧ y = 0) ∨ (x = 3 ∧ (y = 1 ∨ y = 2))
    let e := fun x : Nat => x = 0
    Live u e (fun x => x = 1) 3 ∧
      ¬ Live u e (fun x => x = 1 ∨ x = 2) 3
```

- Checked inside [F24.bypass / eq](F24.lean#L1364) · `: x = 0`

## Lemma 18.1 · A small schedule.

The displayed heights rank the observed table.

Checked inline · 18. Reading the project's own proof terms · PDF code p. 74 · EPUB c18.xhtml · [F24.inputRank](F24.lean#L1403)

```lean
theorem inputRank : Ranked (readsList inputs) height
```


## Example 18.2 · A delayed failure.

If least alone is edited, conservative is missed at depth one but is affected in the sample.

Checked inline · 18. Reading the project's own proof terms · PDF code p. 75 · EPUB c18.xhtml · [F24.sampleHit](F24.lean#L1414)

```lean
theorem sampleHit :
    let b := fun x : Sample => decide (x = .least)
    runScan inputs b 1 .conservative = false ∧
      Affected (readsList inputs) (fun x => b x = true)
        .conservative
```


## Exercise 18.3 · A negative query.

For the same edit, certify that reuse is clean, using the rank deadline and one executable lookup.

Checked inline · 18. Reading the project's own proof terms · PDF code p. 75 · EPUB c18.xhtml · [F24.sampleMiss](F24.lean#L1428)

```lean
theorem sampleMiss :
    let b := fun x : Sample => decide (x = .least)
    ¬ Affected (readsList inputs) (fun x => b x = true) .reuse
```

- Checked inside [F24.sampleMiss / m](F24.lean#L1432) · `:= (deadline height inputRank 1 .reuse (by decide)).mpr h`
- Checked inside [F24.sampleMiss / yes](F24.lean#L1433) · `:= (runSpec inputs b 1 .reuse).mpr m`

## Proposition 18.4 · A second route to safe overestimation.

Under the assumptions of Corollary 4.2, the old and fresh values agree at the selected node.

Checked inline · 18. Reading the project's own proof terms · PDF code p. 77 · EPUB c18.xhtml · [F24.inlined](F24.lean#L1454)

```lean
theorem inlined (small big : D → D → Prop)
    (covers : ∀ x y, small x y → big x y) (r : D → Nat)
    (hr : Ranked small r) (old fresh : D → V)
    (ok : Local small edit old fresh) (x : D)
    (clean : ¬ Affected big edit x) : old x = fresh x
```


## Lemma 19.1 · Passing a certificate.

If S is included in T and T in U, then S is included in U.

Checked inline · 19. A boundary for a library · PDF code p. 79 · EPUB c19.xhtml · [F24.apiThrough](F24.lean#L1495)

```lean
theorem apiThrough {S T U : apiSet X}
    (h : apiIncl S T) (k : apiIncl T U) : apiIncl S U
```


## Proposition 19.2 · A single gate for equality.

Two predicates are equal if each is included in the other.

Checked inline · 19. A boundary for a library · PDF code p. 80 · EPUB c19.xhtml · [F24.apiExt](F24.lean#L1505)

```lean
theorem apiExt {S T : apiSet X}
    (h : apiIncl S T) (k : apiIncl T S) : S = T
```


## Theorem 19.3 · Testing an intersection.

A collection U is included in the intersection of S and T precisely when it is included in S and included in T.

Checked inline · 19. A boundary for a library · PDF code p. 81 · EPUB c19.xhtml · [F24.apiTestMeet](F24.lean#L1526)

```lean
theorem apiTestMeet (U S T : apiSet X) :
    apiIncl U (apiMeet S T) ↔ apiIncl U S ∧ apiIncl U T
```


## Exercise 19.4 · A client with no projections on members.

Derive commutativity of intersection using its test alone together with the interface for inclusion. In particular, avoid opening up membership in either intersection. Hint. What does the test say about the inclusion of a collection in itself?

Checked inline · 19. A boundary for a library · PDF code p. 81 · EPUB c19.xhtml · [F24.apiSwapMeet](F24.lean#L1539)

```lean
theorem apiSwapMeet (S T : apiSet X) :
    apiMeet S T = apiMeet T S
```

- Checked inside [F24.apiSwapMeet / swap](F24.lean#L1541) · `(A B : apiSet X) : apiIncl (apiMeet A B) (apiMeet B A)`

## Lemma 20.1 · Equality on fixed inputs.

A set S is fixed by C if and only if its closure equals S.

Checked inline · 20. Packaging a closure operator · PDF code p. 83 · EPUB c20.xhtml · [F24.apiFixedEq](F24.lean#L1575)

```lean
theorem apiFixedEq (C : apiClosure X) (S : apiSet X) :
    apiFixed C S ↔ C.run S = S
```


## Theorem 20.2 · The least fixed extension.

For a fixed target T, the closure of S lies in T exactly when S lies in T.

Checked inline · 20. Packaging a closure operator · PDF code p. 84 · EPUB c20.xhtml · [F24.apiLeast](F24.lean#L1590)

```lean
theorem apiLeast (C : apiClosure X) (S T : apiSet X)
    (closed : apiFixed C T) :
    apiIncl (C.run S) T ↔ apiIncl S T
```


## Corollary 20.3 · Substitution of derived facts.

If every fact of S follows from T, then every consequence of S follows from T.

Checked inline · 20. Packaging a closure operator · PDF code p. 84 · EPUB c20.xhtml · [F24.apiSubstitute](F24.lean#L1604)

```lean
theorem apiSubstitute (C : apiClosure X) {S T : apiSet X}
    (h : apiIncl S (C.run T)) : apiIncl (C.run S) (C.run T)
```


## Exercise 20.4 · The indiscriminate closure.

Construct an operation on collections of natural numbers satisfying all three laws and an input S contained in a target T for which the closure of S escapes T. What feature of the target makes the preceding reduction unavailable?

Checked inline · 20. Packaging a closure operator · PDF code p. 85 · EPUB c20.xhtml · [F24.apiUniversalEscape](F24.lean#L1616)

```lean
theorem apiUniversalEscape :
    ∃ (C : apiClosure Nat) (S T : apiSet Nat),
      apiIncl S T ∧ ¬ apiIncl (C.run S) T ∧ ¬ apiFixed C T
```


## Lemma 21.1 · Seeds pass.

The collection of points passing the tests for S includes every member of S.

Checked inline · 21. Generating by tests · PDF code p. 87 · EPUB c21.xhtml · [F24.apiPassUnit](F24.lean#L1650)

```lean
theorem apiPassUnit (P : apiSet X → Prop) (S : apiSet X) :
    apiIncl S (apiPass P S)
```


## Lemma 21.2 · Fewer checks.

If S lies in U, then every point passing the tests for S passes the tests for U.

Checked inline · 21. Generating by tests · PDF code p. 87 · EPUB c21.xhtml · [F24.apiPassMono](F24.lean#L1660)

```lean
theorem apiPassMono (P : apiSet X → Prop) {S U : apiSet X}
    (h : apiIncl S U) : apiIncl (apiPass P S) (apiPass P U)
```


## Proposition 21.3 · Testing twice.

A point passing the tests for the set of all passing points also passes the original tests.

Checked inline · 21. Generating by tests · PDF code p. 87 · EPUB c21.xhtml · [F24.apiPassJoin](F24.lean#L1670)

```lean
theorem apiPassJoin (P : apiSet X → Prop) (S : apiSet X) :
    apiIncl (apiPass P (apiPass P S)) (apiPass P S)
```


## Theorem 21.4 · Fixed sets determine the operation.

For any closure C, testing against all its fixed sets recovers C on every input.

Checked inline · 21. Generating by tests · PDF code p. 89 · EPUB c21.xhtml · [F24.apiRecover](F24.lean#L1693)

```lean
theorem apiRecover (C : apiClosure X) (S : apiSet X) :
    (apiByTests (apiFixed C)).run S = C.run S
```


## Exercise 21.5 · Does the output qualify?

Find P and S for which at least one eligible test exists but the output of apiPass fails P. Hint. Permit any inhabited collection as a test.

Checked inline · 21. Generating by tests · PDF code p. 89 · EPUB c21.xhtml · [F24.apiEmptyIntersection](F24.lean#L1706)

```lean
theorem apiEmptyIntersection :
    ∃ (P : apiSet Bool → Prop) (S : apiSet Bool),
      (∃ T, P T ∧ apiIncl S T) ∧ ¬ P (apiPass P S)
```

- Checked inside [F24.apiEmptyIntersection / t](F24.lean#L1712) · `:= hb (fun x => x = true) ⟨true, rfl⟩ (fun _ h => h.elim)`
- Checked inside [F24.apiEmptyIntersection / f](F24.lean#L1714) · `:= hb (fun x => x = false) ⟨false, rfl⟩ (fun _ h => h.elim)`

## Lemma 22.1 · The induction principle as a library rule.

Given a stable set containing S, every value generated from S lies in that set.

Checked inline · 22. Derivations and semantics · PDF code p. 91 · EPUB c22.xhtml · [F24.apiInduct](F24.lean#L1739)

```lean
theorem apiInduct (m : X → X → X) {S T : apiSet X}
    (base : apiIncl S T) (step : apiStable m T) :
    apiIncl (apiGen m S) T
```


## Theorem 22.2 · Agreement of the implementations.

For every binary operation m and seed collection S, the generated collection equals the collection passing all stable tests for S.

Checked inline · 22. Derivations and semantics · PDF code p. 91 · EPUB c22.xhtml · [F24.apiPresentation](F24.lean#L1753)

```lean
theorem apiPresentation (m : X → X → X) (S : apiSet X) :
    apiGen m S = (apiByTests (apiStable m)).run S
```


## Corollary 22.3 · Characterizing the models.

A collection is fixed by the stable test closure if and only if it is stable under m.

Checked inline · 22. Derivations and semantics · PDF code p. 92 · EPUB c22.xhtml · [F24.apiFixedStable](F24.lean#L1772)

```lean
theorem apiFixedStable (m : X → X → X) (T : apiSet X) :
    apiFixed (apiByTests (apiStable m)) T ↔ apiStable m T
```


## Exercise 22.4 · An operation that forgets an operand.

Compute the generated collection for left projection on any carrier and arbitrary seeds. Can the calculation change if the seed set is empty?

Checked inline · 22. Derivations and semantics · PDF code p. 93 · EPUB c22.xhtml · [F24.apiLeftGen](F24.lean#L1787)

```lean
theorem apiLeftGen (S : apiSet X) :
    apiGen (fun a _ => a) S = S
```


## Lemma 23.1 · Counting leaves from below.

For each natural number k, the collection apiMult k is stable under addition.

Checked inline · 23. A regression suite with arithmetic · PDF code p. 95 · EPUB c23.xhtml · [F24.apiMultStable](F24.lean#L1820)

```lean
theorem apiMultStable (k : Nat) : apiStable Nat.add (apiMult k)
```


## Lemma 23.2 · A tree for every coefficient.

For every k and n, the number k times the successor of n can be generated from k by binary addition.

Checked inline · 23. A regression suite with arithmetic · PDF code p. 95 · EPUB c23.xhtml · [F24.apiSpine](F24.lean#L1834)

```lean
theorem apiSpine (k n : Nat) :
    apiGen Nat.add (apiOne k) (k * (n + 1))
```


## Theorem 23.3 · The exact output.

The additive closure by stable tests of the singleton k consists of the multiples of k with a positive coefficient.

Checked inline · 23. A regression suite with arithmetic · PDF code p. 96 · EPUB c23.xhtml · [F24.apiAddOutput](F24.lean#L1850)

```lean
theorem apiAddOutput (k : Nat) :
    (apiByTests (apiStable Nat.add)).run (apiOne k) = apiMult k
```


## Example 23.4 · The missing zero.

Zero cannot be generated from three by addition alone.

Checked inline · 23. A regression suite with arithmetic · PDF code p. 97 · EPUB c23.xhtml · [F24.apiNoZero](F24.lean#L1868)

```lean
theorem apiNoZero : ¬ apiGen Nat.add (apiOne 3) 0
```


## Exercise 23.5 · The misleading test case.

Compute the full output of the generator when k is zero and explain why a test confined to that seed could miss a change adding an empty sum constructor.

Checked inline · 23. A regression suite with arithmetic · PDF code p. 97 · EPUB c23.xhtml · [F24.apiOnlyZero](F24.lean#L1879)

```lean
theorem apiOnlyZero : apiGen Nat.add (apiOne 0) = apiOne 0
```


## Lemma 24.1 · Changing contexts.

Inclusion of seed collections induces inclusion between their generated collections for a fixed operation.

Checked inline · 24. Locality of finite evidence · PDF code p. 98 · EPUB c24.xhtml · [F24.apiWeaken](F24.lean#L1907)

```lean
theorem apiWeaken (m : X → X → X) {S T : apiSet X}
    (h : apiIncl S T) : apiIncl (apiGen m S) (apiGen m T)
```


## Theorem 24.2 · Finite support.

For any derivation of x from S there exists a finite list of seeds in S from which x can already be derived.

Checked inline · 24. Locality of finite evidence · PDF code p. 99 · EPUB c24.xhtml · [F24.apiSupport](F24.lean#L1918)

```lean
theorem apiSupport {m : X → X → X} {S : apiSet X} {x : X}
    (h : apiGen m S x) :
    ∃ l : List X, apiIncl (apiOn l) S ∧ apiGen m (apiOn l) x
```


## Theorem 24.3 · A single stage suffices.

The collection generated from a directed union is the union of the generated collections.

Checked inline · 24. Locality of finite evidence · PDF code p. 100 · EPUB c24.xhtml · [F24.apiAtStage](F24.lean#L1955)

```lean
theorem apiAtStage {I : Type} (S : I → apiSet X)
    (dir : apiDirected S) (m : X → X → X) :
    apiGen m (apiUnion S) = apiUnion (fun i => apiGen m (S i))
```


## Exercise 24.4 · Recovering a deadline.

Let the imports be indexed by natural numbers and assume that smaller indices supply subsets of larger indices. Given a derivation from their union, exhibit a stage after which the conclusion is available at every stage.

Checked inline · 24. Locality of finite evidence · PDF code p. 101 · EPUB c24.xhtml · [F24.apiEventually](F24.lean#L1978)

```lean
theorem apiEventually (S : Nat → apiSet X)
    (inc : ∀ i j, i ≤ j → apiIncl (S i) (S j))
    (m : X → X → X) (x : X) (h : apiGen m (apiUnion S) x) :
    ∃ i, ∀ j, i ≤ j → apiGen m (S j) x
```

- Checked inside [F24.apiEventually / dir](F24.lean#L1982) · `: apiDirected S`

## Theorem 25.1 · Direct and inverse image.

The image of S under f is included in T precisely when S is included in the inverse image of T.

Checked inline · 25. Changing the carrier · PDF code p. 103 · EPUB c25.xhtml · [F24.apiAdj](F24.lean#L2016)

```lean
theorem apiAdj (f : X → Y) (S : apiSet X) (T : apiSet Y) :
    apiIncl (apiImage f S) T ↔ apiIncl S (apiPre f T)
```


## Lemma 25.2 · Comparing images.

If S lies in U, then its image lies in the image of U.

Checked inline · 25. Changing the carrier · PDF code p. 104 · EPUB c25.xhtml · [F24.apiImageMono](F24.lean#L2031)

```lean
theorem apiImageMono (f : X → Y) {S U : apiSet X}
    (h : apiIncl S U) : apiIncl (apiImage f S) (apiImage f U)
```


## Proposition 25.3 · Factoring a translation.

For f from X to Y and g from Y to Z, translating the set S successively gives its image under the composite.

Checked inline · 25. Changing the carrier · PDF code p. 104 · EPUB c25.xhtml · [F24.apiImageComp](F24.lean#L2042)

```lean
theorem apiImageComp (f : X → Y) (g : Y → Z) (S : apiSet X) :
    apiImage g (apiImage f S) = apiImage (fun x => g (f x)) S
```


## Exercise 25.4 · Detecting collisions.

Prove that pulling back the direct image returns each source collection unchanged if and only if f is injective. For the hard direction decide which collection would separate a pair of points identified by f.

Checked inline · 25. Changing the carrier · PDF code p. 105 · EPUB c25.xhtml · [F24.apiDetectCollision](F24.lean#L2058)

```lean
theorem apiDetectCollision (f : X → Y) :
    (∀ S, apiPre f (apiImage f S) = S) ↔
      (∀ a b, f a = f b → a = b)
```

- Checked inside [F24.apiDetectCollision / mem](F24.lean#L2063) · `: apiPre f (apiImage f (apiOne b)) a`

## Theorem 26.1 · From consequences to tests.

A translation preserving consequences is continuous.

Checked inline · 26. Two contracts for a translation · PDF code p. 107 · EPUB c26.xhtml · [F24.apiToTests](F24.lean#L2097)

```lean
theorem apiToTests {C : apiClosure X} {D : apiClosure Y}
    {f : X → Y} (h : apiPreserves C D f) : apiContinuous C D f
```


## Theorem 26.2 · From tests to consequences.

Every continuous translation preserves consequences.

Checked inline · 26. Two contracts for a translation · PDF code p. 107 · EPUB c26.xhtml · [F24.apiToProofs](F24.lean#L2111)

```lean
theorem apiToProofs {C : apiClosure X} {D : apiClosure Y}
    {f : X → Y} (h : apiContinuous C D f) : apiPreserves C D f
```


## Proposition 26.3 · Multiple translations.

If f preserves consequences from C to D and g from D to E, then their composite preserves consequences from C to E.

Checked inline · 26. Two contracts for a translation · PDF code p. 108 · EPUB c26.xhtml · [F24.apiPipeline](F24.lean#L2128)

```lean
theorem apiPipeline {C : apiClosure X} {D : apiClosure Y}
    {E : apiClosure Z} {f : X → Y} {g : Y → Z}
    (h : apiPreserves C D f) (k : apiPreserves D E g) :
    apiPreserves C E (fun x => g (f x))
```


## Exercise 26.4 · An operation preserving map.

Let m and n be binary operations on X and Y. Assume f takes each combination by m to the corresponding combination by n. Show that f preserves consequences for the stable test closures. Try to avoid induction on derivations.

Checked inline · 26. Two contracts for a translation · PDF code p. 109 · EPUB c26.xhtml · [F24.apiOpPreserves](F24.lean#L2142)

```lean
theorem apiOpPreserves (m : X → X → X) (n : Y → Y → Y) (f : X → Y)
    (law : ∀ a b, f (m a b) = n (f a) (f b)) :
    apiPreserves (apiByTests (apiStable m))
      (apiByTests (apiStable n)) f
```


## Theorem 27.1 · Exactness criterion.

For a consequence preserving map f, the image of the closure of S equals the closure of the image of S if and only if the image of the closure is fixed in the target.

Checked inline · 27. When preservation becomes exact · PDF code p. 111 · EPUB c27.xhtml · [F24.apiExactCriterion](F24.lean#L2174)

```lean
theorem apiExactCriterion {C : apiClosure X} {D : apiClosure Y}
    {f : X → Y} (h : apiPreserves C D f) (S : apiSet X) :
    apiImage f (C.run S) = D.run (apiImage f S) ↔
      apiFixed D (apiImage f (C.run S))
```


## Lemma 27.2 · Pairing witnesses.

Suppose f takes m combinations to n combinations. The direct image of any m stable collection is n stable.

Checked inline · 27. When preservation becomes exact · PDF code p. 111 · EPUB c27.xhtml · [F24.apiStableImage](F24.lean#L2192)

```lean
theorem apiStableImage (m : X → X → X) (n : Y → Y → Y)
    (f : X → Y) (law : ∀ a b, f (m a b) = n (f a) (f b))
    (T : apiSet X) (stable : apiStable m T) :
    apiStable n (apiImage f T)
```


## Theorem 27.3 · Translation of the generated collection.

Under the operation equation, the direct image of all m generated elements equals the set of n generated elements from the translated seeds.

Checked inline · 27. When preservation becomes exact · PDF code p. 112 · EPUB c27.xhtml · [F24.apiGenImage](F24.lean#L2205)

```lean
theorem apiGenImage (m : X → X → X) (n : Y → Y → Y)
    (f : X → Y) (law : ∀ a b, f (m a b) = n (f a) (f b))
    (S : apiSet X) :
    apiImage f (apiGen m S) = apiGen n (apiImage f S)
```


## Exercise 27.4 · Uniqueness on generated inputs.

Let f and g both satisfy the operation equation for m and n. Prove that if they agree on S they agree on all elements generated from S. Can agreement on all of X be inferred without another hypothesis?

Checked inline · 27. When preservation becomes exact · PDF code p. 113 · EPUB c27.xhtml · [F24.apiAgreeGen](F24.lean#L2224)

```lean
theorem apiAgreeGen (m : X → X → X) (n : Y → Y → Y)
    (f g : X → Y) (hf : ∀ a b, f (m a b) = n (f a) (f b))
    (hg : ∀ a b, g (m a b) = n (g a) (g b))
    (S : apiSet X) (base : ∀ x, S x → f x = g x) :
    ∀ x, apiGen m S x → f x = g x
```


## Counterexample 27.5 · An invisible discrepancy.

There are two Boolean maps preserving left projection and agreeing on every element generated by false, yet disagreeing on true.

Checked inline · 27. When preservation becomes exact · PDF code p. 113 · EPUB c27.xhtml · [F24.apiDisagree](F24.lean#L2240)

```lean
theorem apiDisagree :
    ∃ f g : Bool → Bool,
      (∀ a b, f ((fun x _ => x) a (b : Bool)) = f a) ∧
      (∀ a b, g ((fun x _ => x) a (b : Bool)) = g a) ∧
      (∀ x, apiGen (fun a _ => a) (apiOne false) x → f x = g x) ∧
      f true ≠ g true
```


## Lemma 28.1 · Transport of extensivity.

If encoding after decoding returns every target value, then every member of T belongs to the transported collection.

Checked inline · 28. Transporting an implementation · PDF code p. 115 · EPUB c28.xhtml · [F24.apiMoveUnit](F24.lean#L2273)

```lean
theorem apiMoveUnit (C : apiClosure X) (f : X → Y) (g : Y → X)
    (target : ∀ y, f (g y) = y) (T : apiSet Y) :
    apiIncl T (apiMove C f g T)
```


## Lemma 28.2 · Transport of monotonicity.

For arbitrary encoding and decoding functions, inclusion of T in U entails inclusion of their transported collections.

Checked inline · 28. Transporting an implementation · PDF code p. 116 · EPUB c28.xhtml · [F24.apiMoveMono](F24.lean#L2288)

```lean
theorem apiMoveMono (C : apiClosure X) (f : X → Y) (g : Y → X)
    {T U : apiSet Y} (h : apiIncl T U) :
    apiIncl (apiMove C f g T) (apiMove C f g U)
```

- Checked inside [F24.apiMoveMono / lift](F24.lean#L2291) · `: apiIncl (apiPre f T) (apiPre f U)`

## Lemma 28.3 · Transport of collapse.

If decoding after encoding returns every source value, then applying the transported operation twice gives a subset of the first result.

Checked inline · 28. Transporting an implementation · PDF code p. 116 · EPUB c28.xhtml · [F24.apiMoveJoin](F24.lean#L2301)

```lean
theorem apiMoveJoin (C : apiClosure X) (f : X → Y) (g : Y → X)
    (source : ∀ x, g (f x) = x) (T : apiSet Y) :
    apiIncl (apiMove C f g (apiMove C f g T)) (apiMove C f g T)
```

- Checked inside [F24.apiMoveJoin / lift](F24.lean#L2304) · `: apiIncl (apiPre f (apiMove C f g T)) (C.run (apiPre f T))`

## Exercise 28.4 · The compatibility lemma.

For the transported operation, show that closing T in the new library and pulling back along f gives the same result as pulling back T first and closing in the old library. State the smallest set of round trip hypotheses used by your argument.

Checked inline · 28. Transporting an implementation · PDF code p. 117 · EPUB c28.xhtml · [F24.apiMoveSquare](F24.lean#L2332)

```lean
theorem apiMoveSquare (C : apiClosure X) (f : X → Y) (g : Y → X)
    (source : ∀ x, g (f x) = x) (T : apiSet Y) :
    apiPre f (apiMove C f g T) = C.run (apiPre f T)
```


## Lemma 29.1 · Computing a normal form.

Normalizing the class of S yields the closure of S.

Checked inline · 29. Quotienting presentations · PDF code p. 119 · EPUB c29.xhtml · [F24.apiNormalClass](F24.lean#L2369)

```lean
theorem apiNormalClass (C : apiClosure X) (S : apiSet X) :
    apiNormal C (apiClass C S) = C.run S
```


## Theorem 29.2 · Exactly the intended identifications.

Two classes coincide precisely when the closures of their representatives are equal.

Checked inline · 29. Quotienting presentations · PDF code p. 119 · EPUB c29.xhtml · [F24.apiClassEq](F24.lean#L2379)

```lean
theorem apiClassEq (C : apiClosure X) (S T : apiSet X) :
    apiClass C S = apiClass C T ↔ C.run S = C.run T
```


## Proposition 29.3 · Closed output.

Every normal form is fixed.

Checked inline · 29. Quotienting presentations · PDF code p. 120 · EPUB c29.xhtml · [F24.apiNormalFixed](F24.lean#L2395)

```lean
theorem apiNormalFixed (C : apiClosure X) (q : apiTheory C) :
    apiFixed C (apiNormal C q)
```


## Proposition 29.4 · The other round trip.

Returning the normal form of a theory to the quotient recovers that theory.

Checked inline · 29. Quotienting presentations · PDF code p. 120 · EPUB c29.xhtml · [F24.apiClassNormal](F24.lean#L2407)

```lean
theorem apiClassNormal (C : apiClosure X) (q : apiTheory C) :
    apiClass C (apiNormal C q) = q
```


## Exercise 29.5 · Injectivity without representatives.

Show that two arbitrary theories with equal normal forms are equal. The client doing this comparison has access only to apiClass, apiNormal and their round trip.

Checked inline · 29. Quotienting presentations · PDF code p. 121 · EPUB c29.xhtml · [F24.apiNormalInj](F24.lean#L2422)

```lean
theorem apiNormalInj (C : apiClosure X) {p q : apiTheory C}
    (h : apiNormal C p = apiNormal C q) : p = q
```


## Lemma 29.6 · Induction at the public interface.

Let P be a property of theories. If P holds at the class of each collection of seeds, then it holds at an arbitrary theory.

Checked inline · 29. Quotienting presentations · PDF code p. 121 · EPUB c29.xhtml · [F24.apiTheoryInd](F24.lean#L2437)

```lean
theorem apiTheoryInd (C : apiClosure X) (q : apiTheory C)
    {P : apiTheory C → Prop} (step : ∀ S, P (apiClass C S)) :
    P q
```


## Lemma 30.1 · Testing a merge.

A merge of S and T is included in a fixed collection U if and only if S and T are each included in U.

Checked inline · 30. Merging theories · PDF code p. 123 · EPUB c30.xhtml · [F24.apiMergeTest](F24.lean#L2465)

```lean
theorem apiMergeTest (C : apiClosure X) (S T U : apiSet X)
    (fixed : apiFixed C U) :
    apiIncl (apiMerge C S T) U ↔ apiIncl S U ∧ apiIncl T U
```


## Lemma 30.2 · Separating fixed outputs.

Suppose A and B are fixed and give equivalent inclusion tests against every fixed target. Then A equals B.

Checked inline · 30. Merging theories · PDF code p. 123 · EPUB c30.xhtml · [F24.apiSeparate](F24.lean#L2481)

```lean
theorem apiSeparate (C : apiClosure X) {A B : apiSet X}
    (ha : apiFixed C A) (hb : apiFixed C B)
    (tests : ∀ U, apiFixed C U → (apiIncl A U ↔ apiIncl B U)) :
    A = B
```


## Theorem 30.3 · Independence of generators.

Replacing both inputs of a merge by their closures leaves the result unchanged.

Checked inline · 30. Merging theories · PDF code p. 124 · EPUB c30.xhtml · [F24.apiMergeClosed](F24.lean#L2494)

```lean
theorem apiMergeClosed (C : apiClosure X) (S T : apiSet X) :
    apiMerge C (C.run S) (C.run T) = apiMerge C S T
```


## Exercise 30.4 · A union that loses a conclusion.

Work with addition on natural numbers. Show that the collections of positive multiples of two and of three are both stable and that their union is unstable. Which small number witnesses the failure?

Checked inline · 30. Merging theories · PDF code p. 125 · EPUB c30.xhtml · [F24.apiMixedFacts](F24.lean#L2509)

```lean
theorem apiMixedFacts :
    apiStable Nat.add (apiMult 2) ∧ apiStable Nat.add (apiMult 3) ∧
      ¬ apiStable Nat.add (apiEither (apiMult 2) (apiMult 3))
```

- Checked inside [F24.apiMixedFacts / five](F24.lean#L2514) · `:= h 2 3 (.inl ⟨0, rfl⟩) (.inr ⟨0, rfl⟩)`

## Exercise 30.5 · One redundant input.

Suppose S lies in the closure of T. Show that merging S and T returns precisely the closure of T.

Checked inline · 30. Merging theories · PDF code p. 125 · EPUB c30.xhtml · [F24.apiRedundant](F24.lean#L2524)

```lean
theorem apiRedundant (C : apiClosure X) {S T : apiSet X}
    (h : apiIncl S (C.run T)) : apiMerge C S T = C.run T
```


## Theorem 31.1 · Exchange and invariant preservation.

C preserves fixedness under D if and only if D after C is included in C after D on every input.

Checked inline · 31. Composing two passes · PDF code p. 127 · EPUB c31.xhtml · [F24.apiExchangeIff](F24.lean#L2558)

```lean
theorem apiExchangeIff (C D : apiClosure X) :
    apiRespects C D ↔ apiExchange C D
```

- Checked inside [F24.apiExchangeIff / fixed](F24.lean#L2562) · `:= h (D.run S) (D.join S)`

## Lemma 31.2 · Collapsing the composite.

Under invariant preservation, applying C after D twice gives a subset of applying it once.

Checked inline · 31. Composing two passes · PDF code p. 128 · EPUB c31.xhtml · [F24.apiCollapse](F24.lean#L2573)

```lean
theorem apiCollapse (C D : apiClosure X) (h : apiRespects C D)
    (S : apiSet X) :
    apiIncl (C.run (D.run (C.run (D.run S)))) (C.run (D.run S))
```


## Theorem 31.3 · Necessity of the exchange condition.

Suppose applying C after D twice always yields a subset of the single pass. Then the exchange condition holds.

Checked inline · 31. Composing two passes · PDF code p. 128 · EPUB c31.xhtml · [F24.apiMustExchange](F24.lean#L2584)

```lean
theorem apiMustExchange (C D : apiClosure X)
    (h : ∀ S, apiIncl (C.run (D.run (C.run (D.run S))))
      (C.run (D.run S))) : apiExchange C D
```


## Exercise 31.4 · Characterizing the output theories.

Show that fixed sets of this composite are precisely the sets fixed by both component operations. Identify which use of the compatibility assumption is essential for stating your result in terms of bundled closures.

Checked inline · 31. Composing two passes · PDF code p. 129 · EPUB c31.xhtml · [F24.apiCompositeFixed](F24.lean#L2610)

```lean
theorem apiCompositeFixed (C D : apiClosure X) (h : apiRespects C D)
    (T : apiSet X) :
    apiFixed (apiComposite C D h) T ↔
      apiFixed C T ∧ apiFixed D T
```


## Corollary 31.5 · Agreement with testing.

Under compatibility, a single pass yields the same closure as testing against the collections fixed by both C and D.

Checked inline · 31. Composing two passes · PDF code p. 130 · EPUB c31.xhtml · [F24.apiBothTests](F24.lean#L2626)

```lean
theorem apiBothTests (C D : apiClosure X) (h : apiRespects C D)
    (S : apiSet X) :
    (apiByTests (fun T => apiFixed C T ∧ apiFixed D T)).run S =
      C.run (D.run S)
```

- Checked inside [F24.apiBothTests / e](F24.lean#L2630) · `: (fun T => apiFixed C T ∧ apiFixed D T) = apiFixed (apiComposite C D h)`

## Lemma 32.1 · The trigger survives unchanged.

If a belongs to the result of firing the rule from a to b, then a was already present in the input.

Checked inline · 32. A counterexample to one pass · PDF code p. 131 · EPUB c32.xhtml · [F24.apiTrigger](F24.lean#L2658)

```lean
theorem apiTrigger (a b : X) (S : apiSet X) :
    apiFire a b S a → S a
```


## Proposition 32.2 · A single implication saturates immediately.

The operation apiFire is extensive, monotone and collapses a double application.

Checked inline · 32. A counterexample to one pass · PDF code p. 132 · EPUB c32.xhtml · [F24.apiFireLaws](F24.lean#L2668)

```lean
theorem apiFireLaws (a b : X) :
    (∀ S, apiIncl S (apiFire a b S)) ∧
    (∀ S T, apiIncl S T → apiIncl (apiFire a b S) (apiFire a b T)) ∧
    (∀ S, apiIncl (apiFire a b (apiFire a b S))
      (apiFire a b S))
```


## Example 32.3 · One valid order.

Running the late rule preserves fixedness under the early rule. Consequently early followed by late implements the closure for the two rules together.

Checked inline · 32. A counterexample to one pass · PDF code p. 133 · EPUB c32.xhtml · [F24.apiGoodOrder](F24.lean#L2701)

```lean
theorem apiGoodOrder : apiRespects apiLate apiEarly
```

- Checked inside [F24.apiGoodOrder / z](F24.lean#L2705) · `: T 0`

## Counterexample 32.4 · Strict one sided exchange.

Starting with the singleton zero, the order early then late includes two, whereas late then early omits it.

Checked inline · 32. A counterexample to one pass · PDF code p. 134 · EPUB c32.xhtml · [F24.apiBadOrder](F24.lean#L2719)

```lean
theorem apiBadOrder :
    apiLate.run (apiEarly.run (apiOne 0)) 2 ∧
      ¬ apiEarly.run (apiLate.run (apiOne 0)) 2
```


## Exercise 32.5 · Refuting the optimization without replaying.

Use only the exchange criterion and the previous counterexample to show that the opposite compatibility condition fails. Why does this already refute any proposed proof of universal collapse for late followed by early?

Checked inline · 32. A counterexample to one pass · PDF code p. 134 · EPUB c32.xhtml · [F24.apiNoReverse](F24.lean#L2736)

```lean
theorem apiNoReverse : ¬ apiRespects apiEarly apiLate
```

- Checked inside [F24.apiNoReverse / exchange](F24.lean#L2738) · `:= (apiExchangeIff _ _).mp h`

## Theorem 33.1 · Computation on generators.

Combining the classes of S and T yields the class of their union.

Checked inline · 33. A client on the quotient · PDF code p. 136 · EPUB c33.xhtml · [F24.apiCombineClass](F24.lean#L2764)

```lean
theorem apiCombineClass (C : apiClosure X) (S T : apiSet X) :
    apiCombine C (apiClass C S) (apiClass C T) =
      apiClass C (apiEither S T)
```


## Proposition 33.2 · Reordering files.

Combination is commutative.

Checked inline · 33. A client on the quotient · PDF code p. 136 · EPUB c33.xhtml · [F24.apiCombineComm](F24.lean#L2779)

```lean
theorem apiCombineComm (C : apiClosure X) (p q : apiTheory C) :
    apiCombine C p q = apiCombine C q p
```


## Proposition 33.3 · Duplicating a file.

Combining a theory with itself returns that theory.

Checked inline · 33. A client on the quotient · PDF code p. 137 · EPUB c33.xhtml · [F24.apiCombineIdem](F24.lean#L2795)

```lean
theorem apiCombineIdem (C : apiClosure X) (p : apiTheory C) :
    apiCombine C p p = p
```


## Theorem 33.4 · Regrouping files.

For three theories the two binary parenthesizations give equal results.

Checked inline · 33. A client on the quotient · PDF code p. 137 · EPUB c33.xhtml · [F24.apiCombineAssoc](F24.lean#L2811)

```lean
theorem apiCombineAssoc (C : apiClosure X) (p q r : apiTheory C) :
    apiCombine C (apiCombine C p q) r =
      apiCombine C p (apiCombine C q r)
```


## Exercise 33.5 · A duplicated boundary.

One worker processes p and q, another processes q and r. Prove that combining their results is equivalent to combining p with the result of the second worker. Use only the published combination laws.

Checked inline · 33. A client on the quotient · PDF code p. 138 · EPUB c33.xhtml · [F24.apiDuplicateBoundary](F24.lean#L2832)

```lean
theorem apiDuplicateBoundary (C : apiClosure X)
    (p q r : apiTheory C) :
    apiCombine C (apiCombine C p q) (apiCombine C q r) =
      apiCombine C p (apiCombine C q r)
```


## Lemma 34.1 · Translating a redundant expansion.

For a consequence preserving map f, closing the image of the source closure gives the same target result as closing the image of the original seeds.

Checked inline · 34. Migrating a translation client · PDF code p. 140 · EPUB c34.xhtml · [F24.apiImageAbsorb](F24.lean#L2856)

```lean
theorem apiImageAbsorb {C : apiClosure X} {D : apiClosure Y}
    {f : X → Y} (h : apiPreserves C D f) (S : apiSet X) :
    D.run (apiImage f (C.run S)) = D.run (apiImage f S)
```


## Theorem 34.2 · Well defined translation.

If f preserves consequences and S and T have equal source closures, the images of S and T have equal classes in the target.

Checked inline · 34. Migrating a translation client · PDF code p. 140 · EPUB c34.xhtml · [F24.apiDescend](F24.lean#L2868)

```lean
theorem apiDescend {C : apiClosure X} {D : apiClosure Y}
    {f : X → Y} (h : apiPreserves C D f) (S T : apiSet X)
    (e : apiRel C S T) :
    apiClass D (apiImage f S) = apiClass D (apiImage f T)
```


## Lemma 34.3 · Compatibility with the old service.

Translating the class of S returns the class of its direct image.

Checked inline · 34. Migrating a translation client · PDF code p. 141 · EPUB c34.xhtml · [F24.apiTranslateClass](F24.lean#L2891)

```lean
theorem apiTranslateClass {C : apiClosure X} {D : apiClosure Y}
    {f : X → Y} (h : apiPreserves C D f) (S : apiSet X) :
    apiTranslate h (apiClass C S) = apiClass D (apiImage f S)
```


## Theorem 34.4 · Consecutive migrations.

Translating a theory by f and then by g agrees with translating by their composite, using the preservation proof from Proposition 26.3.

Checked inline · 34. Migrating a translation client · PDF code p. 141 · EPUB c34.xhtml · [F24.apiTranslateComp](F24.lean#L2902)

```lean
theorem apiTranslateComp {C : apiClosure X} {D : apiClosure Y}
    {E : apiClosure Z} {f : X → Y} {g : Y → Z}
    (h : apiPreserves C D f) (k : apiPreserves D E g)
    (p : apiTheory C) :
    apiTranslate k (apiTranslate h p) =
      apiTranslate (apiPipeline h k) p
```


## Exercise 34.5 · Distributing an image.

Show that a direct image of a binary union is the union of the two direct images. Does the result require either closure operation?

Checked inline · 34. Migrating a translation client · PDF code p. 142 · EPUB c34.xhtml · [F24.apiImageEither](F24.lean#L2921)

```lean
theorem apiImageEither (f : X → Y) (S T : apiSet X) :
    apiImage f (apiEither S T) =
      apiEither (apiImage f S) (apiImage f T)
```


## Theorem 34.6 · Migration across a merge.

Translating a combined theory gives precisely the combination of the translated theories.

Checked inline · 34. Migrating a translation client · PDF code p. 143 · EPUB c34.xhtml · [F24.apiMigrateMerge](F24.lean#L2938)

```lean
theorem apiMigrateMerge {C : apiClosure X} {D : apiClosure Y}
    {f : X → Y} (h : apiPreserves C D f) (p q : apiTheory C) :
    apiTranslate h (apiCombine C p q) =
      apiCombine D (apiTranslate h p) (apiTranslate h q)
```


## Example 35.1 · A first request.

In every algebra and assignment the product of the unit and slot seven has the same value as slot seven.

Checked inline · 35. An alphabet for a thousand proofs · PDF code p. 145 · EPUB c35.xhtml · [F24.certSeven](F24.lean#L2997)

```lean
theorem certSeven (M : CertAlg A) (v : Nat → A) :
    certVal M v (.pair .one (.slot 7)) = certVal M v (.slot 7)
```


## Proposition 35.2 · Preserving grouping.

If two assignments give equal values at every slot then their interpretations agree on every tree, for the same algebra.

Checked inline · 35. An alphabet for a thousand proofs · PDF code p. 146 · EPUB c35.xhtml · [F24.certAssign](F24.lean#L3007)

```lean
theorem certAssign (M : CertAlg A) (v w : Nat → A)
    (h : ∀ i, v i = w i) (t : CertTree) :
    certVal M v t = certVal M w t
```


## Proposition 35.3 · The two sides of identity.

For each tree t the products of t with the unit on opposite sides are universally equal.

Checked inline · 35. An alphabet for a thousand proofs · PDF code p. 147 · EPUB c35.xhtml · [F24.certBoth](F24.lean#L3034)

```lean
theorem certBoth (t : CertTree) :
    certEq (.pair .one t) (.pair t .one)
```


## Exercise 35.4 · A parser test.

Can a checker decide universal equality by comparing the two expression trees for literal identity? Exhibit a universally equal pair that fails this test.

Checked inline · 35. An alphabet for a thousand proofs · PDF code p. 147 · EPUB c35.xhtml · [F24.certParse](F24.lean#L3045)

```lean
theorem certParse :
    certEq (.pair .one .one) .one ∧
    CertTree.pair .one .one ≠ .one
```


## Example 36.1 · The repeated factor.

The product of slots two and five followed by the product of the unit with slot two has frontier two, five, two.

Checked inline · 36. A normal form with a meaning · PDF code p. 149 · EPUB c36.xhtml · [F24.certRepeated](F24.lean#L3076)

```lean
theorem certRepeated :
    certWord (.pair (.pair (.slot 2) (.slot 5))
      (.pair .one (.slot 2))) = [2, 5, 2]
```


## Lemma 36.2 · Reading past a seam.

Reading the concatenation of any two words gives the product of their separate readings.

Checked inline · 36. A normal form with a meaning · PDF code p. 149 · EPUB c36.xhtml · [F24.certSeam](F24.lean#L3091)

```lean
theorem certSeam (M : CertAlg A) (v : Nat → A)
    (u w : List Nat) :
    certRead M v (u ++ w) =
      M.m (certRead M v u) (certRead M v w)
```


## Theorem 36.3 · Interpretation after normalization.

Reading the frontier of any tree gives its original value in every algebra.

Checked inline · 36. A normal form with a meaning · PDF code p. 150 · EPUB c36.xhtml · [F24.certMeaning](F24.lean#L3108)

```lean
theorem certMeaning (M : CertAlg A) (v : Nat → A)
    (t : CertTree) :
    certRead M v (certWord t) = certVal M v t
```


## Exercise 36.4 · A meeting point.

Give a proof of universal equality from equality of frontiers without making any further structural inductions.

Checked inline · 36. A normal form with a meaning · PDF code p. 151 · EPUB c36.xhtml · [F24.certReflect](F24.lean#L3126)

```lean
theorem certReflect {s t : CertTree} (h : certWord s = certWord t) :
    certEq s t
```

- Checked inside [F24.certReflect / step](F24.lean#L3129) · `:= congrArg (certRead M v) h`

## Lemma 37.1 · The recording assignment.

Evaluation in the list algebra at the singleton assignment returns the frontier.

Checked inline · 37. A model that hears every letter · PDF code p. 153 · EPUB c37.xhtml · [F24.certRecord](F24.lean#L3164)

```lean
theorem certRecord (t : CertTree) :
    certVal certLetters certLetter t = certWord t
```


## Theorem 37.2 · Completeness of the frontier.

Two trees are universally equal if and only if they have identical frontiers.

Checked inline · 37. A model that hears every letter · PDF code p. 153 · EPUB c37.xhtml · [F24.certComplete](F24.lean#L3179)

```lean
theorem certComplete (s t : CertTree) :
    certEq s t ↔ certWord s = certWord t
```


## Corollary 37.3 · The success specification.

The test returns true exactly for universally equal inputs.

Checked inline · 37. A model that hears every letter · PDF code p. 154 · EPUB c37.xhtml · [F24.certTestLaw](F24.lean#L3201)

```lean
theorem certTestLaw (s t : CertTree) :
    certTest s t = true ↔ certEq s t
```


## Corollary 37.4 · The failure witness.

If the test returns false then evaluating the inputs in the recording assignment gives different results.

Checked inline · 37. A model that hears every letter · PDF code p. 155 · EPUB c37.xhtml · [F24.certFailure](F24.lean#L3212)

```lean
theorem certFailure (s t : CertTree) (h : certTest s t = false) :
    certVal certLetters certLetter s ≠
      certVal certLetters certLetter t
```

- Checked inside [F24.certFailure / y](F24.lean#L3217) · `:= (certTestLaw s t).2 (certReflect e)`

## Exercise 37.5 · A misleading rejection.

Give two trees rejected as a pair by the test although they have identical values in every algebra under any constant assignment.

Checked inline · 37. A model that hears every letter · PDF code p. 155 · EPUB c37.xhtml · [F24.certConstant](F24.lean#L3227)

```lean
theorem certConstant :
    certTest (.slot 0) (.slot 1) = false ∧
    ∀ (M : CertAlg A) (a : A),
      certVal M (fun _ => a) (.slot 0) =
      certVal M (fun _ => a) (.slot 1)
```


## Theorem 38.1 · A client contract.

Let x and y belong to the same algebra. Choose two trees s and t, and one assignment v. Given that x is the value of s, y is the value of t, and the test succeeds on s and t, then x equals y.

Checked inline · 38. Connecting a goal to its syntax · PDF code p. 157 · EPUB c38.xhtml · [F24.certClient](F24.lean#L3252)

```lean
theorem certClient (M : CertAlg A) (v : Nat → A)
    (s t : CertTree) (x y : A)
    (l : x = certVal M v s) (r : y = certVal M v t)
    (ok : certTest s t = true) : x = y
```

- Checked inside [F24.certClient / h](F24.lean#L3256) · `: certEq s t`

## Example 38.2 · One call to the checker.

For any two transformations f and g, composing the execution of f and the identity with the execution of g then f gives the same map as executing the grouped pair f then g followed by f.

Checked inline · 38. Connecting a goal to its syntax · PDF code p. 158 · EPUB c38.xhtml · [F24.certCall](F24.lean#L3288)

```lean
theorem certCall (f g : A → A) :
    (f ∘ g) ∘ (id ∘ f) = f ∘ (g ∘ f)
```


## Example 38.3 · Abstract multiplication.

For arbitrary elements a, b and c of any algebra, the product of a times the unit with b times c equals the product of a times b with c.

Checked inline · 38. Connecting a goal to its syntax · PDF code p. 159 · EPUB c38.xhtml · [F24.certAbstract](F24.lean#L3301)

```lean
theorem certAbstract (M : CertAlg A) (a b c : A) :
    M.m (M.m a M.e) (M.m b c) = M.m (M.m a b) c
```


## Exercise 38.4 · Two symbol tables.

Show that allowing unrelated assignments on the two sides invalidates the client contract even when the trees are identical.

Checked inline · 38. Connecting a goal to its syntax · PDF code p. 159 · EPUB c38.xhtml · [F24.certTables](F24.lean#L3316)

```lean
theorem certTables :
    certTest (.slot 0) (.slot 0) = true ∧
    certVal certLetters (fun _ => []) (.slot 0) ≠
      certVal certLetters (fun _ => [1]) (.slot 0)
```


## Example 39.1 · The waiting suffix.

Emitting the product of slots four and nine with the suffix nine, six produces four, nine, nine, six.

Checked inline · 39. Making room for the tail · PDF code p. 161 · EPUB c39.xhtml · [F24.certWaiting](F24.lean#L3341)

```lean
theorem certWaiting :
    certEmit (.pair (.slot 4) (.slot 9)) [9, 6] = [4, 9, 9, 6]
```


## Theorem 39.2 · The accumulator invariant.

For every tree and every supplied tail, emission equals concatenation of the tree's frontier with that tail.

Checked inline · 39. Making room for the tail · PDF code p. 161 · EPUB c39.xhtml · [F24.certSuffix](F24.lean#L3355)

```lean
theorem certSuffix (t : CertTree) (tail : List Nat) :
    certEmit t tail = certWord t ++ tail
```


## Corollary 39.3 · An empty suffix.

Emission starting with an empty tail agrees with the reference normalizer on every tree.

Checked inline · 39. Making room for the tail · PDF code p. 162 · EPUB c39.xhtml · [F24.certEntry](F24.lean#L3369)

```lean
theorem certEntry (t : CertTree) :
    certEmit t [] = certWord t
```


## Proposition 39.4 · A change on both branches.

The new test agrees with the old test as a Boolean function on pairs of trees, including failures.

Checked inline · 39. Making room for the tail · PDF code p. 163 · EPUB c39.xhtml · [F24.certSameTest](F24.lean#L3388)

```lean
theorem certSameTest : certQuick = certTest
```


## Exercise 39.5 · Composing builders.

A builder is a function from tail words to words. Show that as a function, the builder of a product is the composition of the left builder after the right builder. Then show that building the unit acts as the identity on words. Explain why no list associativity lemma is required for these two statements.

Checked inline · 39. Making room for the tail · PDF code p. 163 · EPUB c39.xhtml · [F24.certBuilder](F24.lean#L3399)

```lean
theorem certBuilder (l r : CertTree) :
    certEmit (.pair l r) = certEmit l ∘ certEmit r ∧
    certEmit .one = id
```


## Lemma 40.1 · Exactly the output.

For every tree the emission charge equals the length of its frontier.

Checked inline · 40. Counting work on a bad family · PDF code p. 165 · EPUB c40.xhtml · [F24.certTight](F24.lean#L3438)

```lean
theorem certTight (t : CertTree) :
    certFastCost t = certCells t
```


## Lemma 40.2 · Length of the comb.

Start with a unit and attach one slot at a time on the right of the entire previous tree. After n steps the charge for emission and the length of the frontier both equal n.

Checked inline · 40. Counting work on a bad family · PDF code p. 166 · EPUB c40.xhtml · [F24.certLength](F24.lean#L3454)

```lean
theorem certLength (n : Nat) :
    certFastCost (certComb n) = n ∧ certCells (certComb n) = n
```

- Checked inside [F24.certLength / h](F24.lean#L3456) · `: certFastCost (certComb n) = n`

## Theorem 40.3 · Allocation on the comb.

Twice the reference charge on the n-step comb equals n times its successor.

Checked inline · 40. Counting work on a bad family · PDF code p. 166 · EPUB c40.xhtml · [F24.certQuadratic](F24.lean#L3472)

```lean
theorem certQuadratic (n : Nat) :
    2 * certSlowCost (certComb n) = n * (n + 1)
```


## Exercise 40.4 · The opposite comb.

Start with a unit and attach each new slot on the left of the entire previous tree. Determine the exact reference charge after n steps, including the first product with a unit on the right.

Checked inline · 40. Counting work on a bad family · PDF code p. 167 · EPUB c40.xhtml · [F24.certOtherCharge](F24.lean#L3496)

```lean
theorem certOtherCharge (n : Nat) :
    certSlowCost (certOtherComb n) = 2 * n
```


## Lemma 41.1 · Two levels of assignment.

Evaluating a substituted tree at v gives the value of the old tree at the assignment that sends i to the value of σ i at v.

Checked inline · 41. Instantiating a verified pattern · PDF code p. 169 · EPUB c41.xhtml · [F24.certSubVal](F24.lean#L3528)

```lean
theorem certSubVal (M : CertAlg A) (v : Nat → A)
    (σ : Nat → CertTree) (t : CertTree) :
    certVal M v (certSub σ t) =
      certVal M (certVal M v ∘ σ) t
```


## Theorem 41.2 · Reusing a certificate.

A successful test remains successful after applying any one simultaneous substitution to both inputs.

Checked inline · 41. Instantiating a verified pattern · PDF code p. 169 · EPUB c41.xhtml · [F24.certInstance](F24.lean#L3545)

```lean
theorem certInstance (σ : Nat → CertTree) (s t : CertTree)
    (ok : certTest s t = true) :
    certTest (certSub σ s) (certSub σ t) = true
```


## Proposition 41.3 · Composing substitutions.

Applying σ first and τ second to a tree returns exactly the tree obtained by replacing each i once with the result of applying τ to σ i.

Checked inline · 41. Instantiating a verified pattern · PDF code p. 170 · EPUB c41.xhtml · [F24.certSubComp](F24.lean#L3563)

```lean
theorem certSubComp (σ τ : Nat → CertTree) (t : CertTree) :
    certSub τ (certSub σ t) =
      certSub (certSub τ ∘ σ) t
```


## Exercise 41.4 · The danger of negative caching.

A service remembers a failed test and refuses to try any of its instances. Construct a substitution under which this policy misses a valid equation.

Checked inline · 41. Instantiating a verified pattern · PDF code p. 171 · EPUB c41.xhtml · [F24.certNegative](F24.lean#L3579)

```lean
theorem certNegative :
    ∃ σ : Nat → CertTree,
      certTest (.slot 0) (.slot 1) = false ∧
      certTest (certSub σ (.slot 0))
        (certSub σ (.slot 1)) = true
```


## Exercise 41.5 · A safe exception.

Suppose a second substitution can undo the first on the two trees of interest, with literal equality of trees. Show that success on the instance implies success on the original pair.

Checked inline · 41. Instantiating a verified pattern · PDF code p. 171 · EPUB c41.xhtml · [F24.certRecover](F24.lean#L3592)

```lean
theorem certRecover (σ τ : Nat → CertTree) (s t : CertTree)
    (hs : certSub τ (certSub σ s) = s)
    (ht : certSub τ (certSub σ t) = t)
    (ok : certTest (certSub σ s) (certSub σ t) = true) :
    certTest s t = true
```

- Checked inside [F24.certRecover / z](F24.lean#L3597) · `:= certInstance τ _ _ ok`

## Proposition 42.1 · Lifting a concrete proof.

In a fixed algebra and assignment, if s and t have equal values then plugging them into the same context gives equal values.

Checked inline · 42. A hole in a large expression · PDF code p. 173 · EPUB c42.xhtml · [F24.certLift](F24.lean#L3625)

```lean
theorem certLift (M : CertAlg A) (v : Nat → A) (s t : CertTree)
    (h : certVal M v s = certVal M v t) (c : CertHole) :
    certVal M v (certPlug c s) = certVal M v (certPlug c t)
```


## Lemma 42.2 · Extracting the inner word.

If plugging s and t into the same context gives equal frontiers, the two inner frontiers agree.

Checked inline · 42. A hole in a large expression · PDF code p. 174 · EPUB c42.xhtml · [F24.certExtract](F24.lean#L3645)

```lean
theorem certExtract (s t : CertTree) (c : CertHole)
    (h : certWord (certPlug c s) = certWord (certPlug c t)) :
    certWord s = certWord t
```


## Theorem 42.3 · A local decision.

A pair of trees related by a common one-hole context passes the universal test exactly when the two fillings do.

Checked inline · 42. A hole in a large expression · PDF code p. 175 · EPUB c42.xhtml · [F24.certLocal](F24.lean#L3665)

```lean
theorem certLocal (c : CertHole) (s t : CertTree) :
    certTest (certPlug c s) (certPlug c t) = true ↔
      certTest s t = true
```


## Exercise 42.4 · An erasing factor.

In the transformation model on natural numbers exhibit two different transformations that become equal when followed by the same third transformation. Explain why this does not invalidate the local decision theorem.

Checked inline · 42. A hole in a large expression · PDF code p. 175 · EPUB c42.xhtml · [F24.certErase](F24.lean#L3681)

```lean
theorem certErase :
    ∃ f g h : Nat → Nat,
      f ≠ g ∧ (certRun Nat).m f h = (certRun Nat).m g h
```

- Checked inside [F24.certErase / bad](F24.lean#L3686) · `: 0 = 1`

## Example 43.1 · A zigzag.

Derive the equation between a product with a left unit and the corresponding product with a right unit.

Checked inline · 43. An explicit calculus of rewrites · PDF code p. 177 · EPUB c43.xhtml · [F24.certZigzag](F24.lean#L3718)

```lean
theorem certZigzag (t : CertTree) :
    CertDer (.pair .one t) (.pair t .one)
```


## Theorem 43.2 · Soundness of derivations.

Every derivable equation holds universally.

Checked inline · 43. An explicit calculus of rewrites · PDF code p. 178 · EPUB c43.xhtml · [F24.certDerSound](F24.lean#L3728)

```lean
theorem certDerSound {s t : CertTree} (d : CertDer s t) :
    certEq s t
```


## Proposition 43.3 · A derived context rule.

A derivation between two fillings extends to a derivation between the corresponding filled contexts.

Checked inline · 43. An explicit calculus of rewrites · PDF code p. 179 · EPUB c43.xhtml · [F24.certDerLift](F24.lean#L3752)

```lean
theorem certDerLift {s t : CertTree} (d : CertDer s t)
    (c : CertHole) : CertDer (certPlug c s) (certPlug c t)
```


## Exercise 43.4 · A forbidden permutation.

Prove that the calculus cannot exchange slots zero and one in their two-letter product. Avoid induction on derivations.

Checked inline · 43. An explicit calculus of rewrites · PDF code p. 179 · EPUB c43.xhtml · [F24.certForbidden](F24.lean#L3765)

```lean
theorem certForbidden :
    ¬ CertDer (.pair (.slot 0) (.slot 1))
      (.pair (.slot 1) (.slot 0))
```

- Checked inside [F24.certForbidden / e](F24.lean#L3769) · `:= (certComplete _ _).1 (certDerSound d)`

## Lemma 44.1 · A section of the frontier.

Taking the frontier of a packed word recovers the original word.

Checked inline · 44. From a decision to a derivation · PDF code p. 181 · EPUB c44.xhtml · [F24.certUnpack](F24.lean#L3794)

```lean
theorem certUnpack (w : List Nat) :
    certWord (certPack w) = w
```


## Lemma 44.2 · Joining packed words.

The product of the packings of u and w is derivably equal to the packing of their concatenation.

Checked inline · 44. From a decision to a derivation · PDF code p. 181 · EPUB c44.xhtml · [F24.certJoinPack](F24.lean#L3808)

```lean
theorem certJoinPack (u w : List Nat) :
    CertDer (.pair (certPack u) (certPack w))
      (certPack (u ++ w))
```


## Theorem 44.3 · Syntactic normalization.

Every input tree has a derivation to the packing of its own frontier.

Checked inline · 44. From a decision to a derivation · PDF code p. 182 · EPUB c44.xhtml · [F24.certNormalize](F24.lean#L3825)

```lean
theorem certNormalize (t : CertTree) :
    CertDer t (certPack (certWord t))
```


## Theorem 44.4 · Completeness of the calculus.

Two trees have a derivation between them if and only if they agree in all models.

Checked inline · 44. From a decision to a derivation · PDF code p. 183 · EPUB c44.xhtml · [F24.certCalculus](F24.lean#L3841)

```lean
theorem certCalculus (s t : CertTree) :
    CertDer s t ↔ certEq s t
```

- Checked inside [F24.certCalculus / w](F24.lean#L3845) · `:= (certComplete _ _).1 h`
- Checked inside [F24.certCalculus / d](F24.lean#L3846) · `:= certNormalize s`

## Exercise 44.5 · Idempotence at the correct level.

Packing after taking a frontier is a tree operation. Show that applying this operation twice gives literally the same tree as applying it once. Does the operation return the original input on every tree?

Checked inline · 44. From a decision to a derivation · PDF code p. 183 · EPUB c44.xhtml · [F24.certTwice](F24.lean#L3856)

```lean
theorem certTwice (t : CertTree) :
    certPack (certWord (certPack (certWord t))) =
      certPack (certWord t) ∧
    certPack (certWord (.slot 0)) ≠ .slot 0
```


## Example 45.1 · Checking the path.

On the left tree of Chapter 38, descend left once and remove the right unit. Repeating this command at once fails.

Checked inline · 45. A replay language for local edits · PDF code p. 185 · EPUB c45.xhtml · [F24.certMoved](F24.lean#L3903)

```lean
theorem certMoved :
    certAct (.downL .dropR) certLeft = some certMiddle ∧
    certAct (.downL .dropR) certMiddle = none
```


## Theorem 45.2 · Successful actions are derivable.

Whenever executing a command on s returns t, the calculus derives the equation from s to t.

Checked inline · 45. A replay language for local edits · PDF code p. 186 · EPUB c45.xhtml · [F24.certAction](F24.lean#L3918)

```lean
theorem certAction (k : CertCmd) (s t : CertTree)
    (ok : certAct k s = some t) : CertDer s t
```


## Corollary 45.3 · Checking independently.

A successful edit must also pass the frontier test between its source and its reported target.

Checked inline · 45. A replay language for local edits · PDF code p. 187 · EPUB c45.xhtml · [F24.certActionTest](F24.lean#L3963)

```lean
theorem certActionTest (k : CertCmd) (s t : CertTree)
    (ok : certAct k s = some t) : certTest s t = true
```


## Exercise 45.4 · Ambiguous location.

Find two different successful root actions on the same input with the same result. Can a reviewer infer the original rule from the endpoints?

Checked inline · 45. A replay language for local edits · PDF code p. 187 · EPUB c45.xhtml · [F24.certAmbiguous](F24.lean#L3973)

```lean
theorem certAmbiguous :
    CertCmd.dropL ≠ .dropR ∧
    certAct .dropL (.pair .one .one) = some .one ∧
    certAct .dropR (.pair .one .one) = some .one
```


## Lemma 46.1 · A seam for scripts.

Replaying concatenated scripts gives the result of replaying the first and continuing with the second only on success.

Checked inline · 46. Replaying scripts on both sides · PDF code p. 189 · EPUB c46.xhtml · [F24.certScripts](F24.lean#L3998)

```lean
theorem certScripts (p q : List CertCmd) (s : CertTree) :
    certReplay (p ++ q) s =
      (certReplay p s).bind (fun t => certReplay q t)
```


## Theorem 46.2 · Replay soundness.

A successful replay gives a derivation in the seven-rule calculus from the input to the returned tree.

Checked inline · 46. Replaying scripts on both sides · PDF code p. 189 · EPUB c46.xhtml · [F24.certTrace](F24.lean#L4015)

```lean
theorem certTrace (p : List CertCmd) (s t : CertTree)
    (ok : certReplay p s = some t) : CertDer s t
```

- Checked inside [F24.certTrace / h](F24.lean#L4019) · `: s = t`

## Theorem 46.3 · Two-sided replay.

If scripts from s and t both return u successfully, then s and t agree universally.

Checked inline · 46. Replaying scripts on both sides · PDF code p. 190 · EPUB c46.xhtml · [F24.certMeet](F24.lean#L4039)

```lean
theorem certMeet (p q : List CertCmd) (s t u : CertTree)
    (a : certReplay p s = some u)
    (b : certReplay q t = some u) : certEq s t
```


## Example 46.4 · Returning to the transformation goal.

Give scripts witnessing universal equality of the two concrete trees used for the first client call.

Checked inline · 46. Replaying scripts on both sides · PDF code p. 191 · EPUB c46.xhtml · [F24.certFirstMeeting](F24.lean#L4051)

```lean
theorem certFirstMeeting : certEq certLeft certRight
```


## Exercise 46.5 · Matching errors.

Construct an invalid equation with two scripts whose optional results compare equal. Explain why the meeting theorem cannot be applied.

Checked inline · 46. Replaying scripts on both sides · PDF code p. 191 · EPUB c46.xhtml · [F24.certBadMeet](F24.lean#L4061)

```lean
theorem certBadMeet :
    certReplay [.rot] (.slot 0) = certReplay [.rot] (.slot 1) ∧
    ¬ certEq (.slot 0) (.slot 1)
```

- Checked inside [F24.certBadMeet / e](F24.lean#L4066) · `:= (certComplete _ _).1 h`

## Exercise 46.6 · Relaying a checkpoint.

A first worker replays a script p on s and records the resulting tree t. A second worker claims a successful replay of q on t with result u. Prove that replaying the concatenation on s succeeds with u. Then show that a failure of p cannot be repaired by appending any q.

Checked inline · 46. Replaying scripts on both sides · PDF code p. 192 · EPUB c46.xhtml · [F24.certCheckpoint](F24.lean#L4075)

```lean
theorem certCheckpoint (p q : List CertCmd) (s t u : CertTree) :
    (certReplay p s = some t → certReplay q t = some u →
      certReplay (p ++ q) s = some u) ∧
    (certReplay p s = none → certReplay (p ++ q) s = none)
```


## Example 47.1 · A shifted reference.

Start with the slots themselves as trees. Save the product of the old slots zero and one. Then return the new slot zero multiplied by the new slot one. The expansion is the left-associated product of the original slots zero, one and zero.

Checked inline · 47. Sharing through local definitions · PDF code p. 195 · EPUB c47.xhtml · [F24.certShift](F24.lean#L4127)

```lean
theorem certShift :
    certExpand (.save (.pair (.slot 0) (.slot 1))
      (.done (.pair (.slot 0) (.slot 1)))) CertTree.slot =
    .pair (.pair (.slot 0) (.slot 1)) (.slot 0)
```


## Lemma 47.2 · Mapping a table extension.

For any function f from A to B, applying f pointwise to a table extended by a gives the old mapped table extended by f a.

Checked inline · 47. Sharing through local definitions · PDF code p. 196 · EPUB c47.xhtml · [F24.certPushMap](F24.lean#L4143)

```lean
theorem certPushMap (f : A → B) (a : A) (v : Nat → A) :
    f ∘ certPush a v = certPush (f a) (f ∘ v)
```


## Theorem 47.3 · Expansion preserves evaluation.

Given an initial table σ of trees, expanding a plan and evaluating it at v yields the same value as running the plan on the table of evaluations of σ at v.

Checked inline · 47. Sharing through local definitions · PDF code p. 196 · EPUB c47.xhtml · [F24.certExpandLaw](F24.lean#L4154)

```lean
theorem certExpandLaw (M : CertAlg A) (v : Nat → A)
    (p : CertPlan) (σ : Nat → CertTree) :
    certVal M v (certExpand p σ) =
      certPlanVal M p (certVal M v ∘ σ)
```


## Exercise 47.4 · The initial environment.

Specialize the theorem to the table sending each i to slot i. Derive a way to calculate the frontier of the full expansion by running the plan in the recording algebra.

Checked inline · 47. Sharing through local definitions · PDF code p. 197 · EPUB c47.xhtml · [F24.certPlanWord](F24.lean#L4170)

```lean
theorem certPlanWord (p : CertPlan) :
    certWord (certExpand p CertTree.slot) =
      certPlanVal certLetters p certLetter
```


## Lemma 48.1 · The short description.

The source count of the n-save plan is three times n plus one.

Checked inline · 48. When the answer itself is large · PDF code p. 199 · EPUB c48.xhtml · [F24.certDescription](F24.lean#L4207)

```lean
theorem certDescription (n : Nat) :
    certSource (certDouble n) = 3 * n + 1
```


## Lemma 48.2 · Length for an arbitrary head.

Run the n-save plan in the list algebra on any assignment w of words. Its output has length equal to the length of w zero times two to the power n.

Checked inline · 48. When the answer itself is large · PDF code p. 199 · EPUB c48.xhtml · [F24.certGrowth](F24.lean#L4222)

```lean
theorem certGrowth (n : Nat) (w : Nat → List Nat) :
    (certPlanVal certLetters (certDouble n) w).length =
      (w 0).length * 2 ^ n
```


## Theorem 48.3 · Exponential output.

The n-save plan with the initial table of slots has source count three times n plus one and its expanded frontier contains exactly two to the power n letters.

Checked inline · 48. When the answer itself is large · PDF code p. 200 · EPUB c48.xhtml · [F24.certLarge](F24.lean#L4241)

```lean
theorem certLarge (n : Nat) :
    certSource (certDouble n) = 3 * n + 1 ∧
    (certWord (certExpand (certDouble n) CertTree.slot)).length =
      2 ^ n
```


## Exercise 48.4 · Counting the expanded tree.

Show that the number of letters in the frontier never exceeds the number of nodes of any expression tree. Conclude that the expansion in the previous theorem has at least two to the power n nodes.

Checked inline · 48. When the answer itself is large · PDF code p. 201 · EPUB c48.xhtml · [F24.certBound](F24.lean#L4257)

```lean
theorem certBound (n : Nat) :
    (∀ t, (certWord t).length ≤ certNodes t) ∧
    2 ^ n ≤ certNodes (certExpand (certDouble n) CertTree.slot)
```

- Checked inside [F24.certBound / bound](F24.lean#L4260) · `: ∀ t, (certWord t).length ≤ certNodes t`

## Lemma 49.1 · Interpreting a tree twice.

For any homomorphism h from M to N, mapping an evaluation in M gives the evaluation in N with all slot values mapped by h.

Checked inline · 49. A small model for early rejection · PDF code p. 203 · EPUB c49.xhtml · [F24.certMapTree](F24.lean#L4308)

```lean
theorem certMapTree {M : CertAlg A} {N : CertAlg B}
    (h : CertHom M N) (v : Nat → A) (t : CertTree) :
    h.f (certVal M v t) = certVal N (h.f ∘ v) t
```


## Theorem 49.2 · Interpreting a plan twice.

Mapping the output of a plan by h gives the output of that plan in the target algebra on the mapped initial table.

Checked inline · 49. A small model for early rejection · PDF code p. 204 · EPUB c49.xhtml · [F24.certMapPlan](F24.lean#L4324)

```lean
theorem certMapPlan {M : CertAlg A} {N : CertAlg B}
    (h : CertHom M N) (p : CertPlan) (v : Nat → A) :
    h.f (certPlanVal M p v) = certPlanVal N p (h.f ∘ v)
```


## Corollary 49.3 · A numerical summary.

The weight of a plan equals the length of its expanded frontier.

Checked inline · 49. A small model for early rejection · PDF code p. 204 · EPUB c49.xhtml · [F24.certWeightLaw](F24.lean#L4347)

```lean
theorem certWeightLaw (p : CertPlan) :
    certWeight p =
      (certWord (certExpand p CertTree.slot)).length
```


## Proposition 49.4 · Sound rejection.

If the weights of plans p and q differ, their expansions from the initial slots cannot be universally equal.

Checked inline · 49. A small model for early rejection · PDF code p. 205 · EPUB c49.xhtml · [F24.certReject](F24.lean#L4359)

```lean
theorem certReject (p q : CertPlan)
    (bad : certWeight p ≠ certWeight q) :
    ¬ certEq (certExpand p CertTree.slot)
      (certExpand q CertTree.slot)
```


## Exercise 49.5 · An undetected reordering.

Give two plans of weight two with different expanded frontiers, using just slots zero and one, each once on each side. Does measuring the frequency of each slot separately resolve this example?

Checked inline · 49. A small model for early rejection · PDF code p. 205 · EPUB c49.xhtml · [F24.certSameSize](F24.lean#L4373)

```lean
theorem certSameSize :
    ∃ p q : CertPlan, certWeight p = 2 ∧ certWeight q = 2 ∧
      certWord (certExpand p CertTree.slot) = [0, 1] ∧
      certWord (certExpand q CertTree.slot) = [1, 0]
```


## Lemma 50.1 · Changing representations.

Universal plan equality is equivalent to universal equality of the expanded trees obtained from the initial table of slots.

Checked inline · 50. An acceptance theorem for a service · PDF code p. 207 · EPUB c50.xhtml · [F24.certBridge](F24.lean#L4408)

```lean
theorem certBridge (p q : CertPlan) :
    certPlanEq p q ↔ certEq (certExpand p CertTree.slot)
      (certExpand q CertTree.slot)
```

- Checked inside [F24.certBridge / e](F24.lean#L4416) · `:= h M v`

## Theorem 50.2 · The service contract.

Acceptance is equivalent to universal plan equality.

Checked inline · 50. An acceptance theorem for a service · PDF code p. 208 · EPUB c50.xhtml · [F24.certService](F24.lean#L4426)

```lean
theorem certService (p q : CertPlan) :
    certAccept p q = true ↔ certPlanEq p q
```


## Corollary 50.3 · From plans to a client equality.

Suppose plans p and q pass the comparison. For any one algebra and initial table, if x and y are respectively their returned values, then x equals y.

Checked inline · 50. An acceptance theorem for a service · PDF code p. 209 · EPUB c50.xhtml · [F24.certConsume](F24.lean#L4450)

```lean
theorem certConsume (M : CertAlg A) (v : Nat → A)
    (p q : CertPlan) (x y : A)
    (a : x = certPlanVal M p v) (b : y = certPlanVal M q v)
    (ok : certAccept p q = true) : x = y
```


## Example 50.4 · Eliminating a local definition.

In an arbitrary monoid, saving the product of a and b and then multiplying that saved value by a gives the same result as multiplying a by the product of b and a. Verify the equality by one call to the plan service.

Checked inline · 50. An acceptance theorem for a service · PDF code p. 209 · EPUB c50.xhtml · [F24.certRefactor](F24.lean#L4462)

```lean
theorem certRefactor (M : CertAlg A) (a b : A) :
    M.m (M.m a b) a = M.m a (M.m b a)
```


## Exercise 50.5 · A common witness on all failures.

A service returns false but its log omits which comparison failed. Show that the recording model distinguishes the plan values anyway.

Checked inline · 50. An acceptance theorem for a service · PDF code p. 210 · EPUB c50.xhtml · [F24.certServiceWitness](F24.lean#L4477)

```lean
theorem certServiceWitness (p q : CertPlan)
    (h : certAccept p q = false) :
    certPlanVal certLetters p certLetter ≠
      certPlanVal certLetters q certLetter
```

- Checked inside [F24.certServiceWitness / ok](F24.lean#L4483) · `: certAccept p q = true`

## Exercise 50.6 · Distinguishing the rejection paths.

Construct one request that fails the numerical test and another that passes it but fails the final comparison. Explain why both belong in a regression suite even if that suite checks only the Boolean result.

Checked inline · 50. An acceptance theorem for a service · PDF code p. 211 · EPUB c50.xhtml · [F24.certRegression](F24.lean#L4494)

```lean
theorem certRegression :
    ∃ p q r : CertPlan, certWeight p ≠ certWeight q ∧
      certAccept p q = false ∧ certWeight q = certWeight r ∧
      certAccept q r = false
```


## Lemma 51.1 · Passing a report on.

Extension is reflexive and transitive. A report can pass through an intermediate environment even when that environment contains many unrelated declarations.

Checked inline · 51. A ledger of exports · PDF code p. 213 · EPUB c51.xhtml · [F24.teamOrder](F24.lean#L4538)

```lean
theorem teamOrder (e f g : TeamEnv K A) :
    TeamExtends e e ∧
      (TeamExtends e f → TeamExtends f g → TeamExtends e g)
```


## Theorem 51.2 · Recovery from positive data.

If e extends to f and f extends to e then e and f are equal.

Checked inline · 51. A ledger of exports · PDF code p. 214 · EPUB c51.xhtml · [F24.teamRecover](F24.lean#L4553)

```lean
theorem teamRecover {e f : TeamEnv K A}
    (ef : TeamExtends e f) (fe : TeamExtends f e) : e = f
```

- Checked inside [F24.teamRecover / bad](F24.lean#L4562) · `:= fe k a hf`

## Proposition 51.3 · A local extension test.

The display of e on s extends to f precisely when f preserves every observation of e at keys satisfying s.

Checked inline · 51. A ledger of exports · PDF code p. 215 · EPUB c51.xhtml · [F24.teamViewTest](F24.lean#L4582)

```lean
theorem teamViewTest (s : K → Prop) [DecidablePred s]
    (e f : TeamEnv K A) :
    TeamExtends (teamView s e) f ↔
      ∀ k, s k → ∀ a, e k = some a → f k = some a
```


## Exercise 51.4 · An invisible convention.

Use Boolean keys for a graph declaration and a reversal declaration, in that order, with false standing for the graph. Exhibit two ledgers of natural numbers whose displays on the graph agree although neither extends to the other. Interpret the numbers as revision identifiers.

Checked inline · 51. A ledger of exports · PDF code p. 216 · EPUB c51.xhtml · [F24.teamHidden](F24.lean#L4600)

```lean
theorem teamHidden :
    let e : TeamEnv Bool Nat := fun k => some (if k then 1 else 0)
    let f : TeamEnv Bool Nat := fun k => some (if k then 2 else 0)
    let s := fun k : Bool => k = false
    teamView s e = teamView s f ∧
      ¬ TeamExtends e f ∧ ¬ TeamExtends f e
```

- Checked inside [F24.teamHidden / bad](F24.lean#L4611) · `: some 2 = some (1 : Nat)`
- Checked inside [F24.teamHidden / bad](F24.lean#L4614) · `: some 1 = some (2 : Nat)`

## Lemma 52.1 · Foreground guarantee.

Every e extends to over e f, with no condition on f.

Checked inline · 52. Joining two libraries · PDF code p. 218 · EPUB c52.xhtml · [F24.teamFront](F24.lean#L4647)

```lean
theorem teamFront (e f : TeamEnv K A) :
    TeamExtends e (teamOver e f)
```


## Proposition 52.2 · Testing the background.

For compatible e and f, the environment f extends to over e f.

Checked inline · 52. Joining two libraries · PDF code p. 218 · EPUB c52.xhtml · [F24.teamBack](F24.lean#L4658)

```lean
theorem teamBack {e f : TeamEnv K A} (h : TeamCompat e f) :
    TeamExtends f (teamOver e f)
```

- Checked inside [F24.teamBack / eq](F24.lean#L4664) · `:= h k a b he hb`

## Theorem 52.3 · Exact obstruction to integration.

Two environments are compatible if and only if there exists an environment to which both extend.

Checked inline · 52. Joining two libraries · PDF code p. 219 · EPUB c52.xhtml · [F24.teamIntegrable](F24.lean#L4675)

```lean
theorem teamIntegrable (e f : TeamEnv K A) :
    TeamCompat e f ↔
      ∃ g, TeamExtends e g ∧ TeamExtends f g
```


## Exercise 52.4 · Forking from a single release.

Construct two incompatible extensions of an empty release on one key. Show that even the weaker strategy of comparing each branch for compatibility with the base would accept both branches separately.

Checked inline · 52. Joining two libraries · PDF code p. 220 · EPUB c52.xhtml · [F24.teamFork](F24.lean#L4694)

```lean
theorem teamFork :
    let b : TeamEnv Unit Bool := fun _ => none
    let e : TeamEnv Unit Bool := fun _ => some false
    let f : TeamEnv Unit Bool := fun _ => some true
    TeamExtends b e ∧ TeamExtends b f ∧
      TeamCompat b e ∧ TeamCompat b f ∧ ¬ TeamCompat e f
```

- Checked inside [F24.teamFork / bad](F24.lean#L4711) · `: false = true`

## Lemma 53.1 · Transport out of a merger.

If e and f both extend to g, then over e f extends to g.

Checked inline · 53. The least common release · PDF code p. 222 · EPUB c53.xhtml · [F24.teamLeast](F24.lean#L4732)

```lean
theorem teamLeast {e f g : TeamEnv K A}
    (eg : TeamExtends e g) (fg : TeamExtends f g) :
    TeamExtends (teamOver e f) g
```


## Theorem 53.2 · Mapping property.

Given compatibility of e and f, the merger extends to any g exactly when e and f both extend to g. In particular it is a least upper bound.

Checked inline · 53. The least common release · PDF code p. 222 · EPUB c53.xhtml · [F24.teamUniversal](F24.lean#L4748)

```lean
theorem teamUniversal {e f : TeamEnv K A} (h : TeamCompat e f)
    (g : TeamEnv K A) :
    TeamExtends (teamOver e f) g ↔
      TeamExtends e g ∧ TeamExtends f g
```


## Corollary 53.3 · Independence of priority.

For compatible ledgers, reversing the priority gives the same environment.

Checked inline · 53. The least common release · PDF code p. 223 · EPUB c53.xhtml · [F24.teamSymm](F24.lean#L4764)

```lean
theorem teamSymm {e f : TeamEnv K A} (h : TeamCompat e f) :
    teamOver e f = teamOver f e
```

- Checked inside [F24.teamSymm / rev](F24.lean#L4766) · `: TeamCompat f e`

## Exercise 53.4 · Separate reviews.

Suppose that e is compatible with g and f is compatible with g. Prove that over e f is compatible with g. Does this conclusion alone certify that the merger successfully included both inputs?

Checked inline · 53. The least common release · PDF code p. 224 · EPUB c53.xhtml · [F24.teamPairwise](F24.lean#L4782)

```lean
theorem teamPairwise {e f g : TeamEnv K A}
    (eg : TeamCompat e g) (fg : TeamCompat f g) :
    TeamCompat (teamOver e f) g
```


## Proposition 53.5 · Parentheses.

The foreground operation is associative, even when some reports disagree.

Checked inline · 53. The least common release · PDF code p. 224 · EPUB c53.xhtml · [F24.teamAssoc](F24.lean#L4798)

```lean
theorem teamAssoc (e f g : TeamEnv K A) :
    teamOver (teamOver e f) g = teamOver e (teamOver f g)
```


## Example 54.1 · Retiring concatenate.

Use one key and the old record seven. An empty overlay retains the old record. A patch with a single deletion makes the key vacant. That patch writes the key even though the resulting environment is empty.

Checked inline · 54. Naming a deletion · PDF code p. 226 · EPUB c54.xhtml · [F24.teamDelete](F24.lean#L4836)

```lean
theorem teamDelete :
    let e : TeamEnv Unit Nat := fun _ => some 7
    let p : TeamPatch Unit Nat := fun _ => some none
    teamOver (fun _ => none) e () = some 7 ∧
      teamApply p e () = none ∧ TeamWrites p ()
```


## Lemma 54.2 · Outside the writes.

If a patch does not write a key, applying it leaves the answer there unchanged.

Checked inline · 54. Naming a deletion · PDF code p. 227 · EPUB c54.xhtml · [F24.teamFrame](F24.lean#L4849)

```lean
theorem teamFrame {p : TeamPatch K A} (e : TeamEnv K A) (k : K)
    (h : ¬ TeamWrites p k) : teamApply p e k = e k
```


## Proposition 54.3 · Independent of the recipient.

At a key that a patch writes, applying the patch to any two input environments gives equal answers.

Checked inline · 54. Naming a deletion · PDF code p. 227 · EPUB c54.xhtml · [F24.teamConstant](F24.lean#L4861)

```lean
theorem teamConstant {p : TeamPatch K A} (e f : TeamEnv K A)
    (k : K) (h : TeamWrites p k) :
    teamApply p e k = teamApply p f k
```


## Theorem 54.4 · Repetition.

Applying the same fixed patch twice in succession has the same effect as applying it once.

Checked inline · 54. Naming a deletion · PDF code p. 228 · EPUB c54.xhtml · [F24.teamAgain](F24.lean#L4877)

```lean
theorem teamAgain (p : TeamPatch K A) (e : TeamEnv K A) :
    teamApply p (teamApply p e) = teamApply p e
```


## Exercise 54.5 · An interruption.

Give a patch p that deletes a key and a patch q that fills it. Starting from a vacant ledger, compare the sequences p followed by q, and p followed by q followed by p. Does the repetition rule allow the last delivery to be discarded?

Checked inline · 54. Naming a deletion · PDF code p. 228 · EPUB c54.xhtml · [F24.teamInterrupted](F24.lean#L4888)

```lean
theorem teamInterrupted :
    let e : TeamEnv Unit Nat := fun _ => none
    let p : TeamPatch Unit Nat := fun _ => some none
    let q : TeamPatch Unit Nat := fun _ => some (some 9)
    teamApply q (teamApply p e) ≠
      teamApply p (teamApply q (teamApply p e))
```

- Checked inside [F24.teamInterrupted / bad](F24.lean#L4895) · `: some 9 = (none : Option Nat)`

## Theorem 55.1 · Summarizing a pair.

The action of over q p on e equals the result of applying p to e and then applying q.

Checked inline · 55. The algebra of fixed patches · PDF code p. 230 · EPUB c55.xhtml · [F24.teamAction](F24.lean#L4914)

```lean
theorem teamAction (p q : TeamPatch K A) (e : TeamEnv K A) :
    teamApply (teamOver q p) e = teamApply q (teamApply p e)
```


## Proposition 55.2 · Empty delivery.

The everywhere vacant patch is a two-sided identity for forming summaries and acts as the identity on environments.

Checked inline · 55. The algebra of fixed patches · PDF code p. 230 · EPUB c55.xhtml · [F24.teamIdentity](F24.lean#L4925)

```lean
theorem teamIdentity (p : TeamPatch K A) (e : TeamEnv K A) :
    let z : TeamPatch K A := fun _ => none
    teamOver z p = p ∧ teamOver p z = p ∧ teamApply z e = e
```


## Lemma 55.3 · Two probes at one key.

Suppose a record a is available. If two optional instructions give equal results both on a vacancy and on the record a, they are equal instructions.

Checked inline · 55. The algebra of fixed patches · PDF code p. 231 · EPUB c55.xhtml · [F24.teamTwoTests](F24.lean#L4951)

```lean
theorem teamTwoTests (a : A) (u v : Option (Option A))
    (h : teamProbe u none = teamProbe v none)
    (g : teamProbe u (some a) = teamProbe v (some a)) : u = v
```


## Theorem 55.4 · Faithful action.

Given a record a, two patches with the same action on all environments are equal.

Checked inline · 55. The algebra of fixed patches · PDF code p. 232 · EPUB c55.xhtml · [F24.teamFaithful](F24.lean#L4965)

```lean
theorem teamFaithful (a : A) (p q : TeamPatch K A)
    (h : ∀ e, teamApply p e = teamApply q e) : p = q
```


## Exercise 55.5 · A library without records.

On a single key take the record type to be empty. Find unequal patches whose actions agree on every environment.

Checked inline · 55. The algebra of fixed patches · PDF code p. 232 · EPUB c55.xhtml · [F24.teamNoRecord](F24.lean#L4978)

```lean
theorem teamNoRecord :
    let p : TeamPatch Unit Empty := fun _ => none
    let q : TeamPatch Unit Empty := fun _ => some none
    p ≠ q ∧ ∀ e, teamApply p e = teamApply q e
```

- Checked inside [F24.teamNoRecord / bad](F24.lean#L4985) · `: none = some (none : Option Empty)`

## Lemma 56.1 · Exact footprint.

The difference patch from b to l writes k exactly when the branch and base answers there differ.

Checked inline · 56. Recovering the changes · PDF code p. 234 · EPUB c56.xhtml · [F24.teamChanged](F24.lean#L5019)

```lean
theorem teamChanged (b l : TeamEnv K A) (k : K) :
    TeamWrites (teamDelta b l) k ↔ l k ≠ b k
```


## Theorem 56.2 · Reconstruction.

Applying delta b l to its own base b returns the branch l.

Checked inline · 56. Recovering the changes · PDF code p. 234 · EPUB c56.xhtml · [F24.teamReconstruct](F24.lean#L5029)

```lean
theorem teamReconstruct (b l : TeamEnv K A) :
    teamApply (teamDelta b l) b = l
```


## Theorem 56.3 · Least footprint.

Suppose p applied to b gives l. Then every key written by delta b l is written by p.

Checked inline · 56. Recovering the changes · PDF code p. 235 · EPUB c56.xhtml · [F24.teamNecessary](F24.lean#L5040)

```lean
theorem teamNecessary {b l : TeamEnv K A} {p : TeamPatch K A}
    (hp : teamApply p b = l) (k : K)
    (hw : TeamWrites (teamDelta b l) k) : TeamWrites p k
```

- Checked inside [F24.teamNecessary / eq](F24.lean#L5045) · `:= teamFrame b k h`

## Exercise 56.4 · Characterizing the economical patch.

Suppose p sends b to l and every key it writes has different answers in l and b. Prove p equals delta b l. Try splitting on the actual instruction before testing whether the two answers agree.

Checked inline · 56. Recovering the changes · PDF code p. 236 · EPUB c56.xhtml · [F24.teamUnique](F24.lean#L5059)

```lean
theorem teamUnique {b l : TeamEnv K A} {p : TeamPatch K A}
    (hp : teamApply p b = l)
    (small : ∀ k, TeamWrites p k → l k ≠ b k) :
    p = teamDelta b l
```

- Checked inside [F24.teamUnique / eq](F24.lean#L5064) · `:= congrFun hp k`
- Checked inside [F24.teamUnique / same](F24.lean#L5067) · `: b k = l k`
- Checked inside [F24.teamUnique / out](F24.lean#L5070) · `: v = l k`
- Checked inside [F24.teamUnique / diff](F24.lean#L5071) · `:= small k ⟨v, h⟩`

## Theorem 57.1 · The three-way test.

The elementary rule holds at all keys if and only if delta b l and delta b r are compatible.

Checked inline · 57. A three-way merge · PDF code p. 238 · EPUB c57.xhtml · [F24.teamCriterion](F24.lean#L5097)

```lean
theorem teamCriterion (b l r : TeamEnv K A) :
    TeamThree b l r ↔
      TeamCompat (teamDelta b l) (teamDelta b r)
```

- Checked inside [F24.teamCriterion / hl](F24.lean#L5102) · `:= (teamChanged b l k).mp ⟨u, hu⟩`
- Checked inside [F24.teamCriterion / hr](F24.lean#L5103) · `:= (teamChanged b r k).mp ⟨v, hv⟩`
- Checked inside [F24.teamCriterion / eq](F24.lean#L5104) · `:= ((rule k).resolve_left hl).resolve_left hr`

## Corollary 57.2 · Order of replay.

Under the three-way rule, applying the right difference patch to the left branch yields the same environment as applying the left difference patch to the right branch.

Checked inline · 57. A three-way merge · PDF code p. 239 · EPUB c57.xhtml · [F24.teamReplay](F24.lean#L5122)

```lean
theorem teamReplay {b l r : TeamEnv K A} (h : TeamThree b l r) :
    teamApply (teamDelta b r) l = teamApply (teamDelta b l) r
```

- Checked inside [F24.teamReplay / eq](F24.lean#L5124) · `:= teamSymm ((teamCriterion b l r).mp h)`
- Checked inside [F24.teamReplay / out](F24.lean#L5125) · `:= congrArg (fun p => teamApply p b) eq`

## Proposition 57.3 · One common base suffices.

If the two replays in Corollary 57.2 agree, the elementary rule holds.

Checked inline · 57. A three-way merge · PDF code p. 239 · EPUB c57.xhtml · [F24.teamDetect](F24.lean#L5138)

```lean
theorem teamDetect {b l r : TeamEnv K A}
    (h : teamApply (teamDelta b r) l = teamApply (teamDelta b l) r) :
    TeamThree b l r
```

- Checked inside [F24.teamDetect / eq](F24.lean#L5146) · `:= congrFun h k`

## Exercise 57.4 · Deleting a revised name.

Starting at revision one of a single declaration, let Ada delete the declaration while Ben changes it to revision two. Compute both replays and disprove the three-way rule.

Checked inline · 57. A three-way merge · PDF code p. 240 · EPUB c57.xhtml · [F24.teamReviseDelete](F24.lean#L5156)

```lean
theorem teamReviseDelete :
    let b : TeamEnv Unit Nat := fun _ => some 1
    let l : TeamEnv Unit Nat := fun _ => none
    let r : TeamEnv Unit Nat := fun _ => some 2
    teamApply (teamDelta b r) l () = some 2 ∧
      teamApply (teamDelta b l) r () = none ∧ ¬ TeamThree b l r
```

- Checked inside [F24.teamReviseDelete / bad](F24.lean#L5165) · `: some 2 = (none : Option Nat)`

## Example 58.1 · Every local check passes.

The base and both branches satisfy Ready. The elementary three-way test from Chapter 57 also succeeds.

Checked inline · 58. Two harmless deletions · PDF code p. 242 · EPUB c58.xhtml · [F24.teamLocalChecks](F24.lean#L5200)

```lean
theorem teamLocalChecks :
    TeamReady teamBoth ∧ TeamReady teamNew ∧ TeamReady teamOld ∧
      TeamThree teamBoth teamNew teamOld
```


## Counterexample 58.2 · The combined failure.

Neither replay of the accepted pair satisfies Ready.

Checked inline · 58. Two harmless deletions · PDF code p. 242 · EPUB c58.xhtml · [F24.teamSkew](F24.lean#L5215)

```lean
theorem teamSkew :
    ¬ TeamReady (teamApply (teamDelta teamBoth teamOld) teamNew) ∧
    ¬ TeamReady
      (teamApply (teamDelta teamBoth teamNew) teamOld)
```

- Checked inside [F24.teamSkew / eq](F24.lean#L5219) · `:= teamReplay teamLocalChecks.2.2.2`
- Checked inside [F24.teamSkew / fail](F24.lean#L5221) · `: ¬ TeamReady (teamApply (teamDelta teamBoth teamOld) teamNew)`

## Lemma 58.3 · A sufficient preservation test.

If the keys in s are apart from the writes of p, the original environment and the patched environment agree on s.

Checked inline · 58. Two harmless deletions · PDF code p. 243 · EPUB c58.xhtml · [F24.teamPreserve](F24.lean#L5247)

```lean
theorem teamPreserve {s : K → Prop} {p : TeamPatch K A}
    (h : TeamApart s (TeamWrites p)) (e : TeamEnv K A) :
    TeamAgree s e (teamApply p e)
```


## Exercise 58.4 · Finding the missing edge.

Let Ada's read set be the singleton containing the new constructor. Show that it intersects the writes of Ben's difference patch. Find a witness that the observed answer actually changed, since an intersection alone need not imply a change for an arbitrary patch.

Checked inline · 58. Two harmless deletions · PDF code p. 244 · EPUB c58.xhtml · [F24.teamMissingRead](F24.lean#L5259)

```lean
theorem teamMissingRead :
    let s := fun k : Bool => k = true
    let p := teamDelta teamBoth teamOld
    ¬ TeamApart s (TeamWrites p) ∧
      ¬ TeamAgree s teamBoth (teamApply p teamBoth)
```

- Checked inside [F24.teamMissingRead / bad](F24.lean#L5269) · `: some () = (none : Option Unit)`

## Lemma 59.1 · Stable decision.

Suppose s covers the reads of j and is apart from the instructions issued by i at e. Running i at e leaves the decision of j unchanged.

Checked inline · 59. Jobs that inspect their inputs · PDF code p. 247 · EPUB c59.xhtml · [F24.teamStable](F24.lean#L5302)

```lean
theorem teamStable {i j : TeamJob K A} {s : K → Prop}
    {e : TeamEnv K A} (read : TeamReads j s)
    (apart : TeamApart s (TeamWrites (i e))) :
    j (teamExec i e) = j e
```


## Proposition 59.2 · Disjoint writers.

If the writes of p are apart from those of q then p and q are compatible.

Checked inline · 59. Jobs that inspect their inputs · PDF code p. 247 · EPUB c59.xhtml · [F24.teamSeparate](F24.lean#L5314)

```lean
theorem teamSeparate {p q : TeamPatch K A}
    (apart : TeamApart (TeamWrites p) (TeamWrites q)) :
    TeamCompat p q
```


## Theorem 59.3 · A commuting square at one input.

Let s and t cover the reads of i and j respectively. At e assume that i leaves the keys in t untouched, j leaves the keys in s untouched, and their proposed patches are compatible. Then executing i followed by j and executing j followed by i give the same environment.

Checked inline · 59. Jobs that inspect their inputs · PDF code p. 248 · EPUB c59.xhtml · [F24.teamSquare](F24.lean#L5328)

```lean
theorem teamSquare {i j : TeamJob K A} {s t : K → Prop}
    {e : TeamEnv K A} (ri : TeamReads i s) (rj : TeamReads j t)
    (ai : TeamApart t (TeamWrites (i e)))
    (aj : TeamApart s (TeamWrites (j e)))
    (c : TeamCompat (i e) (j e)) :
    teamExec j (teamExec i e) = teamExec i (teamExec j e)
```

- Checked inside [F24.teamSquare / hj](F24.lean#L5334) · `:= teamStable (i := i) rj ai`
- Checked inside [F24.teamSquare / hi](F24.lean#L5335) · `:= teamStable (i := j) ri aj`

## Exercise 59.4 · A conservative estimate.

Give a job with the entire key set as a valid read cover and with a nonempty write set. Show that executing this job twice has the same effect as executing it once despite the failure of separation.

Checked inline · 59. Jobs that inspect their inputs · PDF code p. 249 · EPUB c59.xhtml · [F24.teamOverestimate](F24.lean#L5353)

```lean
theorem teamOverestimate :
    let j : TeamJob Unit Bool := fun _ _ => some none
    let s := fun _ : Unit => True
    TeamReads j s ∧ ∀ e,
      ¬ TeamApart s (TeamWrites (j e)) ∧
      teamExec j (teamExec j e) = teamExec j e
```


## Lemma 60.1 · A cut in a schedule.

Running the concatenation of u and v gives the result of running u and then running v on the resulting state.

Checked inline · 60. Certificates for reordering work · PDF code p. 251 · EPUB c60.xhtml · [F24.teamCut](F24.lean#L5394)

```lean
theorem teamCut (step : J → S → S) (u v : List J) (x : S) :
    teamRun step (u ++ v) x =
      teamRun step v (teamRun step u x)
```


## Theorem 60.2 · Soundness of exchange certificates.

If every permitted exchange is justified, any two schedules related by a certificate produce equal final states at every input.

Checked inline · 60. Certificates for reordering work · PDF code p. 252 · EPUB c60.xhtml · [F24.teamPlanSound](F24.lean#L5423)

```lean
theorem teamPlanSound {step : J → S → S} {i : J → J → Prop}
    (law : TeamIndependent step i) {u v : List J}
    (plan : TeamPlan i u v) (x : S) :
    teamRun step u x = teamRun step v x
```


## Example 60.3 · Moving a check forward.

Let c be a check allowed to cross b and a in that order. Construct a certificate moving c to the front of the schedule a, b, c, while keeping a before b.

Checked inline · 60. Certificates for reordering work · PDF code p. 253 · EPUB c60.xhtml · [F24.teamAdvance](F24.lean#L5440)

```lean
theorem teamAdvance {i : J → J → Prop} {a b c : J}
    (bc : i b c) (ac : i a c) : TeamPlan i [a,b,c] [c,a,b]
```


## Exercise 60.4 · Counting jobs is insufficient.

Give two schedules that are permutations of one another and a deterministic action for which they yield different final states. What does this imply for certifying arbitrary permutations by the exchange method?

Checked inline · 60. Certificates for reordering work · PDF code p. 253 · EPUB c60.xhtml · [F24.teamCounts](F24.lean#L5450)

```lean
theorem teamCounts :
    let step := fun a _ : Bool => a
    [false,true].Perm [true,false] ∧
      teamRun step [false,true] false ≠
        teamRun step [true,false] false
```


## Lemma 61.1 · Conservation of work.

The length of any weave is the sum of the two input lengths.

Checked inline · 61. Interleaving two streams · PDF code p. 255 · EPUB c61.xhtml · [F24.teamLength](F24.lean#L5480)

```lean
theorem teamLength {u v w : List J} (h : TeamWeave u v w) :
    w.length = u.length + v.length
```


## Lemma 61.2 · Sliding one job past a list.

If b commutes with every job a in u, running u after b gives the same result as running b after u, at every input.

Checked inline · 61. Interleaving two streams · PDF code p. 255 · EPUB c61.xhtml · [F24.teamSlide](F24.lean#L5493)

```lean
theorem teamSlide (step : J → S → S) (u : List J) (b : J)
    (h : ∀ a ∈ u, ∀ x, step b (step a x) = step a (step b x))
    (x : S) :
    teamRun step u (step b x) = step b (teamRun step u x)
```


## Theorem 61.3 · All weaves agree.

Suppose each job in u commutes at every input with each job in v. Evaluating any weave w gives the result of first executing the whole of u and then the whole of v.

Checked inline · 61. Interleaving two streams · PDF code p. 256 · EPUB c61.xhtml · [F24.teamSerial](F24.lean#L5514)

```lean
theorem teamSerial (step : J → S → S) {u v w : List J}
    (h : TeamWeave u v w)
    (cross : ∀ a ∈ u, ∀ b ∈ v, ∀ x,
      step b (step a x) = step a (step b x))
    (x : S) :
    teamRun step w x = teamRun step v (teamRun step u x)
```

- Checked inside [F24.teamSerial / slide](F24.lean#L5525) · `:= teamSlide step u b (fun a ha => cross a ha b (by simp)) x`

## Exercise 61.4 · Same stream, different witnesses.

Suppose w and z are two weaves of the same u and v under the cross-stream hypothesis. Prove equality of their actions as functions. The two certificates may choose completely different origins for equal labels. Avoid comparing the certificates.

Checked inline · 61. Interleaving two streams · PDF code p. 257 · EPUB c61.xhtml · [F24.teamAnyWeave](F24.lean#L5536)

```lean
theorem teamAnyWeave (step : J → S → S) {u v w z : List J}
    (h : TeamWeave u v w) (g : TeamWeave u v z)
    (cross : ∀ a ∈ u, ∀ b ∈ v, ∀ x,
      step b (step a x) = step a (step b x)) :
    teamRun step w = teamRun step z
```


## Lemma 62.1 · Positive reports persist.

For any fixed key k and record a, the claim that k holds a is persistent.

Checked inline · 62. Which claims survive an extension? · PDF code p. 259 · EPUB c62.xhtml · [F24.teamReport](F24.lean#L5574)

```lean
theorem teamReport (k : K) (a : A) :
    TeamPersistent (fun e => e k = some a)
```


## Proposition 62.2 · A changing witness set.

Let p assign a persistent claim to each index in a fixed type I. Both the universal and existential quantifications of these claims over I are persistent.

Checked inline · 62. Which claims survive an extension? · PDF code p. 259 · EPUB c62.xhtml · [F24.teamQuantify](F24.lean#L5585)

```lean
theorem teamQuantify {I : Type} (p : I → TeamEnv K A → Prop)
    (h : ∀ i, TeamPersistent (p i)) :
    TeamPersistent (fun e => ∀ i, p i e) ∧
      TeamPersistent (fun e => ∃ i, p i e)
```


## Theorem 62.3 · Representation by witnesses.

A claim p is persistent exactly when, for every environment e, truth of p at e is equivalent to existence of a ledger d satisfying p that extends to e.

Checked inline · 62. Which claims survive an extension? · PDF code p. 260 · EPUB c62.xhtml · [F24.teamWitnesses](F24.lean#L5606)

```lean
theorem teamWitnesses (p : TeamEnv K A → Prop) :
    TeamPersistent p ↔
      ∀ e, p e ↔ ∃ d, p d ∧ TeamExtends d e
```


## Exercise 62.4 · The last empty slot.

Show that absence at a specified key need not persist. Then show that persistence of an antecedent and of a consequent need not imply persistence of their implication. Use one key with one possible record.

Checked inline · 62. Which claims survive an extension? · PDF code p. 261 · EPUB c62.xhtml · [F24.teamNegative](F24.lean#L5624)

```lean
theorem teamNegative :
    let p := fun e : TeamEnv Unit Unit => e () = some ()
    let q := fun _ : TeamEnv Unit Unit => False
    (¬ TeamPersistent (fun e : TeamEnv Unit Unit => e () = none)) ∧
      TeamPersistent p ∧ TeamPersistent q ∧
      ¬ TeamPersistent (fun e => p e → q e)
```

- Checked inside [F24.teamNegative / ef](F24.lean#L5633) · `: TeamExtends e f`
- Checked inside [F24.teamNegative / bad](F24.lean#L5638) · `: some () = none`

## Lemma 63.1 · Direct linking.

A fragment from P to Q and a fragment from Q to R yield a fragment from P to R.

Checked inline · 63. Linking conditional results · PDF code p. 263 · EPUB c63.xhtml · [F24.teamLinkCut](F24.lean#L5672)

```lean
theorem teamLinkCut (a : TeamLink P Q) (b : TeamLink Q R) :
    TeamLink P R
```


## Proposition 63.2 · Joint evidence.

A fragment from P to the conjunction of Q and R exists exactly when both component fragments exist.

Checked inline · 63. Linking conditional results · PDF code p. 263 · EPUB c63.xhtml · [F24.teamJoint](F24.lean#L5683)

```lean
theorem teamJoint :
    TeamLink P (teamAnd Q R) ↔ TeamLink P Q ∧ TeamLink P R
```


## Theorem 63.3 · Partial discharge.

Suppose the supplier gives Q under P, and the client gives T under Q together with R. Their composite gives T under P together with R.

Checked inline · 63. Linking conditional results · PDF code p. 264 · EPUB c63.xhtml · [F24.teamResidual](F24.lean#L5701)

```lean
theorem teamResidual (a : TeamLink P Q)
    (b : TeamLink (teamAnd Q R) T) :
    TeamLink (teamAnd P R) T
```


## Exercise 63.4 · A changed contract.

A release used to require P and guarantee Q. Its replacement requires R and guarantees T. Suppose P implies R and T implies Q uniformly over the worlds. Construct a fragment meeting the old contract from the replacement. Which comparison changes direction when you read both contracts from left to right?

Checked inline · 63. Linking conditional results · PDF code p. 265 · EPUB c63.xhtml · [F24.teamReplace](F24.lean#L5713)

```lean
theorem teamReplace (input : TeamLink P R) (output : TeamLink T Q)
    (new : TeamLink R T) : TeamLink P Q
```


## Counterexample 63.5 · A vacuous supplier.

A proof of the contract from P to Q need not give a single world satisfying Q, even if the type of worlds has an element.

Checked inline · 63. Linking conditional results · PDF code p. 265 · EPUB c63.xhtml · [F24.teamVacuous](F24.lean#L5723)

```lean
theorem teamVacuous :
    ∃ p q : Unit → Prop, TeamLink p q ∧ ¬ ∃ w, q w
```


## Counterexample 64.1 · Mutual supply.

It is possible to have links from P to Q and from Q to P, to have a world in which both claims hold, and still to have a world in which neither holds.

Checked inline · 64. A cycle of promises · PDF code p. 267 · EPUB c64.xhtml · [F24.teamMutual](F24.lean#L5755)

```lean
theorem teamMutual :
    ∃ p q : Bool → Prop, TeamLink p q ∧ TeamLink q p ∧
      (p true ∧ q true) ∧ (¬ p false ∧ ¬ q false)
```


## Lemma 64.2 · A point of entry.

In the presence of both links, evidence of either claim at a world w suffices to prove both claims there.

Checked inline · 64. A cycle of promises · PDF code p. 267 · EPUB c64.xhtml · [F24.teamEntry](F24.lean#L5772)

```lean
theorem teamEntry (pq : TeamLink P Q) (qp : TeamLink Q P)
    (w : W) (h : P w ∨ Q w) : P w ∧ Q w
```


## Theorem 64.3 · One delayed requirement.

Let p and q be families of claims on worlds indexed by natural numbers. Assume p at zero in every world, a link from p n to q n for each n, and a link from q n to p at the next level. Then at each level and world both claims hold.

Checked inline · 64. A cycle of promises · PDF code p. 268 · EPUB c64.xhtml · [F24.teamGuarded](F24.lean#L5788)

```lean
theorem teamGuarded (p q : Nat → W → Prop) (base : ∀ w, p 0 w)
    (same : ∀ n, TeamLink (p n) (q n))
    (later : ∀ n, TeamLink (q n) (p (n + 1)))
    (n : Nat) (w : W) : p n w ∧ q n w
```

- Checked inside [F24.teamGuarded / hp](F24.lean#L5795) · `:= later n w ih.2`

## Exercise 64.4 · A bounded requirement.

Replace the delayed link by a rule allowing p n to depend on q m for every m strictly below n. Keep the same-level link. Prove p and q at every level without a separate base hypothesis. Where has the base case gone?

Checked inline · 64. A cycle of promises · PDF code p. 269 · EPUB c64.xhtml · [F24.teamBounded](F24.lean#L5804)

```lean
theorem teamBounded (p q : Nat → W → Prop)
    (same : ∀ n, TeamLink (p n) (q n))
    (lower : ∀ n w, (∀ m, m < n → q m w) → p n w)
    (n : Nat) (w : W) : p n w ∧ q n w
```

- Checked inside [F24.teamBounded / hp](F24.lean#L5810) · `:= lower n w (fun m hm => (ih m hm).2)`

## Lemma 65.1 · Collecting reports.

If the assignment covers all obligations and each reviewer establishes their assigned claims, every claim holds.

Checked inline · 65. What did the reviewers cover? · PDF code p. 271 · EPUB c65.xhtml · [F24.teamCollect](F24.lean#L5842)

```lean
theorem teamCollect {a : J → I → Prop} {p : I → Prop}
    (cover : TeamCovers a) (reports : TeamReports a p) :
    ∀ i, p i
```


## Theorem 65.2 · A universal test.

Coverage holds if and only if for every family of claims the local reports suffice to establish all claims.

Checked inline · 65. What did the reviewers cover? · PDF code p. 271 · EPUB c65.xhtml · [F24.teamCompleteReview](F24.lean#L5855)

```lean
theorem teamCompleteReview (a : J → I → Prop) :
    TeamCovers a ↔ ∀ p, TeamReports a p → ∀ i, p i
```


## Proposition 65.3 · Transporting reviewed claims.

Let a cover all obligations and let reports establish each assigned claim at e. For each i suppose its validity transfers along agreement on its relevant keys. If e and f agree on every such set, then every claim holds at f.

Checked inline · 65. What did the reviewers cover? · PDF code p. 272 · EPUB c65.xhtml · [F24.teamTransferReview](F24.lean#L5874)

```lean
theorem teamTransferReview {K A : Type} (a : J → I → Prop)
    (p : I → TeamEnv K A → Prop) (s : I → K → Prop)
    (e f : TeamEnv K A) (cover : TeamCovers a)
    (reports : TeamReports a (fun i => p i e))
    (locality : ∀ i u v, TeamAgree (s i) u v → p i u → p i v)
    (same : ∀ i, TeamAgree (s i) e f) : ∀ i, p i f
```


## Exercise 65.4 · Coverage with one absence.

Suppose every obligation has two distinct assigned reviewers. Show that removing any one reviewer from the assignment still leaves coverage. Explain why counting assignments without checking distinctness would be a mistake.

Checked inline · 65. What did the reviewers cover? · PDF code p. 273 · EPUB c65.xhtml · [F24.teamRobust](F24.lean#L5889)

```lean
theorem teamRobust (a : J → I → Prop)
    (two : ∀ i, ∃ j k, a j i ∧ a k i ∧ j ≠ k) (missing : J) :
    TeamCovers (fun j i => a j i ∧ j ≠ missing)
```


## Lemma 66.1 · Concatenation.

A walk from x to y and a walk from y to z yield a walk from x to z over the same edge relation.

Checked inline · 66. Shipping the paths library · PDF code p. 275 · EPUB c66.xhtml · [F24.teamAppend](F24.lean#L5930)

```lean
theorem teamAppend (a : TeamWalk r x y) (b : TeamWalk r y z) :
    TeamWalk r x z
```


## Theorem 66.2 · Reversal.

Assume every edge of r can be traversed in the opposite direction. Every walk from x to y then gives a walk from y to x.

Checked inline · 66. Shipping the paths library · PDF code p. 276 · EPUB c66.xhtml · [F24.teamReverse](F24.lean#L5946)

```lean
theorem teamReverse (sym : ∀ a b, r a b → r b a)
    (h : TeamWalk r x y) : TeamWalk r y x
```


## Proposition 66.3 · The client fragment.

Basic together with reversible edges implies the component contract in every world on V.

Checked inline · 66. Shipping the paths library · PDF code p. 277 · EPUB c66.xhtml · [F24.teamClient](F24.lean#L5975)

```lean
theorem teamClient :
    TeamLink (teamAnd (@TeamBasic V) TeamUndirected)
      TeamComponent
```


## Theorem 66.4 · Released interface.

The component contract holds in every undirected world on V.

Checked inline · 66. Shipping the paths library · PDF code p. 277 · EPUB c66.xhtml · [F24.teamRelease](F24.lean#L5988)

```lean
theorem teamRelease :
    TeamLink (@TeamUndirected V) TeamComponent
```

- Checked inside [F24.teamRelease / supply](F24.lean#L5990) · `: TeamLink (@TeamUndirected V) TeamBasic`
- Checked inside [F24.teamRelease / pair](F24.lean#L5993) · `: TeamLink (@TeamUndirected V) (teamAnd TeamBasic TeamUndirected)`

## Exercise 66.5 · An integration test that should fail.

Consider two Boolean vertices with only the edge from false to true. Disprove the component contract in this world. Why is it insufficient to exhibit a single edge without a reverse edge in a larger graph?

Checked inline · 66. Shipping the paths library · PDF code p. 278 · EPUB c66.xhtml · [F24.teamDirected](F24.lean#L6004)

```lean
theorem teamDirected :
    ¬ TeamComponent (fun a b : Bool => a = false ∧ b = true)
```

- Checked inside [F24.teamDirected / back](F24.lean#L6007) · `:= h.symm (show TeamWalk (fun a b : Bool => a = false ∧ b = true) false true from .next ⟨rfl, rfl⟩ (.stay true))`

## Lemma 67.1 · Successive runs.

For a fixed dictionary and starting point, a run of m steps followed by one of n steps agrees with a run of m plus n steps.

Checked inline · 67. Finding the hidden argument · PDF code p. 280 · EPUB c67.xhtml · [F24.diaOrbitAdd](F24.lean#L6052)

```lean
theorem diaOrbitAdd {X : Type} [s : DiaStep X] (m n : Nat) (x : X) :
    diaOrbit (m + n) x = diaOrbit n (diaOrbit m x)
```


## Example 67.2 · Single ticks.

Using the tick dictionary, n iterations from x return x plus n.

Checked inline · 67. Finding the hidden argument · PDF code p. 281 · EPUB c67.xhtml · [F24.diaTicks](F24.lean#L6064)

```lean
theorem diaTicks (n x : Nat) : @diaOrbit Nat diaTick n x = x + n
```


## Example 67.3 · Batches.

For the batching dictionary, n iterations from x return x plus twice n.

Checked inline · 67. Finding the hidden argument · PDF code p. 281 · EPUB c67.xhtml · [F24.diaBatches](F24.lean#L6075)

```lean
theorem diaBatches (n x : Nat) :
    @diaOrbit Nat diaBatch n x = x + 2 * n
```


## Counterexample 67.4 · Conflicting reports.

The first client returns two for two steps from zero and the second returns four for the same visible arguments.

Checked inline · 67. Finding the hidden argument · PDF code p. 283 · EPUB c67.xhtml · [F24.diaReports](F24.lean#L6110)

```lean
theorem diaReports :
    diaFirstClient 2 0 = 2 ∧ diaSecondClient 2 0 = 4
```


## Exercise 67.5 · A repair at the call site.

Leave both clients unchanged. Show that the first client run for twice as many steps simulates the second for every starting point. Would proving Lemma 67.1 separately in both modules have detected the discrepancy?

Checked inline · 67. Finding the hidden argument · PDF code p. 283 · EPUB c67.xhtml · [F24.diaSimulate](F24.lean#L6120)

```lean
theorem diaSimulate (n x : Nat) :
    diaFirstClient (2 * n) x = diaSecondClient n x
```


## Lemma 68.1 · What each side guarantees.

In every plan, the left step is injective and each right step takes a point strictly above itself.

Checked inline · 68. Two paths to a parent · PDF code p. 286 · EPUB c68.xhtml · [F24.diaSeparate](F24.lean#L6164)

```lean
theorem diaSeparate {X : Type} [LT X] (p : DiaPlan X) :
    (∀ a b, (diaLeftPath p).step a = (diaLeftPath p).step b →
      a = b) ∧ (∀ a, a < (diaRightPath p).step a)
```


## Example 68.2 · Valid fields on incompatible clocks.

The tick operation is injective and batching gives strict progress on natural numbers.

Checked inline · 68. Two paths to a parent · PDF code p. 286 · EPUB c68.xhtml · [F24.diaClockLaws](F24.lean#L6175)

```lean
theorem diaClockLaws :
    (∀ a b, diaTick.step a = diaTick.step b → a = b) ∧
      (∀ a, a < diaBatch.step a)
```


## Counterexample 68.3 · A diamond that does not commute.

The two parent projections of the split plan are unequal.

Checked inline · 68. Two paths to a parent · PDF code p. 287 · EPUB c68.xhtml · [F24.diaMismatch](F24.lean#L6200)

```lean
theorem diaMismatch : diaLeftPath diaSplit ≠ diaRightPath diaSplit
```

- Checked inside [F24.diaMismatch / bad](F24.lean#L6202) · `:= congrArg (fun s : DiaStep Nat => s.step 0) h`

## Exercise 68.4 · What did priority establish?

Identify both selected dictionaries by computation and show that changing the priority changed the selected mathematical operation. Does the first priority ordering imply a theorem that the left path is canonical?

Checked inline · 68. Two paths to a parent · PDF code p. 288 · EPUB c68.xhtml · [F24.diaPriorities](F24.lean#L6239)

```lean
theorem diaPriorities :
    diaPickL = diaLeftPath diaSplit ∧
    diaPickR = diaRightPath diaSplit ∧ diaPickL ≠ diaPickR
```


## Lemma 69.1 · Pointwise agreement.

The two ways of adding one agree at every natural number.

Checked inline · 69. Agreement that needs a proof · PDF code p. 290 · EPUB c69.xhtml · [F24.diaPointwise](F24.lean#L6267)

```lean
theorem diaPointwise (x : Nat) : diaTick.step x = diaOther.step x
```


## Example 69.2 · Why a concrete test passes.

For input five the two steps compute to the same result by reflexivity.

Checked inline · 69. Agreement that needs a proof · PDF code p. 290 · EPUB c69.xhtml · [F24.diaAtFive](F24.lean#L6279)

```lean
theorem diaAtFive : diaTick.step 5 = diaOther.step 5
```


## Lemma 69.3 · Extensionality of the dictionary.

If two stepping dictionaries agree on every point of their carrier, the dictionaries are equal.

Checked inline · 69. Agreement that needs a proof · PDF code p. 291 · EPUB c69.xhtml · [F24.diaExt](F24.lean#L6288)

```lean
theorem diaExt {X : Type} (s t : DiaStep X)
    (h : ∀ x, s.step x = t.step x) : s = t
```


## Proposition 69.4 · A legitimate second parent.

Adding one on the left gives strict progress for every natural number.

Checked inline · 69. Agreement that needs a proof · PDF code p. 291 · EPUB c69.xhtml · [F24.diaOtherGrows](F24.lean#L6306)

```lean
theorem diaOtherGrows (x : Nat) : x < diaOther.step x
```


## Theorem 69.5 · A commuting diamond.

The left and right parent dictionaries of the revised plan are equal.

Checked inline · 69. Agreement that needs a proof · PDF code p. 292 · EPUB c69.xhtml · [F24.diaAlignedEq](F24.lean#L6324)

```lean
theorem diaAlignedEq :
    diaLeftPath diaAligned = diaRightPath diaAligned
```


## Exercise 69.6 · Repairing an orbit proof.

For arbitrary n and x, prove equality of the n step orbits of the two parents in the revised plan. Use one application of equality substitution and no induction on n. Which hypothesis would you export for future clients?

Checked inline · 69. Agreement that needs a proof · PDF code p. 292 · EPUB c69.xhtml · [F24.diaAlignedOrbit](F24.lean#L6334)

```lean
theorem diaAlignedOrbit (n x : Nat) :
    @diaOrbit Nat (diaLeftPath diaAligned) n x =
      @diaOrbit Nat (diaRightPath diaAligned) n x
```


## Lemma 70.1 · The index is unchanged.

Converting a slot along an equality of clocks preserves its underlying natural number.

Checked inline · 70. A client with an indexed result · PDF code p. 294 · EPUB c70.xhtml · [F24.diaMoveVal](F24.lean#L6365)

```lean
theorem diaMoveVal {s t : DiaStep Nat} (h : s = t)
    (n : Nat) (i : diaSlot s n) : (diaMove h n i).val = i.val
```


## Lemma 70.2 · Two migrations.

Given equalities from s to t and from t to u, moving a slot twice agrees with moving it along their composite.

Checked inline · 70. A client with an indexed result · PDF code p. 294 · EPUB c70.xhtml · [F24.diaMoveComp](F24.lean#L6376)

```lean
theorem diaMoveComp {s t u : DiaStep Nat} (h : s = t) (k : t = u)
    (n : Nat) (i : diaSlot s n) :
    diaMove k n (diaMove h n i) = diaMove (h.trans k) n i
```


## Proposition 70.3 · No information loss.

Moving a slot along a clock equality and then along its reverse returns the original slot.

Checked inline · 70. A client with an indexed result · PDF code p. 295 · EPUB c70.xhtml · [F24.diaMoveBack](F24.lean#L6389)

```lean
theorem diaMoveBack {s t : DiaStep Nat} (h : s = t)
    (n : Nat) (i : diaSlot s n) :
    diaMove h.symm n (diaMove h n i) = i
```


## Theorem 70.4 · Naturality of the current slot.

Given equal clocks and a proof of growth for each, conversion of the first current slot equals the second current slot at every counter.

Checked inline · 70. A client with an indexed result · PDF code p. 295 · EPUB c70.xhtml · [F24.diaCurrentSquare](F24.lean#L6410)

```lean
theorem diaCurrentSquare {s t : DiaStep Nat} (h : s = t)
    (a : ∀ x, x < s.step x) (b : ∀ x, x < t.step x) (n : Nat) :
    diaMove h n (diaCurrent s a n) = diaCurrent t b n
```


## Exercise 70.5 · A client specific bridge.

A maintainer proposes replacing every occurrence of the clock by the new one in every theorem. Instead, give a conversion for just the slots of the aligned plan and show that a moved slot is uniquely determined by its old numerical value. Which direction of the dictionary equality is needed?

Checked inline · 70. A client with an indexed result · PDF code p. 296 · EPUB c70.xhtml · [F24.diaBridge](F24.lean#L6422)

```lean
theorem diaBridge (n : Nat) (i : diaSlot (diaLeftPath diaAligned) n)
    (j : diaSlot (diaRightPath diaAligned) n) :
    j = diaMove diaAlignedEq n i ↔ j.val = i.val
```


## Theorem 71.1 · Agreement by construction.

For every shared configuration, the two parent projections of its views are equal by reflexivity, even with the configuration left as a variable.

Checked inline · 71. Sharing the data of a hierarchy · PDF code p. 298 · EPUB c71.xhtml · [F24.diaByConstruction](F24.lean#L6470)

```lean
theorem diaByConstruction {X : Type} [LT X] (s : DiaShared X) :
    diaLeftPath (diaViews s) = diaRightPath (diaViews s)
```


## Example 71.2 · The conversion disappears.

For a shared natural number clock, every slot obtained via the left view can be returned unchanged as a slot of the right view, with its numerical value preserved.

Checked inline · 71. Sharing the data of a hierarchy · PDF code p. 298 · EPUB c71.xhtml · [F24.diaDirectSlot](F24.lean#L6480)

```lean
theorem diaDirectSlot (s : DiaShared Nat) (n : Nat)
    (i : diaSlot (diaLeftPath (diaViews s)) n) :
    ∃ j : diaSlot (diaRightPath (diaViews s)) n, j.val = i.val
```


## Proposition 71.3 · Compatibility on both branches.

The parent of the upgraded class equals the old left parent and the old right parent.

Checked inline · 71. Sharing the data of a hierarchy · PDF code p. 299 · EPUB c71.xhtml · [F24.diaOldParents](F24.lean#L6508)

```lean
theorem diaOldParents {X : Type} [LT X] (p : DiaPlan X)
    (h : diaLeftPath p = diaRightPath p) :
    (diaUpgrade p h).toDiaStep = diaLeftPath p ∧
    (diaUpgrade p h).toDiaStep = diaRightPath p
```


## Exercise 71.4 · Does the adapter depend on the proof?

If two maintainers supply different proofs of compatibility for the same plan, compare the full shared records returned by the adapter. Can reflexivity settle this question?

Checked inline · 71. Sharing the data of a hierarchy · PDF code p. 300 · EPUB c71.xhtml · [F24.diaProofChoice](F24.lean#L6520)

```lean
theorem diaProofChoice {X : Type} [LT X] (p : DiaPlan X)
    (h k : diaLeftPath p = diaRightPath p) :
    diaUpgrade p h = diaUpgrade p k
```


## Theorem 71.5 · Characterizing the tick.

If a shared natural number clock takes each point to a value at most every strictly larger point, its parent dictionary equals the ordinary tick.

Checked inline · 71. Sharing the data of a hierarchy · PDF code p. 300 · EPUB c71.xhtml · [F24.diaLeastTick](F24.lean#L6535)

```lean
theorem diaLeastTick (s : DiaShared Nat)
    (least : ∀ x y, x < y → s.step x ≤ y) :
    s.toDiaStep = diaTick
```

- Checked inside [F24.diaLeastTick / lo](F24.lean#L6540) · `:= s.grow x`
- Checked inside [F24.diaLeastTick / hi](F24.lean#L6541) · `:= least x (x + 1) (Nat.lt_succ_self x)`

## Exercise 71.6 · Testing the redesign.

Upgrade the aligned plan and prove that its orbit agrees at every input with the old right orbit. Which piece of the proof would be missing for the split plan?

Checked inline · 71. Sharing the data of a hierarchy · PDF code p. 301 · EPUB c71.xhtml · [F24.diaUpgradeOrbit](F24.lean#L6551)

```lean
theorem diaUpgradeOrbit (n x : Nat) :
    @diaOrbit Nat (diaUpgrade diaAligned diaAlignedEq).toDiaStep n x =
      @diaOrbit Nat (diaRightPath diaAligned) n x
```


## Lemma 72.1 · Reading a write.

Reading the key just written returns the new value.

Checked inline · 72. The simplifier as a public interface · PDF code p. 303 · EPUB c72.xhtml · [F24.simpLabHit](F24.lean#L6588)

```lean
theorem simpLabHit (t : Nat → A) (k : Nat) (a : A) :
    simpLabPut t k a k = a
```


## Lemma 72.2 · Passing an unrelated write.

Reading key i after a write at a different key k returns the old value at i.

Checked inline · 72. The simplifier as a public interface · PDF code p. 303 · EPUB c72.xhtml · [F24.simpLabMiss](F24.lean#L6599)

```lean
theorem simpLabMiss (t : Nat → A) (k i : Nat) (a : A)
    (h : i ≠ k) : simpLabPut t k a i = t i
```


## Example 72.3 · Querying a previous version.

Write a at i, then b at k. If i differs from k, reading i returns a.

Checked inline · 72. The simplifier as a public interface · PDF code p. 304 · EPUB c72.xhtml · [F24.simpLabReadBack](F24.lean#L6614)

```lean
theorem simpLabReadBack (t : Nat → A) (i k : Nat) (a b : A)
    (h : i ≠ k) :
    simpLabPut (simpLabPut t i a) k b i = a
```


## Exercise 72.4 · Facing the wrong way.

Suppose the caller supplies k different from i. Prove the same conclusion with a rewrite script that explicitly supplies the evidence for crossing the outer write. Identify where a missing premise would leave the proof.

Checked inline · 72. The simplifier as a public interface · PDF code p. 304 · EPUB c72.xhtml · [F24.simpLabReadRev](F24.lean#L6625)

```lean
theorem simpLabReadRev (t : Nat → A) (i k : Nat) (a b : A)
    (h : k ≠ i) :
    simpLabPut (simpLabPut t i a) k b i = a
```


## Counterexample 72.5 · A necessary premise.

Give a total table and two writes at possibly coincident keys for which the answer of the first write is lost.

Checked inline · 72. The simplifier as a public interface · PDF code p. 305 · EPUB c72.xhtml · [F24.simpLabClash](F24.lean#L6636)

```lean
theorem simpLabClash :
    simpLabPut (simpLabPut (fun _ => 0) 3 1) 3 2 3 ≠ 1
```


## Theorem 73.1 · The outer write wins.

Writing a then b at the same key k gives the same table as writing b alone at k.

Checked inline · 73. Choosing a direction for table laws · PDF code p. 306 · EPUB c73.xhtml · [F24.simpLabShadow](F24.lean#L6659)

```lean
theorem simpLabShadow (t : Nat → A) (k : Nat) (a b : A) :
    simpLabPut (simpLabPut t k a) k b = simpLabPut t k b
```


## Proposition 73.2 · Writing the existing value.

Storing the current answer at its own key leaves the whole table unchanged.

Checked inline · 73. Choosing a direction for table laws · PDF code p. 307 · EPUB c73.xhtml · [F24.simpLabSelf](F24.lean#L6674)

```lean
theorem simpLabSelf (t : Nat → A) (k : Nat) :
    simpLabPut t k (t k) = t
```


## Theorem 73.3 · Independent writes commute.

Two writes at distinct keys i and j may be performed in either order without affecting the final table.

Checked inline · 73. Choosing a direction for table laws · PDF code p. 307 · EPUB c73.xhtml · [F24.simpLabSwap](F24.lean#L6690)

```lean
theorem simpLabSwap (t : Nat → A) (i j : Nat) (a b : A)
    (d : i ≠ j) :
    simpLabPut (simpLabPut t i a) j b =
      simpLabPut (simpLabPut t j b) i a
```


## Example 73.4 · A scoped policy.

Store the old answer at i. Then write a and b successively at j. The resulting table equals the original table updated only at j with b, even when i and j coincide.

Checked inline · 73. Choosing a direction for table laws · PDF code p. 308 · EPUB c73.xhtml · [F24.simpLabScoped](F24.lean#L6721)

```lean
theorem simpLabScoped (t : Nat → A) (i j : Nat) (a b : A) :
    simpLabPut (simpLabPut (simpLabPut t i (t i)) j a) j b =
      simpLabPut t j b
```


## Exercise 73.5 · Exposing a buried write.

Write a at i, b at j and c at i, with i and j distinct. Remove the first write while leaving the last two in their original order. Use just one swap.

Checked inline · 73. Choosing a direction for table laws · PDF code p. 309 · EPUB c73.xhtml · [F24.simpLabBuried](F24.lean#L6734)

```lean
theorem simpLabBuried (t : Nat → A) (i j : Nat) (a b c : A)
    (d : i ≠ j) :
    simpLabPut (simpLabPut (simpLabPut t i a) j b) i c =
      simpLabPut (simpLabPut t j b) i c
```


## Example 74.1 · The first overlap.

From the history c, b, a, one path deletes b and then a. Another deletes a and then b. Give reductions for both paths, exhibiting their intervening lists and their common target.

Checked inline · 74. Do overlapping rewrites agree? · PDF code p. 311 · EPUB c74.xhtml · [F24.simpLabPeak](F24.lean#L6774)

```lean
theorem simpLabPeak (a b c : A) :
    (SimpLabRed [c, b, a] [c, a] ∧ SimpLabRed [c, a] [c]) ∧
    (SimpLabRed [c, b, a] [c, b] ∧ SimpLabRed [c, b] [c])
```


## Lemma 74.2 · Invariance.

If u reduces to v then their canonical histories are literally equal.

Checked inline · 74. Do overlapping rewrites agree? · PDF code p. 312 · EPUB c74.xhtml · [F24.simpLabInvariant](F24.lean#L6790)

```lean
theorem simpLabInvariant {u v : List A} (h : SimpLabRed u v) :
    simpLabCanon u = simpLabCanon v
```


## Lemma 74.3 · Reachability.

Every history reduces to its canonical history.

Checked inline · 74. Do overlapping rewrites agree? · PDF code p. 313 · EPUB c74.xhtml · [F24.simpLabReach](F24.lean#L6804)

```lean
theorem simpLabReach (u : List A) :
    SimpLabRed u (simpLabCanon u)
```


## Theorem 74.4 · Confluence for one key.

If u reduces to v and to w, some list z can be reached by reduction from both v and w.

Checked inline · 74. Do overlapping rewrites agree? · PDF code p. 313 · EPUB c74.xhtml · [F24.simpLabConfluent](F24.lean#L6820)

```lean
theorem simpLabConfluent {u v w : List A}
    (p : SimpLabRed u v) (q : SimpLabRed u w) :
    ∃ z, SimpLabRed v z ∧ SimpLabRed w z
```


## Exercise 74.5 · Auditing an extra rule.

A proposed rule removes the newest of two adjacent writes. Show that it cannot in general be expressed by our existing reductions.

Checked inline · 74. Do overlapping rewrites agree? · PDF code p. 314 · EPUB c74.xhtml · [F24.simpLabWrongWay](F24.lean#L6835)

```lean
theorem simpLabWrongWay : ¬ SimpLabRed [0, 1] [1]
```


## Example 75.1 · Naming a troublesome step.

After writing a at i and b at a different key j, an arbitrary observation f of the answer at i is f a. Isolate the fact that removes only the outer write.

Checked inline · 75. Repairing a failing simp proof · PDF code p. 316 · EPUB c75.xhtml · [F24.simpLabObserve](F24.lean#L6859)

```lean
theorem simpLabObserve {B : Type} (f : A → B) (t : Nat → A)
    (i j : Nat) (a b : A) (d : i ≠ j) :
    f (simpLabPut (simpLabPut t i a) j b i) = f a
```

- Checked inside [F24.simpLabObserve / cross](F24.lean#L6862) · `: simpLabPut (simpLabPut t i a) j b i = simpLabPut t i a i`

## Proposition 75.2 · Repair at the hypothesis.

Suppose a client already knows that every query to a table after two writes at k satisfies a predicate P. Derive that P holds on the latest value.

Checked inline · 75. Repairing a failing simp proof · PDF code p. 316 · EPUB c75.xhtml · [F24.simpLabAt](F24.lean#L6875)

```lean
theorem simpLabAt (t : Nat → A) (k : Nat) (a b : A)
    (P : A → Prop)
    (h : ∀ i, P (simpLabPut (simpLabPut t k a) k b i)) :
    P b
```

- Checked inside [F24.simpLabAt / hk](F24.lean#L6879) · `:= h k`

## Example 75.3 · Adapting an existing result.

Let P be any predicate on tables. If P holds after a single write of b at k, it also holds after writing a at k immediately before that write of b.

Checked inline · 75. Repairing a failing simp proof · PDF code p. 317 · EPUB c75.xhtml · [F24.simpLabAdapt](F24.lean#L6893)

```lean
theorem simpLabAdapt (t : Nat → A) (k : Nat) (a b : A)
    (P : (Nat → A) → Prop) (h : P (simpLabPut t k b)) :
    P (simpLabPut (simpLabPut t k a) k b)
```


## Exercise 75.4 · When the correct answer is conditional.

A caller asks for the result of reading key i after writing at keys j and k, with no facts about those keys. Give a formula that covers all cases. Explain why it might be wiser to keep this formula for explicit use.

Checked inline · 75. Repairing a failing simp proof · PDF code p. 318 · EPUB c75.xhtml · [F24.simpLabBranches](F24.lean#L6904)

```lean
theorem simpLabBranches (t : Nat → A) (i j k : Nat) (a b : A) :
    simpLabPut (simpLabPut t j a) k b i =
      if i = k then b else if i = j then a else t i
```


## Exercise 75.5 · Returning to the narrow interface.

Prove the answer is the original t i when neither key matches. Avoid unfolding the table and avoid case splits.

Checked inline · 75. Repairing a failing simp proof · PDF code p. 318 · EPUB c75.xhtml · [F24.simpLabPass](F24.lean#L6915)

```lean
theorem simpLabPass (t : Nat → A) (i j k : Nat) (a b : A)
    (ij : i ≠ j) (ik : i ≠ k) :
    simpLabPut (simpLabPut t j a) k b i = t i
```


## Theorem 76.1 · A bridge for all histories.

The lookup function of any edit history is equal to the table reconstructed from that history and the same base.

Checked inline · 76. Refactoring behind the lookup laws · PDF code p. 320 · EPUB c76.xhtml · [F24.simpLabBridge](F24.lean#L6949)

```lean
theorem simpLabBridge (base : Nat → A) (xs : SimpLabLog A) :
    simpLabFind base xs = simpLabBuild base xs
```


## Corollary 76.2 · The migrated hit.

Looking up k in a history with newest edit at k returns the newest value.

Checked inline · 76. Refactoring behind the lookup laws · PDF code p. 320 · EPUB c76.xhtml · [F24.simpLabLogHit](F24.lean#L6965)

```lean
theorem simpLabLogHit (base : Nat → A) (xs : SimpLabLog A)
    (k : Nat) (a : A) :
    simpLabFind base ((k, a) :: xs) k = a
```


## Corollary 76.3 · The migrated miss.

For i different from k, looking up i after adjoining a new edit at k gives the result of looking up i in the previous history.

Checked inline · 76. Refactoring behind the lookup laws · PDF code p. 321 · EPUB c76.xhtml · [F24.simpLabLogMiss](F24.lean#L6976)

```lean
theorem simpLabLogMiss (base : Nat → A) (xs : SimpLabLog A)
    (k i : Nat) (a : A) (h : i ≠ k) :
    simpLabFind base ((k, a) :: xs) i = simpLabFind base xs i
```


## Proposition 76.4 · Observational shadowing.

When the two newest writes have the same key, removing the older of these two gives precisely the same lookup function.

Checked inline · 76. Refactoring behind the lookup laws · PDF code p. 321 · EPUB c76.xhtml · [F24.simpLabLogShadow](F24.lean#L6990)

```lean
theorem simpLabLogShadow (base : Nat → A) (xs : SimpLabLog A)
    (k : Nat) (a b : A) :
    simpLabFind base ((k, b) :: (k, a) :: xs) =
      simpLabFind base ((k, b) :: xs)
```


## Counterexample 76.5 · The audit observer.

The histories compared in the preceding proposition are unequal as lists, even if the two recorded values are equal.

Checked inline · 76. Refactoring behind the lookup laws · PDF code p. 322 · EPUB c76.xhtml · [F24.simpLabLogDifferent](F24.lean#L7003)

```lean
theorem simpLabLogDifferent (xs : SimpLabLog A)
    (k : Nat) (a b : A) :
    (k, b) :: (k, a) :: xs ≠ (k, b) :: xs
```

- Checked inside [F24.simpLabLogDifferent / e](F24.lean#L7007) · `:= congrArg List.length h`

## Exercise 76.6 · A downstream migration test.

Recreate Example 72.3 for a client holding a base and a history. Give a short simplification proof referencing only the new lookup interface. Keep the old representation out of the statement and the proof script.

Checked inline · 76. Refactoring behind the lookup laws · PDF code p. 322 · EPUB c76.xhtml · [F24.simpLabMigrated](F24.lean#L7017)

```lean
theorem simpLabMigrated (base : Nat → A) (xs : SimpLabLog A)
    (i j : Nat) (a b : A) (d : i ≠ j) :
    simpLabFind base ((j, b) :: (i, a) :: xs) i = a
```


## Lemma 77.1 · Equality through the interface.

Two new records are equal when their outputs agree at every input.

Checked inline · 77. A composition convention changes · PDF code p. 324 · EPUB c77.xhtml · [F24.portExt](F24.lean#L7062)

```lean
theorem portExt {f g : PortNew X} (h : ∀ x, f.run x = g.run x) :
    f = g
```


## Proposition 77.2 · Associativity survives.

Each of the two products is associative on its own record type.

Checked inline · 77. A composition convention changes · PDF code p. 325 · EPUB c77.xhtml · [F24.portAssoc](F24.lean#L7076)

```lean
theorem portAssoc (f g h : PortOld X) (a b c : PortNew X) :
    portThen (portThen f g) h = portThen f (portThen g h) ∧
    portComp (portComp a b) c = portComp a (portComp b c)
```


## Example 77.3 · Pinning the order.

On input three the old product of advance and double yields eight. Their new product, formed by putting the same functions in the same argument slots, yields seven.

Checked inline · 77. A composition convention changes · PDF code p. 326 · EPUB c77.xhtml · [F24.portFixture](F24.lean#L7096)

```lean
theorem portFixture :
    (portThen portAdvance portDouble).run 3 = 8 ∧
    (portComp ⟨portAdvance.run⟩ ⟨portDouble.run⟩).run 3 = 7
```


## Exercise 77.4 · How lucky was the test?

Prove that the same pair separates the two conventions at every natural input. Determine the exact gap between the two answers.

Checked inline · 77. A composition convention changes · PDF code p. 326 · EPUB c77.xhtml · [F24.portGap](F24.lean#L7107)

```lean
theorem portGap (n : Nat) :
    (portThen portAdvance portDouble).run n =
      (portComp ⟨portAdvance.run⟩ ⟨portDouble.run⟩).run n + 1
```


## Lemma 78.1 · Round trips.

Downgrading an upgraded old record returns it, and upgrading a downgraded new record returns it.

Checked inline · 78. An adapter for old clients · PDF code p. 328 · EPUB c78.xhtml · [F24.portRound](F24.lean#L7139)

```lean
theorem portRound (f : PortOld X) (a : PortNew X) :
    portDown (portUp f) = f ∧ portUp (portDown a) = a
```


## Theorem 78.2 · Reversal law.

Upgrading the old product of f and g gives the new product of upgraded g and upgraded f in that order.

Checked inline · 78. An adapter for old clients · PDF code p. 328 · EPUB c78.xhtml · [F24.portReverse](F24.lean#L7149)

```lean
theorem portReverse (f g : PortOld X) :
    portUp (portThen f g) = portComp (portUp g) (portUp f)
```


## Proposition 78.3 · Replacing a call site.

For any old records f and g the adapter returns exactly the original product. Consequently any client taking that record as its argument gives the same output.

Checked inline · 78. An adapter for old clients · PDF code p. 329 · EPUB c78.xhtml · [F24.portSubstitute](F24.lean#L7170)

```lean
theorem portSubstitute {Y : Type} (client : PortOld X → Y)
    (f g : PortOld X) :
    portCompat f g = portThen f g ∧
      client (portCompat f g) = client (portThen f g)
```

- Checked inside [F24.portSubstitute / eq](F24.lean#L7174) · `: portCompat f g = portThen f g`

## Exercise 78.4 · An impossible pair of promises.

On the natural numbers rule out any translation from old to new records which both preserves all outputs and takes every old product to the new product in the same argument order.

Checked inline · 78. An adapter for old clients · PDF code p. 330 · EPUB c78.xhtml · [F24.portImpossible](F24.lean#L7190)

```lean
theorem portImpossible :
    ¬ ∃ u : PortOld Nat → PortNew Nat,
      (∀ f x, (u f).run x = f.run x) ∧
      ∀ f g, u (portThen f g) = portComp (u f) (u g)
```

- Checked inside [F24.portImpossible / fixed](F24.lean#L7195) · `: ∀ f, u f = portUp f`
- Checked inside [F24.portImpossible / eq](F24.lean#L7196) · `:= law portAdvance portDouble`
- Checked inside [F24.portImpossible / bad](F24.lean#L7198) · `: (8 : Nat) = 7`

## Theorem 79.1 · The direct port.

On every old list the direct port returns the upgrade of the original fold.

Checked inline · 79. Porting a client that stores lists · PDF code p. 332 · EPUB c79.xhtml · [F24.portDirectLaw](F24.lean#L7234)

```lean
theorem portDirectLaw (fs : List (PortOld X)) :
    portDirect fs = portUp (portOldFold fs)
```


## Lemma 79.2 · Cutting a product.

The product of a concatenation of two new lists is the new composition of the two individual products, in list order.

Checked inline · 79. Porting a client that stores lists · PDF code p. 333 · EPUB c79.xhtml · [F24.portProductAppend](F24.lean#L7251)

```lean
theorem portProductAppend (as bs : List (PortNew X)) :
    portProduct (as ++ bs) =
      portComp (portProduct as) (portProduct bs)
```


## Proposition 79.3 · Reversing at the boundary.

Upgrading every entry, reversing the resulting list and using the new evaluator gives exactly the direct port.

Checked inline · 79. Porting a client that stores lists · PDF code p. 333 · EPUB c79.xhtml · [F24.portConvert](F24.lean#L7266)

```lean
theorem portConvert (fs : List (PortOld X)) :
    portProduct (fs.map portUp).reverse = portDirect fs
```


## Corollary 79.4 · A promise to the file owner.

Evaluating the converted list at any x returns the value of the old fold at x.

Checked inline · 79. Porting a client that stores lists · PDF code p. 334 · EPUB c79.xhtml · [F24.portSaved](F24.lean#L7280)

```lean
theorem portSaved (fs : List (PortOld X)) (x : X) :
    (portProduct (fs.map portUp).reverse).run x =
      (portOldFold fs).run x
```


## Exercise 79.5 · A redundant repair.

An importer reverses the old list before passing it to the direct port. Use the two operations from Chapter 77 to find a saved list and an input where this returns a wrong answer. Identify which reasoning step would have justified the reversal for the other evaluator.

Checked inline · 79. Porting a client that stores lists · PDF code p. 334 · EPUB c79.xhtml · [F24.portTwice](F24.lean#L7294)

```lean
theorem portTwice :
    let fs := [portAdvance, portDouble]
    (portOldFold fs).run 3 = 8 ∧
      (portDirect fs.reverse).run 3 = 7
```


## Theorem 80.1 · Criterion for an unchanged call.

The new product in the original argument slots agrees with the upgraded old product if and only if the two underlying functions commute at every input.

Checked inline · 80. When every regression test passes · PDF code p. 336 · EPUB c80.xhtml · [F24.portCommute](F24.lean#L7318)

```lean
theorem portCommute (f g : PortOld X) :
    portComp (portUp f) (portUp g) = portUp (portThen f g) ↔
      ∀ x, f.run (g.run x) = g.run (f.run x)
```


## Lemma 80.2 · Splitting an iterate.

Applying m steps of f followed by n steps has the same effect as applying the iterate indexed by m plus n.

Checked inline · 80. When every regression test passes · PDF code p. 337 · EPUB c80.xhtml · [F24.portSplit](F24.lean#L7343)

```lean
theorem portSplit (f : PortOld X) (m n : Nat) (x : X) :
    (portIter f n).run ((portIter f m).run x) =
      (portIter f (m + n)).run x
```


## Proposition 80.3 · An entire family of insensitive tests.

At every pair of powers of one transition, the migration with unchanged argument slots agrees with the correct upgrade.

Checked inline · 80. When every regression test passes · PDF code p. 337 · EPUB c80.xhtml · [F24.portPowers](F24.lean#L7360)

```lean
theorem portPowers (f : PortOld X) (m n : Nat) :
    portComp (portUp (portIter f m)) (portUp (portIter f n)) =
      portUp (portThen (portIter f m) (portIter f n))
```


## Exercise 80.4 · One accidental equality.

Exhibit two transformations of the natural numbers that commute when evaluated at zero and fail to commute when evaluated at one. Show that the proposed migration with unchanged slots fails on their records.

Checked inline · 80. When every regression test passes · PDF code p. 338 · EPUB c80.xhtml · [F24.portAccident](F24.lean#L7377)

```lean
theorem portAccident :
    let f : PortOld Nat := ⟨fun x => x * x⟩
    let g := portDouble
    f.run (g.run 0) = g.run (f.run 0) ∧
      f.run (g.run 1) ≠ g.run (f.run 1) ∧
      portComp (portUp f) (portUp g) ≠ portUp (portThen f g)
```

- Checked inside [F24.portAccident / diff](F24.lean#L7384) · `: f.run (g.run 1) ≠ g.run (f.run 1)`

## Example 81.1 · Reading the tags.

Start with an old advance. After it execute a new composition having double on the left and another old advance on the right. At input three the result is ten. Replacing just the inner composition by a sequence would give nine.

Checked inline · 81. Removing the adapter · PDF code p. 340 · EPUB c81.xhtml · [F24.portTags](F24.lean#L7422)

```lean
theorem portTags :
    let a := PortTree.old portAdvance
    let d := PortTree.fresh (portUp portDouble)
    portTreeRun (.seq a (.comp d a)) 3 = 10 ∧
      portTreeRun (.seq a (.seq d a)) 3 = 9
```


## Theorem 81.2 · Correct order at every depth.

On any initial state the new product of the flattened tree gives the original mixed evaluation.

Checked inline · 81. Removing the adapter · PDF code p. 341 · EPUB c81.xhtml · [F24.portFlatLaw](F24.lean#L7449)

```lean
theorem portFlatLaw (t : PortTree X) (x : X) :
    (portProduct (portFlat t)).run x = portTreeRun t x
```


## Lemma 81.3 · Suffix invariant.

Importing t into a list tail gives the flattened list of t followed by tail.

Checked inline · 81. Removing the adapter · PDF code p. 343 · EPUB c81.xhtml · [F24.portSuffix](F24.lean#L7485)

```lean
theorem portSuffix (t : PortTree X) (tail : List (PortNew X)) :
    portInto t tail = portFlat t ++ tail
```


## Corollary 81.4 · The cutover.

The new product evaluator running the accumulator import with empty suffix agrees with the original mixed evaluator as a function.

Checked inline · 81. Removing the adapter · PDF code p. 343 · EPUB c81.xhtml · [F24.portCutover](F24.lean#L7501)

```lean
theorem portCutover (t : PortTree X) :
    (portProduct (portInto t [])).run = portTreeRun t
```


## Exercise 81.5 · Simulating a rolling upgrade.

An already converted block is stored as a new list bs. The scheduler wants to run that block first and then a still mixed tree t. Show that one call to the accumulator importer with bs as its suffix gives a correct new list for this task. Which block would execute first if the two lists were accidentally exchanged in the flattened output?

Checked inline · 81. Removing the adapter · PDF code p. 344 · EPUB c81.xhtml · [F24.portRolling](F24.lean#L7512)

```lean
theorem portRolling (t : PortTree X) (bs : List (PortNew X))
    (x : X) :
    (portProduct (portInto t bs)).run x =
      portTreeRun t ((portProduct bs).run x)
```


## Lemma 82.1 · A public right unit.

Adding zero on the right in C leaves any vector unchanged.

Checked inline · 82. A contract for homology · PDF code p. 347 · EPUB c82.xhtml · [F24.diffRight](F24.lean#L7565)

```lean
theorem diffRight (x : X) : C.add x C.z = x
```


## Lemma 82.2 · Removing the middle.

The sum of x plus y and y plus t equals x plus t.

Checked inline · 82. A contract for homology · PDF code p. 347 · EPUB c82.xhtml · [F24.diffMiddle](F24.lean#L7574)

```lean
theorem diffMiddle (x y t : X) :
    C.add (C.add x y) (C.add y t) = C.add x t
```


## Exercise 82.3 · Recovering zero.

Let a function f from C to another space B preserve sums. Derive its zero law without using either differential.

Checked inline · 82. A contract for homology · PDF code p. 348 · EPUB c82.xhtml · [F24.diffZero](F24.lean#L7588)

```lean
theorem diffZero (B : Diff Y) (f : X → Y)
    (law : ∀ x y, f (C.add x y) = B.add (f x) (f y)) :
    f C.z = B.z
```


## Corollary 82.4 · Zero for the differential.

The zero law of the differential has a proof using only the additive laws and its preservation of sums.

Checked inline · 82. A contract for homology · PDF code p. 348 · EPUB c82.xhtml · [F24.diffZeroAgain](F24.lean#L7602)

```lean
theorem diffZeroAgain : C.d C.z = C.z :=
  diffZero C C C.d C.linear
```


## Lemma 83.1 · The zero difference.

Each cycle is homologous to itself.

Checked inline · 83. Building the quotient once · PDF code p. 349 · EPUB c83.xhtml · [F24.homRefl](F24.lean#L7627)

```lean
theorem homRefl (x : Cyc C) : homologous C x x
```


## Exercise 83.2 · Turn a comparison around.

Given a witness of homology from x to y, produce one from y to x. Which field removes the need to negate the witness?

Checked inline · 83. Building the quotient once · PDF code p. 350 · EPUB c83.xhtml · [F24.homSymm](F24.lean#L7636)

```lean
theorem homSymm (x y : Cyc C) (h : homologous C x y) :
    homologous C y x
```


## Theorem 83.3 · Composition of witnesses.

If x is homologous to y and y to t, then x is homologous to t.

Checked inline · 83. Building the quotient once · PDF code p. 350 · EPUB c83.xhtml · [F24.homTrans](F24.lean#L7647)

```lean
theorem homTrans (x y t : Cyc C)
    (h : homologous C x y) (k : homologous C y t) :
    homologous C x t
```


## Theorem 83.4 · Testing equality of classes.

The classes of x and y are equal precisely when their sum is a boundary.

Checked inline · 83. Building the quotient once · PDF code p. 351 · EPUB c83.xhtml · [F24.clsEq](F24.lean#L7676)

```lean
theorem clsEq (x y : Cyc C) : cls C x = cls C y ↔ homologous C x y :=
  ⟨Quotient.exact, fun h => Quotient.sound (s := homSetoid C) h⟩
```


## Corollary 83.5 · Boundaries vanish.

The class of the boundary of any vector is the class of the zero cycle.

Checked inline · 83. Building the quotient once · PDF code p. 351 · EPUB c83.xhtml · [F24.clsBoundary](F24.lean#L7685)

```lean
theorem clsBoundary (x : X) :
    cls C (bdry C x) = cls C ⟨C.z, C.dz⟩
```


## Lemma 84.1 · Images of cycles.

The image of a cycle under a chain map has zero differential.

Checked inline · 84. The induced map as a stable interface · PDF code p. 353 · EPUB c84.xhtml · [F24.cycleImage](F24.lean#L7710)

```lean
theorem cycleImage (f : Chain C B) (x : Cyc C) :
    B.d (f.act x.val) = B.z
```


## Lemma 84.2 · Images of witnesses.

The induced function on cycles preserves homology of representatives.

Checked inline · 84. The induced map as a stable interface · PDF code p. 353 · EPUB c84.xhtml · [F24.witnessImage](F24.lean#L7727)

```lean
theorem witnessImage (f : Chain C B) (x y : Cyc C)
    (h : homologous C x y) :
    homologous B (onCycles f x) (onCycles f y)
```


## Theorem 84.3 · Computation on a representative.

The induced map applied to the class of x gives the class of the cycle obtained by applying f to x.

Checked inline · 84. The induced map as a stable interface · PDF code p. 354 · EPUB c84.xhtml · [F24.onHCls](F24.lean#L7751)

```lean
theorem onHCls (f : Chain C B) (x : Cyc C) :
    onH f (cls C x) = cls B (onCycles f x)
```


## Exercise 84.4 · Uniqueness for a migration.

Suppose an alternative function on homology satisfies the computation theorem for every cycle. Prove that it is equal to onH f.

Checked inline · 84. The induced map as a stable interface · PDF code p. 354 · EPUB c84.xhtml · [F24.onHUnique](F24.lean#L7761)

```lean
theorem onHUnique (f : Chain C B) (g : HSpace C → HSpace B)
    (law : ∀ x, g (cls C x) = cls B (onCycles f x)) :
    g = onH f
```


## Lemma 85.1 · Cycle composition.

On cycles, the composite acts by applying the two cycle functions successively.

Checked inline · 85. Laws at the point of use · PDF code p. 356 · EPUB c85.xhtml · [F24.onCyclesComp](F24.lean#L7795)

```lean
theorem onCyclesComp (f : Chain C B) (g : Chain B E) (x : Cyc C) :
    onCycles (followed f g) x = onCycles g (onCycles f x)
```


## Theorem 85.2 · The composite on homology.

For every class a, applying the map induced by followed f g to a gives the same class as applying the two induced maps in sequence.

Checked inline · 85. Laws at the point of use · PDF code p. 356 · EPUB c85.xhtml · [F24.onHComp](F24.lean#L7806)

```lean
theorem onHComp (f : Chain C B) (g : Chain B E) (a : HSpace C) :
    onH (followed f g) a = onH g (onH f a)
```


## Exercise 85.3 · Identity without quotient induction.

Prove that the map induced by the identity is the identity function. Use uniqueness of descent to avoid a fresh induction.

Checked inline · 85. Laws at the point of use · PDF code p. 357 · EPUB c85.xhtml · [F24.onHId](F24.lean#L7819)

```lean
theorem onHId (C : Diff X) : onH (chainId C) = id
```


## Corollary 85.4 · Commutativity on a generating family.

Suppose that g applied to f agrees with h on the underlying vectors of all cycles. Then the route through the two induced maps agrees on every class with the direct induced map.

Checked inline · 85. Laws at the point of use · PDF code p. 357 · EPUB c85.xhtml · [F24.onHSquare](F24.lean#L7832)

```lean
theorem onHSquare (f : Chain C B) (g : Chain B E) (h : Chain C E)
    (law : ∀ x : Cyc C, g.act (f.act x.val) = h.act x.val)
    (a : HSpace C) : onH g (onH f a) = onH h a
```

- Checked inside [F24.onHSquare / eq](F24.lean#L7836) · `: onH (followed f g) = onH h`

## Lemma 86.1 · Witness at a cycle.

Assume the homotopy equation and that s sends zero to zero. The two image cycles of any cycle x are homologous.

Checked inline · 86. A comparison up to homotopy · PDF code p. 359 · EPUB c86.xhtml · [F24.deformCycle](F24.lean#L7865)

```lean
theorem deformCycle (f g : Chain C B) (s : X → Y)
    (zero : s C.z = B.z)
    (law : ∀ x, B.add (f.act x) (g.act x) =
      B.add (B.d (s x)) (s (C.d x))) (x : Cyc C) :
    homologous B (onCycles f x) (onCycles g x)
```


## Theorem 86.2 · Homotopy invariance.

Two chain maps joined by a deformation induce equal functions on homology.

Checked inline · 86. A comparison up to homotopy · PDF code p. 359 · EPUB c86.xhtml · [F24.invariantH](F24.lean#L7880)

```lean
theorem invariantH (f g : Chain C B) (h : Deform f g) :
    onH f = onH g
```


## Corollary 86.3 · A round trip.

A deformation from followed f g to the identity on C makes the map induced by g a left inverse to that induced by f.

Checked inline · 86. A comparison up to homotopy · PDF code p. 360 · EPUB c86.xhtml · [F24.recoverClass](F24.lean#L7898)

```lean
theorem recoverClass (f : Chain C B) (g : Chain B C)
    (h : Deform (followed f g) (chainId C)) :
    Function.LeftInverse (onH g) (onH f)
```


## Exercise 86.4 · Detecting loss.

Under the assumptions of the round trip, show that equality of compressed classes implies equality of the originals. Give the proof by an explicit chain of equalities.

Checked inline · 86. A comparison up to homotopy · PDF code p. 360 · EPUB c86.xhtml · [F24.noLoss](F24.lean#L7911)

```lean
theorem noLoss (f : Chain C B) (g : Chain B C)
    (h : Deform (followed f g) (chainId C)) (a b : HSpace C)
    (eq : onH f a = onH f b) : a = b
```

- Checked inside [F24.noLoss / back](F24.lean#L7914) · `:= recoverClass f g h`

## Lemma 87.1 · Locating the cycles.

A triple has zero differential precisely when its second bit is false.

Checked inline · 87. A redundant pair of coordinates · PDF code p. 362 · EPUB c87.xhtml · [F24.wideCycle](F24.lean#L7967)

```lean
theorem wideCycle (x : Triple) : wide.d x = wide.z ↔ x.2.1 = false
```


## Proposition 87.2 · A boundary test.

A triple is a boundary exactly when both its second and its third bits are false.

Checked inline · 87. A redundant pair of coordinates · PDF code p. 363 · EPUB c87.xhtml · [F24.wideBoundary](F24.lean#L7980)

```lean
theorem wideBoundary (x : Triple) :
    (∃ y, wide.d y = x) ↔ x.2.1 = false ∧ x.2.2 = false
```


## Exercise 87.3 · A broken client.

Exhibit a cycle whose first bit changes under compression followed by decoding. Show at the same time that its class is zero.

Checked inline · 87. A redundant pair of coordinates · PDF code p. 363 · EPUB c87.xhtml · [F24.firstBit](F24.lean#L7996)

```lean
theorem firstBit :
    ∃ x : Cyc wide,
      (unpackH.act (packH.act x.val)).1 ≠ x.val.1 ∧
      cls wide x = cls wide ⟨wide.z, wide.dz⟩
```


## Example 87.4 · The easy direction.

Compressing a decoded bit recovers that bit exactly.

Checked inline · 87. A redundant pair of coordinates · PDF code p. 363 · EPUB c87.xhtml · [F24.packAfter](F24.lean#L8009)

```lean
theorem packAfter (c : Bool) : packH.act (unpackH.act c) = c := rfl
```


## Lemma 88.1 · Splitting the defect.

For each triple x, the sum of its decoded compression and x equals the sum of the differential of slide x and slide applied to its differential.

Checked inline · 88. Constructing the missing homotopy · PDF code p. 365 · EPUB c88.xhtml · [F24.slideLaw](F24.lean#L8028)

```lean
theorem slideLaw (x : Triple) :
    wide.add (unpackH.act (packH.act x)) x =
      wide.add (wide.d (slide x)) (slide (wide.d x))
```


## Exercise 88.2 · Completing the witness.

Prove that slide preserves addition. Use this proof and the defect equation to package the deformation required by Corollary 86.3.

Checked inline · 88. Constructing the missing homotopy · PDF code p. 366 · EPUB c88.xhtml · [F24.slideAdd](F24.lean#L8042)

```lean
theorem slideAdd (x y : Triple) :
    slide (wide.add x y) = wide.add (slide x) (slide y)
```


## Theorem 88.3 · The migration.

The compression and decoding maps on homology are inverses in both orders.

Checked inline · 88. Constructing the missing homotopy · PDF code p. 367 · EPUB c88.xhtml · [F24.migration](F24.lean#L8059)

```lean
theorem migration :
    Function.LeftInverse (onH unpackH) (onH packH) ∧
    Function.LeftInverse (onH packH) (onH unpackH)
```

- Checked inside [F24.migration / eq](F24.lean#L8064) · `:= onHSquare unpackH packH (chainId thin) (fun x => packAfter x.val) a`

## Corollary 88.4 · A translated observer.

Given any function k on old classes, define its new implementation by first decoding a new class and then applying k. On every compressed old class it returns the old answer.

Checked inline · 88. Constructing the missing homotopy · PDF code p. 367 · EPUB c88.xhtml · [F24.translated](F24.lean#L8079)

```lean
theorem translated {T : Type} (k : HSpace wide → T) (a : HSpace wide) :
    k (onH unpackH (onH packH a)) = k a :=
  congrArg k (migration.1 a)
```


## Lemma 89.1 · What a class remembers.

Two wide cycles are homologous if and only if their last bits agree.

Checked inline · 89. Evaluating a client request · PDF code p. 368 · EPUB c89.xhtml · [F24.bitTest](F24.lean#L8093)

```lean
theorem bitTest (x y : Cyc wide) :
    homologous wide x y ↔ x.val.2.2 = y.val.2.2
```


## Theorem 89.2 · A direct classifier.

The bit display and the class constructor are inverse functions.

Checked inline · 89. Evaluating a client request · PDF code p. 369 · EPUB c89.xhtml · [F24.classifyBit](F24.lean#L8121)

```lean
theorem classifyBit :
    Function.LeftInverse readBit writeBit ∧
    Function.LeftInverse writeBit readBit
```


## Exercise 89.3 · Declining a specification.

Show that no Boolean function on the old homology space can return the first coordinate for every choice of representative.

Checked inline · 89. Evaluating a client request · PDF code p. 370 · EPUB c89.xhtml · [F24.impossibleDisplay](F24.lean#L8137)

```lean
theorem impossibleDisplay :
    ¬ ∃ k : HSpace wide → Bool, ∀ x : Cyc wide,
      k (cls wide x) = x.val.1
```

- Checked inside [F24.impossibleDisplay / eq](F24.lean#L8141) · `:= congrArg k (clsBoundary wide (false, true, false))`

## Exercise 89.4 · A complete test suite.

Two observers on wide homology with any common return type agree on writeBit false and writeBit true. Show that they agree on all inputs.

Checked inline · 89. Evaluating a client request · PDF code p. 371 · EPUB c89.xhtml · [F24.twoTests](F24.lean#L8151)

```lean
theorem twoTests {T : Type} (f g : HSpace wide → T)
    (lo : f (writeBit false) = g (writeBit false))
    (hi : f (writeBit true) = g (writeBit true)) : f = g
```


## Proposition 90.1 · Levels in the project.

Every modeled direct import decreases the level by exactly one.

Checked inline · 90. A diamond of Lean imports · PDF code p. 374 · EPUB c90.xhtml · [F24.labLevels](F24.lean#L8213)

```lean
theorem labLevels (x y : LabPart) (h : labImports x y) :
    labLevel x = labLevel y + 1
```


## Exercise 90.2 · Predicting a local change.

Consider the predicate selecting Twice itself and every one of its direct importers. Identify the selected modules. Prove that this predicate is already closed under passing to further importers. What part of this calculation depends on the observed build log?

Checked inline · 90. A diamond of Lean imports · PDF code p. 375 · EPUB c90.xhtml · [F24.labLocal](F24.lean#L8229)

```lean
theorem labLocal :
    let s := fun x : LabPart => x = .twice ∨ x = .root
    (∀ x, s x ↔ x = .twice ∨ labImports x .twice) ∧
      ∀ x y, labImports x y → s y → s x
```


## Lemma 91.1 · Same public answer.

At every n the revised implementation equals the old implementation. In particular it still returns n plus one.

Checked inline · 91. A successful rebuild and a failed proof · PDF code p. 377 · EPUB c91.xhtml · [F24.labSpec](F24.lean#L8262)

```lean
theorem labSpec (n : Nat) : labRevised n = n + 1
```


## Example 91.2 · A reduction in the initial release.

Two calls of the old operation reduce to the expression n plus two, even with n left as a variable.

Checked inline · 91. A successful rebuild and a failed proof · PDF code p. 377 · EPUB c91.xhtml · [F24.labInitial](F24.lean#L8271)

```lean
theorem labInitial (n : Nat) : labOld (labOld n) = n + 2
```


## Exercise 91.3 · A misleading closed example.

Show by reflexivity that the revised operation applied twice to three gives five. Then prove the revised double application law at arbitrary n using the public equation. Explain how the concrete example could pass while the generic proof failed.

Checked inline · 91. A successful rebuild and a failed proof · PDF code p. 379 · EPUB c91.xhtml · [F24.labNumeral](F24.lean#L8290)

```lean
theorem labNumeral :
    labRevised (labRevised 3) = 5 ∧
      ∀ n, labRevised (labRevised n) = n + 2
```


## Proposition 91.4 · The surviving sibling.

For any m and n the sum of the two revised outputs equals the sum of the inputs plus two.

Checked inline · 91. A successful rebuild and a failed proof · PDF code p. 379 · EPUB c91.xhtml · [F24.labPair](F24.lean#L8304)

```lean
theorem labPair (m n : Nat) :
    labRevised m + labRevised n = m + n + 2
```


## Theorem 92.1 · The root contract.

Suppose f sends each natural number n to n plus one. For any m and n, add the result of applying f twice to n to the sum of the single outputs at m and n. The total is (n + 2) + (m + n + 2).

Checked inline · 92. Repairing the client and checking the root · PDF code p. 381 · EPUB c92.xhtml · [F24.labContract](F24.lean#L8329)

```lean
theorem labContract (f : Nat → Nat) (law : ∀ n, f n = n + 1)
    (m n : Nat) :
    f (f n) + (f m + f n) = (n + 2) + (m + n + 2)
```

- Checked inside [F24.labContract / twice](F24.lean#L8332) · `: f (f n) = n + 2`
- Checked inside [F24.labContract / pair](F24.lean#L8333) · `: f m + f n = m + n + 2`

## Counterexample 92.2 · Passing just Twice.

The alternate operation satisfies the entire conclusion of Twice at every starting point, yet violates the original specification already at zero.

Checked inline · 92. Repairing the client and checking the root · PDF code p. 382 · EPUB c92.xhtml · [F24.labOther](F24.lean#L8355)

```lean
theorem labOther :
    (∀ n, labDetour (labDetour n) = n + 2) ∧ labDetour 0 ≠ 1
```


## Exercise 92.3 · Can Pair recover the law?

Assume only that for all m and n the sum of f m and f n equals m plus n plus two. Prove the original base specification. How many distinct arguments are needed in each specialization of this family of tests?

Checked inline · 92. Repairing the client and checking the root · PDF code p. 383 · EPUB c92.xhtml · [F24.labRecover](F24.lean#L8369)

```lean
theorem labRecover (f : Nat → Nat)
    (h : ∀ m n, f m + f n = m + n + 2) :
    ∀ n, f n = n + 1
```

- Checked inside [F24.labRecover / twice](F24.lean#L8373) · `:= h n n`

## Theorem 93.1 · Replacing a library of models.

Suppose each allowed model fitting a region can be replaced by some new allowed model fitting that same region. If every point has a suitable local presentation with the old models, it has one with the new models.

Checked inline · 93. When a definition is the deliverable · PDF code p. 386 · EPUB c93.xhtml · [F24.replaceModels](F24.lean#L8413)

```lean
theorem replaceModels {i : X → U → Prop} {a : M → Prop}
    {b : N → Prop} {f : U → M → Prop} {g : U → N → Prop}
    (change : ∀ u m, a m → f u m → ∃ n, b n ∧ g u n)
    (old : Modeled i a f) : Modeled i b g
```


## Exercise 93.2 · A refinement rather than a translation.

Sometimes replacement requires shrinking the region around the chosen point. State and prove the corresponding rule. Include a condition in the hypothesis that ensures the point survives the change.

Checked inline · 93. When a definition is the deliverable · PDF code p. 386 · EPUB c93.xhtml · [F24.refineModels](F24.lean#L8428)

```lean
theorem refineModels {i : X → U → Prop} {a : M → Prop}
    {b : N → Prop} {f : U → M → Prop} {g : U → N → Prop}
    (change : ∀ x u m, i x u → a m → f u m →
      ∃ v n, (∀ y, i y v → i y u) ∧ i x v ∧ b n ∧ g v n)
    (old : Modeled i a f) : Modeled i b g
```


## Counterexample 93.3 · Moving the quantifier.

A presentation at every point need not give a single model that works at every point, even if its region may vary.

Checked inline · 93. When a definition is the deliverable · PDF code p. 387 · EPUB c93.xhtml · [F24.noGlobalModel](F24.lean#L8444)

```lean
theorem noGlobalModel :
    Modeled (fun x u : Bool => x = u) (fun _ => True)
      (fun u m : Bool => u = m) ∧
    ¬ ∃ m : Bool, ∀ x : Bool, ∃ u, x = u ∧ u = m
```


## Proposition 94.1 · Shifting the degree.

A property holds in all strictly positive natural degrees if and only if it holds at the successor of every natural number.

Checked inline · 94. Reading a milestone theorem · PDF code p. 389 · EPUB c94.xhtml · [F24.shiftDegree](F24.lean#L8483)

```lean
theorem shiftDegree (V : Nat → Prop) :
    PositiveDegrees V ↔ ∀ n, V (n+1)
```


## Exercise 94.2 · An erroneous stronger requirement.

Find a predicate satisfying the shifted specification but failing the requirement at all natural indices taken together. Say precisely which index witnesses the discrepancy.

Checked inline · 94. Reading a milestone theorem · PDF code p. 390 · EPUB c94.xhtml · [F24.zeroMatters](F24.lean#L8498)

```lean
theorem zeroMatters :
    ∃ V : Nat → Prop, (∀ n, V (n+1)) ∧ ¬ ∀ n, V n
```


## Theorem 94.3 · Two interacting families.

Suppose A holds at degree one. In every positive degree let A imply B there and B imply A at the following degree. Then B holds throughout the positive degrees.

Checked inline · 94. Reading a milestone theorem · PDF code p. 391 · EPUB c94.xhtml · [F24.linkedDegrees](F24.lean#L8512)

```lean
theorem linkedDegrees (A B : Nat → Prop) (start : A 1)
    (same : ∀ n, 0 < n → A n → B n)
    (advance : ∀ n, 0 < n → B n → A (n+1)) :
    PositiveDegrees B
```

- Checked inside [F24.linkedDegrees / all](F24.lean#L8516) · `: ∀ n, A (n+1)`
- Checked inside [F24.linkedDegrees / pos](F24.lean#L8521) · `:= Nat.zero_lt_succ n`

## Theorem 95.1 · A characterization of contract transfer.

For any two request predicates old and fresh, every postcondition established on fresh transfers to old precisely when every old request is admitted by fresh.

Checked inline · 95. An audit that can fail · PDF code p. 393 · EPUB c95.xhtml · [F24.transferTest](F24.lean#L8550)

```lean
theorem transferTest {X : Type} (old fresh : X → Prop) :
    (∀ post, Meets fresh post → Meets old post) ↔
      ∀ x, old x → fresh x
```


## Exercise 95.2 · A single omitted request.

Take all natural numbers as old requests. For any k remove exactly k from the new requests. Construct a postcondition passing the entire new contract and failing exactly at k. Prove both the failure and its uniqueness.

Checked inline · 95. An audit that can fail · PDF code p. 394 · EPUB c95.xhtml · [F24.oneOmission](F24.lean#L8565)

```lean
theorem oneOmission (k : Nat) :
    ∃ post : Nat → Prop,
      Meets (fun n => n ≠ k) post ∧
      ¬ Meets (fun _ => True) post ∧
      ∀ n, ¬ post n ↔ n = k
```


## Proposition 95.3 · Recording both changes.

Suppose old requests are admitted by fresh and each new postcondition at an old request implies the old postcondition there. A proof of the fresh specification then implies the old specification.

Checked inline · 95. An audit that can fail · PDF code p. 394 · EPUB c95.xhtml · [F24.fullTransfer](F24.lean#L8581)

```lean
theorem fullTransfer {X : Type} (old fresh p q : X → Prop)
    (inc : ∀ x, old x → fresh x)
    (out : ∀ x, old x → q x → p x)
    (accepted : Meets fresh q) : Meets old p
```
