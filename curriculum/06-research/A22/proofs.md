# A22 · Constraint Satisfaction

Working draft. The English statements below include the assumptions. The Lean signatures use the variables declared in the linked source. Each numbered result is followed by its proof or solution and its complete code. Local steps are checked within the enclosing declaration.

[PDF](A22.pdf) · [EPUB](A22.epub) · [Dependencies](axioms.txt)

## Lemma 1.1 · Every local request has support.

The two-room instance satisfies arc consistency for the domain containing both rooms.

Checked inline · 1. Support and simultaneous choice · PDF code p. 4 · EPUB c1.xhtml · [A22.supported](A22.lean#L49)

```lean
theorem supported : Supported shares different
```


## Theorem 1.2 · The triangle has no solution.

No assignment of the three seminars to the two rooms satisfies all the constraints.

Checked inline · 1. Support and simultaneous choice · PDF code p. 5 · EPUB c1.xhtml · [A22.inconsistent](A22.lean#L60)

```lean
theorem inconsistent : ¬ ∃ f, Solution shares different f
```

- Checked inside [A22.inconsistent / first](A22.lean#L62) · `:= h algebra geometry (by simp [shares] : shares algebra geometry)`
- Checked inside [A22.inconsistent / second](A22.lean#L63) · `:= h algebra logic (by simp [shares] : shares algebra logic)`
- Checked inside [A22.inconsistent / third](A22.lean#L64) · `:= h geometry logic (by simp [shares] : shares geometry logic)`

## Exercise 1.3 · Remove a constraint.

Remove the edge between geometry and logic in both directions. Formulate the residual relation and give an assignment that obeys it.

Checked inline · 1. Support and simultaneous choice · PDF code p. 5 · EPUB c1.xhtml · [A22.residualFeasible](A22.lean#L82)

```lean
theorem residualFeasible :
    ∃ f, Solution residual different f ∧
      f algebra = false ∧ f geometry = true ∧ f logic = true
```


## Theorem 2.1 · A solution survives each round.

If a solution f respects the original domains D, every value chosen by f survives all rounds of filtering.

Checked inline · 2. Shrinking domains safely · PDF code p. 6 · EPUB c2.xhtml · [A22.survives](A22.lean#L114)

```lean
theorem survives {V A : Type} {edge : V → V → Prop}
    {allowed : V → V → A → A → Prop} (D : V → A → Prop) (f : V → A)
    (sol : Solution edge allowed f) (initial : ∀ x, D x (f x)) (n : Nat) :
    ∀ x, Round edge allowed D n x (f x)
```


## Exercise 2.2 · Two rounds are needed.

Take variables numbered by natural numbers, with just two directed edges, from zero to one and from one to two. Constrain the two endpoints of each edge to use the same Boolean value. Give every variable both values except variable two, which is forced to false. Show that the value true at variable zero survives the first round and vanishes in the second.

Checked inline · 2. Shrinking domains safely · PDF code p. 7 · EPUB c2.xhtml · [A22.twoRounds](A22.lean#L138)

```lean
theorem twoRounds :
    Round path agree domain 1 0 true ∧ ¬ Round path agree domain 2 0 true
```

- Checked inside [A22.twoRounds / hy1](A22.lean#L144) · `: y = 1`
