# A24 · Asymptotic Group Theory

Working draft. The English statements below include the assumptions. The Lean signatures use the variables declared in the linked source. Each numbered result is followed by its proof or solution and its complete code. Local steps are checked within the enclosing declaration.

[PDF](A24.pdf) · [EPUB](A24.epub) · [Dependencies](axioms.txt)

## Lemma 1.1 · Movement bound.

For every word of length n, its value lies between minus n and n.

Checked inline · 1. Word length on the line · PDF code p. 4 · EPUB c1.xhtml · [A24.bound](A24.lean#L36)

```lean
theorem bound (w : List Bool) :
    -(w.length : Int) ≤ value w ∧ value w ≤ (w.length : Int)
```


## Lemma 1.2 · Straight words.

Repeating the positive move n times gives length n and value n. Repeating the negative move n times gives length n and value minus n.

Checked inline · 1. Word length on the line · PDF code p. 5 · EPUB c1.xhtml · [A24.straight](A24.lean#L50)

```lean
theorem straight (n : Nat) :
    (List.replicate n true).length = n ∧ value (List.replicate n true) = n ∧
    (List.replicate n false).length = n ∧
    value (List.replicate n false) = -(n : Int)
```


## Exercise 1.3 · Exact ball.

Prove that an integer belongs to the radius r ball if and only if it is between minus r and r.

Checked inline · 1. Word length on the line · PDF code p. 5 · EPUB c1.xhtml · [A24.exactBall](A24.lean#L67)

```lean
theorem exactBall (r : Nat) (z : Int) :
    InBall r z ↔ -(r : Int) ≤ z ∧ z ≤ (r : Int)
```

- Checked inside [A24.exactBall / h](A24.lean#L71) · `:= bound w`
- Checked inside [A24.exactBall / h](A24.lean#L75) · `:= straight z.toNat`
- Checked inside [A24.exactBall / h](A24.lean#L77) · `:= straight (-z).toNat`

## Theorem 2.1 · Comparing word budgets.

If every move in S is reachable over T with budget L, every value reachable over S with budget r is reachable over T with budget r times L.

Checked inline · 2. Comparing finite sets of moves · PDF code p. 6 · EPUB c2.xhtml · [A24.replacement](A24.lean#L97)

```lean
theorem replacement (S T : List Int) (L r : Nat) (z : Int)
    (moves : ∀ a ∈ S, Allowed T L a) (old : Allowed S r z) :
    Allowed T (r*L) z
```

- Checked inside [A24.replacement / expand](A24.lean#L101) · `: ∀ v : List Int, (∀ a ∈ v, a ∈ S) → Allowed T (v.length*L) v.sum`

## Exercise 2.2 · Allowing jumps of two.

Let S consist of one, minus one, two and minus two. Let T consist of one and minus one. Show that whatever can be reached with r moves of S can be reached with at most twice r moves of T.

Checked inline · 2. Comparing finite sets of moves · PDF code p. 7 · EPUB c2.xhtml · [A24.jumps](A24.lean#L127)

```lean
theorem jumps (r : Nat) (z : Int) (h : Allowed [1,-1,2,-2] r z) :
    Allowed [1,-1] (r*2) z
```

