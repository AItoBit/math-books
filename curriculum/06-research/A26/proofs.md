# A26 · Representations of Finite Groups of Lie Type

Working draft. The English statements below include the assumptions. The Lean signatures use the variables declared in the linked source. Each numbered result is followed by its proof or solution and its complete code. Local steps are checked within the enclosing declaration.

[PDF](A26.pdf) · [EPUB](A26.epub) · [Dependencies](axioms.txt)

## Theorem 1.1 · An element of order three.

Applying U three times returns every column to itself. Neither a single application nor two applications fix every column.

Checked inline · 1. The action of a unipotent matrix · PDF code p. 5 · EPUB c1.xhtml · [A26.orderThree](A26.lean#L43)

```lean
theorem orderThree :
    (∀ w, U (U (U w)) = w) ∧
      ∃ w, U w ≠ w ∧ U (U w) ≠ w
```

- Checked inside [A26.orderThree / atZero](A26.lean#L53) · `: (0 : Int) = 1`

## Exercise 1.2 · Fixed columns.

Show that a column is fixed by U exactly when its three affine values are equal. Explain what the theorem requires at infinity.

Checked inline · 1. The action of a unipotent matrix · PDF code p. 5 · EPUB c1.xhtml · [A26.fixed](A26.lean#L62)

```lean
theorem fixed (w : Column) :
    U w = w ↔ w zero = w one ∧ w one = w two
```


## Theorem 2.1 · Common fixed columns.

A column is fixed by both U and V exactly when it is constant on the four projective points.

Checked inline · 2. A second generator · PDF code p. 7 · EPUB c2.xhtml · [A26.commonFixed](A26.lean#L97)

```lean
theorem commonFixed (w : Column) :
    U w = w ∧ V w = w ↔ ∃ k : Int, ∀ p, w p = k
```


## Exercise 2.2 · When can we subtract a mean?

Show that a decomposition of this kind over the integers exists exactly when the total is an integer multiple of four.

Checked inline · 2. A second generator · PDF code p. 8 · EPUB c2.xhtml · [A26.mean](A26.lean#L130)

```lean
theorem mean (w : Column) : Decomposes w ↔ ∃ k : Int, total w = 4*k
```


## Proposition 3.1 · The total is preserved.

The operations U and V each preserve the total of every column.

Checked inline · 3. The subspace of zero mass · PDF code p. 9 · EPUB c3.xhtml · [A26.totalInvariant](A26.lean#L160)

```lean
theorem totalInvariant (w : Column) :
    total (U w) = total w ∧ total (V w) = total w
```


## Exercise 3.2 · An invariant collection with a moving point.

Show that the zero-mass columns are carried into themselves by both generators. Exhibit one zero-mass column that is moved by both generators.

Checked inline · 3. The subspace of zero mass · PDF code p. 10 · EPUB c3.xhtml · [A26.zeroMassMoves](A26.lean#L170)

```lean
theorem zeroMassMoves :
    (∀ w, total w = 0 → total (U w) = 0 ∧ total (V w) = 0) ∧
    ∃ w, total w = 0 ∧ U w ≠ w ∧ V w ≠ w
```

