# F22 · Proof Mining

Working draft. The English statements below include the assumptions. The Lean signatures use the variables declared in the linked source. Each numbered result is followed by its proof or solution and its complete code. Local steps are checked within the enclosing declaration.

[PDF](F22.pdf) · [EPUB](F22.epub) · [Dependencies](axioms.txt)

## Example 1.1 · A movable drop.

For every b the delayed sequence falls, starts at one and has a permanent certificate at b plus one.

Checked inline · 1. The last change · PDF code p. 5 · EPUB c1.xhtml · [F22.movable](F22.lean#L37)

```lean
theorem movable (b : Nat) :
    Falling (delay b) ∧ delay b 0 = 1 ∧ Permanent (delay b) (b+1)
```


## Exercise 1.2 · The quantifier trap.

Given any proposed bound b, produce a falling sequence starting at one for which no time at most b carries a permanent certificate. Allow the observer to inspect the entire sequence before selecting that time.

Checked inline · 1. The last change · PDF code p. 5 · EPUB c1.xhtml · [F22.defeat](F22.lean#L52)

```lean
theorem defeat (b : Nat) :
    ∃ f, Falling f ∧ f 0 = 1 ∧ ∀ n, n ≤ b → ¬ Permanent f n
```

- Checked inside [F22.defeat / h](F22.lean#L57) · `:= cert (b+1) (by omega)`

## Lemma 2.1 · Two observations.

For a falling sequence f, the window at n is quiet exactly when its endpoints have equal readings.

Checked inline · 2. Trading a tail for a window · PDF code p. 7 · EPUB c2.xhtml · [F22.endpoints](F22.lean#L82)

```lean
theorem endpoints {f : Nat → Nat} (h : Falling f) (g : Nat → Nat)
    (n : Nat) : Quiet f g n ↔ f (n + g n) = f n
```


## Theorem 2.2 · A budget for failed tests.

Suppose f falls and its reading at a is at most b. For every duration rule g, some test with index at most b on the walk from a is quiet.

Checked inline · 2. Trading a tail for a window · PDF code p. 7 · EPUB c2.xhtml · [F22.budget](F22.lean#L98)

```lean
theorem budget {f : Nat → Nat} (h : Falling f) (g : Nat → Nat)
    (b a : Nat) (bound : f a ≤ b) :
    ∃ k, k ≤ b ∧ Quiet f g (walk g a k)
```

- Checked inside [F22.budget / shift](F22.lean#L111) · `(j : Nat) : walk g (a + g a) j = walk g a (j+1)`

## Exercise 2.3 · The price of a long test.

Suppose every duration is at most L. Under the hypotheses of Theorem 2.2 give a quiet start between a and a plus b times L, including both ends.

Checked inline · 2. Trading a tail for a window · PDF code p. 8 · EPUB c2.xhtml · [F22.elapsed](F22.lean#L126)

```lean
theorem elapsed {f g : Nat → Nat} (h : Falling f) (L b a : Nat)
    (duration : ∀ n, g n ≤ L) (bound : f a ≤ b) :
    ∃ n, a ≤ n ∧ n ≤ a + b * L ∧ Quiet f g n
```

- Checked inside [F22.elapsed / pos](F22.lean#L129) · `(k : Nat) : a ≤ walk g a k ∧ walk g a k ≤ a + k * L`

## Theorem 3.1 · Safety of the unchecked return.

For falling f, any rule g and any initial reading at most the fuel, the position returned by locate is quiet.

Checked inline · 3. Extracting a program · PDF code p. 9 · EPUB c3.xhtml · [F22.safe](F22.lean#L156)

```lean
theorem safe {f : Nat → Nat} (h : Falling f) (g : Nat → Nat)
    (a b : Nat) (bound : f a ≤ b) : Quiet f g (locate f g a b)
```


## Exercise 3.2 · A sharp failure.

For each b, find a falling input starting at b plus one on which fuel b fails with unit durations. Show that the very next unit window succeeds.

Checked inline · 3. Extracting a program · PDF code p. 10 · EPUB c3.xhtml · [F22.tight](F22.lean#L175)

```lean
theorem tight (b : Nat) :
    ∃ f, Falling f ∧ f 0 = b+1 ∧ locate f (fun _ => 1) 0 b = b ∧
      ¬ Quiet f (fun _ => 1) (locate f (fun _ => 1) 0 b) ∧
      Quiet f (fun _ => 1) (b+1)
```

- Checked inside [F22.tight / h](F22.lean#L180) · `: Falling f`
- Checked inside [F22.tight / run](F22.lean#L181) · `(r n : Nat) (e : n+r = b) : locate f (fun _ => 1) n r = b`

## Lemma 4.1 · Recovering resolution.

If natural numbers x and y have the same quotient on division by positive d, then x is strictly less than y plus d.

Checked inline · 4. A coarser instrument · PDF code p. 11 · EPUB c4.xhtml · [F22.resolution](F22.lean#L209)

```lean
theorem resolution (x y d : Nat) (hd : 0 < d) (same : x/d = y/d) :
    x < y + d
```

- Checked inside [F22.resolution / dx](F22.lean#L211) · `:= Nat.mod_add_div x d`
- Checked inside [F22.resolution / dy](F22.lean#L212) · `:= Nat.mod_add_div y d`
- Checked inside [F22.resolution / small](F22.lean#L213) · `:= Nat.mod_lt x hd`

## Theorem 4.2 · Tolerance budget.

Let f fall, let d be positive and begin the walk at a with any duration rule g. There is a test of index at most the quotient of f at a by d such that, for every point i of its window starting at n, the reading at n is strictly below the reading at i plus d.

Checked inline · 4. A coarser instrument · PDF code p. 12 · EPUB c4.xhtml · [F22.tolerance](F22.lean#L223)

```lean
theorem tolerance {f : Nat → Nat} (h : Falling f) (g : Nat → Nat)
    (a d : Nat) (hd : 0 < d) :
    ∃ k, k ≤ f a / d ∧
      ∀ i, walk g a k ≤ i → i ≤ walk g a k + g (walk g a k) →
        f (walk g a k) < f i + d
```

- Checked inside [F22.tolerance / bins](F22.lean#L228) · `: Falling (fun i => f i / d)`

## Exercise 4.3 · A false alarm.

For every d greater than one, find two readings with a drop smaller than d that nevertheless cross a bin boundary. Explain why the search can therefore reject an acceptable pair of endpoints.

Checked inline · 4. A coarser instrument · PDF code p. 12 · EPUB c4.xhtml · [F22.alarm](F22.lean#L242)

```lean
theorem alarm (d : Nat) (hd : 1 < d) :
    ∃ x y : Nat, y < x ∧ x < y + d ∧ x/d ≠ y/d
```


## Counterexample 5.1 · Staggered failures.

With unit durations, there are two falling sequences starting at one for which locate with fuel one returns zero and one respectively, yet the first sequence fails the test at the later start.

Checked inline · 5. Making two clocks agree · PDF code p. 13 · EPUB c5.xhtml · [F22.staggered](F22.lean#L259)

```lean
theorem staggered :
    ∃ f h : Nat → Nat, Falling f ∧ Falling h ∧ f 0 = 1 ∧ h 0 = 1 ∧
      locate f (fun _ => 1) 0 1 = 0 ∧ locate h (fun _ => 1) 0 1 = 1 ∧
      ¬ Quiet f (fun _ => 1) 1
```


## Lemma 5.2 · Splitting a certificate.

For two falling sequences f and h, a quiet window for their sum is equivalent to a quiet window at the same start and duration for each separately.

Checked inline · 5. Making two clocks agree · PDF code p. 14 · EPUB c5.xhtml · [F22.splitQuiet](F22.lean#L279)

```lean
theorem splitQuiet {f h : Nat → Nat} (hf : Falling f) (hh : Falling h)
    (g : Nat → Nat) (n : Nat) :
    Quiet (fun i => f i + h i) g n ↔ Quiet f g n ∧ Quiet h g n
```

- Checked inside [F22.splitQuiet / eq](F22.lean#L285) · `: f i + h i = f n + h n`
- Checked inside [F22.splitQuiet / first](F22.lean#L287) · `:= hf n i lo`
- Checked inside [F22.splitQuiet / second](F22.lean#L288) · `:= hh n i lo`

## Exercise 5.3 · Two duration requests.

Let falling f and h be given together with possibly different duration rules g and u. Start a walk at a, taking the larger requested duration at each step. Show that by index f at a plus h at a there is a common start at which each instrument passes its own test.

Checked inline · 5. Making two clocks agree · PDF code p. 15 · EPUB c5.xhtml · [F22.synchronize](F22.lean#L300)

```lean
theorem synchronize {f h : Nat → Nat} (hf : Falling f) (hh : Falling h)
    (g u : Nat → Nat) (a : Nat) :
    let v := fun n => max (g n) (u n)
    ∃ k, k ≤ f a + h a ∧ Quiet f g (walk v a k) ∧ Quiet h u (walk v a k)
```

- Checked inside [F22.synchronize / fall](F22.lean#L305) · `: Falling (fun i => f i + h i)`
