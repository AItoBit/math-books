# C37 · Reinforcement Learning

Working draft. The English statements below include the assumptions. The Lean signatures use the variables declared in the linked source. Each numbered result is followed by its proof or solution and its complete code. Local steps are checked within the enclosing declaration.

[PDF](C37.pdf) · [EPUB](C37.epub) · [Dependencies](axioms.txt)

## Lemma 1.1 · The price of a sure payment.

A constant observation c has mean c under every lottery.

Checked inline · 1. A lottery behind a transition · PDF code p. 16 · EPUB c1.xhtml · [C37.bpConst](C37.lean#L89)

```lean
theorem bpConst (c : Rat) (d : bpLaw X) :
    bpMean (fun _ => c) d = c
```


## Exercise 1.2 · The order of the draws.

Offer 9 with probability one third. On the remaining branch toss a fair coin for 3 or −6. Calculate the mean payment, using the identity function to read the payment at each leaf.

Checked inline · 1. A lottery behind a transition · PDF code p. 17 · EPUB c1.xhtml · [C37.bpNested](C37.lean#L103)

```lean
theorem bpNested :
    bpMean (fun x : Rat => x)
      (.fork (1/3) (by grind) (by grind) (.leaf 9)
        (.fork (1/2) (by grind) (by grind)
          (.leaf 3) (.leaf (-6)))) = 2
```


## Proposition 1.3 · Order of means.

If f(x) ≤ g(x) at all leaves of a lottery, the mean of f is at most the mean of g.

Checked inline · 1. A lottery behind a transition · PDF code p. 18 · EPUB c1.xhtml · [C37.bpMeanLe](C37.lean#L121)

```lean
theorem bpMeanLe (d : bpLaw X) (f g : X → Rat)
    (h : bpAll (fun x => f x ≤ g x) d) :
    bpMean f d ≤ bpMean g d
```

- Checked inside [C37.bpMeanLe / a](C37.lean#L128) · `:= Rat.mul_le_mul_of_nonneg_left (u h.1) lo`
- Checked inside [C37.bpMeanLe / b](C37.lean#L129) · `:= Rat.mul_le_mul_of_nonneg_left (v h.2) (show 0 ≤ 1-p by grind)`

## Exercise 1.4 · An invisible branch.

Find a rational lottery with mean zero for the identity observation in which the test that every leaf equals zero fails.

Checked inline · 1. A lottery behind a transition · PDF code p. 19 · EPUB c1.xhtml · [C37.bpInvisible](C37.lean#L140)

```lean
theorem bpInvisible :
    ∃ d : bpLaw Rat, bpMean (fun x => x) d = 0 ∧
      ¬ bpAll (fun x => x = 0) d
```


## Theorem 2.1 · Two accounts.

For any f and g on a common output type, rational a and b and lottery d, the mean of af+bg is a times the mean of f plus b times the mean of g.

Checked inline · 2. What averaging preserves · PDF code p. 21 · EPUB c2.xhtml · [C37.bpLinear](C37.lean#L163)

```lean
theorem bpLinear (d : bpLaw X) (a b : Rat)
    (f g : X → Rat) :
    bpMean (fun x => a*f x + b*g x) d =
      a*bpMean f d + b*bpMean g d
```


## Exercise 2.2 · A difference on one draw.

Express the mean of f−g as a difference of two means. Explain where the use of a common draw occurs in this identity.

Checked inline · 2. What averaging preserves · PDF code p. 22 · EPUB c2.xhtml · [C37.bpMinus](C37.lean#L179)

```lean
theorem bpMinus (d : bpLaw X) (f g : X → Rat) :
    bpMean (fun x => f x - g x) d =
      bpMean f d - bpMean g d
```


## Lemma 2.3 · A uniform allowance.

If f(x) ≤ g(x)+c at each leaf of d then E(f) ≤ E(g)+c. The allowance c can have either sign.

Checked inline · 2. What averaging preserves · PDF code p. 23 · EPUB c2.xhtml · [C37.bpAllowance](C37.lean#L198)

```lean
theorem bpAllowance (d : bpLaw X) (f g : X → Rat)
    (c : Rat) (h : bpAll (fun x => f x ≤ g x+c) d) :
    bpMean f d ≤ bpMean g d+c
```

- Checked inside [C37.bpAllowance / a](C37.lean#L205) · `:= Rat.mul_le_mul_of_nonneg_left (u h.1) lo`
- Checked inside [C37.bpAllowance / b](C37.lean#L206) · `:= Rat.mul_le_mul_of_nonneg_left (v h.2) (show 0 ≤ 1-p by grind)`

## Exercise 2.4 · An estimate valid everywhere.

Suppose f(x) ≤ g(x)+c for every x. Show that the mean comparison with allowance c holds for any d on this type.

Checked inline · 2. What averaging preserves · PDF code p. 24 · EPUB c2.xhtml · [C37.bpUniform](C37.lean#L217)

```lean
theorem bpUniform (d : bpLaw X) (f g : X → Rat)
    (c : Rat) (h : ∀ x, f x ≤ g x+c) :
    bpMean f d ≤ bpMean g d+c
```


## Lemma 3.1 · The winner is available.

The action returned by Pick occurs in the menu.

Checked inline · 3. Choosing from a finite menu · PDF code p. 27 · EPUB c3.xhtml · [C37.bpMember](C37.lean#L261)

```lean
theorem bpMember (m : bpMenu A) (f : A → Rat) :
    bpHas (bpPick f m) m
```


## Exercise 3.2 · A tie in the last match.

Let a and b have equal scores under f. Show that the two-tip menu with a on the left and b on the right selects a.

Checked inline · 3. Choosing from a finite menu · PDF code p. 27 · EPUB c3.xhtml · [C37.bpTie](C37.lean#L277)

```lean
theorem bpTie (a b : A) (f : A → Rat)
    (h : f a = f b) :
    bpPick f (.pair (.tip a) (.tip b)) = a
```


## Theorem 3.3 · Maximum over the menu.

Every available a has score f(a) at most Top for the given menu and f.

Checked inline · 3. Choosing from a finite menu · PDF code p. 28 · EPUB c3.xhtml · [C37.bpMax](C37.lean#L293)

```lean
theorem bpMax (m : bpMenu A) (f : A → Rat)
    (a : A) (h : bpHas a m) : f a ≤ bpTop m f
```


## Exercise 3.4 · An audit without running the tournament.

For any proposed ceiling z prove that Top is at most z exactly when every available action has score at most z.

Checked inline · 3. Choosing from a finite menu · PDF code p. 29 · EPUB c3.xhtml · [C37.bpCeiling](C37.lean#L316)

```lean
theorem bpCeiling (m : bpMenu A) (f : A → Rat)
    (z : Rat) :
    bpTop m f ≤ z ↔ ∀ a, bpHas a m → f a ≤ z
```


## Proposition 4.1 · The value of a sure transition.

If the model draws the pair (r,t) with a single leaf at (s,a), then Q(v,s,a) = r+v(t) for any v.

Checked inline · 4. The action value of waiting · PDF code p. 32 · EPUB c4.xhtml · [C37.bpSure](C37.lean#L357)

```lean
theorem bpSure (M : bpWorld S A) (v : S → Rat)
    (s t : S) (a : A) (r : Rat)
    (h : M.draw s a = .leaf (r,t)) :
    bpQ M v s a = r + v t
```


## Exercise 4.2 · Pay to wait.

In the stock problem at true, compute the score of selling, the score of waiting and the backed up value.

Checked inline · 4. The action value of waiting · PDF code p. 34 · EPUB c4.xhtml · [C37.bpWait](C37.lean#L384)

```lean
theorem bpWait :
    let v : Bool → Rat := fun s => if s then 12 else 0
    bpQ bpStock v true true = 4 ∧
    bpQ bpStock v true false = 5 ∧
    bpB bpStock v true = 5
```


## Lemma 4.3 · Propagate one allowance.

Suppose u(t) ≤ v(t)+c at every state t. Then Q(u,s,a) ≤ Q(v,s,a)+c for every s and a.

Checked inline · 4. The action value of waiting · PDF code p. 35 · EPUB c4.xhtml · [C37.bpQBound](C37.lean#L403)

```lean
theorem bpQBound (M : bpWorld S A) (u v : S → Rat)
    (c : Rat) (h : ∀ t, u t ≤ v t+c)
    (s : S) (a : A) :
    bpQ M u s a ≤ bpQ M v s a+c
```


## Exercise 4.4 · Ordered continuations.

Show that u ≤ v at every state implies Q(u,s,a) ≤ Q(v,s,a) at every input.

Checked inline · 4. The action value of waiting · PDF code p. 35 · EPUB c4.xhtml · [C37.bpQMono](C37.lean#L418)

```lean
theorem bpQMono (M : bpWorld S A) (u v : S → Rat)
    (h : ∀ t, u t ≤ v t) (s : S) (a : A) :
    bpQ M u s a ≤ bpQ M v s a
```

- Checked inside [C37.bpQMono / b](C37.lean#L421) · `:= bpQBound M u v 0 (fun t => by have := h t grind) s a`

## Theorem 5.1 · The terminal bill is paid once.

If f(t) ≤ g(t)+c at every terminal state, the n-step return with terminal f is at most the n-step return with terminal g plus c, at every state and under the same policy.

Checked inline · 5. Evaluating a policy by its clock · PDF code p. 38 · EPUB c5.xhtml · [C37.bpRunBound](C37.lean#L454)

```lean
theorem bpRunBound (M : bpWorld S A) (π : bpPolicy M)
    (f g : S → Rat) (c : Rat) (h : ∀ t, f t ≤ g t+c)
    (n : Nat) : ∀ s,
    bpRun M π f n s ≤ bpRun M π g n s+c
```


## Exercise 5.2 · A fixed bonus.

Prove that increasing every terminal value by the same c increases the return by exactly c for every horizon and policy.

Checked inline · 5. Evaluating a policy by its clock · PDF code p. 39 · EPUB c5.xhtml · [C37.bpBonus](C37.lean#L470)

```lean
theorem bpBonus (M : bpWorld S A) (π : bpPolicy M)
    (g : S → Rat) (c : Rat) (n : Nat) (s : S) :
    bpRun M π (fun x => g x+c) n s =
      bpRun M π g n s+c
```

- Checked inside [C37.bpBonus / a](C37.lean#L475) · `:= bpRunBound M π f g c (fun _ => Rat.le_refl) n s`
- Checked inside [C37.bpBonus / b](C37.lean#L477) · `:= bpRunBound M π g f (-c) (fun x => by unfold f grind) n s`

## Lemma 5.3 · The final contract.

At any horizon j ≤ n the combined policy with switch n earns exactly the return of the second policy ρ with the same terminal bill.

Checked inline · 5. Evaluating a policy by its clock · PDF code p. 40 · EPUB c5.xhtml · [C37.bpFinal](C37.lean#L506)

```lean
theorem bpFinal (M : bpWorld S A) (π ρ : bpPolicy M)
    (g : S → Rat) (n j : Nat) (h : j ≤ n) :
    bpRun M (bpJoin π ρ n) g j = bpRun M ρ g j
```


## Exercise 5.4 · The handover value.

Prove that the combined run of m+n steps equals the m-step run of π with terminal payment J(ρ,g,n), as functions of the starting state.

Checked inline · 5. Evaluating a policy by its clock · PDF code p. 41 · EPUB c5.xhtml · [C37.bpSplit](C37.lean#L521)

```lean
theorem bpSplit (M : bpWorld S A) (π ρ : bpPolicy M)
    (g : S → Rat) (m n : Nat) :
    bpRun M (bpJoin π ρ n) g (m+n) =
      bpRun M π (bpRun M ρ g n) m
```


## Theorem 6.1 · Upper bound on every policy.

For all horizons n and states s, J(π,g,n,s) ≤ V(n,s) for every deterministic Markov policy π.

Checked inline · 6. Constructing an optimal policy · PDF code p. 44 · EPUB c6.xhtml · [C37.bpDominates](C37.lean#L565)

```lean
theorem bpDominates (M : bpWorld S A) (g : S → Rat)
    (π : bpPolicy M) (n : Nat) :
    ∀ s, bpRun M π g n s ≤ bpV M g n s
```


## Exercise 6.2 · Verify an arbitrary tie rule.

Suppose a policy π attains the score V(k+1,s) when tested with continuation V(k) at each index k and state s. Show that the entire n-step return function of π equals V(n).

Checked inline · 6. Constructing an optimal policy · PDF code p. 45 · EPUB c6.xhtml · [C37.bpAttains](C37.lean#L581)

```lean
theorem bpAttains (M : bpWorld S A) (g : S → Rat)
    (π : bpPolicy M)
    (h : ∀ k s, bpQ M (bpV M g k) s (π.act k s) =
      bpV M g (k+1) s) (n : Nat) :
    bpRun M π g n = bpV M g n
```


## Theorem 6.3 · Finite-horizon optimality.

The specific greedy policy earns V(n) at every horizon n. At every n and state s its return is at least that of every deterministic Markov policy with the same bill.

Checked inline · 6. Constructing an optimal policy · PDF code p. 46 · EPUB c6.xhtml · [C37.bpOptimal](C37.lean#L602)

```lean
theorem bpOptimal (M : bpWorld S A) (g : S → Rat) :
    (∀ n, bpRun M (bpGreedy M g) g n = bpV M g n) ∧
    (∀ π n s, bpRun M π g n s ≤
      bpRun M (bpGreedy M g) g n s)
```

- Checked inside [C37.bpOptimal / e](C37.lean#L606) · `:= bpAttains M g (bpGreedy M g) (fun _ _ => rfl)`

## Exercise 6.4 · A unique value table.

If U(0) = g and U(k+1) = B(U(k)) for all k, show U(n) = V(n) at every horizon.

Checked inline · 6. Constructing an optimal policy · PDF code p. 47 · EPUB c6.xhtml · [C37.bpUnique](C37.lean#L621)

```lean
theorem bpUnique (M : bpWorld S A) (g : S → Rat)
    (U : Nat → S → Rat) (z : U 0 = g)
    (h : ∀ k, U (k+1) = bpB M (U k)) (n : Nat) :
    U n = bpV M g n
```


## Lemma 7.1 · A ceiling on a randomized score.

Let d be an action lottery with every leaf in m. If f(a) ≤ z for each available a, the mean of f under d is at most z.

Checked inline · 7. Can extra memory improve a decision? · PDF code p. 50 · EPUB c7.xhtml · [C37.bpRandomCeiling](C37.lean#L663)

```lean
theorem bpRandomCeiling (d : bpLaw A) (m : bpMenu A)
    (f : A → Rat) (z : Rat)
    (ok : bpAll (fun a => bpHas a m) d)
    (bound : ∀ a, bpHas a m → f a ≤ z) :
    bpMean f d ≤ z
```

- Checked inside [C37.bpRandomCeiling / a](C37.lean#L672) · `:= Rat.mul_le_mul_of_nonneg_left (u ok.1) lo`
- Checked inside [C37.bpRandomCeiling / b](C37.lean#L673) · `:= Rat.mul_le_mul_of_nonneg_left (v ok.2) (show 0 ≤ 1-p by grind)`

## Exercise 7.2 · Include the old controller.

Show that the return function from the sole memory under this embedding equals the original policy evaluation at every horizon.

Checked inline · 7. Can extra memory improve a decision? · PDF code p. 52 · EPUB c7.xhtml · [C37.bpEmbedded](C37.lean#L694)

```lean
theorem bpEmbedded (M : bpWorld S A) (π : bpPolicy M)
    (g : S → Rat) (n : Nat) :
    bpHist M (bpEmbed π) g n () = bpRun M π g n
```


## Theorem 7.3 · Memory and randomization.

The return under any such controller at any initial memory, state and finite horizon is at most V at that state and horizon.

Checked inline · 7. Can extra memory improve a decision? · PDF code p. 53 · EPUB c7.xhtml · [C37.bpHistBound](C37.lean#L716)

```lean
theorem bpHistBound (M : bpWorld S A) (p : bpMemory M H)
    (g : S → Rat) (n : Nat) :
    ∀ h s, bpHist M p g n h s ≤ bpV M g n s
```

- Checked inside [C37.bpHistBound / e](C37.lean#L728) · `:= bpUniform (M.draw s a) (fun z => z.1 + bpHist M p g n (p.update h n s a z) z.2) (fun z => z.1 + bpV M g n z.2) 0 (by intro z have := u (p.update h n s a z) z.2 grind)`

## Exercise 7.4 · The least universal ceiling.

At fixed n and s, prove that a rational z bounds the return for every memory type, controller and starting memory exactly when V(n,s) ≤ z.

Checked inline · 7. Can extra memory improve a decision? · PDF code p. 54 · EPUB c7.xhtml · [C37.bpLeast](C37.lean#L744)

```lean
theorem bpLeast (M : bpWorld S A) (g : S → Rat)
    (n : Nat) (s : S) (z : Rat) :
    (∀ (T : Type) (p : bpMemory M T) (h : T),
      bpHist M p g n h s ≤ z) ↔ bpV M g n s ≤ z
```

- Checked inside [C37.bpLeast / a](C37.lean#L750) · `:= b Unit (bpEmbed (bpGreedy M g)) ()`

## Lemma 8.1 · A repair threshold.

At a continuation with full-speed value x and low-speed value y, the full-speed backup is 4+x. The low-speed backup is 1+y if x−y ≤ 2 and (x+y)/2 otherwise.

Checked inline · 8. A machine worth repairing · PDF code p. 57 · EPUB c8.xhtml · [C37.bpThreshold](C37.lean#L786)

```lean
theorem bpThreshold (v : Bool → Rat) :
    bpB bpPlant v true = 4+v true ∧
    bpB bpPlant v false =
      (if v true-v false ≤ 2 then 1+v false
        else (v true+v false)/2)
```


## Exercise 8.2 · A short maintenance contract.

Compute both values at horizons one and two. Which comparison changes at the second decision horizon?

Checked inline · 8. A machine worth repairing · PDF code p. 58 · EPUB c8.xhtml · [C37.bpTwoShifts](C37.lean#L801)

```lean
theorem bpTwoShifts :
    bpMachine 1 true = 4 ∧ bpMachine 1 false = 1 ∧
    bpMachine 2 true = 8 ∧ bpMachine 2 false = 5/2 ∧
    (bpGreedy bpPlant (fun _ => 0)).act 0 false = false ∧
    (bpGreedy bpPlant (fun _ => 0)).act 1 false = true
```

- Checked inside [C37.bpTwoShifts / a](C37.lean#L806) · `:= bpThreshold (fun _ => 0)`
- Checked inside [C37.bpTwoShifts / b](C37.lean#L807) · `:= bpThreshold (bpMachine 1)`
- Checked inside [C37.bpTwoShifts / pick](C37.lean#L813) · `(v : Bool → Rat) : bpPick (bpQ bpPlant v false) (bpPlant.menu false) = (if v true-v false ≤ 2 then false else true)`
- Checked inside [C37.bpTwoShifts / first](C37.lean#L819) · `:= pick (bpMachine 0)`
- Checked inside [C37.bpTwoShifts / second](C37.lean#L820) · `:= pick (bpMachine 1)`

## Theorem 8.3 · The persistent incentive.

For every k the difference G(k+1)−L(k+1) lies between 3 and 8 inclusive. At the following horizon k+2 the low-speed value is (G(k+1)+L(k+1))/2.

Checked inline · 8. A machine worth repairing · PDF code p. 60 · EPUB c8.xhtml · [C37.bpIncentive](C37.lean#L840)

```lean
theorem bpIncentive (k : Nat) :
    let d := bpMachine (k+1) true - bpMachine (k+1) false
    3 ≤ d ∧ d ≤ 8 ∧ bpMachine (k+2) false =
      (bpMachine (k+1) true+bpMachine (k+1) false)/2
```

- Checked inside [C37.bpIncentive / step](C37.lean#L844) · `(j : Nat) : bpMachine (j+1) true = 4+bpMachine j true ∧ bpMachine (j+1) false = (if bpMachine j true-bpMachine j false ≤ 2 then 1+bpMachine j false else (bpMachine j true+bpMachine j false)/2)`
- Checked inside [C37.bpIncentive / a](C37.lean#L853) · `:= bpTwoShifts`
- Checked inside [C37.bpIncentive / a](C37.lean#L856) · `:= step (k+1)`
- Checked inside [C37.bpIncentive / b](C37.lean#L857) · `:= step (k+2)`

## Exercise 8.4 · The cost of ignoring the clock.

Suppose a deterministic policy takes the same low-speed action at indices 0 and 1. Show that it cannot attain both low-speed optima at horizons one and two.

Checked inline · 8. A machine worth repairing · PDF code p. 62 · EPUB c8.xhtml · [C37.bpClock](C37.lean#L868)

```lean
theorem bpClock (π : bpPolicy bpPlant)
    (h : π.act 1 false = π.act 0 false) :
    let J := bpRun bpPlant π (fun _ => 0)
    ¬ (J 1 false = bpMachine 1 false ∧
      J 2 false = bpMachine 2 false)
```

- Checked inside [C37.bpClock / a](C37.lean#L874) · `:= bpTwoShifts`

## Lemma 9.1 · Cancel the immediate reward.

For any u,v and fixed s,a, the difference Q(u,s,a)−Q(v,s,a) is the mean of u(t)−v(t) under the draw at (s,a).

Checked inline · 9. Performance gaps along a trajectory · PDF code p. 65 · EPUB c9.xhtml · [C37.bpCancel](C37.lean#L921)

```lean
theorem bpCancel (M : bpWorld S A) (u v : S → Rat)
    (s : S) (a : A) :
    bpQ M u s a - bpQ M v s a =
      bpMean (fun z => u z.2-v z.2) (M.draw s a)
```


## Exercise 9.2 · Nonnegative charges.

Prove that nonnegative charges at every index and state give a nonnegative account at any horizon and starting state.

Checked inline · 9. Performance gaps along a trajectory · PDF code p. 66 · EPUB c9.xhtml · [C37.bpAccountPos](C37.lean#L937)

```lean
theorem bpAccountPos (M : bpWorld S A) (π : bpPolicy M)
    (c : Nat → S → Rat) (h : ∀ k s, 0 ≤ c k s)
    (n : Nat) : ∀ s, 0 ≤ bpAccount M π c n s
```

- Checked inside [C37.bpAccountPos / a](C37.lean#L944) · `:= bpUniform (M.draw s (π.act n s)) (fun _ => 0) (fun z => bpAccount M π c n z.2) 0 (fun z => by have := u z.2; grind)`
- Checked inside [C37.bpAccountPos / b](C37.lean#L948) · `:= h n s`

## Theorem 9.3 · Account for the entire discrepancy.

If U(0) = g, the expected sum of the debits of U along π is U(n,s)−J(π,g,n,s) for every n and s.

Checked inline · 9. Performance gaps along a trajectory · PDF code p. 67 · EPUB c9.xhtml · [C37.bpTelescope](C37.lean#L962)

```lean
theorem bpTelescope (M : bpWorld S A) (π : bpPolicy M)
    (U : Nat → S → Rat) (g : S → Rat) (z : U 0 = g)
    (n : Nat) : ∀ s,
    bpAccount M π (bpDebit M π U) n s =
      U n s - bpRun M π g n s
```


## Exercise 9.4 · A performance difference formula.

Using the return table of ρ for U, prove that the account of its debits along π equals the return of ρ minus the return of π.

Checked inline · 9. Performance gaps along a trajectory · PDF code p. 68 · EPUB c9.xhtml · [C37.bpPerformance](C37.lean#L988)

```lean
theorem bpPerformance (M : bpWorld S A) (π ρ : bpPolicy M)
    (g : S → Rat) (n : Nat) (s : S) :
    bpAccount M π (bpDebit M π (bpRun M ρ g)) n s =
      bpRun M ρ g n s - bpRun M π g n s :=
  bpTelescope M π _ g rfl n s
```


## Lemma 10.1 · A transformed lottery.

Reading f on the outputs of a lottery transformed by F gives the same mean as reading x mapped to f(F(x)) on the original lottery.

Checked inline · 10. Potential shaping and the terminal bill · PDF code p. 71 · EPUB c10.xhtml · [C37.bpRead](C37.lean#L1025)

```lean
theorem bpRead (F : X → Y) (f : Y → Rat) (d : bpLaw X) :
    bpMean f (bpMap F d) = bpMean (fun x => f (F x)) d
```


## Exercise 10.2 · What remains after one step?

Compute the transformed action score at continuation v−Φ. Show it is the original score at v minus Φ(s).

Checked inline · 10. Potential shaping and the terminal bill · PDF code p. 72 · EPUB c10.xhtml · [C37.bpShapeQ](C37.lean#L1039)

```lean
theorem bpShapeQ (M : bpWorld S A) (v φ : S → Rat)
    (s : S) (a : A) :
    bpQ (bpShape M φ) (bpLess v φ) s a =
      bpQ M v s a - φ s
```

- Checked inside [C37.bpShapeQ / e](C37.lean#L1045) · `: (fun z : Rat × S => z.1+φ z.2-φ s+(v z.2-φ z.2)) = (fun z => z.1+v z.2-φ s)`

## Theorem 10.3 · Potential shaping with a boundary correction.

For any deterministic policy, the transformed return with terminal g−Φ is its original return minus Φ of the starting state. In particular the difference between the returns of two copied policies at the same starting state equals the original difference.

Checked inline · 10. Potential shaping and the terminal bill · PDF code p. 73 · EPUB c10.xhtml · [C37.bpBoundary](C37.lean#L1070)

```lean
theorem bpBoundary (M : bpWorld S A) (g φ : S → Rat)
    (n : Nat) :
    let T := fun π : bpPolicy M =>
      bpRun (bpShape M φ) (bpCopy π φ) (bpLess g φ) n
    (∀ π, T π = bpLess (bpRun M π g n) φ) ∧
    (∀ π ρ s, T π s - T ρ s =
      bpRun M π g n s - bpRun M ρ g n s)
```

- Checked inside [C37.bpBoundary / h](C37.lean#L1078) · `(π : bpPolicy M) : T π = bpLess (bpRun M π g n) φ`

## Exercise 10.4 · Reversing the preference.

Prove that selling strictly beats waiting at the original zero bill, while waiting strictly beats selling under the specified shaping if the terminal bill is left at zero.

Checked inline · 10. Potential shaping and the terminal bill · PDF code p. 75 · EPUB c10.xhtml · [C37.bpOmit](C37.lean#L1101)

```lean
theorem bpOmit :
    let φ : Bool → Rat := fun s => if s then 12 else 0
    let f := fun _ : Bool => (0 : Rat)
    bpQ bpStock f true false < bpQ bpStock f true true ∧
    bpQ (bpShape bpStock φ) f true true <
      bpQ (bpShape bpStock φ) f true false
```

- Checked inside [C37.bpOmit / e](C37.lean#L1112) · `: f = bpLess φ φ`
- Checked inside [C37.bpOmit / h](C37.lean#L1117) · `:= bpWait`

## Theorem 11.1 · Compare maxima with an allowance.

Suppose that whenever a occurs in menu m it also occurs in menu r and f(a) ≤ g(a)+c. Then Top(m,f) ≤ Top(r,g)+c.

Checked inline · 11. Envelopes for the Bellman operator · PDF code p. 77 · EPUB c11.xhtml · [C37.bpMenuBound](C37.lean#L1137)

```lean
theorem bpMenuBound (m r : bpMenu A) (f g : A → Rat)
    (c : Rat) (h : ∀ a, bpHas a m →
      bpHas a r ∧ f a ≤ g a+c) :
    bpTop m f ≤ bpTop r g+c
```

- Checked inside [C37.bpMenuBound / t](C37.lean#L1142) · `:= bpMax r g _ a`

## Exercise 11.2 · One Bellman step.

Given u(t) ≤ v(t)+c for all states, show that B(u)(s) ≤ B(v)(s)+c in the same world for all s.

Checked inline · 11. Envelopes for the Bellman operator · PDF code p. 78 · EPUB c11.xhtml · [C37.bpBStep](C37.lean#L1152)

```lean
theorem bpBStep (M : bpWorld S A) (u v : S → Rat)
    (c : Rat) (h : ∀ t, u t ≤ v t+c) (s : S) :
    bpB M u s ≤ bpB M v s+c
```


## Theorem 11.3 · A terminal envelope at every horizon.

Suppose l ≤ f(t)−g(t) ≤ u for all t. At every n and s the value with terminal f minus the value with terminal g lies in the same interval.

Checked inline · 11. Envelopes for the Bellman operator · PDF code p. 80 · EPUB c11.xhtml · [C37.bpEnvelope](C37.lean#L1170)

```lean
theorem bpEnvelope (M : bpWorld S A) (f g : S → Rat)
    (l u : Rat) (h : ∀ t, l ≤ f t-g t ∧ f t-g t ≤ u)
    (n : Nat) (s : S) :
    l ≤ bpV M f n s-bpV M g n s ∧
      bpV M f n s-bpV M g n s ≤ u
```

- Checked inside [C37.bpEnvelope / step](C37.lean#L1175) · `(v w : S → Rat) (c : Rat) (e : ∀ t, v t ≤ w t+c) (k : Nat) : ∀ t, bpV M v k t ≤ bpV M w k t+c`
- Checked inside [C37.bpEnvelope / a](C37.lean#L1181) · `:= step f g u (fun t => by have := h t grind) n s`
- Checked inside [C37.bpEnvelope / b](C37.lean#L1184) · `:= step g f (-l) (fun t => by have := h t grind) n s`

## Exercise 11.4 · A bound on relative values.

At arbitrary states s and t, compare the value difference from s to t under terminal f with the same difference under terminal g. Under the preceding hypotheses show that the first difference exceeds the second by at most u−l.

Checked inline · 11. Envelopes for the Bellman operator · PDF code p. 81 · EPUB c11.xhtml · [C37.bpWidth](C37.lean#L1197)

```lean
theorem bpWidth (M : bpWorld S A) (f g : S → Rat)
    (l u : Rat) (h : ∀ t, l ≤ f t-g t ∧ f t-g t ≤ u)
    (n : Nat) (s t : S) :
    bpV M f n s-bpV M f n t ≤
      bpV M g n s-bpV M g n t + (u-l)
```

- Checked inside [C37.bpWidth / a](C37.lean#L1202) · `:= (bpEnvelope M f g l u h n s).2`
- Checked inside [C37.bpWidth / b](C37.lean#L1203) · `:= (bpEnvelope M f g l u h n t).1`

## Lemma 12.1 · Combine two accounts.

For sequences x and y, the budget for their pointwise sum at n equals the sum of the two budgets at n.

Checked inline · 12. Certifying a table of guesses · PDF code p. 84 · EPUB c12.xhtml · [C37.bpBudgetAdd](C37.lean#L1230)

```lean
theorem bpBudgetAdd (x y : Nat → Rat) (n : Nat) :
    bpBudget (fun k => x k+y k) n =
      bpBudget x n + bpBudget y n
```


## Proposition 12.2 · Compare submitted tables.

If U(k+1) ≤ B(U(k))+x(k) and B(W(k)) ≤ W(k+1)+y(k) throughout, with the stated boundary comparison, then U(n) ≤ W(n)+b+S(x,n)+S(y,n) everywhere.

Checked inline · 12. Certifying a table of guesses · PDF code p. 85 · EPUB c12.xhtml · [C37.bpAccum](C37.lean#L1245)

```lean
theorem bpAccum (M : bpWorld S A)
    (U W : Nat → S → Rat) (x y : Nat → Rat) (b : Rat)
    (z : ∀ s, U 0 s ≤ W 0 s+b)
    (a : ∀ k s, U (k+1) s ≤ bpB M (U k) s+x k)
    (d : ∀ k s, bpB M (W k) s ≤ W (k+1) s+y k)
    (n : Nat) : ∀ s, U n s ≤ W n s+b+
      bpBudget x n+bpBudget y n
```

- Checked inside [C37.bpAccum / p](C37.lean#L1260) · `:= bpBStep M (U n) (W n) (b+bpBudget x n+bpBudget y n) (fun t => by have := h t grind) s`
- Checked inside [C37.bpAccum / q](C37.lean#L1264) · `:= a n s`
- Checked inside [C37.bpAccum / r](C37.lean#L1265) · `:= d n s`

## Exercise 12.3 · Separate the signs.

Let U(0) = g. Suppose U(k+1) ≤ B(U(k))+x(k) and B(U(k)) ≤ U(k+1)+y(k) everywhere. Prove U(n) ≤ V(n)+S(x,n) and V(n) ≤ U(n)+S(y,n) at every state.

Checked inline · 12. Certifying a table of guesses · PDF code p. 87 · EPUB c12.xhtml · [C37.bpCheck](C37.lean#L1279)

```lean
theorem bpCheck (M : bpWorld S A) (U : Nat → S → Rat)
    (g : S → Rat) (x y : Nat → Rat) (z : U 0 = g)
    (a : ∀ k s, U (k+1) s ≤ bpB M (U k) s+x k)
    (d : ∀ k s, bpB M (U k) s ≤ U (k+1) s+y k)
    (n : Nat) (s : S) :
    U n s ≤ bpV M g n s+bpBudget x n ∧
    bpV M g n s ≤ U n s+bpBudget y n
```

- Checked inside [C37.bpCheck / e](C37.lean#L1287) · `: bpBudget o n = 0`
- Checked inside [C37.bpCheck / t](C37.lean#L1291) · `(k : Nat) (i : S) : bpV M g (k+1) i = bpB M (bpV M g k) i`
- Checked inside [C37.bpCheck / u](C37.lean#L1293) · `:= bpAccum M U (bpV M g) x o 0 (by intro i; rw [z, bpV]; grind) a (by intro k i; rw [t]; unfold o; grind) n s`
- Checked inside [C37.bpCheck / v](C37.lean#L1296) · `:= bpAccum M (bpV M g) U o y 0 (by intro i; rw [z, bpV]; grind) (by intro k i; rw [t]; unfold o; grind) d n s`

## Exercise 12.4 · No loss in the cumulative bound.

Fix e and put U(k,s) = V(k,s)+S(e,k). Show that the residual at every state and index k is exactly e(k).

Checked inline · 12. Certifying a table of guesses · PDF code p. 88 · EPUB c12.xhtml · [C37.bpTight](C37.lean#L1309)

```lean
theorem bpTight (M : bpWorld S A) (g : S → Rat)
    (e : Nat → Rat) (k : Nat) (s : S) :
    let U := fun n t => bpV M g n t+bpBudget e n
    U (k+1) s - bpB M (U k) s = e k
```

- Checked inside [C37.bpTight / a](C37.lean#L1314) · `:= bpEnvelope M (U k) (bpV M g k) (bpBudget e k) (bpBudget e k) (by intro t; unfold U; grind) 1 s`

## Lemma 13.1 · The cost of a noisy choice.

For the two score tables just described, Top(m,f) ≤ f(b)+x+y where b is the winner chosen by Pick under w.

Checked inline · 13. Choosing with approximate scores · PDF code p. 90 · EPUB c13.xhtml · [C37.bpNoisy](C37.lean#L1338)

```lean
theorem bpNoisy (m : bpMenu A) (f w : A → Rat)
    (x y : Rat)
    (h : ∀ a, bpHas a m → f a ≤ w a+x ∧ w a ≤ f a+y) :
    bpTop m f ≤ f (bpPick w m)+x+y
```

- Checked inside [C37.bpNoisy / p](C37.lean#L1342) · `:= bpMenuBound m m f w x (fun a ha => ⟨ha, (h a ha).1⟩)`
- Checked inside [C37.bpNoisy / q](C37.lean#L1344) · `:= (h _ (bpMember m w)).2`

## Exercise 13.2 · A strict margin.

Let a be available and suppose that for every other available b we have f(b)+x+y < f(a). Under the two estimates above show that Pick under w returns a.

Checked inline · 13. Choosing with approximate scores · PDF code p. 91 · EPUB c13.xhtml · [C37.bpMargin](C37.lean#L1356)

```lean
theorem bpMargin (m : bpMenu A) (f w : A → Rat)
    (x y : Rat)
    (h : ∀ a, bpHas a m → f a ≤ w a+x ∧ w a ≤ f a+y)
    (a : A) (ha : bpHas a m)
    (d : ∀ b, bpHas b m → b ≠ a → f b+x+y < f a) :
    bpPick w m = a
```

- Checked inside [C37.bpMargin / p](C37.lean#L1362) · `:= bpNoisy m f w x y h`
- Checked inside [C37.bpMargin / q](C37.lean#L1363) · `:= bpMax m f a ha`
- Checked inside [C37.bpMargin / r](C37.lean#L1364) · `:= d _ (bpMember m w)`

## Theorem 13.3 · A budget for acting on estimates.

Suppose the scores w(k,s) have allowances x(k), y(k) against Q with continuation V(k) for every available action. At horizon n the optimal return exceeds the return of this estimated policy by at most S(x,n)+S(y,n) in every state.

Checked inline · 13. Choosing with approximate scores · PDF code p. 93 · EPUB c13.xhtml · [C37.bpPlanBound](C37.lean#L1384)

```lean
theorem bpPlanBound (M : bpWorld S A) (g : S → Rat)
    (w : Nat → S → A → Rat) (x y : Nat → Rat)
    (h : ∀ k s a, bpHas a (M.menu s) →
      bpQ M (bpV M g k) s a ≤ w k s a+x k ∧
      w k s a ≤ bpQ M (bpV M g k) s a+y k)
    (n : Nat) : ∀ s,
    bpV M g n s ≤ bpRun M (bpPlan M w) g n s +
      (bpBudget x n + bpBudget y n)
```

- Checked inside [C37.bpPlanBound / b](C37.lean#L1400) · `: bpV M g (n+1) s ≤ bpQ M (bpV M g n) s a+x n+y n`
- Checked inside [C37.bpPlanBound / c](C37.lean#L1403) · `:= bpQBound M _ _ (bpBudget x n+bpBudget y n) u s a`

## Exercise 13.4 · Simultaneous extremes.

For every rational e ≥ 0 find scores on two actions with both estimation errors bounded by e for which the true optimum minus the true score of the estimated winner is exactly 2e.

Checked inline · 13. Choosing with approximate scores · PDF code p. 95 · EPUB c13.xhtml · [C37.bpTwice](C37.lean#L1418)

```lean
theorem bpTwice (e : Rat) (h : 0 ≤ e) :
    let m := bpMenu.pair (.tip false) (.tip true)
    ∃ f w : Bool → Rat,
      (∀ a, f a ≤ w a+e ∧ w a ≤ f a+e) ∧
      bpTop m f - f (bpPick w m) = 2*e
```

- Checked inside [C37.bpTwice / p](C37.lean#L1430) · `:= bpMax m f true (Or.inr rfl)`
- Checked inside [C37.bpTwice / b](C37.lean#L1431) · `: bpTop m f ≤ e`
- Checked inside [C37.bpTwice / t](C37.lean#L1436) · `: bpPick w m = false`

## Lemma 14.1 · The range of a return.

Under the mean reward assumption, the zero-bill return of any deterministic policy with k steps lies between 0 and L(k) at every state.

Checked inline · 14. Moving between two models · PDF code p. 98 · EPUB c14.xhtml · [C37.bpRunRange](C37.lean#L1473)

```lean
theorem bpRunRange (M : bpWorld S A) (b : bpUnit M)
    (π : bpPolicy M) (k : Nat) :
    bpRange k (bpRun M π bpZ k)
```

- Checked inside [C37.bpRunRange / a](C37.lean#L1482) · `:= b s _ (π.ok k s)`
- Checked inside [C37.bpRunRange / p](C37.lean#L1483) · `:= bpQMono M bpZ (bpRun M π bpZ k) (fun t => (u t).1) s (π.act k s)`
- Checked inside [C37.bpRunRange / q](C37.lean#L1485) · `:= bpQBound M (bpRun M π bpZ k) bpZ (bpLength k) (fun t => by have := (u t).2 change bpRun M π bpZ k t ≤ 0+bpLength k grind) s (π.act k s)`

## Exercise 14.2 · Replay the same policy.

Assume both mean reward bounds and the relation from M to N under e. For policies with identical instructions show that the return in M is at most the return in N plus e(n) at every horizon n and state.

Checked inline · 14. Moving between two models · PDF code p. 101 · EPUB c14.xhtml · [C37.bpReplay](C37.lean#L1516)

```lean
theorem bpReplay (M N : bpWorld S A)
    (b : bpUnit M) (c : bpUnit N) (e : Nat → Rat)
    (d : bpRelated M N e) (π : bpPolicy M)
    (ρ : bpPolicy N) (h : π.act = ρ.act) (n : Nat) :
    ∀ s, bpRun M π bpZ n s ≤ bpRun N ρ bpZ n s + e n
```

- Checked inside [C37.bpReplay / p](C37.lean#L1529) · `:= (d.2 n _ _ (bpRunRange M b π n) (bpRunRange N c ρ n) u s _ (π.ok n s)).2`

## Proposition 14.3 · Compare the optimal values.

Under the same model assumptions, the optimal return in M is at most the optimal return in N plus e(n) at every horizon and state.

Checked inline · 14. Moving between two models · PDF code p. 102 · EPUB c14.xhtml · [C37.bpModel](C37.lean#L1542)

```lean
theorem bpModel (M N : bpWorld S A)
    (b : bpUnit M) (c : bpUnit N) (e : Nat → Rat)
    (d : bpRelated M N e) (n : Nat) :
    ∀ s, bpV M bpZ n s ≤ bpV N bpZ n s + e n
```

- Checked inside [C37.bpModel / r](C37.lean#L1546) · `(W : bpWorld S A) (w : bpUnit W) (k : Nat) : bpRange k (bpV W bpZ k)`

## Exercise 14.4 · The cost of deployment.

Let M relate to N under e and N to M under f, with both mean reward bounds. Suppose the policy π in M has the instructions of the greedy policy in N for bill zero. Prove that at horizon n the optimum in M exceeds the return of π by at most e(n)+f(n) in any state.

Checked inline · 14. Moving between two models · PDF code p. 103 · EPUB c14.xhtml · [C37.bpDeploy](C37.lean#L1571)

```lean
theorem bpDeploy (M N : bpWorld S A)
    (b : bpUnit M) (c : bpUnit N) (e f : Nat → Rat)
    (d : bpRelated M N e) (r : bpRelated N M f)
    (π : bpPolicy M) (h : π.act = (bpGreedy N bpZ).act)
    (n : Nat) (s : S) :
    bpV M bpZ n s - bpRun M π bpZ n s ≤ e n + f n
```

- Checked inside [C37.bpDeploy / a](C37.lean#L1577) · `:= bpModel M N b c e d n s`
- Checked inside [C37.bpDeploy / q](C37.lean#L1578) · `:= bpReplay N M c b f r _ π h.symm n s`

## Lemma 15.1 · One shared step.

Let u and v take values from zero to L(k), with u ≤ v+c everywhere. Under the shared component assumption and for any available action, Q in M at u is at most Q in N at v plus p L(k)+(1−p)c.

Checked inline · 15. The price of an incorrect transition · PDF code p. 107 · EPUB c15.xhtml · [C37.bpSharedStep](C37.lean#L1617)

```lean
theorem bpSharedStep (M N : bpWorld S A) (p : Rat)
    (l : 0 ≤ p) (h : p ≤ 1) (d : bpShare M N p l h)
    (k : Nat) (u v : S → Rat) (c : Rat)
    (a : bpRange k u) (b : bpRange k v)
    (e : ∀ t, u t ≤ v t+c)
    (s : S) (i : A) (ok : bpHas i (M.menu s)) :
    bpQ M u s i ≤ bpQ N v s i +
      (p * bpLength k + (1-p)*c)
```

- Checked inside [C37.bpSharedStep / f](C37.lean#L1626) · `:= bpUniform x (bpReadout u) (bpReadout bpZ) (bpLength k) (fun w => by have := (a w.2).2 unfold bpReadout bpZ grind)`
- Checked inside [C37.bpSharedStep / g](C37.lean#L1631) · `:= bpUniform y (bpReadout bpZ) (bpReadout v) 0 (fun w => by have := (b w.2).1 unfold bpReadout bpZ grind)`
- Checked inside [C37.bpSharedStep / q](C37.lean#L1636) · `:= bpUniform z (bpReadout u) (bpReadout v) c (fun w => by have := e w.2 unfold bpReadout grind)`
- Checked inside [C37.bpSharedStep / r](C37.lean#L1641) · `: bpMean (bpReadout u) x ≤ bpMean (bpReadout v) y + bpLength k`
- Checked inside [C37.bpSharedStep / t](C37.lean#L1643) · `:= Rat.mul_le_mul_of_nonneg_left r l`
- Checked inside [C37.bpSharedStep / j](C37.lean#L1644) · `:= Rat.mul_le_mul_of_nonneg_left q (show 0 ≤ 1-p by grind)`

## Exercise 15.2 · A bound with no unknown continuation.

Assume both mean reward bounds and the shared component condition. Show M relates to N under H and that the optimal zero-bill return in M is at most the corresponding optimum in N plus H(n) for every state and horizon.

Checked inline · 15. The price of an incorrect transition · PDF code p. 109 · EPUB c15.xhtml · [C37.bpSimulation](C37.lean#L1657)

```lean
theorem bpSimulation (M N : bpWorld S A) (p : Rat)
    (l : 0 ≤ p) (h : p ≤ 1) (d : bpShare M N p l h)
    (a : bpUnit M) (b : bpUnit N) :
    bpRelated M N (bpRisk p) ∧
    ∀ n s, bpV M bpZ n s ≤
      bpV N bpZ n s + bpRisk p n
```

- Checked inside [C37.bpSimulation / r](C37.lean#L1663) · `: bpRelated M N (bpRisk p)`

## Proposition 15.3 · Check the witness.

For any rational p in the unit interval, the start-enabled and start-disabled models both satisfy the mean reward bounds and have the required shared component.

Checked inline · 15. The price of an incorrect transition · PDF code p. 110 · EPUB c15.xhtml · [C37.bpWitness](C37.lean#L1691)

```lean
theorem bpWitness (p : Rat) (l : 0 ≤ p) (h : p ≤ 1) :
    let J := bpJump p l h
    bpUnit (J true) ∧ bpUnit (J false) ∧
      bpShare (J true) (J false) p l h
```

- Checked inside [C37.bpWitness / u](C37.lean#L1696) · `(a : Bool) : bpUnit (J a)`

## Exercise 15.4 · Exact sharpness at every horizon.

In the pair just constructed, prove that the optimal return from idle in the start-enabled model minus the corresponding return in the start-disabled model equals H(n) for every n.

Checked inline · 15. The price of an incorrect transition · PDF code p. 112 · EPUB c15.xhtml · [C37.bpSharp](C37.lean#L1714)

```lean
theorem bpSharp (p : Rat) (l : 0 ≤ p) (h : p ≤ 1)
    (n : Nat) :
    bpV (bpJump p l h true) bpZ n false -
      bpV (bpJump p l h false) bpZ n false = bpRisk p n
```

- Checked inside [C37.bpSharp / step](C37.lean#L1719) · `(a s : Bool) (k : Nat) : let r : Rat`
- Checked inside [C37.bpSharp / t](C37.lean#L1723) · `: V true n true = bpLength n ∧ V true n false = bpRisk p n ∧ V false n false = 0`
- Checked inside [C37.bpSharp / a](C37.lean#L1728) · `:= step true true n`
- Checked inside [C37.bpSharp / b](C37.lean#L1729) · `:= step true false n`
- Checked inside [C37.bpSharp / c](C37.lean#L1730) · `:= step false false n`

## Exercise 16.1 · A known destination.

Show that reading the entry at u is a law.

Checked inline · 16. Discounting a transition · PDF code p. 115 · EPUB c16.xhtml · [C37.dpPointLaw](C37.lean#L1777)

```lean
theorem dpPointLaw (u : S) : DpLaw (dpPoint u) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
   fun _ _ h => h u⟩

def dpBlend (t : Rat) (L R : DpRead S) : DpRead S :=
  fun f => (1 - t) * L f + t * R f
```


## Proposition 16.2 · A binary mixture.

Let L and R be laws and let 0 ≤ t ≤ 1. The reader (1 − t)L + tR is a law.

Checked inline · 16. Discounting a transition · PDF code p. 116 · EPUB c16.xhtml · [C37.dpBlendLaw](C37.lean#L1792)

```lean
theorem dpBlendLaw {L R : DpRead S} (l : DpLaw L)
    (r : DpLaw R) {t : Rat} (a : 0 ≤ t) (b : t ≤ 1) :
    DpLaw (dpBlend t L R)
```

- Checked inside [C37.dpBlendLaw / x](C37.lean#L1806) · `:= Rat.mul_le_mul_of_nonneg_left (l.mono f g h) (show 0 ≤ 1 - t by grind)`
- Checked inside [C37.dpBlendLaw / y](C37.lean#L1808) · `:= Rat.mul_le_mul_of_nonneg_left (r.mono f g h) a`

## Exercise 16.3 · Signed differences.

Prove that a law applied to f − g gives Lf − Lg.

Checked inline · 16. Discounting a transition · PDF code p. 117 · EPUB c16.xhtml · [C37.dpDiff](C37.lean#L1822)

```lean
theorem dpDiff {L : DpRead S} (l : DpLaw L)
    (f g : DpTable S) :
    L (fun s => f s - g s) = L f - L g
```

- Checked inside [C37.dpDiff / k](C37.lean#L1825) · `:= l.add f (fun s => -1 * g s)`
- Checked inside [C37.dpDiff / h](C37.lean#L1827) · `(x : Rat) : -1 * x = -x`

## Lemma 16.4 · Passing a ceiling through a law.

If f(s) ≤ g(s) + b at every state, then Lf ≤ Lg + b for any law L and any rational b.

Checked inline · 16. Discounting a transition · PDF code p. 118 · EPUB c16.xhtml · [C37.dpShift](C37.lean#L1836)

```lean
theorem dpShift {L : DpRead S} (l : DpLaw L)
    {f g : DpTable S} {b : Rat}
    (h : ∀ s, f s ≤ g s + b) : L f ≤ L g + b
```

- Checked inside [C37.dpShift / k](C37.lean#L1839) · `:= l.mono f (fun s => g s + b) h`

## Lemma 17.1 · Search with an incumbent.

For any table f, incumbent x and list J of states, there is a state among x and J whose value dominates the values of x and every member of J.

Checked inline · 17. The largest discrepancy · PDF code p. 121 · EPUB c17.xhtml · [C37.dpSearch](C37.lean#L1875)

```lean
theorem dpSearch (f : DpTable S) (x : S) (J : List S) :
    ∃ z, (z = x ∨ z ∈ J) ∧ f x ≤ f z ∧
      ∀ y ∈ J, f y ≤ f z
```


## Exercise 17.2 · Certifying attainment.

Show that a state x and a list covering every state suffice for Peak(S), even if names are repeated.

Checked inline · 17. The largest discrepancy · PDF code p. 122 · EPUB c17.xhtml · [C37.dpCover](C37.lean#L1902)

```lean
theorem dpCover (x : S) (J : List S)
    (h : ∀ s, s ∈ J) : DpPeak S
```


## Exercise 17.3 · The price of one step.

Suppose d < 1, z ≤ dz + e and e ≤ (1 − d)b. Prove z ≤ b.

Checked inline · 17. The largest discrepancy · PDF code p. 123 · EPUB c17.xhtml · [C37.dpPrice](C37.lean#L1918)

```lean
theorem dpPrice {d z e b : Rat} (a : d < 1)
    (h : z ≤ d * z + e) (p : e ≤ (1 - d) * b) :
    z ≤ b
```


## Theorem 17.4 · Discounted maximum principle.

Assume Peak(S), laws Lₛ and 0 ≤ d < 1. Suppose x(s) − y(s) ≤ d times the difference Lₛx − Lₛy, plus e, at every s. If e ≤ (1 − d)b, then x(s) ≤ y(s) + b everywhere.

Checked inline · 17. The largest discrepancy · PDF code p. 124 · EPUB c17.xhtml · [C37.dpMaximum](C37.lean#L1932)

```lean
theorem dpMaximum (peak : DpPeak S) (L : S → DpRead S)
    (l : ∀ s, DpLaw (L s)) {d e b : Rat}
    (a : 0 ≤ d) (c : d < 1) {x y : DpTable S}
    (h : ∀ s, x s - y s ≤ d * (L s x - L s y) + e)
    (p : e ≤ (1 - d)*b) (s : S) : x s ≤ y s + b
```

- Checked inside [C37.dpMaximum / k](C37.lean#L1939) · `: L u x ≤ L u y + z`
- Checked inside [C37.dpMaximum / m](C37.lean#L1942) · `: x i - y i ≤ z`
- Checked inside [C37.dpMaximum / n](C37.lean#L1944) · `:= Rat.mul_le_mul_of_nonneg_left (show L u x - L u y ≤ z by grind) a`
- Checked inside [C37.dpMaximum / m](C37.lean#L1946) · `: z ≤ d*z + e`
- Checked inside [C37.dpMaximum / j](C37.lean#L1947) · `:= h u`
- Checked inside [C37.dpMaximum / r](C37.lean#L1950) · `:= dpPrice c m p`
- Checked inside [C37.dpMaximum / t](C37.lean#L1951) · `: x s - y s ≤ z`

## Exercise 18.1 · Keeping the same decision.

Show that Q(x,s,a) − Q(y,s,a) equals d times the difference P(s,a)x − P(s,a)y.

Checked inline · 18. A value as an equation · PDF code p. 128 · EPUB c18.xhtml · [C37.dpCancel](C37.lean#L1997)

```lean
theorem dpCancel (M : DpModel S A) (x y : DpTable S)
    (s : S) (a : A) :
    dpQ M x s a - dpQ M y s a =
      M.d * (M.P s a x - M.P s a y)
```


## Exercise 18.2 · The direction of an update.

Given x ≤ y pointwise, prove Q(x,s,a) ≤ Q(y,s,a) for every state and action.

Checked inline · 18. A value as an equation · PDF code p. 128 · EPUB c18.xhtml · [C37.dpMono](C37.lean#L2010)

```lean
theorem dpMono (M : DpModel S A) (h : ∀ s, x s ≤ y s)
    (s : S) (a : A) : dpQ M x s a ≤ dpQ M y s a
```

- Checked inside [C37.dpMono / j](C37.lean#L2012) · `:= (M.law s a).mono x y h`

## Theorem 18.3 · Comparison for a fixed policy.

Under Peak(S), if x(s) ≤ Q(x,s,p(s)) and Q(y,s,p(s)) ≤ y(s) at every state, then x ≤ y.

Checked inline · 18. A value as an equation · PDF code p. 129 · EPUB c18.xhtml · [C37.dpCompare](C37.lean#L2026)

```lean
theorem dpCompare (peak : DpPeak S)
    (lo : ∀ s, x s ≤ dpQ M x s (p s))
    (hi : ∀ s, dpQ M y s (p s) ≤ y s)
    (s : S) : x s ≤ y s
```

- Checked inside [C37.dpCompare / h](C37.lean#L2030) · `(i : S) : x i - y i ≤ M.d * (M.P i (p i) x - M.P i (p i) y) + 0`
- Checked inside [C37.dpCompare / a](C37.lean#L2033) · `:= lo i`
- Checked inside [C37.dpCompare / b](C37.lean#L2034) · `:= hi i`
- Checked inside [C37.dpCompare / t](C37.lean#L2036) · `:= dpMaximum peak (fun i => M.P i (p i)) (fun i => M.law i (p i)) M.low M.high h (b := 0) (by grind only) s`

## Corollary 18.4 · Uniqueness.

Under Peak(S), two evaluations of the same policy are equal.

Checked inline · 18. A value as an equation · PDF code p. 130 · EPUB c18.xhtml · [C37.dpUnique](C37.lean#L2047)

```lean
theorem dpUnique (peak : DpPeak S)
    (a : DpEval M p x) (b : DpEval M p y) : x = y
```

- Checked inside [C37.dpUnique / k](C37.lean#L2050) · `(v w : DpTable S) (e : DpEval M p v) (f : DpEval M p w) : v s ≤ w s`

## Theorem 19.1 · Policy improvement.

Assume Peak(S). Let q have evaluation w. For any v, if q has nonnegative advantage relative to v at every state, then v(s) ≤ Q(v,s,q(s)) ≤ w(s) for every s.

Checked inline · 19. Which action should change? · PDF code p. 133 · EPUB c19.xhtml · [C37.dpImprove](C37.lean#L2087)

```lean
theorem dpImprove (peak : DpPeak S) (b : DpEval M q w)
    (h : ∀ s, 0 ≤ dpAdv M v s (q s)) (s : S) :
    v s ≤ dpQ M v s (q s) ∧ dpQ M v s (q s) ≤ w s
```

- Checked inside [C37.dpImprove / lo](C37.lean#L2090) · `(i : S) : v i ≤ dpQ M v i (q i)`
- Checked inside [C37.dpImprove / k](C37.lean#L2091) · `:= h i`
- Checked inside [C37.dpImprove / hi](C37.lean#L2094) · `(i : S) : dpQ M w i (q i) ≤ w i`
- Checked inside [C37.dpImprove / r](C37.lean#L2097) · `:= dpMono M (dpCompare peak lo hi) s (q s)`

## Exercise 19.2 · Strictness at a changed state.

Under the hypotheses of Theorem 19.1, suppose q has strictly positive advantage at u. Show v(u) < w(u).

Checked inline · 19. Which action should change? · PDF code p. 134 · EPUB c19.xhtml · [C37.dpStrict](C37.lean#L2109)

```lean
theorem dpStrict (peak : DpPeak S) (b : DpEval M q w)
    (h : ∀ s, 0 ≤ dpAdv M v s (q s)) (u : S)
    (a : 0 < dpAdv M v u (q u)) : v u < w u
```

- Checked inside [C37.dpStrict / k](C37.lean#L2112) · `:= (dpImprove peak b h u).2`

## Proposition 19.3 · Greedy selection.

If Peak(A) holds for the action type, each v admits a greedy policy.

Checked inline · 19. Which action should change? · PDF code p. 134 · EPUB c19.xhtml · [C37.dpSelect](C37.lean#L2126)

```lean
theorem dpSelect (M : DpModel S A) (v : DpTable S)
    (a : DpPeak A) : ∃ q, DpGreedy M q v
```


## Exercise 19.4 · No hidden loss in a greedy step.

Let v evaluate p and let q be greedy for v. Show that the advantage of q is nonnegative everywhere, even when several actions tie for the largest score.

Checked inline · 19. Which action should change? · PDF code p. 135 · EPUB c19.xhtml · [C37.dpNonneg](C37.lean#L2140)

```lean
theorem dpNonneg (a : DpEval M p v)
    (g : DpGreedy M q v) (s : S) :
    0 ≤ dpAdv M v s (q s)
```

- Checked inside [C37.dpNonneg / h](C37.lean#L2143) · `:= g s (p s)`

## Lemma 20.1 · All actions test below the table.

A certified policy and table satisfy Q(v,s,a) ≤ v(s) for every action a at every state s.

Checked inline · 20. A certificate for every policy · PDF code p. 137 · EPUB c20.xhtml · [C37.dpCeiling](C37.lean#L2172)

```lean
theorem dpCeiling (c : DpCert M p v) (s : S) (a : A) :
    dpQ M v s a ≤ v s
```

- Checked inside [C37.dpCeiling / h](C37.lean#L2174) · `:= c.2 s a`

## Theorem 20.2 · Verification.

Under Peak(S) a certified table dominates every evaluated competitor.

Checked inline · 20. A certificate for every policy · PDF code p. 138 · EPUB c20.xhtml · [C37.dpOptimal](C37.lean#L2184)

```lean
theorem dpOptimal (peak : DpPeak S) (c : DpCert M p v) :
    DpTop M v
```


## Exercise 20.3 · A converse with evaluation access.

Assume Peak(S), Peak(A) and existence of an evaluation for every policy. If v evaluates p and dominates every evaluated competitor, prove that p and v are certified.

Checked inline · 20. A certificate for every policy · PDF code p. 139 · EPUB c20.xhtml · [C37.dpConverse](C37.lean#L2205)

```lean
theorem dpConverse (peak : DpPeak S) (menu : DpPeak A)
    (solve : ∀ q, ∃ w, DpEval M q w) (e : DpEval M p v)
    (h : DpTop M v) : DpCert M p v
```

- Checked inside [C37.dpConverse / k](C37.lean#L2212) · `:= (dpImprove peak a (dpNonneg e g) s).2`

## Exercise 20.4 · The entire set of optimal evaluations.

Assume Peak(S). Let p and v be certified. For a policy q with evaluation w, prove that w equals v if and only if Q(v,s,q(s)) = v(s) at every state.

Checked inline · 20. A certificate for every policy · PDF code p. 140 · EPUB c20.xhtml · [C37.dpTies](C37.lean#L2226)

```lean
theorem dpTies (peak : DpPeak S) (_c : DpCert M p v)
    (e : DpEval M q w) :
    w = v ↔ ∀ s, dpQ M v s (q s) = v s
```


## Exercise 21.1 · No return to a smaller value.

Assume Peak(S) and a legal record. For i ≤ j prove vᵢ(s) ≤ vⱼ(s) at every state s.

Checked inline · 21. Exact policy iteration · PDF code p. 143 · EPUB c21.xhtml · [C37.dpAscent](C37.lean#L2260)

```lean
theorem dpAscent {p : Nat → S → A} {v : Nat → DpTable S}
    (peak : DpPeak S) (r : DpRun M p v) (i j : Nat)
    (h : i ≤ j) (s : S) : v i s ≤ v j s
```

- Checked inside [C37.dpAscent / a](C37.lean#L2265) · `: i = 0`
- Checked inside [C37.dpAscent / e](C37.lean#L2272) · `:= dpNonneg (r j).1 (r j).2`
- Checked inside [C37.dpAscent / k](C37.lean#L2273) · `:= dpImprove peak (r (j+1)).1 e s`

## Theorem 21.2 · A repeated policy certifies the earlier visit.

Assume Peak(S) and a legal record. If pᵢ = pⱼ for i < j then pᵢ and vᵢ are certified.

Checked inline · 21. Exact policy iteration · PDF code p. 144 · EPUB c21.xhtml · [C37.dpAgain](C37.lean#L2283)

```lean
theorem dpAgain {p : Nat → S → A} {v : Nat → DpTable S}
    (peak : DpPeak S) (r : DpRun M p v) {i j : Nat}
    (h : i < j) (k : p i = p j) : DpCert M (p i) (v i)
```

- Checked inside [C37.dpAgain / e](C37.lean#L2286) · `:= (r j).1`
- Checked inside [C37.dpAgain / a](C37.lean#L2288) · `:= dpUnique peak e (r i).1`
- Checked inside [C37.dpAgain / g](C37.lean#L2291) · `:= (r i).2`
- Checked inside [C37.dpAgain / t](C37.lean#L2292) · `:= dpNonneg (r i).1 g`
- Checked inside [C37.dpAgain / m](C37.lean#L2293) · `:= (dpImprove peak (r (i+1)).1 t s).2`
- Checked inside [C37.dpAgain / n](C37.lean#L2294) · `:= dpAscent peak r (i+1) j h s`

## Exercise 21.3 · One more entry than names.

Suppose a sequence has its entries from index 0 through n in a list of length n. Find indices i < j ≤ n with equal entries.

Checked inline · 21. Exact policy iteration · PDF code p. 145 · EPUB c21.xhtml · [C37.dpRepeat](C37.lean#L2309)

```lean
theorem dpRepeat {B : Type} (n : Nat) (J : List B)
    (f : Nat → B) (k : J.length = n)
    (h : ∀ i, i ≤ n → f i ∈ J) :
    ∃ i j, i < j ∧ j ≤ n ∧ f i = f j
```

- Checked inside [C37.dpRepeat / q](C37.lean#L2316) · `:= h 0 (by omega)`
- Checked inside [C37.dpRepeat / e](C37.lean#L2322) · `: (J.erase (f 0)).length = n`
- Checked inside [C37.dpRepeat / g](C37.lean#L2325) · `(j : Nat) (b : j ≤ n) : f (j+1) ∈ J.erase (f 0)`
- Checked inside [C37.dpRepeat / z](C37.lean#L2327) · `: f (j+1) ≠ f 0`

## Theorem 21.4 · Finite search bound.

Under Peak(S) let a list J cover all policies in a legal record. At some index i strictly less than the length of J, the policy and its evaluation are certified.

Checked inline · 21. Exact policy iteration · PDF code p. 146 · EPUB c21.xhtml · [C37.dpStop](C37.lean#L2339)

```lean
theorem dpStop {p : Nat → S → A} {v : Nat → DpTable S}
    (peak : DpPeak S) (r : DpRun M p v)
    (J : List (S → A)) (h : ∀ i, p i ∈ J) :
    ∃ i, i < J.length ∧ DpCert M (p i) (v i)
```


## Lemma 22.1 · An ordered residual budget.

Assume Peak(S). If the residual of y minus the residual of x for p is at most e everywhere and e ≤ (1 − d)b, then x ≤ y + b pointwise.

Checked inline · 22. A residual and its price · PDF code p. 148 · EPUB c22.xhtml · [C37.dpBudget](C37.lean#L2370)

```lean
theorem dpBudget (peak : DpPeak S) {e b : Rat}
    (h : ∀ s, dpRes M p y s - dpRes M p x s ≤ e)
    (k : e ≤ (1 - M.d)*b) : ∀ s, x s ≤ y s + b
```

- Checked inside [C37.dpBudget / m](C37.lean#L2376) · `:= h s`

## Exercise 22.2 · A lower check for a chosen policy.

Assume Peak(S) and let w evaluate q. If the residual of x for q is at least −e everywhere and e ≤ (1 − d)b, prove x ≤ w + b pointwise.

Checked inline · 22. A residual and its price · PDF code p. 149 · EPUB c22.xhtml · [C37.dpLower](C37.lean#L2387)

```lean
theorem dpLower (peak : DpPeak S) (ev : DpEval M q w)
    {e b : Rat} (h : ∀ s, -e ≤ dpRes M q x s)
    (k : e ≤ (1 - M.d)*b) : ∀ s, x s ≤ w s + b
```

- Checked inside [C37.dpLower / t](C37.lean#L2392) · `:= h s`

## Theorem 22.3 · Loss against any evaluated policy.

Assume Peak(S). Let w evaluate q, and let v evaluate any competitor p. Suppose every action has advantage at most f relative to x, and q has advantage at least −e everywhere relative to x. If e ≤ (1 − d)b and f ≤ (1 − d)c then v ≤ w + b + c pointwise.

Checked inline · 22. A residual and its price · PDF code p. 150 · EPUB c22.xhtml · [C37.dpReport](C37.lean#L2407)

```lean
theorem dpReport (peak : DpPeak S) (a : DpEval M p v)
    (m : DpEval M q w) {e f b c : Rat}
    (hi : ∀ s j, dpAdv M x s j ≤ f)
    (lo : ∀ s, -e ≤ dpRes M q x s)
    (k : e ≤ (1-M.d)*b) (l : f ≤ (1-M.d)*c)
    (s : S) : v s ≤ w s + b + c
```

- Checked inside [C37.dpReport / j](C37.lean#L2413) · `(i : S) : dpRes M p x i - dpRes M p v i ≤ f`
- Checked inside [C37.dpReport / t](C37.lean#L2414) · `:= hi i (p i)`
- Checked inside [C37.dpReport / r](C37.lean#L2418) · `:= dpBudget peak j l s`
- Checked inside [C37.dpReport / t](C37.lean#L2419) · `:= dpLower peak m lo k s`

## Exercise 22.4 · Both charges can be necessary.

In the single depot problem with b,c ≥ 0, show that the two constant policies have values c and −b respectively. At the zero table verify the upper allowance (1 − d)c for every action and the exact lower residual −(1 − d)b for the second policy. Show that the value gap is b + c.

Checked inline · 22. A residual and its price · PDF code p. 152 · EPUB c22.xhtml · [C37.dpSharp](C37.lean#L2443)

```lean
theorem dpSharp (d b c : Rat) (a : 0 ≤ d) (h : d < 1)
    (l : 0 ≤ b) (r : 0 ≤ c) :
    let N := dpLoop d b c a h
    DpEval N (fun _ => true) (fun _ => c) ∧
    DpEval N (fun _ => false) (fun _ => -b) ∧
    (∀ s j, dpAdv N (fun _ => 0) s j ≤ (1-d)*c) ∧
    dpAdv N (fun _ => 0) () false = -(1-d)*b ∧
    c - (-b) = b + c
```

- Checked inside [C37.dpSharp / z](C37.lean#L2451) · `: 0 ≤ 1 - d`
- Checked inside [C37.dpSharp / k](C37.lean#L2452) · `:= Rat.mul_nonneg z l`
- Checked inside [C37.dpSharp / m](C37.lean#L2453) · `:= Rat.mul_nonneg z r`

## Exercise 23.1 · A one-sided score estimate.

If x ≤ y + e everywhere, show Q(x,s,a) ≤ Q(y,s,a) + de for each state and action.

Checked inline · 23. An approximate greedy step · PDF code p. 155 · EPUB c23.xhtml · [C37.dpQBound](C37.lean#L2489)

```lean
theorem dpQBound (M : DpModel S A) {e : Rat}
    (h : ∀ s, x s ≤ y s + e) (s : S) (a : A) :
    dpQ M x s a ≤ dpQ M y s a + M.d*e
```

- Checked inside [C37.dpQBound / k](C37.lean#L2492) · `:= Rat.mul_le_mul_of_nonneg_left (dpShift (M.law s a) h) M.low`

## Proposition 23.2 · Transfer of approximate greediness.

Suppose x is in a band of width e around v and q is within η of greedy for x. Then q is within η + 2de of greedy for v.

Checked inline · 23. An approximate greedy step · PDF code p. 155 · EPUB c23.xhtml · [C37.dpTransfer](C37.lean#L2503)

```lean
theorem dpTransfer {e η : Rat} (h : DpBand x v e)
    (g : DpNear M q x η) :
    DpNear M q v (η + 2*M.d*e)
```

- Checked inside [C37.dpTransfer / j](C37.lean#L2507) · `:= dpQBound M h.2 s a`
- Checked inside [C37.dpTransfer / k](C37.lean#L2508) · `:= g s a`
- Checked inside [C37.dpTransfer / t](C37.lean#L2509) · `:= dpQBound M h.1 s (q s)`

## Exercise 23.3 · Limiting a backward step.

Assume Peak(S). Suppose v evaluates p and w evaluates q. If q is within δ of greedy for v and δ ≤ (1 − d)b, prove v ≤ w + b everywhere.

Checked inline · 23. An approximate greedy step · PDF code p. 157 · EPUB c23.xhtml · [C37.dpDrop](C37.lean#L2522)

```lean
theorem dpDrop (peak : DpPeak S)
    (a : DpEval M p v) (c : DpEval M q w)
    {δ b : Rat} (g : DpNear M q v δ)
    (h : δ ≤ (1-M.d)*b) : ∀ s, v s ≤ w s + b
```

- Checked inside [C37.dpDrop / k](C37.lean#L2528) · `:= g s (p s)`

## Theorem 23.4 · Contraction with an allowance.

Under the hypotheses of Exercise 23.3 let u evaluate j and assume u ≤ v + D pointwise. Then u ≤ w + dD + b pointwise.

Checked inline · 23. An approximate greedy step · PDF code p. 158 · EPUB c23.xhtml · [C37.dpStep](C37.lean#L2545)

```lean
theorem dpStep (peak : DpPeak S) {j : S → A}
    (a : DpEval M p v) (c : DpEval M q w)
    (t : DpEval M j u) {δ b D : Rat}
    (g : DpNear M q v δ) (h : δ ≤ (1-M.d)*b)
    (z : ∀ s, u s ≤ v s + D) (s : S) :
    u s ≤ w s + M.d*D + b
```

- Checked inside [C37.dpStep / i](C37.lean#L2551) · `:= dpQBound M z s (j s)`
- Checked inside [C37.dpStep / l](C37.lean#L2553) · `:= g s (j s)`
- Checked inside [C37.dpStep / k](C37.lean#L2554) · `:= dpQBound M (dpDrop peak a c g h) s (q s)`

## Theorem 24.1 · A schedule of errors.

Assume Peak(S) and evaluations vᵢ of policies pᵢ. Suppose p at i + 1 is within δᵢ of greedy for vᵢ, with δᵢ ≤ (1 − d)bᵢ. If u evaluates a benchmark and u ≤ v₀ + D everywhere, then u ≤ vₙ + Rₙ everywhere, where R₀ = D and R at i + 1 equals dRᵢ + bᵢ.

Checked inline · 24. Error across several improvements · PDF code p. 160 · EPUB c24.xhtml · [C37.dpSchedule](C37.lean#L2581)

```lean
theorem dpSchedule (peak : DpPeak S) {j : S → A}
    {p : Nat → S → A} {v : Nat → DpTable S}
    (a : ∀ i, DpEval M (p i) (v i)) (t : DpEval M j u)
    {δ b : Nat → Rat} {D : Rat}
    (g : ∀ i, DpNear M (p (i+1)) (v i) (δ i))
    (h : ∀ i, δ i ≤ (1-M.d)*b i)
    (z : ∀ s, u s ≤ v 0 s + D) (n : Nat) :
    ∀ s, u s ≤ v n s + dpRoll M.d D b n
```

- Checked inside [C37.dpSchedule / k](C37.lean#L2593) · `:= dpStep peak (a i) (a (i+1)) t (g i) (h i) ih s`

## Exercise 24.2 · A constant charge.

For a charge (1 − d)W at every step, show that the budget after n steps is W + dⁿ(D − W).

Checked inline · 24. Error across several improvements · PDF code p. 162 · EPUB c24.xhtml · [C37.dpFlat](C37.lean#L2608)

```lean
theorem dpFlat (d D W : Rat) (n : Nat) :
    dpRoll d D (fun _ => (1-d)*W) n =
      W + d^n*(D-W)
```


## Exercise 24.3 · Forgetting an early charge.

For two initial bounds D and E followed by the same sequence of charges, prove that the difference of the budgets after n steps is dⁿ(D − E).

Checked inline · 24. Error across several improvements · PDF code p. 163 · EPUB c24.xhtml · [C37.dpForget](C37.lean#L2627)

```lean
theorem dpForget (d D E : Rat) (b : Nat → Rat) (n : Nat) :
    dpRoll d D b n - dpRoll d E b n = d^n*(D-E)
```


## Corollary 24.4 · The uniform error bound.

Assume Peak(S), evaluations as in Theorem 24.1 and the same initial bound. Suppose each search uses a table xᵢ in a band of width e around vᵢ and returns a policy within η of greedy for xᵢ. If η + 2de ≤ (1 − d)²W, then u(s) ≤ vₙ(s) + W + dⁿ(D − W) at every state.

Checked inline · 24. Error across several improvements · PDF code p. 164 · EPUB c24.xhtml · [C37.dpUniform](C37.lean#L2649)

```lean
theorem dpUniform (peak : DpPeak S) {j : S → A}
    {p : Nat → S → A} {v x : Nat → DpTable S}
    (a : ∀ i, DpEval M (p i) (v i)) (t : DpEval M j u)
    {e η D W : Rat} (l : ∀ i, DpBand (x i) (v i) e)
    (g : ∀ i, DpNear M (p (i+1)) (x i) η)
    (h : η + 2*M.d*e ≤ (1-M.d)^2*W)
    (z : ∀ s, u s ≤ v 0 s + D) (n : Nat) (s : S) :
    u s ≤ v n s + W + M.d^n*(D-W)
```

- Checked inside [C37.dpUniform / k](C37.lean#L2657) · `(i : Nat) : η + 2*M.d*e ≤ (1-M.d)*((1-M.d)*W)`
- Checked inside [C37.dpUniform / m](C37.lean#L2660) · `:= dpSchedule (b := fun _ => (1-M.d)*W) peak a t (fun i => dpTransfer (l i) (g i)) k z n s`

## Proposition 25.1 · Excluding an action.

Under these two error bounds, suppose action a at state s scores strictly more at v than the score of action b plus η + 2de. Then q(s) cannot equal b.

Checked inline · 25. When the action is stable · PDF code p. 167 · EPUB c25.xhtml · [C37.dpExclude](C37.lean#L2682)

```lean
theorem dpExclude {e η : Rat} (l : DpBand x v e)
    (g : DpNear M q x η) (s : S) (a b : A)
    (h : dpQ M v s b + (η + 2*M.d*e) < dpQ M v s a) :
    q s ≠ b
```

- Checked inside [C37.dpExclude / m](C37.lean#L2687) · `:= dpTransfer l g s a`

## Exercise 25.2 · Exact recovery.

Let p and v be certified. Suppose x is in a band of width e around v and q is within η of greedy for x. At every state require each action different from p(s) to have score at v strictly below v(s) − (η + 2de). Prove q = p.

Checked inline · 25. When the action is stable · PDF code p. 168 · EPUB c25.xhtml · [C37.dpRecover](C37.lean#L2701)

```lean
theorem dpRecover (c : DpCert M p v)
    {e η : Rat} (l : DpBand x v e)
    (g : DpNear M q x η)
    (h : ∀ s a, a ≠ p s →
      dpQ M v s a < v s - (η + 2*M.d*e)) : q = p
```

- Checked inside [C37.dpRecover / j](C37.lean#L2709) · `:= h s (q s) k`
- Checked inside [C37.dpRecover / t](C37.lean#L2710) · `: dpQ M v s (q s) + (η + 2*M.d*e) < dpQ M v s (p s)`

## Exercise 25.3 · The reference gap.

Prove that always taking false with the zero table is certified in the two-state problem. Compute the score of true at the zero table and verify that the estimated table lies in a band of width one around zero.

Checked inline · 25. When the action is stable · PDF code p. 170 · EPUB c25.xhtml · [C37.dpForkGap](C37.lean#L2740)

```lean
theorem dpForkGap :
    DpCert dpFork (fun _ => false) (fun _ => 0) ∧
    (∀ s, dpQ dpFork (fun _ => 0) s true = -1) ∧
    DpBand dpEstimate (fun _ => 0) 1
```


## Counterexample 25.4 · Equality at the threshold.

At the estimated table both scores equal −1/2. Always taking true is greedy for that table and has true evaluation −2 everywhere.

Checked inline · 25. When the action is stable · PDF code p. 171 · EPUB c25.xhtml · [C37.dpForkTie](C37.lean#L2765)

```lean
theorem dpForkTie :
    (∀ s a, dpQ dpFork dpEstimate s a = -1/2) ∧
    DpGreedy dpFork (fun _ => true) dpEstimate ∧
    DpEval dpFork (fun _ => true) (fun _ => -2)
```


## Exercise 26.1 · A pair of weights.

For any states i and j and nonnegative weights a and b, prove that the reader f ↦ af(i) + bf(j) satisfies the three load properties of additivity, homogeneity and order preservation.

Checked inline · 26. Discounted occupancy · PDF code p. 174 · EPUB c26.xhtml · [C37.dpWeights](C37.lean#L2818)

```lean
theorem dpWeights (i j : S) {a b : Rat}
    (l : 0 ≤ a) (r : 0 ≤ b) :
    DpLoad (fun f => a*f i + b*f j)
```

- Checked inside [C37.dpWeights / u](C37.lean#L2827) · `:= Rat.mul_le_mul_of_nonneg_left (h i) l`
- Checked inside [C37.dpWeights / v](C37.lean#L2828) · `:= Rat.mul_le_mul_of_nonneg_left (h j) r`

## Proposition 26.2 · The cost of a constant.

For an occupancy D and any constant c, the reading of the constant table multiplied by 1 − d is c.

Checked inline · 26. Discounted occupancy · PDF code p. 176 · EPUB c26.xhtml · [C37.dpMass](C37.lean#L2841)

```lean
theorem dpMass (o : DpOcc M p μ D) (c : Rat) :
    (1-M.d)*D (fun _ => c) = c
```

- Checked inside [C37.dpMass / h](C37.lean#L2843) · `: dpNext M p (fun _ => c) = (fun _ => c)`
- Checked inside [C37.dpMass / k](C37.lean#L2846) · `:= o.flow (fun _ => c)`

## Exercise 26.3 · A uniform occupancy bound.

If f ≤ e everywhere and e ≤ (1 − d)b, prove D f ≤ b for an occupancy D.

Checked inline · 26. Discounted occupancy · PDF code p. 176 · EPUB c26.xhtml · [C37.dpLoadBound](C37.lean#L2856)

```lean
theorem dpLoadBound (o : DpOcc M p μ D)
    {f : DpTable S} {e b : Rat}
    (h : ∀ s, f s ≤ e) (k : e ≤ (1-M.d)*b) : D f ≤ b
```

- Checked inside [C37.dpLoadBound / t](C37.lean#L2860) · `:= M.high`

## Theorem 26.4 · Two measurements of a return.

Let v evaluate p and D be its occupancy from μ. Then the initial reading μ v equals D applied to the table of immediate rewards of p.

Checked inline · 26. Discounted occupancy · PDF code p. 177 · EPUB c26.xhtml · [C37.dpReturn](C37.lean#L2876)

```lean
theorem dpReturn (a : DpEval M p v) (o : DpOcc M p μ D) :
    μ v = D (fun s => M.r s (p s))
```

- Checked inside [C37.dpReturn / k](C37.lean#L2879) · `: (fun s => r s + M.d*dpNext M p v s) = v`
- Checked inside [C37.dpReturn / j](C37.lean#L2881) · `:= o.add r (fun s => M.d*dpNext M p v s)`

## Theorem 27.1 · Exact residual accounting.

Suppose v evaluates p and D is its occupancy from μ. For any x, the reading under D of the residual of x for p equals μ v − μ x.

Checked inline · 27. The performance difference · PDF code p. 180 · EPUB c27.xhtml · [C37.dpAccount](C37.lean#L2903)

```lean
theorem dpAccount (a : DpEval M p v) (o : DpOcc M p μ D)
    (x : DpTable S) : D (dpRes M p x) = μ v - μ x
```

- Checked inside [C37.dpAccount / k](C37.lean#L2906) · `: (fun s => dpRes M p x s + x s) = (fun s => r s + M.d * dpNext M p x s)`
- Checked inside [C37.dpAccount / h](C37.lean#L2911) · `:= o.add (dpRes M p x) x`
- Checked inside [C37.dpAccount / t](C37.lean#L2914) · `: μ v = D r`

## Theorem 27.2 · Performance difference.

If v evaluates p, w evaluates q and E is the occupancy of q from μ, then the change μ w − μ v equals E applied to the advantages of q relative to v.

Checked inline · 27. The performance difference · PDF code p. 181 · EPUB c27.xhtml · [C37.dpPerformance](C37.lean#L2927)

```lean
theorem dpPerformance (_a : DpEval M p v)
    (b : DpEval M q w) (o : DpOcc M q μ E) :
    μ w - μ v = E (fun s => dpAdv M v s (q s)) :=
  (dpAccount b o v).symm
```


## Exercise 27.3 · A common reference.

Suppose v and w evaluate p and q, whose occupancies from μ are D and E. For every x, show that the reading of its candidate residual under E minus the reading of its incumbent residual under D equals μ w − μ v.

Checked inline · 27. The performance difference · PDF code p. 182 · EPUB c27.xhtml · [C37.dpCommon](C37.lean#L2942)

```lean
theorem dpCommon (a : DpEval M p v) (b : DpEval M q w)
    (l : DpOcc M p μ D) (r : DpOcc M q μ E)
    (x : DpTable S) :
    E (dpRes M q x) - D (dpRes M p x) = μ w - μ v
```


## Exercise 27.4 · A signed lower certificate.

Under the hypotheses of Theorem 27.2, let f be a pointwise lower bound on the candidate advantages. Show that any number c with c ≤ E f satisfies μ v + c ≤ μ w.

Checked inline · 27. The performance difference · PDF code p. 183 · EPUB c27.xhtml · [C37.dpSigned](C37.lean#L2959)

```lean
theorem dpSigned (a : DpEval M p v) (b : DpEval M q w)
    (o : DpOcc M q μ E) (f : DpTable S) (c : Rat)
    (h : ∀ s, f s ≤ dpAdv M v s (q s)) (k : c ≤ E f) :
    μ v + c ≤ μ w
```

- Checked inside [C37.dpSigned / j](C37.lean#L2963) · `:= o.mono f (fun s => dpAdv M v s (q s)) h`

## Exercise 28.1 · One step of the change.

If w evaluates q, show that Δ = A + dRΔ for every v.

Checked inline · 28. Moving the sampling law · PDF code p. 185 · EPUB c28.xhtml · [C37.dpLocal](C37.lean#L2988)

```lean
theorem dpLocal (b : DpEval M q w) (v : DpTable S) :
    dpDelta w v = fun s =>
      dpRes M q v s + M.d * dpNext M q (dpDelta w v) s
```

- Checked inside [C37.dpLocal / h](C37.lean#L2992) · `:= b s`

## Theorem 28.2 · The exact correction.

Suppose v and w evaluate p and q and D is the occupancy of p from μ. Then μ w − μ v equals D A plus d times the difference D(RΔ) − D(PΔ).

Checked inline · 28. Moving the sampling law · PDF code p. 186 · EPUB c28.xhtml · [C37.dpCorrect](C37.lean#L3008)

```lean
theorem dpCorrect (_a : DpEval M p v)
    (b : DpEval M q w) (o : DpOcc M p μ D) :
    μ w - μ v = D (dpRes M q v) + M.d *
      (D (dpNext M q (dpDelta w v)) -
       D (dpNext M p (dpDelta w v)))
```

- Checked inside [C37.dpCorrect / k](C37.lean#L3014) · `:= o.add (dpRes M q v) (fun s => M.d * dpNext M q z s)`
- Checked inside [C37.dpCorrect / m](C37.lean#L3017) · `: μ z = μ w - μ v`

## Exercise 28.3 · An envelope from advantages.

Assume Peak(S). Let v and w evaluate p and q. If the candidate advantages lie in the interval from −e to e and e ≤ (1 − d)B, prove w − v lies between −B and B everywhere.

Checked inline · 28. Moving the sampling law · PDF code p. 187 · EPUB c28.xhtml · [C37.dpEnvelope](C37.lean#L3031)

```lean
theorem dpEnvelope (peak : DpPeak S) (_a : DpEval M p v)
    (b : DpEval M q w) {e B : Rat}
    (h : ∀ s, -e ≤ dpRes M q v s ∧ dpRes M q v s ≤ e)
    (l : e ≤ (1-M.d)*B) (s : S) :
    -B ≤ dpDelta w v s ∧ dpDelta w v s ≤ B
```

- Checked inside [C37.dpEnvelope / k](C37.lean#L3036) · `(i : S) : dpRes M q v i - dpRes M q w i ≤ e`
- Checked inside [C37.dpEnvelope / j](C37.lean#L3037) · `:= (h i).2`
- Checked inside [C37.dpEnvelope / j](C37.lean#L3041) · `:= dpBudget peak k l s`
- Checked inside [C37.dpEnvelope / m](C37.lean#L3042) · `:= dpLower peak b (fun i => (h i).1) l s`

## Theorem 28.4 · A sufficient margin.

Under the hypotheses of Exercise 28.3 suppose P f ≤ R f + τ at every state for every table between −B and B. If τ ≤ (1 − d)T, then μ v + D A ≤ μ w + dT for the occupancy D of p from μ.

Checked inline · 28. Moving the sampling law · PDF code p. 189 · EPUB c28.xhtml · [C37.dpMargin](C37.lean#L3056)

```lean
theorem dpMargin (peak : DpPeak S) (a : DpEval M p v)
    (b : DpEval M q w) (o : DpOcc M p μ D) {e B τ T : Rat}
    (h : ∀ s, -e ≤ dpRes M q v s ∧ dpRes M q v s ≤ e)
    (l : e ≤ (1-M.d)*B)
    (r : ∀ f, (∀ s, -B ≤ f s ∧ f s ≤ B) →
      ∀ s, dpNext M p f s ≤ dpNext M q f s + τ)
    (t : τ ≤ (1-M.d)*T) :
    μ v + D (dpRes M q v) ≤ μ w + M.d*T
```

- Checked inside [C37.dpMargin / j](C37.lean#L3065) · `:= o.mono (dpNext M p z) (fun s => dpNext M q z s + τ) (r z (dpEnvelope peak a b h l))`
- Checked inside [C37.dpMargin / c](C37.lean#L3069) · `:= dpLoadBound o (f := fun _ => τ) (fun _ => Rat.le_refl) t`
- Checked inside [C37.dpMargin / m](C37.lean#L3071) · `:= Rat.mul_le_mul_of_nonneg_left (show D (dpNext M p z) ≤ D (dpNext M q z) + T by grind only) M.low`
- Checked inside [C37.dpMargin / k](C37.lean#L3074) · `:= dpCorrect a b o`

## Exercise 29.1 · Admissible destinations.

Check that the destination reader for every state and action is a law whenever 0 ≤ t ≤ 1.

Checked inline · 29. A two-state deployment test · PDF code p. 192 · EPUB c29.xhtml · [C37.dpRouteLaw](C37.lean#L3105)

```lean
theorem dpRouteLaw {t : Rat} (l : 0 ≤ t) (h : t ≤ 1)
    (s a : Bool) : DpLaw (dpRoute t s a)
```


## Exercise 29.2 · The incumbent witnesses.

Verify that the zero table evaluates the old policy and that the reader D f = 2f(H) is its occupancy from H.

Checked inline · 29. A two-state deployment test · PDF code p. 193 · EPUB c29.xhtml · [C37.dpIncumbent](C37.lean#L3137)

```lean
theorem dpIncumbent (t L : Rat) (l : 0 ≤ t) (h : t ≤ 1) :
    DpEval (dpDepot t L l h) dpOld (fun _ => 0) ∧
    DpOcc (dpDepot t L l h) dpOld dpHome dpPast
```

- Checked inside [C37.dpIncumbent / k](C37.lean#L3144) · `: dpPast = fun f => 2*f false + 0*f true`

## Proposition 29.3 · Candidate occupancy weights.

The new policy has occupancy E f = zf(H) + tzf(T) from H. The weights satisfy (1 + t)z = 2 and z > 0.

Checked inline · 29. A two-state deployment test · PDF code p. 195 · EPUB c29.xhtml · [C37.dpCandidate](C37.lean#L3173)

```lean
theorem dpCandidate (t L : Rat) (l : 0 ≤ t) (h : t ≤ 1) :
    DpOcc (dpDepot t L l h) dpNew dpHome (dpFuture t) ∧
    (1+t)*dpVisits t = 2 ∧ 0 < dpVisits t
```

- Checked inside [C37.dpCandidate / a](C37.lean#L3176) · `: 0 < 1+t`
- Checked inside [C37.dpCandidate / k](C37.lean#L3177) · `: (1+t)*dpVisits t = 2`
- Checked inside [C37.dpCandidate / z](C37.lean#L3180) · `: 0 ≤ dpVisits t`
- Checked inside [C37.dpCandidate / b](C37.lean#L3183) · `: 0 < dpVisits t`
- Checked inside [C37.dpCandidate / m](C37.lean#L3192) · `: (1+t)*x*f false = 2*f false`

## Theorem 29.4 · The candidate value.

The new policy has evaluation −2L at T and z(1 − tL) at H.

Checked inline · 29. A two-state deployment test · PDF code p. 196 · EPUB c29.xhtml · [C37.dpDeployed](C37.lean#L3210)

```lean
theorem dpDeployed (t L : Rat) (l : 0 ≤ t) (h : t ≤ 1) :
    DpEval (dpDepot t L l h) dpNew (dpDeployment t L)
```

- Checked inside [C37.dpDeployed / k](C37.lean#L3215) · `: (1+t)*y = 2*(1-t*L)`

## Proposition 30.1 · The missing charge.

In the two-depot model, U = 2 and G = z(1 − tL). Reading the very same advantage under the candidate occupancy gives G.

Checked inline · 30. The price of a rare move · PDF code p. 198 · EPUB c30.xhtml · [C37.dpAudit](C37.lean#L3246)

```lean
theorem dpAudit (t L : Rat) (l : 0 ≤ t) (h : t ≤ 1) :
    let N := dpDepot t L l h
    dpProxy N = 2 ∧
    dpGain t L = dpVisits t * (1-t*L) ∧
    dpFuture t (dpRes N dpNew (fun _ => 0)) = dpGain t L
```


## Exercise 30.2 · Three regimes.

Prove that G is positive when tL < 1, zero when tL = 1 and negative when tL > 1.

Checked inline · 30. The price of a rare move · PDF code p. 199 · EPUB c30.xhtml · [C37.dpRegimes](C37.lean#L3269)

```lean
theorem dpRegimes (t L : Rat) (l : 0 ≤ t) (h : t ≤ 1) :
    (t*L < 1 → 0 < dpGain t L) ∧
    (t*L = 1 → dpGain t L = 0) ∧
    (1 < t*L → dpGain t L < 0)
```

- Checked inside [C37.dpRegimes / z](C37.lean#L3274) · `:= (dpCandidate t L l h).2.2`
- Checked inside [C37.dpRegimes / k](C37.lean#L3282) · `:= Rat.mul_lt_mul_of_pos_left (show 1 - t*L < 0 by grind) z`

## Exercise 30.3 · One chance in eight.

For t = 1/8 and L = 16, compute the two candidate occupancy weights, the surrogate and the true gain. Compute also the overstatement U − G.

Checked inline · 30. The price of a rare move · PDF code p. 201 · EPUB c30.xhtml · [C37.dpEighth](C37.lean#L3296)

```lean
theorem dpEighth :
    let t : Rat := 1/8
    let N := dpDepot t 16 (by grind) (by grind)
    dpVisits t = 16/9 ∧ t*dpVisits t = 2/9 ∧
    dpProxy N = 2 ∧ dpGain t 16 = -16/9 ∧
    dpProxy N - dpGain t 16 = 34/9
```

- Checked inside [C37.dpEighth / l](C37.lean#L3303) · `: 0 ≤ t`
- Checked inside [C37.dpEighth / h](C37.lean#L3304) · `: t ≤ 1`
- Checked inside [C37.dpEighth / k](C37.lean#L3305) · `:= (dpCandidate t 16 l h).2.1`
- Checked inside [C37.dpEighth / a](C37.lean#L3306) · `:= (dpAudit t 16 l h).1`
- Checked inside [C37.dpEighth / b](C37.lean#L3307) · `:= (dpAudit t 16 l h).2.1`

## Theorem 30.4 · Any prescribed shortfall.

Fix a rational probability 0 < t ≤ 1. For every rational B ≥ 0 there exists a nonnegative rational charge L for which the old-occupancy surrogate equals 2 while the true gain is exactly −B.

Checked inline · 30. The price of a rare move · PDF code p. 203 · EPUB c30.xhtml · [C37.dpShortfall](C37.lean#L3325)

```lean
theorem dpShortfall (t B : Rat) (a : 0 < t) (h : t ≤ 1)
    (b : 0 ≤ B) :
    ∃ L, 0 ≤ L ∧
      dpProxy (dpDepot t L (by grind) h) = 2 ∧
      dpGain t L = -B
```

- Checked inside [C37.dpShortfall / l](C37.lean#L3331) · `: 0 ≤ t`
- Checked inside [C37.dpShortfall / k](C37.lean#L3332) · `: t*L = 1 + (1+t)*B/2`
- Checked inside [C37.dpShortfall / c](C37.lean#L3335) · `: 0 ≤ L`
- Checked inside [C37.dpShortfall / m](C37.lean#L3337) · `:= Rat.mul_nonneg (show 0 ≤ 1+t by grind) b`
- Checked inside [C37.dpShortfall / j](C37.lean#L3339) · `:= dpAudit t L l h`
- Checked inside [C37.dpShortfall / m](C37.lean#L3342) · `: (1+t)*dpVisits t*B = 2*B`

## Theorem 31.1 · Joining recordings.

The return of a prefix followed by a suffix equals the return of the prefix with continuation equal to the return of the suffix, using the same discount throughout.

Checked inline · 31. Returns with an unfinished tail · PDF code p. 207 · EPUB c31.xhtml · [C37.tdSplice](C37.lean#L3379)

```lean
theorem tdSplice (g t : Rat) (p s : List TdRow) :
    tdReturn g t (p ++ s) =
      tdReturn g (tdReturn g t s) p
```


## Proposition 31.2 · Boundary error.

For continuations a and b the difference of the returns on a recording of length n is g to the power n times a minus b in parentheses.

Checked inline · 31. Returns with an unfinished tail · PDF code p. 208 · EPUB c31.xhtml · [C37.tdBoundary](C37.lean#L3397)

```lean
theorem tdBoundary (g a b : Rat) (xs : List TdRow) :
    tdReturn g a xs - tdReturn g b xs =
      g ^ xs.length * (a-b)
```


## Exercise 31.3 · Recover the continuation.

Suppose g is positive and two returns on the same list agree. Prove that the continuations agree, even for an empty list.

Checked inline · 31. Returns with an unfinished tail · PDF code p. 209 · EPUB c31.xhtml · [C37.tdRecover](C37.lean#L3416)

```lean
theorem tdRecover (g a b : Rat) (xs : List TdRow)
    (p : 0 < g)
    (h : tdReturn g a xs = tdReturn g b xs) :
    a = b
```

- Checked inside [C37.tdRecover / pos](C37.lean#L3420) · `(n : Nat) : 0 < g ^ n`
- Checked inside [C37.tdRecover / e](C37.lean#L3426) · `:= tdBoundary g a b xs`
- Checked inside [C37.tdRecover / z](C37.lean#L3427) · `: g ^ xs.length * (a-b) = 0`
- Checked inside [C37.tdRecover / l](C37.lean#L3428) · `: a-b ≤ 0`
- Checked inside [C37.tdRecover / r](C37.lean#L3431) · `: 0 ≤ a-b`

## Exercise 31.4 · A false exit.

Evaluate the return of the passage at discount one half, first closing the record with zero and then continuing at eight. Verify that the difference agrees with two discount factors.

Checked inline · 31. Returns with an unfinished tail · PDF code p. 210 · EPUB c31.xhtml · [C37.tdDoor](C37.lean#L3450)

```lean
theorem tdDoor :
    tdReturn (1/2) 0 tdHall = 0 ∧
    tdReturn (1/2) 8 tdHall = 2 ∧
    (2 : Rat) = (1/2)^2 * 8
```


## Exercise 32.1 · Carrying the endpoint.

Prove that the endpoint after two consecutive lists is obtained by using the endpoint after the first as the starting prediction for the second.

Checked inline · 32. Telescoping the prediction errors · PDF code p. 213 · EPUB c32.xhtml · [C37.tdEndAppend](C37.lean#L3486)

```lean
theorem tdEndAppend (u : Rat) (p s : List TdRow) :
    tdEnd u (p ++ s) = tdEnd (tdEnd u p) s
```


## Theorem 32.2 · The path identity.

Discounting the TD errors by the same g used for rewards gives the return continued at the endpoint minus the initial prediction.

Checked inline · 32. Telescoping the prediction errors · PDF code p. 214 · EPUB c32.xhtml · [C37.tdTelescope](C37.lean#L3498)

```lean
theorem tdTelescope (g u : Rat) (xs : List TdRow) :
    tdErrors g g u xs =
      tdReturn g (tdEnd u xs) xs - u
```


## Proposition 32.3 · Splitting a total.

For any error discount d, a prefix of length n contributes its own error total plus d to the power n times the suffix total started at the prefix endpoint.

Checked inline · 32. Telescoping the prediction errors · PDF code p. 215 · EPUB c32.xhtml · [C37.tdSplit](C37.lean#L3518)

```lean
theorem tdSplit (g d u : Rat) (p s : List TdRow) :
    tdErrors g d u (p ++ s) = tdErrors g d u p +
      d ^ p.length * tdErrors g d (tdEnd u p) s
```


## Exercise 32.4 · The entrance prediction.

Start the passage at prediction two and discount one half. Verify that the successive errors are one and minus two, and their discounted sum vanishes.

Checked inline · 32. Telescoping the prediction errors · PDF code p. 216 · EPUB c32.xhtml · [C37.tdCancel](C37.lean#L3538)

```lean
theorem tdCancel :
    tdDelta (1/2) 2 ⟨1,4,1⟩ = 1 ∧
    tdDelta (1/2) 4 ⟨-2,8,1⟩ = -2 ∧
    tdErrors (1/2) (1/2) 2 tdHall = 0
```


## Exercise 33.1 · All the mass.

Show that the total for a constant payoff c is c on every recording, including the empty recording.

Checked inline · 33. A mixture of stopping horizons · PDF code p. 219 · EPUB c33.xhtml · [C37.tdMass](C37.lean#L3574)

```lean
theorem tdMass (g l u c : Rat) (xs : List TdRow) :
    tdStop g l u xs (fun _ => c) = c
```


## Lemma 33.2 · Affine payoffs.

Applying the affine map z ↦ a + b z to a payoff f before taking its total gives a plus b times the original total.

Checked inline · 33. A mixture of stopping horizons · PDF code p. 220 · EPUB c33.xhtml · [C37.tdAffine](C37.lean#L3588)

```lean
theorem tdAffine (g l u a b : Rat) (xs : List TdRow)
    (f : Rat → Rat) :
    tdStop g l u xs (fun z => a + b*f z) =
      a + b * tdStop g l u xs f
```


## Theorem 33.3 · Lambda correction.

Subtracting the starting prediction from the lambda target gives the sum of TD errors calculated with reward discount g and error discount g l.

Checked inline · 33. A mixture of stopping horizons · PDF code p. 221 · EPUB c33.xhtml · [C37.tdLambdaErrors](C37.lean#L3609)

```lean
theorem tdLambdaErrors (g l u : Rat) (xs : List TdRow) :
    tdLambda g l u xs - u = tdErrors g (g*l) u xs
```

- Checked inside [C37.tdLambdaErrors / e](C37.lean#L3616) · `:= tdAffine g l x.v x.r g xs (fun z => z)`

## Exercise 33.4 · Endpoints of the mixture.

On a nonempty recording show that l equal to zero gives the one-step target and l equal to one gives the longest target.

Checked inline · 33. A mixture of stopping horizons · PDF code p. 222 · EPUB c33.xhtml · [C37.tdEndpoints](C37.lean#L3628)

```lean
theorem tdEndpoints (g u : Rat) (x : TdRow)
    (xs : List TdRow) :
    tdLambda g 0 u (x::xs) = x.r + g*x.v ∧
    tdLambda g 1 u (x::xs) =
      tdReturn g (tdEnd u (x::xs)) (x::xs)
```

- Checked inside [C37.tdEndpoints / e](C37.lean#L3636) · `:= tdLambdaErrors g 1 u (x::xs)`

## Theorem 34.1 · The incoming trace.

The backward total from trace z equals the forward total plus g l z times the discounted error sum with error discount g l.

Checked inline · 34. Eligibility and the backward view · PDF code p. 225 · EPUB c34.xhtml · [C37.tdIncoming](C37.lean#L3672)

```lean
theorem tdIncoming (g l z u : Rat) (xs : List TdRow) :
    tdBack g l z u xs = tdFront g l u xs +
      g*l*z * tdErrors g (g*l) u xs
```


## Corollary 34.2 · A single scan.

The backward total with initial trace zero equals the forward total on every recording.

Checked inline · 34. Eligibility and the backward view · PDF code p. 226 · EPUB c34.xhtml · [C37.tdForwardBackward](C37.lean#L3687)

```lean
theorem tdForwardBackward (g l u : Rat)
    (xs : List TdRow) :
    tdBack g l 0 u xs = tdFront g l u xs
```


## Exercise 34.3 · Two visits.

On the passage, start at prediction two and set g and l to one half. Compute the lambda target at the entrance and both total corrections starting with zero trace. Verify that the target is five halves and both totals are minus three halves.

Checked inline · 34. Eligibility and the backward view · PDF code p. 227 · EPUB c34.xhtml · [C37.tdVisits](C37.lean#L3703)

```lean
theorem tdVisits :
    tdLambda (1/2) (1/2) 2 tdHall = 5/2 ∧
    tdFront (1/2) (1/2) 2 tdHall = -3/2 ∧
    tdBack (1/2) (1/2) 0 2 tdHall = -3/2
```


## Exercise 34.4 · A restart audit.

Compare backward totals with incoming traces p and q, all other inputs fixed. Show that their difference is g l times p minus q in parentheses times the discounted error sum on the available recording.

Checked inline · 34. Eligibility and the backward view · PDF code p. 228 · EPUB c34.xhtml · [C37.tdRestart](C37.lean#L3719)

```lean
theorem tdRestart (g l p q u : Rat)
    (xs : List TdRow) :
    tdBack g l p u xs - tdBack g l q u xs =
      g*l*(p-q) * tdErrors g (g*l) u xs
```


## Theorem 35.1 · Dependence on initialization.

For a list of n rewards the moving learner started at p ends above the one started at q by the signed amount k to the power n times the initial difference p minus q.

Checked inline · 35. When the table moves · PDF code p. 231 · EPUB c35.xhtml · [C37.tdCellMemory](C37.lean#L3756)

```lean
theorem tdCellMemory (g a p q : Rat) (rs : List Rat) :
    tdMoving g a p rs - tdMoving g a q rs =
      (1-a*(1-g)) ^ rs.length * (p-q)
```


## Proposition 35.2 · The first correction to freezing.

On two rewards r and s the moving result less the frozen result equals a²(g − 1) times the first TD error.

Checked inline · 35. When the table moves · PDF code p. 232 · EPUB c35.xhtml · [C37.tdSecondOrder](C37.lean#L3777)

```lean
theorem tdSecondOrder (g a q r s : Rat) :
    tdMoving g a q [r,s] - tdFixed g a q [r,s] =
      a^2 * (g-1) * (r + g*q - q)
```


## Exercise 35.3 · An order effect.

Prove that the frozen predictions agree under this reversal. Show that the moving result in order r,s less the moving result in order s,r equals a²(g − 1)(r − s).

Checked inline · 35. When the table moves · PDF code p. 233 · EPUB c35.xhtml · [C37.tdSwap](C37.lean#L3791)

```lean
theorem tdSwap (g a q r s : Rat) :
    tdFixed g a q [r,s] = tdFixed g a q [s,r] ∧
    tdMoving g a q [r,s] - tdMoving g a q [s,r] =
      a^2 * (g-1) * (r-s)
```

- Checked inside [C37.tdSwap / h](C37.lean#L3795) · `: tdFixed g a q [r,s] = tdFixed g a q [s,r]`
- Checked inside [C37.tdSwap / f](C37.lean#L3798) · `:= tdSecondOrder g a q r s`
- Checked inside [C37.tdSwap / b](C37.lean#L3799) · `:= tdSecondOrder g a q s r`

## Exercise 35.4 · Oscillation with growth.

Start at one. Set a to three and g to zero. For every n prove that n successive zero rewards produce the prediction minus two raised to n.

Checked inline · 35. When the table moves · PDF code p. 234 · EPUB c35.xhtml · [C37.tdUnstable](C37.lean#L3812)

```lean
theorem tdUnstable (n : Nat) :
    tdMoving 0 3 1 (List.replicate n 0) =
      (-2 : Rat) ^ n
```

- Checked inside [C37.tdUnstable / h](C37.lean#L3815) · `: tdMoving 0 3 0 (List.replicate n 0) = 0`
- Checked inside [C37.tdUnstable / e](C37.lean#L3822) · `:= tdCellMemory 0 3 1 0 (List.replicate n 0)`

## Theorem 36.1 · Exact attribution.

The final estimate from q equals P times q plus W applied to the identity function.

Checked inline · 36. The memory of a step size · PDF code p. 237 · EPUB c36.xhtml · [C37.tdAttribution](C37.lean#L3861)

```lean
theorem tdAttribution (q : Rat) (zs : TdLog) :
    tdRead q zs =
      tdRetain zs * q + tdPaid (fun y => y) zs
```


## Exercise 36.2 · The missing mass.

Replace each target in the payment rule by one. Show that the resulting payments sum to 1 − P, where P is the retention.

Checked inline · 36. The memory of a step size · PDF code p. 238 · EPUB c36.xhtml · [C37.tdPayments](C37.lean#L3877)

```lean
theorem tdPayments (zs : TdLog) :
    tdPaid (fun _ => 1) zs = 1 - tdRetain zs
```


## Proposition 36.3 · One more observation.

For rational n and gain a satisfying the accounting identity, the new count n + 1 times M(a,q,y) equals n q plus y. In particular the formula includes the first update from an arbitrary estimate.

Checked inline · 36. The memory of a step size · PDF code p. 239 · EPUB c36.xhtml · [C37.tdMeanStep](C37.lean#L3895)

```lean
theorem tdMeanStep (n a q y : Rat) (h : (n+1)*a = 1) :
    (n+1) * tdMix a q y = n*q + y
```


## Exercise 36.4 · The full schedule.

For a log passing the schedule test from count n, prove that the final count times the final estimate equals n q plus the total of the targets.

Checked inline · 36. The memory of a step size · PDF code p. 240 · EPUB c36.xhtml · [C37.tdMean](C37.lean#L3923)

```lean
theorem tdMean (n q : Rat) (zs : TdLog)
    (h : tdSchedule n zs) :
    (n + tdCount zs) * tdRead q zs =
      n*q + tdTotal zs
```


## Theorem 37.1 · Exact squared error.

Averaging the square of the shifted signed sum gives the square of d plus the energy of the weights.

Checked inline · 37. Monte Carlo targets and noise · PDF code p. 243 · EPUB c37.xhtml · [C37.tdMoment](C37.lean#L3962)

```lean
theorem tdMoment (d : Rat) (ws : List Rat) :
    tdSigns d ws (fun z => z*z) = d*d + tdEnergy ws
```


## Exercise 37.2 · Equally weighted noise.

Let n be a natural number and w a rational number such that n w equals one. For the signed sum with n copies of w and no shift, prove that its mean square equals w.

Checked inline · 37. Monte Carlo targets and noise · PDF code p. 243 · EPUB c37.xhtml · [C37.tdEqualWeights](C37.lean#L3976)

```lean
theorem tdEqualWeights (n : Nat) (w : Rat)
    (h : (n : Rat)*w = 1) :
    tdSigns 0 (List.replicate n w) (fun z => z*z) = w
```

- Checked inside [C37.tdEqualWeights / u](C37.lean#L3979) · `(k : Nat) : tdEnergy (List.replicate k w) = k*w*w`

## Theorem 37.3 · A finite tail bound.

The alarm probability multiplied by the threshold is at most d squared plus the energy. The bound holds for every rational threshold and gives an upper bound on probability by division when the threshold is positive.

Checked inline · 37. Monte Carlo targets and noise · PDF code p. 245 · EPUB c37.xhtml · [C37.tdTail](C37.lean#L4004)

```lean
theorem tdTail (d t : Rat) (ws : List Rat) :
    t * tdSigns d ws (tdAlarm t) ≤ d*d + tdEnergy ws ∧
    (0 < t → tdSigns d ws (tdAlarm t) ≤
      (d*d + tdEnergy ws)/t)
```

- Checked inside [C37.tdTail / prod](C37.lean#L4008) · `: t * tdSigns d ws (tdAlarm t) ≤ d*d + tdEnergy ws`
- Checked inside [C37.tdTail / u](C37.lean#L4013) · `: 0 ≤ d*d`
- Checked inside [C37.tdTail / k](C37.lean#L4016) · `: 0 ≤ -d`
- Checked inside [C37.tdTail / r](C37.lean#L4017) · `:= Rat.mul_nonneg k k`
- Checked inside [C37.tdTail / p](C37.lean#L4022) · `:= ih (d+w)`
- Checked inside [C37.tdTail / q](C37.lean#L4023) · `:= ih (d-w)`

## Exercise 37.4 · Two resolutions.

With shift zero and three weights of one third, calculate the alarm probability at thresholds one and one ninth. Verify that the first probability is strictly smaller than the energy.

Checked inline · 37. Monte Carlo targets and noise · PDF code p. 246 · EPUB c37.xhtml · [C37.tdThreeSigns](C37.lean#L4042)

```lean
theorem tdThreeSigns :
    let ws : List Rat := [1/3,1/3,1/3]
    tdSigns 0 ws (tdAlarm 1) = 1/4 ∧
    tdSigns 0 ws (tdAlarm (1/9)) = 1 ∧
    1/4 < tdEnergy ws
```


## Exercise 38.1 · Dominance.

For any two scores prove that the selected score dominates the score of either action. Also prove that it cannot exceed a common upper bound for the scores.

Checked inline · 38. The price of taking a maximum · PDF code p. 249 · EPUB c38.xhtml · [C37.tdDominates](C37.lean#L4076)

```lean
theorem tdDominates (u v : Rat) :
    (∀ b, tdPick u v b ≤ tdBest u v) ∧
    (∀ c, u ≤ c → v ≤ c → tdBest u v ≤ c)
```


## Theorem 38.2 · A two-ticket selection inequality.

The larger of the two mean scores is at most the mean of the two selected scores.

Checked inline · 38. The price of taking a maximum · PDF code p. 250 · EPUB c38.xhtml · [C37.tdJensen](C37.lean#L4100)

```lean
theorem tdJensen (u v p q : Rat) :
    tdBest ((u+p)/2) ((v+q)/2) ≤
      (tdBest u v + tdBest p q)/2
```

- Checked inside [C37.tdJensen / f](C37.lean#L4103) · `: u ≤ tdBest u v`
- Checked inside [C37.tdJensen / t](C37.lean#L4104) · `: v ≤ tdBest u v`
- Checked inside [C37.tdJensen / i](C37.lean#L4105) · `: p ≤ tdBest p q`
- Checked inside [C37.tdJensen / j](C37.lean#L4106) · `: q ≤ tdBest p q`

## Proposition 38.3 · Exact selection bias.

Given a common value m and amplitude h at least zero, the pairs (m+h,m−h) and (m−h,m+h) have action means m and m. The average of their maxima is m+h.

Checked inline · 38. The price of taking a maximum · PDF code p. 251 · EPUB c38.xhtml · [C37.tdOptimism](C37.lean#L4117)

```lean
theorem tdOptimism (m h : Rat) (p : 0 ≤ h) :
    ((m+h)+(m-h))/2 = m ∧ ((m-h)+(m+h))/2 = m ∧
    (tdBest (m+h) (m-h) + tdBest (m-h) (m+h))/2 =
      m+h
```


## Exercise 38.4 · Splitting selection and evaluation.

Allow arbitrary selecting scores u,v. Read the selected action on each of the evaluation pairs (m+h,m−h) and (m−h,m+h). Show that the mean evaluation is m for any rational h.

Checked inline · 38. The price of taking a maximum · PDF code p. 252 · EPUB c38.xhtml · [C37.tdIndependent](C37.lean#L4134)

```lean
theorem tdIndependent (u v m h : Rat) :
    (tdPick (m+h) (m-h) (tdChoose u v) +
      tdPick (m-h) (m+h) (tdChoose u v))/2 = m
```


## Lemma 39.1 · Comparing two maxima.

If Q lies in the E box around T, then the maximum at any state s in Q lies within E of the maximum there in T.

Checked inline · 39. Sampled control targets · PDF code p. 255 · EPUB c39.xhtml · [C37.tdHighNear](C37.lean#L4168)

```lean
theorem tdHighNear {S : Type} (e : Rat) (Q T : TdQ S)
    (h : tdBox e Q T) (s : S) :
    tdNear e (tdHigh Q s) (tdHigh T s)
```

- Checked inside [C37.tdHighNear / f](C37.lean#L4171) · `:= h (s,false)`
- Checked inside [C37.tdHighNear / t](C37.lean#L4172) · `:= h (s,true)`
- Checked inside [C37.tdHighNear / dom](C37.lean#L4173) · `(A : TdQ S) : A (s,false) ≤ tdHigh A s ∧ A (s,true) ≤ tdHigh A s`
- Checked inside [C37.tdHighNear / d](C37.lean#L4177) · `:= dom T`
- Checked inside [C37.tdHighNear / b](C37.lean#L4178) · `:= dom Q`

## Theorem 39.2 · Accuracy of a sampled target.

Suppose the discount g is nonnegative, the row is valid for tolerance h at T, and Q lies in the E box around T. Then the Q target lies within g E + h of T at the sampled cell.

Checked inline · 39. Sampled control targets · PDF code p. 257 · EPUB c39.xhtml · [C37.tdTargetNear](C37.lean#L4209)

```lean
theorem tdTargetNear {S : Type} (g h e : Rat) (Q T : TdQ S)
    (x : TdSample S) (p : 0 ≤ g) (b : tdBox e Q T)
    (v : tdValid g h T x) :
    tdNear (g*e+h) (tdTarget g Q x) (T x.i)
```

- Checked inside [C37.tdTargetNear / z](C37.lean#L4213) · `:= tdHighNear e Q T b x.s`
- Checked inside [C37.tdTargetNear / l](C37.lean#L4214) · `:= Rat.mul_le_mul_of_nonneg_left z.1 p`
- Checked inside [C37.tdTargetNear / r](C37.lean#L4215) · `:= Rat.mul_le_mul_of_nonneg_left z.2 p`
- Checked inside [C37.tdTargetNear / w](C37.lean#L4216) · `:= v.2.2`

## Exercise 39.3 · Following an action.

At nonnegative discount prove that using the recorded next action b gives a target no larger than the greedy target for the same table.

Checked inline · 39. Sampled control targets · PDF code p. 257 · EPUB c39.xhtml · [C37.tdFollow](C37.lean#L4226)

```lean
theorem tdFollow {S : Type} (g : Rat) (p : 0 ≤ g)
    (Q : TdQ S) (x : TdSample S) (b : Bool) :
    x.r + g * Q (x.s,b) ≤ tdTarget g Q x
```

- Checked inside [C37.tdFollow / e](C37.lean#L4229) · `: Q (x.s,b) ≤ tdHigh Q x.s`

## Exercise 39.4 · Exact on average.

In a single state with a zero table, take equiprobable rewards five and minus five at the same cell. Set g to one half and the gain to one. Check that the mean target is zero while neither row is valid at tolerance four.

Checked inline · 39. Sampled control targets · PDF code p. 258 · EPUB c39.xhtml · [C37.tdMeanOnly](C37.lean#L4242)

```lean
theorem tdMeanOnly :
    let T : TdQ Unit := fun _ => 0
    let x : TdSample Unit := ⟨((),false),(),5,1⟩
    let y : TdSample Unit := ⟨((),false),(),-5,1⟩
    (tdTarget (1/2) T x + tdTarget (1/2) T y)/2 = 0 ∧
    ¬ tdValid (1/2) 4 T x ∧ ¬ tdValid (1/2) 4 T y
```


## Lemma 40.1 · Blending two intervals.

Suppose q is within F of t and y is within H of t. For zero ≤ a ≤ one, the blend M(a,q,y) lies within M(a,F,H) of t.

Checked inline · 40. A box for the table · PDF code p. 260 · EPUB c40.xhtml · [C37.tdBlendNear](C37.lean#L4267)

```lean
theorem tdBlendNear (a f h q y t : Rat)
    (p : 0 ≤ a) (r : a ≤ 1)
    (u : tdNear f q t) (v : tdNear h y t) :
    tdNear (tdMix a f h) (tdMix a q y) t
```

- Checked inside [C37.tdBlendNear / n](C37.lean#L4271) · `: 0 ≤ 1-a`
- Checked inside [C37.tdBlendNear / i](C37.lean#L4272) · `:= Rat.mul_le_mul_of_nonneg_left u.1 n`
- Checked inside [C37.tdBlendNear / j](C37.lean#L4273) · `:= Rat.mul_le_mul_of_nonneg_left u.2 n`
- Checked inside [C37.tdBlendNear / k](C37.lean#L4274) · `:= Rat.mul_le_mul_of_nonneg_left v.1 p`
- Checked inside [C37.tdBlendNear / l](C37.lean#L4275) · `:= Rat.mul_le_mul_of_nonneg_left v.2 p`

## Exercise 40.2 · An untouched cell.

For any index unequal to the sampled index, prove that a lookup after the write returns the old score, without a bound on the gain.

Checked inline · 40. A box for the table · PDF code p. 262 · EPUB c40.xhtml · [C37.tdUntouched](C37.lean#L4296)

```lean
theorem tdUntouched {S : Type} [DecidableEq S]
    (g : Rat) (Q : TdQ S) (x : TdSample S)
    (i : S × Bool) (h : i ≠ x.i) :
    tdWrite g Q x i = Q i
```


## Theorem 40.3 · Box invariance.

Suppose g is nonnegative, g E + h ≤ E, Q lies in the E box around T and the sampled row is valid at tolerance h. Then the updated table lies in that same box.

Checked inline · 40. A box for the table · PDF code p. 263 · EPUB c40.xhtml · [C37.tdKeep](C37.lean#L4312)

```lean
theorem tdKeep {S : Type} [DecidableEq S] (g h e : Rat)
    (Q T : TdQ S) (x : TdSample S) (p : 0 ≤ g)
    (c : g*e+h ≤ e) (b : tdBox e Q T)
    (v : tdValid g h T x) :
    tdBox e (tdWrite g Q x) T
```

- Checked inside [C37.tdKeep / k](C37.lean#L4320) · `:= tdTargetNear g h e Q T x p b v`
- Checked inside [C37.tdKeep / l](C37.lean#L4321) · `: tdNear e (tdTarget g Q x) (T x.i)`
- Checked inside [C37.tdKeep / m](C37.lean#L4324) · `:= tdBlendNear _ _ _ _ _ _ v.1 v.2.1 (b x.i) l`

## Exercise 40.4 · The outer endpoint.

For nonnegative F and H take q = t + F and y = t + H. Verify the two interval hypotheses. Prove that any radius B containing their blend around t has B at least M(a,F,H).

Checked inline · 40. A box for the table · PDF code p. 264 · EPUB c40.xhtml · [C37.tdBlendSharp](C37.lean#L4341)

```lean
theorem tdBlendSharp (a f h b t : Rat)
    (u : 0 ≤ f) (v : 0 ≤ h) :
    tdNear f (t+f) t ∧ tdNear h (t+h) t ∧
    (tdNear b (tdMix a (t+f) (t+h)) t →
      tdMix a f h ≤ b)
```


## Exercise 41.1 · A split scan.

Show that running the scan on a concatenation gives the table obtained by first scanning the prefix and then scanning the suffix on the resulting table.

Checked inline · 41. What a sweep has to cover · PDF code p. 266 · EPUB c41.xhtml · [C37.tdScanAppend](C37.lean#L4376)

```lean
theorem tdScanAppend {S : Type} [DecidableEq S]
    (g : Rat) (Q : TdQ S) (p s : List (TdSample S)) :
    tdScan g Q (p ++ s) = tdScan g (tdScan g Q p) s
```


## Lemma 41.2 · A sound log.

If g is nonnegative and H = g E + h ≤ E, scanning any list of valid rows at tolerance h preserves membership in the E box around T.

Checked inline · 41. What a sweep has to cover · PDF code p. 267 · EPUB c41.xhtml · [C37.tdScanBox](C37.lean#L4389)

```lean
theorem tdScanBox {S : Type} [DecidableEq S]
    (g h e : Rat) (Q T : TdQ S) (xs : List (TdSample S))
    (p : 0 ≤ g) (c : g*e+h ≤ e)
    (b : tdBox e Q T) (v : tdSound g h T xs) :
    tdBox e (tdScan g Q xs) T
```


## Theorem 41.3 · Full replacement.

Under the assumptions of the sound-log lemma, suppose all gains are one. Fix a cell i. If it already has radius H or appears as a sampled cell in the list, then its final radius is at most H. In particular the estimate applies to every cell in a complete sweep.

Checked inline · 41. What a sweep has to cover · PDF code p. 268 · EPUB c41.xhtml · [C37.tdFull](C37.lean#L4410)

```lean
theorem tdFull {S : Type} [DecidableEq S]
    (g h e : Rat) (Q T : TdQ S) (xs : List (TdSample S))
    (p : 0 ≤ g) (c : g*e+h ≤ e)
    (b : tdBox e Q T) (v : tdSound g h T xs)
    (a : ∀ x ∈ xs, x.a = 1) (i : S × Bool)
    (u : tdNear (g*e+h) (Q i) (T i) ∨
      ∃ y ∈ xs, i = y.i) :
    tdNear (g*e+h) (tdScan g Q xs i) (T i)
```

- Checked inside [C37.tdFull / w](C37.lean#L4421) · `:= v x (by simp)`
- Checked inside [C37.tdFull / t](C37.lean#L4428) · `:= tdTargetNear g h e Q T x p b w`
- Checked inside [C37.tdFull / o](C37.lean#L4430) · `(q y : Rat) : tdMix 1 q y = y`

## Exercise 41.4 · A lookup without a write.

Run the indicated row with gain one. Check that the first score becomes two while the second remains four, even though the maximum read during the update was four.

Checked inline · 41. What a sweep has to cover · PDF code p. 270 · EPUB c41.xhtml · [C37.tdMissing](C37.lean#L4453)

```lean
theorem tdMissing :
    let Q : TdQ Unit := fun i => if i.2 then 4 else 0
    let x : TdSample Unit := ⟨((),false),(),0,1⟩
    tdHigh Q () = 4 ∧
    tdScan (1/2) Q [x] ((),false) = 2 ∧
    tdScan (1/2) Q [x] ((),true) = 4
```


## Exercise 42.1 · Range of the product.

Show that for a sound list the retained fraction at every cell lies between zero and one.

Checked inline · 42. Step sizes inside a sweep · PDF code p. 272 · EPUB c42.xhtml · [C37.tdLeftBounds](C37.lean#L4483)

```lean
theorem tdLeftBounds {S : Type} [DecidableEq S]
    (g h : Rat) (T : TdQ S) (i : S × Bool)
    (xs : List (TdSample S)) (v : tdSound g h T xs) :
    0 ≤ tdLeft i xs ∧ tdLeft i xs ≤ 1
```

- Checked inside [C37.tdLeftBounds / u](C37.lean#L4490) · `:= ih (fun y r => v y (List.mem_cons_of_mem x r))`
- Checked inside [C37.tdLeftBounds / a](C37.lean#L4493) · `:= (v x (by simp)).1`
- Checked inside [C37.tdLeftBounds / b](C37.lean#L4494) · `:= (v x (by simp)).2.1`
- Checked inside [C37.tdLeftBounds / z](C37.lean#L4495) · `:= Rat.mul_nonneg a u.1`

## Theorem 42.2 · Cellwise error after replay.

Suppose g is nonnegative, H ≤ E, the initial table lies in the E box around T and the log is sound. If the initial score at i is within F of T(i), its final score is within R(i) F + (1 − R(i)) H of T(i).

Checked inline · 42. Step sizes inside a sweep · PDF code p. 274 · EPUB c42.xhtml · [C37.tdLocal](C37.lean#L4509)

```lean
theorem tdLocal {S : Type} [DecidableEq S]
    (g h e f : Rat) (Q T : TdQ S) (i : S × Bool)
    (xs : List (TdSample S)) (p : 0 ≤ g) (c : g*e+h ≤ e)
    (b : tdBox e Q T) (v : tdSound g h T xs)
    (u : tdNear f (Q i) (T i)) :
    tdNear (tdLeft i xs * f + (1-tdLeft i xs)*(g*e+h))
      (tdScan g Q xs i) (T i)
```

- Checked inside [C37.tdLocal / w](C37.lean#L4522) · `:= v x (by simp)`
- Checked inside [C37.tdLocal / k](C37.lean#L4523) · `:= tdKeep g h e Q T x p c b w`
- Checked inside [C37.tdLocal / l](C37.lean#L4524) · `: tdSound g h T xs`
- Checked inside [C37.tdLocal / y](C37.lean#L4530) · `:= tdTargetNear g h e Q T x p b w`
- Checked inside [C37.tdLocal / j](C37.lean#L4531) · `:= tdBlendNear _ _ _ _ _ _ w.1 w.2.1 u y`
- Checked inside [C37.tdLocal / t](C37.lean#L4532) · `:= ih (tdMix x.a f (g*e+h)) _ k l (by simpa [tdWrite] using j)`

## Corollary 42.3 · Effective step size.

Under the global assumptions of the local theorem, a block covering its cells at level a sends the E box into the box of radius M(a,E,H).

Checked inline · 42. Step sizes inside a sweep · PDF code p. 276 · EPUB c42.xhtml · [C37.tdSweep](C37.lean#L4557)

```lean
theorem tdSweep {S : Type} [DecidableEq S]
    (g h e a : Rat) (Q T : TdQ S) (xs : List (TdSample S))
    (p : 0 ≤ g) (c : g*e+h ≤ e)
    (b : tdBox e Q T) (v : tdSound g h T xs)
    (u : tdCover a xs) :
    tdBox (tdMix a e (g*e+h)) (tdScan g Q xs) T
```

- Checked inside [C37.tdSweep / t](C37.lean#L4564) · `:= tdLocal g h e e Q T i xs p c b v (b i)`
- Checked inside [C37.tdSweep / n](C37.lean#L4565) · `: 0 ≤ e-(g*e+h)`
- Checked inside [C37.tdSweep / k](C37.lean#L4566) · `:= Rat.mul_le_mul_of_nonneg_right (u i) n`

## Exercise 42.4 · Two visits each.

With one state, make four writes in alternating action order, all with gain one half. Verify coverage at level three quarters independently of the four rewards.

Checked inline · 42. Step sizes inside a sweep · PDF code p. 277 · EPUB c42.xhtml · [C37.tdAlternating](C37.lean#L4577)

```lean
theorem tdAlternating (r s t u : Rat) :
    tdCover (3/4) (S := Unit)
      [⟨((),false),(),r,1/2⟩,⟨((),true),(),s,1/2⟩,
       ⟨((),false),(),t,1/2⟩,⟨((),true),(),u,1/2⟩]
```


## Exercise 43.1 · Isolating the excess.

Substitute E = B + D and h = (1 − g)B into M(a,E,g E + h). Show that the result is B + k D for arbitrary rational inputs.

Checked inline · 43. Many sweeps and a noise floor · PDF code p. 279 · EPUB c43.xhtml · [C37.tdExcess](C37.lean#L4604)

```lean
theorem tdExcess (g a b d : Rat) :
    tdMix a (b+d) (g*(b+d)+(1-g)*b) =
      b + tdRate g a * d
```


## Lemma 43.2 · A permissible rate.

Suppose g and a lie in the unit interval and D is nonnegative. Then k lies in the unit interval, k D is nonnegative and the target budget g(B + D) + (1 − g)B is at most B + D.

Checked inline · 43. Many sweeps and a noise floor · PDF code p. 280 · EPUB c43.xhtml · [C37.tdRateBounds](C37.lean#L4616)

```lean
theorem tdRateBounds (g a b d : Rat)
    (p : 0 ≤ g) (q : g ≤ 1) (r : 0 ≤ a) (s : a ≤ 1)
    (u : 0 ≤ d) :
    (0 ≤ tdRate g a ∧ tdRate g a ≤ 1) ∧
    0 ≤ tdRate g a * d ∧
    g*(b+d)+(1-g)*b ≤ b+d
```

- Checked inside [C37.tdRateBounds / l](C37.lean#L4622) · `: 0 ≤ 1-g`
- Checked inside [C37.tdRateBounds / f](C37.lean#L4623) · `:= Rat.mul_nonneg r l`
- Checked inside [C37.tdRateBounds / j](C37.lean#L4624) · `:= Rat.mul_le_mul_of_nonneg_right s l`
- Checked inside [C37.tdRateBounds / w](C37.lean#L4625) · `:= Rat.mul_nonneg l u`
- Checked inside [C37.tdRateBounds / c](C37.lean#L4626) · `: 0 ≤ tdRate g a`

## Theorem 43.3 · A finite replay bound.

Let g and a lie in the unit interval and let B and D be nonnegative. If Q starts in the box of radius B + D about T and n blocks pass the common tests, their concatenated scan ends in the box of radius B + k to the power n times D.

Checked inline · 43. Many sweeps and a noise floor · PDF code p. 282 · EPUB c43.xhtml · [C37.tdMany](C37.lean#L4648)

```lean
theorem tdMany {S : Type} [DecidableEq S]
    (g a b d : Rat) (Q T : TdQ S)
    (bs : List (List (TdSample S)))
    (p : 0 ≤ g) (q : g ≤ 1) (r : 0 ≤ a) (s : a ≤ 1)
    (_f : 0 ≤ b) (u : 0 ≤ d) (m : tdBox (b+d) Q T)
    (v : tdBlocks g a b T bs) :
    tdBox (b + tdRate g a ^ bs.length * d)
      (tdScan g Q bs.flatten) T
```

- Checked inside [C37.tdMany / w](C37.lean#L4659) · `:= v xs (by simp)`
- Checked inside [C37.tdMany / l](C37.lean#L4660) · `:= tdRateBounds g a b d p q r s u`
- Checked inside [C37.tdMany / o](C37.lean#L4661) · `:= tdSweep g _ _ a Q T xs p l.2.2 m w.1 w.2`

## Exercise 43.4 · Budget for two blocks.

Set g and a to one half, B to two and D to four. Verify that the certified radius starts at six, equals five after one block and falls below nine halves after two blocks. Compute the radius at that crossing exactly.

Checked inline · 43. Many sweeps and a noise floor · PDF code p. 283 · EPUB c43.xhtml · [C37.tdBudget](C37.lean#L4678)

```lean
theorem tdBudget :
    let k := tdRate (1/2) (1/2)
    2 + k^0 * 4 = 6 ∧ 2 + k^1 * 4 = 5 ∧
    2 + k^2 * 4 = 17/4 ∧ (17/4 : Rat) < 9/2
```


## Exercise 44.1 · Admission to the bound.

For the zero reference, verify soundness of this block at tolerance one and coverage at level one half.

Checked inline · 44. A sharp deterministic example · PDF code p. 286 · EPUB c44.xhtml · [C37.tdPairValid](C37.lean#L4710)

```lean
theorem tdPairValid :
    tdSound (1/2) 1 (tdFlat 0) tdPair ∧
    tdCover (1/2) tdPair
```


## Proposition 44.2 · One exact block.

For any nonnegative rational D the block sends the constant table 2 + D to the constant table 2 + (3/4)D.

Checked inline · 44. A sharp deterministic example · PDF code p. 287 · EPUB c44.xhtml · [C37.tdPairStep](C37.lean#L4732)

```lean
theorem tdPairStep (d : Rat) (u : 0 ≤ d) :
    tdScan (1/2) (tdFlat (2+d)) tdPair =
      tdFlat (2+(3/4)*d)
```

- Checked inside [C37.tdPairStep / q](C37.lean#L4737) · `: tdHigh Q () = 2+d`
- Checked inside [C37.tdPairStep / l](C37.lean#L4739) · `: P ((),false) = 2+(3/4)*d`
- Checked inside [C37.tdPairStep / r](C37.lean#L4743) · `: P ((),true) = 2+d`
- Checked inside [C37.tdPairStep / p](C37.lean#L4745) · `: tdHigh P () = 2+d`
- Checked inside [C37.tdPairStep / z](C37.lean#L4746) · `: 2+(3/4)*d ≤ 2+d`

## Theorem 44.3 · Simultaneous attainment.

For every natural n and nonnegative D, scanning n copies of the block from the constant table 2 + D gives the constant table with value 2 + (3/4)ⁿD.

Checked inline · 44. A sharp deterministic example · PDF code p. 289 · EPUB c44.xhtml · [C37.tdPairExact](C37.lean#L4766)

```lean
theorem tdPairExact (n : Nat) (d : Rat) (u : 0 ≤ d) :
    tdScan (1/2) (tdFlat (2+d))
      (List.replicate n tdPair).flatten =
      tdFlat (2+(3/4)^n*d)
```


## Exercise 44.4 · A necessary radius.

With n and D as before, suppose the output of the repeated scan lies in a box of radius E around the zero table. Prove that E is at least the value 2 + (3/4)ⁿD.

Checked inline · 44. A sharp deterministic example · PDF code p. 290 · EPUB c44.xhtml · [C37.tdNecessary](C37.lean#L4787)

```lean
theorem tdNecessary (n : Nat) (d e : Rat) (u : 0 ≤ d)
    (b : tdBox e (tdScan (1/2) (tdFlat (2+d))
      (List.replicate n tdPair).flatten) (tdFlat 0)) :
    2 + (3/4)^n * d ≤ e
```

- Checked inside [C37.tdNecessary / h](C37.lean#L4792) · `:= (b ((),false)).1`

## Exercise 45.1 · The score of the chosen action.

Show that the Q score of its own greedy action at s is the maximum Q score at that state.

Checked inline · 45. When does the greedy action settle? · PDF code p. 293 · EPUB c45.xhtml · [C37.tdOwn](C37.lean#L4816)

```lean
theorem tdOwn {S : Type} (Q : TdQ S) (s : S) :
    Q (s,tdAct Q s) = tdHigh Q s
```


## Theorem 45.2 · The cost of acting on Q.

If Q lies in the E box around T, then at every state the T score of the action chosen by Q is at most 2 E below the maximum T score.

Checked inline · 45. When does the greedy action settle? · PDF code p. 293 · EPUB c45.xhtml · [C37.tdLoss](C37.lean#L4827)

```lean
theorem tdLoss {S : Type} (e : Rat) (Q T : TdQ S)
    (m : tdBox e Q T) (s : S) :
    tdHigh T s - T (s,tdAct Q s) ≤ 2*e
```

- Checked inside [C37.tdLoss / u](C37.lean#L4830) · `:= (tdHighNear e Q T m s).2`
- Checked inside [C37.tdLoss / v](C37.lean#L4831) · `:= (m (s,tdAct Q s)).1`

## Exercise 45.3 · Equality at the threshold.

For any positive E take a single state with reference scores 2 E and zero in false,true order. Give both learned actions score E. Show that the learned table is in the E box and the loss of its greedy action on the reference is exactly 2 E.

Checked inline · 45. When does the greedy action settle? · PDF code p. 295 · EPUB c45.xhtml · [C37.tdTie](C37.lean#L4845)

```lean
theorem tdTie (e : Rat) (p : 0 < e) :
    let T : TdQ Unit := fun i => if i.2 then 0 else 2*e
    let Q := tdFlat e
    tdBox e Q T ∧ tdHigh T () - T ((),tdAct Q ()) = 2*e
```

- Checked inside [C37.tdTie / z](C37.lean#L4853) · `: ¬ 2*e ≤ 0`

## Theorem 45.4 · Stable greedy instruction.

Under the assumptions of the finite replay bound, write E = B + kⁿD for its certified radius after n blocks. Fix a state s where every action other than the reference choice loses strictly more than 2 E in reference score. After scanning the blocks followed by any list sound at tolerance (1 − g)B, the learned greedy action at s equals the reference choice there.

Checked inline · 45. When does the greedy action settle? · PDF code p. 297 · EPUB c45.xhtml · [C37.tdStable](C37.lean#L4869)

```lean
theorem tdStable {S : Type} [DecidableEq S]
    (g a b d : Rat) (Q T : TdQ S)
    (bs : List (List (TdSample S))) (xs : List (TdSample S))
    (p : 0 ≤ g) (q : g ≤ 1) (r : 0 ≤ a) (t : a ≤ 1)
    (f : 0 ≤ b) (u : 0 ≤ d) (m : tdBox (b+d) Q T)
    (v : tdBlocks g a b T bs) (w : tdSound g ((1-g)*b) T xs)
    (s : S)
    (gap : ∀ j, j ≠ tdAct T s →
      2*(b + tdRate g a ^ bs.length*d) <
        tdHigh T s - T (s,j)) :
    tdAct (tdScan g Q (bs.flatten ++ xs)) s = tdAct T s
```

- Checked inside [C37.tdStable / l](C37.lean#L4881) · `:= tdMany g a b d Q T bs p q r t f u m v`
- Checked inside [C37.tdStable / k](C37.lean#L4882) · `:= (tdRateBounds g a b d p q r t u).1.1`
- Checked inside [C37.tdStable / n](C37.lean#L4883) · `: 0 ≤ tdRate g a ^ bs.length * d`
- Checked inside [C37.tdStable / c](C37.lean#L4885) · `:= (tdRateBounds g a b _ p q r t n).2.2`
- Checked inside [C37.tdStable / z](C37.lean#L4886) · `:= tdScanBox g _ _ _ T xs p c l w`
- Checked inside [C37.tdStable / y](C37.lean#L4887) · `:= tdLoss _ _ T z s`

## Lemma 46.1 · Same readings on the list.

If functions f and g agree on every index in the list, their sums agree even when they differ elsewhere.

Checked inline · 46. What a log can identify · PDF code p. 299 · EPUB c46.xhtml · [C37.offEq](C37.lean#L4917)

```lean
theorem offEq (xs : List I) (f g : I → Rat)
    (h : ∀ i ∈ xs, f i = g i) :
    offSum f xs = offSum g xs
```


## Exercise 46.2 · Comparing two totals.

Prove the analogous order statement with weak inequalities in place of equalities.

Checked inline · 46. What a log can identify · PDF code p. 300 · EPUB c46.xhtml · [C37.offLe](C37.lean#L4932)

```lean
theorem offLe (xs : List I) (f g : I → Rat)
    (h : ∀ i ∈ xs, f i ≤ g i) :
    offSum f xs ≤ offSum g xs
```


## Proposition 46.3 · The signed contrast.

The difference of the values of p and q on y equals the value of their pointwise difference on y.

Checked inline · 46. What a log can identify · PDF code p. 301 · EPUB c46.xhtml · [C37.offDiff](C37.lean#L4953)

```lean
theorem offDiff (xs : List I) (p q y : I → Rat) :
    offVal xs p y - offVal xs q y =
      offVal xs (fun i => p i - q i) y
```


## Exercise 46.4 · How much does duplication matter?

Calculate the reading on two copies of i. Determine when duplicating a recorded atom doubles its contribution.

Checked inline · 46. What a log can identify · PDF code p. 301 · EPUB c46.xhtml · [C37.offTwice](C37.lean#L4965)

```lean
theorem offTwice (i : I) (p y : I → Rat) :
    offVal [i,i] p y = 2 * p i * y i
```


## Lemma 47.1 · Mass after weighting.

The product of behavior mass and importance weight equals the masked target mass at every cell.

Checked inline · 47. Importance weights at zero mass · PDF code p. 303 · EPUB c47.xhtml · [C37.offReweight](C37.lean#L4995)

```lean
theorem offReweight (b p : I → Rat) (i : I) :
    b i * offW b p i = offSeen b p i
```


## Exercise 47.2 · What does the weighted reading estimate?

Express the population reading with importance weights as a value under a masked law.

Checked inline · 47. Importance weights at zero mass · PDF code p. 304 · EPUB c47.xhtml · [C37.offObserved](C37.lean#L5006)

```lean
theorem offObserved (xs : List I) (b p y : I → Rat) :
    offIS xs b (offW b p) y =
      offVal xs (offSeen b p) y
```


## Theorem 47.3 · Exact recovery under coverage.

Suppose that on the list every zero of b is a zero of p. For every payoff y the weighted population value is the target value.

Checked inline · 47. Importance weights at zero mass · PDF code p. 305 · EPUB c47.xhtml · [C37.offCover](C37.lean#L5024)

```lean
theorem offCover (xs : List I) (b p y : I → Rat)
    (h : ∀ i ∈ xs, b i = 0 → p i = 0) :
    offIS xs b (offW b p) y = offVal xs p y
```


## Exercise 47.4 · Can a different finite weight help?

Show that a behavior null cell cannot be made to have a nonzero weighted mass by changing its weight.

Checked inline · 47. Importance weights at zero mass · PDF code p. 305 · EPUB c47.xhtml · [C37.offNull](C37.lean#L5041)

```lean
theorem offNull (b w : I → Rat) (i : I) (h : b i = 0) :
    b i * w i = 0
```


## Proposition 48.1 · One decision.

At a step with nonzero behavior action factor, multiplying the old joint factor by the local ratio gives the new joint factor.

Checked inline · 48. A trajectory ratio from local decisions · PDF code p. 308 · EPUB c48.xhtml · [C37.offStepEq](C37.lean#L5073)

```lean
theorem offStepEq (a : OffStep) (h : a.old ≠ 0) :
    offOld a * offRatio a = offNew a
```


## Exercise 48.2 · Prefix and continuation.

Show that the product reading on a concatenation is the product of the two readings.

Checked inline · 48. A trajectory ratio from local decisions · PDF code p. 308 · EPUB c48.xhtml · [C37.offConcat](C37.lean#L5085)

```lean
theorem offConcat (s t : List OffStep)
    (f : OffStep → Rat) :
    offProd f (s ++ t) = offProd f s * offProd f t
```


## Theorem 48.3 · Pathwise cancellation.

If every old action factor on the path is nonzero, the old path mass times the product of local ratios equals the new path mass.

Checked inline · 48. A trajectory ratio from local decisions · PDF code p. 309 · EPUB c48.xhtml · [C37.offPath](C37.lean#L5100)

```lean
theorem offPath (s : List OffStep)
    (h : ∀ a ∈ s, a.old ≠ 0) :
    offProd offOld s * offProd offRatio s =
      offProd offNew s
```

- Checked inside [C37.offPath / u](C37.lean#L5108) · `:= offStepEq a h.1`
- Checked inside [C37.offPath / v](C37.lean#L5109) · `:= ih h.2`

## Exercise 48.4 · A long sequence of fair choices.

A deterministic target insists on the same choice at n binary decisions that behavior makes fairly. With unit environment factors, show that the importance product on the specified path is two to the n.

Checked inline · 48. A trajectory ratio from local decisions · PDF code p. 310 · EPUB c48.xhtml · [C37.offFair](C37.lean#L5119)

```lean
theorem offFair (n : Nat) :
    offProd offRatio
      (List.replicate n ⟨1/2,1,1⟩) = (2 : Rat)^n
```

- Checked inside [C37.offFair / u](C37.lean#L5122) · `: offRatio ⟨1/2,1,1⟩ = 2`

## Lemma 49.1 · An exact remainder.

Subtract the population importance reading from the target value. The remainder equals the value on the missing part of the target.

Checked inline · 49. The mass left behind · PDF code p. 312 · EPUB c49.xhtml · [C37.offGap](C37.lean#L5152)

```lean
theorem offGap (xs : List I) (b p y : I → Rat) :
    offVal xs p y - offIS xs b (offW b p) y =
      offVal xs (offHole b p) y
```


## Exercise 49.2 · A total with no signal.

Prove that summing a constant zero function on any list gives zero.

Checked inline · 49. The mass left behind · PDF code p. 313 · EPUB c49.xhtml · [C37.offZero](C37.lean#L5167)

```lean
theorem offZero (xs : List I) :
    offSum (fun _ => 0) xs = 0
```


## Theorem 49.3 · The missing mass bound.

For any nonnegative mass q on the list and any unit payoff, its value lies between zero and the total mass q. This includes q equal to the hole of a nonnegative target.

Checked inline · 49. The mass left behind · PDF code p. 313 · EPUB c49.xhtml · [C37.offUnitBound](C37.lean#L5177)

```lean
theorem offUnitBound (xs : List I) (q y : I → Rat)
    (hq : ∀ i ∈ xs, 0 ≤ q i) (hy : OffUnit y) :
    0 ≤ offVal xs q y ∧ offVal xs q y ≤ offSum q xs
```


## Exercise 49.4 · A completion that reaches the ceiling.

Keep the original payoff wherever behavior is nonzero and assign one elsewhere. Show that the importance reading is unchanged and the missing contribution equals the entire missing mass.

Checked inline · 49. The mass left behind · PDF code p. 314 · EPUB c49.xhtml · [C37.offFull](C37.lean#L5203)

```lean
theorem offFull (xs : List I) (b p y : I → Rat) :
    offIS xs b (offW b p) (offFill b y 1) =
      offIS xs b (offW b p) y ∧
    offVal xs (offHole b p) (offFill b y 1) =
      offSum (offHole b p) xs
```


## Lemma 50.1 · A ceiling and its slack.

At each cell of nonnegative behavior mass, a capped weight is at most both the original weight and the ceiling, and the discarded mass is nonnegative.

Checked inline · 50. Capping a weight · PDF code p. 317 · EPUB c50.xhtml · [C37.offCeiling](C37.lean#L5237)

```lean
theorem offCeiling (b w : I → Rat) (c : Rat) (i : I)
    (h : 0 ≤ b i) :
    offCap w c i ≤ w i ∧ offCap w c i ≤ c ∧
    0 ≤ offLost b w c i
```


## Exercise 50.2 · Move a factor to the law.

Show that weighting the payoff by w gives the same value as weighting each behavior mass by w.

Checked inline · 50. Capping a weight · PDF code p. 317 · EPUB c50.xhtml · [C37.offLaw](C37.lean#L5251)

```lean
theorem offLaw (xs : List I) (b w y : I → Rat) :
    offIS xs b w y =
      offVal xs (fun i => b i * w i) y
```


## Proposition 50.3 · The price of clipping.

The uncapped population reading minus the capped reading equals the value of the discarded mass against the payoff.

Checked inline · 50. Capping a weight · PDF code p. 318 · EPUB c50.xhtml · [C37.offClip](C37.lean#L5264)

```lean
theorem offClip (xs : List I) (b w y : I → Rat)
    (c : Rat) :
    offIS xs b w y - offIS xs b (offCap w c) y =
      offVal xs (offLost b w c) y
```


## Exercise 50.4 · A guarantee without tail smoothness.

For nonnegative behavior masses and unit payoffs prove that capping decreases the population reading by a quantity between zero and the sum of discarded masses.

Checked inline · 50. Capping a weight · PDF code p. 318 · EPUB c50.xhtml · [C37.offClipBound](C37.lean#L5280)

```lean
theorem offClipBound (xs : List I) (b w y : I → Rat)
    (c : Rat) (hb : ∀ i, 0 ≤ b i) (hy : OffUnit y) :
    let d := offIS xs b w y - offIS xs b (offCap w c) y
    0 ≤ d ∧ d ≤ offSum (offLost b w c) xs
```


## Proposition 51.1 · Splitting the risk.

For success probability p and payment c the mean squared error is the squared bias plus p(1 − p)c².

Checked inline · 51. One rare success · PDF code p. 320 · EPUB c51.xhtml · [C37.offSplit](C37.lean#L5306)

```lean
theorem offSplit (p c : Rat) :
    offRisk p c = (p*c - 1)^2 + p*(1-p)*c^2
```


## Exercise 51.2 · Enforce unbiasedness.

At positive p show that paying one over p has mean one and risk one over p minus one.

Checked inline · 51. One rare success · PDF code p. 321 · EPUB c51.xhtml · [C37.offUnbiased](C37.lean#L5317)

```lean
theorem offUnbiased (p : Rat) (hp : 0 < p) :
    p * (1/p) = 1 ∧ offRisk p (1/p) = 1/p - 1
```

- Checked inside [C37.offUnbiased / h](C37.lean#L5320) · `: p * (1/p) = 1`

## Theorem 51.3 · The best triggered payment.

For every nonnegative p, the risk at payment one is at most the risk at any rational payment c.

Checked inline · 51. One rare success · PDF code p. 322 · EPUB c51.xhtml · [C37.offBestPay](C37.lean#L5336)

```lean
theorem offBestPay (p c : Rat) (h : 0 ≤ p) :
    offRisk p 1 ≤ offRisk p c
```

- Checked inside [C37.offBestPay / s](C37.lean#L5338) · `: 0 ≤ (c-1)*(c-1)`

## Exercise 51.4 · Three fair decisions.

Evaluate the risks at success probability one eighth with payments eight, two and one. Order the three choices by risk.

Checked inline · 51. One rare success · PDF code p. 322 · EPUB c51.xhtml · [C37.offThree](C37.lean#L5354)

```lean
theorem offThree :
    offRisk (1/8) 8 = 7 ∧ offRisk (1/8) 2 = 1 ∧
    offRisk (1/8) 1 = 7/8 ∧ (7:Rat) > 1 ∧
    (1:Rat) > 7/8
```


## Lemma 52.1 · A row of the correction.

At a cell with masses b and p, weight w, prediction m and reward y, the error of the corrected contribution factors as the mass error times the residual.

Checked inline · 52. Two chances to get a value right · PDF code p. 324 · EPUB c52.xhtml · [C37.offRow](C37.lean#L5380)

```lean
theorem offRow (b p w m y : Rat) :
    p*m + b*(w*(y-m)) - p*y = (b*w-p)*(y-m)
```


## Exercise 52.2 · A product error over the log.

Derive the exact error of the corrected population reading as a signed value on the residuals with masses equal to reweighted behavior minus target.

Checked inline · 52. Two chances to get a value right · PDF code p. 325 · EPUB c52.xhtml · [C37.offProduct](C37.lean#L5390)

```lean
theorem offProduct (xs : List I) (b p w m y : I → Rat) :
    offDR xs b p w m y - offVal xs p y =
      offVal xs (fun i => b i * w i - p i)
        (fun i => y i - m i)
```


## Theorem 52.3 · Local double robustness.

Suppose at each listed cell that either the weighted mass is right or the prediction is right. Then the corrected value is exact.

Checked inline · 52. Two chances to get a value right · PDF code p. 325 · EPUB c52.xhtml · [C37.offEither](C37.lean#L5408)

```lean
theorem offEither (xs : List I) (b p w m y : I → Rat)
    (h : ∀ i ∈ xs, b i * w i = p i ∨ m i = y i) :
    offDR xs b p w m y = offVal xs p y
```

- Checked inside [C37.offEither / t](C37.lean#L5411) · `:= offProduct xs b p w m y`
- Checked inside [C37.offEither / z](C37.lean#L5412) · `: offVal xs (fun i => b i * w i - p i) (fun i => y i - m i) = 0`

## Exercise 52.4 · Where must the simulator be right?

For the exact importance weight, prove that it suffices for m to equal y on all behavior null cells in the list.

Checked inline · 52. Two chances to get a value right · PDF code p. 326 · EPUB c52.xhtml · [C37.offRepair](C37.lean#L5427)

```lean
theorem offRepair (xs : List I) (b p m y : I → Rat)
    (h : ∀ i ∈ xs, b i = 0 → m i = y i) :
    offDR xs b p (offW b p) m y = offVal xs p y
```


## Lemma 53.1 · Energy has a sign.

The self-pairing of any rational table on the list is nonnegative.

Checked inline · 53. Two errors measured together · PDF code p. 328 · EPUB c53.xhtml · [C37.offPos](C37.lean#L5455)

```lean
theorem offPos (xs : List I) (f : I → Rat) :
    0 ≤ offSq xs f
```

- Checked inside [C37.offPos / g](C37.lean#L5462) · `: 0 ≤ -f i`

## Exercise 53.2 · Exchange the teams.

Prove that the cross reading is invariant under exchanging the mass and payoff functions. Explain why the operation requires signed weights in general.

Checked inline · 53. Two errors measured together · PDF code p. 329 · EPUB c53.xhtml · [C37.offSym](C37.lean#L5472)

```lean
theorem offSym (xs : List I) (f g : I → Rat) :
    offVal xs f g = offVal xs g f
```


## Proposition 53.3 · A quadratic experiment.

The energy of a times f minus b times g is a squared times the energy of f plus b squared times the energy of g minus twice ab times the cross reading.

Checked inline · 53. Two errors measured together · PDF code p. 330 · EPUB c53.xhtml · [C37.offExpand](C37.lean#L5488)

```lean
theorem offExpand (xs : List I) (f g : I → Rat)
    (a b : Rat) :
    offSq xs (fun i => a*f i - b*g i) =
      a^2 * offSq xs f + b^2 * offSq xs g -
        2*a*b*offVal xs f g
```


## Exercise 53.4 · A certificate requiring no division.

Deduce that twice the cross reading lies between the negative and positive sums of the two energies.

Checked inline · 53. Two errors measured together · PDF code p. 330 · EPUB c53.xhtml · [C37.offEnergy](C37.lean#L5502)

```lean
theorem offEnergy (xs : List I) (f g : I → Rat) :
    -(offSq xs f + offSq xs g) ≤ 2 * offVal xs f g ∧
    2 * offVal xs f g ≤ offSq xs f + offSq xs g
```

- Checked inside [C37.offEnergy / h](C37.lean#L5505) · `(b : Rat)`
- Checked inside [C37.offEnergy / u](C37.lean#L5506) · `:= h 1`
- Checked inside [C37.offEnergy / v](C37.lean#L5507) · `:= h (-1)`

## Lemma 54.1 · A null fit has zero cross reading.

If the first energy on the list vanishes, then its cross reading with any table vanishes.

Checked inline · 54. A sharp product budget · PDF code p. 332 · EPUB c54.xhtml · [C37.offAnnihilate](C37.lean#L5523)

```lean
theorem offAnnihilate (xs : List I) (f g : I → Rat)
    (h : offSq xs f = 0) : offVal xs f g = 0
```

- Checked inside [C37.offAnnihilate / u](C37.lean#L5529) · `:= offPos xs f`
- Checked inside [C37.offAnnihilate / v](C37.lean#L5530) · `: 0 ≤ f i * f i`
- Checked inside [C37.offAnnihilate / k](C37.lean#L5531) · `:= offPos [i] f`
- Checked inside [C37.offAnnihilate / z](C37.lean#L5534) · `:= ih (by grind)`
- Checked inside [C37.offAnnihilate / k](C37.lean#L5535) · `: f i = 0`
- Checked inside [C37.offAnnihilate / d](C37.lean#L5538) · `: f i * f i = 0`
- Checked inside [C37.offAnnihilate / e](C37.lean#L5540) · `:= Rat.mul_div_cancel (a := f i) s`

## Exercise 54.2 · The cost of projecting.

Compute the energy of D times f minus A times g. Express it as A times the difference between AB and D squared.

Checked inline · 54. A sharp product budget · PDF code p. 333 · EPUB c54.xhtml · [C37.offProj](C37.lean#L5552)

```lean
theorem offProj (xs : List I) (f g : I → Rat) :
    let a := offSq xs f
    let d := offVal xs f g
    offSq xs (fun i => d*f i - a*g i) =
      a * (a * offSq xs g - d^2)
```


## Theorem 54.3 · Cauchy and Schwarz on the log.

The square of the cross reading is bounded by the product of the energies.

Checked inline · 54. A sharp product budget · PDF code p. 333 · EPUB c54.xhtml · [C37.offCS](C37.lean#L5567)

```lean
theorem offCS (xs : List I) (f g : I → Rat) :
    (offVal xs f g)^2 ≤ offSq xs f * offSq xs g
```

- Checked inside [C37.offCS / hp](C37.lean#L5572) · `:= offPos xs f`
- Checked inside [C37.offCS / u](C37.lean#L5573) · `:= offProj xs f g`
- Checked inside [C37.offCS / h](C37.lean#L5575) · `:= offPos xs (fun i => offVal xs f g*f i - offSq xs f*g i)`

## Exercise 54.4 · A sharp error guarantee.

Bound the squared error in the corrected population reading by the product of the mass-error and residual energies. Show that the underlying product inequality is attained by equal error tables.

Checked inline · 54. A sharp product budget · PDF code p. 334 · EPUB c54.xhtml · [C37.offDRBound](C37.lean#L5588)

```lean
theorem offDRBound (xs : List I) (b p w m y : I → Rat) :
    let d := fun i => b i * w i - p i
    let r := fun i => y i - m i
    (offDR xs b p w m y - offVal xs p y)^2 ≤
      offSq xs d * offSq xs r ∧
    (offVal xs r r)^2 = offSq xs r * offSq xs r
```


## Lemma 55.1 · Two admissible worlds.

The tables of lower and upper endpoints both fit the box.

Checked inline · 55. A box of possible returns · PDF code p. 336 · EPUB c55.xhtml · [C37.offEnds](C37.lean#L5623)

```lean
theorem offEnds (r : OffBox I) :
    OffFits r r.lo ∧ OffFits r r.hi :=
  ⟨fun i => ⟨Rat.le_refl,r.ok i⟩,
   fun i => ⟨r.ok i,Rat.le_refl⟩⟩
```


## Exercise 55.2 · A fixed cell.

If the bounds coincide at an index, prove that any two admissible worlds agree there.

Checked inline · 55. A box of possible returns · PDF code p. 336 · EPUB c55.xhtml · [C37.offFixed](C37.lean#L5634)

```lean
theorem offFixed (r : OffBox I) (x y : I → Rat)
    (hx : OffFits r x) (hy : OffFits r y) (i : I)
    (e : r.lo i = r.hi i) : x i = y i
```


## Proposition 55.3 · Convexity of the uncertainty set.

A mixture of two admissible worlds, with rational fraction a between zero and one, fits the box.

Checked inline · 55. A box of possible returns · PDF code p. 338 · EPUB c55.xhtml · [C37.offFitsMix](C37.lean#L5651)

```lean
theorem offFitsMix (r : OffBox I) (x y : I → Rat)
    (hx : OffFits r x) (hy : OffFits r y)
    (a : Rat) (h : 0 ≤ a) (k : a ≤ 1) :
    OffFits r (offMix a x y)
```

- Checked inside [C37.offFitsMix / l](C37.lean#L5656) · `: 0 ≤ 1-a`
- Checked inside [C37.offFitsMix / p](C37.lean#L5657) · `:= Rat.mul_le_mul_of_nonneg_left (hx i).1 l`
- Checked inside [C37.offFitsMix / q](C37.lean#L5658) · `:= Rat.mul_le_mul_of_nonneg_left (hx i).2 l`
- Checked inside [C37.offFitsMix / u](C37.lean#L5659) · `:= Rat.mul_le_mul_of_nonneg_left (hy i).1 h`
- Checked inside [C37.offFitsMix / v](C37.lean#L5660) · `:= Rat.mul_le_mul_of_nonneg_left (hy i).2 h`

## Exercise 55.4 · Interpolate the readings.

Show that the value of the mixed world equals the corresponding mixture of the two values. Allow a signed law and any rational fraction.

Checked inline · 55. A box of possible returns · PDF code p. 338 · EPUB c55.xhtml · [C37.offAffine](C37.lean#L5670)

```lean
theorem offAffine (xs : List I) (p x y : I → Rat)
    (a : Rat) :
    offVal xs p (offMix a x y) =
      (1-a)*offVal xs p x + a*offVal xs p y
```


## Lemma 56.1 · The two adversaries are feasible.

For every coefficient table d, both corners selected by its signs fit the original box.

Checked inline · 56. The least favorable completion · PDF code p. 340 · EPUB c56.xhtml · [C37.offCorners](C37.lean#L5699)

```lean
theorem offCorners (r : OffBox I) (d : I → Rat) :
    OffFits r (offBad r d) ∧ OffFits r (offGood r d)
```


## Exercise 56.2 · A negative coefficient.

Given x between l and h and a nonpositive coefficient t, bound tx from below by th and from above by tl.

Checked inline · 56. The least favorable completion · PDF code p. 341 · EPUB c56.xhtml · [C37.offReverse](C37.lean#L5713)

```lean
theorem offReverse (l x h t : Rat)
    (a : l ≤ x) (b : x ≤ h) (c : t ≤ 0) :
    t*h ≤ t*x ∧ t*x ≤ t*l
```

- Checked inside [C37.offReverse / u](C37.lean#L5716) · `: 0 ≤ -t`

## Theorem 56.3 · The cell interval.

In every admissible world the signed contribution of any cell lies between the contributions of the bad and good corners in that order.

Checked inline · 56. The least favorable completion · PDF code p. 342 · EPUB c56.xhtml · [C37.offCell](C37.lean#L5727)

```lean
theorem offCell (r : OffBox I) (d y : I → Rat)
    (hy : OffFits r y) (i : I) :
    d i * offBad r d i ≤ d i * y i ∧
    d i * y i ≤ d i * offGood r d i
```


## Exercise 56.4 · One corner for the entire log.

Prove the corresponding pair of inequalities for the signed values summed over the list.

Checked inline · 56. The least favorable completion · PDF code p. 342 · EPUB c56.xhtml · [C37.offBracket](C37.lean#L5744)

```lean
theorem offBracket (xs : List I) (r : OffBox I)
    (d y : I → Rat) (h : OffFits r y) :
    offVal xs d (offBad r d) ≤ offVal xs d y ∧
    offVal xs d y ≤ offVal xs d (offGood r d) :=
  ⟨offLe xs _ _ (fun i _ => (offCell r d y h i).1),
   offLe xs _ _ (fun i _ => (offCell r d y h i).2)⟩
```


## Proposition 57.1 · A test for safe replacement.

Every admissible gain is nonnegative if and only if the lower endpoint is nonnegative.

Checked inline · 57. Identification without individual values · PDF code p. 344 · EPUB c57.xhtml · [C37.offSafe](C37.lean#L5771)

```lean
theorem offSafe (xs : List I) (r : OffBox I)
    (d : I → Rat) :
    (∀ y, OffFits r y → 0 ≤ offVal xs d y) ↔
      0 ≤ offLow xs r d
```


## Exercise 57.2 · A mixing fraction.

For rational numbers l strictly below u and z in their closed interval, prove that a equal to the ratio of z minus l to u minus l lies in the unit interval and interpolates z.

Checked inline · 57. Identification without individual values · PDF code p. 345 · EPUB c57.xhtml · [C37.offFraction](C37.lean#L5786)

```lean
theorem offFraction (l u z : Rat)
    (k : l < u) (h : l ≤ z) (j : z ≤ u) :
    let a := (z-l)/(u-l)
    0 ≤ a ∧ a ≤ 1 ∧ (1-a)*l + a*u = z
```

- Checked inside [C37.offFraction / p](C37.lean#L5790) · `: 0 < u-l`
- Checked inside [C37.offFraction / t](C37.lean#L5791) · `:= Rat.div_mul_cancel (a := z-l) (show u-l ≠ 0 by grind)`

## Theorem 57.3 · The exact identified set.

A rational gain z is attained in an admissible world if and only if it lies between L and U, including the endpoints.

Checked inline · 57. Identification without individual values · PDF code p. 345 · EPUB c57.xhtml · [C37.offSet](C37.lean#L5803)

```lean
theorem offSet (xs : List I) (r : OffBox I)
    (d : I → Rat) (z : Rat) :
    (∃ y, OffFits r y ∧ offVal xs d y = z) ↔
      offLow xs r d ≤ z ∧ z ≤ offHigh xs r d
```

- Checked inside [C37.offSet / t](C37.lean#L5814) · `:= offFraction _ _ z (by show offLow xs r d < offHigh xs r d grind) l u`

## Exercise 57.4 · When uncertainty cancels.

Suppose each listed cell has either zero contrast or coincident bounds. Show that every two admissible worlds give the same contrast reading.

Checked inline · 57. Identification without individual values · PDF code p. 346 · EPUB c57.xhtml · [C37.offCancel](C37.lean#L5827)

```lean
theorem offCancel (xs : List I) (r : OffBox I)
    (d x y : I → Rat) (hx : OffFits r x) (hy : OffFits r y)
    (h : ∀ i ∈ xs, d i = 0 ∨ r.lo i = r.hi i) :
    offVal xs d x = offVal xs d y
```


## Lemma 58.1 · Two policy values.

For any rational river return z, the old value is z divided by two and the new value is z divided by two plus one half.

Checked inline · 58. A shared source of uncertainty · PDF code p. 349 · EPUB c58.xhtml · [C37.offRoutes](C37.lean#L5872)

```lean
theorem offRoutes (z : Rat) :
    offVal offTrips offBase (offRoute z) = z/2 ∧
    offVal offTrips offNext (offRoute z) = z/2 + 1/2
```


## Exercise 58.2 · Two worlds for each policy.

Show that changing z from zero to one increases the value of each rule by exactly one half.

Checked inline · 58. A shared source of uncertainty · PDF code p. 349 · EPUB c58.xhtml · [C37.offMove](C37.lean#L5884)

```lean
theorem offMove :
    offVal offTrips offBase (offRoute 1) -
      offVal offTrips offBase (offRoute 0) = 1/2 ∧
    offVal offTrips offNext (offRoute 1) -
      offVal offTrips offNext (offRoute 0) = 1/2
```


## Proposition 58.3 · A point-identified gain.

The gain in the same world is exactly one half for every rational z.

Checked inline · 58. A shared source of uncertainty · PDF code p. 350 · EPUB c58.xhtml · [C37.offOneWorld](C37.lean#L5899)

```lean
theorem offOneWorld (z : Rat) :
    offVal offTrips offNext (offRoute z) -
      offVal offTrips offBase (offRoute z) = 1/2
```


## Exercise 58.4 · What separate pessimism misses.

Show that comparing the new rule at z equal to zero with the old at z equal to one gives a difference of zero. Can a common z give that difference?

Checked inline · 58. A shared source of uncertainty · PDF code p. 350 · EPUB c58.xhtml · [C37.offSeparate](C37.lean#L5911)

```lean
theorem offSeparate :
    offVal offTrips offNext (offRoute 0) -
      offVal offTrips offBase (offRoute 1) = 0 ∧
    ∀ z, offVal offTrips offNext (offRoute z) -
      offVal offTrips offBase (offRoute z) ≠ 0
```


## Lemma 59.1 · Episode-level mixing.

Giving the episode law of the new policy weight a and the old law weight one minus a yields the same mixture of their values against any common return table.

Checked inline · 59. Randomize before the episode · PDF code p. 352 · EPUB c59.xhtml · [C37.offDeploy](C37.lean#L5936)

```lean
theorem offDeploy (xs : List I) (q p y : I → Rat)
    (a : Rat) :
    offVal xs (offMix a q p) y =
      (1-a)*offVal xs q y + a*offVal xs p y
```


## Exercise 59.2 · The two lost opportunities.

Express the old value minus the mixed value as minus a times the gain z. Express the new value minus the mixed value as (1 − a)z.

Checked inline · 59. Randomize before the episode · PDF code p. 352 · EPUB c59.xhtml · [C37.offOpportunities](C37.lean#L5948)

```lean
theorem offOpportunities (v z a : Rat) :
    let m := (1-a)*v + a*(v+z)
    v-m = -a*z ∧ v+z-m = (1-a)*z
```


## Theorem 59.3 · Two endpoint checks suffice.

For an ordered interval and a valid probability a, the budget certificate holds if and only if minus a times l and (1 − a)u are each at most the budget.

Checked inline · 59. Randomize before the episode · PDF code p. 354 · EPUB c59.xhtml · [C37.offTests](C37.lean#L5969)

```lean
theorem offTests (l u a e : Rat) (h : l ≤ u)
    (ha : 0 ≤ a) (ka : a ≤ 1) :
    OffCert l u a e ↔ -a*l ≤ e ∧ (1-a)*u ≤ e
```


## Exercise 59.4 · Budget zero under dominance.

If every gain is nonnegative, verify zero regret by always choosing the new rule. If every gain is nonpositive, verify zero regret by keeping the old one.

Checked inline · 59. Randomize before the episode · PDF code p. 354 · EPUB c59.xhtml · [C37.offDominant](C37.lean#L5987)

```lean
theorem offDominant (l u : Rat) :
    (0 ≤ l → OffCert l u 1 0) ∧
    (u ≤ 0 → OffCert l u 0 0)
```


## Lemma 60.1 · The balancing coin is legal.

If d and u are nonnegative and their sum is positive, the coin u/(d + u) belongs to the unit interval.

Checked inline · 60. Balancing the worst losses · PDF code p. 357 · EPUB c60.xhtml · [C37.offLegal](C37.lean#L6012)

```lean
theorem offLegal (d u : Rat) (hd : 0 ≤ d) (hu : 0 ≤ u)
    (h : 0 < d+u) :
    0 ≤ offCoin d u ∧ offCoin d u ≤ 1
```

- Checked inside [C37.offLegal / t](C37.lean#L6015) · `:= offFraction 0 (d+u) u h hu (by grind)`
- Checked inside [C37.offLegal / v](C37.lean#L6017) · `: u-0 = u`
- Checked inside [C37.offLegal / w](C37.lean#L6018) · `: d+u-0 = d+u`

## Exercise 60.2 · Equalize and clear.

Prove that the two endpoint losses of the balancing coin are equal to its price, and that multiplying this price by the spread gives du.

Checked inline · 60. Balancing the worst losses · PDF code p. 357 · EPUB c60.xhtml · [C37.offBalance](C37.lean#L6029)

```lean
theorem offBalance (d u : Rat) (h : 0 < d+u) :
    (1-offCoin d u)*u = offPrice d u ∧
    (d+u)*offPrice d u = d*u
```

- Checked inside [C37.offBalance / t](C37.lean#L6032) · `: offCoin d u * (d+u) = u`

## Proposition 60.3 · A feasible price.

Under the same sign and positive spread conditions, the balancing coin satisfies the all-world certificate at its price.

Checked inline · 60. Balancing the worst losses · PDF code p. 358 · EPUB c60.xhtml · [C37.offUpper](C37.lean#L6043)

```lean
theorem offUpper (d u : Rat) (hd : 0 ≤ d) (hu : 0 ≤ u)
    (h : 0 < d+u) :
    OffCert (-d) u (offCoin d u) (offPrice d u)
```


## Exercise 60.4 · The adversary's weights.

Show that u times the loss at the negative endpoint plus d times the loss at the positive endpoint is du, for any coin a. Interpret the coefficients when both endpoints have positive magnitude.

Checked inline · 60. Balancing the worst losses · PDF code p. 359 · EPUB c60.xhtml · [C37.offAdversary](C37.lean#L6057)

```lean
theorem offAdversary (d u a : Rat) :
    u*(-a*(-d)) + d*((1-a)*u) = d*u ∧
    (0 < d → 0 < u →
      0 < u/(d+u) ∧ 0 < d/(d+u) ∧
      u/(d+u) + d/(d+u) = 1 ∧
      (d < u ↔ d/(d+u) < u/(d+u)) ∧
      u/(d+u)*(-a*(-d)) + d/(d+u)*((1-a)*u) = offPrice d u)
```

- Checked inside [C37.offAdversary / h](C37.lean#L6066) · `: 0 < d+u`
- Checked inside [C37.offAdversary / p](C37.lean#L6067) · `: u/(d+u)*(d+u) = u`
- Checked inside [C37.offAdversary / q](C37.lean#L6068) · `: d/(d+u)*(d+u) = d`
- Checked inside [C37.offAdversary / r](C37.lean#L6069) · `:= (offBalance d u h).2`
- Checked inside [C37.offAdversary / clear](C37.lean#L6070) · `(x y : Rat) (e : x*(d+u) = y*(d+u)) : x = y`
- Checked inside [C37.offAdversary / f](C37.lean#L6071) · `:= Rat.le_of_mul_le_mul_right (a := x) (b := y) (by rw [e]; exact Rat.le_refl) h`
- Checked inside [C37.offAdversary / g](C37.lean#L6073) · `:= Rat.le_of_mul_le_mul_right (a := y) (b := x) (by rw [e]; exact Rat.le_refl) h`

## Theorem 61.1 · The unavoidable price.

If d and u are nonnegative with positive sum and any proposed fraction a passes both regret tests throughout the interval from minus d to u at budget e, then the price of the balancing coin is at most e.

Checked inline · 61. A minimax theorem for switching · PDF code p. 361 · EPUB c61.xhtml · [C37.offLower](C37.lean#L6093)

```lean
theorem offLower (d u a e : Rat)
    (hd : 0 ≤ d) (hu : 0 ≤ u) (h : 0 < d+u)
    (t : OffCert (-d) u a e) :
    offPrice d u ≤ e
```

- Checked inside [C37.offLower / p](C37.lean#L6097) · `:= (t (-d) Rat.le_refl (by grind)).1`
- Checked inside [C37.offLower / q](C37.lean#L6098) · `:= (t u (by grind) Rat.le_refl).2`
- Checked inside [C37.offLower / f](C37.lean#L6099) · `:= Rat.mul_le_mul_of_nonneg_left p hu`
- Checked inside [C37.offLower / g](C37.lean#L6100) · `:= Rat.mul_le_mul_of_nonneg_left q hd`
- Checked inside [C37.offLower / v](C37.lean#L6101) · `:= (offAdversary d u a).1`
- Checked inside [C37.offLower / w](C37.lean#L6102) · `:= (offBalance d u h).2`

## Exercise 61.2 · Uniqueness in the interior.

When d and u are both positive show that any fraction attaining the balancing price must equal the balancing coin.

Checked inline · 61. A minimax theorem for switching · PDF code p. 362 · EPUB c61.xhtml · [C37.offUnique](C37.lean#L6112)

```lean
theorem offUnique (d u a : Rat) (hd : 0 < d) (hu : 0 < u)
    (t : OffCert (-d) u a (offPrice d u)) :
    a = offCoin d u
```

- Checked inside [C37.offUnique / p](C37.lean#L6115) · `:= (t (-d) Rat.le_refl (by grind)).1`
- Checked inside [C37.offUnique / q](C37.lean#L6116) · `:= (t u (by grind) Rat.le_refl).2`
- Checked inside [C37.offUnique / z](C37.lean#L6117) · `:= (offBalance d u (by grind)).1`
- Checked inside [C37.offUnique / k](C37.lean#L6118) · `: a ≤ offCoin d u`
- Checked inside [C37.offUnique / j](C37.lean#L6122) · `: 1-a ≤ 1-offCoin d u`

## Theorem 61.3 · Exact reduction of the game.

The world certificate holds if and only if the interval certificate holds with the two sign-corner endpoints, for any rational fraction and budget.

Checked inline · 61. A minimax theorem for switching · PDF code p. 363 · EPUB c61.xhtml · [C37.offGame](C37.lean#L6144)

```lean
theorem offGame (xs : List I) (r : OffBox I)
    (d : I → Rat) (a e : Rat) :
    OffWorlds xs r d a e ↔
      OffCert (offLow xs r d) (offHigh xs r d) a e
```

- Checked inside [C37.offGame / t](C37.lean#L6153) · `:= offBracket xs r d y hy`

## Exercise 61.4 · The collapsed game.

If the gain interval contains only zero, characterize all feasible budgets at any fraction. Why omit this case from the quotient formula?

Checked inline · 61. A minimax theorem for switching · PDF code p. 364 · EPUB c61.xhtml · [C37.offCollapsed](C37.lean#L6162)

```lean
theorem offCollapsed (a e : Rat) :
    OffCert 0 0 a e ↔ 0 ≤ e
```

- Checked inside [C37.offCollapsed / k](C37.lean#L6169) · `: z = 0`

## Lemma 62.1 · Feasibility on actual episodes.

If the lower and upper corner readings are minus d and u with d and u positive, the balancing coin gives a world certificate at its price.

Checked inline · 62. The best deployment against an entire box · PDF code p. 366 · EPUB c62.xhtml · [C37.offPossible](C37.lean#L6185)

```lean
theorem offPossible (xs : List I) (r : OffBox I)
    (f : I → Rat) (d u : Rat)
    (l : offLow xs r f = -d) (k : offHigh xs r f = u)
    (hd : 0 < d) (hu : 0 < u) :
    OffWorlds xs r f (offCoin d u) (offPrice d u)
```


## Exercise 62.2 · No cheaper budget in the box.

Under the same assumptions prove that every world certificate, for any proposed coin, has budget at least the balancing price.

Checked inline · 62. The best deployment against an entire box · PDF code p. 367 · EPUB c62.xhtml · [C37.offNecessary](C37.lean#L6199)

```lean
theorem offNecessary (xs : List I) (r : OffBox I)
    (f : I → Rat) (d u a e : Rat)
    (l : offLow xs r f = -d) (k : offHigh xs r f = u)
    (hd : 0 < d) (hu : 0 < u)
    (h : OffWorlds xs r f a e) : offPrice d u ≤ e
```


## Exercise 62.3 · A budget cannot be negative.

For an arbitrary box and legal coin prove that a valid world certificate has nonnegative budget.

Checked inline · 62. The best deployment against an entire box · PDF code p. 367 · EPUB c62.xhtml · [C37.offPositiveBudget](C37.lean#L6213)

```lean
theorem offPositiveBudget (xs : List I) (r : OffBox I)
    (d : I → Rat) (a e : Rat) (ha : 0 ≤ a) (ka : a ≤ 1)
    (h : OffWorlds xs r d a e) : 0 ≤ e
```


## Theorem 62.4 · Minimax deployment.

For every list, box and contrast the returned probability is legal and its budget is valid in every admissible world. Every other legal probability with a valid budget pays at least this budget.

Checked inline · 62. The best deployment against an entire box · PDF code p. 369 · EPUB c62.xhtml · [C37.offMinimax](C37.lean#L6241)

```lean
theorem offMinimax (xs : List I) (r : OffBox I)
    (d : I → Rat) :
    let m := offPick (offLow xs r d) (offHigh xs r d)
    0 ≤ m.1 ∧ m.1 ≤ 1 ∧ OffWorlds xs r d m.1 m.2 ∧
      ∀ a e, 0 ≤ a → a ≤ 1 →
        OffWorlds xs r d a e → m.2 ≤ e
```

- Checked inside [C37.offMinimax / p](C37.lean#L6247) · `:= offDominant (offLow xs r d) (offHigh xs r d)`
- Checked inside [C37.offMinimax / k](C37.lean#L6248) · `:= offPositiveBudget xs r d`
- Checked inside [C37.offMinimax / hb](C37.lean#L6258) · `: 0 < b`
- Checked inside [C37.offMinimax / hu](C37.lean#L6259) · `: 0 < u`
- Checked inside [C37.offMinimax / eq](C37.lean#L6260) · `: offLow xs r d = -b`
- Checked inside [C37.offMinimax / j](C37.lean#L6261) · `:= offLegal b u (by grind) (by grind) (by grind)`

## Lemma 63.1 · A product bounded by a square.

For every rational c, its square is nonnegative and the product of t minus c with t plus c is at most t squared for any rational t.

Checked inline · 63. How much can one measurement buy? · PDF code p. 371 · EPUB c63.xhtml · [C37.offSquare](C37.lean#L6282)

```lean
theorem offSquare (c t : Rat) :
    0 ≤ c^2 ∧ (t-c)*(t+c) ≤ t^2
```

- Checked inside [C37.offSquare / h](C37.lean#L6284) · `:= offPos [c] (fun i => i)`

## Exercise 63.2 · A crossing window.

When the lower endpoint is strictly negative and the upper strictly positive, show that the balancing price is at most half the radius.

Checked inline · 63. How much can one measurement buy? · PDF code p. 371 · EPUB c63.xhtml · [C37.offHalf](C37.lean#L6294)

```lean
theorem offHalf (c t : Rat) (l : c-t < 0) (u : 0 < c+t) :
    offPrice (-(c-t)) (c+t) ≤ t/2
```

- Checked inside [C37.offHalf / h](C37.lean#L6296) · `: 0 < -(c-t)+(c+t)`
- Checked inside [C37.offHalf / p](C37.lean#L6297) · `:= (offBalance _ _ h).2`
- Checked inside [C37.offHalf / q](C37.lean#L6298) · `:= (offSquare c t).2`

## Theorem 63.3 · A budget for every center.

For every c and nonnegative t, the probability selected by the window rule is legal, gives a certificate at the returned price and has price at most t divided by two.

Checked inline · 63. How much can one measurement buy? · PDF code p. 372 · EPUB c63.xhtml · [C37.offRadius](C37.lean#L6312)

```lean
theorem offRadius (c t : Rat) (ht : 0 ≤ t) :
    let m := offWindow c t
    0 ≤ m.1 ∧ m.1 ≤ 1 ∧ OffCert (c-t) (c+t) m.1 m.2 ∧
      m.2 ≤ t/2
```

- Checked inside [C37.offRadius / p](C37.lean#L6316) · `:= offDominant (c-t) (c+t)`
- Checked inside [C37.offRadius / l](C37.lean#L6322) · `: c-t < 0`
- Checked inside [C37.offRadius / u](C37.lean#L6323) · `: 0 < c+t`
- Checked inside [C37.offRadius / h](C37.lean#L6324) · `: 0 < -(c-t)+(c+t)`
- Checked inside [C37.offRadius / k](C37.lean#L6326) · `:= offUpper _ _ (by grind) (by grind) h`

## Exercise 63.4 · The most difficult center.

Show that any certificate on the symmetric interval from minus t to t, for nonnegative t, requires budget at least t divided by two. Include zero radius.

Checked inline · 63. How much can one measurement buy? · PDF code p. 373 · EPUB c63.xhtml · [C37.offSymmetric](C37.lean#L6336)

```lean
theorem offSymmetric (t a e : Rat) (ht : 0 ≤ t)
    (k : OffCert (-t) t a e) : t/2 ≤ e
```

- Checked inside [C37.offSymmetric / x](C37.lean#L6338) · `:= (k (-t) Rat.le_refl (by grind)).1`
- Checked inside [C37.offSymmetric / y](C37.lean#L6339) · `:= (k t (by grind) Rat.le_refl).2`

## Lemma 64.1 · The remaining window.

For any observed x and unmeasured y in the unit signed interval, with t nonnegative, the gain is between sx minus t and sx plus t.

Checked inline · 64. Inspect a route and then choose · PDF code p. 376 · EPUB c64.xhtml · [C37.offRemaining](C37.lean#L6367)

```lean
theorem offRemaining (s t x y : Rat) (ht : 0 ≤ t)
    (l : -1 ≤ y) (u : y ≤ 1) :
    s*x-t ≤ s*x+t*y ∧ s*x+t*y ≤ s*x+t
```


## Exercise 64.2 · Build the contingent policy.

For t nonnegative prove that choosing the window probability after observing x guarantees a common budget t divided by two.

Checked inline · 64. Inspect a route and then choose · PDF code p. 376 · EPUB c64.xhtml · [C37.offAfter](C37.lean#L6380)

```lean
theorem offAfter (s t : Rat) (ht : 0 ≤ t) :
    OffAudit s t (offFollow s t) (t/2)
```


## Theorem 64.3 · A lower bound against every strategy.

Every valid first-coordinate audit has budget at least t divided by two.

Checked inline · 64. Inspect a route and then choose · PDF code p. 377 · EPUB c64.xhtml · [C37.offBefore](C37.lean#L6400)

```lean
theorem offBefore (s t : Rat) (rule : Rat → Rat) (e : Rat)
    (h : OffAudit s t rule e) : t/2 ≤ e
```

- Checked inside [C37.offBefore / k](C37.lean#L6402) · `:= (h 0 (by grind) (by grind)).2.2`
- Checked inside [C37.offBefore / p](C37.lean#L6403) · `:= (k (-1) (by grind) (by grind)).1`
- Checked inside [C37.offBefore / q](C37.lean#L6404) · `:= (k 1 (by grind) (by grind)).2`

## Exercise 64.4 · What is forced at a neutral observation?

For positive t show that every strategy with budget t divided by two must switch with probability one half after observing zero.

Checked inline · 64. Inspect a route and then choose · PDF code p. 378 · EPUB c64.xhtml · [C37.offNeutral](C37.lean#L6413)

```lean
theorem offNeutral (s t : Rat) (rule : Rat → Rat)
    (ht : 0 < t) (h : OffAudit s t rule (t/2)) :
    rule 0 = 1/2
```

- Checked inside [C37.offNeutral / k](C37.lean#L6416) · `:= (h 0 (by grind) (by grind)).2.2`
- Checked inside [C37.offNeutral / p](C37.lean#L6417) · `:= (k (-1) (by grind) (by grind)).1`
- Checked inside [C37.offNeutral / q](C37.lean#L6418) · `:= (k 1 (by grind) (by grind)).2`
- Checked inside [C37.offNeutral / l](C37.lean#L6419) · `: 1/2 ≤ rule 0`
- Checked inside [C37.offNeutral / u](C37.lean#L6422) · `: rule 0 ≤ 1/2`

## Theorem 65.1 · The optimal single measurement.

For nonnegative s and t the test price is attainable and is at most every budget achievable with one test. It equals half the smaller exposure and is achieved by inspecting a route with larger exposure.

Checked inline · 65. Which uncertainty deserves a measurement? · PDF code p. 381 · EPUB c65.xhtml · [C37.offChoose](C37.lean#L6450)

```lean
theorem offChoose (s t : Rat) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    OffOneTest s t (offTestPrice s t) ∧
    ∀ e, OffOneTest s t e → offTestPrice s t ≤ e
```


## Exercise 65.2 · A fair coin with no test.

Show that a fair coin guarantees half the sum of the two nonnegative exposures as a budget without observing either payoff.

Checked inline · 65. Which uncertainty deserves a measurement? · PDF code p. 382 · EPUB c65.xhtml · [C37.offFairBlind](C37.lean#L6482)

```lean
theorem offFairBlind (s t : Rat) (hs : 0 ≤ s)
    (ht : 0 ≤ t) : OffBlind s t (1/2) ((s+t)/2)
```


## Exercise 65.3 · Two indistinguishable extremes.

Prove that any blind certificate requires budget at least half the sum of the exposures.

Checked inline · 65. Which uncertainty deserves a measurement? · PDF code p. 383 · EPUB c65.xhtml · [C37.offBlindCost](C37.lean#L6497)

```lean
theorem offBlindCost (s t a e : Rat)
    (h : OffBlind s t a e) : (s+t)/2 ≤ e
```

- Checked inside [C37.offBlindCost / k](C37.lean#L6499) · `:= h.2.2`
- Checked inside [C37.offBlindCost / p](C37.lean#L6500) · `:= (k (-1) (-1) (by grind) (by grind) (by grind) (by grind)).1`
- Checked inside [C37.offBlindCost / q](C37.lean#L6502) · `:= (k 1 1 (by grind) (by grind) (by grind) (by grind)).2`

## Corollary 65.4 · The dispatch budget.

At exposures one half and one quarter, a blind fair coin attains the optimal budget three eighths. Measuring the river attains the optimal one-test budget one eighth. Any rule measuring the ring road requires at least one quarter and this is attainable.

Checked inline · 65. Which uncertainty deserves a measurement? · PDF code p. 385 · EPUB c65.xhtml · [C37.offDispatch](C37.lean#L6516)

```lean
theorem offDispatch :
    OffBlind (1/2) (1/4) (1/2) (3/8) ∧
    (∀ a e, OffBlind (1/2) (1/4) a e → 3/8 ≤ e) ∧
    OffAudit (1/2) (1/4) (offFollow (1/2) (1/4)) (1/8) ∧
    (∀ e, OffOneTest (1/2) (1/4) e → 1/8 ≤ e) ∧
    OffAudit (1/4) (1/2) (offFollow (1/4) (1/2)) (1/4) ∧
    ∀ f e, OffAudit (1/4) (1/2) f e → 1/4 ≤ e
```

- Checked inside [C37.offDispatch / hs](C37.lean#L6523) · `: (0:Rat) ≤ 1/2`
- Checked inside [C37.offDispatch / ht](C37.lean#L6524) · `: (0:Rat) ≤ 1/4`
- Checked inside [C37.offDispatch / a](C37.lean#L6525) · `:= offFairBlind _ _ hs ht`
- Checked inside [C37.offDispatch / b](C37.lean#L6526) · `:= offAfter (1/2) _ ht`
- Checked inside [C37.offDispatch / c](C37.lean#L6527) · `:= offAfter (1/4) _ hs`
- Checked inside [C37.offDispatch / z](C37.lean#L6528) · `: ((1:Rat)/2 + 1/4)/2 = 3/8`
- Checked inside [C37.offDispatch / u](C37.lean#L6529) · `: ((1:Rat)/4)/2 = 1/8`
- Checked inside [C37.offDispatch / v](C37.lean#L6530) · `: ((1:Rat)/2)/2 = 1/4`
- Checked inside [C37.offDispatch / j](C37.lean#L6539) · `:= (offChoose _ _ hs ht).2 e h`
