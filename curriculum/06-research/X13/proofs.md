# X13 · Mathematics and Machine Learning

Working draft. The English statements below include the assumptions. The Lean signatures use the variables declared in the linked source. Each numbered result is followed by its proof or solution and its complete code. Local steps are checked within the enclosing declaration.

[PDF](X13.pdf) · [EPUB](X13.epub) · [Dependencies](axioms.txt)

## Lemma 1.1 · Pooling.

For any two lists and a common integer cost function the load on their concatenation is the sum of their loads.

Checked inline · 1. What is being averaged? · PDF code p. 14 · EPUB c1.xhtml · [X13.riskPool](X13.lean#L75)

```lean
theorem riskPool (s t : List α) (f : α → Int) :
    riskSum (s ++ t) f = riskSum s f + riskSum t f
```


## Exercise 1.2 · A fixed fee.

A laboratory charges the same integer c on every ticket. Compute the load as a function of list length, including length zero.

Checked inline · 1. What is being averaged? · PDF code p. 15 · EPUB c1.xhtml · [X13.riskFlat](X13.lean#L88)

```lean
theorem riskFlat (s : List α) (c : Int) :
    riskSum s (fun _ => c) = (s.length : Int)*c
```


## Proposition 1.3 · Dominance on the support.

Let f and g be integer costs. If f is at most g on each record in a list, the same comparison holds for the loads.

Checked inline · 1. What is being averaged? · PDF code p. 16 · EPUB c1.xhtml · [X13.riskMono](X13.lean#L105)

```lean
theorem riskMono (s : List α) (f g : α → Int)
    (h : ∀ x ∈ s, f x ≤ g x) :
    riskSum s f ≤ riskSum s g
```

- Checked inside [X13.riskMono / h₁](X13.lean#L111) · `:= h x (by simp)`
- Checked inside [X13.riskMono / h₂](X13.lean#L112) · `:= ih (fun y hy => h y (by simp [hy]))`

## Exercise 1.4 · Two accounts.

Given integer costs f,g and integer coefficients a,b, show that summing af+bg ticket by ticket yields a times the first load plus b times the second.

Checked inline · 1. What is being averaged? · PDF code p. 17 · EPUB c1.xhtml · [X13.riskLinear](X13.lean#L124)

```lean
theorem riskLinear (s : List α) (f g : α → Int)
    (a b : Int) :
    riskSum s (fun x => a*f x + b*g x) =
    a*riskSum s f + b*riskSum s g
```


## Theorem 2.1 · Regret on a row.

For every row and action the cost equals the floor plus a surcharge. The surcharge is zero on agreement with the Bayes action and the larger count minus the smaller on disagreement.

Checked inline · 2. The Bayes decision on a ticket table · PDF code p. 20 · EPUB c2.xhtml · [X13.riskRegret](X13.lean#L173)

```lean
theorem riskRegret (r : riskRow α) (v : Bool) :
    riskCost r v = riskFloor r + riskExtra r v
```


## Exercise 2.2 · Uniqueness and ties.

Characterize the actions paying exactly the floor without using a maximum or a minimum in the answer.

Checked inline · 2. The Bayes decision on a ticket table · PDF code p. 21 · EPUB c2.xhtml · [X13.riskTie](X13.lean#L185)

```lean
theorem riskTie (r : riskRow α) (v : Bool) :
    riskCost r v = riskFloor r ↔
    v = riskVote r ∨ r.pos = r.neg
```


## Theorem 2.3 · Table decomposition.

For any table and any function from features to actions the load equals the sum of row floors plus the sum of the disagreement surcharges.

Checked inline · 2. The Bayes decision on a ticket table · PDF code p. 22 · EPUB c2.xhtml · [X13.riskTable](X13.lean#L204)

```lean
theorem riskTable (s : List (riskRow α)) (h : α → Bool) :
    riskSum s (fun r => riskCost r (h r.key)) =
    riskSum s riskFloor +
    riskSum s (fun r => riskExtra r (h r.key))
```


## Exercise 2.4 · An attainable optimum.

Suppose b is a function of the feature agreeing with the Bayes action on every row of the table. Show that its load is no greater than that of any feature rule h.

Checked inline · 2. The Bayes decision on a ticket table · PDF code p. 23 · EPUB c2.xhtml · [X13.riskBayes](X13.lean#L222)

```lean
theorem riskBayes (s : List (riskRow α)) (b h : α → Bool)
    (fit : ∀ r ∈ s, b r.key = riskVote r) :
    riskSum s (fun r => riskCost r (b r.key)) ≤
    riskSum s (fun r => riskCost r (h r.key))
```


## Lemma 3.1 · Action before aggregation.

The cost of a common action on the merged row is the sum of its costs on the two original rows.

Checked inline · 3. The price of hiding a feature · PDF code p. 26 · EPUB c3.xhtml · [X13.riskMergeCost](X13.lean#L257)

```lean
theorem riskMergeCost (r s : riskRow α) (v : Bool) :
    riskCost (riskMerge r s) v =
    riskCost r v + riskCost s v
```


## Exercise 3.2 · Can hiding help?

Compare the sum of floors to the floor after merging. State a weak inequality valid even with empty rows.

Checked inline · 3. The price of hiding a feature · PDF code p. 27 · EPUB c3.xhtml · [X13.riskHide](X13.lean#L269)

```lean
theorem riskHide (r s : riskRow α) :
    riskFloor r + riskFloor s ≤ riskFloor (riskMerge r s)
```


## Theorem 3.3 · Exact value of separation.

Subtract the two separate floors from the merged floor. The difference is zero if the two row votes agree. Otherwise it equals the smaller of the two row gaps.

Checked inline · 3. The price of hiding a feature · PDF code p. 28 · EPUB c3.xhtml · [X13.riskInfo](X13.lean#L284)

```lean
theorem riskInfo (r s : riskRow α) :
    riskFloor (riskMerge r s) - (riskFloor r + riskFloor s) =
    if riskVote r = riskVote s then 0
    else min (riskGap r) (riskGap s)
```


## Exercise 3.4 · Two pure dates.

Put m defective components and no sound components on the first date and n sound components and no defective ones on the second. Compute the separate total and the merged floor for arbitrary m,n.

Checked inline · 3. The price of hiding a feature · PDF code p. 29 · EPUB c3.xhtml · [X13.riskPure](X13.lean#L301)

```lean
theorem riskPure (m n : Nat) :
    let r : riskRow Unit := ⟨(),m,0⟩
    let s : riskRow Unit := ⟨(),0,n⟩
    riskFloor r + riskFloor s = 0 ∧
      riskFloor (riskMerge r s) = min (m : Int) (n : Int)
```


## Lemma 4.1 · A signed perturbation.

The change of score from a to a+u is twice u times the balance residual Ta−pq, plus Tu². The identity holds for arbitrary integral q,a,u.

Checked inline · 4. Forecasts before decisions · PDF code p. 32 · EPUB c4.xhtml · [X13.riskPerturb](X13.lean#L336)

```lean
theorem riskPerturb (r : riskRow α) (q a u : Int) :
    riskSquare r q (a+u) - riskSquare r q a =
    2*u*riskBalance r q a + riskSize r*u^2
```


## Exercise 4.2 · Choose the reporting grid.

Use the row size T as q. Find a report with zero balance residual and give the exact score difference between any integer a and your report.

Checked inline · 4. Forecasts before decisions · PDF code p. 32 · EPUB c4.xhtml · [X13.riskExactGrid](X13.lean#L349)

```lean
theorem riskExactGrid (r : riskRow α) (a : Int) :
    riskBalance r (riskSize r) r.pos = 0 ∧
    riskSquare r (riskSize r) a -
      riskSquare r (riskSize r) r.pos =
      riskSize r*(a-(r.pos : Int))^2
```


## Theorem 4.3 · A certificate for a squared-loss optimum.

Given any grid parameter q and a report m with zero balance residual, the score at m is at most the score at every integer a.

Checked inline · 4. Forecasts before decisions · PDF code p. 34 · EPUB c4.xhtml · [X13.riskSquareMin](X13.lean#L367)

```lean
theorem riskSquareMin (r : riskRow α) (q m a : Int)
    (hm : riskBalance r q m = 0) :
    riskSquare r q m ≤ riskSquare r q a
```

- Checked inside [X13.riskSquareMin / h](X13.lean#L370) · `:= riskPerturb r q m (a-m)`
- Checked inside [X13.riskSquareMin / hu](X13.lean#L372) · `: 0 ≤ (a-m)^2`
- Checked inside [X13.riskSquareMin / t](X13.lean#L376) · `: 0 ≤ m-a`
- Checked inside [X13.riskSquareMin / p](X13.lean#L377) · `:= Int.mul_nonneg t t`
- Checked inside [X13.riskSquareMin / ht](X13.lean#L380) · `: 0 ≤ riskSize r`
- Checked inside [X13.riskSquareMin / t](X13.lean#L382) · `:= Int.mul_nonneg ht hu`

## Exercise 4.4 · A two-neighbor test.

Show that the score at m is no greater than the scores at m−1 and m+1 precisely when twice its balance residual lies in the closed interval from −T to T.

Checked inline · 4. Forecasts before decisions · PDF code p. 35 · EPUB c4.xhtml · [X13.riskNeighbors](X13.lean#L393)

```lean
theorem riskNeighbors (r : riskRow α) (q m : Int) :
    (riskSquare r q m ≤ riskSquare r q (m-1) ∧
     riskSquare r q m ≤ riskSquare r q (m+1)) ↔
    (-riskSize r ≤ 2*riskBalance r q m ∧
     2*riskBalance r q m ≤ riskSize r)
```

- Checked inside [X13.riskNeighbors / a](X13.lean#L398) · `:= riskPerturb r q m (-1)`
- Checked inside [X13.riskNeighbors / b](X13.lean#L399) · `:= riskPerturb r q m 1`

## Lemma 5.1 · Membership.

The returned entry belongs to the list consisting of the initial entry followed by its challengers.

Checked inline · 5. Choosing from a catalogue · PDF code p. 38 · EPUB c5.xhtml · [X13.riskPickMem](X13.lean#L429)

```lean
theorem riskPickMem (f : H → Int) (a : H) (s : List H) :
    riskPick f a s ∈ a :: s
```

- Checked inside [X13.riskPickMem / h](X13.lean#L435) · `:= ih (if f b < f a then b else a)`

## Exercise 5.2 · Protect the starting score.

Show that no list of challengers can make the score of the final choice exceed the score of the initial entry.

Checked inline · 5. Choosing from a catalogue · PDF code p. 39 · EPUB c5.xhtml · [X13.riskProtect](X13.lean#L449)

```lean
theorem riskProtect (f : H → Int) (a : H) (s : List H) :
    f (riskPick f a s) ≤ f a
```


## Theorem 5.3 · Exact finite minimization.

For every integer score f and every member h of the catalogue including its initial entry, the returned score is at most f(h).

Checked inline · 5. Choosing from a catalogue · PDF code p. 40 · EPUB c5.xhtml · [X13.riskERM](X13.lean#L468)

```lean
theorem riskERM (f : H → Int) (a h : H) (s : List H)
    (mem : h ∈ a :: s) : f (riskPick f a s) ≤ f h
```


## Exercise 5.4 · Ties as a policy.

Suppose no challenger has a score strictly below the starting score. Identify the returned entry itself, even when several entries are minimizers.

Checked inline · 5. Choosing from a catalogue · PDF code p. 41 · EPUB c5.xhtml · [X13.riskRetain](X13.lean#L489)

```lean
theorem riskRetain (f : H → Int) (a : H) (s : List H)
    (best : ∀ b ∈ s, f a ≤ f b) : riskPick f a s = a
```

- Checked inside [X13.riskRetain / he](X13.lean#L494) · `:= best b (by simp)`

## Lemma 6.1 · One-sided transfer.

Suppose P(w) ≤ S(w)+a, S(w) ≤ S(h)+e and S(h) ≤ P(h)+b. Then P(w) ≤ P(h)+a+b+e.

Checked inline · 6. When is a training winner trustworthy? · PDF code p. 44 · EPUB c6.xhtml · [X13.riskTransfer](X13.lean#L516)

```lean
theorem riskTransfer (P S : H → Int) (w h : H) (a b e : Int)
    (win : P w ≤ S w+a) (fit : S w ≤ S h+e)
    (cmp : S h ≤ P h+b) : P w ≤ P h+a+b+e
```


## Exercise 6.2 · A trusted reference.

Assume the winner is in a catalogue with a tube of radius d. Suppose its training score is at most that of a reference h and the two boards agree exactly on h. Bound the population score of the winner by P(h)+d, allowing the reference to lie outside the catalogue.

Checked inline · 6. When is a training winner trustworthy? · PDF code p. 45 · EPUB c6.xhtml · [X13.riskReference](X13.lean#L535)

```lean
theorem riskReference (s : List H) (P S : H → Int)
    (d : Int) (w h : H) (tube : riskTube s P S d)
    (m : w ∈ s) (fit : S w ≤ S h) (ref : S h = P h) :
    P w ≤ P h+d
```

- Checked inside [X13.riskReference / h₀](X13.lean#L539) · `:= (tube w m).1`

## Theorem 6.3 · Generalization from a tube.

If the two scoreboards satisfy a tube of radius d on the initial entry a and the list s of challengers, the population score of the training choice is at most P(h)+2d for every entry h of that catalogue.

Checked inline · 6. When is a training winner trustworthy? · PDF code p. 46 · EPUB c6.xhtml · [X13.riskTubeERM](X13.lean#L552)

```lean
theorem riskTubeERM (a : H) (s : List H) (P S : H → Int)
    (d : Int) (tube : riskTube (a :: s) P S d)
    (h : H) (mem : h ∈ a :: s) :
    P (riskPick S a s) ≤ P h+2*d
```

- Checked inside [X13.riskTubeERM / t](X13.lean#L556) · `:= riskTransfer P S (riskPick S a s) h d d 0 (tube _ (riskPickMem S a s)).1 (by simpa using riskERM S a h s mem) (tube h mem).2`

## Exercise 6.4 · A sharp tie.

For every nonnegative integer d construct two models and two scoreboards in a tube of radius d for which selection leaves population score exactly 2d above the competitor.

Checked inline · 6. When is a training winner trustworthy? · PDF code p. 47 · EPUB c6.xhtml · [X13.riskTight](X13.lean#L569)

```lean
theorem riskTight (d : Int) (hd : 0 ≤ d) :
    let P := fun b : Bool => if b then (0 : Int) else 2*d
    let S := fun _ : Bool => d
    riskTube [false,true] P S d ∧
    P (riskPick S false [true]) = P true+2*d
```


## Lemma 7.1 · Enlarge an event.

If on the given list every ticket passing test p passes test q, the mass of p is at most that of q.

Checked inline · 7. Charging the first bad model · PDF code p. 50 · EPUB c7.xhtml · [X13.riskEnlarge](X13.lean#L604)

```lean
theorem riskEnlarge (s : List α) (p q : α → Bool)
    (h : ∀ x ∈ s, p x = true → q x = true) :
    riskMass s p ≤ riskMass s q
```

- Checked inside [X13.riskEnlarge / t](X13.lean#L609) · `:= h x hx`

## Exercise 7.2 · Pay for overlap once.

Show that the mass of the disjunction plus the mass of the conjunction equals the sum of the two individual masses.

Checked inline · 7. Charging the first bad model · PDF code p. 51 · EPUB c7.xhtml · [X13.riskOverlap](X13.lean#L620)

```lean
theorem riskOverlap (s : List α) (p q : α → Bool) :
    riskMass s (fun x => p x || q x) +
    riskMass s (fun x => p x && q x) =
    riskMass s p + riskMass s q
```


## Theorem 7.3 · Finite union with unequal allowances.

Let p(h,x) be a test for entry h on ticket x. If each listed entry has mass at most its integer allowance, the mass of tickets on which some listed test passes is at most the sum of allowances over the catalogue.

Checked inline · 7. Charging the first bad model · PDF code p. 52 · EPUB c7.xhtml · [X13.riskUnion](X13.lean#L644)

```lean
theorem riskUnion (s : List α) (c : List H)
    (p : H → α → Bool) (B : H → Int)
    (h : ∀ k ∈ c, riskMass s (p k) ≤ B k) :
    riskMass s (fun x => c.any (fun k => p k x)) ≤
    riskSum c B
```

- Checked inside [X13.riskUnion / hd](X13.lean#L653) · `:= h a (by simp)`
- Checked inside [X13.riskUnion / ht](X13.lean#L654) · `:= ih (fun k hk => h k (by simp [hk]))`
- Checked inside [X13.riskUnion / ov](X13.lean#L655) · `:= riskOverlap s (p a) q`
- Checked inside [X13.riskUnion / nn](X13.lean#L656) · `: 0 ≤ riskMass s (fun x => p a x && q x)`
- Checked inside [X13.riskUnion / l](X13.lean#L657) · `:= riskMono s (fun _ => 0) (fun x => riskMark (p a x && q x)) (by intro x _; unfold riskMark; split <;> omega)`

## Exercise 7.4 · A common budget for a selected failure.

Suppose every listed model test has mass at most B. Let e be an event such that each passing ticket in the experiment list has some listed witness passing its model test. Bound the mass of e by the catalogue length times B.

Checked inline · 7. Charging the first bad model · PDF code p. 53 · EPUB c7.xhtml · [X13.riskCover](X13.lean#L673)

```lean
theorem riskCover (s : List α) (c : List H)
    (p : H → α → Bool) (B : Int) (e : α → Bool)
    (h : ∀ k ∈ c, riskMass s (p k) ≤ B)
    (w : ∀ x ∈ s, e x = true → ∃ k ∈ c, p k x = true) :
    riskMass s e ≤ (c.length : Int)*B
```

- Checked inside [X13.riskCover / t](X13.lean#L678) · `:= riskUnion s c p (fun _ => B) h`

## Lemma 8.1 · A transformed record.

For any transformation t from records to another type and integer cost f on that type, the load of f on the mapped list equals the load of x ↦ f(t(x)) on the input list.

Checked inline · 8. Enumerating a training experiment · PDF code p. 56 · EPUB c8.xhtml · [X13.riskMap](X13.lean#L703)

```lean
theorem riskMap (s : List α) (t : α → β) (f : β → Int) :
    riskSum (s.map t) f = riskSum s (fun x => f (t x))
```


## Exercise 8.2 · A tray per record.

Now let t send each record to a list of outputs. Concatenate the lists in order. Show that the total cost of the resulting list is the load on the input list with each record charged the total on its own tray.

Checked inline · 8. Enumerating a training experiment · PDF code p. 57 · EPUB c8.xhtml · [X13.riskTrays](X13.lean#L717)

```lean
theorem riskTrays (s : List α) (t : α → List β)
    (f : β → Int) :
    riskSum (s.flatMap t) f =
      riskSum s (fun x => riskSum (t x) f)
```


## Theorem 8.3 · Number of histories.

For every finite population of size M and every natural n the experiment list has length M raised to n, counting positions with multiplicity.

Checked inline · 8. Enumerating a training experiment · PDF code p. 58 · EPUB c8.xhtml · [X13.riskCubeSize](X13.lean#L746)

```lean
theorem riskCubeSize (s : List α) (n : Nat) :
    ((riskCube s n).length : Int) = (s.length : Int)^n
```

- Checked inside [X13.riskCubeSize / t](X13.lean#L751) · `:= riskTrays (riskCube s n) (fun xs => s.map (fun z => z :: xs)) (fun _ => 1)`

## Exercise 8.4 · Length of one history.

If xs occurs in the experiment list with parameter n, prove that its length is n. Do not assume that the records in xs are distinct.

Checked inline · 8. Enumerating a training experiment · PDF code p. 59 · EPUB c8.xhtml · [X13.riskHistory](X13.lean#L763)

```lean
theorem riskHistory (s : List α) (n : Nat) (xs : List α)
    (m : xs ∈ riskCube s n) : xs.length = n
```


## Lemma 9.1 · A shared gate.

The mass of tickets on which both p and a fixed Boolean b pass equals the mass of p times the mark of b.

Checked inline · 9. How often can an error hide? · PDF code p. 61 · EPUB c9.xhtml · [X13.riskGate](X13.lean#L791)

```lean
theorem riskGate (s : List α) (p : α → Bool) (b : Bool) :
    riskMass s (fun x => p x && b) =
    riskMass s p * riskMark b
```


## Exercise 9.2 · Count the other color.

Let M be the population length and A the mass of p. Show that the mass of tickets failing p equals M−A.

Checked inline · 9. How often can an error hide? · PDF code p. 62 · EPUB c9.xhtml · [X13.riskComplement](X13.lean#L803)

```lean
theorem riskComplement (s : List α) (p : α → Bool) :
    riskMass s (fun z => !(p z)) =
    (s.length : Int) - riskMass s p
```


## Theorem 9.3 · Exact survival count.

If the passing mass of test p is A, the mass of consistent histories in the n-draw experiment is A raised to n.

Checked inline · 9. How often can an error hide? · PDF code p. 63 · EPUB c9.xhtml · [X13.riskSurvive](X13.lean#L826)

```lean
theorem riskSurvive (s : List α) (p : α → Bool) (n : Nat) :
    riskMass (riskCube s n) (fun xs => xs.all p) =
    (riskMass s p)^n
```

- Checked inside [X13.riskSurvive / step](X13.lean#L832) · `(xs : List α) : riskSum (s.map (fun z => z :: xs)) (fun ys => riskMark (ys.all p)) = riskMass s p * riskMark (xs.all p)`
- Checked inside [X13.riskSurvive / t](X13.lean#L838) · `:= riskLinear (riskCube s n) (fun xs => riskMark (xs.all p)) (fun _ => 0) (riskMass s p) 0`

## Exercise 9.4 · The first visible error by a deadline.

Among n-draw histories, count those for which the all test returns false in terms of M, A and n. Include the case n equal to zero.

Checked inline · 9. How often can an error hide? · PDF code p. 64 · EPUB c9.xhtml · [X13.riskDetected](X13.lean#L855)

```lean
theorem riskDetected (s : List α) (p : α → Bool) (n : Nat) :
    riskMass (riskCube s n) (fun xs => !(xs.all p)) =
    (s.length : Int)^n - (riskMass s p)^n
```


## Lemma 10.1 · Mass is a count.

For any list and Boolean test, the mass lies between zero and the length inclusive.

Checked inline · 10. The freedom to search · PDF code p. 67 · EPUB c10.xhtml · [X13.riskRange](X13.lean#L876)

```lean
theorem riskRange (s : List α) (p : α → Bool) :
    0 ≤ riskMass s p ∧ riskMass s p ≤ (s.length : Int)
```


## Exercise 10.2 · Uniform allowance.

If 0 ≤ a ≤ b are integers, prove for every natural exponent n that a raised to n is no greater than b raised to n.

Checked inline · 10. The freedom to search · PDF code p. 67 · EPUB c10.xhtml · [X13.riskPower](X13.lean#L894)

```lean
theorem riskPower (a b : Int) (n : Nat)
    (ha : 0 ≤ a) (hab : a ≤ b) : a^n ≤ b^n
```


## Theorem 10.3 · Consistent selection.

Let B be nonnegative. Suppose the selector A returns a catalogue member on every history in the n-draw experiment. The mass of histories on which A returns a consistent but poor model is at most K times B raised to n.

Checked inline · 10. The freedom to search · PDF code p. 69 · EPUB c10.xhtml · [X13.riskSelect](X13.lean#L919)

```lean
theorem riskSelect (s : List α) (c : List H)
    (p : H → α → Bool) (A : List α → H)
    (B : Int) (n : Nat) (hb : 0 ≤ B)
    (mem : ∀ xs ∈ riskCube s n, A xs ∈ c) :
    riskMass (riskCube s n)
      (fun xs => riskPoor s p B (A xs) xs) ≤
    (c.length : Int)*B^n
```


## Exercise 10.4 · Halving the passing fraction.

Let F be any integer satisfying F ≤ K times B raised to n. If K and B are nonnegative and twice B is at most M, prove the cleared bound that two raised to n times F is at most K times M raised to n.

Checked inline · 10. The freedom to search · PDF code p. 70 · EPUB c10.xhtml · [X13.riskHalf](X13.lean#L945)

```lean
theorem riskHalf (F K B M : Int) (n : Nat)
    (hk : 0 ≤ K) (hb : 0 ≤ B) (h : 2*B ≤ M)
    (t : F ≤ K*B^n) : 2^n*F ≤ K*M^n
```

- Checked inside [X13.riskHalf / a](X13.lean#L948) · `:= Int.mul_le_mul_of_nonneg_left t (Int.pow_nonneg (m := n) (show (0 : Int) ≤ 2 by decide))`
- Checked inside [X13.riskHalf / b](X13.lean#L950) · `:= Int.mul_le_mul_of_nonneg_left (riskPower (2*B) M n (by omega) h) hk`

## Lemma 11.1 · Slice a product event.

For a Boolean event p on pairs, its mass in the product list equals the load on the first list that charges each u the mass of v with p(u,v) true in the second list.

Checked inline · 11. A message and a validation sample · PDF code p. 73 · EPUB c11.xhtml · [X13.riskSlice](X13.lean#L980)

```lean
theorem riskSlice (a : List U) (b : List V)
    (p : U × V → Bool) :
    riskMass (riskPairs a b) p =
    riskSum a (fun u => riskMass b (fun v => p (u,v)))
```


## Exercise 11.2 · A uniform bound over archives.

Suppose every u in the first list has a slice of mass at most D. Show that the total event mass is at most the first length times D.

Checked inline · 11. A message and a validation sample · PDF code p. 74 · EPUB c11.xhtml · [X13.riskSlices](X13.lean#L995)

```lean
theorem riskSlices (a : List U) (b : List V)
    (p : U × V → Bool) (D : Int)
    (h : ∀ u ∈ a, riskMass b (fun v => p (u,v)) ≤ D) :
    riskMass (riskPairs a b) p ≤ (a.length : Int)*D
```


## Theorem 11.3 · Validation with shared data.

Let B be nonnegative. The mass of experiment pairs on which the reconstructed rule passes the whole validation list but passes at most B population tickets is at most M raised to k times K times B raised to n.

Checked inline · 11. A message and a validation sample · PDF code p. 76 · EPUB c11.xhtml · [X13.riskMessage](X13.lean#L1014)

```lean
theorem riskMessage (s : List α) (c : List H)
    (p : List α → H → α → Bool)
    (A : List α → List α → H)
    (B : Int) (k n : Nat) (hb : 0 ≤ B)
    (mem : ∀ u ∈ riskCube s k, ∀ v ∈ riskCube s n,
      A u v ∈ c) :
    riskMass (riskPairs (riskCube s k) (riskCube s n))
      (fun w => riskPoor s (p w.1) B (A w.1 w.2) w.2) ≤
    (s.length : Int)^k*((c.length : Int)*B^n)
```


## Exercise 11.4 · Memorizing the test ticket.

For the population consisting of false and true once each, compute the mass of one-ticket histories on which the leaked rule is consistent and passes at most one population ticket. Compare to the allowance for one predetermined model at B = 1.

Checked inline · 11. A message and a validation sample · PDF code p. 77 · EPUB c11.xhtml · [X13.riskLeak](X13.lean#L1038)

```lean
theorem riskLeak :
    let s := [false,true]
    let p := fun xs : List Bool => fun z => xs.contains z
    let e := fun xs : List Bool => riskPoor s p 1 xs xs
    riskMass (riskCube s 1) e = 2 ∧
      (1 : Int)*1^1 < riskMass (riskCube s 1) e
```


## Lemma 12.1 · The two boards on one scale.

The load of the centered charge on any list xs equals M times its observed load of f minus the length of xs times T.

Checked inline · 12. Centering a noisy score · PDF code p. 80 · EPUB c12.xhtml · [X13.riskBoards](X13.lean#L1071)

```lean
theorem riskBoards (s xs : List α) (f : α → Int) :
    riskSum xs (riskCenter s f) =
    (s.length : Int)*riskSum xs f -
      (xs.length : Int)*riskSum s f
```

- Checked inside [X13.riskBoards / h](X13.lean#L1075) · `:= riskLinear xs f (fun _ => riskSum s f) (s.length : Int) (-1)`

## Exercise 12.2 · Balance the population.

Prove that the centered load on the population itself is zero. Include the empty population.

Checked inline · 12. Centering a noisy score · PDF code p. 80 · EPUB c12.xhtml · [X13.riskCentered](X13.lean#L1087)

```lean
theorem riskCentered (s : List α) (f : α → Int) :
    riskSum s (riskCenter s f) = 0
```


## Theorem 12.3 · Exact centered energy.

For every finite population and every integer score f the energy of its centered charge equals M times the difference MQ−T².

Checked inline · 12. Centering a noisy score · PDF code p. 81 · EPUB c12.xhtml · [X13.riskVariance](X13.lean#L1102)

```lean
theorem riskVariance (s : List α) (f : α → Int) :
    riskEnergy s (riskCenter s f) =
    (s.length : Int)*((s.length : Int)*riskEnergy s f -
      (riskSum s f)^2)
```

- Checked inside [X13.riskVariance / t](X13.lean#L1110) · `: (fun z => (riskCenter s f z)^2) = (fun z => 1*W z + 1*T^2)`
- Checked inside [X13.riskVariance / u](X13.lean#L1115) · `: riskSum s W = M^2*riskEnergy s f + (-2*M*T)*T`

## Exercise 12.4 · Binary energy.

Let T be the mass of an error event and E the centered energy of its marks on M tickets. Show that 4E + M(M−2T)² = M³ and deduce 4E ≤ M³.

Checked inline · 12. Centering a noisy score · PDF code p. 83 · EPUB c12.xhtml · [X13.riskBinary](X13.lean#L1131)

```lean
theorem riskBinary (s : List α) (p : α → Bool) :
    let M : Int := s.length
    let T := riskMass s p
    let E := riskEnergy s (riskCenter s (fun z => riskMark (p z)))
    4*E + M*(M-2*T)^2 = M^3 ∧ 4*E ≤ M^3
```

- Checked inside [X13.riskBinary / t](X13.lean#L1137) · `: (fun z => (f z)^2) = f`
- Checked inside [X13.riskBinary / u](X13.lean#L1141) · `: riskEnergy s f = riskSum s f`
- Checked inside [X13.riskBinary / v](X13.lean#L1144) · `: 4*riskEnergy s (riskCenter s f) + M*(M-2*riskSum s f)^2 = M^3`
- Checked inside [X13.riskBinary / b](X13.lean#L1149) · `:= Int.mul_nonneg (show 0 ≤ M by unfold M; omega) (Int.sq_nonneg (M-2*riskSum s f))`

## Lemma 13.1 · Shift a balanced charge.

If the load of g on the population is zero, the energy of the charge g+u is E+Mu² for every integer u.

Checked inline · 13. Repeating a centered experiment · PDF code p. 85 · EPUB c13.xhtml · [X13.riskShift](X13.lean#L1169)

```lean
theorem riskShift (s : List α) (g : α → Int)
    (h : riskSum s g = 0) (u : Int) :
    riskEnergy s (fun z => g z+u) =
    riskEnergy s g + (s.length : Int)*u^2
```

- Checked inside [X13.riskShift / t](X13.lean#L1175) · `: (fun z => (g z+u)^2) = (fun z => 1*W z + 1*u^2)`
- Checked inside [X13.riskShift / v](X13.lean#L1180) · `: riskSum s W = riskEnergy s g`

## Exercise 13.2 · The initial energy.

Determine D(0) for any population and any g. Does this require a zero-load hypothesis?

Checked inline · 13. Repeating a centered experiment · PDF code p. 87 · EPUB c13.xhtml · [X13.riskPathZero](X13.lean#L1203)

```lean
theorem riskPathZero (s : List α) (g : α → Int) :
    riskPath s g 0 = 0
```


## Theorem 13.3 · Second-moment recursion.

For a charge with zero population load, D(n+1) equals M raised to n times E plus M times D(n).

Checked inline · 13. Repeating a centered experiment · PDF code p. 88 · EPUB c13.xhtml · [X13.riskPathStep](X13.lean#L1215)

```lean
theorem riskPathStep (s : List α) (g : α → Int)
    (h : riskSum s g = 0) (n : Nat) :
    riskPath s g (n+1) =
    (s.length : Int)^n*riskEnergy s g +
      (s.length : Int)*riskPath s g n
```

- Checked inside [X13.riskPathStep / tray](X13.lean#L1223) · `(xs : List α) : riskSum (s.map (fun z => z :: xs)) F = 1*E + M*F xs`

## Exercise 13.4 · Solve the recurrence.

Assume g has zero population load. For each positive sample length n+1 prove that D(n+1) is exactly (n+1) times M raised to n times E. Give a proof that involves no cancellation of a power of M.

Checked inline · 13. Repeating a centered experiment · PDF code p. 89 · EPUB c13.xhtml · [X13.riskPathExact](X13.lean#L1242)

```lean
theorem riskPathExact (s : List α) (g : α → Int)
    (h : riskSum s g = 0) (n : Nat) :
    riskPath s g (n+1) =
    ((n : Int)+1)*(s.length : Int)^n*riskEnergy s g
```


## Lemma 14.1 · Pay for a flag.

If d is nonnegative, d² times the mark of the test on any integer u is at most u².

Checked inline · 14. From squared deviations to exception counts · PDF code p. 92 · EPUB c14.xhtml · [X13.riskPay](X13.lean#L1276)

```lean
theorem riskPay (d u : Int) (hd : 0 ≤ d) :
    d^2*riskMark (riskOut d u) ≤ u^2
```

- Checked inside [X13.riskPay / t](X13.lean#L1283) · `:= Int.mul_le_mul (show d ≤ u by omega) (show d ≤ u by omega) hd (by omega)`
- Checked inside [X13.riskPay / t](X13.lean#L1286) · `:= Int.mul_le_mul (show d ≤ -u by omega) (show d ≤ -u by omega) hd (by omega)`

## Exercise 14.2 · Finite second-moment inequality.

Let g assign any integer to each experiment in a list a. Bound d² times the mass of experiments for which g is flagged by the energy of g on a, for d nonnegative.

Checked inline · 14. From squared deviations to exception counts · PDF code p. 93 · EPUB c14.xhtml · [X13.riskSecond](X13.lean#L1300)

```lean
theorem riskSecond (a : List U) (g : U → Int)
    (d : Int) (hd : 0 ≤ d) :
    d^2*riskMass a (fun x => riskOut d (g x)) ≤
    riskEnergy a g
```

- Checked inside [X13.riskSecond / h](X13.lean#L1305) · `:= riskLinear a m (fun _ => 0) (d^2) 0`

## Theorem 14.3 · One policy on a product experiment.

Let E be the population energy of the centered charge for f. For d nonnegative, d² times the mass of exceptional histories with n+1 draws is at most (n+1) times M raised to n times E.

Checked inline · 14. From squared deviations to exception counts · PDF code p. 95 · EPUB c14.xhtml · [X13.riskFixed](X13.lean#L1330)

```lean
theorem riskFixed (s : List α) (f : α → Int)
    (d : Int) (hd : 0 ≤ d) (n : Nat) :
    d^2*riskMass (riskCube s (n+1)) (riskException s f d) ≤
    ((n : Int)+1)*(s.length : Int)^n *
      riskEnergy s (riskCenter s f)
```


## Exercise 14.4 · Convert a moment bound into a count.

Assume d is positive and the centered energy for f is at most V. Bound the exceptional mass on n+1 draws by the integer quotient of (n+1) times M raised to n times V by d², rounded down.

Checked inline · 14. From squared deviations to exception counts · PDF code p. 96 · EPUB c14.xhtml · [X13.riskAllowance](X13.lean#L1349)

```lean
theorem riskAllowance (s : List α) (f : α → Int)
    (d V : Int) (n : Nat) (hd : 0 < d)
    (hv : riskEnergy s (riskCenter s f) ≤ V) :
    riskMass (riskCube s (n+1)) (riskException s f d) ≤
    (((n : Int)+1)*(s.length : Int)^n*V) / d^2
```

- Checked inside [X13.riskAllowance / hsq](X13.lean#L1354) · `: 0 < d^2`

## Theorem 15.1 · Uniform deviation.

Suppose d is positive and every entry in a catalogue of size K has centered population energy at most V. In the experiment with n+1 draws the mass of histories with any exceptional entry is at most K times the floor of (n+1) times M raised to n times V divided by d².

Checked inline · 15. A guarantee for the trained predictor · PDF code p. 99 · EPUB c15.xhtml · [X13.riskUniform](X13.lean#L1391)

```lean
theorem riskUniform (s : List α) (c : List H)
    (f : H → α → Int) (d V : Int) (n : Nat)
    (hd : 0 < d)
    (hv : ∀ h ∈ c, riskEnergy s (riskCenter s (f h)) ≤ V) :
    riskMass (riskCube s (n+1)) (riskAlarm s c f d) ≤
    (c.length : Int)*riskBudget s.length V d n
```


## Exercise 15.2 · A bad selection triggers an alarm.

On any population and observed list, show that a failure of the selected model implies an exception somewhere in the full catalogue.

Checked inline · 15. A guarantee for the trained predictor · PDF code p. 101 · EPUB c15.xhtml · [X13.riskWitness](X13.lean#L1428)

```lean
theorem riskWitness (s xs : List α) (a : H) (c : List H)
    (f : H → α → Int) (d : Int)
    (hf : riskFailure s a c f d xs = true) :
    riskAlarm s (a :: c) f d xs = true
```

- Checked inside [X13.riskWitness / tube](X13.lean#L1434) · `: riskTube (a :: c) (riskPop s xs f) (riskTrain s xs f) d`
- Checked inside [X13.riskWitness / ok](X13.lean#L1437) · `: ¬riskException s (f h) d xs = true`

## Theorem 15.3 · Excess risk of the training choice.

With positive d and centered energy at most V for every entry of the full catalogue, the failure mass on n+1 draws is at most K times the integer budget from Theorem 15.1.

Checked inline · 15. A guarantee for the trained predictor · PDF code p. 102 · EPUB c15.xhtml · [X13.riskLearn](X13.lean#L1455)

```lean
theorem riskLearn (s : List α) (a : H) (c : List H)
    (f : H → α → Int) (d V : Int) (n : Nat)
    (hd : 0 < d)
    (hv : ∀ h ∈ a :: c,
      riskEnergy s (riskCenter s (f h)) ≤ V) :
    riskMass (riskCube s (n+1)) (riskFailure s a c f d) ≤
    ((a :: c).length : Int)*riskBudget s.length V d n
```


## Exercise 15.4 · A binary generalization rate.

For positive integers A, B, d and M satisfying Bd = AmM with m = n+1, prove that m(2A)² times F is at most B² times K times M raised to m, for every catalogue of Boolean error tests with an initial entry.

Checked inline · 15. A guarantee for the trained predictor · PDF code p. 104 · EPUB c15.xhtml · [X13.riskBinaryRate](X13.lean#L1477)

```lean
theorem riskBinaryRate (s : List α) (a : H) (c : List H)
    (p : H → α → Bool) (A B d : Int) (n : Nat)
    (hs : 0 < s.length) (_ha : 0 < A) (_hb : 0 < B)
    (hd : 0 < d)
    (ratio : B*d = A*((n : Int)+1)*(s.length : Int)) :
    let f := fun h z => riskMark (p h z)
    let F := riskMass (riskCube s (n+1)) (riskFailure s a c f d)
    ((n : Int)+1)*(2*A)^2*F ≤
      B^2*((a :: c).length : Int)*(s.length : Int)^(n+1)
```

- Checked inside [X13.riskBinaryRate / hv](X13.lean#L1492) · `(h : H) (_ : h ∈ a :: c) : riskEnergy s (riskCenter s (f h)) ≤ V`
- Checked inside [X13.riskBinaryRate / hM](X13.lean#L1497) · `: 0 < M`
- Checked inside [X13.riskBinaryRate / hm](X13.lean#L1498) · `: 0 < m`
- Checked inside [X13.riskBinaryRate / hk](X13.lean#L1499) · `: 0 ≤ K`
- Checked inside [X13.riskBinaryRate / hsq](X13.lean#L1500) · `: 0 < d^2`
- Checked inside [X13.riskBinaryRate / l](X13.lean#L1503) · `: F ≤ K*((m*M^n*V)/d^2)`
- Checked inside [X13.riskBinaryRate / q](X13.lean#L1505) · `: F*d^2 ≤ K*(m*M^n*V)`
- Checked inside [X13.riskBinaryRate / u](X13.lean#L1511) · `: V*4 ≤ M^3`
- Checked inside [X13.riskBinaryRate / nn](X13.lean#L1512) · `: 0 ≤ K*(m*M^n)`
- Checked inside [X13.riskBinaryRate / t](X13.lean#L1515) · `: 4*(F*d^2) ≤ K*(m*M^n*M^3)`
- Checked inside [X13.riskBinaryRate / e](X13.lean#L1516) · `:= Int.mul_le_mul_of_nonneg_left u nn`
- Checked inside [X13.riskBinaryRate / r](X13.lean#L1517) · `:= Int.mul_le_mul_of_nonneg_left q (by decide : (0 : Int) ≤ 4)`
- Checked inside [X13.riskBinaryRate / eq](X13.lean#L1521) · `: m*M^2*(m*(2*A)^2*F) = B^2*(4*(F*d^2))`
- Checked inside [X13.riskBinaryRate / pos](X13.lean#L1524) · `: 0 < m*M^2`

## Lemma 16.1 · Binary loss.

For every prediction and label the loss is zero exactly on agreement. It is one exactly on disagreement.

Checked inline · 16. A prediction before the label · PDF code p. 108 · EPUB c16.xhtml · [X13.olInvoice](X13.lean#L1566)

```lean
theorem olInvoice (b y : Bool) :
    (olBit b y = 0 ↔ b = y) ∧ (olBit b y = 1 ↔ b ≠ y)
```


## Proposition 16.2 · Join without restarting.

On the concatenation of two test blocks a and b, the loss from history h equals the loss on a from h plus the loss on b from the history obtained by appending a to h.

Checked inline · 16. A prediction before the label · PDF code p. 109 · EPUB c16.xhtml · [X13.olJoin](X13.lean#L1580)

```lean
theorem olJoin {X : Type} (p : OlRule X) (h a b : OlLog X) :
    olLoss p h (a ++ b) = olLoss p h a + olLoss p (h ++ a) b
```


## Exercise 16.3 · The largest possible count.

Prove that no rule incurs more losses than the length of the test block, for any initial history. The rule may change its prediction at every round.

Checked inline · 16. A prediction before the label · PDF code p. 110 · EPUB c16.xhtml · [X13.olLength](X13.lean#L1597)

```lean
theorem olLength {X : Type} (p : OlRule X) (h t : OlLog X) :
    olLoss p h t ≤ t.length
```

- Checked inside [X13.olLength / m](X13.lean#L1604) · `:= ih (h ++ [(x,y)])`

## Exercise 16.4 · Complementary continuations.

Given a rule p, a history h and a current observation x, evaluate the sum of the losses on the two one-round continuations with labels false and true.

Checked inline · 16. A prediction before the label · PDF code p. 111 · EPUB c16.xhtml · [X13.olAlternatives](X13.lean#L1618)

```lean
theorem olAlternatives {X : Type} (p : OlRule X)
    (h : OlLog X) (x : X) :
    olLoss p h [(x,false)] + olLoss p h [(x,true)] = 1
```


## Theorem 17.1 · Replay the opponent.

For every rule p, initial history h and schedule xs, projecting the generated log to its observations gives xs. Replaying the rule from h on that log incurs exactly the length of xs in mistakes.

Checked inline · 17. An opponent who sees the prediction · PDF code p. 114 · EPUB c17.xhtml · [X13.olForce](X13.lean#L1652)

```lean
theorem olForce {X : Type} (p : OlRule X) (h : OlLog X)
    (xs : List X) :
    (olAgainst p h xs).map Prod.fst = xs ∧
    olLoss p h (olAgainst p h xs) = xs.length
```

- Checked inside [X13.olForce / e](X13.lean#L1659) · `:= ih (h ++ [(x,!(p h x))])`
- Checked inside [X13.olForce / g](X13.lean#L1660) · `: olBit (p h x) (!(p h x)) = 1`

## Lemma 17.2 · The two constant accounts.

On any log from any initial history the two constant losses sum to the length of the log.

Checked inline · 17. An opponent who sees the prediction · PDF code p. 115 · EPUB c17.xhtml · [X13.olConstants](X13.lean#L1676)

```lean
theorem olConstants {X : Type} (h t : OlLog X) :
    olLoss (olConst false) h t +
    olLoss (olConst true) h t = t.length
```

- Checked inside [X13.olConstants / e](X13.lean#L1683) · `:= ih (h ++ [(x,y)])`
- Checked inside [X13.olConstants / b](X13.lean#L1685) · `: olBit (olConst false h x) y + olBit (olConst true h x) y = 1`

## Exercise 17.3 · A regret lower bound.

On the generated log write M for the rule's loss and B for the smaller constant loss. Show that M is at least B plus half the schedule length, in the precise sense that twice M is at least twice B plus the length.

Checked inline · 17. An opponent who sees the prediction · PDF code p. 116 · EPUB c17.xhtml · [X13.olRegretFloor](X13.lean#L1697)

```lean
theorem olRegretFloor {X : Type} (p : OlRule X) (h : OlLog X)
    (xs : List X) :
    let t := olAgainst p h xs
    let b := min (olLoss (olConst false) h t)
                 (olLoss (olConst true) h t)
    2*b+xs.length ≤ 2*olLoss p h t
```

- Checked inside [X13.olRegretFloor / l](X13.lean#L1704) · `:= congrArg List.length a`
- Checked inside [X13.olRegretFloor / s](X13.lean#L1706) · `:= olConstants h (olAgainst p h xs)`

## Exercise 17.4 · Simultaneous errors by both constants.

Characterize logs on which both constant rules make a mistake at every round. Include the case with no observations.

Checked inline · 17. An opponent who sees the prediction · PDF code p. 117 · EPUB c17.xhtml · [X13.olBothMiss](X13.lean#L1720)

```lean
theorem olBothMiss {X : Type} (h t : OlLog X) :
    (olLoss (olConst false) h t = t.length ∧
      olLoss (olConst true) h t = t.length) ↔ t = []
```

- Checked inside [X13.olBothMiss / a](X13.lean#L1725) · `:= olConstants h t`

## Proposition 18.1 · The exact membership test.

An expert e survives a log from V exactly when e belongs to V and predicts the correct label on every pair occurring in that log.

Checked inline · 18. A list of surviving explanations · PDF code p. 120 · EPUB c18.xhtml · [X13.olMembership](X13.lean#L1760)

```lean
theorem olMembership {E X : Type} (f : OlPanel E X)
    (V : List E) (t : OlLog X) (e : E) :
    e ∈ olLive f V t ↔
      e ∈ V ∧ ∀ z ∈ t, f e z.1 = z.2
```


## Lemma 18.2 · Restart from the survivors.

Filtering a concatenated log equals filtering the second block from the ordered list obtained on the first. The equality holds for every panel and initial list.

Checked inline · 18. A list of surviving explanations · PDF code p. 121 · EPUB c18.xhtml · [X13.olLiveJoin](X13.lean#L1780)

```lean
theorem olLiveJoin {E X : Type} (f : OlPanel E X)
    (V : List E) (a b : OlLog X) :
    olLive f V (a ++ b) = olLive f (olLive f V a) b
```


## Exercise 18.3 · Contradictory evidence.

If a log contains both (x,false) and (x,true) for some common observation x, prove that the final list is empty. The conflicting records can occur anywhere in the log.

Checked inline · 18. A list of surviving explanations · PDF code p. 122 · EPUB c18.xhtml · [X13.olConflict](X13.lean#L1797)

```lean
theorem olConflict {E X : Type} (f : OlPanel E X)
    (V : List E) (t : OlLog X) (x : X)
    (p : (x,false) ∈ t) (q : (x,true) ∈ t) :
    olLive f V t = []
```

- Checked inside [X13.olConflict / m](X13.lean#L1804) · `: e ∈ olLive f V t`
- Checked inside [X13.olConflict / k](X13.lean#L1805) · `:= ((olMembership f V t e).mp m).2`
- Checked inside [X13.olConflict / b](X13.lean#L1806) · `: f e x = false`
- Checked inside [X13.olConflict / c](X13.lean#L1807) · `: f e x = true`

## Exercise 18.4 · A repeated test.

Use Boolean names, one possible observation and experts returning their own names. Begin with the list true, false, true. Run the positive observation twice and then, in a separate run, append a negative observation. Compute the two resulting ordered lists.

Checked inline · 18. A list of surviving explanations · PDF code p. 123 · EPUB c18.xhtml · [X13.olRepeat](X13.lean#L1821)

```lean
theorem olRepeat :
    let f : OlPanel Bool Unit := fun e _ => e
    let V := [true,false,true]
    let t := [((),true),((),true)]
    olLive f V t = [true,true] ∧
    olLive f V (t ++ [((),false)]) = []
```


## Lemma 19.1 · Conservation of votes.

The sum of the false and true counts at x equals the length of V.

Checked inline · 19. Which branch can an error enter? · PDF code p. 125 · EPUB c19.xhtml · [X13.olPartition](X13.lean#L1854)

```lean
theorem olPartition {E X : Type} (f : OlPanel E X)
    (V : List E) (x : X) :
    olVotes f V x false + olVotes f V x true = V.length
```


## Proposition 19.2 · A charged survivor count.

At any observation x and revealed label y, twice the number of survivors on a mistake is bounded by the old length. The same bound holds with factor one on agreement. Equivalently, the survivor count times two raised to the binary loss is at most the old count.

Checked inline · 19. Which branch can an error enter? · PDF code p. 127 · EPUB c19.xhtml · [X13.olPaid](X13.lean#L1874)

```lean
theorem olPaid {E X : Type} (f : OlPanel E X)
    (V : List E) (x : X) (y : Bool) :
    2^olBit (olMajor f V x) y * olVotes f V x y ≤ V.length
```

- Checked inside [X13.olPaid / s](X13.lean#L1877) · `:= olPartition f V x`
- Checked inside [X13.olPaid / a](X13.lean#L1879) · `: olMajor f V x = true`
- Checked inside [X13.olPaid / a](X13.lean#L1881) · `: olMajor f V x = false`

## Exercise 19.3 · An equality case.

Suppose the two vote counts agree. Show that the prediction is false and that a true label then realizes equality in the doubled survivor bound. Do not assume a positive count.

Checked inline · 19. Which branch can an error enter? · PDF code p. 128 · EPUB c19.xhtml · [X13.olTie](X13.lean#L1891)

```lean
theorem olTie {E X : Type} (f : OlPanel E X)
    (V : List E) (x : X)
    (h : olVotes f V x false = olVotes f V x true) :
    olMajor f V x = false ∧ 2*olVotes f V x true = V.length
```

- Checked inside [X13.olTie / s](X13.lean#L1895) · `:= olPartition f V x`

## Exercise 19.4 · The smaller wrong branch.

For any alternative deterministic bit b, compare the count surviving an error by the majority rule with the count surviving an error by b. Prove that the former is at most the latter at the same observation and on the same starting list.

Checked inline · 19. Which branch can an error enter? · PDF code p. 129 · EPUB c19.xhtml · [X13.olMinWrong](X13.lean#L1910)

```lean
theorem olMinWrong {E X : Type} (f : OlPanel E X)
    (V : List E) (x : X) (b : Bool) :
    olVotes f V x (!(olMajor f V x)) ≤ olVotes f V x (!b)
```

- Checked inside [X13.olMinWrong / a](X13.lean#L1914) · `: olMajor f V x = true`
- Checked inside [X13.olMinWrong / a](X13.lean#L1916) · `: olMajor f V x = false`

## Theorem 20.1 · Pay all the mistakes.

On any test log t from history h, let M denote the loss of the reconstructed majority rule. Then two raised to M times the number of survivors after h followed by t is at most the number of survivors after h.

Checked inline · 20. A bound for the entire life of a panel · PDF code p. 132 · EPUB c20.xhtml · [X13.olLife](X13.lean#L1944)

```lean
theorem olLife {E X : Type} (f : OlPanel E X)
    (V : List E) (h t : OlLog X) :
    2^olLoss (olHalve f V) h t * (olLive f V (h++t)).length ≤
      (olLive f V h).length
```

- Checked inside [X13.olLife / a](X13.lean#L1952) · `:= ih (h ++ [(x,y)])`
- Checked inside [X13.olLife / e](X13.lean#L1953) · `:= olPaid f (olLive f V h) x y`

## Corollary 20.2 · A power bound under realizability.

If a specified expert e belongs to the initial panel and is correct on every pair of t, then from empty history the power of two at the total mistake count is at most the initial list length.

Checked inline · 20. A bound for the entire life of a panel · PDF code p. 133 · EPUB c20.xhtml · [X13.olReal](X13.lean#L1969)

```lean
theorem olReal {E X : Type} (f : OlPanel E X)
    (V : List E) (t : OlLog X) (e : E) (a : e ∈ V)
    (c : ∀ z ∈ t, f e z.1 = z.2) :
    2^olLoss (olHalve f V) [] t ≤ V.length
```

- Checked inside [X13.olReal / m](X13.lean#L1973) · `:= (olMembership f V t e).mpr ⟨a,c⟩`
- Checked inside [X13.olReal / k](X13.lean#L1974) · `: 1 ≤ (olLive f V t).length`
- Checked inside [X13.olReal / b](X13.lean#L1978) · `:= olLife f V [] t`

## Exercise 20.3 · Read a logarithmic threshold.

Suppose a log is realized by an expert in V and the length of V is strictly below two raised to k+1. Prove that the number of mistakes is at most k, using no real logarithms.

Checked inline · 20. A bound for the entire life of a panel · PDF code p. 134 · EPUB c20.xhtml · [X13.olBits](X13.lean#L1989)

```lean
theorem olBits {E X : Type} (f : OlPanel E X)
    (V : List E) (t : OlLog X) (e : E) (a : e ∈ V)
    (c : ∀ z ∈ t, f e z.1 = z.2) (k : Nat)
    (u : V.length < 2^(k+1)) :
    olLoss (olHalve f V) [] t ≤ k
```

- Checked inside [X13.olBits / r](X13.lean#L1996) · `:= olReal f V t e a c`
- Checked inside [X13.olBits / l](X13.lean#L1997) · `: 2^(k+1) ≤ 2^olLoss (olHalve f V) [] t`

## Exercise 20.4 · Prediction after the last expert leaves.

Start with one expert always predicting false. Give the rule three copies of the same observation with true labels. Compute the loss, the final list and the left side of the charged inequality.

Checked inline · 20. A bound for the entire life of a panel · PDF code p. 135 · EPUB c20.xhtml · [X13.olNoSurvivor](X13.lean#L2011)

```lean
theorem olNoSurvivor :
    let f : OlPanel Bool Unit := fun e _ => e
    let V := [false]
    let t := [((),true),((),true),((),true)]
    olLoss (olHalve f V) [] t = 3 ∧ olLive f V t = [] ∧
      2^3*(olLive f V t).length = 0
```


## Proposition 21.1 · A tree needs names.

A list realizing depth n has at least two raised to n entries.

Checked inline · 21. Mistake trees that preserve an explanation · PDF code p. 138 · EPUB c21.xhtml · [X13.olTreeMass](X13.lean#L2047)

```lean
theorem olTreeMass {E X : Type} (f : OlPanel E X)
    (n : Nat) (V : List E) (h : olTree f n V) :
    2^n ≤ V.length
```

- Checked inside [X13.olTreeMass / l](X13.lean#L2059) · `: 2^n ≤ olVotes f V x false`
- Checked inside [X13.olTreeMass / u](X13.lean#L2060) · `: 2^n ≤ olVotes f V x true`
- Checked inside [X13.olTreeMass / s](X13.lean#L2061) · `:= olPartition f V x`

## Theorem 21.2 · A realizable attack.

For every deterministic rule p and initial history h, if V realizes depth n, there exists a log of length n on which p incurs n mistakes from h and a nonempty list survives from V.

Checked inline · 21. Mistake trees that preserve an explanation · PDF code p. 140 · EPUB c21.xhtml · [X13.olAttack](X13.lean#L2075)

```lean
theorem olAttack {E X : Type} (f : OlPanel E X) (p : OlRule X)
    (n : Nat) (V : List E) (h : OlLog X) (t : olTree f n V) :
    ∃ a : OlLog X, a.length = n ∧ olLoss p h a = n ∧
      olLive f V a ≠ []
```

- Checked inside [X13.olAttack / k](X13.lean#L2087) · `: olTree f n (olKeep f V x y)`
- Checked inside [X13.olAttack / b](X13.lean#L2091) · `: olBit (p h x) y = 1`

## Exercise 21.3 · Four possible tables.

Use observations false and true. An expert is a pair of bits giving the two predictions in order. List the four different tables once each. Show that this list realizes depth two.

Checked inline · 21. Mistake trees that preserve an explanation · PDF code p. 142 · EPUB c21.xhtml · [X13.olFourTree](X13.lean#L2119)

```lean
theorem olFourTree : olTree olLookup 2 olFour
```


## Exercise 21.4 · Stop at depth two.

Prove that the four-table list cannot realize depth three, even when different second observations may be selected in the two root branches.

Checked inline · 21. Mistake trees that preserve an explanation · PDF code p. 142 · EPUB c21.xhtml · [X13.olFourStops](X13.lean#L2134)

```lean
theorem olFourStops : ¬ olTree olLookup 3 olFour
```

- Checked inside [X13.olFourStops / e](X13.lean#L2136) · `:= olTreeMass _ _ _ h`

## Lemma 22.1 · Grow a tree into a larger class.

If V is included in W and V realizes depth n, then W realizes depth n.

Checked inline · 22. A strategy with a remaining mistake budget · PDF code p. 144 · EPUB c22.xhtml · [X13.olInherit](X13.lean#L2154)

```lean
theorem olInherit {E X : Type} (f : OlPanel E X)
    (n : Nat) (V W : List E) (h : ∀ e ∈ V, e ∈ W)
    (t : olTree f n V) : olTree f n W
```

- Checked inside [X13.olInherit / q](X13.lean#L2164) · `:= h e (by simp)`
- Checked inside [X13.olInherit / sub](X13.lean#L2170) · `(y : Bool) : ∀ e ∈ olKeep f V x y, e ∈ olKeep f W x y`

## Proposition 22.2 · A mistaken branch loses a level.

Suppose V cannot realize depth k+1. If the revealed bit differs from the rule with allowance k, then the retained list cannot realize depth k.

Checked inline · 22. A strategy with a remaining mistake budget · PDF code p. 146 · EPUB c22.xhtml · [X13.olDrop](X13.lean#L2195)

```lean
theorem olDrop {E X : Type} (f : OlPanel E X)
    (k : Nat) (V : List E) (x : X) (y : Bool)
    (h : ¬ olTree f (k+1) V) (e : olChoose f k V x ≠ y) :
    ¬ olTree f k (olKeep f V x y)
```

- Checked inside [X13.olDrop / b](X13.lean#L2201) · `: olChoose f k V x = true`
- Checked inside [X13.olDrop / b](X13.lean#L2210) · `: olChoose f k V x = false`

## Exercise 22.3 · Correct predictions also preserve safety.

If V has no tree of depth n, show that filtering it on any observed bit leaves no tree of depth n. No assumption about the learner's chosen bit is needed.

Checked inline · 22. A strategy with a remaining mistake budget · PDF code p. 147 · EPUB c22.xhtml · [X13.olPreserve](X13.lean#L2223)

```lean
theorem olPreserve {E X : Type} (f : OlPanel E X)
    (n : Nat) (V : List E) (x : X) (y : Bool)
    (h : ¬ olTree f n V) : ¬ olTree f n (olKeep f V x y)
```


## Exercise 22.4 · The complete budget argument.

Given no tree of depth k+1 on the initial list and a named expert surviving the entire log, prove that the strategy makes at most k mistakes on that log.

Checked inline · 22. A strategy with a remaining mistake budget · PDF code p. 149 · EPUB c22.xhtml · [X13.olBudget](X13.lean#L2250)

```lean
theorem olBudget {E X : Type} (f : OlPanel E X)
    (k : Nat) (V : List E) (t : OlLog X) (e : E)
    (h : ¬ olTree f (k+1) V) (m : e ∈ olLive f V t) :
    olSpend f k V t ≤ k
```

- Checked inside [X13.olBudget / r](X13.lean#L2261) · `:= ih k _ (olPreserve f _ V x y h) m`
- Checked inside [X13.olBudget / a](X13.lean#L2264) · `:= olDrop f k V x y h b`
- Checked inside [X13.olBudget / q](X13.lean#L2267) · `:= ((olMembership f _ t e).mp m).1`
- Checked inside [X13.olBudget / u](X13.lean#L2274) · `:= ih k _ a m`

## Lemma 23.1 · Partition of the weight.

For every list, weight function and observation the false and true totals add to the entire weight of the list.

Checked inline · 23. Rewarding correct advice · PDF code p. 152 · EPUB c23.xhtml · [X13.olWeigh](X13.lean#L2315)

```lean
theorem olWeigh {E X : Type} (f : OlPanel E X)
    (V : List E) (w : E → Nat) (x : X) :
    olSide f V w x false + olSide f V w x true =
      olMass w V
```


## Proposition 23.2 · Accounting after feedback.

The new total equals the old total plus the old weight of the camp reporting the realized label.

Checked inline · 23. Rewarding correct advice · PDF code p. 154 · EPUB c23.xhtml · [X13.olReward](X13.lean#L2336)

```lean
theorem olReward {E X : Type} (f : OlPanel E X)
    (V : List E) (w : E → Nat) (x : X) (y : Bool) :
    olMass (olBump f w x y) V =
      olMass w V + olSide f V w x y
```


## Exercise 23.3 · Price an error.

Prove 4ᵃ W′ ≤ 2 · 3ᵃ W for the weighted prediction rule, including the case of a tie.

Checked inline · 23. Rewarding correct advice · PDF code p. 155 · EPUB c23.xhtml · [X13.olPrice](X13.lean#L2358)

```lean
theorem olPrice {E X : Type} (f : OlPanel E X)
    (V : List E) (w : E → Nat) (x : X) (y : Bool) :
    4 ^ olBit (olPick f V w x) y *
        olMass (olBump f w x y) V ≤
      2 * 3 ^ olBit (olPick f V w x) y * olMass w V
```

- Checked inside [X13.olPrice / h](X13.lean#L2364) · `:= olWeigh f V w x`

## Exercise 23.4 · Extract an entry.

If e occurs in V, prove w e ≤ W for any weight function.

Checked inline · 23. Rewarding correct advice · PDF code p. 156 · EPUB c23.xhtml · [X13.olEntry](X13.lean#L2379)

```lean
theorem olEntry {E : Type} (w : E → Nat) (V : List E)
    (e : E) (h : e ∈ V) : w e ≤ olMass w V
```

- Checked inside [X13.olEntry / r](X13.lean#L2388) · `:= ih b`

## Theorem 24.1 · Aggregate account.

For initial total W and final total Z one has 4ᴹ Z ≤ 2ⁿ 3ᴹ W.

Checked inline · 24. How much can a fallible expert cost? · PDF code p. 158 · EPUB c24.xhtml · [X13.olAccount](X13.lean#L2423)

```lean
theorem olAccount {E X : Type} (f : OlPanel E X)
    (V : List E) (w : E → Nat) (t : OlLog X) :
    4 ^ olCost f V w t * olMass (olFinal f w t) V ≤
      2 ^ t.length * 3 ^ olCost f V w t * olMass w V
```


## Lemma 24.2 · Individual account.

For every expert, multiplying its final weight by 2ᵐ gives precisely 2ⁿ times its initial weight, even if that expert is absent from the voting list.

Checked inline · 24. How much can a fallible expert cost? · PDF code p. 159 · EPUB c24.xhtml · [X13.olOwn](X13.lean#L2451)

```lean
theorem olOwn {E X : Type} (f : OlPanel E X)
    (e : E) (w : E → Nat) (t : OlLog X) :
    2 ^ olMiss f e t * olFinal f w t e =
      2 ^ t.length * w e
```


## Exercise 24.3 · Compare with a named expert.

If e belongs to the list and its initial weight is u, show 4ᴹ u ≤ 2ᵐ 3ᴹ W.

Checked inline · 24. How much can a fallible expert cost? · PDF code p. 160 · EPUB c24.xhtml · [X13.olNoisy](X13.lean#L2474)

```lean
theorem olNoisy {E X : Type} (f : OlPanel E X)
    (V : List E) (w : E → Nat) (t : OlLog X)
    (e : E) (h : e ∈ V) :
    4 ^ olCost f V w t * w e ≤
      2 ^ olMiss f e t * 3 ^ olCost f V w t * olMass w V
```


## Exercise 24.4 · Three times a joint allowance.

Suppose e occurs in the list, has initial weight one and the entire initial total is at most 2ᵇ. Prove M ≤ 3(m + b).

Checked inline · 24. How much can a fallible expert cost? · PDF code p. 162 · EPUB c24.xhtml · [X13.olAllowance](X13.lean#L2505)

```lean
theorem olAllowance {E X : Type} (f : OlPanel E X)
    (V : List E) (w : E → Nat) (t : OlLog X)
    (e : E) (h : e ∈ V) (u : w e = 1)
    (b : Nat) (p : olMass w V ≤ 2 ^ b) :
    olCost f V w t ≤ 3 * (olMiss f e t + b)
```

- Checked inside [X13.olAllowance / a](X13.lean#L2512) · `: 4^M ≤ 2^k * 3^M`
- Checked inside [X13.olAllowance / s](X13.lean#L2513) · `:= olNoisy f V w t e h`
- Checked inside [X13.olAllowance / d](X13.lean#L2519) · `: 2^k * 3^(3*k) ≤ 4^(3*k)`
- Checked inside [X13.olAllowance / hr](X13.lean#L2526) · `: 0 < r`
- Checked inside [X13.olAllowance / j](X13.lean#L2527) · `: 3^r < 4^r`
- Checked inside [X13.olAllowance / l](X13.lean#L2530) · `:= Nat.le_trans a (Nat.mul_le_mul_right (3^r) d)`

## Proposition 25.1 · Feasibility and fixed positions.

For nonnegative R every clipped proposal lies between −R and R inclusive. Clipping leaves the proposal unchanged exactly when the proposal itself lies in that interval.

Checked inline · 25. Choosing a signed position before a price arrives · PDF code p. 165 · EPUB c25.xhtml · [X13.olInside](X13.lean#L2564)

```lean
theorem olInside (R a : Int) (h : 0 ≤ R) :
    (-R ≤ olClip R a ∧ olClip R a ≤ R) ∧
    (olClip R a = a ↔ -R ≤ a ∧ a ≤ R)
```


## Lemma 25.2 · Projected distance.

Let z lie in the interval and put c equal to the clipped value of a. Then D(c,z) + D(a,c) ≤ D(a,z).

Checked inline · 25. Choosing a signed position before a price arrives · PDF code p. 167 · EPUB c25.xhtml · [X13.olProjection](X13.lean#L2582)

```lean
theorem olProjection (R a z : Int) (l : -R ≤ z) (r : z ≤ R) :
    olSq (olClip R a) z + olSq a (olClip R a) ≤
      olSq a z
```

- Checked inside [X13.olProjection / p](X13.lean#L2586) · `: 0 ≤ (a - c) * (c - z)`
- Checked inside [X13.olProjection / e](X13.lean#L2594) · `: olSq a z = olSq c z + olSq a c + 2 * ((a-c)*(c-z))`

## Exercise 25.3 · Price of a raw step.

For arbitrary integer inputs prove D(x − tg,z) + 2t g(x − z) = D(x,z) + t² g².

Checked inline · 25. Choosing a signed position before a price arrives · PDF code p. 168 · EPUB c25.xhtml · [X13.olRaw](X13.lean#L2611)

```lean
theorem olRaw (x z t g : Int) :
    olSq (x - t*g) z + 2*t*(g*(x-z)) =
      olSq x z + t*t*(g*g)
```


## Exercise 25.4 · A one-round certificate.

For a feasible comparator z, write a = x − tg and c for the next action. Bound D(c,z) + 2t g(x − z) + D(a,c) by D(x,z) + t² g².

Checked inline · 25. Choosing a signed position before a price arrives · PDF code p. 168 · EPUB c25.xhtml · [X13.olRound](X13.lean#L2624)

```lean
theorem olRound (R t x g z : Int) (l : -R ≤ z) (r : z ≤ R) :
    olSq (olStep R t x g) z + 2*t*(g*(x-z)) +
      olSq (x - t*g) (olStep R t x g) ≤
        olSq x z + t*t*(g*g)
```

- Checked inside [X13.olRound / p](X13.lean#L2629) · `:= olProjection R (x - t*g) z l r`
- Checked inside [X13.olRound / e](X13.lean#L2630) · `:= olRaw x z t g`

## Theorem 26.1 · Replay bound.

For every rate list, starting position x and feasible z, the remainder is nonnegative. Adding it to 2t times regret gives at most D(x,z) plus t² times the energy.

Checked inline · 26. A cumulative guarantee for online linear losses · PDF code p. 171 · EPUB c26.xhtml · [X13.olReplay](X13.lean#L2665)

```lean
theorem olReplay (R t z x : Int) (s : List Int)
    (l : -R ≤ z) (r : z ≤ R) :
    0 ≤ olRem R t z x s ∧
    olRem R t z x s + 2*t*olReg R t z x s ≤
      olSq x z + t*t*olEnergy s
```

- Checked inside [X13.olReplay / nn](X13.lean#L2670) · `(a b : Int) : 0 ≤ olSq a b`
- Checked inside [X13.olReplay / u](X13.lean#L2680) · `:= olRound R t x g z l r`
- Checked inside [X13.olReplay / v](X13.lean#L2681) · `:= nn (x - t*g) (olStep R t x g)`

## Lemma 26.2 · A coarse energy budget.

If all entries of a list s lie in the integer interval from −1 to 1, then its energy is at most its length.

Checked inline · 26. A cumulative guarantee for online linear losses · PDF code p. 172 · EPUB c26.xhtml · [X13.olUnit](X13.lean#L2695)

```lean
theorem olUnit (s : List Int)
    (p : ∀ g ∈ s, -1 ≤ g ∧ g ≤ 1) :
    olEnergy s ≤ (s.length : Int)
```

- Checked inside [X13.olUnit / a](X13.lean#L2701) · `:= p g (by simp)`
- Checked inside [X13.olUnit / b](X13.lean#L2702) · `:= ih (fun y m => p y (List.mem_cons_of_mem _ m))`
- Checked inside [X13.olUnit / c](X13.lean#L2703) · `: g = -1 ∨ g = 0 ∨ g = 1`

## Exercise 26.3 · Square horizon.

For positive t, nonnegative q, limit tq, any feasible z and a unit rate list of length at most q², prove that regret from the origin is at most t q².

Checked inline · 26. A cumulative guarantee for online linear losses · PDF code p. 173 · EPUB c26.xhtml · [X13.olSquareBudget](X13.lean#L2717)

```lean
theorem olSquareBudget (t q z : Int) (s : List Int)
    (a : 0 < t) (b : 0 ≤ q) (l : -(t*q) ≤ z) (r : z ≤ t*q)
    (p : ∀ g ∈ s, -1 ≤ g ∧ g ≤ 1)
    (n : (s.length : Int) ≤ q*q) :
    olReg (t*q) t z 0 s ≤ t*(q*q)
```

- Checked inside [X13.olSquareBudget / j](X13.lean#L2722) · `: 0 ≤ t*q`
- Checked inside [X13.olSquareBudget / u](X13.lean#L2723) · `: 0 ≤ (t*q-z)*(t*q+z)`
- Checked inside [X13.olSquareBudget / d](X13.lean#L2725) · `: olSq 0 z + (t*q-z)*(t*q+z) = t*t*(q*q)`
- Checked inside [X13.olSquareBudget / e](X13.lean#L2728) · `:= Int.mul_le_mul_of_nonneg_left (Int.le_trans (olUnit s p) n) (Int.mul_nonneg (show 0 ≤ t by omega) (show 0 ≤ t by omega))`

## Exercise 26.4 · An advantageous move.

Start from zero with limit and step both one. Against the comparator zero, compute regret and remainder on two consecutive rates of one. Show that the regret is −1 and the remainder is 2.

Checked inline · 26. A cumulative guarantee for online linear losses · PDF code p. 174 · EPUB c26.xhtml · [X13.olCredit](X13.lean#L2744)

```lean
theorem olCredit :
    olReg 1 1 0 0 [1,1] = -1 ∧
    olRem 1 1 0 0 [1,1] = 2
```


## Lemma 27.1 · Exchange of arguments.

For every coordinate list and pair of integer vectors, ⟨u,v⟩ = ⟨v,u⟩.

Checked inline · 27. Geometry for an integer scoring rule · PDF code p. 177 · EPUB c27.xhtml · [X13.olExchange](X13.lean#L2782)

```lean
theorem olExchange {I : Type} (J : List I) (u v : OlVec I) :
    olDot J u v = olDot J v u
```


## Proposition 27.2 · Addition in the measured argument.

For every coordinate list and vectors u, w and v one has ⟨u,w + v⟩ = ⟨u,w⟩ + ⟨u,v⟩, where addition is pointwise.

Checked inline · 27. Geometry for an integer scoring rule · PDF code p. 178 · EPUB c27.xhtml · [X13.olDotAdd](X13.lean#L2799)

```lean
theorem olDotAdd {I : Type} (J : List I) (u w v : OlVec I) :
    olDot J u (olAdd w v) = olDot J u w + olDot J u v
```


## Exercise 27.3 · Every examined field.

Show that Q(u) is nonnegative. If Q(u) is zero, prove uᵢ = 0 for every i occurring in J.

Checked inline · 27. Geometry for an integer scoring rule · PDF code p. 179 · EPUB c27.xhtml · [X13.olFields](X13.lean#L2817)

```lean
theorem olFields {I : Type} (J : List I) (u : OlVec I) :
    0 ≤ olNorm J u ∧
    (olNorm J u = 0 → ∀ i ∈ J, u i = 0)
```

- Checked inside [X13.olFields / a](X13.lean#L2825) · `: 0 ≤ u i * u i`
- Checked inside [X13.olFields / d](X13.lean#L2835) · `: u i * u i = 0`

## Exercise 27.4 · Full cost of an update.

Establish Q(w + x) = Q(w) + 2⟨w,x⟩ + Q(x) on every list.

Checked inline · 27. Geometry for an integer scoring rule · PDF code p. 180 · EPUB c27.xhtml · [X13.olUpdateCost](X13.lean#L2847)

```lean
theorem olUpdateCost {I : Type} (J : List I) (w x : OlVec I) :
    olNorm J (olAdd w x) =
      olNorm J w + 2 * olDot J w x + olNorm J x
```


## Lemma 28.1 · Pulling out a coefficient.

For every list J, integer a and vectors u and v, ⟨u,av⟩ = a⟨u,v⟩.

Checked inline · 28. An integer proof of the score bound · PDF code p. 182 · EPUB c28.xhtml · [X13.olPull](X13.lean#L2878)

```lean
theorem olPull {I : Type} (J : List I) (a : Int)
    (u v : OlVec I) :
    olDot J u (olScale a v) = a * olDot J u v
```


## Proposition 28.2 · A binary quadratic form.

For arbitrary integer coefficients a and b, Q(au + bv) = a²Q(u) + 2ab⟨u,v⟩ + b²Q(v).

Checked inline · 28. An integer proof of the score bound · PDF code p. 183 · EPUB c28.xhtml · [X13.olMix](X13.lean#L2895)

```lean
theorem olMix {I : Type} (J : List I) (u v : OlVec I)
    (a b : Int) :
    olNorm J (olAdd (olScale a u) (olScale b v)) =
      a*a*olNorm J u + 2*a*b*olDot J u v + b*b*olNorm J v
```

- Checked inside [X13.olMix / pair](X13.lean#L2899) · `(c d : Int) (x y : OlVec I) : olDot J (olScale c x) (olScale d y) = c*d*olDot J x y`

## Exercise 28.3 · Invisible directions.

If Q(u) = 0 then ⟨u,v⟩ = 0 for every v on the same list.

Checked inline · 28. An integer proof of the score bound · PDF code p. 184 · EPUB c28.xhtml · [X13.olInvisible](X13.lean#L2917)

```lean
theorem olInvisible {I : Type} (J : List I) (u v : OlVec I)
    (z : olNorm J u = 0) : olDot J u v = 0
```

- Checked inside [X13.olInvisible / p](X13.lean#L2919) · `:= (olFields J u).2 z`
- Checked inside [X13.olInvisible / r](X13.lean#L2924) · `:= ih (fun j h => p j (List.mem_cons_of_mem _ h))`

## Exercise 28.4 · Cauchy–Schwarz on a list of coordinates.

Show ⟨u,v⟩² ≤ Q(u)Q(v) for every list, including lists with repeated names and the empty list.

Checked inline · 28. An integer proof of the score bound · PDF code p. 185 · EPUB c28.xhtml · [X13.olCauchy](X13.lean#L2938)

```lean
theorem olCauchy {I : Type} (J : List I) (u v : OlVec I) :
    olDot J u v * olDot J u v ≤ olNorm J u * olNorm J v
```

- Checked inside [X13.olCauchy / p](X13.lean#L2945) · `: 0 < q`
- Checked inside [X13.olCauchy / h](X13.lean#L2946) · `:= (olFields J u).1`
- Checked inside [X13.olCauchy / r](X13.lean#L2949) · `:= (olFields J (olAdd (olScale (-c) u) (olScale q v))).1`
- Checked inside [X13.olCauchy / d](X13.lean#L2951) · `: olNorm J (olAdd (olScale (-c) u) (olScale q v)) = q*(q*olNorm J v) - q*(c*c)`

## Theorem 29.1 · Squared size after replay.

Suppose Q(x) ≤ B for every example in s. For any starting vector w, the count M is nonnegative and Q(w′) ≤ Q(w) + MB.

Checked inline · 29. The perceptron on signed examples · PDF code p. 189 · EPUB c29.xhtml · [X13.olGrowth](X13.lean#L2998)

```lean
theorem olGrowth {I : Type} (J : List I) (w : OlVec I)
    (s : List (OlVec I)) (B : Int)
    (h : ∀ x ∈ s, olNorm J x ≤ B) :
    0 ≤ olErrors J w s ∧
    olNorm J (olLearn J w s) ≤ olNorm J w + olErrors J w s * B
```

- Checked inside [X13.olGrowth / u](X13.lean#L3006) · `:= h x (by simp)`
- Checked inside [X13.olGrowth / r](X13.lean#L3007) · `:= fun a => ih a (fun y m => h y (List.mem_cons_of_mem _ m))`
- Checked inside [X13.olGrowth / p](X13.lean#L3011) · `:= r (olAdd w x)`

## Theorem 29.2 · Progress with shortfalls.

For any signed log, starting weight w, reference vector u and integer γ, the inequality ⟨u,w⟩ + Mγ ≤ ⟨u,w′⟩ + H holds.

Checked inline · 29. The perceptron on signed examples · PDF code p. 190 · EPUB c29.xhtml · [X13.olProgress](X13.lean#L3035)

```lean
theorem olProgress {I : Type} (J : List I) (u w : OlVec I)
    (s : List (OlVec I)) (g : Int) :
    olDot J u w + olErrors J w s * g ≤
      olDot J u (olLearn J w s) + olHinge J u g s
```

- Checked inside [X13.olProgress / p](X13.lean#L3044) · `:= ih (olAdd w x)`
- Checked inside [X13.olProgress / p](X13.lean#L3048) · `:= ih w`

## Exercise 29.3 · No shortfall.

Suppose every signed example x has reference score at least γ. Show H = 0 on the entire list.

Checked inline · 29. The perceptron on signed examples · PDF code p. 191 · EPUB c29.xhtml · [X13.olClean](X13.lean#L3061)

```lean
theorem olClean {I : Type} (J : List I) (u : OlVec I)
    (s : List (OlVec I)) (g : Int)
    (h : ∀ x ∈ s, g ≤ olDot J u x) :
    olHinge J u g s = 0
```

- Checked inside [X13.olClean / a](X13.lean#L3068) · `:= h x (by simp)`
- Checked inside [X13.olClean / b](X13.lean#L3069) · `:= ih (fun y m => h y (List.mem_cons_of_mem _ m))`

## Exercise 29.4 · Initializing at zero.

For any list and reference vector, prove that the reference score on the origin and the squared size of the origin are both zero.

Checked inline · 29. The perceptron on signed examples · PDF code p. 192 · EPUB c29.xhtml · [X13.olFresh](X13.lean#L3082)

```lean
theorem olFresh {I : Type} (J : List I) (u : OlVec I) :
    olDot J u (olOrigin I) = 0 ∧
    olNorm J (olOrigin I) = 0
```

- Checked inside [X13.olFresh / z](X13.lean#L3085) · `(v : OlVec I) : olDot J v (olOrigin I) = 0`

## Proposition 30.1 · The final score as intermediary.

Suppose every example has squared size at most B. For any integer margin one has M ≥ 0, Mγ ≤ C + H and C² ≤ U(MB).

Checked inline · 30. Margin guarantees with and without exceptions · PDF code p. 194 · EPUB c30.xhtml · [X13.olLedger](X13.lean#L3107)

```lean
theorem olLedger {I : Type} (J : List I) (u : OlVec I)
    (s : List (OlVec I)) (B g : Int)
    (h : ∀ x ∈ s, olNorm J x ≤ B) :
    let M := olErrors J (olOrigin I) s
    let C := olDot J u (olLearn J (olOrigin I) s)
    0 ≤ M ∧ M*g ≤ C + olHinge J u g s ∧
      C*C ≤ olNorm J u * (M*B)
```

- Checked inside [X13.olLedger / r](X13.lean#L3115) · `:= olProgress J u (olOrigin I) s g`

## Theorem 30.2 · A margin budget.

Assume B ≥ 0 and γ > 0. If every signed example has squared size at most B and reference score at least γ, then Mγ² ≤ UB.

Checked inline · 30. Margin guarantees with and without exceptions · PDF code p. 196 · EPUB c30.xhtml · [X13.olSeparable](X13.lean#L3132)

```lean
theorem olSeparable {I : Type} (J : List I) (u : OlVec I)
    (s : List (OlVec I)) (B g : Int) (b : 0 ≤ B) (a : 0 < g)
    (h : ∀ x ∈ s, olNorm J x ≤ B)
    (p : ∀ x ∈ s, g ≤ olDot J u x) :
    olErrors J (olOrigin I) s * (g*g) ≤ olNorm J u * B
```

- Checked inside [X13.olSeparable / z](X13.lean#L3143) · `: 0 ≤ M*g`
- Checked inside [X13.olSeparable / v](X13.lean#L3144) · `:= Int.mul_le_mul r r z (by omega)`

## Exercise 30.3 · A loss-sensitive alternative.

Assume B ≥ 0, γ > 0 and Q(x) ≤ B on every example. With no restriction on reference scores, show that Mγ ≤ 2H or Mγ² ≤ 4UB.

Checked inline · 30. Margin guarantees with and without exceptions · PDF code p. 197 · EPUB c30.xhtml · [X13.olExceptions](X13.lean#L3166)

```lean
theorem olExceptions {I : Type} (J : List I) (u : OlVec I)
    (s : List (OlVec I)) (B g : Int) (b : 0 ≤ B) (a : 0 < g)
    (h : ∀ x ∈ s, olNorm J x ≤ B) :
    let M := olErrors J (olOrigin I) s
    M*g ≤ 2*olHinge J u g s ∨
      M*(g*g) ≤ 4*olNorm J u * B
```

- Checked inside [X13.olExceptions / k](X13.lean#L3182) · `: M*g ≤ 2*C`
- Checked inside [X13.olExceptions / z](X13.lean#L3183) · `: 0 ≤ M*g`
- Checked inside [X13.olExceptions / v](X13.lean#L3184) · `:= Int.mul_le_mul k k z (by omega)`

## Exercise 30.4 · A sharp two-field run.

Verify that both examples have squared size two and reference score one, that U = 1 and that exactly two updates occur. Check equality in the margin budget with B = 2 and γ = 1.

Checked inline · 30. Margin guarantees with and without exceptions · PDF code p. 199 · EPUB c30.xhtml · [X13.olTouch](X13.lean#L3216)

```lean
theorem olTouch :
    let J := [false,true]
    let M := olErrors J (olOrigin Bool) olPair
    (∀ x ∈ olPair, olNorm J x = 2 ∧ olDot J olAxis x = 1) ∧
    olNorm J olAxis = 1 ∧ M = 2 ∧
    M*(1*1) = olNorm J olAxis * 2
```


## Lemma 31.1 · A nearest nonnegative output.

The rectified value is nonnegative. For every nonnegative integer z it is at least as close to x as z is. Equality of the two distances forces z to be the rectified value.

Checked inline · 31. A rectifier with an exact specification · PDF code p. 202 · EPUB c31.xhtml · [X13.netNearest](X13.lean#L3253)

```lean
theorem netNearest (x z : Int) (h : 0 ≤ z) :
    0 ≤ netRect x ∧ netDist x (netRect x) ≤ netDist x z ∧
    (netDist x (netRect x) = netDist x z → z = netRect x)
```


## Proposition 31.2 · A gate cannot enlarge a scalar discrepancy.

For any two integer inputs, their order is preserved weakly and the distance of the outputs is at most the distance of the inputs.

Checked inline · 31. A rectifier with an exact specification · PDF code p. 203 · EPUB c31.xhtml · [X13.netGateBound](X13.lean#L3266)

```lean
theorem netGateBound (x y : Int) :
    (x ≤ y → netRect x ≤ netRect y) ∧
    netDist (netRect x) (netRect y) ≤ netDist x y
```


## Exercise 31.3 · A signed pair of channels.

Construct readouts from R(x) and R(−x) that recover x and its distance to zero. Prove both identities for all signed counts including the boundary.

Checked inline · 31. A rectifier with an exact specification · PDF code p. 204 · EPUB c31.xhtml · [X13.netTwoChannels](X13.lean#L3282)

```lean
theorem netTwoChannels (x : Int) :
    netRect x - netRect (-x) = x ∧
    netRect x + netRect (-x) = (netDist x 0 : Int)
```


## Exercise 31.4 · Specify a cap.

Let c be a nonnegative integer. Use the difference R(x)−R(x−c) and prove it equals x clipped to the interval from zero to c. Include the case c zero.

Checked inline · 31. A rectifier with an exact specification · PDF code p. 205 · EPUB c31.xhtml · [X13.netCap](X13.lean#L3295)

```lean
theorem netCap (x c : Int) (h : 0 ≤ c) :
    netRect x - netRect (x-c) = min (max x 0) c
```


## Lemma 32.1 · Exact localization.

The tent has value one at its center and zero at every other integer.

Checked inline · 32. A tent at every observed count · PDF code p. 208 · EPUB c32.xhtml · [X13.netTentSpec](X13.lean#L3334)

```lean
theorem netTentSpec (c x : Int) :
    netTent c x = if x = c then 1 else 0
```


## Theorem 32.2 · Arbitrary calibration on a finite set.

For every duplicate-free list of integer centers and every integer-valued target f, the tent readout at x equals f(x) when x is listed and equals zero otherwise.

Checked inline · 32. A tent at every observed count · PDF code p. 209 · EPUB c32.xhtml · [X13.netCalibrate](X13.lean#L3346)

```lean
theorem netCalibrate (f : Int → Int) (cs : List Int)
    (h : cs.Nodup) (x : Int) :
    netTable f cs x = if x ∈ cs then f x else 0
```


## Exercise 32.3 · A reference that depends on the query.

For a duplicate-free list of centers and any integer functions f and b, add b(x) to the table readout with coefficients f(c)−b(c). Show that this agrees with f on the listed inputs and with b everywhere else.

Checked inline · 32. A tent at every observed count · PDF code p. 210 · EPUB c32.xhtml · [X13.netBaseline](X13.lean#L3369)

```lean
theorem netBaseline (f b : Int → Int) (cs : List Int)
    (h : cs.Nodup) (x : Int) :
    b x + netTable (fun c => f c-b c) cs x =
      if x ∈ cs then f x else b x
```


## Exercise 32.4 · Repeated measurements.

A preprocessing program appends a second copy of the first center. On the table consisting of just two copies of c, determine the response at every x and characterize when the center response still equals f(c).

Checked inline · 32. A tent at every observed count · PDF code p. 211 · EPUB c32.xhtml · [X13.netDuplicate](X13.lean#L3383)

```lean
theorem netDuplicate (f : Int → Int) (c x : Int) :
    netTable f [c,c] x = (if x = c then 2*f c else 0) ∧
    (netTable f [c,c] c = f c ↔ f c = 0)
```


## Theorem 33.1 · Four inequalities cannot hold together.

There are no integer u,v,b such that both scores on equal bits are nonpositive and both scores on unequal bits are positive.

Checked inline · 33. A binary pattern requiring a hidden response · PDF code p. 214 · EPUB c33.xhtml · [X13.netAffineXor](X13.lean#L3426)

```lean
theorem netAffineXor (u v b : Int) :
    ¬ (b ≤ 0 ∧ u+v+b ≤ 0 ∧ 0 < u+b ∧ 0 < v+b)
```


## Exercise 33.2 · A hidden realization.

Prove that the two-channel detector on encoding the bits a and b gives the encoded Boolean exclusive or. Use the convention that the Boolean expression a different from b evaluates to true exactly for disagreement.

Checked inline · 33. A binary pattern requiring a hidden response · PDF code p. 215 · EPUB c33.xhtml · [X13.netXorGate](X13.lean#L3437)

```lean
theorem netXorGate (a b : Bool) :
    netDisagree (netBit a) (netBit b) = netBit (a != b)
```


## Proposition 33.3 · A reusable parity circuit.

For every finite bit list the rectified fold returns the encoding of the test that the number of true bits has remainder one modulo two.

Checked inline · 33. A binary pattern requiring a hidden response · PDF code p. 216 · EPUB c33.xhtml · [X13.netFoldParity](X13.lean#L3460)

```lean
theorem netFoldParity (bs : List Bool) :
    netParity bs = netBit (decide (netOnes bs % 2 = 1))
```

- Checked inside [X13.netFoldParity / h](X13.lean#L3469) · `: netOnes bs % 2 = 0 ∨ netOnes bs % 2 = 1`
- Checked inside [X13.netFoldParity / e](X13.lean#L3472) · `: (1+netOnes bs)%2 = 1`
- Checked inside [X13.netFoldParity / e](X13.lean#L3474) · `: (1+netOnes bs)%2 = 0`

## Exercise 33.4 · The encoding matters.

If the two input levels are zero and a positive integer c, compute the response on both unequal pairs and on the pair of high levels. When will the unequal response have the desired numerical value one?

Checked inline · 33. A binary pattern requiring a hidden response · PDF code p. 217 · EPUB c33.xhtml · [X13.netEncoding](X13.lean#L3484)

```lean
theorem netEncoding (c : Int) (h : 0 < c) :
    netDisagree 0 c = c ∧ netDisagree c 0 = c ∧
    netDisagree c c = 0 ∧ (netDisagree 0 c = 1 ↔ c = 1)
```


## Exercise 34.1 · Implement a difference.

For every assignment x and every pair of expressions a,b, prove that evaluating the subtraction constructor gives the first value minus the second.

Checked inline · 34. A language for networks · PDF code p. 221 · EPUB c34.xhtml · [X13.netEvalSub](X13.lean#L3536)

```lean
theorem netEvalSub {I : Type} (x : I → Int) (a b : netExpr I) :
    netEval x (netSub a b) = netEval x a - netEval x b
```


## Theorem 34.2 · Substitution preserves evaluation.

Take any input x on J, a replacement p from I to expressions on J, and an expression a on I. Evaluating the replaced expression at x agrees with evaluating a on the assignment whose coordinate i is the value of p(i) at x.

Checked inline · 34. A language for networks · PDF code p. 222 · EPUB c34.xhtml · [X13.netCompose](X13.lean#L3547)

```lean
theorem netCompose {I J : Type} (x : J → Int)
    (p : I → netExpr J) (a : netExpr I) :
    netEval x (netReplace p a) =
      netEval (fun i => netEval x (p i)) a
```


## Lemma 34.3 · Correctness of the compiled list.

On every integer input and every list of centers, evaluating the expression produced by the compiler agrees exactly with the table function of Chapter 32.

Checked inline · 34. A language for networks · PDF code p. 223 · EPUB c34.xhtml · [X13.netCompiledTable](X13.lean#L3578)

```lean
theorem netCompiledTable (f : Int → Int) (cs : List Int) (x : Int) :
    netEval (fun _ => x) (netFit f cs) = netTable f cs x
```


## Exercise 34.4 · An existence theorem for expression trees.

Given a duplicate-free list of centers and any integer function f, prove that a single expression on one input realizes f at those centers and returns zero elsewhere. The choice of expression must precede the choice of the query.

Checked inline · 34. A language for networks · PDF code p. 224 · EPUB c34.xhtml · [X13.netRepresent](X13.lean#L3593)

```lean
theorem netRepresent (f : Int → Int) (cs : List Int)
    (h : cs.Nodup) :
    ∃ a : netExpr Unit, ∀ x : Int,
      netEval (fun _ => x) a = if x ∈ cs then f x else 0
```


## Lemma 35.1 · The price of a sum.

For old child values u,v and new child values s,t, the discrepancy of the two sums is at most the sum of their individual discrepancies.

Checked inline · 35. Propagating a perturbation through the tree · PDF code p. 227 · EPUB c35.xhtml · [X13.netSumDist](X13.lean#L3630)

```lean
theorem netSumDist (u v s t : Int) :
    netDist (u+v) (s+t) ≤ netDist u s + netDist v t
```


## Exercise 35.2 · Signed weights.

Prove an exact discrepancy formula for a single scale node with integer weight w. Does the formula require w to be positive?

Checked inline · 35. Propagating a perturbation through the tree · PDF code p. 227 · EPUB c35.xhtml · [X13.netScaleDist](X13.lean#L3643)

```lean
theorem netScaleDist (w u s : Int) :
    netDist (w*u) (w*s) = w.natAbs * netDist u s
```


## Theorem 35.3 · Whole-expression robustness.

For every expression a and every pair x,y satisfying the coordinate budgets r, the discrepancy of the two evaluated outputs is bounded by the propagated radius of a.

Checked inline · 35. Propagating a perturbation through the tree · PDF code p. 229 · EPUB c35.xhtml · [X13.netRobust](X13.lean#L3663)

```lean
theorem netRobust {I : Type} (r : I → Nat) (x y : I → Int)
    (h : netNear r x y) (a : netExpr I) :
    netDist (netEval x a) (netEval y a) ≤ netRadius r a
```


## Exercise 35.4 · A bound on a constant function.

On the one-coordinate tree that subtracts an input from itself, show that the value is identically zero while the radius computation returns twice the input radius, however large that radius is.

Checked inline · 35. Propagating a perturbation through the tree · PDF code p. 230 · EPUB c35.xhtml · [X13.netLostCorrelation](X13.lean#L3689)

```lean
theorem netLostCorrelation (u : Int) (r : Nat) :
    let a := netSub (.read ()) (.read ())
    netEval (fun _ => u) a = 0 ∧
    netRadius (fun _ => r) a = 2*r
```


## Lemma 36.1 · Join two stacks.

Running the concatenation of two lists of layers equals running the first and then running the second on its output. The same composition law holds for their propagated radii.

Checked inline · 36. A certificate through arbitrary depth · PDF code p. 233 · EPUB c36.xhtml · [X13.netStacks](X13.lean#L3731)

```lean
theorem netStacks {I : Type} (u v : List (netLayer I))
    (x : I → Int) (r : I → Nat) :
    netRun (u++v) x = netRun v (netRun u x) ∧
    netBound (u++v) r = netBound v (netBound u r)
```


## Theorem 36.2 · Depth does not change the specification.

For an arbitrary finite list of layers, starting assignments related by the input radii yield final assignments related by the propagated radii at every output coordinate.

Checked inline · 36. A certificate through arbitrary depth · PDF code p. 234 · EPUB c36.xhtml · [X13.netDeep](X13.lean#L3747)

```lean
theorem netDeep {I : Type} (layers : List (netLayer I))
    (r : I → Nat) (x y : I → Int) (h : netNear r x y) :
    netNear (netBound layers r) (netRun layers x)
      (netRun layers y)
```


## Exercise 36.3 · Exponential sensitivity can be attained.

For any number k of doubling layers show that the output at scalar u equals two raised to k times u, and that the corresponding output radius is two raised to k times the input radius r.

Checked inline · 36. A certificate through arbitrary depth · PDF code p. 235 · EPUB c36.xhtml · [X13.netAmplify](X13.lean#L3775)

```lean
theorem netAmplify (k : Nat) (u : Int) (r : Nat) :
    netRun (netAmp k) (fun _ => u) () = (2 : Int)^k*u ∧
    netBound (netAmp k) (fun _ => r) () = 2^k*r
```

- Checked inside [X13.netAmplify / g](X13.lean#L3783) · `:= ih (2*u) (2*r)`

## Exercise 36.4 · Test a full perturbation.

Take input zero and a nonnegative input encoded by a natural r. Show that the output discrepancy equals the computed radius for every depth k, including when r is zero.

Checked inline · 36. A certificate through arbitrary depth · PDF code p. 236 · EPUB c36.xhtml · [X13.netTight](X13.lean#L3794)

```lean
theorem netTight (k r : Nat) :
    netDist (netRun (netAmp k) (fun _ => 0) ())
      (netRun (netAmp k) (fun _ => (r : Int)) ()) =
      netBound (netAmp k) (fun _ => r) ()
```


## Lemma 37.1 · A sufficient score test.

Given scores s and t within radii b of each other, Margin(b,s,c) implies Wins(t,c).

Checked inline · 37. Which margins certify a decision? · PDF code p. 239 · EPUB c37.xhtml · [X13.netScoreTest](X13.lean#L3831)

```lean
theorem netScoreTest {C : Type} (b : C → Nat)
    (s t : C → Int) (c : C) (h : netNear b s t)
    (m : netMargin b s c) : netWins t c
```

- Checked inside [X13.netScoreTest / u](X13.lean#L3835) · `:= h j`
- Checked inside [X13.netScoreTest / v](X13.lean#L3836) · `:= h c`
- Checked inside [X13.netScoreTest / w](X13.lean#L3837) · `:= m j hj`

## Theorem 37.2 · Stable classification.

If the final score at x satisfies the margin for class c with the final radii propagated from r, then for every y within r of x the final score at y has strict winner c.

Checked inline · 37. Which margins certify a decision? · PDF code p. 240 · EPUB c37.xhtml · [X13.netStable](X13.lean#L3851)

```lean
theorem netStable {C : Type} (layers : List (netLayer C))
    (r : C → Nat) (x : C → Int) (c : C)
    (m : netMargin (netBound layers r) (netRun layers x) c)
    (y : C → Int) (h : netNear r x y) :
    netWins (netRun layers y) c :=
  netScoreTest _ _ _ c (netDeep layers r x y h) m
```


## Exercise 37.3 · An extremal vector.

Assume decidable equality of class indices. If c wins strictly for every score vector within b of s, prove Margin(b,s,c).

Checked inline · 37. Which margins certify a decision? · PDF code p. 241 · EPUB c37.xhtml · [X13.netBoxExact](X13.lean#L3868)

```lean
theorem netBoxExact {C : Type} [DecidableEq C]
    (b : C → Nat) (s : C → Int) (c : C)
    (h : ∀ t, netNear b s t → netWins t c) :
    netMargin b s c
```

- Checked inside [X13.netBoxExact / k](X13.lean#L3874) · `: netNear b s t`

## Exercise 37.4 · A correlated score pair.

Show that true wins for every input to this layer and that the propagated unit input radii fail the margin test at every nominal input.

Checked inline · 37. Which margins certify a decision? · PDF code p. 242 · EPUB c37.xhtml · [X13.netShared](X13.lean#L3896)

```lean
theorem netShared (x : Bool → Int) :
    netWins (netStep netTwins x) true ∧
    ¬ netMargin (netPush netTwins (fun _ => 1))
      (netStep netTwins x) true
```

- Checked inside [X13.netShared / k](X13.lean#L3907) · `:= h false (by decide)`

## Lemma 38.1 · Transport of a bound.

If a encloses v, then the interval stretched by w encloses w times v, for every integer w.

Checked inline · 38. An interval evaluator that sees inactive units · PDF code p. 245 · EPUB c38.xhtml · [X13.netStretchSafe](X13.lean#L3936)

```lean
theorem netStretchSafe (w : Int) (a : Int × Int) (v : Int)
    (h : netEncloses a v) :
    netEncloses (netStretch w a) (w*v)
```

- Checked inside [X13.netStretchSafe / k](X13.lean#L3945) · `: w ≤ 0`

## Theorem 38.2 · Sound interval evaluation.

Assume every input value x(i) lies in its interval b(i). For any expression a, the interval returned by the interpreter on b encloses the scalar evaluation of a at x.

Checked inline · 38. An interval evaluator that sees inactive units · PDF code p. 246 · EPUB c38.xhtml · [X13.netIntervals](X13.lean#L3973)

```lean
theorem netIntervals {I : Type} (b : I → Int × Int)
    (x : I → Int) (h : ∀ i, netEncloses (b i) (x i))
    (a : netExpr I) : netEncloses (netHull b a) (netEval x a)
```


## Exercise 38.3 · Remove a unit.

Suppose the interval returned for a child encloses its actual evaluation and has nonpositive upper endpoint. Prove that the parent gate returns the interval with both endpoints zero and evaluates to zero.

Checked inline · 38. An interval evaluator that sees inactive units · PDF code p. 248 · EPUB c38.xhtml · [X13.netDark](X13.lean#L3995)

```lean
theorem netDark {I : Type} (b : I → Int × Int) (x : I → Int)
    (a : netExpr I) (p : netEncloses (netHull b a) (netEval x a))
    (h : (netHull b a).2 ≤ 0) :
    netHull b (.gate a) = (0,0) ∧ netEval x (.gate a) = 0
```


## Exercise 38.4 · A repeated reading.

Subtract a single reading from itself. With input endpoints zero and one, compute the returned interval and the actual output at every integer x.

Checked inline · 38. An interval evaluator that sees inactive units · PDF code p. 248 · EPUB c38.xhtml · [X13.netWide](X13.lean#L4010)

```lean
theorem netWide (x : Int) :
    let a : netExpr Unit := netSub (.read ()) (.read ())
    netHull (fun _ => (0,1)) a = (-1,1) ∧
      netEval (fun _ => x) a = 0
```


## Lemma 39.1 · Merging batches.

For every feature f the pool of the concatenation of lists xs and ys is the sum of their individual pools.

Checked inline · 39. Pooling over a bag of tokens · PDF code p. 251 · EPUB c39.xhtml · [X13.netMerge](X13.lean#L4042)

```lean
theorem netMerge {T : Type} (f : T → Nat) (xs ys : List T) :
    netPool f (xs ++ ys) = netPool f xs + netPool f ys
```


## Theorem 39.2 · Transmission order.

Let xs and ys be related by a permutation. Every shared feature has equal pools on xs and ys.

Checked inline · 39. Pooling over a bag of tokens · PDF code p. 252 · EPUB c39.xhtml · [X13.netOrder](X13.lean#L4056)

```lean
theorem netOrder {T : Type} (f : T → Nat) {xs ys : List T}
    (p : xs.Perm ys) : netPool f xs = netPool f ys
```


## Exercise 39.3 · Joining channels.

For features f and g, show that pooling their pointwise sum on any list gives the sum of their separate pools on that list.

Checked inline · 39. Pooling over a bag of tokens · PDF code p. 253 · EPUB c39.xhtml · [X13.netPoolAdd](X13.lean#L4076)

```lean
theorem netPoolAdd {T : Type} (f g : T → Nat) (xs : List T) :
    netPool (fun t => f t + g t) xs =
      netPool f xs + netPool g xs
```


## Exercise 39.4 · Moving a gain.

Fix a natural gain a for the entire batch. Show that pooling t ↦ a f(t) equals a times the pool of f.

Checked inline · 39. Pooling over a bag of tokens · PDF code p. 254 · EPUB c39.xhtml · [X13.netGain](X13.lean#L4092)

```lean
theorem netGain {T : Type} (a : Nat) (f : T → Nat)
    (xs : List T) :
    netPool (fun t => a * f t) xs = a * netPool f xs
```


## Lemma 40.1 · Occurrence counts.

For each token a and list xs, the histogram coordinate at a equals the list count of a in xs.

Checked inline · 40. When is a pooled representation complete? · PDF code p. 257 · EPUB c40.xhtml · [X13.netCount](X13.lean#L4122)

```lean
theorem netCount {T : Type} [DecidableEq T] (xs : List T)
    (a : T) : netHist xs a = xs.count a
```


## Theorem 40.2 · A complete invariant.

Two lists are permutations of each other if and only if their histogram functions are equal.

Checked inline · 40. When is a pooled representation complete? · PDF code p. 258 · EPUB c40.xhtml · [X13.netComplete](X13.lean#L4138)

```lean
theorem netComplete {T : Type} [DecidableEq T] (xs ys : List T) :
    xs.Perm ys ↔ netHist xs = netHist ys
```


## Exercise 40.3 · Factor an invariant predictor.

Given any predictor F from lists to a type R with F(xs) equal to F(ys) whenever the lists are permutations, construct a function G on all histograms of type T → Nat such that G applied to the histogram of xs equals F(xs) for every xs.

Checked inline · 40. When is a pooled representation complete? · PDF code p. 260 · EPUB c40.xhtml · [X13.netFactor](X13.lean#L4160)

```lean
theorem netFactor {T R : Type} [DecidableEq T] (F : List T → R)
    (p : ∀ xs ys, xs.Perm ys → F xs = F ys) :
    ∃ G : (T → Nat) → R, ∀ xs, G (netHist xs) = F xs
```

- Checked inside [X13.netFactor / e](X13.lean#L4167) · `: ∃ ts, netHist ts = netHist xs`

## Exercise 40.4 · A missing outlier.

Compare the two lists with entries zero and two, and one and one. Prove that their lengths and identity feature pools coincide but their histograms differ.

Checked inline · 40. When is a pooled representation complete? · PDF code p. 261 · EPUB c40.xhtml · [X13.netCollision](X13.lean#L4180)

```lean
theorem netCollision :
    [0,2].length = [1,1].length ∧
    netPool id [0,2] = netPool id [1,1] ∧
    netHist [0,2] ≠ netHist [1,1]
```

- Checked inside [X13.netCollision / p](X13.lean#L4186) · `:= congrFun h 2`

## Lemma 41.1 · The output list.

For a function g stable in its context, lifting g on two permuted inputs gives two permuted lists of outputs.

Checked inline · 41. Equivariance with token identities · PDF code p. 263 · EPUB c41.xhtml · [X13.netLiftPerm](X13.lean#L4217)

```lean
theorem netLiftPerm {T U : Type} (g : T → List T → U)
    (h : netContext g) {xs ys : List T} (p : xs.Perm ys) :
    (netLift g xs).Perm (netLift g ys)
```

- Checked inside [X13.netLiftPerm / e](X13.lean#L4220) · `: (fun t => g t xs) = (fun t => g t ys)`

## Theorem 41.2 · The same decisions at the same tokens.

For any context stable g, permuting the input list gives a permutation of the list of token and decision pairs.

Checked inline · 41. Equivariance with token identities · PDF code p. 264 · EPUB c41.xhtml · [X13.netPaired](X13.lean#L4234)

```lean
theorem netPaired {T U : Type} (g : T → List T → U)
    (h : netContext g) {xs ys : List T} (p : xs.Perm ys) :
    (netTag g xs).Perm (netTag g ys)
```


## Exercise 41.3 · A query dependent pool.

Prove that t,xs ↦ r(t,Pool(k(t,·),xs)) is stable in its context for every such k and r.

Checked inline · 41. Equivariance with token identities · PDF code p. 265 · EPUB c41.xhtml · [X13.netQueryPool](X13.lean#L4252)

```lean
theorem netQueryPool {T U : Type} (k : T → T → Nat)
    (r : T → Nat → U) :
    netContext (fun t xs => r t (netPool (k t) xs))
```


## Exercise 41.4 · Composition with a moving query.

If g takes tokens of type T to responses of type U and f takes tokens of type U to responses of type V, both stable in context, prove stability of t,xs ↦ f(g(t,xs),Lift(g,xs)).

Checked inline · 41. Equivariance with token identities · PDF code p. 266 · EPUB c41.xhtml · [X13.netCascade](X13.lean#L4267)

```lean
theorem netCascade {T U V : Type} (g : T → List T → U)
    (f : U → List U → V) (h : netContext g) (k : netContext f) :
    netContext (fun t xs => f (g t xs) (netLift g xs))
```


## Lemma 42.1 · Positive mass.

For any feature w on a source list xs, its pool is positive if and only if some member of xs has positive w.

Checked inline · 42. Exact attention with an explicit mass · PDF code p. 269 · EPUB c42.xhtml · [X13.netSupport](X13.lean#L4300)

```lean
theorem netSupport {T : Type} (w : T → Nat) (xs : List T) :
    0 < netPool w xs ↔ ∃ t ∈ xs, 0 < w t
```


## Theorem 42.2 · A range certificate.

Fix a query q and list xs. Assume l ≤ v(t) ≤ u for each t in xs with positive weight at q. Then M l ≤ N ≤ M u for the returned pair (N,M).

Checked inline · 42. Exact attention with an explicit mass · PDF code p. 270 · EPUB c42.xhtml · [X13.netRange](X13.lean#L4318)

```lean
theorem netRange {Q T : Type} (K : Q → T → Nat) (v : T → Nat)
    (q : Q) (xs : List T) (l u : Nat)
    (h : ∀ t ∈ xs, 0 < K q t → l ≤ v t ∧ v t ≤ u) :
    (netAtt K v q xs).2 * l ≤ (netAtt K v q xs).1 ∧
    (netAtt K v q xs).1 ≤ (netAtt K v q xs).2 * u
```

- Checked inside [X13.netRange / e](X13.lean#L4327) · `:= ih (fun s p => h s (List.mem_cons_of_mem t p))`
- Checked inside [X13.netRange / a](X13.lean#L4330) · `:= h t (by simp) hw`
- Checked inside [X13.netRange / h0](X13.lean#L4333) · `: K q t = 0`

## Exercise 42.3 · An empty retrieval.

Prove that if the returned mass is zero then the numerator is zero.

Checked inline · 42. Exact attention with an explicit mass · PDF code p. 272 · EPUB c42.xhtml · [X13.netNoMass](X13.lean#L4346)

```lean
theorem netNoMass {Q T : Type} (K : Q → T → Nat) (v : T → Nat)
    (q : Q) (xs : List T) (h : (netAtt K v q xs).2 = 0) :
    (netAtt K v q xs).1 = 0
```

- Checked inside [X13.netNoMass / e](X13.lean#L4350) · `:= netRange K v q xs 0 0 (by intro t ht hw have a := (netSupport (K q) xs).mpr ⟨t,ht,hw⟩ omega)`
- Checked inside [X13.netNoMass / a](X13.lean#L4352) · `:= (netSupport (K q) xs).mpr ⟨t,ht,hw⟩`

## Exercise 42.4 · Agreement on the support.

Suppose every member of xs with positive weight has value c. Show N = M c without imposing any requirement on the remaining values.

Checked inline · 42. Exact attention with an explicit mass · PDF code p. 272 · EPUB c42.xhtml · [X13.netAgreement](X13.lean#L4363)

```lean
theorem netAgreement {Q T : Type} (K : Q → T → Nat)
    (v : T → Nat) (q : Q) (xs : List T) (c : Nat)
    (h : ∀ t ∈ xs, 0 < K q t → v t = c) :
    (netAtt K v q xs).1 = (netAtt K v q xs).2 * c
```

- Checked inside [X13.netAgreement / a](X13.lean#L4367) · `:= netRange K v q xs c c (by intro t ht hp rw [h t ht hp] exact ⟨Nat.le_refl _,Nat.le_refl _⟩)`

## Theorem 43.1 · Equivariance of self attention.

Fix any natural weight rule K on two tokens and value rule v. If two lists are permutations, their lists of pairs of query token and exact attention response are permutations.

Checked inline · 43. Reindexing, replication and attention · PDF code p. 275 · EPUB c43.xhtml · [X13.netAttEquiv](X13.lean#L4391)

```lean
theorem netAttEquiv {T : Type} (K : T → T → Nat)
    (v : T → Nat) {xs ys : List T} (p : xs.Perm ys) :
    (netTag (netAtt K v) xs).Perm (netTag (netAtt K v) ys)
```


## Lemma 43.2 · Replicated totals.

For any query and any natural k, attention on k copies of xs returns the pair obtained by multiplying each of the two original totals by k.

Checked inline · 43. Reindexing, replication and attention · PDF code p. 277 · EPUB c43.xhtml · [X13.netTotals](X13.lean#L4421)

```lean
theorem netTotals {Q T : Type} (K : Q → T → Nat) (v : T → Nat)
    (q : Q) (xs : List T) (k : Nat) :
    netAtt K v q (netCopies xs k) =
      (k * (netAtt K v q xs).1,k * (netAtt K v q xs).2)
```


## Exercise 43.3 · Value under uniform replication.

Given positive original mass and a positive number of copies, prove that the original and replicated responses agree as normalized values.

Checked inline · 43. Reindexing, replication and attention · PDF code p. 278 · EPUB c43.xhtml · [X13.netUniform](X13.lean#L4441)

```lean
theorem netUniform {Q T : Type} (K : Q → T → Nat)
    (v : T → Nat) (q : Q) (xs : List T) (k : Nat)
    (h : 0 < (netAtt K v q xs).2) (p : 0 < k) :
    netSame (netAtt K v q xs) (netAtt K v q (netCopies xs k))
```


## Exercise 43.4 · Duplicate only the high reading.

Compute the exact equal weight responses on the lists with entries zero and six, and zero, six and six. Show that their normalized values disagree.

Checked inline · 43. Reindexing, replication and attention · PDF code p. 279 · EPUB c43.xhtml · [X13.netSelective](X13.lean#L4466)

```lean
theorem netSelective :
    netUniformRead [0,6] = (6,2) ∧
    netUniformRead [0,6,6] = (12,3) ∧
    ¬ netSame (netUniformRead [0,6]) (netUniformRead [0,6,6])
```


## Exercise 44.1 · Empty contributions.

Prove that the pool of the constant zero feature on any list is zero.

Checked inline · 44. Factoring a kernel through a feature bank · PDF code p. 281 · EPUB c44.xhtml · [X13.netZero](X13.lean#L4490)

```lean
theorem netZero {T : Type} (xs : List T) :
    netPool (fun _ => 0) xs = 0
```


## Lemma 44.2 · Finite interchange.

Given a natural entry f(t,i) for each token and index, summing first over fs and then over xs gives the same result as summing first over xs and then over fs.

Checked inline · 44. Factoring a kernel through a feature bank · PDF code p. 282 · EPUB c44.xhtml · [X13.netExchange](X13.lean#L4503)

```lean
theorem netExchange {T I : Type} (f : T → I → Nat)
    (xs : List T) (fs : List I) :
    netPool (fun t => netPool (f t) fs) xs =
    netPool (fun i => netPool (fun t => f t i) xs) fs
```


## Exercise 44.3 · Right multiplication.

For every natural a, pool of f times a equals the pool with each individual f(t) multiplied by a on the right.

Checked inline · 44. Factoring a kernel through a feature bank · PDF code p. 283 · EPUB c44.xhtml · [X13.netRight](X13.lean#L4522)

```lean
theorem netRight {T : Type} (f : T → Nat) (xs : List T)
    (a : Nat) :
    netPool f xs * a = netPool (fun t => f t * a) xs
```


## Theorem 44.4 · Exact linear attention.

For every query, feature list, source list, pair of feature maps and value map, attention using the factored kernel equals the readout from the stored moments in both coordinates.

Checked inline · 44. Factoring a kernel through a feature bank · PDF code p. 284 · EPUB c44.xhtml · [X13.netLinear](X13.lean#L4556)

```lean
theorem netLinear {Q T I : Type} (φ : Q → I → Nat)
    (ψ : T → I → Nat) (v : T → Nat) (fs : List I) (q : Q)
    (xs : List T) :
    netAtt (netKernel φ ψ fs) v q xs =
      netRead φ fs q (netStats ψ v xs)
```


## Exercise 45.1 · One arrival.

Updating the moment state of any list h with t gives exactly the moment state of h followed by the single token t, as functions on the entire index type.

Checked inline · 45. Causal attention from streaming moments · PDF code p. 288 · EPUB c45.xhtml · [X13.netArrival](X13.lean#L4596)

```lean
theorem netArrival {T I : Type} (ψ : T → I → Nat)
    (v : T → Nat) (h : List T) (t : T) :
    netUpdate ψ v (netStats ψ v h) t =
      netStats ψ v (h ++ [t])
```


## Exercise 45.2 · No missing reports.

Prove that for all starting states and input lists the number of emitted pairs equals the length of the input list.

Checked inline · 45. Causal attention from streaming moments · PDF code p. 289 · EPUB c45.xhtml · [X13.netCard](X13.lean#L4626)

```lean
theorem netCard {T I : Type} (φ ψ : T → I → Nat)
    (v : T → Nat) (fs : List I) (S : I → Nat × Nat)
    (xs : List T) :
    (netEmit φ ψ v fs S xs).length = xs.length
```


## Lemma 45.3 · Splitting a run.

Start at the moments of h. The emissions on xs followed by ys equal the emissions on xs from that same start, followed by the emissions on ys from the moments of h followed by xs.

Checked inline · 45. Causal attention from streaming moments · PDF code p. 291 · EPUB c45.xhtml · [X13.netSplit](X13.lean#L4644)

```lean
theorem netSplit {T I : Type} (φ ψ : T → I → Nat)
    (v : T → Nat) (fs : List I) (h xs ys : List T) :
    netEmit φ ψ v fs (netStats ψ v h) (xs ++ ys) =
      netEmit φ ψ v fs (netStats ψ v h) xs ++
      netEmit φ ψ v fs (netStats ψ v (h ++ xs)) ys
```


## Theorem 45.4 · Prefix correctness.

For all token feature maps φ and ψ, value maps v, index lists fs, earlier lists xs, current tokens t and later lists ys, start at the empty moment state and emit on xs followed by t and then ys. Looking up the entry at the length of xs succeeds with exactly the attention pair at query t on xs followed by t under the factored kernel.

Checked inline · 45. Causal attention from streaming moments · PDF code p. 292 · EPUB c45.xhtml · [X13.netCausal](X13.lean#L4666)

```lean
theorem netCausal {T I : Type} (φ ψ : T → I → Nat)
    (v : T → Nat) (fs : List I) (xs : List T) (t : T)
    (ys : List T) :
    (netEmit φ ψ v fs (netStats ψ v [])
      (xs ++ t :: ys))[xs.length]? =
      some (netAtt (netKernel φ ψ fs) v t (xs ++ [t]))
```


## Lemma 46.1 · Two ledgers.

On any list the mass of a test plus the mass of its negation equals the total.

Checked inline · 46. An experiment with a hidden index · PDF code p. 295 · EPUB c46.xhtml · [X13.cpPartition](X13.lean#L4704)

```lean
theorem cpPartition {α : Type} (xs : List α) (w : α → Nat)
    (p : α → Bool) :
    cpMass xs w p + cpMass xs w (fun i => !(p i)) =
      cpTotal xs w
```


## Lemma 46.2 · Inclusion on the observed support.

Suppose that each occurrence passing p also passes q. Its mass under p contributes to an event of at least as much mass under q.

Checked inline · 46. An experiment with a hidden index · PDF code p. 296 · EPUB c46.xhtml · [X13.cpMono](X13.lean#L4723)

```lean
theorem cpMono {α : Type} (xs : List α) (w : α → Nat)
    (p q : α → Bool)
    (h : ∀ i ∈ xs, p i = true → q i = true) :
    cpMass xs w p ≤ cpMass xs w q
```


## Exercise 46.3 · No marks.

Prove that a test which is false on every listed index has mass zero.

Checked inline · 46. An experiment with a hidden index · PDF code p. 297 · EPUB c46.xhtml · [X13.cpNone](X13.lean#L4746)

```lean
theorem cpNone {α : Type} (xs : List α) (w : α → Nat)
    (p : α → Bool) (h : ∀ i ∈ xs, p i = false) :
    cpMass xs w p = 0
```


## Exercise 46.4 · A marked ticket of zero mass.

Take indices 0, 1, 1, 2 and let the weight of an index be its own value. Compute the total, the mass at index one and the mass at index zero. Check that zero actually occurs.

Checked inline · 46. An experiment with a hidden index · PDF code p. 297 · EPUB c46.xhtml · [X13.cpTicket](X13.lean#L4762)

```lean
theorem cpTicket :
    let xs : List Nat := [0,1,1,2]
    cpTotal xs id = 4 ∧ cpMass xs id (· == 1) = 2 ∧
    cpMass xs id (· == 0) = 0 ∧ 0 ∈ xs
```


## Proposition 47.1 · Reverse the order.

For arbitrary queries i and j, if s i is at most s j then the rank of j is at most the rank of i.

Checked inline · 47. The weakest rejected score · PDF code p. 299 · EPUB c47.xhtml · [X13.cpReverse](X13.lean#L4791)

```lean
theorem cpReverse {α : Type} (xs : List α) (w s : α → Nat)
    (i j : α) (h : s i ≤ s j) :
    cpRank xs w s j ≤ cpRank xs w s i
```


## Lemma 47.2 · The pivot.

On a finite list, either the test p fails everywhere or there is a member passing p whose score is at most the score of every member passing p.

Checked inline · 47. The weakest rejected score · PDF code p. 300 · EPUB c47.xhtml · [X13.cpPivot](X13.lean#L4809)

```lean
theorem cpPivot {α : Type} (xs : List α) (s : α → Nat)
    (p : α → Bool) :
    (∀ i ∈ xs, p i = false) ∨
    ∃ i ∈ xs, p i = true ∧
      ∀ j ∈ xs, p j = true → s i ≤ s j
```


## Exercise 47.3 · Equal scores.

Show that two queries with equal score have equal rank even if they have different weights.

Checked inline · 47. The weakest rejected score · PDF code p. 302 · EPUB c47.xhtml · [X13.cpTied](X13.lean#L4849)

```lean
theorem cpTied {α : Type} (xs : List α) (w s : α → Nat)
    (i j : α) (h : s i = s j) :
    cpRank xs w s i = cpRank xs w s j
```


## Exercise 47.4 · The price of strictness.

With three equal scores of seven and unit weights, compare the inclusive rank at seven with the count strictly above seven. Compute how much mass would be rejected by requiring the strict count to be zero.

Checked inline · 47. The weakest rejected score · PDF code p. 302 · EPUB c47.xhtml · [X13.cpAllTied](X13.lean#L4862)

```lean
theorem cpAllTied :
    let xs : List Nat := [7,7,7]
    let w := fun _ : Nat => 1
    let r := fun i => cpMass xs w (fun j => decide (i < j))
    cpRank xs w id 7 = 3 ∧ r 7 = 0 ∧
    cpMass xs w (fun i => r i == 0) = 3
```


## Theorem 48.1 · Weighted upper ranks.

For every finite list, natural weights, natural scores and natural budget b, the error mass is at most b.

Checked inline · 48. A finite conformal guarantee · PDF code p. 305 · EPUB c48.xhtml · [X13.cpBound](X13.lean#L4893)

```lean
theorem cpBound {α : Type} (xs : List α) (w s : α → Nat)
    (b : Nat) : cpErr xs w s b ≤ b
```

- Checked inside [X13.cpBound / e](X13.lean#L4899) · `: cpErr xs w s b ≤ cpRank xs w s i`

## Proposition 48.2 · The realized tail.

Given a rejected query i with score at most that of every rejected occurrence, any listed j is rejected if and only if its score is at least that of i.

Checked inline · 48. A finite conformal guarantee · PDF code p. 306 · EPUB c48.xhtml · [X13.cpTail](X13.lean#L4913)

```lean
theorem cpTail {α : Type} (xs : List α) (w s : α → Nat)
    (b : Nat) (i : α) (hi : cpBad xs w s b i = true)
    (hm : ∀ j ∈ xs, cpBad xs w s b j = true → s i ≤ s j)
    (j : α) (hj : j ∈ xs) :
    cpBad xs w s b j = true ↔ s i ≤ s j
```


## Exercise 48.3 · Every budget can be attained.

Put weights b and one on two Boolean indices, giving the first index score one and the second score zero. Prove that the error mass at budget b is exactly b for every natural b.

Checked inline · 48. A finite conformal guarantee · PDF code p. 307 · EPUB c48.xhtml · [X13.cpSharp](X13.lean#L4932)

```lean
theorem cpSharp (b : Nat) :
    cpErr [true,false] (fun a => if a then b else 1)
      (fun a => if a then 1 else 0) b = b
```


## Exercise 48.4 · An unattained intermediate budget.

With scores 1, 4, 4, 4, 9 and unit weights find the error masses at budgets one, three and four.

Checked inline · 48. A finite conformal guarantee · PDF code p. 307 · EPUB c48.xhtml · [X13.cpJump](X13.lean#L4944)

```lean
theorem cpJump :
    let e := cpErr [1,4,4,4,9] (fun _ => 1) id
    e 1 = 1 ∧ e 3 = 1 ∧ e 4 = 4
```


## Theorem 49.1 · Cross-multiplied error guarantee.

The mass of the misses times d is at most a times the total, with d placed on the left of the product.

Checked inline · 49. Choosing the level before the experiment · PDF code p. 309 · EPUB c49.xhtml · [X13.cpLevel](X13.lean#L4972)

```lean
theorem cpLevel {α : Type} (xs : List α) (w s : α → Nat)
    (a d : Nat) :
    d * cpMass xs w (cpMiss xs w s a d) ≤ a * cpTotal xs w
```


## Corollary 49.2 · The coverage ledger.

Add a times total to d times the mass of the retained tickets. The result is at least d times total.

Checked inline · 49. Choosing the level before the experiment · PDF code p. 310 · EPUB c49.xhtml · [X13.cpKeep](X13.lean#L4986)

```lean
theorem cpKeep {α : Type} (xs : List α) (w s : α → Nat)
    (a d : Nat) :
    d * cpTotal xs w ≤ a * cpTotal xs w +
      d * cpMass xs w (fun i => !(cpMiss xs w s a d i))
```

- Checked inside [X13.cpKeep / h](X13.lean#L4990) · `:= cpLevel xs w s a d`
- Checked inside [X13.cpKeep / e](X13.lean#L4991) · `:= congrArg (fun n => d*n) (cpPartition xs w (cpMiss xs w s a d))`

## Exercise 49.3 · Eliminate division.

For positive d prove that a ticket is missed exactly when d times its rank is at most a times the total.

Checked inline · 49. Choosing the level before the experiment · PDF code p. 311 · EPUB c49.xhtml · [X13.cpScale](X13.lean#L5006)

```lean
theorem cpScale {α : Type} (xs : List α) (w s : α → Nat)
    (a d : Nat) (hd : 0 < d) (i : α) :
    cpMiss xs w s a d i = true ↔
      d * cpRank xs w s i ≤ a * cpTotal xs w
```


## Exercise 49.4 · The first available rejection.

Use seven distinct scores from zero through six, each with unit weight. At level one tenth check the chosen budget and the actual miss mass. Then show that using budget one would violate the requested cross-product bound.

Checked inline · 49. Choosing the level before the experiment · PDF code p. 311 · EPUB c49.xhtml · [X13.cpSeven](X13.lean#L5020)

```lean
theorem cpSeven :
    let xs := [0,1,2,3,4,5,6]
    let w := fun _ : Nat => 1
    cpBudget xs w 1 10 = 0 ∧ cpErr xs w id 0 = 0 ∧
    cpTotal xs w < 10 * cpErr xs w id 1
```


## Lemma 50.1 · Pooling inequalities.

Let f and g be two natural counts per batch. If d times f is at most a times g on each listed batch, the same comparison holds for their pooled counts.

Checked inline · 50. Mixing finite experiments · PDF code p. 314 · EPUB c50.xhtml · [X13.cpPool](X13.lean#L5058)

```lean
theorem cpPool (bs : List CpBatch) (f g : CpBatch → Nat)
    (a d : Nat) (h : ∀ b ∈ bs, d*f b ≤ a*g b) :
    d*cpMix f bs ≤ a*cpMix g bs
```

- Checked inside [X13.cpPool / k](X13.lean#L5065) · `:= Nat.mul_le_mul_left b.copies (h b (.inl rfl))`

## Theorem 50.2 · Conditional rank tests aggregate.

At a common level a over d, the pooled mass of the batch-specific rank errors times d is bounded by a times the pooled ticket mass.

Checked inline · 50. Mixing finite experiments · PDF code p. 314 · EPUB c50.xhtml · [X13.cpMixture](X13.lean#L5077)

```lean
theorem cpMixture (bs : List CpBatch) (a d : Nat) :
    d*cpMix (cpLoss a d) bs ≤ a*cpMix cpSize bs
```


## Exercise 50.3 · A batch of two and a batch of three.

Pool these two unit batches with multiplicity one. At level one half, compute the combined mass and error.

Checked inline · 50. Mixing finite experiments · PDF code p. 316 · EPUB c50.xhtml · [X13.cpTwoBatches](X13.lean#L5099)

```lean
theorem cpTwoBatches :
    let bs := [cpTiny 2,cpTiny 3]
    cpMix cpSize bs = 5 ∧ cpMix (cpLoss 1 2) bs = 2
```


## Exercise 50.4 · Reveal the complement.

On scores zero and one, use a uniform hidden index and level one half. Check the pooled error mass and both possible decisions. When the observed calibration score is zero the hidden score is one.

Checked inline · 50. Mixing finite experiments · PDF code p. 316 · EPUB c50.xhtml · [X13.cpReveal](X13.lean#L5111)

```lean
theorem cpReveal :
    let b := cpTiny 2
    let miss := cpMiss b.tickets b.weight b.score 1 2
    cpLoss 1 2 b = 1 ∧ cpSize b = 2 ∧
    miss 0 = false ∧ miss 1 = true
```


## Lemma 51.1 · Reordering the ledger.

Permuting a list leaves the mass of every fixed test unchanged under any fixed weighting.

Checked inline · 51. Turning a list inside out · PDF code p. 318 · EPUB c51.xhtml · [X13.cpPerm](X13.lean#L5137)

```lean
theorem cpPerm {α : Type} (xs ys : List α)
    (h : xs.Perm ys) (w : α → Nat) (p : α → Bool) :
    cpMass xs w p = cpMass ys w p
```


## Theorem 51.2 · Recover the full rank and total.

Given a deletion as above, the query at weight w i and score s i equals the full rank at i. Its weight plus the calibration total equals the full total.

Checked inline · 51. Turning a list inside out · PDF code p. 319 · EPUB c51.xhtml · [X13.cpRecover](X13.lean#L5153)

```lean
theorem cpRecover {α : Type} (xs cal : List α)
    (w s : α → Nat) (i : α) (h : xs.Perm (i :: cal)) :
    cpQuery cal w s (w i) (s i) = cpRank xs w s i ∧
    w i + cpTotal cal w = cpTotal xs w
```


## Exercise 51.3 · A repeated maximum.

On a list with scores 2, 2, 0, hold out a single two. Compare its complete rank, the query on calibration scores 0, 2 and the query after all twos have been removed. Use unit weights.

Checked inline · 51. Turning a list inside out · PDF code p. 321 · EPUB c51.xhtml · [X13.cpDuplicate](X13.lean#L5174)

```lean
theorem cpDuplicate :
    let w := fun _ : Nat => 1
    cpRank [2,2,0] w id 2 = 2 ∧
    cpQuery [0,2] w id 1 2 = 2 ∧
    cpQuery [0] w id 1 2 = 1
```


## Exercise 51.4 · An unavoidable contribution.

Show that no choice of candidate score can cause the query mass to fall below its own weight u. Give the result for an arbitrary calibration list.

Checked inline · 51. Turning a list inside out · PDF code p. 321 · EPUB c51.xhtml · [X13.cpFloor](X13.lean#L5188)

```lean
theorem cpFloor {α : Type} (cal : List α) (w s : α → Nat)
    (u t : Nat) : u ≤ cpQuery cal w s u t
```


## Lemma 52.1 · Interface agreement.

Suppose cal is obtained by deleting i from xs. If the candidate score at y equals s i, the decision to omit y is exactly the full-list miss test at i with weight w i and level a over d.

Checked inline · 52. A prediction set with an actual interface · PDF code p. 323 · EPUB c52.xhtml · [X13.cpAgree](X13.lean#L5214)

```lean
theorem cpAgree {α β : Type} (xs cal : List α)
    (w s : α → Nat) (i : α) (h : xs.Perm (i :: cal))
    (c : β → Nat) (y : β) (e : c y = s i) (a d : Nat) :
    (!(cpOffer cal w s (w i) c a d y)) = cpMiss xs w s a d i
```


## Theorem 52.2 · Coverage of the true label.

For every listed i suppose that cal i deletes exactly one occurrence of i, up to permutation. Let s i be S(i,Y(i)). The weighted mass of indices for which the offered set omits the true label, multiplied by d, is at most a times the total mass.

Checked inline · 52. A prediction set with an actual interface · PDF code p. 324 · EPUB c52.xhtml · [X13.cpCoverage](X13.lean#L5230)

```lean
theorem cpCoverage {α β : Type} (xs : List α) (w : α → Nat)
    (S : α → β → Nat) (Y : α → β) (cal : α → List α)
    (h : ∀ i ∈ xs, xs.Perm (i :: cal i)) (a d : Nat) :
    let s := fun i => S i (Y i)
    d * cpMass xs w (fun i =>
      !(cpOffer (cal i) w s (w i) (S i) a d (Y i))) ≤
      a * cpTotal xs w
```


## Exercise 52.3 · A binary set.

Use calibration scores 0, 1, 2 and unit weights. Give the false label score one and the true Boolean label score three. At level one quarter determine membership of both.

Checked inline · 52. A prediction set with an actual interface · PDF code p. 326 · EPUB c52.xhtml · [X13.cpBit](X13.lean#L5255)

```lean
theorem cpBit :
    let p := cpOffer [0,1,2] (fun _ => 1) id 1
      (fun y : Bool => if y then 3 else 1) 1 4
    p false = true ∧ p true = false
```


## Exercise 52.4 · Large query weight.

Prove that if u exceeds the integer budget computed with u included in the total, then every label is retained, whatever the scoring rule.

Checked inline · 52. A prediction set with an actual interface · PDF code p. 326 · EPUB c52.xhtml · [X13.cpFull](X13.lean#L5268)

```lean
theorem cpFull {α β : Type} (cal : List α) (w s : α → Nat)
    (u : Nat) (c : β → Nat) (a d : Nat)
    (h : a * (u + cpTotal cal w) / d < u) (y : β) :
    cpOffer cal w s u c a d y = true
```

- Checked inside [X13.cpFull / e](X13.lean#L5272) · `:= Nat.lt_of_lt_of_le h (cpFloor cal w s u (c y))`

## Lemma 53.1 · Test within a group.

Under the masked weights, the mass of any test p equals the original mass of the conjunction of g and p.

Checked inline · 53. Which group received the guarantee? · PDF code p. 329 · EPUB c53.xhtml · [X13.cpIntersect](X13.lean#L5296)

```lean
theorem cpIntersect {α : Type} (xs : List α)
    (w : α → Nat) (g p : α → Bool) :
    cpMass xs (cpMask w g) p =
      cpMass xs w (fun i => g i && p i)
```


## Theorem 53.2 · Conditional ledger.

Recompute both rank and budget using weights masked by g. The original mass of tickets in g rejected by this new procedure times d is at most a times the original mass of g.

Checked inline · 53. Which group received the guarantee? · PDF code p. 330 · EPUB c53.xhtml · [X13.cpGroup](X13.lean#L5313)

```lean
theorem cpGroup {α : Type} (xs : List α) (w s : α → Nat)
    (g : α → Bool) (a d : Nat) :
    let p := cpMiss xs (cpMask w g) s a d
    d*cpMass xs w (fun i => g i && p i) ≤ a*cpMass xs w g
```

- Checked inside [X13.cpGroup / h](X13.lean#L5317) · `:= cpLevel xs (cpMask w g) s a d`

## Exercise 53.3 · Concentrated errors.

At level one tenth calculate the total error mass, the mass of the new device and the error mass on that device using the original global rule.

Checked inline · 53. Which group received the guarantee? · PDF code p. 331 · EPUB c53.xhtml · [X13.cpConcentrated](X13.lean#L5337)

```lean
theorem cpConcentrated :
    let xs := List.range 10
    let w := fun _ : Nat => 1
    let p := cpMiss xs w id 1 10
    cpMass xs w p = 1 ∧ cpMass xs w cpDevice = 1 ∧
    cpMass xs w (fun i => cpDevice i && p i) = 1
```


## Exercise 53.4 · Recalibrate on the device.

For the same inputs compute the new group budget, the rank of ticket nine and its new decision.

Checked inline · 53. Which group received the guarantee? · PDF code p. 331 · EPUB c53.xhtml · [X13.cpRecalibrate](X13.lean#L5352)

```lean
theorem cpRecalibrate :
    let xs := List.range 10
    let w := cpMask (fun _ => 1) cpDevice
    cpBudget xs w 1 10 = 0 ∧ cpRank xs w id 9 = 1 ∧
    cpMiss xs w id 1 10 9 = false
```


## Lemma 54.1 · Agreement on a fiber.

If i passes the group test for k, the routed test at i agrees with specialist k.

Checked inline · 54. One rule for many populations · PDF code p. 333 · EPUB c54.xhtml · [X13.cpFiber](X13.lean#L5381)

```lean
theorem cpFiber {α : Type} (xs : List α) (w s G : α → Nat)
    (a d k : Nat) (i : α) (h : cpAt G k i = true) :
    cpRoute xs w s G a d i =
      cpMiss xs (cpMask w (cpAt G k)) s a d i
```

- Checked inside [X13.cpFiber / e](X13.lean#L5385) · `: G i = k`

## Theorem 54.2 · Groupwise validity of the routed rule.

For every group label k, the mass of errors of the single routed procedure inside group k times d is at most a times the mass of that group.

Checked inline · 54. One rule for many populations · PDF code p. 334 · EPUB c54.xhtml · [X13.cpRouted](X13.lean#L5396)

```lean
theorem cpRouted {α : Type} (xs : List α) (w s G : α → Nat)
    (a d k : Nat) :
    d*cpMass xs w
      (fun i => cpAt G k i && cpRoute xs w s G a d i) ≤
    a*cpMass xs w (cpAt G k)
```


## Exercise 54.3 · Two specialist decisions.

With unit weights and indices zero through five as scores, use the remainder modulo two as group label. At level one third determine the error mass and the decisions on indices four and five.

Checked inline · 54. One rule for many populations · PDF code p. 335 · EPUB c54.xhtml · [X13.cpParity](X13.lean#L5418)

```lean
theorem cpParity :
    let xs := List.range 6
    let w := fun _ : Nat => 1
    let p := cpRoute xs w id (fun i => i%2) 1 3
    cpMass xs w p = 2 ∧ p 4 = true ∧ p 5 = true
```


## Exercise 54.4 · Six specialists.

With the same list, weights, scores and level, use the index itself as the group label. Compute the error mass of the routed rule.

Checked inline · 54. One rule for many populations · PDF code p. 335 · EPUB c54.xhtml · [X13.cpSingletons](X13.lean#L5432)

```lean
theorem cpSingletons :
    let xs := List.range 6
    let w := fun _ : Nat => 1
    cpMass xs w (cpRoute xs w id id 1 3) = 0
```


## Lemma 55.1 · Domination with exceptions.

If v i is at most k times w i plus e i on the list, the v mass of any fixed event is bounded by k times its w mass plus the e mass of that event.

Checked inline · 55. Transporting an error guarantee · PDF code p. 337 · EPUB c55.xhtml · [X13.cpDominate](X13.lean#L5456)

```lean
theorem cpDominate {α : Type} (xs : List α) (v w e : α → Nat)
    (k : Nat) (h : ∀ i ∈ xs, v i ≤ k*w i + e i)
    (p : α → Bool) :
    cpMass xs v p ≤ k*cpMass xs w p + cpMass xs e p
```

- Checked inside [X13.cpDominate / u](X13.lean#L5464) · `:= ih (fun j hj => h j (.inr hj))`
- Checked inside [X13.cpDominate / t](X13.lean#L5465) · `:= h i (.inl rfl)`

## Theorem 55.2 · Frozen rank rule.

Compute rejections under w at budget b and count them under v. The resulting mass is at most kb plus the total positive excess of v over kw.

Checked inline · 55. Transporting an error guarantee · PDF code p. 338 · EPUB c55.xhtml · [X13.cpTransfer](X13.lean#L5476)

```lean
theorem cpTransfer {α : Type} (xs : List α) (v w s : α → Nat)
    (k b : Nat) :
    cpMass xs v (cpBad xs w s b) ≤
      k*b + cpTotal xs (cpExcess v w k)
```

- Checked inside [X13.cpTransfer / h](X13.lean#L5480) · `: ∀ i ∈ xs, v i ≤ k*w i + cpExcess v w k i`

## Exercise 55.3 · A smallest allowance.

For arbitrary natural weights at one index show that its positive excess is at most an allowance t exactly when t suffices for the pointwise comparison.

Checked inline · 55. Transporting an error guarantee · PDF code p. 340 · EPUB c55.xhtml · [X13.cpMinimal](X13.lean#L5498)

```lean
theorem cpMinimal (v w k t : Nat) :
    v-k*w ≤ t ↔ v ≤ k*w+t
```


## Exercise 55.4 · A new point of support.

On indices zero and one give source weights three and zero, target weights two and one, and scores zero and one. At budget zero compute the source error, the frozen target error and the total excess at multiplier one.

Checked inline · 55. Transporting an error guarantee · PDF code p. 340 · EPUB c55.xhtml · [X13.cpNovel](X13.lean#L5509)

```lean
theorem cpNovel :
    let xs := [0,1]
    let w := fun i : Nat => if i == 0 then 3 else 0
    let v := fun i : Nat => if i == 0 then 2 else 1
    cpErr xs w id 0 = 0 ∧ cpMass xs v (cpBad xs w id 0) = 1 ∧
    cpTotal xs (cpExcess v w 1) = 1
```


## Lemma 56.1 · A witness event.

The target mass of the gain event equals k times its source mass plus the entire excess ledger.

Checked inline · 56. The best event-independent correction · PDF code p. 342 · EPUB c56.xhtml · [X13.cpWitness](X13.lean#L5537)

```lean
theorem cpWitness {α : Type} (xs : List α) (v w : α → Nat)
    (k : Nat) :
    cpMass xs v (cpGain v w k) =
    k*cpMass xs w (cpGain v w k) + cpTotal xs (cpExcess v w k)
```


## Theorem 56.2 · Exact uniform correction.

For every event p, target mass is at most k times source mass plus C if and only if the total positive excess is at most C. The universal quantifier over p belongs to the left side.

Checked inline · 56. The best event-independent correction · PDF code p. 343 · EPUB c56.xhtml · [X13.cpUniform](X13.lean#L5559)

```lean
theorem cpUniform {α : Type} (xs : List α) (v w : α → Nat)
    (k C : Nat) :
    (∀ p, cpMass xs v p ≤ k*cpMass xs w p + C) ↔
    cpTotal xs (cpExcess v w k) ≤ C
```

- Checked inside [X13.cpUniform / e](X13.lean#L5565) · `:= h (cpGain v w k)`
- Checked inside [X13.cpUniform / r](X13.lean#L5569) · `: ∀ i ∈ xs, v i ≤ k*w i + cpExcess v w k i`

## Exercise 56.3 · Mass moves to the low score.

On zero and one use source weights one and three and target weights three and one. With scores equal to the indices compute the uniform correction for multiplier one and the frozen error at budget one.

Checked inline · 56. The best event-independent correction · PDF code p. 345 · EPUB c56.xhtml · [X13.cpAgainst](X13.lean#L5593)

```lean
theorem cpAgainst :
    cpTotal [0,1] (cpExcess cpLeft cpRight 1) = 2 ∧
    cpMass [0,1] cpLeft (cpBad [0,1] cpRight id 1) = 0
```


## Exercise 56.4 · Align the ranking with the gain.

Reverse the scores by taking the target weight itself as score. Check the source and target masses of errors using the same budget one.

Checked inline · 56. The best event-independent correction · PDF code p. 345 · EPUB c56.xhtml · [X13.cpWithGain](X13.lean#L5605)

```lean
theorem cpWithGain :
    let p := cpBad [0,1] cpRight cpLeft 1
    cpMass [0,1] cpRight p = 1 ∧ cpMass [0,1] cpLeft p = 3
```


## Lemma 57.1 · Union accounting.

For two tests, the mass of their union plus the mass of their intersection equals the sum of the two individual masses.

Checked inline · 57. When the score can be selected · PDF code p. 347 · EPUB c57.xhtml · [X13.cpUnion](X13.lean#L5628)

```lean
theorem cpUnion {α : Type} (xs : List α) (w : α → Nat)
    (p q : α → Bool) :
    cpMass xs w (cpEither p q) +
    cpMass xs w (fun i => p i && q i) =
    cpMass xs w p + cpMass xs w q
```


## Theorem 57.2 · A two-score selection guarantee.

Let p and q be rank tests with scores s and t and budgets b and c. Suppose every listed error of a rule r is a p error or a q error. Then its error mass plus the overlap of the two tests is at most b+c.

Checked inline · 57. When the score can be selected · PDF code p. 348 · EPUB c57.xhtml · [X13.cpSelect](X13.lean#L5647)

```lean
theorem cpSelect {α : Type} (xs : List α) (w s t : α → Nat)
    (b c : Nat) (r : α → Bool)
    (h : ∀ i ∈ xs, r i = true →
      cpEither (cpBad xs w s b) (cpBad xs w t c) i = true) :
    cpMass xs w r + cpMass xs w (fun i =>
      cpBad xs w s b i && cpBad xs w t c i) ≤ b+c
```


## Exercise 57.3 · A sharp selection penalty.

Take a uniform population of four tickets with scores 0, 1, 2, 3. Give the second score table in reverse order. At budget one for each test, compute both error masses, their union and their intersection.

Checked inline · 57. When the score can be selected · PDF code p. 349 · EPUB c57.xhtml · [X13.cpTwoOrders](X13.lean#L5668)

```lean
theorem cpTwoOrders :
    let xs := List.range 4
    let w := fun _ : Nat => 1
    let p := cpBad xs w id 1
    let q := cpBad xs w (fun i => 3-i) 1
    cpMass xs w p = 1 ∧ cpMass xs w q = 1 ∧
    cpMass xs w (cpEither p q) = 2 ∧
    cpMass xs w (fun i => p i && q i) = 0
```


## Exercise 57.4 · An alternative to spending two budgets.

For arbitrary scores s and t, prove that the mass of simultaneous rank rejections is at most the smaller budget.

Checked inline · 57. When the score can be selected · PDF code p. 350 · EPUB c57.xhtml · [X13.cpBoth](X13.lean#L5685)

```lean
theorem cpBoth {α : Type} (xs : List α) (w s t : α → Nat)
    (b c : Nat) :
    cpMass xs w (fun i =>
      cpBad xs w s b i && cpBad xs w t c i) ≤ min b c
```


## Lemma 58.1 · Compare two columns of counts.

If the natural count f i is at most g i at every listed index, the total of f is at most that of g.

Checked inline · 58. From error flags to graded losses · PDF code p. 352 · EPUB c58.xhtml · [X13.cpTotalMono](X13.lean#L5728)

```lean
theorem cpTotalMono {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ i ∈ xs, f i ≤ g i) :
    cpTotal xs f ≤ cpTotal xs g
```


## Proposition 58.2 · The least inclusive column.

Suppose losses are nonincreasing on each listed row. If t is no greater than every selected parameter, the weighted cost of the selected entries is at most the cost of column t.

Checked inline · 58. From error flags to graded losses · PDF code p. 353 · EPUB c58.xhtml · [X13.cpColumn](X13.lean#L5747)

```lean
theorem cpColumn {α : Type} (xs : List α) (w : α → Nat)
    (L : α → Nat → Nat) (T : α → Nat) (t : Nat)
    (h : CpFalls xs L) (u : ∀ i ∈ xs, t ≤ T i) :
    cpDiag xs w L T ≤ cpRisk xs w L t
```


## Exercise 58.3 · Unfilled slots.

Prove that the loss on natural indices defined by truncated subtraction of t from i satisfies the row condition on every list.

Checked inline · 58. From error flags to graded losses · PDF code p. 354 · EPUB c58.xhtml · [X13.cpSlots](X13.lean#L5765)

```lean
theorem cpSlots (xs : List Nat) :
    CpFalls xs (fun i t => i-t)
```


## Exercise 58.4 · A diagonal failure.

Consider tickets zero and one of unit weight. Let the loss be one for equality of ticket and parameter and zero otherwise. Select the parameter equal to each ticket. Compute the two column costs at zero and one and the selected cost. Show that the row condition fails.

Checked inline · 58. From error flags to graded losses · PDF code p. 355 · EPUB c58.xhtml · [X13.cpCross](X13.lean#L5777)

```lean
theorem cpCross :
    let xs := [0,1]
    let w := fun _ : Nat => 1
    let L := fun i t : Nat => if i == t then 1 else 0
    cpRisk xs w L 0 = 1 ∧ cpRisk xs w L 1 = 1 ∧
    cpDiag xs w L id = 2 ∧ ¬CpFalls xs L
```

- Checked inside [X13.cpCross / bad](X13.lean#L5786) · `:= h 1 (by decide) 0 1 (by decide)`

## Lemma 59.1 · A full column is affordable.

Suppose cal deletes i up to permutation. If L(i,t) is at most B, then the full risk at t is no greater than the reserve expression.

Checked inline · 59. Risk control by reserving a missing loss · PDF code p. 357 · EPUB c59.xhtml · [X13.cpPaid](X13.lean#L5808)

```lean
theorem cpPaid {α : Type} (xs cal : List α) (w : α → Nat)
    (L : α → Nat → Nat) (i : α) (B t : Nat)
    (h : xs.Perm (i :: cal)) (e : L i t ≤ B) :
    cpRisk xs w L t ≤ cpReserve cal w L i B t
```


## Theorem 59.2 · Finite conformal risk control.

Suppose each calibration list deletes the specified ticket up to permutation, all listed loss rows are nonincreasing, the selected loss at each listed ticket is bounded by its reserve level B i and every corresponding reserve expression is at most b. Then the weighted total of the selected losses is at most b.

Checked inline · 59. Risk control by reserving a missing loss · PDF code p. 359 · EPUB c59.xhtml · [X13.cpControl](X13.lean#L5827)

```lean
theorem cpControl {α : Type} (xs : List α) (w : α → Nat)
    (L : α → Nat → Nat) (T B : α → Nat)
    (cal : α → List α) (b : Nat) (h : CpFalls xs L)
    (del : ∀ i ∈ xs, xs.Perm (i :: cal i))
    (cap : ∀ i ∈ xs, L i (T i) ≤ B i)
    (pay : ∀ i ∈ xs, cpReserve (cal i) w L i (B i) (T i) ≤ b) :
    cpDiag xs w L T ≤ b
```

- Checked inside [X13.cpControl / ff](X13.lean#L5838) · `:= e a (by simp)`
- Checked inside [X13.cpControl / c](X13.lean#L5840) · `:= cpColumn xs w L T (T i) h (fun j hj => hm j hj rfl)`
- Checked inside [X13.cpControl / k](X13.lean#L5841) · `:= cpPaid xs _ w L i (B i) (T i) (del i hi) (cap i hi)`

## Exercise 59.3 · Detect infeasibility.

If the charge for the held-out ticket already exceeds b, prove that no parameter can satisfy the test on this calibration list.

Checked inline · 59. Risk control by reserving a missing loss · PDF code p. 360 · EPUB c59.xhtml · [X13.cpInfeasible](X13.lean#L5852)

```lean
theorem cpInfeasible {α : Type} (cal : List α) (w : α → Nat)
    (L : α → Nat → Nat) (i : α) (B b : Nat) (h : b < w i*B) :
    ∀ t, b < cpReserve cal w L i B t
```


## Exercise 59.4 · An equality case with graded loss.

Give two unit-weight tickets constant losses two and three respectively, with exact reserves. Take parameters seven and nine. Compute the two reserve expressions and the selected cost.

Checked inline · 59. Risk control by reserving a missing loss · PDF code p. 360 · EPUB c59.xhtml · [X13.cpFive](X13.lean#L5865)

```lean
theorem cpFive :
    let w := fun _ : Nat => 1
    let L := fun i (_ : Nat) => i+2
    cpReserve [1] w L 0 2 7 = 5 ∧
    cpReserve [0] w L 1 3 9 = 5 ∧
    cpDiag [0,1] w L (fun i => 7+2*i) = 5
```


## Proposition 60.1 · A returned setting is certified.

If the search returns t then t occurs on the grid and c t is at most b.

Checked inline · 60. A search that reports failure · PDF code p. 362 · EPUB c60.xhtml · [X13.cpFound](X13.lean#L5894)

```lean
theorem cpFound (c : Nat → Nat) (b : Nat) (ts : List Nat)
    (t : Nat) (h : cpFind c b ts = some t) :
    t ∈ ts ∧ c t ≤ b
```


## Proposition 60.2 · Exhaustion is exact.

The search returns none if and only if every listed setting costs strictly more than the budget.

Checked inline · 60. A search that reports failure · PDF code p. 363 · EPUB c60.xhtml · [X13.cpExhaust](X13.lean#L5915)

```lean
theorem cpExhaust (c : Nat → Nat) (b : Nat) (ts : List Nat) :
    cpFind c b ts = none ↔ ∀ t ∈ ts, b < c t
```


## Exercise 60.3 · Reserve search.

Suppose cal deletes i up to permutation, the search with the reserve cost returns t, and the actual loss at i and t is at most B. Show that t is on the grid and the full risk at t is at most b.

Checked inline · 60. A search that reports failure · PDF code p. 364 · EPUB c60.xhtml · [X13.cpSearchRisk](X13.lean#L5934)

```lean
theorem cpSearchRisk {α : Type} (xs cal : List α)
    (w : α → Nat) (L : α → Nat → Nat) (i : α)
    (B b t : Nat) (ts : List Nat) (del : xs.Perm (i :: cal))
    (ok : cpFind (cpReserve cal w L i B) b ts = some t)
    (cap : L i t ≤ B) : t ∈ ts ∧ cpRisk xs w L t ≤ b
```

- Checked inside [X13.cpSearchRisk / e](X13.lean#L5939) · `:= cpFound _ _ _ _ ok`

## Exercise 60.4 · The same maximum can hide failure.

Use an empty calibration list, a unit query weight, loss constantly three, a reserve of three and grid 0, 1, 2. Compute the search at budgets two and three. Compare the first result after replacing failure by two with the actual risk at two.

Checked inline · 60. A search that reports failure · PDF code p. 365 · EPUB c60.xhtml · [X13.cpDefault](X13.lean#L5949)

```lean
theorem cpDefault :
    let w := fun _ : Nat => 1
    let L := fun _ _ : Nat => 3
    let c := cpReserve [] w L 0 3
    let r := cpFind c 2 [0,1,2]
    r = none ∧ r.getD 2 = 2 ∧ cpRisk [0] w L 2 = 3 ∧
    cpFind c 3 [0,1,2] = some 0
```


## Lemma 61.1 · Pay the excursion.

Under the pairwise defect condition, if t is no greater than every listed selected setting, the weighted cost of the selection is at most the risk at t plus the full defect charge.

Checked inline · 61. An allowance for broken nesting · PDF code p. 367 · EPUB c61.xhtml · [X13.cpDefect](X13.lean#L5980)

```lean
theorem cpDefect {α : Type} (xs : List α) (w : α → Nat)
    (L : α → Nat → Nat) (T D : α → Nat) (t : Nat)
    (h : CpAlmost xs L D) (hm : ∀ i ∈ xs, t ≤ T i) :
    cpDiag xs w L T ≤ cpRisk xs w L t + cpCharge xs w D
```

- Checked inside [X13.cpDefect / e](X13.lean#L5990) · `:= Nat.mul_le_mul_left (w i) (h i (.inl rfl) t (T i) (hm i (.inl rfl)))`
- Checked inside [X13.cpDefect / u](X13.lean#L5993) · `:= ih (fun j hj => h j (.inr hj)) (fun j hj => hm j (.inr hj))`

## Theorem 61.2 · Risk of the computed settings.

Assume the defect condition, correct deletion lists and successful reserve searches at a common budget b on the individual grids. Assume also that each selected loss is bounded by its stated cap. Then the diagonal cost of the search outputs is at most b plus the defect charge.

Checked inline · 61. An allowance for broken nesting · PDF code p. 369 · EPUB c61.xhtml · [X13.cpComputed](X13.lean#L6008)

```lean
theorem cpComputed {α : Type} (xs : List α) (w : α → Nat)
    (L : α → Nat → Nat) (T B D : α → Nat)
    (cal : α → List α) (grid : α → List Nat) (b : Nat)
    (h : CpAlmost xs L D)
    (del : ∀ i ∈ xs, xs.Perm (i :: cal i))
    (cap : ∀ i ∈ xs, L i (T i) ≤ B i)
    (ok : ∀ i ∈ xs, cpFind (cpReserve (cal i) w L i (B i))
      b (grid i) = some (T i)) :
    cpDiag xs w L T ≤ b + cpCharge xs w D
```

- Checked inside [X13.cpComputed / ff](X13.lean#L6021) · `:= e a (by simp)`
- Checked inside [X13.cpComputed / c](X13.lean#L6023) · `:= cpDefect xs w L T D (T i) h (fun j hj => hm j hj rfl)`
- Checked inside [X13.cpComputed / r](X13.lean#L6024) · `:= cpSearchRisk xs _ w L i (B i) b (T i) (grid i) (del i hi) (ok i hi) (cap i hi)`

## Exercise 61.3 · Zero charge.

Show that the row condition with zero defect at every index is equivalent to nonincreasing losses on all listed rows.

Checked inline · 61. An allowance for broken nesting · PDF code p. 370 · EPUB c61.xhtml · [X13.cpExact](X13.lean#L6035)

```lean
theorem cpExact {α : Type} (xs : List α) (L : α → Nat → Nat) :
    CpAlmost xs L (fun _ => 0) ↔ CpFalls xs L
```


## Exercise 61.4 · An adjacent estimate is insufficient.

On a single row take loss equal to the parameter. Show that each step from t to its successor adds at most one but defect one does not suffice for all ordered pairs.

Checked inline · 61. An allowance for broken nesting · PDF code p. 370 · EPUB c61.xhtml · [X13.cpAdjacent](X13.lean#L6046)

```lean
theorem cpAdjacent :
    let L := fun (_ : Nat) (t : Nat) => t
    (∀ t, L 0 (t+1) ≤ L 0 t + 1) ∧
    ¬CpAlmost [0] L (fun _ => 1)
```

- Checked inside [X13.cpAdjacent / e](X13.lean#L6053) · `:= h 0 (by simp) 0 2 (by decide)`

## Lemma 62.1 · One-step trapping.

Suppose zero is at most a and a is at most d. Starting inside the closed band from a−d to a+d, every legal update remains in the band.

Checked inline · 62. Feedback when the world changes · PDF code p. 373 · EPUB c62.xhtml · [X13.cpTrap](X13.lean#L6085)

```lean
theorem cpTrap (a d z : Int) (e : Bool) (ha : 0 ≤ a)
    (hd : a ≤ d) (hz : CpBand a d z) (ok : CpLegal d z e) :
    CpBand a d (cpStep a d z e)
```


## Theorem 62.2 · Arbitrary legal histories.

Under the same target and starting band assumptions, the state after every finite legal history belongs to the band.

Checked inline · 62. Feedback when the world changes · PDF code p. 374 · EPUB c62.xhtml · [X13.cpStays](X13.lean#L6111)

```lean
theorem cpStays (a d z : Int) (es : List Bool)
    (ha : 0 ≤ a) (hd : a ≤ d)
    (hz : CpBand a d z) (h : CpTrace a d z es) :
    CpBand a d (cpRun a d z es)
```


## Exercise 62.3 · A forced correction.

At a = 1, d = 3, start at one and use flags miss, hit, hit. Verify step legality and the final state.

Checked inline · 62. Feedback when the world changes · PDF code p. 375 · EPUB c62.xhtml · [X13.cpCycle](X13.lean#L6128)

```lean
theorem cpCycle :
    CpTrace 1 3 1 [true,false,false] ∧
    cpRun 1 3 1 [true,false,false] = 1
```


## Exercise 62.4 · Why constrain the extremes?

Start at one with the same parameters. Check that two successive misses are illegal and that the unconstrained update would leave the band after them.

Checked inline · 62. Feedback when the world changes · PDF code p. 375 · EPUB c62.xhtml · [X13.cpBreach](X13.lean#L6140)

```lean
theorem cpBreach :
    ¬CpTrace 1 3 1 [true,true] ∧
      ¬CpBand 1 3 (cpRun 1 3 1 [true,true])
```


## Lemma 63.1 · Exact balance.

For every integer start and any finite list of flags, the final state plus the discrepancy equals the starting state.

Checked inline · 63. Accounting on every time window · PDF code p. 377 · EPUB c63.xhtml · [X13.cpBalance](X13.lean#L6167)

```lean
theorem cpBalance (a d z : Int) (es : List Bool) :
    cpRun a d z es + cpGap a d es = z
```

- Checked inside [X13.cpBalance / h](X13.lean#L6173) · `:= ih (cpStep a d z e)`
- Checked inside [X13.cpBalance / c](X13.lean#L6175) · `: Int.ofNat (es.length+1) = Int.ofNat es.length + 1`

## Theorem 63.2 · The initial window.

With initial state a, target satisfying zero at most a at most d, and a legal history, the discrepancy is between minus d and d inclusive.

Checked inline · 63. Accounting on every time window · PDF code p. 378 · EPUB c63.xhtml · [X13.cpInitial](X13.lean#L6188)

```lean
theorem cpInitial (a d : Int) (es : List Bool)
    (ha : 0 ≤ a) (hd : a ≤ d) (ok : CpTrace a d a es) :
    -d ≤ cpGap a d es ∧ cpGap a d es ≤ d
```

- Checked inside [X13.cpInitial / m](X13.lean#L6191) · `:= cpBalance a d a es`
- Checked inside [X13.cpInitial / h](X13.lean#L6192) · `:= cpStays a d a es ha hd (by unfold CpBand; omega) ok`

## Exercise 63.3 · Restrict a trace.

Given legality on a prefix concatenated with a window, show that the prefix is legal and that the window is legal starting at the state reached by that prefix.

Checked inline · 63. Accounting on every time window · PDF code p. 379 · EPUB c63.xhtml · [X13.cpCut](X13.lean#L6206)

```lean
theorem cpCut (a d z : Int) (us vs : List Bool)
    (h : CpTrace a d z (us ++ vs)) :
    CpTrace a d z us ∧ CpTrace a d (cpRun a d z us) vs
```


## Exercise 63.4 · A later window.

Starting at a with zero at most a at most d, suppose a prefix and a subsequent window together form a legal history. Prove that the discrepancy on the window alone lies between −2d and 2d.

Checked inline · 63. Accounting on every time window · PDF code p. 380 · EPUB c63.xhtml · [X13.cpWindow](X13.lean#L6224)

```lean
theorem cpWindow (a d : Int) (us vs : List Bool)
    (ha : 0 ≤ a) (hd : a ≤ d) (h : CpTrace a d a (us ++ vs)) :
    -(2*d) ≤ cpGap a d vs ∧ cpGap a d vs ≤ 2*d
```

- Checked inside [X13.cpWindow / u](X13.lean#L6228) · `:= cpStays a d a us ha hd (by unfold CpBand; omega) p`
- Checked inside [X13.cpWindow / v](X13.lean#L6229) · `:= cpStays a d _ vs ha hd u q`
- Checked inside [X13.cpWindow / m](X13.lean#L6230) · `:= cpBalance a d (cpRun a d a us) vs`

## Lemma 64.1 · Extreme ranks cannot break legality.

For positive scale, every state and every supplied rank, the computed miss flag satisfies both extreme-state conditions.

Checked inline · 64. A controller that enforces its own assumptions · PDF code p. 383 · EPUB c64.xhtml · [X13.cpFlagLegal](X13.lean#L6260)

```lean
theorem cpFlagLegal (d z r : Int) (hd : 0 < d) :
    CpLegal d z (cpFlag d z r)
```


## Theorem 64.2 · Certified replay.

For positive d and arbitrary a, state and rank list, the replay produces a legal history with the same length as the rank list.

Checked inline · 64. A controller that enforces its own assumptions · PDF code p. 383 · EPUB c64.xhtml · [X13.cpReplayOk](X13.lean#L6276)

```lean
theorem cpReplayOk (a d z : Int) (rs : List Int) (hd : 0 < d) :
    CpTrace a d z (cpReplay a d z rs) ∧
    (cpReplay a d z rs).length = rs.length
```


## Exercise 64.3 · A feedback guarantee for arbitrary inputs.

Let d be positive and zero at most a at most d. Start at a. Show that d times the replay miss count minus a times the number of input ranks lies between −d and d.

Checked inline · 64. A controller that enforces its own assumptions · PDF code p. 385 · EPUB c64.xhtml · [X13.cpFeedback](X13.lean#L6296)

```lean
theorem cpFeedback (a d : Int) (rs : List Int)
    (hd : 0 < d) (ha : 0 ≤ a) (h : a ≤ d) :
    let z := d * cpCount (cpReplay a d a rs) -
      a * Int.ofNat rs.length
    (-d ≤ z ∧ z ≤ d)
```

- Checked inside [X13.cpFeedback / k](X13.lean#L6302) · `:= cpInitial a d _ ha h e`

## Exercise 64.4 · Constant evidence, different actions.

With a = 1, d = 3 and six true-label ranks all equal to three, compute the flags and the final state starting at one.

Checked inline · 64. A controller that enforces its own assumptions · PDF code p. 385 · EPUB c64.xhtml · [X13.cpConstant](X13.lean#L6314)

```lean
theorem cpConstant :
    let es := cpReplay 1 3 1 [3,3,3,3,3,3]
    es = [false,false,true,false,false,true] ∧
    cpRun 1 3 1 es = 1
```


## Lemma 65.1 · One broken row.

The loss table on the two indices satisfies the pairwise defect condition with zero defect on false and one on true. It fails the nonincreasing row condition.

Checked inline · 65. A sharp defect experiment · PDF code p. 388 · EPUB c65.xhtml · [X13.cpLabDefect](X13.lean#L6347)

```lean
theorem cpLabDefect :
    CpAlmost [false,true] cpLab cpLabD ∧
    ¬CpFalls [false,true] cpLab
```

- Checked inside [X13.cpLabDefect / e](X13.lean#L6355) · `:= h true (by simp) 0 1 (by decide)`

## Theorem 65.2 · The complete charge is spent.

For any positive k, both reserve searches return the prescribed settings, zero for false and one for true. The selected cost is twice k and the defect charge is k, so the cost equals the budget plus the charge.

Checked inline · 65. A sharp defect experiment · PDF code p. 389 · EPUB c65.xhtml · [X13.cpLabSharp](X13.lean#L6368)

```lean
theorem cpLabSharp (k : Nat) (hk : 0 < k) :
    let xs := [false,true]
    let w := fun _ : Bool => k
    (∀ i, cpLabSearch k i = some (cpLabT i)) ∧
    cpDiag xs w cpLab cpLabT = 2*k ∧
    cpCharge xs w cpLabD = k ∧
    cpDiag xs w cpLab cpLabT = k + cpCharge xs w cpLabD
```

- Checked inside [X13.cpLabSharp / e](X13.lean#L6375) · `: ¬ k+k ≤ k`

## Exercise 65.3 · Inspect the unseen charges.

For all natural k show that the full column cost at every natural setting is k. Also verify that the cap one bounds the actual loss on both rows for every setting.

Checked inline · 65. A sharp defect experiment · PDF code p. 390 · EPUB c65.xhtml · [X13.cpLabColumns](X13.lean#L6391)

```lean
theorem cpLabColumns (k t : Nat) :
    cpRisk [false,true] (fun _ => k) cpLab t = k ∧
    ∀ i, cpLab i t ≤ 1
```


## Exercise 65.4 · Remove positivity.

At scale zero compute the two returned settings. Check that the prescribed choice for true now differs from its actual return.

Checked inline · 65. A sharp defect experiment · PDF code p. 391 · EPUB c65.xhtml · [X13.cpLabZero](X13.lean#L6411)

```lean
theorem cpLabZero :
    cpLabSearch 0 false = some 0 ∧ cpLabSearch 0 true = some 0 ∧
    cpLabSearch 0 true ≠ some (cpLabT true)
```
