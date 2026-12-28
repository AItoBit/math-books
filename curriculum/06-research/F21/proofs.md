# F21 · Proof index

All 24 named theorem and lemma bodies below occur in full in both reading editions, in Lean source order. Select a name for the code or the page number for the printed proof. The last column gives the file in the EPUB spine.

Signatures use the local notation and variables of the linked section. The [Lean audit](axioms.txt) records the dependencies of each declaration. Text identity checks do not establish that all informal arguments have been formalized.

| Lean 4 declaration and local hypotheses | PDF | EPUB |
| --- | ---: | --- |
| [F21.six_histories](F21.lean#L89)<br><code>theorem six_histories : hits exampleTree 3 = 6</code> | [5](F21.pdf#page=5) | `r1.xhtml` |
| [F21.capacity](F21.lean#L105)<br><code>theorem capacity (t : Alarm) (h : Nat) : hits t h ≤ 2 ^ h</code> | [5](F21.pdf#page=5) | `r1.xhtml` |
| [F21.bill_append](F21.lean#L162)<br><code>theorem bill_append (h : Nat) (u v : List Nat) : bill h (u ++ v) = bill h u + bill h v</code> | [7](F21.pdf#page=7) | `r1.xhtml` |
| [F21.bill_shift](F21.lean#L168)<br><code>theorem bill_shift (h : Nat) (u : List Nat) : bill (h+1) (u.map Nat.succ) = bill h u</code> | [7](F21.pdf#page=7) | `r1.xhtml` |
| [F21.accounting](F21.lean#L174)<br><code>theorem accounting (t : Alarm) (h : Nat) (deep : height t ≤ h) : bill h (lengths t) = hits t h</code> | [7](F21.pdf#page=7) | `r1.xhtml` |
| [F21.finite_kraft](F21.lean#L187)<br><code>theorem finite_kraft (t : Alarm) (h : Nat) (deep : height t ≤ h) : bill h (lengths t) ≤ 2 ^ h</code> | [7](F21.pdf#page=7) | `r1.xhtml` |
| [F21.full_example](F21.lean#L209)<br><code>theorem full_example : bill 4 (lengths (fork stop (fork stop stop))) = 16</code> | [8](F21.pdf#page=8) | `r1.xhtml` |
| [F21.early_bill](F21.lean#L212)<br><code>theorem early_bill : let t := fork (fork stop quiet) quiet hits t 1 = 0 ∧ bill 1 (lengths t) = 1</code> | [8](F21.pdf#page=8) | `r1.xhtml` |
| [F21.first_step](F21.lean#L261)<br><code>theorem first_step (p x : Stream) (n : Nat) : rings (predict p (n+1)) x ↔ x 0 = p 0 ∧ rings (predict (tail p) n) (tail x)</code> | [9](F21.pdf#page=9) | `r2.xhtml` |
| [F21.correct_bits](F21.lean#L266)<br><code>theorem correct_bits (p x : Stream) (n : Nat) : rings (predict p n) x ↔ ∀ i, i &lt; n → x i = p i</code> | [9](F21.pdf#page=9) | `r2.xhtml` |
| [F21.prediction_count](F21.lean#L297)<br><code>theorem prediction_count (p : Stream) (n k : Nat) : hits (predict p n) (n+k) = 2 ^ k</code> | [10](F21.pdf#page=10) | `r2.xhtml` |
| [F21.prediction_budget](F21.lean#L305)<br><code>theorem prediction_budget (p : Stream) (n k : Nat) : 2 ^ n * hits (predict p n) (n+k) = 2 ^ (n+k)</code> | [10](F21.pdf#page=10) | `r2.xhtml` |
| [F21.caught_iff](F21.lean#L309)<br><code>theorem caught_iff (p x : Stream) : (∀ n, rings (predict p n) x) ↔ x = p</code> | [10](F21.pdf#page=10) | `r2.xhtml` |
| [F21.retrospective](F21.lean#L344)<br><code>theorem retrospective (x : Stream) : ∃ p : Stream, ∀ n, rings (predict p n) x</code> | [11](F21.pdf#page=11) | `r2.xhtml` |
| [F21.maximal_bound](F21.lean#L422)<br><code>theorem maximal_bound (g : Game) (ok : fair g) (a h : Nat) : a * ever a g h ≤ capital g * 2 ^ h</code> | [13](F21.pdf#page=13) | `r3.xhtml` |
| [F21.opening](F21.lean#L473)<br><code>theorem opening (c n : Nat) : capital (stakeAll c n) = c</code> | [14](F21.pdf#page=14) | `r3.xhtml` |
| [F21.stake_fair](F21.lean#L476)<br><code>theorem stake_fair (c n : Nat) : fair (stakeAll c n)</code> | [14](F21.pdf#page=14) | `r3.xhtml` |
| [F21.sharp_eight](F21.lean#L483)<br><code>theorem sharp_eight : ever 8 (stakeAll 1 3) 6 = 8 ∧ 8 * ever 8 (stakeAll 1 3) 6 = capital (stakeAll 1 3) * 2 ^ 6</code> | [14](F21.pdf#page=14) | `r3.xhtml` |
| [F21.same_count](F21.lean#L516)<br><code>theorem same_count (a : Nat) (g : Game) (h : Nat) : hits (crossings a g) h = ever a g h</code> | [15](F21.pdf#page=15) | `r4.xhtml` |
| [F21.crossing_budget](F21.lean#L541)<br><code>theorem crossing_budget (g : Game) (ok : fair g) (unit : capital g = 1) (n h : Nat) : 2 ^ n * hits (crossings (2 ^ n) g) h ≤ 2 ^ h</code> | [15](F21.pdf#page=15) | `r4.xhtml` |
| [F21.crossing_bill](F21.lean#L549)<br><code>theorem crossing_bill (g : Game) (ok : fair g) (unit : capital g = 1) (n h : Nat) (deep : height (crossings (2 ^ n) g) ≤ h) : 2 ^ n * bill h (lengths (crossings (2 ^ n) g)) ≤ 2 ^ h</code> | [15](F21.pdf#page=15) | `r4.xhtml` |
| [F21.price](F21.lean#L600)<br><code>theorem price (q : Nat) (t : Alarm) (h : Nat) : capital (buy q t h) = q * hits t h</code> | [17](F21.pdf#page=17) | `r4.xhtml` |
| [F21.fair_price](F21.lean#L604)<br><code>theorem fair_price (q : Nat) (t : Alarm) (h : Nat) : fair (buy q t h)</code> | [17](F21.pdf#page=17) | `r4.xhtml` |
| [F21.payoff](F21.lean#L616)<br><code>theorem payoff (q : Nat) (t : Alarm) (h : Nat) (x : Stream) : paid (buy q t h) x = if seen t h x then q * 2 ^ h else 0 := by induction t generalizing h q x with &#124; quiet =&gt; simp [buy, paid, seen] &#124; stop =&gt; simp [buy, paid, seen] &#124; fork l r il ir =&gt; cases h with &#124; zero =&gt; simp [buy, paid, seen] &#124; succ h =&gt; have e : 2*q * 2^h = q * 2^(h+1)</code> | [17](F21.pdf#page=17) | `r4.xhtml` |
