# F15 · Proof index

All 34 named theorem and lemma bodies below occur in full in both reading editions, in Lean source order. Select a name for the code or the page number for the printed proof. The last column gives the file in the EPUB spine.

Signatures use the local notation and variables of the linked section. The [Lean audit](axioms.txt) records the dependencies of each declaration. Text identity checks do not establish that all informal arguments have been formalized.

| Lean 4 declaration and local hypotheses | PDF | EPUB |
| --- | ---: | --- |
| [History.locus](F15.lean#L32)<br><code>theorem locus (x y : Int) : (x - 2)^2 + y^2 = (x + 2)^2 + y^2 ↔ x = 0</code> | [350](F15.pdf#page=350) | `text/ch002.xhtml` |
| [History.increment](F15.lean#L52)<br><code>theorem increment (x h : Int) : (x+h)^3 - x^3 = h * (3*x^2 + 3*x*h + h^2)</code> | [351](F15.pdf#page=351) | `text/ch003.xhtml` |
| [History.twiceTri](F15.lean#L76)<br><code>theorem twiceTri (n : Nat) : 2 * tri n = n*(n+1)</code> | [352](F15.pdf#page=352) | `text/ch004.xhtml` |
| [History.twoViews](F15.lean#L99)<br><code>theorem twoViews {A B C : Type} (p q : A × B × C) (front : (p.1, p.2.1) = (q.1, q.2.1)) (side : (p.2.1, p.2.2) = (q.2.1, q.2.2)) : p = q</code> | [353](F15.pdf#page=353) | `text/ch005.xhtml` |
| [History.saddle](F15.lean#L122)<br><code>theorem saddle (x y : Int) : let f := fun a b : Int =&gt; a^2 - b^2 f (x+1) y + f (x-1) y + f x (y+1) + f x (y-1) = 4 * f x y</code> | [354](F15.pdf#page=354) | `text/ch006.xhtml` |
| [History.twoStarts](F15.lean#L145)<br><code>theorem twoStarts (event a b : Nat) (ha : a ≤ event) (hb : event &lt; b) : a ≤ event ∧ ¬ b ≤ event</code> | [355](F15.pdf#page=355) | `text/ch007.xhtml` |
| [History.squaresModFour](F15.lean#L166)<br><code>theorem squaresModFour (n : Nat) : n^2 % 4 = 0 ∨ n^2 % 4 = 1 := by have h : n^2 = (n%2)^2 + 4*((n/2)^2 + n/2*(n%2)) := by have e : n = n%2 + 2*(n/2) := by omega conv =&gt; lhs; rw [e] grind rw [h, Nat.add_mul_mod_self_left] have h&#x27; : n%2 = 0 ∨ n%2 = 1</code> | [356](F15.pdf#page=356) | `text/ch008.xhtml` |
| [History.noReducedRoot](F15.lean#L194)<br><code>theorem noReducedRoot (m n : Nat) (reduced : m%2 = 1 ∨ n%2 = 1) : m^2 ≠ 2*n^2 := by intro he have hm := squaresModFour m have hn := squaresModFour n have odd (k : Nat) (hk : k%2 = 1) : k^2%2 = 1</code> | [357](F15.pdf#page=357) | `text/ch009.xhtml` |
| [History.complexNorm](F15.lean#L224)<br><code>theorem complexNorm (a b c d : Int) : (a*c-b*d)^2 + (a*d+b*c)^2 = (a^2+b^2)*(c^2+d^2)</code> | [358](F15.pdf#page=358) | `text/ch010.xhtml` |
| [History.turnsDoNotCommute](F15.lean#L250)<br><code>theorem turnsDoNotCommute : (fun p =&gt; I (J p)) ≠ (fun p =&gt; J (I p))</code> | [359](F15.pdf#page=359) | `text/ch011.xhtml` |
| [History.splitQuadratic](F15.lean#L273)<br><code>theorem splitQuadratic (r s x : Int) : x^2 - (r+s)*x + r*s = (x-r)*(x-s)</code> | [360](F15.pdf#page=360) | `text/ch012.xhtml` |
| [History.inverseUnique](F15.lean#L293)<br><code>theorem inverseUnique {A : Type} (f g h : A → A) (left : ∀ x, g (f x) = x) (right : ∀ x, f (h x) = x) : g = h</code> | [361](F15.pdf#page=361) | `text/ch013.xhtml` |
| [History.shear](F15.lean#L317)<br><code>theorem shear (a b c d t : Int) : (a+t*c)*d - (b+t*d)*c = a*d - b*c</code> | [362](F15.pdf#page=362) | `text/ch014.xhtml` |
| [History.discriminant](F15.lean#L337)<br><code>theorem discriminant (a b c t : Int) : (2*a*t+b)^2 - 4*a*(a*t^2+b*t+c) = b^2 - 4*a*c</code> | [363](F15.pdf#page=363) | `text/ch015.xhtml` |
| [History.recurrence](F15.lean#L366)<br><code>theorem recurrence (n : Nat) : gammaStep (n+2) = (n+1)*gammaStep (n+1)</code> | [364](F15.pdf#page=364) | `text/ch016.xhtml` |
| [History.shifted](F15.lean#L370)<br><code>theorem shifted : gammaStep 3 ≠ fact 3</code> | [364](F15.pdf#page=364) | `text/ch016.xhtml` |
| [History.discreteUniqueness](F15.lean#L388)<br><code>theorem discreteUniqueness (u v : Nat → Int) (init : u 0 = v 0) (law : ∀ n, u (n+1) - u n = v (n+1) - v n) : u = v</code> | [365](F15.pdf#page=365) | `text/ch017.xhtml` |
| [History.remainder](F15.lean#L419)<br><code>theorem remainder (x : Int) (n : Nat) : (1-x)*geo x n = 1-x^n</code> | [366](F15.pdf#page=366) | `text/ch018.xhtml` |
| [History.evenFactors](F15.lean#L443)<br><code>theorem evenFactors (f : Int → Int) (even : ∀ x, f (-x) = f x) : ∃ g : Nat → Int, ∀ x, f x = g x.natAbs</code> | [367](F15.pdf#page=367) | `text/ch019.xhtml` |
| [History.fitTwo](F15.lean#L468)<br><code>theorem fitTwo (a b t : Int) : 2*((a-t)^2+(b-t)^2) = (a-b)^2 + (2*t-a-b)^2</code> | [368](F15.pdf#page=368) | `text/ch020.xhtml` |
| [History.lineCircle](F15.lean#L489)<br><code>theorem lineCircle (t : Int) : (1-t^2)^2 + (2*t)^2 = (1+t^2)^2</code> | [369](F15.pdf#page=369) | `text/ch021.xhtml` |
| [History.projectiveScale](F15.lean#L509)<br><code>theorem projectiveScale (a b c d k : Int) (h : a*d = b*c) : (k*a)*d = (k*b)*c</code> | [370](F15.pdf#page=370) | `text/ch022.xhtml` |
| [History.median](F15.lean#L529)<br><code>theorem median (a b : Int) : (a+b)^2 + (a-b)^2 = 2*(a^2+b^2)</code> | [371](F15.pdf#page=371) | `text/ch023.xhtml` |
| [History.parallelLines](F15.lean#L549)<br><code>theorem parallelLines (b c : Int) : (∀ x : Int, x+b ≠ x+c) ↔ b ≠ c</code> | [372](F15.pdf#page=372) | `text/ch024.xhtml` |
| [History.translateProof](F15.lean#L573)<br><code>theorem translateProof {A B : Type} (f : A → B) (g : B → A) (undo : ∀ a, g (f a) = a) (P : A → Prop) (h : ∀ b, P (g b)) : ∀ a, P a</code> | [373](F15.pdf#page=373) | `text/ch025.xhtml` |
| [History.regroup](F15.lean#L596)<br><code>theorem regroup (a b c : Nat) : (a+b)+c = a+(b+c)</code> | [374](F15.pdf#page=374) | `text/ch026.xhtml` |
| [History.taxicab](F15.lean#L617)<br><code>theorem taxicab : ∃ p q : Nat × Nat, p ≠ q ∧ p.1+p.2 = 1 ∧ q.1+q.2 = 1 ∧ p.1 ≤ 1 ∧ p.2 ≤ 1 ∧ q.1 ≤ 1 ∧ q.2 ≤ 1</code> | [375](F15.pdf#page=375) | `text/ch027.xhtml` |
| [History.finiteEvidence](F15.lean#L638)<br><code>theorem finiteEvidence (N : Nat) : ∃ f g : Nat → Nat, (∀ n, n ≤ N → f n = g n) ∧ f (N+1) ≠ g (N+1)</code> | [376](F15.pdf#page=376) | `text/ch028.xhtml` |
| [History.naturality](F15.lean#L661)<br><code>theorem naturality {A B : Type} (f : A → B) (s : A → A) (t : B → B) (h : ∀ x, f (s x) = t (f x)) (x : A) : f (s (s x)) = t (t (f x))</code> | [377](F15.pdf#page=377) | `text/ch029.xhtml` |
| [History.checkCandidate](F15.lean#L682)<br><code>theorem checkCandidate (a b c : Int) : (a+b+c)^3 - a^3 - b^3 - c^3 = 3*(a+b)*(b+c)*(c+a)</code> | [378](F15.pdf#page=378) | `text/ch030.xhtml` |
| [History.diagonal](F15.lean#L703)<br><code>theorem diagonal {A : Type} (list : A → A → Prop) : ¬ (∀ p : A → Prop, ∃ i, list i = p)</code> | [379](F15.pdf#page=379) | `text/ch031.xhtml` |
| [History.noWitness](F15.lean#L727)<br><code>theorem noWitness : ¬ ∃ a b : Int, 6*a + 10*b = 7</code> | [380](F15.pdf#page=380) | `text/ch032.xhtml` |
| [History.positiveForm](F15.lean#L748)<br><code>theorem positiveForm (x y : Int) : 0 ≤ x^2 + 2*x*y + 2*y^2 := by have h : x^2 + 2*x*y + 2*y^2 = (x+y)^2 + y^2 := by grind rw [h] have sq (a : Int) : a^2 = a*a := by grind rw [sq, sq] have nn (z : Int) : 0 ≤ z*z</code> | [381](F15.pdf#page=381) | `text/ch033.xhtml` |
| [History.boundary](F15.lean#L777)<br><code>theorem boundary (a b u v : Int) (hu : 2*u = a+v) (hv : 2*v = u+b) : 3*u = 2*a+b ∧ 3*v = a+2*b</code> | [382](F15.pdf#page=382) | `text/ch034.xhtml` |
