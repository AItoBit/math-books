import Std

set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true

/-!
# Algorithmic Randomness

The first twenty tosses of a coin come up heads. The next twenty spell
out an intricate pattern you have never seen before. Someone objects that
each particular string of twenty tosses has the same probability. Why
should either observation surprise us more than the other?

The objection is mathematically correct. The choice of the event is where
the work lies. An observer could announce in advance that the alarm will
sound if the next twenty tosses are all heads. After seeing the tosses the
observer could instead invent an alarm for that very string. Both alarms
select one outcome. Only the first competed against uncertainty.

We will learn to charge for predictions. First we count the outcomes that
can trigger a collection of alarms. We then let a gambler reinvest winnings
and count all the histories on which a fortune ever reaches a target.
Finally we ask how a rule for producing alarms can be specified effectively.

The mathematics begins with whole numbers and finite binary trees. A
reader who knows induction can start here. Each chapter gives the ordinary
proof before the formal argument. The Lean code uses natural numbers even
for the probability bounds. Clearing the denominators keeps every comparison
exact.
-/

namespace F21

/-!
## 1. Paying for an alarm

A binary word is a finite string of zeros and ones. The empty word has
length zero. A word u is a prefix of v when appending some word to u
produces v. A cylinder consists of all infinite binary sequences beginning
with a fixed word. We write C(u) informally for the cylinder of u.

At a horizon of h tosses there are 2 to the power h outcomes. They have
equal probability for independent fair tosses. If a specified prefix has
length d at most h, the remaining h minus d bits can be chosen freely.
This gives 2 to the power h minus d completions, where the whole difference
is the exponent. The fraction is 1 divided by 2 to the power d. Further
tosses do not change it.

Here is a first attempt at three alarms. Use 0, 00 and 11. The first two
can sound on the same history. Adding their probabilities to that of the
third gives one, even though a sequence beginning with 10 sounds none of
them. The union has probability three quarters. The issue is overlap.

### A tree that records the first alarm

A set of words is prefix-free if no member is a proper prefix of another.
We can describe a finite prefix-free set by a tree with three kinds of
nodes. A quiet node has no alarm anywhere below it. A stop node sounds
immediately. A fork sends bit zero to the left and bit one to the right.
The absence of descendants below a stop enforces the prefix condition.

For example, the words 0 and 11 form a fork. Its left child stops and its
right child forks into a quiet child and a stop. After three tosses the
left stop accounts for four histories and the right stop for two. The
six histories are disjoint.

The function hits counts histories of length h that encounter a stop
by time h. A stop at the root accepts every history, including the empty
one at time zero. A fork at time zero accepts nothing, since the first
bit has not yet arrived.
-/

inductive Alarm where
  | quiet
  | stop
  | fork (left right : Alarm)

open Alarm

def hits : Alarm → Nat → Nat
  | quiet, _ => 0
  | stop, h => 2 ^ h
  | fork _ _, 0 => 0
  | fork l r, h+1 => hits l h + hits r h

def exampleTree := fork stop (fork quiet stop)

theorem six_histories : hits exampleTree 3 = 6 := by decide

/-!
### Proposition 1.1. The capacity bound

At horizon h every alarm accepts at most 2 to the power h histories.

Proof. Work up the tree. A quiet node contributes zero and a stop
contributes the full capacity. A fork accepts nothing at time zero. If
the horizon is h plus one, split according to the first toss. Each of the
two subtrees has at most 2 to the power h accepted suffixes. Adding them
gives at most twice that number, which is the capacity at the parent.
The two cases for the first toss are disjoint even if the subtrees are
identical.
-/

theorem capacity (t : Alarm) (h : Nat) : hits t h ≤ 2 ^ h := by
  induction t generalizing h with
  | quiet => exact Nat.zero_le _
  | stop => exact Nat.le_refl _
  | fork l r il ir =>
    cases h with
    | zero => exact Nat.zero_le _
    | succ h =>
      rw [hits, Nat.pow_succ]
      have a := il h
      have b := ir h
      omega

/-!
### Theorem 1.2. The finite Kraft inequality

To charge for each word separately, define its cost at horizon h to be
the number of extensions to length h. We require h to be at least the
height of the tree. Height is the greatest number of forks along a path.
It can exceed the length of every alarm word if there is a long quiet
branch.

Collect the lengths of the stop words, retaining repetitions. In a fork,
each subtree contributes its lengths increased by one. Charge a list by
adding the cost of every entry. The theorem says that the sum of the
charges is exactly the number of accepted histories and hence is at most
the capacity. Dividing by the capacity gives the usual bound on the sum
of reciprocal powers of two.

Proof. Charging two concatenated lists gives the sum of their charges,
by induction on the first list. Increasing every length and the horizon
by one keeps each difference unchanged, so it keeps the charge unchanged.
At a fork, use the first observation to split the bill and the second
to remove the first bit from both lists. The height assumption leaves
enough horizon for both smaller trees. Induction therefore identifies the
two bills with the two hit counts. At a quiet node both quantities vanish.
At a stop both are the whole capacity. Apply Proposition 1.1 to finish.

The height condition protects against a subtle misuse of natural-number
subtraction. If the horizon is too small, a longer word must be excluded.
Subtracting its length in natural numbers would give exponent zero and
charge one for an alarm that cannot have sounded.
-/

def height : Alarm → Nat
  | quiet | stop => 0
  | fork l r => max (height l) (height r) + 1

def lengths : Alarm → List Nat
  | quiet => []
  | stop => [0]
  | fork l r => (lengths l ++ lengths r).map Nat.succ

def bill (h : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => 2 ^ (h - d) + bill h ds

theorem bill_append (h : Nat) (u v : List Nat) :
    bill h (u ++ v) = bill h u + bill h v := by
  induction u with
  | nil => simp [bill]
  | cons _ _ ih => simp [bill, ih, Nat.add_assoc]

theorem bill_shift (h : Nat) (u : List Nat) :
    bill (h+1) (u.map Nat.succ) = bill h u := by
  induction u with
  | nil => rfl
  | cons _ _ ih => simp [bill, ih]

theorem accounting (t : Alarm) (h : Nat) (deep : height t ≤ h) :
    bill h (lengths t) = hits t h := by
  induction t generalizing h with
  | quiet => rfl
  | stop => simp [lengths, bill, hits]
  | fork l r il ir =>
    simp only [height] at deep
    cases h with
    | zero => omega
    | succ h =>
      rw [lengths, bill_shift, bill_append, hits]
      rw [il h (by omega), ir h (by omega)]

theorem finite_kraft (t : Alarm) (h : Nat) (deep : height t ≤ h) :
    bill h (lengths t) ≤ 2 ^ h := by
  rw [accounting t h deep]
  exact capacity t h

/-!
### Exercise 1.3. Saturation and a trap

Compute the bill for the words 0, 10 and 11 at horizon four. Could
another word be added while keeping the set prefix-free? What goes wrong
if we try to test the single word 00 at horizon one?

Hint. Follow the first bit, then consider only the right half of the tree.

Solution. The three words take eight, four and four places. Every word
of length at least two begins with one of them. The empty word and each
one-bit word are comparable with at least one of the three. Hence nothing
can be added. For the word 00, the height is two. At time one the hit
count is zero, but the unguarded bill returns one. The following checks
record both calculations.
-/

theorem full_example : bill 4 (lengths (fork stop (fork stop stop))) = 16 :=
  by decide

theorem early_bill :
    let t := fork (fork stop quiet) quiet
    hits t 1 = 0 ∧ bill 1 (lengths t) = 1 := by decide

/-!
## 2. Predictions chosen in advance

Suppose a forecaster supplies a stream p of guesses, one bit for each
time starting at zero. The forecaster wins at level n if the first n
guesses all agree with the data. This is a sequence of progressively
harder tests of a single prediction. At level zero everyone wins. At
level one half of the histories survive. At level two only one quarter
survives.

To build the alarm for the first n predictions, start with a stop.
When another prediction is required, fork according to the first bit.
The wrong branch is quiet. On the correct branch ask for the remaining
predictions. In Lean false denotes zero and true denotes one. The function
tail moves time zero to the old time one.
-/

abbrev Stream := Nat → Bool

def tail (p : Stream) : Stream := fun i => p (i+1)

def predict (p : Stream) : Nat → Alarm
  | 0 => stop
  | n+1 => if p 0 then fork quiet (predict (tail p) n)
           else fork (predict (tail p) n) quiet

def rings : Alarm → Stream → Prop
  | quiet, _ => False
  | stop, _ => True
  | fork l r, x => if x 0 then rings r (tail x) else rings l (tail x)

/-!
### Lemma 2.1. Who is caught?

The alarm at level n rings on a stream x exactly when x and p agree
at every position below n.

Proof. At zero the alarm rings and the agreement condition is empty. For
one more step, compare the leading bits. If they differ, the alarm goes
to a quiet branch and the agreement condition fails at zero. If they
agree, the induction hypothesis on the two tails gives precisely the
remaining comparisons. Combining the comparison at zero with those at
successors proves the result.
-/

theorem first_step (p x : Stream) (n : Nat) :
    rings (predict p (n+1)) x ↔
      x 0 = p 0 ∧ rings (predict (tail p) n) (tail x) := by
  cases hp : p 0 <;> cases hx : x 0 <;> simp [predict, rings, hp, hx]

theorem correct_bits (p x : Stream) (n : Nat) :
    rings (predict p n) x ↔ ∀ i, i < n → x i = p i := by
  induction n generalizing p x with
  | zero => simp [predict, rings]
  | succ n ih =>
    rw [first_step, ih]
    constructor
    · rintro ⟨e, later⟩ i hi
      cases i with
      | zero => exact e
      | succ j => exact later j (by omega)
    · intro all
      exact ⟨all 0 (by omega), fun i hi => all (i+1) (by omega)⟩

/-!
### Theorem 2.2. Exact cost and the unique exception

At horizon n plus k the alarm for n predictions catches exactly 2 to
the power k histories. The first n bits are prescribed and every one
of the remaining k bits is free. Formally, the induction step discards
a quiet branch and reduces both the number of predictions and the horizon
by one. The resulting fraction is exactly one divided by 2 to the power n.

A stream triggers every alarm, meaning that the alarm rings
every time, exactly when it equals the forecast. Indeed, for any given
index i use the agreement at level i plus one. Conversely, equality makes
every finite comparison true. We say a stream is caught by the test if
it lies in every alarm event. This avoids confusing an observer's winning
prediction with a sequence passing a randomness test.
-/

theorem prediction_count (p : Stream) (n k : Nat) :
    hits (predict p n) (n+k) = 2 ^ k := by
  induction n generalizing p with
  | zero => simp [predict, hits]
  | succ n ih =>
    rw [Nat.succ_add]
    cases hp : p 0 <;> simp [predict, hp, hits, ih]

theorem prediction_budget (p : Stream) (n k : Nat) :
    2 ^ n * hits (predict p n) (n+k) = 2 ^ (n+k) := by
  rw [prediction_count, Nat.pow_add]

theorem caught_iff (p x : Stream) :
    (∀ n, rings (predict p n) x) ↔ x = p := by
  constructor
  · intro h
    funext i
    exact (correct_bits p x (i+1)).mp (h (i+1)) i (by omega)
  · rintro rfl n
    exact (correct_bits _ _ n).mpr (fun _ _ => rfl)

/-!
### Exercise 2.3. Why computation matters

Let an observer choose an arbitrary forecast after seeing the whole
sequence. Is any sequence safe from all such tests? Which restriction
should we impose?

Solution. For a given x take p equal to x. The budget proved above is
still correct and x is caught. The Lean result below quantifies over
all streams and records this failure. A probability bound alone cannot
distinguish algorithmic randomness.

A Martin-Löf test is a sequence of effectively open events with measure
at level n at most one divided by 2 to the power n. Effectively open means
that an algorithm lists finite words whose cylinders have the given union.
One algorithm, given n, must perform this enumeration for level n.
A Martin-Löf random stream escapes at least one level of each such test.

If p is computable, an algorithm given n computes its first n bits and
lists that single word. It gives a valid test by Theorem 2.2 and catches
p. Thus a computable stream cannot be Martin-Löf random. The construction
using an arbitrary observed x need not give an algorithm. The formal
development to this point proves the combinatorial statements, with
no representation of programs or effective enumeration assumed.
-/

theorem retrospective (x : Stream) :
    ∃ p : Stream, ∀ n, rings (predict p n) x :=
  ⟨x, (caught_iff x x).mpr rfl⟩

/-!
## 3. A gambler who can stop

The forecaster in Chapter 2 had to keep every prediction correct. A
gambler may lose a little now and recover later. Worse for our counting
argument, the gambler might decide when to quit by observing the past.
An estimate on the final fortune need not control the maximum fortune
reached along the way.

Consider a player with one unit who always bets the whole fortune on
zero. After two zeros the fortune is four. A subsequent one wipes it out.
At time three only one of eight histories still has at least four units.
Yet two histories reached four at some time up to time three. We want the
second count.

### A finite fair game

Write the current capital at each vertex of a binary tree. A leaf locks
in its capital for all future tosses. A play node gives the capital now
and the two games to be played next. All capital is nonnegative and
integral. The fairness condition is that the two child capitals sum to
twice the parent capital. Thus the average after the next fair toss is
exactly the present amount.

Scaling every label by a common denominator includes strategies using
rational amounts on a finite tree. We use integer labels from the start.
The recursion ever records whether the target was reached at any point
through the horizon. On reaching the target we count every continuation
immediately, regardless of what happens afterwards.
-/

inductive Game where
  | bank (money : Nat)
  | play (money : Nat) (left right : Game)

open Game

def capital : Game → Nat
  | bank c | play c _ _ => c

def fair : Game → Prop
  | bank _ => True
  | play c l r =>
    capital l + capital r = 2 * c ∧ fair l ∧ fair r

def ever (a : Nat) : Game → Nat → Nat
  | bank c, h => if a ≤ c then 2 ^ h else 0
  | play c _ _, 0 => if a ≤ c then 1 else 0
  | play c l r, h+1 =>
    if a ≤ c then 2 ^ (h+1) else ever a l h + ever a r h

/-!
### Theorem 3.1. A finite maximal inequality

Let c be the initial capital, a the target and h the horizon. In any
fair game the number of histories reaching the target, multiplied by a,
is at most c times 2 to the power h. When a is positive, division bounds
the probability of ever reaching a by c divided by a.

Proof. If the player starts at or above the target, even counting all
histories respects the inequality. Below target a banked game cannot
succeed, and neither can a game with no tosses left. Otherwise split
at the next bit. By induction, multiplying the first child's count by
a costs at most its capital times the number of remaining suffixes.
The identical bound holds for the other child. Add the bills. Both have
the same number of suffixes, and the two capitals sum to twice the initial
capital. This is exactly the required budget.

The proof never divided by a. At a equal to zero the integer inequality
is still true, while its usual probability interpretation as a quotient
would be meaningless. At no point do we assume that the gambler fixed
a stopping time in advance.
-/

theorem maximal_bound (g : Game) (ok : fair g) (a h : Nat) :
    a * ever a g h ≤ capital g * 2 ^ h := by
  induction g generalizing h with
  | bank c =>
    rw [ever, capital]
    split
    · exact Nat.mul_le_mul_right _ (by assumption)
    · simp
  | play c l r il ir =>
    obtain ⟨balance, fl, fr⟩ := ok
    rw [capital]
    cases h with
    | zero =>
      rw [ever]
      split <;> simp_all only [Nat.pow_zero, Nat.mul_one, Nat.mul_zero,
        Nat.zero_le]
    | succ h =>
      rw [ever]
      split
      · exact Nat.mul_le_mul_right _ (by assumption)
      · rw [Nat.mul_add]
        apply Nat.le_trans (Nat.add_le_add (il fl h) (ir fr h))
        rw [← Nat.add_mul, balance, Nat.pow_succ, Nat.mul_comm 2 c,
          Nat.mul_assoc, Nat.mul_comm 2 (2 ^ h)]
        exact Nat.le_refl _

/-!
### Exercise 3.2. Can the constant be improved?

Build a game that attains the bound for a target of eight and a starting
capital of one, at horizon six. How many histories reach the target?

Hint. Winning three consecutive all-or-nothing bets suffices. After that
the player can simply keep the money.

Solution. Put the entire fortune on zero for three plays. A one moves to
a bank with zero. After three zeros bank eight. The three remaining tosses
can be anything, so eight histories qualify out of sixty-four. Multiplying
the count by the target gives sixty-four, equal to the initial capital
times the total number of histories. The constant one is sharp.

More generally, the game below is fair for any number of rounds and any
starting capital. At a play node the two children have twice the capital
and zero, respectively. The surviving branch is fair by induction, and
each bank is fair by definition.
-/

def stakeAll (c : Nat) : Nat → Game
  | 0 => bank c
  | n+1 => play c (stakeAll (2*c) n) (bank 0)

theorem opening (c n : Nat) : capital (stakeAll c n) = c := by
  cases n <;> rfl

theorem stake_fair (c n : Nat) : fair (stakeAll c n) := by
  induction n generalizing c with
  | zero => trivial
  | succ n ih =>
    rw [stakeAll, fair, opening, capital]
    exact ⟨rfl, ih _, trivial⟩

theorem sharp_eight :
    ever 8 (stakeAll 1 3) 6 = 8 ∧
    8 * ever 8 (stakeAll 1 3) 6 = capital (stakeAll 1 3) * 2 ^ 6 :=
  by decide

/-!
## 4. Two descriptions of the same rare event

We have charged for prefixes and for first crossings. There is a direct
translation. Starting from a game, build an alarm that stops as soon as
the current capital reaches a. If the player has already banked less
than a, use a quiet node. At a live node below target, fork and continue
the construction on each child.

### Proposition 4.1. First crossings form a prefix-free code

The resulting alarm has the same hit count as the game for every horizon.
In particular the first-crossing words are prefix-free, since they occur
only at stop nodes.

Proof. For a bank the two rules look at the same comparison and return
the same constant or zero. For a play node at or above target both rules
count all continuations. At a play node below target and horizon zero
neither rule counts anything. With time remaining, add the two inductive
equalities. No fairness assumption is used. Fairness is needed only to
bound the size of the event once we have identified it.
-/

def crossings (a : Nat) : Game → Alarm
  | bank c => if a ≤ c then stop else quiet
  | play c l r =>
    if a ≤ c then stop else fork (crossings a l) (crossings a r)

theorem same_count (a : Nat) (g : Game) (h : Nat) :
    hits (crossings a g) h = ever a g h := by
  induction g generalizing h with
  | bank c =>
    by_cases e : a ≤ c <;> simp [crossings, e, hits, ever]
  | play c l r il ir =>
    cases h <;> by_cases e : a ≤ c <;>
      simp [crossings, e, hits, ever, il, ir]

/-!
### Corollary 4.2. A test budget from a fair game

Start a fair game with one unit. Fix a natural number n and sound the
alarm on first attaining at least 2 to the power n units. Its hit count
at any horizon, multiplied by 2 to the power n, is at most the number
of histories. Thus the chance of reaching that capital is at most one
part in 2 to the power n. Substitute the count identity into Theorem 3.1
and use the starting capital.

For a horizon deep enough to include every first-crossing word, replacing
the hit count by the bill is also valid by Theorem 1.2. This gives a
weighted bound on the actual code lengths. For n equal to five the total
Kraft weight of those words is at most one thirty-second.
-/

theorem crossing_budget (g : Game) (ok : fair g) (unit : capital g = 1)
    (n h : Nat) :
    2 ^ n * hits (crossings (2 ^ n) g) h ≤ 2 ^ h := by
  rw [same_count]
  have bound := maximal_bound g ok (2 ^ n) h
  rw [unit, Nat.one_mul] at bound
  exact bound

theorem crossing_bill (g : Game) (ok : fair g) (unit : capital g = 1)
    (n h : Nat) (deep : height (crossings (2 ^ n) g) ≤ h) :
    2 ^ n * bill h (lengths (crossings (2 ^ n) g)) ≤ 2 ^ h := by
  rw [accounting _ _ deep]
  exact crossing_budget g ok unit n h

/-!
### Workshop 4.3. Reverse the construction

Given an alarm tree t and a horizon h, can we buy one unit of payoff on
each accepted length-h history at its fair price? Construct a game with
starting capital equal to the hit count, paying 2 to the power h on every
accepted history and zero on the others. Dividing every stake by 2 to
the power h will then give the requested price.

Hint. At a fork each child has half as many suffixes as the parent has
histories. Think carefully about the units in which each child's profit
is expressed.

Solution. At a stop bank the full prize, and at a quiet node bank zero.
At a fork with no tosses left bank zero. For a fork with time remaining
take the games recursively constructed on both suffix trees, doubling
their stakes to keep the same terminal prize. The current price is the
sum of the two suffix hit counts. Their doubled prices therefore sum
to twice today's price. This is exactly fairness.

For the formal argument we allow a scale factor q at the outset. We
prove the initial price, fairness and payoff assertions separately. The
function paid follows one stream through the game. The predicate seen
checks that this particular stream meets a stop by the given horizon.
It is essential here to bound the time of the alarm.
-/

def buy (q : Nat) : Alarm → Nat → Game
  | quiet, _ => bank 0
  | stop, h => bank (q * 2 ^ h)
  | fork _ _, 0 => bank 0
  | fork l r, h+1 =>
    play (q * (hits l h + hits r h)) (buy (2*q) l h) (buy (2*q) r h)

def paid : Game → Stream → Nat
  | bank c, _ => c
  | play _ l r, x => if x 0 then paid r (tail x) else paid l (tail x)

def seen : Alarm → Nat → Stream → Bool
  | quiet, _, _ => false
  | stop, _, _ => true
  | fork _ _, 0, _ => false
  | fork l r, h+1, x =>
    if x 0 then seen r h (tail x) else seen l h (tail x)

theorem price (q : Nat) (t : Alarm) (h : Nat) :
    capital (buy q t h) = q * hits t h := by
  cases t <;> cases h <;> simp [buy, capital, hits]

theorem fair_price (q : Nat) (t : Alarm) (h : Nat) : fair (buy q t h) := by
  induction t generalizing h q with
  | quiet => simp [buy, fair]
  | stop => simp [buy, fair]
  | fork l r il ir =>
    cases h with
    | zero => simp [buy, fair]
    | succ h =>
      rw [buy, fair, price, price]
      refine ⟨?_, il _ _, ir _ _⟩
      rw [← Nat.mul_add, Nat.mul_assoc]

theorem payoff (q : Nat) (t : Alarm) (h : Nat) (x : Stream) :
    paid (buy q t h) x = if seen t h x then q * 2 ^ h else 0 := by
  induction t generalizing h q x with
  | quiet => simp [buy, paid, seen]
  | stop => simp [buy, paid, seen]
  | fork l r il ir =>
    cases h with
    | zero => simp [buy, paid, seen]
    | succ h =>
      have e : 2*q * 2^h = q * 2^(h+1) := by
        rw [Nat.pow_succ, Nat.mul_comm 2 q, Nat.mul_assoc,
          Nat.mul_comm 2 (2 ^ h)]
      cases hx : x 0 <;> simp [buy, paid, seen, hx, il, ir, e]

/-!
### What remains at infinity

An infinite strategy need not ever settle into a bank. To use these
finite games, cut the strategy at a fixed depth and bank every fortune
there. For each depth we get the same probability bound on first
crossings. The crossing events increase with the depth. For a countably
additive probability, their union has the limiting probability because
it is the disjoint union of the successive new pieces. This explains why
the bound persists. Establishing effective enumerability of the winning
prefixes requires a separate description of the strategy.

The formal results here concern finite games, prefix codes, streams and
their exact integer budgets. No equivalence of randomness notions has
been assumed. For the wider setting see Laurent Bienvenu, Peter Gács,
Mathieu Hoyrup, Cristóbal Rojas and Alexander Shen, Algorithmic tests
and randomness with respect to a class of measures, arXiv 1103.1529.
-/

end F21
