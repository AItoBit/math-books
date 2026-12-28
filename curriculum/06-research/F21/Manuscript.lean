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
## How to use this book

The catalog prerequisites are F5, Computability, and P3, Probability
Theory. We use algorithms that may run forever, enumerations by finite
stages, simulations with an oracle, elementary integration and countable
additivity. A set is computably enumerable, or c.e., when an algorithm
lists its members, with repetitions allowed. In particular, waiting for
membership to be confirmed is meaningful even when waiting for its
denial would never finish.

Our central object is one infinite binary sequence X. The notation
X restricted to n means its first n bits, at positions zero through
n minus one. A word u has length |u| and cylinder C(u). Write μ for
fair-coin probability. Logs are to base two unless a base is specified.
The letters C and K without a word in cylinder notation will also
denote plain and prefix-free complexity. The argument will always make
the object being measured explicit.

Three paths through the course lead to the same question. For a
probability seminar start with Chapters 1 through 12 and return to
Chapters 21 to 23. For a computability seminar follow 1, 2, 5 through
9 and 13 through 21. For a reading course in information content add
Chapters 24 through 26. On a first reading, work each problem on paper
before comparing the proof below it. On a second reading, ask which
specific assertion is the conclusion of the Lean declaration.

### The difference between a proof and a model

For integer inequalities and finite trees the formal results often
express the entire assertion. Elsewhere we isolate a theorem about a
specified family of predicates, lists or functions. The code then
checks an implication under its displayed hypotheses. The mathematical
argument must still verify those hypotheses for the particular measures,
programs or oracles being studied. In particular an arbitrary function
in Lean does not thereby come equipped with an algorithm.

At the end of the course the reader should be able to construct a
test from an event enumeration, explain why a universal test needs
a budget check, translate compression into exceptional probability
and use a relative test to detect dependence between two sequences.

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

Level 2. Compute the bill for the words 0, 10 and 11 at horizon four. Could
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

Level 2. Let an observer choose an arbitrary forecast after seeing the whole
sequence. Is any sequence safe from all such tests? Which restriction
should we impose?

Hint. Exchange the order of choosing the stream and choosing its forecast.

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

Level 3. Build a game that attains the bound for a target of eight and a starting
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

Level 4. Given an alarm tree t and a horizon h, can we buy one unit of payoff on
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
been assumed.
-/

/-!
## 5. Combining evidence without paying twice

An instrument reports 010, then 01, then 010 again. If each
message means that the observed sequence starts with the indicated
bits, the final event is just C(01). The first report was useful
when it arrived. The last report added nothing. Can one maintain
the exact probability of an event as such reports arrive in any
order?

### Definition 5.1. Joining two alarms

A join of two alarm trees should ring if either tree rings. A stop
in either position makes the result a stop. A quiet tree contributes
nothing. When both roots fork, pair the two left children and pair
the two right children. Joining these pairs recursively gives a tree
which tests both rules on the same data.

One decision in this definition concerns timing. A tree with a stop
on each child recognizes every infinite sequence, yet needs a bit
before it reports success. We retain that fork. The construction
preserves actual detection by a given deadline.
-/

def joinAlarm : Alarm → Alarm → Alarm
  | quiet, b => b
  | stop, _ => stop
  | fork l r, quiet => fork l r
  | fork _ _, stop => stop
  | fork l r, fork s t => fork (joinAlarm l s) (joinAlarm r t)

/-!
### Theorem 5.2. Exact union and subadditivity

The joined alarm rings on precisely the union of the two events.
For any fixed horizon its accepted count is at most the sum of
the two original counts.

Proof. Induct on the first tree and inspect the root of the
second. If one tree is quiet, the claim is immediate. If either
stops, the union is the entire space and one summand already
accounts for it. At matching forks use the same first bit for
the two decisions. This proves the logical assertion by induction
on the selected subtrees. For the count, handle a zero horizon
separately. Otherwise apply the induction inequalities to the left
and right pairs and rearrange the four summands. This proof needs
no independence between the alarms.
-/

theorem rings_join (a b : Alarm) (x : Stream) :
    rings (joinAlarm a b) x ↔ rings a x ∨ rings b x := by
  induction a generalizing b x with
  | quiet => simp [joinAlarm, rings]
  | stop => simp [joinAlarm, rings]
  | fork l r il ir =>
    cases b <;> cases hx : x 0 <;>
      simp [joinAlarm, rings, hx, il, ir]

theorem hits_join (a b : Alarm) (h : Nat) :
    hits (joinAlarm a b) h ≤ hits a h + hits b h := by
  induction a generalizing b h with
  | quiet => simp [joinAlarm, hits]
  | stop => simp [joinAlarm, hits]
  | fork l r il ir =>
    cases b with
    | quiet => simp [joinAlarm, hits]
    | stop => simp [joinAlarm, hits]
    | fork s t =>
      cases h with
      | zero => simp [joinAlarm, hits]
      | succ h =>
        rw [joinAlarm, hits, hits, hits]
        have hl := il s h
        have hr := ir t h
        omega

/-!
### Proposition 5.3. Flipping the leaves

Interchange quiet and stop and preserve every fork. On an infinite
stream the new event is the complement. At any horizon at least
the height of the original tree the two hit counts sum to the
capacity. Indeed exactly one leaf decision has been made by then.

For a formal count, a terminal node gives zero plus the full
capacity in one order or the other. At a fork, sufficient depth
leaves a sufficient horizon in both branches. Group each child
with its flipped version. The two resulting powers of two add to
the next power. A shorter horizon can leave some paths undecided
in both tests.
-/

def flipAlarm : Alarm → Alarm
  | quiet => stop
  | stop => quiet
  | fork l r => fork (flipAlarm l) (flipAlarm r)

theorem rings_flip (a : Alarm) (x : Stream) :
    rings (flipAlarm a) x ↔ ¬ rings a x := by
  induction a generalizing x with
  | quiet => simp [flipAlarm, rings]
  | stop => simp [flipAlarm, rings]
  | fork l r il ir =>
    cases hx : x 0 <;> simp [flipAlarm, rings, hx, il, ir]

theorem complement_count (a : Alarm) (h : Nat)
    (deep : height a ≤ h) :
    hits a h + hits (flipAlarm a) h = 2^h := by
  induction a generalizing h with
  | quiet => simp [flipAlarm, hits]
  | stop => simp [flipAlarm, hits]
  | fork l r il ir =>
    simp only [height] at deep
    cases h with
    | zero => omega
    | succ h =>
      rw [flipAlarm, hits, hits, Nat.pow_succ]
      have hl := il h (by omega)
      have hr := ir h (by omega)
      omega

/-!
### Exercise 5.4. A perfect decision that takes time

Level 2. Exhibit an alarm accepting every infinite sequence and its
complement accepting none, with both counts zero at time zero. How
does this affect a program estimating probabilities from hit counts?

Hint. Decide both children identically. Do not simplify the root.

Solution. Use a fork with two stops. Its flip has two quiet leaves.
Every first bit reaches a stop in the original and a quiet leaf in
the flip. Before that bit arrives neither has reported a success.
Thus dividing by the capacity at time zero gives a correct probability
of detection by then, yet gives the wrong eventual probability for
the first tree. For an eventual probability use a horizon at least
the height.
-/

theorem delayed_decision :
    (∀ x, rings (fork stop stop) x) ∧
    (∀ x, ¬ rings (flipAlarm (fork stop stop)) x) ∧
    hits (fork stop stop) 0 +
      hits (flipAlarm (fork stop stop)) 0 = 0 := by
  refine ⟨?_, ?_, rfl⟩
  · intro x
    simp [rings]
  · intro x
    simp [flipAlarm, rings]

/-!
## 6. Open events and a finite witness

Imagine listing words for an entire lifetime. The list might
never end. The evidence that one particular sequence belongs to
the union can still arrive at a particular finite time. This
asymmetry is the entrance to effective measure theory.

### Definition 6.1. Cantor space

Cantor space consists of all infinite binary sequences. Give two
distinct sequences distance two to the negative of the first
position at which they differ, and give a sequence distance zero
from itself. Agreement of X and Y on the first m bits and of Y
and Z on those same bits implies agreement of X and Z there.
The distance from X to Z is consequently at most the larger of the
other two distances. This stronger version of the triangle inequality
makes cylinders natural neighborhoods.

A set is open when every member has a prefix whose entire cylinder
lies in the set. Such sets are exactly unions of cylinders. A set
is closed if its complement is open. A cylinder is both open and
closed, abbreviated clopen. Its complement is the union of the
other cylinders of the same length. Finite unions of cylinders
are also clopen.

### Theorem 6.2. A finite subcover

Every family of cylinders covering a cylinder has a finite
subfamily covering it.

Proof. Suppose that a cylinder cannot be covered by finitely
many members of the family. At least one of its two children
has the same property. Otherwise combine the two finite covers.
Choose the left child if possible and the right child otherwise.
Iterate. The resulting nested words of increasing lengths specify
a sequence extending the initial word. By assumption some member
of the original cover contains that sequence. Once the selected
prefix has reached the length of that member, the entire chosen
cylinder lies in this one member. This contradicts its defining
property.

The choice of child is a mathematical choice. Knowing that the
family is enumerated by a program does not give an algorithm
deciding which child lacks a finite cover. On the other hand a
finite cover, if present, can be found by inspecting stages and
using finite tree operations.

### Lemma 6.3. Extending a deadline

Once a particular alarm is seen by time h it is seen by every
later time. If it rings, it is seen by its height. Equivalently
it rings exactly when some finite deadline records a success.

Proof. At a fork the recorded first bit determines a subtree.
A successful deadline must allow at least one step. Subtract one
from both deadlines and apply induction on the subtree. To see
that its height suffices, note that the parent height leaves the
maximum of the two child heights after one step. At the leaves
the decision is already final. For the converse, any recorded
success follows the same branch choices as the infinite rule.
-/

theorem seen_later (a : Alarm) (x : Stream) (h k : Nat)
    (le : h ≤ k) (s : seen a h x = true) :
    seen a k x = true := by
  induction a generalizing h k x with
  | quiet => simp [seen] at s
  | stop => rfl
  | fork l r il ir =>
    cases h with
    | zero => simp [seen] at s
    | succ h =>
      cases k with
      | zero => omega
      | succ k =>
        cases hx : x 0
        · simp [seen, hx] at s ⊢
          exact il _ h k (by omega) s
        · simp [seen, hx] at s ⊢
          exact ir _ h k (by omega) s

theorem seen_rings (a : Alarm) (x : Stream) (h : Nat)
    (s : seen a h x = true) : rings a x := by
  induction a generalizing h x with
  | quiet => simp [seen] at s
  | stop => trivial
  | fork l r il ir =>
    cases h with
    | zero => simp [seen] at s
    | succ h =>
      cases hx : x 0
      · simp [seen, hx] at s
        simp [rings, hx, il _ h s]
      · simp [seen, hx] at s
        simp [rings, hx, ir _ h s]

theorem rings_seen (a : Alarm) (x : Stream) (r : rings a x) :
    seen a (height a) x = true := by
  induction a generalizing x with
  | quiet => exact False.elim r
  | stop => rfl
  | fork l t il it =>
    cases h : x 0
    · simp [rings, h] at r
      simp [height, seen, h]
      exact seen_later l _ _ _ (Nat.le_max_left _ _) (il _ r)
    · simp [rings, h] at r
      simp [height, seen, h]
      exact seen_later t _ _ _ (Nat.le_max_right _ _) (it _ r)

theorem finite_witness (a : Alarm) (x : Stream) :
    rings a x ↔ ∃ h, seen a h x = true :=
  ⟨fun r => ⟨height a, rings_seen a x r⟩,
   fun ⟨h,s⟩ => seen_rings a x h s⟩

/-!
### Exercise 6.4. No common deadline

Level 3. Consider the event that some bit is one. Explain why each
member has a finite witness but no deadline works for every member.
What is the probability of the event?

Hint. Delay the first one to a position chosen after the proposed
deadline. Estimate the probability of its complement by arbitrary
initial segments of zeros.

Solution. For deadline b choose the sequence whose only one is
at position b. None of its first b bits certifies the event, since
the all-zero sequence shares them. The bit at b certifies it at
length b plus one. The complement is contained in the cylinder
of n zeros for each n, so its probability is at most every
reciprocal power of two and hence zero. The event has probability
one. It is open and fails to be closed because every neighborhood
of the all-zero sequence contains a member. The Lean witness
verifies the exact quantifier order of the delay.
-/

theorem arbitrarily_late (b : Nat) :
    ∃ x : Stream, (∀ i, i < b → x i = false) ∧ x b = true := by
  refine ⟨fun i => decide (i = b), ?_, by simp⟩
  intro i hi
  simp [Nat.ne_of_lt hi]

/-!
## 7. Measuring an enumeration

An open event can have a very short description as an enumeration
and no algorithm for computing its probability to arbitrary precision.
This distinction governs almost every construction that follows.

### Definition 7.1. Approximation from below

A real number is left-c.e. if a computable nondecreasing sequence
of rationals converges to it. It is computable if an algorithm given
k returns a rational within two to the power minus k of it.
A real is computable exactly when both it and its negative are
left-c.e. Indeed approximate from below and above until the gap is
less than the requested precision. In the other direction subtract
the known error from each approximation and take running maxima.
Apply the same procedure to the negatives for the upper bounds.

A uniformly effectively open family consists of events U(n) for which
a single program enumerates pairs of a level and a word. The words
listed with first entry n generate U(n). We can arrange finite stages
by counting execution steps, retaining earlier outputs forever.
Write U(n,s) for the finite union present after stage s.

### Theorem 7.2. Measuring from the inside

The measure of an effectively open set is left-c.e., uniformly in an
index of its enumeration. Every left-c.e. real between zero and one
is the measure of some effectively open set.

Proof. For the forward direction compute the measure of each finite
stage by joining the alarm trees and counting at their common height.
These measures increase to the desired value. In detail, split the
union into the first stage and the disjoint increments obtained by
removing each previous stage from the next one. The partial sums of
their measures are the finite-stage measures. Countable additivity
identifies their limit with the measure of the union.

For the converse, let rational numbers q(s) increase to the target.
Replace them by their maxima with zero. At depth s take the first
integer part of 2^s times q(s) cylinders in lexicographic order.
More explicitly, take exactly floor(2^s q(s)) cylinders. Every
previously taken cylinder has both children among the new ones.
Indeed doubling the old integer part gives at most the new integer
part. The difference between q(s) and the stage measure is less
than 2 to the power minus s. Their limits therefore agree, including
when the target is zero or one.

### Proposition 7.3. Refinement does not alter a settled price

For a fixed alarm a and a horizon h at least its height, the count
at h plus k is 2^k times the old count. First prove the doubling
formula by induction on the tree. Both child horizons are sufficient
and the sum of the doubled counts is twice their sum. Repeat the
formula by induction on k. This lets different finite-stage estimates
be compared using a single denominator.
-/

theorem double_hits (a : Alarm) (h : Nat) (d : height a ≤ h) :
    hits a (h+1) = 2 * hits a h := by
  induction a generalizing h with
  | quiet => simp [hits]
  | stop => simp [hits, Nat.pow_succ, Nat.mul_comm]
  | fork l r il ir =>
    simp only [height] at d
    cases h with
    | zero => omega
    | succ h =>
      rw [hits, hits, il h (by omega), ir h (by omega), Nat.mul_add]

theorem refine_hits (a : Alarm) (h k : Nat) (d : height a ≤ h) :
    hits a (h+k) = 2^k * hits a h := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, double_hits a (h+k) (by omega), ih,
      Nat.pow_succ, Nat.mul_comm (2^k) 2, Nat.mul_assoc]

def Within (n : Nat) (a : Alarm) : Prop :=
  ∀ h, height a ≤ h → 2^n * hits a h ≤ 2^h

theorem one_budget_check (n : Nat) (a : Alarm) :
    Within n a ↔
      2^n * hits a (height a) ≤ 2^(height a) := by
  constructor
  · exact fun h => h _ (Nat.le_refl _)
  · intro ok h deep
    let k := h - height a
    have e : h = height a + k := by unfold k; omega
    rw [e, refine_hits a _ k (Nat.le_refl _), Nat.pow_add]
    rw [← Nat.mul_assoc, Nat.mul_comm (2^n), Nat.mul_assoc,
      Nat.mul_comm (2^(height a))]
    exact Nat.mul_le_mul_left _ ok

/-!
### Exercise 7.4. An event whose measure cannot be computed

Level 4. Given a c.e. undecidable set A of natural numbers, put one
cylinder of weight 4 to the power minus (e plus one) into U when
e enters A. Choose the cylinders explicitly, then show that computing
the measure would decide A.

Hint. Use words of odd runs of ones followed by a single zero.
To recover the next membership bit subtract the contributions
already determined and bound the entire remaining tail.

Solution. Use 2e plus one ones and then zero. These words are
prefix-free because the shorter one's final zero disagrees with a
one in the longer word. The weight w of the next undecided word is
positive. Later weights sum to w/3 by the geometric series. After
subtracting earlier contributions the true remainder is at most
w/3 if e is absent and at least w if e is present. Compute to error
strictly below w/6 and compare with 2w/3. Induction on e now decides
A, a contradiction. The integer check below measures in sixths of w.
It exhibits the separation after rounding.
-/

theorem separated_digits (r a : Nat)
    (err₁ : a ≤ r+1) (err₂ : r ≤ a+1) :
    (r ≤ 2 → a < 4) ∧ (6 ≤ r → 4 < a) := by
  omega

/-!
## 8. One test for all programs

The definition of Martin-Löf randomness in Chapter 2 quantifies
over every effective test. Can one algorithm perform the entire
audit? An obvious difficulty is that a program listing cylinders
might spend more probability than promised. There is no need to
decide in advance whether it will do so.

### Lemma 8.1. A filter for invalid proposals

Given any program enumerating pairs, filter its proposals at level n
so that the resulting open event has measure at most 2 to the power
minus n. If the original event already obeys the bound, every proposal
at that level passes.

Keep the union accepted so far. On receiving one new word, form its
union with the accepted set. Compute the exact finite measure of that
candidate. Accept it if its measure is within the bound and otherwise
ignore it. This computation terminates for each word. Duplicates cost
nothing. By induction the accepted event is always a subset of the
proposed event and always obeys the bound. The limit obeys the bound
by Theorem 7.2. When the entire proposed event obeys the bound, each
candidate is a subset of it and hence affordable.

Here is a finite implementation. At a single stage the test uses
one integer comparison at the candidate height. The theorem
one_budget_check justifies using that comparison. The proof of
transparency below uses the explicit condition that each proposed
prefix union fits.
-/

def screen (n : Nat) (a b : Alarm) : Alarm :=
  let t := joinAlarm a b
  if 2^n * hits t (height t) ≤ 2^(height t) then t else a

theorem screen_safe {n : Nat} {a : Alarm}
    (ha : Within n a) (b : Alarm) : Within n (screen n a b) := by
  unfold screen
  dsimp only
  split
  · exact (one_budget_check _ _).mpr (by assumption)
  · exact ha

theorem screen_pass {n : Nat} {a b : Alarm}
    (ok : Within n (joinAlarm a b)) :
    screen n a b = joinAlarm a b := by
  unfold screen
  exact if_pos ((one_budget_check _ _).mp ok)

def filtered (n : Nat) (a : Alarm) : List Alarm → Alarm
  | [] => a
  | b :: bs => filtered n (screen n a b) bs

theorem filtered_safe (n : Nat) (a : Alarm) (bs : List Alarm)
    (ha : Within n a) : Within n (filtered n a bs) := by
  induction bs generalizing a with
  | nil => exact ha
  | cons b bs ih => exact ih _ (screen_safe ha b)

/-!
### Theorem 8.2. Universality

There is a Martin-Löf test V such that a sequence is random
exactly when it escapes some level of V.

Proof. List all programs and simulate them by dovetailing. At
stage s, for example, give each of the first s programs one more
step. Interpret well-formed outputs as level and word pairs. Apply
Lemma 8.1 to each program separately. Denote the resulting event
at row e and level k by W(e,k). Every true test occurs unchanged
in at least one row.

At level n of V take the union, over e starting at zero, of
W(e,n+e+1). This is uniformly effectively open. A word reported
in row e at level k is routed to level k minus e minus one if
k is greater than e. The total measure is at most the sum of
2 to the power minus (n+e+1). The sum is 2 to the power minus n.
Indeed the first r summands use the fraction 1 minus 2 to the
power minus r of that budget. A sequence caught by row e lies
in every level of V. Conversely a sequence caught by V fails a
valid test, namely V itself.

Two independent arguments have gone into this proof. A geometric
series proves legality. Routing proves capture. The Lean model
proves the finite geometric identity, the capture implication and
the equivalence when the rows represent the tests and V itself
occurs in a row.
-/

def slots : Nat → Nat
  | 0 => 0
  | r+1 => 2 * slots r + 1

theorem remaining_slot (r : Nat) : slots r + 1 = 2^r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [slots, Nat.pow_succ, ← ih]
    omega

abbrev Event := Stream → Prop
abbrev Test := Nat → Event

def Captures (T : Test) (x : Stream) : Prop := ∀ n, T n x
def Avoids (W : Nat → Test) (x : Stream) : Prop :=
  ∀ e, ¬ Captures (W e) x

def universalRow (W : Nat → Test) : Test :=
  fun n x => ∃ e, W e (n+e+1) x

theorem route {W : Nat → Test} {e : Nat} {x : Stream}
    (h : Captures (W e) x) : Captures (universalRow W) x :=
  fun n => ⟨e, h (n+e+1)⟩

theorem universal_criterion {W : Nat → Test} {u : Nat}
    (included : W u = universalRow W) (x : Stream) :
    Avoids W x ↔ ¬ Captures (universalRow W) x := by
  constructor
  · intro h hit
    apply h u
    rw [included]
    exact hit
  · intro h e hit
    exact h (route hit)

/-!
### Corollary 8.3. Existence and a closed class of randoms

Nonrandom sequences form a set of measure zero. Indeed they lie
in level n of V for every n. The complement of level one is
effectively closed, has measure at least one half and consists
entirely of random sequences. None of them is computable by
Exercise 2.3. An effective description of a nonempty closed set
does not always let us compute any of its members.

### Exercise 8.4. A nested universal test

Level 3. Replace every level n of an arbitrary test by the
intersection of the levels numbered zero through n. Prove that
this is nested and catches exactly the same sequences. Explain
why effectivity is preserved.

Hint. For two words their cylinder intersection is empty unless
one extends the other, in which case keep the longer word.

Solution. At a finite stage intersect the finitely many open
approximations by the rule in the hint. Every sequence in all
the required levels has finitely many witnessing words, all
present by some stage. The intersection lies in level n and
therefore obeys its budget. Increasing n adds a condition. All
new conditions hold at every level precisely when all original
ones do, using the final index of each intersection for the
reverse implication.
-/

def nested (T : Test) : Test :=
  fun n x => ∀ i, i ≤ n → T i x

theorem nested_smaller (T : Test) (n : Nat) (x : Stream)
    (h : nested T (n+1) x) : nested T n x :=
  fun i hi => h i (by omega)

theorem nested_capture (T : Test) (x : Stream) :
    Captures (nested T) x ↔ Captures T x := by
  constructor
  · exact fun h n => h n n (Nat.le_refl _)
  · exact fun h _ i _ => h i

/-!
## 9. Finitely many mistakes

A weather station issues warnings of many different sizes. Their
total predicted probability is finite. We may have no computable
way to say when the remaining sum is small. Can a random sequence
nevertheless trigger infinitely many warnings?

### Definition 9.1. Solovay tests

Use a uniformly effectively open sequence of events E(i) with
finite sum of measures. A sequence fails the test if it belongs
to infinitely many events, meaning that beyond every index there
is another hit. No value or convergence rate for the sum is part
of the input. Repeated events are counted with their indices.

### Theorem 9.2. The Solovay criterion

A sequence is Martin-Löf random exactly when it belongs to only
finitely many events of every Solovay test.

Proof. Fix such a test. Choose a natural number B at least one
and larger than its total sum. This integer can be built into a
program for this one test, even when no algorithm can find it
uniformly from the test index. At level n report the sequences
belonging to at least B times 2^n different events. A finite
list of distinct indices and witnessing cylinders suffices.
Dovetail the search over all finite lists and all stages, so the
level is effectively open uniformly in n.

For the first m events sum their indicator functions. On the
region of at least B times 2^n hits this sum is at least that
threshold. Integrating bounds the region's measure by the sum
of the first m measures divided by the threshold, hence by
2 to the power minus n. As m increases the regions increase
to the desired level. Countable additivity preserves the bound.
An infinitely often hit sequence is therefore caught.

Conversely, the levels of a Martin-Löf test themselves have
summable measures, with sum at most two. A sequence caught by
all levels belongs to infinitely many indexed events. This
proves the converse without any nesting assumption.

### Lemma 9.3. A finite incidence calculation

Write one integer per outcome, its number of hits. The number of
entries at least k, multiplied by k, is at most the sum of the
entries. For an empty list both sides vanish. On prepending a
number, a new large entry costs at most the number itself, and a
small entry costs nothing. Induction proves the claim. If the sum
is at most B times the number of outcomes and k is B times 2^n,
cancelling positive B gives the exact level budget.
-/

def crowded (k : Nat) : List Nat → Nat
  | [] => 0
  | v :: vs => if k ≤ v then crowded k vs + 1 else crowded k vs

theorem incidence (vs : List Nat) (k : Nat) :
    k * crowded k vs ≤ vs.sum := by
  induction vs with
  | nil => simp [crowded]
  | cons v vs ih =>
    rw [crowded, List.sum_cons]
    split
    · rw [Nat.mul_succ]
      omega
    · omega

theorem incidence_budget {vs : List Nat} {B : Nat}
    (pos : 0 < B) (total : vs.sum ≤ B*vs.length) (n : Nat) :
    2^n * crowded (B*2^n) vs ≤ vs.length := by
  have h := Nat.le_trans (incidence vs (B*2^n)) total
  rw [Nat.mul_assoc] at h
  apply Nat.le_of_not_gt
  intro lt
  exact Nat.not_lt_of_ge h (Nat.mul_lt_mul_of_pos_left lt pos)

/-!
### Exercise 9.4. Four warnings at one location

Level 2. On eight equally likely outcomes, four warnings all select
the first outcome only. Compare the probability of at least two
warnings with the incidence bound. Redistribute the warnings to
attain equality at the same threshold.

Hint. The sum of the counts is fixed. Minimize the number of
incidences wasted above the threshold.

Solution. The first table has one qualifying outcome, of probability
one eighth. The bound permits two out of eight because four divided
by two is two. Put two warnings on each of the first two outcomes.
Both then qualify and no other outcome does. The new probability
is one quarter, attaining the bound. The input lists below record
hits by outcome, so changing the order of the four warnings has
no effect.
-/

theorem warnings_example :
    crowded 2 [4,0,0,0,0,0,0,0] = 1 ∧
    crowded 2 [2,2,0,0,0,0,0,0] = 2 := by decide
end F21
