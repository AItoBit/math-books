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
### Exercise 1.4. Reading the unused capacity

Level 2. An alarm is fully resolved at or before depth h. You
are told that exactly m histories of length h escape. Give an
equation for the cost of the list of stopping depths including
the slack m. How does it change if the bound on the height is
removed? Exhibit a shortest counterexample.

Hint. Express the cost by the count of hits. At horizon zero a
fork has no time to inspect a bit.

Solution. The accounting identity replaces the bill by the hit
count. Adding m now gives the entire capacity. If the alarm forks
and stops on the left only, at horizon zero the sole empty history
escapes. Its list of stopping depths contains one entry of value
one. Natural subtraction truncates the exponent to zero and
charges one unit. The alleged total is two while the capacity
is one. The two trees of height zero cause no difficulty, so
this counterexample has minimum height.
-/

theorem unused_capacity (a : Alarm) (h m : Nat)
    (ok : height a ≤ h) (leftover : hits a h + m = 2^h) :
    bill h (lengths a) + m = 2^h := by
  rw [accounting a h ok, leftover]

theorem unresolved_fork :
    hits (fork stop quiet) 0 = 0 ∧
    bill 0 (lengths (fork stop quiet)) + 1 ≠ 2^0 := by decide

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
### Exercise 2.4. Two forecasts disagree

Level 2. At time i two forecasts give different answers.
Could a single observation stream satisfy both predictions
through the first n coordinates if i is less than n? Explain why
the strict comparison is needed.

Hint. Avoid reasoning about trees a second time. Apply the
characterization of a successful prediction twice.

Solution. Success for p identifies the observation at i with
p at i. Success for q identifies the same observation with q
at i. Reversing the first equality and composing it with the
second contradicts the disagreement. When i equals n the observed
prefix ends just before the disagreement. For example at n equal
to zero the two constant forecasts accept every stream despite
disagreeing at the initial coordinate. More generally agreement
of both forecasts on the first n bits makes the stream p itself
a common witness at that horizon.
-/

theorem clashing_forecasts {p q x : Stream} {i n : Nat}
    (early : i < n) (disagree : p i ≠ q i) :
    ¬ (rings (predict p n) x ∧ rings (predict q n) x) := by
  rintro ⟨hp, hq⟩
  have u := (correct_bits p x n).mp hp i early
  have v := (correct_bits q x n).mp hq i early
  exact disagree (u.symm.trans v)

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
### Exercise 3.3. When no branch can win

Level 2. Start a fair game with c units. Set a threshold strictly
larger than the entire capital obtained by summing c once for
each possible history of length h. Show that the number of
histories reaching this threshold is zero, even if the gambler
may stop early.

Hint. A positive integer count is at least one. Multiply this
one by the proposed threshold.

Solution. Write a for the target and M for the count. If M is
positive, a is at most a times M. The maximal inequality then
places a below or at c times 2^h, contradicting the strict
hypothesis. Equality in the hypothesis would permit a single
successful history. Starting at one and staking all on the same
bit in each round gives that boundary case.

This calculation is stronger than saying the probability is
small. Discreteness supplies a smallest positive probability
at every fixed horizon.
-/

theorem unreachable_target (g : Game) (ok : fair g) (a h : Nat)
    (tooHigh : capital g * 2^h < a) : ever a g h = 0 := by
  apply Classical.byContradiction
  intro hne
  have one : 1 ≤ ever a g h := by omega
  have lo := Nat.mul_le_mul_left a one
  rw [Nat.mul_one] at lo
  exact Nat.not_le_of_lt tooHigh (Nat.le_trans lo (maximal_bound g ok a h))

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
### Exercise 4.4. Two contracts on the same event

Level 2. Two finite alarm contracts use the same horizon h
and differ only in their prize coefficients p and q. Prove
pathwise that their combined payout equals the payout of the
contract with coefficient p+q. Why would equal initial prices
alone fail to prove this?

Hint. Split according to whether the alarm was actually seen.
To test the last question compare bets on opposite first bits.

Solution. On a miss each contract pays zero. On a hit all three
payouts have the common factor 2^h. Distribute that factor over
addition. Contracts paying two on opposite first bits each cost
one under the fair coin, yet their payouts differ on every path.
Equality of expectations cannot replace an identity of functions.
-/

theorem add_payouts (p q h : Nat) (a : Alarm) (x : Stream) :
    paid (buy (p+q) a h) x = paid (buy p a h) x + paid (buy q a h) x := by
  simp only [payoff]
  cases e : seen a h x <;> simp [Nat.add_mul]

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
### Exercise 5.5. Recovering intersection from two operations

Level 2. Express the intersection of two alarm events using only
the operations already defined. Prove the pointwise truth
condition in both directions. Is the corresponding statement
about the first time of detection automatic?

Hint. Complement the union of the two complements. Remember
that a time bound can end before the tree has been traversed.

Solution. An input lies in the complement of that union precisely
when neither input alarm fails. By classical logic it satisfies
both alarms. This argument determines membership on complete
streams. It gives no formula for the time of detection. Replacing
an immediate stop by a fork with two stops preserves membership
while delaying the earliest possible report by a bit.
-/

def meetAlarm (a b : Alarm) : Alarm :=
  flipAlarm (joinAlarm (flipAlarm a) (flipAlarm b))

theorem meet_criterion (a b : Alarm) (x : Stream) :
    rings (meetAlarm a b) x ↔ rings a x ∧ rings b x := by
  simp only [meetAlarm, rings_flip, rings_join]
  constructor
  · intro h
    exact ⟨Classical.byContradiction (fun z => h (Or.inl z)),
           Classical.byContradiction (fun z => h (Or.inr z))⟩
  · rintro ⟨ha, hb⟩ (h | h)
    · exact h ha
    · exact h hb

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
### Exercise 6.5. Synchronizing two finite witnesses

Level 2. Two separate devices eventually confirm membership of
the same stream in their respective events. Show that there is
one horizon by which both have done so. Give a condition under
which the same argument could be used for a countable family.

Hint. The second device need not confirm its event first.
Take a symmetric expression in the two witness times.

Solution. Take the maximum of the two witness times. Persistence
of a positive report transfers each report to the maximum. In a
countable family a common finite bound on some choice of witness
times would be enough. Without that hypothesis the devices could
wait for successively longer prefixes even on a single stream.
The alarm that waits for precisely i bits and then always stops
is an example for device i.
-/

theorem common_time (a b : Alarm) (x : Stream)
    (ha : ∃ h, seen a h x = true) (hb : ∃ k, seen b k x = true) :
    ∃ t, seen a t x = true ∧ seen b t x = true := by
  obtain ⟨h, ah⟩ := ha
  obtain ⟨k, bk⟩ := hb
  exact ⟨max h k, seen_later a x h _ (Nat.le_max_left _ _) ah,
    seen_later b x k _ (Nat.le_max_right _ _) bk⟩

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
### Exercise 7.5. An exact comparison across horizons

Level 3. One clerk quotes the price of an alarm of height at
most h at horizon h. Another clerk quotes the price at h+k.
Show directly that clearing the denominators in their two prices
gives the same integer. Explain why this argument does not certify
stabilization of an infinite enumeration.

Hint. Rewrite both the later numerator and its denominator
with a factor 2^k.

Solution. The refinement lemma gives the factor in the later
hit count. The power law gives the same factor in the total
number of histories. Associativity and commutativity identify
the cross products. The hypothesis fixes the alarm before k
is varied. A new report about an effectively open event could
enlarge the alarm itself at any later stage.
-/

theorem horizon_price (a : Alarm) (h k : Nat) (ok : height a ≤ h) :
    hits a (h+k) * 2^h = hits a h * 2^(h+k) := by
  rw [refine_hits a h k ok, Nat.pow_add]
  ac_rfl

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
one integer comparison at the candidate height. The
single budget lemma justifies using that comparison. The proof of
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
  exact ite_eq_left ((one_budget_check _ _).mp ok)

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
### Exercise 8.5. No return after the first escape

Level 2. A nested version of a test fails to catch x at level
m. Show that it cannot catch x at any level n at least m.
Find the exact implication used here and explain why it could
fail for the original test.

Hint. Work with the definition of the nested test, keeping an
arbitrary earlier index i.

Solution. A hit at n supplies membership at every index i at
most n. In particular it supplies every membership required
at level m, contrary to escape. For an unnested test take an
empty level zero and the cylinder of 0 at level one. These
levels satisfy their price limits, and a sequence starting with
zero escapes the first and enters the second.
-/

theorem permanent_escape (T : Test) (x : Stream) {m n : Nat}
    (order : m ≤ n) (escape : ¬ nested T m x) : ¬ nested T n x :=
  fun hit => escape (fun i hi => hit i (Nat.le_trans hi order))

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

/-!
### Exercise 9.5. Excluding a crowd

Level 2. Suppose a finite list of visit counts has total strictly
below k times r. Prove that fewer than r positions have at least
k visits. What if k is zero?

Hint. Compare the cost of r crowded positions with the cost
of the actual number of crowded positions.

Solution. If at least r positions were crowded, multiplying by
the nonnegative k and using the incidence inequality would
place k times r at or below the total. This contradicts the
strict hypothesis. At k equal to zero the hypothesis asks for
a negative total. It is impossible, so the same implication
holds without a positivity assumption.
-/

theorem small_crowd {vs : List Nat} {k r : Nat}
    (cheap : vs.sum < k*r) : crowded k vs < r := by
  apply Classical.byContradiction
  intro h
  have lo : r ≤ crowded k vs := by omega
  exact Nat.not_le_of_lt cheap
    (Nat.le_trans (Nat.mul_le_mul_left k lo) (incidence vs k))

/-!
## 10. A law for an individual sequence

The phrase almost surely in a probability textbook tells us how
large the exceptional set is. It does not specify a program that
covers that set. We now build such a cover for a familiar limit
and identify the numerical estimate that makes it work.

### Definition 10.1. A signed walk

Give a one the value one and a zero the value minus one. Let S(n)
be the sum of the first n values, starting from zero. If there
are h ones then S(n) equals 2h minus n. For positive n, the
distance between the empirical frequency of ones and one half is
the absolute value of S(n) divided by 2n.

A tempting plan uses the second moment. Its expectation is n.
For positive rational δ the event that the absolute sum exceeds
δn has probability at most 1/(δ²n). The series of these upper
bounds diverges. That does not prove the probabilities themselves
have divergent sum. It tells us to improve the estimate.

### Lemma 10.2. The fourth moment

For independent fair signs the expected value of S(n)² is n,
and that of S(n)⁴ is 3n² minus 2n.

Proof. Pair each initial history with its two continuations.
Their sums are s plus one and s minus one. The average of their
squares is s² plus one. For fourth powers the odd terms cancel,
leaving s⁴ plus 6s² plus one. Average again over the histories.
Starting from zero the second moment increases by one at every
step. The fourth moment consequently increases by 6n plus one
at the step from n to n plus one. The proposed formula starts
at zero and has exactly this difference.

In the code the identities are over integers. The function fourth
encodes the recurrence after averaging. This representation keeps
the sign of the walk while making the induction purely algebraic.
-/

theorem second_pair (s : Int) :
    (s+1)^2 + (s-1)^2 = 2*(s^2+1) := by
  grind only

theorem fourth_pair (s : Int) :
    (s+1)^4 + (s-1)^4 = 2*(s^4 + 6*s^2 + 1) := by
  grind only

def fourth : Nat → Int
  | 0 => 0
  | n+1 => fourth n + 6*(n : Int) + 1

theorem fourth_formula (n : Nat) :
    fourth n = 3*(n : Int)^2 - 2*(n : Int) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [fourth, ih, Int.natCast_succ]
    grind only

/-!
### Theorem 10.3. The effective strong law

For every Martin-Löf random binary sequence the frequency of ones
tends to one half.

Proof. Fix a positive integer d. At positive time n report all
length n strings with d times the absolute sum strictly larger
than n. This is a finite decidable list uniformly in n. On that
event the fourth power of d times the sum exceeds n⁴. Integrating
and applying Lemma 10.2 bounds its measure by 3d⁴/n². The sum
over n converges. For n at least two compare 1/n² with
1/(n−1) minus 1/n and telescope.

By Theorem 9.2 a random sequence belongs to only finitely many
of these events. Eventually its frequency error is at most
1/(2d). Given any positive tolerance choose d large enough to
put this quantity below it. The required stage may depend on d
and on the individual sequence. The proof gives no uniform stage
valid for every random sequence.

### Exercise 10.4. The balanced but predictable walk

Level 2. Show that the alternating sequence beginning with zero
satisfies the frequency conclusion and still fails a Martin-Löf
test. Can the failure be witnessed at every level by a single
word?

Hint. Pair the signs, then use the forecast from Chapter 2.

Solution. Each adjacent pair starting at an even position sums
to zero. The signed sums at even times are zero and those at odd
times are minus one. The frequency error is at most 1/(2n).
The sequence is computable, so printing its first n bits gives
a one-word test of the required measure. Its signed walk stays
bounded and it fails every level of that test. The recursion in
the code records the same cancellation two steps at a time.
-/

def alternating : Stream := fun i => decide (i % 2 = 1)

def walk (x : Stream) : Nat → Int
  | 0 => 0
  | n+1 => walk x n + if x n then 1 else -1

theorem alternating_walk (n : Nat) :
    walk alternating (2*n) = 0 ∧
      walk alternating (2*n+1) = -1 := by
  have step (k : Nat) :
      walk alternating (2*k+1) = walk alternating (2*k) - 1 := by
    rw [walk]
    have h : alternating (2*k) = false := by
      simp [alternating]
    rw [h]
    simp
    <;> omega
  induction n with
  | zero => decide
  | succ n ih =>
    rw [step (n+1)]
    have h : alternating (2*n+1) = true := by
      unfold alternating
      simp only [decide_eq_true_eq]
      omega
    rw [Nat.mul_succ, walk, ih.2, h]
    decide

theorem alternating_fails :
    ∀ n, rings (predict alternating n) alternating :=
  (caught_iff _ _).mpr rfl

/-!
### Exercise 10.5. A fourth-moment threshold

Level 2. Fix a sample size n. Prove the numerical inequality
needed to replace the fourth moment by three times n squared.
Find exactly when this replacement loses nothing. Check the
first positive sample size separately as a guard against a
normalization error.

Hint. Keep the signed integer type until the calculation is
finished. Look at the term omitted from the exact formula.

Solution. The formula of Lemma 10.2 subtracts twice n, a
nonnegative number, from three times n squared. Thus equality
requires twice n to be zero and holds at zero. For one step
the fourth power is always one, whereas the replacement gives
three. A probability estimate obtained by dividing by a fourth
power may exceed one for small n. Such an estimate is weak,
yet it remains a valid upper bound.
-/

theorem fourth_ceiling (n : Nat) :
    fourth n ≤ 3*(n : Int)^2 ∧
    (fourth n = 3*(n : Int)^2 ↔ n = 0) := by
  rw [fourth_formula]
  constructor
  · omega
  · constructor <;> intro h <;> omega

/-!
## 11. Which observations may we keep?

A claim of frequency one half is sensitive to the way we select
the data. Keep only the ones and every retained bit is one.
Keep every second bit and an independent fair source stays fair.
A distinction between rules chosen before and after observing
the current bit will enter the proof.

### Theorem 11.1. Normality in base two

In a Martin-Löf random sequence every fixed word of positive
length b has limiting frequency 2 to the power minus b among
all starting positions, including overlapping occurrences.

Proof. Fix the word and a residue r between zero and b minus
one. The windows of length b starting at r, r+b, r+2b and so on
are disjoint. Their occurrence indicators are independent, each
of mean p equal to 2 to the power minus b. Subtract p from each
indicator. The centered variables have mean zero and absolute
value at most one.

Expand the fourth power of the sum of m centered variables.
Any term containing an index just once has expectation zero by
independence. At most m fourth powers and six terms for each
unordered pair of different indices remain. Their total expected
value is at most m plus 3m(m−1), at most 3m². As in Chapter 10,
for each fixed positive rational tolerance the deviation events
have summable probabilities. These events are uniformly clopen
with computable descriptions because p is rational and a finite
prefix determines all the windows under discussion. Thus the
frequency in each residue class tends to p.

Take a common stage for the finitely many residue classes. For
all sufficiently large totals the sample in every class has
passed its own stage. The overall frequency is a weighted average
of the class frequencies, with nonnegative weights summing to
one, so it lies within the same tolerance. No independence of
overlapping windows was used.

### Proposition 11.2. Computable changes of coordinates

Let f be a total computable injection of the natural numbers into
themselves. If X is Martin-Löf random, then the sequence with bit
i equal to X at position f(i) is Martin-Löf random.

Proof. To pull a cylinder of length n back to the original space,
compute the n positions. For n positive let h exceed their maximum.
Exactly n different positions are constrained, leaving h minus n
free. List the corresponding words at length h. At n zero use the
whole space. This proves effective openness and preservation of
cylinder measures. For a finite union, first refine to disjoint
cylinders at one common length. Their preimages remain disjoint.
An increasing union of finite stages proves the claim for an
open set. Pulling back a test now gives a test that would catch X.

The formal calculation below records how predicates are pulled
back and how a reduction sends failure of a test in one space
to failure in another. The construction of the enumerator and
its measure estimate are the mathematical inputs above.
-/

def pull (f : Stream → Stream) (T : Test) : Test :=
  fun n x => T n (f x)

def PreservesRows (W V : Nat → Test) (f : Stream → Stream) : Prop :=
  ∀ j, ∃ i, W i = pull f (V j)

theorem avoids_image {W V : Nat → Test} {f : Stream → Stream}
    (p : PreservesRows W V f) {x : Stream} (ok : Avoids W x) :
    Avoids V (f x) := by
  intro j bad
  obtain ⟨i, h⟩ := p j
  apply ok i
  rw [h]
  exact bad

def selectBits (f : Nat → Nat) (x : Stream) : Stream :=
  fun i => x (f i)

theorem pull_composition (f g : Stream → Stream) (T : Test) :
    pull g (pull f T) = pull (fun x => f (g x)) T := rfl

theorem free_positions (h n : Nat) (ok : n ≤ h) :
    2^n * 2^(h-n) = 2^h := by
  rw [← Nat.pow_add, Nat.add_sub_of_le ok]

/-!
### Exercise 11.3. A repeated coordinate

Level 3. Drop injectivity and use f constantly zero. Determine
the probability of pulling back the word 01 and then the word 00.
Give a single effective test catching all possible output streams.

Hint. An output can only be one of two constant streams. Reserve
one extra bit of precision for their union.

Solution. The first preimage is empty. The second requires only
that the first bit be zero, of probability one half. At level n
list the two constant words of length n plus one. These cylinders
are disjoint and their combined probability is 2 to the power
minus n. The output belongs to the appropriate cylinder at every
level. The proof in Lean uses the joined alarms and checks their
budget even without needing disjointness.
-/

def constantsTest (n : Nat) :=
  joinAlarm (predict (fun _ => false) (n+1))
            (predict (fun _ => true) (n+1))

theorem repeat_caught (x : Stream) (n : Nat) :
    rings (constantsTest n) (selectBits (fun _ => 0) x) := by
  rw [constantsTest, rings_join, correct_bits, correct_bits]
  unfold selectBits
  cases h : x 0 <;> simp [h]

theorem constants_price (n k : Nat) :
    2^n * hits (constantsTest n) (n+1+k) ≤ 2^(n+1+k) := by
  unfold constantsTest
  apply Nat.le_trans (Nat.mul_le_mul_left _ (hits_join _ _ _))
  rw [prediction_count, prediction_count, Nat.pow_add, Nat.pow_succ]
  exact Nat.le_of_eq (by rw [← Nat.two_mul, Nat.mul_assoc])

/-!
### Exercise 11.4. Selecting twice

Level 2. Let f and g be injections from the natural numbers
to themselves. First read positions selected by f, then apply
g to the resulting stream. Determine the single selector with
the same effect and prove that it is injective. Use two concrete
maps to test the order of composition.

Hint. The outer operation asks for a coordinate of the intermediate
sequence. Follow that request back to the original sequence.

Solution. Coordinate i of the final stream asks the intermediate
stream for g(i), hence asks the original for f(g(i)). Equality
of two requested coordinates first cancels f and then g.
For f(i) equal to 2i and g(i) equal to i+1, the positions are
2, 4, 6 and so on. Reversing the order would instead select
1, 3, 5 and so on. Both selectors are computable whenever the
two inputs are.
-/

theorem select_twice (f g : Nat → Nat) (x : Stream)
    (hf : ∀ i j, f i = f j → i = j)
    (hg : ∀ i j, g i = g j → i = j) :
    selectBits g (selectBits f x) = selectBits (fun i => f (g i)) x ∧
    ∀ i j, f (g i) = f (g j) → i = j :=
  ⟨rfl, fun i j h => hg i j (hf _ _ h)⟩

/-!
## 12. Capital that can be approximated

The fair games of Chapter 3 had finite descriptions and exact
capital labels. An infinite betting strategy presents two new
questions. What does it mean for it to succeed, and how much of
its capital must a computer be able to recognize?

### Definition 12.1. Supermartingales

A nonnegative supermartingale assigns a finite nonnegative real
d(u) to each word u. The sum of the two child values is at most
twice the parent value. Equality at every node defines a martingale.
We say d succeeds on X when its values on prefixes of X are
unbounded. A lower semicomputable strategy provides, uniformly
in u, increasing rational approximations to the values. Thus strict
crossing above a rational threshold can be recognized. Equality
with the threshold may remain undecided.

### Lemma 12.2. An infinite maximal inequality

For any positive a, the probability that d ever strictly exceeds
a is at most d at the empty word divided by a.

Proof. At descendants through depth h below a given node consider
the conditional probability of crossing, starting at that node.
Multiply by a. If already above the threshold the product is a,
at most the current value. If below or equal with no steps left,
the product is zero. Otherwise average the two child estimates.
The supermartingale inequality bounds their average by the parent
capital. Induction on h proves the finite bound without requiring
a common denominator. The increasing union over h gives the claim.

### Theorem 12.3. The betting characterization

A sequence is Martin-Löf random exactly when no nonnegative
lower semicomputable supermartingale succeeds on it.

Proof. Suppose such a strategy succeeds. Choose a positive integer
B larger than its initial value. At level n enumerate each word
at which a lower approximation exceeds B times 2^n. This is a
uniform enumeration. Lemma 12.2 bounds the measure at level n by
2 to the power minus n. Unbounded capital triggers every level.

Conversely, suppose X belongs to all levels of a Martin-Löf test.
For level n define d(n,u) to be the conditional probability of that
level given the prefix u. It equals 2 raised to the length of u
times the measure of the intersection of the level with C(u).
Splitting C(u) into its two children gives exact fairness. Finite
approximations from below to the intersection measure are available
uniformly in n and u. Sum these martingales over all n starting
at zero. At u the sum is at most two times 2 raised to its length,
since the original level measures sum to at most two. In particular
the capital is finite. Summing the nonnegative fairness identities
gives fairness, and increasing finite partial approximations give
lower semicomputability.

For each level containing X a prefix of X lies entirely inside
the level. At that prefix and all later prefixes its conditional
probability is one. Choose a common prefix long enough for any
given finite number of levels. The total capital from then onward
is at least their number. We have actually constructed a strategy
tending to infinity on every captured sequence.

### Lemma 12.4. Synchronizing permanent gains

The quantifiers in the last argument deserve a separate proof.
Suppose each account eventually pays at every later time. For
each m there is a stage after which all accounts below m pay.
Induct on m. Use time zero at m zero. At a successor take the
maximum of the old threshold and the one for the new account.
This lemma does not require a computable threshold.
-/

def Permanent (P : Nat → Nat → Prop) : Prop :=
  ∀ i, ∃ s, ∀ t, s ≤ t → P i t

theorem synchronized_gain {P : Nat → Nat → Prop} (h : Permanent P)
    (m : Nat) : ∃ s, ∀ t, s ≤ t → ∀ i, i < m → P i t := by
  induction m with
  | zero =>
    refine ⟨0, ?_⟩
    intro t ht i hi
    omega
  | succ m ih =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨r, hr⟩ := h m
    refine ⟨max s r, ?_⟩
    intro t ht i hi
    by_cases e : i = m
    · rw [e]
      exact hr t (by omega)
    · exact hs t (by omega) i (by omega)

theorem rising_capital {P : Nat → Nat → Prop} {v : Nat → Nat}
    (h : Permanent P)
    (credit : ∀ m t, (∀ i, i < m → P i t) → m ≤ v t) :
    ∀ m, ∃ s, ∀ t, s ≤ t → m ≤ v t := by
  intro m
  obtain ⟨s, hs⟩ := synchronized_gain h m
  exact ⟨s, fun t ht => credit m t (hs t ht)⟩

/-!
### Exercise 12.5. Fleeting gains

Level 3. Suppose each account pays at least once. Can we still
deduce simultaneous payment of the first two accounts? Give a
counterexample and explain which step of the betting proof protects
it against this failure.

Hint. Assign each account its own time and no other.

Solution. Let account i pay exactly at time i. Every account pays,
yet accounts zero and one never pay together. Taking a maximum
of payment times would be invalid. In the test construction,
containment of a cylinder in an open set persists under further
extension of the prefix. This persistence gives the stronger
eventual hypothesis used in the synchronization lemma.
-/

theorem fleeting :
    ∃ P : Nat → Nat → Prop,
      (∀ i, ∃ t, P i t) ∧ ¬ ∃ t, P 0 t ∧ P 1 t := by
  refine ⟨fun i t => i = t, fun i => ⟨i,rfl⟩, ?_⟩
  rintro ⟨t, h, k⟩
  omega

/-!
### Exercise 12.6. A ceiling somewhere in the accounts

Level 3. Suppose a capital sequence stays at or below B and that
the first m accounts, whenever simultaneously active, guarantee
capital at least m. Can every account become permanently active?

Hint. Synchronize enough accounts to exceed the ceiling by
exactly one unit. There is no need to determine their individual
activation times.

Solution. If every account eventually stayed active, the rising
capital lemma applied to B+1 would give a time s from which
capital was at least B+1. Evaluate the guarantee at s itself.
This contradicts the ceiling. Note the logical strength of the
conclusion. It rules out the collective permanence assumption
without giving an algorithm for locating a failing account.
-/

theorem bounded_accounts {P : Nat → Nat → Prop} {v : Nat → Nat}
    (B : Nat) (bound : ∀ t, v t ≤ B)
    (credit : ∀ m t, (∀ i, i < m → P i t) → m ≤ v t) :
    ¬ Permanent P := by
  intro h
  obtain ⟨s, hs⟩ := rising_capital h credit (B+1)
  have hi := hs s (Nat.le_refl _)
  have lo := bound s
  omega

/-!
## 13. Allocating descriptions online

A stream of requests asks for fresh binary words of specified lengths.
The words already issued may never be changed. Can we guarantee
success when the total Kraft weight of the requests is at most one?

### Definition 13.1. A coding request

A request consists of a nonnegative integer length and a finite
output word. To honor it, issue a new input of that length with the
given output. The issued inputs must be prefix-free. Repeated
outputs are harmless. Repeated inputs are forbidden. Each occurrence
of a request, including an exact repetition, incurs its own weight.

If all lengths were known and finite in number, one could sort them
and allocate consecutive dyadic intervals from the left. At each
step all earlier interval sizes would be integer multiples of the
next size. The next start would therefore be correctly aligned.
Waiting to sort an infinite enumeration would defeat the purpose.

### Theorem 13.2. The Kraft–Chaitin construction

For any c.e. list of requests of total weight at most one there
is a prefix-free partial computable machine honoring them all.
The construction is uniform in the enumeration.

Proof. Maintain a finite collection of free words. Their cylinders
are disjoint and form the complement of the cylinders already
issued. Maintain also that no two free words have the same length.
Start with just the empty word free.

For a request of length n, choose a longest free word of length
at most n. Remove it. If its length is n, issue it. Otherwise
extend it by zeros until the required length is reached and issue
that extension. At each extension put the unused child ending
in one back on the free list.

The new free words have one length each, starting immediately after
the selected length and ending at n. None of these lengths was
previously free because the chosen eligible word was longest.
Splitting a cylinder partitions it exactly. Consequently the free
cylinders remain disjoint, cover the unused portion, and have
distinct lengths. The new issued cylinder lies inside the unused
portion and therefore cannot be comparable with any earlier word.

It remains to prove that an eligible word exists. Just before
payment the unused measure is at least the cost of the pending
request. If all free lengths exceeded n, the finite free list would
contain at most one word at each of the lengths n plus one through
some finite maximum. Its total weight would be strictly smaller
than 2 to the power minus n by the finite geometric series. An empty
list gives the same contradiction. This proves success at every
finite stage.

To run the machine on a given string, simulate the enumeration and
the allocations. Return the assigned output when the string is
issued. On any unissued input this simulation runs forever. This is
a partial algorithm and its domain is exactly the prefix-free list
of issued inputs.

### Lemma 13.3. The last unit of free space

Measure the price of the requested word in units at a horizon k
levels deeper. Its price is 2^k units. A collection with at most
one smaller slot at each of those k levels occupies at most 2^k
minus one units. The function fineSpace reads a flag for each
successive depth. When the horizon is extended by one, previous
units double and the new flag contributes at most one. Inductively
the previous deficit therefore doubles before the final flag
can consume a single unit.

The second identity prices a split. Splitting a node through k
further levels leaves siblings of total price slots k and a final
unit. The proof records the exact arithmetic used by the algorithm.
The representation of arbitrary machine enumerations remains outside
this calculation.
-/

def fineSpace (used : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k+1 => 2 * fineSpace used k + if used k then 1 else 0

theorem too_fine (used : Nat → Bool) (k : Nat) :
    fineSpace used k < 2^k := by
  induction k with
  | zero => simp [fineSpace]
  | succ k ih =>
    rw [fineSpace, Nat.pow_succ]
    split <;> omega

theorem eligible_slot {used : Nat → Bool} {k free : Nat}
    (canPay : 2^k ≤ free) : free ≠ fineSpace used k := by
  have h := too_fine used k
  omega

theorem split_price (k scale : Nat) :
    scale * slots k + scale = scale * 2^k := by
  rw [← remaining_slot, Nat.mul_add, Nat.mul_one]

/-!
### Exercise 13.4. Why take the longest eligible word?

Level 3. Process lengths three, three, one. Show that a rule always
choosing a shortest eligible free word can fail despite a legal
budget, and give the correct allocation.

Hint. Draw both halves of the root after issuing 000. If the next
choice touches the other half, can either half be issued intact?

Solution. After 000 the free list is 1, 01, 001. Taking 1 next
can issue 100, leaving both halves occupied. Neither length-one
word is now available. The proper rule chooses 001 for the second
request and can still issue 1 for the third. The weight is six
eighths. The next check certifies both lists of lengths and the
relevant free-space obstruction for the bad allocation.
-/

theorem wrong_choice :
    bill 3 [3,3,1] = 6 ∧ bill 3 [2,3,2,3] = 6 ∧
    (∀ d ∈ [2,3,2,3], 1 < (d : Nat)) ∧
    (1 : Nat) ∈ [1,2] := by decide

/-!
### Exercise 13.5. Filling every fine slot

Level 2. In the fine-space computation set every indicator to
true. Show that the resulting sum is exactly one unit short
of the first eligible slot at every depth. Explain why this
prevents a stronger uniform bound.

Hint. The recurrence doubles an old sum and adds one. Compare
what happens to the missing unit.

Solution. At depth zero there is no fine slot and one missing
unit. If a sum s lacks one unit at depth k, doubling gives a
shortfall of two at depth k+1. The newly included slot fills one
of these two units. The new shortfall is exactly one. No bound
with a uniform shortfall of two can hold, even at arbitrarily
large finite depths.
-/

theorem all_fine (k : Nat) :
    fineSpace (fun _ => true) k + 1 = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [fineSpace, Nat.pow_succ]
    change 2 * fineSpace (fun _ => true) k + 1 + 1 = 2^k * 2
    omega

/-!
## 14. The cost of naming an output

A short description has meaning only in a language. A language
designed around one favorite string can give it a one-bit name.
The question is what happens when a single language has to compete
with every algorithm at once.

### Definition 14.1. Two kinds of complexity

A machine is a partial computable function from binary words to
binary words. Its complexity of x is the least length of an input
on which it outputs x. If no such input exists we regard the value
as infinite. A prefix-free machine has prefix-free domain. The
restriction is on successful inputs, not on the outputs.

Fix effective enumerations of all machines and of all prefix-free
machines. For the latter start from the former, dovetail halting
computations, and keep a newly seen input only if incomparable
with all previously kept inputs. Ignore repeated discoveries of
an input. This produces only prefix-free domains and leaves
already prefix-free machines unchanged. It also gives an effective
simulation by waiting for an accepted input.

### Theorem 14.2. Invariance

There exists a prefix-free machine U such that for every prefix-free
machine M there is a constant c with complexity under U at most
complexity under M plus c on every output of M.

Proof. Read a row index e in unary as e ones followed by a zero.
Feed the remaining input to row e. Different row headers are
incomparable. Within one row, comparability would give comparable
successful inputs to its prefix-free machine. The simulator is thus
prefix-free. Every successful description in row e is lengthened by
exactly e plus one. Apply this to a shortest one.

The same simulation without filtering gives an optimal plain machine,
whose domain need not be prefix-free. Fix simulators of these forms.
Write K(x) for the prefix-free complexity and C(x) for the plain
complexity. Simulating the identity gives a finite plain complexity
for every word. A prefix-free printer can read the length in unary
followed by exactly that many bits, rejecting excess input. Thus K
is finite too. Any two optimal machines of the same kind give
complexities differing by at most a constant. Apply each optimality
property to the other machine and take the larger of the two costs.

For statements up to a bounded additive term we write O(1). Unless
explicitly stated, the term is independent of the word and of its
length. It may depend on a fixed algorithm. Changing that algorithm
with the input would invalidate the notation.

### Proposition 14.3. Bounded changes of complexity

Define the bounded-deficiency property of a stream to mean that
some constant b makes every prefix length n at most its complexity
plus b. If a complexity comparison charges at most c extra bits
to translate from L to K, then a lower bound using K transfers to
L by adding c to the deficiency allowance. Comparisons in both
directions give equivalence. This is the arithmetic behind
machine independence of the next chapter.
-/

abbrev Profile := Stream → Nat → Nat

def Incompressible (K : Profile) (x : Stream) : Prop :=
  ∃ b : Nat, ∀ n, n ≤ K x n + b

def Overhead (K L : Profile) (c : Nat) : Prop :=
  ∀ x n, K x n ≤ L x n + c

theorem combine_costs {K L M : Profile} {c d : Nat}
    (h : Overhead K L c) (g : Overhead L M d) :
    Overhead K M (c+d) := by
  intro x n
  have a := h x n
  have b := g x n
  omega

theorem lower_transfer {K L : Profile} {c : Nat}
    (h : Overhead K L c) {x : Stream} (ok : Incompressible K x) :
    Incompressible L x := by
  obtain ⟨b, hb⟩ := ok
  refine ⟨c+b, ?_⟩
  intro n
  have a := hb n
  have u := h x n
  omega

theorem invariant {K L : Profile} {c d : Nat}
    (h : Overhead K L c) (g : Overhead L K d) (x : Stream) :
    Incompressible K x ↔ Incompressible L x :=
  ⟨lower_transfer h, lower_transfer g⟩

/-!
### Theorem 14.4. Why shortest descriptions cannot be computed

The function K is upper semicomputable and uncomputable.

Proof. Run all computations in parallel. Whenever a shorter
description of the given word appears, lower the current upper
bound. We may start from the explicit printer bound above.
Eventually a shortest program appears. There need be no signal
that the current record is final.

Fewer than 2^m programs have length strictly below m. Hence some
word of length m has K at least m. If K were computable, the
lexicographically first such word would be a computable function
of m. A self-delimiting description of m suffices to output it.
For example encode the binary expansion of m plus one by giving
its length in unary followed by its bits. The total length is
at most twice the integer part of log(m+1) plus three. Add a
fixed simulation cost. This is less than m for sufficiently
large m, contradicting the choice of the word. One can see the
last comparison simply by taking m through powers of two.

### Exercise 14.5. A machine chosen after the data

Level 2. For each positive n, suppose an observer is allowed to
choose a new machine giving one specified n-bit word an empty
description. Does invariance give a uniform constant for those
machines? Give a numerical obstruction using the lower bound
for an incompressible n-bit word.

Hint. First choose a word of complexity at least n and only
then define the favorite-output machine.

Solution. Its empty description has length zero. A constant c
covering this machine on its favorite output must be at least n.
Taking n equal to c plus one defeats a proposed uniform c.
This does not contradict Theorem 14.2, where the machine was
chosen before the constant. The arithmetic below also counts
the plain programs shorter than m using the recurrence of
Chapter 8.
-/

theorem short_inputs (m : Nat) : slots m < 2^m := by
  have h := remaining_slot m
  omega

theorem no_global_header (c : Nat) :
    ∃ n : Nat, ∀ L : Nat, n ≤ L → ¬ L ≤ 0+c := by
  refine ⟨c+1, ?_⟩
  intro L h
  omega

/-!
### Exercise 14.6. One bound for two translators

Level 2. Two machines admit simulations with overheads c and
d in the two directions. Find a single constant bounding each
cost by the other cost plus that constant. Work with natural
number inequalities so that no difference can silently truncate.

Hint. Both old constants must remain admissible. Addition of
natural numbers preserves order.

Solution. Use the larger of c and d. Increase the allowance
on the right in each inequality to that maximum. There is no
need to run the translators in sequence, which would incur
the sum of their costs. The conclusion is uniform in the
stream and the prefix length. Those variables may be chosen
after the common allowance has been fixed.
-/

theorem common_overhead {K L : Profile} {c d : Nat}
    (h : Overhead K L c) (g : Overhead L K d) :
    Overhead K L (max c d) ∧ Overhead L K (max c d) := by
  constructor
  · intro x n
    have u := h x n
    omega
  · intro x n
    have u := g x n
    omega

/-!
## 15. Randomness and incompressible prefixes

We can now ask whether the length of a shortest program, with
no visible probability calculation, detects the same exceptional
sequences as a universal test.

### Theorem 15.1. Levin–Schnorr

A sequence X is Martin-Löf random if and only if there is a
constant b such that for every n the prefix of length n has
prefix-free complexity at least n minus b.

Proof of the first implication. For each natural b list the
cylinders of words u with a description p satisfying

length(p) + b < length(u).

A halting computation is positive evidence, so one enumeration
works uniformly for all b. Charge the cylinder to its program.
Each charge is at most 2 to the power minus b times the weight
of that program. A program has a single output, and the domain
of U is prefix-free. Its total weight is at most one. Indeed
every finite subset has weight at most one by the finite Kraft
inequality, and the full nonnegative sum is the supremum of the
finite sums. Overlaps only decrease the measure of the union.
Thus these levels form a Martin-Löf test. Escaping one level
gives the claimed lower bound for every prefix.

### The disjoint enumeration problem

For the reverse implication a small union has to be turned into
a small sum. The words in the enumeration of an open set need not
be prefix-free. Throwing away a newly issued word whenever an old
word extends it would lose part of the set.

When a new word arrives, subtract the finite union already covered
from its cylinder. The difference is clopen. At a common depth
at least all the relevant lengths, list just the words extending
the new one that have no earlier listed prefix. They are pairwise
incomparable and disjoint from every previously emitted cylinder.
At the end of this update the union agrees exactly with the
original stage. Iteration gives a c.e. prefix-free list with
precisely the desired union, uniformly in the input enumeration.

### Proof of the reverse implication

Suppose a test catches X. At each even level 2k with k positive,
disjointize that level by the preceding algorithm. For each
emitted word u ask for a description of u of length equal to
its length minus k. This is nonnegative. A single cylinder
contained in that level has measure at most 2 to the power
minus 2k, so the word has length at least 2k.

The combined request weight at level 2k is the measure of that
level multiplied by 2^k, hence at most 2 to the power minus k.
Summing over k starting at one costs at most one. Even if the
same output is requested on many levels, the total cost just
computed already includes those repetitions. Theorem 13.2 gives
one prefix-free machine for all levels. Let c be its simulation
cost in U.

For every k a prefix u of X appears at that level and has K at
most its length minus k plus c. Choosing k greater than b plus
c contradicts any proposed deficiency allowance b. This proves
the converse.

### Proposition 15.2. An interface between the two arguments

For a profile of natural costs define the short-description test
at b by existence of a prefix whose cost plus b falls below its
length. A stream escapes this test at some level exactly when it
is incompressible in the bounded-deficiency sense.

The abstract equivalence below takes two inputs. The family must
contain the short-description test. Every captured path must
permit arbitrarily large savings with a fixed compiler cost.
The two mathematical arguments just given supply these inputs
for the actual machines and tests. Keeping them as hypotheses
distinguishes the logical composition from the effective coding
theorem itself.
-/

def shorts (K : Profile) : Test :=
  fun b x => ∃ n, K x n + b < n

def Savings (K : Profile) (x : Stream) : Prop :=
  ∃ c : Nat, ∀ k : Nat, 0 < k →
    ∃ n, k ≤ n ∧ K x n ≤ n-k+c

theorem shorts_exact (K : Profile) (x : Stream) :
    Incompressible K x ↔ ¬ Captures (shorts K) x := by
  constructor
  · rintro ⟨b,h⟩ bad
    obtain ⟨n,small⟩ := bad b
    exact Nat.not_lt_of_ge (h n) small
  · intro ok
    apply Classical.byContradiction
    intro h
    apply ok
    intro b
    unfold shorts
    apply Classical.byContradiction
    intro no
    apply h
    refine ⟨b, ?_⟩
    intro n
    exact Nat.le_of_not_gt (fun lt => no ⟨n,lt⟩)

theorem savings_break_bound {K : Profile} {x : Stream}
    (s : Savings K x) : ¬ Incompressible K x := by
  obtain ⟨c,h⟩ := s
  rintro ⟨b,lower⟩
  obtain ⟨n,le,small⟩ := h (b+c+1) (by omega)
  have big := lower n
  omega

theorem coding_criterion {W : Nat → Test} {K : Profile}
    (test : ∃ i, W i = shorts K)
    (code : ∀ e x, Captures (W e) x → Savings K x)
    (x : Stream) : Avoids W x ↔ Incompressible K x := by
  constructor
  · intro ok
    obtain ⟨i,hi⟩ := test
    apply (shorts_exact K x).mpr
    rw [← hi]
    exact ok i
  · intro inc e caught
    exact savings_break_bound (code e x caught) inc

/-!
### Exercise 15.3. Recovering the lost bits

Level 4. A proposed description at level 2k has length n minus k
and the simulator spends c further bits. Give a value of k that
defeats a deficiency allowance b, including the boundary case
b and c both zero. Why must the proof know that n is at least k?

Hint. Rearrange the desired strict inequality before subtracting
natural numbers.

Solution. We want n minus k plus c plus b strictly below n.
Choose k equal to b plus c plus one. This works even for zero
overhead. Without the size condition, subtraction in the natural
numbers stops at zero. For example at n zero and k one the
supposed shorter length would also be zero. The cylinder budget
in the proof gives the stronger condition n at least 2k.
-/

theorem saving_margin {n b c k : Nat}
    (room : 2*k ≤ n) (gap : b+c < k) :
    n-k+c+b < n := by omega

theorem saturated_subtraction :
    ¬ (0 : Nat) - 1 < 0 := by decide

/-!
### Exercise 15.4. Translating a bad prefix

Level 3. Suppose K costs at most c more bits than L on each
prefix. A path has a short L-description at allowance b+c.
Prove that the same prefix witnesses failure for K at allowance
b. What happens if the original comparison is an equality with
the length instead of a strict saving?

Hint. Keep the witness in view. Reorder the three summands
after applying the overhead bound.

Solution. Choose the length n witnessing the short L-description.
The K-cost plus b is bounded by the L-cost plus c plus b,
which is strictly below n. The original witness works. At an
endpoint the resulting inequality might be equality. With
identical costs, zero overhead and a cost exactly n at every
length, every prefix reaches the endpoint at allowance zero
and none crosses it.
-/

theorem translate_deficit {K L : Profile} {c : Nat}
    (h : Overhead K L c) (x : Stream) (b : Nat)
    (bad : shorts L (b+c) x) : shorts K b x := by
  obtain ⟨n, small⟩ := bad
  have e := h x n
  exact ⟨n, by omega⟩

/-!
## 16. When many programs say the same thing

A shortest program contributes a certain probability of producing
its output when input bits are fair. Could the combined weight of
longer descriptions make that output arbitrarily more likely than
its shortest description suggests? The answer depends on using a
fixed optimal language.

### Definition 16.1. Discrete semimeasures

A discrete semimeasure assigns a nonnegative real m(x) to each
finite word, with sum over all finite words at most one. These
values concern separate outcomes. There is no requirement that
the mass of a word dominate the masses of its two extensions.
That would be a different, tree-based convention.

For a prefix-free machine M add the weights of all successful
programs producing x. Call the result m(M,x). The sum over
outputs is at most one by Kraft's inequality. Dovetailing the
computations and adding a weight just once at discovery gives
a lower semicomputable semimeasure. Missing mass represents
inputs on which no program is ever recognized.

### Lemma 16.2. Turning mass into descriptions

Let m be any lower semicomputable discrete semimeasure. Then
K(x) is at most minus log m(x) plus a constant independent of
x whenever m(x) is positive.

Proof. For every x and every nonnegative k, issue one request
of length k plus one when the approximation to m(x) strictly
exceeds 2 to the power minus k. Keep a record so each pair
issues at most one request. The strict comparison makes every
true request eventually visible. For fixed x of positive mass
let j be the first true exponent. The total price at this x is
the geometric sum starting at 2 to the power minus (j+1), equal
to 2 to the power minus j. This is strictly less than m(x).
A zero mass gives no requests. The combined price is at most one.

Theorem 13.2 gives a machine honoring the requests. The first
true exponent is the integer part of minus log m(x) plus one,
even at equality with a power of two. Its requested length is
therefore at most minus log m(x) plus two. Add the fixed cost of
simulating this one allocation machine.

### Theorem 16.3. The coding theorem

For the fixed optimal prefix-free machine U, the values K(x)
and minus log m(U,x) differ by a bounded additive amount.

Indeed the mass of a shortest program alone gives m(U,x) at
least 2 to the power minus K(x). Taking negative logarithms
reverses this inequality. The other direction is Lemma 16.2
with the particular semimeasure m(U,·). Every word has at least
one program under U, so the logarithm is always defined.

It follows that for each lower semicomputable discrete semimeasure
m there is a positive constant c such that m(U,x) is at least
c times m(x) for all x. Combine Lemma 16.2 for m with the
shortest-program contribution in m(U,·) and exponentiate. At a
zero mass the desired comparison is automatic.

### A finite calculation with the same charges

Scale all prices by 2^h and consider a threshold at level j no
greater than h. The requests at lengths j plus one through h have
total cost 2 to the power h minus j, less one unit. In the code
the exponent is the whole difference. The identity follows by
peeling off the largest term. The final unit is just the exact
mass still available for the infinite tail.
-/

def ladder : Nat → Nat
  | 0 => 0
  | n+1 => 2^n + ladder n

theorem ladder_cost (n : Nat) : ladder n + 1 = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ladder, Nat.pow_succ]
    omega

theorem price_below_mass {mass j h : Nat}
    (crossed : 2^(h-j) < mass) : ladder (h-j) + 1 < mass := by
  rw [ladder_cost]
  exact crossed

/-!
### Exercise 16.4. An exact threshold

Level 3. Take m(x) equal to one eighth. What is the first
threshold passed and what total mass is spent on x? What false
inference would result from waiting for a lower approximation
to equal one eighth?

Hint. Consider approximations strictly below the limit at every
finite stage.

Solution. The first threshold strictly passed is one sixteenth,
corresponding to k equal to four. The first description has length
five. The infinite bill is one sixteenth. An increasing rational
sequence may approach one eighth without ever attaining it, so
equality need never be observed. At horizon eight the four issued
lengths through eight cost fifteen units. The unseen tail is one
more unit out of 256.
-/

theorem eighth_example :
    2^(8-3) = (32 : Nat) ∧ 2^(8-4) < (32 : Nat) ∧
    bill 8 [5,6,7,8] = 15 ∧ ladder 4 + 1 = 16 := by decide

/-!
### Exercise 16.5. Adding two truncated ladders

Level 2. Show that the first m steps of the dyadic ladder and
a copy of the first n steps magnified by 2^m exactly tile the
first m+n steps. Derive the identity without using subtraction.

Hint. Add one unit to both sides. Absorb the unit into the
first ladder, then factor out a common power.

Solution. On the left the added unit completes the power 2^m.
Combining that power with the second summand gives 2^m times
one plus the n-step sum, with the latter two terms grouped.
This is 2^m times 2^n. The right side also becomes that power
by the ladder formula. Cancel one. In particular the argument
also works if either part has no steps.
-/

theorem two_ladders (m n : Nat) :
    ladder m + 2^m * ladder n = ladder (m+n) := by
  have h := ladder_cost (m+n)
  rw [Nat.pow_add, ← ladder_cost n, Nat.mul_add, Nat.mul_one] at h
  have g := ladder_cost m
  omega

/-!
## 17. A random number defined by a program

The probability that a universal prefix-free machine ever finishes
is specified by one finite mathematical definition. Its binary
digits nevertheless pass every Martin-Löf test.

### Definition 17.1. The halting probability

Let Ω be the sum of 2 to the power minus the program length over
the domain of our universal prefix-free machine U. Equivalently
sum m(U,x) over all outputs. A random input stream has some
successful prefix exactly on the disjoint union of these program
cylinders, so Ω is the probability of this event. The domain is
nonempty, and Kraft bounds Ω by one. Finite-stage sums Ω(s)
give a computable increasing rational approximation.

The choice of U matters. In our construction a fixed header
simulates every program in a given prefix-free row. In particular
a row can simulate an arbitrary ordinary algorithm on input e,
using a self-delimiting encoding of e and halting precisely when
the simulated algorithm halts. Deciding the domain of U would
therefore decide the ordinary halting problem.

### Lemma 17.2. The remaining mass test

Once the difference between Ω and a stage sum is strictly less
than 2 to the power minus n, every successful program of length
at most n has been seen. An unseen such program would contribute
at least the entire threshold.

If Ω were computable, one could find that stage for any n.
Compute a rational upper bound on Ω of error less than half the
threshold, then wait until its gap above the stage sum is strictly
less than the threshold. This terminates by convergence. It would
decide the domain of U on an arbitrary input by taking n equal
to its length. Hence Ω is uncomputable. In particular it is
strictly below one and is not a dyadic rational.

Given the first n binary digits of Ω, let q be the value of
those digits followed by zeros. Non-dyadicity gives the strict
inequalities

q < Ω < q + 2^(−n).

Wait until Ω(s) exceeds q. The remaining mass is then strictly
less than the threshold. Notice that waiting for the next
increase after seeing many quiet stages would give no comparable
certificate.

The following arithmetic form uses a common denominator. The
total fits strictly below the next endpoint, while an omitted
large item would move it to at least that endpoint. This is a
finite implication. It does not represent Ω itself in Lean.
-/

theorem no_unseen {lo width paid total item : Nat}
    (past : lo ≤ paid) (upper : total < lo+width)
    (unseen : paid+item ≤ total) : item < width := by
  omega

theorem no_short_unseen {lo paid total d n h : Nat}
    (past : lo ≤ paid) (upper : total < lo+2^(h-n))
    (unseen : paid+2^(h-d) ≤ total) : n < d := by
  have small := no_unseen past upper unseen
  apply Nat.lt_of_not_ge
  intro hd
  exact Nat.not_le_of_gt small
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))

/-!
### Theorem 17.3. Randomness of Ω

From the first n digits compute an n-bit string y missing from
the outputs of programs strictly shorter than n. Use the procedure
above to settle the finite halting question, then choose the first
missing word in lexicographic order. There are only 2^n minus one
possible shorter programs and 2^n candidate words. Therefore
K(y) is at least n.

The map taking a digit string to this missing output is partial
computable. On false guesses it may wait forever, which is
permitted. Composing it with U on a shortest description of the
true prefix gives a prefix-free machine, since its domain is a
subset of the domain of U. Optimality gives a fixed c with K(y)
at most the complexity of the prefix plus c. Thus the prefix
complexity is at least n minus c for every n. Apply Theorem 15.1.

The fixed compiler does not need a second input telling it n.
It reads n from the length of the output of the first simulation.
Paying for n separately would introduce an unbounded term and
spoil this argument.
-/

theorem missing_output_transfer (K : Profile) (x : Stream)
    (size : Nat → Nat) (c : Nat)
    (missing : ∀ n, n ≤ size n)
    (compute : ∀ n, size n ≤ K x n + c) :
    Incompressible K x :=
  ⟨c, fun n => Nat.le_trans (missing n) (compute n)⟩

/-!
### Exercise 17.4. The endpoint error

Level 3. In a budget measured in sixteenths, the current total
is eight and the certified upper endpoint is ten. Can we rule
out an unseen item of size two when the endpoint is inclusive?
What changes with a strict upper bound?

Hint. Try putting exactly one item in the remaining gap.

Solution. With an inclusive bound take the final total ten.
An unseen item of size two fits exactly. A strict upper bound
excludes it by Lemma 17.2. This distinction is why the true
prefix interval and the possible ambiguity of a terminating
binary expansion received attention.
-/

theorem inclusive_endpoint :
    ∃ z : Nat, z ≤ 10 ∧ 8+2 ≤ z := ⟨10, by decide⟩

/-!
### Exercise 17.5. Two items in an uncertainty interval

Level 3. A remaining probability interval has width w in
integer units. A partial sum has reached its left endpoint
and the total is strictly below its right endpoint. Show
that two unseen contributions, each at least half the width,
cannot both remain. State the disjointness assumption needed
to apply this to actual programs.

Hint. Treat the sum of the two contributions as a single
unseen item. Double all comparisons to avoid rounding.

Solution. If both remain and their masses can be added, the
unseen-item estimate puts their sum strictly below w. Doubling
the lower bounds puts twice their sum at or above twice w, a
contradiction. The programs must name distinct, disjoint input
cylinders and neither must already be included in the stage
sum. Two observations of the same computation do not qualify.
-/

theorem two_unseen {lo w paid total a b : Nat}
    (past : lo ≤ paid) (hi : total < lo+w)
    (largeA : w ≤ 2*a) (largeB : w ≤ 2*b) :
    ¬ paid + (a+b) ≤ total := by
  intro h
  have small := no_unseen past hi h
  omega

/-!
## 18. Comparing two left-c.e. approximations

Two increasing rational sequences may each be extremely slow.
Counting the number of steps they take is a poor comparison if
one enumeration can simply be slowed down. Instead compare what
remains unseen when corresponding stages have been reached.

### Definition 18.1. Solovay reducibility

For left-c.e. reals α and β, write α ≤S β if there are computable
nondecreasing rational approximations a(s) and b(s) to them and
a positive constant c such that for every s,

α − a(s) ≤ c (β − b(s)).

The choice of synchronized approximations is part of the witness.
The numerical relation on particular tails is transitive when the
middle approximation is literally shared. If the middle real has
two presentations a synchronization argument is required.

### Lemma 18.2. Synchronization

Suppose the first comparison uses b(s) and the second uses
b′(t) for the middle real β. If β is irrational, for each t
one can effectively find an s at least t, no smaller than its
previous chosen value, with b(s) greater than b′(t). Indeed
b′(t) is rational and strictly less than β. Waiting for the
strict comparison therefore terminates. Along the chosen stages
the first remaining β-tail is at most the second one. Multiplying
the two constants proves the composite comparison. The subsequence
a(s) still approaches its target because s is at least t.

If β is rational and α ≤S β, the first comparison gives an
algorithm computing α. Fix the rational value β and an integer
larger than the comparison constant. The error bound with this
integer tends effectively below any requested tolerance by waiting
for the computable rational difference β minus b(s) to be small
enough. If the final target γ is irrational, synchronize a lower
approximation of the computable α to be within a factor of its
remaining γ-tail. At stage t wait until the given approximation
to γ has risen strictly above its stage t value. The observed
increase is positive and at most the original tail. Approximate
α from below to error smaller than that increase, retaining the
running maximum. This gives the desired comparison. If γ is
rational, the definition as written needs special care.

### The rational endpoint convention

A constant approximation to a rational γ would force zero error
at every corresponding stage. The comparison asks only for the
existence of suitable approximations. Use γ minus 2 to the
power minus t and approximate the computable α from below to
that same precision. Running maxima preserve both monotonicity
and the bound. This resolves the rational case and proves
transitivity in the stated convention.

### Theorem 18.3. A maximal source of approximation error

Every left-c.e. real α between zero and one satisfies α ≤S Ω
for the universal machine of Chapter 17.

Proof. By Theorem 7.2 obtain an effective open event of measure
α. Disjointize its enumeration as in Chapter 15. Let M be a
machine halting exactly on the resulting prefix-free words,
returning a fixed output. A fixed universal simulation header
of length c embeds this domain in that of U, multiplying each
program weight by 2 to the power minus c.

Use the ordinary finite enumeration of halting programs for U.
For the approximation to α, count exactly the M words whose
simulations with this header have appeared so far. This is
computable by scanning the finite domain already discovered and
removing the fixed header from matching programs. Every word of
M eventually appears in this simulation. The missing programs
in the row still contribute their scaled weights to the missing
mass of Ω, so the desired factor is 2^c.

In this argument the header must give an actual simulation of
the whole machine. The bare assertion that complexities of outputs
are within a constant would say little about many different inputs
all producing the same fixed output.
-/

def TailControl (a b : Nat → Nat) (c : Nat) : Prop :=
  ∀ s, a s ≤ c * b s

theorem tail_chain {a b d e : Nat → Nat} {c k : Nat}
    (ab : TailControl a b c) (de : TailControl d e k)
    (stage : Nat → Nat) (sync : ∀ t, b (stage t) ≤ d t) :
    TailControl (fun t => a (stage t)) e (c*k) := by
  intro t
  have h := Nat.le_trans (sync t) (de t)
  rw [Nat.mul_assoc]
  exact Nat.le_trans (ab _) (Nat.mul_le_mul_left _ h)

theorem included_tail {a b : Nat → Nat} {c : Nat}
    (row : ∀ s, ∃ rest, a s + rest = 2^c * b s) :
    TailControl a b (2^c) := by
  intro s
  obtain ⟨r,hr⟩ := row s
  omega

/-!
### Exercise 18.4. Why a shared middle tail matters

Level 3. Give numerical data with a at most b and d at most e
but a greater than e, then identify a sufficient extra comparison.
State why a counterexample at a single stage is not a proof
against transitivity of the reducibility.

Hint. Try two very different values of the two middle entries.

Solution. Take a and b equal to nine and d and e equal to one.
The missing comparison is b at most d, which permits ordinary
transitivity. The definition permits us to change the stages and
even the approximations. Failure of one choice has no force
against an existential assertion about all possible choices.
The Lean results here isolate the arithmetic on scaled tails.
-/

theorem unmatched_tails :
    ∃ a b d e : Nat, a ≤ b ∧ d ≤ e ∧ e < a :=
  ⟨9,9,1,1,by decide⟩

/-!
### Exercise 18.5. Changing the clock

Level 2. Assume a fixed stagewise comparison of two nonnegative
integer tails. Prove that substituting the same stage map in
both tails preserves the constant, even when the map is not
monotone. Explain where a genuine subsequence argument would
need an extra condition.

Hint. Separate the inequality at a particular time from any
assertion about a limiting real.

Solution. At time t apply the old comparison at the chosen
stage s(t). Neither order nor growth is needed for this single
inequality. To retain convergence to an intended limit under
arbitrary convergent input sequences one needs s(t) to tend
to infinity. The constant map zero might only see the first
approximation. For a nondecreasing lower approximation one
also usually chooses the new clock nondecreasing.
-/

theorem retime {a b : Nat → Nat} {c : Nat}
    (h : TailControl a b c) (s : Nat → Nat) :
    TailControl (fun t => a (s t)) (fun t => b (s t)) c :=
  fun t => h (s t)

/-!
## 19. When a probability must be computable

The universal test can absorb all failing programs because its
measure need only be bounded. What happens if the observer must
also supply an algorithm computing the actual amount spent?

### Definition 19.1. Two intermediate requirements

A Schnorr test is a Martin-Löf test whose level measures are
uniformly computable reals. A sequence is Schnorr random if
it escapes some level of every Schnorr test. A computable
martingale here means a nonnegative fair strategy with uniformly
computable real values. A sequence is computably random if none
of these strategies has unbounded capital on it.

One must be careful with the word uniformly. A sequence of
rational probabilities can consist entirely of computable
numbers without having a single algorithm giving the required
approximations in terms of the index.

### Lemma 19.2. Computing a section of a known price

If an effectively open set G has computable measure, then the
measure of its intersection with C(u) is computable uniformly
in u, given the enumeration and the measure algorithm.

Indeed approximate the measures inside C(u) and outside it from
below. Their sum is the known total, so an upper bound for the
total minus the current lower bound for the outside gives an upper
bound for the inside. Wait until the inside bounds agree within
the requested tolerance. The approximations converge to the same
limit. The complement of the cylinder is clopen, which makes the
outside enumeration possible.

### Theorem 19.3. The implication chain

Every Martin-Löf random sequence is computably random, and every
computably random sequence is Schnorr random.

Proof. A computable real-valued nonnegative martingale is lower
semicomputable. Apply Theorem 12.3.

For the second implication suppose that a Schnorr test captures
X. Use the sum of conditional probabilities from Theorem 12.3.
Each summand at a given word u is now computable uniformly in the
word and level by Lemma 19.2. Let l be the length of u. The sum
from level N onward is at most 2^l times the geometric tail
starting at 2 to the power minus N. The bound equals
2^(l+1−N).

For precision 2 to the power minus k take N equal to l plus k
plus two. The omitted part is at most half the available error.
Approximate the first N terms each with error less than the
other half divided by N. Their sum is within the requested
precision. Hence the martingale is computable, and the original
success argument is unchanged. Its existence contradicts
computable randomness.

This proof shows exactly why the earlier construction using
arbitrary Martin-Löf tests need not supply a computable
martingale. The geometric tail is still available. Individual
conditional probabilities may have only lower approximations.
-/

theorem tail_precision (l k : Nat) :
    2^(l+k+2) = 2^(l+1) * 2^(k+1) := by
  rw [← Nat.pow_add, show l+k+2 = l+1+(k+1) by omega]

theorem price_window {inside outside total a b hi err : Nat}
    (split : inside + outside = total)
    (left : a ≤ inside) (right : b ≤ outside)
    (top : total ≤ hi) (close : hi ≤ a+b+err) :
    a ≤ inside ∧ inside ≤ a+err := by omega

/-!
### Exercise 19.4. Cheap levels without uniform prices

Level 4. Let A be a c.e. undecidable set. At level n report
the cylinder of n zeros if n enters A, and otherwise report
nothing. Is this a Schnorr test in its given presentation?
Must the sequences caught by it fail Schnorr randomness?

Hint. Approximate the level measure to a quarter of the full
cylinder price. Then determine whether any sequence is caught.

Solution. Each measure is either zero or the full cylinder price.
An approximation to the indicated precision distinguishes these
values by comparing with half the price. Uniform computation would
therefore decide A. This presentation is not a Schnorr test.
Because A omits at least one number, some level is empty. No
sequence is caught, so the final implication is vacuous. The
machine property of the test and the set of sequences captured
were different questions.
-/

theorem empty_level {T : Test} {j : Nat}
    (empty : ∀ x, ¬ T j x) (x : Stream) : ¬ Captures T x :=
  fun bad => empty x (bad j)

/-!
### Exercise 19.5. A two-sided price trap

Level 3. A disjoint pair of events has combined price at most
H. Both prices are known from below, with estimates a and b.
Suppose H is at most a+b+e. Show simultaneously that neither
estimate is low by more than e. Can the two errors both equal
e if e is positive?

Hint. Keep both errors in their common sum. Bounding each
separately can conceal the answer to the second question.

Solution. Write the true prices as x and y. The sum of their
nonnegative errors is at most e by the upper bound. Dropping
either error gives the two individual conclusions. If both errors
equaled e, their sum would reach twice e. This is impossible
when e is positive. The result explains how a single stopping
criterion can give information on both sides of a cylinder.
-/

theorem shared_error {x y a b H e : Nat}
    (hx : a ≤ x) (hy : b ≤ y) (cost : x+y ≤ H)
    (stopAt : H ≤ a+b+e) :
    x ≤ a+e ∧ y ≤ b+e ∧
    (0 < e → x = a+e → y ≠ b+e) := by omega

/-!
## 20. What an oracle can reveal

The list of permitted observers is part of a randomness statement.
Allowing an observer to consult another sequence can make a
previously typical-looking path perfectly predictable.

### Definition 20.1. Relative tests

An oracle program may ask for the bit of an auxiliary sequence A
at any natural index. A finite computation makes only finitely many
queries. It therefore runs identically with any oracle agreeing on
a sufficiently long initial segment of A. This is a local statement
about one terminating computation. It gives no single bound on the
queries in an entire enumeration.

A Martin-Löf test relative to A is a sequence of open sets enumerated
uniformly using oracle A, with the ordinary numerical budgets.
A sequence random relative to A escapes some level of every such
test. One sometimes writes MLR(A) for this class.

### Proposition 20.2. More information, fewer randoms

If A is computable from B, every sequence random relative to B
is random relative to A. Replace each query to A by the computation
using B. Every finite successful enumeration step can be reproduced
because that computation is total for oracle B. All the open events
and their budgets are unchanged. Relative randomness in particular
implies ordinary randomness. If A itself is computable, the two
notions coincide.

No sequence is random relative to itself. Its own oracle supplies
the prediction at every position, giving the one-word tests of
Chapter 2. The same argument works for every stream computable
from the oracle. Even a random sequence can supply information
that destroys its own relative randomness.

The next code states test inclusion in terms of the actual events
that the rows enumerate. It deliberately requires neither a
one-to-one translation of indices nor a uniform cost in running
time. It proves composition and the direction of the implication.
-/

def Simulates (strong weak : Nat → Test) : Prop :=
  ∀ i, ∃ j, strong j = weak i

theorem simulate_chain {A B C : Nat → Test}
    (ab : Simulates A B) (bc : Simulates B C) : Simulates A C := by
  intro i
  obtain ⟨j, hj⟩ := bc i
  obtain ⟨k, hk⟩ := ab j
  exact ⟨k, hk.trans hj⟩

theorem simulate_avoids {A B : Nat → Test} (ab : Simulates A B)
    {x : Stream} (ok : Avoids A x) : Avoids B x := by
  intro i hit
  obtain ⟨j, hj⟩ := ab i
  apply ok j
  rw [hj]
  exact hit

def guessTest (x : Stream) : Test :=
  fun n y => rings (predict x n) y

theorem oracle_predicts {A : Nat → Test} {x : Stream}
    (has : ∃ e, A e = guessTest x) : ¬ Avoids A x := by
  obtain ⟨e, he⟩ := has
  intro ok
  apply ok e
  rw [he]
  exact (caught_iff x x).mpr rfl

/-!
### Exercise 20.3. Finite advice

Level 3. Fix a finite list of exceptional coordinates and prescribe
which ones should be flipped. Does applying this change to a
Martin-Löf random sequence preserve randomness, even if the finite
list was chosen by examining the sequence?

Hint. For any one fixed finite list the transformation is computable
and is its own inverse.

Solution. The inverse image of a cylinder is a cylinder of the
same length with the prescribed bits flipped. The transformation
therefore pulls tests back to tests as in Chapter 11. Every finite
list can be hardcoded into some algorithm. For any given sequence
and the finite list actually chosen, the statement for that fixed
algorithm applies. There need be no algorithm choosing the list
uniformly. The same reasoning fails for an arbitrary infinite list.
The involution below is valid for every mask. Computability of the
mask is needed when translating test enumerations.
-/

def flipMask (m x : Stream) : Stream :=
  fun i => if m i then !(x i) else x i

theorem double_flip (m x : Stream) :
    flipMask m (flipMask m x) = x := by
  funext i
  cases h : m i <;> simp [flipMask, h]

/-!
### Exercise 20.4. Undoing a mask

Level 2. Show that if two masked streams are equal under one
fixed mask, the original streams agree. Argue separately why
one cannot draw this conclusion if each stream uses its own
mask. Where does computability enter?

Hint. Apply the same operation to both sides of the equality.
For the second part try two opposite constant streams.

Solution. Applying the mask a second time restores each original
stream by the involution law, hence they coincide. The all-zero
stream with the all-zero mask and the all-one stream with the
all-one mask both give zeros. Injectivity for a fixed mask is
pure algebra. To turn the inverse into an ordinary algorithm
for transforming tests, the mask must be available effectively.
-/

theorem cancel_mask (m x y : Stream) (h : flipMask m x = flipMask m y) :
    x = y := by
  have g := congrArg (flipMask m) h
  rw [double_flip, double_flip] at g
  exact g

/-!
## 21. Random pairs and sections

Let X and Y both be random. Is their interleaving necessarily
random? The pair consisting of X twice suggests why the answer
must involve dependence. The right extra condition is a relative
randomness statement.

### Definition 21.1. Joining two streams

The join X ⊕ Y takes its even bits from X and its odd bits from Y,
in order. We identify the space of pairs with the space of joins.
A rectangle C(u) times C(v) prescribes distinct coordinates in
the join and has measure 2 to the power minus the sum of the
two lengths. A cylinder of joins gives a rectangle by separating
even and odd coordinates. Converting in either direction is
effective. From a rectangle to a union of cylinders, fill the
unconstrained positions in all possible ways.

For an open set G of pairs write G(X) for its section at X,
the set of Y with the pair in G. Enumerating rectangles and
checking the first prefix with oracle X makes this an effectively
open set relative to X whenever G is effectively open.
-/

def weave (x y : Stream) : Stream :=
  fun n => if n % 2 = 0 then x (n/2) else y (n/2)

def evens (z : Stream) : Stream := fun i => z (2*i)
def odds (z : Stream) : Stream := fun i => z (2*i+1)

theorem extract_pair (x y : Stream) :
    evens (weave x y) = x ∧ odds (weave x y) = y := by
  constructor
  · funext i
    change weave x y (2*i) = x i
    rw [weave, show 2*i/2 = i by omega]
    simp [show 2*i % 2 = 0 by omega]
  · funext i
    change weave x y (2*i+1) = y i
    rw [weave, show (2*i+1)/2 = i by omega]
    simp [show (2*i+1) % 2 = 1 by omega]

theorem reassemble (z : Stream) : weave (evens z) (odds z) = z := by
  funext i
  unfold weave evens odds
  split
  · rw [show 2*(i/2) = i by omega]
  · rw [show 2*(i/2)+1 = i by omega]

/-!
### Lemma 21.2. Expensive sections are rare

Let G be an effectively open set of pairs with measure at most
2 to the power minus 2n. The X for which the measure of G(X) is
strictly above 2 to the power minus n form a uniformly effectively
open set of measure at most 2 to the power minus n.

Proof. At each finite stage partition the first coordinate into
cylinders of a common length sufficient for all rectangles seen.
The section is constant on each cell and its measure is a finite
dyadic computation. Report the cells on which the threshold is
strictly exceeded. The finite-stage measure of G is the weighted
average of all the section measures. Thus the fraction of expensive
cells times the threshold is at most the stage measure. This gives
the claimed bound. Increasing the stage increases the sections.
A strict excess at the limit must already occur at some finite
stage. Taking the increasing union proves both assertions.

### Theorem 21.3. Van Lambalgen's theorem

The join X ⊕ Y is Martin-Löf random exactly when X is random
and Y is random relative to X.

First suppose the two component conditions hold. If a test G
caught the pair, apply Lemma 21.2 to its levels 2n. The expensive
sections form a Solovay test on X because their measures sum
to at most two. Hence there is an integer b after which all
the sections at X obey their budgets. At relative level k use
the section at X of level 2(k+b). The measure is at most
2 to the power minus (k+b), which suffices. The fixed constant
b can be included in an oracle program. This test catches Y,
contradicting its relative randomness.

Conversely suppose the join is random. Its even bits are random
by Proposition 11.2. Suppose a relative test with oracle X caught
Y. With other oracles its program might overspend. Run the
filter of Lemma 8.1 separately for each oracle, so every section
now has the correct bound and the section at X is unchanged.

To see that this makes an ordinary effective enumeration of
rectangles, simulate the filtered program with every finite
oracle prefix in parallel. Suspend a simulation as soon as it asks
an unanswered query. For each output made before suspension
report the rectangle of that prefix and the output word. Any
reported computation is valid for every extension. Conversely
every actual finite output uses only finitely many oracle bits
and therefore appears in one of these simulations. The sections
of the resulting open set are exactly the filtered enumerations.

At each level every section has the required numerical bound.
The same finite partition and averaging argument as in Lemma 21.2
bounds the measure of every finite collection of its rectangles,
hence also the full union. This gives an ordinary test catching
the pair, a contradiction.

The code records the operation of dropping the finitely many
uncontrolled levels. It also records the lossless coordinate
change. The argument about oracle computations uses the finite
use property from Chapter 20.
-/

def sectionAfter (G : Test) (x : Stream) (b : Nat) : Test :=
  fun k y => G (2*(k+b)) (weave x y)

theorem section_capture {G : Test} {x y : Stream}
    (h : Captures G (weave x y)) (b : Nat) :
    Captures (sectionAfter G x b) y :=
  fun k => h (2*(k+b))

theorem section_tail {P : Nat → Prop} {b : Nat}
    (h : ∀ n, b ≤ n → P n) (k : Nat) :
    P (k+b) ∧ 2^k ≤ (2^(k+b) : Nat) :=
  ⟨h _ (by omega), Nat.pow_le_pow_right (by decide) (by omega)⟩

/-!
### Exercise 21.4. A diagonal of random marginals

Level 3. Construct a test that catches every join of a sequence
with itself. Give its exact measure. Why can each of the two
subsequences nevertheless be random?

Hint. Compare adjacent pairs up to the first n pairs and count
the free bits.

Solution. At length 2n require equality within each consecutive
pair. Each pair has one free bit, leaving 2^n possibilities out
of 2^(2n). Their measure is 2 to the power minus n. These lists
are uniform in n. Choose a random X by Corollary 8.3. Both
marginals of X ⊕ X equal X, but its second marginal is computable
from the first and fails the relative requirement.
-/

def diagonal : Test :=
  fun n z => ∀ i, i < n → evens z i = odds z i

theorem diagonal_catches (x : Stream) : Captures diagonal (weave x x) := by
  intro n i _
  rw [(extract_pair x x).1, (extract_pair x x).2]

theorem diagonal_price (n : Nat) :
    (2^n : Nat) * 2^n = 2^(2*n) := by
  rw [← Nat.pow_add, Nat.two_mul]

/-!
### Exercise 21.5. Uniqueness of a pairing

Level 2. Prove that two interleavings agree precisely when
their respective components agree. Interpret the result for
rectangles whose two coordinates have unequal prefix lengths.

Hint. Apply the two coordinate projections separately. Then
rebuild the interleaving by substitution.

Solution. Equality of the interleavings survives application
of either projection. The extraction lemma recovers the
coordinates, proving necessity. Conversely substitute the
coordinate equalities into the original expression. For a
rectangle with prefix lengths two and one, three consecutive
bits are fixed. For lengths one and two, the fixed positions
are zero, one and three. The second rectangle corresponds to
two length-four cylinders because position two is free.
Uniqueness of a complete encoding does not imply that every
partial specification is a single cylinder.
-/

theorem weave_equal (x y u v : Stream) :
    weave x y = weave u v ↔ x = u ∧ y = v := by
  constructor
  · intro h
    have a := congrArg evens h
    have b := congrArg odds h
    rw [(extract_pair x y).1, (extract_pair u v).1] at a
    rw [(extract_pair x y).2, (extract_pair u v).2] at b
    exact ⟨a,b⟩
  · rintro ⟨rfl,rfl⟩
    rfl

/-!
## 22. Finding a good tail

A closed set can have positive probability and contain no computable
sequence. For example remove one sufficiently small level of the
universal test. Its complement is effectively closed, has large
measure and consists entirely of random sequences. How can an
individual random sequence find a member of a given positive class?

### Lemma 22.1. Words that certify a missed visit

Let P be effectively closed with positive fair measure. The open
complement has a computably enumerable prefix-free presentation B.
Let q be its measure. For k positive, the event of beginning with
a concatenation of k words from B has measure q^k.

Proof. Use the disjoint enumeration of Chapter 7. No member can be
empty, since the complement has measure strictly below one. To
compare two concatenations, compare the first words. If the two
concatenations are compatible, these words are comparable and so
equal. Strip them off and continue. At equal block counts we
obtain identical decompositions. The cylinders are disjoint.
Sum their masses, each the product of the masses of its k blocks.
For finite sublists this is the distributive law. Exhaust B by
finite sublists. Every k-tuple eventually appears, and continuity
from below gives the asserted power. This includes the case of
an empty B.

The reason for asking about tails becomes visible here. Once a bad
prefix is consumed, looking at the rest allows the very same family
of witnesses to be used again.

The following identity implements this change of origin. We number
coordinates from zero, so deleting a word of length a and another
of length b removes precisely a+b coordinates.
-/

def dropBits (a : Nat) (x : Stream) : Stream := fun i => x (a+i)

theorem change_origin (a b : Nat) (x : Stream) :
    dropBits b (dropBits a x) = dropBits (a+b) x := by
  funext i
  exact congrArg x (Nat.add_assoc a b i).symm

/-!
### Theorem 22.2. Kučera recurrence

Every Martin-Löf random sequence X has a tail in P. Indeed
arbitrarily late tails belong to P.

Proof. Suppose that no tail belongs to P. Read a word from B at
the beginning of X. Delete it and repeat. At each step the new
tail belongs to the open complement, so a finite witness exists.
For every k this gives a decomposition of the required kind.
Choose a rational r with q < r < 1. Use successively larger k
until r^k is at most two to the power minus n. For each n this
finite search terminates. Enumerate the corresponding concatenations
by dovetailing the enumeration of B with the finite product.
Lemma 22.1 bounds the resulting level, and the levels catch X,
a contradiction.

The rational r may be fixed once for this particular P. The theorem
does not require an algorithm extracting a strict upper bound on q
from an arbitrary presentation of B. Finally, deleting any fixed
number of bits is selection by a computable injection. Apply
Chapter 11 and the result just proved to every such tail.

In Lean, W a x says that a block of length a was witnessed at x.
The implication formalized below separates existence of witnesses
from both their enumeration and their price.
-/

def blocks (W : Nat → Event) : Nat → Event
  | 0 => fun _ => True
  | k+1 => fun x => ∃ a, W a x ∧ blocks W k (dropBits a x)

theorem parse_failures {W : Nat → Event} {P : Event}
    (witness : ∀ x, ¬ P x → ∃ a, W a x)
    (k : Nat) (x : Stream) (miss : ∀ i, ¬ P (dropBits i x)) :
    blocks W k x := by
  induction k generalizing x with
  | zero => exact True.intro
  | succ k ih =>
    have hx : ¬ P x := by
      have h := miss 0
      have e : dropBits 0 x = x := funext (fun i => congrArg x (Nat.zero_add i))
      rw [e] at h
      exact h
    obtain ⟨a, ha⟩ := witness x hx
    refine ⟨a, ha, ih _ ?_⟩
    intro i
    rw [change_origin]
    exact miss _

/-!
### Exercise 22.3. An earlier visit can be lost

Level 2. A colleague knows that every tail starting at or beyond
an index N has some further tail in P. Extract a visit after any
prescribed time m. Does the hypothesis force the starting point
itself into P?

Hint. Pay attention to the two independent offsets. Try the
cylinder of sequences beginning with one.

Solution. Start at N+m, and let b witness the further visit.
The index N+m+b is at least m. For the converse take a single
zero followed by ones. Every tail has a further tail beginning
with one, yet the initial sequence begins with zero.
-/

theorem visits_late {x : Stream} {P : Event} {N : Nat}
    (h : ∀ i, N ≤ i → ∃ b, P (dropBits b (dropBits i x)))
    (m : Nat) : ∃ j, m ≤ j ∧ P (dropBits j x) := by
  obtain ⟨b, hb⟩ := h (N+m) (by omega)
  rw [change_origin] at hb
  exact ⟨N+m+b, by omega, hb⟩

theorem late_only :
    ∃ x : Stream, x 0 = false ∧ ∀ i, dropBits (i+1) x 0 = true :=
  ⟨fun i => decide (0 < i), rfl, fun i => by simp [dropBits]⟩

/-!
### Exercise 22.4. Dropping the last certificate

Level 3. Show directly from the recursive definition of blocks
that k+1 successive witnesses imply k successive witnesses at
the same starting point. Does the proof use positivity of the
length of each witness?

Hint. Dropping the first witness would change the starting
point. Keep it and shorten the remaining parse by induction.

Solution. For k zero there is nothing to verify. At a successor,
keep the first certificate and its length a. The induction
hypothesis applies to the remaining certificates at the tail
beginning after a positions. Prepend the saved certificate to
the shortened parse. Positivity plays no role in this implication.
It matters when we require cuts to move strictly forward.
-/

theorem shorten_parse (W : Nat → Event) (k : Nat) (x : Stream) :
    blocks W (k+1) x → blocks W k x := by
  induction k generalizing x with
  | zero => exact fun _ => True.intro
  | succ k ih =>
    rintro ⟨a, ha, h⟩
    exact ⟨a, ha, ih _ h⟩

/-!
## 23. Can randomness come from nowhere?

A computable map F on Cantor space is total here. Each output
coordinate is produced after finitely many input queries. The map
preserves fair measure when every output cylinder has preimage of
the same measure. The condition extends to open sets by disjoint
enumeration and countable additivity. Selection was our first
example. Projection onto alternate bits forgets half the input.
In what sense can we recover those missing bits?

### Lemma 23.1. Testing whether a fiber has disappeared

Let C be effectively closed. Its image under a total computable
map is effectively closed, uniformly from the given descriptions.

Proof. For an output word v, ask if its cylinder misses F(C).
This happens precisely when the open complement of C together
with the preimage of the complement of the cylinder covers the
entire input space. Both sets are effectively open. The second
can be enumerated by simulating the map on finite inputs until
it emits a prefix incompatible with v. Enumerate finite stages
of the union, expanding to a common horizon to check full coverage.
Compactness proves that this procedure eventually detects every
such cover.

Run the search in parallel for all v. The reported cylinders cover
the complement of F(C), because C is compact, F is continuous
and its image is closed. In particular, failure of a search to
finish gives no permission to report the corresponding cylinder.

We first translate exclusion from a single fiber into a statement
at every input. This is the set identity behind the cover search.
-/

def excluded (f : Stream → Stream) (U : Event) : Event :=
  fun y => ¬ ∃ x, ¬ U x ∧ f x = y

theorem fiber_criterion (f : Stream → Stream) (U : Event) (y : Stream) :
    excluded f U y ↔ ∀ x, f x = y → U x := by
  constructor
  · intro h x hx
    exact Classical.byContradiction (fun hn => h ⟨x, hn, hx⟩)
  · rintro h ⟨x, hn, hx⟩
    exact hn (h x hx)

/-!
### Theorem 23.2. Conservation and lifting

For total computable F preserving fair measure, a sequence Y is
Martin-Löf random exactly when there exists a Martin-Löf random
X with F(X) = Y.

Proof. If Y fails a test, pull the test back through F. Finite
simulation enumerates the preimage of each cylinder. The measure
bound is unchanged. Every preimage of Y fails this pulled-back
test. This proves conservation.

For lifting let U be a universal test and let C at level n be the
complement of its nth level. Every point of C is random. By
Lemma 23.1 the output set V at this level consisting of points
outside F(C) is uniformly effectively open. Its preimage lies in
the nth level of U, since an input in C witnesses membership of
its output in F(C). Measure preservation therefore gives the
required bound on V. A random Y escapes one such V. Unpacking
the negation gives a random preimage.

The proof never computes a random preimage from Y. For the
projection onto the even bits, any uniformly computed completion
would have odd bits computable relative to the even bits. Theorem
21.3 on pairs rules that out.

Here is the core implication for a specified level that the
output escaped. Good denotes the property ensured by escaping
the corresponding input level.
-/

theorem pull_exclusion (f : Stream → Stream) (U : Event) (x : Stream)
    (bad : excluded f U (f x)) : U x :=
  (fiber_criterion f U (f x)).mp bad x rfl

theorem random_lift {f : Stream → Stream} {U Good : Event} {y : Stream}
    (outside : ¬ excluded f U y) (cert : ∀ x, ¬ U x → Good x) :
    ∃ x, Good x ∧ f x = y := by
  have h : ∃ x, ¬ U x ∧ f x = y := Classical.byContradiction outside
  obtain ⟨x, hx, hy⟩ := h
  exact ⟨x, cert x hx, hy⟩

/-!
### Exercise 23.3. Overlapping differences

Level 3. Let the ith output equal the exclusive or of input bits
i and i+1. Prove preservation of fair measure without assuming
that functions of overlapping blocks are independent. Describe
every preimage of an infinite output.

Hint. Keep one extra bit at the left and march forward.

Solution. Fix a proposed output word of length n and choose an
initial input bit b. The next input bit is the exclusive or of
the previous one and the prescribed current output bit. By
induction this determines the unique length n+1 input beginning
with b and yielding that word. There are exactly two cylinders
of length n+1, of combined measure two to the power minus n.
The recursion continues without limit. Each choice of b yields
a computable reconstruction relative to the output. In fact the
two inputs are complements. This example admits a computable
choice of preimage, unlike projection.
-/

def differences (x : Stream) : Stream :=
  fun i => Bool.xor (x i) (x (i+1))

def recover (b : Bool) (y : Stream) : Stream
  | 0 => b
  | i+1 => Bool.xor (recover b y i) (y i)

theorem right_inverse (b : Bool) (y : Stream) :
    differences (recover b y) = y := by
  funext i
  change Bool.xor (recover b y i) (Bool.xor (recover b y i) (y i)) = y i
  cases recover b y i <;> cases y i <;> rfl

theorem unique_seed (x : Stream) :
    recover (x 0) (differences x) = x := by
  funext i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [recover, ih]
    unfold differences
    cases x i <;> cases x (i+1) <;> rfl

/-!
### Exercise 23.4. Inverting the difference map with one bit

Level 3. Two streams have identical adjacent differences. Show
that they agree exactly when their first bits agree. Why does
equality of differences alone fail?

Hint. Express each stream in terms of its seed and its differences.

Solution. Equality of streams implies equality at zero by
evaluation. Conversely reconstruct both inputs. The two
reconstructions use the same bit and the same stream of
differences and so they agree. Each reconstruction returns
the original input. For the failure without a seed take the
constant zero and constant one streams. Both have difference
zero at every coordinate. This ambiguity persists even if
the observer receives infinitely many differences.
-/

theorem seed_criterion (x y : Stream) (h : differences x = differences y) :
    x = y ↔ x 0 = y 0 := by
  constructor
  · intro eq
    rw [eq]
  · intro seed
    have e := unique_seed x
    rw [h, seed, unique_seed] at e
    exact e.symm

/-!
## 24. Information per bit

Incompressibility has so far meant a bounded loss. A sequence can
lose one bit in each of a succession of very long blocks, making
its cumulative loss unbounded while its rate of loss goes to zero.
A second scale of measurement is useful.

### Definition 24.1. Two effective dimensions

For n positive take the ratio of K of the first n bits to n. Its
limit inferior is the effective Hausdorff dimension of X, denoted
dim X. Its limit superior is the effective packing dimension or
strong dimension, denoted Dim X. Here we use the complexity
characterizations as definitions. The equivalence with definitions
in terms of effective covers or gales is a separate theorem.

Both quantities lie between zero and one. To see the upper bound,
name n by writing the length of the binary expansion of n+1 in
unary, a delimiter, then that expansion. Append n literal bits.
This decodes without an end marker and costs n plus twice the log
of n+1 plus a constant, up to rounding. The excess divided by n
vanishes. An additive change of universal machine also vanishes
in both limits. By Chapter 15 a random sequence has both
dimensions one.

### Theorem 24.2. Dimension one permits infinitely many bets

There is a sequence of dimension one which fails even a Schnorr test.

Proof. Take a Martin-Löf random R. Count positions starting at
one for this construction. Put zeros at positions 1, 4, 9, 16 and
all later perfect squares, filling the remaining positions in
order with the bits of R. Call the result Z. A test at level k
can require that the first k reserved positions be zero. Its
probability is exactly two to the power minus k, and it captures Z.

From a prefix of Z of length n a fixed algorithm extracts the
first m bits of R, where m is n minus the integer part of the
square root of n. Apply the algorithm to the output of a shortest
program for that prefix. The composed machine has prefix-free
domain and therefore costs at most a fixed extra number of bits.
Incompressibility of R gives K of the Z prefix at least m minus
a constant independent of n. Divide by n and use the bound in
Definition 24.1. Both limiting ratios are one.

Deletion costs a constant for the entire operation. Charging the
address of each deleted symbol would conceal the point of using
a computable set of positions.
-/

theorem retained_bits {K : Profile} {x z : Stream} {c : Nat}
    (randomBound : Incompressible K x)
    (m lost : Nat → Nat) (splitN : ∀ n, m n + lost n = n)
    (decode : ∀ n, K x (m n) ≤ K z n + c) :
    ∃ b, ∀ n, n ≤ K z n + lost n + b := by
  obtain ⟨d, hd⟩ := randomBound
  refine ⟨c+d, fun n => ?_⟩
  have h := hd (m n)
  have e := splitN n
  have f := decode n
  omega

/-!
### Proposition 24.3. A formula for computable dilution

Let D be an infinite computable set of positions. Fill it in order
with bits of a random sequence R and fill its complement with
zeros. Let d(n) count members of D among the first n positions.
The resulting sequence has lower and upper dimensions equal to
the lower and upper limits of d(n) divided by n, respectively.

Proof. Extract the first d(n) bits as before. For the other
inequality describe n by the self-delimiting code above, then
supply exactly d(n) literal bits. A machine computes the pattern
of positions from n and reconstructs the prefix. Thus complexity
lies between d(n) minus a constant and d(n) plus a logarithmic
term. Both errors vanish on division by n. Taking lower and
upper limits separately gives the result, with no assumption
that the density exists.
-/

theorem dilution_bounds {value kept cost loss n : Nat} (hn : 0 < n)
    (lower : kept ≤ value + loss) (upper : value ≤ kept + cost) :
    kept * n ≤ (value + loss) * n ∧
    value * n ≤ (kept + cost) * n ∧ 0 < n*n :=
  ⟨Nat.mul_le_mul_right n lower, Nat.mul_le_mul_right n upper,
    Nat.mul_pos hn hn⟩

/-!
### Exercise 24.4. Two limits as far apart as possible

Level 3. Construct a computable D making the two dimensions
zero and one. Why does one long block of zeros fail to suffice?

Hint. Choose the next block so that its length dominates the
sum of all previous lengths by a growing factor.

Solution. Start with one discarded position. At stage k, starting
with k equal to one, let t be the length already assigned. Append
k times t positions, retaining all of them for odd k and none for
even k. At the end of a retained block the fraction discarded is
at most one over k+1, and the reverse estimate holds at the end
of a discarded block. These are two infinite subsequences of
endpoints tending to infinity. Proposition 24.3 applies. Changing
a finite block changes any sufficiently late count by a bounded
amount and cannot separate the two limits.
-/

theorem block_endpoint {bad t : Nat} (h : bad ≤ t) (k : Nat) :
    (k+1)*bad ≤ t + k*t := by
  have g := Nat.mul_le_mul_left (k+1) h
  rw [Nat.add_mul k 1 t, Nat.one_mul, Nat.add_comm (k*t) t] at g
  exact g

/-!
### Exercise 24.5. A bounded number of deleted bits

Level 3. Strengthen the retention result under the hypothesis
that the number of deleted positions is uniformly bounded.
If a fixed decoder recovers the retained part of a stream with
bounded deficiency, prove that the longer stream itself has
bounded deficiency.

Hint. Apply the extraction estimate before choosing the new
constant. Distinguish a fixed maximum count from a zero density.

Solution. Let d be the deficiency of the recovered stream and
c the price of the decoder. The retention estimate bounds each
original length by its description length plus the number of
deletions and c+d. Replace the variable number of deletions by
the given bound B. The resulting B+c+d is independent of the
prefix length. A sublinear unbounded count, such as the square
positions, cannot be absorbed by this argument.
-/

theorem bounded_deletion {K : Profile} {x z : Stream} {c B : Nat}
    (hx : Incompressible K x) (m lost : Nat → Nat)
    (sizes : ∀ n, m n + lost n = n) (few : ∀ n, lost n ≤ B)
    (decode : ∀ n, K x (m n) ≤ K z n + c) : Incompressible K z := by
  obtain ⟨b, hb⟩ := retained_bits hx m lost sizes decode
  refine ⟨B+b, fun n => ?_⟩
  have u := hb n
  have v := few n
  omega

/-!
## 25. Choosing the law

The Bernoulli law of parameter p assigns probability p to a one
independently at each coordinate. An observed excess of ones can
be evidence against the fair coin and entirely typical for the
chosen law. Throughout this chapter p is a computable real strictly
between zero and one.

### Definition 25.1. Tests for a computable law

A computable probability measure on Cantor space admits a uniform
algorithm approximating each cylinder probability to any requested
positive dyadic error. A Martin-Löf test for the law uses the same
uniformly effectively open levels as before. Its probability bound
at each level is evaluated under that law.

A word with j ones in n places has Bernoulli probability
p^j times (1−p)^(n−j). Multiplication of bounded computable reals
is effective. In particular the cylinder probabilities are uniformly
computable. For rational p = a divided by a+b, use numerator a for
a one and b for a zero. Each additional bit multiplies the common
denominator by a+b. The following computation checks consistency
with the parent cylinder.
-/

def weight (a b : Nat) : List Bool → Nat
  | [] => 1
  | true :: xs => a * weight a b xs
  | false :: xs => b * weight a b xs

theorem split_weight (a b : Nat) (xs : List Bool) :
    weight a b (true :: xs) + weight a b (false :: xs) =
      (a+b) * weight a b xs := by
  simp [weight, Nat.add_mul]

/-!
### Theorem 25.2. Randomness identifies a Bernoulli parameter

On every random sequence for the law of parameter p, the fraction
of ones tends to p. Thus distinct computable parameters have
disjoint sets of random sequences.

Proof. Center the indicator of a one by subtracting p. Write S
for the sum of the first n centered indicators. Each has mean
zero and absolute value at most one. In the fourth power of S,
any term with an index occurring once has mean zero by
independence. At most n terms have all four indices equal. For
each pair of distinct indices there are six arrangements using
each twice. Bounding every remaining expectation by one gives

E(S^4) ≤ n + 3n(n−1) ≤ 3n².

For a positive rational e, the probability of absolute deviation
of the frequency from p by more than e is therefore at most
3 divided by e^4 times n², with both factors in the denominator.
These events are uniformly effectively open. For each finite word,
approximate p until the strict inequality is certified. Equality
may remain unresolved, exactly as required for this open event.
The sum of the bounds over positive n converges. Apply the
Solovay argument of Chapter 9 with this measure. That argument
uses effective openness of multiple hits and a finite integer
upper bound on the sum, both available here. Taking e successively
equal to the reciprocals of positive integers gives convergence.
Limits are unique.

The integer identity below counts arrangements after ordering the
two distinct indices. There are then three partitions of the four
slots into two pairs. To see the bound, expand n as (n−1)+1.
-/

theorem surviving_terms (m : Nat) :
    (m+1) + 3*((m+1)*m) ≤ 3*((m+1)*(m+1)) := by
  rw [Nat.mul_add (m+1) m 1, Nat.mul_one]
  omega

/-!
### Proposition 25.3. A likelihood ratio as a betting strategy

Let q be another computable parameter strictly between zero and
one. At a word u take the price of its cylinder under q divided
by its price under p. These values form a nonnegative computable
martingale under p, starting at one.

Proof. Multiply the value at each child by its conditional
probability under p. The conditional factor cancels the extra
factor in the denominator, leaving the q probability of that
child divided by the p probability of the parent. Add and use
consistency of the q probabilities. Positivity allows effective
division by searching for a positive lower bound on each given
denominator. The empty word has both prices one.

For example if p is one half and q is three quarters, the factors
are three halves after a one and one half after a zero. On each
block containing three ones and one zero, wealth is multiplied
by 27 divided by 16. Order within that block changes the maximum
wealth reached before the end.
-/

theorem likelihood_example :
    weight 3 1 [true,true,true,false] = 27 ∧
    weight 3 1 [false,true,true,true] = 27 ∧
    (2:Nat)^4 < 27 := by decide

/-!
### Exercise 25.4. A uniformly bounded change of measure

Level 3. Suppose computable laws P and Q satisfy Q(C) ≤ 2^b P(C)
on every cylinder, for a fixed natural number b. Which random
sequences are included in which? Show that inclusion may be strict.

Hint. Write open sets as disjoint unions, then test a sequence
failing a P-test against Q. For strictness add an atom to a law.

Solution. The inequality extends to open sets by summation.
Replace level n of a proposed Q-test by level n+b of the given
P-test. The price under Q is within budget. A Q-random sequence
must therefore be P-random. Take Q fair and P the half-and-half
mixture of Q and the point mass on the all-zero sequence.
Here b equals one. The atom is P-random since no level of price
less than one half can contain it. It is computable and fails
a Q-test.

The numerator comparison below clears the denominators at the
two levels. In the second declaration, k is the level at which
the budget first excludes the atom.
-/

theorem rescale_price {p q b n D : Nat}
    (dom : q ≤ 2^b * p) (budget : 2^(n+b) * p ≤ D) :
    2^n * q ≤ D := by
  have h := Nat.mul_le_mul_left (2^n) dom
  rw [← Nat.mul_assoc, ← Nat.pow_add] at h
  exact Nat.le_trans h budget

theorem atom_escapes {T : Test} {x : Stream} {k : Nat}
    (small : ¬ T k x) : ¬ Captures T x :=
  fun h => small (h k)

/-!
### Exercise 25.5. Reordering biased observations

Level 3. Prove that the integer weight of the concatenation of
two words is the product of their separate weights. Deduce
invariance under exchanging the two whole blocks. Explain why
a stopping rule might still distinguish them.

Hint. Induct on the first word. In the recursive case use
associativity before invoking commutativity at the end.

Solution. For the empty first word the product begins with one.
For a leading bit, take its factor a or b outside, apply the
induction hypothesis to the remaining concatenation and reassociate.
Exchanging the blocks exchanges the two factors, preserving
their product. The common denominator is unchanged because
the total length is the same. A rule stopping at the first
one distinguishes 01 from 10 even though their final weights
agree. Its time of stopping depends on order.
-/

theorem weight_append (a b : Nat) (u v : List Bool) :
    weight a b (u ++ v) = weight a b u * weight a b v := by
  induction u with
  | nil => simp [weight]
  | cons bit xs ih =>
    cases bit <;> simp [weight, ih, Nat.mul_assoc]

theorem weight_rotate (a b : Nat) (u v : List Bool) :
    weight a b (u ++ v) = weight a b (v ++ u) := by
  rw [weight_append, weight_append, Nat.mul_comm]

/-!
## 26. How little can a prefix say?

Length is itself information. From any finite word a fixed
algorithm computes its length. So there is a lower bound on
prefix complexity shared by every sequence, even one made up
entirely of zeros. We finish by asking when this bound can be
sharp at every length.

### Definition 26.1. K-triviality

Use a fixed computable binary notation for natural numbers with
computable inverse. A sequence A is K-trivial if a constant b
works for all n in the inequality

K(A restricted to n) ≤ K(n) + b.

The reverse inequality with an additive constant holds for all
sequences. Feed a shortest description of the prefix to a machine
which runs the description and then prints the length in the fixed
notation. Its domain is prefix-free. Optimality pays the constant
for changing machines. Either direction can use a different
constant. Neither is allowed to depend on n.
-/

def TrivialAt (K : Profile) (cost : Nat → Nat) (x : Stream) : Prop :=
  ∃ b, ∀ n, K x n ≤ cost n + b

theorem trivial_transfer {K L : Profile} {c d : Nat} {x : Stream}
    {f g : Nat → Nat} (h : TrivialAt K f x)
    (compare : Overhead L K c) (num : ∀ n, f n ≤ g n + d) :
    TrivialAt L g x := by
  obtain ⟨b,hb⟩ := h
  refine ⟨b+c+d, fun n => ?_⟩
  have u := compare x n
  have v := num n
  have w := hb n
  omega

/-!
### Proposition 26.2. Two extremes

Every computable sequence is K-trivial. No K-trivial sequence
is Martin-Löf random for fair measure.

Proof. For a computable sequence A, decode a description of n
and then compute the first n terms of A. This is one partial
computable machine with prefix-free domain. Its fixed simulation
cost gives the required constant.

For the second claim assume both properties. Chapter 15 and the
definition imply n ≤ K(n) + c for every n, for some c. Yet the
integer code of Chapter 24 gives K(n) at most twice the logarithm
of n+1 plus a fixed constant. The gap between n and this upper
bound tends to infinity. Take n so large that the gap exceeds c.

This proof uses only unbounded savings on integers. The code
takes precisely that weaker hypothesis and combines the two
constants before asking for a witness.
-/

theorem economical_output {K : Profile} {f : Nat → Nat}
    {x : Stream} {b : Nat} (sim : ∀ n, K x n ≤ f n + b) :
    TrivialAt K f x := ⟨b, sim⟩

theorem incompatible_extremes {K : Profile} {f : Nat → Nat}
    {x : Stream} (h : TrivialAt K f x)
    (cheap : ∀ b, ∃ n, f n + b < n) : ¬ Incompressible K x := by
  obtain ⟨a, ha⟩ := h
  rintro ⟨c, hc⟩
  obtain ⟨n, hn⟩ := cheap (a+c)
  have u := ha n
  have v := hc n
  omega

/-!
### Definition 26.3. Lowness for randomness

An oracle A is low for Martin-Löf randomness if every ordinary
Martin-Löf random sequence remains random relative to A. The
opposite inclusion always holds by ignoring the oracle. A
computable oracle is low. Replace its queries by the ordinary
algorithm computing its bits. The resulting enumeration produces
the very same open sets with the same bounds.

A deep theorem identifies the low oracles for Martin-Löf
randomness with the K-trivial sets. See Nies, Lowness properties
and randomness, in the reading notes. We use this as a cited result.
Neither the construction of a noncomputable K-trivial set nor the
full equivalence follows from the preceding estimates. The
connection is striking because K-triviality bounds descriptions
of A, while lowness concerns tests applied to every random input
with A available as an auxiliary source of information.

The Lean statement captures simulation in the computable case.
Each inclusion is kept explicit, since only one is automatic for
arbitrary oracles.
-/

theorem same_randoms {W V : Nat → Test}
    (wv : Simulates W V) (vw : Simulates V W) (x : Stream) :
    Avoids W x ↔ Avoids V x := by
  constructor
  · intro h i
    obtain ⟨j, hj⟩ := wv i
    rw [← hj]
    exact h j
  · intro h i
    obtain ⟨j, hj⟩ := vw i
    rw [← hj]
    exact h j

/-!
### Exercise 26.4. An oracle that reveals itself

Level 4. Show directly from tests that a random sequence cannot
be low for randomness. Compare this argument with the proof
using K-triviality. Which direction of the cited equivalence
would suffice for a second proof?

Hint. Give the relative test a target that it can predict without
error. In the alternative argument start from the assumption
of lowness.

Solution. Take A itself as the target. The relative test at n
prints the first n bits of A as its sole cylinder. The measure
is exactly the allowed bound, and A belongs to every level.
If A were low, randomness of A would force it to escape this very
test. For the second proof it would be enough that lowness
implies K-triviality, since Proposition 26.2 would then contradict
randomness.

The observer in the opening coin experiment gained an unfair
advantage by choosing the target after seeing the outcome. In the
language of this chapter a complete record of the outcome is an
oracle. It turns every prefix into a successful prediction. The
central question throughout has been which information was already
available to the observer when the price was fixed.
-/

theorem self_observation {W V : Nat → Test} {x : Stream}
    (random : Avoids W x) (predicts : ∃ i, Captures (V i) x) :
    ¬ (∀ z, Avoids W z → Avoids V z) := by
  obtain ⟨i, hi⟩ := predicts
  intro low
  exact low x random i hi

/-!
### Exercise 26.5. Triviality under a fixed recoding

Level 3. Let A be K-trivial, and suppose the prefix of B of
length n can be described at a fixed extra cost from a shortest
description of the prefix of A of the same length. Prove that
B is K-trivial. Give an example and explain why an unbounded
extra lookahead is a separate issue.

Hint. Combine two upper bounds. Keep the integer being described
by the baseline cost equal to n throughout.

Solution. Take the K-triviality constant d for A and the recoding
overhead c. The description length of the B prefix is at most
the cost of naming n plus d+c. Bitwise complement is a fixed
recoding of this kind. A transformation that requires a longer
prefix of A gives a baseline cost for another length m. To
conclude the same bound we then need to compare K(m) with
K(n). A computable choice of m from n would suffice by the
simulation argument.
-/

theorem recode_trivial {K : Profile} {x y : Stream}
    {cost : Nat → Nat} {c : Nat} (h : TrivialAt K cost x)
    (mapCost : ∀ n, K y n ≤ K x n + c) : TrivialAt K cost y := by
  obtain ⟨d, hd⟩ := h
  refine ⟨d+c, fun n => ?_⟩
  have e := mapCost n
  have f := hd n
  omega

/-!
### Annotated reading

Per Martin-Löf, The definition of random sequences, Information
and Control 9 (1966), 602–619. Read the original construction
after Chapter 8 and compare the way a test is indexed with our
choice of a dyadic budget.

André Nies, Computability and Randomness, Oxford University Press,
2009. A reference for relativization, reducibilities and lowness.
Use it after Chapters 17 to 23 to place the examples among the
degree-theoretic results.

Alexander Shen, Around Kolmogorov complexity, basic notions and
results, arXiv 1504.04955. Compare the counting and coding proofs
with Chapters 13 to 16. Track carefully when a delimiter must be
paid for.

Laurent Bienvenu, Peter Gács, Mathieu Hoyrup, Cristóbal Rojas and
Alexander Shen, Algorithmic tests and randomness with respect to
a class of measures, arXiv 1103.1529. Chapter 25 fixes one
computable law. This article asks what can be done with a class
of possible laws.

Jack H. Lutz, The dimensions of individual strings and sequences,
arXiv cs/0203017. For the connection between information density
and the gambling definition of dimension, read alongside Chapter
24. For the upper limiting quantity see Athreya, Hitchcock, Lutz
and Mayordomo, Effective strong dimension in algorithmic information
and computational complexity, arXiv cs/0211025.

André Nies, Lowness properties and randomness, Advances in
Mathematics 197 (2005), 274–305. A source for the equivalence
discussed in Section 26.3. Separate the two implications on a
first reading, marking the point at which one constant has to
serve infinitely many lengths.
-/
end F21
