import Std

namespace MathBooks.FiniteProbability

/-!
# Finite Probability

[Open book](books/FiniteProbability.pdf#page=1) · [Reading routes](books/FiniteProbability.pdf#page=3)

A factory tests a hundred parts. Eight of the ten defective parts trigger
an alarm. A part on your bench has just triggered it. What is the chance
that this part is defective? The missing number is how often good parts
trigger the same alarm. In Lesson 4 we recover the answer by counting the
parts that remain possible.

Prerequisites. Use fractions, the distributive law and the order rules
for rational numbers. For induction, verify a starting case and prove
that each case implies the next. If a counterexample existed, its least
index would be neither the start nor a possible successor. For a list,
the same reasoning uses its length.

Notation. An outcome is a possible result of an experiment. A function
assigns one value to each input. A pair records two values in order.
We write P(A) for the probability of event A and {lit}`E[X]` for the mean of X.
All weights and numerical observations in the proofs are rational.
Only finitely many rows carry weight, even if the outcome type is infinite.

Reading routes. For a first course read 1 through 12 in order, then
13 through 15 for waiting and transitions. For prediction, revisit
7 through 9 and continue with 16 and 17. For repeated trials, follow
10 through 13 into 18 through 21. Return to 14 and 15 before 22.

Reading note. In a Lean declaration, the binders before the colon
introduce the data and assumptions. The expression after the colon is
the claim. Read the English proof first, try each exercise with its
solution covered, then use the formal proof to check which assumptions
each step needs.
-/

/-!
## 1. Adding weighted observations

[Page 4](books/FiniteProbability.pdf#page=4)

An observation assigns a number to each outcome. Each row of an experiment
records an outcome and a nonnegative weight. Multiply each observation by
its weight and add. Recursion on the list handles the empty case and then
one extra row at a time.

Notation. In {lit}`total rows X`, the empty list contributes zero.
The two projections of a pair are its first and second entries.
The symbol Ω names the type of outcomes. In {lit}`Ω → Rat` the arrow
says that each outcome supplies a rational number.

Scope. No normalization is required for these three rules. In the formal
type of a weight the first field is its value and the second field is the
proof that this value is nonnegative.
-/

abbrev Weight := {q : Rat // 0 ≤ q}

variable {Ω : Type}

def total : List (Ω × Weight) → (Ω → Rat) → Rat
  | [], _ => 0
  | (w, p) :: rows, X => p.val * X w + total rows X

/-!
Lemma. The total of a sum of observations is the sum of their totals.

Proof. For an empty list both sides are zero. With an extra row, distribute
its weight over the two observations. Split the remaining total by induction
and regroup terms according to the observation to which they belong.
-/

theorem totalAdd (rows : List (Ω × Weight)) (X Y : Ω → Rat) :
    total rows (fun w => X w + Y w) = total rows X + total rows Y := by
  induction rows with
  | nil => simp [total, Rat.add_zero]
  | cons row rows ih =>
    obtain ⟨w, p⟩ := row
    simp only [total, ih]
    grind

/-!
Lemma. Multiplying an observation by a constant multiplies its total by
the same constant.

Proof. The empty sum stays zero under scaling. For a nonempty list,
commute the constant past the first weight and apply induction to the tail.
Factor the constant out of the resulting sum.
-/

theorem totalScale (rows : List (Ω × Weight)) (a : Rat) (X : Ω → Rat) :
    total rows (fun w => a * X w) = a * total rows X := by
  induction rows with
  | nil => simp [total]
  | cons row rows ih =>
    obtain ⟨w, p⟩ := row
    simp only [total, ih]
    grind

/-!
Exercise. If the first observation never exceeds the second, compare
their weighted totals.

Hint. Which hypothesis lets you multiply the pointwise inequality
without reversing it?

Solution. Induct on the list. The totals on the empty list agree. For
the next outcome multiply the pointwise inequality by its nonnegative
weight and add the comparison already proved for the tail.
-/

theorem totalMono (rows : List (Ω × Weight)) {X Y : Ω → Rat}
    (h : ∀ w, X w ≤ Y w) : total rows X ≤ total rows Y := by
  induction rows with
  | nil => exact Rat.le_refl
  | cons row rows ih =>
    obtain ⟨w, p⟩ := row
    simp only [total]
    have first := Rat.mul_le_mul_of_nonneg_left (h w) p.property
    grind

/-!
Example. Two shipments both bear the label red. Their weights are
one fifth and two fifths. A blue shipment has weight two fifths.
If a red shipment contains five items and a blue one contains ten,
the weighted number of items is seven.

Proof. The red rows contribute one and two. The blue row contributes
four. Keeping the two red rows separate lets us trace the total back
to the shipments that produced it.
-/

theorem shipments :
    total [(true, ⟨1/5, by decide +kernel⟩), (true, ⟨2/5, by decide +kernel⟩),
           (false, ⟨2/5, by decide +kernel⟩)] (fun r => if r then 5 else 10) = 7 := by
  decide +kernel

/-!
Workshop. Prove that replacing two consecutive rows for w by one
row with their combined weight preserves the total of every observation.

Hint. Which factor is the same in the first two products?

Solution. In both products X is evaluated at w. Distribute the combined
weight across that common value and regroup the unchanged tail. The
combined weight is admissible because both summands are nonnegative.
-/

theorem mergeRows (rows : List (Ω × Weight)) (w : Ω) (p q : Weight) (X : Ω → Rat) :
    total ((w,p) :: (w,q) :: rows) X =
      total ((w,⟨p.val + q.val, Rat.add_nonneg p.property q.property⟩) :: rows) X := by
  simp only [total]
  grind

/-!
## 2. Turning weights into a law

[Page 6](books/FiniteProbability.pdf#page=6)

A probability law gives total one to the constant observation one.
For instance, a table can contain two rows for the same outcome, one
for each way the outcome can arise. Add their weights when testing
that outcome.
The expectation or mean is the weighted total under that law. An event
is a yes or no test, represented by a Boolean function. Its indicator
pays one on success and zero on failure. The probability of the event
is the mean of this indicator.

Scope. We use only finite laws. A repeated outcome contributes once for
each row in which it appears.
-/

structure Law (Ω : Type) where
  rows : List (Ω × Weight)
  unit : total rows (fun _ => 1) = 1

abbrev Law.mean (P : Law Ω) := total P.rows

def indicator (A : Ω → Bool) (w : Ω) : Rat := if A w then 1 else 0

def Law.prob (P : Law Ω) (A : Ω → Bool) : Rat := P.mean (indicator A)

variable (P : Law Ω)

/-!
Lemma. The mean of a constant is that constant.

Proof. Express the observation as the constant times the observation
one. Pull the scalar outside the total and use normalization.
-/

theorem meanConstant (c : Rat) : P.mean (fun _ => c) = c := by
  have h := totalScale P.rows c (fun _ => 1)
  rw [P.unit] at h
  simpa [Law.mean] using h

/-!
Theorem. Every event has probability between zero and one inclusive.

Proof. For each outcome its indicator is either zero or one, so it is
bounded by the two constant observations. Apply monotonicity on each
side and evaluate both constant means.
-/

theorem bounds (A : Ω → Bool) : 0 ≤ P.prob A ∧ P.prob A ≤ 1 := by
  constructor
  · rw [← meanConstant P 0]
    apply totalMono
    intro w
    unfold indicator
    split <;> decide
  · rw [← meanConstant P 1]
    apply totalMono
    intro w
    unfold indicator
    split <;> decide

/-!
Example. A switch is on with weight one quarter and off with weight
three quarters. These weights define a normalized law.

Proof. The two products with the constant one sum to four quarters.
The empty tail adds zero.
-/

theorem switchMass :
    total [(true, ⟨1/4, by decide +kernel⟩), (false, ⟨3/4, by decide +kernel⟩)]
      (fun _ => 1) = 1 := by
  decide +kernel

def switchLaw : Law Bool := ⟨_, switchMass⟩

/-!
Exercise. The switch pays ten units when on and costs two when off.
Find the mean net payment.

Hint. A cost is a negative observation.

Solution. The first row contributes ten quarters, and the second
contributes negative six quarters. Their sum is one unit.
-/

theorem switchPayoff : switchLaw.mean (fun on => if on then 10 else -2) = 1 := by
  decide +kernel

/-!
Theorem. If success of A always implies success of B, then the
probability of A is at most the probability of B.

Proof. On an A row both indicators are one. On every other row the
first is zero and the second is nonnegative. Monotonicity of weighted
totals carries the comparison to their means.
-/

theorem eventMono (A B : Ω → Bool) (h : ∀ w, A w = true → B w = true) :
    P.prob A ≤ P.prob B := by
  apply totalMono
  intro w
  cases a : A w with
  | true => simp [indicator, a, h w a]
  | false => cases b : B w <;> simp [indicator, a, b] <;> decide

/-!
Exercise. Prove that an event which always fails has probability zero
and an event which always succeeds has probability one.

Hint. Evaluate the two indicators before taking either mean.

Solution. The first is the constant zero and the second the constant
one. The constant mean lemma returns these values.
-/

theorem endpoints : P.prob (fun _ => false) = 0 ∧ P.prob (fun _ => true) = 1 := by
  exact ⟨meanConstant P 0, meanConstant P 1⟩

/-!
## 3. Counting an overlap once

[Page 9](books/FiniteProbability.pdf#page=9)

Complement reverses the answer to an event test. Union requires at least
one success, and intersection requires two. We write the intersection
test as {lit}`both A B`.

Scope. The counting formula allows any overlap. Disjoint events have no common successful outcome.
-/

def both (A B : Ω → Bool) (w : Ω) := A w && B w

/-!
Lemma. The probability of a complement and that of the original event
sum to one.

Proof. At every outcome exactly one of the two indicators pays one.
Their sum is the constant one. Apply additivity and normalization.
-/

theorem complement (A : Ω → Bool) :
    P.prob (fun w => !A w) + P.prob A = 1 := by
  unfold Law.prob Law.mean
  rw [← totalAdd, ← P.unit]
  congr 1
  funext w
  cases h : A w <;> simp [indicator, h, Rat.add_zero, Rat.zero_add]

/-!
Theorem. Union probability plus intersection probability equals the
sum of the individual probabilities.

Proof. When neither event holds both counts are zero. For exactly one
success each side counts once. For two successes each side counts twice.
Take the mean of this pointwise identity.
-/

theorem inclusionExclusion (A B : Ω → Bool) :
    P.prob (fun w => A w || B w) + P.prob (both A B) = P.prob A + P.prob B := by
  unfold Law.prob Law.mean
  rw [← totalAdd, ← totalAdd]
  congr 1
  funext w
  cases ha : A w <;> cases hb : B w <;> simp [indicator, both, ha, hb, Rat.add_zero, Rat.zero_add]

/-!
Exercise. Bound the risk of at least one of two failures by the sum of
their individual risks.

Hint. What sign does the overlap term have?

Solution. The overlap probability is nonnegative. Dropping it from the
left side of the counting identity can only decrease that side.
-/

theorem unionBound (A B : Ω → Bool) :
    P.prob (fun w => A w || B w) ≤ P.prob A + P.prob B := by
  have h := inclusionExclusion P A B
  have e := (bounds P (both A B)).1
  grind

/-!
Corollary. Disjoint events have additive probabilities.

Proof. The intersection test is always false, so its probability
is zero. Substitute this in the counting identity and remove the zero.
-/

theorem disjointAdd (A B : Ω → Bool) (h : ∀ w, both A B w = false) :
    P.prob (fun w => A w || B w) = P.prob A + P.prob B := by
  have e := inclusionExclusion P A B
  rw [show both A B = fun _ => false from funext h, (endpoints P).1, Rat.add_zero] at e
  exact e

/-!
Example. Return to the factory. Each outcome is a pair of answers.
The first says whether a part is defective and the second whether it
triggers an alarm. Among a hundred parts, eight are defective and
flagged, two defective and quiet, nine sound and flagged, and eighty-one
sound and quiet. Uniform selection gives a normalized law on these pairs.

Proof. The four groups exhaust the parts and are disjoint. Their
weights in hundredths sum to eight plus two plus nine plus eighty-one
hundredths, which is one.
-/

theorem inspectionMass :
    total [((true,true), ⟨8/100, by decide +kernel⟩),
           ((true,false), ⟨2/100, by decide +kernel⟩),
           ((false,true), ⟨9/100, by decide +kernel⟩),
           ((false,false), ⟨81/100, by decide +kernel⟩)] (fun _ => 1) = 1 := by
  decide +kernel

def inspection : Law (Bool × Bool) := ⟨_, inspectionMass⟩

/-!
Workshop. What is the probability that a part is defective or flagged,
including parts that are both?

Hint. The alarm count includes eight defective parts.

Solution. Count the ten defective parts, then add just the nine sound
parts that are flagged. Equivalently, add ten and seventeen and remove
the eight counted twice. The result is nineteen hundredths.
-/

theorem defectiveOrFlagged : inspection.prob (fun w => w.1 || w.2) = 19/100 := by
  decide +kernel

/-!
## 4. Conditioning and reversed evidence

[Page 11](books/FiniteProbability.pdf#page=11)

The conditional probability of A given B is the mass of their intersection
divided by the mass of B. The event after the word given selects the rows
that remain possible.

Scope. Rational division in Lean is total. We interpret a conditional
probability only under a strictly positive conditioning mass.
-/

def Law.cond (P : Law Ω) (A B : Ω → Bool) : Rat :=
  P.prob (both A B) / P.prob B

/-!
Lemma. The conditional probability of A given B times the probability
of B equals the joint probability whenever B has positive probability.

Proof. Substitute the definition. The factor in the denominator is
nonzero by positivity, so multiplication cancels it.
-/

theorem productRule (A B : Ω → Bool) (hb : 0 < P.prob B) :
    P.cond A B * P.prob B = P.prob (both A B) :=
  Rat.div_mul_cancel (Rat.ne_of_gt hb)

/-!
Theorem. For events of positive probability, recover the probability of
A given B by multiplying the probability of B given A by the probability
of A and dividing by the probability of B.

Proof. The numerator becomes the probability of the intersection by
the product rule. Reversing the tests preserves that intersection at
every outcome. The remaining ratio is the required conditional probability.
-/

theorem bayes (A B : Ω → Bool) (ha : 0 < P.prob A) (_hb : 0 < P.prob B) :
    P.cond A B = P.cond B A * P.prob A / P.prob B := by
  have e : both B A = both A B := funext fun w => Bool.and_comm (B w) (A w)
  rw [productRule P B A ha, e]
  rfl

/-!
Workshop. Split the probability of A into two conditional contributions
according to whether B succeeds or fails. Assume both branches have
positive mass.

Hint. First check the identity with indicators on a single row.

Solution. The product rule replaces each contribution by a joint
probability. At every row exactly one branch is active, and that branch
contributes the indicator of A. Additivity returns the probability of A.
-/

theorem totalProbability (A B : Ω → Bool) (hb : 0 < P.prob B)
    (hc : 0 < P.prob (fun w => !B w)) :
    P.prob A = P.cond A B * P.prob B +
      P.cond A (fun w => !B w) * P.prob (fun w => !B w) := by
  rw [productRule P A B hb, productRule P A _ hc]
  unfold Law.prob Law.mean
  rw [← totalAdd]
  congr 1
  funext w
  cases h : B w <;> simp [indicator, both, h, Rat.add_zero, Rat.zero_add]

/-!
Example. Given an alarm, the probability of a defect is eight
seventeenths. Given a defect, the probability of an alarm is four fifths.

Proof. In both directions the numerator is eight hundredths. The alarm
column has seventeen parts, so the first denominator is seventeen
hundredths. The defective row has ten, so the other denominator is ten
hundredths. Both are positive. Interchanging them changes the question.
-/

theorem alarmPosterior :
    inspection.cond Prod.fst Prod.snd = 8/17 ∧
    inspection.cond Prod.snd Prod.fst = 4/5 := by
  decide +kernel

/-!
Exercise. A quiet part passes inspection. Find the proportion of
defective parts among those that pass.

Hint. Which two cells lie in the quiet column?

Solution. There are two defective and eighty-one sound parts among
the eighty-three quiet parts. The desired conditional probability is
two over eighty-three. The fraction two over ten would instead measure
the missed fraction among defective parts.
-/

theorem quietPosterior : inspection.cond Prod.fst (fun w => !w.2) = 2/83 := by
  decide +kernel

/-!
## 5. Independence

[Page 13](books/FiniteProbability.pdf#page=13)

Two events are independent if the probability of their intersection
is the product of their probabilities. This definition still makes
sense for events of probability zero.

Scope. Independence depends on the law. For three events, mutual independence requires each pair to be independent and the triple intersection to have mass equal to the product of all three masses.
-/

def Law.independent (P : Law Ω) (A B : Ω → Bool) : Prop :=
  P.prob (both A B) = P.prob A * P.prob B

/-!
Lemma. Independence is symmetric.

Proof. Switching the tests leaves their intersection unchanged. The
two scalar probabilities commute under multiplication.
-/

theorem symmetry (A B : Ω → Bool) (h : P.independent A B) :
    P.independent B A := by
  have e : both B A = both A B := funext fun w => Bool.and_comm (B w) (A w)
  unfold Law.independent
  rw [e, Rat.mul_comm]
  exact h

/-!
Theorem. Given a positive probability for B, independence is equivalent
to the conditional probability of A given B equalling its probability.

Proof. Factor the joint mass by independence and cancel the denominator.
In reverse multiply the conditional equation by the mass of B and use
the product rule.
-/

theorem unchanged (A B : Ω → Bool) (hb : 0 < P.prob B) :
    P.independent A B ↔ P.cond A B = P.prob A := by
  constructor
  · intro h
    unfold Law.cond
    rw [show P.prob (both A B) = _ from h]
    exact Rat.mul_div_cancel (Rat.ne_of_gt hb)
  · intro h
    unfold Law.independent
    rw [← productRule P A B hb, h]

/-!
Exercise. Classify all events independent of themselves.

Hint. Intersecting an event with itself leaves the event unchanged.

Solution. If its mass is p, independence says that p equals its square.
Move the left side to the right and factor as {lit}`p * (p - 1)`.
A product of rationals is zero precisely when a factor vanishes. Both
zero and one satisfy the original equation.
-/

theorem independentSelf (A : Ω → Bool) :
    P.independent A A ↔ P.prob A = 0 ∨ P.prob A = 1 := by
  have e : both A A = A := by funext w; simp [both]
  unfold Law.independent
  rw [e]
  constructor
  · intro h
    have z : P.prob A * (P.prob A - 1) = 0 := by grind
    rcases Rat.mul_eq_zero.mp z with z | z
    · exact Or.inl z
    · right; grind
  · rintro (h | h) <;> simp [h]

/-!
Example. Choose two fair bits by assigning equal mass to the four
ordered pairs. The four rows form a probability law.

Proof. There are four contributions of one quarter to the total of
the constant one. Their sum is one.
-/

theorem bitsMass :
    total [((true,true), ⟨1/4, by decide +kernel⟩),
           ((true,false), ⟨1/4, by decide +kernel⟩),
           ((false,true), ⟨1/4, by decide +kernel⟩),
           ((false,false), ⟨1/4, by decide +kernel⟩)] (fun _ => 1) = 1 := by
  decide +kernel

def bits : Law (Bool × Bool) := ⟨_, bitsMass⟩

def sameBit (w : Bool × Bool) := w.1 == w.2

/-!
Workshop. Take A to be a true first bit, B a true second bit and C
agreement of the bits. Show that each pair is independent but that
the three events are not mutually independent.

Hint. Which row lies in each of the three pairwise intersections?

Solution. Each event contains two rows, so each mass is one half.
Each pair intersects in just the true-true row, of mass one quarter,
as required. The triple intersection is that same row. Its mass is
one quarter, whereas the product of all three probabilities is one eighth.
-/

theorem parityTrap :
    bits.independent Prod.fst Prod.snd ∧ bits.independent Prod.fst sameBit ∧
    bits.independent Prod.snd sameBit ∧
    bits.prob (both (both Prod.fst Prod.snd) sameBit) ≠
      bits.prob Prod.fst * bits.prob Prod.snd * bits.prob sameBit := by
  unfold Law.independent
  decide +kernel

/-!
## 6. Random variables and their distributions

[Page 15](books/FiniteProbability.pdf#page=15)

A random variable is a function from outcomes to values. Its distribution
is the law formed by replacing each outcome with its value and keeping
the weight. A test on values can equally well be made by computing the
value first on each original outcome.

Scope. Values may have any type. Repeated values keep their original rows,
which avoids choosing an ordering for the values.
-/

variable {V : Type}

def pushRows (X : Ω → V) (rows : List (Ω × Weight)) : List (V × Weight) :=
  rows.map (fun row => (X row.1, row.2))

/-!
Lemma. The weighted total of a function on the new rows is the weighted
total of its composition with the random variable on the old rows.

Proof. The totals vanish for empty lists. In both computations the first
term is the original weight times the function evaluated at the new
value. The remaining totals coincide by induction.
-/

theorem transfer (X : Ω → V) (rows : List (Ω × Weight)) (g : V → Rat) :
    total (pushRows X rows) g = total rows (fun w => g (X w)) := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    obtain ⟨w, p⟩ := row
    change p.val * g (X w) + total (pushRows X rows) g =
      p.val * g (X w) + total rows (fun u => g (X u))
    rw [ih]

/-!
Theorem. Replacing outcomes by values preserves normalization.

Proof. Transfer the constant function one. Composing with any random
variable leaves this function constant, so its original total is one.
-/

theorem pushMass (X : Ω → V) :
    total (pushRows X P.rows) (fun _ => 1) = 1 := by
  rw [transfer]
  exact P.unit

def Law.distribution (P : Law Ω) (X : Ω → V) : Law V :=
  ⟨pushRows X P.rows, pushMass P X⟩

/-!
Exercise. Show that testing a value under its distribution gives the
probability of the corresponding event in the original experiment.

Hint. Choose the function in the transfer lemma to pay zero or one.

Solution. The indicator of the test after computing the value is exactly
the composition of the test indicator with the random variable. Transfer
identifies the means of these two functions.
-/

theorem preimage (X : Ω → V) (A : V → Bool) :
    (P.distribution X).prob A = P.prob (fun w => A (X w)) :=
  transfer X P.rows (indicator A)

/-!
Example. Count true bits in the experiment of Lesson 5. The masses at
zero, one and two successes are one quarter, one half and one quarter.

Proof. The two constant pairs each give an extreme count. The other
two rows both give one. Transfer preserves each row weight, so one
receives the sum of two quarters.
-/

def hits (w : Bool × Bool) := w.1.toNat + w.2.toNat

theorem hitsLaw :
    (bits.distribution hits).prob (fun k => k == 0) = 1/4 ∧
    (bits.distribution hits).prob (fun k => k == 1) = 1/2 ∧
    (bits.distribution hits).prob (fun k => k == 2) = 1/4 := by
  decide +kernel

/-!
Theorem. Recording X and then recoding its values by Y gives the
same distribution as recording the composite function directly.

Proof. Both procedures replace each row by the same pair consisting
of Y applied to X at that outcome and the original weight. Mapping
a list twice performs precisely this replacement. Normalization proofs
do not affect equality of the resulting laws.
-/

theorem recode {U : Type} (X : Ω → V) (Y : V → U) :
    (P.distribution X).distribution Y = P.distribution (fun w => Y (X w)) := by
  simp [Law.distribution, pushRows, List.map_map, Function.comp_def]

/-!
## 7. Means and squared error

[Page 17](books/FiniteProbability.pdf#page=17)

To predict an observation X using a single number c, measure the cost by
the square of the difference. Variance is the mean cost incurred by using
the mean as predictor. The second moment is the mean of the square.

Scope. We consider rational predictors and finite laws. Every displayed
moment is a finite sum.
-/

def Law.cost (P : Law Ω) (X : Ω → Rat) (c : Rat) : Rat :=
  P.mean (fun w => (X w - c) * (X w - c))

def Law.variance (P : Law Ω) (X : Ω → Rat) : Rat := P.cost X (P.mean X)

/-!
Lemma. The mean squared error is the second moment minus twice the
predictor times the mean plus the square of the predictor.

Proof. Expand the square row by row. Split the expectation of the three
terms, pull out the coefficient of X, and evaluate the final constant.
-/

theorem expandCost (X : Ω → Rat) (c : Rat) :
    P.cost X c = P.mean (fun w => X w * X w) - 2 * c * P.mean X + c * c := by
  have e : (fun w => (X w - c) * (X w - c)) =
      (fun w => X w * X w + (-2 * c) * X w + c * c) := by
    funext w
    grind
  unfold Law.cost Law.mean
  rw [e, totalAdd, totalAdd, totalScale P.rows (-2 * c)]
  have k := meanConstant P (c * c)
  unfold Law.mean at k
  rw [k]
  grind

/-!
Theorem. Variance equals the second moment minus the square of the mean.

Proof. Substitute the mean for the predictor in the expansion. Two
negative copies and one positive copy of the square leave one negative
copy.
-/

theorem varianceFormula (X : Ω → Rat) :
    P.variance X = P.mean (fun w => X w * X w) - P.mean X * P.mean X := by
  unfold Law.variance
  rw [expandCost]
  grind

/-!
Workshop. Prove that predicting by the mean minimizes the mean squared
error among constant predictors.

Hint. Subtract the variance from the cost of predicting by c.

Solution. Substituting both formulas cancels the second moments. The
remaining difference is the square of the gap between c and the mean. A rational square is nonnegative, so the proposed
cost is at least the variance.
-/

theorem bestPrediction (X : Ω → Rat) (c : Rat) : P.variance X ≤ P.cost X c := by
  rw [varianceFormula, expandCost]
  have sq : 0 ≤ (c - P.mean X) * (c - P.mean X) := by
    by_cases h : 0 ≤ c - P.mean X
    · exact Rat.mul_nonneg h h
    · have h' : 0 ≤ -(c - P.mean X) := by grind
      have e := Rat.mul_nonneg h' h'
      grind
  grind

/-!
Corollary. Among constant predictions only the mean attains the
minimum mean squared error.

Proof. Subtract the variance from the cost. The difference is
the square of the distance from the mean. It vanishes exactly when
one of its two identical factors vanishes, hence exactly at the mean.
-/

theorem optimalIff (X : Ω → Rat) (c : Rat) :
    P.cost X c = P.variance X ↔ c = P.mean X := by
  rw [expandCost, varianceFormula]
  constructor
  · intro h
    have z : (c - P.mean X) * (c - P.mean X) = 0 := by grind
    rcases Rat.mul_eq_zero.mp z with h | h <;> grind
  · intro h
    grind

/-!
Example. For the switch payoff in Lesson 2 the mean is one. Predicting
one costs twenty-seven on average. Predicting zero costs twenty-eight.

Proof. The errors about one are nine and negative three. The weighted
squares sum to eighty-one quarters plus twenty-seven quarters. Moving
the predictor one unit from the mean adds one squared unit.
-/

def payoff (on : Bool) : Rat := if on then 10 else -2

theorem switchRisk :
    switchLaw.variance payoff = 27 ∧ switchLaw.cost payoff 0 = 28 := by
  decide +kernel

/-!
## 8. Two observations at once

[Page 19](books/FiniteProbability.pdf#page=19)

The joint distribution records pairs of values. The covariance of two
numerical observations is the mean of their product minus the product of
their means. Observations are uncorrelated when their covariance is zero.

Scope. Both observations are made in the same experiment. The variance
identity does not require independence.
-/

def Law.cov (P : Law Ω) (X Y : Ω → Rat) : Rat :=
  P.mean (fun w => X w * Y w) - P.mean X * P.mean Y

/-!
Lemma. Covariance is symmetric.

Proof. Commuting the factors in each row preserves the product
observation. Commuting the two scalar means preserves their product too.
-/

theorem covarianceSymm (X Y : Ω → Rat) : P.cov X Y = P.cov Y X := by
  have e : (fun w => X w * Y w) = (fun w => Y w * X w) :=
    funext fun w => Rat.mul_comm _ _
  unfold Law.cov
  rw [e, Rat.mul_comm (P.mean X)]

/-!
Theorem. The variance of a sum equals the sum of the variances plus twice
the covariance.

Proof. Use the second moment formula. The square of the sum has two
individual squares and twice the product. The square of the summed means
has the same pattern. Subtracting pairs of corresponding terms gives
the two variances and twice the covariance.
-/

theorem varianceSum (X Y : Ω → Rat) :
    P.variance (fun w => X w + Y w) =
      P.variance X + P.variance Y + 2 * P.cov X Y := by
  have e : (fun w => (X w + Y w) * (X w + Y w)) =
      (fun w => X w * X w + Y w * Y w + 2 * (X w * Y w)) := by
    funext w
    grind
  rw [varianceFormula, varianceFormula, varianceFormula, e]
  unfold Law.cov Law.mean
  rw [totalAdd, totalAdd, totalScale P.rows 2, totalAdd]
  grind

/-!
Exercise. For two independent events prove that the variance of the
number of successes is the sum of the two indicator variances.

Hint. Multiply the indicators and examine the four possible outcomes.

Solution. The product pays one precisely when both events succeed.
Its mean is therefore their joint probability. Independence makes that
the product of the two means, so the covariance term vanishes.
-/

theorem independentCount (A B : Ω → Bool) (h : P.independent A B) :
    P.variance (fun w => indicator A w + indicator B w) =
      P.variance (indicator A) + P.variance (indicator B) := by
  have e : (fun w => indicator A w * indicator B w) = indicator (both A B) := by
    funext w
    cases ha : A w <;> cases hb : B w <;> simp [indicator, both, ha, hb]
  rw [varianceSum]
  unfold Law.cov
  unfold Law.independent Law.prob at h
  rw [e, h]
  grind

/-!
Example. Let U count true bits minus one, and let V be its square.
The covariance vanishes even though the events U equals zero and V
equals zero are dependent.

Proof. U takes the values negative one, zero and one with masses one
quarter, one half and one quarter. Its mean is zero, and the same
cancellation gives mean zero for its cube UV. Both zero events select
exactly the two unequal pairs, so their joint probability is one half,
twice the product of their individual probabilities.
-/

def offset (w : Bool × Bool) : Rat := (hits w : Rat) - 1
def energy (w : Bool × Bool) : Rat := offset w * offset w

theorem cancellation :
    bits.cov offset energy = 0 ∧
    ¬ bits.independent (fun w => offset w == 0) (fun w => energy w == 0) := by
  unfold Law.independent
  decide +kernel

/-!
Theorem. The covariance of an observation with itself is its variance.

Proof. With equal inputs the expected product is the second moment.
The product of the means is the squared mean. Their difference is
the variance by the formula in Lesson 7.
-/

theorem covSelf (X : Ω → Rat) : P.cov X X = P.variance X :=
  (varianceFormula P X).symm

/-!
## 9. Conditional means

[Page 21](books/FiniteProbability.pdf#page=21)

For a conditional mean on B, first set observations outside B to zero
by multiplying by the indicator. Average the result and divide by the
probability of B. Call this new number the local mean on B.

Scope. The block lemma uses one positive mass. The tower formula uses two.
All conditional means use the corresponding positive divisor.
-/

def Law.localMean (P : Law Ω) (X : Ω → Rat) (B : Ω → Bool) : Rat :=
  P.mean (fun w => X w * indicator B w) / P.prob B

/-!
Lemma. Multiplying the local mean by its block probability gives the
original mean contribution from the block.

Proof. Substitute the defining ratio. Positive block probability permits
cancellation of its denominator.
-/

theorem block (X : Ω → Rat) (B : Ω → Bool) (h : 0 < P.prob B) :
    P.localMean X B * P.prob B = P.mean (fun w => X w * indicator B w) :=
  Rat.div_mul_cancel (Rat.ne_of_gt h)

/-!
Theorem. The overall mean is the weighted average of the two local
means, weighted by the two block probabilities.

Proof. Cancel the block denominators using the lemma. The sum of the
two masked observations is X on every row, since exactly one indicator
is one. Additivity gives the result.
-/

theorem tower (X : Ω → Rat) (B : Ω → Bool)
    (hb : 0 < P.prob B) (hc : 0 < P.prob (fun w => !B w)) :
    P.mean X = P.localMean X B * P.prob B +
      P.localMean X (fun w => !B w) * P.prob (fun w => !B w) := by
  rw [block P X B hb, block P X _ hc]
  unfold Law.mean
  rw [← totalAdd]
  congr 1
  funext w
  cases h : B w <;> simp [indicator, h, Rat.add_zero, Rat.zero_add]

/-!
Workshop. Suppose the two local means agree. Identify their common value.

Hint. What is the sum of the two weights in the theorem?

Solution. Replace the second local mean in the weighted average by
the first. Factor out the common mean. The probabilities of a block
and its complement add to one, so this mean equals the overall mean.
-/

theorem equalBlocks (X : Ω → Rat) (B : Ω → Bool)
    (hb : 0 < P.prob B) (hc : 0 < P.prob (fun w => !B w))
    (h : P.localMean X B = P.localMean X (fun w => !B w)) :
    P.mean X = P.localMean X B := by
  rw [tower P X B hb hc, ← h, ← Rat.mul_add, Rat.add_comm, complement]
  simp

/-!
Example. In the factory the conditional means of the defect indicator
are eight seventeenths on the alarm block and two eighty-thirds on the
quiet block. Their weighted mean is one tenth.

Proof. The indicator counts the defective rows retained in each
block. The alarm block contributes eight hundredths after weighting
and the quiet block contributes two hundredths. Adding recovers ten
defective parts per hundred.
-/

theorem inspectionMeans :
    inspection.localMean (indicator Prod.fst) Prod.snd = 8/17 ∧
    inspection.localMean (indicator Prod.fst) (fun w => !w.2) = 2/83 ∧
    inspection.mean (indicator Prod.fst) = 1/10 := by
  decide +kernel

/-!
## 10. Large values and rare events

[Page 23](books/FiniteProbability.pdf#page=23)

A tail bound limits the probability of large observations using a simpler
average. The key is to replace the observation by a smaller one which
has a known mean on the event in question.

Scope. Markov uses a positive threshold. The pointwise lemma allows any t. Bounds are written after multiplication
by the threshold so every comparison uses exact rational operations.
-/

/-!
Lemma. A nonnegative observation which reaches at least t throughout
an event dominates t times its indicator, pointwise.

Proof. Inside the event the right side is t, so the threshold assumption
applies. Outside it the right side is zero, so nonnegativity suffices.
-/

theorem indicatorBound (X : Ω → Rat) (A : Ω → Bool) (t : Rat)
    (hx : ∀ w, 0 ≤ X w) (ha : ∀ w, A w = true → t ≤ X w) (w : Ω) :
    t * indicator A w ≤ X w := by
  cases h : A w with
  | false => simpa [indicator, h] using hx w
  | true => simpa [indicator, h] using ha w h

/-!
Theorem. Markov's inequality. For a nonnegative observation X, the
probability of reaching or exceeding t, multiplied by t, is at most
the mean of X.

Proof. Use the event determined by the threshold test. The pointwise
bound compares two observations, so the order is preserved by taking
means. Pull the scalar t outside the mean of the indicator.
-/

theorem markov (X : Ω → Rat) (t : Rat) (_ht : 0 < t) (hx : ∀ w, 0 ≤ X w) :
    t * P.prob (fun w => decide (t ≤ X w)) ≤ P.mean X := by
  unfold Law.prob Law.mean
  rw [← totalScale]
  apply totalMono
  apply indicatorBound _ _ _ hx
  intro w h
  exact of_decide_eq_true h

/-!
Exercise. Show that the inequality can be sharp by taking the switch
observation to be ten when on and zero when off, with threshold ten.

Hint. Compare the observation directly to ten times its success indicator.

Solution. The threshold is reached on the on row only. Both the mean and
the threshold times the tail probability are ten quarters.
-/

theorem sharpBound :
    10 * switchLaw.prob (fun w => decide ((10 : Rat) ≤ if w then 10 else 0)) =
      switchLaw.mean (fun w => if w then 10 else 0) := by
  decide +kernel

/-!
Workshop. Can Markov's inequality fail if a payoff can be negative?
Use the switch payoff and threshold ten.

Hint. Compare the payoff with the observation in the sharp example.

Solution. The tail event still has probability one quarter. Its mass
times ten is five halves. The cost on the off row lowers the mean to
one, which is strictly smaller. On that row the scaled indicator is
zero and the payoff is negative, so the first comparison fails.
-/

theorem signedCounterexample :
    switchLaw.mean payoff < 10 * switchLaw.prob (fun w => decide (10 ≤ payoff w)) := by
  decide +kernel

/-!
## 11. From variance to concentration

[Page 25](books/FiniteProbability.pdf#page=25)

The deviation of X is its difference from its mean. Test for deviations
of size at least t by testing whether their squares reach the square of t.
This treats the upper and lower tails together.

Scope. Chebyshev and the workshop use positive rational t and the squared tail test. The common mean
of repeated measurements will be handled in the next lesson.
-/

def far (X : Ω → Rat) (c t : Rat) (w : Ω) : Bool :=
  decide (t * t ≤ (X w - c) * (X w - c))

/-!
Lemma. A rational square is nonnegative.

Proof. For a nonnegative input multiply two nonnegative factors. For a
negative input negate both factors first, since the two signs cancel.
-/

theorem squareNonnegative (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -x := by grind
    have e := Rat.mul_nonneg h' h'
    grind

/-!
Theorem. Chebyshev's inequality. The probability of a squared deviation
of at least t squared, times t squared, is at most the variance.

Proof. The observation given by squared deviation is nonnegative by
the lemma. Its mean is the variance by definition. Apply Markov's
inequality to this observation with positive threshold t squared.
-/

theorem chebyshev (X : Ω → Rat) (t : Rat) (ht : 0 < t) :
    (t * t) * P.prob (far X (P.mean X) t) ≤ P.variance X := by
  have pos := Rat.mul_lt_mul_of_pos_left ht ht
  rw [Rat.mul_zero] at pos
  exact markov P (fun w => (X w - P.mean X) * (X w - P.mean X))
    (t * t) pos (fun _ => squareNonnegative _)

/-!
Workshop. Suppose variance is zero. For each positive rational t, show
that the event of squared deviation at least t squared has mass zero.

Hint. A positive probability would give a strictly positive product.

Solution. Chebyshev bounds the product by zero. If the probability were
positive, multiplying it by the positive threshold twice would contradict
this bound. The probability is nonnegative, so it equals zero.
-/

theorem zeroSpread (X : Ω → Rat) (h : P.variance X = 0)
    (t : Rat) (ht : 0 < t) : P.prob (far X (P.mean X) t) = 0 := by
  have b := chebyshev P X t ht
  rw [h] at b
  have nn := (bounds P (far X (P.mean X) t)).1
  by_cases hp : 0 < P.prob (far X (P.mean X) t)
  · have h₁ := Rat.mul_lt_mul_of_pos_left hp ht
    rw [Rat.mul_zero] at h₁
    have h₂ := Rat.mul_lt_mul_of_pos_left h₁ ht
    rw [Rat.mul_zero, ← Rat.mul_assoc] at h₂
    grind
  · grind

/-!
Example. For the centered bit count U from Lesson 8, the two tails
at distance one attain Chebyshev's bound exactly.

Proof. The mean is zero. At each extreme the squared deviation is one
and in the middle it is zero, so the variance is one half. Both
extremes meet the threshold with equality, giving the same probability.
-/

theorem tightChebyshev :
    bits.variance offset = 1/2 ∧ bits.prob (far offset (bits.mean offset) 1) = 1/2 := by
  decide +kernel

/-!
## 12. Repeated measurements

[Page 27](books/FiniteProbability.pdf#page=27)

Let S be the sum of the first n observations of a sequence, starting at
index zero. We compare S to n times a common mean. The test for a deviation
of size t in the average is a deviation of size n times t in this sum.

Scope. Only indices from zero through n minus one enter the bound. The variance hypothesis requires
zero covariance of each new observation with the previous sum. No
distributional limit or infinite sequence of independent events is assumed.
-/

def partialSum (X : Nat → Ω → Rat) : Nat → Ω → Rat
  | 0 => fun _ => 0
  | n + 1 => fun w => partialSum X n w + X n w

/-!
Lemma. If the first n observations each have mean m, their sum has
mean n times m. No restriction is imposed at later indices.

Proof. The empty sum has mean zero. Adding the next observation adds m
to the mean by linearity, giving the induction step.
-/

theorem sumMean (X : Nat → Ω → Rat) (m : Rat)
    (n : Nat) (h : ∀ i < n, P.mean (X i) = m) :
    P.mean (partialSum X n) = (n : Rat) * m := by
  induction n with
  | zero =>
    change P.mean (fun _ => 0) = (0 : Rat) * m
    rw [meanConstant, Rat.zero_mul]
  | succ n ih =>
    have e : P.mean (partialSum X (n+1)) =
        P.mean (partialSum X n) + P.mean (X n) := totalAdd P.rows _ _
    rw [e, ih (fun i hi => h i (by omega)), h n (by omega)]
    grind

/-!
Theorem. Assume that each of the first n observations has variance v
and zero covariance with its preceding sum. Their sum has variance n times v.

Proof. At zero both moments of the empty sum vanish. Apply the variance
of a sum formula to each new observation. Its covariance term vanishes
and its variance contributes exactly v at each step.
-/

theorem sumVariance (X : Nat → Ω → Rat) (v : Rat) (n : Nat)
    (hv : ∀ i < n, P.variance (X i) = v)
    (hc : ∀ i < n, P.cov (partialSum X i) (X i) = 0) :
    P.variance (partialSum X n) = (n : Rat) * v := by
  induction n with
  | zero =>
    change P.variance (fun _ => 0) = (0 : Rat) * v
    rw [varianceFormula, meanConstant, meanConstant]
    grind
  | succ n ih =>
    rw [partialSum, varianceSum, ih (fun i hi => hv i (by omega))
      (fun i hi => hc i (by omega)), hv n (by omega), hc n (by omega)]
    grind

/-!
Exercise. Let the first n measurements have common mean m, common
variance v and zero covariance with their respective preceding sums.
For positive n and t, prove that the probability of a squared deviation
of their sum from n times m by at least the square of n times t,
multiplied by that square, is at most n times v.

Hint. Use the two preceding identities to rewrite Chebyshev's inequality.

Solution. Use threshold n times t for the sum. The square of this
threshold multiplies the tail probability. The centre is n times m and
the variance on the right is n times v, as claimed.
-/

theorem sampleBound (X : Nat → Ω → Rat) (m v t : Rat) (n : Nat)
    (hn : 0 < (n : Rat)) (ht : 0 < t) (hm : ∀ i < n, P.mean (X i) = m)
    (hv : ∀ i < n, P.variance (X i) = v)
    (hc : ∀ i < n, P.cov (partialSum X i) (X i) = 0) :
    (n * t) * (n * t) * P.prob (far (partialSum X n) (n * m) (n * t)) ≤ n * v := by
  have pos := Rat.mul_lt_mul_of_pos_left ht hn
  rw [Rat.mul_zero] at pos
  have b := chebyshev P (partialSum X n) (n * t) pos
  rwa [sumMean P X m n hm, sumVariance P X v n hv hc] at b

/-!
Workshop. Test the finite hypotheses with the two indicators of
Lesson 5. Set every later measurement to zero. Verify the common mean,
variance and zero covariance condition at both required indices and
find the probability that the sum differs from one by at least one.

Hint. The preceding sum for the first bit is zero. For the second
bit it is just the first indicator.

Solution. Each bit has mean one half and second moment one half,
so its variance is one quarter. The first covariance is zero because
one input vanishes. The second uses a joint mass of one quarter and
a product of means of one quarter. The extreme pairs each have
probability one quarter. Thus the tail has probability one half,
even though measurements from index two onward have variance zero.
-/

def twoReadings : Nat → Bool × Bool → Rat
  | 0 => indicator Prod.fst
  | 1 => indicator Prod.snd
  | _ => fun _ => 0

theorem twoReadingTest :
    (∀ i < 2, bits.mean (twoReadings i) = 1/2 ∧
      bits.variance (twoReadings i) = 1/4 ∧
      bits.cov (partialSum twoReadings i) (twoReadings i) = 0) ∧
    bits.prob (far (partialSum twoReadings 2) 1 1) = 1/2 ∧
    bits.variance (twoReadings 2) = 0 := by
  constructor
  · intro i hi
    have e : i = 0 ∨ i = 1 := by omega
    rcases e with rfl | rfl <;> decide +kernel
  · decide +kernel

/-!
## 13. Waiting for the first success

[Page 30](books/FiniteProbability.pdf#page=30)

Imagine a sequence of trials. Whenever survival through n trials has
positive probability, take the conditional chance of another failure
to be q. This suggests
a recurrence for the surviving mass. Start with one and multiply by q
after each failure. The first success on trial n plus one has mass equal
to the surviving mass after n trials times one minus q.

Scope. We analyze the recurrence at finite horizons. A conditional ratio needs positive surviving mass. Use q between zero
and one as a probability. The algebraic identities hold even for an
arbitrary rational q, and include both endpoints.
-/

def survival (q : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => survival q n * q

def successMass (q : Rat) (n : Nat) := survival q n * (1 - q)

def byTrial (q : Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => byTrial q n + successMass q n

/-!
Lemma. The first success mass on a trial is the drop in survival mass
across that trial.

Proof. Expand the factor one minus q. The term containing q equals
survival after the trial by the recursion.
-/

theorem dropMass (q : Rat) (n : Nat) :
    successMass q n = survival q n - survival q (n + 1) := by
  rw [successMass, survival]
  grind

/-!
Theorem. The accumulated first success mass through n trials plus the
mass still waiting equals one.

Proof. Before the first trial the two quantities are zero and one.
At each step the new success mass is precisely the decrease in survival.
Their sum therefore stays unchanged.
-/

theorem finiteWaiting (q : Rat) (n : Nat) : byTrial q n + survival q n = 1 := by
  induction n with
  | zero => rw [byTrial, survival, Rat.zero_add]
  | succ n ih =>
    rw [byTrial, dropMass]
    grind

/-!
Workshop. Prove a multiplicative form of the memoryless property. The
mass surviving m plus n trials is the product of the two survival masses.

Hint. Induct on the number of additional trials.

Solution. With zero extra trials the second factor is one. Adding an
extra trial multiplies the previous mass by q. By induction the previous
mass splits into two factors, and associativity attaches q to the second
factor to give the next survival mass.
-/

theorem memoryless (q : Rat) (m n : Nat) :
    survival q (m + n) = survival q m * survival q n := by
  induction n with
  | zero => rw [Nat.add_zero, survival, Rat.mul_one]
  | succ n ih =>
    rw [Nat.add_succ, survival, ih, survival, Rat.mul_assoc]

/-!
Corollary. Whenever survival through m trials has positive mass,
the ratio of survival through m plus n to survival through m equals
the survival mass for n fresh trials.

Proof. Factor the longer survival using the workshop. Commute the
factors and cancel the positive divisor. If q is zero and m is
positive, this conditional interpretation is unavailable.
-/

theorem residualSurvival (q : Rat) (m n : Nat) (h : 0 < survival q m) :
    survival q (m+n) / survival q m = survival q n := by
  rw [memoryless, Rat.mul_comm]
  exact Rat.mul_div_cancel (Rat.ne_of_gt h)

/-!
Example. When the failure chance is one half, the chance of a first
success on trial three is one eighth. The chance of success by then
is seven eighths.

Proof. Two failures leave one quarter of the mass. Half of this
succeeds on the next trial. The other eighth remains, so the
accumulated successful mass is one minus one eighth.
-/

theorem threeTrials : successMass (1/2) 2 = 1/8 ∧ byTrial (1/2) 3 = 7/8 := by
  decide +kernel

/-!
## 14. Two-state Markov chains

[Page 32](books/FiniteProbability.pdf#page=32)

A Markov update uses only the current state to select the next state.
From state zero move to one with probability a. From one move to zero
with probability b. If the current mass of one is x, its next mass comes
from entries from zero and stays in one. A stationary mass is unchanged
by the update.

Scope. For probabilities, rates and starting masses lie between zero and one inclusive. The
stationarity and difference identities also hold as polynomial formulas.
-/

def step (a b x : Rat) := (1 - x) * a + x * (1 - b)

def unitInterval (x : Rat) : Prop := 0 ≤ x ∧ x ≤ 1

/-!
Lemma. Valid transition rates carry a valid mass to a valid mass.

Proof. The new mass is the sum of two nonnegative products. Each is
bounded above by its starting mass, since the corresponding transition
probability is at most one. These two starting masses sum to one.
-/

theorem validStep {a b x : Rat} (ha : unitInterval a) (hb : unitInterval b)
    (hx : unitInterval x) : unitInterval (step a b x) := by
  unfold unitInterval at *
  have nx : 0 ≤ 1 - x := by grind
  have nb : 0 ≤ 1 - b := by grind
  have ub : 1 - b ≤ 1 := by grind
  have l := Rat.mul_nonneg nx ha.1
  have r := Rat.mul_nonneg hx.1 nb
  have s := Rat.mul_le_mul_of_nonneg_left ha.2 nx
  have t := Rat.mul_le_mul_of_nonneg_left ub hx.1
  unfold step
  grind

/-!
Theorem. A mass x is stationary exactly when the two directed flows
between states are equal.

Proof. Subtract the current mass from the updated mass. The difference
is the inflow from zero minus the outflow to zero. This vanishes exactly
when those flows agree.
-/

theorem balance (a b x : Rat) : step a b x = x ↔ (1 - x) * a = x * b := by
  unfold step
  constructor <;> intro h <;> grind

/-!
Exercise. Determine how one update changes the difference between two
starting masses.

Hint. Expand both expressions before subtracting.

Solution. The constant terms a cancel, leaving the coefficient one minus
a minus b multiplying the old difference. In particular the formula
also covers a zero coefficient.
-/

theorem stepDifference (a b x y : Rat) :
    step a b x - step a b y = (1 - a - b) * (x - y) := by
  unfold step
  grind

/-!
Theorem. If the sum of the two rates is positive, a mass is stationary
exactly when it is the entry rate divided by the sum of the rates.

Proof. Balance expands to a equals x times the sum of the rates.
Divide by the positive sum for necessity. Conversely multiply the
proposed ratio by that sum and expand to recover balance.
-/

theorem stationaryFormula (a b x : Rat) (h : 0 < a + b) :
    step a b x = x ↔ x = a / (a + b) := by
  rw [balance]
  constructor
  · intro e
    have k : x * (a + b) = a := by grind
    exact (Rat.mul_div_cancel (a := x) (Rat.ne_of_gt h)).symm.trans (by rw [k])
  · intro e
    have k := Rat.div_mul_cancel (a := a) (Rat.ne_of_gt h)
    grind

/-!
Example. A chain enters state one with probability one quarter and
leaves with probability one half. One third is stationary. With both
rates zero, every mass stays fixed.

Proof. At one third the two flows each equal one sixth. At zero
rates both flows vanish regardless of the initial mass.
-/

theorem balanceCases (x : Rat) :
    step (1/4) (1/2) (1/3) = 1/3 ∧ step 0 0 x = x := by
  exact ⟨by decide +kernel, by unfold step; grind⟩

/-!
## 15. Designing a sampling rule

[Page 34](books/FiniteProbability.pdf#page=34)

To sample a target law on two states, propose switching to the other
state. Suppose the target mass x of one is positive and at most one
half. Accept every proposal from one to zero, and accept a proposal from
zero to one with probability {lit}`x / (1 - x)`. This design balances the
two flows.

Scope. We establish stationarity and its uniqueness for this two-state
rule. The alternating trajectory rules out convergence to any rational
limit using positive rational tolerances.
-/

/-!
Lemma. The proposed acceptance probability is in the unit interval.

Proof. The denominator is positive and the numerator lies between zero
and the denominator. Multiply the ratio by the denominator to recover x.
A negative ratio would give a negative product, and a ratio greater
than one would give a product greater than the denominator.
-/

theorem validRatio (x : Rat) (hx : 0 < x) (h : x ≤ 1 - x) :
    unitInterval (x / (1 - x)) := by
  have d : 0 < 1 - x := by grind
  have e : x / (1 - x) * (1 - x) = x := Rat.div_mul_cancel (Rat.ne_of_gt d)
  constructor
  · by_cases s : x / (1 - x) < 0
    · have c := Rat.mul_lt_mul_of_pos_left s d
      rw [Rat.mul_zero, Rat.mul_comm, e] at c
      grind
    · exact Rat.not_lt.mp s
  · by_cases s : 1 < x / (1 - x)
    · have c := Rat.mul_lt_mul_of_pos_left s d
      rw [Rat.mul_one, Rat.mul_comm, e] at c
      grind
    · exact Rat.not_lt.mp s

/-!
Theorem. The proposed rule preserves the target mass.

Proof. The incoming flow is one minus x multiplied by the acceptance
ratio. Since one minus x is positive, cancellation gives x. The outgoing
flow is x multiplied by one. Apply the balance equivalence.
-/

theorem targetStationary (x : Rat) (_hx : 0 < x) (h : x ≤ 1 - x) :
    step (x / (1 - x)) 1 x = x := by
  have d : 0 < 1 - x := by grind
  apply (balance _ _ _).mpr
  rw [Rat.mul_one, Rat.mul_comm]
  exact Rat.div_mul_cancel (Rat.ne_of_gt d)

/-!
Exercise. Show that this is the only stationary mass.

Hint. Subtract the two stationary equations using the previous lesson.

Solution. The difference between stationary masses equals its own
product by the negative acceptance ratio. Moving all terms to one side
gives the difference times one plus the ratio equal to zero. The latter
factor is strictly positive by the lemma, so the difference vanishes.
-/

theorem uniqueStationary (x y : Rat) (hx : 0 < x) (h : x ≤ 1 - x)
    (hy : step (x / (1 - x)) 1 y = y) : y = x := by
  have e := stepDifference (x / (1 - x)) 1 y x
  rw [hy, targetStationary x hx h] at e
  have nn := (validRatio x hx h).1
  have z : (y - x) * (1 + x / (1 - x)) = 0 := by grind
  rcases Rat.mul_eq_zero.mp z with hz | hz <;> grind

/-!
Example. At a target of one half both directions are always accepted.
Compute the first two updates starting with all mass on zero.

Proof. The acceptance ratio at one half is one. The first update moves
the full mass to state one. The second returns it to state zero. At mass one half
the inflow and outflow are equal, so this mass is stationary.
-/

theorem alternating :
    step 1 1 0 = 1 ∧ step 1 1 (step 1 1 0) = 0 ∧ step 1 1 (1/2) = 1/2 := by
  decide +kernel

/-!
Define the trajectory by applying the same update at every time,
starting at zero. Time is a natural number.
-/

def flipMass : Nat → Rat
  | 0 => 0
  | n+1 => step 1 1 (flipMass n)

/-!
Lemma. At each even time the mass is zero. At each odd time it is one.

Proof. The first pair follows from the initial condition and the first
update. If the current pair is zero and one, the next update returns
zero and the update after it returns one. This proves both formulas
by induction on the pair number.
-/

theorem evenOddMass (n : Nat) :
    flipMass (2*n) = 0 ∧ flipMass (2*n+1) = 1 := by
  induction n with
  | zero => exact ⟨rfl, alternating.1⟩
  | succ n ih =>
    have back : step 1 1 1 = 0 := by
      have h := alternating.2.1
      rwa [alternating.1] at h
    have e : flipMass (2*(n+1)) = 0 := by
      rw [show 2*(n+1) = 2*n+1+1 by omega, flipMass, ih.2, back]
    exact ⟨e, by rw [flipMass, e, alternating.1]⟩

/-!
Workshop. Prove that the trajectory has no rational limit. Convergence
to L means that for every positive tolerance all sufficiently late
values are strictly between L minus the tolerance and L plus it.

Hint. Choose a tolerance of one half and find two consecutive times
after any proposed cutoff.

Solution. If the cutoff is N, both twice N and twice N plus one are
late enough. Their masses are zero and one. For zero to lie in the open
interval, L must be less than one half. For one to lie in it, L must be
greater than one half. These inequalities contradict each other.
-/

theorem flipHasNoLimit :
    ¬ ∃ L : Rat, ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n →
       L - ε < flipMass n ∧ flipMass n < L + ε := by
  rintro ⟨L, h⟩
  obtain ⟨N, late⟩ := h (1/2) (by decide +kernel)
  have left := (late (2*N) (by omega)).1
  have right := (late (2*N+1) (by omega)).2
  rw [(evenOddMass N).1] at left
  rw [(evenOddMass N).2] at right
  grind

/-!
Exercise. Tune the sampler to a target of one third. Start in state
zero and compute the first two masses at state one. Check the target.

Hint. Divide one third by two thirds before updating.

Solution. The forward acceptance probability is one half. The first
update puts half the mass on one. On the next update all that mass
returns, and half of the remaining half enters, leaving one quarter.
At one third the incoming third exactly replaces the outgoing third.
-/

theorem samplerThird :
    step (1/2) 1 0 = 1/2 ∧ step (1/2) 1 (step (1/2) 1 0) = 1/4 ∧
    step (1/2) 1 (1/3) = 1/3 := by
  decide +kernel

/-!
## 16. Prediction from a binary signal

[Page 37](books/FiniteProbability.pdf#page=37)

A dispatcher predicts a delay X. Before making a prediction she learns
whether an alarm B sounded. She can now keep two forecasts, one for
each answer. On the alarm block she pays squared error only on rows
where B holds. Divide that contribution by the block probability to
obtain the conditional cost. Its value at the local mean is the
conditional variance.

Scope. Both forecasts are rational constants. A conditional cost is
interpreted only on a block of positive probability.
-/

def sqLoss (X : Ω → Rat) (c : Rat) (w : Ω) : Rat :=
  (X w - c) * (X w - c)

def Law.localCost (P : Law Ω) (X : Ω → Rat) (B : Ω → Bool) (c : Rat) :=
  P.localMean (sqLoss X c) B

def Law.localVar (P : Law Ω) (X : Ω → Rat) (B : Ω → Bool) :=
  P.localCost X B (P.localMean X B)

/-!
Lemma. On a block of positive probability the conditional cost of
predicting c is the conditional second moment minus twice c times
the local mean plus the square of c.

Proof. Multiply the proposed identity by the block probability.
The product rule for local means turns each conditional quantity
into a masked sum. Expanding the squared loss before masking gives
three terms. Take the constant factors outside their sums. The
indicator alone has mean equal to the block probability, so the
products agree. Cancel the positive probability.
-/

theorem expandLocalCost (X : Ω → Rat) (B : Ω → Bool) (c : Rat)
    (hb : 0 < P.prob B) :
    P.localCost X B c = P.localMean (fun w => X w * X w) B -
      2 * c * P.localMean X B + c * c := by
  have e : (fun w => sqLoss X c w * indicator B w) =
      (fun w => X w * X w * indicator B w +
        (-2 * c) * (X w * indicator B w) + (c * c) * indicator B w) := by
    funext w
    unfold sqLoss
    grind
  have h := block P (sqLoss X c) B hb
  have h₁ := block P (fun w => X w * X w) B hb
  have h₂ := block P X B hb
  unfold Law.mean at h h₁ h₂
  rw [e, totalAdd, totalAdd, totalScale P.rows (-2 * c),
    totalScale P.rows (c * c), ← h₁, ← h₂] at h
  have hp : total P.rows (indicator B) = P.prob B := rfl
  rw [hp] at h
  unfold Law.localCost
  have g : ∀ a b d : Rat, (a - 2 * c * b + c * c) * d =
      a * d + (-2 * c) * (b * d) + (c * c) * d := by
    clear h h₁ h₂ hb e hp
    intro a b d
    grind
  rw [← g] at h
  have h' := congrArg (fun z => z / P.prob B) h
  simpa only [Rat.mul_div_cancel (Rat.ne_of_gt hb)] using h'

/-!
Theorem. The excess conditional cost of predicting c instead of
the local mean is exactly the square of their difference.

Proof. Expand both costs. Their conditional second moments cancel.
If m denotes the local mean, the terms left are c squared minus
twice c times m plus m squared. Completing the square gives the
claimed identity.
-/

theorem localPenalty (X : Ω → Rat) (B : Ω → Bool) (c : Rat)
    (hb : 0 < P.prob B) :
    P.localCost X B c = P.localVar X B +
      (c - P.localMean X B) * (c - P.localMean X B) := by
  unfold Law.localVar
  rw [expandLocalCost P X B c hb, expandLocalCost P X B _ hb]
  grind

/-!
Example. An alarm is equally likely to accompany a delay of zero
or one minute. Without an alarm, the delay is equally likely to be
two or three minutes. Give all four rows equal weight. Check that
these rows form a probability law.

Proof. Each row contributes a quarter to the total mass. Adding
the four quarters gives one.
-/

theorem delayMass :
    total [((0 : Nat), ⟨1/4, by decide +kernel⟩),
      (1, ⟨1/4, by decide +kernel⟩), (2, ⟨1/4, by decide +kernel⟩),
      (3, ⟨1/4, by decide +kernel⟩)] (fun _ => 1) = 1 := by
  decide +kernel

def delayLaw : Law Nat := ⟨_, delayMass⟩
def delay (w : Nat) : Rat := w
def alarm (w : Nat) : Bool := decide (w < 2)

/-!
Example. Find the best alarm forecast and the cost of predicting
two minutes on that block.

Proof. The conditional mean of zero and one is one half. Both
deviations from that mean have square one quarter. Predicting two
gives squared errors four and one, with conditional mean five halves.
The excess is nine quarters, the square of three halves.
-/

theorem alarmPrediction :
    delayLaw.localMean delay alarm = 1/2 ∧
    delayLaw.localVar delay alarm = 1/4 ∧
    delayLaw.localCost delay alarm 2 = 5/2 := by
  decide +kernel

/-!
Exercise. Prove that the unique forecast attaining the conditional
variance on a positive block is its local mean.

Hint. A product of two rational numbers is zero only if a factor
is zero.

Solution. Subtract the conditional variance in the penalty identity.
Equality of the costs forces the squared difference to vanish, so
the forecast is the local mean. Conversely substituting that mean
makes the penalty zero.
-/

theorem uniqueLocalForecast (X : Ω → Rat) (B : Ω → Bool) (c : Rat)
    (hb : 0 < P.prob B) :
    P.localCost X B c = P.localVar X B ↔ c = P.localMean X B := by
  rw [localPenalty P X B c hb]
  constructor
  · intro h
    have e : (c - P.localMean X B) * (c - P.localMean X B) = 0 := by grind
    rcases Rat.mul_eq_zero.mp e with a | a <;> grind
  · intro h
    rw [h]
    grind

/-!
## 17. The law of total variance

[Page 40](books/FiniteProbability.pdf#page=40)

The alarm forecasts remove one source of error. The remaining
uncertainty lies inside each block. To measure what we gain, compare
one global forecast with the two local forecasts. The average within
blocks uses each block probability as its weight.

Scope. Both alarm states must have positive mass. Every term in the
decomposition is measured in squared units of the observation.
-/

/-!
Lemma. For two masses p and q summing to one and values x and y,
let m be their weighted mean. The weighted mean of the squared
distances to m is p times q times the squared gap between x and y.

Proof. The difference m minus x equals q times the gap y minus x.
The difference m minus y equals p times the opposite gap. Squaring
and averaging gives the squared gap times pq times the sum of p
and q. That sum is one.
-/

theorem gapIdentity (p q x y m : Rat) (hs : q + p = 1)
    (hm : m = x * p + y * q) :
    (m - x) * (m - x) * p + (m - y) * (m - y) * q =
      p * q * ((x - y) * (x - y)) := by
  have e : q = 1 - p := by grind
  rw [hm, e]
  grind

/-!
Theorem. Total variance equals the weighted average of the two
conditional variances plus the product of the two probabilities
times the squared difference of the two local means.

Proof. Predict by the overall mean. Split its cost over the two
blocks using the tower formula for the squared loss. The penalty
identity decomposes each conditional cost into its own variance and
a squared distance from the global mean. The tower formula for X
identifies this global mean as the weighted mean of the two local
ones. The gap identity now combines the two weighted distances.
-/

theorem totalVariance (X : Ω → Rat) (B : Ω → Bool)
    (hb : 0 < P.prob B) (hc : 0 < P.prob (fun w => !B w)) :
    let C := fun w => !B w
    let d := P.localMean X B - P.localMean X C
    P.variance X = P.localVar X B * P.prob B + P.localVar X C * P.prob C +
      P.prob B * P.prob C * (d * d) := by
  let C := fun w => !B w
  have e : P.variance X = P.localCost X B (P.mean X) * P.prob B +
      P.localCost X C (P.mean X) * P.prob C :=
    tower P (sqLoss X (P.mean X)) B hb hc
  have g := gapIdentity (P.prob B) (P.prob C) (P.localMean X B)
    (P.localMean X C) (P.mean X) (complement P B) (tower P X B hb hc)
  dsimp only
  rw [e, localPenalty P X B _ hb, localPenalty P X C _ hc, ← g]
  grind

/-!
Example. Compute the variance of the four equally likely delays
and separate the two sources of variation.

Proof. The mean is three halves. The squared deviations from it
are nine quarters, one quarter, one quarter and nine quarters.
Their mean is five quarters. On each block the two values differ
by one and are equally likely, giving conditional variance one
quarter. The local means differ by two, so the between-block term
is one quarter times four, or one.
-/

theorem delayVariance :
    delayLaw.variance delay = 5/4 ∧
    delayLaw.localVar delay (fun w => !alarm w) = 1/4 ∧
    delayLaw.localMean delay (fun w => !alarm w) -
      delayLaw.localMean delay alarm = 2 := by
  decide +kernel

/-!
Workshop. Show that the average within-block variance can never
exceed the original variance.

Hint. Identify the sign of the between-block term.

Solution. Both probabilities are positive, so their product is
positive. The squared gap is nonnegative. Multiplication gives a
nonnegative term, and dropping it gives the inequality.
-/

theorem withinBound (X : Ω → Rat) (B : Ω → Bool)
    (hb : 0 < P.prob B) (hc : 0 < P.prob (fun w => !B w)) :
    let C := fun w => !B w
    P.localVar X B * P.prob B + P.localVar X C * P.prob C ≤ P.variance X := by
  let C := fun w => !B w
  have nn := Rat.mul_nonneg (Rat.le_of_lt (Rat.mul_pos hb hc))
    (squareNonnegative (P.localMean X B - P.localMean X C))
  dsimp only
  rw [totalVariance P X B hb hc]
  grind

/-!
## 18. Independent trials by construction

[Page 43](books/FiniteProbability.pdf#page=43)

How can a new trial be independent of everything observed so far?
Split each old row of weight r into two rows. Append a failure with
weight r times one minus p and a success with weight r times p. The
same success probability is used on every row. We package the number
p with a proof that it lies between zero and one.

Scope. One trial is appended to any finite law. The endpoint choices
zero and one are allowed. No division by a branch probability is needed.
-/

abbrev Chance := {p : Rat // unitInterval p}

def splitRows (p : Chance) : List (Ω × Weight) → List ((Ω × Bool) × Weight)
  | [] => []
  | (w, r) :: rows =>
    ((w, false), ⟨r.val * (1 - p.val), Rat.mul_nonneg r.property
      (by have h := p.property.2; grind)⟩) ::
    ((w, true), ⟨r.val * p.val, Rat.mul_nonneg r.property p.property.1⟩) ::
    splitRows p rows

/-!
Lemma. The total of a payoff on the split rows is the weighted
average of its old totals with the new answer fixed at failure
and at success. The weights are one minus p and p.

Proof. The assertion holds for the empty list because both totals
are zero. Adding one old row contributes its two new payoffs, each
multiplied by the original weight and the appropriate branch weight.
Group each contribution with the corresponding total for the tail.
-/

theorem splitTotal (p : Chance) (rows : List (Ω × Weight))
    (f : Ω × Bool → Rat) :
    total (splitRows p rows) f =
      (1 - p.val) * total rows (fun w => f (w, false)) +
      p.val * total rows (fun w => f (w, true)) := by
  induction rows with
  | nil => simp [splitRows, total, Rat.add_zero]
  | cons row rows ih =>
    obtain ⟨w, r⟩ := row
    simp only [splitRows, total, ih]
    grind

/-!
Theorem. Splitting a probability law gives another probability law.

Proof. Apply the lemma to a payoff of one on every row. Each old
total is one by normalization. The branch probabilities sum to one.
-/

theorem splitMass (p : Chance) :
    total (splitRows p P.rows) (fun _ => 1) = 1 := by
  rw [splitTotal, P.unit]
  grind

def Law.trial (P : Law Ω) (p : Chance) : Law (Ω × Bool) :=
  ⟨_, splitMass P p⟩

/-!
Theorem. Every old event keeps its probability. The new success
has probability p, and it is independent of every old event.

Proof. For an old event both branches give its original indicator,
so their weighted average is the original probability. For success
the failure branch gives zero and the success branch gives one.
For the intersection, only the success branch pays, and it pays
the original indicator. Its mean is p times the old probability,
which is the required product.
-/

theorem freshTrial (p : Chance) (A : Ω → Bool) :
    (P.trial p).prob (fun w => A w.1) = P.prob A ∧
    (P.trial p).prob Prod.snd = p.val ∧
    (P.trial p).independent (fun w => A w.1) Prod.snd := by
  have z := meanConstant P 0
  unfold Law.mean at z
  have e : (fun w : Ω => indicator (both (fun u => A u.1) Prod.snd)
      (w, false)) = fun _ => 0 := by
    funext w
    simp [both, indicator]
  unfold Law.independent Law.prob Law.mean Law.trial
  simp only [splitTotal, e]
  change ((1 - p.val) * P.prob A + p.val * P.prob A = P.prob A) ∧
    ((1 - p.val) * total P.rows (fun _ => 0) +
      p.val * total P.rows (fun _ => 1) = p.val) ∧ _
  simp [both, indicator, P.unit, z, Law.prob, Law.mean]
  grind

def fair : Chance := ⟨1/2, by unfold unitInterval; decide +kernel⟩

/-!
Example. Append a fair trial to the switch from Lesson 2. Find
the probability that the switch is on and the new trial succeeds.

Proof. The on row has mass one quarter. Its two new branches have
mass one eighth each. Only its success branch qualifies.
-/

theorem switchAndTrial :
    (switchLaw.trial fair).prob (both Prod.fst Prod.snd) = 1/8 := by
  decide +kernel

/-!
Exercise. How many rows are produced by one split if rows of zero
weight are retained?

Hint. Count rows before merging any repeated outcomes.

Solution. The empty list contributes no rows. Each new original row
contributes two, so induction gives twice the original length.
-/

theorem splitLength (p : Chance) (rows : List (Ω × Weight)) :
    (splitRows p rows).length = 2 * rows.length := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    obtain ⟨w, r⟩ := row
    simp only [splitRows, List.length_cons, ih]
    omega

/-!
## 19. The binomial distribution

[Page 45](books/FiniteProbability.pdf#page=45)

A laboratory counts successes in n trials with the same probability
p of success. Begin with a single row of mass one and count zero.
At each step append a fresh trial as in Lesson 18, then replace the
pair by its updated count. This constructs the binomial law without
assuming a formula for its probabilities.

Scope. Counts start at zero. Repeated counts carry separate weights.
The formulas include empty samples and deterministic trials.
-/

def increment (w : Nat × Bool) : Nat := if w.2 then w.1 + 1 else w.1

def binomial (p : Chance) : Nat → Law Nat
  | 0 => ⟨[(0, ⟨1, by decide +kernel⟩)], by decide +kernel⟩
  | n+1 => ((binomial p n).trial p).distribution increment

def massAt (p : Chance) (n k : Nat) :=
  (binomial p n).prob (fun j => decide (j = k))

/-!
Lemma. The mean of a function f after another trial is one minus p
times its old mean plus p times the old mean of f evaluated one
count higher.

Proof. Transfer f back through the updated count. Apply the split
formula. Failure preserves the count, whereas success increments it.
-/

theorem nextMean (p : Chance) (n : Nat) (f : Nat → Rat) :
    (binomial p (n+1)).mean f =
      (1 - p.val) * (binomial p n).mean f +
      p.val * (binomial p n).mean (fun k => f (k+1)) := by
  rw [binomial]
  unfold Law.mean Law.distribution Law.trial
  rw [transfer, splitTotal]
  rfl

/-!
Theorem. To obtain exactly k plus one successes after n plus one
trials, one can have k plus one and fail, or have k and succeed.
The two old masses receive weights one minus p and p respectively.

Proof. Use the preceding lemma with the indicator of count k plus
one. After success the updated count equals k plus one precisely
when the old count equals k. The failure test is unchanged.
-/

theorem pascalMass (p : Chance) (n k : Nat) :
    massAt p (n+1) (k+1) = (1 - p.val) * massAt p n (k+1) +
      p.val * massAt p n k := by
  unfold massAt Law.prob
  have e : (fun j => indicator (fun i => decide (i = k+1)) (j+1)) =
      indicator (fun i => decide (i = k)) := by
    funext j
    simp [indicator]
  rw [nextMean, e]

/-!
Exercise. Determine the probability of zero successes for every n.

Hint. Which branch could lead to zero?

Solution. The starting probability is one. The success branch has
zero chance of producing zero. At each step the failure branch
therefore multiplies the old probability by one minus p. This is
the survival recursion of Lesson 13.
-/

theorem noSuccess (p : Chance) (n : Nat) :
    massAt p n 0 = survival (1 - p.val) n := by
  induction n with
  | zero =>
    simp [massAt, Law.prob, Law.mean, binomial, total, survival, indicator, Rat.add_zero]
  | succ n ih =>
    unfold massAt Law.prob at *
    rw [nextMean, ih, survival]
    have z : (fun k : Nat => indicator (fun j => decide (j = 0)) (k+1)) =
        fun _ => 0 := by
      funext k
      simp [indicator]
    rw [z, meanConstant, Rat.mul_zero, Rat.add_zero, Rat.mul_comm]

/-!
Lemma. A count above the number of trials has probability zero.

Proof. Initially the only count is zero. At a later time, a count
above the new number of trials must be positive. Both predecessor
counts then exceed the old number of trials. By induction the two
terms of the recurrence vanish.
-/

theorem impossibleCount (p : Chance) (n k : Nat) (h : n < k) :
    massAt p n k = 0 := by
  induction n generalizing k with
  | zero =>
    have hk : 0 ≠ k := Nat.ne_of_lt h
    simp [massAt, Law.prob, Law.mean, binomial, total, indicator, hk, Rat.add_zero]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [pascalMass, ih (k+1) (by omega), ih k (by omega)]
      simp [Rat.add_zero]

/-!
An ordered record containing k successes and r failures can end in
either symbol if both counts are positive. Removing that last symbol
gives the following recursion for the binomial coefficient. With
only one kind of symbol available there is exactly one record.
-/

def records : Nat → Nat → Nat
  | 0, _ => 1
  | _+1, 0 => 1
  | k+1, r+1 => records (k+1) r + records k (r+1)

/-!
Theorem. The probability of exactly k successes in k plus r trials
is the binomial coefficient times p raised to k times one minus p
raised to r. Both powers use the survival recursion.

Proof. When k is zero, use the zero-success formula. When r is zero,
the last trial must succeed because an earlier count above the number
of trials is impossible. Repeat to obtain the power of p. With both
counts positive apply the mass recurrence. In each term the last
branch supplies the missing factor to give the same two powers.
Adding the coefficients gives the recursion for records.
-/

theorem binomialMass (p : Chance) (k r : Nat) :
    massAt p (k+r) k =
      (records k r : Rat) * survival p.val k * survival (1 - p.val) r := by
  induction k generalizing r with
  | zero =>
    rw [Nat.zero_add, noSuccess, records, survival]
    simp
  | succ k ik =>
    induction r with
    | zero =>
      have h := ik 0
      rw [Nat.add_zero] at h
      rw [Nat.add_zero, pascalMass, impossibleCount p k _ (by omega),
        h, records, survival, survival]
      have g : records k 0 = 1 := by cases k <;> rw [records]
      rw [g]
      simp [Rat.zero_add, Rat.mul_comm]
    | succ r ir =>
      rw [Nat.add_succ, pascalMass, ir, Nat.succ_add, ← Nat.add_succ,
        ik (r+1), records, Rat.natCast_add, survival, survival]
      grind

/-!
Example. A fair coin is tossed three times. Compute the probability
of exactly two heads.

Proof. The tail can occur in any of three positions. Each record has
probability one eighth. Their disjoint union has probability three
eighths.
-/

theorem twoOfThree : massAt fair 3 2 = 3/8 := by
  rw [show 3 = 2+1 from rfl, binomialMass]
  simp only [records, survival]
  decide +kernel

/-!
## 20. A quantitative weak law

[Page 49](books/FiniteProbability.pdf#page=49)

An estimator of p is the fraction of trials that succeed. If a
tolerance t is positive, an error of at least t in that fraction is
equivalent to an error of at least n times t in the count. We can
work entirely with counts. Each sample size has its own law, so
the estimates compare arbitrarily large finite experiments.

Scope. The tail test includes equality. The bound controls a single
sample size at a time. It gives no assertion about an entire infinite
path of estimates.
-/

def countValue (k : Nat) : Rat := k

/-!
Lemma. The mean success count in n trials is n times p.

Proof. The count begins at zero. In the success branch the count
increases by one, so its branch mean increases by one. Averaging the
two branches increases the old mean by p. Induction gives the product.
-/

theorem countMean (p : Chance) (n : Nat) :
    (binomial p n).mean countValue = (n : Rat) * p.val := by
  induction n with
  | zero => simp [Law.mean, binomial, total, countValue, Rat.add_zero]
  | succ n ih =>
    have e : (fun k => countValue (k+1)) = (fun k => countValue k + 1) := by
      funext k
      simp [countValue, Rat.natCast_add]
    have s : (binomial p n).mean (fun k => countValue k + 1) =
        (binomial p n).mean countValue + (binomial p n).mean (fun _ => 1) :=
      totalAdd _ _ _
    rw [nextMean, e, s, meanConstant, ih]
    grind

/-!
Lemma. Increasing a count by one adds twice the old mean plus one
to its second moment.

Proof. Expand the new square into the old square, twice the count,
and one. Additivity and the rule for constants give the result.
-/

theorem shiftedSquare (Q : Law Nat) :
    Q.mean (fun k => countValue (k+1) * countValue (k+1)) =
      Q.mean (fun k => countValue k * countValue k) + 2 * Q.mean countValue + 1 := by
  have e : (fun k => countValue (k+1) * countValue (k+1)) =
      (fun k => countValue k * countValue k + 2 * countValue k + 1) := by
    funext k
    unfold countValue
    grind
  unfold Law.mean
  rw [e, totalAdd, totalAdd, totalScale Q.rows 2, Q.unit]

/-!
Theorem. The binomial variance is n times p times one minus p.

Proof. At zero trials both moments vanish. Write m for the current
mean. A success adds twice m plus one to the second moment and a
failure adds nothing, so its expected increase is p times that sum.
The mean changes to m plus p, increasing its square by twice m times
p plus p squared. Subtracting these increases leaves p minus p squared
per trial.
-/

theorem countVariance (p : Chance) (n : Nat) :
    (binomial p n).variance countValue = n * (p.val * (1 - p.val)) := by
  induction n with
  | zero =>
    simp [varianceFormula, Law.mean, binomial, total, countValue, Rat.add_zero]
    decide +kernel
  | succ n ih =>
    rw [varianceFormula, countMean] at ih
    rw [varianceFormula, countMean, nextMean, shiftedSquare, countMean]
    grind

/-!
Theorem. Suppose n and the tolerance t are positive. Choose a risk
budget d satisfying n times t squared times d at least p times one
minus p. Then the probability of a frequency error of at least t
is at most d.

Proof. Apply Chebyshev to the count at threshold n times t. Its
variance is n times p times one minus p. The budget assumption
bounds this variance by the squared threshold times d. Cancel the
strictly positive squared threshold from both sides.
-/

theorem frequencyRisk (p : Chance) (n : Nat) (t d : Rat)
    (hn : 0 < n) (ht : 0 < t)
    (budget : p.val * (1 - p.val) ≤ n * (t * t) * d) :
    (binomial p n).prob (far countValue (n * p.val) (n * t)) ≤ d := by
  have pos := Rat.mul_pos (Rat.natCast_pos.mpr hn) ht
  have h := chebyshev (binomial p n) countValue _ pos
  rw [countMean, countVariance] at h
  apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos pos pos)
  apply Rat.le_trans h
  have b := Rat.mul_le_mul_of_nonneg_left budget (Rat.natCast_nonneg (a := n))
  exact Rat.le_trans b (by grind)

/-!
Example. For one hundred fair trials, bound the chance that the
count differs from fifty by at least ten.

Proof. Set t to one tenth. The variance per trial is one quarter,
and one hundred times the squared tolerance is one. A risk budget
of one quarter suffices.
-/

theorem fairRisk :
    (binomial fair 100).prob (far countValue 50 10) ≤ 1/4 := by
  have h := frequencyRisk fair 100 (1/10) (1/4)
    (by decide) (by decide +kernel) (by decide +kernel)
  rw [show (100 : Nat) * fair.val = (50 : Rat) by decide +kernel,
    show (100 : Nat) * (1/10 : Rat) = (10 : Rat) by decide +kernel] at h
  exact h

/-!
Workshop. Choose a sufficient budget condition that works for every
success probability, even when p is unknown.

Hint. Center p at one half before squaring it.

Solution. The square of p minus one half is nonnegative. Expanding
shows that p times one minus p is at most one quarter. Thus any
sample size making n times t squared times d at least one quarter
works uniformly.
-/

theorem uniformRisk (p : Chance) (n : Nat) (t d : Rat)
    (hn : 0 < n) (ht : 0 < t) (budget : 1/4 ≤ n * (t * t) * d) :
    (binomial p n).prob (far countValue (n * p.val) (n * t)) ≤ d := by
  apply frequencyRisk p n t d hn ht
  apply Rat.le_trans _ budget
  have h := squareNonnegative (2 * p.val - 1)
  have e : (4 : Rat) * (1/4) = 1 := by decide +kernel
  grind

/-!
Lemma. For any positive rational b, all sufficiently large positive
integers n satisfy a at most n times b.

Proof. Take the ceiling of a divided by b. Replace a negative ceiling
by zero and then add one. Every integer at least this threshold is
positive and at least the ratio. Multiplication by b recovers the
desired comparison.
-/

theorem largeEnough (a b : Rat) (hb : 0 < b) :
    ∃ N : Nat, 0 < N ∧ ∀ n : Nat, N ≤ n → a ≤ n * b := by
  let z := (a / b).ceil
  refine ⟨z.toNat + 1, Nat.succ_pos _, ?_⟩
  intro n hn
  have u := Rat.intCast_le_intCast.mpr (Int.self_le_toNat z)
  rw [Rat.intCast_natCast] at u
  have h : a / b ≤ (n : Rat) :=
    Rat.le_trans Rat.le_ceil (Rat.le_trans u (Rat.natCast_le_natCast.mpr (by omega)))
  have g := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hb)
  rwa [Rat.div_mul_cancel (Rat.ne_of_gt hb)] at g

/-!
Theorem. For every positive tolerance and every positive risk budget,
there is a sample size after which the probability of a frequency
error at least that large is below the budget. The same threshold
works simultaneously for all p. This is the weak law for Bernoulli
trials.

Proof. Reserve half the budget. The squared tolerance times this
half is positive. By the lemma, multiplying it by any sufficiently
large sample size gives at least one quarter. The uniform bound
then guarantees risk at most half the budget, strictly below the
full budget.
-/

theorem bernoulliWeakLaw (t d : Rat) (ht : 0 < t) (hd : 0 < d) :
    ∃ N : Nat, 0 < N ∧ ∀ n : Nat, N ≤ n → ∀ p : Chance,
      (binomial p n).prob (far countValue (n * p.val) (n * t)) < d := by
  have half : 0 < d / 2 ∧ d / 2 < d := by
    have e : d / 2 * 2 = d := Rat.div_mul_cancel (by decide +kernel)
    grind
  obtain ⟨N, hN, h⟩ := largeEnough (1/4) _ (Rat.mul_pos (Rat.mul_pos ht ht) half.1)
  refine ⟨N, hN, ?_⟩
  intro n hn p
  have cmp : ∀ a b c : Rat, a ≤ b → b < c → a < c := by
    intro a b c h₁ h₂
    grind
  apply cmp _ _ _ _ half.2
  apply uniformRisk p n t (d/2) (by omega) ht
  rw [Rat.mul_assoc]
  exact h n hn

/-!
## 21. A biased random walk

[Page 53](books/FiniteProbability.pdf#page=53)

Start at zero. Each success moves one step to the right, and each
failure moves one step to the left. If k of the first n trials
succeed, then n minus k fail. The final position is therefore twice
k minus n. A formula of the form a times X plus b is called an
affine transformation.

Scope. We study position at a fixed time in a walk with independent,
identically distributed steps. Returning at that time permits earlier
visits to zero.
-/

/-!
Lemma. The mean of an affine transformation is the same transformation
of the mean.

Proof. Split the expectation of the sum. Pull the multiplier out of
the first term and replace the mean of the constant by that constant.
-/

theorem affineMean (X : Ω → Rat) (a b : Rat) :
    P.mean (fun w => a * X w + b) = a * P.mean X + b := by
  have h := meanConstant P b
  unfold Law.mean at *
  rw [totalAdd, totalScale, h]

/-!
Theorem. An affine transformation multiplies the variance by the
square of its multiplier.

Proof. Subtract the transformed mean from each transformed observation.
The shift b cancels. Every deviation is multiplied by a, hence every
squared deviation is multiplied by the square of a. Pull this common
factor out of the expectation.
-/

theorem affineVariance (X : Ω → Rat) (a b : Rat) :
    P.variance (fun w => a * X w + b) = (a * a) * P.variance X := by
  unfold Law.variance Law.cost
  rw [affineMean]
  have e : (fun w => (a * X w + b - (a * P.mean X + b)) *
      (a * X w + b - (a * P.mean X + b))) =
      (fun w => (a * a) * ((X w - P.mean X) * (X w - P.mean X))) := by
    funext w
    grind
  rw [e]
  exact totalScale _ _ _

def position (n k : Nat) : Rat := 2 * countValue k + -(n : Rat)

/-!
Theorem. The mean position after n steps is n times twice p minus
n. The variance is four times n times p times one minus p.

Proof. Position is an affine transformation of the binomial count
with multiplier two and shift negative n. Substitute the moments
from Lesson 20 into the two transformation rules.
-/

theorem walkMoments (p : Chance) (n : Nat) :
    (binomial p n).mean (position n) = n * (2 * p.val - 1) ∧
    (binomial p n).variance (position n) = 4 * n * (p.val * (1 - p.val)) := by
  unfold position
  rw [affineMean, countMean, affineVariance, countVariance]
  constructor <;> grind

/-!
Example. Each step is to the right with probability three quarters.
Find the mean and variance of the position after eight steps.

Proof. The mean step is one half, so the mean position is four.
The variance per step is four times three quarters times one
quarter, or three quarters. Eight steps give variance six.
-/

theorem eightSteps :
    let p : Chance := ⟨3/4, by unfold unitInterval; decide +kernel⟩
    (binomial p 8).mean (position 8) = 4 ∧
    (binomial p 8).variance (position 8) = 6 := by
  dsimp only
  rw [(walkMoments _ _).1, (walkMoments _ _).2]
  decide +kernel

/-!
Workshop. Find the probability of a return at time twice m.

Hint. Write both the time and the success count as rational numbers
before simplifying the equation for position zero.

Solution. Twice the count must equal twice m. Cancellation gives
exactly m successes, leaving m failures. Injectivity of the natural
number embedding recovers the count as a natural number. Use the
binomial mass formula with these two equal counts.
-/

theorem returnMass (p : Chance) (m : Nat) :
    (binomial p (m+m)).prob (fun k => decide (position (m+m) k = 0)) =
      (records m m : Rat) * survival p.val m * survival (1 - p.val) m := by
  have e : (fun k => decide (position (m+m) k = 0)) =
      (fun k => decide (k = m)) := by
    funext k
    have h : position (m+m) k = 0 ↔ k = m := by
      unfold position countValue
      rw [Rat.natCast_add, ← Rat.natCast_inj]
      constructor <;> intro t <;> grind
    simp [h]
  rw [e]
  exact binomialMass p m m

/-!
## 22. Mixing in two states

[Page 55](books/FiniteProbability.pdf#page=55)

Lesson 15 ended with a chain that flips forever. We can now locate
precisely the obstruction to mixing, meaning that the mass of state
one approaches the same stationary value from every initial law.
Let a be the probability of entering state one from zero, and b
the probability of leaving state one. At each step the signed error
is multiplied by one minus a minus b.

Scope. We require rates between zero and one with their sum strictly
between zero and two. The conclusion uses every positive rational
tolerance and includes chains that approach equilibrium by alternating
around it.
-/

def evolve (a b y : Rat) : Nat → Rat
  | 0 => y
  | n+1 => step a b (evolve a b y n)

/-!
Lemma. Every iterate starting from a valid mass is a valid mass.

Proof. The assertion holds initially by hypothesis. Apply the one-step
interval result at the current mass to obtain it at the next time.
-/

theorem validTrajectory {a b y : Rat} (ha : unitInterval a) (hb : unitInterval b)
    (hy : unitInterval y) (n : Nat) : unitInterval (evolve a b y n) := by
  induction n with
  | zero => exact hy
  | succ n ih => exact validStep ha hb ih

/-!
Theorem. When the sum of rates is positive, dividing a by that sum
gives a valid stationary mass.

Proof. The numerator lies between zero and the positive denominator.
Multiply the ratio by the denominator to recover a. A negative ratio
or a ratio above one would contradict one of the two bounds.
Rearrange the same product identity to obtain equality of the two
directed flows, and apply the stationarity criterion.
-/

theorem equilibrium {a b : Rat} (ha : unitInterval a) (hb : unitInterval b)
    (hs : 0 < a+b) :
    unitInterval (a / (a+b)) ∧ step a b (a / (a+b)) = a / (a+b) := by
  have e : a / (a+b) * (a+b) = a := Rat.div_mul_cancel (Rat.ne_of_gt hs)
  constructor
  · constructor
    · apply Rat.le_of_mul_le_mul_right _ hs
      rw [Rat.zero_mul, e]
      exact ha.1
    · apply Rat.le_of_mul_le_mul_right _ hs
      rw [Rat.one_mul, e]
      have h := hb.1
      grind
  · apply (balance _ _ _).mpr
    grind

/-!
Lemma. Suppose a nonnegative sequence u loses a positive fraction
d of its current value at each step. Then n times d times the
value at time n is at most the initial value.

Proof. At time zero the left side vanishes. Each loss is nonnegative,
so the next value cannot exceed the current one. Replace the next
value by the current one in n copies of the product with d.
Their sum is bounded by the initial value minus the current value
if we keep that extra term in the induction. The last loss plus
the next value exactly recovers the current value. This proves
the stronger inequality, from which we can drop the extra term.
-/

theorem decayEstimate (u : Nat → Rat) (d : Rat) (hd : 0 < d)
    (hu : ∀ i, 0 ≤ u i) (loss : ∀ i, u (i+1) = u i - d * u i) (n : Nat) :
    n * d * u n ≤ u 0 := by
  have stronger : n * d * u n + u n ≤ u 0 := by
    induction n with
    | zero => simp [Rat.zero_add]
    | succ n ih =>
      have h := loss n
      have nn := Rat.mul_nonneg (Rat.le_of_lt hd) (hu n)
      have mono : u (n+1) ≤ u n := by grind
      have v := Rat.mul_le_mul_of_nonneg_left mono
        (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt hd))
      have w := Rat.mul_le_mul_of_nonneg_left mono (Rat.le_of_lt hd)
      grind
  have nn := hu n
  grind

/-!
Theorem. If the sum of valid rates lies strictly between zero and
two, then from every initial mass in the unit interval the squared
error eventually stays below the square of any positive tolerance.

Proof. The difference identity of Lesson 14 compares one update with
the stationary mass. Squaring it shows that the fraction lost from
the squared error is the sum of rates times two minus that sum.
Both factors are positive. Apply the decay estimate. For all sufficiently
large n, the product of n, this fraction and half the squared tolerance
exceeds or equals the initial squared error. Cancel the positive
common factor to bound the new squared error by half the requested
square. This gives the strict inequality.
-/

theorem twoStateMixing {a b y : Rat} (ha : unitInterval a) (hb : unitInterval b)
    (_hy : unitInterval y) (hs : 0 < a+b) (hu : a+b < 2)
    (t : Rat) (ht : 0 < t) :
    let x := a / (a+b)
    ∃ N : Nat, ∀ n : Nat, N ≤ n →
      (evolve a b y n - x) * (evolve a b y n - x) < t * t := by
  let x := a / (a+b)
  let d := (a+b) * (2 - (a+b))
  let u := fun n => (evolve a b y n - x) * (evolve a b y n - x)
  have hd : 0 < d := Rat.mul_pos hs (by grind)
  have loss : ∀ i, u (i+1) = u i - d * u i := by
    intro i
    have e := stepDifference a b (evolve a b y i) x
    rw [show step a b x = x from (equilibrium ha hb hs).2] at e
    unfold u d
    rw [evolve, e]
    grind
  have half : 0 < t*t/2 ∧ t*t/2 < t*t := by
    have e : t*t/2 * 2 = t*t := Rat.div_mul_cancel (by decide +kernel)
    have pos := Rat.mul_pos ht ht
    grind
  obtain ⟨N, hN, h⟩ := largeEnough (u 0) _ (Rat.mul_pos hd half.1)
  refine ⟨N, ?_⟩
  intro n hn
  have m := decayEstimate u d hd (fun _ => squareNonnegative _) loss n
  have cmp : ∀ a b c : Rat, a ≤ b → b < c → a < c := by
    intro a b c h₁ h₂
    grind
  apply cmp _ _ _ _ half.2
  apply Rat.le_of_mul_le_mul_left _
    (Rat.mul_pos (Rat.natCast_pos.mpr (Nat.lt_of_lt_of_le hN hn)) hd)
  rw [Rat.mul_assoc (n : Rat) d (t*t/2)]
  exact Rat.le_trans m (h n hn)

/-!
Example. Take both transition rates equal to three quarters.
Start at zero. Calculate the first two masses and the equilibrium.

Proof. The initial jump gives three quarters. At the second update
a quarter of the mass enters with probability three quarters and
three quarters stays with probability one quarter. These two equal
contributions sum to three eighths. The ratio of three quarters to
three halves is one half. The two errors have opposite signs.
-/

theorem oscillatingApproach :
    evolve (3/4) (3/4) 0 1 = 3/4 ∧ evolve (3/4) (3/4) 0 2 = 3/8 ∧
    (3/4 : Rat) / (3/4 + 3/4) = 1/2 := by
  decide +kernel

/-!
Exercise. What happens at the other excluded endpoint, where both
transition rates vanish?

Hint. Simplify a single update for an arbitrary starting mass.

Solution. There is no inflow and no outflow. Every mass is unchanged
by one step. Induction shows that the chain retains its starting
mass at every time, so one common limiting mass cannot work for
two different starts.
-/

theorem frozenChain (y : Rat) (n : Nat) : evolve 0 0 y n = y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [evolve, ih, step]
    grind

/-!
[Verification and proof index](books/FiniteProbability.pdf#page=62)
-/

end MathBooks.FiniteProbability
