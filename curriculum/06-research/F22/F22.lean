import Std

set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true

/-!
# Proof Mining

Imagine receiving a stream of natural numbers from a laboratory. The readings never rise. The engineer wants to switch off the recorder as soon as the last change has occurred. What information would justify pressing the button?

Let the first reading be one. A month of ones supplies compelling evidence of stability in many laboratories. In this problem the only law is that the reading never rises. The instrument may still change on the morning after the engineer leaves. An existence proof of a last change can be perfectly correct while conveying almost nothing about its date.

Now let the engineer name a length of time for a calibration experiment. She may even say that an experiment begun late must last much longer. We will exhibit a protocol that always finds a satisfactory interval. Its analysis will show which features of her request affect the answer, how often we must look at the instrument, and how far into the future an observation may have to reach.

## From a proof to a question about data

Proof mining studies how to recover quantitative information from mathematical arguments. Begin with a proof you trust. Beside every choice in that proof write down the information already available. Circle any later object which seems to influence that choice. The circles locate a problem of dependence. Sometimes a different order of play makes the unwanted dependence disappear. Sometimes a useful parameter has to be added. Occasionally one can replace the requested witness by a uniform bound on the search for it.

In the recorder example, a bound on the number of possible drops is readily available. A date for the last drop is a different kind of information. The book follows the conversion of the former into precise answers to finite questions. Later the number of drops will be replaced by a bound on a sum, a finite covering number or an estimate measuring improvement. The logic of the conversion will remain visible.

## How to use this volume

This is F22 in the AItoBit research curriculum. The designated preparation is F13, Proof Theory, and N7, Functional Analysis. For the opening experiments you need only induction, elementary arithmetic and the ability to read nested quantifiers. The later arguments use maps of higher type, distance estimates, convergence and compactness. In each case we specify the actual estimates consumed by the proof. Readers interested in the logical background should keep the examples in view when first encountering the maps on challenges.

Follow an argument once with the code covered. For each theorem write a line giving the inputs, another describing the output and a third recording the operation that connects them. Try to violate the conclusion by changing one input. Then read the formal statement, paying particular attention to the order of its variables. A numerical inequality and the existence of an algorithm producing the smaller number can lead to different statements in Lean.

The exercises give a hint before the worked argument. On a first attempt stop before the hint. A useful way to study a counterexample is to substitute one small number, draw the rejected interval, and then identify precisely which choice must be made last. The formal solutions use the same definitions as the main text.

## Conventions

The natural numbers include zero. A sequence is a function on those numbers. A closed window from n to m includes both endpoints. Thus a duration of zero requests one observation. The expression f n in Lean denotes evaluation at n. A letter such as g may itself denote a function that chooses a duration after being given a proposed start.

We write ∀ for every, ∃ for there exists, ∧ for conjunction, ∨ for disjunction, ¬ for negation and ↔ for equivalence. The arrow → denotes either a function type or, between propositions, implication. Absolute values in analytic explanations measure ordinary distance. In the discrete proofs the subtraction of natural numbers stops at zero. Rewriting a strict tolerance as an inequality with addition often prevents a mistake involving this convention.

A modulus is numerical information with a stated guarantee. We will distinguish a modulus that works for a whole tail from a bound that answers one finite challenge. A rate is useful only with its direction of approximation specified. For example a large precision index will usually mean a smaller allowed error.

## What the formal text checks

The single Lean 4 module uses the standard library and Verso documentation. Named theorems have complete proof bodies in the reading editions. A definition supplies an object. An existential proof in the logical sort Prop need not supply a runnable procedure. A definition marked noncomputable may depend on a choice whose existence is proved without an algorithm. We identify the search procedures intended to run separately from statements of existence.

The main mathematical objects later include abstract precision relations and explicit finite moduli. A theorem proved for those data becomes applicable to a particular analytic space only after its conditions have been verified. General metatheorems about entire formal systems and examples cited from the literature are background. We do not claim to have verified those external results in this module.
-/

namespace F22

/-!
## 1. The last change

### A drop whose date is free

Call a sequence falling when any later value is at most any earlier value. A permanent certificate at time n says that all readings from n onward equal the reading at n. Our first family of experiments has a single control parameter b. The instrument shows one through time b and zero thereafter.
-/

def Falling (f : Nat → Nat) : Prop :=
  ∀ i j, i ≤ j → f j ≤ f i

def Permanent (f : Nat → Nat) (n : Nat) : Prop :=
  ∀ j, n ≤ j → f j = f n

def delay (b i : Nat) : Nat := if i ≤ b then 1 else 0

/-!
Example 1.1. A movable drop. For every b the delayed sequence falls, starts at one and has a permanent certificate at b plus one.

Proof. When the later index is at most b, both indices display one. Otherwise the later value is zero and cannot exceed the earlier reading. Zero as an index is always on the first side. Every index from b plus one onward is on the second side.
-/

theorem movable (b : Nat) :
    Falling (delay b) ∧ delay b 0 = 1 ∧ Permanent (delay b) (b+1) := by
  refine ⟨?_, by simp [delay], ?_⟩
  · intro i j h
    unfold delay
    split <;> split <;> omega
  · intro j h
    simp [delay, show ¬ j ≤ b by omega]

/-!
Exercise 1.2. The quantifier trap. Given any proposed bound b, produce a falling sequence starting at one for which no time at most b carries a permanent certificate. Allow the observer to inspect the entire sequence before selecting that time.

Hint. Put the only drop just outside the observer’s entire budget. Use one challenge for all proposed certificates.

Solution. Choose the delay equal to the proposed bound. Every permitted choice n still displays one. Challenge its certificate with the same later index b plus one, regardless of n. The certificate equates zero with one. The failure therefore persists even with perfect hindsight.
-/

theorem defeat (b : Nat) :
    ∃ f, Falling f ∧ f 0 = 1 ∧ ∀ n, n ≤ b → ¬ Permanent f n := by
  obtain ⟨hf, h0, _⟩ := movable b
  refine ⟨delay b, hf, h0, ?_⟩
  intro n hn cert
  have h := cert (b+1) (by omega)
  simp [delay, hn] at h

/-!
### What an existence proof actually chooses

The counterexample has a last change. Could a more complicated falling sequence evade stabilization altogether? Imagine listing the readings that occur, with repetitions discarded. Even if we cannot tell when this list is complete, its least entry has a special property. At any occurrence of that entry there can be no further change. This is a useful first proof to mine because the passage from a nonempty set of values to its least element seems so innocent.

The actual choice concealed in the argument is whether a smaller value occurs at any time. To expose it we can avoid sets and induct directly on a bound for the current reading. This gives a proof in which the test that is hard to perform occupies a single line.

Theorem 1.3. Every falling sequence has a permanent certificate at or after any specified initial date.

Proof. Let b bound the current reading at date a. If b is zero, every later reading is squeezed between zero and zero. Otherwise consider whether some later reading is strictly smaller. If it is, move to a date witnessing the decrease. Its reading is at most b minus one, so induction at that new date supplies the required certificate. If there is no such date, each later reading is at least the current one. Fallingness gives equality. The initial bound can be the actual reading at a.

The induction counts how often we can take the first branch. The proof decides a statement about infinitely many possible dates when it chooses a branch. That decision has no deadline in the hypotheses. In the code, the words by cases introduce the distinction, and the witness in the positive branch names the new starting date. The original date must remain free during induction.
-/

theorem eventual_aux (f : Nat → Nat) (fall : Falling f)
    (b a : Nat) (h : f a ≤ b) :
    ∃ n, a ≤ n ∧ Permanent f n := by
  induction b generalizing a with
  | zero =>
    refine ⟨a, Nat.le_refl _, ?_⟩
    intro j hj
    have u := fall a j hj
    omega
  | succ b ih =>
    by_cases drop : ∃ j, a ≤ j ∧ f j < f a
    · obtain ⟨j, hj, lt⟩ := drop
      obtain ⟨n, hn, p⟩ := ih j (by omega)
      exact ⟨n, Nat.le_trans hj hn, p⟩
    · refine ⟨a, Nat.le_refl _, ?_⟩
      intro j hj
      have u := fall a j hj
      have v : ¬ f j < f a := fun lt => drop ⟨j, hj, lt⟩
      omega

theorem eventual (f : Nat → Nat) (fall : Falling f) (a : Nat) :
    ∃ n, a ≤ n ∧ Permanent f n :=
  eventual_aux f fall (f a) a (Nat.le_refl _)

/-!
### A pair of indistinguishable records

Figure 1. The records agree through day six. Both are falling, and only the upper record is already constant on its entire tail. The solid points are the information available at the decision date.

An assistant might propose an instrument-specific procedure that inspects many samples before placing a bet on a date. Theorem 1.3 makes the bet tempting. To evaluate it we must say what a finite observation is. A log up to a horizon h records all answers at indices at most h. This covers a procedure that queried only some of those indices, provided every query occurred within that horizon.

Exercise 1.4. For every horizon h construct two falling records with the same log through h. Require that every date in the log be a permanent certificate for one record and none be a certificate for the other.

Hint. Continue the last observed value forever in one record. In the other use the smallest possible change on the first unobserved day.

Solution. Take the constant one record and the delayed drop at h. Both display one up to and including h. Constancy proves permanence from every date in the first log. For any candidate date in the other log, the reading at h plus one contradicts its certificate. The same pair works for all the candidates within the log.

The conclusion concerns a particular form of evidence. If the engineer is handed a signed specification promising there are no changes after h, the log is no longer all her information. A later chapter will allow her to choose query indices adaptively.
-/

theorem same_log (h : Nat) :
    ∃ f u, Falling f ∧ Falling u ∧
      ∀ i, i ≤ h → f i = u i ∧ Permanent f i ∧ ¬ Permanent u i := by
  refine ⟨fun _ => 1, delay h, fun _ _ _ => Nat.le_refl _,
    (movable h).1, ?_⟩
  intro i hi
  refine ⟨by simp [delay, hi], fun _ _ => rfl, ?_⟩
  intro cert
  have e := cert (h+1) (by omega)
  simp [delay, hi] at e

/-!
### Moving the quantifiers

For each record there exists a date. For each proposed uniform date bound there exists a record defeating it. Hold the first sentence in one hand and the second in the other. Neither sentence is the negation of the other. To negate the first we would need a single falling record that defeats every date simultaneously.

A proof miner can now ask for a useful intermediate sentence. Keep the family of inputs exactly as it is. Keep the demand for a bound uniform in the record. Change the evidence required at the selected date. We are going to let a challenger specify how to test a candidate before the candidate has been selected.
-/

/-!
## 2. Trading a tail for a window

### Choosing the order of play

Instead of asking when the recording can stop forever, let the engineer specify a test. For any starting time n the engineer chooses a duration g n. We must find a time n for which every reading from n through n plus g n agrees with the first. The function g is given before we nominate n. It need not be increasing or bounded. This finite challenge is called metastability here.

Picture two hands moving along the recording. The left hand holds a candidate start. The right hand reaches out by the requested duration. If the window fails, slide the left hand to the old position of the right hand and try again. Define the walk from a by recording successive positions of the left hand. The walk is indexed by test number, starting at zero.
-/

def Quiet (f g : Nat → Nat) (n : Nat) : Prop :=
  ∀ i, n ≤ i → i ≤ n + g n → f i = f n

def walk (g : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => a
  | k+1 => walk g a k + g (walk g a k)

/-!
Lemma 2.1. Two observations. For a falling sequence f, the window at n is quiet exactly when its endpoints have equal readings.

Proof. If it is quiet, apply the definition at the right endpoint. Conversely take an index in the interval. Its reading lies below or at the first reading and above or at the last one. When the bounds coincide there is only one possible value. This is the step that permits a cheap test even for a very long window.
-/

theorem endpoints {f : Nat → Nat} (h : Falling f) (g : Nat → Nat)
    (n : Nat) : Quiet f g n ↔ f (n + g n) = f n := by
  constructor
  · intro q
    exact q _ (by omega) (by omega)
  · intro eq i lo hi
    have := h n i lo
    have := h i _ hi
    omega

/-!
Theorem 2.2. A budget for failed tests. Suppose f falls and its reading at a is at most b. For every duration rule g, some test with index at most b on the walk from a is quiet.

Proof. Induct on the budget with the start still free. At budget zero the first reading is zero. The right endpoint cannot be lower, so the first test succeeds. At budget b plus one compare the endpoints. Equality finishes at test zero. Otherwise the right reading is strictly lower, hence at most b. Start the induction there. To avoid any implicit change of indexing, we prove within this step that the restarted walk at index k is the original walk at index k plus one. At zero both positions are the first right endpoint. Advancing equal positions by the same duration preserves equality. Thus the successful test supplied by induction costs just one more test in the original numbering.
-/

theorem budget {f : Nat → Nat} (h : Falling f) (g : Nat → Nat)
    (b a : Nat) (bound : f a ≤ b) :
    ∃ k, k ≤ b ∧ Quiet f g (walk g a k) := by
  induction b generalizing a with
  | zero =>
    refine ⟨0, Nat.le_refl _, (endpoints h g a).mpr ?_⟩
    have := h a (a + g a) (by omega)
    omega
  | succ b ih =>
    by_cases e : f (a + g a) = f a
    · exact ⟨0, Nat.zero_le _, (endpoints h g a).mpr e⟩
    have := h a (a + g a) (by omega)
    obtain ⟨k, hk, q⟩ := ih (a + g a) (by omega)
    have shift (j : Nat) : walk g (a + g a) j = walk g a (j+1) := by
      induction j with
      | zero => rfl
      | succ j hj =>
        change walk g (a + g a) j + g (walk g (a + g a) j) =
          walk g a (j+1) + g (walk g a (j+1))
        rw [hj]
    exact ⟨k+1, by omega, shift k ▸ q⟩

/-!
Exercise 2.3. The price of a long test. Suppose every duration is at most L. Under the hypotheses of Theorem 2.2 give a quiet start between a and a plus b times L, including both ends.

Hint. Track position and test number separately. A failed comparison can move the clock by much more than one.

Solution. The walk begins at a. At each step its position increases by a nonnegative amount at most L. Induction therefore places the kth position between a and a plus k times L. Choose the successful index from the theorem and enlarge its upper bound using the nonnegativity of L. The estimate concerns clock time, whereas the theorem counted failures.
-/

theorem elapsed {f g : Nat → Nat} (h : Falling f) (L b a : Nat)
    (duration : ∀ n, g n ≤ L) (bound : f a ≤ b) :
    ∃ n, a ≤ n ∧ n ≤ a + b * L ∧ Quiet f g n := by
  have pos (k : Nat) : a ≤ walk g a k ∧ walk g a k ≤ a + k * L := by
    induction k with
    | zero => simp [walk]
    | succ k ih =>
      have := duration (walk g a k)
      rw [walk, Nat.succ_mul]
      omega
  obtain ⟨k, hk, q⟩ := budget h g b a bound
  exact ⟨_, (pos k).1, Nat.le_trans (pos k).2
    (Nat.add_le_add_left (Nat.mul_le_mul_right L hk) a), q⟩

/-!
### A worked walk with accelerating durations

Example 2.4. Begin at zero. Let the requested duration be the starting time plus one. Read the number of units still missing from five, with negative differences replaced by zero. Test the assertion that the first quiet walk position is also the first quiet date among all dates.

The successive positions are zero, one, three, seven and fifteen. The readings there are five, four, two, zero and zero. Exactly three of the first four comparisons fail. The walk returns seven, whereas the window starting at five was already quiet. Any start strictly below five has a smaller reading one step later, and that step lies in the window. The test budget of five gives an upper bound on the index of a success. It does not force the search to find the earliest success on the clock.

Figure 2. Starting at zero, the durations one, two, four and eight produce four adjoining windows. The first three comparisons spend respectively one, two and two units of height.

The numerical run can be checked by reducing the defining equations. Proving minimality among all dates uses an arbitrary n. Reduction alone will not establish that universal assertion.
-/

def remaining (b : Nat) : Nat → Nat := fun i => b-i

def growing (n : Nat) : Nat := n+1

theorem accelerated_trace :
    walk growing 0 0 = 0 ∧ walk growing 0 1 = 1 ∧
    walk growing 0 2 = 3 ∧ walk growing 0 3 = 7 ∧
    walk growing 0 4 = 15 ∧
    remaining 5 0 = 5 ∧ remaining 5 1 = 4 ∧
    remaining 5 3 = 2 ∧ remaining 5 7 = 0 ∧
    remaining 5 15 = 0 := by decide

theorem earliest_remaining (b n : Nat) :
    Quiet (remaining b) growing n ↔ b ≤ n := by
  constructor
  · intro q
    have e := q (n+1) (by omega) (by unfold growing; omega)
    unfold remaining at e
    omega
  · intro h i lo _
    unfold remaining
    omega

theorem first_walk_success :
    Quiet (remaining 5) growing (walk growing 0 3) ∧
    ∀ k, k < 3 → ¬ Quiet (remaining 5) growing (walk growing 0 k) := by
  constructor
  · exact (earliest_remaining _ _).mpr (by decide)
  · intro k hk
    rw [earliest_remaining]
    have e : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases e with rfl | rfl | rfl <;> decide

/-!
### The entire walk as a bound

A large duration can jump over the date at which a quiet interval first becomes available. This makes the position of a late test a natural upper bound for all earlier positions, even when very little is known about the duration rule. It is important here to compare positions taken from the same walk. Changing the rule in the middle is a different question.

Lemma 2.5. The walk never moves to an earlier position. If some test with index at most b is quiet, its start lies between the initial date and the position at test b. Its end lies no later than the position at test b plus one, where the addition is to the test index.

Proof. Each next position is the preceding position plus a natural number. Induction on the upper index extends this comparison to any earlier index. Test zero begins at the initial date. The end of test k is the start of test k plus one. Apply the comparison to k and b and again to their successors.

The distinction between the two upper bounds matters in a simulation. A data file ending at the last permitted start can be too short to verify the returned window by inspecting it. A proof of success might need considerably less data than such a verification.
-/

theorem walk_mono (g : Nat → Nat) (a i j : Nat) (h : i ≤ j) :
    walk g a i ≤ walk g a j := by
  induction j with
  | zero =>
    have e : i = 0 := by omega
    subst i
    exact Nat.le_refl _
  | succ j ih =>
    by_cases e : i = j+1
    · subst i
      exact Nat.le_refl _
    · have prev := ih (by omega)
      rw [walk]
      omega

theorem walk_bounds (g : Nat → Nat) (a i j : Nat) (h : i ≤ j) :
    a ≤ walk g a i ∧ walk g a i ≤ walk g a j ∧
    walk g a i + g (walk g a i) ≤ walk g a (j+1) :=
  ⟨walk_mono g a 0 i (Nat.zero_le _), walk_mono g a i j h,
    walk_mono g a (i+1) (j+1) (Nat.succ_le_succ h)⟩

theorem window_bound {f : Nat → Nat} (fall : Falling f)
    (g : Nat → Nat) (a b : Nat) (cap : f a ≤ b) :
    ∃ n, a ≤ n ∧ n ≤ walk g a b ∧
      n + g n ≤ walk g a (b+1) ∧ Quiet f g n := by
  obtain ⟨k, hk, good⟩ := budget fall g b a cap
  obtain ⟨lo, hi, last⟩ := walk_bounds g a k b hk
  exact ⟨_, lo, hi, last, good⟩

/-!
Exercise 2.6. A proposed repair to Theorem 2.2 assumes that every duration is positive so that successive starts are distinct. Show that a zero duration at the initial point makes the conclusion easier, even for a sequence that can increase.

Hint. Determine the interval before using any information about the sequence.

Solution. The two inequalities defining membership force the queried index to be the initial point. Equality of readings follows by substitution. In fact the walk remains there at every later test, since each subsequent duration is evaluated at exactly the same point.
-/

theorem zero_duration (f g : Nat → Nat) (a : Nat) (h : g a = 0) :
    Quiet f g a ∧ ∀ k, walk g a k = a := by
  constructor
  · intro i lo hi
    have e : i = a := by omega
    rw [e]
  · intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [walk, ih, h, Nat.add_zero]

/-!
## 3. Extracting a program

### A branch that reads nothing

The existence statement lives in the logical part of Lean. To run a search we specify a function returning data, then prove a contract for it. Give it fuel for b failed tests. When fuel reaches zero the program returns the current start without consulting the instrument. That line deserves scrutiny. It is the only branch that can return a position without evidence from two measurements.
-/

def locate (f g : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => a
  | b+1 => if f (a + g a) = f a then a else locate f g (a + g a) b

/-!
Theorem 3.1. Safety of the unchecked return. For falling f, any rule g and any initial reading at most the fuel, the position returned by locate is quiet.

Proof. Keep the inequality between the reading and the fuel as the induction invariant. At zero fuel the reading must vanish. Fallingness forces the value at the far endpoint to vanish too. With positive fuel a successful comparison justifies the return by Lemma 2.1. A failed comparison consumes one unit of fuel and reduces the reading by at least one, so the recursive call satisfies the same invariant. Its return is safe by induction.
-/

theorem safe {f : Nat → Nat} (h : Falling f) (g : Nat → Nat)
    (a b : Nat) (bound : f a ≤ b) : Quiet f g (locate f g a b) := by
  induction b generalizing a with
  | zero =>
    have := h a (a + g a) (by omega)
    exact (endpoints h g a).mpr (by omega)
  | succ b ih =>
    rw [locate]
    split
    · exact (endpoints h g a).mpr (by assumption)
    · have := h a (a + g a) (by omega)
      exact ih _ (by omega)

/-!
Exercise 3.2. A sharp failure. For each b, find a falling input starting at b plus one on which fuel b fails with unit durations. Show that the very next unit window succeeds.

Hint. Use a staircase with one more step than the allotted fuel. Record the sum of the current position and the unused fuel.

Solution. Use a staircase, subtracting the time from b plus one with subtraction truncated at zero. At every start up to b the next reading is one smaller. More precisely, with r units left at position n and n plus r equal to b, the program returns b. For r zero this follows from the invariant. Otherwise the failed comparison advances n and decreases r, preserving the sum. At b the readings are one and zero. At b plus one and thereafter they are zero.
-/

theorem tight (b : Nat) :
    ∃ f, Falling f ∧ f 0 = b+1 ∧ locate f (fun _ => 1) 0 b = b ∧
      ¬ Quiet f (fun _ => 1) (locate f (fun _ => 1) 0 b) ∧
      Quiet f (fun _ => 1) (b+1) := by
  let f := fun n : Nat => b+1-n
  have h : Falling f := by intro i j hij; unfold f; omega
  have run (r n : Nat) (e : n+r = b) :
      locate f (fun _ => 1) n r = b := by
    induction r generalizing n with
    | zero => exact e
    | succ r ih =>
      rw [locate, ite_eq_right (show f (n+1) ≠ f n by unfold f; omega)]
      exact ih _ (by omega)
  refine ⟨f,h,rfl,run b 0 (by omega),?_,?_⟩
  · rw [run b 0 (by omega), endpoints h]
    unfold f
    omega
  · rw [endpoints h]
    unfold f
    omega

/-!
## 4. A coarser instrument

### When a measurement has finite resolution

The budget in Chapter 2 pays for every single decrease. Suppose now that the instrument reports millimeters and our tolerance is ten millimeters. A sequence may spend many tests dropping just one millimeter at a time. Can we pay in units of tolerance without making any assumption about when those drops occur?

Choose a positive integer d. Divide readings into bins by taking the quotient on division by d. The desired conclusion for a window is that the first reading exceeds each later reading by strictly less than d. We will avoid truncated subtraction by adding d to the later reading.

Lemma 4.1. Recovering resolution. If natural numbers x and y have the same quotient on division by positive d, then x is strictly less than y plus d.

Proof. Write x as d times its quotient plus its remainder, and do the same for y. Replace the quotient for x by the one for y. The remainder of x is strictly below d, and the remainder of y is nonnegative. Adding the common multiple gives the required strict inequality.
-/

theorem resolution (x y d : Nat) (hd : 0 < d) (same : x/d = y/d) :
    x < y + d := by
  have dx := Nat.mod_add_div x d
  have dy := Nat.mod_add_div y d
  have small := Nat.mod_lt x hd
  rw [same] at dx
  omega

/-!
Theorem 4.2. Tolerance budget. Let f fall, let d be positive and begin the walk at a with any duration rule g. There is a test of index at most the quotient of f at a by d such that, for every point i of its window starting at n, the reading at n is strictly below the reading at i plus d.

Proof. Replace f by its sequence of quotients. Division by a fixed positive number preserves weak order, so the quotient sequence falls. Apply the budget theorem to that sequence with its actual initial value. The walk itself uses only a and g, so no conversion of indices is needed. In the successful window each quotient equals the initial quotient of that window. Apply the resolution lemma, placing the first reading on its left.
-/

theorem tolerance {f : Nat → Nat} (h : Falling f) (g : Nat → Nat)
    (a d : Nat) (hd : 0 < d) :
    ∃ k, k ≤ f a / d ∧
      ∀ i, walk g a k ≤ i → i ≤ walk g a k + g (walk g a k) →
        f (walk g a k) < f i + d := by
  have bins : Falling (fun i => f i / d) := by
    intro i j hij
    exact Nat.div_le_div_right (h i j hij)
  obtain ⟨k, hk, q⟩ := budget bins g (f a / d) a (Nat.le_refl _)
  refine ⟨k, hk, ?_⟩
  intro i lo hi
  exact resolution _ _ _ hd (q i lo hi).symm

/-!
Exercise 4.3. A false alarm. For every d greater than one, find two readings with a drop smaller than d that nevertheless cross a bin boundary. Explain why the search can therefore reject an acceptable pair of endpoints.

Hint. Choose neighboring readings on opposite sides of a multiple of the bin width.

Solution. Choose d followed by d minus one. The drop is exactly one. The first quotient is one and the second is zero. A comparison of bins rejects the pair even though it meets the tolerance. Thus the proof extracted a sufficient test for acceptance, and optimizing the first acceptable time would be a different problem.
-/

theorem alarm (d : Nat) (hd : 1 < d) :
    ∃ x y : Nat, y < x ∧ x < y + d ∧ x/d ≠ y/d := by
  refine ⟨d, d-1, by omega, by omega, ?_⟩
  rw [Nat.div_self (by omega), Nat.div_eq_of_lt (by omega)]
  decide

/-!
## 5. Making two clocks agree

### Two certificates for different dates

A laboratory with two instruments needs both readings to be quiet on the very same interval. Running the search separately returns two candidate windows. If the windows are disjoint, a quiet reading on one says little about the other. Even the tempting rule of taking the later start needs justification.

Counterexample 5.1. Staggered failures. With unit durations, there are two falling sequences starting at one for which locate with fuel one returns zero and one respectively, yet the first sequence fails the test at the later start.

Proof. Delay the first drop through time one and the second through time zero. The first instrument reads one at both zero and one, so its search returns zero. The second changes during that comparison, and its search moves to one with no fuel left. At one the first instrument still reads one, but at two it reads zero. The earlier success did not persist.
-/

theorem staggered :
    ∃ f h : Nat → Nat, Falling f ∧ Falling h ∧ f 0 = 1 ∧ h 0 = 1 ∧
      locate f (fun _ => 1) 0 1 = 0 ∧ locate h (fun _ => 1) 0 1 = 1 ∧
      ¬ Quiet f (fun _ => 1) 1 := by
  obtain ⟨hf, f0, _⟩ := movable 1
  obtain ⟨hh, h0, _⟩ := movable 0
  refine ⟨delay 1, delay 0, hf, hh, f0, h0, rfl, rfl, ?_⟩
  rw [endpoints hf]
  decide

/-!
### A potential shared by both instruments

A potential is a numerical quantity chosen to measure the progress of a search. Here we want every failed joint test to lower the potential, independently of which instrument was responsible. Use the sum of the two readings. The hidden danger in a sum is compensation. A rise in one term could mask a fall in the other. Our hypotheses rule out precisely that behavior.

Lemma 5.2. Splitting a certificate. For two falling sequences f and h, a quiet window for their sum is equivalent to a quiet window at the same start and duration for each separately.

Proof. Fix a point of the window. Both of its readings are bounded above by the corresponding starting readings. If either were strictly smaller, the sum would be strictly smaller too. Equality of sums thus forces the two individual equalities at that point. In the reverse direction simply add the two equalities at each point. The upper bounds are needed only for the forward argument.
-/

theorem splitQuiet {f h : Nat → Nat} (hf : Falling f) (hh : Falling h)
    (g : Nat → Nat) (n : Nat) :
    Quiet (fun i => f i + h i) g n ↔ Quiet f g n ∧ Quiet h g n := by
  constructor
  · intro q
    constructor <;> intro i lo hi <;>
      have eq : f i + h i = f n + h n := q i lo hi
    all_goals
      have first := hf n i lo
      have second := hh n i lo
      omega
  · rintro ⟨q,r⟩ i lo hi
    change f i + h i = f n + h n
    rw [q i lo hi, r i lo hi]

/-!
Exercise 5.3. Two duration requests. Let falling f and h be given together with possibly different duration rules g and u. Start a walk at a, taking the larger requested duration at each step. Show that by index f at a plus h at a there is a common start at which each instrument passes its own test.

Hint. Use one shared potential and a duration that covers both requests at the same starting point.

Solution. The sum falls by addition of the two order inequalities. Apply Theorem 2.2 to this sum with the larger-duration rule and the exact initial sum as budget. Split the resulting quiet certificate by Lemma 5.2. For the first instrument each point requested by g lies within the longer interval, since g is at most the maximum. Restrict the second certificate using the corresponding bound for u. Both restrictions retain the same left endpoint.
-/

theorem synchronize {f h : Nat → Nat} (hf : Falling f) (hh : Falling h)
    (g u : Nat → Nat) (a : Nat) :
    let v := fun n => max (g n) (u n)
    ∃ k, k ≤ f a + h a ∧ Quiet f g (walk v a k) ∧ Quiet h u (walk v a k) := by
  intro v
  have fall : Falling (fun i => f i + h i) :=
    fun i j e => Nat.add_le_add (hf i j e) (hh i j e)
  obtain ⟨k, hk, q⟩ := budget fall v (f a + h a) a (Nat.le_refl _)
  obtain ⟨qf,qh⟩ := (splitQuiet hf hh v _).mp q
  refine ⟨k, hk, ?_, ?_⟩
  · intro i lo hi
    exact qf i lo (Nat.le_trans hi (Nat.add_le_add_left (Nat.le_max_left _ _) _))
  · intro i lo hi
    exact qh i lo (Nat.le_trans hi (Nat.add_le_add_left (Nat.le_max_right _ _) _))

end F22
