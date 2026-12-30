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
### The cost of returning a witness

The program can be called on any pair of sequences, whether the required monotonicity holds or not. Its totality is a fact about recursion on fuel. The guarantee that it returns a quiet start is a separate fact about its inputs. A third question is how much of each input has actually been inspected.

Imagine that each endpoint reading must be ordered from an archive. One invoice is charged per comparison. Reusing the right endpoint of a failed comparison as the next left endpoint can save a second reading, but even without that optimization the number of comparisons is a useful measure. We can instrument the program by making a second function report the number of failed comparisons before it returns.

Definition 3.3. The failure count of a search is zero on empty fuel or on a successful comparison. In any other case it is one plus the count of the restarted search with one fewer unit of fuel.

The function below mirrors the control flow of the original program. We will relate the outputs by a theorem. Having the same shape of recursion would not by itself rule out advancing to the wrong date.
-/

def failures (f g : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | b+1 => if f (a + g a) = f a then 0
      else failures f g (a + g a) b + 1

theorem walk_restart (g : Nat → Nat) (a k : Nat) :
    walk g (a+g a) k = walk g a (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change walk g (a+g a) k + g (walk g (a+g a) k) =
      walk g a (k+1) + g (walk g a (k+1))
    rw [ih]

/-!
Proposition 3.4. For all inputs the failure count is at most the initial fuel. The returned position is exactly the position of the walk at that count.

Proof. Induct on fuel. With no fuel or with equal endpoints the count is zero and the search returns the initial point. Otherwise apply the induction hypothesis to the restarted computation. Increasing its count by one retains the bound, since the original computation had one more unit of fuel. To identify its position, observe that restarting at the first endpoint and taking k steps gives exactly the same position as taking k plus one steps from the original start. The two walks agree initially after this shift, and the update preserves equality.

A proof of safety usually discards this information. For example it could prove the existence of some quiet date at most a large bound without tying that date to the particular implementation. Keeping the output equation lets us pass later improvements in the bound to the very same program.
-/

theorem measured (f g : Nat → Nat) (a b : Nat) :
    failures f g a b ≤ b ∧
    locate f g a b = walk g a (failures f g a b) := by
  induction b generalizing a with
  | zero => exact ⟨Nat.le_refl _, rfl⟩
  | succ b ih =>
    rw [failures, locate]
    by_cases h : f (a+g a) = f a
    · rw [ite_eq_left h, ite_eq_left h]
      exact ⟨Nat.zero_le _, rfl⟩
    · rw [ite_eq_right h, ite_eq_right h]
      obtain ⟨le, eq⟩ := ih (a+g a)
      exact ⟨Nat.succ_le_succ le, eq.trans (walk_restart g a _)⟩

/-!
### The invariant left over at the end

Lemma 3.5. For a falling record, add the final reading at the returned position to the number of failures. The sum is at most the reading at the start, even if the initial fuel was insufficient.

Proof. There is no expense on a return without a failed comparison. At a failed comparison the new reading is strictly smaller, since it cannot rise and the two values are unequal. Apply the inequality to the remaining computation and charge its one new failure to the gap between the two readings. The proof covers the zero-fuel branch without assuming that the final reading vanishes.

Take this as an accounting identity with slack. In the accelerating example a failure may cost several units of height while adding only one to the count. This is why both sides of the inequality can be informative.
-/

theorem remaining_credit {f : Nat → Nat} (fall : Falling f)
    (g : Nat → Nat) (a b : Nat) :
    f (locate f g a b) + failures f g a b ≤ f a := by
  induction b generalizing a with
  | zero => exact Nat.le_refl _
  | succ b ih =>
    rw [failures, locate]
    by_cases h : f (a+g a) = f a
    · rw [ite_eq_left h, ite_eq_left h]
      exact Nat.le_refl _
    · rw [ite_eq_right h, ite_eq_right h]
      have c := ih (a+g a)
      have d := fall a (a+g a) (by omega)
      omega

/-!
Exercise 3.6. Give an execution on which the count is strictly smaller than the initial height, the terminal reading is zero and more fuel would leave the result unchanged. Explain the last assertion for an arbitrary amount of extra fuel.

Hint. Arrange that a single step crosses the entire descending part of the record.

Solution. Let the record be the remaining height from four and let every duration be six. At zero the comparison fails because the readings are four and zero. At six the reading is already zero. With no fuel left the search returns six. With any positive fuel left the readings at six and twelve agree, so it also returns six. The count is one in both cases and the unused height is three.
-/

theorem saved_work (extra : Nat) :
    let f := remaining 4
    let g := fun _ : Nat => 6
    Falling f ∧ f 0 = 4 ∧ locate f g 0 (extra+1) = 6 ∧
      f 6 = 0 ∧ failures f g 0 (extra+1) = 1 := by
  intro f g
  have dec : Falling f := by
    intro i j h
    change 4-j ≤ 4-i
    omega
  refine ⟨dec, rfl, ?_, rfl, ?_⟩
  · cases extra <;> rfl
  · cases extra <;> rfl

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
### Searching at the right resolution

In a quality-control experiment, refusing a sample can be expensive. The bin test sometimes refuses a perfectly good interval. If this merely delayed the guarantee we could tolerate it, but an engineer who needs the first acceptable test on the walk has a legitimate objection. Try to remove the bins from the test while retaining their excellent bound on the number of failures.

Definition 4.4. A start is acceptable at resolution d when the initial reading is strictly less than the reading at each point in the window plus d. The direct search compares the initial reading with the last reading plus d. It returns immediately on success and otherwise restarts at the last point.

If the record falls, the last reading is the smallest in the window. This proves that the endpoint test is both necessary and sufficient. In particular we will never need to decide a predicate universally quantified over the entire window.
-/

def Accept (f g : Nat → Nat) (n d : Nat) : Prop :=
  ∀ i, n ≤ i → i ≤ n + g n → f n < f i + d

def direct (f g : Nat → Nat) (d a : Nat) : Nat → Nat
  | 0 => a
  | k+1 => if f a < f (a+g a) + d then a
      else direct f g d (a+g a) k

theorem accept_iff {f : Nat → Nat} (fall : Falling f)
    (g : Nat → Nat) (n d : Nat) :
    Accept f g n d ↔ f n < f (n+g n) + d := by
  constructor
  · exact fun h => h _ (by omega) (Nat.le_refl _)
  · intro h i _ hi
    have b := fall i _ hi
    omega

/-!
Theorem 4.5. Suppose the record falls and d is positive. The direct search succeeds with fuel equal to the quotient of the starting height by d. More generally fuel b suffices whenever the starting height is strictly below the product of b plus one with d.

Proof. At zero fuel the entire initial reading is smaller than d, so every later reading automatically satisfies the strict test. Otherwise compare the endpoints. If the comparison succeeds, use the endpoint criterion. If it fails, the next reading plus d is no greater than the first reading. Subtract one d from the upper bound on the initial reading. This gives the strict bound needed for the next call. Finally write the original reading as a product plus a remainder. A remainder smaller than d places it strictly below the next multiple.

Pay attention to the change of invariant. It is easier to reason about a linear decrease by d than about a quotient getting smaller. In the formal proof the multiplication by d is expanded at the newest successor only. The remainder of the arithmetic is linear.
-/

theorem direct_safe {f : Nat → Nat} (fall : Falling f)
    (g : Nat → Nat) (d a b : Nat) (h : f a < (b+1)*d) :
    Accept f g (direct f g d a b) d := by
  induction b generalizing a with
  | zero =>
    rw [Nat.one_mul] at h
    rw [direct, accept_iff fall]
    omega
  | succ b ih =>
    rw [direct]
    split
    · exact (accept_iff fall _ _ _).mpr (by assumption)
    · rw [Nat.succ_mul] at h
      exact ih _ (by omega)

theorem direct_quotient {f : Nat → Nat} (fall : Falling f)
    (g : Nat → Nat) (d a : Nat) (pos : 0 < d) :
    Accept f g (direct f g d a (f a / d)) d := by
  apply direct_safe fall
  have idn := Nat.mod_add_div (f a) d
  have small := Nat.mod_lt (f a) pos
  rw [Nat.succ_mul, Nat.mul_comm (f a / d) d]
  omega

/-!
### An experiment that separates two programs

Figure 3. At bin width four the readings eight and seven occupy different bins. The direct test accepts a drop of one. The quotient test continues to the next pair.

Exercise 4.6. Use a record displaying eight at zero and seven at all subsequent times. Compute the returned dates of the direct search and the bin search for unit durations and fuel two. Then explain what goes wrong with the specification when d is zero.

Hint. At the second comparison the two endpoints lie in one bin. To refute a zero tolerance test, look at the left endpoint itself.

Solution. The direct comparison checks that eight is less than eleven and returns zero. The quotients at zero and one are two and one, so the bin search advances to one. The next pair has equal quotients. Both returned windows satisfy the original strict tolerance. At width zero the first reading would have to be strictly below itself, even on a constant sequence. No implementation can meet that condition.
-/

def smallDrop (n : Nat) : Nat := if n = 0 then 8 else 7

theorem two_programs :
    let g := fun _ : Nat => 1
    direct smallDrop g 4 0 2 = 0 ∧
    locate (fun i => smallDrop i / 4) g 0 2 = 1 ∧
    Accept smallDrop g 0 4 ∧ Accept smallDrop g 1 4 := by
  intro g
  have fall : Falling smallDrop := by
    intro i j h
    unfold smallDrop
    split <;> split <;> omega
  have computed : locate (fun i => smallDrop i / 4)
      (fun _ => 1) 0 2 = 1 := by decide
  exact ⟨rfl, computed, (accept_iff fall (fun _ => 1) 0 4).mpr (by decide),
    (accept_iff fall (fun _ => 1) 1 4).mpr (by decide)⟩

theorem no_width (f g : Nat → Nat) (n : Nat) :
    ¬ Accept f g n 0 := by
  intro h
  have e := h n (Nat.le_refl _) (by omega)
  omega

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

/-!
### How many devices can one proof handle?

A laboratory buys a third sensor. Can the engineer simply apply the two-clock result twice? At the first application the sum behaves like one record, so the answer is yes if we retain that sum. Retaining only the first successful date would reintroduce the very synchronization problem we began with.

A list is convenient because its length can be specified by the customer. For a list of records add the readings at a fixed date. The empty sum is zero. Define a joint certificate by requiring quietness for every member of the list. Repeating a sensor in the list charges its height twice. The conclusion will still be true but the bound can become worse.

Proposition 5.4. For any finite list of falling records, the sum falls. A quiet certificate for the sum at a given date is equivalent to a joint certificate at that date.

Proof. Removing the first record leaves a shorter list. Apply induction to obtain fallingness of its sum and add the inequality for the first record. For the certificate split the sum into the first record and the shorter sum. Lemma 5.2 gives the first certificate and a certificate for the shorter sum. Apply induction again. In the empty case zero is constant and there are no obligations. The reverse implication puts the same two pieces back together.

The list below has functions as entries. The recursive predicate on it avoids any requirement that equality between two arbitrary functions be decidable. At a nonempty list it asks for one fact and the corresponding family of facts on the tail.
-/

abbrev Record := Nat → Nat

def sumAt : List Record → Record
  | [] => fun _ => 0
  | f :: fs => fun i => f i + sumAt fs i

def Each (P : Record → Prop) : List Record → Prop
  | [] => True
  | f :: fs => P f ∧ Each P fs

theorem sum_falls (fs : List Record) (ok : Each Falling fs) :
    Falling (sumAt fs) := by
  induction fs with
  | nil => exact fun _ _ _ => Nat.le_refl _
  | cons f fs ih =>
    exact fun i j h => Nat.add_le_add (ok.1 i j h) (ih ok.2 i j h)

theorem sum_quiet (fs : List Record) (ok : Each Falling fs)
    (g : Record) (n : Nat) :
    Quiet (sumAt fs) g n ↔ Each (fun f => Quiet f g n) fs := by
  induction fs with
  | nil => exact ⟨fun _ => trivial, fun _ _ _ _ => rfl⟩
  | cons f fs ih =>
    change Quiet (fun i => f i + sumAt fs i) g n ↔
      Quiet f g n ∧ Each (fun u => Quiet u g n) fs
    rw [splitQuiet ok.1 (sum_falls fs ok.2), ih ok.2]

/-!
Corollary 5.5. The search on the sum, fueled by the initial sum, returns a joint quiet window. Its date lies between the initial date and the walk at the initial sum.

Proof. Safety follows from Theorem 3.1 applied to the sum. Split the certificate by Proposition 5.4. Proposition 3.4 for the instrumented search identifies its return date with a walk position, and Lemma 2.5 locates that position between the stated endpoints. The number of records enters the bound only through their total initial height.
-/

theorem joint_search (fs : List Record) (ok : Each Falling fs)
    (g : Record) (a : Nat) :
    let b := sumAt fs a
    let n := locate (sumAt fs) g a b
    (a ≤ n ∧ n ≤ walk g a b) ∧ Each (fun f => Quiet f g n) fs := by
  intro b n
  constructor
  · obtain ⟨bound, eq⟩ := measured (sumAt fs) g a b
    obtain ⟨lo, hi, _⟩ := walk_bounds g a _ b bound
    unfold n
    rw [eq]
    exact ⟨lo, hi⟩
  · exact (sum_quiet fs ok g n).mp
      (safe (sum_falls fs ok) g a b (Nat.le_refl _))

/-!
### Compensation and its consequences

Exercise 5.6. A technician checks that the total of two readings never changes and then concludes that both readings are individually constant. Produce an example with nonnegative readings where each sensor changes during the very first unit window. Identify the exact inequality that fails in Lemma 5.2.

Hint. Transfer one unit from the first reading to the second while keeping their sum fixed.

Solution. Give the first sensor the delayed drop at zero. The second shows zero initially and one ever afterwards. Their sum is always one. Both components change at the first step. For the second sensor the later value is larger than its starting value. Thus the upper bound used to prevent compensation in the splitting argument is missing.
-/

def rise (i : Nat) : Nat := if i = 0 then 0 else 1

theorem compensation :
    (∀ i, delay 0 i + rise i = 1) ∧ ¬ Falling rise ∧
    ¬ Quiet (delay 0) (fun _ => 1) 0 ∧
    ¬ Quiet rise (fun _ => 1) 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    unfold delay rise
    split <;> split <;> omega
  · intro h
    have bad : 1 ≤ 0 := h 0 1 (by decide)
    omega
  · intro h
    have bad : 0 = 1 := h 1 (by decide) (by decide)
    omega
  · intro h
    have bad : 1 = 0 := h 1 (by decide) (by decide)
    omega

/-!
## 6. Who chooses the challenge?

### Reading a proof as a negotiation

A scientist places a single number n in a sealed envelope. A reviewer can ask any question y after opening it. The rule R(n,y) says that the answer survives the question. A single envelope works if some n survives every y. Change the experiment. Ask the reviewer to submit a complete rule H in advance, specifying a question H(n) for each possible number in the envelope. Now it suffices to produce n that survives H(n). The new experiment has a different sequence of moves.

Definition 6.1. For a relation R between potential witnesses and challenges, a uniform witness is an x for which R(x,y) holds for every y. The no-counterexample condition asks, for every function H from witnesses to challenges, for some x satisfying R(x,H(x)).

The challenge rule may be extremely discontinuous. We impose no computability convention on a quantified function unless this is stated. Later we ask whether the proof uses the function through a finite collection of evaluations. Reading a statement over all functions as a claim only about algorithms could invalidate a reversal.

Theorem 6.2. A uniform witness implies the no-counterexample condition. Conversely, in classical logic with choice, the no-counterexample condition gives a uniform witness.

Proof. In the first direction, submit the same witness against every rule. For the converse suppose there is no uniform witness. For each x there must be a challenge that defeats x, since otherwise x would be uniform. Select one defeating challenge for each x and call the resulting rule H. The no-counterexample condition gives an x surviving the challenge specifically selected to defeat it. This contradiction proves existence.

Keep the two directions apart. Given a uniform witness as data, the forward operation simply ignores the challenge. The reverse argument formed an entire defeating function under a negative supposition. It does not describe a procedure for converting a routine that wins individual games into a data value working against every challenge.
-/

def UniformWitness {X Y : Type} (R : X → Y → Prop) : Prop :=
  ∃ x, ∀ y, R x y

def NoCounter {X Y : Type} (R : X → Y → Prop) : Prop :=
  ∀ H : X → Y, ∃ x, R x (H x)

theorem submit {X Y : Type} {R : X → Y → Prop}
    (a : UniformWitness R) : NoCounter R := by
  obtain ⟨x, h⟩ := a
  exact fun H => ⟨x, h (H x)⟩

theorem no_counter_iff {X Y : Type} (R : X → Y → Prop) :
    NoCounter R ↔ UniformWitness R := by
  refine ⟨?_, submit⟩
  intro win
  apply Classical.byContradiction
  intro no
  have bad : ∀ x, ∃ y, ¬ R x y := by
    intro x
    exact Classical.not_forall.mp (fun h => no ⟨x, h⟩)
  let H := fun x => Classical.choose (bad x)
  obtain ⟨x, good⟩ := win H
  exact Classical.choose_spec (bad x) good

/-!
### Applying the interpretation

Let the challenge to a date n be an offset k. The examiner wants to compare f at n plus k with f at n. If every offset is harmless then n is permanent. A challenge rule assigning an offset to each date looks exactly like a duration function. Yet it asks for agreement only at the far endpoint. A quiet window asks for agreement at all intermediate points as well.

Lemma 6.3. On an arbitrary record, a uniform witness to the offset relation is equivalent to a permanent date. For a falling record, an individual successful response to a duration rule is equivalent to a quiet window.

Proof. A permanent date passes every offset test. For the other direction, write an arbitrary later index j as n plus the offset j minus n. This identity requires the assumption that n is at most j. The assertion about one duration follows from the endpoint lemma of Chapter 2. It uses fallingness even though the assertion about uniform witnesses did not.
-/

def offsetTest (f : Record) (n k : Nat) : Prop := f (n+k) = f n

theorem uniform_offset (f : Record) :
    UniformWitness (offsetTest f) ↔ ∃ n, Permanent f n := by
  constructor
  · rintro ⟨n, h⟩
    refine ⟨n, ?_⟩
    intro j le
    have e : f (n+(j-n)) = f n := h (j-n)
    rw [show n+(j-n) = j by omega] at e
    exact e
  · rintro ⟨n, p⟩
    exact ⟨n, fun k => p (n+k) (by omega)⟩

theorem one_response {f : Record} (fall : Falling f)
    (g : Record) (n : Nat) :
    offsetTest f n (g n) ↔ Quiet f g n :=
  (endpoints fall g n).symm

/-!
### A functional with a visible bound

Theorem 6.4. Given a falling sequence, a bound b on its initial reading and a challenge function H, the program of Chapter 3 returns a successful response no larger than the bth position of the walk driven by H.

Proof. Apply the safety theorem to obtain quietness at the returned date. In particular the response succeeds at the far endpoint. The measured execution theorem supplies an index at most b, and monotonicity of the walk bounds the returned date. The upper bound uses H and b alone. The successful date still depends on f.

The independence of the upper bound from the whole sequence is the mathematical output to notice. The proof of Theorem 6.2 by itself does not reveal such an independence. We obtained it by looking inside the argument for the original example. General proof interpretations provide a systematic context for such transformations, with precise restrictions on the proof language and the formulas to which the conclusions apply.
-/

theorem respond {f : Record} (fall : Falling f) (b : Nat)
    (cap : f 0 ≤ b) (H : Record) :
    let n := locate f H 0 b
    n ≤ walk H 0 b ∧ offsetTest f n (H n) := by
  intro n
  refine ⟨?_, (one_response fall H n).mpr (safe fall H 0 b cap)⟩
  obtain ⟨le, e⟩ := measured f H 0 b
  unfold n
  rw [e]
  exact walk_mono H 0 _ b le

/-!
Exercise 6.5. Show that replacing the function challenge by a single constant challenge can destroy the reverse implication of Theorem 6.2. Use two possible witnesses and two possible challenges.

Hint. For a fixed challenge let the witness copy it. Let the moving challenge reverse this choice.

Solution. Take bits and let success mean equality. For each constant bit one can submit that very bit. Against the function interchanging zero and one every possible submission fails. This example distinguishes two possible weakenings of a universal quantifier. A single challenge cannot inspect the candidate. A challenge function can.
-/

theorem constant_test_trap :
    (∀ y : Bool, ∃ x : Bool, x = y) ∧
    ¬ NoCounter (fun x y : Bool => x = y) := by
  refine ⟨fun y => ⟨y, rfl⟩, ?_⟩
  intro win
  obtain ⟨x, e⟩ := win (fun b => !b)
  cases x <;> contradiction

/-!
Exercise 6.6. Keep the offset relation but remove fallingness. Produce a record whose response at offset two from zero succeeds although the corresponding whole window fails.

Hint. Make the middle observation the only exceptional one.

Solution. Use a record that reads one at time one and zero elsewhere. Both endpoints read zero. Index one is inside the window and has the wrong value. Monotonicity was buying control over the unqueried interior.
-/

def solitary (j : Nat) : Nat := if j = 1 then 1 else 0

theorem middle_matters :
    offsetTest solitary 0 2 ∧ ¬ Quiet solitary (fun _ => 2) 0 := by
  refine ⟨rfl, ?_⟩
  intro q
  have h : 1 = 0 := q 1 (by decide) (by decide)
  omega

/-!
## 7. A calculus of witnesses and challenges

### The backward part of an implication

Suppose a colleague supplies a method that proposes a witness to a claim A. You have to defend a consequence B. It is natural to turn the colleague’s witness x into a witness u for B. Now a referee disputes u by asking a question v. What question should be sent to your colleague?

We isolate one clause of a functional interpretation. It is often associated with Gödel’s Dialectica interpretation. Our mathematical objects in this chapter are already relations with a designated positive and negative input. We will prove facts about the operations on them. This approach leaves the translation of an entire proof system to the literature and puts each use of a witness in plain view.

Definition 7.1. A problem A is represented here by a relation on a witness space X and a challenge space Y. A solution x survives every challenge. For a second relation B on U and V, a reduction from A to B consists of a forward map F from X to U and a backward map G taking x and v to a member of Y. The obligation is that success of x against G(x,v) implies success of F(x) against v.

Figure 4. A proposed witness travels from left to right. A question to the last claim travels back using the earlier witness. The middle witness must be computed before the middle challenge can be translated.

The direction convention fixes which implication the maps justify. Some authors use the word reduction with the opposite orientation. Here we start with evidence for the premise and end with evidence for the consequence. Testing the types is more reliable than remembering a convention.
-/

def Solves {X Y : Type} (A : X → Y → Prop) (x : X) : Prop :=
  ∀ y, A x y

structure Reduction {X Y U V : Type}
    (A : X → Y → Prop) (B : U → V → Prop) where
  forward : X → U
  back : X → V → Y
  correct : ∀ x v, A x (back x v) → B (forward x) v

/-!
Lemma 7.2. A reduction sends every solution of the premise to a solution of the conclusion. For each single failed challenge at the conclusion it also gives a failed challenge at the premise.

Proof. Given v, ask the premise for success against G(x,v). Apply the obligation. In the second assertion suppose the translated question were answered successfully. The same obligation contradicts the known failure at the conclusion. This direction uses a particular failed challenge. It does not search for a failure among all challenges.
-/

theorem transport {X Y U V : Type} {A : X → Y → Prop}
    {B : U → V → Prop} (r : Reduction A B) (x : X)
    (h : Solves A x) : Solves B (r.forward x) :=
  fun v => r.correct x v (h (r.back x v))

theorem return_failure {X Y U V : Type} {A : X → Y → Prop}
    {B : U → V → Prop} (r : Reduction A B) (x : X) (v : V)
    (h : ¬ B (r.forward x) v) : ¬ A x (r.back x v) :=
  fun p => h (r.correct x v p)

/-!
### Eliminating an intermediate claim

Theorem 7.3. Given reductions from A to B and from B to C, one can construct a reduction from A to C. Its backward map sends a challenge to C through the second backward map using the intermediate witness, then through the first backward map using the original witness.

Proof. Write r and s for the reductions. Fix x and a last question z. Set u to the first forward image of x. Set v to the question that s asks of u when challenged by z. The premise for the composite says that x answers the question returned by r on v. Correctness of r gives B(u,v), exactly the premise needed by s at z. Its conclusion is C at the composite forward image of x. Since z was arbitrary, the pointwise obligation holds.

This is a small computational form of cut elimination. The intermediate assertion B has disappeared from the interface of the result. The code still evaluates its intermediate witness in order to route a challenge. Abbreviating that witness once in an implementation can save work when its computation is expensive.
-/

def identityReduction {X Y : Type} (A : X → Y → Prop) :
    Reduction A A where
  forward x := x
  back _ y := y
  correct _ _ h := h

def composeReduction {X Y U V S T : Type}
    {A : X → Y → Prop} {B : U → V → Prop} {C : S → T → Prop}
    (r : Reduction A B) (s : Reduction B C) : Reduction A C where
  forward x := s.forward (r.forward x)
  back x t := r.back x (s.back (r.forward x) t)
  correct x t h :=
    s.correct (r.forward x) t
      (r.correct x (s.back (r.forward x) t) h)

theorem cut_solution {X Y U V S T : Type}
    {A : X → Y → Prop} {B : U → V → Prop} {C : S → T → Prop}
    (r : Reduction A B) (s : Reduction B C)
    (x : X) (ok : Solves A x) :
    Solves C (s.forward (r.forward x)) :=
  transport (composeReduction r s) x ok

/-!
### A test for a proposed translation

Example 7.4. A proposed time x must exceed every possible observation date y in the weak sense y at most x. A new protocol proposes x plus three and faces a challenge v. Return the challenge v minus three to the old protocol. In natural number arithmetic a successful response implies v is at most x plus three, including the case where v was below three. Two successive allowances of three and five transport challenge eleven to three.

There is no finite solution to the unrestricted deadline problem. This makes it a useful diagnostic. If we had asked only for a map that preserves solutions, every map would work vacuously. The pointwise condition here can be tested even on a witness that fails some other challenge. We can also restrict challenges to a finite horizon so that solutions exist. The local arithmetic of the translation is unchanged.
-/

def deadline (x y : Nat) : Prop := y ≤ x

def allowance (d : Nat) : Reduction deadline deadline where
  forward x := x+d
  back _ y := y-d
  correct := by
    intro x y h
    change y-d ≤ x at h
    change y ≤ x+d
    omega

theorem two_allowances :
    let r := composeReduction (allowance 3) (allowance 5)
    r.forward 3 = 11 ∧ r.back 3 11 = 3 ∧
    deadline 3 (r.back 3 11) ∧ deadline (r.forward 3) 11 :=
  ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩

/-!
Exercise 7.5. Keep the forward map adding d, but replace the backward map by the constant zero. Give a witness and final challenge refuting correctness for each d.

Hint. Choose the first challenge beyond the proposed new date. The old challenge is harmless for every witness.

Solution. Use witness zero and question d plus one. The original question zero is answered successfully because zero is at most zero. The forward image is d, which loses to d plus one. The failure would have gone undetected by a test of solution preservation alone.
-/

theorem wrong_back (d : Nat) :
    ∃ x v, deadline x 0 ∧ ¬ deadline ((allowance d).forward x) v := by
  refine ⟨0, d+1, Nat.le_refl _, ?_⟩
  change ¬ d+1 ≤ 0+d
  omega

/-!
Exercise 7.6. Compose three reductions with different intermediate spaces. Prove that the two parenthesizations give the same final witness and return exactly the same first challenge. Do this without using equality of proof objects.

Hint. Name the intermediate witnesses in order. Now read the three backward calls from the end of that list.

Solution. The first witness is sent successively through r, s and t under either parenthesization. A final challenge is passed to t with the image under s after r. Its answer is passed to s with the image under r. The result goes to r with the original witness. Unfolding the projections leaves literally the same expressions in both cases. The correctness proofs do not occur in these computations.
-/

theorem cut_associates {X Y U V S T I J : Type}
    {A : X → Y → Prop} {B : U → V → Prop}
    {C : S → T → Prop} {D : I → J → Prop}
    (r : Reduction A B) (s : Reduction B C) (t : Reduction C D)
    (x : X) (j : J) :
    let l := composeReduction (composeReduction r s) t
    let k := composeReduction r (composeReduction s t)
    l.forward x = k.forward x ∧ l.back x j = k.back x j :=
  ⟨rfl, rfl⟩

/-!
## 8. Spending a premise twice

### One witness, two questions

The previous chapter routed one question backwards along a chain. A different problem appears when the same intermediate result is used twice. Suppose one calculation needs A(x,y) and another needs A(x,z). Both calculations use the same witness x. A solution of A can of course answer both questions. A reduction must arrange for just one successful answer at the premise to guarantee both conclusions.

This is the computational issue behind contraction in an interpretation with a single challenge. If the questions can be ordered by strength, it may be possible to ask a stronger one that settles both. Otherwise we may have to test one of the challenges ourselves. The distinction affects the hypotheses and the cost of the extracted program.

Definition 8.1. The duplicated problem has the same witnesses as A. Its challenge is a pair of original questions, and the response is successful when both answers are successful. A merger takes x and two challenges to one challenge whose success at x implies both original successes.

A natural example asks the respondent to certify all observations up to a date. Questions are ordered by their dates. A certificate at the later date implies both earlier certificates. The merging operation works without inspecting the contents of any certificate.
-/

def twice {X Y : Type} (A : X → Y → Prop)
    (x : X) (p : Y × Y) : Prop := A x p.1 ∧ A x p.2

def Merges {X Y : Type} (A : X → Y → Prop)
    (m : X → Y → Y → Y) : Prop :=
  ∀ x y z, A x (m x y z) → A x y ∧ A x z

def duplicate {X Y : Type} {A : X → Y → Prop}
    (m : X → Y → Y → Y) (h : Merges A m) :
    Reduction A (twice A) where
  forward x := x
  back x p := m x p.1 p.2
  correct x p := h x p.1 p.2

theorem deadline_merge :
    Merges deadline (fun _ y z => max y z) := by
  intro x y z h
  change max y z ≤ x at h
  exact ⟨Nat.le_trans (Nat.le_max_left _ _) h,
    Nat.le_trans (Nat.le_max_right _ _) h⟩

/-!
### A merger using a decision procedure

Proposition 8.2. For any relation A admitting a correct Boolean test, the following merger works. If the first test succeeds, return the second question. If the first test fails, return the first question.

Proof. In the success branch the test has already provided evidence for the first answer. Success against the returned question supplies the missing second answer. In the failure branch success against the returned question contradicts the test result, so that the implication is valid. More constructively, if either question can defeat the witness then the selected question defeats it as well. Indeed, if the selected question were answered successfully, we would have both successes.

The branch that deliberately returns a losing question may look perverse. The merger is working on behalf of the challenger. It should preserve a defect, not hide it. The implication in the definition expresses the same requirement from the point of view of a successful respondent.
-/

def pickQuestion {X Y : Type} (test : X → Y → Bool)
    (x : X) (y z : Y) : Y := if test x y then z else y

theorem pick_merges {X Y : Type} (A : X → Y → Prop)
    (test : X → Y → Bool) (spec : ∀ x y, test x y = true ↔ A x y) :
    Merges A (pickQuestion test) := by
  intro x y z
  unfold pickQuestion
  split
  · intro good
    exact ⟨(spec x y).mp (by assumption), good⟩
  · intro good
    have hit := (spec x y).mpr good
    contradiction

theorem defect_survives {X Y : Type} {A : X → Y → Prop}
    {m : X → Y → Y → Y} (ok : Merges A m) (x : X) (y z : Y)
    (bad : ¬ A x y ∨ ¬ A x z) : ¬ A x (m x y z) := by
  intro hit
  obtain ⟨a, b⟩ := ok x y z hit
  exact bad.elim (fun h => h a) (fun h => h b)

/-!
### Finite lists and the cost of contraction

Theorem 8.3. A merger suffices to compress any finite list of challenges into one challenge, provided we are also given a default challenge. A successful response to the compression solves the entire list and the default.

Proof. Compress the empty list to the default. For a nonempty list, first compress the remaining questions. Merge the first question with that answer. Success yields the first answer and success on the compressed remainder. Induction gives every remaining answer and the default. This formulation works even when the space of questions has no preferred initial member. The caller supplies that member explicitly.

An ordered merger such as maximum combines k submitted questions with k applications of the binary operation when a default is used. The decision merger may be even cheaper if a failing test near the front causes an implementation to stop early. The mathematical guarantee of compression does not specify an evaluation strategy for a programming language.
-/

def compress {X Y : Type} (m : X → Y → Y → Y)
    (x : X) (d : Y) : List Y → Y
  | [] => d
  | y :: ys => m x y (compress m x d ys)

theorem all_questions {X Y : Type} {A : X → Y → Prop}
    {m : X → Y → Y → Y} (ok : Merges A m)
    (x : X) (d : Y) (ys : List Y)
    (good : A x (compress m x d ys)) :
    A x d ∧ ∀ y, y ∈ ys → A x y := by
  induction ys with
  | nil => exact ⟨good, by simp⟩
  | cons y ys ih =>
    obtain ⟨first, rest⟩ := ok x y (compress m x d ys) good
    obtain ⟨base, tail⟩ := ih rest
    refine ⟨base, ?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with eq | mem
    · subst u
      exact first
    · exact tail u mem

/-!
Exercise 8.4. Let success be equality between a bit witness and a bit challenge. Can a merger of the two distinct bit challenges be chosen independently of the witness? Show also that a merger is available when it may inspect the witness.

Hint. If the merger has already selected a bit, give that bit as the witness.

Solution. An independent merger outputs a fixed bit on the ordered pair false, true. Use that output as the witness. The merged question succeeds and would force the witness equal to two distinct bits. In contrast a merger with access to x can select a question using the equality test of Proposition 8.2. The counterexample singles out a dependence on the witness and says nothing against decidability of the test.
-/

theorem witness_needed :
    (¬ ∃ m : Bool → Bool → Bool,
      Merges (fun x y : Bool => x = y) (fun _ => m)) ∧
    (∃ m, Merges (fun x y : Bool => x = y) m) := by
  constructor
  · rintro ⟨m, ok⟩
    obtain ⟨a, b⟩ := ok (m false true) false true rfl
    exact Bool.false_ne_true (a.symm.trans b)
  · exact ⟨_, pick_merges _ (fun x y => decide (x = y))
      (fun _ _ => by simp)⟩

/-!
Exercise 8.5. Show that testing offsets by their maximum is unsound for arbitrary records. Prove that the same merger is sound for falling records.

Hint. Reuse the isolated middle point of Exercise 6.6. In the second part use a complete window of the larger duration.

Solution. For the isolated spike, challenge a start of zero with offsets one and two. The larger offset passes and the smaller one fails. On a falling sequence the larger endpoint certifies every interior point, including both requested offsets. The second argument does not require us to decide which particular challenge fails.
-/

theorem offsets_need_order :
    ¬ Merges (offsetTest solitary) (fun _ y z => max y z) := by
  intro h
  have bad : 1 = 0 := (h 0 1 2 rfl).1
  omega

theorem offsets_merge {f : Record} (fall : Falling f) :
    Merges (offsetTest f) (fun _ y z => max y z) := by
  intro n y z h
  have a := (endpoints fall (fun _ => max y z) n).mpr h
  exact ⟨a (n+y) (by omega) (Nat.add_le_add_left (Nat.le_max_left _ _) n),
    a (n+z) (by omega) (Nat.add_le_add_left (Nat.le_max_right _ _) n)⟩

/-!
## 9. From negative evidence to executable search

### What a contradiction buys

A common proof begins by supposing that no candidate works. It derives a contradiction, closes the proof and moves on. A reader interested in computation should pause at that last line. Which candidates did the contradiction use? Can their success be tested? Is there a way to learn a successful candidate before appealing to a general logical principle?

For a proposition P write its double negation as the assertion that a refutation of P yields a contradiction. A proof of P always gives such evidence. In intuitionistic reasoning the converse is a separate property. We first treat stable propositions, then use a bounded search to obtain the stability required for one particular existential assertion.

Definition 9.1. A proposition is stable under double negation if its double negation implies the proposition itself.

Lemma 9.2. Every decidable proposition is stable. A negation is stable without any decision procedure. If every member of a family is stable, the universal assertion over that family is stable as well.

Proof. Decide the proposition. The positive case is settled, while the negative case contradicts double negation. Next suppose we cannot refute a negation. Given evidence for the original assertion we could refute that negation by applying it to the evidence. This would be a contradiction. Finally, fix an arbitrary index in the family. A refutation at that one index would refute the universal assertion. Double negation of the latter therefore gives double negation at the chosen index. Use stability there.

Lean allows classical arguments, but the following terms make the distinctions visible. Only the first lemma receives an explicit decision operation. In particular the argument for universal quantification does not attempt to enumerate the indices.
-/

def StableProp (P : Prop) : Prop := (¬ ¬ P) → P

theorem stable_if_decided (P : Prop) [Decidable P] : StableProp P := by
  intro nn
  by_cases h : P
  · exact h
  · exact (nn h).elim

theorem stable_not (P : Prop) : StableProp (¬ P) :=
  fun nn p => nn (fun np => np p)

theorem stable_all {X : Type} (P : X → Prop)
    (h : ∀ x, StableProp (P x)) : StableProp (∀ x, P x) :=
  fun nn x => h x (fun fail => nn (fun all => fail (all x)))

/-!
### An interpreter for a finite disjunction

Suppose a proof rules out the failure of every candidate up to B. We do not need an argument deciding an unbounded existential statement. We need a test on individual candidates and B as data. The following search returns a natural number even on unsuccessful inputs. It tries the largest candidate first, so on a successful input it returns the greatest witness. On a failure it returns zero. Distinguishing a real zero from this default requires looking at the test once more.

Definition 9.3. The descending search at bound zero returns zero. At a successor bound it returns the bound if the test there is true and otherwise continues at its predecessor.

Proposition 9.4. Its return value is within the bound. Whenever a candidate i at most the bound passes, the return value passes and is at least i.

Proof. The range assertion follows by induction since a recursive call has smaller bound. For the success assertion, at zero the supplied candidate must be zero. At a positive bound successful inspection of the last candidate settles both requirements. Otherwise i cannot be the last candidate. It belongs to the smaller search interval, so induction applies.

The second assertion deliberately keeps i in the conclusion. From a proof only of success one cannot infer that the procedure favors the latest available witness. This extra order property costs a single inequality in the induction.
-/

def scan (test : Nat → Bool) : Nat → Nat
  | 0 => 0
  | b+1 => if test (b+1) then b+1 else scan test b

theorem scan_bound (p : Nat → Bool) (b : Nat) : scan p b ≤ b := by
  induction b with
  | zero => exact Nat.le_refl _
  | succ b ih =>
    rw [scan]
    split <;> omega

theorem scan_wins (p : Nat → Bool) (b i : Nat)
    (le : i ≤ b) (hit : p i = true) :
    p (scan p b) = true ∧ i ≤ scan p b := by
  induction b with
  | zero =>
    have e : i = 0 := by omega
    subst i
    exact ⟨hit, Nat.le_refl _⟩
  | succ b ih =>
    rw [scan]
    split
    · exact ⟨by assumption, le⟩
    · rename_i fail
      have ne : i ≠ b+1 := by
        intro e
        subst i
        exact fail hit
      exact ih (by omega)

/-!
Theorem 9.5. Suppose it is impossible that every candidate at most b fails the Boolean test. Then the descending search returns a passing candidate at most b.

Proof. The range is already known. If the returned bit were false, any passing input at most b would contradict Proposition 9.4. Thus every input in the range would fail, contrary to the assumption. Decidability of the returned bit converts this argument to evidence that the bit is true.

The program contains neither the negative premise nor a proof object. It requires only the test and the bound. In particular two completely different proofs of impossibility lead to the same answer from this program, provided that they justify the same two inputs.
-/

theorem mined_disjunction (p : Nat → Bool) (b : Nat)
    (no : ¬ ∀ i, i ≤ b → p i ≠ true) :
    scan p b ≤ b ∧ p (scan p b) = true := by
  refine ⟨scan_bound p b, stable_if_decided _ ?_⟩
  intro fail
  exact no (fun i le h => fail (scan_wins p b i le h).1)

/-!
### Choosing a search strategy

Exercise 9.6. For the Boolean test accepting zero and four only, compute the returns at bounds three and nine. Compare the first answer with the return at bound three for a test that always rejects. What auxiliary bit makes the result unambiguous?

Hint. The number zero is itself a legitimate witness. Pair the number with its test value.

Solution. Bound three gives zero and bound nine gives four. The rejecting test also returns zero at three. Reapplying the test to the selected number distinguishes success from failure. In general the extra bit is true precisely when some candidate within the bound passes, by Proposition 9.4 and the range assertion.
-/

def twoHits (i : Nat) : Bool := decide (i = 0 ∨ i = 4)

theorem scan_examples :
    scan twoHits 3 = 0 ∧ scan twoHits 9 = 4 ∧
    scan (fun _ => false) 3 = 0 ∧ twoHits 0 = true := by decide

theorem scan_verdict (p : Nat → Bool) (b : Nat) :
    p (scan p b) = true ↔ ∃ i, i ≤ b ∧ p i = true := by
  constructor
  · exact fun h => ⟨_, scan_bound p b, h⟩
  · rintro ⟨i, le, hit⟩
    exact (scan_wins p b i le hit).1

/-!
Exercise 9.7. Turn the bound of Theorem 2.2 into a second program for the falling record. This time search over test indices in descending order. Show that the result is the last quiet test among the first b plus one tests. Do not assume the record remains quiet after an earlier success.

Hint. The Boolean test should compare endpoints of the window at the candidate walk position.

Solution. For each index compute its walk position and compare the two readings. The endpoint lemma identifies success with quietness. Theorem 2.2 supplies a passing index at most b. Apply the success assertion for the scan, then use the endpoint lemma again at its return value. For any other quiet index at most b, use it as the supplied witness in the same assertion. This proves maximality without any persistence assumption.
-/

def isQuietAt (f g : Record) (a k : Nat) : Bool :=
  let n := walk g a k
  decide (f (n+g n) = f n)

theorem quiet_bit {f : Record} (h : Falling f)
    (g : Record) (a k : Nat) :
    isQuietAt f g a k = true ↔ Quiet f g (walk g a k) := by
  unfold isQuietAt
  simp only [decide_eq_true_eq, endpoints h]

theorem last_quiet {f : Record} (h : Falling f)
    (g : Record) (a b : Nat) (cap : f a ≤ b) :
    let k := scan (isQuietAt f g a) b
    k ≤ b ∧ Quiet f g (walk g a k) ∧
      ∀ j, j ≤ b → Quiet f g (walk g a j) → j ≤ k := by
  intro k
  obtain ⟨i, le, ok⟩ := budget h g b a cap
  have hit := (quiet_bit h g a i).mpr ok
  refine ⟨scan_bound _ _, (quiet_bit h g a k).mp
    (scan_wins _ b i le hit).1, ?_⟩
  intro j lj q
  exact (scan_wins _ b j lj ((quiet_bit h g a j).mpr q)).2

/-!
## 10. Majorants and the cost of feedback

### When pointwise domination fails

A reviewer promises never to request a duration larger than the number printed in a public table G at the same starting date. To provision a data file for b failed tests one might run the walk with the public table. A longer first jump seems to allow for everything a shorter jump can do. The difficulty is that it changes the address at which the table is consulted next.

Counterexample 10.1. There exist two pointwise ordered duration rules for which the smaller rule takes the walk farther in two steps.

Proof. Give the smaller rule duration one at zero, one hundred at one and zero elsewhere. The larger rule agrees at positive indices but gives two at zero. The first walk visits zero, one and one hundred and one. The second visits zero, two and two again. The skipped address contains the only large duration.

Figure 5. The longer first jump bypasses the exceptional table entry. The horizontal scale changes after position two. Numbers above the arrows show the durations used.
-/

def detour (b n : Nat) : Nat :=
  if n = 0 then b else if n = 1 then 100 else 0

theorem skipped_address :
    (∀ n, detour 1 n ≤ detour 2 n) ∧
      walk (detour 1) 0 2 = 101 ∧ walk (detour 2) 0 2 = 2 := by
  refine ⟨?_, rfl, rfl⟩
  intro n
  unfold detour
  split <;> omega

/-!
### Enlarging both the argument and the answer

Definition 10.2. A monotone majorant G for g is nondecreasing and satisfies g(i) at most G(j) whenever i is at most j. Define the envelope of g at n to be the largest value of g on the first n plus one arguments.

At type zero, which here means natural numbers, the order used in majorization is the familiar numerical order. At a function type the input itself may be replaced by a majorant. This is why we require comparison across different arguments. Strong majorization at higher types also controls how the proposed majorant behaves on ordered inputs. We use only the explicit low-type clauses needed below.

Lemma 10.3. The envelope is a monotone majorant. Every monotone majorant dominates it pointwise.

Proof. The recursion starts with g at zero. At each next index the maximum retains the whole preceding bound and includes the value at the new index. Thus for i at most j, g(i) is below the envelope at j, by induction on j. To prove minimality compare against any common bound on the finite prefix. Both constituents of each maximum are below that bound. Apply this argument with the proposed majorant at the final index. It also proves the monotonicity of the envelope by taking a longer prefix as the source of the bound.

The operative difference from an arbitrary coarse bound is minimality. At a particular j the envelope throws away no information needed to dominate all earlier queries. There can still be slack because a single walk may never visit most of those addresses.
-/

def Nondecreasing (g : Record) : Prop := ∀ i j, i ≤ j → g i ≤ g j

def Major (g G : Record) : Prop :=
  Nondecreasing G ∧ ∀ i j, i ≤ j → g i ≤ G j

def envelope (g : Record) : Record
  | 0 => g 0
  | n+1 => max (envelope g n) (g (n+1))

theorem prefix_in (g : Record) (i n : Nat) (h : i ≤ n) :
    g i ≤ envelope g n := by
  induction n with
  | zero =>
    have e : i = 0 := by omega
    subst i
    exact Nat.le_refl _
  | succ n ih =>
    rw [envelope]
    by_cases e : i = n+1
    · rw [e]
      exact Nat.le_max_right _ _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

theorem prefix_out (g : Record) (n b : Nat)
    (h : ∀ i, i ≤ n → g i ≤ b) : envelope g n ≤ b := by
  induction n with
  | zero => exact h 0 (Nat.le_refl _)
  | succ n ih =>
    rw [envelope]
    have a := ih (fun i hi => h i (by omega))
    have c := h (n+1) (Nat.le_refl _)
    omega

theorem envelope_major (g : Record) : Major g (envelope g) := by
  refine ⟨?_, prefix_in g⟩
  intro i j h
  exact prefix_out g i _ (fun k le => prefix_in g k j (by omega))

theorem envelope_least {g G : Record} (h : Major g G) (n : Nat) :
    envelope g n ≤ G n :=
  prefix_out g n _ (fun i hi => h.2 i n hi)

/-!
### A bound for an adaptive address

Theorem 10.4. If G majorizes g, the walk for g started at a and run for i steps ends no later than the walk for G started at A and run for j steps, whenever a is at most A and i is at most j.

Proof. First compare the walks after the same number of steps. The initial comparison is given. If the positions are ordered, the cross-argument inequality bounds the duration at the first position by the public duration at the second position. Add the inequalities for positions and durations. After this induction, extend the public walk alone from i steps to j steps using Lemma 2.5.

A higher-type view treats the walk as a functional that takes an entire table, an initial position and a step count. The same recursion on majorized inputs bounds the output. The additional monotonicity required of the majorizing functional follows by applying the comparison to ordered majorant inputs.
-/

theorem walk_major {g G : Record} (h : Major g G)
    {a A i j : Nat} (start : a ≤ A) (steps : i ≤ j) :
    walk g a i ≤ walk G A j := by
  have same : ∀ k, walk g a k ≤ walk G A k := by
    intro k
    induction k with
    | zero => exact start
    | succ k ih =>
      rw [walk, walk]
      exact Nat.add_le_add ih (h.2 _ _ ih)
  exact Nat.le_trans (same i) (walk_mono G A i j steps)

/-!
Exercise 10.5. Find the envelope of the larger table of Counterexample 10.1 and compute the new upper bound on the two-step positions of both walks. How much slack does the larger table itself incur?

Hint. Reaching address two no longer loses the value stored at address one.

Solution. The envelope starts at two and stays at one hundred from address one onward. Its first jump lands at two and its second at one hundred and two. The two actual two-step positions are one hundred and one and two. The walk originally used as an upper bound is now overestimated by one hundred.
-/

theorem detour_envelope (n : Nat) :
    envelope (detour 2) (n+1) = 100 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [envelope, ih]
    have h : detour 2 (n+1+1) = 0 := by
      unfold detour
      simp
    rw [h]
    rfl

theorem repaired_bound :
    envelope (detour 2) 0 = 2 ∧
    walk (envelope (detour 2)) 0 2 = 102 ∧
    walk (envelope (detour 2)) 0 2 - walk (detour 2) 0 2 = 100 :=
  ⟨rfl, rfl, rfl⟩

/-!
Exercise 10.6. Show that taking an envelope twice has the same pointwise result as taking it once. Give a necessary and sufficient condition for a table already to equal its envelope.

Hint. Use prefix minimality for one inequality and the last member of the prefix for the other.

Solution. Any nondecreasing table majorizes itself. Minimality puts its envelope below it, and inclusion of the last member gives the reverse inequality. Apply the result to an envelope, which is nondecreasing. Conversely, replacing a table by its equal envelope transfers monotonicity to the table.
-/

theorem fixed_envelope (g : Record) :
    (∀ n, envelope g n = g n) ↔ Nondecreasing g := by
  constructor
  · intro eq i j le
    have h := prefix_in g i j le
    rw [eq] at h
    exact h
  · intro mono n
    exact Nat.le_antisymm (envelope_least (g := g) (G := g)
      ⟨mono, mono⟩ n) (prefix_in g n n (Nat.le_refl _))

theorem twice_envelope (g : Record) (n : Nat) :
    envelope (envelope g) n = envelope g n :=
  (fixed_envelope _).mpr (envelope_major g).1 n

/-!
## 11. Sharpness beyond a unit clock

### Finding the adversary’s schedule

A universal upper bound becomes more useful when we know what can force it. Take unit durations and a falling record beginning at b. The staircase of Chapter 3 can force b failures. What happens if the duration itself changes with the candidate? Waiting longer may cover many possible drops in one comparison. An adversary who knows the duration rule can move the drops.

Fix a start a, a budget b and a rule g. Write t(k) for the kth position of the walk. To force a failure at t(k) one can put a drop immediately after t(k). The next challenge should be different from this one. Thus a necessary proviso is that the first b durations along the walk be positive. No positivity is needed at the final test.

The construction is easiest to verify recursively. Given a positive budget place one unit of height on the entire initial segment through a. Add the record designed for the next starting point with one less unit available. Before the first drop the future record still contains its full stock of changes. At the next start our single extra unit has disappeared.

Definition 11.1. The adversarial record for zero budget is the zero function. At budget b plus one it is the sum of the delayed drop through a and the adversarial record of budget b beginning at a plus g(a).
-/

def adversary (g : Record) (a : Nat) : Nat → Record
  | 0 => fun _ => 0
  | b+1 => fun i =>
      delay a i + adversary g (a+g a) b i

def PositiveRun (g : Record) (a b : Nat) : Prop :=
  ∀ k, k < b → 0 < g (walk g a k)

/-!
Lemma 11.2. The adversarial record is falling, and every reading up to and including the start equals its budget.

Proof. Both assertions are immediate for the empty sum. At a successor, add the order inequalities for the first delayed record and the recursively constructed remainder. At an index at most a the first contribution is one. The second record begins at a date at least a, so its entire budget is still present by induction. The induction used here is independent of positivity. Even a clock that never advances gives a legitimate falling record.
-/

theorem opponent_falls (g : Record) (a b : Nat) :
    Falling (adversary g a b) := by
  induction b generalizing a with
  | zero => exact fun _ _ _ => Nat.le_refl _
  | succ b ih =>
    intro i j h
    exact Nat.add_le_add ((movable a).1 i j h)
      (ih (a+g a) i j h)

theorem full_stock (g : Record) (a b i : Nat) (h : i ≤ a) :
    adversary g a b i = b := by
  induction b generalizing a with
  | zero => rfl
  | succ b ih =>
    simp only [adversary, ih (a+g a) (by omega)]
    have e : delay a i = 1 := by simp [delay,h]
    omega

/-!
### Reading the stock at every address

Lemma 11.3. If the first b durations on the walk are positive, the reading at position k is b minus k for every k at most b.

Proof. Induct on b with arbitrary starting point. The zero case is constant. In the successor case the initial reading follows from Lemma 11.2. At a later test with index k plus one, shift to the restarted walk. The positivity assumption shifts to the first b tests there. The new start exceeds the old start, so every point on that restarted walk has already lost the first contribution. The remainder contributes b minus k by induction. This equals the required difference.

A subtle point is that a delay placed at a date has value one at that date. If the duration had been zero the first restarted position would still be a and the extra contribution would remain. That is the only place where strict advance is required.
-/

theorem rest_positive {g : Record} {a b : Nat}
    (h : PositiveRun g a (b+1)) : PositiveRun g (a+g a) b := by
  intro k hk
  rw [walk_restart]
  exact h (k+1) (by omega)

theorem stock_at_test (g : Record) (a b k : Nat)
    (pos : PositiveRun g a b) (hk : k ≤ b) :
    adversary g a b (walk g a k) = b-k := by
  induction b generalizing a k with
  | zero => simp [adversary]
  | succ b ih =>
    cases k with
    | zero => exact full_stock g a (b+1) a (Nat.le_refl _)
    | succ k =>
      have initial : 0 < g a := pos 0 (by omega)
      have le : a+g a ≤ walk g (a+g a) k :=
        walk_mono g (a+g a) 0 k (Nat.zero_le _)
      have gone : delay a (walk g (a+g a) k) = 0 := by
        unfold delay
        split <;> omega
      rw [← walk_restart]
      simp only [adversary, gone,
        ih _ k (rest_positive pos) (by omega)]
      omega

/-!
Theorem 11.4. Under the same positivity hypothesis, every test of index strictly below b fails on the adversarial record and test b succeeds. Thus b is the best uniform bound on the first successful walk index for the specified duration rule.

Proof. At an earlier test the two endpoint readings are consecutive decreasing natural numbers by Lemma 11.3. The endpoint criterion excludes success. At test b the reading is zero, so fallingness forces zero throughout the remaining tail. The upper bound for all records is Theorem 2.2. A single record attaining the bound establishes optimality.

The qualification about walk indices is essential. A different strategy might question the instrument at dates lying strictly inside one of our chosen windows. This theorem alone gives no lower bound against such strategies.
-/

theorem worst_case (g : Record) (a b : Nat) (pos : PositiveRun g a b) :
    let f := adversary g a b
    (∀ k, k < b → ¬ Quiet f g (walk g a k)) ∧
    Quiet f g (walk g a b) := by
  intro f
  have fall : Falling f := opponent_falls g a b
  constructor
  · intro k hk q
    have e : f (walk g a (k+1)) = f (walk g a k) :=
      (endpoints fall _ _).mp q
    unfold f at e
    rw [stock_at_test g a b (k+1) pos (by omega),
      stock_at_test g a b k pos (by omega)] at e
    omega
  · intro i lo _
    have z : f (walk g a b) = 0 := by
      unfold f
      rw [stock_at_test g a b b pos (Nat.le_refl _)]
      omega
    have e := fall _ i lo
    omega

/-!
### Designing a worst-case trace

Figure 6. Four delayed drops are attached to the successive starts zero, one, three and seven. The walk reaches fifteen before the first successful comparison, even though the stock has been empty since day eight.

Exercise 11.5. For the growing duration rule derive an exact formula for the walk from zero. Use it to compute the sharp walk position for a budget of four and compare it with the earliest date at which the adversarial record is permanently zero.

Hint. Add one to the new and old positions before looking for a recurrence. The last drop occurs immediately after the fourth starting date.

Solution. If the current position is t, the next is twice t plus one. Adding one gives twice the old augmented position. The augmented initial position is one, so after k steps it is two to the power k. Test four therefore starts at fifteen. The last delay ends at seven. The value at seven is one and the value at eight is zero. Fallingness excludes an earlier permanent zero and makes eight permanent. This is a lower bound for a particular search path, not a prediction of the last drop from the initial height alone.
-/

theorem growing_walk (k : Nat) : walk growing 0 k + 1 = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [walk, Nat.pow_succ]
    unfold growing at *
    omega

theorem final_drop :
    let f := adversary growing 0 4
    walk growing 0 4 = 15 ∧ f 7 = 1 ∧
    (∀ i, i < 8 → 0 < f i) ∧ ∀ i, 8 ≤ i → f i = 0 := by
  intro f
  have fall : Falling f := opponent_falls _ _ _
  have one : f 7 = 1 := rfl
  have zero : f 8 = 0 := rfl
  refine ⟨rfl, one, ?_, ?_⟩
  · intro i h
    have a := fall i 7 (by omega)
    omega
  · intro i h
    have a := fall 8 i h
    omega

/-!
Exercise 11.6. Suppose the duration at test j is zero. Show that the sharp bound on the first successful index can never exceed j, regardless of the budget. If all earlier durations are positive and b is at least j, prove sharpness at j among records with initial reading at most b.

Hint. Use an adversary with only j units of stock.

Solution. The window at j is a singleton and therefore quiet for every record. Construct the adversarial record for j tests. Its initial reading is j by Lemma 11.2 and is within the permitted bound. Theorem 11.4 excludes every earlier test. Neither argument requires any information about the rule after the stalled position.
-/

theorem stopped_walk (g : Record) (a b j : Nat) (le : j ≤ b)
    (pos : PositiveRun g a j) (stop : g (walk g a j) = 0) :
    (∀ f, Quiet f g (walk g a j)) ∧
    ∃ f, Falling f ∧ f a ≤ b ∧ ∀ k, k < j → ¬ Quiet f g (walk g a k) := by
  refine ⟨fun f => (zero_duration f g _ stop).1,
    adversary g a j, opponent_falls _ _ _, ?_,
    (worst_case g a j pos).1⟩
  rw [full_stock _ _ _ _ (Nat.le_refl _)]
  exact le

/-!
## 12. How much of the input was used?

### Asking the archive for a finite file

The search on an infinite record poses an engineering question. Imagine a preprocessing service that must download a finite file before going offline. It knows the initial date, the fuel and the duration rule. It cannot ask the archive for another sample after seeing the first measurement. Which part of the record should it request?

A safe answer is the entire prefix through the last possible return date. We will prove something stronger. Only positions of the walk need be included, and on a particular execution one can stop at the last position actually visited. This last fact is an example of a local modulus of dependence. The set of queries may itself depend on the answers.

Definition 12.1. Two records agree through h if they take the same values on all dates from zero through h. They agree on a walk through index b if they agree at every position visited at the first b plus one indices of that walk.

A prefix condition uses consecutive dates. A walk condition uses a conveniently described finite set which can be very sparse. These should be kept distinct from a bound on running time in a machine model. A single operation on an enormous integer might itself be expensive.
-/

def PrefixAgree (f u : Record) (h : Nat) : Prop :=
  ∀ i, i ≤ h → f i = u i

def WalkAgree (f u g : Record) (a b : Nat) : Prop :=
  ∀ k, k ≤ b → f (walk g a k) = u (walk g a k)

theorem prefix_walk {f u : Record} (g : Record) (a b : Nat)
    (h : PrefixAgree f u (walk g a b)) : WalkAgree f u g a b :=
  fun k le => h _ (walk_mono g a k b le)

theorem shift_log {f u g : Record} {a b : Nat}
    (h : WalkAgree f u g a (b+1)) : WalkAgree f u g (a+g a) b := by
  intro k hk
  rw [walk_restart]
  exact h (k+1) (by omega)

/-!
### A theorem about the program itself

Theorem 12.2. If two records agree on the walk through the fuel index, the search returns the same date on both. It also makes the same number of failed comparisons. The records need not be falling.

Proof. With zero fuel both outputs are fixed. At a positive fuel level the records agree at indices zero and one of the current walk. The first comparison therefore gives the same verdict. Success leaves identical outputs. On failure the two calls start again at the same right endpoint, with equal reduced fuel. The remaining records still agree along the shorter walk, by shifting each requested index up by one. Apply induction and increment both counts.

The two functions being compared accept whole infinite records as arguments. The theorem says that replacing one of those arguments outside the listed queries cannot be detected by either output. It gives an information bound even when no conclusion about quietness is justified.
-/

theorem same_execution (f u g : Record) (a b : Nat)
    (h : WalkAgree f u g a b) :
    locate f g a b = locate u g a b ∧
    failures f g a b = failures u g a b := by
  induction b generalizing a with
  | zero => exact ⟨rfl, rfl⟩
  | succ b ih =>
    have l : f a = u a := h 0 (by omega)
    have r : f (a+g a) = u (a+g a) := h 1 (by omega)
    obtain ⟨eq, count⟩ := ih _ (shift_log h)
    rw [locate, locate, failures, failures, l, r, eq, count]
    exact ⟨rfl, rfl⟩

/-!
Lemma 12.3. Every returned date is at least the starting date. In particular, for a positive fuel call, the right endpoint of its first comparison is no greater than the right endpoint of the final returned window.

Proof. By Proposition 3.4 the returned date is a position of the walk, so it lies above the start. For the second assertion consider the first branch. On success the endpoints coincide. On failure the right endpoint of the first comparison becomes the next starting date. The first assertion bounds that date by the final start, which in turn cannot exceed its own right endpoint. Monotonicity of the duration rule is unnecessary.
-/

theorem starts_later (f g : Record) (a b : Nat) :
    a ≤ locate f g a b := by
  rw [(measured f g a b).2]
  exact walk_mono g a 0 _ (Nat.zero_le _)

def reach (g : Record) (n : Nat) : Nat := n+g n

theorem first_inside (f g : Record) (a b : Nat) :
    a+g a ≤ reach g (locate f g a (b+1)) := by
  rw [locate]
  split
  · exact Nat.le_refl _
  · have le := starts_later f g (a+g a) b
    unfold reach
    omega

/-!
### A smaller certificate for a particular run

Theorem 12.4. Fix the first record f. The prefix through the right endpoint of its returned window suffices to determine the return date of the search for any other record using the same parameters.

Proof. Induct on fuel. The zero-fuel case reads nothing. For a positive call, Lemma 12.3 puts both initial observations within the specified prefix. Thus the second run makes the same branch decision as the first. On failure the prefix needed for the recursive invocation is precisely the one supplied, since the initial call returns the recursive answer. The induction hypothesis now equates the two recursive results.

A point often missed on first reading is that the prefix is computed from f only. One does not have to know the return date for the replacement record in order to verify the premise. The asymmetry gives this theorem its practical use when caching a previously certified computation.
-/

theorem observed_prefix (f u g : Record) (a b : Nat)
    (h : PrefixAgree f u (reach g (locate f g a b))) :
    locate f g a b = locate u g a b := by
  induction b generalizing a with
  | zero => rfl
  | succ b ih =>
    have e := first_inside f g a b
    have l := h a (by omega)
    have r := h (a+g a) e
    by_cases hit : f (a+g a) = f a
    · have good : u (a+g a) = u a := r.symm.trans (hit.trans l)
      rw [locate, locate, ite_eq_left hit, ite_eq_left good]
    · have miss : u (a+g a) ≠ u a :=
        fun q => hit (r.trans (q.trans l.symm))
      rw [locate, ite_eq_right hit] at h
      rw [locate, locate, ite_eq_right hit, ite_eq_right miss]
      exact ih _ h

/-!
Exercise 12.5. Can the prefix in Theorem 12.4 always be shortened to end at the returned start itself? Use two falling inputs and sufficient fuel.

Hint. Arrange success of the first input at the very first comparison.

Solution. Take the constant one record and the record dropping after zero. For unit duration and fuel one the constant input returns zero. Both records agree through zero. On the dropping input the first comparison fails and the program advances to one. The missing query is precisely the right endpoint of the successful window of the first record.
-/

theorem start_is_short :
    let f : Record := fun _ => 1
    let g : Record := fun _ => 1
    Falling f ∧ Falling (delay 0) ∧
      PrefixAgree f (delay 0) (locate f g 0 1) ∧
      locate f g 0 1 = 0 ∧ locate (delay 0) g 0 1 = 1 := by
  intro f g
  refine ⟨fun _ _ _ => Nat.le_refl _, (movable 0).1, ?_, rfl, rfl⟩
  intro i h
  change i ≤ 0 at h
  have e : i = 0 := by omega
  subst i
  rfl

/-!
Exercise 12.6. Call an estimator local at the constant one record if some prefix of that record determines the estimator’s output. Show that no such estimator can give a permanent date for every falling record starting at one.

Hint. The proposed date may lie outside the prefix. Put the drop beyond both the prefix and the proposed date.

Solution. Let h be a horizon of dependence and n the estimator’s answer on the constant record. Delay the single drop through the larger of h and n. The estimator sees an indistinguishable prefix and must again return n. At n the reading is still one. The date immediately after the chosen maximum has reading zero, contradicting permanence. The argument never assumes a common horizon of dependence for all records.
-/

def LocalAtOne (E : Record → Nat) : Prop :=
  ∃ h, ∀ f, PrefixAgree (fun _ => 1) f h →
    E f = E (fun _ => 1)

theorem estimator_obstruction (E : Record → Nat) (locality : LocalAtOne E) :
    ∃ f, Falling f ∧ f 0 = 1 ∧ ¬ Permanent f (E f) := by
  obtain ⟨h, same⟩ := locality
  let n := E (fun _ => 1)
  let b := max h n
  have left : h ≤ b := Nat.le_max_left _ _
  have right : n ≤ b := Nat.le_max_right _ _
  have key : E (delay b) = n := by
    apply same
    intro i hi
    simp [delay, show i ≤ b by omega]
  obtain ⟨fall, init, _⟩ := movable b
  refine ⟨delay b, fall, init, ?_⟩
  rw [key]
  intro p
  have e := p (b+1) (by omega)
  simp [delay, right] at e

/-!
## 13. Counting fluctuations instead of steps

### Why a potential can be too expensive

Consider an oscillating signal. The value at an earlier endpoint may equal the value at the later one because the signal completed a full excursion. The endpoint test of Chapter 2 is then unreliable. Instead suppose we have an estimate on the number of successive disjoint intervals in which the signal can make an excursion of a prescribed size. The estimate could come from an argument about variation, from a geometric inequality or from counting switches.

A fluctuation is best represented for now by a predicate Bad(a,b). In an application it can mean that there are two points between a and b with distance exceeding the desired tolerance. The count concerns intervals, independently of the work required to recognize a bad interval. Separating these issues allows us to derive a metastability bound even for inputs on which a comparison is hard to decide exactly.

Definition 13.1. A chain of length k starting no earlier than a consists of k bad intervals. Each left endpoint is at least the previous right endpoint and each interval has ordered endpoints. The empty chain is permitted. A cap b rules out a chain of length b plus one starting anywhere at or after zero.

Allowing a shared endpoint makes the definition match the original walk. A source that controls only strictly separated intervals needs a small adjustment. We will do that adjustment explicitly.
-/

abbrev Event := Nat → Nat → Prop

def Chain (B : Event) (a : Nat) : Nat → Prop
  | 0 => True
  | k+1 => ∃ i j, a ≤ i ∧ i ≤ j ∧ B i j ∧ Chain B j k

def Cap (B : Event) (b : Nat) : Prop := ¬ Chain B 0 (b+1)

theorem start_earlier {B : Event} {a d k : Nat}
    (le : a ≤ d) (h : Chain B d k) : Chain B a k := by
  cases k with
  | zero => trivial
  | succ k =>
    obtain ⟨i, j, hi, ij, bad, rest⟩ := h
    exact ⟨i, j, Nat.le_trans le hi, ij, bad, rest⟩

/-!
### A short extraction from a negative theorem

Lemma 13.2. If the first k tests of a walk are bad then they supply a chain of length k starting at the initial position.

Proof. With no tests take the empty chain. Otherwise use the first window as its head. Its right endpoint is the initial date of the restarted walk. The assumption about the remaining tests shifts along that walk by the restart identity. Apply induction there and attach the first interval.

Theorem 13.3. Given a cap b, every walk has a test of index at most b whose interval is not bad. Its starting date is at most the position of the walk after b steps.

Proof. If no such index existed, each of the first b plus one windows would be bad. The lemma would give a forbidden chain starting at the initial date and hence also a chain starting no earlier than zero. Once an index exists, the numerical inequality follows by monotonicity.

The proof is a finite contradiction. It does not inspect the structure of a bad event or even assume that it is upward closed under enlarging the interval. For an executable search supply a Boolean test and apply Chapter 9 to the finite disjunction.
-/

theorem chain_from_walk (B : Event) (g : Record) (a k : Nat)
    (allBad : ∀ t, t < k →
      B (walk g a t) (reach g (walk g a t))) : Chain B a k := by
  induction k generalizing a with
  | zero => trivial
  | succ k ih =>
    refine ⟨a, a+g a, Nat.le_refl _, by omega,
      allBad 0 (by omega), ih (a+g a) ?_⟩
    intro t ht
    rw [walk_restart]
    exact allBad (t+1) (by omega)

theorem from_cap {B : Event} {b : Nat} (cap : Cap B b)
    (g : Record) (a : Nat) :
    ∃ k, k ≤ b ∧ walk g a k ≤ walk g a b ∧
      ¬ B (walk g a k) (reach g (walk g a k)) := by
  apply Classical.byContradiction
  intro no
  apply cap
  apply start_earlier (Nat.zero_le a)
  apply chain_from_walk B g
  intro k hk
  apply Classical.byContradiction
  intro ok
  have le : k ≤ b := by omega
  exact no ⟨k, le, walk_mono g a k b le, ok⟩

/-!
### Charging a chain to a quantity that falls

Proposition 13.4. Suppose a potential P falls throughout time and strictly decreases across each ordered bad interval. Every chain of length k after date a consumes at least k units of P(a). In particular P(0) is a cap.

Proof. Induct on the chain length. The empty case costs zero. If the first interval runs from i to j, the remainder costs at most P(j) by induction. Strict decrease gives at least one additional unit between i and j. The potential at a is at least P(i), so it covers both costs. This last comparison is often omitted. A chain can skip dates, and an uncontrolled rise in a gap could pay repeatedly for the same drop.

Figure 7. Two bad intervals are separated by a gap. The first ends with three units left and the second starts with two. The unused unit in the gap cannot finance another failure.
-/

theorem chain_charge (B : Event) (P : Record) (down : Falling P)
    (pay : ∀ i j, i ≤ j → B i j → P j < P i)
    (a k : Nat) (chain : Chain B a k) : k ≤ P a := by
  induction k generalizing a with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    obtain ⟨i, j, hi, ij, bad, rest⟩ := chain
    have left := down a i hi
    have spent := pay i j ij bad
    have next := ih j rest
    omega

theorem potential_cap (B : Event) (P : Record) (down : Falling P)
    (pay : ∀ i j, i ≤ j → B i j → P j < P i) :
    Cap B (P 0) := by
  intro h
  have le := chain_charge B P down pay 0 _ h
  omega

/-!
Exercise 13.5. Replace the chain rule by the requirement that each next start be strictly after the last endpoint. Given a cap under this convention, obtain a bound with a modified walk. Identify exactly the extra time spent per failure.

Hint. Keep the requested window unchanged but begin the next test one date later.

Solution. Use the duration g(n) plus one to advance the walk, but test the interval ending at n plus g(n). A failure now occupies the enlarged interval in the chain calculation. Define a transformed event on endpoints i and j to assert that j is larger than i and the original event holds from i through j minus one. Chains of transformed events are precisely the strictly separated chains when the latter store the first allowed restart time. Apply Theorem 13.3 to this transformed event. The new step adds exactly one to the current requested duration. The total date difference between two adaptive walks need not be the number of steps.
-/

def Spaced (B : Event) (a : Nat) : Nat → Prop
  | 0 => True
  | k+1 => ∃ i j, a ≤ i ∧ i ≤ j ∧ B i j ∧ Spaced B (j+1) k

def pad (B : Event) : Event := fun i j => i < j ∧ B i (j-1)

theorem pad_chain (B : Event) (a k : Nat) :
    Chain (pad B) a k ↔ Spaced B a k := by
  induction k generalizing a with
  | zero => exact Iff.rfl
  | succ k ih =>
    constructor
    · rintro ⟨i, j, hi, _, ⟨lt, event⟩, tail⟩
      refine ⟨i, j-1, hi, by omega, event, ?_⟩
      rw [show j-1+1 = j by omega]
      exact (ih j).mp tail
    · rintro ⟨i, j, hi, ij, bad, tail⟩
      exact ⟨i, j+1, hi, by omega, ⟨by omega, bad⟩,
        (ih (j+1)).mpr tail⟩

theorem spaced_bound (B : Event) (b : Nat)
    (cap : ¬ Spaced B 0 (b+1)) (g : Record) (a : Nat) :
    let u := fun n => g n + 1
    ∃ n, n ≤ walk u a b ∧ ¬ B n (reach g n) := by
  intro u
  have c : Cap (pad B) b := fun h => cap ((pad_chain B 0 _).mp h)
  obtain ⟨k, _, le, good⟩ := from_cap c u a
  refine ⟨_, le, ?_⟩
  intro bad
  have eq : reach u (walk u a k) = reach g (walk u a k)+1 := by
    unfold reach u
    omega
  apply good
  rw [eq]
  exact ⟨by unfold reach; omega, by simpa only [Nat.add_sub_cancel] using bad⟩

/-!
Exercise 13.6. Can the shared-endpoint convention give a cap to an event that holds on a singleton interval? Give a proof for every proposed finite cap.

Hint. The same singleton can follow itself.

Solution. A bad interval from t to t may be concatenated with any chain starting at t. Induction beginning with the empty chain provides every finite length there. Moving the initial lower bound to zero yields the contradiction. Consequently a cap automatically rules out bad zero-duration requests.
-/

theorem singleton_disaster (B : Event) (t : Nat) (bad : B t t)
    (b : Nat) : ¬ Cap B b := by
  have many : ∀ k, Chain B t k := by
    intro k
    induction k with
    | zero => trivial
    | succ k ih =>
      exact ⟨t, t, Nat.le_refl _, Nat.le_refl _, bad, ih⟩
  exact fun c => c (start_earlier (Nat.zero_le _) (many (b+1)))

/-!
## 14. Paying for upward errors

### Moving a term to the other side

An iteration in exact arithmetic may decrease a quantity at every step. With approximate data, each step can be worse by an error. For a simple experiment suppose the measured loss begins at five. It climbs to seven, drops to four, climbs to five, then reaches two. There are two rises. The largest has size two. Which number should enter a proof of stability?

Let the remaining allowance for upward errors start at three and decline through one, one, zero, zero. Add the two columns. The successive totals are eight, eight, five, five, two. The allowance can overestimate the actual error. It must fall by at least the cost of a rise when one occurs. A fresh grant of two at every step would completely change the question.

Definition 14.1. A reserve r for a record x is falling and satisfies the one step balance x(i+1) + r(i+1) ≤ x(i) + r(i). Balances are checked locally. Define the compensated record by pointwise addition.

Lemma 14.2. The compensated record falls on arbitrary intervals. A strict net drop in x forces a strict drop in the compensated record.

Proof. Keep the left endpoint fixed and induct on the right one. An interval ending at its own left endpoint needs no balance condition. Otherwise compose the last balance with the preceding comparison. For strictness use the separate inequality on the reserves. Merely knowing the sum falls would allow the reserve to increase when x drops.
-/

def Reserve (x r : Record) : Prop := Falling r ∧
  ∀ i, x (i+1) + r (i+1) ≤ x i + r i

def paid (x r : Record) : Record := fun i => x i + r i

theorem local_global (u : Record) (h : ∀ i, u (i+1) ≤ u i) :
    Falling u := by
  intro i j le
  induction j with
  | zero =>
    have e : i = 0 := by omega
    rw [e]
    exact Nat.le_refl _
  | succ j ih =>
    by_cases a : i = j+1
    · rw [a]
      exact Nat.le_refl _
    · exact Nat.le_trans (h j) (ih (by omega))

theorem paid_falls {x r : Record} (h : Reserve x r) :
    Falling (paid x r) := local_global _ h.2

theorem net_strict {x r : Record} (h : Reserve x r)
    {i j : Nat} (le : i ≤ j) (drop : x j < x i) :
    paid x r j < paid x r i :=
  Nat.add_lt_add_of_lt_of_le drop (h.1 i j le)

/-!
### Detecting an excursion with equal endpoints

A net decrease is an easy event to count. It misses a trip from four to five and back to four. Our target is stronger. We want the uncorrected record to be constant throughout a requested interval.

Theorem 14.3. If r is a reserve for x, put P(i) = x(i) + 2r(i). A change in either direction between i and j forces P(j) < P(i). Consequently any event recording a departure from the left value anywhere in a closed interval has cap x(0) + 2r(0).

Proof. Write P as the sum of the compensated record and one more copy of the reserve. Both terms fall. Equality at the ends implies equality of each term. Cancel the equal reserves from the compensated readings to recover equality of x. For an interior departure, first obtain a strict comparison at the point of departure. The potential cannot recover before the interval ends. Apply the potential lemma of Chapter 13.

The extra copy prices an upward move even when the compensated record stays exactly level. Its coefficient is dictated by our demand for exact constancy in both directions.
-/

def stock (x r : Record) : Record := fun i => paid x r i + r i

def Excursion (x : Record) : Event :=
  fun i j => ∃ t, i ≤ t ∧ t ≤ j ∧ x t ≠ x i

theorem stock_falls {x r : Record} (h : Reserve x r) :
    Falling (stock x r) := by
  intro i j le
  exact Nat.add_le_add (paid_falls h i j le) (h.1 i j le)

theorem price_change {x r : Record} (h : Reserve x r)
    (i j : Nat) (le : i ≤ j) (ne : x j ≠ x i) :
    stock x r j < stock x r i := by
  have a := paid_falls h i j le
  have b := h.1 i j le
  unfold stock paid at *
  omega

theorem excursion_cap {x r : Record} (h : Reserve x r) :
    Cap (Excursion x) (stock x r 0) := by
  apply potential_cap _ _ (stock_falls h)
  rintro i j _ ⟨t, l, u, ne⟩
  exact Nat.lt_of_le_of_lt (stock_falls h t j u)
    (price_change h i t l ne)

/-!
### The actual data of a bound

Corollary 14.4. Starting at a, a quiet interval begins by test number x(0) + 2r(0) on the walk for g.

Proof. Apply the cap to the excursion event. On a successful window any unequal observation supplies the missing excursion and contradicts success. No decision procedure for the reserve is used to evaluate the bound once its initial estimate is supplied.
-/

theorem noise_bound {x r : Record} (h : Reserve x r)
    (g : Record) (a : Nat) :
    ∃ n, n ≤ walk g a (x 0 + 2*r 0) ∧ Quiet x g n := by
  obtain ⟨_, _, le, no⟩ := from_cap (excursion_cap h) g a
  rw [show stock x r 0 = x 0 + 2*r 0 by unfold stock paid; omega] at le
  refine ⟨_, le, ?_⟩
  intro t l u
  apply Classical.byContradiction
  exact fun ne => no ⟨t, l, u, ne⟩

/-!
Exercise 14.5. Show that one copy of the reserve really can undercount changes. Use a single pulse at time one with one unit in reserve at time zero. Compute the first successful duration-one window.

Hint. Spend the entire reserve on the way up. It need never increase again.

Solution. The compensated record is one through time one, then zero. With one copy the initial credit is one. Neither zero nor one starts a quiet unit window. Two does. The example meets the local balance at every index and uses the preexisting solitary record.
-/

def pulseReserve (n : Nat) : Nat := if n = 0 then 1 else 0

theorem pulse_balance : Reserve solitary pulseReserve := by
  constructor
  · intro i j le
    unfold pulseReserve
    split <;> split <;> omega
  · intro i
    unfold solitary pulseReserve
    split <;> split <;> split <;> split <;> omega

theorem pulse_cost :
    paid solitary pulseReserve 0 = 1 ∧
    (∀ n, n ≤ 1 → ¬ Quiet solitary (fun _ => 1) n) ∧
    Quiet solitary (fun _ => 1) 2 := by
  refine ⟨rfl, ?_, ?_⟩
  · intro n le ok
    have e := ok (n+1) (by omega) (Nat.le_refl _)
    unfold solitary at e
    split at e <;> split at e <;> omega
  · intro i l _
    simp [solitary, show i ≠ 1 by omega]

/-!
Exercise 14.6. An instrument supplies a cumulative cost C and a total allowance M. Assume C is nondecreasing, C ≤ M and x(i+1) + C(i) ≤ x(i) + C(i+1). Reconstruct a reserve. Where is the global bound needed?

Hint. Take an unspent balance. Check that neither subtraction has been truncated.

Solution. Use M − C(i). On any interval, larger cumulative cost leaves less money. For a step, replace both subtractions by genuine differences using the two upper bounds. Cancelling M yields the given inequality. Dropping the upper bounds could leave a zero balance while new costs continue to accumulate.
-/

theorem unspent (x c : Record) (M : Nat) (inc : Nondecreasing c)
    (limit : ∀ i, c i ≤ M)
    (step : ∀ i, x (i+1) + c i ≤ x i + c (i+1)) :
    Reserve x (fun i => M - c i) := by
  constructor
  · intro i j le
    have := inc i j le
    change M - c j ≤ M - c i
    omega
  · intro i
    have l := limit i
    have u := limit (i+1)
    have s := step i
    change x (i+1) + (M-c (i+1)) ≤ x i + (M-c i)
    omega

/-!
## 15. A finite grid for monotone convergence

### Recovering the role of the supremum

Consider an increasing sequence in the unit interval. A traditional convergence proof chooses the supremum s, takes a point within ε of s, and traps all later points between those two numbers. Ask the proof to price its second step. For a sequence that jumps from zero to one at an unspecified date, no advance estimate for getting within one half of s follows from boundedness alone.

At one fixed resolution the supremum plays two roles. It excludes unlimited further improvement and it names a target. Keep the first role. Divide the interval into a finite number of bands. A move of at least one full band must change the band index. A successful comparison then certifies stability without locating a limiting value.

Definition 15.1. A grid for a relation R on the observations of x assigns each time n a rank u(n) at most H. The ranks are nondecreasing. Equal ranks must imply R between the corresponding observations in their stated order. We ask for all ordered pairs, so the good windows do not depend on symmetry of R.

Example 15.2. At mesh one quarter the indices of 0, 0.24, 0.25, 0.49, 0.99 and 1 are 0, 0, 1, 1, 3 and 4 using the integer part of four times the reading. The singleton at one matters for a strict inequality. Putting both 0.75 and 1 in the same last cell would allow a difference of exactly one quarter. For these six observations one can do all arithmetic in hundredths. Here are the exact checks.
-/

def Grid {X : Type} (R : X → X → Prop) (x : Nat → X)
    (u : Record) (H : Nat) : Prop :=
  (∀ n, u n ≤ H) ∧ Nondecreasing u ∧
  ∀ i j, u i = u j → R (x i) (x j)

theorem hundredths :
    [0,24,25,49,99,100].map (fun n : Nat => n/25) =
      [0,0,1,1,3,4] ∧ ¬ (100 < 75 + 25) := by decide

/-!
### Counting only available improvements

Theorem 15.3. If a grid is available, there is a start n between a and walk(g,a,H − u(a)) inclusive with every pair in the requested window related by R.

Proof. Apply the falling budget to the unused ranks H − u(i). At time a the unused stock is H − u(a). Constancy of the stock across the window implies equality of any two ranks, because neither exceeds H. Invoke the cell condition. Even if the ranks cannot be computed, a known bound H suffices to replace the stock in the numerical estimate.

The argument deliberately retains the information at a. If a pilot run has already reached band 91 out of 100 then a further nine failed comparisons suffice. Replacing nine by a hundred may be expensive for growing requests.
-/

def Block {X : Type} (R : X → X → Prop) (x : Nat → X)
    (n m : Nat) : Prop :=
  ∀ i j, n ≤ i → i ≤ m → n ≤ j → j ≤ m → R (x i) (x j)

theorem unused {u : Record} (inc : Nondecreasing u) (H : Nat) :
    Falling (fun i => H - u i) := by
  intro i j h
  have := inc i j h
  change H - u j ≤ H - u i
  omega

/-!
### Starting from the existing search

A convenient witness is the output of the original search on the unused ranks. Its correctness and location were proved separately. Combining the two arguments here displays the actual procedure and identifies exactly what must be known to execute it.
-/

theorem grid_bound {X : Type} {R : X → X → Prop}
    {x : Nat → X} {u : Record} {H : Nat}
    (d : Grid R x u H) (g : Record) (a : Nat) :
    ∃ n, a ≤ n ∧ n ≤ walk g a (H-u a) ∧
      Block R x n (reach g n) := by
  let f : Record := fun i => H-u i
  let b := H-u a
  have q : Quiet f g (locate f g a b) :=
    safe (unused d.2.1 H) g a b (Nat.le_refl _)
  obtain ⟨le, eq⟩ := measured f g a b
  refine ⟨_, starts_later f g a b, ?_, ?_⟩
  · rw [eq]
    exact walk_mono g a _ b le
  · intro i j l r s t
    apply d.2.2
    have e := (q i l r).trans (q j s t).symm
    have v := d.1 i
    have w := d.1 j
    unfold f at e
    omega

/-!
Exercise 15.4. Remove all mention of the starting rank from the bound. Need g be nondecreasing? Explain precisely which monotonicity is used.

Hint. Freeze the request before comparing walks.

Solution. The rank saving only shortens the number of steps. Earlier stages of one walk never lie farther along than later stages. Both occurrences of g are identical. No comparison of durations at different arguments is invoked.
-/

theorem grid_uniform {X : Type} {R : X → X → Prop}
    {x : Nat → X} {u : Record} {H : Nat}
    (d : Grid R x u H) (g : Record) (a : Nat) :
    ∃ n, n ≤ walk g a H ∧ Block R x n (reach g n) := by
  obtain ⟨n, _, le, q⟩ := grid_bound d g a
  exact ⟨n, Nat.le_trans le (walk_mono g a _ _ (by omega)), q⟩

/-!
Exercise 15.5. Supply the entire grid for an increasing sequence of natural readings bounded by M with a positive bin width w. Use the strict two-sided tolerance in addition form. What goes wrong with the same conclusion for width zero?

Hint. Divide M and the readings by the same positive integer. Consult the division lemma of Chapter 4 twice.

Solution. Take rank x(i) divided by w with the remainder discarded. Monotonicity of division gives the bound M divided by w as well as monotonicity of rank. In one cell each reading is strictly below the other plus w, by using the resolution lemma in the two possible orders. Width zero would require a number to be strictly smaller than itself on the diagonal.
-/

def CloseUnits (w i j : Nat) : Prop := i < j+w ∧ j < i+w

theorem integer_grid (x : Record) (M w : Nat) (pos : 0 < w)
    (inc : Nondecreasing x) (limit : ∀ i, x i ≤ M) :
    Grid (CloseUnits w) x (fun i => x i / w) (M/w) := by
  refine ⟨fun i => Nat.div_le_div_right (limit i),
    fun i j h => Nat.div_le_div_right (inc i j h), ?_⟩
  intro i j eq
  have p := resolution (x i) (x j) w pos eq
  have q := resolution (x j) (x i) w pos eq.symm
  unfold CloseUnits
  omega

theorem zero_bin (i : Nat) : ¬ CloseUnits 0 i i := by
  unfold CloseUnits
  omega

/-!
## 16. Cauchy information at finite precision

### What the metric contributes

A decreasing sequence makes its largest excursion at the endpoints. Orbits in a metric space can loop. To study them we keep the two arbitrary observation times in a block. The scale index k stands for the accuracy desired by a reader. Increasing k tightens the test.

Definition 16.1. A precision scale consists of symmetric reflexive relations at the natural indices. Each finer relation implies every coarser one. Two consecutive links at level k+1 give a single link at level k. We say that a scale separates points if agreement at all levels implies equality.

The metric model to keep in mind tests distance at most two to the power −k. The cost of combining two links is just the identity that two halves make a whole. The scale also admits data without a numerical distance. For instance, agreement on the first k digits is transitive at that same level. The one-level loss is then a safe overestimate.
-/

structure Scale (X : Type) where
  near : Nat → X → X → Prop
  self : ∀ k x, near k x x
  flip : ∀ {k x y}, near k x y → near k y x
  weaken : ∀ {k l x y}, k ≤ l → near l x y → near k x y
  join : ∀ {k x y z}, near (k+1) x y → near (k+1) y z → near k x z

def Separates {X : Type} (S : Scale X) : Prop :=
  ∀ x y, (∀ k, S.near k x y) → x = y

def Window {X : Type} (S : Scale X) (x : Nat → X)
    (k n m : Nat) : Prop := Block (S.near k) x n m

def Tail {X : Type} (S : Scale X) (x : Nat → X) (k n : Nat) : Prop :=
  ∀ i j, n ≤ i → n ≤ j → S.near k (x i) (x j)

def CauchyAt {X : Type} (S : Scale X) (x : Nat → X) : Prop :=
  ∀ k, ∃ n, Tail S x k n

def Metastable {X : Type} (S : Scale X) (x : Nat → X) : Prop :=
  ∀ k g, ∃ n, Window S x k n (reach g n)

/-!
### How an opponent reconstructs an infinite tail

Theorem 16.2. Cauchy behavior and metastability are classically equivalent.

Proof. At each precision a Cauchy tail works for every duration request. Conversely fix a precision at which no tail works. For each start n, there are two offending indices beyond n. Equivalently some finite duration must defeat n. To see this last step directly, suppose every finite duration worked at n. Place any two proposed indices in a single window by taking their maximum as duration. The two indices pass the test. This makes n a tail start, a contradiction.

Choose one defeating duration for each n and collect these choices in a function g. Metastability answers that very g at some n. Its answer contradicts the choice made there. We have used a classical passage from failure of a universal condition to a counterexample and a simultaneous choice over the starts. Neither operation will be used to evaluate a rate in the subsequent applications.
-/

theorem all_lengths {X : Type} (S : Scale X) (x : Nat → X) (k n : Nat)
    (h : ∀ d, Window S x k n (n+d)) : Tail S x k n := by
  intro i j l r
  exact h (max i j) i j l (by omega) r (by omega)

theorem finite_form {X : Type} (S : Scale X) (x : Nat → X) :
    CauchyAt S x ↔ Metastable S x := by
  constructor
  · intro h k g
    obtain ⟨n, t⟩ := h k
    exact ⟨n, fun i j l _ r _ => t i j l r⟩
  · intro h k
    apply Classical.byContradiction
    intro no
    have bad : ∀ n, ∃ d, ¬ Window S x k n (n+d) := by
      intro n
      apply Classical.byContradiction
      intro none
      apply no
      refine ⟨n, all_lengths S x k n ?_⟩
      intro d
      apply Classical.byContradiction
      exact fun fail => none ⟨d, fail⟩
    let g := fun n => Classical.choose (bad n)
    obtain ⟨n, ok⟩ := h k g
    exact Classical.choose_spec (bad n) ok

/-!
### A witness or a bound

Definition 16.3. A rate Φ accepts a precision k and a duration function g. Its value bounds a successful start for that pair of inputs. A tail modulus M gives a successful tail starting at M(k).

A proof of equivalence for the bare existence statements does not convert a uniform metastability bound into a uniform tail modulus. The omitted duration argument carries the information that made the finite challenge affordable. In particular the one-drop family will distinguish the two kinds of uniformity even at one fixed precision.
-/

abbrev Rate := Nat → Record → Nat

def MetaRate {X : Type} (S : Scale X) (x : Nat → X) (F : Rate) : Prop :=
  ∀ k g, ∃ n, n ≤ F k g ∧ Window S x k n (reach g n)

def Modulus {X : Type} (S : Scale X) (x : Nat → X) (M : Record) : Prop :=
  ∀ k, Tail S x k (M k)

theorem ignore_time {X : Type} {S : Scale X} {x : Nat → X} {M : Record}
    (m : Modulus S x M) : MetaRate S x (fun k _ => M k) := by
  intro k g
  exact ⟨M k, Nat.le_refl _, fun i j l _ r _ => m k i j l r⟩

def exactScale (X : Type) : Scale X where
  near := fun _ x y => x = y
  self := fun _ _ => rfl
  flip := fun e => e.symm
  weaken := fun _ e => e
  join := fun e d => e.trans d

/-!
Exercise 16.4. For the exact scale on the natural numbers find one rate working for every delayed drop. Then prove that even at precision zero no single tail start works for all these records.

Hint. The first duration itself bounds the second walk position. Use the proposed tail start as the delay.

Solution. At zero a delay record has only one unit. The budget argument supplies a quiet start at most g(0). Any two readings there equal the starting reading. For a proposed start b the delay b takes distinct values at b and b+1. Thus no constant date can be obtained by dropping the argument g.
-/

theorem all_delays (b : Nat) :
    MetaRate (exactScale Nat) (delay b) (fun _ g => g 0) := by
  intro k g
  obtain ⟨fall, init, _⟩ := movable b
  have h := safe fall g 0 1 (Nat.le_of_eq init)
  refine ⟨_, ?_, fun i j l u r v => (h i l u).trans (h j r v).symm⟩
  rw [(measured (delay b) g 0 1).2]
  have le := walk_mono g 0 _ _ (measured (delay b) g 0 1).1
  simpa [walk] using le

theorem no_shared_tail (b : Nat) : ¬ Tail (exactScale Nat) (delay b) 0 b := by
  intro h
  have e : delay b b = delay b (b+1) :=
    h b (b+1) (Nat.le_refl _) (by omega)
  simp [delay] at e

/-!
Exercise 16.5. Show that the special case of duration zero carries no information. Then replace the all-pairs requirement by a test against a single center at precision k+1 and derive the all-pairs test at precision k.

Hint. The center can lie outside the sequence. Reverse one of the two links.

Solution. The two indices of a duration-zero window both equal its start. Reflexivity suffices. In the second assertion join the link from the first point to the center to the reverse of the link from the second point. This elementary change of form will be used repeatedly.
-/

theorem trivial_window {X : Type} (S : Scale X) (x : Nat → X) (k n : Nat) :
    Window S x k n n := by
  intro i j l r a b
  rw [show i = j by omega]
  exact S.self _ _

theorem via_center {X : Type} (S : Scale X) (x : Nat → X)
    (p : X) (k n m : Nat)
    (h : ∀ i, n ≤ i → i ≤ m → S.near (k+1) (x i) p) :
    Window S x k n m := by
  intro i j l u r v
  exact S.join (h i l u) (S.flip (h j r v))

/-!
## 17. Asking for a later start

### The slip in a tempting argument

Suppose an instrument needs a warm-up period ending at time a. A rate guarantees a good window with start n. If n is too early, why not use the later of a and n? The original guarantee may expire before the instrument is ready. Even if it survives until a, a duration chosen at a may demand observations far beyond the original right endpoint.

The idea works after a change to the question. When the supplier proposes n, request enough observations to cover the window that would start at m = max(a,n). The new duration is m + g(m) − n. This difference is nonnegative. It is important to evaluate g at m even when the supplier would prefer to consult it at n.

Figure 8. A proposal at two must wait until five. The requested four units after warm-up require seven units from the original supplier. The guarantee at the later start is obtained by restriction.

Lemma 17.1. A window passes to each subinterval, including its endpoints. The transformed request ends exactly at the desired right endpoint.

Proof. Chain the lower bounds in one direction and the upper bounds in the other. The identity for endpoints follows by cancelling n against the subtraction, since m ≥ n.
-/

theorem restrict_window {X : Type} {S : Scale X} {x : Nat → X}
    {k n m a b : Nat} (w : Window S x k n m) (l : n ≤ a) (u : b ≤ m) :
    Window S x k a b := by
  intro i j li ui lj uj
  exact w i j (by omega) (by omega) (by omega) (by omega)

def postpone (a : Nat) (g : Record) : Record :=
  fun n => reach g (max a n) - n

theorem finish_late (a : Nat) (g : Record) (n : Nat) :
    reach (postpone a g) n = reach g (max a n) := by
  change n + (reach g (max a n) - n) = reach g (max a n)
  simp only [reach]
  omega

/-!
### Feeding a bound, without feeding a witness

Theorem 17.2. Write L(F,k,g,a) for the larger of a and F(k,postpone(a,g)). If F is a rate then some successful start lies in the closed interval from a to L.

Proof. Apply F with the modified request. For its witness n use max(a,n). The new endpoint is covered by the identity just proved. The upper estimate follows from n ≤ F(k,postpone(a,g)). No monotonicity of F is required because its argument has stayed fixed throughout the comparison.

Example 17.3. Suppose the meter performs one delayed drop and we use the uniform rate of Chapter 16. With a = 5 and g constantly four the bound becomes nine. If a drop occurs just after day eight, testing on day five fails but day nine succeeds. An actual early success of the modified question could shorten this estimate.
-/

def lateBound (F : Rate) (k : Nat) (g : Record) (a : Nat) : Nat :=
  max a (F k (postpone a g))

theorem after_time {X : Type} {S : Scale X} {x : Nat → X}
    {F : Rate} (h : MetaRate S x F) (k : Nat) (g : Record) (a : Nat) :
    ∃ m, a ≤ m ∧ m ≤ lateBound F k g a ∧ Window S x k m (reach g m) := by
  obtain ⟨n, le, w⟩ := h k (postpone a g)
  rw [finish_late] at w
  exact ⟨max a n, by omega, by unfold lateBound; omega,
    restrict_window w (by omega) (Nat.le_refl _)⟩

theorem meter_warmup :
    lateBound (fun _ g => g 0) 0 (fun _ => 4) 5 = 9 ∧
    ¬ Quiet (delay 8) (fun _ => 4) 5 ∧
    Quiet (delay 8) (fun _ => 4) 9 := by
  refine ⟨rfl, ?_, ?_⟩
  · intro w
    have eq := w 9 (by decide) (by decide)
    exact absurd eq (by decide)
  · intro i l _
    simp [delay, show ¬ i ≤ 8 by omega]

/-!
### Changing the observations

Proposition 17.4. A uniformly continuous map from scale S to scale T with input precision requirement u sends a rate F to the rate that answers k,g by F(u(k),g).

Proof. The input window at precision u(k) gives enough information for every pair in the output window at k. The observation dates do not move. Compare this change in the precision argument with the previous change in the duration argument.
-/

def UniformMap {X Y : Type} (S : Scale X) (T : Scale Y)
    (f : X → Y) (u : Record) : Prop :=
  ∀ k a b, S.near (u k) a b → T.near k (f a) (f b)

theorem map_rate {X Y : Type} {S : Scale X} {T : Scale Y}
    {f : X → Y} {u : Record} (c : UniformMap S T f u)
    {x : Nat → X} {F : Rate} (h : MetaRate S x F) :
    MetaRate T (fun n => f (x n)) (fun k g => F (u k) g) := by
  intro k g
  obtain ⟨n, l, w⟩ := h (u k) g
  exact ⟨n, l, fun i j a b d e => c k _ _ (w i j a b d e)⟩

/-!
Exercise 17.5. A second instrument converts the output again, with requirement v. Derive the input requirement of the composite and check its order.

Hint. Start with the precision desired at the very last display.

Solution. To deliver k the last instrument demands v(k). This is an output request for the first instrument, which in turn demands u(v(k)). Apply the two uniform estimates in the order of the data. Precision requests travel in the opposite direction.
-/

theorem serial {X Y Z : Type} {S : Scale X} {T : Scale Y} {U : Scale Z}
    {f : X → Y} {p : Y → Z} {u v : Record}
    (c : UniformMap S T f u) (d : UniformMap T U p v) :
    UniformMap S U (fun a => p (f a)) (fun k => u (v k)) :=
  fun k a b h => d k _ _ (c (v k) a b h)

/-!
Exercise 17.6. The supplier can simplify the warm-up arithmetic by omitting the subtraction. Prove the simplified request is sufficient. Is the corresponding numerical bound necessarily larger?

Hint. First compare endpoints at one fixed n. To compare rate values one needs information about the rate as a function of its request.

Solution. The supplier now covers an extra n units, so subinterval restriction still works. For the second question use a constant signal and a rate returning ten if the duration at one vanishes and zero otherwise. Every window works. With a and g both zero the exact request at one is zero while the simplified request there is one. The simplified request earns the smaller bound.
-/

def patient (a : Nat) (g : Record) : Record := fun n => reach g (max a n)

theorem extra_cover (a n : Nat) (g : Record) :
    reach g (max a n) ≤ reach (patient a g) n := by
  change reach g (max a n) ≤ n + reach g (max a n)
  omega

def capricious : Rate := fun _ g => if g 1 = 0 then 10 else 0

theorem shorter_bill :
    MetaRate (exactScale Nat) (fun _ => 0) capricious ∧
    capricious 0 (patient 0 (fun _ => 0)) <
      capricious 0 (postpone 0 (fun _ => 0)) := by
  refine ⟨?_, by decide⟩
  intro k g
  exact ⟨0, Nat.zero_le _, fun _ _ _ _ _ _ => rfl⟩

/-!
## 18. Two clocks and a common window

### The second question determines the first

Two observers provide separate rates F and G for the sequences x and y. The analyst needs a single interval on which both pass their tests. The sequence x may wander arbitrarily after any good block. A successful start reported by y could fall exactly where x becomes unreliable. Taking the larger of two bounds would solve the problem for tail moduli. For finite windows it leaves a gap.

Suppose x proposes the date n and promises to stay accurate as long as we now ask. Use Chapter 17 to ask y for a start at least n. The second start m is bounded by b = L(G,k,g,n). Our proposal to x must cover m + g(m). We know b before we know m. The prefix maximum of g through b does not depend on the unknown m. Thus b + envelope(g,b) suffices as an absolute endpoint. Subtract n to quote a duration.

Figure 9. The outer comparison starts at n. The inner rate supplies a start somewhere between n and b. Extending through b plus the largest duration seen up to b covers even a very long request made before b.

Definition 18.1. The outer request depends on the inner rate. The combined bound first bounds the outer start and then takes the prefix maximum of the possible inner bounds up to that point.
-/

def outer (G : Rate) (k : Nat) (g : Record) : Record :=
  fun n => let b := lateBound G k g n
           b + envelope g b - n

def together (F G : Rate) : Rate :=
  fun k g => envelope (lateBound G k g) (F k (outer G k g))

theorem fits_outer (G : Rate) (k : Nat) (g : Record) (n m : Nat)
    (u : m ≤ lateBound G k g n) :
    reach g m ≤ reach (outer G k g) n := by
  have h := prefix_in g _ _ u
  let b := lateBound G k g n
  change m + g m ≤ n + (b + envelope g b - n)
  unfold b
  omega

/-!
### Two uses of a finite maximum

Theorem 18.2. The combined bound is a rate for simultaneous success, even with unrelated precision scales and arbitrary dependence of the rates on their request functions.

Proof. Take n from F with the outer request. Take m from G after time n. The first prefix maximum covers the right endpoint m + g(m), so the x window restricts to the y window. The second prefix maximum bounds m because n is below the outer bound. The first maximum concerns the user’s durations. The second concerns the estimate obtained from G. They solve different problems and neither argument assumes monotonicity in the rate functionals.
-/

theorem joint_window {X Y : Type} {S : Scale X} {T : Scale Y}
    {x : Nat → X} {y : Nat → Y} {F G : Rate}
    (r : MetaRate S x F) (s : MetaRate T y G) (k : Nat) (g : Record) :
    ∃ m, m ≤ together F G k g ∧ Window S x k m (reach g m) ∧
      Window T y k m (reach g m) := by
  obtain ⟨n, u, a⟩ := r k (outer G k g)
  obtain ⟨m, l, v, b⟩ := after_time s k g n
  have le := prefix_in (lateBound G k g) _ _ u
  exact ⟨m, Nat.le_trans v le,
    restrict_window a l (fits_outer G k g n m v), b⟩

/-!
### Returning a reusable object

Corollary 18.3. Put the coordinatewise scale on a product. Pairing the signals produces a sequence with the combined rate.

Proof. Check each scale law one coordinate at a time. Every pair of indices in the joint window gives one comparison in each coordinate. Package them as a conjunction. We may now apply the uniform map argument to the product. For instance, in a numerical application a uniform estimate for the subtraction map turns this into a rate for the difference.
-/

def pairScale {X Y : Type} (S : Scale X) (T : Scale Y) :
    Scale (X × Y) where
  near := fun k p q => S.near k p.1 q.1 ∧ T.near k p.2 q.2
  self := fun k p => ⟨S.self k p.1, T.self k p.2⟩
  flip := fun h => ⟨S.flip h.1, T.flip h.2⟩
  weaken := fun le h => ⟨S.weaken le h.1, T.weaken le h.2⟩
  join := fun h d => ⟨S.join h.1 d.1, T.join h.2 d.2⟩

theorem pair_rate {X Y : Type} {S : Scale X} {T : Scale Y}
    {x : Nat → X} {y : Nat → Y} {F G : Rate}
    (r : MetaRate S x F) (s : MetaRate T y G) :
    MetaRate (pairScale S T) (fun n => (x n,y n)) (together F G) := by
  intro k g
  obtain ⟨m, l, a, b⟩ := joint_window r s k g
  exact ⟨m, l, fun i j h e p q =>
    ⟨a i j h e p q, b i j h e p q⟩⟩

/-!
Exercise 18.4. Take two exact signals dropping just after zero and just after one. Show that for constant duration one both have a successful start at most one, yet there is no joint success that early. Compute a joint success.

Hint. The set of early successes of the first signal is a singleton. Inspect the second signal there.

Solution. The first signal is already at zero by date one. The second stays high from zero to one and then changes. Thus the separate early starts are one and zero. At zero the first signal changes and at one the second changes. From two onward both are zero.
-/

theorem separate_success :
    let g : Record := fun _ => 1
    Quiet (delay 0) g 1 ∧ Quiet (delay 1) g 0 ∧
    (∀ n, n ≤ 1 → ¬ (Quiet (delay 0) g n ∧ Quiet (delay 1) g n)) ∧
    Quiet (delay 0) g 2 ∧ Quiet (delay 1) g 2 := by
  intro g
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i l _
    simp [delay, show ¬ i ≤ 0 by omega]
  · intro i _ u
    change i ≤ 0+1 at u
    simp [delay, show i ≤ 1 by omega]
  · rintro n le ⟨a,b⟩
    have e := a (n+1) (by omega) (Nat.le_refl _)
    have f := b (n+1) (by omega) (Nat.le_refl _)
    unfold delay at e f
    split at e <;> split at e <;> split at f <;> omega
  · intro i l _
    simp [delay, show ¬ i ≤ 0 by omega]
  · intro i l _
    simp [delay, show ¬ i ≤ 1 by omega]

/-!
Exercise 18.5. Assume x has a genuine tail modulus M. Remove one search and both prefix maxima from the bound.

Hint. The first signal can make a promise of unlimited duration after M(k).

Solution. Ask y for a window starting no earlier than M(k). Every index in that window is in the good tail of x. The sole bound left is L(G,k,g,M(k)). In an application the distinction between the two input contracts can save a large iteration.
-/

theorem one_tail {X Y : Type} {S : Scale X} {T : Scale Y}
    {x : Nat → X} {y : Nat → Y} {M : Record} {G : Rate}
    (r : Modulus S x M) (s : MetaRate T y G) :
    MetaRate (pairScale S T) (fun n => (x n,y n))
      (fun k g => lateBound G k g (M k)) := by
  intro k g
  obtain ⟨m, l, u, b⟩ := after_time s k g (M k)
  refine ⟨m,u,?_⟩
  intro i j a c d e
  exact ⟨r k i j (by omega) (by omega), b i j a c d e⟩

/-!
## 19. Uniqueness with a price

### Asking a qualitative proof for a number

A sequence of approximate solutions is often shown to converge by arguing that every cluster point must solve the problem and there can be only one solution. The argument uses compactness to produce cluster points. It also hides the accuracy needed to tell two approximate solutions apart. What can we conclude if this second piece of information is given explicitly?

Model the assertions of adequacy by a family A indexed by precision. An exact solution passes every test. A numerical test might require the residual of an equation to have size at most two to the power −l. In a feasibility problem test l could require the first l inequalities to be satisfied to a prescribed tolerance.

Definition 19.1. A modulus of uniqueness U makes every two points passing test U(k) close at level k. An approximation rate R makes every term after R(l) pass test l. Neither definition presupposes that there is an exact solution.
-/

abbrev Tests (X : Type) := Nat → X → Prop

def Exact {X : Type} (A : Tests X) (p : X) : Prop := ∀ l, A l p

def UniqueMod {X : Type} (S : Scale X) (A : Tests X) (U : Record) :
    Prop := ∀ k p q, A (U k) p → A (U k) q → S.near k p q

def EventuallyPass {X : Type} (A : Tests X) (x : Nat → X)
    (R : Record) : Prop := ∀ l n, R l ≤ n → A l (x n)

def ConvergesBy {X : Type} (S : Scale X) (x : Nat → X) (p : X)
    (M : Record) : Prop := ∀ k n, M k ≤ n → S.near k (x n) p

/-!
Theorem 19.2. A modulus of uniqueness and an approximation rate give a Cauchy modulus k ↦ R(U(k)). With a specified exact solution p the very same expression gives convergence to p. When the scale separates points the exact solution is unique.

Proof. Given two sufficiently late indices, both pass U(k). The uniqueness estimate compares them directly, without any intermediate point. For convergence use the same test on a single late index and p. For uniqueness substitute two exact solutions at each k and apply separation. None of these arguments constructs an exact solution.
-/

theorem price_cauchy {X : Type} {S : Scale X} {A : Tests X}
    {U R : Record} {x : Nat → X} (u : UniqueMod S A U)
    (r : EventuallyPass A x R) : Modulus S x (fun k => R (U k)) :=
  fun k i j a b => u k _ _ (r _ i a) (r _ j b)

theorem price_limit {X : Type} {S : Scale X} {A : Tests X}
    {U R : Record} {x : Nat → X} {p : X} (u : UniqueMod S A U)
    (r : EventuallyPass A x R) (sol : Exact A p) :
    ConvergesBy S x p (fun k => R (U k)) :=
  fun k i a => u k _ _ (r _ i a) (sol _)

theorem only_solution {X : Type} {S : Scale X} {A : Tests X}
    {U : Record} (sep : Separates S) (u : UniqueMod S A U)
    {p q : X} (s : Exact A p) (t : Exact A q) : p = q :=
  sep p q (fun k => u k p q (s _) (t _))

/-!
### A counterexample on an unbounded search space

Counterexample 19.3. Even nested tests with exactly one common solution can lack a modulus of uniqueness. At level l accept zero and every natural number strictly larger than l. Use the exact scale.

Proof. Zero passes all tests. A positive number fails the test at its own index. Nevertheless any proposed cost for precision zero accepts both zero and the proposed cost plus one. These are distinct. The problem is an escaping sequence of competitors. No fixed competitor survives all tests, but at every finite level some competitor survives.
-/

def escaping : Tests Nat := fun l n => n = 0 ∨ l < n

theorem escape_exact (n : Nat) : Exact escaping n ↔ n = 0 := by
  constructor
  · intro h
    have v : n = 0 ∨ n < n := h n
    omega
  · intro e l
    exact Or.inl e

theorem escape_nested (i j n : Nat) (le : i ≤ j)
    (h : escaping j n) : escaping i n := by
  unfold escaping at *
  omega

theorem escape_cost (U : Record) : ¬ UniqueMod (exactScale Nat) escaping U := by
  intro u
  have e : 0 = U 0 + 1 :=
    u 0 0 (U 0+1) (Or.inl rfl) (Or.inr (Nat.lt_succ_self _))
  omega

/-!
### Choosing a center and losing a level

Exercise 19.4. Suppose each passing point at test V(k) is near a fixed p at level k. Obtain a modulus of uniqueness. Is exactness of p necessary?

Hint. Form a two-link comparison at the next precision.

Solution. Points passing V(k+1) each reach p at level k+1. Reverse the second link and join. The center need not pass any test. All that matters is the estimate for points that do pass.
-/

theorem center_unique {X : Type} {S : Scale X} {A : Tests X}
    (p : X) (V : Record)
    (c : ∀ k q, A (V k) q → S.near k q p) :
    UniqueMod S A (fun k => V (k+1)) := by
  intro k a b h d
  exact S.join (c (k+1) a h) (S.flip (c (k+1) b d))

/-!
Exercise 19.5. A computation promises passing points only throughout a finite requested window. Preserve the dependence on the duration function. Then apply the result to the finite restriction of the escaping example.

Hint. Replace both uses of a tail guarantee by membership in a common block. On a domain bounded by B take test B.

Solution. Ask the approximate solver for a window of points passing U(k). The uniqueness estimate compares any two indices inside. For the restricted example add the bound n ≤ B to each test. At test B the only accepted point is zero, so a constant precision requirement B works for every k. The bound on the search space has become an argument of the cost.
-/

def PassRate {X : Type} (A : Tests X) (x : Nat → X) (F : Rate) : Prop :=
  ∀ l g, ∃ n, n ≤ F l g ∧
    ∀ i, n ≤ i → i ≤ reach g n → A l (x i)

theorem finite_unique {X : Type} {S : Scale X} {A : Tests X}
    {U : Record} {F : Rate} {x : Nat → X}
    (u : UniqueMod S A U) (r : PassRate A x F) :
    MetaRate S x (fun k g => F (U k) g) := by
  intro k g
  obtain ⟨n,b,h⟩ := r (U k) g
  exact ⟨n,b,fun i j l e a d => u k _ _ (h i l e) (h j a d)⟩

theorem bounded_escape (B : Nat) :
    UniqueMod (exactScale Nat) (fun l n => n ≤ B ∧ escaping l n)
      (fun _ => B) := by
  intro k i j a b
  change i = j
  change i ≤ B ∧ escaping B i at a
  change j ≤ B ∧ escaping B j at b
  unfold escaping at a b
  omega

/-!
## 20. Iterating a contraction

### One application buys one level

How far along a fixed point iteration must we travel before two readings agree to precision k? In a bounded metric space of diameter at most one, a map reducing distances by a factor of one half buys one binary digit at each application. There is a short proof which compares whole orbits. It bypasses the usual geometric sum of distances between consecutive iterates.

Definition 20.1. A bounded scale has universal agreement at level zero. A contracting step sends every pair near at k to a pair near at k+1. Its orbit from a begins at a and applies the step once more at each successor.

Theorem 20.2. On a bounded scale with a contracting step, every orbit has Cauchy modulus k ↦ k.

Proof. At level zero every pair works. Suppose the assertion holds at level k. Given i and j at least k+1, both are successors. Their predecessors are at least k. Use the previous assertion there and apply the step simultaneously. This accounts for the gain of one. The induction concerns precision, even though the conclusion compares arbitrary times.

Figure 10. Both dates move together. With dates four and seven at precision three, moving back three times leaves dates one and four at precision zero. Returning along the arrows recovers the desired accuracy.
-/

def BoundedScale {X : Type} (S : Scale X) : Prop := ∀ a b, S.near 0 a b

def Contracting {X : Type} (S : Scale X) (f : X → X) : Prop :=
  ∀ k a b, S.near k a b → S.near (k+1) (f a) (f b)

def orbit {X : Type} (f : X → X) (a : X) : Nat → X
  | 0 => a
  | n+1 => f (orbit f a n)

theorem orbit_modulus {X : Type} {S : Scale X} {f : X → X}
    (base : BoundedScale S) (step : Contracting S f) (a : X) :
    Modulus S (orbit f a) (fun k => k) := by
  intro k
  induction k with
  | zero => exact fun _ _ _ _ => base _ _
  | succ k ih =>
    intro i j l u
    change k+1 ≤ i at l
    change k+1 ≤ j at u
    rw [show i = (i-1)+1 by omega, show j = (j-1)+1 by omega]
    exact step k _ _ (ih (i-1) (j-1) (show k ≤ i-1 by omega) (show k ≤ j-1 by omega))

/-!
### The missing existence assumption

A Cauchy sequence may have no limit in the chosen space. One must say where completeness is used. For our exact purpose it is enough that a limit exists for sequences having the particular modulus just obtained. We will formulate this as an explicit hypothesis. This separation is useful when working with a dense subspace where calculations are easy but the desired fixed point lives in a completion.

Proposition 20.3. Let p be a limit of the orbit in the sense that at each level k the orbit is eventually near p. Then p is fixed if the scale separates points.

Proof. Fix k. Choose a date far enough for both the level k estimate and the level k+1 estimate. Its successor is near p at k+1. The contracting step also makes that successor near f(p) at k+1. Reverse the link to f(p) and join. This makes f(p) near p at k, completing the separation argument.
-/

def Tends {X : Type} (S : Scale X) (x : Nat → X) (p : X) : Prop :=
  ∀ k, ∃ a, ∀ n, a ≤ n → S.near k (x n) p

def FastComplete {X : Type} (S : Scale X) : Prop :=
  ∀ x, Modulus S x (fun k => k) → ∃ p, Tends S x p

theorem orbit_fixed {X : Type} {S : Scale X} {f : X → X}
    {a p : X} (sep : Separates S) (step : Contracting S f)
    (h : Tends S (orbit f a) p) : f p = p := by
  apply sep
  intro k
  obtain ⟨n, e⟩ := h k
  obtain ⟨m, d⟩ := h (k+1)
  have b := step k _ _ (e (max n m) (by omega))
  have c := d (max n m + 1) (by omega)
  exact S.join (S.flip b) c

/-!
Theorem 20.4. On a separating bounded scale with fast completeness, from any seed we obtain a fixed point, unique among all fixed points. The orbit is near it at precision k from time k on.

Proof. Apply completeness to the Cauchy modulus and then the preceding result to the limit. To see uniqueness compare two fixed points. They agree at zero. Each application of the map increases the precision and leaves the points unchanged. For the rate, repeat the induction comparing an arbitrary sufficiently late iterate with a fixed point. This last step avoids losing a level in a triangle inequality involving the limit.
-/

theorem fixed_unique {X : Type} {S : Scale X} {f : X → X}
    (base : BoundedScale S) (sep : Separates S) (step : Contracting S f)
    {p q : X} (hp : f p = p) (hq : f q = q) : p = q := by
  apply sep
  intro k
  induction k with
  | zero => exact base _ _
  | succ k ih =>
    have v := step _ _ _ ih
    rw [hp, hq] at v
    exact v

theorem fixed_speed {X : Type} {S : Scale X} {f : X → X}
    (base : BoundedScale S) (step : Contracting S f) (a p : X)
    (hp : f p = p) : ConvergesBy S (orbit f a) p (fun k => k) := by
  intro k
  induction k with
  | zero => exact fun _ _ => base _ _
  | succ k ih =>
    intro n l
    change k+1 ≤ n at l
    have e := step _ _ _ (ih (n-1) (show k ≤ n-1 by omega))
    rw [hp] at e
    rw [show n = (n-1)+1 by omega]
    exact e

theorem fixed_point {X : Type} {S : Scale X} {f : X → X}
    (base : BoundedScale S) (sep : Separates S) (complete : FastComplete S)
    (step : Contracting S f) (a : X) :
    ∃ p, f p = p ∧ (∀ q, f q = q → p = q) ∧
      ConvergesBy S (orbit f a) p (fun k => k) := by
  obtain ⟨p, h⟩ := complete _ (orbit_modulus base step a)
  have hp := orbit_fixed sep step h
  exact ⟨p,hp,fun _ hq => fixed_unique base sep step hp hq,
    fixed_speed base step a p hp⟩

/-!
Exercise 20.5. Obtain a rate for the fixed point residual of an orbit without assuming completeness or separation.

Hint. The two readings at times n and n+1 occur in the same tail.

Solution. At times n ≥ k the Cauchy estimate applies to n and n+1. By the recursion equation the latter is the image of the former. Thus passing a residual test at precision k costs at most k steps whether or not the ambient space contains the fixed point.
-/

def Residual {X : Type} (S : Scale X) (f : X → X) : Tests X :=
  fun k x => S.near k x (f x)

theorem approximate_fixed {X : Type} {S : Scale X} {f : X → X}
    (base : BoundedScale S) (step : Contracting S f) (a : X) :
    EventuallyPass (Residual S f) (orbit f a) (fun k => k) := by
  intro k n le
  exact orbit_modulus base step a k n (n+1) le (Nat.le_succ_of_le le)

/-!
Exercise 20.6. Show that dropping separation destroys the uniqueness conclusion, even with fast completeness.

Hint. Use a scale that discards all observations.

Solution. On the natural numbers declare every comparison successful. Every sequence converges to zero in this sense and every map is contracting. The identity fixes both zero and one. The precision index has lost the ability to tell points apart.
-/

def blind : Scale Nat where
  near := fun _ _ _ => True
  self := fun _ _ => trivial
  flip := fun _ => trivial
  weaken := fun _ _ => trivial
  join := fun _ _ => trivial

theorem blind_limit :
    FastComplete blind ∧ BoundedScale blind ∧
    Contracting blind (fun i => i) ∧ ¬ Separates blind ∧
    ∃ a b : Nat, a ≠ b ∧ id a = a ∧ id b = b := by
  refine ⟨fun _ _ => ⟨0, fun _ => ⟨0, fun _ _ => trivial⟩⟩,
    fun _ _ => trivial, fun _ _ _ _ => trivial, ?_, 0, 1, by decide, rfl, rfl⟩
  intro sep
  exact Nat.zero_ne_one (sep 0 1 (fun _ => trivial))

/-!
## 21. Finding small residuals by descent

### A sum with the right endpoints

A convergence proof often contains a sentence of the form “otherwise the energy would eventually be negative.” To recover a date, look for the last positive term discarded in the contradiction. It measures progress under the assumption that the target is still being missed.

Let P be a nonnegative integer potential and w a record of nonnegative charges. A failed approximation test at time n costs at least w(n). We make no claim about a step following success. The price can be zero on some dates. To extract a bound we need a way to accumulate a specified amount of charge after a specified starting point.

Definition 21.1. The mass of a block of length t from a is the sum of w at the t indices starting with a and ending just before a+t. A divergence rate D takes a start and a budget B and supplies a length whose mass strictly exceeds B.

This convention avoids a common error. The last potential reading is at a+t. The last charged step begins at a+t−1. A length is neither a final date nor an extra iteration after the last charged step.
-/

def mass (w : Record) (a : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => mass w a t + w (a+t)

def DivergesBy (w : Record) (D : Nat → Nat → Nat) : Prop :=
  ∀ a B, B < mass w a (D a B)

def Descent (good : Nat → Prop) (P w : Record) : Prop :=
  ∀ n, ¬ good n → P (n+1) + w n ≤ P n

/-!
Lemma 21.2. If every step in the block misses the target, then the final potential plus the mass is at most the initial potential.

Proof. Use induction on length. The empty sum leaves the initial potential. Restrict the failure assumption to the shorter block. Its bound includes the potential at the beginning of the final step. Substitute the one-step estimate at that date and regroup the sum. The proof does not assume a uniform positive charge.
-/

theorem charge_block {p : Nat → Prop} {P w : Record}
    (step : Descent p P w) (a t : Nat)
    (miss : ∀ i, a ≤ i → i < a+t → ¬ p i) :
    P (a+t) + mass w a t ≤ P a := by
  induction t with
  | zero => simp [mass]
  | succ t ih =>
    have h := ih (fun i l u => miss i l (by omega))
    have d := step (a+t) (miss _ (by omega) (by omega))
    rw [mass, show a+(t+1) = a+t+1 by omega]
    omega

/-!
### From contradiction to a deadline

Theorem 21.3. Assume P(a) ≤ B. Given a descent estimate and divergence rate, some successful test has index i with a ≤ i < a + D(a,B).

Proof. If no test succeeds, the mass is at most P(a) by the lemma and nonnegativity of the final potential. The chosen length makes it greater than B. Contradiction. A decidable test can now be scanned on the finite interval. The price of the contradiction is the input B to the divergence rate.

Suppose the divergence estimate instead guarantees a mass at least B. Feeding it the unchanged budget could allow equality, including a final potential of zero. Request B+1 in integer units. The analogous move in a continuous argument requires a strictly positive margin in the units used by the analysis.
-/

theorem descent_hit {p : Nat → Prop} {P w : Record}
    {D : Nat → Nat → Nat} (step : Descent p P w) (div : DivergesBy w D)
    (a B : Nat) (init : P a ≤ B) :
    ∃ i, a ≤ i ∧ i < a + D a B ∧ p i := by
  apply Classical.byContradiction
  intro no
  have d := charge_block step a (D a B)
    (fun i l r h => no ⟨i,l,r,h⟩)
  have v := div a B
  omega

/-!
### Picking a sequence of approximate points

Corollary 21.4. Let each precision l have its own potential, budget, weights and divergence rate. If its descent applies to failure of test l, every starting date a admits a passing point by a + D(l,a,B(l)).

Proof. Fix the precision and apply the theorem with the corresponding data. Relax the strict upper bound to a weak one for later composition. This operation provides a numerical bound on the index. A selector which actually returns the index is a stronger input and will be tracked separately.
-/

def HitBound {X : Type} (A : Tests X) (x : Nat → X)
    (H : Nat → Nat → Nat) : Prop :=
  ∀ l a, ∃ i, a ≤ i ∧ i ≤ H l a ∧ A l (x i)

theorem many_hits {X : Type} (A : Tests X) (x : Nat → X)
    (P w : Nat → Record) (B : Record) (D : Nat → Nat → Nat → Nat)
    (step : ∀ l, Descent (fun n => A l (x n)) (P l) (w l))
    (div : ∀ l, DivergesBy (w l) (D l)) (init : ∀ l a, P l a ≤ B l) :
    HitBound A x (fun l a => a + D l a (B l)) := by
  intro l a
  obtain ⟨i,lo,hi,h⟩ :=
    descent_hit (step l) (div l) a (B l) (init l a)
  exact ⟨i,lo,Nat.le_of_lt hi,h⟩

/-!
Exercise 21.5. Obtain the sharp length for a unit charge. Show on an explicit record that scanning one fewer position can fail.

Hint. Start with B units of height and keep subtracting a unit until nothing remains.

Solution. The mass is the length by induction, so B+1 steps work. For the threshold test B ≤ n take potential B−n and start at zero. Every failure pays exactly one. The first B tests fail and time B succeeds. This also handles the empty search when B is zero.
-/

theorem unit_mass (a t : Nat) : mass (fun _ => 1) a t = t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [mass, ih]

theorem unit_div : DivergesBy (fun _ => 1) (fun _ B => B+1) := by
  intro a B
  rw [unit_mass]
  change B < B+1
  omega

theorem length_needed (B : Nat) :
    Descent (fun n => B ≤ n) (remaining B) (fun _ => 1) ∧
    (∀ n, n < B → ¬ B ≤ n) ∧ B ≤ B := by
  refine ⟨?_, fun _ h => Nat.not_le.mpr h, Nat.le_refl _⟩
  intro n h
  change ¬ B ≤ n at h
  change B - (n+1) + 1 ≤ B - n
  omega

/-!
Exercise 21.6. A source gives divergence only from zero. Recover the two-input rate without assuming a bound on individual weights.

Hint. Request enough to pay for the discarded prefix and compare the first N terms with the first a+N terms.

Solution. Choose N by feeding the original rate the sum of the budget and the prefix mass through a−1. The mass up to a+N is at least the mass up to N. Splitting at a and cancelling the prefix leaves more than B in the next N terms. No optimization of N by subtraction is necessary.
-/

theorem mass_split (w : Record) (a t : Nat) :
    mass w 0 (a+t) = mass w 0 a + mass w a t := by
  induction t with
  | zero => simp [mass]
  | succ t ih =>
    change mass w 0 (a+t) + w (0+(a+t)) = mass w 0 a + (mass w a t + w (a+t))
    rw [ih]
    simp [Nat.add_assoc]

theorem shifted_mass (w E : Record) (h : ∀ B, B < mass w 0 (E B)) :
    DivergesBy w (fun a B => E (B + mass w 0 a)) := by
  intro a B
  let N := E (B + mass w 0 a)
  have v : B + mass w 0 a < mass w 0 N := h _
  have inc : mass w 0 N ≤ mass w 0 (a+N) := by
    rw [Nat.add_comm a N, mass_split]
    omega
  rw [mass_split] at inc
  change B < mass w a N
  omega

/-!
## 22. Repetition with a numerical ceiling

### Why a finite cover can replace an infinite subsequence

A compactness proof produces a convergent subsequence and then takes two sufficiently late members of it. Which consequence of convergence was actually used? If it was only a pair of nearby points, we can seek a repetition at one resolution. A finite cover becomes useful via its cardinality. We first isolate the counting argument.

Theorem 22.1. Assign to the positions zero through m inclusive colors strictly below m. There exist two positions i < j ≤ m of equal color.

Proof. Induct on the number of colors. With zero colors even the color at position zero violates its bound. Suppose there are m+1 colors. Look at the last position m+1. If an earlier position has its color we are done. Otherwise discard the last position. The surviving m+1 positions avoid the last color c. Compress their colors into the first m slots by moving color m to c and leaving the other colors fixed.

If c equals m there are no surviving positions of color m. If c is smaller, moving m into its vacated slot creates no new equality. In either case a collision after compression is genuine before compression. The induction hypothesis provides the pair.

Figure 11. With four colors and five positions, the last color is one. Earlier occurrences of three can move into slot one. The surviving collision of the two entries marked in gold was already present before the move.
-/

def foldColor (m c t : Nat) : Nat := if t = m then c else t

theorem fold_small {m c t : Nat} (hc : c < m+1) (ht : t < m+1)
    (ne : t ≠ c) : foldColor m c t < m := by
  unfold foldColor
  split <;> omega

theorem fold_faithful {m c u v : Nat} (a : u ≠ c) (b : v ≠ c)
    (e : foldColor m c u = foldColor m c v) : u = v := by
  unfold foldColor at e
  split at e <;> split at e <;> omega

theorem collision (m : Nat) (f : Record) (h : ∀ i, i ≤ m → f i < m) :
    ∃ i j, i < j ∧ j ≤ m ∧ f i = f j := by
  induction m generalizing f with
  | zero =>
    have := h 0 (Nat.le_refl _)
    omega
  | succ m ih =>
    by_cases dup : ∃ i, i ≤ m ∧ f i = f (m+1)
    · obtain ⟨i, le, e⟩ := dup
      exact ⟨i,m+1,by omega,Nat.le_refl _,e⟩
    · have fresh : ∀ i, i ≤ m → f i ≠ f (m+1) :=
        fun i l e => dup ⟨i,l,e⟩
      let g := fun i => foldColor m (f (m+1)) (f i)
      have small : ∀ i, i ≤ m → g i < m := by
        intro i l
        exact fold_small (h _ (Nat.le_refl _)) (h i (by omega)) (fresh i l)
      obtain ⟨i,j,lt,le,eq⟩ := ih g small
      exact ⟨i,j,lt,by omega,
        fold_faithful (fresh i (by omega)) (fresh j le) eq⟩

/-!
### A checkable pair

The counting proof is economical on paper. To execute a search we may prefer to test all earlier positions against a proposed right endpoint. A positive result needs only the two indices as certificate. For each j scan through j−1. A default answer at zero is harmless provided the final test checks the strict order. This last condition matters when j itself is zero.

Proposition 22.2. The proposed right endpoint j admits an earlier mate if and only if the bounded search below it returns an index strictly below j with matching color.

Proof. Given an earlier mate, its index lies at most j−1 and j is positive. The scan returns a true entry in this range. Conversely the tested output is itself a mate. Starting from the counting theorem we can do one more scan over j to give a fully executable pair search.
-/

def mate (f : Record) (j : Nat) : Nat :=
  scan (fun i => decide (f i = f j)) (j-1)

def matched (f : Record) (j : Nat) : Bool :=
  decide (mate f j < j ∧ f (mate f j) = f j)

theorem mate_spec (f : Record) (j : Nat) :
    matched f j = true ↔ ∃ i, i < j ∧ f i = f j := by
  unfold matched
  rw [decide_eq_true_eq]
  constructor
  · exact fun h => ⟨_,h⟩
  · rintro ⟨i,l,e⟩
    let p := fun t => decide (f t = f j)
    have ok : p i = true := by simp [p,e]
    have w := (scan_wins p (j-1) i (by omega) ok).1
    have u := scan_bound p (j-1)
    change scan p (j-1) < j ∧ f (scan p (j-1)) = f j
    exact ⟨by omega, of_decide_eq_true w⟩

def findPair (f : Record) (m : Nat) : Nat × Nat :=
  let j := scan (matched f) m
  (mate f j, j)

theorem pair_correct (m : Nat) (f : Record) (h : ∀ i, i ≤ m → f i < m) :
    let p := findPair f m
    p.1 < p.2 ∧ p.2 ≤ m ∧ f p.1 = f p.2 := by
  obtain ⟨i,j,l,u,e⟩ := collision m f h
  have hit := (mate_spec f j).mpr ⟨i,l,e⟩
  have v := (scan_wins (matched f) m j u hit).1
  have b := scan_bound (matched f) m
  unfold matched at v
  rw [decide_eq_true_eq] at v
  exact ⟨v.1,b,v.2⟩

/-!
Exercise 22.3. Show that the price of m+1 positions cannot generally be reduced to m. Explain the distinction between color count and largest permitted color.

Hint. Give the position its own name.

Solution. At each of the first m positions use its index as its color. The index is strictly below m. Any collision would make two strictly ordered indices equal. Thus the extra position is essential even though the final position index in the theorem is only m.
-/

theorem injective_prefix (m : Nat) :
    let f : Record := fun i => i
    (∀ i, i < m → f i < m) ∧ ¬ ∃ i j, i < j ∧ j < m ∧ f i = f j := by
  refine ⟨fun _ l => l, ?_⟩
  rintro ⟨i,j,l,_,e⟩
  exact (Nat.ne_of_lt l) e

/-!
Exercise 22.4. Run the search on the five positions of the diagram. What does a test at zero return? How would omitting the strict inequality invalidate the certificate?

Hint. Give the positions colors three, zero, three, two and one.

Solution. The only repeated color is three at indices zero and two. At position zero the candidate mate is also zero. The equality test accepts that comparison, but the order test fails. Without it the algorithm could report a match on a singleton list.
-/

def palette (i : Nat) : Nat :=
  if i = 0 ∨ i = 2 then 3 else if i = 1 then 0 else if i = 3 then 2 else 1

theorem palette_check :
    findPair palette 4 = (0,2) ∧ mate palette 0 = 0 ∧
    matched palette 0 = false := by decide

/-!
## 23. The numerical content of a cover

### Resolving overlaps

Suppose a space is covered by finitely many small sets. A point can belong to several sets, so the cover alone does not say which name to use. Any choice works for counting. For computation the difference matters. A list of well-defined membership tests need not give a decidable procedure for naming an arbitrary point.

Definition 23.1. A codebook at scale S gives a number of colors at each precision, an assignment of one color to each point and a guarantee that equality of colors implies nearness at the requested precision. A collision modulus gives only the resulting assertion about arbitrary finite samples.

Theorem 23.2. The quota in a codebook is a collision modulus. In fact, whenever colors can be evaluated the pair search of Chapter 22 returns an appropriate pair.

Proof. Color each position by its sample’s assigned color. The quota certifies the range condition. The search returns two ordered positions in range with the same color. Read back the guarantee of the codebook. Taking the two projections of the computed pair proves the purely existential form.
-/

structure Codebook {X : Type} (S : Scale X) where
  quota : Record
  color : Nat → X → Nat
  limit : ∀ k x, color k x < quota k
  sound : ∀ k x y, color k x = color k y → S.near k x y

def CollisionMod {X : Type} (S : Scale X) (C : Record) : Prop :=
  ∀ k (x : Nat → X), ∃ i j, i < j ∧ j ≤ C k ∧ S.near k (x i) (x j)

def closePair {X : Type} {S : Scale X} (c : Codebook S)
    (k : Nat) (x : Nat → X) : Nat × Nat :=
  findPair (fun i => c.color k (x i)) (c.quota k)

theorem close_pair_spec {X : Type} {S : Scale X} (c : Codebook S)
    (k : Nat) (x : Nat → X) :
    let p := closePair c k x
    p.1 < p.2 ∧ p.2 ≤ c.quota k ∧ S.near k (x p.1) (x p.2) := by
  have h := pair_correct (c.quota k) (fun i => c.color k (x i))
    (fun i _ => c.limit k (x i))
  exact ⟨h.1,h.2.1,c.sound k _ _ h.2.2⟩

theorem quota_mod {X : Type} {S : Scale X} (c : Codebook S) :
    CollisionMod S c.quota := by
  intro k x
  exact ⟨(closePair c k x).1,(closePair c k x).2,close_pair_spec c k x⟩

/-!
### Reading the radius correctly

A cover by balls of radius r provides a diameter bound of twice r. Using the radius as if it were the diameter loses a factor of two. We can see this even on the three points zero, one and two with ordinary distance. Both outer points lie within one of the middle point. Their distance is two.

Proposition 23.3. Suppose at precision k the assigned center is near its point at level k+1. The center labels form a codebook at k.

Proof. Equal labels name the same center. Reverse the second link and join through that center. The numerical quota is unchanged because we assumed a cover already chosen at the tighter precision.
-/

def ballBook {X : Type} (S : Scale X) (q : Record)
    (p : Nat → Nat → X) (label : Nat → X → Nat)
    (small : ∀ k x, label k x < q k)
    (cover : ∀ k x, S.near (k+1) x (p k (label k x))) :
    Codebook S where
  quota := q
  color := label
  limit := small
  sound := by
    intro k a b eq
    have l := cover k a
    rw [eq] at l
    exact S.join l (S.flip (cover k b))

theorem radius_loss : 1 - 0 ≤ 1 ∧ 2 - 1 ≤ 1 ∧ ¬ 2 - 0 ≤ 1 := by decide

/-!
### When a modulus suffices

The existential version is especially useful if a compactness argument supplies a bound but never identifies the cover. We can derive a numerical limit on the position of a good block even when the proof has no algorithm for comparing colors. In an application where block tests are decidable, use the limit to search for the block directly. Reconstructing a cover may then be a waste of work.

Exercise 23.4. Push a collision modulus along a uniformly continuous function. Which extra hypothesis is needed for a modulus on the entire target space?

Hint. Lift each proposed target sample to a source point before applying the known estimate.

Solution. On the image we can choose preimages. To handle arbitrary target points by this argument assume surjectivity. Choose a preimage at each index. Apply the original modulus at the input precision u(k) and push the resulting comparison forward. Surjectivity is a sufficient lifting condition. The conclusion might hold independently of the map even in its absence.
-/

theorem quotient_mod {X Y : Type} {S : Scale X} {T : Scale Y}
    {f : X → Y} {u C : Record} (d : UniformMap S T f u)
    (onto : ∀ y, ∃ x, f x = y) (c : CollisionMod S C) :
    CollisionMod T (fun k => C (u k)) := by
  intro k y
  let x := fun i => Classical.choose (onto (y i))
  have eq : ∀ i, f (x i) = y i := fun i => Classical.choose_spec (onto (y i))
  obtain ⟨i,j,l,r,h⟩ := c (u k) x
  have v := d k _ _ h
  rw [eq,eq] at v
  exact ⟨i,j,l,r,v⟩

/-!
Exercise 23.5. Give a codebook on an exact scale with m points. Contrast this with the exact scale on all natural numbers.

Hint. A member of Fin m already has a bounded natural value. In the infinite case use the sample enumerating its indices.

Solution. Assign each finite point its underlying number. The defining property of a finite index gives the range proof, and equality of the underlying values gives equality of points. On the naturals the identity sample never repeats, contradicting any proposed modulus at level zero. No rate of increasing a proposed quota with k can fix this failure at a single level.
-/

def finiteBook (m : Nat) : Codebook (exactScale (Fin m)) where
  quota := fun _ => m
  color := fun _ x => x.val
  limit := fun _ x => x.isLt
  sound := fun _ _ _ e => Fin.ext e

theorem infinite_exact (C : Record) : ¬ CollisionMod (exactScale Nat) C := by
  intro h
  obtain ⟨i,j,l,_,e⟩ := h 0 (fun i => i)
  exact (Nat.ne_of_lt l) e

/-!
## 24. Preparing a list of candidates

### A future point must answer an earlier question

We want a block of iterates close to one another. Imagine having an estimate with this consequence. If a later approximate solution p is near the point at date n, all the iterates from n through n+g(n) stay close to p. The test required of p may depend on n. Denote its index by r(n).

We could apply a collision modulus to a sequence of increasingly accurate candidates. The difficulty is that the first index of the colliding pair will only be revealed at the end. The candidate at position j must therefore pass every test demanded by any earlier candidate. Accuracy increasing with j can be too slow. The obligation is to dominate r at actual earlier dates, which may be enormous compared with j.

Definition 24.1. Tests are nested if a pass at a higher index implies a pass at every lower one. Assume H(l,a) bounds an occurrence of a passing point at level l from date a on. Given a current ceiling b, form the next ceiling as the larger of b+1 and H(envelope(r,b),b+1). Iterate from zero to get the schedule.

This is an upper bound calculation. Each advance quotes one fixed test index and one fixed start to H. No monotonicity assumptions on H are hidden in this formula.
-/

def Nested {X : Type} (A : Tests X) : Prop :=
  ∀ i j p, i ≤ j → A j p → A i p

def advance (H : Nat → Nat → Nat) (r : Record) (b : Nat) : Nat :=
  max (b+1) (H (envelope r b) (b+1))

def schedule (H : Nat → Nat → Nat) (r : Record) : Record
  | 0 => 0
  | j+1 => advance H r (schedule H r j)

theorem schedule_step (H : Nat → Nat → Nat) (r : Record) (j : Nat) :
    schedule H r j + 1 ≤ schedule H r (j+1) := by
  rw [schedule]
  exact Nat.le_max_left _ _

theorem schedule_mono (H : Nat → Nat → Nat) (r : Record) :
    Nondecreasing (schedule H r) := by
  intro i j le
  induction j with
  | zero =>
    rw [show i = 0 by omega]
    exact Nat.le_refl _
  | succ j ih =>
    by_cases eq : i = j+1
    · rw [eq]
      exact Nat.le_refl _
    · have u := ih (by omega)
      have v := schedule_step H r j
      omega

/-!
### Selecting inside the scheduled ranges

Lemma 24.2. There are dates t(j) bounded by the schedule at j, strictly increasing, such that whenever i < j the point at t(j) passes the test r(t(i)).

Proof. Set t(0) to zero. For the next date t(j+1), use the hitting estimate starting just beyond ceiling j, with the maximum requirement through that ceiling. This places the new point by ceiling j+1. Given i < j+1 we know t(i) ≤ ceiling i ≤ ceiling j. Thus the new date is strictly later and its test is at least r(t(i)). Nesting finishes the argument.

In the formal proof we choose a passing index at each stage in Prop. These choices will never enter the expression for the final bound. The selector can be replaced by a finite search when pass tests are decidable.
-/

def Prepared {X : Type} (A : Tests X) (x : Nat → X)
    (r t b : Record) : Prop :=
  (∀ i, t i ≤ b i) ∧
  ∀ i j, i < j → t i < t j ∧ A (r (t i)) (x (t j))

theorem prepare {X : Type} {A : Tests X} {x : Nat → X}
    {H : Nat → Nat → Nat} (nest : Nested A) (hit : HitBound A x H)
    (r : Record) : ∃ t, Prepared A x r t (schedule H r) := by
  let b := schedule H r
  have atStage := fun j => hit (envelope r (b j)) (b j + 1)
  let t : Record := fun i => match i with
    | 0 => 0
    | j+1 => Classical.choose (atStage j)
  have spec : ∀ j, b j + 1 ≤ t (j+1) ∧ t (j+1) ≤ b (j+1) ∧
      A (envelope r (b j)) (x (t (j+1))) := by
    intro j
    have h := Classical.choose_spec (atStage j)
    exact ⟨h.1,Nat.le_trans h.2.1 (Nat.le_max_right _ _),h.2.2⟩
  have bound : ∀ i, t i ≤ b i := by
    intro i
    cases i with
    | zero => exact Nat.le_refl 0
    | succ j => exact (spec j).2.1
  refine ⟨t,bound,?_⟩
  intro i j l
  cases j with
  | zero => omega
  | succ j =>
    have le : t i ≤ b j :=
      Nat.le_trans (bound i) (schedule_mono H r i j (by omega))
    have s := spec j
    exact ⟨by omega, nest _ _ _ (prefix_in r _ _ le) s.2.2⟩

/-!
### Small schedules as diagnostics

Example 24.3. Suppose test l can be met by a+l and every earlier date n requests precision n+1. Successive ceilings are zero, two, six, fourteen, thirty. At the fourth stage we have budgeted for thirty dates to obtain a list of only five points. A large estimate can have a very short derivation.
-/

def additiveHit (l a : Nat) : Nat := a+l

theorem schedule_example :
    let b := schedule additiveHit growing
    b 0 = 0 ∧ b 1 = 2 ∧ b 2 = 6 ∧ b 3 = 14 ∧ b 4 = 30 := by decide

/-!
Exercise 24.4. With the same hitting estimate, replace the requirements by the constant zero. Prove a formula for every ceiling and explain the improvement.

Hint. The prefix maximum stays zero. Evaluate one advance before inducting.

Solution. The next hit can be scheduled at the next date. Both operands of the maximum are b+1. Starting at zero this gives ceiling j equal to j, so feedback from the precision request was responsible for the exponential behavior of the preceding example.
-/

theorem free_schedule (j : Nat) :
    schedule additiveHit (fun _ => 0) j = j := by
  have z : ∀ i, envelope (fun _ => 0) i = 0 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => simp [envelope, ih]
  induction j with
  | zero => rfl
  | succ j ih => simp [schedule, ih, advance, additiveHit, z]

/-!
Exercise 24.5. Suppose test indices are unordered. A new test at l requires all the original tests up through l. Show nesting. Does a hitting estimate for each individual test suffice to supply the new estimate?

Hint. Consider two tests requiring incompatible values at alternating dates.

Solution. A shorter list of conditions is satisfied by dropping the remaining conditions. On the alternating sequence of zeros and ones, let level zero require zero and all later levels require one. Either individual requirement is met by the next date at the latest. The first two together cannot hold at any point. A simultaneous hitting estimate is genuinely stronger.
-/

def bundled {X : Type} (A : Tests X) : Tests X :=
  fun l p => ∀ i, i ≤ l → A i p

theorem bundle_nested {X : Type} (A : Tests X) : Nested (bundled A) :=
  fun _ _ _ le h i u => h i (Nat.le_trans u le)

def contrary : Tests Nat := fun l p => p = if l = 0 then 0 else 1

theorem alternate_hits :
    HitBound contrary (fun i => i%2) (fun _ a => a+1) ∧
    ¬ ∃ p, bundled contrary 1 p := by
  constructor
  · intro l a
    by_cases h : contrary l (a%2)
    · exact ⟨a,Nat.le_refl _,Nat.le_succ _,h⟩
    · refine ⟨a+1,Nat.le_succ _,Nat.le_refl _,?_⟩
      change contrary l ((a+1)%2)
      unfold contrary at *
      split <;> split at h <;> omega
  · rintro ⟨p,h⟩
    have l : p = 0 := h 0 (by decide)
    have u : p = 1 := h 1 (by decide)
    omega

/-!
## 25. A quantitative Fejér argument

### What a local estimate must say

A sequence is Fejér monotone relative to a set if the distance from each iterate to every point of the set never increases. Suppose the set is described as the points passing all the tests A. The finite proof cannot invoke the Fejér inequality at a candidate that has merely passed some tests. Extending the inequality to sufficiently accurate candidates for a specified finite number of steps is a separate task. That task gives us the central quantitative hypothesis.

Definition 25.1. A control χ takes precision k, starting date n and duration d. If p passes test χ(k,n,d) and is near x(n) at level k+2, every point from n through n+d must be near p at level k+1. We call this a local Fejér estimate.

For perspective take distances in the dyadic convention. Suppose a verified application bounds the distance to p throughout the block by its starting distance plus an error at most one unit at precision k+2. A starting distance of another such unit gives at most two units, precisely the allowance at k+1. The point p serves as a center for a second addition at level k. The two losses explain the offset of two in the collision request.

This is a particular sufficient contract for our proof. More general versions in the work of Kohlenbach, Leuştean and Nicolae use other comparison functions. A theorem for this contract should be applied only after checking both its error estimate and its quantifiers.
-/

abbrev Control := Nat → Nat → Nat → Nat

def Fejer {X : Type} (S : Scale X) (x : Nat → X)
    (A : Tests X) (χ : Control) : Prop :=
  ∀ k n d p, A (χ k n d) p → S.near (k+2) (x n) p →
    ∀ i, n ≤ i → i ≤ n+d → S.near (k+1) (x i) p

def demand (χ : Control) (k : Nat) (g : Record) : Record :=
  fun n => χ k n (g n)

/-!
### The pair gives a window at the earlier point

Lemma 25.2. If t is prepared for the requirements n ↦ χ(k,n,g(n)) and i < j give nearby sampled points at precision k+2, then t(i) starts a successful window at precision k.

Proof. Use x(t(j)) as the approximate solution p. Preparedness makes it pass the test for the whole request at t(i). The collision supplies the other premise of the local estimate. It follows that each point in the requested interval reaches p at precision k+1. Join through p. Its own date can lie inside or outside the interval.

Figure 12. Three sampled dates are shown on a time axis. The first and third samples are close in the space of observations. The later sample controls all points in the earlier window. The gap in dates places no bound on their distance in space.
-/

theorem fejer_pair {X : Type} {S : Scale X} {x : Nat → X} {A : Tests X}
    {χ : Control} {t b : Record} (h : Fejer S x A χ)
    (k : Nat) (g : Record) (ready : Prepared A x (demand χ k g) t b)
    (i j : Nat) (le : i < j) (close : S.near (k+2) (x (t i)) (x (t j))) :
    Window S x k (t i) (reach g (t i)) := by
  have ok := (ready.2 i j le).2
  exact via_center S x (x (t j)) k _ _
    (h k (t i) (g (t i)) (x (t j)) ok close)

/-!
### Eliminating the unknown dates

Theorem 25.3. Given nested tests, a hitting bound H, local Fejér control χ and collision modulus C, a rate is obtained by evaluating the schedule for H and the demand at position C(k+2)−1.

Proof. Prepare a list using the given hitting bound. Apply the collision modulus to the observations at the selected dates. It returns i < j ≤ C(k+2). The lemma supplies a successful start t(i). Bound this date by ceiling i. Since i is the earlier member of the pair, i ≤ C(k+2)−1. Use monotonicity of the schedule. This saves one whole advance over the cruder estimate using the later position.

The bound uses neither a limit nor a point passing every test. It does not evaluate the color of a sample. The sample sequence, the two selected indices and the tests themselves have disappeared from the numerical expression. Their guarantees remain indispensable hypotheses.

The saving is worth inspecting. If the advance sends b to 2b+2, the first four ceilings beyond zero are two, six, fourteen and thirty. With collision quota four the earlier date is bounded by fourteen. The argument may require observing an auxiliary candidate as late as thirty to justify that bound on the start.
-/

def fejerRate (C : Record) (H : Nat → Nat → Nat) (χ : Control) : Rate :=
  fun k g => schedule H (demand χ k g) (C (k+2)-1)

theorem fejer_rate {X : Type} {S : Scale X} {x : Nat → X} {A : Tests X}
    {χ : Control} {H : Nat → Nat → Nat} {C : Record}
    (nest : Nested A) (hit : HitBound A x H)
    (localEst : Fejer S x A χ) (cover : CollisionMod S C) :
    MetaRate S x (fejerRate C H χ) := by
  intro k g
  obtain ⟨t,ready⟩ := prepare nest hit (demand χ k g)
  obtain ⟨i,j,lt,le,close⟩ := cover (k+2) (fun n => x (t n))
  refine ⟨t i, ?_, fejer_pair localEst k g ready i j lt close⟩
  exact Nat.le_trans (ready.1 i) (schedule_mono H _ i (C (k+2)-1) (by omega))

/-!
Exercise 25.4. A paper supplies a cover with just one color at the required precision. At what date does the bound place the successful start? Which input data are still needed by the displayed expression?

Hint. Unfold the schedule at zero before trying to construct a candidate.

Solution. With one color the earlier index of any pair in the first two positions must be zero. Subtraction leaves schedule index zero. At that index the schedule ignores the hitting bound and the demand. This is consistent with the fact that the color comparison already makes every pair near.
-/

theorem single_color (k : Nat) (g C : Record) (H : Nat → Nat → Nat)
    (χ : Control) (eq : C (k+2) = 1) :
    fejerRate C H χ k g = 0 := by
  unfold fejerRate
  rw [eq]
  rfl

/-!
Exercise 25.5. Suppose a residual test is needed at precision equal to the duration itself. Use the additive hitting estimate and a quota of four. Compute the rate for growing durations and for constantly zero durations. Explain the difference.

Hint. Evaluate the demand function in each case before unfolding the schedule.

Solution. For growing durations the demand is n+1. We already computed the third ceiling as fourteen. For zero durations no extra delay is needed at any stage and the third ceiling is three. The latter upper estimate is valid but wasteful. A special treatment of zero duration at date zero could give zero immediately.
-/

theorem fejer_numbers :
    let χ : Control := fun _ _ d => d
    let C : Record := fun _ => 4
    fejerRate C additiveHit χ 0 growing = 14 ∧
    fejerRate C additiveHit χ 0 (fun _ => 0) = 3 := by decide

/-!
## 26. Checking the local Fejér estimate

### A nonexpansive step and an approximate fixed point

A general extraction is only as useful as the hypotheses we can establish in a concrete problem. In Chapter 25 the least familiar input was the local estimate. How can it be proved when the iteration is given by a map f and the tests concern its residual?

Begin with a scale at which two close links remain close at the same precision. Examples include the exact scale and agreement of observations through a specified number of digits. Such a scale satisfies the analogue of the ultrametric triangle inequality. Assume f preserves nearness at every level. We call this nonexpansiveness in the scale.

Lemma 26.1. If p is near f(p) at level l, an orbit that comes near p at level l stays near it at all later dates.

Proof. Induct from the time of entry. From closeness of the current point to p obtain closeness of the next point to f(p) by nonexpansiveness. Reverse the residual link and concatenate without loss. The level stays unchanged for an arbitrarily long iteration. A metric triangle inequality with a loss at each step would not justify this proof.
-/

def TransitiveScale {X : Type} (S : Scale X) : Prop :=
  ∀ k a b c, S.near k a b → S.near k b c → S.near k a c

def Nonexpansive {X : Type} (S : Scale X) (f : X → X) : Prop :=
  ∀ k a b, S.near k a b → S.near k (f a) (f b)

theorem preserve_ball {X : Type} {S : Scale X} {f : X → X}
    (tr : TransitiveScale S) (ne : Nonexpansive S f)
    (a p : X) (l n : Nat) (res : Residual S f l p)
    (inside : S.near l (orbit f a n) p) (i : Nat) (le : n ≤ i) :
    S.near l (orbit f a i) p := by
  induction i with
  | zero =>
    have e : n = 0 := by omega
    rw [e] at inside
    exact inside
  | succ i ih =>
    by_cases e : n = i+1
    · rw [e] at inside
      exact inside
    · exact tr l _ _ _ (ne l _ _ (ih (by omega))) (S.flip res)

/-!
### Two consequences at different strengths

Proposition 26.2. The residual tests are nested. Under the preceding assumptions, χ(k,n,d) = k+1 gives local Fejér control on every orbit.

Proof. Weaken a finer residual to obtain a coarser one. For the local estimate weaken the starting comparison by one level. The candidate passes precisely the residual test needed by the lemma at this level. The upper endpoint is never used. We have proved a stronger invariant than was requested.
-/

theorem residual_nested {X : Type} (S : Scale X) (f : X → X) :
    Nested (Residual S f) := fun _ _ _ le h => S.weaken le h

def fixedControl : Control := fun k _ _ => k+1

theorem ultrametric_fejer {X : Type} {S : Scale X} {f : X → X}
    (tr : TransitiveScale S) (ne : Nonexpansive S f) (a : X) :
    Fejer S (orbit f a) (Residual S f) fixedControl := by
  intro k n d p res start i l _
  exact preserve_ball tr ne a p (k+1) n res
    (S.weaken (Nat.le_succ _) start) i l

/-!
Theorem 26.3. Assume H supplies sufficiently late approximate fixed points along the orbit. A collision modulus now yields the schedule bound. In this special case H(k,0) already supplies a tail modulus, independently of the cover.

Proof. The first conclusion follows by substitution into the general theorem. For the second, choose a date n by H(k,0) and put p equal to the orbit point at n. Reflexivity gives entry to the ball. Every later point stays there at level k. Any two points beyond H(k,0) can be joined through p with no loss. This direct argument exposes a substantial improvement. We only needed an approximate fixed point once at each level.

Compare the roles of the approximate point in the two arguments. The general proof needed one point close to a possibly different earlier iterate. Here the point itself can serve as the starting iterate. Compactness had been paying for a comparison that reflexivity gives for free.
-/

theorem two_orbit_bounds {X : Type} {S : Scale X} {f : X → X}
    {a : X} {H : Nat → Nat → Nat} {C : Record}
    (tr : TransitiveScale S) (ne : Nonexpansive S f)
    (hit : HitBound (Residual S f) (orbit f a) H)
    (cover : CollisionMod S C) :
    MetaRate S (orbit f a) (fejerRate C H fixedControl) ∧
    Modulus S (orbit f a) (fun k => H k 0) := by
  refine ⟨fejer_rate (residual_nested S f) hit (ultrametric_fejer tr ne a) cover, ?_⟩
  intro k i j li lj
  obtain ⟨n,_,u,res⟩ := hit k 0
  have stay := preserve_ball tr ne a (orbit f a n) k n res (S.self _ _)
  exact tr k _ _ _ (stay i (Nat.le_trans u li)) (S.flip (stay j (Nat.le_trans u lj)))

/-!
Exercise 26.4. On the exact scale, verify transitivity and nonexpansiveness for an arbitrary map. Can a nontrivial two-cycle satisfy the residual hitting assumption?

Hint. The residual test on an exact scale is literal equality with the next point. Test the Boolean negation map.

Solution. Transitivity is equality transitivity. Any function preserves equality by congruence. Negation has no Boolean fixed point, so an alleged hit at level zero yields a contradiction by inspecting the value reached at that date. Finiteness and nonexpansiveness alone do not buy even one residual hit.
-/

theorem exact_laws {X : Type} (f : X → X) :
    TransitiveScale (exactScale X) ∧ Nonexpansive (exactScale X) f :=
  ⟨fun _ _ _ _ e d => Eq.trans e d,fun _ _ _ e => congrArg f e⟩

theorem cycle_misses (H : Nat → Nat → Nat) :
    ¬ HitBound (Residual (exactScale Bool) Bool.not) (orbit Bool.not true) H := by
  intro hit
  obtain ⟨i,_,_,e⟩ := hit 0 0
  change orbit Bool.not true i = Bool.not (orbit Bool.not true i) at e
  cases h : orbit Bool.not true i <;> simp [h] at e

/-!
Exercise 26.5. Prove that every contracting step is nonexpansive. Which of the two orbit bounds above can be recovered for a contraction even if the scale lacks transitivity?

Hint. Forget one digit after applying the step. For the second question recall the direct orbit argument.

Solution. The step delivers precision k+1 from k and weakening gives k. On a bounded scale the direct contraction proof of Chapter 20 gives a tail modulus and hence a metastability rate without any covering estimate. It is the rate k itself. This conclusion does not assert that every possible hitting bound works unchanged on a general scale.
-/

theorem contraction_comparison {X : Type} {S : Scale X} {f : X → X}
    (base : BoundedScale S) (step : Contracting S f) (a : X) :
    Nonexpansive S f ∧ Modulus S (orbit f a) (fun k => k) ∧
    MetaRate S (orbit f a) (fun k _ => k) :=
  ⟨fun k p q e => S.weaken (Nat.le_succ _) (step k p q e),
    orbit_modulus base step a,ignore_time (orbit_modulus base step a)⟩

/-!
## 27. An infinite example made of digits

### Building the space

Take an infinite line of switches. Reading a switch costs one unit. Two configurations agree at precision k if the first k switches have the same settings in both. We index switches from zero, so precision zero asks for no reading. An observer interested in position 37 needs precision 38.

The model is useful for three reasons. It has infinitely many different points. It allows completely explicit covering numbers, despite this infinitude. Finally a fixed point can be constructed one digit at a time. The same example will test the roles of completeness, covering and computability in the previous chapters.

Definition 27.1. A stream is a function from the natural numbers to Boolean values. Prefix agreement at k is pointwise equality at indices strictly below k.

Proposition 27.2. Prefix agreement is a bounded, separating, transitive scale.

Proof. Equality at each coordinate gives reflexivity, reversal and transitivity. To weaken accuracy restrict to a shorter prefix. The two-link scale rule follows by comparing both links at each coordinate in the shorter prefix. At level zero the set of required coordinates is empty. For separation choose accuracy i+1 to obtain equality at any specified coordinate i and apply function extensionality.
-/

abbrev Stream := Nat → Bool

def AgreeDigits (k : Nat) (x y : Stream) : Prop :=
  ∀ i, i < k → x i = y i

def digits : Scale Stream where
  near := AgreeDigits
  self := fun _ _ _ _ => rfl
  flip := fun h i l => (h i l).symm
  weaken := fun le h i l => h i (Nat.lt_of_lt_of_le l le)
  join := fun h d i l =>
    (h i (Nat.lt_succ_of_lt l)).trans (d i (Nat.lt_succ_of_lt l))

theorem digits_bounded : BoundedScale digits := by
  intro a b i h
  omega

theorem digits_trans : TransitiveScale digits :=
  fun _ _ _ _ e d i l => (e i l).trans (d i l)

theorem digits_separate : Separates digits := by
  intro a b h
  funext i
  exact h (i+1) i (Nat.lt_succ_self _)

/-!
### Constructing the limit without choosing a subsequence

Theorem 27.3. Given a sequence x of streams with Cauchy modulus M, define p(i) to be the i-th digit of x at time M(i+1). Then x converges to p with the same modulus M. In particular the scale is fast complete.

Proof. Fix k, a date n ≥ M(k) and a coordinate i < k. We want to compare x(n) with x(M(i+1)) at coordinate i. There is a small trap. The modulus need not be nondecreasing. Instead choose the later of M(k) and M(i+1) as an intermediate date. The comparison at precision k reaches that date from n, and the comparison at i+1 reaches the defining date for p(i). Transitivity of equality at the single digit finishes the proof.

Figure 13. The third digit uses accuracy three. Even if its entry date is later than the entry date for accuracy five, one common later reading links the two tests. Both tests include coordinate two.
-/

def diagonalStream (x : Nat → Stream) (M : Record) : Stream :=
  fun i => x (M (i+1)) i

theorem stream_limit {x : Nat → Stream} {M : Record} (h : Modulus digits x M) :
    ConvergesBy digits x (diagonalStream x M) M := by
  intro k n le i lt
  let t := max (M k) (M (i+1))
  have a := h k n t le (Nat.le_max_left _ _)
  have b := h (i+1) t (M (i+1)) (Nat.le_max_right _ _) (Nat.le_refl _)
  exact (a i lt).trans (b i (Nat.lt_succ_self _))

theorem digits_complete : FastComplete digits := by
  intro x h
  exact ⟨diagonalStream x (fun k => k), fun k => ⟨k,stream_limit h k⟩⟩

/-!
### An operator with a visible answer

Let prepend(b,x) write b in the first position and move every old switch one place to the right. The operation cannot read an old digit until the output request has passed position zero. It is therefore a contraction. Starting with all switches off and repeatedly inserting an on switch, a front of ones advances one place per step. No finite iterate is the limiting stream. There is no conflict with convergence because every fixed finite prefix eventually agrees.

Example 27.4. Prepending a fixed digit contracts the prefix scale. Its unique fixed point is the constant stream of that digit, approached from every initial stream with the identity modulus.

Proof. Separate coordinate zero from a successor coordinate. Zero always agrees. At a successor use the previous coordinate of the inputs. Prepending to the constant stream preserves that stream by inspection. The uniqueness and speed conclusions now follow from Chapter 20.
-/

def prepend (b : Bool) (x : Stream) : Stream
  | 0 => b
  | i+1 => x i

theorem prepend_step (b : Bool) : Contracting digits (prepend b) := by
  intro k a c h i l
  cases i with
  | zero => rfl
  | succ j => exact h j (by omega)

theorem prepend_fixed (b : Bool) : prepend b (fun _ => b) = (fun _ => b) := by
  funext i
  cases i <;> rfl

theorem prepend_limit (b : Bool) (x : Stream) :
    ConvergesBy digits (orbit (prepend b) x) (fun _ => b) (fun k => k) ∧
    ∀ p, prepend b p = p → (fun _ => b) = p :=
  ⟨fixed_speed digits_bounded (prepend_step b) x _ (prepend_fixed b),
   fun _ h => fixed_unique digits_bounded digits_separate
     (prepend_step b) (prepend_fixed b) h⟩

/-!
Exercise 27.5. Show that the identity modulus is optimal for the orbit inserting true into the constantly false seed. In particular no finite iterate is the limit.

Hint. Read the switch just beyond the advancing front.

Solution. At time n the switch with index n is still false. This is true initially and the recursion for prepending turns the successor claim into the previous one. Accuracy k at a date n < k would compare this very switch with true. An equality of the entire streams gives the same impossible comparison.
-/

def front : Nat → Stream := orbit (prepend true) (fun _ => false)

theorem next_false (n : Nat) : front n n = false := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem optimal_digits (n k : Nat) (l : n < k) :
    ¬ digits.near k (front n) (fun _ => true) ∧ front n ≠ (fun _ => true) := by
  have bad : front n n ≠ true := by simp [next_false]
  exact ⟨fun h => bad (h n l),fun e => bad (congrFun e n)⟩

/-!
Exercise 27.6. Remove the first digit instead. Derive a precision requirement for this operation, and exhibit a failure of nonexpansiveness.

Hint. An output request for the first k positions reaches input position k.

Solution. Asking for k+1 input digits covers every requested successor coordinate. For failure at level one take two streams beginning with false and followed respectively by constant false and constant true. Deletion exposes the disagreement at the very first coordinate.
-/

def deleteHead (x : Stream) : Stream := fun i => x (i+1)

theorem deletion_price :
    UniformMap digits digits deleteHead (fun k => k+1) ∧
    ¬ Nonexpansive digits deleteHead := by
  constructor
  · intro k a b h i l
    exact h (i+1) (show i+1 < k+1 by omega)
  · intro ne
    let a : Stream := fun _ => false
    let b := prepend false (fun _ => true)
    have e : digits.near 1 a b := by
      intro i l
      rw [show i = 0 by omega]
      rfl
    have v : false = true := ne 1 a b e 0 (by decide)
    cases v

/-!
## 28. Pricing finite information

### Naming a prefix with one natural number

For the stream of Chapter 27 choose a prefix length k. Reading it gives one of two possibilities at every position. A binary label for that prefix supplies a concrete instance of the codebook used earlier. We build the label by reading from left to right, doubling the accumulated value and adding the next digit. In particular, leading zero digits matter to the interpretation even though the integer label discards them. The length must be supplied separately.

Definition 28.1. The label of the empty prefix is zero. Append a false digit by doubling the label and a true digit by doubling and adding one.

Lemma 28.2. The label at length k is strictly below 2 to the power k. Labels agree at that length exactly when all k digits agree.

Proof. At each successor the largest new label is twice the old maximum plus one, still strictly below twice its old upper bound. To recover a prefix from equal labels, distinguish the two possible last digits of each. Unequal last digits give unequal parities. Equal ones allow cancellation and division by two. The induction hypothesis handles the earlier digits. Conversely two agreeing prefixes have the same shorter label and the same last digit. Append them.

The label two has different meanings at lengths two and three. The respective readings are true then false, and false then true then false. Equating those labels would not justify even one common digit. The specific length in the soundness statement prevents this mistake.
-/

def bitVal (b : Bool) : Nat := if b then 1 else 0

def labelOf (x : Stream) : Record
  | 0 => 0
  | k+1 => 2 * labelOf x k + bitVal (x k)

theorem label_range (x : Stream) (k : Nat) : labelOf x k < 2^k := by
  induction k with
  | zero => simp [labelOf]
  | succ k ih =>
    rw [labelOf,Nat.pow_succ]
    unfold bitVal
    split <;> omega

theorem last_bit {a b : Nat} {p q : Bool}
    (e : 2*a + bitVal p = 2*b + bitVal q) : a = b ∧ p = q := by
  cases p <;> cases q <;> simp [bitVal] at * <;> omega

theorem label_exact (x y : Stream) (k : Nat) :
    labelOf x k = labelOf y k ↔ AgreeDigits k x y := by
  induction k with
  | zero =>
    constructor
    · intro _ i h
      omega
    · intro _
      rfl
  | succ k ih =>
    rw [labelOf,labelOf]
    constructor
    · intro e i l
      obtain ⟨same,bit⟩ := last_bit e
      by_cases eq : i = k
      · rw [eq]
        exact bit
      · exact ih.mp same i (by omega)
    · intro h
      have d := ih.mpr (fun i l => h i (by omega))
      rw [d,h k (Nat.lt_succ_self k)]

/-!
### Sampling an arbitrary family

Theorem 28.3. Any list of 2 to the power k plus one streams contains an ordered pair of distinct positions whose streams agree on their first k digits. The comparison requires no knowledge of digits beyond k−1.

Proof. Package the computed labels as a codebook. Apply the pair theorem. The recursion for the labels at k uses only smaller indices, as also confirmed by the reverse direction of the label lemma. The bound counts positions in the sample. Each position may separately require k switch observations to obtain its label.

An implementation which recomputes each label every time a pair is tested may make many more observations. Storing one label per position before the pair search caps the number of digit reads at the number of positions times k. This last statement describes a proposed implementation, not an operation count for Lean evaluation.
-/

def streamBook : Codebook digits where
  quota := fun k => 2^k
  color := fun k x => labelOf x k
  limit := fun k x => label_range x k
  sound := fun k x y => (label_exact x y k).mp

theorem stream_cover : CollisionMod digits (fun k => 2^k) :=
  quota_mod streamBook

theorem stream_search (x : Nat → Stream) (k : Nat) :
    let p := closePair streamBook k x
    p.1 < p.2 ∧ p.2 ≤ 2^k ∧ AgreeDigits k (x p.1) (x p.2) :=
  close_pair_spec streamBook k x

/-!
### Recovering a concrete estimate from the general theorem

Example 28.4. Apply the Fejér theorem to prepending true with its residual tests. The hitting estimate can take the larger of the requested precision and the starting date. Use collision quota 2 to the power k at level k. What is the bound for requested precision one?

The demand is constantly two. The collision request is at precision three, so its quota is eight. The first ceiling is two, then each advance adds one. The seventh ceiling is eight. Direct comparison to the fixed point, or the orbit modulus, gives a tail estimate of one. This experiment separates the cost of the general reduction from the intrinsic cost of the problem.
-/

def instantHit (l a : Nat) : Nat := max l a

theorem prefix_fejer (x : Stream) :
    MetaRate digits (orbit (prepend true) x)
      (fejerRate (fun k => 2^k) instantHit fixedControl) := by
  have ne := (contraction_comparison digits_bounded (prepend_step true) x).1
  apply fejer_rate (residual_nested digits (prepend true)) _
    (ultrametric_fejer digits_trans ne x) stream_cover
  intro l a
  exact ⟨max l a, Nat.le_max_right _ _, Nat.le_refl _,
    approximate_fixed digits_bounded (prepend_step true) x l _ (Nat.le_max_left _ _)⟩

theorem price_one (g : Record) :
    fejerRate (fun k => 2^k) instantHit fixedControl 1 g = 8 := by
  change schedule instantHit (fun _ => 2) 7 = 8
  have e : ∀ i, envelope (fun _ => 2) i = 2 := by
    intro i
    induction i with
    | zero => rfl
    | succ j ih => simp [envelope, ih]
  simp [schedule, advance, instantHit, e]

/-!
Exercise 28.5. On the advancing front, compute the first four labels at length two and the pair returned by the bounded search using quota four. Why is a repetition forced particularly early?

Hint. The search scans from the largest index. The front stops changing within the observed prefix after only two steps.

Solution. The labels at times zero through three are zero, two, three, three. At time four the label is still three. The implementation takes the largest right endpoint admitting a mate, then the largest earlier mate. It therefore returns positions three and four, although two and three also work.
-/

theorem front_pair :
    [0,1,2,3].map (fun i => labelOf (front i) 2) = [0,2,3,3] ∧
      closePair streamBook 2 front = (3,4) := by decide

/-!
Exercise 28.6. Replace each digit of a stream by the opposite digit. Find a modulus in both directions and prove that the operation is its own inverse. Does the original collision quota still work for the transformed sample?

Hint. A bitwise operation reads the same coordinate it writes.

Solution. Agreement of input bits implies agreement after negation. Double negation on Boolean values is the identity, so the same requirement k also works backwards. The cover proof applies to every sample, and in particular to the transformed one. The same pair of positions that worked before transformation still works.
-/

def complementDigits (x : Stream) : Stream := fun i => !(x i)

theorem complement_involution (x : Stream) :
    complementDigits (complementDigits x) = x := by
  funext i
  simp [complementDigits]

theorem complement_near (k : Nat) (x y : Stream) :
    digits.near k (complementDigits x) (complementDigits y) ↔
      digits.near k x y := by
  have ne : Nonexpansive digits complementDigits :=
    fun _ _ _ h i l => congrArg Bool.not (h i l)
  constructor
  · intro h
    have v := ne k _ _ h
    rw [complement_involution,complement_involution] at v
    exact v
  · exact ne k x y

/-!
## 29. Long windows for nonexpansive maps

### Separating two sources of error

Return to an arbitrary precision scale. Successive uses of the two-link rule consume accuracy. Trying to keep a point p inside a ball by comparing one step at a time would also consume precision from the initial comparison. That comparison came from a fixed collision quota. Letting its precision depend on the duration might make the entire schedule depend on its own output.

There is another way. From time n let the candidate p travel under the same map as the original orbit. Compare two moving points using nonexpansiveness. This preserves the accuracy of the initial comparison for free. Separately compare the moving candidate with its starting point. Only this second task consumes the residual accuracy, whose required level we are allowed to increase with duration.

Figure 14. The upper row continues the orbit. The lower row starts afresh at p. The vertical comparisons cost no accuracy under a nonexpansive step. The long lower comparison is paid for by the residual test.

Lemma 29.1. If the orbit at n is near p at level l, then the orbit at n+t is near the t-th iterate of p at the same level. In addition, if p passes the residual test at l+t, the t-th iterate of p is near p at level l.

Proof. For the first comparison simply apply nonexpansiveness t times. For the second use induction on t with l free. For t+1 the induction hypothesis at level l+1 compares the t-th iterate to p. Nonexpansiveness compares their images. The residual premise weakened to level l+1 compares f(p) back to p. Joining loses one level and leaves exactly l. At time zero use reflexivity.
-/

theorem travel_together {X : Type} {S : Scale X} {f : X → X}
    (ne : Nonexpansive S f) (x p : X) (n l : Nat)
    (h : S.near l (orbit f x n) p) (t : Nat) :
    S.near l (orbit f x (n+t)) (orbit f p t) := by
  induction t with
  | zero => exact h
  | succ t ih => exact ne _ _ _ ih

theorem travel_cost {X : Type} {S : Scale X} {f : X → X}
    (ne : Nonexpansive S f) (p : X) (l t : Nat)
    (h : Residual S f (l+t) p) : S.near l (orbit f p t) p := by
  induction t generalizing l with
  | zero => exact S.self _ _
  | succ t ih =>
    have e : Residual S f (l+1+t) p := by
      rw [show l+1+t = l+(t+1) by omega]
      exact h
    have a := ne _ _ _ (ih (l+1) e)
    have b : S.near (l+1) p (f p) :=
      S.weaken (show l+1 ≤ l+(t+1) by omega) h
    exact S.join a (S.flip b)

/-!
### The duration appears in only one input

Theorem 29.2. For a nonexpansive step on any scale and residual tests, the local Fejér control χ(k,n,d) = k+2+d suffices. Consequently the schedule theorem applies whenever we have a collision modulus and residual hitting bound.

Proof. Write i in the window as n+t with t ≤ d. Weaken the residual test to k+2+t and apply both parts of the lemma at level k+2. Join the two links at the moving point. This gives the desired level k+1, uniformly for every i in the block. Residual tests are nested, completing the hypotheses of the earlier theorem.

The precision k+2 used by the cover is independent of d. This is what makes it possible to evaluate the size of the candidate list before any of the window lengths in that list are known.
-/

def linearControl : Control := fun k _ d => k+2+d

theorem linear_fejer {X : Type} {S : Scale X} {f : X → X}
    (ne : Nonexpansive S f) (x : X) :
    Fejer S (orbit f x) (Residual S f) linearControl := by
  intro k n d p h close i l u
  let t := i-n
  have e : i = n+t := by unfold t; omega
  have v : Residual S f (k+2+t) p :=
    residual_nested S f _ (k+2+d) p (by omega) h
  rw [e]
  exact S.join (travel_together ne x p n _ close t)
    (travel_cost ne p (k+2) t v)

theorem nonexpansive_bound {X : Type} {S : Scale X} {f : X → X}
    {x : X} {C : Record} {H : Nat → Nat → Nat}
    (ne : Nonexpansive S f) (hit : HitBound (Residual S f) (orbit f x) H)
    (cover : CollisionMod S C) :
    MetaRate S (orbit f x) (fejerRate C H linearControl) :=
  fejer_rate (residual_nested S f) hit (linear_fejer ne x) cover

/-!
### From a single hit to a late hit

Exercise 29.3. For an orbit of a nonexpansive map, prove that once a residual test is met it is met at every later date. Deduce a late hitting bound from a function M bounding the first hit at each level.

Hint. Apply the map to both sides of the residual comparison. Then choose the larger of the requested start and the first-hit bound.

Solution. If two consecutive iterates are near, their images are near and are again consecutive. Induction gives persistence. A successful date bounded by M(l) is therefore followed by a success at max(a,M(l)). No monotonicity in the precision variable is involved.
-/

theorem persistent_hit {X : Type} {S : Scale X} {f : X → X}
    (ne : Nonexpansive S f) (x : X) (l n : Nat)
    (ok : Residual S f l (orbit f x n)) (i : Nat) (le : n ≤ i) :
    Residual S f l (orbit f x i) := by
  induction i with
  | zero =>
    rw [show n = 0 by omega] at ok
    exact ok
  | succ i ih =>
    by_cases e : n = i+1
    · rw [e] at ok
      exact ok
    · exact ne l _ _ (ih (by omega))

theorem first_to_late {X : Type} {S : Scale X} {f : X → X}
    (ne : Nonexpansive S f) (x : X) (M : Record)
    (first : ∀ l, ∃ n, n ≤ M l ∧ Residual S f l (orbit f x n)) :
    HitBound (Residual S f) (orbit f x) (fun l a => max a (M l)) := by
  intro l a
  obtain ⟨n,b,v⟩ := first l
  exact ⟨max a (M l),by omega,Nat.le_refl _,
    persistent_hit ne x l n v _ (by omega)⟩

/-!
Exercise 29.4. Remove the cover entirely when the requester gives an advance ceiling D on all durations. Assume the same first-hit estimate.

Hint. Start at a point whose own residual is accurate enough for the largest allowed window. Its comparison to itself costs nothing.

Solution. Set n to M(k+2+D). Persistence gives the residual test at n and weakening gives the test for g(n). Use x(n) as the approximate fixed point. The local estimate and the two-link rule give a good block. Unlike the earlier schedule, the answer is now independent of the detailed shape of the request. Its dependence on D is essential to this particular construction.
-/

theorem capped_requests {X : Type} {S : Scale X} {f : X → X}
    (ne : Nonexpansive S f) (x : X) (M : Record)
    (first : ∀ l, ∃ n, n ≤ M l ∧ Residual S f l (orbit f x n))
    (k D : Nat) (g : Record) (cap : ∀ i, g i ≤ D) :
    let n := M (k+2+D)
    Window S (orbit f x) k n (reach g n) := by
  intro n
  obtain ⟨i,l,h⟩ := first (k+2+D)
  have ok := persistent_hit ne x _ i h n l
  have le := cap n
  have r := residual_nested S f (k+2+g n) (k+2+D) _ (by omega) ok
  exact via_center S _ (orbit f x n) k n _
    (linear_fejer ne x k n (g n) _ r (S.self _ _))

/-!
## 30. Balancing the error calculation

### Addition in a different order

The linear control of the last chapter is expensive. A block of length 1024 asks for 1024 additional levels of residual precision. Examine the proof closely. It adds one link to an already long chain. The final link must be accurate, but the first link is carried through every addition. A balanced arrangement of the same links reduces the depth of the calculation.

At the leaves put consecutive comparisons at precision l+h. At each internal vertex join its two children and spend one precision level. A binary tree of height h reaches across as many as 2 to the power h steps. We can handle shorter chains by splitting into two pieces of at most half the capacity each. A piece may even be empty.

Figure 15. Eight links can be joined in three rounds. Each horizontal row represents a common level of precision. Every leaf loses three levels on its way to the root.

Theorem 30.1. Let a sequence have consecutive links near at level l+h. Two entries at distance at most 2 to the power h in time are near at level l.

Proof. Induct on h with l and the starting date free. At height zero the distance is zero or one. Use reflexivity or the link hypothesis. For the successor step split a distance d into u, the smaller of d and the previous capacity, and v = d−u. Both are at most the previous capacity. Apply the induction hypothesis at level l+1 to the piece starting at n and the piece starting at n+u. The required link precision is unchanged since (l+1)+h equals l+(h+1). Join.
-/

def Links {X : Type} (S : Scale X) (x : Nat → X) (l : Nat) : Prop :=
  ∀ n, S.near l (x n) (x (n+1))

theorem balanced_chain {X : Type} {S : Scale X} {x : Nat → X}
    (h l : Nat) (links : Links S x (l+h)) (n d : Nat)
    (len : d ≤ 2^h) : S.near l (x n) (x (n+d)) := by
  induction h generalizing l n d with
  | zero =>
    change d ≤ 1 at len
    rcases (show d = 0 ∨ d = 1 by omega) with e | e
    · rw [e]
      exact S.self _ _
    · rw [e]
      exact links n
  | succ h ih =>
    rw [Nat.pow_succ] at len
    let u := min d (2^h)
    let v := d-u
    have lu : u ≤ 2^h := by unfold u; omega
    have lv : v ≤ 2^h := by unfold v u; omega
    have e : n+d = n+u+v := by unfold v u; omega
    have w : Links S x (l+1+h) := by
      rw [show l+1+h = l+(h+1) by omega]
      exact links
    rw [e]
    exact S.join (ih (l+1) w n u lu) (ih (l+1) w (n+u) v lv)

/-!
### How many rounds?

Definition 30.2. Define depth(d) as the first stage at which the sequence of capacities one, two, four, eight and so on reaches d. We give a recursive program which either reuses the current stage or increases it by one as the required length increases by one.

Lemma 30.3. The computed stage suffices and no smaller stage suffices.

Proof. Initially capacity one covers distance zero and zero is the smallest natural index. When the old stage still suffices, its minimality at the weaker request implies minimality now. Otherwise its capacity equals the old request, so doubling covers the next request, using positivity of powers of two. Any proposed stage for the new request was already large enough for the old one and cannot equal the old stage. This gives the strict increase required.
-/

def depth : Record
  | 0 => 0
  | d+1 => if d+1 ≤ 2^(depth d) then depth d else depth d + 1

theorem depth_spec (d : Nat) :
    d ≤ 2^(depth d) ∧ ∀ h : Nat, d ≤ 2^h → depth d ≤ h := by
  induction d with
  | zero => exact ⟨Nat.zero_le _,fun _ _ => Nat.zero_le _⟩
  | succ d ih =>
    rw [depth]
    split
    · rename_i ok
      exact ⟨ok,fun h l => ih.2 h (by omega)⟩
    · rename_i no
      constructor
      · have p : 0 < (2:Nat)^(depth d) := Nat.pow_pos (by decide)
        rw [Nat.pow_succ]
        have u := ih.1
        omega
      · intro h le
        have small := ih.2 h (by omega)
        have ne : depth d ≠ h := fun e => no (e.symm ▸ le)
        omega

/-!
### Replacing the expensive premise

Theorem 30.4. In the nonexpansive orbit estimate one may replace the duration term d by depth(d). At duration 1024 the extra demand is ten.

Proof. A sufficiently small residual of p bounds every consecutive link of its own orbit by persistence. Apply the balanced estimate from time zero to the distance travelled. The original orbit travels alongside this one at unchanged precision. As before join through the moving point. All remaining hypotheses of the schedule theorem are unchanged.

The logarithmic improvement concerns a precision request. A provider might use a highly nonmonotone function H. Comparing final bounds requires either knowing something about H or replacing it by appropriate majorants. Smaller precision indices alone do not prove an inequality between two complete search schedules.
-/

def logControl : Control := fun k _ d => k+2+depth d

theorem balanced_fejer {X : Type} {S : Scale X} {f : X → X}
    (ne : Nonexpansive S f) (x : X) :
    Fejer S (orbit f x) (Residual S f) logControl := by
  intro k n d p h close i l u
  have links : Links S (orbit f p) (k+2+depth d) := by
    intro j
    exact persistent_hit ne p _ 0 h j (Nat.zero_le _)
  have inside : i-n ≤ 2^(depth d) :=
    Nat.le_trans (by omega) (depth_spec d).1
  have path := balanced_chain (depth d) (k+2) links 0 (i-n) inside
  rw [Nat.zero_add] at path
  have a := travel_together ne x p n _ close (i-n)
  rw [show n + (i-n) = i by omega] at a
  exact S.join a (S.flip path)

theorem logarithmic_bound {X : Type} {S : Scale X} {f : X → X}
    {x : X} {C : Record} {H : Nat → Nat → Nat}
    (ne : Nonexpansive S f) (hit : HitBound (Residual S f) (orbit f x) H)
    (cover : CollisionMod S C) :
    MetaRate S (orbit f x) (fejerRate C H logControl) :=
  fejer_rate (residual_nested S f) hit (balanced_fejer ne x) cover

/-!
Exercise 30.5. Verify the level counts for lengths zero through nine. Prove that depth of 1024 is ten without making the recursive program reduce a thousand times.

Hint. For the large case use minimality to bound the answer above. Exclude the nine smaller positive capacities and capacity one by a monotonicity argument.

Solution. The successive depths are zero, zero, one, two, two, three, three, three, three, four. For 1024 the tenth power suffices. If the index were at most nine, monotonicity of powers would give capacity at most 512, contrary to sufficiency.
-/

theorem short_depths :
    [0,1,2,3,4,5,6,7,8,9].map depth = [0,0,1,2,2,3,3,3,3,4] := by decide

theorem binary_power (i j : Nat) (h : i ≤ j) : (2:Nat)^i ≤ 2^j := by
  induction j with
  | zero =>
    rw [show i = 0 by omega]
    exact Nat.le_refl _
  | succ j ih =>
    by_cases eq : i = j+1
    · rw [eq]
      exact Nat.le_refl _
    · have a := ih (by omega)
      rw [Nat.pow_succ]
      omega

theorem depth_1024 : depth 1024 = 10 := by
  have upper := (depth_spec 1024).2 10 (by decide)
  have lower : ¬ depth 1024 ≤ 9 := by
    intro e
    have h : 1024 ≤ (2:Nat)^9 :=
      Nat.le_trans (depth_spec 1024).1 (binary_power _ _ e)
    exact absurd h (by decide)
  omega

/-!
Exercise 30.6. Prove monotonicity of depth directly from its specification. Why is this useful when a requester reveals only an upper bound for the duration?

Hint. A large enough tree for the longer chain also fits the shorter one.

Solution. Use the sufficiency half at the larger duration and the minimality half at the smaller one. Thus a uniform cap D permits pricing every residual test at k+2+depth(D). We can let the user choose a shorter duration after the estimate is computed.
-/

theorem depth_mono : Nondecreasing depth := by
  intro a b le
  exact (depth_spec a).2 _ (Nat.le_trans le (depth_spec b).1)

theorem log_cap (k n d D : Nat) (le : d ≤ D) :
    logControl k n d ≤ k+2+depth D :=
  Nat.add_le_add_left (depth_mono d D le) _

/-!
## 31. A common date for most observers

### A finite probability problem

Each row of a laboratory notebook is a possible history. Each column records whether one proposed window fails in that history. A one means failure and a zero means success. Choose a row uniformly from a nonempty list of N histories. If a column contains e failures, the chance that it fails is e divided by N. This elementary model lets us study the exchange of a date and an exceptional set without importing a theory of integration.

Suppose each row has at most b failures, but the failures can be in different columns. We seek one column with fewer than q failing rows. The good column must be chosen before the random history is revealed. Selecting the first successful column in each row does not solve that problem.

Example 31.1. Consider four histories and three candidate dates. The first two histories fail only at the first date. The third fails only at the second, and the last only at the third. Each row has one failure. Every date fails somewhere. Nevertheless two dates have only one failure each.

Figure 16. Counting by rows gives four marked cells. Counting by columns gives two, one and one. The shaded column is a valid choice for tolerance fewer than two failures.

### Finite interchange from first principles

Lemma 31.2. For any table of natural charges, the sum of the row totals equals the sum of the column totals.

Proof. Use the mass operation of Chapter 21 to sum an initial segment. First prove that the sum of a pointwise sum is the sum of the two totals. This is induction on the number of entries, regrouping the last two terms. Then induct on the number of rows. Adding one row increases the vector of column totals by exactly that row. Apply the pointwise result. Neither integrability nor a passage to a limit is involved.
-/

def total (n : Nat) (x : Record) : Nat := mass x 0 n

theorem total_next (n : Nat) (x : Record) :
    total (n+1) x = total n x + x n := by
  simp [total,mass]

theorem total_const (n b : Nat) : total n (fun _ => b) = n*b := by
  induction n with
  | zero => simp [total,mass]
  | succ n ih => rw [total_next,ih,Nat.succ_mul]

theorem total_add (n : Nat) (x y : Record) :
    total n (fun i => x i + y i) = total n x + total n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total_next,total_next n x,total_next n y,ih]
    change total n x + total n y + (x n + y n) =
      total n x + x n + (total n y + y n)
    omega

abbrev Table := Nat → Nat → Nat

theorem interchange (a : Table) (N T : Nat) :
    total N (fun i => total T (a i)) =
      total T (fun j => total N (fun i => a i j)) := by
  induction N with
  | zero =>
    change 0 = total T (fun _ => 0)
    rw [total_const,Nat.mul_zero]
  | succ N ih =>
    rw [total_next,ih]
    have e : (fun j => total (N+1) (fun i => a i j)) =
        (fun j => total N (fun i => a i j) + a N j) := by
      funext j
      rw [total_next]
    rw [e]
    exact (total_add T (fun j => total N (fun i => a i j)) (a N)).symm

/-!
### The strict budget

Theorem 31.3. Assume the row total is bounded by b for every row under consideration. If Tq > Nb, one of the first T columns has total strictly below q.

Proof. If each column had total at least q, then summing over columns would give at least Tq. The row estimate sums to at most Nb. Interchange contradicts the strict inequality. We have obtained a deterministic conclusion. Interpreting unit charges as indicators turns it into a probability estimate.

For the four histories above take T = 3, q = 2 and b = 1. We compare six with four. A column with fewer than two failures exists and hence the probability of failure at that date is at most one quarter. For q = 1 we compare three with four, so the argument makes no promise. Indeed there is no perfect column.
-/

theorem total_order (n : Nat) (x y : Record) (le : ∀ i, i < n → x i ≤ y i) :
    total n x ≤ total n y := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [total_next,total_next]
    exact Nat.add_le_add (ih (fun i h => le i (by omega))) (le n (by omega))

theorem few_exceptions (a : Table) (N T b q : Nat)
    (rows : ∀ i, i < N → total T (a i) ≤ b)
    (room : N*b < T*q) :
    ∃ j, j < T ∧ total N (fun i => a i j) < q := by
  apply Classical.byContradiction
  intro no
  have u := total_order N (fun i => total T (a i)) (fun _ => b) rows
  have l := total_order T (fun _ => q)
    (fun j => total N (fun i => a i j))
    (fun j hj => Nat.le_of_not_lt (fun e => no ⟨j,hj,e⟩))
  rw [total_const,interchange] at u
  rw [total_const] at l
  exact (Nat.not_le.mpr room) (Nat.le_trans l u)

/-!
Exercise 31.4. Encode the four histories and check all column counts. Then test replacing strict budget slack by equality on the two by two identity table.

Hint. Encode each row by its unique failure column. For equality request a column with no failures.

Solution. The first table yields the vector two, one, one. In the identity table both row sums equal one and both column sums equal one. With two dates, two rows and q = b = 1 the budgets agree. The proposed conclusion of fewer than one failure is false in each column.
-/

def notebook (i j : Nat) : Nat := if i-1 = j then 1 else 0

theorem notebook_totals :
    [0,1,2,3].map (fun i => total 3 (notebook i)) = [1,1,1,1] ∧
    [0,1,2].map (fun j => total 4 (fun i => notebook i j)) = [2,1,1] := by decide

def identityTable (i j : Nat) : Nat := if i = j then 1 else 0

theorem no_slack :
    (∀ i, i < 2 → total 2 (identityTable i) = 1) ∧
    ∀ j, j < 2 → total 2 (fun i => identityTable i j) = 1 := by
  constructor <;> intro i h <;>
    rcases (show i = 0 ∨ i = 1 by omega) with e | e <;> rw [e] <;> rfl

/-!
Exercise 31.5. Remove the common row bound and allow a separate price for every history. Which part of the proof changes?

Hint. Keep the column lower bound unchanged.

Solution. Compare the row totals to the vector of prices and sum. If this sum is strictly less than Tq, the same contradiction applies. Replacing every price by the maximum is a possible loss. For example a single expensive history affects the sum only once.
-/

theorem varied_prices (a : Table) (N T q : Nat) (b : Record)
    (rows : ∀ i, i < N → total T (a i) ≤ b i)
    (room : total N b < T*q) :
    ∃ j, j < T ∧ total N (fun i => a i j) < q := by
  apply Classical.byContradiction
  intro no
  have u := total_order N (fun i => total T (a i)) b rows
  have l := total_order T (fun _ => q)
    (fun j => total N (fun i => a i j))
    (fun j hj => Nat.le_of_not_lt (fun e => no ⟨j,hj,e⟩))
  rw [interchange] at u
  rw [total_const] at l
  exact (Nat.not_le.mpr room) (Nat.le_trans l u)

/-!
## 32. A finite probabilistic extraction

### The exceptional set depends on the window

Let the N histories be falling records with possibly different starting heights. A window is bad for a history when it contains a change in that record. Given a positive tolerance q in numbers of histories, we want a start where fewer than q histories are bad. We do not ask for a fixed exceptional set that works for all future challenges.

For a proposed duration rule use the familiar walk. A column now stands for a test number j. Its physical date is the j-th walk address. In each row a failure spends a unit of the row’s initial height. This gives exactly the table required in the preceding chapter.

Definition 32.1. The flag at date n is zero when the endpoint readings agree and one otherwise. The failure table at test j is the column of flags evaluated at the j-th address.

Lemma 32.2. On a falling record, a zero flag means a quiet window. The sum of the first T flags along a walk plus the reading at the next address is bounded by the reading at the initial address.

Proof. The first assertion is the endpoint criterion together with the two cases in the definition of the flag. For the second, start at T = 0. At each successor step the endpoint reading is at most the starting reading. If the two differ, integrality makes the drop at least one, paying for the new flag. The last observation at stage T becomes the first observation at the next stage.
-/

def flag (f g : Record) (n : Nat) : Nat :=
  if f (reach g n) = f n then 0 else 1

def failTable (x : Nat → Record) (g : Record) (a : Nat) : Table :=
  fun i j => flag (x i) g (walk g a j)

theorem flag_zero {f : Record} (h : Falling f) (g : Record) (n : Nat) :
    flag f g n = 0 ↔ Quiet f g n := by
  rw [endpoints h]
  unfold flag reach
  split <;> simp_all

theorem flag_cost {f : Record} (h : Falling f) (g : Record) (n : Nat) :
    flag f g n + f (reach g n) ≤ f n := by
  have le := h n (reach g n) (by unfold reach; omega)
  unfold flag
  split <;> omega

theorem flag_sum {f : Record} (h : Falling f) (g : Record) (a T : Nat) :
    total T (fun j => flag f g (walk g a j)) + f (walk g a T) ≤ f a := by
  induction T with
  | zero => simp [walk,total,mass]
  | succ T ih =>
    rw [total_next]
    let n := walk g a T
    have d := flag_cost h g n
    change total T (fun j => flag f g (walk g a j)) +
      flag f g n + f (reach g n) ≤ f a
    unfold n at *
    omega

/-!
### A column of low risk

Theorem 32.3. Let B be the sum of the initial heights at a. Let q be positive. Among the first B divided by q, rounded down, plus one tests there is a date with fewer than q failing histories. Its start is at most the walk address of index B divided by q, rounded down.

Proof. The mass estimate bounds each row by its initial height. Use the varying-price theorem. To check its strict hypothesis, split B into q times its quotient and a remainder below q. Increasing the quotient by one therefore purchases a strictly larger budget. The returned test has index below that increased quotient. Monotonicity of the walk gives the promised bound on its date.

For ten equally weighted histories of initial height one and an allowance of at most two bad histories, take q = 3. Four tests suffice. The estimate for a perfectly good column would use eleven tests. For the growing duration rule these two estimates place the last candidate dates at seven and 1023 respectively.
-/

theorem next_multiple (B q : Nat) (pos : 0 < q) :
    B < (B/q+1)*q := by
  have e := Nat.mod_add_div B q
  have r := Nat.mod_lt B pos
  rw [Nat.succ_mul,Nat.mul_comm (B/q) q]
  omega

def stockSum (x : Nat → Record) (N a : Nat) : Nat :=
  total N (fun i => x i a)

theorem risk_bound (x : Nat → Record) (N a q : Nat) (pos : 0 < q)
    (fall : ∀ i, i < N → Falling (x i)) (g : Record) :
    ∃ n, a ≤ n ∧ n ≤ walk g a (stockSum x N a / q) ∧
      total N (fun i => flag (x i) g n) < q := by
  let B := stockSum x N a
  let T := B/q+1
  have rows : ∀ i, i < N → total T (failTable x g a i) ≤ x i a := by
    intro i l
    have h := flag_sum (fall i l) g a T
    exact Nat.le_trans (Nat.le_add_right _ _) h
  obtain ⟨j,l,r⟩ := varied_prices (failTable x g a) N T q
    (fun i => x i a) rows (next_multiple B q pos)
  have u : j ≤ B/q := Nat.le_of_lt_succ l
  exact ⟨walk g a j, walk_mono g a 0 j (Nat.zero_le _),
    walk_mono g a j _ u,r⟩

theorem risk_prices :
    walk growing 0 (10/3) = 7 ∧ walk growing 0 (10/1) = 1023 := by
  have a := growing_walk 3
  have b := growing_walk 10
  change walk growing 0 3 = 7 ∧ walk growing 0 10 = 1023
  omega

/-!
### Interpreting the probability statement

For a nonempty uniform sample the fraction of failing histories is its count divided by N. The theorem is expressed in counts so that strictness is exact and there is no rounding of real numbers. To demand strictly less than a tenth with N = 100 take q = 10. For at most a tenth take q = 11. For histories having positive integer weights one may repeat a row once per unit weight and interpret the new denominator as total weight. If weights are arbitrary real numbers or the sample is infinite, the finite argument alone is insufficient.

Exercise 32.4. Realize the failure table of Chapter 31 by falling histories and a common walk. Is there a single history whose removal makes all three candidate dates work perfectly?

Hint. Delay the drop in row i until just after i−1 using truncated subtraction. Inspect the first two rows.

Solution. On the unit walk each endpoint comparison sees exactly the drop at its own left date. Each row therefore matches the previous table at all indices. Rows zero and one both fail at the first date, so removing only one row cannot suffice. At the other two dates the offending rows are different again.
-/

theorem unit_walk (j : Nat) : walk (fun _ => 1) 0 j = j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [walk,ih]

def histories (i : Nat) : Record := delay (i-1)

theorem realized (i j : Nat) :
    failTable histories (fun _ => 1) 0 i j = notebook i j := by
  unfold failTable
  rw [unit_walk]
  change (if delay (i-1) (j+1) = delay (i-1) j then 0 else 1) = notebook i j
  rcases (show j < i-1 ∨ j = i-1 ∨ i-1 < j by omega) with l | l | l
  · simp [notebook,delay,show j+1 ≤ i-1 by omega,show j ≤ i-1 by omega,show i-1 ≠ j by omega]
  · rw [l]
    simp [notebook,delay]
  · simp [notebook,delay,show ¬ j+1 ≤ i-1 by omega,show ¬ j ≤ i-1 by omega,show i-1 ≠ j by omega]

theorem one_not_enough (r : Nat) :
    ∃ i, i < 4 ∧ i ≠ r ∧ notebook i 0 = 1 := by
  by_cases h : r = 0
  · exact ⟨1,by decide,by omega,rfl⟩
  · exact ⟨0,by decide,Ne.symm h,rfl⟩

/-!
Exercise 32.5. Make the budget sharp for a whole family of unit walks. Give each of N rows exactly one failure and make the first N columns all fail somewhere. Which value of q do you use?

Hint. Synchronize the date of the single failure in row i with the column index i.

Solution. Set row i to delay i. Request a perfect column with q equal to one. Then every start j below N is defeated by row j. The total initial height is N. At date N all rows under consideration have already changed. The theorem gives exactly this last date as the uniform bound.
-/

theorem worst_rows (N : Nat) :
    stockSum delay N 0 = N ∧
    (∀ j, j < N → ¬ Quiet (delay j) (fun _ => 1) j) ∧
    ∀ i, i < N → Quiet (delay i) (fun _ => 1) N := by
  refine ⟨?_,?_,?_⟩
  · simp [stockSum,delay,total_const]
  · intro j _ h
    have e := h (j+1) (by omega) (Nat.le_refl _)
    simp [delay] at e
  · intro i l j lo _
    simp [delay,show ¬ j ≤ i by omega,show ¬ N ≤ i by omega]

/-!
## 33. Which functionals have a uniform bound?

### A small language for interrogation

Consider a device with access to an infinite stream of answers. It asks about a digit of its choice. Depending on the answer it may finish or ask another question. If we possess a finite description of every branch as a finite tree, we can compute two different numbers from it. One bounds the output. The other says how much of the input fixes the output.

The distinction is easy to miss. A procedure which reads the millionth digit and reports zero or one has a tiny output bound. Another procedure can output a million while ignoring its input entirely. Looking at the size of the answer tells us little about the amount of access.

Definition 33.1. A dialogue is either a numerical answer or a query at position i with a continuation for false and a continuation for true. Running the dialogue consults only the chosen branch. Its ceiling takes the maximum of the two output ceilings. Its horizon also includes the queried position plus one, because prefixes of length i exclude position i.

Figure 17. The first query asks for position two. The false branch immediately returns seven. The true branch asks for position nine, then returns one or four. The output ceiling is seven and the horizon is ten.
-/

inductive Dialogue where
  | answer (n : Nat)
  | ask (i : Nat) (left right : Dialogue)

def listen (x : Stream) : Dialogue → Nat
  | .answer n => n
  | .ask i l r => if x i then listen x r else listen x l

def ceiling : Dialogue → Nat
  | .answer n => n
  | .ask _ l r => max (ceiling l) (ceiling r)

def horizon : Dialogue → Nat
  | .answer _ => 0
  | .ask i l r => max (i+1) (max (horizon l) (horizon r))

/-!
Theorem 33.2. Every dialogue has a uniform numerical bound and a uniform prefix of dependence given by the two structural calculations.

Proof. Induct on the dialogue. An answer is constant. A query returns a value from a subtree and each such value is bounded by its own ceiling, hence by their maximum. For dependence, agreement through the horizon includes the queried position. Both executions choose the same subtree. Their inputs agree through its horizon as well. Invoke the corresponding induction hypothesis.

This is a small example of an extraction theorem proved by induction on syntax. Its input is a derivation-like object, the finite tree. Its conclusion holds for every evaluation of that object. We have no clause here for arbitrary recursion at higher type.
-/

theorem listen_limit (x : Stream) (t : Dialogue) : listen x t ≤ ceiling t := by
  induction t with
  | answer n => exact Nat.le_refl _
  | ask i l r a b =>
    rw [listen,ceiling]
    split <;> omega

theorem listen_local (x y : Stream) (t : Dialogue)
    (h : AgreeDigits (horizon t) x y) : listen x t = listen y t := by
  induction t with
  | answer n => rfl
  | ask i l r a b =>
    rw [horizon] at h
    have e := h i (by omega)
    have left := a (fun j v => h j (by omega))
    have right := b (fun j v => h j (by omega))
    rw [listen,listen,e,left,right]

/-!
### Composing two dialogues

Proposition 33.3. A dialogue may select a second dialogue by its numerical result. Substitute the continuation at every answer leaf. Running the combined tree on an input x agrees with first running the initial tree, then running the selected continuation on that same x.

Proof. A leaf is the substitution rule. At a query either continuation of the first tree may be taken, but the same queried value selects the branch before and after substitution. Use the appropriate induction hypothesis. This construction models sequential interaction with a shared input, so it can exploit facts learned by the first stage.
-/

def substitute (f : Nat → Dialogue) : Dialogue → Dialogue
  | .answer n => f n
  | .ask i l r => .ask i (substitute f l) (substitute f r)

theorem substitute_run (x : Stream) (t : Dialogue) (f : Nat → Dialogue) :
    listen x (substitute f t) = listen x (f (listen x t)) := by
  induction t with
  | answer n => rfl
  | ask i l r a b =>
    simp only [substitute, listen]
    split <;> assumption

/-!
Exercise 33.4. Show that the computed output ceiling can exceed every actual answer by an arbitrarily large amount. Can the computed horizon also be unnecessarily large?

Hint. Query the same coordinate twice along one branch. Put the high result on an inconsistent path.

Solution. Ask for digit i. If it is false return zero. If it is true ask again and put the large answer on the false continuation. No stream makes that transition. The actual function is constant zero, yet the ceiling is the proposed high answer and the horizon is i+1. Both can be increased without changing the function.
-/

def unreachable (i B : Nat) : Dialogue :=
  .ask i (.answer 0) (.ask i (.answer B) (.answer 0))

theorem loose_tree (i B : Nat) :
    ceiling (unreachable i B) = B ∧ horizon (unreachable i B) = i+1 ∧
    ∀ x, listen x (unreachable i B) = 0 := by
  refine ⟨by simp [unreachable,ceiling],by simp [unreachable,horizon],?_⟩
  intro x
  cases e : x i <;> simp [unreachable,listen,e]

/-!
Exercise 33.5. Use the tree in Figure 17 to show its computed horizon cannot be shortened, even by one. Give two explicit inputs forcing the difference.

Hint. Make position two true on both streams. Change position nine alone.

Solution. Start with a stream true exactly at two. On the second stream add a true digit at nine. They agree at all indices strictly below nine and return one and four respectively. Thus every prefix length below ten is too small. The constantly false stream also realizes the ceiling seven.
-/

def displayedTree : Dialogue :=
  .ask 2 (.answer 7) (.ask 9 (.answer 1) (.answer 4))

theorem sharp_tree :
    horizon displayedTree = 10 ∧ ceiling displayedTree = 7 ∧
    listen (fun _ => false) displayedTree = 7 ∧
    ∃ x y, AgreeDigits 9 x y ∧ listen x displayedTree = 1 ∧
      listen y displayedTree = 4 := by
  let x := fun i : Nat => decide (i = 2)
  let y := fun i : Nat => decide (i = 2 ∨ i = 9)
  refine ⟨by decide,by decide,rfl,x,y,?_,rfl,rfl⟩
  intro i l
  simp [x,y,show i ≠ 9 by omega]

/-!
## 34. From local witnesses to a uniform limit

### The hidden compactness step

A proof concerning an infinite binary sequence may find a witness after reading only a finite prefix, with a different prefix for each sequence. At first sight this sounds just like the dialogues of the previous chapter. There is a substantial difference. We are given no single finite tree serving all inputs.

For a concrete example suppose an experimenter keeps extending a binary reading until a test succeeds. Each successful test comes with a certificate covering all streams sharing the observed prefix. What turns these local certificates into a uniform stopping estimate?

We first give a conditional argument which isolates the missing principle. It will be followed by an entirely explicit extraction when we actually possess a dialogue. A prefix here is represented by a sample stream and a length. This avoids having to convert between finite lists and infinite streams.

Definition 34.1. A predicate P on samples and lengths is a bar if every sample eventually meets it. It is local if its value at length k depends only on the first k digits. We additionally call it persistent if a positive test remains positive at larger lengths on the same stream. A fan principle for these data asserts that every local persistent bar holds everywhere at some common level.
-/

abbrev BarTest := Stream → Nat → Prop

def LocalTest (P : BarTest) : Prop :=
  ∀ x y n, AgreeDigits n x y → P x n → P y n

def Persistent (P : BarTest) : Prop :=
  ∀ x m n, m ≤ n → P x m → P x n

def Meets (P : BarTest) : Prop := ∀ x, ∃ n, P x n

def FanPrinciple : Prop :=
  ∀ P : BarTest, LocalTest P → Persistent P → Meets P → ∃ n, ∀ x, P x n

/-!
### Choosing what a positive test means

Theorem 34.2. Assume the fan principle. Let R(x,i) express a successful witness. Suppose that for each x there are a length m and a witness i working for every y agreeing with x through length m. Then the witnesses i admit a common numerical bound.

Proof. Introduce P(x,n) saying there exists i ≤ n working on the entire cylinder of streams agreeing with x through length n. This simultaneously bounds the witness and its scope of dependence. If x and y agree there, every stream agreeing with y there agrees with x there, so the very same witness works. Persistence follows because increasing n only shrinks the cylinder and enlarges the allowed range of i. Given m and i from the premise, their maximum makes P true. Apply the assumed fan principle and at each x specialize the uniform condition to the sample itself.

The maximum is important. A finite bound on the lengths of certificates is not literally a bound on the numerical values written inside those certificates. We built both quantities into the test before applying the principle.
-/

def certified (R : Stream → Nat → Prop) : BarTest :=
  fun x n => ∃ i, i ≤ n ∧ ∀ y, AgreeDigits n x y → R y i

theorem certificate_local (R : Stream → Nat → Prop) :
    LocalTest (certified R) := by
  rintro x y n xy ⟨i,le,h⟩
  exact ⟨i,le,fun z yz => h z (digits_trans n x y z xy yz)⟩

theorem certificate_grows (R : Stream → Nat → Prop) :
    Persistent (certified R) := by
  rintro x m n le ⟨i,l,h⟩
  exact ⟨i,Nat.le_trans l le,fun y a => h y (digits.weaken le a)⟩

theorem uniform_certificate (fan : FanPrinciple) (R : Stream → Nat → Prop)
    (localData : ∀ x, ∃ m i, ∀ y, AgreeDigits m x y → R y i) :
    ∃ B, ∀ x, ∃ i, i ≤ B ∧ R x i := by
  have met : Meets (certified R) := by
    intro x
    obtain ⟨m,i,h⟩ := localData x
    exact ⟨max m i,i,by omega,fun y e => h y (digits.weaken (Nat.le_max_left _ _) e)⟩
  obtain ⟨n,all⟩ := fan _ (certificate_local R) (certificate_grows R) met
  refine ⟨n,?_⟩
  intro x
  obtain ⟨i,l,h⟩ := all x
  exact ⟨i,l,h x (digits.self _ _)⟩

/-!
### Eliminating the compactness assumption in a special case

Proposition 34.3. Suppose a dialogue t produces a successful witness for every stream. Then the maximum of its ceiling and horizon is a uniform level for the certificate test. The ceiling alone is an upper bound on the witnesses.

Proof. At x take the actual answer. It is bounded by the ceiling. At any y agreeing through the proposed level the dialogue returns the same answer, which works by the assumed correctness at y. This calculation requires no general fan principle. We pay for the structural tree that has been supplied instead.
-/

theorem dialogue_certificate (t : Dialogue) (R : Stream → Nat → Prop)
    (ok : ∀ x, R x (listen x t)) (x : Stream) :
    certified R x (max (ceiling t) (horizon t)) := by
  refine ⟨listen x t,Nat.le_trans (listen_limit x t) (Nat.le_max_left _ _),?_⟩
  intro y e
  have v := listen_local x y t (digits.weaken (Nat.le_max_right _ _) e)
  rw [v]
  exact ok y

/-!
Exercise 34.4. Recover the fan principle from the assertion that every relation with the stated local witness property has bounded witnesses. Where is persistence used?

Hint. Take the relation to be the bar test itself. A hit at an earlier level can then be moved to the common bound.

Solution. Each stream meets the bar at some n. By locality that very n works on its cylinder, giving the local witness property. The assumed assertion bounds the resulting hits by B. Persistence propagates each hit to B, yielding one level of success for all streams.
-/

def BoundedWitnesses : Prop :=
  ∀ R : Stream → Nat → Prop,
    (∀ x, ∃ m i, ∀ y, AgreeDigits m x y → R y i) →
    ∃ B, ∀ x, ∃ i, i ≤ B ∧ R x i

theorem bar_equivalence : FanPrinciple ↔ BoundedWitnesses := by
  constructor
  · exact fun h R d => uniform_certificate h R d
  · intro h P loc up met
    have data : ∀ x, ∃ m i, ∀ y, AgreeDigits m x y → P y i := by
      intro x
      obtain ⟨i,hit⟩ := met x
      exact ⟨i,i,fun y e => loc x y i e hit⟩
    obtain ⟨B,b⟩ := h P data
    refine ⟨B,?_⟩
    intro x
    obtain ⟨i,l,v⟩ := b x
    exact up x i B l v

/-!
Exercise 34.5. Remove locality. Give a persistent test met by every stream but having no common successful level.

Hint. Allow a positive answer either because the entire stream is false or because a true digit has already been seen.

Solution. An all-false stream succeeds immediately. For any other stream use a position with a true digit and move one beyond it. Success persists in both cases. To refute uniformity at n use a stream whose only true digit is at position n. It has the prefix of the all-false stream through length n but fails there, exhibiting the missing locality.
-/

def remoteTest : BarTest := fun x n =>
  (∀ j, x j = false) ∨ ∃ j, j < n ∧ x j = true

theorem remote_bar : Persistent remoteTest ∧ Meets remoteTest ∧
    ¬ (∃ n, ∀ x, remoteTest x n) := by
  refine ⟨?_,?_,?_⟩
  · rintro x m n le (f | ⟨i,l,e⟩)
    · exact Or.inl f
    · exact Or.inr ⟨i,by omega,e⟩
  · intro x
    by_cases hit : ∃ j, x j = true
    · obtain ⟨j,e⟩ := hit
      exact ⟨j+1,Or.inr ⟨j,by omega,e⟩⟩
    · refine ⟨0,Or.inl ?_⟩
      intro j
      cases e : x j with
      | false => rfl
      | true => exact False.elim (hit ⟨j,e⟩)
  · rintro ⟨n,h⟩
    rcases h (fun i => decide (i = n)) with no | ⟨i,l,e⟩
    · have a := no n
      simp at a
    · have v : i = n := of_decide_eq_true e
      omega

/-!
## 35. Finite choice and the return of a witness

### How much of an opponent must be assembled?

We began the logical part of this book by replacing a witness that defeats every challenge by a response to a single function supplying challenges. A bounded version of this move has an important converse. It tells us when finitely many possible responses suffice to recover one genuine witness. This will also identify exactly why the transformation failed to give a uniform last-change date.

Let R(i,j) mean that witness i survives objection j. Suppose that for every function g choosing one objection for each witness there is an i ≤ B with R(i,g(i)). The bound B is fixed before g. Can the successful i be made independent of g?

Theorem 35.1. The bounded response property is equivalent, classically, to the existence of some i ≤ B that survives all objections.

Proof. One universal winner suffices against every selection of objections. For the converse assume each candidate i ≤ B has at least one defeating objection. Build a table of objections by induction on B. For zero, use the objection to zero at all addresses. Given a table for the smaller bound, overwrite only the new address with the objection to the new candidate. Its earlier entries remain unchanged. Applying the bounded response property to this completed table contradicts its construction.

Only finitely many choices are combined. We still use classical reasoning to pass from failure of universal success at i to an actual objection. For a finite decidable matrix those objections could instead be obtained by search.
-/

def BoundedReply (R : Nat → Nat → Prop) (B : Nat) : Prop :=
  ∀ g : Record, ∃ i, i ≤ B ∧ R i (g i)

theorem assemble_objections (R : Nat → Nat → Prop) (B : Nat)
    (bad : ∀ i, i ≤ B → ∃ j, ¬ R i j) :
    ∃ g : Record, ∀ i, i ≤ B → ¬ R i (g i) := by
  induction B with
  | zero =>
    obtain ⟨j,h⟩ := bad 0 (Nat.le_refl _)
    refine ⟨fun _ => j,?_⟩
    intro i l
    rw [show i = 0 by omega]
    exact h
  | succ B ih =>
    obtain ⟨g,a⟩ := ih (fun i l => bad i (by omega))
    obtain ⟨j,h⟩ := bad (B+1) (Nat.le_refl _)
    refine ⟨fun i => if i = B+1 then j else g i,?_⟩
    intro i l
    by_cases e : i = B+1
    · subst i
      simpa using h
    · simpa [e] using a i (by omega)

theorem bounded_reply_iff (R : Nat → Nat → Prop) (B : Nat) :
    BoundedReply R B ↔ ∃ i, i ≤ B ∧ ∀ j, R i j := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    have bad : ∀ i, i ≤ B → ∃ j, ¬ R i j := by
      intro i l
      apply Classical.byContradiction
      intro none
      apply no
      refine ⟨i,l,?_⟩
      intro j
      apply Classical.byContradiction
      exact fun v => none ⟨j,v⟩
    obtain ⟨g,d⟩ := assemble_objections R B bad
    obtain ⟨i,l,hg⟩ := h g
    exact d i l hg
  · rintro ⟨i,l,w⟩ g
    exact ⟨i,l,w _⟩

/-!
### What happens if the bound sees the opponent?

Proposition 35.2. For every delayed drop there is a successful response to each duration rule bounded by its first duration. No single B works as a response bound for this entire family against all duration rules.

Proof. Use the one-unit search for the positive assertion. For a proposed common bound take the delay B and challenge each i by the same duration B+1. At each permitted i the left value is one and the right value is zero. This defeats the bounded response property directly. Equivalently the preceding theorem would have supplied a permanent start below or at B, which is impossible.

The variable which invalidates the converse is visible in the expression g(0). A function of the opponent was the cost of getting rid of the dependence on the unknown record.
-/

theorem reply_price (b : Nat) (g : Record) :
    ∃ i, i ≤ g 0 ∧ offsetTest (delay b) i (g i) := by
  obtain ⟨i,l,w⟩ := all_delays b 0 g
  have e : delay b (i+g i) = delay b i :=
    w (i+g i) i (by omega) (Nat.le_refl _) (Nat.le_refl _) (by unfold reach; omega)
  exact ⟨i,l,e⟩

theorem price_cannot_vanish (B : Nat) :
    ¬ BoundedReply (offsetTest (delay B)) B := by
  intro h
  obtain ⟨i,l,e⟩ := h (fun _ => B+1)
  change delay B (i+(B+1)) = delay B i at e
  simp [delay,l,show ¬ i+(B+1) ≤ B by omega] at e

/-!
### A second use of the finite table

Exercise 35.3. Restrict objections to values at most D. Show that it suffices to answer functions whose entire range lies below or at D to obtain a single candidate that survives all such objections.

Hint. Transform an unrestricted objection j into the smaller of j and D before using the previous theorem.

Solution. Replace R(i,j) by R(i,min(j,D)). Every opponent for the new relation yields a bounded opponent for the original one by truncation. Obtain a universal winner for the new relation and specialize to j ≤ D. There the truncation changes nothing.
-/

theorem limited_opposition (R : Nat → Nat → Prop) (B D : Nat)
    (play : ∀ g : Record, (∀ i, g i ≤ D) →
      ∃ i, i ≤ B ∧ R i (g i)) :
    ∃ i, i ≤ B ∧ ∀ j, j ≤ D → R i j := by
  let A := fun i j => R i (min j D)
  have h : BoundedReply A B :=
    fun g => play (fun i => min (g i) D) (fun _ => Nat.min_le_right _ _)
  obtain ⟨i,l,w⟩ := (bounded_reply_iff A B).mp h
  refine ⟨i,l,?_⟩
  intro j le
  have v : R i (min j D) := w j
  rw [Nat.min_eq_left le] at v
  exact v

/-!
Exercise 35.4. In a two-by-two matrix take R(i,j) to mean equality. Compare success against every constant Boolean objection with success against every function taking values zero and one.

Hint. Once an opponent sees i it can submit the opposite bit.

Solution. A single constant objection j ≤ 1 is answered by i = j. Against a varying function use the opponent that sends zero to one and all other numbers to zero. It defeats both available candidates. The order in which a value is submitted can matter even on the smallest nontrivial domain.
-/

theorem two_by_two :
    (∀ j : Nat, j ≤ 1 → ∃ i, i ≤ 1 ∧ i = j) ∧
    ∃ g : Record, (∀ i, g i ≤ 1) ∧ ∀ i, i ≤ 1 → i ≠ g i := by
  refine ⟨fun j l => ⟨j,l,rfl⟩,fun i => if i = 0 then 1 else 0,?_,?_⟩
  · intro i
    change (if i = 0 then 1 else 0) ≤ 1
    split <;> omega
  · intro i _
    change i ≠ if i = 0 then 1 else 0
    split <;> omega

/-!
## 36. The price of forgetting the request

### A final quantifier test

We can now answer a question left open by the original recorder. Suppose a proof gives a bound independent of the input record and the duration rule. Does this still describe a finite-window phenomenon? For all-pairs windows it gives exactly a tail bound. In fact one can test only constant durations, as long as the same bound works for every one of them.

Theorem 36.1. Fix k and B. A tail comparison at level k from B is equivalent to the following assertion. For each duration d, there is some start at most B on whose window of length d every pair passes the comparison.

Proof. A good tail provides the same start B every time. For the converse take arbitrary times i and j at least B. Request the constant duration max(i,j). The answer may move with this request, but it cannot move beyond B. Its left endpoint therefore precedes both i and j, and its right endpoint reaches both of them. Read their comparison from this window.

Unlike the finite objection argument, the proof requires no classical reasoning. The all-pairs property is inherited by subintervals, so one duration can protect the entire finite region of interest. For an arbitrary relation R on an index and an objection, the two-by-two matrix in Chapter 35 rules out this simplification.
-/

def CommonAt {X : Type} (S : Scale X) (x : Nat → X) (k B : Nat) : Prop :=
  ∀ d, ∃ n, n ≤ B ∧ Window S x k n (n+d)

theorem recover_tail {X : Type} (S : Scale X) (x : Nat → X) (k B : Nat) :
    Tail S x k B ↔ CommonAt S x k B := by
  constructor
  · intro h d
    exact ⟨B,Nat.le_refl _,fun i j a _ b _ => h i j a b⟩
  · intro h i j a b
    obtain ⟨n,l,w⟩ := h (max i j)
    exact w i j (by omega) (by omega) (by omega) (by omega)

/-!
Corollary 36.2. A supplied rate F gives a tail modulus M whenever the values of F on constant requests are bounded by M at each precision.

Proof. Use F on each constant request and compose the upper bounds. Invoke the preceding equivalence. This criterion refers to the actual numerical rate supplied. One particularly wasteful rate may be unbounded even when the sequence has a very short tail modulus.
-/

theorem bounded_constants {X : Type} {S : Scale X} {x : Nat → X}
    {F : Rate} (h : MetaRate S x F) (M : Record)
    (b : ∀ k d, F k (fun _ => d) ≤ M k) : Modulus S x M := by
  intro k
  apply (recover_tail S x k (M k)).mpr
  intro d
  obtain ⟨n,l,w⟩ := h k (fun _ => d)
  exact ⟨n,Nat.le_trans l (b k d),w⟩

/-!
### An optimal price on the original family

A tempting guess is that g(0) is the smallest uniform bound for all delayed drops whenever durations are positive. If g(0) is ten and every positive date has duration one, could a delay always be answered by date one? A drop after day one defeats both the initial window and the window at one. A drop at a later date no longer defeats the short second window. In fact a bound of two works. Every duration in this example is positive. The defect is assuming a single drop can defeat all the shorter windows simultaneously.

Theorem 36.3. A uniform bound B works exactly when there is some n ≤ B whose right endpoint is at most B. In particular the optimal bound for a constant duration d is d. The initial duration alone is always sufficient and may be wasteful.

Proof. For necessity take the delay B. Every permitted start has value one, so a quiet endpoint must still be at or before B. For sufficiency fix a start n with right endpoint at most B. On a delay b ≥ B this very n succeeds. For a smaller delay start at b+1, which is at most B. The record is permanently zero there. For constant duration d an endpoint through B exists precisely when d ≤ B, since the earliest endpoint is d.

Figure 18. With duration ten at zero and one elsewhere, the least endpoint is two. A drop after day one defeats both starts through one. A later drop leaves the window from one to two untouched.
-/

def Works (g : Record) (B : Nat) : Prop :=
  ∀ b, ∃ n, n ≤ B ∧ Quiet (delay b) g n

theorem optimal_price (g : Record) (B : Nat) :
    Works g B ↔ ∃ n, n ≤ B ∧ reach g n ≤ B := by
  constructor
  · intro h
    obtain ⟨n,l,w⟩ := h B
    have e : delay B (reach g n) = delay B n :=
      w (reach g n) (by unfold reach; omega) (Nat.le_refl _)
    refine ⟨n,l,?_⟩
    by_cases r : reach g n ≤ B
    · exact r
    · simp [delay,l,r] at e
  · rintro ⟨n,l,u⟩ b
    unfold reach at u
    by_cases le : B ≤ b
    · refine ⟨n,l,?_⟩
      intro i _ right
      simp [delay,show i ≤ b by omega,show n ≤ b by omega]
    · refine ⟨b+1,by omega,?_⟩
      intro i left _
      simp [delay,show ¬ i ≤ b by omega]

theorem constant_price (d B : Nat) :
    Works (fun _ => d) B ↔ d ≤ B := by
  rw [optimal_price]
  constructor
  · rintro ⟨n,_,u⟩
    change n+d ≤ B at u
    omega
  · intro le
    exact ⟨0,Nat.zero_le _,by change 0+d ≤ B; omega⟩

def expensiveStart (n : Nat) : Nat := if n = 0 then 10 else 1

theorem cheap_second :
    Works expensiveStart 2 ∧ ¬ Works expensiveStart 1 := by
  rw [optimal_price,optimal_price]
  refine ⟨⟨1,by decide,by decide⟩,?_⟩
  rintro ⟨n,l,r⟩
  unfold reach expensiveStart at r
  split at r <;> omega

/-!
### A final extraction

Exercise 36.4. Turn the optimal price criterion into a finite minimization algorithm for a fixed g. You may use g(0) as the initial candidate. Prove both sufficiency and minimality.

Hint. Minimize the absolute endpoint, not the duration. No date beyond g(0) can improve the minimum.

Solution. Define the running minimum of endpoints through b. Inductively it is attained at some position through b and bounded by every endpoint through b. Stop at b = g(0). The attaining position cannot exceed its own endpoint, so the optimum works. If a competing bound B is at most g(0), use its successful endpoint in the scanned region. Otherwise the endpoint at zero alone beats B.
-/

def bestEnd (g : Record) : Record
  | 0 => reach g 0
  | i+1 => min (bestEnd g i) (reach g (i+1))

theorem best_spec (g : Record) (b : Nat) :
    (∃ i, i ≤ b ∧ reach g i = bestEnd g b) ∧
    ∀ i, i ≤ b → bestEnd g b ≤ reach g i := by
  induction b with
  | zero =>
    refine ⟨⟨0,Nat.le_refl _,rfl⟩,?_⟩
    intro i le
    rw [show i = 0 by omega]
    exact Nat.le_refl _
  | succ b ih =>
    rw [bestEnd]
    constructor
    · obtain ⟨i,l,e⟩ := ih.1
      by_cases h : bestEnd g b ≤ reach g (b+1)
      · exact ⟨i,by omega,by omega⟩
      · exact ⟨b+1,Nat.le_refl _,by omega⟩
    · intro i le
      by_cases h : i = b+1
      · rw [h]
        exact Nat.min_le_right _ _
      · exact Nat.le_trans (Nat.min_le_left _ _) (ih.2 i (by omega))

theorem minimum_price (g : Record) :
    Works g (bestEnd g (g 0)) ∧ ∀ B, Works g B → bestEnd g (g 0) ≤ B := by
  obtain ⟨⟨i,_,e⟩,low⟩ := best_spec g (g 0)
  constructor
  · apply (optimal_price _ _).mpr
    refine ⟨i,?_,Nat.le_of_eq e⟩
    rw [← e]
    unfold reach
    omega
  · intro B ok
    obtain ⟨n,l,u⟩ := (optimal_price _ _).mp ok
    by_cases a : B ≤ g 0
    · exact Nat.le_trans (low n (by omega)) u
    · have z := low 0 (Nat.zero_le _)
      unfold reach at z
      omega

/-!
Exercise 36.5. How can a rate with unbounded values on constant requests coexist with a tail modulus of zero?

Hint. A rate may overestimate arbitrarily. Choose a sequence that needs no observations.

Solution. On a constant sequence every window works from zero. Return the initial duration as the bound anyway. On constant requests this number ranges over all natural numbers. Thus estimates of a supplied algorithm and optimal prices answer different mathematical questions. This is why the final minimization theorem contained a lower bound as well as an upper one.
-/

theorem wasteful_rate :
    let x : Record := fun _ => 1
    let F : Rate := fun _ g => g 0
    Modulus (exactScale Nat) x (fun _ => 0) ∧
    MetaRate (exactScale Nat) x F ∧
    ∀ B, ∃ d, B < F 0 (fun _ => d) := by
  exact ⟨fun _ _ _ _ _ => rfl,fun _ _ => ⟨0,Nat.zero_le _,fun _ _ _ _ _ _ => rfl⟩,
    fun B => ⟨B+1,Nat.lt_succ_self _⟩⟩

/-!
### Coda · Reading a proof for its data

Imagine a collaborator sends the following outline. A decreasing energy gives approximate solutions. Compactness gives a convergent subsequence. A Fejér inequality forces convergence of the full sequence. The collaborator needs to know how many steps of a computation to budget for a numerical experiment.

Begin by writing down what the experiment can certify. If it knows an exact solution and can compare to it, a distance estimate may be appropriate. More often the exact solution is the unknown of the experiment. It may still be possible to check that a residual is small. The statement that a point has small residual and the statement that it is near a solution deserve separate lines. Chapter 19 gave an example where a distinguished exact solution exists and competitors escape every bounded region while passing increasingly accurate tests. Substituting distance to the solution for the residual would change the problem.

If the request concerns stability of the iterates, ask about the observation horizon. In a simulation a fixed number of future readings might suffice. Then Exercise 29.4 offers a short route which bypasses the cover. In another experiment the chosen starting index is itself the scale of the next observation. A request for every pair of readings from n through 2n has duration n. Now a fixed cap is unavailable. It would be circular to use a cap equal to an unknown successful date. Chapter 25 gives a construction that permits the duration to be evaluated only at previously bounded arguments.

Next annotate each sentence of the outline with a numerical question. For the energy argument, how much loss follows a failure? Is every step charged? If many steps have zero charge, a total energy bound alone leaves the time between charges open. One possible answer is a divergence rate as in Chapter 21. Another is a bound on the number of indices skipped before a charged step. These answers are measured in different units. The first is a length sufficient to collect a given mass, while the second is a delay before a single payment.

For the compactness step, inspect what the next line of the argument actually consumes. A common use is to get one point near another. The list of candidates prepared in Chapter 24 is designed to make every later sample sufficiently accurate for the earlier samples. It is only because of that preparation that an arbitrary collision in the list is useful. Sending a raw segment of the original orbit to a cover could produce a pair which has nothing to do with approximate solutions.

For the Fejér step, copy the precise inequality, including its domain. An estimate valid only at exact solutions cannot be applied to the candidate list. Look for a proof that can tolerate an approximate point. The orbit calculation developed in Chapters 29 and 30 is an illustration of how to do this. Keep the estimate on two moving points separate from the estimate on the drift of the candidate. They use different inputs. Only the drift depends on how long the experiment will last.

At the end of this process write the candidate rate on a clean sheet. Circle every symbol that still refers to the actual orbit. If a symbol remains because the initial energy varies, the correct statement may be uniform over a ball of bounded initial energy. If it remains because a center was selected from an unknown cover, ask whether the proof used anything beyond a bound on the number of centers. If a rate is supplied for a class of spaces, identify which of its arguments vary from space to space. The word uniform has meaning only after this list is fixed.

### A proof-theoretic reading of the calculation

There are three kinds of explanation for a rate in this volume. The first gives explicit mathematics. A potential descends, a sample repeats, or a finite search stops. The second accounts for the order of data. One map turns a proposed solution into the next proposal, while another turns a later objection into an earlier obligation. The third concerns systematic translation of proofs in formal systems. It asks in advance which parameters can remain in a bound extracted from an entire class of arguments.

The first two kinds have been developed through examples here. To move to the third, begin with the issue of logical form. In the simplest pattern the target is a claim that for each input x there is an integer n passing a decidable test. An upper bound and a procedure to decide the test already give an integer by finite search. Change the target so that a proposed n must pass an infinite family of tests. A numerical bound on n no longer supplies a decision procedure for each candidate. The apparent similarity of the two sentences hides a change in the work performed by the witness.

The no-counterexample interpretation suggests asking how a challenge could refute a proposed answer. In the finite window problem a challenge can be a duration function. At each proposed date the opponent names how much future behavior should be defended. The resulting order is universal in the challenger, existential in the responding date. For a fixed input classical equivalence can recover a qualitative conclusion. The data of a uniform bound can nevertheless be different. Theorem 36.1 shows how removing the challenge from the bound can silently demand the strength of a tail estimate.

In a functional interpretation, start with statements already presented as relations between witnesses and challenges. The clause for implication used in Chapter 7 does two jobs. It builds the positive witness of the conclusion. It also decides which challenge to submit to the premise. Keeping just the positive map can make an argument look computationally simpler by discarding the work of making it correct. The two jobs interact when a premise is used more than once. Chapter 8 isolates the issue by asking for a single challenge which protects two uses. A maximum is available in ordered examples. Elsewhere testing one obligation may be necessary. For formulas whose matrices are not decidable that last operation would need its own justification.

A negative translation is relevant when the source is classical. An interpretation designed for an intuitionistic proof cannot simply be applied to every classical inference without explanation. Chapter 9 looked at the last step in a small setting. A double negation can be removed for a decidable proposition and a bounded search can make a particular existential statement decidable. In a larger theory one must specify the translation of formulas, prove that axioms are respected, prove the rules sound under the translation and identify the computational type of the extracted terms. Those are substantive metatheorems. The logical exercises in this book describe components a reader can recognize inside such proofs.

Majorization is a second step that often follows extraction. An extracted term can use an object in ways that the user cannot evaluate. A second term can bound its numerical behavior using less information. Chapter 10 used a prefix maximum to dominate argument shifts at the first function type. At higher types the comparison has to say how related inputs are sent to related outputs. An assertion of monotonicity on one chosen input is insufficient. For analytic types a suitable comparison may also carry information such as the distance from a designated base point. These choices are part of the formulation of a metatheorem. They determine what kind of uniformity a corollary can inherit.

The dialogue calculation in Chapter 33 gives a useful rehearsal for reading a soundness proof. Its syntax is small enough to enumerate every constructor. Its interpretation gives the run on an arbitrary stream. Its two bounding operations are defined on the same syntax. The correctness statements are proved by induction over all possible trees. This explains the force of the word systematic in proof mining. Having the derivation available supplies structure that may be invisible in a bare statement about input and output.

### Comparing bounds in a seminar

A useful seminar presentation of a paper has three boards. On the first put the original theorem and its precise hypotheses. On the second put the extracted statement with every bound named and every parameter typed. On the third put one instance small enough to compute. Leave room under each board for a failure caused by removing one hypothesis.

For the first board of the orbit example, decide whether the map has a fixed point, whether the space is complete and whether it is totally bounded. These hypotheses answer different questions. The Cauchy statement at the end of Chapter 30 is phrased in a scale and asks for explicit covering and hitting data. An exact fixed point is absent from that statement. Completeness enters the fixed point construction of Chapter 20 at one specific line. The two results have different outputs. One cannot infer from the absence of completeness in a window estimate that there is an actual limit in the space.

For the second board, write the arguments in the order they become known. Start with k and g. Determine the cover quota at level k+2. The quota fixes the number of advances. In a single advance the current ceiling determines the range of earlier dates, hence a finite maximum of demands. That maximum is fed to the hitting estimate together with the next eligible date. At no point does evaluation of the rate query a precomputed list of successful candidate dates. The distinction between the proof of the bound and its evaluation is now visible to the audience.

For the third board use the prefix example. Calculate one collision with the small label search. Then erase the observed colors and repeat the numerical calculation with only their quota. Finally compare with the orbit proof for a contracting map. The three calculations provide different evidence. The first identifies a pair, the second bounds a start before evaluating the orbit, and the third exploits a stronger hypothesis to dispense with the cover. A fair comparison states which inputs are held constant.

To test improvement claims, keep a list of operations that can reverse an inequality. Replacing a duration by a larger duration moves the next address of a walk. Replacing an accuracy request by a stronger one changes the argument to a hitting bound. Replacing a selected witness by a numerical ceiling loses any special property of that witness beyond its size. Whenever an argument does one of these things, identify the monotonicity law, maximum or separate invariant that repairs it.

There is also a difference between simplifying a formula and improving an estimate in practice. A prefix maximum may make a proof compositional while requiring many evaluations of the original function. A general schedule may return a compact expression whose numerical value is enormous. The number of nested iterations, the largest observation address, the amount of storage and the count of oracle calls measure different aspects of cost. A reader planning a computation should ask for the one relevant to the application.

### Four directions for further investigation

The following are seminar projects. They are invitations to investigate variants of the arguments. They carry no claim that a problem is open in the literature.

Project A. Replace the path of consecutive links in Chapter 30 by links with different available precisions. A bracketing is legal if the precision remaining at the two children of every join suffices for the advertised parent precision. Compare a balanced bracketing and a bracketing that keeps a single low-precision link near the root. A useful first experiment records, for each interval of links, the best level obtainable from its possible last splits. State precisely what information the calculation needs about the individual links. Compare it to a bound based on the weakest link.

Project B. For histories of falling records, allow each history to carry its own integer weight and its own initial budget. Decide whether the exceptional allowance should count the number of histories or their weight. Compare paying for a complete repeated row with paying its weight directly in a column calculation. The finite table argument suggests an expression for the bound. The mathematical work is to formulate it and prove that it corresponds to the proposed sampling convention, especially when zero weights occur.

Project C. In the dialogue chapter the ceiling scan visits unreachable leaves. Design a traversal carrying the partial assignment imposed by earlier queries. When a query has already been answered on the current branch, descend only into the consistent subtree. Describe how an assignment on the visited addresses can be extended to a stream. The target is a procedure returning a stream realizing the largest reachable answer. Compare the time needed to find the exact maximum with the time needed for the original structural bound.

Project D. Return to the delayed recorder. For a fixed challenge we minimized a single endpoint when the height was at most one. With two possible drops a would-be opponent has to place at most two changes so that every proposed window sees one of them. Study the resulting problem of meeting finite families of intervals. Include singletons carefully because a duration-zero request is always quiet. Distinguish a lower bound against a particular walk from a lower bound against every choice of a successful date. This is a useful problem on which to practice stating the game before optimizing a strategy.

### Reading routes and notation

For a first reading in analysis, work Chapters 1 through 4 before Chapter 16. Use one sequence, one accuracy and one duration function throughout the comparison. Then read Chapters 17 through 21, followed by Chapters 23 through 26. Consult Chapter 10 for the finite maximum and Chapter 22 for the collision proof. The nonexpansive calculations in Chapters 29 and 30 are the natural stopping point for this route.

For a first reading in logic, begin with Chapters 6 through 10 after the recorder example. Compare the challenge maps in Chapter 7 with the prefix calculations of Chapter 12. Read Chapters 33 through 36 together. Return to Chapter 25 and identify which choices survive in the numerical result. The distinction between a proof with a given finite syntax and a statement about every infinite input is especially important here.

For a computational reading, begin by tracing the recursion in Chapters 2 and 3 on paper. Compare first-success and last-success search in Chapters 4 and 9. Continue with the adversarial record of Chapter 11 and the pair search in Chapter 22. Then run the small stream and risk examples of Chapters 28 and 32. To test a modified algorithm, preserve its original specification long enough to see whether the new program still proves the same claim.

The symbols change roles with the problem. In the recorder calculation b measures integer credit, a is an initial date, g is a duration function and n is a proposed start. The absolute endpoint is reach(g,n). The walk index counts comparisons already passed over. In the scale calculations k is the requested output precision and l often denotes a test level at the input. A larger number means a stricter precision requirement. A larger date need not mean a longer duration.

The principal bounding objects have different argument lists. A modulus M reads a precision. A rate F reads both a precision and a duration function. A hitting bound H reads a test level and a starting date. A collision modulus C reads a precision and counts the largest allowed sample index, starting from zero. A local control χ reads a precision, a date and a duration. To follow an application, keep their argument lists visible while expanding one definition at a time.

The Lean section of each problem can be used as a statement check. Compare the variables after the theorem name with the data in the question. Braces indicate implicit arguments which Lean may infer from later data. The declaration after the final colon specifies what is proved. The term after the definition sign is the proof, sometimes given as a sequence of tactics. In a conjunction the projections numbered one and two recover the left and right components. An existential witness introduced by a proof term belongs to the logical statement. To evaluate a calculation, use the corresponding function definition with numerical inputs.

### Annotated bibliography

Ulrich Kohlenbach and Paulo B. Oliva. Proof Mining: A Systematic Way of Analysing Proofs in Mathematics. BRICS Report Series 9(31), 2002. DOI 10.7146/brics.v9i31.21746.

Start with this survey for the questions that motivate the subject. While reading its examples, mark the qualitative existence statement, the quantitative result and the additional information supplied to the extraction. Compare those three entries with the data in Chapters 1 and 19. The survey supplies context for the method. The recorder and stream calculations in this volume have their own specifications.

Ulrich Kohlenbach. Applied Proof Theory: Proof Interpretations and their Use in Mathematics. Springer, 2008. DOI 10.1007/978-3-540-77533-1.

Use the monograph for formal treatments of proof interpretations, majorization and the logical background to applications in analysis. Our witness and challenge calculus isolates a few operations one can study separately. When moving to the full theory, check the formal language, the class of formulas interpreted and the principles available in the target system. These determine what a soundness result actually asserts.

Philipp Gerhardy and Ulrich Kohlenbach. General Logical Metatheorems for Functional Analysis. BRICS Report Series 12(21), 2005. DOI 10.7146/brics.v12i21.21887.

This is the next step after the discussion of uniformity. Compare the parameters of an analytic statement with the quantities on which an extracted bound is permitted to depend. Pay particular attention to how objects in a mathematical space are represented. A bare assertion that all inputs are bounded does not describe the relevant majorization relation.

Jeremy Avigad, Philipp Gerhardy and Henry Towsner. Local stability of ergodic averages. Preprint, first submitted 2007. arXiv 0706.1512.

Read this as an application of local stability in analysis. Set out the observation interval in the authors’ notation before translating it into a start and a duration. The ergodic averages require analytic estimates beyond the elementary falling records used in the opening chapters. The paper is an opportunity to see which features of the logical reformulation persist when elementary monotonicity is unavailable.

Jeremy Avigad and Jason Rute. Oscillation and the mean ergodic theorem for uniformly convex Banach spaces. Preprint, 2012. arXiv 1203.4124.

Compare the treatment of oscillations with the abstract event chains in Chapter 13. In a fluctuation count, which indices are compared, whether the indices are strictly ordered and which scale defines a fluctuation all affect the translation to a window statement. The geometric estimates responsible for bounds in uniformly convex spaces are additional mathematics beyond the chain lemma.

Ulrich Kohlenbach, Laurențiu Leuștean and Adriana Nicolae. Quantitative results on Fejér monotone sequences. Preprint, 2014, revised 2015. arXiv 1412.5563.

This is the central comparison for Chapters 23 through 26. Locate the quantitative forms of total boundedness, approximate solution data and the Fejér condition. Translate the precision convention before comparing numerical bounds. Our schedule treats a specialized two-link scale and a particular sufficient local estimate. The more general hypotheses and applications of the paper are independent reading.

Liviu Păunescu and Andrei Sipoş. A proof-theoretic metatheorem for tracial von Neumann algebras. Preprint, 2022. arXiv 2209.01797.

For a research seminar, use this as a case study in changing the mathematical structures handled by a metatheorem. First identify the objects that must be represented. Then separate the requirements of the representation from the form of the theorem to which extraction applies. The specialized operator algebra background is unnecessary for the proofs in this book.

Morenikeji Neri and Thomas Powell. A quantitative Robbins-Siegmund theorem. Preprint, 2024, revised 2025. arXiv 2410.15986.

Read after the chapters on error reserves and finite probability. The comparison is instructive precisely because a counting argument on a finite notebook does not establish a result for general stochastic processes. Look for the way probabilistic information enters the hypotheses, the order of the accuracy and exceptional probability parameters, and the kind of quantitative conclusion that is obtained.

### Returning to the laboratory

The recorder is still running. We have learned enough to give the engineer several answers. If she needs a date after which there will never be a change, the single delayed drop explains why a fixed observation budget can fail. If she has a finite calibration request, the walk supplies a deadline and the search supplies a certificate. If temporary errors are permitted, their unspent allowance belongs in the calculation. If many histories must be served together, the permitted number of exceptions changes the price.

The most informative line in that answer may be the list of inputs. A successful extraction lets the engineer see which measurements would sharpen the result, which unknown quantities can safely be left out and which promise would require a different theorem.
-/

end F22
