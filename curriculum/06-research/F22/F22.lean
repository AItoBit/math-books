import Std

set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true

namespace F22

/-!
# Proof Mining

Imagine receiving a stream of natural numbers from a laboratory. The readings never rise. The engineer wants to switch off the recorder as soon as the last change has occurred. What information would justify pressing the button?

Proof mining studies how to recover quantitative information from arguments. Our test case turns on the order in which an observer and an experimenter make their choices. Keep a pencil beside you and draw a vertical stroke whenever a choice is made. Moving one stroke across another can change the problem completely.

We count zero among the natural numbers. We use ordinary inequalities, including equality at both ends of an interval. A sequence is a function on the natural numbers. Each claim is followed by a machine proof, which can be skipped on a first reading.

# 1. The last change

Call a sequence falling when any later value is at most any earlier value. A permanent certificate at time n says that all readings from n onward equal the reading at n. Our first family of experiments has a single control parameter b. The instrument shows one through time b and zero thereafter.
-/

def Falling (f : Nat → Nat) : Prop :=
  ∀ i j, i ≤ j → f j ≤ f i

def Permanent (f : Nat → Nat) (n : Nat) : Prop :=
  ∀ j, n ≤ j → f j = f n

def delay (b i : Nat) : Nat := if i ≤ b then 1 else 0

/-!
**Example 1.1 · A movable drop.** For every b the delayed sequence falls, starts at one and has a permanent certificate at b plus one.

**Proof.** When the later index is at most b, both indices display one. Otherwise the later value is zero and cannot exceed the earlier reading. Zero as an index is always on the first side. Every index from b plus one onward is on the second side.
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
**Exercise 1.2 · The quantifier trap.** Given any proposed bound b, produce a falling sequence starting at one for which no time at most b carries a permanent certificate. Allow the observer to inspect the entire sequence before selecting that time.

**Solution.** Choose the delay equal to the proposed bound. Every permitted choice n still displays one. Challenge its certificate with the same later index b plus one, regardless of n. The certificate equates zero with one. The failure therefore persists even with perfect hindsight.
-/

theorem defeat (b : Nat) :
    ∃ f, Falling f ∧ f 0 = 1 ∧ ∀ n, n ≤ b → ¬ Permanent f n := by
  obtain ⟨hf, h0, _⟩ := movable b
  refine ⟨delay b, hf, h0, ?_⟩
  intro n hn cert
  have h := cert (b+1) (by omega)
  simp [delay, hn] at h


/-!
# 2. Trading a tail for a window

Instead of asking when the recording can stop forever, let the engineer specify a test. For any starting time n the engineer chooses a duration g n. We must find a time n for which every reading from n through n plus g n agrees with the first. The function g is given before we nominate n. It need not be increasing or bounded. This finite challenge is called metastability here.

Picture two hands moving along the recording. The left hand holds a candidate start. The right hand reaches out by the requested duration. If the window fails, slide the left hand to the old position of the right hand and try again. Define the walk from a by recording successive positions of the left hand. The walk is indexed by test number, starting at zero.
-/

def Quiet (f g : Nat → Nat) (n : Nat) : Prop :=
  ∀ i, n ≤ i → i ≤ n + g n → f i = f n

def walk (g : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => a
  | k+1 => walk g a k + g (walk g a k)

/-!
**Lemma 2.1 · Two observations.** For a falling sequence f, the window at n is quiet exactly when its endpoints have equal readings.

**Proof.** If it is quiet, apply the definition at the right endpoint. Conversely take an index in the interval. Its reading lies below or at the first reading and above or at the last one. When the bounds coincide there is only one possible value. This is the step that permits a cheap test even for a very long window.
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
**Theorem 2.2 · A budget for failed tests.** Suppose f falls and its reading at a is at most b. For every duration rule g, some test with index at most b on the walk from a is quiet.

**Proof.** Induct on the budget with the start still free. At budget zero the first reading is zero. The right endpoint cannot be lower, so the first test succeeds. At budget b plus one compare the endpoints. Equality finishes at test zero. Otherwise the right reading is strictly lower, hence at most b. Start the induction there. To avoid any implicit change of indexing, we prove within this step that the restarted walk at index k is the original walk at index k plus one. At zero both positions are the first right endpoint. Advancing equal positions by the same duration preserves equality. Thus the successful test supplied by induction costs just one more test in the original numbering.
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
**Exercise 2.3 · The price of a long test.** Suppose every duration is at most L. Under the hypotheses of Theorem 2.2 give a quiet start between a and a plus b times L, including both ends.

**Solution.** The walk begins at a. At each step its position increases by a nonnegative amount at most L. Induction therefore places the kth position between a and a plus k times L. Choose the successful index from the theorem and enlarge its upper bound using the nonnegativity of L. The estimate concerns clock time, whereas the theorem counted failures.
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
# 3. Extracting a program

The existence statement lives in the logical part of Lean. To run a search we specify a function returning data, then prove a contract for it. Give it fuel for b failed tests. When fuel reaches zero the program returns the current start without consulting the instrument. That line deserves scrutiny. It is the only branch that can return a position without evidence from two measurements.
-/

def locate (f g : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => a
  | b+1 => if f (a + g a) = f a then a else locate f g (a + g a) b

/-!
**Theorem 3.1 · Safety of the unchecked return.** For falling f, any rule g and any initial reading at most the fuel, the position returned by locate is quiet.

**Proof.** Keep the inequality between the reading and the fuel as the induction invariant. At zero fuel the reading must vanish. Fallingness forces the value at the far endpoint to vanish too. With positive fuel a successful comparison justifies the return by Lemma 2.1. A failed comparison consumes one unit of fuel and reduces the reading by at least one, so the recursive call satisfies the same invariant. Its return is safe by induction.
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
**Exercise 3.2 · A sharp failure.** For each b, find a falling input starting at b plus one on which fuel b fails with unit durations. Show that the very next unit window succeeds.

**Solution.** Use a staircase, subtracting the time from b plus one with subtraction truncated at zero. At every start up to b the next reading is one smaller. More precisely, with r units left at position n and n plus r equal to b, the program returns b. For r zero this follows from the invariant. Otherwise the failed comparison advances n and decreases r, preserving the sum. At b the readings are one and zero. At b plus one and thereafter they are zero.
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
# 4. A coarser instrument

The budget in Chapter 2 pays for every single decrease. Suppose now that the instrument reports millimeters and our tolerance is ten millimeters. A sequence may spend many tests dropping just one millimeter at a time. Can we pay in units of tolerance without making any assumption about when those drops occur?

Choose a positive integer d. Divide readings into bins by taking the quotient on division by d. The desired conclusion for a window is that the first reading exceeds each later reading by strictly less than d. We will avoid truncated subtraction by adding d to the later reading.

**Lemma 4.1 · Recovering resolution.** If natural numbers x and y have the same quotient on division by positive d, then x is strictly less than y plus d.

**Proof.** Write x as d times its quotient plus its remainder, and do the same for y. Replace the quotient for x by the one for y. The remainder of x is strictly below d, and the remainder of y is nonnegative. Adding the common multiple gives the required strict inequality.
-/

theorem resolution (x y d : Nat) (hd : 0 < d) (same : x/d = y/d) :
    x < y + d := by
  have dx := Nat.mod_add_div x d
  have dy := Nat.mod_add_div y d
  have small := Nat.mod_lt x hd
  rw [same] at dx
  omega

/-!
**Theorem 4.2 · Tolerance budget.** Let f fall, let d be positive and begin the walk at a with any duration rule g. There is a test of index at most the quotient of f at a by d such that, for every point i of its window starting at n, the reading at n is strictly below the reading at i plus d.

**Proof.** Replace f by its sequence of quotients. Division by a fixed positive number preserves weak order, so the quotient sequence falls. Apply the budget theorem to that sequence with its actual initial value. The walk itself uses only a and g, so no conversion of indices is needed. In the successful window each quotient equals the initial quotient of that window. Apply the resolution lemma, placing the first reading on its left.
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
**Exercise 4.3 · A false alarm.** For every d greater than one, find two readings with a drop smaller than d that nevertheless cross a bin boundary. Explain why the search can therefore reject an acceptable pair of endpoints.

**Solution.** Choose d followed by d minus one. The drop is exactly one. The first quotient is one and the second is zero. A comparison of bins rejects the pair even though it meets the tolerance. Thus the proof extracted a sufficient test for acceptance, and optimizing the first acceptable time would be a different problem.
-/

theorem alarm (d : Nat) (hd : 1 < d) :
    ∃ x y : Nat, y < x ∧ x < y + d ∧ x/d ≠ y/d := by
  refine ⟨d, d-1, by omega, by omega, ?_⟩
  rw [Nat.div_self (by omega), Nat.div_eq_of_lt (by omega)]
  decide


/-!
# 5. Making two clocks agree

A laboratory with two instruments needs both readings to be quiet on the very same interval. Running the search separately returns two candidate windows. If the windows are disjoint, a quiet reading on one says little about the other. Even the tempting rule of taking the later start needs justification.

**Counterexample 5.1 · Staggered failures.** With unit durations, there are two falling sequences starting at one for which locate with fuel one returns zero and one respectively, yet the first sequence fails the test at the later start.

**Proof.** Delay the first drop through time one and the second through time zero. The first instrument reads one at both zero and one, so its search returns zero. The second changes during that comparison, and its search moves to one with no fuel left. At one the first instrument still reads one, but at two it reads zero. The earlier success did not persist.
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
## A potential shared by both instruments

A potential is a numerical quantity chosen to measure the progress of a search. Here we want every failed joint test to lower the potential, independently of which instrument was responsible. Use the sum of the two readings. The hidden danger in a sum is compensation. A rise in one term could mask a fall in the other. Our hypotheses rule out precisely that behavior.

**Lemma 5.2 · Splitting a certificate.** For two falling sequences f and h, a quiet window for their sum is equivalent to a quiet window at the same start and duration for each separately.

**Proof.** Fix a point of the window. Both of its readings are bounded above by the corresponding starting readings. If either were strictly smaller, the sum would be strictly smaller too. Equality of sums thus forces the two individual equalities at that point. In the reverse direction simply add the two equalities at each point. The upper bounds are needed only for the forward argument.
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
**Exercise 5.3 · Two duration requests.** Let falling f and h be given together with possibly different duration rules g and u. Start a walk at a, taking the larger requested duration at each step. Show that by index f at a plus h at a there is a common start at which each instrument passes its own test.

**Solution.** The sum falls by addition of the two order inequalities. Apply Theorem 2.2 to this sum with the larger-duration rule and the exact initial sum as budget. Split the resulting quiet certificate by Lemma 5.2. For the first instrument each point requested by g lies within the longer interval, since g is at most the maximum. Restrict the second certificate using the corresponding bound for u. Both restrictions retain the same left endpoint.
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
