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

end F22
