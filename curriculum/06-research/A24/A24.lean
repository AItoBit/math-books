import Std

set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true

namespace A24

/-!
# Asymptotic Group Theory

A traveller on the integer line can take one step to the right or one step to the left. If the budget is ten steps, exactly the integers between minus ten and ten are accessible. Suppose the traveller also receives a key that moves two steps in one use. Some distances change immediately. What aspects of the growth of accessible places depend on the chosen moves?

# 1. Word length on the line

Use addition as the group operation. A move is either plus one or minus one. A word is a finite list of moves. Start at zero and apply the moves in sequence. Its value is their sum, and its length is the number of moves. A ball of radius r is the set of integer values of words of length at most r.

We first show that taking detours cannot put a word beyond its length. Then we obtain a word reaching every point inside those bounds. The first part estimates all words. The second constructs a single word for each target.
-/

def step (b : Bool) : Int := if b then 1 else -1

def value : List Bool → Int
  | [] => 0
  | b :: w => step b + value w

def InBall (r : Nat) (z : Int) : Prop :=
  ∃ w, w.length ≤ r ∧ value w = z

/-!
**Lemma 1.1 · Movement bound.** For every word of length n, its value lies between minus n and n.

**Proof.** The empty word has value zero. For a nonempty word use the bound for its tail. Its head changes the value by one in the direction it specifies. The new value is therefore at least minus the tail length minus one and at most the tail length plus one. These are precisely the bounds at the new length.
-/

theorem bound (w : List Bool) :
    -(w.length : Int) ≤ value w ∧ value w ≤ (w.length : Int) := by
  induction w with
  | nil => exact ⟨by decide, by decide⟩
  | cons b w ih =>
    cases b <;> simp only [value, step, Bool.false_eq_true, ite_false, ite_true,
      List.length_cons, Int.natCast_succ] <;> omega

/-!
**Lemma 1.2 · Straight words.** Repeating the positive move n times gives length n and value n. Repeating the negative move n times gives length n and value minus n.

**Proof.** At zero both lists are empty. Adding a repeated positive move increases the length and the value by one. Adding a repeated negative move increases the length by one and decreases the value by one. The assertions follow together by induction.
-/

theorem straight (n : Nat) :
    (List.replicate n true).length = n ∧ value (List.replicate n true) = n ∧
    (List.replicate n false).length = n ∧
    value (List.replicate n false) = -(n : Int) := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    simp only [List.replicate_succ, List.length_cons, value, step,
      Bool.false_eq_true, ite_false, ite_true, ih.1, ih.2.1, ih.2.2.1, ih.2.2.2]
    refine ⟨trivial, ?_, trivial, ?_⟩ <;> omega

/-!
**Exercise 1.3 · Exact ball.** Prove that an integer belongs to the radius r ball if and only if it is between minus r and r.

**Solution.** An accessible integer is bounded by the chosen word's length and hence by r. For the converse, a nonnegative z is the integer corresponding to its natural part, written z.toNat in Lean. Its straight positive word has length at most r by the upper bound. For a negative z the same construction applied to minus z gives a natural length bounded by r using the lower bound. Use a negative straight word of that length. The case z equal to zero uses the empty word.
-/

theorem exactBall (r : Nat) (z : Int) :
    InBall r z ↔ -(r : Int) ≤ z ∧ z ≤ (r : Int) := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    have h := bound w
    omega
  · rintro ⟨lower,upper⟩
    by_cases nonnegative : 0 ≤ z
    · have h := straight z.toNat
      exact ⟨_, by rw [h.1]; omega, by rw [h.2.1]; omega⟩
    · have h := straight (-z).toNat
      exact ⟨_, by rw [h.2.2.1]; omega, by rw [h.2.2.2]; omega⟩

end A24
