import Std
set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true
/-!
# Programs, Bounds and Diagonal Arguments

F5 · Computability · AItoBit Mathematics Series · 2026 working edition

This original English study edition follows selected ideas from Duc-Tam Nguyen, *Math 3.0, Volume F5: Computability*, version 0.1.93. The explanations and examples in this edition have been rewritten and the scope is recorded below. The reference text and this adaptation are distributed under [CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/).

The edition text is CC BY-NC-SA 4.0. Repository code is distributed under GPL-3.0; imported libraries retain their own licenses.

The executable listings use Lean 4.36.0 and the repository's pinned Mathlib. Read the mathematical statements first, then inspect their types and proofs. Imported results retain their original hypotheses. The edition is a working study text with selected formal results.
-/

namespace EditionF5
/-!
## 1. Finite execution

Iteration applies a transition a fixed number of times. The addition law says that running m steps and then n more agrees with running m + n steps. The induction follows the first bound. This convention is useful when comparing execution traces whose boundaries are placed at different times.
-/
def iterate {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n+1, x => iterate f n (f x)
theorem iterate_add {α : Type} (f : α → α) (m n : Nat) (x : α) :
    iterate f (m+n) x = iterate f n (iterate f m x) := by
  induction m generalizing x with
  | zero => simp [iterate]
  | succ m ih => simpa [Nat.succ_add, iterate] using ih (f x)
/-!
## 2. Diagonal arguments

Given a Boolean table indexed by two natural numbers, flip each diagonal entry. The resulting row differs from row n at position n. No row therefore equals the new sequence. The argument is a statement about functions and does not by itself establish the undecidability of a particular machine model.
-/
def diagonal (f : Nat → Nat → Bool) (n : Nat) := !(f n n)
theorem diagonal_differs (f : Nat → Nat → Bool) (n : Nat) :
    diagonal f n ≠ f n n := by
  unfold diagonal
  cases f n n <;> decide
theorem no_enumeration (f : Nat → Nat → Bool) :
    ¬ ∃ n, ∀ k, f n k = diagonal f k := by
  rintro ⟨n, hn⟩
  exact diagonal_differs f n (hn n).symm
/-!
## 3. A bounded halting predicate

A transition returns either a next state or no state. Halts with bound zero is false. At a positive bound, execution has stopped immediately or the next state halts with one fewer step available. Increasing a successful bound preserves success. The proof proceeds along the shorter execution.
-/
def Halts {α : Type} (step : α → Option α) : Nat → α → Prop
  | 0, _ => False
  | n+1, x => step x = none ∨ ∃ y, step x = some y ∧ Halts step n y
theorem halts_monotone {α : Type} (step : α → Option α) (n : Nat) (x : α) :
    Halts step n x → Halts step (n+1) x := by
  induction n generalizing x with
  | zero => exact False.elim
  | succ n ih =>
    intro h
    rcases h with h | ⟨y, hy, hh⟩
    · exact Or.inl h
    · exact Or.inr ⟨y, hy, ih y hh⟩
/-!
## 4. Composing reductions

A reduction translates instances while preserving their yes-or-no answers. Two such translations compose by transitivity of equivalence. To prove undecidability for concrete machines one must additionally establish effective coding and the simulation properties of the translation. Those machine-level constructions remain outside this edition.
-/
theorem reduction_trans {α β γ : Type} {p : α → Prop} {q : β → Prop}
    {r : γ → Prop} (f : α → β) (g : β → γ)
    (hf : ∀ x, p x ↔ q (f x)) (hg : ∀ y, q y ↔ r (g y)) :
    ∀ x, p x ↔ r (g (f x)) :=
  fun x => (hf x).trans (hg (f x))
theorem diagonal_impossible (run : Nat → Nat → Bool) (d : Nat)
    (hd : ∀ n, run d n = !(run n n)) : False := by
  have h := hd d
  cases e : run d d <;> simp [e] at h
theorem bounded_witness {α : Type} (step : α → Option α) {m n : Nat}
    (h : m ≤ n) (x : α) : Halts step m x → Halts step n x := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst m
    exact id
  | succ n ih =>
    by_cases hm : m ≤ n
    · exact fun h0 => halts_monotone step n x (ih hm h0)
    · have : m = n+1 := by omega
      subst m
      exact id
theorem halts_now {α : Type} (step : α → Option α) {x : α}
    (h : step x = none) : Halts step 1 x := Or.inl h
/-!
## 5. Executing a bounded halting test

The predicate Halts describes what it means for a deterministic transition system to stop within a given budget. Since the budget is finite and each transition can be computed, we can also test it by recursion on the budget. At zero the test returns false. With a positive budget, inspect the transition. A state with no successor passes immediately. A state with a successor passes exactly when that successor passes with the remaining budget.

Correctness follows by induction on the budget, with the claim stated for every possible current state. The proof splits on the result of the transition. In the successor case determinism ensures that the witness in the relational specification is the state returned by the transition. Thus the recursive call tests precisely the required witness.
-/
def checkHalts {A : Type} (step : A → Option A) : Nat → A → Bool
  | 0, _ => false
  | n+1, x =>
    match step x with
    | none => true
    | some y => checkHalts step n y

theorem checkHalts_correct {A : Type} (step : A → Option A) (n : Nat) (x : A) :
    checkHalts step n x = true ↔ Halts step n x := by
  induction n generalizing x with
  | zero => simp [checkHalts, Halts]
  | succ n ih =>
    cases h : step x with
    | none => simp [checkHalts, Halts, h]
    | some y => simpa [checkHalts, Halts, h] using ih y

/-!
## 6. A countdown and a looping transition

The countdown state n + 1 transitions to n, and zero has no successor. Starting at state x, a positive check is possible exactly when the budget exceeds x. For positive budget and positive state the recursion reduces both by one. At state zero any positive budget suffices.

**Exercise 6.1.** A self-loop always returns the current state as its successor. Prove that no finite budget witnesses a halt. In the successor case the test returns the result of the same state at the smaller budget.
-/
def countdown : Nat → Option Nat
  | 0 => none
  | n+1 => some n

theorem countdown_budget (n x : Nat) :
    checkHalts countdown n x = true ↔ x < n := by
  induction n generalizing x with
  | zero => simp [checkHalts]
  | succ n ih =>
    cases x with
    | zero => simp [checkHalts, countdown]
    | succ x => simpa [checkHalts, countdown, Nat.succ_lt_succ_iff] using ih x

theorem loop_never_halts {A : Type} (n : Nat) (x : A) :
    ¬ Halts (fun y : A => some y) n x := by
  have hc : checkHalts (fun y : A => some y) n x = false := by
    induction n with
    | zero => rfl
    | succ n ih => exact ih
  intro halt
  have h := (checkHalts_correct (fun y : A => some y) n x).mpr halt
  rw [hc] at h
  cases h

/-!
## 7. The halting diagonal and its hypotheses

Write H(p, x) for the claim that program p terminates on input x. Suppose a Boolean function predicts H correctly for every pair. Suppose the program model also supplies a code d whose run on x terminates precisely when the prediction for (x, x) is false. Evaluating the prediction and this program at d produces a contradiction in either Boolean case.

This theorem isolates the diagonal argument. Its code-existence hypothesis is where closure under branching and access to the purported predictor enter a concrete machine proof. The bounded test from Section 5 answers a different question because its specification includes a finite budget.
-/
theorem abstract_halting_diagonal (H : Nat → Nat → Prop)
    (predict : Nat → Nat → Bool)
    (correct : ∀ p x, predict p x = true ↔ H p x)
    (implemented : ∃ d, ∀ x, H d x ↔ predict x x = false) : False := by
  obtain ⟨d, hd⟩ := implemented
  have contradiction := (correct d d).trans (hd d)
  cases eq : predict d d <;> simp [eq] at contradiction

end EditionF5

/-!
## Scope and further study

The diagonal argument concerns Boolean tables. Machine encodings, universality, Rice’s theorem and complexity theory require further formalization.

For the reference text, see the attached Math 3.0 volume identified on the title page. The Lean source is the authoritative checked text for this edition.
-/
