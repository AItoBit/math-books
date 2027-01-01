import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

namespace X14

/-!
# Arithmetic Quantum Chaos

A study edition on periodic dynamics, 2026

Periodic classical trajectories enter trace formulas in
quantum chaos. This edition establishes elementary identities
for iterated maps and return times. Spectral trace formulas
and arithmetic quantum maps require further development.
-/

variable {X Y : Type*}

/-!
# 1. Return times

A point returns after n steps if the n-fold iterate fixes it.
Zero is always a return time.

Exercise 1. Prove closure of return times under addition.
-/
def Returns (f : X → X) (x : X) (n : ℕ) : Prop := f^[n] x = x

theorem returns_zero (f : X → X) (x : X) : Returns f x 0 := rfl

theorem returns_add (f : X → X) (x : X) {m n : ℕ}
    (hm : Returns f x m) (hn : Returns f x n) :
    Returns f x (m+n) := by
  unfold Returns at *
  rw [Function.iterate_add_apply, hn, hm]

theorem returns_multiple (f : X → X) (x : X) {n : ℕ}
    (hn : Returns f x n) (k : ℕ) : Returns f x (n*k) := by
  induction k with
  | zero => simpa using returns_zero f x
  | succ k ih =>
    rw [Nat.mul_succ]
    exact returns_add f x ih hn

/-!
# 2. Transporting orbits

A map between two systems is a semiconjugacy when it
commutes with one step of evolution. Induction extends
the relation to every iterate.

Exercise 2. Establish the iterate identity.
-/
theorem semiconjugate_iterate (f : X → X) (g : Y → Y) (h : X → Y)
    (hh : ∀ x, h (f x) = g (h x)) (n : ℕ) (x : X) :
    h (f^[n] x) = g^[n] (h x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', hh, ih, Function.iterate_succ_apply']

theorem returns_transport (f : X → X) (g : Y → Y) (h : X → Y)
    (hh : ∀ x, h (f x) = g (h x)) {x : X} {n : ℕ}
    (hn : Returns f x n) : Returns g (h x) n := by
  unfold Returns at *
  rw [← semiconjugate_iterate f g h hh n x, hn]

theorem returns_reflect (f : X → X) (g : Y → Y) (h : X → Y)
    (hh : ∀ x, h (f x) = g (h x)) (hi : Function.Injective h)
    {x : X} {n : ℕ} (hn : Returns g (h x) n) :
    Returns f x n := by
  apply hi
  rw [semiconjugate_iterate f g h hh n x]
  exact hn

/-!
# 3. Fixed points

If a point is fixed after one step, every iterate fixes it.
This is the simplest periodic orbit.

Exercise 3. Prove the statement using the return-time lemma.
-/
theorem fixed_returns (f : X → X) (x : X) (hx : f x = x)
    (n : ℕ) : Returns f x n := by
  have h : Returns f x 1 := by simpa [Returns] using hx
  simpa using returns_multiple f x h n

/-!
# 4. Scope

Return times are closed under addition and preserved by
semiconjugacies. The trace of a quantum evolution operator
requires a Hilbert space and appropriate operator hypotheses.
No trace formula is established here.
-/

end X14
