import Std
import Lean

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option doc.verso true
set_option doc.verso.suggestions false

namespace C36

/-!
# Mathematics of Evolution

Research study draft · 2026

A two-type population can be modeled by counts of each type.
Differential reproduction changes their proportions. This draft
develops exact finite-count identities and a selection inequality.
Stochastic models, population genetics and continuous dynamics
require further development.
-/

/-!
# 1. Population counts

A population is represented by two nonnegative counts.
Its total is the sum of those counts.

Exercise 1. Compute the population size.
-/
structure Pop where
  a : Nat
  b : Nat
  deriving DecidableEq, Repr

def size (p : Pop) : Nat := p.a + p.b
theorem exercise_size : size ⟨3,5⟩ = 8 := rfl
def combine (p q : Pop) : Pop := ⟨p.a+q.a, p.b+q.b⟩
theorem size_combine (p q : Pop) : size (combine p q) = size p + size q := by
  simp [size, combine] <;> omega
theorem exercise_combine : combine ⟨2,1⟩ ⟨1,3⟩ = ⟨3,4⟩ := rfl

/-!
# 2. Frequencies as ratios

A frequency is a count divided by the population size.
For positive sizes, cross multiplication compares frequencies
without introducing division.

Exercise 2. Compare two equal proportions.
-/
def RatioLE (a b c d : Nat) : Prop := a*d ≤ c*b
theorem exercise_ratio : RatioLE 2 4 3 6 := by unfold RatioLE; decide
theorem ratio_refl (a b : Nat) : RatioLE a b a b := Nat.le_refl _
theorem ratio_trans (a b c d e f : Nat) (hd : 0 < d)
    (h : RatioLE a b c d) (k : RatioLE c d e f) : RatioLE a b e f := by
  unfold RatioLE at *
  have h₁ := Nat.mul_le_mul_right f h
  have h₂ := Nat.mul_le_mul_right b k
  have q : (a*f)*d ≤ (e*b)*d := by
    calc
      (a*f)*d = (a*d)*f := by ac_rfl
      _ ≤ (c*d)*f := h₁
      _ = (c*f)*d := by ac_rfl
      _ ≤ (e*d)*b := h₂
      _ = (e*b)*d := by ac_rfl
  exact Nat.le_of_mul_le_mul_right q hd

/-!
# 3. Reproduction

Each individual of a type contributes a fixed number of
offspring. The two reproduction factors can differ.

Exercise 3. Compute a generation after selection.
-/
def reproduce (p : Pop) (f g : Nat) : Pop := ⟨p.a*f, p.b*g⟩
theorem exercise_reproduce : reproduce ⟨3,2⟩ 2 3 = ⟨6,6⟩ := rfl
theorem reproduction_size (p : Pop) (f g : Nat) :
    size (reproduce p f g) = p.a*f + p.b*g := rfl

/-!
# 4. Neutral reproduction

If both types reproduce at the same positive rate, their
relative frequencies are unchanged. The cross-products
of the old and new counts agree even at rate zero.

Exercise 4. Check the cross-products for a neutral generation.
-/
theorem neutral (p : Pop) (k : Nat) :
    (reproduce p k k).a * size p = p.a * size (reproduce p k k) := by
  simp [reproduce, size, Nat.mul_add, Nat.add_mul, Nat.mul_assoc,
    Nat.mul_comm, Nat.mul_left_comm]
theorem exercise_neutral :
    (reproduce ⟨2,3⟩ 4 4).a * size ⟨2,3⟩ =
      2 * size (reproduce ⟨2,3⟩ 4 4) := neutral ⟨2,3⟩ 4

/-!
# 5. Selection

When the first type has at least as large a reproduction
factor, its frequency cannot decrease. The statement compares
cross-products and applies to positive population sizes.

Exercise 5. Check selection in a small population.
-/
theorem selection (p : Pop) (f g : Nat) (h : g ≤ f) :
    RatioLE p.a (size p) (reproduce p f g).a (size (reproduce p f g)) := by
  unfold RatioLE
  simp only [size, reproduce, Nat.mul_add, Nat.add_mul,
    Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have q := Nat.mul_le_mul_left (p.a*p.b) h
  simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] at q
  omega

theorem exercise_selection :
    RatioLE 3 (size ⟨3,2⟩) (reproduce ⟨3,2⟩ 2 1).a
      (size (reproduce ⟨3,2⟩ 2 1)) := selection ⟨3,2⟩ 2 1 (by decide)

/-!
# 6. Extinction of a type

A type absent from a population cannot appear through this
reproduction rule alone. Mutation would require another term.

Exercise 6. An absent first type remains absent.
-/
theorem absent (p : Pop) (f g : Nat) (h : p.a = 0) :
    (reproduce p f g).a = 0 := by simp [reproduce, h]
theorem exercise_absent (b f g : Nat) : (reproduce ⟨0,b⟩ f g).a = 0 :=
  absent _ _ _ rfl

/-!
# 7. Iterated generations

A fixed reproduction rule can be applied repeatedly. Each
generation depends only on the previous population.

Exercise 7. Compute two generations.
-/
def generations (p : Pop) (f g : Nat) : Nat → Pop
  | 0 => p
  | n+1 => reproduce (generations p f g n) f g
theorem exercise_generations : generations ⟨1,2⟩ 2 3 2 = ⟨4,18⟩ := by decide
theorem generations_absent (p : Pop) (f g : Nat) (h : p.a = 0) (n : Nat) :
    (generations p f g n).a = 0 := by
  induction n with
  | zero => exact h
  | succ n ih => exact absent _ _ _ ih

/-!
# 8. Repeated selection

At each generation, the same comparison applies to the
current population. Positive sizes are needed to interpret
the cross-product comparisons as frequencies.

Exercise 8. Compare two successive generations.
-/
theorem generation_selection (p : Pop) (f g : Nat) (h : g ≤ f) (n : Nat) :
    RatioLE (generations p f g n).a (size (generations p f g n))
      (generations p f g (n+1)).a (size (generations p f g (n+1))) :=
  selection _ _ _ h

/-!
# 9. Exchange of labels

Swapping the names of the types exchanges their reproduction
factors. The underlying counts follow the same rule.

Exercise 9. Relabel a generation.
-/
def swap (p : Pop) : Pop := ⟨p.b,p.a⟩
theorem swap_twice (p : Pop) : swap (swap p) = p := by cases p; rfl
theorem swap_reproduce (p : Pop) (f g : Nat) :
    swap (reproduce p f g) = reproduce (swap p) g f := rfl
theorem exercise_swap (p : Pop) : size (swap p) = size p := by
  simp [size, swap, Nat.add_comm]

/-!
# 10. Scope

This deterministic model assumes fixed reproduction factors.
Random offspring counts, mutation, finite population drift and
frequency-dependent fitness require richer models.

Exercise 10. Apply the selection inequality to any generation.
-/
theorem exercise_step (p : Pop) (f g n : Nat) (h : g ≤ f) :
    RatioLE (generations p f g n).a (size (generations p f g n))
      (reproduce (generations p f g n) f g).a
      (size (reproduce (generations p f g n) f g)) :=
  selection _ _ _ h

end C36
