import Std

set_option warningAsError true
set_option doc.verso true
set_option doc.verso.suggestions false

namespace T20

/-!
# Arithmetic Statistics

Research study draft · 2026

Arithmetic statistics studies distributions of number-theoretic
properties. Finite samples give exact counts before any limiting
probability is considered. This draft develops counting identities
for events and elementary examples of residue conditions. Asymptotic
estimates and probabilistic number theory remain to be developed.
-/

/-!
# 1. Samples and events

A sample is a list of integers, with repetitions allowed. An event
is a Boolean test. Its count records the number of successful
observations, including multiplicity.

Exercise 1. Two entries in the sample are even.
-/
def count {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | a :: xs => (if p a then 1 else 0) + count p xs

theorem exercise_count : count (fun n : Nat => n % 2 == 0) [1, 2, 4] = 2 := by decide

theorem count_bound {α : Type} (p : α → Bool) (xs : List α) :
    count p xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    cases h : p a <;> simp [count, h] <;> omega

/-!
# 2. Concatenating samples

Counts add when samples are concatenated. This is the basic
identity for aggregating observations from separate ranges.

Exercise 2. Split a sample into two pieces.
-/
theorem count_append {α : Type} (p : α → Bool) (xs ys : List α) :
    count p (xs ++ ys) = count p xs + count p ys := by
  induction xs with
  | nil => simp [count]
  | cons a xs ih =>
    simp only [List.cons_append, count, ih]
    omega

theorem exercise_append {α : Type} (p : α → Bool) (a b : α) :
    count p [a,b] = count p [a] + count p [b] :=
  count_append p [a] [b]

/-!
# 3. Complementary events

Each observation belongs to exactly one of an event and its
complement. Their counts sum to the sample size.

Exercise 3. One of three observations fails the parity test.
-/
theorem count_complement {α : Type} (p : α → Bool) (xs : List α) :
    count p xs + count (fun x => !(p x)) xs = xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    cases h : p a <;> simp [count, h] at * <;> omega

theorem exercise_complement : count (fun n : Nat => !(n % 2 == 0)) [1,2,4] = 1 := by
  decide

/-!
# 4. Inclusion and exclusion

For two events, adding the two counts counts their intersection
twice. The union and intersection counts together equal the sum
of the original counts.

Exercise 4. Verify the identity on overlapping tests.
-/
theorem count_union {α : Type} (p q : α → Bool) (xs : List α) :
    count (fun x => p x || q x) xs + count (fun x => p x && q x) xs =
      count p xs + count q xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    cases hp : p a <;> cases hq : q a <;>
      simp [count, hp, hq] at * <;> omega

theorem exercise_union :
    count (fun n : Nat => n % 2 == 0 || n % 3 == 0) [1,2,3,6] = 3 := by decide

/-!
# 5. Restricting observations

If every observation satisfying one test also satisfies another,
the first count cannot exceed the second count.

Exercise 5. Multiples of six are even.
-/
theorem count_mono {α : Type} (p q : α → Bool)
    (h : ∀ a, p a = true → q a = true) (xs : List α) :
    count p xs ≤ count q xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases hp : p a with
    | false =>
      cases hq : q a <;> simp [count, hp, hq] at * <;> omega
    | true =>
      have hq := h a hp
      simp [count, hp, hq] at *
      omega

theorem exercise_restrict :
    count (fun n : Nat => n % 6 == 0) [2,3,6,12] ≤
      count (fun n => n % 2 == 0) [2,3,6,12] := by decide

/-!
# 6. Reindexing a sample

Applying a function to every observation is equivalent to
composing the test with that function.

Exercise 6. Test the parity of doubled observations.
-/
theorem count_map {α β : Type} (p : β → Bool) (f : α → β) (xs : List α) :
    count p (xs.map f) = count (fun a => p (f a)) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons, count, ih]

theorem exercise_map :
    count (fun n : Nat => n % 2 == 0) ([1,2,3].map (fun n => 2*n)) = 3 := by decide

/-!
# 7. Repeating a sample

Repeating a sample doubles every count. Consequently the empirical
frequency is unchanged whenever the sample is nonempty.

Exercise 7. Repeat a sample with two successes.
-/
theorem count_repeat_twice {α : Type} (p : α → Bool) (xs : List α) :
    count p (xs ++ xs) = 2 * count p xs := by
  rw [count_append]
  omega

theorem exercise_repeat :
    count (fun n : Nat => n % 2 == 0) ([2,3,4] ++ [2,3,4]) = 4 := by decide

/-!
# 8. Empirical frequencies

A frequency can be represented by its numerator and denominator.
For positive denominators, equality is tested by cross multiplication.
The condition below expresses this equality without division.

Exercise 8. Two copies of a sample give the same frequency.
-/
def SameRatio (a b c d : Nat) : Prop := a * d = c * b

theorem repeat_ratio (a b : Nat) : SameRatio a b (2*a) (2*b) := by
  unfold SameRatio
  rw [Nat.mul_left_comm a 2 b]
  rw [Nat.mul_assoc]

theorem exercise_ratio : SameRatio 2 3 4 6 := by unfold SameRatio; decide

/-!
# 9. Residue classes

An integer's residue modulo a positive modulus determines its
class. The remainder is unchanged by taking the remainder again.

Exercise 9. Reduce a number modulo seven twice.
-/
theorem residue_twice (n m : Nat) : (n % m) % m = n % m :=
  Nat.mod_mod _ _

theorem exercise_residue : (123 % 7) % 7 = 4 := by decide

theorem residue_shift (n m : Nat) : (n + m) % m = n % m :=
  Nat.add_mod_right _ _

/-!
# 10. Scope

Finite identities can be used to organize arithmetic samples.
A full account would establish limiting distributions and error
bounds, including the hypotheses required for such limits.

Exercise 10. A sample partitions into successes and failures.
-/
theorem exercise_partition (xs : List Nat) :
    count (fun n => n % 2 == 0) xs +
      count (fun n => !(n % 2 == 0)) xs = xs.length :=
  count_complement _ _

end T20
