import Std

set_option warningAsError true
set_option doc.verso true
set_option doc.verso.suggestions false

namespace T9

/-!
# Sieve Methods

Research study draft · 2026

A sieve removes candidates that fail a divisibility test. This
working volume begins with the exact finite sieve and its correctness.
Analytic sieve estimates and the distribution of primes remain open.

The Lean 4.36.0 listings use Std. The definition of primality below
is a trial-division criterion for natural numbers.
-/

/-!
# 1. Keeping candidates

A test at divisor d keeps n if n is d itself or if the remainder
of n on division by d is nonzero. The exception prevents a prime
from being removed by its own test. We use divisors at least two
in the final sieve.

Exercise 1. The test at three keeps six? Its remainder is zero,
so the answer is no. It keeps seven.
-/
def keep (d n : Nat) : Bool := decide (n = d ∨ n % d ≠ 0)

theorem keep_spec (d n : Nat) : keep d n = true ↔ n = d ∨ n % d ≠ 0 := by
  simp [keep]

theorem exercise_keep : keep 3 6 = false ∧ keep 3 7 = true := by decide

/-!
# 2. A sequence of tests

Apply each test to the surviving candidates. Filtering preserves
their relative order and multiplicity. The result is independent
of the order as a membership predicate, a fact proved below.

Exercise 2. Testing `[2,3,4,5,6]` at two leaves `[2,3,5]`.
-/
def sieve : List Nat → List Nat → List Nat
  | [], xs => xs
  | d :: ds, xs => sieve ds (xs.filter (keep d))

theorem exercise_sieve : sieve [2] [2, 3, 4, 5, 6] = [2, 3, 5] := by decide

theorem sieve_membership (ds xs : List Nat) (n : Nat) :
    n ∈ sieve ds xs ↔ n ∈ xs ∧ ∀ d ∈ ds, n = d ∨ n % d ≠ 0 := by
  induction ds generalizing xs with
  | nil => simp [sieve]
  | cons d ds ih =>
    change n ∈ sieve ds (xs.filter (keep d)) ↔ _
    rw [ih]
    simp [keep, and_assoc]

/-!
# 3. Soundness of removal

A surviving candidate passes every test. In particular, if d
is among the tested divisors and n differs from d, its remainder
must be nonzero.

Exercise 3. A multiple of a tested divisor other than itself
cannot survive.
-/
theorem survivor_not_multiple (ds xs : List Nat) (n d : Nat)
    (hn : n ∈ sieve ds xs) (hd : d ∈ ds) (hne : n ≠ d) :
    n % d ≠ 0 := by
  have ht := (sieve_membership ds xs n).mp hn
  rcases ht.2 d hd with he | hr
  · exact False.elim (hne he)
  · exact hr

theorem exercise_removed : 6 ∉ sieve [3] [5, 6, 7] := by decide

/-!
# 4. Completeness of the test

If a candidate belongs to the input and passes every test,
it belongs to the output. This direction ensures that the sieve
does not discard a number without a failing test.

Exercise 4. Seven survives tests at two, three and five.
-/
theorem survivor_of_tests (ds xs : List Nat) (n : Nat) (hx : n ∈ xs)
    (ht : ∀ d ∈ ds, n = d ∨ n % d ≠ 0) : n ∈ sieve ds xs :=
  (sieve_membership ds xs n).mpr ⟨hx, ht⟩

theorem exercise_survivor : 7 ∈ sieve [2, 3, 5] [6, 7, 8] := by decide

/-!
# 5. Order of tests

Reordering the tests may change the intermediate lists but does
not change which candidates survive. The theorem uses mutual
membership of the test lists and makes no claim about order or
multiplicity of output entries.

Exercise 5. Testing at two and three in either order gives the
same surviving members.
-/
theorem sieve_same_members (ds es xs : List Nat)
    (h : ∀ d, d ∈ ds ↔ d ∈ es) (n : Nat) :
    n ∈ sieve ds xs ↔ n ∈ sieve es xs := by
  rw [sieve_membership, sieve_membership]
  constructor
  · intro ⟨hx, ht⟩
    exact ⟨hx, fun d hd => ht d ((h d).mpr hd)⟩
  · intro ⟨hx, ht⟩
    exact ⟨hx, fun d hd => ht d ((h d).mp hd)⟩

theorem exercise_order :
    5 ∈ sieve [2, 3] [4, 5, 6] ∧ 5 ∈ sieve [3, 2] [4, 5, 6] := by decide

/-!
# 6. The trial-division range

To test n for primality, consider the possible proper divisors
from two up to n−1. The filtered range excludes zero and one.

Exercise 6. The proper trial divisors of five are two, three, four.
-/
def trials (n : Nat) : List Nat := (List.range n).filter (fun d => decide (2 ≤ d))

theorem trials_spec (n d : Nat) : d ∈ trials n ↔ 2 ≤ d ∧ d < n := by
  simp [trials, List.mem_filter, List.mem_range, and_comm]

theorem exercise_trials : trials 5 = [2, 3, 4] := by decide

/-!
# 7. A primality predicate

A natural number is prime in the trial-division formulation if
it is at least two and has no proper divisor in the trial range.
The lower bound excludes zero and one explicitly.

Exercise 7. Two has no proper trial divisor.
-/
def TrialPrime (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ d ∈ trials n, n % d ≠ 0

theorem two_prime : TrialPrime 2 := by
  constructor
  · decide
  · intro d hd
    have ht := (trials_spec 2 d).mp hd
    omega

theorem exercise_composite : ¬ TrialPrime 4 := by
  intro h
  have ht := h.2 2 (by decide)
  exact ht (by decide)

/-!
# 8. Sieve correctness for one candidate

For n≥2, no proper trial divisor equals n. Consequently n passes
all tests in its own trial range exactly when it is prime in the
trial-division formulation.

Exercise 8. Five survives all its proper trial divisors.
-/
theorem prime_iff_survives (n : Nat) (hn : 2 ≤ n) :
    TrialPrime n ↔ n ∈ sieve (trials n) [n] := by
  rw [sieve_membership]
  constructor
  · intro hp
    refine ⟨by simp, ?_⟩
    intro d hd
    exact Or.inr (hp.2 d hd)
  · intro h
    refine ⟨hn, ?_⟩
    intro d hd
    have ht := (trials_spec n d).mp hd
    rcases h.2 d hd with he | hr
    · omega
    · exact hr

theorem exercise_five : 5 ∈ sieve (trials 5) [5] := by decide

/-!
# 9. Small certificates

A compositeness certificate consists of a proper divisor with
zero remainder. Such a certificate rules out trial primality.

Exercise 9. Three certifies that nine is not prime.
-/
theorem divisor_obstruction (n d : Nat) (hd : 2 ≤ d) (hlt : d < n)
    (hz : n % d = 0) : ¬ TrialPrime n := by
  intro hp
  exact hp.2 d ((trials_spec n d).mpr ⟨hd, hlt⟩) hz

theorem exercise_nine : ¬ TrialPrime 9 :=
  divisor_obstruction 9 3 (by decide) (by decide) (by decide)

/-!
# 10. Building a prime list

Filter a range of numbers by the trial-prime test. A decidable
instance is needed for computation. The resulting membership
criterion separates the range bound from primality.

Exercise 10. Below ten the trial primes are 2, 3, 5 and 7.
-/
instance (n : Nat) : Decidable (TrialPrime n) := by
  unfold TrialPrime
  infer_instance

def primesBelow (n : Nat) : List Nat :=
  (List.range n).filter (fun k => decide (TrialPrime k))

theorem primes_below_spec (n k : Nat) :
    k ∈ primesBelow n ↔ k < n ∧ TrialPrime k := by
  simp [primesBelow, List.mem_filter, List.mem_range]

theorem exercise_primes : primesBelow 10 = [2, 3, 5, 7] := by decide

/-!
# 11. Candidate bounds

Filtering cannot increase the number of entries. This fact
applies at every stage of a sieve. It bounds stored candidates
and does not by itself bound arithmetic running time.

Exercise 11. A sieve of five entries has at most five survivors.
-/
theorem filter_bound {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => cases hx : p x <;> simp [hx] <;> omega

theorem sieve_bound (ds xs : List Nat) : (sieve ds xs).length ≤ xs.length := by
  induction ds generalizing xs with
  | nil => exact Nat.le_refl _
  | cons d ds ih =>
    exact Nat.le_trans (ih _) (filter_bound _ _)

theorem exercise_bound : (sieve [2, 3] [2, 3, 4, 5, 6]).length ≤ 5 := by decide

/-!
# 12. Duplicate tests

Repeating a divisor test does not alter the set of survivors.
The membership version follows directly from the sieve criterion.

Exercise 12. Testing at two twice gives the same membership
as testing at two once.
-/
theorem duplicate_test (d : Nat) (ds xs : List Nat) (n : Nat) :
    n ∈ sieve (d :: d :: ds) xs ↔ n ∈ sieve (d :: ds) xs := by
  rw [sieve_membership, sieve_membership]
  simp

theorem exercise_duplicate :
    3 ∈ sieve [2, 2] [3, 4] ↔ 3 ∈ sieve [2] [3, 4] := by decide

/-!
# 13. Scope

The exact finite sieve is correct for the specified trial tests.
A fast sieve can restrict work using further number-theoretic
facts. Analytic sieve methods estimate counts of survivors using
information about divisibility in larger sets. Those estimates
need hypotheses beyond the membership identities proved here.

Exercise 13. Every number listed by primesBelow satisfies the
trial-prime predicate.
-/
theorem listed_prime (n k : Nat) (h : k ∈ primesBelow n) : TrialPrime k :=
  ((primes_below_spec n k).mp h).2

end T9
