import Std
set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true
/-!
# Proofs by Construction

F1 · Proofs · AItoBit Mathematics Series · 2026 working edition

This original English study edition follows selected ideas from Duc-Tam Nguyen, *Math 3.0, Volume F1: Proofs*, version 0.1.93. The explanations and examples in this edition have been rewritten and the scope is recorded below. The reference text and this adaptation are distributed under [CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/).

The edition text is CC BY-NC-SA 4.0. Repository code is distributed under GPL-3.0; imported libraries retain their own licenses.

The executable listings use Lean 4.36.0 and the repository's pinned Mathlib. Read the mathematical statements first, then inspect their types and proofs. Imported results retain their original hypotheses. The edition is a working study text with selected formal results.
-/

namespace EditionF1
/-!
## 1. Implications as instructions

A proof of an implication accepts evidence for its premise and returns evidence for its conclusion. If a library card gives borrowing rights and borrowing rights permit renewal, a card is enough for renewal. The converse needs another argument. The function chain records the two steps in the order they are used. Contraposition instead takes a refutation of the conclusion and turns it into a refutation of the premise.
-/
/-!
**Exercise 1.1.** From P → Q and Q → R, derive P → R. Given evidence p for P, apply the first map to p and then apply the second map to that result.
-/
theorem chain {P Q R : Prop} (h : P → Q) (k : Q → R) : P → R :=
  fun p => k (h p)
theorem contrapose {P Q : Prop} (h : P → Q) : ¬ Q → ¬ P :=
  fun nq p => nq (h p)
theorem witness {α : Type} {P Q : α → Prop}
    (h : ∀ x, P x → Q x) : (∃ x, P x) → ∃ x, Q x :=
  fun ⟨x, hx⟩ => ⟨x, h x hx⟩
/-!
## 2. Functions and witnesses

To show that a composite is injective, begin with equal outputs. Cancel the outer function using its injectivity, then cancel the inner function. An existential statement carries a witness together with its property. The witness theorem keeps the same element while changing the property proved about it.
-/
/-!
**Exercise 2.1.** Let f and g be injective. Prove that their composite is injective. Given equality of outputs, use injectivity of g to recover equality after f. Then use injectivity of f.
-/
theorem compose_injective {α β γ : Type} {f : α → β} {g : β → γ}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (g ∘ f) :=
  fun _ _ h => hf (hg h)
/-!
## 3. Induction on a construction

Define doubling by starting at zero and adding two at each successor. The closed expression n + n satisfies the same recurrence. Induction compares the two constructions at zero and at a successor. In the successor case the induction hypothesis replaces the recursive call with the expression already understood.
-/
def double : Nat → Nat
  | 0 => 0
  | n + 1 => double n + 2
/-!
**Exercise 3.1.** Show that the recursive doubling function satisfies double n = n + n. Use induction on n and expand the recursive definition once in each case.
-/
theorem double_eq (n : Nat) : double n = n + n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [double, ih]; omega
/-!
## 4. Cases and relations

A proof of a disjunction gives one of two cases. If the left case implies the desired right case, both branches end at the same conclusion. For a function f, the relation f x = f y is transitive because equality is transitive. It can identify distinct inputs, so it need not be ordinary equality.
-/
/-!
**Exercise 4.1.** Given P ∨ Q and P → Q, derive Q. Apply the implication in the first case and take the given proof of Q in the second.
-/
theorem cases_imp {P Q : Prop} (h : P ∨ Q) (p : P → Q) : Q := by
  cases h with
  | inl hp => exact p hp
  | inr hq => exact hq
theorem forall_comp {α β γ : Type} (f : α → β) (g : β → γ)
    (p : γ → Prop) (h : ∀ x, p (g (f x))) : ∀ x, p ((g ∘ f) x) := h
theorem kernel_trans {α β : Type} (f : α → β) {x y z : α}
    (h : f x = f y) (k : f y = f z) : f x = f z := h.trans k
/-!
## 5. Arithmetic with witnesses

Write an even number as twice a natural number. If a = 2i and b = 2j, then i + j witnesses that a + b is even. The proof separates extracting witnesses from checking their arithmetic. Equal remainders also compose transitively, including the convention Lean uses for remainder modulo zero.
-/
/-!
**Exercise 5.1.** Show that a sum of two even natural numbers is even. Extract their two half-values and use the sum of those half-values as the witness.
-/
theorem even_add (a b : Nat) (ha : ∃ k, a = 2*k) (hb : ∃ k, b = 2*k) :
    ∃ k, a+b = 2*k := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  exact ⟨i+j, by omega⟩
theorem remainder_unique (a b q r s : Nat)
    (h : a = b*q+r) (k : a = b*q+s) : r = s := by omega
theorem congruence_trans (a b c m : Nat) (h : a % m = b % m)
    (k : b % m = c % m) : a % m = c % m := h.trans k
theorem induction_step_example (n : Nat) : n ≤ double n := by
  rw [double_eq]
  omega
/-!
## 6. Quantifiers and uniform choices

A universal claim tells us what to do for each input. A claim of the form “for each input there exists an output” permits that output to depend on the input. Reversing the quantifiers asserts the existence of one output that works for every input.

The following pair of statements makes the difference visible on the two-element type. Each Boolean has an equal Boolean, witnessed by itself. A uniform Boolean equal to both false and true would identify the two constructors. The proof asks for the two outputs explicitly and composes their equalities.

**Exercise 6.1.** Suppose a predicate P fails at a specified element x. Refute the claim that P holds at every element. Evaluate the universal hypothesis at x and combine it with the given failure.
-/
theorem pointwise_choice : ∀ b : Bool, ∃ c : Bool, b = c :=
  fun b => ⟨b, rfl⟩

theorem no_uniform_choice : ¬ ∃ c : Bool, ∀ b : Bool, b = c := by
  rintro ⟨c, hc⟩
  have collision : false = true := (hc false).trans (hc true).symm
  cases collision

theorem refute_universal {α : Type} {P : α → Prop} (x : α) (hx : ¬ P x) :
    ¬ ∀ y, P y :=
  fun h => hx (h x)

/-!
## 7. Sets and inverse images

Represent a subset of a type A by a predicate on A. The intersection of two subsets consists of the inputs satisfying both predicates. The inverse image of a subset under f consists of the inputs whose f-values lie in that subset.

To find the inverse image of an intersection, test an input x. Its membership says that f(x) satisfies both predicates. This is precisely membership in the intersection of the inverse images. Lean sees the two tests as identical after unfolding the definitions.

**Exercise 7.1.** Show that inverse images preserve complements by testing membership at an arbitrary input. The negation has the same argument on both sides.
-/
abbrev Subset (A : Type) := A → Prop

def inverseImage {A B : Type} (f : A → B) (s : Subset B) : Subset A :=
  fun x => s (f x)

def intersection {A : Type} (s t : Subset A) : Subset A :=
  fun x => s x ∧ t x

def complement {A : Type} (s : Subset A) : Subset A :=
  fun x => ¬ s x

theorem inverseImage_intersection {A B : Type} (f : A → B) (s t : Subset B) :
    inverseImage f (intersection s t) =
      intersection (inverseImage f s) (inverseImage f t) := rfl

theorem inverseImage_complement {A B : Type} (f : A → B) (s : Subset B) :
    inverseImage f (complement s) = complement (inverseImage f s) := rfl

/-!
## 8. Relations, equivalence and order

A relation on A is a proposition about two elements of A. Equality of outputs under a function defines an equivalence relation on its inputs. Reflexivity uses an output's equality to itself. Symmetry reverses the output equality, and transitivity joins two such equalities.

A preorder requires reflexivity and transitivity. For a partial order, two elements related in both directions must also coincide. The natural-number relation ≤ has all three properties. Boolean values with the relation that holds for every pair give a preorder where antisymmetry fails.

**Exercise 8.1.** Prove that divisibility of natural numbers is transitive. If the second number is the first times m and the third is the second times n, the composite witness is m times n.
-/
theorem equal_outputs_equivalence {A B : Type} (f : A → B) :
    Equivalence (fun x y : A => f x = f y) :=
  ⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩

theorem natural_order_antisymmetric (a b : Nat) (h : a ≤ b) (k : b ≤ a) :
    a = b := Nat.le_antisymm h k

theorem total_boolean_relation_fails_antisymmetry :
    ¬ (∀ a b : Bool, True → True → a = b) := by
  intro h
  have collision := h false true True.intro True.intro
  cases collision

theorem divides_chain {a b c : Nat} (h : a ∣ b) (k : b ∣ c) : a ∣ c :=
  Nat.dvd_trans h k

/-!
## 9. Division with signed inputs

For a positive integer modulus m, a quotient and remainder represent z by z = qm + r with 0 ≤ r < m. The interval forces a single representative of each remainder class. For example, −17 equals (−4) times 5 plus 3. This example illustrates why the remainder convention needs to be specified for negative inputs.

**Exercise 9.1.** Find the quotient and remainder of −17 on division by 5. Multiplying −4 by 5 gives −20. Add 3 to recover −17, and check that 3 belongs to the required interval.
-/
theorem negative_division_example :
    (-17 : Int) = (-4) * 5 + 3 ∧ (0 : Int) ≤ 3 ∧ (3 : Int) < 5 := by
  decide

theorem integer_division_unique {z m q r : Int} (hm : 0 < m)
    (h : z = q * m + r) (hr : 0 ≤ r) (hlt : r < m) :
    z / m = q ∧ z % m = r := by
  apply (Int.ediv_emod_unique hm).mpr
  refine ⟨?_, hr, hlt⟩
  rw [Int.mul_comm m q, Int.add_comm r, ← h]

theorem integer_remainder_unique_for_quotient (z q m r s : Int)
    (h : z = q * m + r) (k : z = q * m + s) : r = s := by
  omega

/-!
## 10. Congruence and divisors

On natural numbers, equality of remainders modulo a fixed positive m is the usual congruence relation. Adding the same c preserves this equality. Reduce each sum to the sum of the two remainders, then use the given equality. In Lean the reduction uses the standard library addition law for remainder.

A prime candidate can be tested by asking whether a positive proper divisor exists. For 21 it suffices to exhibit 3 and the factor 7. The witness verifies compositeness directly.

**Exercise 10.1.** Show that 35 has a divisor strictly between 1 and 35. Choose 5 and verify that multiplying it by 7 gives 35.
-/
theorem congruence_add_right (a b c m : Nat) (h : a % m = b % m) :
    (a + c) % m = (b + c) % m := by
  rw [Nat.add_mod a c m, Nat.add_mod b c m, h]

theorem proper_divisor_21 : ∃ d : Nat, 1 < d ∧ d < 21 ∧ d ∣ 21 :=
  ⟨3, by decide, by decide, ⟨7, rfl⟩⟩

theorem proper_divisor_35 : ∃ d : Nat, 1 < d ∧ d < 35 ∧ d ∣ 35 :=
  ⟨5, by decide, by decide, ⟨7, rfl⟩⟩

/-!
### Existence of prime factorization

Call n prime if it is greater than one and every divisor is one or n. Every positive natural number is a product of primes, with the empty product equal to one. Use strong induction on n. If n is prime, take the singleton list. Otherwise choose a divisor d different from one and n. Because d divides positive n it is positive and at most n, hence strictly between one and n. Writing n = dk shows that k is positive too. Since d exceeds one, k is strictly smaller than n. Factor both d and k by induction and append the lists. The product of the concatenation is the product of those two factors.
-/
def Prime (n : Nat) : Prop :=
  1 < n ∧ ∀ d : Nat, d ∣ n → d = 1 ∨ d = n

theorem prime_factorization_exists (n : Nat) (hn : 0 < n) :
    ∃ ps : List Nat, (∀ p ∈ ps, Prime p) ∧ ps.prod = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hOne : n = 1
    · subst n
      exact ⟨[], by simp, rfl⟩
    classical
    by_cases hPrime : Prime n
    · refine ⟨[n], ?_, by simp⟩
      intro p hp
      have eq : p = n := by simpa using hp
      exact eq.symm ▸ hPrime
    have nontrivial : ¬ ∀ d : Nat, d ∣ n → d = 1 ∨ d = n :=
      fun h => hPrime ⟨by omega, h⟩
    have witness : ∃ d : Nat, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
      apply Classical.byContradiction
      intro absent
      apply nontrivial
      intro d hd
      by_cases first : d = 1
      · exact Or.inl first
      · by_cases last : d = n
        · exact Or.inr last
        · exact False.elim (absent ⟨d, hd, first, last⟩)
    obtain ⟨d, hd, hdOne, hdN⟩ := witness
    have hdLt := Nat.lt_of_le_of_ne (Nat.le_of_dvd hn hd) hdN
    obtain ⟨k, hk⟩ := hd
    have hdPos : 0 < d := by
      apply Classical.byContradiction
      intro h
      have eq : d = 0 := by omega
      simp [eq] at hk
      omega
    have hkPos : 0 < k := by
      apply Classical.byContradiction
      intro h
      have eq : k = 0 := by omega
      simp [eq] at hk
      omega
    have hkLt : k < n := by
      have dGt : 1 < d := by omega
      have h := Nat.mul_lt_mul_of_pos_right dGt hkPos
      simpa [← hk] using h
    obtain ⟨ds, hds, ed⟩ := ih d hdLt hdPos
    obtain ⟨ks, hks, ek⟩ := ih k hkLt hkPos
    refine ⟨ds ++ ks, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hdMem | hkMem
      · exact hds p hdMem
      · exact hks p hkMem
    · rw [List.prod_append, ed, ek, ← hk]

/-!
## 11. Cardinality and diagonal arguments

An injection distinguishes inputs by their outputs. A surjection reaches every output. To prove that no family of subsets indexed by A contains every subset of A, use its diagonal complement. Put x into the new subset exactly when the subset indexed by x excludes x. If x indexes the new subset, evaluating at x makes its membership equivalent to its negation.

**Exercise 11.1.** Prove directly that the map from the natural numbers to themselves given by n ↦ 2n is injective and misses 1. Equality of two outputs forces equality of the inputs. The equation 2n = 1 has no natural-number solution.
-/
theorem cantor_diagonal {A : Type} (family : A → Subset A) :
    ¬ Function.Surjective family := by
  intro exhaustive
  obtain ⟨x, hx⟩ := exhaustive (fun y => ¬ family y y)
  have diagonal : family x x = (¬ family x x) := congrFun hx x
  have excludes : ¬ family x x := fun h => (Eq.mp diagonal h) h
  exact excludes (Eq.mpr diagonal excludes)

theorem twice_injective : Function.Injective (fun n : Nat => 2 * n) := by
  intro a b h
  change 2 * a = 2 * b at h
  omega

theorem twice_misses_one : ¬ Function.Surjective (fun n : Nat => 2 * n) := by
  intro surjective
  obtain ⟨n, hn⟩ := surjective 1
  change 2 * n = 1 at hn
  omega

/-!
## 12. Fractions and reading formal proofs

A fraction presentation stores an integer numerator and a positive integer denominator. Two presentations represent the same fraction if their cross-products are equal. Multiplying numerator and denominator by the same positive k preserves that equality. The proof is associativity followed by a swap of the two rightmost factors.

**Exercise 12.1.** Compare 2/6 and 1/3 without decimal approximation. Their cross-products are both 6. In the corresponding Lean proof, decidable evaluation checks the integer arithmetic.

Read the statement of each listing before its proof. For the fraction scaling theorem, notice that positivity belongs to the interpretation as a fraction. The displayed equality itself is an identity of integers and therefore has no positivity hypothesis. For the congruence theorem, notice which two expressions are rewritten before the equality of remainders is used.
-/
theorem fraction_scale_cross_product (a b k : Int) :
    a * (b * k) = (a * k) * b := by
  rw [Int.mul_comm b k, Int.mul_assoc]

theorem fraction_two_six_one_three : (2 : Int) * 3 = 1 * 6 := by
  decide

end EditionF1

/-!
## Scope and further study

The twelve sections cover elementary proof patterns, functions, arithmetic, set membership and a diagonal argument. The rational-number construction, unique prime factorization and the complete exercise collection of the reference volume remain open in this edition.

For the reference text, see the attached Math 3.0 volume identified on the title page. The Lean source is the authoritative checked text for this edition.
-/

/-!
## Repository material

The PDF and EPUB include the existing checked repository material as an appendix. Its source is maintained separately and retains the repository license.

* [Proofs](https://github.com/AItoBit/math-books/blob/main/MathBooks/Proofs.lean)
-/
