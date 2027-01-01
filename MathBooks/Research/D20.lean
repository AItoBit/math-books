import Std

set_option warningAsError true
set_option doc.verso true
set_option doc.verso.suggestions false

namespace D20

/-!
# Linear Extensions and Order Dimension

Research study draft · 2026

A linear extension puts the elements of a partial order in a
sequence that respects its comparisons. Order dimension measures
how many linear orders are needed to recover the partial order
by intersection. This draft develops finite certificates for
extensions and the standard example obstruction.

The Lean 4.36.0 code uses Std. Ranks are natural numbers; a
strict rank inequality certifies an order comparison. General
dimension algorithms and further structural results remain open.
-/

/-!
# 1. Strict rank constraints

An edge u→v requires the rank of u to be smaller than that of v.
A rank function satisfying every edge also satisfies every path
of edges by transitivity.

Exercise 1. The ranks 0,1,2 satisfy the path 0→1→2.
-/
abbrev Edge := Nat × Nat

def Respects (rank : Nat → Nat) (edges : List Edge) : Prop :=
  ∀ e ∈ edges, rank e.1 < rank e.2

inductive Path (edges : List Edge) : Nat → Nat → Prop where
  | edge {u v : Nat} : (u, v) ∈ edges → Path edges u v
  | join {u v w : Nat} : Path edges u v → Path edges v w → Path edges u w

theorem path_rank (rank : Nat → Nat) (edges : List Edge)
    (h : Respects rank edges) {u v : Nat} (p : Path edges u v) :
    rank u < rank v := by
  induction p with
  | edge he => exact h _ he
  | join p q hp hq => exact Nat.lt_trans hp hq

theorem exercise_path : Path [(0, 1), (1, 2)] 0 2 :=
  Path.join (Path.edge (u := 0) (v := 1) (by decide))
    (Path.edge (u := 1) (v := 2) (by decide))

/-!
# 2. Cycles obstruct extensions

A strict rank cannot decrease around a cycle. Thus a closed
path prevents any rank assignment that respects every edge.
This includes a loop of length one.

Exercise 2. The constraints 0→1 and 1→0 cannot both hold.
-/
theorem cycle_obstruction (rank : Nat → Nat) (edges : List Edge) (u : Nat)
    (cycle : Path edges u u) : ¬ Respects rank edges := by
  intro h
  have ht := path_rank rank edges h cycle
  omega

theorem exercise_cycle (rank : Nat → Nat) :
    ¬ Respects rank [(0, 1), (1, 0)] := by
  intro h
  have h₁ := h (0, 1) (by decide)
  have h₂ := h (1, 0) (by decide)
  change rank 0 < rank 1 at h₁
  change rank 1 < rank 0 at h₂
  omega

/-!
# 3. Combining constraints

A rank respects a concatenation of edge lists exactly when it
respects each list. This permits independently supplied constraints
to be checked together.

Exercise 3. A rank respecting a list also respects its first edge.
-/
theorem respects_append (rank : Nat → Nat) (a b : List Edge) :
    Respects rank (a ++ b) ↔ Respects rank a ∧ Respects rank b := by
  constructor
  · intro h
    exact ⟨fun e he => h e (List.mem_append.mpr (Or.inl he)),
      fun e he => h e (List.mem_append.mpr (Or.inr he))⟩
  · intro ⟨ha, hb⟩ e he
    rcases List.mem_append.mp he with he | he
    · exact ha e he
    · exact hb e he

theorem exercise_first (rank : Nat → Nat) (e : Edge) (es : List Edge)
    (h : Respects rank (e :: es)) : rank e.1 < rank e.2 :=
  h e (by simp)

/-!
# 4. Changing ranks

Adding the same offset preserves every strict comparison.
Multiplying by a positive scale also preserves comparisons.
These transformations change numeric ranks without changing
the certified orientation.

Exercise 4. Adding five to ranks 0,1 gives ranks 5,6.
-/
theorem shift_respects (rank : Nat → Nat) (edges : List Edge) (k : Nat)
    (h : Respects rank edges) : Respects (fun x => rank x + k) edges := by
  intro e he
  have ht := h e he
  change rank e.1 < rank e.2 at ht
  change rank e.1 + k < rank e.2 + k
  omega

theorem exercise_shift (a b : Nat) (h : a < b) : a + 5 < b + 5 := by omega

theorem scale_respects (rank : Nat → Nat) (edges : List Edge) (k : Nat)
    (hk : 0 < k) (h : Respects rank edges) :
    Respects (fun x => k * rank x) edges := by
  intro e he
  exact Nat.mul_lt_mul_of_pos_left (h e he) hk

/-!
# 5. Restricting an order

Removing constraints cannot invalidate a rank certificate.
For an induced suborder one may restrict a linear extension
to the surviving elements.

Exercise 5. A rank satisfying a list of constraints satisfies
any selected subset of those constraints.
-/
theorem restrict_respects (rank : Nat → Nat) (a b : List Edge)
    (sub : ∀ e ∈ a, e ∈ b) (h : Respects rank b) : Respects rank a :=
  fun e he => h e (sub e he)

theorem exercise_restrict (rank : Nat → Nat) (a b : Edge)
    (h : Respects rank [a, b]) : Respects rank [a] := by
  apply restrict_respects rank [a] [a, b] ?_ h
  intro e he
  simp at he
  subst e
  simp

/-!
# 6. Intersections of orders

A realizer is a family of linear extensions whose common
comparisons are exactly the original order. For incomparable
elements, some extension must place each element first.
The finite certificate below records the reversing extensions.

Exercise 6. A comparison required by every extension cannot
be reversed by any one of them.
-/
def Reverses (rank : Nat → Nat) (u v : Nat) : Prop := rank v < rank u

theorem comparable_not_reversed (rank : Nat → Nat) (u v : Nat)
    (h : rank u < rank v) : ¬ Reverses rank u v := by
  unfold Reverses
  omega

theorem exercise_no_reverse (rank : Nat → Nat) (u v : Nat)
    (h : rank u < rank v) : ¬ rank v < rank u := by omega

/-!
# 7. The standard example

For m indices, take elements a_i and b_i with a_i < b_j whenever
i≠j. The pairs a_i,b_i are incomparable. In any linear extension,
at most one of these diagonal pairs can appear in reversed order.
Otherwise two cross-comparisons form a cycle.

Exercise 7. If a_i < b_j and a_j < b_i, reversing both diagonal
pairs is impossible.
-/
theorem two_reversals_impossible (ai aj bi bj : Nat)
    (cross₁ : ai < bj) (cross₂ : aj < bi)
    (rev₁ : bi < ai) (rev₂ : bj < aj) : False := by
  omega

theorem standard_example_unique (a b : Nat → Nat)
    (cross : ∀ i j, i ≠ j → a i < b j)
    (i j : Nat) (hi : b i < a i) (hj : b j < a j) : i = j := by
  by_cases hn : i = j
  · exact hn
  · have h₁ := cross i j hn
    have h₂ := cross j i (Ne.symm hn)
    exact False.elim (two_reversals_impossible _ _ _ _ h₁ h₂ hi hj)

/-!
# 8. Covering diagonal pairs

Suppose each diagonal pair is reversed in some extension.
If each extension reverses at most one diagonal, assigning
a reversing extension to each index gives an injection.
This is the counting mechanism behind the dimension lower bound.

Exercise 8. Two indices assigned the same extension must coincide.
-/
theorem reverser_injective (a b : Nat → Nat → Nat) (choose : Nat → Nat)
    (cross : ∀ t i j, i ≠ j → a t i < b t j)
    (rev : ∀ i, b (choose i) i < a (choose i) i) :
    ∀ i j, choose i = choose j → i = j := by
  intro i j he
  have hi := rev i
  have hj := rev j
  rw [← he] at hj
  exact standard_example_unique (a (choose i)) (b (choose i))
    (cross (choose i)) i j hi hj

theorem exercise_injection (f : Nat → Nat)
    (h : ∀ i j, f i = f j → i = j) (i j : Nat) (he : f i = f j) : i = j :=
  h i j he

/-!
# 9. Two-dimensional examples

A two-element antichain can be realized by the two opposite
orders. Their intersection contains neither strict comparison
between the elements. A single order must choose one direction.

Exercise 9. The ranks 0,1 and 1,0 reverse the same pair.
-/
theorem opposite_orders (a b : Nat) (hab : a < b) :
    ¬ b < a := by omega

theorem exercise_opposites :
    (0 : Nat) < 1 ∧ (0 : Nat) < 1 ∧ ¬ (1 : Nat) < 0 := by decide

/-!
# 10. Height certificates

A chain is a sequence of strict comparisons. Any rank that
respects the chain must increase at every step. Since natural
ranks cannot increase by less than one, a chain with k edges
has endpoint rank at least k above its starting rank.

Exercise 10. Three strict steps from rank two end at rank at least five.
-/
inductive Chain (rank : Nat → Nat) : Nat → Nat → Nat → Prop where
  | empty (u : Nat) : Chain rank u u 0
  | step {u v w k : Nat} : rank u < rank v → Chain rank v w k → Chain rank u w (k + 1)

theorem chain_lower (rank : Nat → Nat) {u v k : Nat}
    (h : Chain rank u v k) : rank u + k ≤ rank v := by
  induction h with
  | empty u => omega
  | step h g ih => omega

theorem exercise_height (a b c d : Nat) (h₁ : a < b)
    (h₂ : b < c) (h₃ : c < d) : a + 3 ≤ d := by omega

/-!
# 11. Antichains and extensions

If two distinct elements are incomparable in the partial order,
a realizer must supply witnesses in both directions. A single
linear extension cannot supply both directions for the same pair.

Exercise 11. Two strict inequalities in opposite directions
are inconsistent.
-/
theorem incompatible_witnesses (a b : Nat) (h : a < b) (g : b < a) : False := by
  omega

theorem intersection_excludes (r s : Nat → Nat) (u v : Nat)
    (h : r u < r v) (g : s v < s u) : ¬ (r v < r u ∨ s u < s v) := by
  intro bad
  rcases bad with hr | hs <;> omega

/-!
# 12. Rank compression

The numerical magnitude of ranks is irrelevant to comparisons.
For an explicit finite sequence of ranks, one can seek a
compressed representation. The elementary shift lemma already
shows how to remove a common offset.

Exercise 12. A gap of at least two implies strict comparison.
-/
theorem gap_strict (a b k : Nat) (h : a + (k + 1) ≤ b) : a < b := by omega

theorem exercise_gap (a b : Nat) (h : a + 2 ≤ b) : a < b :=
  gap_strict a b 1 h

/-!
# 13. Scope

The standard-example argument provides an injection from
diagonal pairs to reversing extensions. To conclude a numerical
dimension bound for finite sets, combine that injection with
a finite pigeonhole theorem. A complete treatment also develops
upper bounds and explicit realizers.

Exercise 13. A family that reverses each diagonal twice still
cannot assign the same extension to two distinct diagonals.
-/
theorem exercise_unique (a b : Nat → Nat → Nat) (choose : Nat → Nat)
    (cross : ∀ t i j, i ≠ j → a t i < b t j)
    (rev : ∀ i, b (choose i) i < a (choose i) i)
    (i j : Nat) (hne : i ≠ j) : choose i ≠ choose j :=
  fun h => hne (reverser_injective a b choose cross rev i j h)

end D20
