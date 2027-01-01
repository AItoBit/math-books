import Std

set_option warningAsError true
set_option doc.verso true
set_option doc.verso.suggestions false

namespace D19

/-!
# Designs and Decompositions

Research study draft · 2026

A block design records which points occur together in blocks. Counting
incidences in two ways gives necessary conditions on its parameters.
This draft develops the finite counting identities and small examples.
Existence theory, constructions and classification remain open.

The Lean 4.36.0 listings use Std. Lists count occurrences, so a genuine
simple design additionally requires distinct points within blocks and
appropriate restrictions on repeated blocks.
-/

/-!
# 1. Summing a finite family

A finite list gives an ordered presentation of a family. The sum
counts every occurrence. For a block, a function can assign one
unit to each incident point.

Exercise 1. Summing 2, 0 and 3 gives 5.
-/
def sumBy {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + sumBy f xs

theorem sum_append {α : Type} (f : α → Nat) (xs ys : List α) :
    sumBy f (xs ++ ys) = sumBy f xs + sumBy f ys := by
  induction xs with
  | nil => simp [sumBy]
  | cons x xs ih => simp [sumBy, ih, Nat.add_assoc]

theorem exercise_sum : sumBy id [2, 0, 3] = 5 := by decide

/-!
# 2. Changing indices

A sum over a mapped list is a sum of the composed functions over the
original list. This permits a change of presentation without changing
the multiplicities.

Exercise 2. Doubling each entry and summing 1, 2 gives 6.
-/
theorem sum_map {α β : Type} (f : β → Nat) (g : α → β) (xs : List α) :
    sumBy f (xs.map g) = sumBy (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sumBy, ih]

theorem exercise_map : sumBy id ([1, 2].map (fun n => 2 * n)) = 6 := by decide

/-!
# 3. Pointwise equality

Two summands that agree on all entries of the list give the same sum.
Agreement outside that list is unnecessary. The proof splits the
head from the remaining entries.

Exercise 3. Replacing a summand by an equal value preserves its sum.
-/
theorem sum_congr {α : Type} (f g : α → Nat) (xs : List α)
    (h : ∀ x ∈ xs, f x = g x) : sumBy f xs = sumBy g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ y ∈ xs, f y = g y := by
      intro y hy
      exact h y (by simp [hy])
    simp [sumBy, hx, ih ht]

theorem exercise_congr (xs : List Nat) (f : Nat → Nat) :
    sumBy (fun n => f n + 0) xs = sumBy f xs := by
  simp

/-!
# 4. Adding sums

The sum of two pointwise functions equals the sum of their sums.
This identity lets us exchange the order of finite counting.

Exercise 4. Adding the rows (1,2) and (3,4) gives a total of 10.
-/
theorem sum_add {α : Type} (f g : α → Nat) (xs : List α) :
    sumBy (fun x => f x + g x) xs = sumBy f xs + sumBy g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumBy, ih]
    omega

theorem exercise_add :
    sumBy (fun x => x + x) [1, 2] = 6 := by decide

/-!
# 5. Constant sums

If every entry contributes k, a list of length n contributes nk.
The statement includes the empty list.

Exercise 5. Four blocks each containing three points give twelve
point occurrences.
-/
theorem sum_constant {α : Type} (k : Nat) (xs : List α) :
    sumBy (fun _ => k) xs = xs.length * k := by
  induction xs with
  | nil => simp [sumBy]
  | cons x xs ih =>
    simp only [sumBy, List.length_cons, Nat.succ_mul, ih]
    omega

theorem exercise_constant : sumBy (fun _ => 3) [0, 1, 2, 3] = 12 := by decide

/-!
# 6. Exchanging two indices

Consider a rectangular table of natural entries. Summing first over
columns and then over rows gives the same total as the reverse order.
The proof removes one row and distributes the remaining sum.

Exercise 6. The table with rows (1,2) and (3,4) has total 10 in either order.
-/
theorem sum_zero {α : Type} (xs : List α) : sumBy (fun _ => 0) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sumBy, ih]

theorem sum_swap {α β : Type} (f : α → β → Nat) (xs : List α) (ys : List β) :
    sumBy (fun x => sumBy (f x) ys) xs =
      sumBy (fun y => sumBy (fun x => f x y) xs) ys := by
  induction xs with
  | nil =>
    change 0 = sumBy (fun _ => 0) ys
    exact (sum_zero ys).symm
  | cons x xs ih =>
    change sumBy (f x) ys + sumBy (fun a => sumBy (f a) ys) xs = _
    rw [ih]
    change _ = sumBy (fun y => f x y + sumBy (fun a => f a y) xs) ys
    rw [sum_add]

theorem exercise_swap :
    sumBy (fun x => sumBy (fun y => x + y) [1, 2]) [0, 1] = 8 := by decide

/-!
# 7. Incidence matrices

Represent the incidence of a block and a point by a Boolean. A true
entry contributes one to the incidence count. The point and block
lists fix the rows and columns of the matrix.

Exercise 7. Two blocks incident to one point contribute two.
-/
def entry (incident : α → β → Bool) (b : α) (v : β) : Nat :=
  if incident b v then 1 else 0

def incidences (incident : α → β → Bool) (blocks : List α) (points : List β) : Nat :=
  sumBy (fun b => sumBy (entry incident b) points) blocks

theorem incidence_swap (incident : α → β → Bool) (blocks : List α) (points : List β) :
    incidences incident blocks points =
      sumBy (fun v => sumBy (fun b => entry incident b v) blocks) points :=
  sum_swap (entry incident) blocks points

theorem exercise_incidence :
    incidences (fun (_ : Nat) (_ : Nat) => true) [0, 1] [0] = 2 := by decide

/-!
# 8. Uniform contributions

If every element of a list contributes k, the sum is its length times
k. The hypothesis only needs to cover entries that actually occur.

Exercise 8. Three entries each equal to two contribute six.
-/
theorem sum_uniform {α : Type} (f : α → Nat) (xs : List α) (k : Nat)
    (h : ∀ x ∈ xs, f x = k) : sumBy f xs = xs.length * k := by
  have he : sumBy f xs = sumBy (fun _ => k) xs :=
    sum_congr f (fun _ => k) xs h
  exact he.trans (sum_constant k xs)

theorem exercise_uniform : sumBy (fun _ => 2) [0, 1, 2] = 6 := by decide

/-!
# 9. The block replication identity

Suppose there are b blocks and v points. Each block contains k point
occurrences, and each point occurs in r blocks. Double counting gives
bk = vr. This necessary condition alone does not construct a design.

Exercise 9. Six blocks of size three and nine points of replication
two both give eighteen incidences.
-/
theorem replication_identity (incident : α → β → Bool)
    (blocks : List α) (points : List β) (k r : Nat)
    (hk : ∀ b ∈ blocks, sumBy (entry incident b) points = k)
    (hr : ∀ v ∈ points, sumBy (fun b => entry incident b v) blocks = r) :
    blocks.length * k = points.length * r := by
  have h₁ := sum_uniform (fun b => sumBy (entry incident b) points) blocks k hk
  have h₂ := sum_uniform (fun v => sumBy (fun b => entry incident b v) blocks) points r hr
  have hs := incidence_swap incident blocks points
  unfold incidences at hs
  exact h₁.symm.trans (hs.trans h₂)

theorem exercise_replication : 6 * 3 = 9 * 2 := by decide

/-!
# 10. Bounds on incidences

A table with at most k marked entries in each row has at most bk
marked entries overall. The proof follows the rows.

Exercise 10. Four blocks of size at most three have at most twelve
incidences.
-/
theorem sum_bound {α : Type} (f : α → Nat) (xs : List α) (k : Nat)
    (h : ∀ x ∈ xs, f x ≤ k) : sumBy f xs ≤ xs.length * k := by
  induction xs with
  | nil => simp [sumBy]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ y ∈ xs, f y ≤ k := by
      intro y hy
      exact h y (by simp [hy])
    have hi := ih ht
    simp only [sumBy, List.length_cons, Nat.succ_mul]
    omega

theorem exercise_bound (a b : Nat) (ha : a ≤ 3) (hb : b ≤ 3) :
    a + b ≤ 6 := by omega

/-!
# 11. Pair incidences

To count pairs of points within a block, count ordered pairs first.
If a block has k points, there are k(k−1) ordered pairs of distinct
points when no point is repeated. Each unordered pair has two orders.
The arithmetic identity below records the ordered count.

Exercise 11. A block of four distinct points has twelve ordered
pairs and six unordered pairs.
-/
def orderedPairs (k : Nat) : Nat := k * (k - 1)

theorem ordered_pairs_zero : orderedPairs 0 = 0 := rfl

theorem ordered_pairs_step (k : Nat) :
    orderedPairs (k + 2) = orderedPairs (k + 1) + 2 * (k + 1) := by
  unfold orderedPairs
  change (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1)
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

theorem exercise_pairs : orderedPairs 4 = 12 := by decide

/-!
# 12. Pair balance

For a balanced incomplete block design, each distinct point pair
belongs to the same number λ of blocks. Counting ordered pairs in
blocks and across the whole point set gives the familiar identity
bk(k−1) = λv(v−1). The theorem states the arithmetic consequence of
the two counts agreeing.

Exercise 12. Seven triples with each point pair occurring once give
42 ordered pair incidences.
-/
theorem pair_balance (b k v lam : Nat)
    (h : b * orderedPairs k = lam * orderedPairs v) :
    b * (k * (k - 1)) = lam * (v * (v - 1)) := h

theorem exercise_balance : 7 * orderedPairs 3 = orderedPairs 7 := by decide

/-!
# 13. A small incidence example

The Fano plane has seven points and seven lines of three points.
The list below gives one presentation of the lines. The membership
predicate is computable, so the incidence count can be evaluated
exactly.

Exercise 13. The first line contains three points.
-/
def fano : List (List Nat) :=
  [[0, 1, 2], [0, 3, 4], [0, 5, 6], [1, 3, 5],
   [1, 4, 6], [2, 3, 6], [2, 4, 5]]

def onLine (line : List Nat) (point : Nat) : Bool := line.contains point

theorem fano_incidence : incidences onLine fano (List.range 7) = 21 := by decide

theorem exercise_first_line : ([0, 1, 2] : List Nat).length = 3 := rfl

/-!
# 14. Checking replication

The replication number of a point is the number of blocks containing
it. This definition counts each block once, even if its list repeats
the point. For a design the blocks themselves must be sets.

Exercise 14. Point zero lies on three of the listed Fano lines.
-/
def replication (blocks : List (List Nat)) (v : Nat) : Nat :=
  sumBy (fun b => entry onLine b v) blocks

theorem fano_replication : (List.range 7).map (replication fano) = [3, 3, 3, 3, 3, 3, 3] := by
  decide

theorem exercise_replication_zero : replication fano 0 = 3 := by decide

/-!
# 15. Decomposing an incidence list

Splitting the block list into two parts splits the total number of
incidences into the sum of the two totals. This is the basic additive
rule for assembling disjoint collections of blocks.

Exercise 15. Two groups contributing five and seven incidences give twelve.
-/
theorem incidence_append (incident : α → β → Bool) (a b : List α) (vs : List β) :
    incidences incident (a ++ b) vs = incidences incident a vs + incidences incident b vs :=
  sum_append _ a b

theorem exercise_decompose : sumBy id ([2, 3] ++ [7]) = 12 := by decide

/-!
# 16. Scope of the counting certificate

The equations derived here are necessary conditions. To certify a
balanced design one must also prove the pair coverage condition for
every distinct pair, and show that the blocks satisfy the intended
set conditions. The Fano calculations above check incidence totals
and replication only.

Exercise 16. If a necessary identity fails, no object satisfying the
hypotheses of its derivation can exist.
-/
theorem obstruction (existsDesign identity : Prop)
    (necessary : existsDesign → identity) (failure : ¬ identity) : ¬ existsDesign :=
  fun h => failure (necessary h)

end D19
