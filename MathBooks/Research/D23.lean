import Std

set_option warningAsError true
set_option doc.verso true
set_option doc.verso.suggestions false

namespace D23

/-!
# Incidence Geometry and the Polynomial Method

Research study draft · 2026

Incidence geometry counts relationships between points and geometric
objects. Polynomial methods exploit algebraic constraints on such
configurations. This draft develops finite incidence counts and
root certificates for explicitly factored polynomials. General
multivariate interpolation and incidence bounds remain open.

The Lean 4.36.0 listings use Std. Lists count occurrences, including
repeated entries. Geometric applications must supply distinctness
and the appropriate incidence hypotheses.
-/

/-!
# 1. Incidences

An incidence is a point-object pair for which a Boolean relation
holds. Counting by objects or by points gives the same total.
This is the finite counting principle used throughout the chapter.

Exercise 1. Two objects through one point contribute two incidences.
-/
def sumBy {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + sumBy f xs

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

theorem sum_add {α : Type} (f g : α → Nat) (xs : List α) :
    sumBy (fun x => f x + g x) xs = sumBy f xs + sumBy g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumBy, ih]
    omega

theorem sum_zero {α : Type} (xs : List α) : sumBy (fun _ => 0) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sumBy, ih]

theorem exercise_incidence :
    sumBy (fun _ => 1) [0, 1] = 2 := by decide

/-!
# 2. Double counting

A rectangular table of counts can be summed in either order. The
proof separates its first row and then uses additivity of sums.

Exercise 2. Rows `[1,2]` and `[3,4]` contribute ten.
-/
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
# 3. Incidence certificates

An indicator is one when a point is incident to an object.
Double counting gives a certificate for any proposed table.

Exercise 3. An all-true two-by-three table has six incidences.
-/
def mark (inc : α → β → Bool) (a : α) (b : β) : Nat :=
  if inc a b then 1 else 0

def count (inc : α → β → Bool) (objects : List α) (points : List β) : Nat :=
  sumBy (fun a => sumBy (mark inc a) points) objects

theorem count_swap (inc : α → β → Bool) (objects : List α) (points : List β) :
    count inc objects points = sumBy (fun b => sumBy (fun a => mark inc a b) objects) points :=
  sum_swap (mark inc) objects points

theorem exercise_table :
    count (fun (_ : Nat) (_ : Nat) => true) [0, 1] [0, 1, 2] = 6 := by decide

/-!
# 4. Bounding a table

If every entry in a row is bounded, the row sum is bounded by
the number of entries times that bound. Apply the same rule to
the rows to obtain a bound on the full table.

Exercise 4. Three rows of at most four incidences contribute at most twelve.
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

theorem mark_bound (inc : α → β → Bool) (a : α) (b : β) : mark inc a b ≤ 1 := by
  unfold mark
  split <;> omega

theorem count_bound (inc : α → β → Bool) (objects : List α) (points : List β) :
    count inc objects points ≤ objects.length * points.length := by
  unfold count
  apply sum_bound
  intro a ha
  have ht := sum_bound (mark inc a) points 1 (fun b hb => mark_bound inc a b)
  simpa using ht

theorem exercise_bound (inc : Nat → Nat → Bool) :
    count inc [0, 1] [0, 1, 2] ≤ 6 := count_bound inc _ _

/-!
# 5. Factored polynomials

For integer examples, a polynomial presented as a product of
linear factors can be evaluated directly. A factor indexed by
r vanishes at x exactly when x=r. The empty product is one.

Exercise 5. The polynomial with roots 1 and 3 vanishes at 3.
-/
def factors : List Int → Int → Int
  | [], _ => 1
  | r :: rs, x => (x - r) * factors rs x

theorem factors_empty (x : Int) : factors [] x = 1 := rfl

theorem exercise_root : factors [1, 3] 3 = 0 := by decide

/-!
# 6. Roots of a product

The integers have no zero divisors. A product of the displayed
factors vanishes precisely at one of its listed roots. This
statement concerns a factored polynomial with leading coefficient
one.

Exercise 6. At x=2 the factors with roots 1 and 3 do not vanish.
-/
theorem factors_zero (rs : List Int) (x : Int) :
    factors rs x = 0 ↔ x ∈ rs := by
  induction rs with
  | nil => simp [factors]
  | cons r rs ih =>
    change (x - r) * factors rs x = 0 ↔ _
    rw [Int.mul_eq_zero]
    simp only [List.mem_cons]
    constructor
    · intro h
      rcases h with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (ih.mp h)
    · intro h
      rcases h with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (ih.mpr h)

theorem exercise_nonroot : factors [1, 3] 2 ≠ 0 := by decide

/-!
# 7. Root certificates

A listed root gives an exact vanishing certificate. If a point
is absent from the root list, the evaluation is nonzero.
The equivalence is useful when checking a constructed polynomial.

Exercise 7. The list `[0,2,4]` certifies a root at two.
-/
theorem listed_root (rs : List Int) (x : Int) (h : x ∈ rs) :
    factors rs x = 0 := (factors_zero rs x).mpr h

theorem absent_root (rs : List Int) (x : Int) (h : x ∉ rs) :
    factors rs x ≠ 0 := fun hz => h ((factors_zero rs x).mp hz)

theorem exercise_listed : factors [0, 2, 4] 2 = 0 :=
  listed_root _ _ (by decide)

/-!
# 8. Multiplying factorizations

Appending root lists multiplies the corresponding evaluations.
This gives a way to assemble a vanishing polynomial from
smaller pieces.

Exercise 8. Two linear factors at x=5 have product eight when
their roots are 1 and 3.
-/
theorem factors_append (as bs : List Int) (x : Int) :
    factors (as ++ bs) x = factors as x * factors bs x := by
  induction as with
  | nil => simp [factors]
  | cons a as ih => simp [factors, ih, Int.mul_assoc]

theorem exercise_product : factors [1, 3] 5 = 8 := by decide

/-!
# 9. Distinct vanishing points

If a factored polynomial vanishes at each point in a list,
every such point occurs in its root list. This is a containment
certificate. To infer a bound on the number of distinct points,
one also needs a no-duplicates hypothesis.

Exercise 9. Vanishing at zero and one requires both values in
the factor list.
-/
theorem roots_contained (rs ps : List Int)
    (h : ∀ x ∈ ps, factors rs x = 0) : ∀ x ∈ ps, x ∈ rs :=
  fun x hx => (factors_zero rs x).mp (h x hx)

theorem exercise_contained (rs : List Int)
    (h : factors rs 0 = 0) : 0 ∈ rs := (factors_zero rs 0).mp h

/-!
# 10. Assigning roots to lines

A line can be encoded by a predicate on points. If each
incident point is a root of a factored polynomial, the
root certificate gives a finite containment statement.
Geometry is encoded in the incidence hypothesis.

Exercise 10. A point on a certified object belongs to its root list.
-/
theorem incidence_root (rs : List Int) (onObject : Int → Prop) (x : Int)
    (vanishes : ∀ y, onObject y → factors rs y = 0) (hx : onObject x) :
    x ∈ rs := (factors_zero rs x).mp (vanishes x hx)

theorem exercise_incidence_root :
    ∀ x : Int, x = 3 → x ∈ [1, 3] := by
  intro x hx
  subst x
  decide

/-!
# 11. Separating a point

If a polynomial vanishes on one set and is nonzero at a point,
that point cannot belong to the set. This elementary logical
step is part of many polynomial-method arguments.

Exercise 11. A point with nonzero evaluation is not among points
certified to vanish.
-/
theorem separates (f : Int → Int) (s : Int → Prop) (x : Int)
    (vanishes : ∀ y, s y → f y = 0) (nonzero : f x ≠ 0) : ¬ s x :=
  fun hx => nonzero (vanishes x hx)

theorem exercise_separates (rs : List Int) (x : Int) (h : x ∉ rs) :
    factors rs x ≠ 0 := absent_root rs x h

/-!
# 12. Scope

A general incidence bound requires more than the displayed
factorizations. One must construct a polynomial with controlled
degree, establish vanishing on the required configuration and
show that the polynomial cannot vanish identically on the
remaining object. The finite lemmas here only cover the
counting and root-certificate steps.

Exercise 12. Two incompatible certificates cannot hold at once.
-/
theorem incompatible (rs : List Int) (x : Int)
    (h : x ∈ rs) (g : factors rs x ≠ 0) : False := g (listed_root rs x h)

end D23
