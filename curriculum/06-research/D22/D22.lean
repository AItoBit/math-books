import Std

set_option warningAsError true
set_option doc.verso true
set_option doc.verso.suggestions false

namespace D22

/-!
# Spectral Graph Theory and Expanders

Research study draft · 2026

A sparse network can have many connections across every balanced cut.
This draft develops the finite counting side of that property. Eigenvalue
estimates and explicit infinite constructions remain to be developed.
The code uses Lean 4.36.0 and Std. Each chapter includes a worked exercise.
-/

/-!
# 1. Counting marked objects

A list represents a multiset of occurrences. Marking two identical
occurrences counts them twice. This is important for parallel edges.

Exercise 1. Two marked entries among three give a count of two.
-/
def tally {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + tally p xs

theorem tally_append {α : Type} (p : α → Bool) (xs ys : List α) :
    tally p (xs ++ ys) = tally p xs + tally p ys := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih => simp [tally, ih, Nat.add_assoc]

theorem exercise_tally : tally id [true, false, true] = 2 := by decide

/-!
# 2. Transforming the list

To count marks after transforming a list, pull the marking rule back
along the transformation. Reversing the endpoints of an edge is one
application of this identity.

Exercise 2. Swapping both endpoints twice restores the edge.
-/
theorem tally_map {α β : Type} (p : β → Bool) (f : α → β) (xs : List α) :
    tally p (xs.map f) = tally (fun x => p (f x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [tally, ih]

theorem tally_congr {α : Type} (p q : α → Bool) (xs : List α)
    (h : ∀ x ∈ xs, p x = q x) : tally p xs = tally q xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ y ∈ xs, p y = q y := by
      intro y hy
      exact h y (by simp [hy])
    simp [tally, hx, ih ht]

theorem exercise_swap (u v : Nat) : ((u, v).swap).swap = (u, v) := rfl

/-!
# 3. Comparing counts

If every mark of one rule is a mark of another, the first count is at
most the second. The proof compares head contributions and uses the
induction hypothesis for the tail.

Exercise 3. A list has at least as many entries as marked entries.
-/
theorem tally_le_length {α : Type} (p : α → Bool) (xs : List α) :
    tally p xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => cases hp : p x <;> simp [tally, hp] <;> omega

theorem tally_mono {α : Type} (p q : α → Bool) (xs : List α)
    (h : ∀ x ∈ xs, p x = true → q x = true) : tally p xs ≤ tally q xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ y ∈ xs, p y = true → q y = true := by
      intro y hy
      exact h y (by simp [hy])
    have hi := ih ht
    cases hp : p x <;> cases hq : q x <;> simp [tally, hp, hq] at * <;> omega

/-!
# 4. Partitioning the count

A mark and its Boolean complement partition the occurrences of a list.
This gives a useful volume identity for a vertex set and its complement.

Exercise 4. Two marked and one unmarked entry account for three entries.
-/
theorem tally_partition {α : Type} (p : α → Bool) (xs : List α) :
    tally p xs + tally (fun x => !(p x)) xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x <;> simp [tally, hp] at * <;> omega

theorem exercise_partition :
    tally id [true, false, true] + tally (fun b => !b) [true, false, true] = 3 := by decide

/-!
# 5. Undirected edges

Every edge supplies two directed arcs. A loop supplies two copies of
the same arc and contributes two to the degree. Repeated edges remain
separate occurrences.

Exercise 5. One loop and one ordinary edge yield four arcs.
-/
abbrev Edge := Nat × Nat

def arcs (es : List Edge) : List Edge := es ++ es.map Prod.swap

theorem arcs_length (es : List Edge) : (arcs es).length = 2 * es.length := by
  simp [arcs, Nat.two_mul]

theorem exercise_arcs : (arcs [(0, 0), (0, 1)]).length = 4 := by decide

/-!
# 6. Reversing an arc

The reversed arc occurs whenever the original arc occurs. This follows
by considering the two halves of the arc list.

Exercise 6. The edge from zero to one also supplies the reverse arc.
-/
theorem arcs_reverse (es : List Edge) (u v : Nat)
    (h : (u, v) ∈ arcs es) : (v, u) ∈ arcs es := by
  simp only [arcs, List.mem_append, List.mem_map] at *
  rcases h with h | ⟨e, he, heq⟩
  · exact Or.inr ⟨(u, v), h, rfl⟩
  · cases e with
    | mk a b =>
      simp at heq
      rcases heq with ⟨hb, ha⟩
      subst a
      subst b
      exact Or.inl he

theorem exercise_reverse : (1, 0) ∈ arcs [(0, 1)] := by decide

/-!
# 7. Volume

The degree of a vertex counts arcs starting there. The volume of a set
counts arcs whose start belongs to the set. Membership is represented
by a Boolean function, allowing arbitrary natural-number labels.

Exercise 7. The middle vertex of a three-vertex path has degree two.
-/
def degree (es : List Edge) (u : Nat) : Nat :=
  tally (fun e => e.1 == u) (arcs es)

def volume (es : List Edge) (s : Nat → Bool) : Nat :=
  tally (fun e => s e.1) (arcs es)

theorem volume_partition (es : List Edge) (s : Nat → Bool) :
    volume es s + volume es (fun u => !(s u)) = 2 * es.length := by
  unfold volume
  rw [tally_partition, arcs_length]

theorem exercise_degree : degree [(0, 1), (1, 2)] 1 = 2 := by decide

/-!
# 8. Boundaries

An outgoing boundary arc starts inside the set and ends outside it.
Each crossing undirected edge contributes exactly one such arc.
A loop contributes none.

Exercise 8. The middle vertex of the path has two outgoing crossings.
-/
def boundary (es : List Edge) (s : Nat → Bool) : Nat :=
  tally (fun e => s e.1 && !(s e.2)) (arcs es)

theorem boundary_le_volume (es : List Edge) (s : Nat → Bool) :
    boundary es s ≤ volume es s := by
  unfold boundary volume
  apply tally_mono
  intro e he h
  exact (Bool.and_eq_true_iff.mp h).1

theorem exercise_boundary :
    boundary [(0, 1), (1, 2)] (fun u => u == 1) = 2 := by decide

/-!
# 9. Complementary cuts

The outgoing boundary of a set equals that of its complement.
Pairing the two orientations of each edge proves the identity.
-/
theorem boundary_formula (es : List Edge) (s : Nat → Bool) :
    boundary es s = tally (fun e => s e.1 && !(s e.2)) es +
      tally (fun e => s e.2 && !(s e.1)) es := by
  unfold boundary arcs
  rw [tally_append, tally_map]
  rfl

theorem boundary_complement (es : List Edge) (s : Nat → Bool) :
    boundary es (fun u => !(s u)) = boundary es s := by
  rw [boundary_formula, boundary_formula]
  have h₁ : tally (fun e : Edge => (!s e.1) && !!s e.2) es =
      tally (fun e => s e.2 && !(s e.1)) es := by
    apply tally_congr
    intro e he
    cases h₁ : s e.1 <;> cases h₂ : s e.2 <;> simp
  have h₂ : tally (fun e : Edge => (!s e.2) && !!s e.1) es =
      tally (fun e => s e.1 && !(s e.2)) es := by
    apply tally_congr
    intro e he
    cases h₁ : s e.1 <;> cases h₂ : s e.2 <;> simp
  rw [h₁, h₂, Nat.add_comm]

/-!
# 10. Walks

An empty walk has length zero. Adding an arc to a walk increases its
length by one. Repeated vertices are allowed.

Exercise 10. The path from zero through one to two has length two.
-/
inductive Walk (es : List Edge) : Nat → Nat → Nat → Prop where
  | nil (u : Nat) : Walk es u u 0
  | step {u v w n : Nat} : (u, v) ∈ arcs es → Walk es v w n → Walk es u w (n + 1)

theorem exercise_walk : Walk [(0, 1), (1, 2)] 0 2 2 := by
  exact Walk.step (v := 1) (by decide) (Walk.step (v := 2) (by decide) (Walk.nil 2))

/-!
# 11. Expansion certificates

A volume-based expansion certificate compares the smaller side of a
cut with the crossing count. Numerator and denominator are natural
numbers, with a positive denominator required for ratio interpretation.

Exercise 11. A cut with volumes six and eight and boundary three
satisfies a ratio bound of one half.
-/
def Expands (es : List Edge) (num den : Nat) : Prop :=
  ∀ s : Nat → Bool,
    num * min (volume es s) (volume es (fun u => !(s u))) ≤ den * boundary es s

theorem expansion_complement (es : List Edge) (num den : Nat) (s : Nat → Bool)
    (h : Expands es num den) :
    num * min (volume es (fun u => !(s u))) (volume es s) ≤ den * boundary es s := by
  rw [Nat.min_comm]
  exact h s

theorem exercise_ratio : 1 * min 6 8 ≤ 2 * 3 := by decide

/-!
# 12. Scaling a certificate

Multiplying both sides by the same natural number preserves the
inequality. A positive scale preserves the ratio.

Exercise 12. A certificate of one half yields one of three sixths.
-/
theorem expansion_scale (es : List Edge) (a b k : Nat)
    (h : Expands es a b) : Expands es (k * a) (k * b) := by
  intro s
  have hs := Nat.mul_le_mul_left k (h s)
  simpa only [Nat.mul_assoc] using hs

theorem exercise_scale (es : List Edge) (h : Expands es 1 2) :
    Expands es 3 6 := expansion_scale es 1 2 3 h

/-!
# 13. Weakening a certificate

Decreasing the numerator or increasing the denominator makes the
inequality weaker. This allows certificates from different estimates
to be compared on a common scale.

Exercise 13. A ratio of two thirds implies one of one third.
-/
theorem expansion_weaken (es : List Edge) (a b c d : Nat)
    (ha : c ≤ a) (hb : b ≤ d) (h : Expands es a b) : Expands es c d := by
  intro s
  exact Nat.le_trans (Nat.mul_le_mul_right _ ha)
    (Nat.le_trans (h s) (Nat.mul_le_mul_right _ hb))

theorem exercise_weaken (es : List Edge) (h : Expands es 2 3) :
    Expands es 1 3 := expansion_weaken es 2 3 1 3 (by decide) (by decide) h

/-!
# 14. Discrepancy bounds

A count is within an error of a baseline if each is at most the other
plus the error. This avoids truncated subtraction on natural numbers.

Exercise 14. Eleven is within three of eight.
-/
def within (actual baseline error : Nat) : Prop :=
  actual ≤ baseline + error ∧ baseline ≤ actual + error

theorem within_symm {a b e : Nat} (h : within a b e) : within b a e :=
  ⟨h.2, h.1⟩

theorem within_weaken {a b e f : Nat} (h : within a b e) (hf : e ≤ f) :
    within a b f := by
  unfold within at *
  omega

theorem within_chain {a b c e f : Nat}
    (h : within a b e) (g : within b c f) : within a c (e + f) := by
  unfold within at *
  omega

theorem exercise_within : within 11 8 3 := by
  exact ⟨by decide, by decide⟩

/-!
# 15. Exact agreement

Zero discrepancy means equality. A positive error allows approximation,
and errors add when estimates are chained.

Exercise 15. An estimate within two of a value within four of the
baseline is within six of the baseline.
-/
theorem within_exact (a b : Nat) : within a b 0 ↔ a = b := by
  unfold within
  omega

theorem exercise_error {a b c : Nat} (h : within a b 2) (g : within b c 4) :
    within a c 6 := within_chain h g

/-!
# 16. Scope of the combinatorial model

A spectral mixing theorem needs a linear operator, a norm and bounds
on its nonconstant spectrum. The finite counts in this draft provide
the combinatorial side of such statements. They do not establish an
eigenvalue bound or construct an infinite family of expanders.

Exercise 16. A proposed expansion bound applies to each membership
function by specialization.
-/
theorem expansion_instance (es : List Edge) (a b : Nat)
    (h : Expands es a b) (s : Nat → Bool) :
    a * min (volume es s) (volume es (fun u => !(s u))) ≤ b * boundary es s :=
  h s

end D22
