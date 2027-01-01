import Std

set_option warningAsError true
set_option doc.verso true
set_option doc.verso.suggestions false

namespace D17

/-!
# Ramsey Theory

Research study draft · 2026

Ramsey theory studies order that must appear in large finite
structures. Here we prove a two-color upper bound for ordered
homogeneous selections. The bound is deliberately coarse.
Sharper estimates, hypergraph Ramsey theory and asymptotic
lower bounds remain to be developed.

The Lean 4.36.0 code uses Std. A selection retains positions from
an input list. Colors are read in the order of those positions.
-/

/-!
# 1. Selections

A subsequence either skips the first entry or keeps it. The
relation below records the actual positions selected, including
when equal values occur more than once.

Exercise 1. Keeping the first and third entries of `[0,1,2]` gives `[0,2]`.
-/
inductive Sub {α : Type} : List α → List α → Prop where
  | nil {xs : List α} : Sub [] xs
  | skip {x : α} {ys xs : List α} : Sub ys xs → Sub ys (x :: xs)
  | take {x : α} {ys xs : List α} : Sub ys xs → Sub (x :: ys) (x :: xs)

theorem sub_refl {α : Type} (xs : List α) : Sub xs xs := by
  induction xs with
  | nil => exact Sub.nil
  | cons x xs ih => exact Sub.take ih

theorem exercise_sub : Sub [0, 2] [0, 1, 2] :=
  Sub.take (Sub.skip (Sub.take Sub.nil))

/-!
# 2. Composing selections

A selection of a selection is a selection of the original list.
The proof follows the second selection and inspects the first
when the second keeps a position.

Exercise 2. Any member of a selected list belongs to the original.
-/
theorem sub_trans {α : Type} {a b c : List α} (h : Sub a b) (g : Sub b c) :
    Sub a c := by
  induction g generalizing a with
  | nil =>
    cases h
    exact Sub.nil
  | skip g ih => exact Sub.skip (ih h)
  | take g ih =>
    cases h with
    | nil => exact Sub.nil
    | skip h => exact Sub.skip (ih h)
    | take h => exact Sub.take (ih h)

theorem sub_mem {α : Type} {a b : List α} (h : Sub a b) {x : α}
    (hx : x ∈ a) : x ∈ b := by
  induction h with
  | nil => simp at hx
  | skip h ih => exact List.mem_cons.mpr (Or.inr (ih hx))
  | take h ih =>
    rcases List.mem_cons.mp hx with he | ht
    · exact List.mem_cons.mpr (Or.inl he)
    · exact List.mem_cons.mpr (Or.inr (ih ht))

/-!
# 3. Filtering a list

A filter chooses precisely the entries satisfying a Boolean
predicate. It is a selection in the positional sense above.
This lets us restrict a coloring to a neighborhood.

Exercise 3. Filtering `[0,1,2]` for positive entries keeps `[1,2]`.
-/
theorem filter_sub {α : Type} (p : α → Bool) (xs : List α) :
    Sub (xs.filter p) xs := by
  induction xs with
  | nil => exact Sub.nil
  | cons x xs ih =>
    cases hx : p x with
    | false => simpa [hx] using (Sub.skip (x := x) ih)
    | true => simpa [hx] using (Sub.take (x := x) ih)

theorem exercise_filter : ([0, 1, 2].filter (fun n => n > 0)) = [1, 2] := by decide

/-!
# 4. Partition sizes

A Boolean predicate and its complement divide the input into
two lists. Their lengths add to the original length. Duplicates
are counted as separate positions.

Exercise 4. Two red and three blue neighbors account for five entries.
-/
theorem filter_sizes {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length + (xs.filter (fun x => !(p x))).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hx : p x <;> simp [hx] <;> omega

theorem exercise_sizes :
    (([true, false, false, true, false]).filter id).length = 2 := by decide

/-!
# 5. Homogeneous selections

A list is homogeneous in a color when each earlier entry has
that color to every later entry. This ordered definition does
not require a symmetry assumption. For an undirected graph,
use a symmetric coloring.

Exercise 5. Empty and one-element lists are homogeneous in both colors.
-/
def Hom {α : Type} (color : α → α → Bool) (c : Bool) : List α → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, color x y = c) ∧ Hom color c xs

def Witness {α : Type} (color : α → α → Bool) (c : Bool)
    (k : Nat) (xs : List α) : Prop :=
  ∃ ys, Sub ys xs ∧ ys.length = k ∧ Hom color c ys

theorem empty_hom {α : Type} (color : α → α → Bool) (c : Bool) :
    Hom color c [] := True.intro

theorem singleton_hom {α : Type} (color : α → α → Bool) (c : Bool) (x : α) :
    Hom color c [x] := by
  exact ⟨by simp, True.intro⟩

/-!
# 6. Lifting a witness

A homogeneous selection in a sublist remains a selection in
the larger list. Its colors and length are unchanged.

Exercise 6. A witness of length zero always exists.
-/
theorem witness_lift {α : Type} {color : α → α → Bool} {c : Bool}
    {k : Nat} {xs ys : List α} (h : Sub xs ys) (w : Witness color c k xs) :
    Witness color c k ys := by
  rcases w with ⟨zs, hz, hl, hh⟩
  exact ⟨zs, sub_trans hz h, hl, hh⟩

theorem witness_zero {α : Type} (color : α → α → Bool) (c : Bool) (xs : List α) :
    Witness color c 0 xs :=
  ⟨[], Sub.nil, rfl, True.intro⟩

/-!
# 7. Extending a witness

If the first vertex has the same color to every selected
neighbor, it can be prepended to a homogeneous selection.
The length increases by one.

Exercise 7. Two selected neighbors of a red vertex can form a red triple.
-/
theorem witness_extend {α : Type} {color : α → α → Bool} {c : Bool}
    {k : Nat} {xs : List α} (x : α) (h : ∀ y ∈ xs, color x y = c)
    (w : Witness color c k xs) : Witness color c (k + 1) (x :: xs) := by
  rcases w with ⟨ys, hs, hl, hh⟩
  refine ⟨x :: ys, Sub.take hs, ?_, ?_⟩
  · simp [hl]
  · exact ⟨fun y hy => h y (sub_mem hs hy), hh⟩

/-!
# 8. Positive powers

The Ramsey argument compares the two neighborhood sizes with
a power of two. This elementary positivity fact also handles
the empty input case.

Exercise 8. Every power of two is at least one.
-/
theorem pow_two_pos (n : Nat) : 0 < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih => simp only [Nat.pow_succ]; omega

theorem exercise_power : 0 < (2 : Nat) ^ 4 := by decide

/-!
# 9. The two-color bound

If a list has at least 2^(r+b) entries, it has a red selection
of length r or a blue selection of length b. The bound is
coarse. Choose the first entry and partition the rest by its
color to that entry. At least one part has enough entries for
the corresponding smaller problem.

When the red part is large, a red selection can be extended
by the first entry. A blue selection can be lifted unchanged.
The blue case is symmetric in the argument, with the color
roles exchanged.

Exercise 9. The bound for r=2 and b=3 is 32 entries.
-/
theorem ramsey {α : Type} (color : α → α → Bool) (r b : Nat) :
    ∀ xs : List α, 2 ^ (r + b) ≤ xs.length →
      Witness color true r xs ∨ Witness color false b xs := by
  induction r generalizing b with
  | zero =>
    intro xs h
    exact Or.inl (witness_zero color true xs)
  | succ r ihr =>
    induction b with
    | zero =>
      intro xs h
      exact Or.inr (witness_zero color false xs)
    | succ b ihb =>
      intro xs h
      cases xs with
      | nil =>
        have hp := pow_two_pos (Nat.succ r + Nat.succ b)
        exact False.elim ((Nat.not_lt_of_ge h) (pow_two_pos _))
      | cons x xs =>
        let red := xs.filter (color x)
        let blue := xs.filter (fun y => !(color x y))
        have hs : red.length + blue.length = xs.length := filter_sizes (color x) xs
        have he : Nat.succ r + b = r + Nat.succ b := by omega
        have hp : 2 ^ (Nat.succ r + Nat.succ b) = 2 * 2 ^ (r + Nat.succ b) := by
          rw [show Nat.succ r + Nat.succ b = (r + Nat.succ b) + 1 by omega, Nat.pow_succ]
          omega
        rw [hp] at h
        simp only [List.length_cons] at h
        by_cases hr : 2 ^ (r + Nat.succ b) ≤ red.length
        · rcases ihr (Nat.succ b) red hr with hred | hblue
          · have hc : ∀ y ∈ red, color x y = true := by
              intro y hy
              exact (List.mem_filter.mp hy).2
            have hw := witness_extend x hc hred
            exact Or.inl (witness_lift (Sub.take (filter_sub (color x) xs)) hw)
          · exact Or.inr (witness_lift (Sub.skip (filter_sub (color x) xs)) hblue)
        · have hb : 2 ^ (Nat.succ r + b) ≤ blue.length := by rw [he]; omega
          rcases ihb blue hb with hred | hblue
          · exact Or.inl (witness_lift (Sub.skip (filter_sub (fun y => !(color x y)) xs)) hred)
          · have hc : ∀ y ∈ blue, color x y = false := by
              intro y hy
              have hn := (List.mem_filter.mp hy).2
              cases hh : color x y <;> simp [hh] at hn ⊢
            have hw := witness_extend x hc hblue
            exact Or.inr (witness_lift (Sub.take (filter_sub (fun y => !(color x y)) xs)) hw)

theorem exercise_bound : (2 : Nat) ^ (2 + 3) = 32 := by decide

/-!
# 10. Constant color

If every ordered pair in a list has a fixed color, the
entire list is homogeneous. This provides a direct certificate
for simple examples of the witness definition.

Exercise 10. Every list is homogeneous for a constant coloring.
-/
theorem constant_hom {α : Type} (c : Bool) (xs : List α) :
    Hom (fun _ _ => c) c xs := by
  induction xs with
  | nil => exact True.intro
  | cons x xs ih => exact ⟨fun _ _ => rfl, ih⟩

theorem constant_witness {α : Type} (c : Bool) (xs : List α) :
    Witness (fun _ _ => c) c xs.length xs :=
  ⟨xs, sub_refl xs, rfl, constant_hom c xs⟩

/-!
# 11. Restricting the bound

A larger list can be used whenever the size bound is met.
The theorem uses only the length, so it applies to any choice
of labels and any coloring of their ordered pairs.

Exercise 11. A red selection or a blue selection is guaranteed
on 32 positions for targets two and three.
-/
theorem exercise_ramsey {α : Type} (color : α → α → Bool) (xs : List α)
    (h : 32 ≤ xs.length) :
    Witness color true 2 xs ∨ Witness color false 3 xs := by
  exact ramsey color 2 3 xs h

/-!
# 12. Scope

For a simple graph, color edges red and nonedges blue. On a
list of distinct vertices with a symmetric coloring, a red
homogeneous selection gives a clique and a blue one an
independent set. The current theorem concerns ordered
positions and the displayed power-of-two bound.

Exercise 12. A witness has a selected list of the requested length.
-/
theorem witness_length {α : Type} {color : α → α → Bool} {c : Bool}
    {k : Nat} {xs : List α} (w : Witness color c k xs) :
    ∃ ys, Sub ys xs ∧ ys.length = k := by
  rcases w with ⟨ys, hs, hl, hh⟩
  exact ⟨ys, hs, hl⟩

end D17
