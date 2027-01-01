import Std

set_option warningAsError true
set_option doc.verso true
set_option doc.verso.suggestions false

namespace D28

/-!
# Random Graphs

Research study draft · 2026

A random graph is a distribution on graphs. This draft uses finite
uniform sample spaces and develops elementary counting tools for the
probabilistic method. It covers simple candidate edges, Boolean masks,
union bounds and existence certificates. Asymptotic threshold theory,
random processes and spectral estimates remain open.

The Lean 4.36.0 listings use Std. Counts refer to occurrences in lists;
when a sample list contains duplicates, those occurrences represent
distinct equally likely outcomes.
-/

/-!
# 1. Candidate edges

Build the candidate edges of a labelled simple graph by appending
the edges ending at each new vertex. The pair (i,j) represents an
undirected edge in increasing order. The vertex labels start at zero.

Exercise 1. Three vertices have the candidates (0,1), (0,2), (1,2).
-/
abbrev Edge := Nat × Nat

def candidates : Nat → List Edge
  | 0 => []
  | n + 1 => candidates n ++ (List.range n).map (fun i => (i, n))

theorem candidates_step (n : Nat) :
    candidates (n + 1) = candidates n ++ (List.range n).map (fun i => (i, n)) := rfl

theorem candidates_ordered (n : Nat) (e : Edge) (h : e ∈ candidates n) :
    e.1 < e.2 ∧ e.2 < n := by
  induction n with
  | zero => simp [candidates] at h
  | succ n ih =>
    simp only [candidates, List.mem_append, List.mem_map] at h
    rcases h with h | ⟨i, hi, he⟩
    · have ht := ih h
      exact ⟨ht.1, by omega⟩
    · subst e
      have hi' : i < n := List.mem_range.mp hi
      exact ⟨hi', by omega⟩

theorem exercise_edges : candidates 3 = [(0, 1), (0, 2), (1, 2)] := by decide

/-!
# 2. Counting candidates

Adding vertex n creates n candidate edges. The number of candidates
therefore follows the triangular recurrence. Counting twice avoids
division in the natural-number identity.

Exercise 2. Four vertices have six candidate edges.
-/
def triangle : Nat → Nat
  | 0 => 0
  | n + 1 => triangle n + n

theorem candidates_length (n : Nat) : (candidates n).length = triangle n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [candidates, triangle, ih]

theorem twice_triangle (n : Nat) : 2 * triangle n = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => decide
    | succ k =>
      change 2 * triangle (k + 1) = (k + 1) * k at ih
      change 2 * (triangle (k + 1) + (k + 1)) = (k + 1 + 1) * (k + 1)
      rw [Nat.mul_add, ih]
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega

theorem exercise_length : (candidates 4).length = 6 := by decide

/-!
# 3. Uniform masks

A Boolean mask chooses whether to retain each candidate edge. The
function below stops when either list is exhausted. A valid mask
has exactly as many entries as the candidate list.

Exercise 3. Choosing the first and third entries retains two edges.
-/
def select {α : Type} : List α → List Bool → List α
  | x :: xs, b :: bs => (if b then [x] else []) ++ select xs bs
  | _, _ => []

def count : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + count bs

theorem select_bound {α : Type} (xs : List α) (mask : List Bool) :
    (select xs mask).length ≤ xs.length := by
  induction xs generalizing mask with
  | nil => simp [select]
  | cons x xs ih =>
    cases mask with
    | nil => simp [select]
    | cons b bs =>
      have ht := ih bs
      cases b <;> simp [select] <;> omega

theorem select_count {α : Type} (xs : List α) (mask : List Bool)
    (h : xs.length = mask.length) : (select xs mask).length = count mask := by
  induction xs generalizing mask with
  | nil =>
    have hm : mask = [] := List.length_eq_zero_iff.mp h.symm
    subst mask
    rfl
  | cons x xs ih =>
    cases mask with
    | nil => simp at h
    | cons b bs =>
      have ht : xs.length = bs.length := Nat.succ.inj h
      cases b <;> simp [select, count, ih bs ht] <;> omega

theorem exercise_select : select [4, 5, 6] [true, false, true] = [4, 6] := by decide

/-!
# 4. Enumerating masks

Every mask of length n begins with either false or true. Recursively
prefixing both bits to the masks of length n-1 enumerates all masks.
The number of entries doubles at each step.

Exercise 4. Three independent bits have eight possible outcomes.
-/
def masks : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (masks n).map (false :: ·) ++ (masks n).map (true :: ·)

theorem masks_length (n : Nat) : (masks n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [masks, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

theorem mask_complete (bs : List Bool) : bs ∈ masks bs.length := by
  induction bs with
  | nil => simp [masks]
  | cons b bs ih =>
    cases b with
    | false =>
      apply List.mem_append.mpr
      exact Or.inl (List.mem_map.mpr ⟨bs, ih, rfl⟩)
    | true =>
      apply List.mem_append.mpr
      exact Or.inr (List.mem_map.mpr ⟨bs, ih, rfl⟩)

theorem exercise_masks : (masks 3).length = 8 := by decide

/-!
# 5. Counting events

An event is represented by a Boolean predicate on outcomes. The
count includes each occurrence in the sample list. Its probability
under the uniform law is the count divided by the list length, provided
that the list is nonempty.

Exercise 5. An event contains at most as many outcomes as the space.
-/
def eventCount {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + eventCount p xs

theorem event_bound {α : Type} (p : α → Bool) (xs : List α) :
    eventCount p xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => cases hp : p x <;> simp [eventCount, hp] <;> omega

theorem event_partition {α : Type} (p : α → Bool) (xs : List α) :
    eventCount p xs + eventCount (fun x => !(p x)) xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hp : p x <;> simp [eventCount, hp] at * <;> omega

theorem exercise_event : eventCount id [true, false, true] = 2 := by decide

/-!
# 6. The union bound

The union of two events contains no more outcomes than the sum of
their individual counts. An outcome in both events is counted twice
on the right. No independence assumption is needed.

Exercise 6. Two identical events may give a strict inequality.
-/
theorem union_bound {α : Type} (p q : α → Bool) (xs : List α) :
    eventCount (fun x => p x || q x) xs ≤ eventCount p xs + eventCount q xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x <;> simp [eventCount, hp, hq] <;> omega

theorem exercise_union :
    eventCount (fun b => b || b) [true, false] = 1 := by decide

/-!
# 7. The probabilistic method

If fewer than all outcomes are bad, at least one good outcome exists.
This finite counting argument is the basic probabilistic method.
It proves existence without specifying an efficient construction.

Exercise 7. If a list has three entries and at most two are bad, some
entry is not bad.
-/
theorem good_exists {α : Type} (bad : α → Bool) (xs : List α)
    (h : eventCount bad xs < xs.length) : ∃ x ∈ xs, bad x = false := by
  induction xs with
  | nil => simp [eventCount] at h
  | cons x xs ih =>
    cases hp : bad x with
    | false => exact ⟨x, by simp, hp⟩
    | true =>
      have ht : eventCount bad xs < xs.length := by
        simp [eventCount, hp] at h
        omega
      rcases ih ht with ⟨y, hy, he⟩
      exact ⟨y, by simp [hy], he⟩

theorem exercise_good : ∃ b ∈ [true, false, true], b = false :=
  ⟨false, by simp, rfl⟩

/-!
# 8. Combining bad events

Suppose failure can arise from either of two causes. If the sum of
their counts is below the sample-space size, a successful outcome
exists. Overlap between the causes only improves the bound.

Exercise 8. Counts of at most two and three on a space of six
leave at least one outcome outside their union.
-/
theorem avoid_union {α : Type} (p q : α → Bool) (xs : List α)
    (h : eventCount p xs + eventCount q xs < xs.length) :
    ∃ x ∈ xs, (p x || q x) = false := by
  apply good_exists
  exact Nat.lt_of_le_of_lt (union_bound p q xs) h

theorem exercise_avoid (a b : Nat) (ha : a ≤ 2) (hb : b ≤ 3) : a + b < 6 := by omega

/-!
# 9. Complementary events

A lower bound on success follows from an upper bound on failure.
The partition identity lets us state this without subtraction.

Exercise 9. If at most two of five outcomes fail, at least three
succeed.
-/
theorem success_lower {α : Type} (bad : α → Bool) (xs : List α) (b : Nat)
    (h : eventCount bad xs ≤ b) :
    xs.length ≤ b + eventCount (fun x => !(bad x)) xs := by
  have ht := event_partition bad xs
  omega

theorem exercise_lower : 5 ≤ 2 + eventCount id [true, true, true] := by decide

/-!
# 10. Changing the outcome representation

A function from seeds to graphs induces a distribution on graphs.
Different seeds may produce the same graph. Counting in the seed
space automatically accounts for this multiplicity.

Exercise 10. Repeated outcomes are counted repeatedly.
-/
theorem event_map {α β : Type} (p : β → Bool) (f : α → β) (xs : List α) :
    eventCount p (xs.map f) = eventCount (fun x => p (f x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [eventCount, ih]

theorem exercise_repeated : eventCount id [true, true, false] = 2 := by decide

/-!
# 11. Edge bounds in a sampled graph

A graph sampled by a mask is a sublist of the candidate edges.
It cannot have more edges than the complete graph. The count of
selected edges agrees with the number of true mask entries when
lengths match.

Exercise 11. A mask on three candidates selecting two has two edges.
-/
def sampleGraph (n : Nat) (mask : List Bool) : List Edge := select (candidates n) mask

theorem sampled_bound (n : Nat) (mask : List Bool) :
    (sampleGraph n mask).length ≤ triangle n := by
  unfold sampleGraph
  rw [← candidates_length]
  exact select_bound _ _

theorem sampled_count (n : Nat) (mask : List Bool)
    (h : (candidates n).length = mask.length) : (sampleGraph n mask).length = count mask :=
  select_count _ _ h

theorem exercise_sample : (sampleGraph 3 [true, false, true]).length = 2 := by decide

/-!
# 12. Edge order survives selection

Every selected edge is drawn from the original candidate list. Thus
its endpoints remain distinct and in increasing order. This is the
simple-graph invariant for our representation.

Exercise 12. No selected edge is a loop.
-/
theorem select_member {α : Type} (xs : List α) (mask : List Bool) (x : α)
    (h : x ∈ select xs mask) : x ∈ xs := by
  induction xs generalizing mask with
  | nil => simp [select] at h
  | cons y ys ih =>
    cases mask with
    | nil => simp [select] at h
    | cons b bs =>
      cases b with
      | false =>
        have ht : x ∈ select ys bs := by simpa [select] using h
        exact List.mem_cons.mpr (Or.inr (ih bs ht))
      | true =>
        have ht : x = y ∨ x ∈ select ys bs := by simpa [select] using h
        rcases ht with ht | ht
        · exact List.mem_cons.mpr (Or.inl ht)
        · exact List.mem_cons.mpr (Or.inr (ih bs ht))

theorem sampled_ordered (n : Nat) (mask : List Bool) (e : Edge)
    (h : e ∈ sampleGraph n mask) : e.1 < e.2 ∧ e.2 < n :=
  candidates_ordered n e (select_member _ _ _ h)

theorem sampled_no_loop (n : Nat) (mask : List Bool) (u : Nat) :
    (u, u) ∉ sampleGraph n mask := by
  intro h
  have ht := (sampled_ordered n mask (u, u) h).1
  omega

/-!
# 13. Scope of the finite model

Uniform masks describe the random graph in which each candidate
edge is included independently with probability one half. A different
edge probability needs a weighted sample space or another sampling
construction. Threshold results require quantitative bounds that
control growing graph sizes.

Exercise 13. A failure count strictly below the number of masks
certifies a good mask.
-/
theorem good_mask (n : Nat) (bad : List Bool → Bool)
    (h : eventCount bad (masks (triangle n)) < 2 ^ triangle n) :
    ∃ mask ∈ masks (triangle n), bad mask = false := by
  apply good_exists
  simpa only [masks_length] using h

end D28
