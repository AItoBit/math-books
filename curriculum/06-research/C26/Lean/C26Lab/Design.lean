import C26Lab.Query

/-!
# Uniform sampling without replacement

Order matters in a row request. Fix the order of the candidate list,
then use one ticket for every possible subsequence of the chosen length.
This removes any need to divide by the number of possible query orders.
We count the tickets containing a given row before introducing a solver.
-/

set_option warningAsError true

namespace C26.Design

def tickets : List Nat → Nat → List (List Nat)
  | [], 0 => [[]]
  | [], _+1 => []
  | _::_, 0 => [[]]
  | i::xs, k+1 =>
    (tickets xs k).map (i :: ·) ++ tickets xs (k+1)

def bin : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => bin n k + bin n (k+1)

theorem ticket_count (xs : List Nat) (k : Nat) :
    (tickets xs k).length = bin xs.length k := by
  induction xs generalizing k with
  | nil => cases k <;> rfl
  | cons i xs ih =>
    cases k <;> simp [tickets, bin, ih]

/-- This characterization rules out forbidden sites and missing subsets. -/
theorem ticket_iff (ys xs : List Nat) (k : Nat) :
    ys ∈ tickets xs k ↔ ys.Sublist xs ∧ ys.length = k := by
  induction xs generalizing k ys with
  | nil =>
    cases k <;> cases ys <;> simp [tickets]
  | cons i xs ih =>
    cases k with
    | zero => cases ys <;> simp [tickets]
    | succ k =>
      simp only [tickets, List.mem_append, List.mem_map, ih]
      constructor
      · rintro (⟨zs,⟨h,l⟩,rfl⟩ | ⟨h,l⟩)
        · exact ⟨h.cons_cons i,by simp [l]⟩
        · exact ⟨h.cons i,l⟩
      · rintro ⟨h,l⟩
        cases h with
        | cons _ a => exact .inr ⟨a,l⟩
        | cons_cons _ a => exact .inl ⟨_,⟨a,by simpa using l⟩,rfl⟩

theorem ticket_simple {xs ys : List Nat} {k : Nat}
    (hx : xs.Nodup) (hy : ys ∈ tickets xs k) : ys.Nodup :=
  hx.sublist ((ticket_iff ys xs k).mp hy).1

/-- No candidate index repeats, so no subsequence has two tickets. -/
theorem ticket_unique (xs : List Nat) (k : Nat)
    (hx : xs.Nodup) : (tickets xs k).Nodup := by
  induction xs generalizing k with
  | nil => cases k <;> simp [tickets]
  | cons i xs ih =>
    obtain ⟨hi,hx⟩ := List.nodup_cons.mp hx
    cases k with
    | zero => simp [tickets]
    | succ k =>
      rw [tickets,List.nodup_append]
      refine ⟨?_, ih (k+1) hx, ?_⟩
      · unfold List.Nodup
        rw [List.pairwise_map]
        exact (ih k hx).imp (by
          intro a b neq eq
          exact neq (List.cons.inj eq).2)
      intro ys mem b h eq
      subst b
      obtain ⟨zs,_,rfl⟩ := List.mem_map.mp mem
      exact hi (((ticket_iff _ _ _).mp h).1.subset
        (by simp))

def visits (j : Nat) (ts : List (List Nat)) :=
  (ts.filter (fun ys => decide (j ∈ ys))).length

theorem visit_append (j : Nat) (s t : List (List Nat)) :
    visits j (s ++ t) = visits j s + visits j t := by
  simp [visits, List.filter_append]

theorem visit_head (j : Nat) (ts : List (List Nat)) :
    visits j (ts.map (j :: ·)) = ts.length := by
  induction ts <;> simp_all [visits]

theorem visit_other (i j : Nat) (h : i ≠ j)
    (ts : List (List Nat)) :
    visits j (ts.map (i :: ·)) = visits j ts := by
  have a : j ≠ i := Ne.symm h
  induction ts with
  | nil => rfl
  | cons ys ts ih =>
    unfold visits at *
    by_cases e : j ∈ ys <;> simp [a,e,ih]

theorem visit_absent (xs : List Nat) (j k : Nat)
    (h : j ∉ xs) : visits j (tickets xs k) = 0 := by
  unfold visits
  have e : ∀ ys ∈ tickets xs k, j ∉ ys :=
    fun ys hy hj => h (((ticket_iff _ _ _).mp hy).1.subset hj)
  rw [List.filter_eq_nil_iff.mpr (by simpa using e)]
  rfl

/-- The first row splits the tickets into those that take it and
those that skip it. For a different target row both sets have a
smaller instance of the same question. -/
theorem visit_count (xs : List Nat) (j k : Nat)
    (hx : xs.Nodup) (hj : j ∈ xs) :
    visits j (tickets xs (k+1)) = bin (xs.length-1) k := by
  induction xs generalizing k with
  | nil => simp at hj
  | cons i xs ih =>
    obtain ⟨hi,hx⟩ := List.nodup_cons.mp hx
    rw [tickets,visit_append]
    simp only [List.length_cons,Nat.add_sub_cancel]
    by_cases h : i = j
    · subst i
      rw [visit_head,visit_absent _ _ _ hi,ticket_count]
      simp
    · rw [visit_other i j h]
      have v : j ∈ xs := (List.mem_cons.mp hj).resolve_left
        (Ne.symm h)
      rw [ih k hx v]
      cases k with
      | zero =>
        have e : tickets xs 0 = [[]] := by cases xs <;> rfl
        simp [e,visits,bin]
      | succ k =>
        rw [ih k hx v]
        cases xs with
        | nil => simp at v
        | cons _ ys => simp [bin]

/-!
## A solver from tickets

Read the chosen indices in order and stop on the first nonzero reply.
The two choices of fallback bit give two equally weighted trees for
every ticket. Early stopping means that bounding the ticket size alone
is enough, even on an input that reveals its sign at the first call.
-/

open C26.Query

def scan : List Nat → Bool → Tree
  | [], b => .stop b
  | i::xs, b => .ask i (scan xs b) (.stop false) (.stop true)

theorem scan_path (ys : List Nat) (b : Bool) :
    path (scan ys b) = ys := by
  induction ys <;> simp_all [path, scan]

theorem scan_calls (ys : List Nat) (b : Bool)
    (j : Nat) (s : Bool) :
    (history (scan ys b) j s).Sublist ys := by
  induction ys with
  | nil => exact List.Sublist.refl _
  | cons i ys ih =>
    rw [scan,history]
    apply List.Sublist.cons_cons
    by_cases e : i = j
    · cases s <;> simp [e,history]
    · simpa [e] using ih

theorem scan_run (ys : List Nat) (b : Bool) (j : Nat)
    (s : Bool) :
    run (scan ys b) j s = if j ∈ ys then s else b := by
  induction ys with
  | nil => simp [scan,run]
  | cons i ys ih =>
    by_cases e : i = j
    · cases s <;> simp [scan,run,e]
    · simp [scan,run,e,Ne.symm e,ih]

def pair (ys : List Nat) : List Tree :=
  [scan ys false,scan ys true]

def lottery (xs : List Nat) (k : Nat) : List Tree :=
  (tickets xs k).flatMap pair

theorem no_repeat (xs : List Nat) (k : Nat) (t : Tree)
    (ht : t ∈ lottery xs k) (j : Nat) (s : Bool)
    (hx : xs.Nodup) : (history t j s).Nodup := by
    obtain ⟨ys,hy,h⟩ := List.mem_flatMap.mp ht
    have e := ticket_simple hx hy
    simp only [pair,List.mem_cons,List.not_mem_nil,
      or_false] at h
    rcases h with rfl | rfl <;>
      exact e.sublist (scan_calls _ _ j s)

theorem calls_le (xs : List Nat) (k : Nat) (t : Tree)
    (ht : t ∈ lottery xs k) (j : Nat) (s : Bool) :
    (history t j s).length ≤ k := by
  obtain ⟨ys,hy,h⟩ := List.mem_flatMap.mp ht
  have eq := ((ticket_iff ys xs k).mp hy).2
  simp only [pair,List.mem_cons,List.not_mem_nil,
    or_false] at h
  rw [← eq]
  rcases h with rfl | rfl <;>
    exact (scan_calls _ _ j s).length_le

theorem lottery_within (xs : List Nat) (hx : xs.Nodup)
    (k : Nat) (t : Tree) (ht : t ∈ lottery xs k) :
    Within xs t k := by
  intro j _ s
  exact Nat.le_trans (count_le_length xs _ hx)
    (calls_le xs k t ht j s)

theorem lottery_size (xs : List Nat) (k : Nat) :
    (lottery xs k).length = 2*bin xs.length k := by
  rw [lottery, ← ticket_count]
  generalize tickets xs k = ts
  induction ts with
  | nil => rfl
  | cons ys ts ih =>
    rw [List.flatMap_cons,List.length_append,
      List.length_cons,ih]
    have : (pair ys).length = 2 := rfl
    omega

/-- Count successes on a fixed input. The fallback bits split each
miss one to one. Each hit contributes two successful seeds. -/
theorem pair_score (ts : List (List Nat)) (j : Nat)
    (s : Bool) :
    successes (ts.flatMap pair) j s = ts.length + visits j ts := by
  unfold successes visits
  induction ts with
  | nil => rfl
  | cons ys ts ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,
      List.length_cons,List.filter_cons,ih]
    by_cases e : j ∈ ys <;> cases s <;>
      simp [pair,win,scan_run,e] <;> omega

theorem lottery_score (xs : List Nat) (hx : xs.Nodup)
    (k j : Nat) (hj : j ∈ xs) (s : Bool) :
    successes (lottery xs (k+1)) j s =
      bin xs.length (k+1) + bin (xs.length-1) k := by
  rw [lottery,pair_score,ticket_count,visit_count xs j k hx hj]

/-!
## Optimality for fifteen positions

The counting formulas keep the kernel computation small. There are
455 subsets and 364 contain any specified row. Together with the
fallback bits these give 910 seeds, of which 819 work on each input.
Neither a probability on the unknown row nor a distribution of the sign
is needed to run the algorithm.
-/

def fifteenRows := List.range 15
def scheme := lottery fifteenRows 12

theorem seed_count : scheme.length = 910 := by
  rw [scheme,lottery_size,fifteenRows,List.length_range]
  decide +kernel

theorem good_seeds (j : Nat) (hj : j ∈ fifteenRows) (s : Bool) :
    successes scheme j s = 819 := by
  rw [scheme,lottery_score fifteenRows List.nodup_range 11 j hj s,
    fifteenRows,List.length_range]
  decide +kernel

theorem achieved : Uniform fifteenRows scheme := by
  intro j hj s
  rw [good_seeds j hj,seed_count]
  decide

/-- Exact threshold. The budget counts distinct requests on each
promised input. The attaining scheme even bounds the total calls. -/
theorem threshold (m : Nat) :
    (∃ ts : List Tree, ts ≠ [] ∧
      (∀ t ∈ ts, Within fifteenRows t m) ∧ Uniform fifteenRows ts)
      ↔ 12 ≤ m := by
  constructor
  · rintro ⟨ts,ht,hm,h⟩
    exact actual_fifteen ts m ht hm h
  · intro h
    refine ⟨scheme,?_,?_,achieved⟩
    · intro a
      have v := seed_count
      rw [a] at v
      contradiction
    · intro t ht j hj s
      have u := lottery_within fifteenRows List.nodup_range
        12 t ht j hj s
      exact Nat.le_trans u h

end C26.Design
