import C26Lab.Fit

set_option warningAsError true

namespace C26.Coverage

open Std Lean.Grind
attribute [local instance] Semiring.natCast

/-!
# Chapter 21. The same alphabet with two sampling laws

Each occurrence of a word receives one unit of mass. Independent
sampling retains the original alphabet for the next position. Sampling
without replacement erases the chosen letter from the alphabet. At
the critical length, the words that survive the coverage test in the
first experiment form exactly the full list of the second experiment.
No factorial-sized enumeration is required by the kernel.
-/

abbrev Alphabet := List Nat

def words (xs : Alphabet) : Nat → List Alphabet
  | 0 => [[]]
  | n+1 => xs.flatMap (fun x => (words xs n).map (x :: ·))

def deal (xs : Alphabet) : Nat → List Alphabet
  | 0 => [[]]
  | n+1 => xs.flatMap (fun x => (deal (xs.erase x) n).map (x :: ·))

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*factorial n

theorem uniform_length (xs : Alphabet) (f : Nat → List Alphabet) (m : Nat)
    (h : ∀ i ∈ xs, (f i).length = m) :
    (xs.flatMap f).length = xs.length * m := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.forall_mem_cons] at h
    rw [List.flatMap_cons,List.length_append,h.1,ih h.2,List.length_cons,Nat.succ_mul]
    omega

theorem count (xs : Alphabet) (n : Nat) :
    (words xs n).length = xs.length^n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words,Nat.pow_succ,Nat.mul_comm]
    apply uniform_length
    intro i hi
    rw [List.length_map,ih]

theorem shortened (xs : Alphabet) (i : Nat) (h : i ∈ xs) :
    (xs.erase i).length + 1 = xs.length :=
  (List.perm_cons_erase h).length_eq.symm

theorem permutations (n : Nat) (xs : Alphabet) (size : xs.length = n) :
    (deal xs n).length = factorial n := by
  induction n generalizing xs with
  | zero => simp [deal,factorial]
  | succ n ih =>
    rw [deal,factorial,← size]
    have d (i : Nat) (hi : i ∈ xs) :
        ((deal (xs.erase i) n).map (i :: ·)).length = factorial n := by
      have := shortened xs i hi
      rw [List.length_map,ih _ (by omega)]
    exact uniform_length xs _ _ d

theorem generated (xs : Alphabet) (n : Nat) (w : Alphabet) (hw : w ∈ words xs n) :
    w ⊆ xs ∧ w.length = n := by
  induction n generalizing w with
  | zero =>
    have : w = [] := by simpa [words] using hw
    simp [this]
  | succ n ih =>
    rw [words] at hw
    obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp hw
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    obtain ⟨t,k⟩ := ih u hu
    exact ⟨List.cons_subset.mpr ⟨hi,t⟩,congrArg Nat.succ k⟩

theorem full (xs w : Alphabet) (h : xs.Nodup) (size : w.length = xs.length)
    (cover : xs ⊆ w) : xs.Perm w := by
  induction w generalizing xs with
  | nil =>
    have e : xs = [] := List.eq_nil_of_length_eq_zero size.symm
    rw [e]
  | cons i w ih =>
    have hi : i ∈ xs := by
      by_cases q : i ∈ xs
      · exact q
      have sub : xs ⊆ w := by
        intro x hx
        rcases List.mem_cons.mp (cover hx) with e | a
        · exact False.elim (q (e ▸ hx))
        · exact a
      have := h.length_le_of_subset sub
      simp only [List.length_cons] at size
      omega
    have k : xs.erase i ⊆ w := by
      intro x hx
      rcases List.mem_cons.mp (cover (List.mem_of_mem_erase hx)) with e | a
      · subst x
        exact False.elim (h.not_mem_erase hx)
      · exact a
    have a := shortened xs i hi
    simp only [List.length_cons] at size
    exact (List.perm_cons_erase hi).trans
      (List.Perm.cons i (ih _ (h.erase i) (by omega) k))

theorem critical (xs w : Alphabet) (h : xs.Nodup)
    (hw : w ∈ words xs xs.length) : xs ⊆ w ↔ w.Nodup := by
  obtain ⟨sub,sz⟩ := generated _ _ _ hw
  constructor
  · intro c
    exact h.perm (full xs w h sz c)
  · intro s
    exact (full w xs s sz.symm sub).symm.subset

/-- A pointwise test on all coordinates changes the available
alphabet independently at every step. -/
theorem restrict (xs : Alphabet) (n : Nat) (p : Nat → Bool) :
    (words xs n).filter (fun w => w.all p) = words (xs.filter p) n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words,List.filter_flatMap,words,← ih]
    have q (ys : Alphabet) :
        ys.flatMap (fun i =>
          ((words xs n).map (i :: ·)).filter (fun w => w.all p)) =
        (ys.filter p).flatMap
          (fun i => ((words xs n).filter (fun w => w.all p)).map (i :: ·)) := by
      induction ys with
      | nil => simp
      | cons i ys hyp =>
        rw [List.flatMap_cons,hyp,List.filter_map]
        cases h : p i <;>
          simp [h,Function.comp_def,List.all_cons]
    exact q xs

theorem one_missing (xs : Alphabet) (n i : Nat) (s : xs.Nodup) (hi : i ∈ xs) :
    ((words xs n).filter (fun w => decide (i ∉ w))).length = (xs.length-1)^n := by
  have test : (fun w : Alphabet => decide (i ∉ w)) =
      fun w => w.all (fun y => y != i) := by
    funext w
    apply Bool.eq_iff_iff.mpr
    simp [List.all_eq_true]
    grind
  have := shortened xs i hi
  rw [test,restrict,← s.erase_eq_filter i,count]
  congr 1
  omega

theorem two_missing (xs : Alphabet) (n i j : Nat)
    (s : xs.Nodup) (hi : i ∈ xs) (hj : j ∈ xs) (ne : i ≠ j) :
    ((words xs n).filter (fun w => decide (i ∉ w ∧ j ∉ w))).length =
      (xs.length-2)^n := by
  have test : (fun w : Alphabet => decide (i ∉ w ∧ j ∉ w)) =
      fun w => w.all (fun y => y != j && y != i) := by
    funext w
    apply Bool.eq_iff_iff.mpr
    simp [List.all_eq_true]
    grind
  have h := (List.mem_erase_of_ne (Ne.symm ne)).mpr hj
  have a := shortened xs i hi
  have b := shortened _ j h
  rw [test,restrict,← List.filter_filter,← s.erase_eq_filter i,
      ← (s.erase i).erase_eq_filter j,count]
  congr 1
  omega

theorem miss_bound (r n : Nat) (h : 2 ≤ r) :
    r^n*(r-2)^n ≤ ((r-1)^n)^2 := by
  rw [← Nat.mul_pow,Nat.pow_two,← Nat.mul_pow]
  apply Nat.pow_le_pow_left
  rw [Nat.sub_mul,Nat.mul_sub,Nat.mul_sub]
  rw [Nat.mul_one,Nat.one_mul,Nat.mul_two]
  omega

theorem negative (xs : Alphabet) (n i j : Nat) (s : xs.Nodup)
    (hi : i ∈ xs) (hj : j ∈ xs) (ne : i ≠ j) :
    (words xs n).length *
      ((words xs n).filter (fun w => decide (i ∉ w ∧ j ∉ w))).length ≤
      ((words xs n).filter (fun w => decide (i ∉ w))).length *
      ((words xs n).filter (fun w => decide (j ∉ w))).length := by
  have a := shortened xs i hi
  have b := shortened _ j ((List.mem_erase_of_ne (Ne.symm ne)).mpr hj)
  rw [count,two_missing _ _ _ _ s hi hj ne,one_missing _ _ _ s hi,
      one_missing _ _ _ s hj,← Nat.pow_two]
  exact miss_bound _ _ (by omega)

theorem distinct (xs : Alphabet) (n : Nat) (s : xs.Nodup) :
    (words xs n).filter (fun w => decide w.Nodup) = deal xs n := by
  induction n generalizing xs with
  | zero => simp [words,deal]
  | succ n ih =>
    rw [words,List.filter_flatMap,deal]
    apply congrArg (fun f => xs.flatMap f)
    funext i
    rw [List.filter_map,← ih _ (s.erase i),s.erase_eq_filter,← restrict]
    apply congrArg (List.map (i :: ·))
    rw [List.filter_filter]
    apply congrArg (fun f => List.filter f (words xs n))
    funext w
    apply Bool.eq_iff_iff.mpr
    simp [List.nodup_cons,List.all_eq_true]
    grind

def covers (xs w : Alphabet) := xs.all (fun x => w.contains x)

theorem covers_iff (xs w : Alphabet) : covers xs w = true ↔ xs ⊆ w := by
  simp [covers,List.all_eq_true,List.subset_def]

theorem exactly (xs : Alphabet) (s : xs.Nodup) :
    (words xs xs.length).filter (covers xs) = deal xs xs.length := by
  rw [← distinct xs xs.length s]
  have f (ws : List Alphabet) (sub : ws ⊆ words xs xs.length) :
      ws.filter (covers xs) = ws.filter (fun w => decide w.Nodup) := by
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      obtain ⟨hw,ht⟩ := List.cons_subset.mp sub
      have t : covers xs w = decide w.Nodup := by
        apply Bool.eq_iff_iff.mpr
        rw [covers_iff,critical xs w s hw,decide_eq_true_iff]
      rw [List.filter_cons,List.filter_cons,t,ih ht]
  exact f _ (fun _ h => h)

theorem identity (xs w : Alphabet) (s : xs.Nodup)
    (hw : w ∈ deal xs xs.length) :
    xs.Perm w ∧ ∀ i ∈ xs, w.count i = 1 := by
  rw [← exactly xs s] at hw
  obtain ⟨legal,cover⟩ := List.mem_filter.mp hw
  have e := full xs w s (generated _ _ _ legal).2 ((covers_iff _ _).mp cover)
  refine ⟨e, fun i hi => ?_⟩
  rw [← e.count_eq,s.count,ite_eq_left hi]

theorem six :
    let xs := List.range 6
    let ws := words xs 6
    ws.length = 46656 ∧
      (ws.filter (covers xs)).length = 720 ∧
      50*(ws.filter (covers xs)).length < ws.length ∧
      (deal xs 6).length = 720 ∧
      (∀ w ∈ deal xs 6, ∀ i ∈ xs, w.count i = 1) := by
  let xs := List.range 6
  have h : xs.Nodup := List.nodup_range
  have n : xs.length = 6 := List.length_range
  have e := exactly xs h
  rw [n] at e
  have d : (deal xs 6).length = 720 := permutations 6 xs n
  have a : (words xs 6).length = 46656 := by rw [count,n]
  change (words xs 6).length = _ ∧ _
  refine ⟨a,?_,?_,d,?_⟩
  · change ((words xs 6).filter (covers xs)).length = 720
    rw [e,d]
  · change 50*((words xs 6).filter (covers xs)).length < (words xs 6).length
    rw [e,d,a]
    decide
  · intro w hw
    exact (identity xs w h hw).2

/-!
## Counts, before dividing by the number of outcomes

For a list of words D and statistic F, tally D F is the numerator of
the uniform expectation. Let S be the size of D. We will prove the
two bounds for the number Z of words missing a letter in the form

  S A ≤ Z (S + A),    Z ≤ A,

where A is the sum of the missing counts across all the words.
The second moment argument never divides by a possibly zero count.
-/

def tally (D : List Alphabet) (F : Alphabet → Nat) :=
  (D.map F).sum

def miss (i : Nat) (w : Alphabet) : Nat := if i ∈ w then 0 else 1

def missing : Alphabet → Alphabet → Nat
  | [], _ => 0
  | i::xs, w => miss i w + missing xs w

def anyMiss (xs w : Alphabet) : Nat := if missing xs w = 0 then 0 else 1

theorem missing_iff (xs w : Alphabet) : missing xs w = 0 ↔ xs ⊆ w := by
  induction xs with
  | nil => simp [missing]
  | cons i xs ih =>
    rw [missing,Nat.add_eq_zero_iff,ih,List.cons_subset]
    unfold miss
    split <;> simp_all

theorem count_if (D : List Alphabet) (p : Alphabet → Bool) :
    tally D (fun w => if p w then 1 else 0) = (D.filter p).length := by
  induction D with
  | nil => rfl
  | cons w D ih =>
    unfold tally at *
    cases h : p w <;> simp [h,ih,Nat.add_comm]

theorem add (D : List Alphabet) (F G : Alphabet → Nat) :
    tally D (fun w => F w + G w) = tally D F + tally D G := by
  unfold tally
  induction D <;> simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] <;> omega

theorem zero (D : List Alphabet) : tally D (fun _ => 0) = 0 := by
  unfold tally
  induction D <;> simp_all

theorem scale (D : List Alphabet) (F : Alphabet → Nat) (a : Nat) :
    tally D (fun w => a * F w) = a * tally D F := by
  unfold tally
  induction D <;> simp_all [Nat.mul_add]

theorem monotone (D : List Alphabet) (F G : Alphabet → Nat)
    (h : ∀ w, F w ≤ G w) : tally D F ≤ tally D G := by
  unfold tally
  induction D with
  | nil => exact Nat.le_refl _
  | cons w D ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h w) ih

theorem marginal (xs : Alphabet) (n i : Nat) (s : xs.Nodup) (hi : i ∈ xs) :
    tally (words xs n) (miss i) = (xs.length-1)^n := by
  have e : miss i = fun w => if decide (i ∉ w) then 1 else 0 := by
    funext w
    by_cases h : i ∈ w <;> simp [miss,h]
  rw [e,count_if,one_missing _ _ _ s hi]

theorem joint (xs : Alphabet) (n i j : Nat) (s : xs.Nodup)
    (hi : i ∈ xs) (hj : j ∈ xs) (ne : i ≠ j) :
    tally (words xs n) (fun w => miss i w * miss j w) = (xs.length-2)^n := by
  have e : (fun w => miss i w * miss j w) =
      fun w => if decide (i ∉ w ∧ j ∉ w) then 1 else 0 := by
    funext w
    by_cases a : i ∈ w <;> by_cases b : j ∈ w <;> simp [miss,a,b]
  rw [e,count_if,two_missing _ _ _ _ s hi hj ne]

theorem cross (xs : Alphabet) (n i : Nat) (s : xs.Nodup) (hi : i ∈ xs)
    (ys : Alphabet) (sub : ys ⊆ xs) (fresh : i ∉ ys) :
    tally (words xs n) (fun w => miss i w * missing ys w) =
      ys.length*(xs.length-2)^n := by
  induction ys with
  | nil => simp [missing,zero]
  | cons j ys ih =>
    obtain ⟨hj,hs⟩ := List.cons_subset.mp sub
    have f : i ≠ j := by intro e; exact fresh (List.mem_cons.mpr (Or.inl e))
    have g : i ∉ ys := fun h => fresh (List.mem_cons.mpr (Or.inr h))
    simp only [missing,Nat.mul_add]
    rw [add,joint _ _ _ _ s hi hj f,ih hs g,List.length_cons,Nat.succ_mul]
    omega

theorem moments (xs : Alphabet) (n : Nat) (s : xs.Nodup)
    (ys : Alphabet) (sub : ys ⊆ xs) (distinctRows : ys.Nodup) :
    let a := ys.length*(xs.length-1)^n
    let b := (xs.length-2)^n
    tally (words xs n) (missing ys) = a ∧
    tally (words xs n) (fun w => (missing ys w)^2) + ys.length*b =
      a + ys.length^2*b := by
  induction ys with
  | nil => simp [missing,zero]
  | cons i ys ih =>
    obtain ⟨hi,hs⟩ := List.cons_subset.mp sub
    obtain ⟨fresh,d⟩ := List.nodup_cons.mp distinctRows
    obtain ⟨first,second⟩ := ih hs d
    have e (w : Alphabet) :
        (missing (i::ys) w)^2 =
          miss i w + ((missing ys w)^2 + 2*(miss i w*missing ys w)) := by
      rw [missing]
      unfold miss
      split <;> grind
    have a : missing (i::ys) = fun w => miss i w + missing ys w := by
      funext w; rfl
    dsimp only
    constructor
    · rw [a,add,marginal _ _ _ s hi,first,List.length_cons,Nat.succ_mul]
      omega
    · simp only [e]
      rw [add,add,scale,marginal _ _ _ s hi,cross _ _ _ s hi ys hs fresh,List.length_cons]
      grind

theorem elementary (a b : Nat) : 2*a*b ≤ a^2+b^2 := by
  rcases Nat.le_total a b with k | k
  · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le k
    have : 0 ≤ c^2 := Nat.zero_le _
    grind
  · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le k
    have : 0 ≤ c^2 := Nat.zero_le _
    grind

theorem support_square (D : List Alphabet) (xs : Alphabet) :
    (tally D (missing xs))^2 ≤
      tally D (anyMiss xs) * tally D (fun w => (missing xs w)^2) := by
  let A := tally D (missing xs)
  let B := tally D (fun w => (missing xs w)^2)
  let Z := tally D (anyMiss xs)
  have localStep (w : Alphabet) :
      (2*A*B)*missing xs w ≤ A^2*(missing xs w)^2+B^2*anyMiss xs w := by
    by_cases h : missing xs w = 0
    · simp [h]
    · rw [anyMiss,ite_eq_right h]
      have e := elementary (A*missing xs w) B
      rw [Nat.mul_pow] at e
      rw [Nat.mul_one,show 2*A*B*missing xs w = 2*(A*missing xs w)*B by
        grind]
      exact e
  have t := monotone D _ _ localStep
  rw [scale,add,scale,scale] at t
  change 2*A*B*A ≤ A^2*B+B^2*Z at t
  change A^2 ≤ Z*B
  by_cases pos : 0 < B
  · apply Nat.le_of_mul_le_mul_right _ pos
    grind
  · have z : A ≤ B := by
      apply monotone
      intro w
      by_cases h : missing xs w = 0
      · simp [h]
      · rw [Nat.pow_two]
        exact Nat.le_mul_of_pos_right _ (by omega)
    rw [show A = 0 by omega]
    simp

theorem sandwich (xs : Alphabet) (n : Nat) (s : xs.Nodup) (r : 2 ≤ xs.length) :
    let D := words xs n
    let S := D.length
    let A := xs.length*(xs.length-1)^n
    let Z := tally D (anyMiss xs)
    S*A ≤ Z*(S+A) ∧ Z ≤ A := by
  let D := words xs n
  let S := D.length
  let A := xs.length*(xs.length-1)^n
  let Z := tally D (anyMiss xs)
  let B := tally D (fun w => (missing xs w)^2)
  obtain ⟨first,second⟩ := moments xs n s xs (fun _ h => h) s
  have cs := support_square D xs
  change tally D (missing xs) = A at first
  rw [first] at cs
  change A^2 ≤ Z*B at cs
  have p : 0 < A := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have m : S * B ≤ S*A + A^2 := by
    have smaller : B ≤ A + xs.length^2*(xs.length-2)^n := by
      change B + _ = A + _ at second
      omega
    have c := Nat.mul_le_mul_left S smaller
    rw [Nat.mul_add] at c
    have f := Nat.mul_le_mul_left (xs.length^2) (miss_bound xs.length n r)
    have ss : S = xs.length^n := count _ _
    rw [← ss,Nat.mul_left_comm,← Nat.mul_pow xs.length ((xs.length-1)^n)] at f
    exact Nat.le_trans c (Nat.add_le_add_left f _)
  change S*A ≤ Z*(S+A) ∧ Z ≤ A
  constructor
  · apply Nat.le_of_mul_le_mul_right _ p
    calc
      _ = S*A^2 := by grind
      _ ≤ S*(Z*B) := Nat.mul_le_mul_left _ cs
      _ = Z*(S*B) := by grind
      _ ≤ Z*(S*A+A^2) := Nat.mul_le_mul_left _ m
      _ = _ := by grind
  · rw [← first]
    apply monotone
    intro w
    unfold anyMiss
    split <;> omega

/-!
## Fixed counts and a rational risk

The form reached by a word w on an input x is r/s times the
sum of xᵢ² over the letters i of w, with multiplicity. Testing an
axis makes the relationship to the count exact. The condition for
one-quarter distortion is written with its denominators cleared.
-/

def axis (i : Nat) (j : Nat) : Nat := if i = j then 1 else 0

def readAxis (i : Nat) (w : Alphabet) : Nat := (w.map (fun j => (axis i j)^2)).sum

theorem count_axis (i : Nat) (w : Alphabet) : readAxis i w = w.count i := by
  unfold readAxis
  induction w with
  | nil => rfl
  | cons j w ih =>
    rw [List.map_cons,List.sum_cons,ih,List.count_cons]
    by_cases h : i = j
    · subst j
      simp [axis,Nat.add_comm]
    · simp [axis,h,Ne.symm h]

def band (r s k : Nat) := 3*s ≤ 4*r*k ∧ 4*r*k ≤ 5*s

def witness : Alphabet := [0,1,1,1,2,2,2,2,3,3,3,3]

theorem example_word :
    witness ∈ words (List.range 4) 12 ∧
    covers (List.range 4) witness = true ∧
    (List.range 4).map (fun i => readAxis i witness) = [1,3,4,4] ∧
    ¬ band 4 12 (readAxis 0 witness) ∧
    ¬ band 4 12 (readAxis 2 witness) ∧
    ¬ band 4 12 (readAxis 3 witness) := by
  have generate (w : Alphabet) (xs : Alphabet) (h : w ⊆ xs) :
      w ∈ words xs w.length := by
    induction w with
    | nil => simp [words]
    | cons i w ih =>
      obtain ⟨hi,t⟩ := List.cons_subset.mp h
      rw [List.length_cons,words]
      exact List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨w,ih t,rfl⟩⟩
  exact ⟨generate witness (List.range 4) ((covers_iff witness (List.range 4)).mp (by decide)),by unfold band; decide⟩

theorem only_three (k : Nat) : band 4 12 k ↔ k = 3 := by
  unfold band
  omega

theorem necessary (xs : Alphabet) (n d : Nat) (h : xs.Nodup)
    (r : 2 ≤ xs.length) (_hd : 0 < d)
    (risk : d*tally (words xs n) (anyMiss xs) ≤ (words xs n).length) :
    (d-1)*(xs.length*(xs.length-1)^n) ≤ (words xs n).length := by
  let S := (words xs n).length
  let A := xs.length*(xs.length-1)^n
  let Z := tally (words xs n) (anyMiss xs)
  have sPos : 0 < S := by unfold S; rw [count]; exact Nat.pow_pos (by omega)
  have lo : S*A ≤ Z*(S+A) := (sandwich xs n h r).1
  have bound : d*A ≤ S+A := by
    apply Nat.le_of_mul_le_mul_left _ sPos
    calc
      S*(d*A) = d*(S*A) := Nat.mul_left_comm _ _ _
      _ ≤ d*(Z*(S+A)) := Nat.mul_le_mul_left _ lo
      _ = d*Z*(S+A) := (Nat.mul_assoc _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ risk
  change (d-1)*A ≤ S
  rw [Nat.sub_mul,Nat.one_mul]
  omega

section
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

theorem rational_risk (a b d : K) (ha : 0 ≤ a) (hb : 0 < b) (hd : 0 < d) :
    a/(a+b) ≤ 1/d ↔ (d-1)*a ≤ b := by
  have h : 0 < a+b := by grind
  have u := Field.div_mul_cancel (x := a) (show a+b ≠ 0 by grind)
  have v := Field.div_mul_cancel (x := (1:K)) (show d ≠ 0 by grind)
  rw [← Field.IsOrdered.mul_le_mul_iff_of_pos_right h,
      ← Field.IsOrdered.mul_le_mul_iff_of_pos_right hd,u]
  rw [show (1/d)*(a+b)*d = (1/d*d)*(a+b) by grind,v]
  grind

theorem critical_gram (K : Type) [Field K] [LE K] [LT K]
    [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
    (xs w : Alphabet) (s : xs.Nodup) (r : 0 < (xs.length:K))
    (hw : w ∈ deal xs xs.length) (i : Nat) (hi : i ∈ xs) :
    (xs.length:K) * (readAxis i w:K) / w.length = 1 := by
  obtain ⟨a,b⟩ := identity xs w s hw
  rw [count_axis,b i hi,← a.length_eq,Semiring.natCast_succ,Semiring.natCast_zero]
  have inv := Field.mul_inv_cancel (show (xs.length:K) ≠ 0 by grind)
  rw [Field.div_eq_mul_inv]
  grind
/-!
## A simultaneous guarantee in the block model

A word records only the block labels. Its unscaled squared action on
a vector adds one squared coordinate for each occurrence. Regrouping
that sum shows exactly which diagonal operator the sampler implements.
The two results after regrouping test both directions of the band
comparison. Throughout, the number of draws has been cleared from
the two inequalities, so a positive number of draws must be supplied
to interpret the result as a bound for a normalized sketch.
-/

open Fit

def action (w : Alphabet) (x : Nat → K) := total w (fun i => (x i)^2)

def coordinate (K : Type) [Field K] (a : Nat) (i : Nat) : K :=
  if a = i then 1 else 0

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem axis_action (w : Alphabet) (a : Nat) :
    action w (coordinate K a) = (w.count a : K) := by
  unfold action
  induction w with
  | nil => simp [total,Semiring.natCast_zero]
  | cons i w ih =>
    rw [total,ih,List.count_cons]
    by_cases h : a = i
    · subst i
      simp only [coordinate,ite_true,beq_self_eq_true,Semiring.natCast_succ]
      grind
    · have e : (i == a) = false := by simp [Ne.symm h]
      rw [e]
      simp only [coordinate,ite_eq_right h,Bool.false_eq_true,ite_false,Nat.add_zero]
      grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem pick (xs : Alphabet) (s : xs.Nodup) (a : Nat) (ha : a ∈ xs)
    (v : Nat → K) :
    total xs (fun i => if i = a then v i else 0) = v a := by
  induction xs with
  | nil => cases ha
  | cons i xs ih =>
    obtain ⟨ni,ns⟩ := List.nodup_cons.mp s
    rw [total]
    by_cases e : i = a
    · subst i
      have none (us : Alphabet) (h : a ∉ us) :
          total us (fun j => if j = a then v j else 0) = 0 := by
        induction us with
        | nil => rfl
        | cons j us ind =>
          simp only [List.mem_cons,_root_.not_or] at h
          rw [total,ite_eq_right (Ne.symm h.1),ind h.2]
          grind
      rw [ite_eq_left rfl,none xs ni]
      grind
    · have k : a ∈ xs := (List.mem_cons.mp ha).resolve_left (Ne.symm e)
      rw [ite_eq_right e,ih ns k]
      grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem regroup (xs w : Alphabet) (s : xs.Nodup) (sub : w ⊆ xs)
    (x : Nat → K) :
    action w x = total xs (fun i => (w.count i:K)*(x i)^2) := by
  induction w with
  | nil => simp [action,total,Semiring.natCast_zero,Semiring.zero_mul,total_zero]
  | cons a w ih =>
    obtain ⟨ha,hw⟩ := List.cons_subset.mp sub
    have e (i : Nat) : ((a::w).count i:K)*(x i)^2 =
        (if i = a then (x i)^2 else 0) + (w.count i:K)*(x i)^2 := by
      rw [List.count_cons]
      by_cases h : i = a
      · subst i
        simp only [ite_true,beq_self_eq_true,Semiring.natCast_succ]
        grind
      · have g : (a == i) = false := by simp [Ne.symm h]
        rw [g]
        simp only [ite_eq_right h,Bool.false_eq_true,ite_false,Nat.add_zero]
        grind
    simp only [e]
    rw [total_add,pick xs s a ha (fun i => (x i)^2),← ih hw]
    rfl

theorem sum_le (xs : Alphabet) (a b : Nat → K) (h : ∀ i ∈ xs, a i ≤ b i) :
    total xs a ≤ total xs b := by
  induction xs with
  | nil => exact Std.le_refl _
  | cons i xs ih =>
    obtain ⟨l,t⟩ := List.forall_mem_cons.mp h
    rw [total,total]
    have := ih t
    grind

theorem test_axes (xs w : Alphabet) (s : xs.Nodup) (sub : w ⊆ xs)
    (r lower upper : K) :
    (∀ x : Nat → K, lower*action xs x ≤ r*action w x ∧
      r*action w x ≤ upper*action xs x) ↔
      ∀ i ∈ xs, lower ≤ r*(w.count i:K) ∧ r*(w.count i:K) ≤ upper := by
  constructor
  · intro all i hi
    have t := all (coordinate K i)
    rw [axis_action,axis_action,s.count,ite_eq_left hi] at t
    simp only [Semiring.natCast_succ,Semiring.natCast_zero] at t
    grind
  · intro h x
    rw [regroup xs w s sub,action,← total_scale,← total_scale,← total_scale]
    constructor
    · apply sum_le
      intro i hi
      have t := OrderedRing.mul_le_mul_of_nonneg_right (h i hi).1
        (OrderedRing.sq_nonneg (a := x i))
      rw [← Semiring.mul_assoc]
      exact t
    · apply sum_le
      intro i hi
      have t := OrderedRing.mul_le_mul_of_nonneg_right (h i hi).2
        (OrderedRing.sq_nonneg (a := x i))
      rw [← Semiring.mul_assoc]
      exact t

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem full_deal (xs w : Alphabet) (s : xs.Nodup) (hw : w ∈ deal xs xs.length)
    (x : Nat → K) : action w x = action xs x := by
  obtain ⟨perm,counts⟩ := identity xs w s hw
  have eq (i : Nat) (hi : i ∈ xs) : (w.count i:K)*(x i)^2 = (x i)^2 := by
    rw [counts i hi]
    grind
  rw [regroup xs w s perm.symm.subset]
  have k (zs : Alphabet) (sub : zs ⊆ xs) :
      total zs (fun i => (w.count i:K)*(x i)^2) = action zs x := by
    unfold action
    induction zs with
    | nil => rfl
    | cons i zs ih =>
      obtain ⟨hi,hz⟩ := List.cons_subset.mp sub
      rw [total,total,ih hz,eq i hi]
  exact k _ (fun _ h => h)

end


/-!
## Exact calibration at six letters

The total missing count A can exceed the number of trials S. This
makes the upper estimate vacuous without invalidating the lower one.
-/

theorem complement (D : List Alphabet) (xs : Alphabet) :
    tally D (anyMiss xs) + (D.filter (covers xs)).length = D.length := by
  have h (w : Alphabet) : anyMiss xs w + (if covers xs w then 1 else 0) = 1 := by
    unfold anyMiss
    by_cases a : xs ⊆ w
    · rw [ite_eq_left ((missing_iff xs w).mpr a),ite_eq_left ((covers_iff xs w).mpr a)]
    · rw [ite_eq_right (fun e => a ((missing_iff xs w).mp e)),
        ite_eq_right (fun e => a ((covers_iff xs w).mp e))]
  rw [← count_if,← add]
  simp only [h]
  unfold tally
  induction D <;> simp_all [Nat.add_comm]

theorem calibration :
    let xs := List.range 6
    let D := words xs 6
    let Z := tally D (anyMiss xs)
    tally D (missing xs) = 93750 ∧ Z = 45936 ∧
      46656*93750 ≤ Z*140406 ∧
      667*140406 < 1000*93750 ∧ 1000*93750 < 668*140406 ∧
      984*46656 < 1000*Z ∧ 1000*Z < 985*46656 := by
  let xs := List.range 6
  let D := words xs 6
  have n : xs.length = 6 := List.length_range
  have s : xs.Nodup := List.nodup_range
  have first : tally D (missing xs) = 93750 := by
    have t := (moments xs 6 s xs (fun _ h => h) s).1
    rw [n] at t
    exact t
  have tot : D.length = 46656 := six.1
  have success : (D.filter (covers xs)).length = 720 := six.2.1
  have z : tally D (anyMiss xs) = 45936 := by
    have c := complement D xs
    omega
  dsimp only
  refine ⟨first,z,?_⟩
  change 46656*93750 ≤ tally D (anyMiss xs)*140406 ∧ _
  rw [z]
  decide

theorem repetition (w : Alphabet) (h : w ∈ words (List.range 6) 7) : ¬w.Nodup := by
  intro t
  obtain ⟨sub,n⟩ := generated _ _ _ h
  have := t.length_le_of_subset sub
  rw [n,List.length_range] at this
  omega

end C26.Coverage
