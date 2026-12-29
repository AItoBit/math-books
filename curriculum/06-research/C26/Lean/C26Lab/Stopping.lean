import Std

set_option warningAsError true

namespace C26.Stopping

open Std Lean.Grind

/-!
Chapter 45. One shared tape or a fresh test at each step?

All masses in the first experiment are integer weights. The seed can
encode the full training and validation history. Its weight need not be
one and the list can contain repeated seeds. Independence between tests
does not enter the bound for an arbitrary returned candidate.
-/

variable {Ω : Type} {I : Type}

open Classical in
noncomputable def risk (xs : List Ω) (w : Ω → Nat) (e : Ω → Prop) : Nat :=
  (xs.map (fun x => if e x then w x else 0)).sum

theorem sum_empty (xs : List Ω) : (xs.map (fun _ => (0:Nat))).sum = 0 := by
  induction xs <;> simp [*]

theorem full (xs : List Ω) (e : Ω → Prop) (yes : ∀ x ∈ xs, e x) :
    risk xs (fun _ => 1) e = xs.length := by
  induction xs with
  | nil => simp [risk]
  | cons x xs ih =>
    obtain ⟨z,t⟩ := List.forall_mem_cons.mp yes
    specialize ih t
    simp only [risk,List.map_cons,List.sum_cons,z,ite_true,List.length_cons] at ih ⊢
    omega

theorem mono (xs : List Ω) (w : Ω → Nat) (e f : Ω → Prop)
    (h : ∀ x, e x → f x) : risk xs w e ≤ risk xs w f := by
  classical
  induction xs with
  | nil => simp [risk]
  | cons x xs ih =>
    have m : (if e x then w x else 0) ≤
        (if f x then w x else 0) := by
      by_cases he : e x
      · simp [he,h x he]
      · simp [he]
    simp only [risk,List.map_cons,List.sum_cons] at *
    exact Nat.add_le_add m ih

theorem either (xs : List Ω) (w : Ω → Nat) (e f : Ω → Prop) :
    risk xs w (fun x => e x ∨ f x) ≤ risk xs w e + risk xs w f := by
  classical
  induction xs with
  | nil => simp [risk]
  | cons x xs ih =>
    simp only [risk,List.map_cons,List.sum_cons] at *
    by_cases he : e x <;> by_cases hf : f x <;>
      simp only [he,hf,or_false,or_true,ite_true,ite_false] <;> omega

theorem menu (xs : List Ω) (w : Ω → Nat)
    (fail : I → Ω → Prop) (tests : List I) (a : Nat)
    (h : ∀ i ∈ tests, risk xs w (fail i) ≤ a) :
    risk xs w (fun x => ∃ i ∈ tests, fail i x) ≤
      tests.length * a := by
  classical
  induction tests with
  | nil => simp [risk,sum_empty]
  | cons i tests ih =>
    let r := fun x => ∃ j ∈ tests, fail j x
    let p := fun x => ∃ j ∈ i::tests, fail j x
    have inc : ∀ x, p x → (fail i x ∨ r x) := by
      intro x hx
      obtain ⟨j,hj,hbad⟩ := hx
      rcases List.mem_cons.mp hj with eq|mem
      · exact Or.inl (eq ▸ hbad)
      · exact Or.inr ⟨j,mem,hbad⟩
    have e := either xs w (fail i) r
    have sub := mono xs w p (fun x => fail i x ∨ r x) inc
    have left := h i List.mem_cons_self
    have right := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.le_trans (Nat.le_trans sub e) (Nat.add_le_add left right)

theorem selected (xs : List Ω) (w : Ω → Nat) (tests : List I)
    (err report : I → Ω → Nat) (pick : Ω → Option I) (a t : Nat)
    (h : ∀ i ∈ tests, risk xs w (fun x => report i x < err i x) ≤ a)
    (ok : ∀ x i, pick x = some i → i ∈ tests ∧ report i x ≤ t) :
    risk xs w (fun x => ∃ i, pick x = some i ∧ t < err i x) ≤
      tests.length * a := by
  classical
  let miss := fun i x => report i x < err i x
  have sub : ∀ x, (∃ i, pick x = some i ∧ t < err i x) →
      (∃ i ∈ tests, miss i x) := by
    rintro x ⟨i,hp,ht⟩
    exact ⟨i,(ok x i hp).1,Nat.lt_of_le_of_lt (ok x i hp).2 ht⟩
  exact Nat.le_trans (mono xs w _ _ sub) (menu xs w miss tests a h)

/-! A diagonal family attains the entire union bound. -/

theorem diagonal (n : Nat) :
    (∀ i < n, risk (List.range n) (fun _ => 1) (fun x => i=x) = 1) ∧
    risk (List.range n) (fun _ => 1)
      (fun x => ∃ i ∈ List.range n, i=x) = n := by
  classical
  constructor
  · intro i hi
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases ie : i=n
      · subst i
        have z : ∀ x ∈ List.range n, (if n=x then (1:Nat) else 0)=0 := by
          intro x hx
          have lt := List.mem_range.mp hx
          simp [Nat.ne_of_gt lt]
        rw [List.range_succ]
        simp only [risk,List.map_append,List.sum_append,List.map_singleton,
          List.sum_singleton,ite_true]
        rw [List.map_congr_left z]
        simp [sum_empty]
      · rw [List.range_succ]
        specialize ih (by omega)
        simp [risk,List.sum_append,ie] at ih ⊢
        exact ih
  · have e := full (List.range n) (fun x => ∃ i ∈ List.range n, i=x)
      (fun x hx => ⟨x,hx,rfl⟩)
    rw [List.length_range] at e
    exact e

theorem reserve (left : Nat → Nat) (take : Nat → Nat)
    (budget : ∀ t, 2 * take t ≤ left t)
    (step : ∀ t, left (t+1) = left t - take t) (n : Nat) :
    ((List.range n).map take).sum + left n = left 0 ∧
    2^n * left n ≥ left 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have cap := budget n
    have step' := step n
    have rem : left n ≤ 2 * left (n+1) := by omega
    rw [List.range_succ,List.map_append,List.sum_append,
      List.map_singleton,List.sum_singleton,Nat.pow_succ,Nat.mul_assoc]
    exact ⟨by omega,Nat.le_trans ih.2 (Nat.mul_le_mul_left _ rem)⟩

theorem minimum (m : Nat) : 32*10000 ≤ 10^m ↔ 6 ≤ m := by
  constructor
  · intro h
    by_cases hn : 6 ≤ m
    · exact hn
    have e := Nat.pow_le_pow_right (show 0 < 10 by decide)
      (show m ≤ 5 by omega)
    omega
  · intro h
    exact Nat.le_trans (show 32*10000 ≤ 10^6 by decide)
      (Nat.pow_le_pow_right (by decide) h)

theorem certified (t s : Nat) (tr : t ≤ 12) (sp : s ≤ 5) :
    2+t ≤ 7*2 ∧ 2+s ≤ 7 ∧ 2+s ≤ 4*2 ∧ 4*2 < 2+12 ∧ 2+12 = 7*2 ∧ 2+5 = 7 := by
  omega


theorem allowances (xs : List Nat) (a : Nat) (h : ∀ x ∈ xs, x ≤ a) :
    xs.sum ≤ xs.length * a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨p,q⟩ := List.forall_mem_cons.mp h
    rw [List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih q) p

theorem one_step (total spent left take : Nat)
    (balance : spent + left = total) (cap : 2*take ≤ left) :
    spent+take+(left-take) = total ∧ take ≤ left-take := by omega

theorem append (xs ys : List Ω) (w : Ω → Nat) (e : Ω → Prop) :
    risk (xs ++ ys) w e = risk xs w e + risk ys w e := by
  simp [risk,List.sum_append]

/-! Partition a finite tape by the information seen so far. A history
that never reaches the current test has zero miss mass. Multiplying
by a common denominator permits zero-mass histories as well. -/

theorem average (histories : List (List Ω)) (w : Ω → Nat) (miss : Ω → Prop)
    (den num : Nat)
    (conditional : ∀ xs ∈ histories, den * risk xs w miss ≤ num * (xs.map w).sum) :
    den * risk histories.flatten w miss ≤ num * (histories.flatten.map w).sum := by
  induction histories with
  | nil => simp [risk]
  | cons xs rest ih =>
    obtain ⟨h,r⟩ := List.forall_mem_cons.mp conditional
    rw [List.flatten_cons,append,List.map_append,List.sum_append,
      Nat.mul_add,Nat.mul_add]
    exact Nat.add_le_add h (ih r)

theorem union (xs : List Ω) (w : Ω → Nat)
    (miss : I → Ω → Prop) (tests : List I) (take : I → Nat)
    (cap : ∀ i ∈ tests, risk xs w (miss i) ≤ take i) :
    risk xs w (fun x => ∃ i ∈ tests, miss i x) ≤ (tests.map take).sum := by
  induction tests with
  | nil => simp [risk,sum_empty]
  | cons i tests ih =>
    have sub : ∀ x, (∃ j ∈ i::tests, miss j x) →
        (miss i x ∨ ∃ j ∈ tests, miss j x) := by
      rintro x ⟨j,hj,p⟩
      rcases List.mem_cons.mp hj with h|h
      · exact Or.inl (h ▸ p)
      · exact Or.inr ⟨j,h,p⟩
    obtain ⟨h,r⟩ := List.forall_mem_cons.mp cap
    rw [List.map_cons,List.sum_cons]
    exact Nat.le_trans (mono xs w _ _ sub)
      (Nat.le_trans (either xs w _ _) (Nat.add_le_add h (ih r)))

theorem adaptive (xs : List Ω) (w : Ω → Nat)
    (miss : Nat → Ω → Prop) (take left : Nat → Nat)
    (budget : ∀ t, 2 * take t ≤ left t)
    (step : ∀ t, left (t+1) = left t - take t)
    (histories : Nat → List (List Ω))
    (partition : ∀ t, (histories t).flatten = xs)
    (conditional : ∀ t, ∀ ys ∈ histories t,
      (xs.map w).sum * risk ys w (miss t) ≤ take t * (ys.map w).sum)
    (positive : 0 < (xs.map w).sum) (n : Nat) :
    risk xs w (fun x => ∃ i ∈ List.range n, miss i x) + left n ≤ left 0 := by
  have h (i : Nat) (_ : i ∈ List.range n) : risk xs w (miss i) ≤ take i := by
    have p := average _ _ _ _ _ (conditional i)
    rw [partition i,Nat.mul_comm (take i)] at p
    exact Nat.le_of_mul_le_mul_left p positive
  have u := union xs w miss (List.range n) take h
  exact Nat.le_trans (Nat.add_le_add_right u (left n))
    (Nat.le_of_eq (reserve left take budget step n).1)

def report (i x : Nat) : Nat := if i = x then 0 else 1

theorem unique_acceptance (n : Nat) :
    (∀ i < n, risk (List.range n) (fun _ => 1) (fun x => report i x < 1) = 1) ∧
    (∀ x ∈ List.range n, x ∈ List.range n ∧ report x x ≤ 0 ∧
      ∀ i ∈ List.range n, report i x ≤ 0 → i = x) ∧
    risk (List.range n) (fun _ => 1)
      (fun x => ∃ i ∈ List.range n, report i x ≤ 0 ∧ 0 < (1:Nat)) = n := by
  have eq (i : Nat) : (fun x => report i x < 1) = (fun x => i=x) := by
    funext x
    apply propext
    unfold report
    split <;> omega
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [eq]
    exact (diagonal n).1 i hi
  · intro x hx
    refine ⟨hx,by simp [report],?_⟩
    intro i _ p
    unfold report at p
    split at p <;> omega
  · rw [full]
    · exact List.length_range
    · intro x hx
      exact ⟨x,hx,by simp [report],by decide⟩

end C26.Stopping
