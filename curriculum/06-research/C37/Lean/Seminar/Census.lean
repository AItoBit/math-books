import C37

set_option warningAsError true

set_option maxRecDepth 4096

namespace C37.Census

/-!
# The finite experiment in Chapter 66

Index the gains by 0,...,16, with index i denoting (i−8)/8.
Index the coins by 0,...,16, with index k denoting k/16.
Loss units are 1/128. The truncated differences below use Nat subtraction.
-/

def bands : List (Nat × Nat) :=
  (List.range 17).flatMap fun j => (List.range (j+1)).map fun i => (i,j)

def coins : List Nat := List.range 17

def down (b : Nat × Nat) := 8-b.1
def up (b : Nat × Nat) := b.2-8
def score (b : Nat × Nat) (k : Nat) :=
  max (down b * k) (up b * (16-k))

def crosses (b : Nat × Nat) : Bool := decide (b.1 < 8 ∧ 8 < b.2)

def exactAt (b : Nat × Nat) (k : Nat) : Bool :=
  decide ((down b + up b)*score b k = 16*down b*up b)

def best (b : Nat × Nat) :=
  coins.foldl (fun v k => min v (score b k)) (score b 0)

def ties (b : Nat × Nat) : Bool :=
  decide (1 < (coins.filter fun k => score b k == best b).length)

def excess (b : Nat × Nat) :=
  (down b + up b)*best b - 16*down b*up b

theorem indices (i j : Nat) :
    (i,j) ∈ bands ↔ i ≤ j ∧ j ≤ 16 := by
  simp only [bands,List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨a,ha,b,hb,rfl,rfl⟩
    omega
  · intro h
    exact ⟨j, by omega, i, by omega, rfl, rfl⟩

theorem no_duplicates : bands.Nodup := by decide

theorem coin_indices (k : Nat) : k ∈ coins ↔ k ≤ 16 := by
  simp [coins]
  omega

theorem coin_distinct : coins.Nodup := List.nodup_range

theorem intervals : bands.length = 153 ∧ coins.length = 17 ∧
    bands.length * coins.length = 2601 := by decide

theorem world_tests :
    ((bands.map fun b => (b.2+1-b.1)*coins.length).sum) = 16473 := by decide

theorem crossing : (bands.filter crosses).length = 64 := by decide

theorem attainable :
    (bands.filter fun b => crosses b && coins.any (exactAt b)).length = 16 := by
  decide

theorem strict :
    (bands.filter fun b => crosses b && !(coins.any (exactAt b))).length = 48 := by
  decide

theorem both_pure :
    (bands.filter fun b => !exactAt b 0 && !exactAt b 16).length = 64 := by
  decide

theorem matches_total :
    (bands.map fun b => (coins.filter (exactAt b)).length).sum = 121 := by
  decide

theorem tied : bands.filter ties = [(8,8)] := by decide

theorem largest :
    (bands.all fun b => decide (15 * excess b ≤ 49 * (down b + up b))) = true ∧
    best (0,15) = 63 ∧ excess (0,15) = 49 ∧ down (0,15) + up (0,15) = 15 := by
  decide

/-!
The score unit is one part in 128. A negative bill can be clipped
because the other bill is then nonnegative. This lemma handles arbitrary
rational endpoints, including a singleton at zero.
-/
theorem units (l u d v k e : Rat)
    (ordered : l ≤ u) (kl : 0 ≤ k) (kh : k ≤ 16)
    (left : d = if l ≤ 0 then -8*l else 0)
    (right : v = if 0 ≤ u then 8*u else 0) :
    OffCert l u (k/16) (e/128) ↔ d*k ≤ e ∧ v*(16-k) ≤ e := by
  rw [offTests l u _ _ ordered (by grind) (by grind)]
  have clear (x : Rat) : x ≤ e/128 ↔ x*128 ≤ e := by
    have h : e/128*128 = e := Rat.div_mul_cancel (by decide)
    exact ⟨fun a => h ▸ Rat.mul_le_mul_of_nonneg_right a (by decide : (0:Rat) ≤ 128),
      fun a => Rat.le_of_mul_le_mul_right (by rw [h]; exact a) (by decide : (0:Rat) < 128)⟩
  rw [clear,clear, show -(k/16)*l*128 = 8*(-l*k) by grind,
    show (1-k/16)*u*128 = 8*(u*(16-k)) by grind]
  have non : 0 ≤ 16-k := by grind
  by_cases a : l ≤ 0
  · have p := Rat.mul_nonneg (show 0 ≤ -l by grind) kl
    by_cases c : 0 ≤ u
    · rw [ite_eq_left a] at left
      rw [ite_eq_left c] at right
      rw [left,right,show -8*l*k=8*(-l*k) by grind,show 8*u*(16-k)=8*(u*(16-k)) by grind]
    · have q := Rat.mul_nonneg (show 0 ≤ -u by grind) non
      rw [ite_eq_left a] at left
      rw [ite_eq_right c] at right
      rw [left,right,show -8*l*k=8*(-l*k) by grind]
      have z : -u*(16-k) = -(u*(16-k)) := by grind
      grind
  · have c : 0 ≤ u := by grind
    have p := Rat.mul_nonneg (show 0 ≤ l by grind) kl
    have q := Rat.mul_nonneg c non
    rw [ite_eq_right a] at left
    rw [ite_eq_left c] at right
    rw [left,right,show 8*u*(16-k)=8*(u*(16-k)) by grind]
    have z : -l*k = -(l*k) := by grind
    grind

theorem scaled_price (d u : Rat) (pos : 0 < d+u) :
    (d+u)*(128*offPrice (d/8) (u/8)) = 16*d*u := by
  have t := (offBalance (d/8) (u/8) (by grind)).2
  grind

theorem scan (b : Nat × Nat) (xs : List Nat) (v : Nat) :
    let z := xs.foldl (fun w k => min w (score b k)) v
    z ≤ v ∧ (∀ i ∈ xs, z ≤ score b i) ∧
      (z = v ∨ ∃ i ∈ xs, z = score b i) := by
  induction xs generalizing v with
  | nil => simp
  | cons k ks ih =>
    simp only [List.foldl_cons,List.mem_cons]
    obtain ⟨h,hi,hz⟩ := ih (min v (score b k))
    refine ⟨Nat.le_trans h (Nat.min_le_left _ _), ?_, ?_⟩
    · rintro i (rfl|m)
      · exact Nat.le_trans h (Nat.min_le_right _ _)
      · exact hi i m
    · rcases hz with e|⟨i,m,e⟩
      · by_cases t : v ≤ score b k
        · exact Or.inl (e.trans (Nat.min_eq_left t))
        · exact Or.inr ⟨k,Or.inl rfl,e.trans (Nat.min_eq_right (by omega))⟩
      · exact Or.inr ⟨i,Or.inr m,e⟩

theorem best_spec (b : Nat × Nat) :
    (∀ k ≤ 16, best b ≤ score b k) ∧
    ∃ k ≤ 16, best b = score b k := by
  obtain ⟨_,f,e⟩ := scan b coins (score b 0)
  refine ⟨fun k hk => f k ((coin_indices k).mpr hk),?_⟩
  rcases e with z|⟨k,hk,z⟩
  · exact ⟨0,by decide,z⟩
  · exact ⟨k,(coin_indices _).mp hk,z⟩

/-- Every integer score is bounded below by the unrestricted
benchmark after clearing the denominator. -/
theorem lower (b : Nat × Nat) (k : Nat) (hk : k ≤ 16) :
    16*down b*up b ≤ (down b + up b)*score b k := by
  have a := Nat.mul_le_mul_left (up b)
    (Nat.le_max_left (down b*k) (up b*(16-k)))
  have c := Nat.mul_le_mul_left (down b)
    (Nat.le_max_right (down b*k) (up b*(16-k)))
  have d := Nat.sub_add_cancel hk
  have f := congrArg (fun z => down b*up b*z) d
  unfold score
  grind

theorem gap_bound (b : Nat × Nat) (h : b ∈ bands) :
    15*((down b + up b)*best b) ≤
      15*(16*down b*up b) + 49*(down b+up b) := by
  have t := List.all_eq_true.mp largest.1 b h
  have x : 15 * excess b ≤ 49 * (down b + up b) := of_decide_eq_true t
  unfold excess at x
  omega

theorem excess_price :
    (63:Rat)/128 - 7/15 = 49/1920 := by grind

end C37.Census
