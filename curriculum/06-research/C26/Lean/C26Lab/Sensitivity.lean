import C26Lab.Leverage
import C26Lab.Design
import C26Lab.Tilt

set_option warningAsError true

namespace C26.Sensitivity

open Std Lean.Grind C26.Fit

attribute [local instance] Semiring.natCast

/-!
# Chapter 16. Coordinates that cannot be dropped

The coordinate test has a sharp constant in every finite dimension.
We work with an actual matrix with orthonormal columns. A vector in
its range has coordinates x in that basis. Measuring in row i costs at
most the squared length of row i times the energy in x. Equality has
an explicit witness and lets us compare nested ranges without invoking
a supremum. The deletion test uses the same witness.
-/

variable {K : Type} [Field K] {n d r : Nat} {I : Type}

theorem plane (a b x y : K) :
    (a*x+b*y)^2 + (a*y-b*x)^2 = (a^2+b^2)*(x^2+y^2) := by
  grind

theorem determinant (t a b : K) :
    (t-a^2)*(t-b^2) - (a*b)^2 = t*(t-a^2-b^2) := by
  grind

theorem const_sum (xs : List I) (a : K) :
    total xs (fun _ => a) = (xs.length:K)*a := by
  induction xs with
  | nil => simp only [total, List.length_nil, Semiring.natCast_zero, Semiring.zero_mul]
  | cons x xs ih =>
    rw [total,ih,List.length_cons,Semiring.natCast_succ]
    grind

def axis (i : Fin n) : Vec K n :=
  fun j => if i = j then 1 else 0

theorem pick (xs : List (Fin n)) (h : xs.Nodup)
    (i : Fin n) (x : Vec K n) :
    total xs (fun j => axis i j * x j) = if i ∈ xs then x i else 0 := by
  induction xs with
  | nil => simp [total]
  | cons j xs ih =>
    obtain ⟨hj,hx⟩ := List.nodup_cons.mp h
    rw [total,ih hx]
    by_cases e : i = j
    · subst j
      simp [axis,hj,Semiring.one_mul,Semiring.add_zero]
    · simp only [axis, List.mem_cons,ite_eq_right e,Semiring.zero_mul]
      grind

theorem read_axis (i : Fin n) (x : Vec K n) :
    dot (axis i) x = x i := by
  rw [dot,pick _ (List.nodup_finRange _)]
  simp [List.mem_finRange]

theorem axis_sq (K : Type) [Field K] (i : Fin n) :
    sq (axis (K := K) i) = 1 := by
  rw [sq,read_axis]
  simp [axis]

theorem axis_image (U : Mat K n r) (i : Fin n) :
    mv (tr U) (axis i) = U i := by
  funext j
  rw [mv,dot_swap,read_axis]
  rfl

theorem diagonal (U : Mat K n r) (i : Fin n) :
    mv U (mv (tr U) (axis i)) i = sq (U i) := by
  rw [axis_image]
  rfl

theorem diagonal_sum (U : Mat K n r) (h : Orthonormal U) :
    total (List.finRange n) (fun i => sq (U i)) = (r:K) := by
  have col (j : Fin r) : sq (tr U j) = 1 := by
    have e : mv U (axis j) = tr U j := axis_image (tr U) j
    rw [← e,sq,isometry U h]
    exact axis_sq K j
  have a := exchange (List.finRange n) (List.finRange r)
    (fun i j => U i j * U i j)
  change _ = total (List.finRange r) (fun j => sq (tr U j)) at a
  rw [show (fun j => sq (tr U j)) = (fun _ => 1) from funext col,
      const_sum, List.length_finRange,Semiring.mul_one] at a
  exact a

section Order

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem cauchy (u x : Vec K r) : (dot u x)^2 ≤ sq u * sq x := by
  by_cases h : sq u = 0
  · have z := (sq_zero _).mp h
    rw [h,z,dot_swap,dot_zero]
    grind
  have pos : 0 < sq u := by have := sq_nonneg u; grind
  have a := sq_nonneg (mix (-(dot u x)) (sq u) u x)
  rw [Leverage.combination] at a
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left pos).mp
  grind

theorem visible (U : Mat K n r) (h : Orthonormal U)
    (i : Fin n) (x : Vec K r) :
    (mv U x i)^2 ≤ sq (U i) * sq (mv U x) := by
  rw [show sq (mv U x) = sq x from isometry U h x x]
  exact cauchy (U i) x

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem witness (U : Mat K n r) (h : Orthonormal U) (i : Fin n) :
    mv U (U i) i = sq (U i) ∧ sq (mv U (U i)) = sq (U i) :=
  ⟨rfl,isometry U h _ _⟩

theorem cap (U : Mat K n r) (h : Orthonormal U) (i : Fin n) :
    sq (sub (axis i) (mv U (U i))) = 1-sq (U i) ∧
    0 ≤ sq (U i) ∧ sq (U i) ≤ 1 := by
  obtain ⟨a,b⟩ := witness U h i
  have e := sq_nonneg (sub (axis i) (mv U (U i)))
  rw [expand,axis_sq,read_axis,a,b] at e ⊢
  have := sq_nonneg (U i)
  grind

theorem nested (U : Mat K n r) (V : Mat K n d)
    (hu : Orthonormal U) (hv : Orthonormal V)
    (inc : ∀ x, ∃ y, mv U x = mv V y) (i : Fin n) :
    sq (U i) ≤ sq (V i) := by
  obtain ⟨y,hy⟩ := inc (U i)
  have a := visible V hv i y
  rw [← hy,(witness U hu i).1,(witness U hu i).2] at a
  by_cases h : sq (U i) = 0
  · rw [h]; exact sq_nonneg _
  have p : 0 < sq (U i) := by have := sq_nonneg (U i); grind
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right p).mp
  grind

theorem optimal (U : Mat K n r) (h : Orthonormal U)
    (i : Fin n) (M : K) (p : 0 ≤ M) :
    (∀ x, (mv U x i)^2 ≤ M*sq (mv U x)) ↔ sq (U i) ≤ M := by
  constructor
  · intro a
    have e := a (U i)
    rw [(witness U h i).1,(witness U h i).2] at e
    by_cases z : sq (U i) = 0
    · rw [z]; exact p
    have q : 0 < sq (U i) := by have := sq_nonneg (U i); grind
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right q).mp
    grind
  · intro e x
    have a := visible U h i x
    have b := OrderedRing.mul_le_mul_of_nonneg_right e (sq_nonneg (mv U x))
    exact Std.le_trans a b

/-- U and V represent the ranges of A and A composed with T.
Surjectivity suffices for invariance, so T need not be square. -/
theorem units {k m : Nat} (A : Mat K n d) (U : Mat K n r)
    (V : Mat K n k) (T : Mat K d m) (onto : Onto T)
    (hu : Orthonormal U) (hv : Orthonormal V)
    (ru : ∀ y, (∃ x, mv U x = y) ↔ ∃ z, mv A z = y)
    (rv : ∀ y, (∃ x, mv V x = y) ↔ ∃ z, mv A (mv T z) = y)
    (i : Fin n) : sq (U i) = sq (V i) := by
  have uv (x : Vec K r) : ∃ z, mv U x = mv V z := by
    obtain ⟨a,e⟩ := (ru _).mp ⟨x,rfl⟩
    obtain ⟨b,eq⟩ := onto a
    obtain ⟨z,hz⟩ := (rv (mv U x)).mpr ⟨b,by rw [eq,e]⟩
    exact ⟨z,hz.symm⟩
  have vu (x : Vec K k) : ∃ z, mv V x = mv U z := by
    obtain ⟨b,e⟩ := (rv _).mp ⟨x,rfl⟩
    obtain ⟨z,hz⟩ := (ru (mv V x)).mpr ⟨mv T b,e⟩
    exact ⟨z,hz.symm⟩
  have a := nested U V hu hv uv i
  have b := nested V U hv hu vu i
  grind

/-- A coefficient is hidden if its prediction vanishes away from row i.
Since the columns are orthonormal, a coefficient of positive energy
represents a nonzero prediction before deletion. -/
def Drops (U : Mat K n r) (i : Fin n) :=
  ∃ x, 0 < sq x ∧ ∀ j, j ≠ i → mv U x j = 0

theorem drops_iff (U : Mat K n r) (h : Orthonormal U) (i : Fin n) :
    Drops U i ↔ sq (U i) = 1 := by
  constructor
  · rintro ⟨x,hx,off⟩
    have a := visible U h i x
    have e : sq (mv U x) = (mv U x i)^2 := by
      have q : (fun j => mv U x j * mv U x j) =
          (fun j => axis i j * ((mv U x i)^2)) := by
        funext j
        by_cases eq : i = j
        · subst j; simp only [axis,ite_true]; grind
        · rw [off j (Ne.symm eq),axis,ite_eq_right eq]
          grind
      rw [sq,dot,q]
      exact read_axis _ (fun _ => (mv U x i)^2)
    rw [← e] at a
    have pos : 0 < sq (mv U x) := by
      rw [sq,isometry U h]
      exact hx
    have b := (cap U h i).2.2
    have c : 1 ≤ sq (U i) := by
      apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right pos).mp
      grind
    grind
  · intro e
    have b := (cap U h i).1
    have z : axis i = mv U (U i) := (sq_sub_zero _ _).mp (by grind)
    refine ⟨U i,by grind,?_⟩
    intro j hj
    rw [← z,axis,ite_eq_right (Ne.symm hj)]

/-!
## A change of units

For the two-region design use the fitted scalar a*x in the first
position and y at each of m identical ordinary positions. We can
prove the two leverage values without taking square roots or choosing
an orthogonal factorization. The two tests (1,0) and (0,1) witness the
optimality of the bounds.
-/

def energy (m a x y : K) := (a*x)^2 + m*y^2

theorem regions (m a : K) (hm : 0 < m) (ha : a ≠ 0) :
    (∀ x y, (a*x)^2 ≤ energy m a x y ∧
      y^2 ≤ (1/m)*energy m a x y) ∧
    0 < energy m a 1 0 ∧ (a*1)^2 = energy m a 1 0 ∧
    0 < energy m a 0 1 ∧ 1 = (1/m)*energy m a 0 1 ∧
    1 + m*(1/m) = 2 := by
  have e := Field.div_mul_cancel (x := (1:K)) (y := m) (by grind)
  have p : 0 < a^2 := by
    have := OrderedRing.sq_nonneg (a := a)
    have z := square_zero a
    grind
  unfold energy
  refine ⟨?_,by grind,by grind,by grind,by grind,by grind⟩
  intro x y
  have z := OrderedRing.mul_nonneg (Std.le_of_lt hm)
    (OrderedRing.sq_nonneg (a := y))
  have := OrderedRing.sq_nonneg (a := a*x)
  constructor
  · grind
  · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left hm).mp
    rw [← Semiring.mul_assoc m (1/m),CommSemiring.mul_comm m (1/m),e]
    grind

theorem rare (K : Type) [Field K] [LE K] [LT K]
    [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] :
    let a : K := 1/100
    a^2/(a^2+1000) = 1/10000001 ∧
    1/(1+1000*(1/1000:K)) = 1/2 ∧
    5000000 * (a^2/(a^2+1000)) < 1/2 := by
  dsimp only
  grind

theorem removed (a b c t : K) (h : a+b+c = 2*t) (hc : c ≤ t) :
    t ≤ a+b := by grind

/-- Two copies of the first coordinate and one copy of the second.
Each of the first two has optimal score exactly one half. Testing
the coefficient (0,1) shows that the pair is blind to a unit input.
There is no need to choose a square root of two in the scalar field. -/
theorem repeated (K : Type) [Field K] [LE K] [LT K]
    [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] :
    (∀ x y : K, x^2 ≤ (1/2)*(x^2+x^2+y^2) ∧ y^2 ≤ x^2+x^2+y^2) ∧
    ((1:K)^2 = (1/2)*(1^2+1^2+0^2)) ∧
    ((1:K)/2+1/2+1 = 2) ∧
    (∃ x y : K, x^2+x^2+y^2 = 1 ∧ (x,x,y) = (0,0,1)) := by
  refine ⟨?_,by grind,by grind,0,1,by grind⟩
  intro x y
  have := OrderedRing.sq_nonneg (a := x)
  have := OrderedRing.sq_nonneg (a := y)
  grind

end Order

/-!
# Chapter 17. Uniform samples as lists

Sampling with replacement uses words, so a repeated row has its own
place in the history. Without replacement we use the increasing tickets
of Chapter 1. It is crucial to count histories in the correct space.
-/

section Bounds

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem contribution (N h s b t : K) (hs : 0 < s) (ht : 0 < t) :
    (N/s)*(h/t) ≤ b/t ↔ N*h ≤ s*b := by
  have p := Field.div_mul_cancel (x := h) (y := t) (by grind)
  have q := Field.div_mul_cancel (x := b) (y := t) (by grind)
  have u := Field.div_mul_cancel (x := N) (y := s) (by grind)
  rw [← Field.IsOrdered.mul_le_mul_iff_of_pos_right ht,
    Semiring.mul_assoc, p, q, ← Field.IsOrdered.mul_le_mul_iff_of_pos_left hs,
    ← Semiring.mul_assoc, CommSemiring.mul_comm s (N/s),u]

theorem coherence (U : Mat K n r) (h : Orthonormal U)
    (i : Fin n) (top : ∀ j, sq (U j) ≤ sq (U i)) :
    (r:K) ≤ (n:K)*sq (U i) ∧ (n:K)*sq (U i) ≤ (n:K) := by
  have a := Leverage.totalLe (List.finRange n) (fun j => sq (U j))
    (fun _ => sq (U i)) (fun j _ => top j)
  rw [diagonal_sum U h,const_sum,List.length_finRange] at a
  have b := OrderedRing.mul_le_mul_of_nonneg_left
    (cap U h i).2.2 (OrderedRing.natCast_nonneg (R := K) (a := n))
  exact ⟨a,by grind⟩

theorem uniform (v : Vec K n) (s : K) (hn : 0 < (n:K)) (hs : 0 < s) :
    s * total (List.finRange n)
      (fun j => (1/(n:K))*(((n:K)/s)*(v j)^2)) = sq v := by
  rw [← total_scale]
  unfold sq dot
  congr 1
  funext j
  have a := Field.div_mul_cancel (x := (n:K)) (y := s) (by grind)
  have b := Field.div_mul_cancel (x := (1:K)) (y := (n:K)) (by grind)
  rw [show s * (1/(n:K) * ((n:K)/s*(v j)^2)) =
      (1/(n:K) * (((n:K)/s)*s)) * (v j)^2 by grind, a, b]
  grind

theorem rotation (c : K) :
    (∀ a b : K, (c*(a+b))^2+(c*(a-b))^2 = a^2+b^2) ↔
      2*c^2 = 1 := by
  constructor
  · intro h
    have := h 1 0
    grind
  · intro h a b
    rw [show (c*(a+b))^2+(c*(a-b))^2 = (2*c^2)*(a^2+b^2) by grind,h]
    grind

theorem concentrates (c : K) (e : 2*c^2 = 1) :
    (c*(1+1))^2 = 2 ∧ c*(1-1) = 0 ∧
      ∀ a b : K, c*(c*(a+b)+c*(a-b)) = a ∧
        c*(c*(a+b)-c*(a-b)) = b := by
  refine ⟨by grind,by grind,?_⟩
  intro a b
  rw [show c*(c*(a+b)+c*(a-b)) = 2*c^2*a by grind,
      show c*(c*(a+b)-c*(a-b)) = 2*c^2*b by grind,e]
  grind

end Bounds

def words (xs : List I) : Nat → List (List I)
  | 0 => [[]]
  | s+1 => xs.flatMap (fun i => (words xs s).map (i::·))

theorem unique_words (xs : List I) (hx : xs.Nodup) (s : Nat) :
    (words xs s).Nodup := by
  induction s with
  | zero => simp [words]
  | succ s ih =>
    unfold List.Nodup
    rw [words,List.pairwise_flatMap]
    constructor
    · intro i _
      rw [List.pairwise_map]
      exact ih.imp (fun {_ _} h e => h (List.cons.inj e).2)
    · apply List.Pairwise.imp _ hx
      intro i j h w hw z hz eq
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hw
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz
      exact h (List.cons.inj eq).1

theorem precisely (xs ys : List I) (s : Nat) :
    ys ∈ words xs s ↔ ys.length = s ∧ ∀ i ∈ ys, i ∈ xs := by
  induction s generalizing ys with
  | zero => simp [words]; grind
  | succ s ih =>
    cases ys with
    | nil => simp [words]
    | cons i ys =>
      simp only [words,List.mem_flatMap,List.mem_map,ih,List.forall_mem_cons,
        List.cons.injEq,List.length_cons,Nat.succ.injEq]
      grind

theorem prefixed_count (xs : List I) (ts : List (List I)) :
    (xs.flatMap (fun i => ts.map (i::·))).length = xs.length*ts.length := by
  induction xs <;> simp [*, List.flatMap_cons,Nat.succ_mul,Nat.add_comm]

theorem word_count (xs : List I) (s : Nat) :
    (words xs s).length = xs.length^s := by
  induction s with
  | zero => simp [words]
  | succ s ih =>
    rw [words,prefixed_count,ih,Nat.pow_succ,Nat.mul_comm]

theorem allowed_heads (xs : List I) (ts : List (List I)) (p : I → Bool) :
    ((xs.flatMap (fun i => ts.map (i::·))).filter (fun ys => ys.all p)) =
      (xs.filter p).flatMap (fun i => (ts.filter (fun ys => ys.all p)).map (i::·)) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    cases hp : p i <;>
      simp [List.flatMap_cons,List.filter_append,ih,List.filter_map,
        Function.comp_def,hp]

theorem allowed_words (xs : List I) (s : Nat) (p : I → Bool) :
    ((words xs s).filter (fun ys => ys.all p)) = words (xs.filter p) s := by
  induction s with
  | zero => simp [words]
  | succ s ih => rw [words,allowed_heads,ih,words]

def failed (p : I → Bool) (ys : List I) :=
  ys.all p || ys.all (fun i => !(p i))

/-- A sampled design has just two row types. The rows test a*x or y.
A nonzero coefficient pair vanishes in the sample exactly when every
draw belongs to a single region. The scale a can be arbitrarily small. -/
theorem rank_test (p : I → Bool) (ys : List I) (a : K) (ha : a ≠ 0) :
    failed p ys = true ↔
      ∃ x y : K, (x ≠ 0 ∨ y ≠ 0) ∧ ∀ i ∈ ys, (if p i then a*x else y) = 0 := by
  unfold failed
  rw [Bool.or_eq_true,List.all_eq_true,List.all_eq_true]
  constructor
  · rintro (h | h)
    · refine ⟨0,1,Or.inr (by grind),fun i hi => ?_⟩
      simp [h i hi,Semiring.mul_zero]
    · refine ⟨1,0,Or.inl (by grind),fun i hi => ?_⟩
      have e : p i = false := by simpa using h i hi
      simp [e]
  · rintro ⟨x,y,hx,h⟩
    rcases hx with hx | hy
    · right
      intro i hi
      have e := h i hi
      have := Field.mul_inv_cancel ha
      cases hp : p i <;> simp [hp] at e ⊢
      grind
    · left
      intro i hi
      have e := h i hi
      cases hp : p i <;> simp [hp] at e ⊢
      contradiction

theorem failure_split (ts : List (List I)) (p : I → Bool)
    (hn : ∀ ys ∈ ts, ys ≠ []) :
    (ts.filter (failed p)).length =
      (ts.filter (fun ys => ys.all p)).length +
      (ts.filter (fun ys => ys.all (fun i => !(p i)))).length := by
  induction ts with
  | nil => rfl
  | cons ys ts ih =>
    obtain ⟨ne,ok⟩ := List.forall_mem_cons.mp hn
    have one : ¬ (ys.all p = true ∧ ys.all (fun i => !(p i)) = true) := by
      cases ys with
      | nil => contradiction
      | cons i ys => cases hp : p i <;> simp [hp]
    have k := ih ok
    cases a : ys.all p <;> cases b : ys.all (fun i => !(p i)) <;>
      simp only [List.filter_cons,failed,a,b] at * <;> grind

theorem failures (xs : List I) (s : Nat) (pos : 0 < s) (p : I → Bool)
    (isolated : (xs.filter p).length = 1)
    (others : (xs.filter (fun i => !(p i))).length = n) :
    ((words xs s).filter (failed p)).length = n^s + 1 := by
  have nonempty (ys : List I) (hy : ys ∈ words xs s) : ys ≠ [] := by
    intro e
    have := ((precisely _ _ _).mp hy).1
    subst ys
    simp at this
    omega
  rw [failure_split _ p nonempty, allowed_words, allowed_words,word_count,
      word_count, isolated,others,Nat.one_pow,Nat.add_comm]

theorem cutoff (s : Nat) :
    10*(3^s+1) ≤ 4^s ↔ 9 ≤ s := by
  have step (k : Nat) (h : 10*(3^k+1) ≤ 4^k) :
      10*(3^(k+1)+1) ≤ 4^(k+1) := by
    rw [Nat.pow_succ,Nat.pow_succ]
    omega
  have extend (a b : Nat) (h : a ≤ b) (e : 10*(3^a+1) ≤ 4^a) :
      10*(3^b+1) ≤ 4^b := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    clear h
    induction t with
    | zero => exact e
    | succ t ih => exact step _ ih
  constructor
  · intro h
    by_cases a : s ≤ 8
    · have := extend s 8 a h
      have : ¬ 10*(3^8+1) ≤ 4^8 := by decide
      contradiction
    · omega
  · intro h
    exact extend 9 s h (by decide)

theorem four_rows (s : Nat) (pos : 0 < s) :
    let ts := words [0,1,2,3] s
    (ts.filter (failed (fun i => i == 0))).length = 3^s+1 ∧ ts.length = 4^s ∧
    (10*(ts.filter (failed (fun i => i == 0))).length ≤ ts.length ↔ 9 ≤ s) := by
  dsimp only
  rw [failures _ s pos (fun i => i == 0) rfl (n := 3) rfl,word_count]
  exact ⟨rfl,rfl, cutoff s⟩

section Tickets

open Design

theorem singleton (n : Nat) : bin n 1 = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [bin,bin,ih]
    omega

/-- Count tickets carrying a marked position in two ways.
Pascal's recursion is enough, even if k exceeds the population. -/
theorem incidence (n k : Nat) :
    (n+1)*bin n k = (k+1)*bin (n+1) (k+1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => simp [bin]
  | succ n ih =>
    cases k with
    | zero => rw [bin,singleton]; omega
    | succ k =>
      have a := ih k
      have b := ih (k+1)
      have c : (n+1) * bin (n+1) (k+1) =
          (k+1)*bin (n+1) (k+1) + (k+2)*bin (n+1) (k+2) := by
        rw [← a,← b,← Nat.mul_add,bin]
      rw [show bin (n+2) (k+2) = bin (n+1) (k+1) + bin (n+1) (k+2) by rfl,
        Nat.succ_mul, Nat.mul_add, Nat.succ_mul (k+1) (bin (n+1) (k+1)),c]
      exact Nat.add_right_comm _ _ _

theorem tickets_present (xs : List Nat) (s : Nat) (small : s ≤ xs.length) :
    0 < (tickets xs s).length := by
  have e : xs.take s ∈ tickets xs s :=
    (ticket_iff _ _ _).mpr ⟨List.take_sublist _ _,List.length_take_of_le small⟩
  exact List.length_pos_of_mem e

theorem includes (xs : List Nat) (hx : xs.Nodup)
    (j s : Nat) (hj : j ∈ xs) :
    xs.length * visits j (tickets xs s) = s * (tickets xs s).length := by
  cases s with
  | zero =>
    have e : tickets xs 0 = [[]] := by cases xs <;> rfl
    simp [e,visits]
  | succ k =>
    rw [visit_count _ _ _ hx hj,ticket_count]
    cases xs with
    | nil => contradiction
    | cons i xs =>
      simp only [List.length_cons,Nat.add_sub_cancel]
      exact incidence _ _

def misses (j : Nat) (ts : List (List Nat)) :=
  (ts.filter (fun ys => decide (j ∉ ys))).length

theorem complement (j : Nat) (ts : List (List Nat)) :
    misses j ts + visits j ts = ts.length := by
  unfold misses visits
  induction ts with
  | nil => rfl
  | cons ys ts ih =>
    by_cases h : j ∈ ys <;> simp [h] at * <;> omega

theorem missed (xs : List Nat) (hx : xs.Nodup)
    (j s : Nat) (hj : j ∈ xs) (_small : s ≤ xs.length) :
    xs.length * misses j (tickets xs s) =
      (xs.length-s) * (tickets xs s).length := by
  have e := congrArg (xs.length * ·) (complement j (tickets xs s))
  rw [Nat.mul_add,includes _ hx _ _ hj] at e
  rw [Nat.sub_mul]
  omega

theorem without (xs : List Nat) (hx : xs.Nodup)
    (j s : Nat) (hj : j ∈ xs) (small : s ≤ xs.length) :
    20*misses j (tickets xs s) ≤ (tickets xs s).length ↔
      19*xs.length ≤ 20*s := by
  have h := tickets_present xs s small
  have p := List.length_pos_of_mem hj
  rw [← Nat.mul_le_mul_left_iff p,
    Nat.mul_left_comm xs.length 20,missed _ hx _ _ hj small,
    ← Nat.mul_assoc, Nat.mul_le_mul_right_iff h]
  omega

end Tickets

/-!
## One missed row under replacement

The real exponential is supplied through the same laws as in Chapter
10. Tangent bounds at opposite arguments compare the two exponents.
A second use of the tangent at half the argument gives strictness
when the radius is nonzero. This avoids invoking a definite integral.
-/

section MissRisk
open Tilt

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
variable (E : Exponential K)

theorem strict_tangent (x : K) (hx : x ≠ 0) : 1+x < E.val x := by
  by_cases l : 0 < 1+x
  · have h := E.tangent (x/2)
    have left := OrderedRing.mul_le_mul_of_nonneg_left h
      (show 0 ≤ 1+x/2 by grind)
    have right := OrderedRing.mul_le_mul_of_nonneg_right h
      (Std.le_of_lt (E.positive (x/2)))
    have q : 0 < x^2 := by
      have := OrderedRing.sq_nonneg (a := x)
      have z := square_zero x
      grind
    have e := E.add (x/2) (x/2)
    rw [show x/2+x/2 = x by grind] at e
    grind
  · have := E.positive x
    grind

theorem reflects (x y : K) : E.val x ≤ E.val y ↔ x ≤ y := by
  refine ⟨?_,monotone E x y⟩
  intro h
  by_cases e : x ≤ y
  · exact e
  have a := E.tangent (x-y)
  have b := OrderedRing.mul_lt_mul_of_pos_left
    (show 1 < E.val (x-y) by grind) (E.positive y)
  have t := E.add y (x-y)
  rw [show y+(x-y)=x by grind] at t
  grind

theorem log_band (N L : K) (p : 1 < N) (log : E.val (-L) * N = N-1) :
    1 < N*L ∧ (N-1)*L ≤ 1 := by
  have inv := E.add L (-L)
  rw [show L + -L = 0 by grind,E.zero] at inv
  have v : E.val L * (N-1) = N := by
    calc
      E.val L * (N-1) = E.val L * (E.val (-L)*N) :=
        congrArg (E.val L * ·) log.symm
      _ = N := by rw [← Semiring.mul_assoc,← inv,Semiring.one_mul]
  have ne : -L ≠ 0 := by
    intro z
    rw [z,E.zero] at log
    grind
  have a := OrderedRing.mul_lt_mul_of_pos_right (strict_tangent E _ ne)
    (show 0 < N by grind)
  have b := OrderedRing.mul_le_mul_of_nonneg_right (E.tangent L)
    (show 0 ≤ N-1 by grind)
  grind

omit [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem exp_power (x : K) (s : Nat) : (E.val x)^s = E.val ((s:K)*x) := by
  induction s with
  | zero =>
    rw [Semiring.pow_zero, Semiring.natCast_zero, Semiring.zero_mul,E.zero]
  | succ s ih =>
    rw [Semiring.pow_succ, Semiring.natCast_succ, ih,
      show ((s:K)+1)*x = (s:K)*x+x by grind,E.add]

theorem reselect (N L D : K) (p : 1 < N) (log : E.val (-L) * N = N-1)
    (risk : 0 < D) (s : Nat) :
    (((N-1)/N)^s ≤ E.val (-D) ↔ D ≤ (s:K)*L) ∧
    (((N-1)/N)^s ≤ E.val (-D) → (N-1)*D ≤ (s:K)) ∧
    (N*D ≤ (s:K) → ((N-1)/N)^s < E.val (-D)) := by
  have eq : (N-1)/N = E.val (-L) := by
    have z : N ≠ 0 := by grind
    have a := Field.div_mul_cancel (x := N-1) (y := N) z
    have := Field.mul_inv_cancel z
    grind
  obtain ⟨low,high⟩ := log_band E N L p log
  rw [eq,exp_power,reflects]
  have ns := OrderedRing.natCast_nonneg (R := K) (a := s)
  refine ⟨by grind,?_,?_⟩
  · intro t
    have a := OrderedRing.mul_le_mul_of_nonneg_left
      (show D ≤ (s:K)*L by grind) (show 0 ≤ N-1 by grind)
    have b := OrderedRing.mul_le_mul_of_nonneg_left high ns
    grind
  · intro t
    have ps : 0 < (s:K) := by
      have := OrderedRing.mul_pos (show 0 < N by grind) risk
      grind
    have c := OrderedRing.mul_lt_mul_of_pos_left low ps
    have test : D < (s:K)*L := by
      apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_left (show 0 < N by grind)).mp
      grind
    have dir : ¬ E.val (-D) ≤ E.val ((s:K)*(-L)) := by
      rw [reflects]
      grind
    grind

end MissRisk

/-!
# Chapter 18. Row multipliers and masses

An occurrence of index i contributes the outer product of the rescaled
row with itself. To coalesce repetitions one may replace its multiplier
by the original multiplier times the square root of the number of
occurrences. The result below compares every entry, including the
off-diagonal ones. The needed roots are specified by their squares.
-/

theorem aggregate (a b w x : K) :
    (a+b)*w*x^2 = a*w*x^2 + b*w*x^2 := by grind

theorem grouping (ys : List (Fin n)) (f : Fin n → K) :
    total ys f = total (List.finRange n) (fun i => (ys.count i:K)*f i) := by
  induction ys with
  | nil =>
    simp only [total,List.count_nil,Semiring.natCast_zero,Semiring.zero_mul,total_zero]
  | cons j ys ih =>
    have eq (i : Fin n) :
        ((j::ys).count i:K)*f i =
          axis j i * f i + (ys.count i:K)*f i := by
      by_cases e : j = i
      · subst j
        simp only [List.count_cons,beq_self_eq_true,ite_true,Semiring.natCast_succ,
          axis]
        grind
      · have ne : (j == i) = false := by simp [e]
        simp only [List.count_cons,ne,Bool.false_eq_true,ite_false,Nat.add_zero,
          axis,ite_eq_right e,Semiring.zero_mul]
        grind
    simp only [eq,total_add]
    rw [pick _ (List.nodup_finRange _),total,ih]
    simp only [List.mem_finRange,ite_true]

def entry (U : Mat K n r) (w : Fin n → K) (j k : Fin r) (i : Fin n) :=
  (w i * U i j) * (w i * U i k)

theorem coalesce (ys : List (Fin n)) (U : Mat K n r) (w c : Fin n → K)
    (roots : ∀ i, (c i)^2 = (ys.count i:K)) (j k : Fin r) :
    total ys (entry U w j k) =
      total (List.finRange n) (entry U (fun i => c i*w i) j k) := by
  rw [grouping]
  congr 1
  funext i
  rw [← roots i]
  unfold entry
  grind

theorem gram (U : Mat K n r) (h : Orthonormal U) (j k : Fin r) :
    total (List.finRange n) (fun i => U i j * U i k) = axis k j := by
  have e : mv U (axis (K := K) k) = tr U k := axis_image (tr U) k
  have p := congrFun (h (axis k)) j
  rw [e] at p
  exact p

section OrderedSampling

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

def multiplier (s : K) (U : Mat K n r) (p w : Fin n → K) :=
  ∀ i, 0 < sq (U i) → s*p i*(w i)^2 = 1

/-- Expected Gram entry for s identical marginal laws. If the row
vanishes, its contribution is zero for every finite multiplier. -/
theorem unbiased (s : K) (U : Mat K n r) (h : Orthonormal U)
    (p w : Fin n → K) (scale : multiplier s U p w) (j k : Fin r) :
    s * total (List.finRange n) (fun i => p i * entry U w j k i) = axis k j := by
  rw [← total_scale,← gram U h]
  congr 1
  funext i
  unfold entry
  by_cases z : sq (U i) = 0
  · rw [(sq_zero _).mp z]
    grind
  · have e := scale i (by have := sq_nonneg (U i); grind)
    rw [show s*(p i*(w i*U i j*(w i*U i k))) =
      (s*p i*(w i)^2)*(U i j*U i k) by grind,e]
    grind

theorem charge (s : K) (U : Mat K n r) (p w : Fin n → K)
    (scale : multiplier s U p w) (B : K) (i : Fin n)
    (_sp : 0 < s) (pp : 0 < p i) (bound : sq (U i) ≤ B*p i)
    (x : Vec K r) :
    s*(w i*mv U x i)^2 ≤ B*sq x := by
  have e := sq_nonneg x
  have g := OrderedRing.mul_le_mul_of_nonneg_right bound e
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right pp).mp
  by_cases z : sq (U i) = 0
  · rw [z] at g
    rw [mv,(sq_zero _).mp z,dot_swap,dot_zero]
    grind
  · have q := scale i (by have := sq_nonneg (U i); grind)
    have c := cauchy (U i) x
    rw [show s*(w i*mv U x i)^2*p i =
      (s*p i*(w i)^2)*(dot (U i) x)^2 by rw [mv]; grind,q]
    grind

/-!
## Optimality with strict equality conditions

Use the inequalities s i ≤ B*p i as the definition of a feasible
budget. The nonzero score condition in a law permits division on
exactly the rows whose ratios matter. At the minimum budget every
inequality becomes an equality, including on rows of score zero.
-/

open Leverage

def feasible (xs : List I) (s p : I → K) (B : K) :=
  ∀ i ∈ xs, s i ≤ B*p i

theorem ratios (xs : List I) (s p : I → K) (B : K)
    (law : Law xs s p) (pos : 0 ≤ B) :
    feasible xs s p B ↔ ∀ i ∈ xs, 0 < s i → s i / p i ≤ B := by
  constructor
  · intro h i hi hp
    have positive := (law.2 i hi).2.2 hp
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right positive).mp
    rw [Field.div_mul_cancel (by grind)]
    exact h i hi
  · intro h i hi
    by_cases a : 0 < s i
    · have positive := (law.2 i hi).2.2 a
      have v := (Field.IsOrdered.mul_le_mul_iff_of_pos_right positive).mpr (h i hi a)
      rw [Field.div_mul_cancel (by grind)] at v
      exact v
    · have := OrderedRing.mul_nonneg pos (law.2 i hi).1
      grind

theorem lower (xs : List I) (s p : I → K) (B : K)
    (unit : total xs p = 1) (budget : feasible xs s p B) :
    total xs s ≤ B := by
  have h := totalLe xs s (fun i => B*p i) budget
  rw [total_scale,unit,Semiring.mul_one] at h
  exact h

theorem tight (xs : List I) (s p : I → K) (B : K)
    (unit : total xs p = 1) (budget : feasible xs s p B)
    (eq : B = total xs s) :
    ∀ i ∈ xs, s i = B*p i := by
  let slack := fun i => B*p i-s i
  have pos (i : I) (hi : i ∈ xs) : 0 ≤ slack i := by
    have := budget i hi
    unfold slack
    grind
  have e : total xs slack = 0 := by
    have a := total_add xs slack s
    rw [show (fun i => slack i + s i) = (fun i => B*p i) by
      funext i; unfold slack; grind,total_scale,unit] at a
    grind
  intro i hi
  have lo := belowTotal xs slack pos i hi
  rw [e] at lo
  have := pos i hi
  unfold slack at *
  grind

theorem minimax (xs : List I) (s : I → K)
    (nonnegative : ∀ i ∈ xs, 0 ≤ s i) (pos : 0 < total xs s) :
    Law xs s (prob xs s) ∧ feasible xs s (prob xs s) (total xs s) ∧
      (∀ p B, Law xs s p → feasible xs s p B → total xs s ≤ B) ∧
      (∀ p, Law xs s p → feasible xs s p (total xs s) →
        ∀ i ∈ xs, p i = prob xs s i) := by
  have safe : Safe xs s s := by
    intro i hi
    have := nonnegative i hi
    grind
  refine ⟨probabilityLaw xs s s safe pos,?_,fun p B h b => lower _ _ _ _ h.1 b,?_⟩
  · intro i _
    rw [CommSemiring.mul_comm,recover xs s pos]
    exact Std.le_refl _
  · intro p h b i hi
    have e := tight xs s p _ h.1 b rfl i hi
    have g := recover xs s pos i
    have a := Field.mul_inv_cancel (show total xs s ≠ 0 by grind)
    grind

theorem leverage_law (U : Mat K n r) (h : Orthonormal U) (pos : 0 < (r:K)) :
    let xs := List.finRange n
    let s := fun i => sq (U i)
    Law xs s (prob xs s) ∧ feasible xs s (prob xs s) (r:K) ∧
      (∀ p B, Law xs s p → feasible xs s p B → (r:K) ≤ B) ∧
      (∀ p, Law xs s p → feasible xs s p (r:K) →
        ∀ i, p i = s i / (r:K)) := by
  dsimp only
  have e := diagonal_sum U h
  rw [← e] at pos ⊢
  obtain ⟨a,b,c,v⟩ := minimax _ _ (fun i _ => sq_nonneg (U i)) pos
  exact ⟨a,b,c,fun p l k i => v p l k i (List.mem_finRange i)⟩

/-!
## The two regions and a uniform floor

For the nine ordinary rows the probability p assigned to the isolated
row forces probability (1-p)/9 on each of the others. A feasible budget
must control both kinds. We compute both ratios, then prove the cutoff
for every scalar budget, so intermediate nonintegral budgets are covered.
-/

def pairBudget (p B : K) := 1 ≤ B*p ∧ 1/9 ≤ B*((1-p)/9)

theorem two_regions (K : Type) [Field K] [LE K] [LT K]
    [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] :
    (1:K)/(1/10) = 10 ∧ (1:K)/9/((1-1/10)/9) = 10/9 ∧
    (1:K)/(1/2) = 2 ∧ (1:K)/9/((1-1/2)/9) = 2 ∧
    (1:K)/(1/4) = 4 ∧ (1:K)/9/((1-1/4)/9) = 4/3 ∧
    ∀ B : K, (pairBudget (1/10) B ↔ 10 ≤ B) ∧
      (pairBudget (1/2) B ↔ 2 ≤ B) ∧ (pairBudget (1/4) B ↔ 4 ≤ B) := by
  unfold pairBudget
  grind

def mixture (γ N : K) (q : I → K) (i : I) := (1-γ)*q i + γ/N

theorem mass (xs : List I) (q : I → K) (unit : total xs q = 1)
    (pop : 0 < (xs.length:K)) (γ : K) :
    total xs (mixture γ xs.length q) = 1 := by
  unfold mixture
  rw [total_add _ _ (fun _ => γ/(xs.length:K)),total_scale,unit,const_sum]
  have := Field.div_mul_cancel (x := γ) (y := (xs.length:K)) (by grind)
  grind

theorem floor (q : I → K) (i : I) (hq : 0 ≤ q i)
    (γ N : K) (l : 0 < γ) (u : γ < 1) (pop : 0 < N) :
    0 < γ/N ∧ γ/N ≤ mixture γ N q i ∧
      (1-γ)*q i ≤ mixture γ N q i := by
  have pos : 0 < γ/N := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right pop).mp
    rw [Field.div_mul_cancel (by grind)]
    grind
  have := OrderedRing.mul_nonneg (show 0 ≤ 1-γ by grind) hq
  unfold mixture
  grind

theorem insured (q : I → K) (i : I) (hq : 0 ≤ q i)
    (γ N : K) (l : 0 < γ) (u : γ < 1) (pop : 0 < N)
    (v : K) (score : v ≤ 1) :
    v ≤ (N/γ)*mixture γ N q i ∧
      ∀ B : K, 0 ≤ B → v ≤ B*q i → v ≤ (B/(1-γ))*mixture γ N q i := by
  obtain ⟨_,a,b⟩ := floor q i hq γ N l u pop
  have p : 0 < N/γ := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right l).mp
    rw [Field.div_mul_cancel (by grind)]
    grind
  constructor
  · have f := OrderedRing.mul_le_mul_of_nonneg_left a (Std.le_of_lt p)
    have eq : N/γ * (γ/N) = 1 := by
      have e : (N/γ * (γ/N))*N = N := by
        rw [Semiring.mul_assoc,Field.div_mul_cancel (by grind),
          Field.div_mul_cancel (by grind)]
      have := Field.mul_inv_cancel (show N ≠ 0 by grind)
      grind
    rw [eq] at f
    grind
  · intro B hb ht
    have d : 0 < 1-γ := by grind
    have w : 0 ≤ B/(1-γ) := by
      apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right d).mp
      rw [Field.div_mul_cancel (by grind)]
      grind
    have f := OrderedRing.mul_le_mul_of_nonneg_left b w
    rw [← Semiring.mul_assoc,Field.div_mul_cancel (by grind)] at f
    grind

theorem quarter (q : I → K) (i : I) (hq : 0 ≤ q i)
    (N : K) (pop : 0 < N) (v : K) (score : v ≤ 1) :
    let p := mixture (1/4) N q i
    0 < p ∧ v ≤ 4*N*p ∧ (v ≤ 6*q i → v ≤ 8*p) := by
  have a := floor q i hq (1/4) N (by grind) (by grind) pop
  obtain ⟨f,k⟩ := insured q i hq (1/4) N (by grind) (by grind) pop v score
  have b := k 6 (by grind)
  dsimp only
  grind

theorem quarter_law (xs : List I) (q s : I → K)
    (unit : total xs q = 1) (nonnegative : ∀ i ∈ xs, 0 ≤ q i)
    (pop : 0 < (xs.length:K)) (scores : ∀ i ∈ xs, s i ≤ 1) :
    let p := mixture (1/4) (xs.length:K) q
    Law xs s p ∧ feasible xs s p (4*(xs.length:K)) ∧
      (feasible xs s q 6 → feasible xs s p 8) := by
  let p := mixture (1/4) (xs.length:K) q
  have unitP : total xs p = 1 := mass xs q unit pop _
  have c (i : I) (hi : i ∈ xs) :=
    quarter q i (nonnegative i hi) _ pop (s i) (scores i hi)
  have lo (i : I) (hi : i ∈ xs) : 0 ≤ p i := Std.le_of_lt (c i hi).1
  refine ⟨⟨unitP,?_⟩,fun i hi => (c i hi).2.1,?_⟩
  · intro i hi
    have bound := belowTotal xs p lo i hi
    rw [unitP] at bound
    exact ⟨lo i hi,bound,fun _ => (c i hi).1⟩
  · intro h i hi
    exact (c i hi).2.2 (h i hi)

end OrderedSampling
end C26.Sensitivity
