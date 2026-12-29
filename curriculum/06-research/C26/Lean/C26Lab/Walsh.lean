import C26Lab.Leverage

set_option warningAsError true

namespace C26.Walsh

open Std Lean.Grind
attribute [local instance] Semiring.natCast

/-!
# A sign diagonal, a butterfly tree and a second random draw

Index the coordinates by binary words of length k. A word beginning with
false belongs to the first half. A word beginning with true belongs to
the second half. The butterfly uses a factor h at each stage. In exact
real arithmetic one may take h to be the reciprocal square root of two.
The algebra permits either choice of sign for this factor.
-/

inductive Word : Nat → Type
  | base : Word 0
  | bit {k : Nat} : Bool → Word k → Word (k+1)
  deriving DecidableEq

abbrev Signal (K : Type) (k : Nat) := Word k → K

variable {K : Type} [Field K] {k : Nat}

def half (b : Bool) (x : Signal K (k+1)) : Signal K k :=
  fun i => x (.bit b i)

def fuse (h : K) (x y : Signal K k) : Signal K (k+1)
  | .bit false i => h*(x i+y i)
  | .bit true i => h*(x i-y i)

def transform (h : K) : (k : Nat) → Signal K k → Signal K k
  | 0, x => x
  | k+1, x =>
    fuse h (transform h k (half false x)) (transform h k (half true x))

def energy : (k : Nat) → Signal K k → K
  | 0, x => (x .base)^2
  | k+1, x => energy k (half false x) + energy k (half true x)

/-- The local unscaled identities in Lemma 14.1. -/
theorem butterfly (a b : K) :
    (a+b)^2 + (a-b)^2 = 2*(a^2+b^2) ∧
    (a+b)+(a-b) = 2*a ∧ (a+b)-(a-b) = 2*b := by
  grind

theorem balanced (h a b : K) (s : 2*h^2 = 1) :
    (h*(a+b))^2 + (h*(a-b))^2 = a^2+b^2 ∧
    h*(h*(a+b) + h*(a-b)) = a ∧ h*(h*(a+b) - h*(a-b)) = b := by
  grind

theorem pair_sum (k : Nat) (u v x y : Signal K k)
    (h : ∀ i, (u i)^2+(v i)^2 = (x i)^2+(y i)^2) :
    energy k u + energy k v = energy k x + energy k y := by
  induction k with
  | zero => exact h .base
  | succ k ih =>
    have a := ih (half false u) (half false v) (half false x) (half false y)
      (fun i => h (.bit false i))
    have b := ih (half true u) (half true v) (half true x) (half true y)
      (fun i => h (.bit true i))
    simp only [energy]
    grind

theorem fuse_energy (h : K) (s : 2*h^2 = 1) (x y : Signal K k) :
    energy (k+1) (fuse h x y) = energy k x + energy k y := by
  rw [energy]
  apply pair_sum
  intro i
  exact (balanced h (x i) (y i) s).1

theorem isometry (h : K) (s : 2*h^2 = 1) (k : Nat) (x : Signal K k) :
    energy k (transform h k x) = energy k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [transform, fuse_energy h s, ih, ih, energy]

/-- Any two inputs can be mixed before or after the transform. -/
theorem linear (h a b : K) (k : Nat) (x y : Signal K k) :
    transform h k (fun i => a*x i+b*y i) =
      fun i => a*transform h k x i+b*transform h k y i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have t (c : Bool) :
        transform h k (half c (fun i => a*x i+b*y i)) =
          fun i => a*transform h k (half c x) i +
                    b*transform h k (half c y) i :=
      ih (half c x) (half c y)
    rw [transform, t false, t true]
    funext i
    cases i with
    | bit c j => cases c <;> simp only [transform,fuse] <;> grind

theorem commute_half (h : K) (k : Nat)
    (x y : Signal K k)
    (ix : transform h k (transform h k x) = x)
    (iy : transform h k (transform h k y) = y)
    (b : Bool) :
    transform h k (half b (fuse h (transform h k x) (transform h k y))) =
      half b (fuse h x y) := by
  cases b
  · have t (u v : Signal K k) :
        half false (fuse h u v) = fun i => h*u i + h*v i := by
      funext i
      simp only [half, fuse]
      grind
    rw [t,t,linear,ix,iy]
  · have t (u v : Signal K k) :
        half true (fuse h u v) = fun i => h*u i + (-h)*v i := by
      funext i
      simp only [half, fuse]
      grind
    rw [t,t,linear,ix,iy]

theorem inverse (h : K) (s : 2*h^2 = 1) (k : Nat) (x : Signal K k) :
    transform h k (transform h k x) = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have t := commute_half h k (half false x) (half true x)
      (ih _) (ih _)
    rw [transform,transform,t false,t true]
    funext i
    cases i with
    | bit b j =>
      have u := (balanced h (x (.bit false j)) (x (.bit true j)) s).2
      cases b <;> simp only [fuse,half] <;> grind

/-!
## Count the actual pairs of output wires

The list of suffixes indexes the pairs addressed at a combining stage.
We charge one sum and one difference to each suffix, without charging
multiplication by the normalization factor.
-/

def addresses : (k : Nat) → List (Word k)
  | 0 => [.base]
  | k+1 =>
      (addresses k).map (.bit false) ++ (addresses k).map (.bit true)

theorem width (k : Nat) : (addresses k).length = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [addresses,List.length_append,List.length_map,List.length_map,
      ih,Nat.pow_succ]
    omega

def work : Nat → Nat
  | 0 => 0
  | k+1 => 2*work k + 2*(addresses k).length

theorem operations (k : Nat) : work k = k*2^k ∧ work 10 = 10240 := by
  have e (k : Nat) : work k = k*2^k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [work,ih,width,Nat.pow_succ]
      grind
  exact ⟨e k, by rw [e]⟩

theorem all_wires (k : Nat) :
    (addresses k).Nodup ∧ ∀ i : Word k, i ∈ addresses k := by
  induction k with
  | zero =>
    constructor
    · simp [addresses]
    · intro i
      cases i
      simp [addresses]
  | succ k ih =>
    rw [addresses]
    constructor
    · rw [List.nodup_append]
      have block (b : Bool) : ((addresses k).map (Word.bit b)).Nodup := by
        unfold List.Nodup
        rw [List.pairwise_map]
        exact List.Pairwise.imp (fun {_ _} ne eq => ne (Word.bit.inj eq).2) ih.1
      refine ⟨block false,block true,?_⟩
      intro a ha b hb h
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
      cases h
    · intro i
      cases i with
      | bit b j =>
        cases b
        · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨j,ih.2 j,rfl⟩))
        · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨j,ih.2 j,rfl⟩))

/-!
## Spikes, signed columns and a constant input

Each recursive half of a spike is either empty of signal or a smaller
spike. This gives a direct proof of the common entry magnitude without
any probabilistic assumptions on the diagonal.
-/

def first : (k : Nat) → Word k
  | 0 => .base
  | k+1 => .bit false (first k)

def spike (a : K) (j : Word k) : Signal K k :=
  fun i => if i = j then a else 0

theorem branch (a : K) (j : Word k) (b c : Bool) :
    half b (spike a (.bit c j)) =
      if b = c then spike a j else fun _ => 0 := by
  funext i
  cases b <;> cases c <;> simp [half,spike]

theorem zero_transform (h : K) (k : Nat) :
    transform h k (fun _ => 0) = fun _ => 0 := by
  have t := linear h 0 0 k (fun _ => 0) (fun _ => 0)
  simpa only [Semiring.zero_mul,Semiring.add_zero] using t

theorem entry (h : K) (s : 2*h^2 = 1) (k : Nat) (a : K)
    (j i : Word k) :
    2^k * (transform h k (spike a j) i)^2 = a^2 := by
  induction k with
  | zero =>
    cases j
    cases i
    simp only [transform,spike,ite_true]
    grind
  | succ k ih =>
    cases j with
    | bit b j =>
      cases i with
      | bit c i =>
        have e := ih j i
        cases b <;> cases c <;>
          simp [transform,branch,zero_transform,fuse,Semiring.pow_succ] <;>
          grind

theorem diagonal_spike (d : Signal K k) (j : Word k) :
    (fun i => d i * spike 1 j i) = spike (d j) j := by
  funext i
  by_cases h : i = j
  · subst i
    simp only [spike,ite_true,Semiring.mul_one]
  · simp only [spike,ite_eq_right h,Semiring.mul_zero]

def signedColumn (h : K) (d : Signal K k) (j : Word k) :=
  transform h k (fun i => d i * spike 1 j i)

theorem signed_entry (h : K) (s : 2*h^2 = 1) (d : Signal K k)
    (signs : ∀ j, d j ^ 2 = 1) (i j : Word k) :
    2^k * (signedColumn h d j i)^2 = 1 := by
  rw [signedColumn,diagonal_spike,entry h s,signs]

theorem first_image (h : K) (k : Nat) :
    transform h k (spike 1 (first k)) = fun _ => h^k := by
  induction k with
  | zero =>
    funext i
    cases i
    simp only [transform,first,spike,ite_true]
    grind
  | succ k ih =>
    funext i
    cases i with
    | bit c i =>
      cases c <;>
        simp [transform,first,branch,zero_transform,fuse,ih,Semiring.pow_succ] <;>
        grind

theorem first_energy (k : Nat) :
    energy (K := K) k (spike 1 (first k)) = 1 := by
  have z (k : Nat) : energy (K := K) k (fun _ => 0) = 0 := by
    induction k with
    | zero => rw [energy]; grind
    | succ k ih =>
      rw [energy]
      change energy k (fun _ => (0:K)) + energy k (fun _ => (0:K)) = 0
      grind
  induction k with
  | zero =>
    simp only [energy,first,spike,ite_true]
    grind
  | succ k ih =>
    rw [energy,first,branch,branch]
    simp only [ite_true,Bool.true_eq_false,ite_false,z,ih,Semiring.add_zero]

theorem constant_image (h : K) (s : 2*h^2 = 1) (k : Nat) :
    energy k (fun _ => h^k) = 1 ∧
    transform h k (fun _ => h^k) = spike 1 (first k) := by
  rw [← first_image h k,isometry h s,first_energy,inverse h s]
  exact ⟨rfl,rfl⟩

theorem late_sign (d x : Signal K k) (signs : ∀ i, d i ^ 2 = 1)
    (i : Word k) : (d i * x i)^2 = x i ^ 2 := by
  have := signs i
  grind

def readings {I : Type} (xs : List I) (f : I → K) :=
  Fit.total xs (fun j => f j ^ 2)

/-- Exercise 14.4. Distinct labels give a coordinate subspace.
The same energy calculation allows repeated labels as repeated columns. -/
theorem flat (h : K) (s : 2*h^2 = 1) (d : Signal K k)
    (signs : ∀ j, d j ^ 2 = 1) (i : Word k) (xs : List (Word k)) :
    2^k * readings xs (fun j => signedColumn h d j i) = (xs.length:K) := by
  unfold readings
  induction xs with
  | nil =>
    rw [Fit.total,List.length_nil,Semiring.natCast_zero,Semiring.mul_zero]
  | cons j xs ih =>
    rw [Fit.total,List.length_cons,Semiring.natCast_succ]
    have := signed_entry h s d signs i j
    grind

/-!
## From entrywise bounds to a maximum row energy

The deterministic comparison does not change the successful event.
The cap by one uses a second argument. Feed an actual row of an
isometry back to it as an input vector. Its output at the chosen
index already has square equal to the square of the row energy.
-/

open Fit

variable {n r : Nat} {I : Type}

theorem constant_total (xs : List I) (c : K) :
    total xs (fun _ => c) = (xs.length:K)*c := by
  induction xs with
  | nil => rw [total,List.length_nil,Semiring.natCast_zero,Semiring.zero_mul]
  | cons i xs ih => rw [total,List.length_cons,Semiring.natCast_succ,ih]; grind

theorem expression (x : Vec K n) :
    readings (List.finRange n) x = sq x := by
  simp only [readings,Semiring.pow_two,sq,dot]

theorem mass (W : Mat K n r) (orth : Orthonormal W) :
    total (List.finRange n) (fun i => sq (W i)) = (r:K) := by
  have column (j : Fin r) :
      sq (tr W j) = (1 : K) := by
    let e : Vec K r := fun i => if j = i then 1 else 0
    have a : mv (tr W) (mv W e) j = (1 : K) := by
      rw [orth]
      exact show e j = 1 by simp [e]
    have select (xs : List (Fin r)) (h : xs.Nodup) (v : Vec K r) :
        total xs (fun i => v i * e i) = if j ∈ xs then v j else 0 := by
      induction xs with
      | nil => simp [total]
      | cons i xs ih =>
        obtain ⟨hs,ht⟩ := List.nodup_cons.mp h
        rw [total,ih ht]
        by_cases p : j = i
        · subst i
          simp [e,hs,Semiring.add_zero,Semiring.mul_one]
        · simp [e,p,Semiring.mul_zero]
          grind
    have image : mv W e = tr W j := by
      funext i
      unfold mv dot tr
      rw [select (List.finRange r) (List.nodup_finRange r) (W i)]
      simp only [List.mem_finRange,ite_true]
    rw [image] at a
    exact a
  have a : total (List.finRange n) (fun i => sq (W i)) =
      total (List.finRange r) (fun j => sq (tr W j)) := by
    exact exchange _ _ (fun i j => W i j * W i j)
  rw [a]
  simp only [column,constant_total,List.length_finRange,Semiring.mul_one]

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem entry_sum (xs : List I) (f : I → K) (a B : K)
    (bound : ∀ j ∈ xs, a * f j ^ 2 ≤ B) :
    a * readings xs f ≤ (xs.length:K)*B := by
  unfold readings
  induction xs with
  | nil => rw [total,List.length_nil,Semiring.natCast_zero,
      Semiring.zero_mul,Semiring.mul_zero]; exact Std.le_refl _
  | cons i xs ih =>
    simp only [List.forall_mem_cons] at bound
    have v := ih bound.2
    rw [total,List.length_cons,Semiring.natCast_succ]
    grind

theorem simultaneous (W : Mat K n r) (B : K)
    (bound : ∀ i j, (n:K) * (W i j)^2 ≤ B) :
    ∀ i, (n:K) * sq (W i) ≤ (r:K)*B := by
  intro i
  have t := entry_sum (List.finRange r) (W i) n B
    (fun j _ => bound i j)
  rw [expression,List.length_finRange] at t
  exact t

theorem component (v : Vec K n) (j : Fin n) :
    v j ^ 2 ≤ sq v := by
  have h (xs : List (Fin n)) (m : j ∈ xs) :
      v j ^ 2 ≤ total xs (fun i => v i * v i) := by
    induction xs with
    | nil => simp at m
    | cons i xs ih =>
      rw [total]
      rcases List.mem_cons.mp m with rfl | t
      · have := (squares v xs).1
        grind
      · have := ih t
        have := OrderedRing.sq_nonneg (a := v i)
        grind
  exact h _ (List.mem_finRange _)

theorem row_cap (W : Mat K n r) (orth : Orthonormal W) (i : Fin n) :
    sq (W i) ≤ 1 := by
  have a := component (mv W (W i)) i
  have eq : sq (mv W (W i)) = sq (W i) := Fit.isometry W orth _ _
  rw [eq] at a
  change sq (W i) ^ 2 ≤ sq (W i) at a
  by_cases p : sq (W i) ≤ 1
  · exact p
  have := OrderedRing.mul_pos (show 0 < sq (W i)-1 by grind)
    (show 0 < sq (W i) by grind)
  grind

theorem peak_range (W : Mat K n r) (orth : Orthonormal W) (i : Fin n)
    (big : ∀ j, sq (W j) ≤ sq (W i)) :
    (r:K) ≤ (n:K) * sq (W i) ∧ (n:K) * sq (W i) ≤ (n:K) := by
  have t := Leverage.totalLe (List.finRange n) (fun j => sq (W j))
    (fun _ => sq (W i)) (fun j _ => big j)
  rw [mass W orth,constant_total,List.length_finRange] at t
  have b := OrderedRing.mul_le_mul_of_nonneg_left (row_cap W orth i)
    (OrderedRing.natCast_nonneg (R := K) (a := n))
  exact ⟨t,by simpa only [Semiring.mul_one] using b⟩

/-!
## Lemma 15.1. A single endpoint error

If a row has the form ax with x a unit vector, compare it directly
with a net point y near x. The distance identity for two unit vectors
gives a stronger estimate than the general linear functional argument.
-/

theorem linear_net (u v : K) (p : 0 ≤ u) (h : u-v ≤ u/2) :
    u^2 ≤ 4*v^2 := by
  have h₁ : u ≤ 2*v := by grind
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left h₁ p
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_right h₁
    (show 0 ≤ 2*v by grind)
  grind

theorem near_unit (x y : Vec K r) (ux : sq x = 1)
    (uy : sq y = 1) (close : sq (sub x y) ≤ 1/4) :
    7 ≤ 8*dot x y := by
  rw [expand,ux,uy] at close
  grind

theorem sharp_linear (a v : K) (p : 0 ≤ a) (h : 7*a ≤ 8*v) :
    49*a^2 ≤ 64*v^2 := by
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left h
    (show 0 ≤ 7*a by grind)
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_right h
    (show 0 ≤ 8*v by grind)
  grind

theorem near_reading (w x y : Vec K r) (a : K) (p : 0 ≤ a)
    (dir : ∀ i, w i = a*x i) (ux : sq x = 1)
    (uy : sq y = 1) (close : sq (sub x y) ≤ 1/4) :
    49*sq w ≤ 64*(dot w y)^2 ∧ sq w ≤ 4*(dot w y)^2 := by
  have e (z : Vec K r) : dot w z = a * dot x z := by
    unfold dot
    rw [← total_scale]
    congr 1
    funext i
    rw [dir]
    grind
  have length : sq w = a^2 := by
    unfold sq at ux ⊢
    rw [e,dot_swap x w,e,ux]
    grind
  have h := OrderedRing.mul_le_mul_of_nonneg_left (near_unit x y ux uy close) p
  rw [length,e]
  exact ⟨sharp_linear _ _ p (by grind),linear_net _ _ p (by grind)⟩

theorem coarse (w : Vec K r) (ys : List (Vec K r)) (N T : K) (pos : 0 ≤ N)
    (directions : sq w = 0 ∨ ∃ a x, 0 ≤ a ∧ sq x = 1 ∧ ∀ i, w i = a*x i)
    (cover : ∀ x, sq x = 1 → ∃ y ∈ ys, sq y = 1 ∧ sq (sub x y) ≤ 1/4)
    (ht : 0 ≤ T) (tests : ∀ y ∈ ys, N*(dot w y)^2 ≤ T) :
    49*N*sq w ≤ 64*T ∧ N*sq w ≤ 4*T := by
  rcases directions with z | ⟨a,x,p,ux,dir⟩
  · grind
  obtain ⟨y,hy,uy,close⟩ := cover x ux
  obtain ⟨v,u⟩ := near_reading w x y a p dir ux uy close
  have f := OrderedRing.mul_le_mul_of_nonneg_left v pos
  have g := OrderedRing.mul_le_mul_of_nonneg_left u pos
  have t := tests y hy
  grind

/-- Realizing a unit direction requires only a nonnegative square root
of the squared length of this particular row. -/
theorem direction (w : Vec K r) (a : K) (p : 0 ≤ a) (root : a^2 = sq w) :
    sq w = 0 ∨ ∃ a x, 0 ≤ a ∧ sq x = 1 ∧ ∀ i, w i = a*x i := by
  by_cases z : a = 0
  · left
    grind
  right
  let x := fun i => w i / a
  have col (i) : w i = a*x i := by
    unfold x
    have : w i / a * a = w i := Field.div_mul_cancel z
    grind
  have e (v : Vec K r) : dot w v = a * dot x v := by
    unfold dot
    rw [← total_scale]
    congr 1
    funext i
    rw [col]
    grind
  refine ⟨a,x,p,?_,col⟩
  unfold sq at root ⊢
  rw [e,dot_swap x w,e] at root
  have nz : a*a ≠ 0 := by
    have := OrderedRing.mul_pos (show 0 < a by grind) (show 0 < a by grind)
    grind
  have inv : (1:K)/(a*a)*(a*a) = 1 := Field.div_mul_cancel nz
  grind

/-- An extremal single near pair, with rational coordinates. -/
def axis (K : Type) [Field K] : Vec K 5 :=
  fun i => if i.val = 0 then 1 else 0

def neighbor (K : Type) [Field K] : Vec K 5 :=
  fun i =>
    if i.val = 0 then 7/8
    else if i.val = 1 then 3/8
    else if i.val = 2 then 2/8
    else 1/8

theorem tight_pair (K : Type) [Field K] [LE K] [LT K] [LawfulOrderLT K]
    [IsLinearOrder K] [OrderedRing K] :
    let x := axis K
    let y := neighbor K
    sq x = 1 ∧ sq y = 1 ∧ sq (sub x y) = 1/4 ∧
    dot x y = 7/8 ∧ 49*sq x = 64*(dot x y)^2 := by
  have dot5 (u v : Vec K 5) :
      dot u v = u 0*v 0 + (u 1*v 1 + (u 2*v 2 + (u 3*v 3 + (u 4*v 4 + 0)))) := by
    rfl
  dsimp only
  rw [expand]
  simp only [sq,dot5]
  have ax : axis K 0 = 1 ∧ axis K 1 = 0 ∧ axis K 2 = 0 ∧
      axis K 3 = 0 ∧ axis K 4 = 0 := ⟨rfl,rfl,rfl,rfl,rfl⟩
  have ny : neighbor K 0 = 7/8 ∧ neighbor K 1 = 3/8 ∧ neighbor K 2 = 2/8 ∧
      neighbor K 3 = 1/8 ∧ neighbor K 4 = 1/8 := ⟨rfl,rfl,rfl,rfl,rfl⟩
  grind

/-!
## Repeated indices are separate observations

The complete list of draws determines the norm. Squaring the
normalization makes arbitrary choices of square-root sign irrelevant.
-/

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem sampled (xs : List I) (f : I → K) (c : K) :
    readings xs (fun i => c*f i) = c^2 * readings xs f := by
  unfold readings
  rw [← total_scale]
  congr 1
  funext i
  grind

theorem missing_factor (xs : List (Fin 4)) (g : 0 < xs.length)
    (u v : K) (good : (xs.length:K)*u^2 = 4) (bad : (xs.length:K)*v^2 = 1) :
    let column := fun _ : Fin 4 => (1:K)/2
    readings (List.finRange 4) column = 1 ∧
    readings xs (fun i => u*column i) = 1 ∧
    readings xs (fun i => v*column i) = 1/4 ∧ (1:K)/4 < 1 := by
  have positive : (0:K) < (xs.length:K) := OrderedRing.pos_natCast_of_pos xs.length g
  dsimp only
  rw [sampled xs (fun _ => (1:K)/2) u, sampled xs (fun _ => (1:K)/2) v]
  unfold readings
  rw [constant_total,constant_total,List.length_finRange]
  grind

/-!
## Proposition 15.3. Count an arbitrary failure table

Rows may have completely different sets of failures. Only the number
of bad continuations in each good row is constrained.
-/

variable {J : Type}

def failures (xs : List I) (ys : List J) (bad : I → J → Bool) :=
  (xs.map (fun i => ys.countP (bad i))).sum

def ceiling (q h t b : Nat) := h*t+(q-h)*b

theorem ceiling_gap (q h t b : Nat) (le : h ≤ q) :
    ceiling q h t b + h*b = h*t+q*b ∧ ceiling q h t b ≤ h*t+q*b := by
  unfold ceiling
  rw [Nat.sub_mul]
  have := Nat.mul_le_mul_right b le
  omega

theorem ceiling_cons (xs : List I) (i : I) (firstFail : I → Bool)
    (t b : Nat) :
    ceiling (i::xs).length ((i::xs).countP firstFail) t b =
      (if firstFail i then t else b) + ceiling xs.length (xs.countP firstFail) t b := by
  have h : xs.countP firstFail ≤ xs.length := List.countP_le_length
  unfold ceiling
  rw [List.length_cons,List.countP_cons]
  cases firstFail i
  · simp only [Bool.false_eq_true,ite_false,Nat.add_zero]
    rw [show xs.length + 1 - xs.countP firstFail =
      xs.length - xs.countP firstFail + 1 by omega, Nat.add_mul, Nat.one_mul]
    omega
  · simp only [ite_true]
    rw [Nat.add_mul,Nat.one_mul,Nat.add_sub_add_right]
    omega

theorem conditional (xs : List I) (ys : List J) (firstFail : I → Bool)
    (bad : I → J → Bool) (b : Nat)
    (good : ∀ i ∈ xs, firstFail i = false → ys.countP (bad i) ≤ b) :
    failures xs ys bad ≤ ceiling xs.length (xs.countP firstFail) ys.length b ∧
    ceiling xs.length (xs.countP firstFail) ys.length b ≤
      (xs.countP firstFail)*ys.length + xs.length*b := by
  refine ⟨?_,(ceiling_gap _ _ _ _ List.countP_le_length).2⟩
  induction xs with
  | nil => simp [failures,ceiling]
  | cons i xs ih =>
    simp only [List.forall_mem_cons] at good
    rw [ceiling_cons]
    change ys.countP (bad i) + failures xs ys bad ≤ _
    apply Nat.add_le_add _ (ih good.2)
    cases h : firstFail i
    · exact good.1 h
    · exact List.countP_le_length

theorem attained (xs : List I) (ys : List J) (firstFail : I → Bool)
    (bad : I → J → Bool) (b : Nat)
    (full : ∀ i ∈ xs, ys.countP (bad i) = if firstFail i then ys.length else b) :
    failures xs ys bad = ceiling xs.length (xs.countP firstFail) ys.length b := by
  induction xs with
  | nil => simp [failures,ceiling]
  | cons i xs ih =>
    simp only [List.forall_mem_cons] at full
    rw [ceiling_cons]
    change ys.countP (bad i) + failures xs ys bad = _
    rw [full.1,ih full.2]

theorem hundredth (q h t b : Nat) (first : 100*h ≤ q) (second : 100*b ≤ t) :
    10000 * ceiling q h t b ≤ 199 * (q*t) := by
  have hq : h ≤ q := by omega
  have a : 100 * (h*t) ≤ q*t := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right t first
  have c : 100 * ((q-h)*b) ≤ (q-h)*t := by
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ second
  rw [Nat.sub_mul q h t] at c
  unfold ceiling
  omega

def table (i j : Nat) := i == 0 || j == i

theorem exact_budget :
    failures (List.range 100) (List.range 100) table = 199 ∧
    199+1 = 100*100/50 := by
  have full (i : Nat) (hi : i ∈ List.range 100) :
      (List.range 100).countP (table i) =
        if i == 0 then (List.range 100).length else 1 := by
    by_cases h : i = 0
    · subst i
      rw [ite_eq_left (by decide)]
      exact List.countP_eq_length.mpr (fun _ _ => rfl)
    · have te : table i = fun j => j == i := by
        funext j
        simp [table,h]
      rw [te,ite_eq_right (by simp [h]),
        ← List.count_eq_countP,List.nodup_range.count,ite_eq_left hi]
  have a := attained (List.range 100) (List.range 100)
    (fun i => i == 0) table 1 full
  rw [← List.count_eq_countP,List.nodup_range.count,
    ite_eq_left (by simp),List.length_range] at a
  exact ⟨a,by decide⟩

theorem dense_cost (n m r : Nat) (extra : n < m) (rank : 0 < r) :
    n*r^2 < m*r^2 := Nat.mul_lt_mul_of_pos_right extra (Nat.pow_pos rank)

/-!
## Why the sign diagonal goes first

The entry formula factors a common power of the normalization out of a
signed sum. To obtain the law of a single row, average an arbitrary test
function over all fair choices of the diagonal. Changing the sign of
one fair draw interchanges its two summands. This argument treats one
output row at a time and gives no independence statement about rows.
-/

section

variable {R : Type} [Field R] {A B : Type}

def character : (k : Nat) → Word k → Word k → R
  | 0, _, _ => 1
  | k+1, .bit b i, .bit c j =>
    if b && c then -character k i j else character k i j

theorem binary (k : Nat) (i j : Word k) :
    character (R := R) k i j = 1 ∨ character (R := R) k i j = -1 := by
  induction k with
  | zero => left; rw [character]
  | succ k ih =>
    cases i with
    | bit b i =>
      cases j with
      | bit c j =>
        have := ih i j
        rw [character]
        split <;> grind

theorem append_total (xs ys : List A) (f : A → R) :
    total (xs ++ ys) f = total xs f + total ys f := by
  induction xs with
  | nil => rw [List.nil_append,total]; grind
  | cons i xs ih =>
    rw [List.cons_append,total,total,ih]
    grind

theorem map_total (xs : List A) (g : A → B) (f : B → R) :
    total (xs.map g) f = total xs (fun i => f (g i)) := by
  induction xs <;> simp only [List.map_nil,List.map_cons,total, *]

theorem character_sum (h : R) (k : Nat) (x : Signal R k) (i : Word k) :
    transform h k x i =
      h^k * total (addresses k) (fun j => character k i j * x j) := by
  induction k with
  | zero =>
    cases i
    simp only [transform,addresses,character,total]
    grind
  | succ k ih =>
    cases i with
    | bit b i =>
      rw [addresses,append_total,map_total,map_total,transform]
      cases b
      · simp only [fuse,ih,half,character,Bool.false_and,
          Bool.false_eq_true,ite_false,Semiring.pow_succ]
        grind
      · have neg :
            total (addresses k)
              (fun j => -character k i j * x (.bit true j)) =
            (-1) * total (addresses k)
              (fun j => character k i j * x (.bit true j)) := by
          rw [← total_scale]
          congr 1
          funext j
          grind
        simp only [fuse,ih,half,character,Bool.true_and,
          Bool.false_eq_true,ite_false,ite_true,Semiring.pow_succ]
        rw [neg]
        grind

def change (d : Signal R k) (j : Word k) (a : R) : Signal R k :=
  fun i => if i = j then a else d i

def relabel (i : Word k) (d : Signal R k) : Signal R k :=
  fun j => character k i j * d j

theorem bijective (i : Word k) (d : Signal R k) :
    relabel i (relabel i d) = d := by
  funext j
  unfold relabel
  rcases binary (R := R) k i j with e | e <;> rw [e] <;> grind

theorem commute (i : Word k) (d : Signal R k) (j : Word k) (a : R) :
    relabel i (change d j a) =
      change (relabel i d) j (character k i j * a) := by
  funext t
  by_cases e : t = j
  · subst t
    simp [relabel,change]
  · simp [relabel,change,e]

def fair (F : Signal R k → R) : List (Word k) → Signal R k → R
  | [], d => F d
  | j::js, d =>
    (fair F js (change d j 1) + fair F js (change d j (-1))) / 2

theorem invariant (i : Word k) (F : Signal R k → R)
    (js : List (Word k)) (d : Signal R k) :
    fair (fun z => F (relabel i z)) js d = fair F js (relabel i d) := by
  induction js generalizing d with
  | nil => rfl
  | cons j js ih =>
    rw [fair,fair,ih,ih,commute,commute]
    rcases binary (R := R) k i j with e | e
    · rw [e,Semiring.one_mul,Semiring.one_mul]
    · rw [e,Semiring.mul_one,show (-1:R)*(-1)=1 by grind]
      congr 1
      grind

/-- Equality under every scalar test, in particular every indicator. -/
theorem signed_law (h : R) (x : Signal R k) (i : Word k) (g : R → R) :
    fair (fun d => g (transform h k (fun j => d j * x j) i))
      (addresses k) (fun _ => 0) =
    fair (fun d => g (h^k * total (addresses k) (fun j => d j * x j)))
      (addresses k) (fun _ => 0) := by
  let F : Signal R k → R :=
    fun d => g (h^k * total (addresses k) (fun j => d j * x j))
  have seed : relabel i (fun _ => (0:R)) = fun _ => 0 := by
    funext j
    unfold relabel
    grind
  have e : (fun d : Signal R k => g (transform h k (fun j => d j * x j) i)) =
      fun d => F (relabel i d) := by
    funext d
    rw [character_sum]
    have t : (fun j => character k i j * (d j*x j)) =
        (fun j => relabel i d j * x j) := by
      funext j
      unfold relabel
      grind
    rw [t]
  rw [e,invariant,seed]

end

/-!
## Conditional expectation of a uniform row

Once the matrix is fixed, a single uniform draw has unit mean in
every unit direction. For a particular list of draws the scaled sketch
energy is the empirical mean of the same row statistic.
-/

def rowValue (W : Mat K n r) (z : Vec K r) (i : Fin n) :=
  (n:K) * (dot (W i) z)^2

theorem unit_bound (w z : Vec K r) (unit : sq z = 1) :
    (dot w z)^2 ≤ sq w := by
  have t := sq_nonneg (mix 1 (-(dot w z)) w z)
  rw [Leverage.combination,unit] at t
  grind

theorem sampling_bounds (W : Mat K n r) (z : Vec K r)
    (unit : sq z = 1) (B : K) (bound : ∀ i, (n:K)*sq (W i) ≤ B) (i : Fin n) :
    0 ≤ rowValue W z i ∧ rowValue W z i ≤ B := by
  have N := OrderedRing.natCast_nonneg (R := K) (a := n)
  have a := OrderedRing.mul_le_mul_of_nonneg_left (unit_bound (W i) z unit) N
  exact ⟨OrderedRing.mul_nonneg N (OrderedRing.sq_nonneg (a := dot (W i) z)),
    Std.le_trans a (bound i)⟩

theorem uniform_mean (W : Mat K n r) (orth : Orthonormal W)
    (z : Vec K r) (unit : sq z = 1) (p : 0 < n) :
    total (List.finRange n) (rowValue W z) / (n:K) = 1 := by
  have h : sq (mv W z) = 1 := by
    rw [sq,Fit.isometry W orth]
    exact unit
  rw [← expression] at h
  unfold readings at h
  change total (List.finRange n) (fun i => (n:K) * (mv W z i)^2) / (n:K) = 1
  rw [total_scale,h,Semiring.mul_one]
  have nz := OrderedRing.pos_natCast_of_pos (R := K) n p
  have e : (n:K)/(n:K)*(n:K) = (n:K) := Field.div_mul_cancel (by grind)
  have f : 1/(n:K)*(n:K) = 1 := Field.div_mul_cancel (by grind)
  grind

theorem empirical_mean (W : Mat K n r) (z : Vec K r) (xs : List (Fin n))
    (p : 0 < xs.length) (c : K) (scale : (xs.length:K)*c^2 = (n:K)) :
    readings xs (fun i => c * dot (W i) z) =
      total xs (rowValue W z) / (xs.length:K) := by
  rw [sampled xs (fun i => dot (W i) z) c]
  unfold readings rowValue
  rw [total_scale]
  have nz := OrderedRing.pos_natCast_of_pos (R := K) xs.length p
  have e : ∀ b : K, b/(xs.length:K)*(xs.length:K) = b :=
    fun _ => Field.div_mul_cancel (by grind)
  have g := e ((n:K) * total xs (fun i => (dot (W i) z)^2))
  have f := e 1
  grind

end C26.Walsh
