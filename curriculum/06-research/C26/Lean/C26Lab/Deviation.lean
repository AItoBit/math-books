import C26Lab.Tilt
import C26Lab.Walsh

set_option warningAsError true

namespace C26.Deviation

open Std Lean.Grind C26.Tilt C26.Fit
attribute [local instance] Semiring.natCast

/-!
# A calculus-free route to the conditional tails of Chapter 15

Starting from the exponential laws in Chapter 10, the tangent at
zero gives every other tangent by translation. Two translated tangents
give the chord estimate on a closed interval. Three small tangent
steps then suffice to bound the exponential at half the deviation.
All claims are conditional on the four supplied exponential laws.
-/

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

variable (E : Exponential K)

theorem support (x y : K) :
    E.val x * (1+(y-x)) ≤ E.val y := by
  have a := OrderedRing.mul_le_mul_of_nonneg_left
    (E.tangent (y-x)) (Std.le_of_lt (E.positive x))
  rw [← E.add,show x+(y-x)=y by grind] at a
  exact a

theorem chord (s r : K) (a : 0 ≤ r) (b : r ≤ 1) :
    E.val (s*r) ≤ 1 + (E.val s - 1)*r := by
  have lo := OrderedRing.mul_le_mul_of_nonneg_left (support E (s*r) 0)
    (show 0 ≤ 1-r by grind)
  have hi := OrderedRing.mul_le_mul_of_nonneg_left (support E (s*r) s) a
  rw [E.zero] at lo
  grind

/-- A polynomial certificate valid for either sign of d. -/
theorem certificate (d : K) (h : d ≤ 1) :
    1 ≤ (1-d/6)^3 * (1+d/2+d^2/4) := by
  have a : 0 ≤ 1-d := by grind
  have b := OrderedRing.sq_nonneg (a := 1-d)
  have c := OrderedRing.mul_nonneg b a
  have t : 0 ≤ 11+47*(1-d)+13*(1-d)^2+(1-d)^3 := by grind
  have z := OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a := d)) t
  grind

theorem three_steps (d : K) (h : d ≤ 1) :
    (1-d/6)^3 ≤ E.val (-(d/2)) := by
  let a := 1-d/6
  let x := -(d/6)
  have p : 0 ≤ a := by unfold a; grind
  have r : a ≤ E.val x := by
    have z := E.tangent x
    unfold a
    unfold x at *
    grind
  have t := E.positive x
  have j := OrderedRing.mul_le_mul_of_nonneg_left r p
  have k := OrderedRing.mul_le_mul_of_nonneg_right r (Std.le_of_lt t)
  have step := Std.le_trans j k
  have u := OrderedRing.mul_le_mul_of_nonneg_left step p
  have v := OrderedRing.mul_le_mul_of_nonneg_right r
    (OrderedRing.mul_nonneg (Std.le_of_lt t) (Std.le_of_lt t))
  have w := Std.le_trans u v
  rw [show -(d/2) = x+(x+x) by unfold x; grind, E.add,E.add]
  change a^3 ≤ _
  grind

theorem quadratic (d : K) (h : d ≤ 1) :
    E.val (d/2) ≤ 1+d/2+d^2/4 := by
  let Q := 1+d/2+d^2/4
  have q : 0 ≤ Q := by
    have := OrderedRing.sq_nonneg (a := d+1)
    unfold Q
    grind
  have t := OrderedRing.mul_le_mul_of_nonneg_right (three_steps E d h) q
  have l := Std.le_trans (certificate d h) t
  have m := OrderedRing.mul_le_mul_of_nonneg_left l
    (Std.le_of_lt (E.positive (d/2)))
  rw [← Semiring.mul_assoc, ← E.add, show d/2 + -(d/2) = 0 by grind,
    E.zero, Semiring.one_mul, Semiring.mul_one] at m
  exact m

/-- Choosing s equal to d/2 already suffices for either tail. -/
theorem direct_rate (d : K) (h : d ≤ 1) :
    d^2/4 ≤ (1+d)*(d/2) - (E.val (d/2)-1) := by
  have := quadratic E d h
  grind

/-- The same bound holds at a logarithmic tilt whenever it is given. -/
theorem log_rate (d s : K) (h : d ≤ 1) (logarithm : E.val s = 1+d) :
    d^2/4 ≤ (1+d)*s - d := by
  have a := support E s (d/2)
  rw [logarithm] at a
  have := quadratic E d h
  grind

theorem both_rates (a u v : K) (p : 0 < a) (h : a < 1)
    (up : E.val u = 1+a) (lo : E.val v = 1-a) :
    a^2/4 ≤ (1+a)*u-a ∧ a^2/4 ≤ (1-a)*v+a := by
  have l := log_rate E (-a) v (by grind) (by grind)
  exact ⟨log_rate E a u (by grind) up,by grind⟩

/-!
## An explicit averaging rule

Only expectations of bounded functions on the sample space are needed.
A finite nonempty list of outcomes supplies a concrete implementation.
Repeated entries are valid and count with multiplicity.
-/

structure Average (I K : Type) [Field K] [LE K] where
  read : (I → K) → K
  const : ∀ c, read (fun _ => c) = c
  add : ∀ f g, read (fun i => f i + g i) = read f + read g
  scale : ∀ a f, read (fun i => a*f i) = a*read f
  mono : ∀ f g, (∀ i, f i ≤ g i) → read f ≤ read g

variable {I : Type}

def uniform (xs : List I) (p : 0 < xs.length) : Average I K where
  read f := (1/(xs.length:K))*total xs f
  const c := by
    have t (ys : List I) : total ys (fun _ => c) = (ys.length:K)*c := by
      induction ys with
      | nil =>
        rw [total,List.length_nil,Semiring.natCast_zero,Semiring.zero_mul]
      | cons i ys ih =>
        rw [total,List.length_cons,Semiring.natCast_succ,ih]
        grind
    have h := OrderedRing.pos_natCast_of_pos (R := K) xs.length p
    have inv : 1/(xs.length:K)*(xs.length:K) = 1 := Field.div_mul_cancel (by grind)
    rw [t]
    grind
  add f g := by rw [total_add]; grind
  scale a f := by rw [total_scale]; grind
  mono f g h := by
    have l := Leverage.totalLe xs f g (fun i _ => h i)
    have a := OrderedRing.pos_natCast_of_pos (R := K) xs.length p
    have inv : 1/(xs.length:K) * (xs.length:K) = 1 := Field.div_mul_cancel (by grind)
    have b : 0 ≤ 1/(xs.length:K) := by
      by_cases u : 0 ≤ 1/(xs.length:K)
      · exact u
      have := OrderedRing.mul_nonpos_of_nonpos_of_nonneg
        (show 1/(xs.length:K) ≤ 0 by grind) (Std.le_of_lt a)
      grind
    exact OrderedRing.mul_le_mul_of_nonneg_left l b

variable (P : Average I K) (Y : I → K)

theorem mean_chord (s B c : K) (pos : 0 ≤ c) (inv : B*c = 1)
    (range : ∀ i, 0 ≤ Y i ∧ Y i ≤ B) (mean : P.read Y = 1) :
    P.read (fun i => E.val (s*(c*Y i))) ≤ E.val ((E.val s-1)*c) := by
  have z (i : I) : E.val (s*(c*Y i)) ≤ 1+(E.val s-1)*(c*Y i) := by
    have hi := OrderedRing.mul_le_mul_of_nonneg_left (range i).2 pos
    exact chord E _ _ (OrderedRing.mul_nonneg pos (range i).1) (by grind)
  have q := P.mono _ _ z
  rw [P.add (fun _ => 1) (fun i => (E.val s-1)*(c*Y i)),P.const,
    P.scale (E.val s-1) (fun i => c*Y i),P.scale c Y,mean,Semiring.mul_one] at q
  exact Std.le_trans q (E.tangent _)

theorem one_draw (d B c : K) (h : d ≤ 1) (pos : 0 ≤ c) (inv : B*c = 1)
    (range : ∀ i, 0 ≤ Y i ∧ Y i ≤ B) (mean : P.read Y = 1) :
    P.read (fun i => E.val ((d/2)*(Y i-(1+d))*c)) ≤
      E.val (-(d^2/4)*c) := by
  have a := mean_chord E P Y (d/2) B c pos inv range mean
  let z := -((1+d)*(d/2))*c
  have e (i : I) : E.val ((d/2)*(Y i-(1+d))*c) =
      E.val z * E.val ((d/2)*(c*Y i)) := by
    rw [← E.add]
    congr 1
    unfold z
    grind
  rw [funext e,P.scale (E.val z) (fun i => E.val ((d/2)*(c*Y i)))]
  have b := OrderedRing.mul_le_mul_of_nonneg_left a (Std.le_of_lt (E.positive z))
  rw [← E.add] at b
  have q := OrderedRing.mul_le_mul_of_nonneg_right (direct_rate E d h) pos
  apply Std.le_trans b
  apply monotone E
  unfold z
  grind

/-!
## Independent repetitions conditional on the matrix

The sample sum starts at zero. The recursion takes each expectation
using the same averaging rule, without passing previous observations to
the next draw. This is exactly the independence used in tensorization.
-/

def iid (P : Average I K) (Y : I → K) : Nat → (K → K) → K
  | 0, F => F 0
  | m+1, F => P.read (fun i => iid P Y m (fun x => F (Y i+x)))

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem iid_scale (m : Nat) (a : K) (F : K → K) :
    iid P Y m (fun x => a*F x) = a*iid P Y m F := by
  induction m generalizing F with
  | zero => rfl
  | succ m ih =>
    rw [iid,iid]
    have e (i : I) := ih (fun x => F (Y i + x))
    rw [funext e,P.scale]

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem iid_add (m : Nat) (F G : K → K) :
    iid P Y m (fun x => F x + G x) = iid P Y m F + iid P Y m G := by
  induction m generalizing F G with
  | zero => rfl
  | succ m ih =>
    rw [iid,iid,iid]
    have e (i : I) := ih (fun x => F (Y i + x)) (fun x => G (Y i + x))
    rw [funext e,P.add]

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem iid_mono (m : Nat) (F G : K → K) (h : ∀ x, F x ≤ G x) :
    iid P Y m F ≤ iid P Y m G := by
  induction m generalizing F G with
  | zero => exact h 0
  | succ m ih =>
    rw [iid,iid]
    exact P.mono _ _ (fun i => ih _ _ (fun x => h (Y i+x)))

def tilt (E : Exponential K) (d c : K) (m : Nat) (x : K) :=
  E.val ((d/2) * (x-(m:K)*(1+d))*c)

omit [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem step (d c : K) (m : Nat) :
    iid P Y (m+1) (tilt E d c (m+1)) =
      iid P Y m (tilt E d c m) *
      P.read (fun i => E.val ((d/2)*(Y i-(1+d))*c)) := by
  have e (i : I) (x : K) :
      tilt E d c (m+1) (Y i + x) =
      E.val ((d/2)*(Y i-(1+d))*c) * tilt E d c m x := by
    unfold tilt
    rw [← E.add,Semiring.natCast_succ]
    congr 1
    grind
  rw [iid,← P.scale]
  apply congrArg P.read
  funext i
  rw [funext (e i),iid_scale]
  grind

theorem tensor (d B c : K) (h : d ≤ 1) (pos : 0 ≤ c) (inv : B*c = 1)
    (range : ∀ i, 0 ≤ Y i ∧ Y i ≤ B) (mean : P.read Y = 1) (m : Nat) :
    iid P Y m (tilt E d c m) ≤ E.val (-(m:K)*(d^2/4)*c) := by
  have a := one_draw E P Y d B c h pos inv range mean
  have b : 0 ≤ P.read (fun i => E.val ((d/2)*(Y i-(1+d))*c)) := by
    have t := P.mono (fun _ => 0)
      (fun i => E.val ((d/2)*(Y i-(1+d))*c))
      (fun _ => Std.le_of_lt (E.positive _))
    rw [P.const] at t
    exact t
  induction m with
  | zero =>
    rw [iid,tilt,Semiring.natCast_zero]
    have s : (d/2) * (0-0*(1+d))*c = -(0:K)*(d^2/4)*c := by grind
    rw [s]
    exact Std.le_refl _
  | succ m ih =>
    rw [step]
    apply Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_right ih b)
    have up := OrderedRing.mul_le_mul_of_nonneg_left a
      (Std.le_of_lt (E.positive (-(m:K)*(d^2/4)*c)))
    rw [← E.add, show -(m:K)*(d^2/4)*c + -(d^2/4)*c =
      -((m+1:Nat):K)*(d^2/4)*c by rw [Semiring.natCast_succ]; grind] at up
    exact up

variable [DecidableLE K]

def bad (a : K) (m : Nat) (x : K) : K :=
  if (m:K)*(1+a) ≤ x then 1 else
  if x ≤ (m:K)*(1-a) then 1 else 0

theorem indicator (a c : K) (p : 0 < a) (pos : 0 ≤ c) (m : Nat) (x : K) :
    bad a m x ≤ tilt E a c m x + tilt E (-a) c m x := by
  have u := E.positive ((a/2)*(x-(m:K)*(1+a))*c)
  have v := E.positive ((-a/2)*(x-(m:K)*(1+(-a)))*c)
  have z : 0 ≤ a/2 := by grind
  unfold bad tilt
  split
  next h =>
    have q := OrderedRing.mul_nonneg
      (OrderedRing.mul_nonneg z (show 0 ≤ x-(m:K)*(1+a) by grind)) pos
    have := E.tangent ((a/2)*(x-(m:K)*(1+a))*c)
    grind
  next =>
    split
    next h =>
      have q := OrderedRing.mul_nonneg
        (OrderedRing.mul_nonneg z (show 0 ≤ (m:K)*(1-a)-x by grind)) pos
      have := E.tangent ((-a/2)*(x-(m:K)*(1+(-a)))*c)
      grind
    next => grind

theorem two_tails (a B c : K) (p : 0 < a) (h : a < 1)
    (pos : 0 ≤ c) (inv : B*c = 1)
    (range : ∀ i, 0 ≤ Y i ∧ Y i ≤ B) (mean : P.read Y = 1) (m : Nat) :
    iid P Y m (bad a m) ≤ 2*E.val (-(m:K)*(a^2/4)*c) := by
  have u := tensor E P Y a B c (Std.le_of_lt h) pos inv range mean m
  have v := tensor E P Y (-a) B c (by grind) pos inv range mean m
  rw [show (-a)^2 = a^2 by grind] at v
  have t := iid_mono P Y m _ _ (indicator E a c p pos m)
  rw [iid_add] at t
  grind

/-!
## The mixed matrix of Chapter 15

The conclusion concerns the two-sided deviation of the sum of the
row statistics. A separate equivalence identifies its event with a
deviation of the squared length for every nonempty list of row indices.
-/

variable {n r : Nat}

theorem uniform_rows (W : Mat K n r) (orth : Orthonormal W)
    (z : Vec K r) (unit : sq z = 1) (p : 0 < n)
    (a B : K) (apos : 0 < a) (small : a < 1) (bpos : 0 < B)
    (bound : ∀ i, (n:K)*sq (W i) ≤ B) (m : Nat) :
    iid (uniform (List.finRange n) (by rw [List.length_finRange]; exact p))
      (Walsh.rowValue W z) m (bad a m) ≤
      2*E.val (-((m:K)*a^2)/(4*B)) := by
  have u := Walsh.uniform_mean W orth z unit p
  have nz := OrderedRing.pos_natCast_of_pos (R := K) n p
  have inv : (1:K)/B*B = 1 := Field.div_mul_cancel (by grind)
  have pos : (0:K) ≤ 1/B := by
    by_cases h : (0:K) ≤ 1/B
    · exact h
    have := OrderedRing.mul_nonpos_of_nonpos_of_nonneg
      (show (1:K)/B ≤ 0 by grind) (Std.le_of_lt bpos)
    grind
  have div : -((m:K)*a^2)/(4*B)*(4*B) = -((m:K)*a^2) :=
    Field.div_mul_cancel (by grind)
  rw [show -((m:K)*a^2)/(4*B) = -(m:K)*(a^2/4)*(1/B) by grind]
  apply two_tails E _ _ a B (1/B) apos small pos (by grind)
    (Walsh.sampling_bounds W z unit B bound)
  change 1/((List.finRange n).length:K)*total (List.finRange n) (Walsh.rowValue W z) = 1
  rw [List.length_finRange]
  have j : ∀ v : K, v/(n:K)*(n:K) = v :=
    fun _ => Field.div_mul_cancel (by grind)
  have v := j (total (List.finRange n) (Walsh.rowValue W z))
  have f := j 1
  grind

theorem sketch_event (W : Mat K n r) (z : Vec K r) (xs : List (Fin n))
    (p : 0 < xs.length) (c a : K) (scale : (xs.length:K)*c^2 = (n:K)) :
    let t := Walsh.readings xs (fun i => c*dot (W i) z)
    bad a xs.length (total xs (Walsh.rowValue W z)) = 1 ↔
      1+a ≤ t ∨ t ≤ 1-a := by
  dsimp only
  let m := (xs.length:K)
  let v := total xs (Walsh.rowValue W z)
  have h : 0 < m := OrderedRing.pos_natCast_of_pos _ p
  have e : v/m*m = v := Field.div_mul_cancel (by grind)
  have up : m*(1+a) ≤ v ↔ 1+a ≤ v/m := by
    constructor
    · intro u
      by_cases l : 1+a ≤ v/m
      · exact l
      have := OrderedRing.mul_lt_mul_of_pos_left (show v/m < 1+a by grind) h
      grind
    · intro u
      have := OrderedRing.mul_le_mul_of_nonneg_left u (Std.le_of_lt h)
      grind
  have lo : v ≤ m*(1-a) ↔ v/m ≤ 1-a := by
    constructor
    · intro u
      by_cases l : v/m ≤ 1-a
      · exact l
      have := OrderedRing.mul_lt_mul_of_pos_left (show 1-a < v/m by grind) h
      grind
    · intro u
      have := OrderedRing.mul_le_mul_of_nonneg_left u (Std.le_of_lt h)
      grind
  rw [Walsh.empirical_mean W z xs p c scale]
  unfold bad
  change (if m*(1+a) ≤ v then (1:K) else if v ≤ m*(1-a) then 1 else 0) = 1 ↔
    1+a ≤ v/m ∨ v/m ≤ 1-a
  split <;> grind

end C26.Deviation
