import C26Lab.Locations
import C26Lab.Energy
import C26Lab.Fourth

set_option warningAsError true

namespace C26.Binary

open Std Lean.Grind C26.StdKernel C26.Fourth C26.Tilt
attribute [local instance] Semiring.natCast

/-!
# Chapter 13. A lower tail from first principles

The scalar hypotheses isolate four laws of the exponential and the
Archimedean property of the underlying ordered field. The randomness
below consists exclusively of independent signs in a finite rectangular
array. The code works with the sum of the squared row outputs, so it
does not need to take a square root of the row count.
-/

theorem even (k : Nat) : cfEvenProd k = 2^k * cfFact k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [cfEvenProd,ih,cfFact,Nat.pow_succ]
    grind

theorem coefficients (k : Nat) : 2^k * cfFact k ≤ cfFact (2*k) := by
  rw [← even]
  exact cfCosh k

variable {K : Type} [Field K] [LE K] [LT K]
  [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

def Arch (K : Type) [Field K] [LT K] : Prop :=
  ∀ a b : K, 0 < a → ∃ n : Nat, b < (n:K)*a

variable (E : Exponential K)

theorem quadratic_steps (n : Nat) (x : K) (hx : 0 ≤ x) :
    1+(n:K)*x+(n:K)*(n-1:K)*x^2/2 ≤ E.val ((n:K)*x) := by
  induction n with
  | zero =>
    rw [Semiring.natCast_zero,Semiring.zero_mul,E.zero]
    grind
  | succ n ih =>
    have step := OrderedRing.mul_le_mul_of_nonneg_right ih
      (show 0 ≤ 1+x by grind)
    have tangent := OrderedRing.mul_le_mul_of_nonneg_left (E.tangent x)
      (Std.le_of_lt (E.positive ((n:K)*x)))
    have c : 0 ≤ (n:K)*(n-1:K) := by
      cases n with
      | zero => rw [Semiring.natCast_zero]; grind
      | succ k =>
        have := OrderedRing.natCast_nonneg (R := K) (a := k)
        rw [Semiring.natCast_succ]
        exact OrderedRing.mul_nonneg (by grind) (by grind)
    have := OrderedRing.mul_nonneg c
      (OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a := x)) hx)
    rw [Semiring.natCast_succ,show ((n:K)+1)*x=(n:K)*x+x by grind,E.add]
    grind

theorem quadratic (arch : Arch K) (u : K) (hu : 0 ≤ u) :
    1+u+u^2/2 ≤ E.val u := by
  by_cases done : 1+u+u^2/2 ≤ E.val u
  · exact done
  have sq := OrderedRing.sq_nonneg (a := u)
  obtain ⟨n,h⟩ := arch (1+u+u^2/2-E.val u) (u^2/2) (by grind)
  have hn : 0 < (n:K) := by
    have := OrderedRing.natCast_nonneg (R := K) (a := n)
    by_cases p : (n:K) = 0
    · rw [p] at h
      grind
    · grind
  let x := u/(n:K)
  have hu' : (n:K)*x = u := by
    unfold x
    have : u/(n:K)*(n:K) = u := Field.div_mul_cancel (by grind)
    grind
  have hx : 0 ≤ x := by
    by_cases l : 0 ≤ x
    · exact l
    have := OrderedRing.mul_lt_mul_of_pos_left (show x < 0 by grind) hn
    grind
  have step := quadratic_steps E n x hx
  rw [hu'] at step
  have t := OrderedRing.mul_le_mul_of_nonneg_left step (Std.le_of_lt hn)
  rw [← hu'] at t h
  grind

theorem remainder (arch : Arch K) (u : K) (hu : 0 ≤ u) :
    E.val (-u) ≤ 1-u+u^2/2 ∧
      (0 < u → E.val (-u) < 1-u+u^2/2) := by
  have q := quadratic E arch u hu
  have lo : 0 ≤ 1-u+u^2/2 := by
    have := OrderedRing.sq_nonneg (a := u-1)
    grind
  have m := OrderedRing.mul_le_mul_of_nonneg_left q lo
  have inv := E.add u (-u)
  rw [show u + -u = 0 by grind,E.zero] at inv
  have t := E.positive u
  constructor
  · have := OrderedRing.sq_nonneg (a := u^2)
    by_cases e : E.val (-u) ≤ 1-u+u^2/2
    · exact e
    have := OrderedRing.mul_lt_mul_of_pos_right
      (show 1-u+u^2/2 < E.val (-u) by grind) t
    grind
  · intro p
    have v := OrderedRing.mul_pos p p
    have w := OrderedRing.mul_pos v v
    by_cases e : E.val (-u) < 1-u+u^2/2
    · exact e
    have := OrderedRing.mul_le_mul_of_nonneg_right
      (show 1-u+u^2/2 ≤ E.val (-u) by grind) (Std.le_of_lt t)
    grind

theorem optimum (e l : K) (he : 0 < e) :
    0 < e/3 ∧ -(e^2)/6 ≤ -l*e+3*l^2/2 ∧
    (-l*e+3*l^2/2 = -(e^2)/6 ↔ l = e/3) := by
  have := OrderedRing.sq_nonneg (a := 3*l-e)
  have nz : (3*l-e)^2 = 0 → 3*l-e = 0 := by
    intro z
    by_cases e : 3*l-e = 0
    · exact e
    · have := Field.mul_inv_cancel e
      grind
  grind

/-! The averaging operators are defined by finite recursion. -/

theorem fair_order (xs : List K) (f g : K → K) (le : ∀ z, f z ≤ g z) :
    fair xs f ≤ fair xs g := by
  induction xs generalizing f g with
  | nil => exact le 0
  | cons x xs ih =>
    rw [fair,fair]
    apply ih
    intro z
    have a := le (z+x)
    have b := le (z-x)
    grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem fair_mul (xs : List K) (c : K) (f : K → K) :
    fair xs (fun z => c * f z) = c * fair xs f := by
  simpa only [Semiring.zero_mul,Semiring.add_zero] using fair_linear xs c 0 f f

theorem one_row (arch : Arch K) (xs : List K) (unit : powerSum 2 xs = 1)
    (l : K) (pos : 0 ≤ l) :
    fair xs (fun z => E.val (-(l*z^2))) ≤ E.val (-l + 3*l^2/2) := by
  let f := fun z : K => 1 * (1:K) + 1 * ((-l)*z^2 + (l^2/2)*z^4)
  have step (z : K) : E.val (-(l*z^2)) ≤ f z := by
    have h := (remainder E arch (l*z^2)
      (OrderedRing.mul_nonneg pos OrderedRing.sq_nonneg)).1
    unfold f
    grind
  have upper := fair_order xs _ _ step
  have eq : fair xs f = 1-l+l^2/2*(3-2*powerSum 4 xs) := by
    unfold f
    rw [fair_linear xs 1 1 (fun _ => 1) (fun z => (-l)*z^2 + (l^2/2)*z^4),
      fair_const, fair_linear xs (-l) (l^2/2) (fun z => z^2) (fun z => z^4),
      fair_second, fair_fourth, unit]
    grind
  have lower := OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a := l))
    (fourth_nonnegative xs)
  have tan := E.tangent (-l+3*l^2/2)
  grind

def rows (xs : List K) (m : Nat) (f : K → K) : K :=
  match m with
  | 0 => f 0
  | k+1 => fair xs (fun z => rows xs k (fun s => f (s + z^2)))

theorem rows_order (xs : List K) (m : Nat) (f g : K → K)
    (le : ∀ s, f s ≤ g s) : rows xs m f ≤ rows xs m g := by
  induction m generalizing f g with
  | zero => exact le 0
  | succ k ih =>
    rw [rows, rows]
    apply fair_order
    exact fun z => ih _ _ (fun s => le (s+z^2))

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem rows_mul (xs : List K) (m : Nat) (c : K) (f : K → K) :
    rows xs m (fun s => c * f s) = c * rows xs m f := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    rw [rows,rows,←fair_mul]
    apply congrArg (fair xs)
    funext z
    exact ih (fun s => f (s+z^2))

theorem many_rows (arch : Arch K) (xs : List K) (unit : powerSum 2 xs = 1)
    (l : K) (pos : 0 ≤ l) (m : Nat) :
    rows xs m (fun s => E.val (-(l*s))) ≤ E.val ((m:K)*(-l+3*l^2/2)) := by
  let a := -l+3*l^2/2
  induction m with
  | zero =>
    rw [rows,Semiring.natCast_zero,Semiring.zero_mul,Semiring.mul_zero,
        show -(0:K) = 0 by grind]
    exact Std.le_refl _
  | succ m ih =>
    have point (z : K) :
        rows xs m (fun s => E.val (-(l*(s+z^2)))) ≤
        E.val ((m:K)*a)*E.val (-(l*z^2)) := by
      have add (s : K) : E.val (-(l*(s+z^2))) =
          E.val (-(l*z^2)) * E.val (-(l*s)) := by
        rw [← E.add]
        congr 1
        grind
      simp only [add]
      rw [rows_mul xs m _ (fun s => E.val (-(l*s)))]
      have b := OrderedRing.mul_le_mul_of_nonneg_left ih
        (Std.le_of_lt (E.positive (-(l*z^2))))
      unfold a
      grind
    have b := fair_order xs _ _ point
    rw [fair_mul] at b
    have c := OrderedRing.mul_le_mul_of_nonneg_left (one_row E arch xs unit l pos)
      (Std.le_of_lt (E.positive ((m:K)*a)))
    change rows xs (m+1) _ ≤ E.val (((m+1:Nat):K)*a)
    rw [rows,Semiring.natCast_succ,show ((m:K)+1)*a = (m:K)*a + a by grind,E.add]
    exact Std.le_trans b c

section
variable [DecidableLE K]

def miss (m : Nat) (e s : K) : K :=
  if s ≤ (m:K)*(1-e) then 1 else 0

theorem lower_tail (arch : Arch K) (xs : List K) (unit : powerSum 2 xs = 1)
    (m : Nat) (e : K) (he : 0 < e) :
    rows xs m (miss m e) ≤ E.val (-(m:K)*e^2/6) := by
  let l := e/3
  have hl : 0 ≤ l := by unfold l; grind
  let b := (m:K)*(1-e)
  have point (s : K) : miss m e s ≤ E.val (l*b)*E.val (-(l*s)) := by
    rw [← E.add]
    unfold miss
    split
    · rename_i le
      have v := OrderedRing.mul_le_mul_of_nonneg_left le hl
      have t := monotone E 0 (l*b + -(l*s)) (by unfold b; grind)
      rwa [E.zero] at t
    · exact Std.le_of_lt (E.positive _)
  have left := rows_order xs m _ _ point
  rw [rows_mul] at left
  have right := OrderedRing.mul_le_mul_of_nonneg_left (many_rows E arch xs unit l hl m)
    (Std.le_of_lt (E.positive (l*b)))
  rw [← E.add,show l*b + (m:K)*(-l+3*l^2/2) = -(m:K)*e^2/6 by unfold l b; grind] at right
  exact Std.le_trans left right

def axis (K : Type) [Field K] (i j : Nat) :=
  List.replicate i (0:K) ++ (1:K) :: List.replicate j (0:K)

omit [DecidableLE K] in
theorem pad (i : Nat) (xs : List K) (f : K → K) :
    fair (List.replicate i (0:K) ++ xs) f = fair xs f := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [List.replicate_succ, List.cons_append, fair]
    have eq : (fun t : K => (f (t+0) + f (t-0))/2) = f := by
      funext t
      rw [Semiring.add_zero, show t-0=t by grind]
      grind
    rw [eq,ih]

omit [DecidableLE K] in
theorem single (i j : Nat) (f : K → K) :
    fair (axis K i j) (fun z => f (z^2)) = f 1 := by
  rw [axis,pad,fair]
  have reduce := pad j [] (fun t : K => (f ((t+1)^2)+f ((t-1)^2))/2)
  simp only [List.append_nil,fair] at reduce
  rw [reduce]
  rw [show ((0:K)+1)^2 = 1 by grind, show ((0:K)-1)^2 = 1 by grind]
  grind

omit [DecidableLE K] in
theorem exact_rows (i j m : Nat) (f : K → K) :
    rows (axis K i j) m f = f (m:K) := by
  induction m generalizing f with
  | zero => rw [rows,Semiring.natCast_zero]
  | succ m ih =>
    rw [rows, Semiring.natCast_succ]
    simp only [ih]
    exact single i j (fun z => f ((m:K)+z))

theorem axis_tail (i j m : Nat) (hm : 0 < m) (e : K) (he : 0 < e) :
    rows (axis K i j) m (miss m e) = 0 ∧
      0 < E.val (-(m:K)*e^2/6) := by
  rw [exact_rows]
  refine ⟨?_,E.positive _⟩
  have := OrderedRing.mul_pos (cast_positive K m hm) he
  unfold miss
  split <;> grind

omit [DecidableLE K] in
theorem losses (arch : Arch K) (l : K) (p : 0 < l) :
    E.val (-l) < 1-l + l^2/2 ∧
      (1-l+3*l^2/2)-(1-l+l^2/2) = l^2 ∧ 0 < l^2 := by
  have a := (remainder E arch l (Std.le_of_lt p)).2 p
  have b := OrderedRing.mul_pos p p
  grind

end

/-! A uniform estimate after taking a net of a fixed subspace. -/

open Risk

theorem sign_budget {Ω X : Type} (p : Law Ω K)
    (tests : List X) (size : tests.length ≤ 9^8)
    (bad : X → Ω → Bool)
    (onePoint : ∀ x ∈ tests, p.read (fun w => Locations.one (bad x w)) ≤
      2*E.val (-(3316/128))) :
    16*p.read (Locations.someFail tests bad) ≤ 1 := by
  have h := Locations.union p bad tests _ onePoint
  have k := iterateBound E 37 (7/10) 1 2 (by grind) (by grind)
    (by have := seven_tenths E; grind)
  have m := monotone E (((37:Nat):K)*(7/10)) (3316/128) (by grind)
  have inv := E.add (3316/128) (-(3316/128))
  rw [show (3316:K)/128 + -(3316/128) = 0 by grind,E.zero] at inv
  have z : 2^37 ≤ E.val (3316/128) := by grind
  have b := OrderedRing.mul_le_mul_of_nonneg_right z
    (Std.le_of_lt (E.positive (-(3316/128))))
  have count : (tests.length:K) ≤ ((9^8:Nat):K) :=
    (Energy.cast_order K _ _).mpr size
  have v := OrderedRing.mul_le_mul_of_nonneg_right count
    (Std.le_of_lt (E.positive (-(3316/128))))
  have := E.positive (-(3316/128))
  grind

/-!
## Twelve rows on two equal coordinates

The unscaled row output is ±2 or zero. The four equally likely
inputs give two ways to obtain zero energy and two to obtain four.
Keep the vector (1,1) unnormalized and test the average at one,
half its true squared norm. Halfway ties count as lower failures.
-/

theorem pair_mean (f : K → K) :
    fair [1,1] (fun z => f (z^2)) = (f 0 + f 4)/2 := by
  simp only [fair]
  rw [show ((0:K)+1+1)^2 = 4 by grind,
      show ((0:K)+1-1)^2 = 0 by grind,
      show ((0:K)-1+1)^2 = 0 by grind,
      show ((0:K)-1-1)^2 = 4 by grind]
  grind

theorem pair_step (m : Nat) (f : K → K) :
    rows [1,1] (m+1) f =
      (rows [1,1] m f + rows [1,1] m (fun s => f (s+4)))/2 := by
  rw [rows]
  have e := pair_mean (fun z => rows [1,1] m (fun s => f (s+z)))
  simpa only [Semiring.add_zero] using e

def tally (threshold : Nat) : Nat → Nat → Nat
  | 0, a => if a ≤ threshold then 1 else 0
  | m+1, a => tally threshold m a + tally threshold m (a+4)

variable [DecidableLE K]

def below (t a : Nat) (s : K) : K :=
  if s + (a:K) ≤ (t:K) then 1 else 0

theorem pair_law (t m a : Nat) :
    (2:K)^m * rows [1,1] m (below t a) = (tally t m a:K) := by
  induction m generalizing a with
  | zero =>
    rw [rows,tally]
    simp only [below,show 0+(a:K) = a by grind,Energy.cast_order]
    by_cases h : a ≤ t
    · simp only [h,ite_true,Semiring.natCast_one]; grind
    · simp only [h,ite_false,Semiring.natCast_zero]; grind
  | succ m ih =>
    have step : (fun s : K => below t a (s+4)) = below t (a+4) := by
      funext s
      unfold below
      rw [Semiring.natCast_add, show s+4+(a:K) = s+((a:K)+((4:Nat):K)) by grind]
    rw [pair_step,step,tally,Semiring.natCast_add,←ih,←ih,Semiring.pow_succ]
    grind

theorem count_twelve : tally 12 12 0 = 299 ∧ tally 11 12 0 = 79 := by
  decide +kernel

theorem twelve :
    (4096:K) * rows [1,1] 12 (below 12 0) = 299 ∧
    (4096:K) * rows [1,1] 12 (below 11 0) = 79 := by
  have a := pair_law (K := K) 12 12 0
  have b := pair_law (K := K) 11 12 0
  rw [count_twelve.1] at a
  rw [count_twelve.2] at b
  grind

/-! A change of scale couples the two histograms without a second
enumeration. Each increment of four on (1,1) becomes an increment of
forty-eight above a baseline of one on (3,4). -/

omit [DecidableLE K] in
theorem shifted_mean (f : K → K) :
    fair [3,4] (fun z => f (z^2)) = (f 1 + f 49)/2 := by
  simp only [fair]
  rw [show ((0:K)+4+3)^2 = 49 by grind,
      show ((0:K)+4-3)^2 = 1 by grind,
      show ((0:K)-4+3)^2 = 1 by grind,
      show ((0:K)-4-3)^2 = 49 by grind]
  grind

omit [DecidableLE K] in
theorem shifted_law (m : Nat) (f : K → K) :
    rows [3,4] m f = rows [1,1] m (fun s => f ((m:K) + 12*s)) := by
  induction m generalizing f with
  | zero =>
    rw [rows,rows,Semiring.natCast_zero]
    congr 1
    grind
  | succ m ih =>
    rw [rows,pair_step,Semiring.natCast_succ]
    have e := shifted_mean (fun z => rows [3,4] m (fun s => f (s+z)))
    rw [e,ih,ih]
    have a (s : K) : (m:K) + 12*s + 1 = (m:K)+1+12*s := by grind
    have b (s : K) : (m:K) + 12*s + 49 = (m:K)+1+12*(s+4) := by grind
    simp only [a,b]

omit [DecidableLE K] in
theorem support (m : Nat) (f g : K → K)
    (point : ∀ k : Nat, f (4*(k:K)) = g (4*(k:K))) :
    rows [1,1] m f = rows [1,1] m g := by
  induction m generalizing f g with
  | zero =>
    have t := point 0
    rw [Semiring.natCast_zero,Semiring.mul_zero] at t
    exact t
  | succ m ih =>
    rw [pair_step,pair_step,ih f g point]
    have e (k : Nat) : f (4*(k:K)+4) = g (4*(k:K)+4) := by
      rw [show 4*(k:K)+4 = 4*((k+1:Nat):K) by rw [Semiring.natCast_succ]; grind]
      exact point _
    rw [ih (fun s => f (s+4)) (fun s => g (s+4)) e]

omit [DecidableLE K] in
theorem cutoff (k : Nat) :
    ((12:K) + 48*(k:K) ≤ 150 ↔ k ≤ 2) ∧
    (12:K) + 48*(k:K) ≠ 150 ∧ (4*(k:K) ≤ 11 ↔ k ≤ 2) := by
  by_cases h : k ≤ 2
  · have t := (Energy.cast_order K k 2).mpr h
    grind
  · have t := (Energy.cast_order K 3 k).mpr (by omega)
    grind

theorem shifted_twelve :
    (4096:K)*rows [3,4] 12 (below 150 0) = 79 := by
  rw [shifted_law]
  have e : rows [1,1] 12 (fun s => below 150 0 (((12:Nat):K)+12*s)) =
      rows [1,1] 12 (below 11 0) := by
    apply support
    intro k
    have t := cutoff (K := K) k
    unfold below
    split <;> split <;> grind
  rw [e]
  exact twelve.2

end C26.Binary
