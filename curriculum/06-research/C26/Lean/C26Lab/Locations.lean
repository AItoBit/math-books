import C26StdKernel
import C26Lab.Risk
import C26Lab.Tilt
import C26Lab.Trace

set_option warningAsError true

namespace C26.Locations

open Std Lean.Grind
attribute [local instance] Semiring.natCast

/-!
# Chapter 11. Distances on a fixed file

Locations are labels. Distinct labels may have the same vector. The
enumeration gives each unordered pair its unique increasing orientation
before checking whether its distance is zero. A failure at several pairs
costs at most the sum of the individual probabilities, even when all
pairs use the very same random matrix.
-/

-- Work with the list enumerated by the inline proposition.
abbrev pairs := C26.StdKernel.cfPairs

theorem precisely (i j n : Nat) :
    (i,j) ∈ pairs n ↔ i < j ∧ j < n := (C26.StdKernel.cfPairsFormula n).2.1 i j

theorem twice (n : Nat) : 2*(pairs n).length+n = n^2 :=
  (C26.StdKernel.cfPairsFormula n).1

section

variable {Ω I R : Type} [CommRing R] [LE R] [LT R]
  [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def one (b : Bool) : Nat := if b then 1 else 0

def someFail (tests : List I) (bad : I → Ω → Bool) (w : Ω) :=
  one (tests.any (fun i => bad i w))

open Risk

theorem union (p : Law Ω R) (bad : I → Ω → Bool) (tests : List I)
    (a : R) (bound : ∀ i ∈ tests, p.read (fun w => one (bad i w)) ≤ a) :
    p.read (someFail tests bad) ≤ (tests.length:R)*a := by
  induction tests with
  | nil =>
    change p.read (fun _ => 0) ≤ ((0:Nat):R)*a
    rw [p.constant,Semiring.natCast_zero,Semiring.zero_mul]
    exact Std.le_refl _
  | cons i xs ih =>
    let f := fun w => one (bad i w)
    let g := someFail xs bad
    have hf : Bounded f := ⟨1,fun w => by unfold f one; split <;> omega⟩
    have hg : Bounded g := ⟨1,fun w => by unfold g someFail one; split <;> omega⟩
    have sum : Bounded (fun w => f w + g w) := by
      refine ⟨2,fun w => ?_⟩
      change f w + g w ≤ 2
      unfold f g someFail one
      split <;> split <;> omega
    have step (w : Ω) : someFail (i::xs) bad w ≤ f w + g w := by
      have h (u v : Bool) : one (u || v) ≤ one u + one v := by
        cases u <;> cases v <;> decide
      exact h (bad i w) (xs.any (fun j => bad j w))
    have l := p.mono _ _ sum step
    rw [p.add f g hf hg] at l
    have v : p.read f ≤ a := bound i (by simp)
    have t : p.read g ≤ (xs.length:R)*a :=
      ih (fun j hj => bound j (List.mem_cons_of_mem _ hj))
    rw [List.length_cons,Semiring.natCast_succ]
    grind

/-- One use for information about pairs of failures. This bound
requires a lower estimate on their intersection within each block,
with no condition at all between different blocks. -/
theorem matched (p : Law Ω R) (f g : I → Ω → Bool)
    (blocks : List I) (a b : R)
    (left : ∀ i ∈ blocks, p.read (fun w => one (f i w)) ≤ a)
    (right : ∀ i ∈ blocks, p.read (fun w => one (g i w)) ≤ a)
    (joint : ∀ i ∈ blocks, b ≤ p.read (fun w => one (f i w && g i w))) :
    p.read (someFail blocks (fun i w => f i w || g i w)) ≤
      (blocks.length:R)*(2*a-b) := by
  apply union
  intro i hi
  have bounded (h : Ω → Bool) : Bounded (fun w => one (h w)) :=
    ⟨1,fun w => by change one (h w) ≤ 1; unfold one; split <;> omega⟩
  have e (x y : Bool) :
      one (x || y) + one (x && y) = one x + one y := by
    cases x <;> cases y <;> decide
  have eq : p.read (fun w => one (f i w || g i w) + one (f i w && g i w)) =
      p.read (fun w => one (f i w) + one (g i w)) :=
    congrArg p.read (funext (fun w => e (f i w) (g i w)))
  rw [p.add _ _ (bounded (fun w => f i w || g i w))
    (bounded (fun w => f i w && g i w)),p.add _ _ (bounded (f i)) (bounded (g i))] at eq
  have hl := left i hi
  have hr := right i hi
  have hj := joint i hi
  grind

theorem shared_draw (p : Law Ω R) (bad : (Nat × Nat) → Ω → Bool)
    (n : Nat) (a : R)
    (bound : ∀ i j, i < j → j < n → p.read (fun w => one (bad (i,j) w)) ≤ 2*a) :
    p.read (someFail (pairs n) bad) ≤ ((n:R)^2 - n)*a := by
  have h := union p bad (pairs n) (2*a) (by
    rintro ⟨i,j⟩ h
    have e := (precisely i j n).mp h
    exact bound i j e.1 e.2)
  have eq := congrArg (fun x : Nat => (x:R)) (twice n)
  simp only [Semiring.natCast_add,Semiring.natCast_mul,
    Semiring.natCast_pow] at eq
  rw [show ((n:R)^2 - n)*a = ((pairs n).length:R)*(2*a) by grind]
  exact h

end

section
open Risk Tilt

variable {Ω K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

theorem simplex (p : Law Ω K) (E : Exponential K)
    (bad : (Nat × Nat) → Ω → Bool)
    (h : ∀ i j, i < j → j < 101 →
      p.read (fun w => one (bad (i,j) w)) ≤ 2*E.val (-(448/32))) :
    100*p.read (someFail (pairs 101) bad) ≤ 1 := by
  have t := shared_draw p bad 101 (E.val (-(448/32))) h
  have u := iterateBound E 20 (7/10) 1 2 (by grind) (by grind)
    (by have := seven_tenths E; grind)
  rw [show ((20:Nat):K)*(7/10) = 448/32 by grind] at u
  have inv := E.add (448/32) (-(448/32))
  rw [show (448:K)/32 + -(448/32) = 0 by grind,E.zero] at inv
  have b := OrderedRing.mul_le_mul_of_nonneg_right u
    (Std.le_of_lt (E.positive (-(448/32))))
  have := E.positive (-(448/32))
  grind

end
/-!
## Exercise 11.4. A metric on the file and a kernel on its span

Use the integer-scaled projection so that the column identities can be
checked even in a commutative ring. The normalization will use an
explicit inverse of the dimension. No rank or spectral theorem is needed.
-/

section
open Trace

variable {R : Type} [CommRing R] {d : Nat}

theorem total_const {I : Type} (xs : List I) (a : R) :
    total xs (fun _ => a) = (xs.length:R)*a := by
  induction xs with
  | nil => simp only [total,List.length_nil,Semiring.natCast_zero,Semiring.zero_mul]
  | cons x xs ih =>
    rw [total,List.length_cons,Semiring.natCast_succ,ih]
    grind

theorem constants (d : Nat) (a : R) :
    sum (n := d) (fun _ => a) = (d:R)*a := by
  rw [sum,total_const,List.length_finRange]

theorem single (i : Fin d) : sum (unit (R := R) i) = 1 := by
  simpa only [Semiring.mul_one] using sum_unit i (fun _ => (1:R))

def centered (i j : Fin d) : R := (d:R)*unit i j + (-1)*1

theorem symmetric (i j : Fin d) :
    centered (R := R) i j = centered j i := by
  simp only [centered,unit,eq_comm (a := j) (b := i)]

theorem row (i : Fin d) :
    sum (fun j => centered (R := R) i j) = 0 := by
  unfold centered
  rw [sum_mix (d:R) (-1) (unit i) (fun _ => 1),single,constants]
  grind

theorem clears (x : Vec R d) (i : Fin d) :
    sum (fun j => centered i j * x j) = (d:R)*x i - sum x := by
  have step (j : Fin d) :
      centered i j * x j = (d:R) * (unit i j * x j) + (-1)*x j := by
    unfold centered
    grind
  simp only [step]
  rw [sum_mix (d:R) (-1) (fun j => unit i j * x j) x,sum_unit]
  grind

theorem gram (i j : Fin d) :
    sum (fun t => centered (R := R) t i * centered t j) =
      (d:R)*centered j i := by
  have k (t : Fin d) : centered (R := R) t i * centered t j =
      centered i t * centered j t :=
    by rw [symmetric t i,symmetric t j]
  rw [show (fun t => centered (R := R) t i * centered t j) = _ from funext k]
  rw [clears (centered j) i,row]
  grind

theorem column (i : Fin d) :
    sum (fun t => (centered (R := R) t i)^2) = (d:R)*(d-1:R) := by
  have e := gram (R := R) i i
  simp only [Semiring.pow_two]
  rw [e]
  simp only [centered,unit,ite_true]
  grind

theorem difference (i j : Fin d) (a : i ≠ j) :
    sum (fun t => (centered (R := R) t i - centered t j)^2) =
      2*(d:R)^2 := by
  have e (t : Fin d) : (centered (R := R) t i - centered t j)^2 =
      1 * ((1:R)*(centered t i)^2 + 1*(centered t j)^2) +
      (-2)*(centered t i * centered t j) := by grind
  rw [show (fun t => (centered (R := R) t i - centered t j)^2) = _ from funext e]
  rw [sum_mix 1 (-2) (fun t => 1*(centered t i)^2 + 1*(centered t j)^2)
    (fun t => centered t i * centered t j),
    sum_mix 1 1 (fun t => (centered t i)^2) (fun t => (centered t j)^2),
    column,column,gram]
  simp only [centered,unit,ite_eq_right (Ne.symm a)]
  grind

def project (h : R) (x : Vec R d) : Vec R d := fun i => x i - h*sum x

theorem scaled (h : R) (inv : (d:R)*h = 1) (x : Vec R d) (i : Fin d) :
    h*sum (fun j => centered i j * x j) = project h x i := by
  rw [clears]
  unfold project
  grind

theorem killed (h : R) (inv : (d:R)*h = 1) :
    project h (d := d) (fun _ => 1) = fun _ => 0 := by
  funext i
  unfold project
  rw [constants]
  grind

theorem range_iff (h : R) (inv : (d:R)*h = 1) (x : Vec R d) :
    sum (project h x) = 0 ∧ project h (project h x) = project h x ∧
      (project h x = x ↔ sum x = 0) := by
  have z : sum (project h x) = 0 := by
    have e (i : Fin d) : project h x i = 1*x i + (-h)*sum x := by
      unfold project
      grind
    rw [funext e,sum_mix 1 (-h) x (fun _ => sum x),constants]
    grind
  have fix (y : Vec R d) (e : sum y = 0) : project h y = y := by
    funext i
    unfold project
    rw [e]
    grind
  refine ⟨z,fix _ z,?_,fix x⟩
  intro e
  rwa [e] at z

theorem on_axes (h : R) (inv : (d:R)*h = 1) (i j : Fin d) :
    sum (fun t => (project h (unit i) t)^2) = 1-h ∧
    (fun t => project h (unit i) t - project h (unit j) t) =
      fun t => unit (R := R) i t - unit j t := by
  have e (t : Fin d) : (project h (unit i) t)^2 =
      h^2 * (centered t i)^2 := by
    unfold project
    rw [single, symmetric]
    unfold centered
    grind
  constructor
  · rw [funext e,sum_scale,column]
    grind
  · funext t
    unfold project
    rw [single,single]
    grind

theorem linear (h a b : R) (x y : Vec R d) :
    project h (fun i => a*x i+b*y i) =
      fun i => a*project h x i + b*project h y i := by
  funext i
  unfold project
  rw [sum_mix]
  grind

theorem orthogonal (h : R) (x y : Vec R d) (hy : sum y = 0) :
    sum (fun i => (x i-project h x i)*y i) = 0 := by
  have e (i : Fin d) : (x i-project h x i)*y i = (h*sum x)*y i := by
    unfold project
    grind
  rw [funext e,sum_scale,hy]
  grind

theorem generated (d : Nat) :
    (fun i : Fin d => sum (fun j => unit (R := R) j i)) =
      fun _ => 1 := by
  funext i
  rw [show (fun j => unit (R := R) j i) = unit i by
    funext j; simp only [unit,eq_comm (a := j) (b := i)]]
  exact single _

end

section
open Trace Tilt Risk
variable {K Ω X : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

theorem obstruction {d : Nat} (h : K) (inv : (d:K)*h = 1)
    (hd : 0 < (d:K)) (e : K) (he : e < 1) :
    let x : Vec K d := fun _ => 1
    sum (fun i => (project h x i)^2) < (1-e)*sum (fun i => (x i)^2) := by
  dsimp only
  rw [killed h inv,constants,constants]
  have := OrderedRing.mul_pos (show 0 < 1-e by grind) hd
  grind

/-- A difference and any nonzero multiple have the same relative test. -/
theorem same_ray (a b e c : K) (hc : 0 < c) :
    ((1-e)*(c*a) ≤ c*b ∧ c*b ≤ (1+e)*(c*a)) ↔
    ((1-e)*a ≤ b ∧ b ≤ (1+e)*a) := by
  constructor
  · rintro ⟨l,u⟩
    constructor
    · by_cases h : (1-e)*a ≤ b
      · exact h
      have := OrderedRing.mul_lt_mul_of_pos_left (show b < (1-e)*a by grind) hc
      grind
    · by_cases h : b ≤ (1+e)*a
      · exact h
      have := OrderedRing.mul_lt_mul_of_pos_left (show (1+e)*a < b by grind) hc
      grind
  · rintro ⟨l,u⟩
    have v := OrderedRing.mul_le_mul_of_nonneg_left l (Std.le_of_lt hc)
    have w := OrderedRing.mul_le_mul_of_nonneg_left u (Std.le_of_lt hc)
    grind

omit [LT K] [LawfulOrderLT K] [OrderedRing K] in
/-- The simultaneous event allows both the query and the answer to be
chosen after seeing the sketch. The original comparator can be arbitrary. -/
theorem neighbor (f g : X → X → K) (e : K)
    (band : ∀ q x, (1-e)*f q x ≤ g q x ∧ g q x ≤ (1+e)*f q x)
    (q z : X) (best : ∀ x, g q z ≤ g q x) (x : X) :
    (1-e)*f q z ≤ (1+e)*f q x :=
  Std.le_trans (band q z).1 (Std.le_trans (best x) (band q x).2)

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem no_pairs (p : Law Ω K) (bad : (Nat × Nat) → Ω → Bool)
    (n : Nat) (h : n < 2) :
    p.read (someFail (pairs n) bad) = 0 := by
  have e : pairs n = [] := by
    have : n=0 ∨ n=1 := by omega
    rcases this with rfl|rfl <;> rfl
  rw [e]
  change p.read (fun _ => 0) = 0
  rw [p.constant,Semiring.natCast_zero]

theorem pair_threshold (p : Law Ω K) (E : Exponential K)
    (bad : (Nat × Nat) → Ω → Bool) (n : Nat) (risk logRatio exponent : K)
    (h : 0 ≤ risk) (ratio : risk*E.val logRatio = (n:K)^2-n)
    (cost : logRatio ≤ exponent)
    (bound : ∀ i j, i < j → j < n →
      p.read (fun w => one (bad (i,j) w)) ≤ 2*E.val (-exponent)) :
    p.read (someFail (pairs n) bad) ≤ risk := by
  have a := shared_draw p bad n _ bound
  rw [← ratio] at a
  have b := OrderedRing.mul_le_mul_of_nonneg_left (monotone E logRatio exponent cost) h
  have c := OrderedRing.mul_le_mul_of_nonneg_right b (Std.le_of_lt (E.positive (-exponent)))
  have inv := E.add exponent (-exponent)
  rw [show exponent + -exponent = 0 by grind,E.zero] at inv
  have eq : risk * E.val exponent * E.val (-exponent) = risk := by
    rw [Semiring.mul_assoc,←inv,Semiring.mul_one]
  rw [eq] at c
  exact Std.le_trans a c

end

end C26.Locations
