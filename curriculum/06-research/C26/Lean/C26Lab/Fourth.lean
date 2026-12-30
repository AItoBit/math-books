import Std

set_option warningAsError true

namespace C26.Fourth

open Lean.Grind Std
attribute [local instance] Semiring.natCast

/-!
# Chapter 8. The two kinds of independence

A sign row is one experiment. Averaging several row measurements is
another. We first derive the moments of a single row from independent
fair choices. Next we inspect a generator with only three random bits for
four entries. Finally we compare averaging uncorrelated errors with
duplicating a single row.

All formulas use the unscaled row sum Z. For m positive the estimate of
the squared norm is the sum of the m values of Z² divided by m. This
formula avoids any square root in the scalar field.
-/

variable {R : Type} [Field R]

/-!
## Lemma 8.1. Four sign pairs

Each of x+y, x−y, −x+y and −x−y occurs once. Odd powers cancel and the
coefficient of x²y² is six. The sum is four times the uniform mean.
-/

theorem four_choices (x y : R) :
    (x+y)^4 + (x-y)^4 + (-x+y)^4 + (-x-y)^4 =
      4 * (x^4 + y^4 + 6*x^2*y^2) := by grind

/-!
The recursion below averages an observable over the signed sums for
the tail, averaging the two choices at the head for each such sum.
The base case is the unique empty choice, of sum zero. This specifies
the distribution without any appeal to a random number generator.
-/

def fair : List R → (R → R) → R
  | [], f => f 0
  | x :: xs, f => fair xs (fun t => (f (t+x) + f (t-x))/2)

def powerSum (p : Nat) : List R → R
  | [] => 0
  | x :: xs => x^p + powerSum p xs

theorem fair_linear (xs : List R) (a b : R) (f g : R → R) :
    fair xs (fun t => a*f t + b*g t) =
      a * fair xs f + b * fair xs g := by
  induction xs generalizing f g with
  | nil => rfl
  | cons x xs ih =>
    simp only [fair]
    rw [← ih]
    apply congrArg (fair xs)
    funext t
    grind

section
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem fair_const (xs : List R) (c : R) :
    fair xs (fun _ => c) = c := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [fair, show (c+c)/2 = c by grind]
    exact ih

theorem fair_second (xs : List R) :
    fair xs (fun z => z^2) = powerSum 2 xs := by
  induction xs with
  | nil => simp only [fair, powerSum]; grind
  | cons x xs ih =>
    have e (t : R) : ((t+x)^2 + (t-x)^2)/2 = 1*t^2 + 1*x^2 :=
      by grind
    rw [fair, powerSum]
    simp only [e]
    rw [fair_linear xs 1 1 (fun t => t^2) (fun _ => x^2),
        fair_const, ih]
    grind

theorem fair_fourth (xs : List R) :
    fair xs (fun z => z^4) =
      3 * (powerSum 2 xs)^2 - 2 * powerSum 4 xs := by
  induction xs with
  | nil => simp only [fair, powerSum]; grind
  | cons x xs ih =>
    have e (t : R) : ((t+x)^4 + (t-x)^4)/2 =
        1*t^4 + 1*(6*x^2*t^2 + 1*x^4) := by grind
    rw [fair, powerSum, powerSum]
    simp only [e]
    rw [fair_linear xs 1 1 (fun t => t^4)
          (fun t => 6*x^2*t^2 + 1*x^4),
        fair_linear xs (6*x^2) 1 (fun t => t^2) (fun _ => x^4),
        fair_const, fair_second, ih]
    grind

theorem fourth_nonnegative (xs : List R) : 0 ≤ powerSum 4 xs := by
  induction xs with
  | nil => exact Std.le_refl _
  | cons x xs ih =>
    have h : 0 ≤ x^4 := by
      rw [show x^4 = (x^2)^2 by grind]
      exact OrderedRing.sq_nonneg
    rw [powerSum]
    grind

theorem fair_variance (xs : List R) :
    fair xs (fun z => (z^2 - powerSum 2 xs)^2) =
      2 * (powerSum 2 xs)^2 - 2 * powerSum 4 xs ∧
    fair xs (fun z => (z^2 - powerSum 2 xs)^2) ≤
      2 * (powerSum 2 xs)^2 := by
  let u := powerSum 2 xs
  have e (z : R) : (z^2-u)^2 =
      1*z^4 + 1*((-2*u)*z^2 + 1*u^2) := by grind
  change fair xs (fun z => (z^2-u)^2) = _ ∧
    fair xs (fun z => (z^2-u)^2) ≤ _
  simp only [e]
  rw [fair_linear xs 1 1 (fun z => z^4)
        (fun z => (-2*u)*z^2 + 1*u^2),
      fair_linear xs (-2*u) 1 (fun z => z^2) (fun _ => u^2),
      fair_const, fair_second, fair_fourth]
  have := fourth_nonnegative xs
  unfold u
  grind

end

/-!
## Exercise 8.2. Three independent bits and a fourth sign

False represents the positive sign. The fourth bit is the parity of
the first three. We enumerate every source ticket explicitly as a
product of Boolean choices. For each possible omitted position and
each ordered target triple we check that precisely one ticket produces
the target. This proves uniformity on every triple. It leaves no choice
of the fourth sign once the other three are revealed.
-/

abbrev Ticket := Bool × Bool × Bool

def tickets : List Ticket :=
  [false,true].flatMap fun a =>
    [false,true].flatMap fun b =>
      [false,true].map fun c => (a,b,c)

def sign (b : Bool) : Int := if b then -1 else 1

def last (t : Ticket) := t.1 ^^ t.2.1 ^^ t.2.2

def output (t : Ticket) :=
  sign t.1 + sign t.2.1 + sign t.2.2 + sign (last t)

theorem product_rule (t : Ticket) :
    sign (last t) = sign t.1 * sign t.2.1 * sign t.2.2 ∧
    sign t.1 * sign t.2.1 * sign t.2.2 * sign (last t) = 1 := by
  rcases t with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide

inductive Omit where
  | first | second | third | fourth

def readThree (j : Omit) (t : Ticket) : Ticket :=
  match j with
  | .first => (t.2.1, t.2.2, last t)
  | .second => (t.1, t.2.2, last t)
  | .third => (t.1, t.2.1, last t)
  | .fourth => t

theorem uniform_triples (j : Omit) (s : Ticket) :
    (tickets.filter (fun t => decide (readThree j t = s))).length = 1 := by
  rcases s with ⟨a,b,c⟩
  cases j <;> cases a <;> cases b <;> cases c <;> decide +kernel

def multiplicity (v : Int) :=
  (tickets.filter (fun t => decide (output t = v))).length

theorem histogram :
    tickets.length = 8 ∧ tickets.Nodup ∧
    multiplicity (-4) = 1 ∧ multiplicity 0 = 6 ∧ multiplicity 4 = 1 := by
  decide +kernel

def census (f : Int → Int) := (tickets.map (fun t => f (output t))).sum

theorem dependent_moments :
    census (fun z => z^2) = 8*4 ∧
    census (fun z => z^4) = 8*64 ∧
    census (fun z => (z^2 - 4)^2) = 8*48 ∧
    census (fun z => (z^2 - 4)^2) > 8*(2*4^2) := by
  decide +kernel

theorem independent_comparison (R : Type) [Field R] [LE R] [LT R]
    [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] :
    let xs := [(1:R),1,1,1]
    fair xs (fun z => z^2) = 4 ∧ fair xs (fun z => z^4) = 40 ∧
      fair xs (fun z => (z^2-4)^2) = 24 ∧ (24:R) ≤ 32 ∧ (32:R) < 48 := by
  have t := (fair_variance [(1:R),1,1,1]).1
  have u : powerSum 2 [(1:R),1,1,1] = 4 := by
    simp only [powerSum]
    grind
  have v : powerSum 4 [(1:R),1,1,1] = 4 := by
    simp only [powerSum]
    grind
  dsimp only
  rw [fair_second, fair_fourth, u, v]
  rw [u,v] at t
  grind

/-!
## Proposition 8.3. Averaging a bound

The short inequality follows by cancellation of the positive row count.
To see exactly where the variance bound comes from, let Y give the centered
error of each row as a function of the common random seed. Distinct rows
can share this seed. The assumption on mixed products appears explicitly.
An independent construction of mean-zero errors is one way to achieve it.

A linear reading E is sufficient. When E is the expectation, the hypotheses
on each Y give its mean and bound its variance. The proof expands a square
one head row at a time. The mixed term is the reading of the head error
times the sum of all later errors. Summing the zero mixed moments makes it
vanish. No assumption of joint independence of the entire list is used.
-/

variable {I Ω : Type}

def total (f : I → R) : List I → R
  | [] => 0
  | i :: xs => f i + total f xs

def rowSum (Y : I → Ω → R) (xs : List I) (ω : Ω) :=
  total (fun i => Y i ω) xs

structure Linear (E : (Ω → R) → R) : Prop where
  zero : E (fun _ => 0) = 0
  add : ∀ f g, E (fun ω => f ω + g ω) = E f + E g
  scale : ∀ c f, E (fun ω => c * f ω) = c * E f

theorem zero_mean (E : (Ω → R) → R) (L : Linear E)
    (Y : I → Ω → R) (h : ∀ i, E (Y i) = 0) (xs : List I) :
    E (rowSum Y xs) = 0 := by
  induction xs with
  | nil => exact L.zero
  | cons i xs ih =>
    change E (fun ω => Y i ω + rowSum Y xs ω) = 0
    rw [L.add, h, ih, Semiring.add_zero]

theorem cross_zero (E : (Ω → R) → R) (L : Linear E)
    (Y : I → Ω → R)
    (unc : ∀ i j, i ≠ j → E (fun ω => Y i ω * Y j ω) = 0)
    (i : I) (xs : List I) (hi : i ∉ xs) :
    E (fun ω => Y i ω * rowSum Y xs ω) = 0 := by
  induction xs with
  | nil =>
    simp only [rowSum, total, Semiring.mul_zero]
    exact L.zero
  | cons j xs ih =>
    have a : i ≠ j := by intro e; exact hi (by simp [e])
    have b : i ∉ xs := fun t => hi (List.mem_cons_of_mem _ t)
    change E (fun ω => Y i ω * (Y j ω + rowSum Y xs ω)) = 0
    simp only [Semiring.left_distrib]
    rw [L.add, unc i j a, ih b, Semiring.add_zero]

theorem variance_sum (E : (Ω → R) → R) (L : Linear E)
    (Y : I → Ω → R)
    (unc : ∀ i j, i ≠ j → E (fun ω => Y i ω * Y j ω) = 0)
    (xs : List I) (hs : xs.Nodup) :
    E (fun ω => (rowSum Y xs ω)^2) =
      total (fun i => E (fun ω => (Y i ω)^2)) xs := by
  induction xs with
  | nil =>
    simp only [rowSum,total,show (0:R)^2 = 0 by grind]
    exact L.zero
  | cons i xs ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp hs
    have step (ω : Ω) : (rowSum Y (i::xs) ω)^2 =
        (Y i ω)^2 + ((rowSum Y xs ω)^2 +
          2 * (Y i ω * rowSum Y xs ω)) := by
      change (Y i ω + rowSum Y xs ω)^2 = _
      grind
    simp only [step]
    rw [L.add,L.add,L.scale,cross_zero E L Y unc i xs hi,ih ht,total]
    grind

section
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem cast_positive (R : Type) [Field R] [LE R] [LT R]
    [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
    (m : Nat) (h : 0 < m) : (0:R) < (m:R) := by
  cases m with
  | zero => omega
  | succ k =>
    have := OrderedRing.natCast_nonneg (R:=R) (a:=k)
    rw [Semiring.natCast_succ]
    grind

theorem cancel_bound (m V W B : R) (h : 0 < m)
    (s : V ≤ m * B) (g : m^2 * W = V) : m*W ≤ B := by
  by_cases e : m*W ≤ B
  · exact e
  · have k : B < m*W := by grind
    have := OrderedRing.mul_lt_mul_of_pos_left k h
    grind

theorem sum_bound (xs : List I) (f : I → R) (B : R)
    (hb : ∀ i, f i ≤ B) :
    total f xs ≤ (xs.length:R) * B := by
  induction xs with
  | nil => simp only [total, List.length_nil, Semiring.natCast_zero]; grind
  | cons i xs ih =>
    have := OrderedAdd.add_le_add (hb i) ih
    rw [total, List.length_cons, Semiring.natCast_succ]
    grind

def average (Y : I → Ω → R) (xs : List I) (ω : Ω) :=
  rowSum Y xs ω / (xs.length:R)

theorem average_bound (E : (Ω → R) → R) (L : Linear E)
    (Y : I → Ω → R) (B : R)
    (center : ∀ i, E (Y i) = 0)
    (unc : ∀ i j, i ≠ j → E (fun ω => Y i ω * Y j ω) = 0)
    (hb : ∀ i, E (fun ω => (Y i ω)^2) ≤ B)
    (xs : List I) (hs : xs.Nodup) (hp : 0 < xs.length) :
    E (average Y xs) = 0 ∧
    (xs.length:R) * E (fun ω => (average Y xs ω)^2) ≤ B := by
  let m := (xs.length:R)
  have h : 0 < m := cast_positive R _ hp
  have hm : m ≠ 0 := by grind
  have t (ω : Ω) : m * average Y xs ω = rowSum Y xs ω := by
    change m * (rowSum Y xs ω / m) = _
    rw [Field.div_eq_mul_inv]
    have := Field.mul_inv_cancel hm
    grind
  constructor
  · have f : average Y xs = fun ω => m⁻¹ * rowSum Y xs ω := by
      funext ω
      change rowSum Y xs ω / m = _
      rw [Field.div_eq_mul_inv, CommSemiring.mul_comm]
    rw [f,L.scale,zero_mean E L Y center,Semiring.mul_zero]
  · apply cancel_bound m (E (fun ω => (rowSum Y xs ω)^2)) _ B h
    · rw [variance_sum E L Y unc xs hs]
      exact sum_bound _ _ _ hb
    · rw [← L.scale]
      apply congrArg E
      funext ω
      rw [← t]
      grind

end

/-!
## Exercise 8.4. The same row used many times

The two active input coordinates both equal one. A realized row returns
the sum of two signs. Given a ticket, the code below copies that same
sum into every position by list replication. Summing the squares and
dividing by the number of positions must return exactly the original
square. The numerator calculation does not require distinct indices.

In this example the true squared norm is two. The half-relative-error
event is membership of the estimate in the closed interval from one
to three. Both equal signs and opposite signs miss the interval.
We conclude pointwise first, and only then apply a probability reading.
Even a nonuniform distribution on the two signs gives the event zero mass.
-/

def copyValue (m : Nat) (s t : R) :=
  powerSum 2 (List.replicate m (s+t)) / (m:R)

theorem copies (m : Nat) (c : R) :
    powerSum 2 (List.replicate m c) = (m:R) * c^2 := by
  induction m with
  | zero =>
    rw [List.replicate_zero, powerSum, Semiring.natCast_zero]
    exact (Semiring.zero_mul _).symm
  | succ m ih =>
    rw [List.replicate_succ, powerSum, ih, Semiring.natCast_succ]
    grind

section
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem unchanged (m : Nat) (h : 0 < m) (s t : R) :
    copyValue m s t = (s+t)^2 := by
  have hp := cast_positive R m h
  have e := Field.mul_inv_cancel (show (m:R) ≠ 0 by grind)
  rw [copyValue,copies,Field.div_eq_mul_inv]
  grind

theorem two_values (m : Nat) (h : 0 < m) (s t : R)
    (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    copyValue m s t = 0 ∨ copyValue m s t = 4 := by
  rw [unchanged m h]
  rcases hs with rfl | rfl <;>
    rcases ht with rfl | rfl <;> grind

theorem no_hit (m : Nat) (h : 0 < m) (s t : R)
    (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    ¬ (1 ≤ copyValue m s t ∧ copyValue m s t ≤ 3) := by
  have := two_values m h s t hs ht
  grind

noncomputable def hit (q : R) : R := by
  classical
  exact if 1 ≤ q ∧ q ≤ 3 then 1 else 0

theorem zero_probability (E : (Ω → R) → R) (L : Linear E)
    (m : Nat) (h : 0 < m) (s t : Ω → R)
    (hs : ∀ ω, s ω = 1 ∨ s ω = -1)
    (ht : ∀ ω, t ω = 1 ∨ t ω = -1) :
    E (fun ω => hit (copyValue m (s ω) (t ω))) = 0 := by
  have e (ω : Ω) : hit (copyValue m (s ω) (t ω)) = 0 := by
    unfold hit
    split
    · next u => exact (no_hit m h _ _ (hs ω) (ht ω) u).elim
    · rfl
  simp only [e]
  exact L.zero

end

end C26.Fourth
