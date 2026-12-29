import Std

set_option warningAsError true

namespace C26.Energy

open Lean.Grind Std
attribute [local instance] Semiring.natCast

/-!
# Chapter 4. Energy, direction and random tests

The unit sphere asks about the worst input. A sign probe asks about
the average over a finite experiment. The difference matters even for
diagonal errors. We use squared norms so that the proofs apply to every
linearly ordered field, including fields without all square roots.
Squaring preserves order on nonnegative lengths.

Vectors have coordinates in Fin n. A matrix is a table of rows. We
compute the sign mean by an explicit fair choice at every coordinate.
Thus we can prove the matrix expectation directly without importing a
probability library. The results concern exact arithmetic.
-/

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {m n : Nat}

abbrev Vec (R : Type) (n : Nat) := Fin n → R
abbrev Matrix (R : Type) (m n : Nat) := Fin m → Vec R n

/-!
## Lemma 4.1. The spectral energy budget

Delete one entry, pay at most M for it and repeat. The entries here
belong to the scalar field. They need not be integral, or even positive.
This strengthens the bound for a list of squared singular values.
-/

def total : List R → R
  | [] => 0
  | a :: xs => a + total xs

theorem budget (xs : List R) (M : R) (h : ∀ a ∈ xs, a ≤ M) :
    total xs ≤ (xs.length : R) * M := by
  induction xs with
  | nil =>
    simp only [total, List.length_nil, Semiring.natCast_zero]
    grind
  | cons a xs ih =>
    obtain ⟨ha,ht⟩ := List.forall_mem_cons.mp h
    have t := OrderedAdd.add_le_add ha (ih ht)
    rw [total, List.length_cons, Semiring.natCast_succ]
    grind

/-!
## Proposition 4.2. From the four sign pairs to every input size

Write a dot product as the contribution of the first coordinate plus
a tail sum. For fixed tail signs, averaging over the two possible
leading signs eliminates the cross term. The remaining expression is
the leading squared coefficient plus the square of the tail sum.
Induction and additivity give the exact mean for one row. Then add
the row identities, using the same random vector for every row.
-/

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem plane (a b : R) :
    (a+b)^2 + (a-b)^2 + (-a+b)^2 + (-a-b)^2 =
      4 * (a^2+b^2) := by grind

def cons (a : R) (x : Vec R n) : Vec R (n+1) := Fin.cases a x

def sum : {n : Nat} → Vec R n → R
  | 0, _ => 0
  | _+1, x => x 0 + sum (fun i => x i.succ)

def dot (x y : Vec R n) := sum (fun i => x i * y i)

def sq (x : Vec R n) := sum (fun i => (x i)^2)

def act (B : Matrix R m n) (x : Vec R n) : Vec R m :=
  fun i => dot (B i) x

def frob (B : Matrix R m n) := sum (fun i => sq (B i))

def mean : {n : Nat} → (Vec R n → R) → R
  | 0, f => f (fun _ => 0)
  | _+1, f => mean (fun x =>
      (f (cons 1 x) + f (cons (-1) x)) / 2)

theorem mean_const (n : Nat) (a : R) :
    mean (n := n) (fun _ => a) = a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [mean, show (a+a)/2 = a by grind]
    exact ih

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem mean_add (f g : Vec R n → R) :
    mean (fun x => f x + g x) = mean f + mean g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [mean]
    rw [← ih]
    apply congrArg mean
    funext x
    grind

theorem mean_sum (f : Fin m → Vec R n → R) :
    mean (fun z => sum (fun i => f i z)) =
      sum (fun i => mean (f i)) := by
  induction m with
  | zero => exact mean_const n 0
  | succ m ih =>
    simp only [sum]
    rw [mean_add, ih (fun i => f i.succ)]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem dot_cons (x : Vec R (n+1)) (a : R) (z : Vec R n) :
    dot x (cons a z) = x 0 * a + dot (fun i => x i.succ) z := by
  simp only [dot, sum, cons, Fin.cases_zero, Fin.cases_succ]

theorem cancel_pair (a t : R) :
    ((a*1+t)^2 + (a*(-1)+t)^2) / 2 = a^2 + t^2 := by
  grind

theorem row_mean (x : Vec R n) :
    mean (fun z => (dot x z)^2) = sq x := by
  induction n with
  | zero =>
    simp only [mean, dot, sq, sum]
    grind
  | succ n ih =>
    rw [mean]
    simp only [dot_cons, cancel_pair]
    rw [mean_add, mean_const, ih]
    rfl

theorem matrix_mean (B : Matrix R m n) :
    mean (fun z => sq (act B z)) = frob B := by
  unfold sq act
  rw [mean_sum (fun i z => (dot (B i) z)^2)]
  simp only [row_mean, frob]

/-!
## Exercise 4.3. A worst input and a typical probe

For an actual matrix B, Peak records two facts. Every unit input has
output energy at most p and at least one unit input attains p.
Consequently p is the squared operator norm. The witness excludes a
spurious upper bound masquerading as an exact norm.

Use a general family for both numerical examples. The diagonal has a
first entry a followed by k copies of b. If a squared is at least b
squared, the first coordinate vector attains the maximum. All the
following computations start with the entries of the matrix.
-/

def Peak (T : Vec R n → Vec R m) (p : R) : Prop :=
  (∀ x, sq x = 1 → sq (T x) ≤ p) ∧
  ∃ x, sq x = 1 ∧ sq (T x) = p

def diag (d : Vec R n) : Matrix R n n :=
  fun i j => if i = j then d i else 0

def bands (k : Nat) (a b : R) : Matrix R (k+1) (k+1) :=
  diag (cons a (fun _ => b))

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem sum_zero (n : Nat) : sum (n := n) (fun _ => (0:R)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum, ih, Semiring.add_zero]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem sum_const (n : Nat) (a : R) :
    sum (n := n) (fun _ => a) = (n:R) * a := by
  induction n with
  | zero => rw [sum, Semiring.natCast_zero, Semiring.zero_mul]
  | succ n ih =>
    rw [sum, ih, Semiring.natCast_succ]
    grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem sum_mul (a : R) (f : Fin n → R) :
    sum (fun i => a * f i) = a * sum f := by
  induction n with
  | zero => simp only [sum, Semiring.mul_zero]
  | succ n ih =>
    rw [sum, sum, ih (fun i => f i.succ)]
    grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem sum_at (i : Fin n) (a : R) :
    sum (fun j => if i = j then a else 0) = a := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      have e (i : Fin n) : (0 : Fin (n+1)) ≠ i.succ :=
        (Fin.succ_ne_zero i).symm
      simp [sum,e,sum_zero,Semiring.add_zero]
    | succ i =>
      simp [sum, ih i]
      grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem diagonal_apply (d z : Vec R n) (i : Fin n) :
    act (diag d) z i = d i * z i := by
  unfold act dot diag
  rw [← sum_at i (d i * z i)]
  apply congrArg sum
  funext j
  split
  · next h => rw [h]
  · exact Semiring.zero_mul _

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem diagonal_row (d : Vec R n) (i : Fin n) :
    sq (diag d i) = (d i)^2 := by
  unfold sq diag
  rw [← sum_at i ((d i)^2)]
  apply congrArg sum
  funext j
  split <;> grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem bands_frob (k : Nat) (a b : R) :
    frob (bands k a b) = a^2 + (k:R) * b^2 := by
  unfold frob bands
  simp only [diagonal_row, sum, cons, Fin.cases_zero, Fin.cases_succ]
  rw [sum_const]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem bands_action (a b : R) (z : Vec R (n+1)) :
    sq (act (bands n a b) z) =
      a^2 * (z 0)^2 + b^2 * sq (fun i => z i.succ) := by
  unfold sq bands
  simp only [diagonal_apply, sum, cons, Fin.cases_zero, Fin.cases_succ]
  rw [← sum_mul]
  have t (j : Fin n) : (b * z j.succ)^2 = b^2 * (z j.succ)^2 :=
    by grind
  simp only [t]
  grind

theorem sq_nonnegative (z : Vec R n) : 0 ≤ sq z := by
  induction n with
  | zero => exact Std.le_refl _
  | succ n ih =>
    have a := OrderedRing.sq_nonneg (a := z 0)
    have b := ih (fun i => z i.succ)
    change 0 ≤ (z 0)^2 + sq (fun i => z i.succ)
    grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem first_axis (k : Nat) :
    sq (cons 1 (fun _ : Fin k => (0:R))) = 1 ∧
    sq (fun i : Fin k => cons 1 (fun _ : Fin k => (0:R)) i.succ) = 0 := by
  simp only [sq, sum, cons, Fin.cases_zero, Fin.cases_succ]
  rw [sum_const]
  grind

theorem bands_peak (k : Nat) (a b : R) (h : b^2 ≤ a^2) :
    Peak (act (bands k a b)) (a^2) := by
  constructor
  · intro z hz
    let tail : Vec R k := fun i => z i.succ
    change (z 0)^2 + sq tail = 1 at hz
    have t := OrderedRing.mul_le_mul_of_nonneg_right h
      (sq_nonnegative tail)
    rw [bands_action]
    change a^2 * (z 0)^2 + b^2 * sq tail ≤ a^2
    calc
      _ ≤ a^2 * ((z 0)^2 + sq tail) := by grind
      _ = a^2 := by rw [hz, Semiring.mul_one]
  · obtain ⟨p,q⟩ := first_axis (R := R) k
    refine ⟨_,p,?_⟩
    rw [bands_action, q]
    simp only [cons, Fin.cases_zero]
    grind

theorem compare_three (R : Type) [Field R] [LE R] [LT R]
    [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] :
    let A := bands 2 (3:R) 0
    let B := bands 2 (2:R) 2
    frob A = 9 ∧ frob B = 12 ∧
    Peak (act A) 9 ∧ Peak (act B) 4 ∧
    mean (fun z => sq (act A z)) < mean (fun z => sq (act B z)) ∧
    (4:R) < 9 := by
  have p := bands_peak 2 (3:R) 0 (by grind)
  have q := bands_peak 2 (2:R) 2 (by grind)
  rw [show (3:R)^2 = 9 by grind] at p
  rw [show (2:R)^2 = 4 by grind] at q
  dsimp only
  rw [matrix_mean, matrix_mean, bands_frob, bands_frob]
  have c : ((2:Nat):R) = 2 := Semiring.natCast_eq_ofNat _
  rw [c]
  exact ⟨by grind, by grind, p, q, by grind, by grind⟩

/-!
### Changing coordinates

Let U act on outputs and V on inputs. Output lengths are preserved by U.
The input change V preserves lengths and is onto, so it transports the
unit sphere onto itself. Its action on a row covector is represented by
W, preserving row lengths. In orthonormal coordinates W is the transpose
of V. Keeping these properties explicit avoids any need for a choice of
orthogonal factorization. A transformed matrix C represents the map
x ↦ U(B(Vx)).
-/

def Preserves (T : Vec R n → Vec R n) : Prop :=
  ∀ x, sq (T x) = sq x

structure Frame (V W : Vec R n → Vec R n) : Prop where
  input : Preserves V
  onto : ∀ y, ∃ x, V x = y
  row : Preserves W
  pairing : ∀ r x, dot r (V x) = dot (W r) x

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem peak_change (B : Matrix R m n) (U : Vec R m → Vec R m)
    (V W : Vec R n → Vec R n) (hu : Preserves U) (hv : Frame V W)
    (p : R) (hp : Peak (act B) p) :
    Peak (fun x => U (act B (V x))) p := by
  constructor
  · intro x hx
    rw [hu]
    exact hp.1 (V x) ((hv.input x).trans hx)
  · obtain ⟨y,hy,e⟩ := hp.2
    obtain ⟨x,hx⟩ := hv.onto y
    refine ⟨x,?_,?_⟩
    · rw [← hv.input x, hx, hy]
    · change sq (U (act B (V x))) = p
      rw [hx,hu,e]

theorem mean_change (B : Matrix R m n) (U : Vec R m → Vec R m)
    (V W : Vec R n → Vec R n) (hu : Preserves U) (hv : Frame V W) :
    mean (fun x => sq (U (act B (V x)))) = frob B := by
  have e (x : Vec R n) :
      sq (U (act B (V x))) = sq (act (fun i => W (B i)) x) := by
    rw [hu]
    apply congrArg sq
    funext i
    exact hv.pairing _ _
  simp only [e]
  rw [matrix_mean]
  unfold frob
  apply congrArg sum
  funext i
  exact hv.row _

theorem frob_change (B C : Matrix R m n) (U : Vec R m → Vec R m)
    (V W : Vec R n → Vec R n) (hu : Preserves U) (hv : Frame V W)
    (hc : ∀ x, act C x = U (act B (V x))) :
    frob C = frob B := by
  rw [← matrix_mean C]
  simp only [hc]
  exact mean_change B U V W hu hv

/-!
## Exercise 4.4. How many small directions fit?

A convenient representative has diagonal entries 100, 1, ..., 1.
The inverse divides the first coordinate by 100 and keeps the tail.
Having an inverse on k + 1 coordinates gives a direct certificate of
full rank. Separately, for any matrix with the stipulated squared
singular values, the spectral calculation only needs the list of those
values. Count its positive entries to get the exact rank and divide
their sum by the largest to get the stable rank.

The threshold argument below compares the actual field quotient to
101/100. Naturals enter only at the last step, when a real-valued
inequality about k must become a bound on the number of tail entries.
-/

def tailMatrix (R : Type) [Field R] (k : Nat) :
    Matrix R (k+1) (k+1) := bands k 100 1

def undo (z : Vec R (n+1)) : Vec R (n+1) :=
  cons (z 0 / 100) (fun i => z i.succ)

theorem tail_inverse (k : Nat) (z : Vec R (k+1)) :
    undo (act (tailMatrix R k) z) = z ∧
    act (tailMatrix R k) (undo z) = z := by
  constructor <;> funext i <;>
    cases i using Fin.cases <;>
    simp only [undo, tailMatrix, bands, diagonal_apply, cons,
      Fin.cases_zero, Fin.cases_succ] <;> grind

def spectrum (R : Type) [Field R] (k : Nat) :=
  (10000:R) :: List.replicate k 1

noncomputable def positiveCount (xs : List R) : Nat := by
  classical
  exact xs.countP (fun x => decide (0 < x))

def stable (R : Type) [Field R] (k : Nat) :=
  total (spectrum R k) / 10000

theorem tail_total (R : Type) [Field R] (k : Nat) :
    total (spectrum R k) = 10000 + (k:R) := by
  have h : total (List.replicate k (1:R)) = (k:R) := by
    induction k with
    | zero => rw [List.replicate_zero, total, Semiring.natCast_zero]
    | succ k ih =>
      rw [List.replicate_succ, total, ih, Semiring.natCast_succ]
      grind
  rw [spectrum, total, h]

theorem full_count (R : Type) [Field R] [LE R] [LT R]
    [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] (k : Nat) :
    positiveCount (spectrum R k) = k + 1 := by
  have a : (0:R) < 10000 := by grind
  have b : (0:R) < 1 := OrderedRing.zero_lt_one
  classical
  unfold positiveCount spectrum
  have e : (List.replicate k (1:R)).countP
      (fun x => decide (0 < x)) = k := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, ih, b]
  simp [a, e]

theorem tail_norms (R : Type) [Field R] [LE R] [LT R]
    [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] (k : Nat) :
    Peak (act (tailMatrix R k)) 10000 ∧
    frob (tailMatrix R k) = total (spectrum R k) ∧
    frob (tailMatrix R k) / 10000 = stable R k := by
  have p := bands_peak k (100:R) 1 (by grind)
  rw [show (100:R)^2 = 10000 by grind] at p
  unfold tailMatrix stable
  rw [bands_frob, tail_total]
  exact ⟨p,by grind,by grind⟩

theorem cast_order (R : Type) [Field R] [LE R] [LT R]
    [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] (a b : Nat) :
    (a:R) ≤ (b:R) ↔ a ≤ b := by
  constructor
  · exact OrderedRing.le_of_natCast_le_natCast a b
  · intro h
    obtain ⟨c,e⟩ := Nat.exists_eq_add_of_le h
    rw [e, Semiring.natCast_add]
    have := OrderedRing.natCast_nonneg (R:=R) (a:=c)
    grind

theorem threshold (R : Type) [Field R] [LE R] [LT R]
    [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] (k : Nat) :
    stable R k ≤ 101/100 ↔ k ≤ 100 := by
  unfold stable
  rw [tail_total, ← cast_order R k 100]
  have e : ((100:Nat):R) = 100 := Semiring.natCast_eq_ofNat _
  rw [e]
  grind

theorem largest_rank (R : Type) [Field R] [LE R] [LT R]
    [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] :
    (∀ k, stable R k ≤ 101/100 →
      positiveCount (spectrum R k) ≤ 101) ∧
    (∃ k, stable R k ≤ 101/100 ∧
      positiveCount (spectrum R k) = 101) := by
  constructor
  · intro k h
    rw [threshold] at h
    rw [full_count]
    omega
  · exact ⟨100, (threshold R 100).2 (by decide), full_count R 100⟩

end C26.Energy
