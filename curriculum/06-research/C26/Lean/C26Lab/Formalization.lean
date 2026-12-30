import Std

/-!
# Sign probes for a symmetric integral matrix

Chapters 46 and 47 of C26. Each edge represents one unordered pair of
distinct indices. Missing edges carry zero weight. The sum over all
coordinate flips is deliberately unnormalized. The right sides include
the exact population size, so no division or numerical rounding occurs.
-/

set_option warningAsError true

namespace C26.Formalization

variable {α : Type}

def total (xs : List α) (f : α → Int) := (xs.map f).sum

private theorem linear (xs : List α) (a : Int) (f g : α → Int) :
    total xs (fun x => a*f x + g x) = a*total xs f + total xs g := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total,List.map_cons,List.sum_cons] at *
    grind

private theorem scale (xs : List α) (a : Int) (f : α → Int) :
    total xs (fun x => a*f x) = a*total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total,List.map_cons,List.sum_cons] at *
    grind

private theorem plus (xs : List α) (f g : α → Int) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  simpa using linear xs 1 f g

private theorem constant (xs : List α) (a : Int) :
    total xs (fun _ => a) = (xs.length : Int) * a := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total,List.map_cons,List.sum_cons] at *
    rw [List.length_cons, Int.natCast_succ]
    grind

abbrev Probe := Nat → Bool

def flip (i : Nat) (z : Probe) : Probe :=
  fun j => if j = i then !(z j) else z j

theorem flip_twice (i : Nat) (z : Probe) : flip i (flip i z) = z := by
  funext j
  simp only [flip]
  split <;> simp

theorem flip_swap (i j : Nat) (z : Probe) :
    flip i (flip j z) = flip j (flip i z) := by
  funext k
  simp only [flip]
  split <;> split <;> rfl

/-- Each new coordinate contributes the two equally weighted choices.
Repeated indices are allowed and give repeated population members. -/
def ensemble : List Nat → List Probe
  | [] => [fun _ => false]
  | i :: ids => ensemble ids ++ (ensemble ids).map (flip i)

theorem size (ids : List Nat) :
    (ensemble ids).length = 2^ids.length := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    rw [ensemble,List.length_append,List.length_map,ih,
      List.length_cons,Nat.pow_succ]
    omega

/-- Flipping one listed coordinate merely permutes the population. -/
theorem perm_flip (ids : List Nat) (i : Nat) (hi : i ∈ ids) :
    ((ensemble ids).map (flip i)).Perm (ensemble ids) := by
  induction ids with
  | nil => simp at hi
  | cons j js ih =>
    rw [ensemble,List.map_append,List.map_map]
    rcases List.mem_cons.mp hi with h | h
    · subst j
      rw [show flip i ∘ flip i = id from funext (flip_twice i),
        List.map_id]
      exact List.perm_append_comm
    · rw [show flip i ∘ flip j = flip j ∘ flip i from
        funext (flip_swap i j), ← List.map_map]
      exact (ih h).append ((ih h).map (flip j))

private theorem sum_perm {xs ys : List Int} (h : xs.Perm ys) :
    xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih jk => exact ih.trans jk

/-- Cancellation by a sign-reversing involution in the finite average. -/
theorem odd_sum (ids : List Nat) (i : Nat) (hi : i ∈ ids)
    (f : Probe → Int) (h : ∀ z, f (flip i z) = -f z) :
    total (ensemble ids) f = 0 := by
  have u := sum_perm ((perm_flip ids i hi).map f)
  rw [List.map_map,show f ∘ flip i = fun z => (-1 : Int)*f z by
    funext z
    rw [Function.comp_apply,h,Int.neg_one_mul]] at u
  change total (ensemble ids) (fun z => (-1 : Int)*f z) =
    total (ensemble ids) f at u
  rw [scale] at u
  omega

def sign (z : Probe) (i : Nat) : Int := if z i then -1 else 1

theorem sign_square (z : Probe) (i : Nat) :
    sign z i * sign z i = 1 := by
  unfold sign
  split <;> decide

theorem sign_flip (z : Probe) (i : Nat) :
    sign (flip i z) i = -sign z i := by
  simp [sign,flip]
  cases z i <;> decide

theorem sign_other (z : Probe) (i k : Nat) (h : k ≠ i) :
    sign (flip i z) k = sign z k := by
  simp [sign,flip,h]

/-- Ordering prevents the two orientations of an edge being counted
as independent random variables. -/
structure Edge where
  i : Nat
  j : Nat
  ordered : i < j
  deriving DecidableEq

def chi (e : Edge) (z : Probe) := sign z e.i * sign z e.j

def Covers (ids : List Nat) (e : Edge) := e.i ∈ ids ∧ e.j ∈ ids

theorem chi_zero (ids : List Nat) (e : Edge) (h : Covers ids e) :
    total (ensemble ids) (chi e) = 0 := by
  apply odd_sum ids e.i h.1
  intro z
  unfold chi
  rw [sign_flip,sign_other z e.i e.j (Nat.ne_of_gt e.ordered)]
  grind

theorem chi_square (e : Edge) (z : Probe) :
    chi e z * chi e z = 1 := by
  unfold chi
  rw [show ∀ a b : Int, a*b*(a*b) = a*a*(b*b) by
    intros
    ac_rfl,sign_square,sign_square]
  rfl


private theorem left_odd (ids : List Nat) (e f : Edge)
    (h : Covers ids e) (a : f.i ≠ e.i) (b : f.j ≠ e.i) :
    total (ensemble ids) (fun z => chi e z * chi f z) = 0 := by
  apply odd_sum ids e.i h.1
  intro z
  unfold chi
  rw [sign_flip,sign_other z e.i e.j (Nat.ne_of_gt e.ordered),
    sign_other z _ _ a,sign_other z _ _ b]
  grind

/-- Distinct edge characters are orthogonal even for incident edges. -/
theorem orthogonal (ids : List Nat) (e f : Edge)
    (h : Covers ids e) (k : Covers ids f) (ne : e ≠ f) :
    total (ensemble ids) (fun z => chi e z * chi f z) = 0 := by
  have le := e.ordered
  have lf := f.ordered
  by_cases a : e.i < f.i
  · exact left_odd ids e f h (by omega) (by omega)
  by_cases b : f.i < e.i
  · rw [show (fun z => chi e z * chi f z) =
        fun z => chi f z * chi e z from funext (fun _ => Int.mul_comm _ _)]
    exact left_odd ids f e k (by omega) (by omega)
  have d : f.j ≠ e.j := by
    intro hj
    apply ne
    cases e
    cases f
    simp_all
    <;> omega
  apply odd_sum ids e.j h.2
  intro z
  unfold chi
  rw [sign_flip,sign_other z e.j e.i (by omega),
    sign_other z e.j f.i (by omega),sign_other z _ _ d]
  grind

def mixed (es : List Edge) (w : Edge → Int) (z : Probe) :=
  total es (fun e => w e * chi e z)

private theorem mixed_cons (e : Edge) (es : List Edge)
    (w : Edge → Int) (z : Probe) :
    mixed (e :: es) w z = w e * chi e z + mixed es w z := rfl

theorem mixed_zero (ids : List Nat) (es : List Edge)
    (w : Edge → Int) (h : ∀ e ∈ es, Covers ids e) :
    total (ensemble ids) (mixed es w) = 0 := by
  induction es with
  | nil =>
    change total (ensemble ids) (fun _ => 0) = 0
    simp [constant]
  | cons e es ih =>
    simp only [List.forall_mem_cons] at h
    rw [show mixed (e::es) w = fun z =>
      w e * chi e z + mixed es w z from rfl,linear,
      chi_zero ids e h.1,ih h.2]
    simp

theorem cross_zero (ids : List Nat) (e : Edge) (es : List Edge)
    (w : Edge → Int) (he : Covers ids e) (ne : e ∉ es)
    (h : ∀ f ∈ es, Covers ids f) :
    total (ensemble ids) (fun z => chi e z * mixed es w z) = 0 := by
  induction es with
  | nil =>
    change total (ensemble ids) (fun z => chi e z * 0) = 0
    simp [constant]
  | cons f es ih =>
    simp only [List.forall_mem_cons] at h
    have a : e ≠ f := fun d => ne (d ▸ List.mem_cons_self)
    have b : e ∉ es := fun d => ne (List.mem_cons_of_mem f d)
    have g : (fun z => chi e z * mixed (f :: es) w z) =
        fun z => w f * (chi e z * chi f z) +
          chi e z * mixed es w z := by
      funext z
      rw [mixed_cons]
      grind
    rw [g,linear,orthogonal ids e f he h.1 a,ih b h.2]
    simp

/-- Parseval identity for the strictly upper triangular contribution. -/
theorem mixed_energy (ids : List Nat) (es : List Edge)
    (w : Edge → Int) (h : ∀ e ∈ es, Covers ids e) (nd : es.Nodup) :
    total (ensemble ids) (fun z => (mixed es w z)^2) =
      ((ensemble ids).length : Int) * total es (fun e => (w e)^2) := by
  induction es with
  | nil =>
    change total (ensemble ids) (fun _ => (0 : Int)^2) = _ * 0
    simp [constant]
  | cons e es ih =>
    simp only [List.forall_mem_cons] at h
    obtain ⟨a,b⟩ := List.nodup_cons.mp nd
    have g : (fun z => (mixed (e :: es) w z)^2) =
        fun z => (w e)^2 + ((2*w e)*(chi e z * mixed es w z) +
          (mixed es w z)^2) := by
      funext z
      rw [mixed_cons]
      have q := chi_square e z
      grind
    rw [g,plus,constant,linear,cross_zero ids e es w h.1 a h.2,
      ih h.2 b]
    simp only [total,List.map_cons,List.sum_cons]
    grind

/-- Integral diagonal and sparse upper triangle of a symmetric matrix.
Rows and edges are chosen independently of the sample. -/
def probe (ids : List Nat) (es : List Edge) (d : Nat → Int)
    (w : Edge → Int) (z : Probe) :=
  total ids (fun i => d i * (sign z i * sign z i)) +
    2 * mixed es w z

theorem centered (ids : List Nat) (es : List Edge) (d : Nat → Int)
    (w : Edge → Int) (z : Probe) :
    probe ids es d w z - total ids d = 2 * mixed es w z := by
  simp only [probe,sign_square,Int.mul_one]
  change total ids d + 2 * mixed es w z - total ids d = _
  omega

theorem unbiased (ids : List Nat) (es : List Edge) (d : Nat → Int)
    (w : Edge → Int) (h : ∀ e ∈ es, Covers ids e) :
    total (ensemble ids) (probe ids es d w) =
      ((ensemble ids).length : Int) * total ids d := by
  have g : probe ids es d w =
      fun z => 2 * mixed es w z + total ids d := by
    funext z
    have k := centered ids es d w z
    omega
  rw [g,linear,mixed_zero ids es w h,constant]
  simp

/-- Variance times the number of sign probes. No positivity hypothesis
is required on the matrix. Distinct upper edges are essential. -/
theorem variance (ids : List Nat) (es : List Edge) (d : Nat → Int)
    (w : Edge → Int) (h : ∀ e ∈ es, Covers ids e) (nd : es.Nodup) :
    total (ensemble ids) (fun z =>
      (probe ids es d w z - total ids d)^2) =
      4 * (ensemble ids).length * total es (fun e => (w e)^2) := by
  have g : (fun z => (probe ids es d w z - total ids d)^2) =
      fun z => 4 * (mixed es w z)^2 := by
    funext z
    rw [centered]
    grind
  rw [g,scale,mixed_energy ids es w h nd]
  ac_rfl

/-- Count a squared error exactly at the boundary as a tail event. -/
def hits (k : Int) (zs : List Probe) (f : Probe → Int) :=
  total zs (fun z => if k ≤ (f z)^2 then 1 else 0)

private theorem tail_aux (k : Int) (zs : List Probe)
    (f : Probe → Int) :
    k * hits k zs f ≤ total zs (fun z => (f z)^2) := by
  induction zs with
  | nil => simp [hits,total]
  | cons z zs ih =>
    have a : 0 ≤ (f z)^2 := by
      rw [show (f z)^2 = f z * f z by grind]
      by_cases h : 0 ≤ f z
      · exact Int.mul_nonneg h h
      have b : 0 ≤ -(f z) := by omega
      rw [show f z * f z = (-f z)*(-f z) by grind]
      exact Int.mul_nonneg b b
    simp only [hits,total,List.map_cons,List.sum_cons] at *
    rw [Int.mul_add]
    split <;> simp only [Int.mul_one,Int.mul_zero] <;> omega

/-- A finite Chebyshev bound on the number of failed sign probes. -/
theorem tail (ids : List Nat) (es : List Edge) (d : Nat → Int)
    (w : Edge → Int) (h : ∀ e ∈ es, Covers ids e) (nd : es.Nodup)
    (k : Int) :
    k * hits k (ensemble ids) (fun z =>
      probe ids es d w z - total ids d) ≤
      4 * (ensemble ids).length * total es (fun e => (w e)^2) := by
  rw [← variance ids es d w h nd]
  exact tail_aux _ _ _

def triangle : List Edge :=
  [⟨0,1,by decide⟩,⟨0,2,by decide⟩,⟨1,2,by decide⟩]

/-- The all-ones matrix on three coordinates has trace three.
The eight probes give 9 twice and 1 six times, with variance 12. -/
theorem triangle_example :
    let zs := ensemble [0,1,2]
    let f := probe [0,1,2] triangle (fun _ => 1) (fun _ => 1)
    total zs f = 24 ∧ total zs (fun z => (f z-3)^2) = 96 ∧
    hits 36 zs (fun z => f z-3) = 2 := by
  decide

end C26.Formalization
