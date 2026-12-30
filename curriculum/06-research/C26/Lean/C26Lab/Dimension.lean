import Std

set_option warningAsError true

namespace C26.Dimension

open Lean.Grind

/-!
# A row chosen after compression

Exercise 22.3 asks whether a single realized right sketch can simultaneously
preserve the length of every row. We first discard the metric. The number
of inputs and outputs alone forces any such linear map to erase a nonzero
row. A separate argument over ordered fields converts this algebraic fact
into the failure of a squared norm guarantee.

We work with a scalar field K and arbitrary natural dimensions. The field
may be the real numbers. No completeness or probabilistic assumption enters
the proof. All coordinates here have a finite index type, including the
empty type in dimension zero.
-/

abbrev Row (K : Type) (d : Nat) := Fin d → K

variable {K : Type} [Field K] {d k m : Nat}

def mix (a b : K) (x y : Row K d) : Row K d :=
  fun i => a * x i + b * y i

def Linear (F : Row K d → Row K k) : Prop :=
  ∀ (a b : K) x y j, F (mix a b x y) j = a * F x j + b * F y j

def pad (x : Row K d) : Row K (d+1) := Fin.cases 0 x

def Nonzero (x : Row K d) : Prop := ∃ i, x i ≠ 0

/-!
## Eliminate one output without losing a degree of freedom

Suppose the input has d+1 coordinates and the output k+1. We construct
a linear map from d coordinates into the original input space. Its image
is annihilated by the first output functional f, and a nonzero input to
this map stays nonzero. The remaining k outputs can then be handled by
induction.

Write Ux for the row formed by inserting a leading zero in x. If f vanishes
on all such rows, take U itself. Otherwise we can choose a row v on which
f is nonzero, with first coordinate one. Indeed, try the first basis row.
If that fails, add a padded row with nonzero f. This avoids any permutation
of the coordinates.
-/

theorem padLinear : Linear (pad (K := K) (d := d)) := by
  intro a b x y j
  cases j using Fin.cases with
  | zero => change (0 : K) = a*0+b*0; grind
  | succ i => rfl

theorem padNonzero {x : Row K d} (h : Nonzero x) :
    Nonzero (pad x) := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i.succ, hi⟩

theorem pivot (F : Row K (d+1) → Row K (k+1))
    (lin : Linear F) (x : Row K d) (h : F (pad x) 0 ≠ 0) :
    ∃ v, v 0 = 1 ∧ F v 0 ≠ 0 := by
  let e : Row K (d+1) := Fin.cases 1 (fun _ => 0)
  by_cases p : F e 0 = 0
  · refine ⟨mix 1 1 e (pad x), ?_, ?_⟩
    · change (1 : K)*1 + 1*0 = 1
      grind
    · rw [lin,p]
      grind
  · exact ⟨e, rfl, p⟩

/-!
Combine the padded row and pivot as f(v) Ux minus f(Ux) v. Their first
output cancels. The formula is linear because f is linear. It requires
no division by the pivot value.

To see why the construction keeps nonzero rows, suppose the combination
vanishes. Its leading coordinate reads minus f(Ux), so f(Ux) must be
zero. The remaining coordinates therefore read f(v) times x. Since f(v)
is nonzero, every coordinate of x must vanish too.
-/

def eliminate (F : Row K (d+1) → Row K (k+1))
    (v : Row K (d+1)) (x : Row K d) :=
  mix (F v 0) (-(F (pad x) 0)) (pad x) v

theorem eliminateLinear (F : Row K (d+1) → Row K (k+1))
    (lin : Linear F) (v : Row K (d+1)) :
    Linear (eliminate F v) := by
  intro a b x y i
  have ep : pad (mix a b x y) = mix a b (pad x) (pad y) :=
    funext (padLinear a b x y)
  unfold eliminate
  rw [ep,lin]
  unfold mix
  grind

theorem eliminateFirst (F : Row K (d+1) → Row K (k+1))
    (lin : Linear F) (v : Row K (d+1)) (x : Row K d) :
    F (eliminate F v x) 0 = 0 := by
  unfold eliminate
  rw [lin]
  grind

theorem eliminateNonzero (F : Row K (d+1) → Row K (k+1))
    (v : Row K (d+1)) (hv : v 0 = 1) (p : F v 0 ≠ 0)
    (x : Row K d) (h : Nonzero x) : Nonzero (eliminate F v x) := by
  obtain ⟨i, hi⟩ := h
  by_cases q : F (pad x) 0 = 0
  · refine ⟨i.succ, ?_⟩
    unfold eliminate mix
    rw [q, show pad x i.succ = x i from rfl]
    have := Field.mul_inv_cancel p
    grind
  · refine ⟨0, ?_⟩
    unfold eliminate mix
    rw [hv, show pad x 0 = 0 from rfl]
    grind

theorem reduction (F : Row K (d+1) → Row K (k+1))
    (lin : Linear F) :
    ∃ U : Row K d → Row K (d+1), Linear U ∧
      (∀ x, Nonzero x → Nonzero (U x)) ∧ ∀ x, F (U x) 0 = 0 := by
  by_cases h : ∀ x, F (pad x) 0 = 0
  · exact ⟨pad, padLinear, fun _ hx => padNonzero hx, h⟩
  · obtain ⟨x, hx⟩ := Classical.not_forall.mp h
    obtain ⟨v, hv, p⟩ := pivot F lin x hx
    exact ⟨eliminate F v, eliminateLinear F lin v,
      eliminateNonzero F v hv p, eliminateFirst F lin v⟩

/-!
## The dimension obstruction

With no outputs there are no equations to satisfy, and the hypothesis
leaves at least one input. For the induction step compose the reduction
U with F and drop the first output. The strict inequality of dimensions
persists because we removed one input and one output. By induction the
smaller map kills some nonzero x. Then Ux is nonzero, its first output
vanishes by construction, and all other outputs vanish by induction.
-/

theorem kernel (F : Row K d → Row K k) (lin : Linear F) (h : k < d) :
    ∃ x, Nonzero x ∧ ∀ j, F x j = 0 := by
  induction k generalizing d with
  | zero =>
    refine ⟨fun _ => 1, ⟨⟨0,h⟩, ?_⟩, fun j => Fin.elim0 j⟩
    exact Ne.symm Field.zero_ne_one
  | succ k ih =>
    cases d with
    | zero => omega
    | succ d =>
      obtain ⟨U, hu, hn, hz⟩ := reduction F lin
      let G : Row K d → Row K k := fun x j => F (U x) j.succ
      have hg : Linear G := by
        intro a b x y j
        have up : U (mix a b x y) = mix a b (U x) (U y) :=
          funext (hu a b x y)
        unfold G
        rw [up,lin]
      obtain ⟨x,hx,hg0⟩ := ih G hg (by omega)
      refine ⟨U x, hn x hx, ?_⟩
      intro j
      cases j using Fin.cases with
      | zero => exact hz x
      | succ i => exact hg0 i

/-!
## Right multiplication and the two-dimensional witness

Given a d by k matrix A, each component of the row xA is a sum of d
products. We implement this finite sum by peeling off the first coordinate
until the dimension is zero. The scalar and additive laws of the sum give
the linearity required above. Thus there is no separate assumption about
the kernel or rank of the matrix.
-/

def total : {n : Nat} → Row K n → K
  | 0, _ => 0
  | _+1, f => f 0 + total (fun i => f i.succ)

def right (A : Fin d → Fin k → K) (x : Row K d) : Row K k :=
  fun j => total (fun i => x i * A i j)

theorem totalMix (a b : K) (x y : Row K d) :
    total (mix a b x y) = a * total x + b * total y := by
  induction d with
  | zero =>
    rw [total, total, total]
    grind
  | succ d ih =>
    let u : Row K d := fun i => x i.succ
    let v : Row K d := fun i => y i.succ
    change (a*x 0 + b*y 0) + total (mix a b u v) =
      a*(x 0 + total u) + b*(y 0 + total v)
    rw [ih]
    grind

theorem rightLinear (A : Fin d → Fin k → K) : Linear (right A) := by
  intro a b x y j
  unfold right
  have p :
      (fun i => mix a b x y i * A i j) =
        mix a b (fun i => x i * A i j) (fun i => y i * A i j) := by
    funext i
    unfold mix
    grind
  rw [p,totalMix]

theorem hiddenRow (A : Fin d → Fin k → K) (h : k < d) :
    ∃ x, Nonzero x ∧ ∀ j, right A x j = 0 :=
  kernel _ (rightLinear A) h

/-!
For a two by one matrix with entries a and b, read the second entry,
negate it and append the first. The product is minus ba plus ab.
If either matrix entry is nonzero then the constructed row is nonzero.
For the zero column the general theorem still applies, although this
particular formula would return a zero row.
-/

def perp (a b : K) : Row K 2 := Fin.cases (-b) (fun _ => a)

def column (a b : K) : Fin 2 → Fin 1 → K :=
  Fin.cases (fun _ => a) (fun _ _ => b)

theorem perpendicular (a b : K) (h : a ≠ 0 ∨ b ≠ 0) :
    Nonzero (perp a b) ∧ ∀ j, right (column a b) (perp a b) j = 0 := by
  constructor
  · rcases h with p | p
    · exact ⟨(0 : Fin 1).succ,p⟩
    · refine ⟨0,?_⟩
      change -b ≠ 0
      grind
  · intro j
    change (-b)*a + (a*b + 0) = 0
    grind

/-!
## A sharp failure at the lower edge

We now use a linearly ordered field. The squared length of a nonzero row
is strictly positive since it contains a positive square with all other
terms nonnegative. A row killed by a map has output length zero. For every
relative tolerance below one the required lower endpoint is positive.
The same row therefore violates every such lower bound at once.

The quantifiers are the point of the exercise. First fix the map, then
choose the offending row. This result leaves open the probability that a
random map succeeds for a particular list selected before the random draw.
-/

def energy (x : Row K d) := total (fun i => (x i)^2)

theorem energyZero (x : Row K d) (h : ∀ i, x i = 0) :
    energy x = 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (x 0)^2 + energy (fun i : Fin d => x i.succ) = 0
    rw [h,ih _ (fun i => h i.succ)]
    grind

variable [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K]
  [OrderedRing K]

theorem energyNonneg (x : Row K d) : 0 ≤ energy x := by
  induction d with
  | zero =>
    change (0 : K) ≤ 0
    grind
  | succ d ih =>
    change 0 ≤ (x 0)^2 + energy (fun i : Fin d => x i.succ)
    have := ih (fun i => x i.succ)
    have := OrderedRing.sq_nonneg (a := x 0)
    grind

theorem energyPos (x : Row K d) (h : Nonzero x) : 0 < energy x := by
  induction d with
  | zero =>
    obtain ⟨i,_⟩ := h
    exact Fin.elim0 i
  | succ d ih =>
    change 0 < (x 0)^2 + energy (fun i : Fin d => x i.succ)
    obtain ⟨i, hi⟩ := h
    cases i using Fin.cases with
    | zero =>
      have t : 0 < (x 0)^2 := by
        have := OrderedRing.sq_nonneg (a := x 0)
        have := Field.mul_inv_cancel hi
        grind
      have := energyNonneg (fun i : Fin d => x i.succ)
      grind
    | succ i =>
      have := ih (fun i => x i.succ) ⟨i,hi⟩
      have := OrderedRing.sq_nonneg (a := x 0)
      grind

theorem adaptiveFailure (F : Row K d → Row K k)
    (lin : Linear F) (h : k < d) :
    ∃ x, Nonzero x ∧ (∀ j, F x j = 0) ∧
      ∀ γ : K, γ < 1 → energy (F x) < (1-γ)*energy x := by
  obtain ⟨x,hx,hz⟩ := kernel F lin h
  refine ⟨x,hx,hz,?_⟩
  intro γ hg
  rw [energyZero _ hz]
  exact OrderedRing.mul_pos (by grind) (energyPos x hx)

def PreservesAll (A : Fin d → Fin k → K) (γ : K) : Prop :=
  ∀ x, (1-γ)*energy x ≤ energy (right A x) ∧
       energy (right A x) ≤ (1+γ)*energy x

theorem noUniformSketch (A : Fin d → Fin k → K)
    (h : k < d) (γ : K) (hg : γ < 1) : ¬ PreservesAll A γ := by
  intro claim
  obtain ⟨x,_,_,bad⟩ := adaptiveFailure _ (rightLinear A) h
  have := bad γ hg
  have := (claim x).1
  grind

end C26.Dimension
