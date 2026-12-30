import C26Lab.Fit

set_option warningAsError true

namespace C26.Leverage

open Lean.Grind C26.Fit

/-!
# Chapter 22. Why the row estimates are relative

The problem has two different directions. An embedding controls every
column combination of a matrix. Sampling needs lengths of its rows. A
bound for a single column combination has no immediate interpretation
as a bound for a single row. Two explicit tests of a nonnegative square
will carry the information across the transpose.

The calculations work over a linearly ordered field, including the real
numbers. We use the concrete finite matrices of Chapter 2. We start with
a supplied factorization and an embedding of the stated range. This
specifies a deterministic event on which to analyze a random sketch.
No probability of that event is assumed or computed here.
-/

variable {K : Type} [Field K] {n d m : Nat}

theorem combination (a b : K) (x y : Vec K d) :
    sq (mix a b x y) = a^2*sq x + b^2*sq y + 2*a*b*dot x y := by
  unfold sq
  rw [dot_mix, dot_swap (mix a b x y) x,
      dot_swap (mix a b x y) y, dot_mix, dot_mix, dot_swap y x]
  grind

variable [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K]
  [OrderedRing K]

/-!
## Lemma 22.1. The first map

Write B = UC where U has orthonormal columns and C is square and onto.
For a matrix T, suppose its action on every Bz distorts squared length by
at most θ and TB preserves squared length exactly. In the book the latter
condition is supplied by the QR step. Since U preserves lengths, Bz and
Cz have identical squared lengths. Substitution in the two inequalities
gives the column bounds below. We use integer multiples to avoid rounding
any of the constants.
-/

def Embeds (T : Mat K m n) (B : Mat K n d) (θ : K) : Prop :=
  ∀ z, (1-θ) * sq (mv B z) ≤ sq (mv T (mv B z)) ∧
    sq (mv T (mv B z)) ≤ (1+θ) * sq (mv B z)

def ColumnBounds (C : Mat K d d) : Prop :=
  ∀ z, 2 * sq (mv C z) ≤ 3 * sq z ∧ 3 * sq z ≤ 4 * sq (mv C z)

theorem columnBounds (U B : Mat K n d) (C : Mat K d d)
    (T : Mat K m n) (θ : K)
    (fac : Factor B U C) (ortho : Orthonormal U)
    (pilot : Embeds T B θ) (small : 3*θ ≤ 1)
    (aligned : ∀ z, sq (mv T (mv B z)) = sq z) :
    ColumnBounds C := by
  intro z
  have eq : sq (mv B z) = sq (mv C z) := by
    rw [fac]
    exact isometry U ortho _ _
  have bounds := pilot z
  rw [aligned, eq] at bounds
  have := OrderedRing.mul_le_mul_of_nonneg_right small
    (sq_nonneg (mv C z))
  grind

/-!
To identify row i, test B against an arbitrary column z. The ith
coordinate is the dot product of z with the ith row. The factorization
gives the same coordinate as the pairing of Cz with the ith row of U.
Move C to the other side of the pairing by the adjoint identity. Testing
at the difference of the two proposed rows now gives zero squared length.
-/

theorem transformedRow (U B : Mat K n d) (C : Mat K d d)
    (fac : Factor B U C) (i : Fin n) : B i = mv (tr C) (U i) := by
  have h (z : Vec K d) : dot z (B i) = dot z (mv (tr C) (U i)) := by
    rw [← dot_adj, dot_swap z, dot_swap (mv C z)]
    exact congrFun (fac z) i
  apply (sq_sub_zero _ _).mp
  unfold sq
  rw [dot_sub,h]
  grind

/-!
Set v = Cᵀu. For the lower bound, choose z with Cz = u. The column
bound gives 3‖z‖² ≤ 4‖u‖² and the adjoint identity gives ⟨v,z⟩ = ‖u‖².
Consequently the square of 4v−3z expands to
16‖v‖² + 9‖z‖² − 24‖u‖². Its nonnegativity forces 4‖v‖² ≥ 3‖u‖².

For the upper bound, use the square of 3u−2Cv. Its mixed term is
−12‖v‖², since ⟨u,Cv⟩ = ⟨v,v⟩. The remaining term 4‖Cv‖² is at most
6‖v‖². Rearrangement gives 2‖v‖² ≤ 3‖u‖². Neither calculation divides
by a row length, so a zero row causes no exceptional case.
-/

theorem rowBounds (C : Mat K d d) (onto : Onto C)
    (h : ColumnBounds C) (u : Vec K d) :
    3 * sq u ≤ 4 * sq (mv (tr C) u) ∧
    2 * sq (mv (tr C) u) ≤ 3 * sq u := by
  let v := mv (tr C) u
  constructor
  · obtain ⟨z,hz⟩ := onto u
    have h1 : dot v z = sq u := by
      unfold v
      rw [dot_swap, ← dot_adj, hz]
      rfl
    have h2 := (h z).2
    rw [hz] at h2
    have h3 := sq_nonneg (mix 4 (-3) v z)
    rw [combination,h1] at h3
    change 3 * sq u ≤ 4 * sq v
    grind
  · have h1 : dot u (mv C v) = sq v := by
      rw [dot_swap, dot_adj]
      rfl
    have h2 := (h v).1
    have h3 := sq_nonneg (mix 3 (-2) u (mv C v))
    rw [combination,h1] at h3
    change 2 * sq v ≤ 3 * sq u
    grind

/-!
## Lemma 22.1. Combining the two sketches

The second map supplies its estimate on the actual row under study.
The two error factors multiply. At the lower end this gives
(2/3)(3/4) = 1/2. At the upper end it gives (4/3)(3/2) = 2.
The next result returns the intermediate row bounds as well as the
bounds for the final weight. Only the first pair needs the first map.
-/

theorem safeWeight (U B : Mat K n d) (C : Mat K d d)
    (T : Mat K m n) (θ : K)
    (fac : Factor B U C) (ortho : Orthonormal U) (onto : Onto C)
    (pilot : Embeds T B θ) (small : 3*θ ≤ 1)
    (aligned : ∀ z, sq (mv T (mv B z)) = sq z)
    (i : Fin n) :
    (3/4)*sq (U i) ≤ sq (B i) ∧ sq (B i) ≤ (3/2)*sq (U i) ∧
      ∀ w : K, (2/3)*sq (B i) ≤ w → w ≤ (4/3)*sq (B i) →
        (1/2)*sq (U i) ≤ w ∧ w ≤ 2*sq (U i) := by
  have c := columnBounds U B C T θ fac ortho pilot small aligned
  have b := rowBounds C onto c (U i)
  rw [← transformedRow U B C fac i] at b
  grind

/-!
## Proposition 22.2. Check the denominator

Take a finite list of row indices. Each occurrence contributes its own
mass, so for an ordinary table use each row index once. Write s for the
score function, w for the weights, D for the sum of scores and W for the
sum of weights. D is called d in the book. Assume D is positive. We use
nonnegative scores throughout. The individual upper bound of one on a
leverage score is unnecessary for this estimate.

A pointwise inequality survives summation. Hence W lies between D/2
and 2D. The lower bound makes normalization legal. If D is zero the same
bounds force W to vanish, so proportional sampling would be undefined.
The upper bound will control the worst sampling ratio.
-/

variable {I : Type}

def Safe (xs : List I) (s w : I → K) : Prop :=
  ∀ i ∈ xs, 0 ≤ s i ∧ (1/2)*s i ≤ w i ∧ w i ≤ 2*s i

def prob (xs : List I) (w : I → K) (i : I) :=
  w i / total xs w

def Law (xs : List I) (s p : I → K) : Prop :=
  total xs p = 1 ∧ ∀ i ∈ xs, 0 ≤ p i ∧ p i ≤ 1 ∧ (0 < s i → 0 < p i)

theorem totalLe (xs : List I) (f g : I → K)
    (h : ∀ i ∈ xs, f i ≤ g i) : total xs f ≤ total xs g := by
  induction xs with
  | nil => rw [total, total]; grind
  | cons i xs ih =>
    simp only [List.forall_mem_cons] at h
    rw [total, total]
    have := ih h.2
    grind

theorem weightTotal (xs : List I) (s w : I → K) (h : Safe xs s w) :
    (1/2)*total xs s ≤ total xs w ∧ total xs w ≤ 2*total xs s := by
  rw [← total_scale, ← total_scale]
  exact ⟨totalLe _ _ _ (fun i hi => (h i hi).2.1),
         totalLe _ _ _ (fun i hi => (h i hi).2.2)⟩

theorem zeroBudget (xs : List I) (s w : I → K)
    (h : Safe xs s w) (z : total xs s = 0) : total xs w = 0 := by
  have := weightTotal xs s w h
  grind

theorem totalPos (xs : List I) (s w : I → K)
    (h : Safe xs s w) (d : 0 < total xs s) : 0 < total xs w := by
  have := weightTotal xs s w h
  grind

theorem belowTotal (xs : List I) (w : I → K)
    (h : ∀ i ∈ xs, 0 ≤ w i) (i : I) (hi : i ∈ xs) :
    w i ≤ total xs w := by
  induction xs with
  | nil => cases hi
  | cons j xs ih =>
    simp only [List.forall_mem_cons] at h
    rw [total]
    rcases List.mem_cons.mp hi with e | p
    · have q := totalLe xs (fun _ => 0) w h.2
      rw [total_zero] at q
      rw [e]
      grind
    · have := ih h.2 p
      grind

/-!
Each probability times W gives the original weight. Summing these
equalities shows that W times the total probability is W. Cancelling
positive W gives unit total. Nonnegative weights give nonnegative
probabilities, and the lower weight bound supplies positive probability
on every row with positive score. No weight can exceed its own total.
-/

theorem recover (xs : List I) (w : I → K) (p : 0 < total xs w)
    (i : I) : prob xs w i * total xs w = w i :=
  Field.div_mul_cancel (by grind)

theorem unitMass (xs : List I) (w : I → K) (p : 0 < total xs w) :
    total xs (prob xs w) = 1 := by
  have f : (fun i => total xs w * prob xs w i) = w := by
    funext i
    rw [CommSemiring.mul_comm, recover xs w p]
  have t := total_scale xs (total xs w) (prob xs w)
  rw [f] at t
  have := Field.mul_inv_cancel (show total xs w ≠ 0 by grind)
  grind

theorem probabilityLaw (xs : List I) (s w : I → K)
    (h : Safe xs s w) (d : 0 < total xs s) :
    Law xs s (prob xs w) := by
  have p := totalPos xs s w h d
  refine ⟨unitMass xs w p, ?_⟩
  intro i hi
  have wn (j : I) (hj : j ∈ xs) : 0 ≤ w j := by
    have := h j hj
    grind
  have l := h i hi
  have u := belowTotal xs w wn i hi
  have v := recover xs w p i
  refine ⟨?_,?_,?_⟩
  · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right p).mp
    grind
  · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right p).mp
    grind
  · intro t
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right p).mp
    grind

/-!
For a positive score, the inequalities W ≤ 2D and sᵢ ≤ 2wᵢ give
sᵢW ≤ 4Dwᵢ. Dividing by W yields the comparison sᵢ ≤ 4Dpᵢ.
Divide by the positive probability to bound the ratio. Dividing
instead by 4D gives the lower bound on the sampling probability.
-/

theorem ratioBounds (xs : List I) (s w : I → K)
    (h : Safe xs s w) (d : 0 < total xs s)
    (i : I) (hi : i ∈ xs) (pos : 0 < s i) :
    s i / (4 * total xs s) ≤ prob xs w i ∧
    s i / prob xs w i ≤ 4 * total xs s := by
  have p := totalPos xs s w h d
  have t := recover xs w p i
  have q := ((probabilityLaw xs s w h d).2 i hi).2.2 pos
  have a := OrderedRing.mul_le_mul_of_nonneg_left
    (weightTotal xs s w h).2 (h i hi).1
  have l := (h i hi).2.1
  have b := OrderedRing.mul_le_mul_of_nonneg_right l
    (show 0 ≤ total xs s by grind)
  have c : s i ≤ 4 * total xs s * prob xs w i := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right p).mp
    rw [Semiring.mul_assoc (4 * total xs s), t]
    grind
  constructor
  · have z : 0 < 4 * total xs s := by grind
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right z).mp
    rw [Field.div_mul_cancel (by grind)]
    rw [CommSemiring.mul_comm (prob xs w i)]
    exact c
  · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right q).mp
    rw [Field.div_mul_cancel (by grind)]
    exact c

/-!
The maximum in Chapter 18 is taken only over positive scores. A positive
sum gives a witness in that set, because a list whose every term is at
most zero would have nonpositive sum. A finite list with a witness has
a maximizing row. Inspect its first occurrence and the tail. If the tail
has no eligible row the head must be eligible. Otherwise compare the
best eligible tail row to the head when the latter is eligible too.
-/

theorem support (xs : List I) (s : I → K) (d : 0 < total xs s) :
    ∃ i ∈ xs, 0 < s i := by
  by_cases h : ∃ i ∈ xs, 0 < s i
  · exact h
  · have w (i : I) (hi : i ∈ xs) : s i ≤ 0 := by
      by_cases p : 0 < s i
      · exact False.elim (h ⟨i,hi,p⟩)
      · grind
    have t := totalLe xs s (fun _ => 0) w
    rw [total_zero] at t
    grind

theorem positiveMax (xs : List I) (s f : I → K)
    (h : ∃ i ∈ xs, 0 < s i) :
    ∃ j ∈ xs, 0 < s j ∧ ∀ i ∈ xs, 0 < s i → f i ≤ f j := by
  induction xs with
  | nil => obtain ⟨_,hi,_⟩ := h; cases hi
  | cons a xs ih =>
    by_cases tail : ∃ i ∈ xs, 0 < s i
    · obtain ⟨j,hj,pj,m⟩ := ih tail
      by_cases wins : 0 < s a ∧ f j ≤ f a
      · refine ⟨a,List.mem_cons_self,wins.1,?_⟩
        intro i hi pi
        rcases List.mem_cons.mp hi with e | u
        · rw [e]
          grind
        · have := m i u pi
          grind
      · refine ⟨j,List.mem_cons_of_mem a hj,pj,?_⟩
        intro i hi pi
        rcases List.mem_cons.mp hi with e | u
        · rw [e] at pi ⊢
          grind
        · exact m i u pi
    · obtain ⟨j,hj,pj⟩ := h
      have ja : j = a := by
        rcases List.mem_cons.mp hj with e | t
        · exact e
        · exact False.elim (tail ⟨j,t,pj⟩)
      refine ⟨j,hj,pj,?_⟩
      intro i hi pi
      rcases List.mem_cons.mp hi with e | t
      · rw [e,ja]
        grind
      · exact False.elim (tail ⟨i,t,pi⟩)

theorem sampling (xs : List I) (s w : I → K)
    (h : Safe xs s w) (d : 0 < total xs s) :
    let p := prob xs w
    Law xs s p ∧
      (∀ i ∈ xs, 0 < s i → s i / (4 * total xs s) ≤ p i) ∧
      ∃ j ∈ xs, 0 < s j ∧ s j / p j ≤ 4 * total xs s ∧
        ∀ i ∈ xs, 0 < s i → s i / p i ≤ s j / p j := by
  have r := ratioBounds xs s w h d
  obtain ⟨j,hj,pj,top⟩ := positiveMax xs s
    (fun i => s i / prob xs w i) (support xs s d)
  exact ⟨probabilityLaw xs s w h d, fun i hi pi => (r i hi pi).1,
    j,hj,pj,(r j hj pj).2,top⟩

/-!
## Exercise 22.4. A strict cutoff

Hold the pilot sketch and QR factorization fixed. This comparison
charges for the dense scalar operations in the two alternatives. It
does not price data transfer or selection of a failure probability.
With n = 10000 and d = 200, the direct cost is 400000000. Each compressed
column costs 2040000 units. At 196 columns the saving is 160000 units.
One more column takes the cost 1880000 units past the direct alternative.
The equivalence below includes every natural k, even zero.
-/

def direct (n d : Nat) := n*d^2
def compressed (n d k : Nat) := (d^2 + n*d)*k

theorem workCutoff (k : Nat) :
    (compressed 10000 200 k < direct 10000 200 ↔ k ≤ 196) ∧
    compressed 10000 200 196 + 160000 = direct 10000 200 ∧
    compressed 10000 200 197 = direct 10000 200 + 1880000 := by
  unfold compressed direct
  omega

end C26.Leverage
