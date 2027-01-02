import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Prod
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Push

/-!
# Linear Systems in Lean

An independent proof companion in English. This is a partial edition. Numbers in
the text locate results and exercises in George J. Pappas, Linear Systems Theory,
Pella Press, 2027, DOI 10.5281/zenodo.23087184. Page references use printed
numbers. Add sixteen to find the corresponding sheet in the original PDF.

A useful first question about a set of possible states is whether we may
superpose two experiments. A second question is whether a measurement can
distinguish their initial conditions. The first leads to subspaces. The second
turns the same algebra into an instrument for studying a system over time.

Each proof below has a name. The small calculations use real scalars, even
when the data happen to be integers. Where the argument only uses the field
laws the scalar field is a parameter.
-/

namespace AItoBit.Systems.Spaces

open Module
open scoped Matrix RealInnerProductSpace

section Algebra
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-!
## A cancellation argument worth reusing

Proposition 1.1 and Exercise 1.1, pages 4 and 25. An additive identity is
determined by its effect on zero. Two proposed inverses give equal sums
after adding the same vector, so cancellation identifies them.

To study a scalar acting on the zero vector, expand the zero vector as a
sum of two zeros. The resulting vector is equal to twice itself. Cancelling
one copy gives the answer. There is a parallel argument with zero as a
scalar. Keeping the two roles of zero separate matters when we invert a
nonzero scalar in the final step.
-/

theorem identity_unique (e : V) (h : ∀ x : V, e + x = x) : e = 0 := by
  simpa only [add_zero] using h 0

theorem inverse_unique (x y z : V) (hy : x + y = 0) (hz : x + z = 0) :
    y = z :=
  add_left_cancel (hy.trans hz.symm)

theorem scalar_zero (K : Type*) [Field K] [Module K V] (x : V) :
    (0 : K) • x = 0 := by
  have h : (0 : K) • x + (0 : K) • x = (0 : K) • x + 0 := by
    rw [← add_smul, add_zero, add_zero]
  exact add_left_cancel h

theorem negative_unit (K : Type*) [Field K] [Module K V] (x : V) :
    (-1 : K) • x = -x := by
  apply inverse_unique x
  · calc
      x + (-1 : K) • x = (1 : K) • x + (-1 : K) • x := by rw [one_smul]
      _ = 0 := by rw [← add_smul, add_neg_cancel, scalar_zero K]
  · exact add_neg_cancel x

theorem scale_origin (a : K) : a • (0 : V) = 0 := by
  have h : a • (0 : V) + a • (0 : V) = a • (0 : V) + 0 := by
    rw [← smul_add, add_zero, add_zero]
  exact add_left_cancel h

theorem zero_product (a : K) (x : V) (h : a • x = 0) : a = 0 ∨ x = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  right
  calc
    x = (a⁻¹ * a) • x := by rw [inv_mul_cancel₀ ha, one_smul]
    _ = 0 := by rw [mul_smul, h, scale_origin]

/-!
## When does a collection of states form a subspace?

Theorem 1.1, page 7. A set of vectors is represented by a predicate. We
ask for an actual submodule with precisely that predicate as its carrier.
The witness of nonemptiness is essential. The empty set passes both
universal closure tests. Multiplication by zero turns the witness into
the missing origin.

Example 1.11, page 8. The same test distinguishes a plane given by a
homogeneous equation from its displaced copies. Evaluating at the origin
already rules out every nonzero displacement.
-/

def Realized (K : Type*) [Field K] [Module K V] (s : Set V) : Prop :=
  ∃ W : Submodule K V, (W : Set V) = s

theorem closure_test (K : Type*) [Field K] [Module K V] (s : Set V)
    (hs : s.Nonempty) :
    Realized K s ↔
      (∀ x ∈ s, ∀ y ∈ s, x + y ∈ s) ∧ (∀ a : K, ∀ x ∈ s, a • x ∈ s) := by
  constructor
  · rintro ⟨W, rfl⟩
    exact ⟨fun _ hx _ hy => W.add_mem hx hy, fun a _ hx => W.smul_mem a hx⟩
  · rintro ⟨add, scale⟩
    obtain ⟨z, hz⟩ := hs
    have h0 := scale 0 z hz
    rw [zero_smul] at h0
    exact ⟨{ carrier := s
             zero_mem' := h0
             add_mem' := fun {x y} hx hy => add x hx y hy
             smul_mem' := fun a {x} hx => scale a x hx }, rfl⟩

theorem plane_test (d : ℝ) :
    Realized ℝ {x : ℝ × ℝ × ℝ | x.1 + 2 * x.2.1 - x.2.2 = d} ↔ d = 0 := by
  constructor
  · rintro ⟨W, hW⟩
    have h : (0 : ℝ × ℝ × ℝ) ∈ (W : Set _) := W.zero_mem
    rw [hW] at h
    change (0 : ℝ) + 2 * 0 - 0 = d at h
    simpa using h.symm
  · rintro rfl
    let s := {x : ℝ × ℝ × ℝ | x.1 + 2 * x.2.1 - x.2.2 = 0}
    have hs : s.Nonempty := ⟨0, by change (0 : ℝ) + 2 * 0 - 0 = 0; norm_num⟩
    apply (closure_test ℝ s hs).2
    constructor
    · intro x hx y hy
      change x.1 + 2 * x.2.1 - x.2.2 = 0 at hx
      change y.1 + 2 * y.2.1 - y.2.2 = 0 at hy
      change x.1 + y.1 + 2 * (x.2.1 + y.2.1) - (x.2.2 + y.2.2) = 0
      linarith
    · intro a x hx
      change x.1 + 2 * x.2.1 - x.2.2 = 0 at hx
      change a * x.1 + 2 * (a * x.2.1) - a * x.2.2 = 0
      linarith only [congrArg (fun t : ℝ => a * t) hx]

/-!
## Combining state constraints

Propositions 1.2 and 1.3, pages 8 to 11. Intersection means meeting both
constraints. The sum permits an independent choice from each space. The
membership equivalence below identifies this description with the lattice
join. The span has an analogous universal property.

Exercise 1.4. Choose one vector exclusive to each space. If the union were
closed, their sum would lie on one side. Subtract the vector from that side.
The other one would have to belong there too. Conversely, under inclusion
the larger space already is the union.
-/

theorem intersection_test (U W : Submodule K V) (x : V) :
    x ∈ U ⊓ W ↔ x ∈ U ∧ x ∈ W := Iff.rfl

theorem sum_test (U W : Submodule K V) (x : V) :
    x ∈ U ⊔ W ↔ ∃ u ∈ U, ∃ w ∈ W, u + w = x :=
  Submodule.mem_sup

theorem least_span (s : Set V) (U : Submodule K V) :
    Submodule.span K s ≤ U ↔ s ⊆ (U : Set V) :=
  Submodule.span_le

theorem union_test (U W : Submodule K V) :
    Realized K ((U : Set V) ∪ (W : Set V)) ↔ U ≤ W ∨ W ≤ U := by
  constructor
  · rintro ⟨S, hS⟩
    by_cases h : U ≤ W
    · exact Or.inl h
    right
    obtain ⟨u, hu, hnu⟩ := Set.not_subset.mp (show ¬(U : Set V) ⊆ W from h)
    intro w hw
    have us : u ∈ (S : Set V) := by rw [hS]; exact Or.inl hu
    have ws : w ∈ (S : Set V) := by rw [hS]; exact Or.inr hw
    have sum : u + w ∈ (S : Set V) := S.add_mem us ws
    rw [hS] at sum
    rcases sum with left | right
    · simpa using U.sub_mem left hu
    · exact (hnu (by simpa using W.sub_mem right hw)).elim
  · rintro (h | h)
    · exact ⟨W, (Set.union_eq_self_of_subset_left h).symm⟩
    · exact ⟨U, (Set.union_eq_self_of_subset_right h).symm⟩

/-!
## Counting directions and recovering coefficients

Theorem 1.2 and Exercise 1.6. For a finite ambient space the sum counts
the common directions only once. The addition identity precedes subtraction
so that truncation of natural numbers cannot mask an error.

Proposition 1.4. A basis identifies the space with finitely supported
coefficients. Inverting the coordinate map constructs a vector. Applying
the map again proves uniqueness of its coefficients.
-/

theorem finite_from_generators {m : ℕ} (f : Fin m → V)
    (hf : Submodule.span K (Set.range f) = ⊤) : FiniteDimensional K V := by
  change Module.Finite K V
  rw [Module.finite_def, Submodule.fg_def]
  exact ⟨Set.range f, Set.finite_range f, hf⟩

theorem exchange_bound {m : ℕ} (f : Fin m → V)
    (hf : Submodule.span K (Set.range f) = ⊤) (g : Fin (m + 1) → V) :
    ¬ LinearIndependent K g := by
  letI := finite_from_generators f hf
  have bound : finrank K (Submodule.span K (Set.range f)) ≤ Fintype.card (Fin m) :=
    finrank_range_le_card (R := K) f
  rw [hf, finrank_top, Fintype.card_fin] at bound
  intro hg
  have lower := hg.fintype_card_le_finrank
  rw [Fintype.card_fin] at lower
  exact Nat.not_succ_le_self m (lower.trans bound)

theorem independent_size_iff_span [FiniteDimensional K V] {m : ℕ} (g : Fin m → V)
    (hg : LinearIndependent K g) :
    Submodule.span K (Set.range g) = ⊤ ↔ m = finrank K V := by
  have dim := finrank_span_eq_card hg
  rw [Fintype.card_fin] at dim
  constructor
  · intro h
    rw [h, finrank_top] at dim
    exact dim.symm
  · intro h
    exact Submodule.eq_top_of_finrank_eq (dim.trans h)

theorem dimension_cardinal (U : Submodule K V) : Module.rank K U ≤ Module.rank K V :=
  U.rank_le

theorem dimension_bound [FiniteDimensional K V] (U : Submodule K V) :
    finrank K U ≤ finrank K V := U.finrank_le

theorem count_directions [FiniteDimensional K V] (U W : Submodule K V) :
    finrank K (U ⊔ W : Submodule K V) =
      finrank K U + finrank K W - finrank K (U ⊓ W : Submodule K V) := by
  rw [← Submodule.finrank_sup_add_finrank_inf_eq U W, Nat.add_sub_cancel]

theorem unique_coordinates {ι : Type*} (b : Basis ι K V) (x : V) :
    ∃! c : ι →₀ K, b.repr.symm c = x := by
  refine ⟨b.repr x, b.repr.symm_apply_apply x, ?_⟩
  intro c hc
  exact b.repr.symm.injective (hc.trans (b.repr.symm_apply_apply x).symm)

end Algebra

/-!
## Four tests for families of square matrices

Problem 1.1 and Exercise 1.2, pages 6 and 25. In positive size every
subspace contains a matrix that cannot be inverted, namely zero. For
singular matrices choose a diagonal projection onto one coordinate and a
second projection onto all remaining coordinates. If at least two coordinates
exist, each projection loses a direction. Their sum recovers every direction.

The small sizes are different. In size one only zero is singular. In size
zero the empty identity is the only matrix and it is invertible. Upper
triangularity imposes homogeneous equations on individual entries. Vanishing
trace imposes a single homogeneous equation on the diagonal.
-/

section Matrices
open Matrix
abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

theorem units_exclude_origin (n : ℕ) [NeZero n] :
    ¬ Realized ℝ {M : Square n | IsUnit M} := by
  rintro ⟨W, hW⟩
  have h : (0 : Square n) ∈ (W : Set _) := W.zero_mem
  rw [hW] at h
  exact not_isUnit_zero h

theorem empty_size :
    Realized ℝ {M : Square 0 | IsUnit M} ∧
    ¬ Realized ℝ {M : Square 0 | ¬ IsUnit M} := by
  have all_units (M : Square 0) : IsUnit M := by
    rw [Subsingleton.elim M (1 : Square 0)]
    exact isUnit_one
  constructor
  · refine ⟨⊤, ?_⟩
    ext M
    exact ⟨fun _ => all_units M, fun _ => Submodule.mem_top⟩
  · rintro ⟨W, hW⟩
    have h : (0 : Square 0) ∈ (W : Set _) := W.zero_mem
    rw [hW] at h
    exact (show ¬ IsUnit (0 : Square 0) from h) (all_units 0)

theorem singular_one : Realized ℝ {M : Square 1 | ¬ IsUnit M} := by
  refine ⟨⊥, ?_⟩
  ext M
  change M ∈ (⊥ : Submodule ℝ (Square 1)) ↔ ¬ IsUnit M
  rw [Submodule.mem_bot, Matrix.isUnit_iff_isUnit_det, det_fin_one, isUnit_iff_ne_zero,
    not_not]
  constructor
  · rintro rfl
    rfl
  · intro h
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    exact h

theorem singular_addition_fails {n : ℕ} (hn : 2 ≤ n) :
    ¬ Realized ℝ {M : Square n | ¬ IsUnit M} := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hji : j ≠ i := by
    intro e
    have bad : (1 : ℕ) = 0 := congrArg Fin.val e
    omega
  let a := fun k : Fin n => if k = i then (1 : ℝ) else 0
  let b := fun k : Fin n => if k = i then (0 : ℝ) else 1
  have loses (v : Fin n → ℝ) (k : Fin n) (hk : v k = 0) :
      ¬ IsUnit (diagonal v) := by
    rw [Matrix.isUnit_iff_isUnit_det, det_diagonal,
      Finset.prod_eq_zero (Finset.mem_univ k) hk]
    exact not_isUnit_zero
  have restores : diagonal a + diagonal b = (1 : Square n) := by
    ext r c
    by_cases he : r = c
    · subst c
      by_cases hr : r = i <;> simp [Matrix.diagonal_apply, a, b, hr]
    · simp [Matrix.diagonal_apply, Matrix.one_apply, he]
  rintro ⟨W, hW⟩
  have ha : diagonal a ∈ (W : Set _) := by
    rw [hW]
    exact loses a j (by simp [a, hji])
  have hb : diagonal b ∈ (W : Set _) := by
    rw [hW]
    exact loses b i (by simp [b])
  have bad : diagonal a + diagonal b ∈ (W : Set _) := W.add_mem ha hb
  rw [hW, restores] at bad
  exact (show ¬ IsUnit (1 : Square n) from bad) isUnit_one

theorem triangular (n : ℕ) :
    Realized ℝ {M : Square n | ∀ i j, j < i → M i j = 0} := by
  refine ⟨{ carrier := {M : Square n | ∀ i j, j < i → M i j = 0}
            zero_mem' := fun _ _ _ => rfl
            add_mem' := ?_
            smul_mem' := ?_ }, rfl⟩
  · intro A B hA hB i j hij
    change A i j + B i j = 0
    rw [hA i j hij, hB i j hij, add_zero]
  · intro a A hA i j hij
    change a * A i j = 0
    rw [hA i j hij, mul_zero]

theorem traceless (n : ℕ) :
    Realized ℝ {M : Square n | M.trace = 0} :=
  ⟨LinearMap.ker (traceLinearMap (Fin n) ℝ ℝ), rfl⟩

/-!
## Reading a matrix in two directions

Problem 1.2 and Exercise 1.3. Transposition exchanges two off-diagonal
entries. The average stays fixed and the half difference changes sign.
This gives a direct sum without choosing an ordering of the off-diagonal
pairs. To recover either component from a proposed split, compare both
entries and add or subtract the equations.

The dimensions can also be counted on paper. There are n diagonal slots
and one free slot for every unordered pair of distinct indices in the
symmetric part. Skew symmetry forces a zero diagonal and leaves just those
pairs. The respective dimensions are n times its successor over two and n
times its predecessor over two. The formal argument below covers the split
and uniqueness. The dimension count remains to be formalized.
-/

noncomputable def mirror (n : ℕ) (s : ℝ) : Submodule ℝ (Square n) where
  carrier := {M | ∀ i j, M j i = s * M i j}
  zero_mem' := by intro i j; simp
  add_mem' := by
    intro A B hA hB i j
    change A j i + B j i = s * (A i j + B i j)
    rw [hA i j, hB i j, mul_add]
  smul_mem' := by
    intro a A hA i j
    change a * A j i = s * (a * A i j)
    rw [hA i j]
    ring

variable {n : ℕ}

theorem symmetric_test (M : Square n) : M ∈ mirror n 1 ↔ Mᵀ = M := by
  change (∀ i j, M j i = 1 * M i j) ↔ _
  simp only [one_mul]
  constructor
  · intro h
    exact Matrix.ext h
  · intro h i j
    exact congrArg (fun N : Square n => N i j) h

theorem skew_test (M : Square n) : M ∈ mirror n (-1) ↔ Mᵀ = -M := by
  change (∀ i j, M j i = -1 * M i j) ↔ _
  simp only [neg_one_mul]
  constructor
  · intro h
    exact Matrix.ext h
  · intro h i j
    exact congrArg (fun N : Square n => N i j) h

noncomputable def average (M : Square n) : Square n :=
  Matrix.of fun i j => (M i j + M j i) / 2

noncomputable def contrast (M : Square n) : Square n :=
  Matrix.of fun i j => (M i j - M j i) / 2

theorem split (M : Square n) :
    average M ∈ mirror n 1 ∧ contrast M ∈ mirror n (-1) ∧
    average M + contrast M = M := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    change (M j i + M i j) / 2 = 1 * ((M i j + M j i) / 2)
    ring
  · intro i j
    change (M j i - M i j) / 2 = -1 * ((M i j - M j i) / 2)
    ring
  · ext i j
    simp only [Matrix.add_apply, average, contrast, Matrix.of_apply]
    ring

theorem split_unique (M S A : Square n) (hs : S ∈ mirror n 1)
    (ha : A ∈ mirror n (-1)) (h : S + A = M) :
    S = average M ∧ A = contrast M := by
  subst M
  change ∀ i j, S j i = 1 * S i j at hs
  change ∀ i j, A j i = -1 * A i j at ha
  constructor <;> ext i j <;>
    simp only [average, contrast, Matrix.of_apply, Matrix.add_apply, hs i j, ha i j] <;> ring

theorem direct_split (n : ℕ) :
    mirror n 1 ⊔ mirror n (-1) = ⊤ ∧ mirror n 1 ⊓ mirror n (-1) = ⊥ := by
  constructor
  · apply top_unique
    intro M _
    exact Submodule.mem_sup.mpr
      ⟨average M, (split M).1, contrast M, (split M).2.1, (split M).2.2⟩
  · apply bot_unique
    intro M h
    obtain ⟨hs, ha⟩ := (intersection_test _ _ M).mp h
    rw [Submodule.mem_bot]
    ext i j
    have a : M j i = 1 * M i j := hs i j
    have b : M j i = -1 * M i j := ha i j
    change M i j = 0
    linarith
end Matrices

/-!
## Three samples decide independence

Exercise 1.5, page 25. Suppose the signal combination vanishes at every
nonnegative time. Cancel the common positive exponential. The remaining
affine part has zero second difference on the samples at zero, one and two.
The last signal contributes a multiple of the square of a nonzero difference.
Its coefficient must vanish. Two samples now determine the affine part.
-/

theorem signal_independence (a b c : ℝ)
    (h : ∀ t : ℝ, 0 ≤ t →
      a * Real.exp (-t) + b * (t * Real.exp (-t)) + c * Real.exp (-2*t) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have reduced (t : ℝ) (ht : 0 ≤ t) : a + b*t + c*Real.exp (-t) = 0 := by
    exact (mul_eq_zero.mp (show (a + b*t + c*Real.exp (-t)) * Real.exp (-t) = 0 by
      have e := h t ht
      rw [show -2*t = -t + -t by ring, Real.exp_add] at e
      linarith only [e])).resolve_right (Real.exp_pos _).ne'
  have e0 := reduced 0 le_rfl
  have e1 := reduced 1 (by norm_num)
  have e2 := reduced 2 (by norm_num)
  rw [show -(2 : ℝ) = -1 + -1 by norm_num, Real.exp_add] at e2
  norm_num at e0 e1
  have nz : 1 - Real.exp (-1) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))).ne'
  have product : c * (1 - Real.exp (-1)) ^ 2 = 0 := by
    linarith only [e0, e1, e2]
  have hc := (mul_eq_zero.mp product).resolve_right (pow_ne_zero 2 nz)
  exact ⟨by linarith, by rw [hc] at e1; linarith, hc⟩

/-!
## A change of basis is a decoding problem

Exercise 1.7 and Example 1.18. A triple represents the constant, linear
and quadratic coefficients in that order. The new generators have nested
initial segments of ones. To encode, add suffixes. To decode, subtract
successive coefficients and keep the last one. Thus the rows of the change
matrix are the first two consecutive differences and the last coordinate.
The two inverse identities prove that no coefficient is lost. Evaluation
at an arbitrary real argument checks the polynomial interpretation.
-/

noncomputable section

def encode (z : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (z.1 + z.2.1 + z.2.2, z.2.1 + z.2.2, z.2.2)

def decode (z : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (z.1 - z.2.1, z.2.1 - z.2.2, z.2.2)

theorem coordinates_roundtrip (z : ℝ × ℝ × ℝ) :
    encode (decode z) = z ∧ decode (encode z) = z := by
  rcases z with ⟨a,b,c⟩
  simp [encode, decode] <;> ring

theorem polynomial_value (a b c t : ℝ) :
    (decode (a,b,c)).1 + (decode (a,b,c)).2.1 * (1+t) +
      (decode (a,b,c)).2.2 * (1+t+t^2) = a + b*t + c*t^2 := by
  dsimp [decode]
  ring

theorem polynomial_example :
    decode (3,0,-1) = (3,1,-1) ∧ encode (3,1,-1) = (3,0,-1) := by
  norm_num [encode, decode]

/-!
Exercise 1.8, page 25. The entry in row i and column j is the ith
standard coordinate of basis vector j. Multiplication by this matrix
assembles a vector. To read off its new coordinates we therefore multiply
by the inverse. For the two diagonal directions of Example 1.20 the rows
of that inverse take half the sum and half the difference.
-/

theorem column_entry {n : ℕ} (b : Basis (Fin n) ℝ (Fin n → ℝ)) (i j : Fin n) :
    (Pi.basisFun ℝ (Fin n)).toMatrix b i j = b j i := by
  simp [Basis.toMatrix_apply]

theorem basis_coordinates {n : ℕ} (b : Basis (Fin n) ℝ (Fin n → ℝ))
    (x : Fin n → ℝ) :
    ((Pi.basisFun ℝ (Fin n)).toMatrix b)⁻¹ *ᵥ x = (b.repr x : Fin n → ℝ) := by
  let e := Pi.basisFun ℝ (Fin n)
  rw [Matrix.inv_eq_left_inv (b.toMatrix_mul_toMatrix_flip e)]
  exact Basis.toMatrix_mulVec_repr (b := e) (b' := b) x

theorem diagonal_coordinates (u v a b : ℝ) :
    (a + b = u ∧ a - b = v) ↔ (a = (u+v)/2 ∧ b = (u-v)/2) := by
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

theorem diagonal_example :
    ((3 + 1) / 2, (3 - 1) / 2) = ((2,1) : ℝ × ℝ) ∧
    ((2 + 1, 2 - 1) : ℝ × ℝ) = (3,1) := by norm_num

end

/-!
## How the norm remembers the inner product

Theorem 1.3, Problem 1.4 and Exercise 1.10. Equality in the absolute
Cauchy–Schwarz bound includes negative multiples. If the first vector is
zero the other vector is unrestricted. Expand the squared norm of the
sum and bound its cross term. Monotonicity of squaring on nonnegative
numbers gives the triangle inequality. Adding the corresponding expansion
for the difference instead cancels that cross term exactly.

In the maximum norm, both coordinate axes have unit length. Their sum and
difference also have unit length. The two sides of the parallelogram formula
would consequently be two and four. The contradiction rules out every
inner product compatible with this specific norm.
-/

section Geometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem schwarz (x y : E) :
    |inner ℝ x y| ≤ ‖x‖ * ‖y‖ ∧
    (|inner ℝ x y| = ‖x‖ * ‖y‖ ↔ x = 0 ∨ ∃ r : ℝ, y = r • x) := by
  refine ⟨abs_real_inner_le_norm x y, ?_⟩
  simpa only [Real.norm_eq_abs] using (norm_inner_eq_norm_tfae ℝ x y).out 1 3

theorem triangle_from_inner (x y : E) : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg x) (norm_nonneg y))).mp
  rw [norm_add_sq_real]
  linarith only [real_inner_le_norm x y]

theorem parallelogram (x y : E) :
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real]
  ring

theorem maximum_plane : ¬ Nonempty (InnerProductSpace ℝ (ℝ × ℝ)) := by
  rintro ⟨ip⟩
  letI := ip
  have h := parallelogram ((1,0) : ℝ × ℝ) (0,1)
  norm_num [Prod.norm_def, Real.norm_eq_abs, max_def, Prod.mk_add_mk, Prod.mk_sub_mk] at h

/-!
## Orthonormalization preserves the whole sequence of spans

Proposition 1.5 and Theorem 1.4. Use the ordered index set of a finite
list. No residual can vanish because that would express a new input in
the preceding span. Normalization changes each residual by a nonzero
factor. First remove those factors, then use triangularity to compare
each initial segment with the corresponding input segment. The statement
about each prefix is stronger than an equality for the final span alone.
-/

open InnerProductSpace

theorem independent_frame {n : ℕ} {f : Fin n → E} (h : Orthonormal ℝ f) :
    LinearIndependent ℝ f := h.linearIndependent

theorem all_prefixes {n : ℕ} (v : Fin n → E) (h : LinearIndependent ℝ v) :
    (∀ i, gramSchmidt ℝ v i ≠ 0) ∧ Orthonormal ℝ (gramSchmidtNormed ℝ v) ∧
    ∀ j, Submodule.span ℝ (gramSchmidtNormed ℝ v '' Set.Iic j) =
      Submodule.span ℝ (v '' Set.Iic j) := by
  refine ⟨fun i => gramSchmidt_ne_zero i h, gramSchmidtNormed_orthonormal h, ?_⟩
  intro j
  rw [span_gramSchmidtNormed, span_gramSchmidt_Iic]

end Geometry
end AItoBit.Systems.Spaces

/-!
## Linear maps and the information in a measurement

A sensor can lose information even when it reports the correct reading every time.
For instance, three sensors may record two independent quantities and their sum.
The third reading checks consistency. It cannot resolve a state ambiguity left by the
other two. This chapter separates those two issues, then uses them to design inputs
and to compare sensors. References are to pages 27 through 48 in the printed edition.

Start with Proposition 2.1 on page 28. Given a function with no extra structure,
test it on a mixture of two vectors. We recover addition by setting both weights
to one, and scaling by suppressing the second term. Lean can then bundle the
function with its two laws. For a finite sum we use the additive law on the whole
sum before taking each scalar outside the map.
-/

namespace AItoBit.Systems.Maps

open Module

section Linear
variable {X Y Z : Type*}
variable [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
variable [AddCommGroup Z] [Module ℝ Z]

theorem mixture_test (f : X → Y) :
    (∃ A : X →ₗ[ℝ] Y, ∀ x, A x = f x) ↔
    ∀ (a b : ℝ) (x y : X), f (a • x + b • y) = a • f x + b • f y := by
  constructor
  · rintro ⟨A, hA⟩ a b x y
    rw [← hA, ← hA, ← hA, map_add, map_smul, map_smul]
  · intro h
    refine ⟨{ toFun := f, map_add' := ?_, map_smul' := ?_ }, fun _ => rfl⟩
    · intro x y
      simpa using h 1 1 x y
    · intro a x
      simpa using h a 0 x 0

theorem finite_mixture (A : X →ₗ[ℝ] Y) {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) (v : ι → X) :
    A (∑ i ∈ s, a i • v i) = ∑ i ∈ s, a i • A (v i) := by
  simp only [map_sum, map_smul]

/-!
## A quick test for offsets

Exercises 2.1a and 2.1b on page 47. A fixed bias is visible with a zero input.
Conversely, removing that bias leaves the original linear map. The argument
applies to any real linear map, including a rectangular matrix acting on vectors.
-/

theorem bias_test (A : X →ₗ[ℝ] Y) (b : Y) :
    (∃ F : X →ₗ[ℝ] Y, ∀ x, F x = A x + b) ↔ b = 0 := by
  constructor
  · rintro ⟨F, h⟩
    simpa using (h 0).symm
  · rintro rfl
    exact ⟨A, fun x => (add_zero (A x)).symm⟩

theorem shifted_scalar :
    ¬ ∃ F : ℝ →ₗ[ℝ] ℝ, ∀ x, F x = x + 5 := by
  rintro ⟨F, h⟩
  have hc := h 0
  norm_num at hc

/-!
## What survives a cascade

Propositions 2.2 and 2.3 on pages 29 and 30. A cascade is itself a linear
map. Its kernel and range are already submodules in Mathlib. We check the
membership rules explicitly, so the two ambient spaces remain visible.
Theorem 2.1 on page 32 then reduces injectivity to a test on the zero reading.
-/

theorem cascade (A : X →ₗ[ℝ] Y) (B : Y →ₗ[ℝ] Z) :
    ∃ C : X →ₗ[ℝ] Z, ∀ x, C x = B (A x) :=
  ⟨B.comp A, fun _ => rfl⟩

theorem kernel_subspace (A : X →ₗ[ℝ] Y) :
    ∃ K : Submodule ℝ X, ∀ x, x ∈ K ↔ A x = 0 :=
  ⟨LinearMap.ker A, fun _ => LinearMap.mem_ker⟩

theorem range_subspace (A : X →ₗ[ℝ] Y) :
    ∃ S : Submodule ℝ Y, ∀ y, y ∈ S ↔ ∃ x, A x = y :=
  ⟨LinearMap.range A, fun _ => LinearMap.mem_range⟩

theorem injectivity (A : X →ₗ[ℝ] Y) :
    Function.Injective A ↔ LinearMap.ker A = ⊥ :=
  LinearMap.ker_eq_bot.symm

/-!
## Count the missing directions

Lemma 2.1 and Theorem 2.2 on page 33. Extend the independent set to a basis.
In finite dimension its cardinality is the dimension. Starting with a basis of
the kernel, only the new directions can contribute to the range. If a mixture of
their images vanishes, its preimage belongs to the kernel, so independence of the
extended basis forces all the new coefficients to vanish. This explains the
rank formula we invoke from Mathlib. The codomain need not be finite dimensional.

Corollary 2.1 on page 34 and Exercises 2.13a and 2.13b on page 48 compare both
dimensions. The conclusions include zero dimensions.
-/

theorem extend_independent_set (s : Set X) (h : LinearIndepOn ℝ id s) :
    ∃ t : Set X, s ⊆ t ∧ ∃ b : Basis t ℝ X, ∀ i, b i = (i : X) :=
  ⟨_, Basis.subset_extend h, Basis.extend h, Basis.extend_apply_self h⟩

theorem rank_nullity [FiniteDimensional ℝ X] (A : X →ₗ[ℝ] Y) :
    finrank ℝ (LinearMap.range A) + finrank ℝ (LinearMap.ker A) = finrank ℝ X :=
  A.finrank_range_add_finrank_ker

theorem size_bound [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (A : X →ₗ[ℝ] Y) :
    finrank ℝ (LinearMap.range A) ≤ min (finrank ℝ Y) (finrank ℝ X) :=
  le_min (Submodule.finrank_le _) (LinearMap.finrank_range_le A)

theorem too_many_inputs [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (A : X →ₗ[ℝ] Y) (h : finrank ℝ Y < finrank ℝ X) :
    LinearMap.ker A ≠ ⊥ ∧ ¬ Function.Injective A := by
  have hk : LinearMap.ker A ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt h
  exact ⟨hk, fun hi => hk ((injectivity A).mp hi)⟩

theorem too_many_outputs [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (A : X →ₗ[ℝ] Y) (h : finrank ℝ X < finrank ℝ Y) :
    ¬ Function.Surjective A :=
  fun hs => (not_le_of_gt h) (LinearMap.finrank_le_finrank_of_surjective hs)

theorem full_dimension [FiniteDimensional ℝ X] (U : Submodule ℝ X)
    (h : finrank ℝ U = finrank ℝ X) : U = ⊤ :=
  Submodule.eq_top_of_finrank_eq h

theorem equal_dimensions [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (A : X →ₗ[ℝ] Y) (h : finrank ℝ X = finrank ℝ Y) :
    Function.Injective A ↔ Function.Surjective A :=
  LinearMap.injective_iff_surjective_of_finrank_eq_finrank h

/-!
## Coordinates and the direction of a basis change

Theorems 2.3 and 2.4 and Proposition 2.4 on pages 35 through 38. The first
index of a matrix selects an output coordinate. In a product the middle bases
must agree. To change the input basis we first decode the new coordinates
in the old basis. On the output side we do the reverse. Both conversion
matrices represent the identity between different coordinate descriptions.
For Proposition 2.5 we check the numerical invariance of rank.
-/

section Coordinates
variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
variable [DecidableEq I] [DecidableEq J]
variable (u : Basis I ℝ X) (v : Basis J ℝ Y) (w : Basis K ℝ Z)

theorem matrix_entry (A : X →ₗ[ℝ] Y) (i : J) (j : I) :
    LinearMap.toMatrix u v A i j = v.repr (A (u j)) i :=
  LinearMap.toMatrix_apply u v A i j

theorem matrix_action (A : X →ₗ[ℝ] Y) (x : X) :
    (LinearMap.toMatrix u v A).mulVec (u.repr x) = v.repr (A x) :=
  LinearMap.toMatrix_mulVec_repr u v A x

theorem matrix_cascade (A : X →ₗ[ℝ] Y) (B : Y →ₗ[ℝ] Z) :
    LinearMap.toMatrix u w (B.comp A) =
      LinearMap.toMatrix v w B * LinearMap.toMatrix u v A :=
  LinearMap.toMatrix_comp u v w B A

theorem coordinate_change (u' : Basis I ℝ X) (v' : Basis J ℝ Y)
    (A : X →ₗ[ℝ] Y) :
    LinearMap.toMatrix u' v' A =
      LinearMap.toMatrix v v' LinearMap.id * LinearMap.toMatrix u v A *
      LinearMap.toMatrix u' u LinearMap.id := by
  rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp] <;> rfl

theorem conversion_inverse (u' : Basis I ℝ X) :
    LinearMap.toMatrix u u' LinearMap.id * LinearMap.toMatrix u' u LinearMap.id
      = 1 := by
  rw [← LinearMap.toMatrix_comp] <;> exact LinearMap.toMatrix_id u'

theorem rank_in_coordinates (A : X →ₗ[ℝ] Y) :
    (LinearMap.toMatrix u v A).rank = finrank ℝ (LinearMap.range A) := by
  rw [Matrix.rank_eq_finrank_range_toLin _ v u, Matrix.toLin_toMatrix]

end Coordinates

/-!
## Solve one equation completely

Theorem 2.5 on pages 39 and 40. The range test comes first. Once we have a
solution, subtract it from a second solution and observe that the difference
has zero image. In the reverse direction a kernel vector changes the input
without changing the output. For infinitely many solutions we need distinct
inputs. Adding all real multiples of a nonzero kernel vector gives an injection
from the real line into the solution set.
-/

theorem solvable (A : X →ₗ[ℝ] Y) (y : Y) :
    (∃ x, A x = y) ↔ y ∈ LinearMap.range A :=
  LinearMap.mem_range.symm

theorem fibre (A : X →ₗ[ℝ] Y) (x₀ : X) (y : Y) (h : A x₀ = y) (x : X) :
    A x = y ↔ ∃ z ∈ LinearMap.ker A, x = x₀ + z := by
  constructor
  · intro hx
    refine ⟨x - x₀, LinearMap.mem_ker.mpr ?_, ?_⟩
    · rw [map_sub, hx, h, sub_self]
    · rw [add_comm, sub_add_cancel]
  · rintro ⟨z, hz, rfl⟩
    rw [map_add, h, LinearMap.mem_ker.mp hz, add_zero]

theorem one_solution (A : X →ₗ[ℝ] Y) (x₀ : X) (y : Y) (h : A x₀ = y) :
    (∃! x, A x = y) ↔ LinearMap.ker A = ⊥ := by
  constructor
  · intro hu
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    have he : x₀ + z = x₀ := hu.unique (by rw [map_add, hz, add_zero, h]) h
    exact add_left_cancel (he.trans (add_zero x₀).symm)
  · intro hk
    exact ⟨x₀, h, fun x hx => (injectivity A).mpr hk (hx.trans h.symm)⟩

theorem infinitely_many (A : X →ₗ[ℝ] Y) (x₀ : X) (y : Y) (h : A x₀ = y)
    (hk : LinearMap.ker A ≠ ⊥) : {x | A x = y}.Infinite := by
  classical
  have he : ∃ z, A z = 0 ∧ z ≠ 0 := by
    by_contra hnone
    apply hk
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    by_contra hn
    exact hnone ⟨z, hz, hn⟩
  obtain ⟨z, hz, hn⟩ := he
  apply Set.infinite_of_injective_forall_mem (f := fun t : ℝ => x₀ + t • z)
  · intro a b hab
    exact smul_left_injective ℝ hn (add_left_cancel hab)
  · intro t
    change A (x₀ + t • z) = y
    rw [map_add, map_smul, hz, smul_zero, add_zero, h]

/-!
## Inverse maps and the size of the space of maps

Exercise 2.11 on page 48. Bundle a bijection as a linear equivalence and
take its inverse. Operations on maps act separately at each input. A map
is specified by one output for every input basis vector, so the number
of free scalar coordinates is the product of the two dimensions.
-/

theorem inverse_linear (A : X →ₗ[ℝ] Y) (h : Function.Bijective A) :
    ∃ B : Y →ₗ[ℝ] X, (∀ x, B (A x) = x) ∧ (∀ y, A (B y) = y) := by
  let e := LinearEquiv.ofBijective A h
  exact ⟨e.symm.toLinearMap, e.symm_apply_apply, e.apply_symm_apply⟩

theorem maps_form_space : Nonempty (Module ℝ (X →ₗ[ℝ] Y)) :=
  ⟨inferInstance⟩

theorem operations_pointwise (A B : X →ₗ[ℝ] Y) (a : ℝ) (x : X) :
    (A + B) x = A x + B x ∧ (a • A) x = a • A x :=
  ⟨rfl, rfl⟩

theorem map_dimension [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] :
    finrank ℝ (X →ₗ[ℝ] Y) = finrank ℝ X * finrank ℝ Y :=
  Module.finrank_linearMap ℝ ℝ X Y

/-!
## Why the rank can fall twice

Exercise 2.12 on page 48. A second map cannot distinguish inputs already
identified by the first. Its image of the intermediate range has dimension
at most that of the intermediate range and lies inside the final range.
In the strict example the first projection keeps only the first coordinate.
The second keeps only the second, so no information survives the pair.
-/

theorem cascade_subspaces (A : X →ₗ[ℝ] Y) (B : Y →ₗ[ℝ] Z) :
    LinearMap.ker A ≤ LinearMap.ker (B.comp A) ∧
    LinearMap.range (B.comp A) ≤ LinearMap.range B :=
  ⟨LinearMap.ker_le_ker_comp A B, LinearMap.range_comp_le_range A B⟩

theorem cascade_rank [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (A : X →ₗ[ℝ] Y) (B : Y →ₗ[ℝ] Z) :
    finrank ℝ (LinearMap.range (B.comp A)) ≤
      min (finrank ℝ (LinearMap.range A)) (finrank ℝ (LinearMap.range B)) := by
  refine le_min ?_ (Submodule.finrank_mono (cascade_subspaces A B).2)
  rw [LinearMap.range_comp]
  exact Submodule.finrank_map_le B (LinearMap.range A)

theorem strict_drop :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, (B * A).rank < min A.rank B.rank := by
  classical
  let a : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
  let b : Fin 2 → ℝ := fun i => if i = 0 then 0 else 1
  refine ⟨Matrix.diagonal a, Matrix.diagonal b, ?_⟩
  have hz : (fun i => b i * a i) = (0 : Fin 2 → ℝ) := by
    funext i
    by_cases h : i = 0 <;> simp [a, b, h]
  rw [Matrix.diagonal_mul_diagonal, hz, Matrix.diagonal_zero', Matrix.rank_zero,
    Matrix.rank_diagonal, Matrix.rank_diagonal]
  exact lt_min (Fintype.card_pos_iff.mpr ⟨⟨0, by simp [a]⟩⟩)
    (Fintype.card_pos_iff.mpr ⟨⟨1, by simp [b]⟩⟩)

end Linear

/-!
## Steering and sensing with two coordinates

Exercise 2.7 on page 47. The state is a pair of real numbers. We count the
number of updates. A run of length zero always returns its initial state.
The input index is chronological, starting at zero. In the first system
the second coordinate doubles regardless of every control choice. It can
vanish in finite time only if it was zero initially. In that case the
first update can cancel the first coordinate.
-/

section Control

abbrev State := ℝ × ℝ

noncomputable def axisRun (s : State) (u : ℕ → ℝ) : ℕ → State
  | 0 => s
  | t + 1 => ((axisRun s u t).1 + u t, 2 * (axisRun s u t).2)

theorem axis_invariant (s : State) (u : ℕ → ℝ) (t : ℕ) :
    (axisRun s u t).2 = 2 ^ t * s.2 := by
  induction t with
  | zero => simp [axisRun]
  | succ t ih =>
    change 2 * (axisRun s u t).2 = 2 ^ (t + 1) * s.2
    rw [ih, pow_succ]
    ring

theorem axis_one_step (s : State) (u : ℕ → ℝ) :
    axisRun s u 1 = 0 ↔ u 0 = -s.1 ∧ s.2 = 0 := by
  change (s.1 + u 0, 2 * s.2) = ((0 : ℝ), (0 : ℝ)) ↔ _
  rw [Prod.mk.injEq]
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

theorem axis_reachable (s : State) :
    (∃ (u : ℕ → ℝ) (t : ℕ), axisRun s u t = 0) ↔ s.2 = 0 := by
  constructor
  · rintro ⟨u, t, ht⟩
    have hz : (2 : ℝ) ^ t * s.2 = 0 := by
      exact (axis_invariant s u t).symm.trans (congrArg Prod.snd ht)
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (by norm_num))
  · intro hs
    exact ⟨fun _ => -s.1, 1, (axis_one_step _ _).mpr ⟨rfl, hs⟩⟩

/-!
## The rotating system

Now the second coordinate moves into the first slot on each update.
For a state with coordinates x and y the next state is y paired with the
difference between the input and x. A second update sends the pair to zero
precisely when the controls arrive in order x, y. Consequently a nonzero
initial second coordinate forces two steps. The requested simulation
uses two unit inputs.
-/

noncomputable def turn (s : State) (u : ℝ) : State :=
  (s.2, -s.1 + u)

theorem turn_one (s : State) (u : ℝ) :
    turn s u = 0 ↔ s.2 = 0 ∧ u = s.1 := by
  change (s.2, -s.1 + u) = ((0 : ℝ), (0 : ℝ)) ↔ _
  rw [Prod.mk.injEq]
  constructor <;> rintro ⟨h, k⟩ <;> exact ⟨h, by linarith⟩

theorem turn_two (s : State) (u v : ℝ) :
    turn (turn s u) v = 0 ↔ u = s.1 ∧ v = s.2 := by
  rw [turn_one]
  change (-s.1 + u = 0 ∧ v = s.2) ↔ _
  constructor <;> rintro ⟨h, k⟩ <;> exact ⟨by linarith, k⟩

theorem at_rest_without_input (s : State) :
    (∃ u : ℕ → ℝ, axisRun s u 0 = 0) ↔ s = 0 :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨fun _ => 0, h⟩⟩

theorem turn_can_stop (s : State) : ∃ u v, turn (turn s u) v = 0 :=
  ⟨s.1, s.2, (turn_two _ _ _).mpr ⟨rfl, rfl⟩⟩

theorem turn_simulation :
    turn (1, 1) 1 = (1, 0) ∧ turn (turn (1, 1) 1) 1 = 0 :=
  ⟨by simp [turn], (turn_two _ _ _).mpr ⟨rfl, rfl⟩⟩

/-!
## What a sensor misses

Exercise 2.8 on page 48. A silent state gives a zero reading at each time
strictly below the horizon. At horizon zero every state is silent. For a cart
with constant velocity, the velocity sensor misses precisely the position axis
as soon as we take at least one sample. The position sensor sees the starting
position first and the sum of position and velocity next. Subtraction recovers
the velocity. Under a quarter turn the first coordinates already give both
unknowns in order.
-/

noncomputable def coast (s : State) : ℕ → State
  | 0 => s
  | t + 1 => ((coast s t).1 + (coast s t).2, (coast s t).2)

def silent (sensor : State → ℝ) (s : State) (N : ℕ) : Prop :=
  ∀ t : ℕ, t < N → sensor (coast s t) = 0

theorem no_observations (C : State → ℝ) (s : State) : silent C s 0 :=
  fun t ht => (Nat.not_lt_zero t ht).elim

theorem velocity_constant (s : State) (t : ℕ) : (coast s t).2 = s.2 := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

theorem hidden_axis (s : State) (N : ℕ) (hN : 0 < N) :
    silent Prod.snd s N ↔ ∃ a : ℝ, s = a • ((1 : ℝ), (0 : ℝ)) := by
  constructor
  · intro h
    have hv : s.2 = 0 := h 0 hN
    exact ⟨s.1, Prod.ext (by simp) (by simp [hv])⟩
  · rintro ⟨a, rfl⟩ t _
    rw [velocity_constant]
    simp

theorem two_positions (s : State) (N : ℕ) (hN : 2 ≤ N) :
    silent Prod.fst s N ↔ s = 0 := by
  constructor
  · intro h
    have hp : s.1 = 0 := h 0 (lt_of_lt_of_le (by decide : 0 < 2) hN)
    have hq : s.1 + s.2 = 0 := h 1 hN
    exact Prod.ext hp (by simpa [hp] using hq)
  · rintro rfl t ht
    clear ht
    have hz : coast 0 t = 0 := by
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [coast, ih]
        exact Prod.ext (zero_add _) rfl
    exact congrArg Prod.fst hz

theorem reconstruct_cart (s : State) :
    ((coast s 0).1, (coast s 1).1 - (coast s 0).1) = s := by
  change (s.1, s.1 + s.2 - s.1) = s
  exact Prod.ext rfl (add_sub_cancel_left _ _)

theorem turn_observable :
    Function.Injective (fun s : State => (s.1, (turn s 0).1)) :=
  fun _ _ h => h

end Control

/-!
## Size of a cascade

Proposition 2.6 on page 44. In Mathlib a continuous linear map between
normed spaces has the operator norm. Apply its bound to a single input,
then to the output of the first map in a composition. The remaining
inequalities concern the space of maps itself.
-/

section Bounds
variable {E F G : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem gain (A : E →L[ℝ] F) (x : E) : ‖A x‖ ≤ ‖A‖ * ‖x‖ :=
  A.le_opNorm x

theorem sum_gain (A B : E →L[ℝ] F) : ‖A + B‖ ≤ ‖A‖ + ‖B‖ :=
  norm_add_le A B

theorem scale_gain (A : E →L[ℝ] F) (a : ℝ) : ‖a • A‖ = |a| * ‖A‖ := by
  rw [norm_smul, Real.norm_eq_abs]

theorem cascade_gain (A : E →L[ℝ] F) (B : F →L[ℝ] G) :
    ‖B.comp A‖ ≤ ‖B‖ * ‖A‖ :=
  B.opNorm_comp_le A

theorem zero_gain (A : E →L[ℝ] F) : 0 ≤ ‖A‖ ∧ (‖A‖ = 0 ↔ A = 0) :=
  ⟨norm_nonneg A, norm_eq_zero⟩

/-!
## An even function cannot detect a sign

Exercise 2.1g on page 47. A norm takes the same value at a vector and its
negative. A linear functional must return opposite values. The proof uses
a nonzero vector, as the norm on the zero space really is linear.
-/

theorem norm_is_not_linear [Nontrivial E] :
    ¬ ∃ A : E →ₗ[ℝ] ℝ, ∀ x, A x = ‖x‖ := by
  rintro ⟨A, h⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have he := h (-x)
  rw [map_neg, h, norm_neg] at he
  have hp := norm_pos_iff.mpr hx
  linarith

end Bounds

/-!
## Rearranging products

Exercises 2.6a and 2.6b on page 47. A rectangular product and its reversed
product can have different sizes, yet their diagonal sums agree. Under
similarity, cycling the factors makes the two inverse matrices adjacent.
The determinant argument uses multiplicativity and cancellation in the
scalar field.
-/

section Matrices
variable {m n : ℕ}

theorem cycle_trace (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    Matrix.trace (A * B) = Matrix.trace (B * A) :=
  Matrix.trace_mul_comm A B

theorem similarity (A T : Matrix (Fin n) (Fin n) ℝ) (h : IsUnit T) :
    (T * A * T⁻¹).trace = A.trace ∧ (T * A * T⁻¹).det = A.det := by
  have hd := T.isUnit_iff_isUnit_det.mp h
  constructor
  · rw [Matrix.trace_mul_cycle, T.nonsing_inv_mul hd, one_mul]
  · rw [Matrix.det_mul, Matrix.det_mul, mul_comm T.det A.det, mul_assoc,
      ← Matrix.det_mul, T.mul_nonsing_inv hd, Matrix.det_one, mul_one]

/-!
## Inverses and commutators

Exercise 2.14 on page 48. Move the factor B across the difference of the
identity and a product. The resulting factor cancels the known inverse.
For the second identity subtract each matrix from the identity. The two
differences multiply to the identity, so their product in reverse order
must also be the identity for finite square matrices.

Finally the trace of a commutator vanishes. The identity has positive
trace in positive dimension. The dimension restriction is essential because
in dimension zero the unique matrix is both zero and the identity.
-/

theorem reverse_product_inverse (A B : Matrix (Fin n) (Fin n) ℝ)
    (h : IsUnit (1 - A * B)) :
    IsUnit (1 - B * A) ∧ (1 - B * A)⁻¹ = 1 + B * (1 - A * B)⁻¹ * A := by
  have hs : (1 - B * A) * B = B * (1 - A * B) := by
    rw [sub_mul, one_mul, mul_sub, mul_one, mul_assoc]
  have hi := (1 - A * B).mul_nonsing_inv ((1 - A * B).isUnit_iff_isUnit_det.mp h)
  have hc : (1 - B * A) * (1 + B * (1 - A * B)⁻¹ * A) = 1 := by
    rw [mul_add, mul_one, ← mul_assoc, ← mul_assoc, hs, mul_assoc B (1 - A * B),
      hi, mul_one, sub_add_cancel]
  exact ⟨(1 - B * A).isUnit_iff_isUnit_det.mpr
    (Matrix.isUnit_det_of_right_inverse hc), Matrix.inv_eq_right_inv hc⟩

theorem sum_equals_product (A B : Matrix (Fin n) (Fin n) ℝ)
    (h : A + B = A * B) : A * B = B * A := by
  have hk : (1 - A) * (1 - B) = 1 := by
    rw [sub_mul, one_mul, mul_sub, mul_one, ← h]
    abel
  have hl : (1 - B) * (1 - A) = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin n))).mp hk
  rw [sub_mul, one_mul, mul_sub, mul_one] at hl
  calc
    A * B = A + B := h.symm
    _ = (1 - (1 - A - (B - B * A))) + B * A := by abel
    _ = B * A := by rw [hl, sub_self, zero_add]

theorem no_identity_commutator (hn : 0 < n) (A X : Matrix (Fin n) (Fin n) ℝ) :
    A * X - X * A ≠ 1 := by
  intro h
  have he := congrArg Matrix.trace h
  rw [Matrix.trace_sub, cycle_trace A X, sub_self, Matrix.trace_one,
    Fintype.card_fin] at he
  exact (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn) : (n : ℝ) ≠ 0) he.symm

end Matrices

end AItoBit.Systems.Maps

/-!
## Four unknowns and three reports

Exercise 2.2 on page 47. We write each matrix as its row action on a tuple.
The last report is the sum of the first two. Every pair of initial readings
is possible, so this single consistency check is decisive. To describe the
kernel, use the last two inputs as free variables. Solving backwards gives
the two coordinates that cancel their effects.

The two parameter maps below encode bases. The kernel directions have
coordinates (2, −1, 1, 0) and (1, −1, 0, 1). The output directions are
(1, 0, 1) and (0, 1, 1). We prove that both parameter maps are injective
and that their images are the required subspaces. This checks independence
and spanning separately.
-/

namespace AItoBit.Systems.Maps.Worked

open Module

abbrev Four := ℝ × ℝ × ℝ × ℝ
abbrev Three := ℝ × ℝ × ℝ
abbrev Two := ℝ × ℝ

noncomputable def reports : Four →ₗ[ℝ] Three where
  toFun x := (x.1 + 2 * x.2.1 + x.2.2.2,
    x.2.1 + x.2.2.1 + x.2.2.2, x.1 + 3 * x.2.1 + x.2.2.1 + 2 * x.2.2.2)
  map_add' := by intro x y; ext <;> simp <;> ring
  map_smul' := by intro a x; ext <;> simp <;> ring

noncomputable def nullCoords : Two →ₗ[ℝ] Four where
  toFun p := (2 * p.1 + p.2, -p.1 - p.2, p.1, p.2)
  map_add' := by intro x y; ext <;> simp <;> ring
  map_smul' := by intro a x; ext <;> simp <;> ring

noncomputable def planeCoords : Two →ₗ[ℝ] Three where
  toFun p := (p.1, p.2, p.1 + p.2)
  map_add' := by intro x y; ext <;> simp <;> ring
  map_smul' := by intro a x; ext <;> simp <;> ring

theorem null_independent : Function.Injective nullCoords := by
  intro p q h
  exact congrArg (fun x : Four => x.2.2) h

theorem plane_independent : Function.Injective planeCoords := by
  intro p q h
  exact congrArg (fun x : Three => (x.1, x.2.1)) h

theorem all_hidden_directions :
    LinearMap.ker reports = LinearMap.range nullCoords := by
  apply Submodule.ext
  rintro ⟨a, b, c, d⟩
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro h
    change (a + 2*b + d, b + c + d, a + 3*b + c + 2*d) =
      ((0 : ℝ), (0 : ℝ), (0 : ℝ)) at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h₁, h₂, _⟩ := h
    refine ⟨(c, d), ?_⟩
    change (2*c + d, -c - d, c, d) = (a, b, c, d)
    exact Prod.ext (by dsimp; linarith) (Prod.ext (by dsimp; linarith) rfl)
  · rintro ⟨⟨s, t⟩, h⟩
    rw [← h]
    change (2*s + t + 2*(-s - t) + t, -s - t + s + t,
      2*s + t + 3*(-s - t) + s + 2*t) = ((0 : ℝ), (0 : ℝ), (0 : ℝ))
    simp only [Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩

theorem all_outputs : LinearMap.range reports = LinearMap.range planeCoords := by
  apply Submodule.ext
  intro y
  rw [LinearMap.mem_range, LinearMap.mem_range]
  constructor
  · rintro ⟨⟨a, b, c, d⟩, rfl⟩
    refine ⟨(a + 2*b + d, b + c + d), ?_⟩
    exact Prod.ext rfl (Prod.ext rfl (by
      change a + 2*b + d + (b + c + d) = a + 3*b + c + 2*d
      ring))
  · rintro ⟨⟨s, t⟩, rfl⟩
    refine ⟨(s - 2*t, t, 0, 0), ?_⟩
    change (s - 2*t + 2*t + 0, t + 0 + 0, s - 2*t + 3*t + 0 + 2*0) =
      (s, t, s + t)
    simp only [Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩

theorem report_dimensions :
    finrank ℝ (LinearMap.range reports) = 2 ∧ finrank ℝ (LinearMap.ker reports) = 2 ∧
    finrank ℝ (LinearMap.range reports) + finrank ℝ (LinearMap.ker reports) =
      finrank ℝ Four := by
  refine ⟨?_, ?_, reports.finrank_range_add_finrank_ker⟩
  · rw [all_outputs, LinearMap.finrank_range_of_inj plane_independent]
    norm_num [Two]
  · rw [all_hidden_directions, LinearMap.finrank_range_of_inj null_independent]
    norm_num [Two]

theorem consistency (a b c : ℝ) :
    (a, b, c) ∈ LinearMap.range reports ↔ a + b = c := by
  rw [all_outputs, LinearMap.mem_range]
  constructor
  · rintro ⟨⟨s, t⟩, h⟩
    change (s, t, s+t) = (a, b, c) at h
    simp only [Prod.mk.injEq] at h
    exact (congrArg₂ (· + ·) h.1.symm h.2.1.symm).trans h.2.2
  · intro h
    exact ⟨(a,b), Prod.ext rfl (Prod.ext rfl h)⟩

theorem inconsistent_triple : ¬ ∃ x, reports x = (1, 1, 1) := by
  intro h
  have he := (consistency 1 1 1).mp (LinearMap.mem_range.mpr h)
  norm_num at he

/-!
## Reconstruct the matrix from its columns

Exercise 2.5 on page 47. The columns in the domain form cumulative sums
of coordinate vectors, so recover coefficients by successive differences.
In the codomain the coefficients are half the sum and half the difference.
We test the transformations in both directions. The row action in the new
coordinates gives rows (1/2, 2, 5/2) and (1/2, 1, 1/2). Each column can
also be found independently by sending the matching basis vector through
the original map and then changing only the output coordinates.
-/

noncomputable def toInput (x : Three) : Three :=
  (x.1 - x.2.1, x.2.1 - x.2.2, x.2.2)

noncomputable def fromInput (p : Three) : Three :=
  (p.1 + p.2.1 + p.2.2, p.2.1 + p.2.2, p.2.2)

noncomputable def toOutput (y : Two) : Two :=
  ((y.1 + y.2)/2, (y.1 - y.2)/2)

noncomputable def fromOutput (p : Two) : Two :=
  (p.1 + p.2, p.1 - p.2)

noncomputable def device (x : Three) : Two :=
  (x.1 + 2*x.2.1, x.2.1 + x.2.2)

theorem input_inverse (x : Three) :
    toInput (fromInput x) = x ∧ fromInput (toInput x) = x := by
  constructor <;> ext <;> simp [toInput, fromInput] <;> ring

theorem output_inverse (y : Two) :
    toOutput (fromOutput y) = y ∧ fromOutput (toOutput y) = y := by
  constructor <;> ext <;> simp [toOutput, fromOutput] <;> ring

theorem new_rows (a b c : ℝ) :
    toOutput (device (fromInput (a,b,c))) =
      (a/2 + 2*b + 5*c/2, a/2 + b + c/2) := by
  ext <;> simp [toOutput, device, fromInput] <;> ring

theorem columns_separately :
    toOutput (device (1,0,0)) = (1/2, 1/2) ∧
    toOutput (device (1,1,0)) = (2, 1) ∧
    toOutput (device (1,1,1)) = (5/2, 1/2) := by
  norm_num [toOutput, device]

end AItoBit.Systems.Maps.Worked

/-!
## Measuring functions and quadratic responses

Exercises 2.1c through 2.1f and 2.1h on page 47. For the function examples
take the closed unit interval as the domain and its left endpoint as the
sample point. The proof works with any topological domain equipped with a point.
Reading the value at that point respects linear combinations. Squaring a
signal fails even on the two constant signals of opposite unit amplitude.
Transposition permutes the entries linearly, and a diagonal sum is a
linear functional.

A quadratic response retains its value when the input changes sign.
Linearity would force every response to vanish. To recover an entry of the
symmetric matrix, probe the sum of two coordinate vectors and subtract the
individual responses. The difference equals twice the entry. This argument
also works when the two indices coincide.
-/

namespace AItoBit.Systems.Maps.Tests

section Signals
variable {D : Type*} [TopologicalSpace D]

theorem sample_linear (t : D) :
    ∃ E : C(D, ℝ) →ₗ[ℝ] ℝ, ∀ f, E f = f t :=
  ⟨(ContinuousMap.evalCLM ℝ (M := ℝ) t).toLinearMap, fun _ => rfl⟩

theorem square_fails (t : D) :
    ¬ ∃ S : C(D, ℝ) →ₗ[ℝ] C(D, ℝ), ∀ f, S f = f ^ 2 := by
  rintro ⟨S, h⟩
  have he := h (-1)
  rw [map_neg, h] at he
  have hz := congrArg (fun f : C(D, ℝ) => f t) he
  norm_num at hz

end Signals

section Arrays
variable (n : ℕ)

theorem transpose_linear :
    ∃ T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ,
      ∀ X, T X = X.transpose :=
  ⟨(Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap, fun _ => rfl⟩

theorem trace_linear :
    ∃ L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ, ∀ X, L X = X.trace :=
  ⟨Matrix.traceLinearMap (Fin n) ℝ ℝ, fun _ => rfl⟩

theorem quadratic_fails (P : Matrix (Fin n) (Fin n) ℝ) (hs : P.IsSymm)
    (hp : P ≠ 0) :
    ¬ ∃ L : (Fin n → ℝ) →ₗ[ℝ] ℝ, ∀ x, L x = dotProduct x (P.mulVec x) := by
  rintro ⟨L, h⟩
  have hz (x : Fin n → ℝ) : dotProduct x (P.mulVec x) = 0 := by
    have he := h (-x)
    rw [map_neg, h, Matrix.mulVec_neg, neg_dotProduct_neg] at he
    linarith
  let e (i : Fin n) : Fin n → ℝ := Pi.single i 1
  have cross (i j : Fin n) : dotProduct (e i) (P.mulVec (e j)) = P i j := by
    unfold e
    rw [Matrix.mulVec_single_one, single_dotProduct, one_mul] <;> rfl
  apply hp
  ext i j
  have hsum := hz (e i + e j)
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    hz (e i), hz (e j), cross i j, cross j i, hs.apply i j] at hsum
  change P i j = 0
  linarith

end Arrays

/-!
## Matching invariants can miss a shear

Exercises 2.6c and 2.6d on page 47. A unit shear conjugates the first
example to an upper triangular matrix whose off-diagonal entry is two.
The same shear, considered as a transformation itself, shares three
numerical invariants with the identity. But every conjugate of the
identity fixes every vector, whereas the shear moves the second
coordinate vector.
-/

abbrev Square := Matrix (Fin 2) (Fin 2) ℝ

noncomputable def shear : Square := !![1, 1; 0, 1]

theorem conjugate_example :
    shear * (!![2, 1; 0, 3] : Square) * shear⁻¹ = !![2, 2; 0, 3] := by
  have hi : shear⁻¹ = !![1, -1; 0, 1] := by
    apply Matrix.inv_eq_right_inv
    norm_num [shear, Matrix.mul_fin_two, Matrix.one_fin_two]
  rw [hi]
  norm_num [shear, Matrix.mul_fin_two]

theorem matching_data :
    shear.rank = (1 : Square).rank ∧ shear.trace = (1 : Square).trace ∧
    shear.det = (1 : Square).det := by
  have hd : shear.det = 1 := by norm_num [shear, Matrix.det_fin_two_of]
  have hn : shear.det ≠ 0 := by rw [hd]; exact one_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.rank_of_det_ne_zero hn, Matrix.rank_one]
  · norm_num [shear, Matrix.trace_fin_two_of, Matrix.trace_one]
  · rw [hd, Matrix.det_one]

theorem distinct_orbits :
    ¬ ∃ T : Square, IsUnit T ∧ T * 1 * T⁻¹ = shear := by
  rintro ⟨T, ht, he⟩
  rw [mul_one, T.mul_nonsing_inv (T.isUnit_iff_isUnit_det.mp ht)] at he
  have hc := congrArg (fun M : Square => M 0 1) he
  norm_num [shear, Matrix.one_apply] at hc

end AItoBit.Systems.Maps.Tests

/-!
## Two independent causes of an output

Compare Definition 6.2, Proposition 6.2 and Theorem 6.1 on printed pages 133 and 134.
Think of X as the initial state, U as a whole input record and Y as a whole output
record. A test of superposition must scale each initial state together with its own
input. Testing only one cause at a time would fail to detect a product of the two.

Take both weights equal to one to recover addition. A zero second weight then
isolates scaling. Conversely, first separate the two terms by addition and then
move each scalar outside the response.
-/

namespace AItoBit.Systems.Dynamics

section Theory

variable {K X U Y : Type*} [Field K]
variable [AddCommGroup X] [Module K X] [AddCommGroup U] [Module K U]
variable [AddCommGroup Y] [Module K Y]

def superposes (R : Type*) [Field R] {V W : Type*}
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (f : V → W) : Prop :=
  ∀ (a b : R) (p q : V), f (a • p + b • q) = a • f p + b • f q

theorem superposes_iff (f : X → Y) :
    superposes K f ↔
      (∀ p q, f (p + q) = f p + f q) ∧ (∀ (a : K) p, f (a • p) = a • f p) := by
  constructor
  · intro h
    exact ⟨fun p q => by simpa using h 1 1 p q,
           fun a p => by simpa using h a 0 p p⟩
  · rintro ⟨ha, hs⟩ a b p q
    rw [ha, hs, hs]

theorem silent_origin (f : X → Y) (h : superposes K f) : f 0 = 0 := by
  simpa using h 0 0 0 0

/-!
For the split, embed each space along its own axis in the product. Restricting
a linear response to these embeddings yields two linear maps. Their values sum
to the original output, and a sum of maps acting on different coordinates gives
the converse. Evaluating with a zero component identifies each map uniquely.
-/

theorem separate_causes (f : X × U → Y) :
    superposes K f ↔
      ∃ (L : X →ₗ[K] Y) (M : U →ₗ[K] Y), ∀ x u, f (x, u) = L x + M u := by
  constructor
  · intro h
    obtain ⟨ha, hs⟩ := (superposes_iff (K := K) f).mp h
    let F : (X × U) →ₗ[K] Y := { toFun := f, map_add' := ha, map_smul' := hs }
    refine ⟨F.comp (LinearMap.inl K X U), F.comp (LinearMap.inr K X U), ?_⟩
    intro x u
    change f (x, u) = f (x, 0) + f (0, u)
    rw [← ha, Prod.mk_add_mk, add_zero, zero_add]
  · rintro ⟨L, M, e⟩
    have eq : f = ⇑(L.coprod M) := by
      funext p
      exact e p.1 p.2
    rw [eq]
    intro a b p q
    rw [map_add, map_smul, map_smul]

theorem axes_values (f : X × U → Y) (L : X →ₗ[K] Y) (M : U →ₗ[K] Y)
    (e : ∀ x u, f (x, u) = L x + M u) (x : X) (u : U) :
    f (x, 0) = L x ∧ f (0, u) = M u ∧ f (x, u) = f (x, 0) + f (0, u) := by
  simp [e]

/-!
## A clock and a product of maps

Definition 8.1 and Proposition 8.1, parts one to three, appear on printed
pages 190 and 191. Choose any initial instant as the origin and use elapsed
ticks for all subscripts. The transition takes its start first and its end
second. Only forward intervals carry a dynamical meaning. For a reversed
interval the recursion returns the identity as a convention.

The newest update acts on the entire previous product. Thus splitting an
interval at an intermediate tick places the later segment on the left.
No cancellation is involved, so a singular update is allowed.
-/

variable (A : ℕ → Module.End K X) (B : ℕ → U →ₗ[K] X)
variable (C : ℕ → X →ₗ[K] Y) (D : ℕ → U →ₗ[K] Y)

def transport (s : ℕ) : ℕ → Module.End K X
  | 0 => 1
  | t + 1 => if s ≤ t then (A t).comp (transport s t) else 1

theorem transport_same (s : ℕ) : transport A s s = 1 := by
  cases s with
  | zero => rfl
  | succ s => rw [transport, if_neg (by omega : ¬ s + 1 ≤ s)]

theorem transport_step {s t : ℕ} (h : s ≤ t) :
    transport A s (t + 1) = (A t).comp (transport A s t) := by
  rw [transport, if_pos h]

theorem transport_join {r s t : ℕ} (hrs : r ≤ s) (hst : s ≤ t) (x : X) :
    transport A s t (transport A r s x) = transport A r t x := by
  induction t, hst using Nat.le_induction with
  | base => rw [transport_same, Module.End.one_eq_id, LinearMap.id_apply]
  | succ t ht ih =>
    rw [transport_step A ht, transport_step A (hrs.trans ht),
        LinearMap.comp_apply, LinearMap.comp_apply, ih]

theorem constant_transport (F : Module.End K X) (s t : ℕ) :
    transport (fun _ => F) s t = F ^ (t - s) := by
  induction t with
  | zero => simp [transport]
  | succ t ih =>
    rw [transport]
    by_cases h : s ≤ t
    · have e : t + 1 - s = t - s + 1 := by omega
      rw [if_pos h, ih, e, pow_succ', Module.End.mul_eq_comp]
    · have e : t + 1 - s = 0 := by omega
      rw [if_neg h, e, pow_zero]

/-!
## Tracking every injection

We measure elapsed ticks from the initial time in Theorem 8.1 on page 190. An input
at tick k first contributes to the state at the following tick. Its transition
therefore starts one tick later than the input. To pass to the next horizon,
extend each existing term and add the newest injection with an identity
transition. The empty range at the origin leaves only the initial state.
-/

def state (x : X) (u : ℕ → U) : ℕ → X
  | 0 => x
  | t + 1 => A t (state x u t) + B t (u t)

def output (p : X × (ℕ → U)) (t : ℕ) : Y :=
  C t (state A B p.1 p.2 t) + D t (p.2 t)

theorem state_formula (x : X) (u : ℕ → U) (t : ℕ) :
    state A B x u t = transport A 0 t x +
      ∑ k ∈ Finset.range t, transport A (k + 1) t (B k (u k)) := by
  induction t with
  | zero => simp [state, transport]
  | succ t ih =>
    rw [state, ih, map_add, map_sum, Finset.sum_range_succ,
        transport_step A (Nat.zero_le t), transport_same, LinearMap.comp_apply,
        ← add_assoc]
    have e : (∑ k ∈ Finset.range t, A t (transport A (k + 1) t (B k (u k)))) =
        ∑ k ∈ Finset.range t, transport A (k + 1) (t + 1) (B k (u k)) := by
      refine Finset.sum_congr rfl ?_
      intro k hk
      have h : k + 1 ≤ t := Finset.mem_range.mp hk
      rw [transport_step A h, LinearMap.comp_apply]
    rw [e, Module.End.one_eq_id, LinearMap.id_apply]

theorem output_formula (x : X) (u : ℕ → U) (t : ℕ) :
    output A B C D (x, u) t = C t (transport A 0 t x) +
      (∑ k ∈ Finset.range t, C t (transport A (k + 1) t (B k (u k)))) +
      D t (u t) := by
  unfold output
  rw [state_formula, map_add, map_sum]

/-!
The current input reaches the output immediately only through D. In the
state recursion equal past records force equal current states. This second
proof uses induction directly and checks the horizon independently of the sum.
-/

theorem past_suffices (x : X) (u v : ℕ → U) (t : ℕ)
    (h : ∀ k < t, u k = v k) : state A B x u t = state A B x v t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [state, state, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)),
        h t (Nat.lt_succ_self t)]

theorem state_mix (a b : K) (x z : X) (u v : ℕ → U) (t : ℕ) :
    state A B (a • x + b • z) (a • u + b • v) t =
      a • state A B x u t + b • state A B z v t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [state, ih, Pi.add_apply, Pi.smul_apply, map_add, map_smul, smul_add]
    exact add_add_add_comm _ _ _ _

theorem output_mix : superposes K (output A B C D) := by
  intro a b p q
  funext t
  change C t (state A B (a • p.1 + b • q.1) (a • p.2 + b • q.2) t) +
    D t (a • p.2 t + b • q.2 t) =
    a • (C t (state A B p.1 p.2 t) + D t (p.2 t)) +
    b • (C t (state A B q.1 q.2 t) + D t (q.2 t))
  rw [state_mix]
  simp only [map_add, map_smul, smul_add]
  exact add_add_add_comm _ _ _ _

theorem output_split (x : X) (u : ℕ → U) :
    output A B C D (x, u) = output A B C D (x, 0) + output A B C D (0, u) := by
  obtain ⟨L, M, e⟩ := (separate_causes (K := K) (output A B C D)).mp
    (output_mix A B C D)
  exact (axes_values _ L M e x u).2.2

/-!
## The constant clock

Proposition 6.1 on printed pages 130 and 131 is obtained by replacing
every ordered product with a power. The exponent after the last injection
is zero. A readout without feedthrough only sees the preceding inputs.
-/

theorem constant_state (F : Module.End K X) (G : U →ₗ[K] X)
    (x : X) (u : ℕ → U) (t : ℕ) :
    state (fun _ => F) (fun _ => G) x u t =
      (F ^ t) x + ∑ k ∈ Finset.range t, (F ^ (t - (k + 1))) (G (u k)) := by
  rw [state_formula]
  simp only [constant_transport, Nat.sub_zero]

theorem constant_output (F : Module.End K X) (G : U →ₗ[K] X) (H : X →ₗ[K] Y)
    (x : X) (u : ℕ → U) (t : ℕ) :
    H (state (fun _ => F) (fun _ => G) x u t) =
      H ((F ^ t) x) + ∑ k ∈ Finset.range t, H ((F ^ (t - (k + 1))) (G (u k))) := by
  rw [constant_state, map_add, map_sum]

end Theory

/-!
## A readout with a delay

Exercise 6.1 on printed page 158 uses a two dimensional state. The first
coordinate is the readout. Each injection changes only the second coordinate,
so the current update cannot change the immediately following readout.

Represent an operator by its action on an arbitrary coordinate pair. The two
identities for its square and cube determine both columns at once. The direct
calculation and the expansion by input times yield the same final state. The
first component consequently gives the required final output in both methods.
-/

noncomputable section

def plant (z : ℝ × ℝ) : ℝ × ℝ := (z.2, -2 * z.1 - 3 * z.2)

def inject (a : ℝ) : ℝ × ℝ := (0, a)

def tick (z : ℝ × ℝ) (a : ℝ) : ℝ × ℝ := plant z + inject a

def readFour (z : ℝ × ℝ) (a b c : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (z.1, (tick z a).1, (tick (tick z a) b).1, (tick (tick (tick z a) b) c).1)

theorem ex61_states :
    tick (1, 0) 1 = (0, -1) ∧
    tick (tick (1, 0) 1) 0 = (-1, 3) ∧
    tick (tick (tick (1, 0) 1) 0) 1 = (3, -6) := by
  norm_num [tick, plant, inject, Prod.mk_add_mk]

theorem ex61_readout : readFour (1, 0) 1 0 1 = (1, 0, -1, 3) := by
  norm_num [readFour, tick, plant, inject, Prod.mk_add_mk]

theorem ex61_powers (x y : ℝ) :
    plant (plant (x, y)) = (-2*x - 3*y, 6*x + 7*y) ∧
    plant (plant (plant (x, y))) = (6*x + 7*y, -14*x - 15*y) := by
  constructor <;> apply Prod.ext <;> dsimp [plant] <;> ring

theorem ex61_by_injection :
    plant (plant (plant (1, 0))) + plant (plant (inject 1)) +
      plant (inject 0) + inject 1 = (3, -6) := by
  norm_num [plant, inject, Prod.mk_add_mk]

/-!
The free trace reaches six at tick three, while the applied input contributes
negative three. Looking only at the sum would conceal the size of the two
components. The final identity checks all four times together.
-/

theorem ex61_components :
    readFour (1, 0) 0 0 0 = (1, 0, -2, 6) ∧
    readFour (0, 0) 1 0 1 = (0, 0, 1, -3) := by
  norm_num [readFour, tick, plant, inject, Prod.mk_add_mk]

theorem ex61_addition :
    readFour (1, 0) 1 0 1 = readFour (1, 0) 0 0 0 + readFour (0, 0) 1 0 1 := by
  rw [ex61_readout, ex61_components.1, ex61_components.2]
  norm_num [Prod.mk_add_mk]

/-!
## Reversing the order changes the answer

For Exercise 8.1 on printed page 215, let the first map shear the horizontal
coordinate, the next shear the vertical coordinate, and the last double the
horizontal coordinate. The notation leg20 refers to a trip from zero to two.

A product in reverse chronological action sends the first basis vector to a
vector with first coordinate four. For every possible forward segment among
these three updates that coordinate is either one or two. One test vector
therefore distinguishes the wrong product from every legal transition.
-/

def shearX (z : ℝ × ℝ) : ℝ × ℝ := (z.1 + z.2, z.2)
def shearY (z : ℝ × ℝ) : ℝ × ℝ := (z.1, z.1 + z.2)
def doubleX (z : ℝ × ℝ) : ℝ × ℝ := (2*z.1, z.2)

def leg20 (z : ℝ × ℝ) := shearY (shearX z)
def leg31 (z : ℝ × ℝ) := doubleX (shearY z)
def leg30 (z : ℝ × ℝ) := doubleX (leg20 z)
def backwardsOrder (z : ℝ × ℝ) := shearX (shearY (doubleX z))

theorem ex81_forward (x y : ℝ) :
    leg20 (x, y) = (x+y, x+2*y) ∧
    leg31 (x, y) = (2*x, x+y) ∧
    leg30 (x, y) = (2*x+2*y, x+2*y) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Prod.ext <;>
    dsimp [leg30, leg31, leg20, shearX, shearY, doubleX] <;> ring

theorem ex81_composition (z : ℝ × ℝ) : leg31 (shearX z) = leg30 z := rfl

theorem ex81_reversal (x y : ℝ) : backwardsOrder (x, y) = (4*x+y, 2*x+y) := by
  apply Prod.ext <;> dsimp [backwardsOrder, shearX, shearY, doubleX] <;> ring

theorem ex81_exclusion (F : ℝ × ℝ → ℝ × ℝ)
    (h : F ∈ [id, shearX, shearY, doubleX, leg20, leg31, leg30]) :
    backwardsOrder ≠ F := by
  intro e
  have t := congrArg (fun g : ℝ × ℝ → ℝ × ℝ => (g (1, 0)).1) e
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [backwardsOrder, leg20, leg31, leg30, shearX, shearY, doubleX] at t

/-!
For the forced run, count the three injections separately. The earliest
one travels through two more operators. The latest one never travels at all.
For reversal of the state evolution, first undo the scale and then undo each
shear. The determinant is computed from the images of both basis vectors.
-/

theorem ex81_direct :
    doubleX (shearY (shearX (1, 0) + inject 1) + inject 1) + inject 1 = (2, 4) := by
  norm_num [doubleX, shearY, shearX, inject, Prod.mk_add_mk]

theorem ex81_by_injection :
    leg30 (1, 0) + leg31 (inject 1) + doubleX (inject 1) + inject 1 = (2, 4) := by
  norm_num [leg30, leg31, leg20, doubleX, shearY, shearX, inject, Prod.mk_add_mk]

def undo30 (z : ℝ × ℝ) := (z.1 - z.2, z.2 - z.1 / 2)

theorem ex81_inverse (z : ℝ × ℝ) : undo30 (leg30 z) = z ∧ leg30 (undo30 z) = z := by
  constructor <;> apply Prod.ext <;>
    dsimp [undo30, leg30, leg20, doubleX, shearY, shearX] <;> ring

theorem ex81_determinant :
    (leg30 (1, 0)).1 * (leg30 (0, 1)).2 - (leg30 (1, 0)).2 * (leg30 (0, 1)).1 =
      2 := by
  norm_num [leg30, leg20, doubleX, shearY, shearX]

end

end AItoBit.Systems.Dynamics

/-!
## A mean with one prior observation

Exercise 8.2, page 215. It is easier to evolve the total than the mean.
The mean after t arrivals has weight t plus one because we counted the prior
once. The next arrival adds one unit of weight. With the new datum set to
zero, every transition is a ratio of successive weights. Across a whole
interval the intermediate weights cancel.

The innovation form uses the difference between the new datum and the old
estimate. The gain sequence is a tail of the harmonic sequence. Its partial
sums grow without bound, whereas its squares have a finite sum. We prove
the two assertions separately.
-/

namespace AItoBit.Systems.Filter
open Filter Finset
noncomputable section

def stepSize (t : ℕ) : ℝ := 1 / ((t : ℝ) + 2)

def updateMean (t : ℕ) (x u : ℝ) : ℝ := (((t : ℝ) + 1) * x + u) / (t + 2)

def running (prior : ℝ) (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => prior
  | t + 1 => updateMean t (running prior u t) (u t)

theorem mean_coefficients (t : ℕ) (x u : ℝ) :
    updateMean t x u = ((t : ℝ) + 1) / (t + 2) * x + stepSize t * u ∧
    updateMean t x u = x + stepSize t * (u - x) := by
  unfold updateMean stepSize
  constructor <;> field_simp <;> ring

def transition (s : ℕ) : ℕ → ℝ
  | 0 => 1
  | t + 1 => if s ≤ t then updateMean t (transition s t) 0 else 1

theorem mean_transition (s t : ℕ) (h : s ≤ t) :
    transition s t = ((s : ℝ) + 1) / (t + 1) := by
  induction t, h using Nat.le_induction with
  | base =>
    have e : transition s s = 1 := by
      cases s with
      | zero => rfl
      | succ k => simp [transition]
    rw [e, div_self (by positivity)]
  | succ t ht ih =>
    rw [transition, if_pos ht, ih]
    unfold updateMean
    push_cast
    field_simp
    <;> ring

theorem running_total (prior : ℝ) (u : ℕ → ℝ) (t : ℕ) :
    running prior u t = (prior + ∑ k ∈ range t, u k) / ((t : ℝ) + 1) := by
  induction t with
  | zero => simp [running]
  | succ t ih =>
    rw [running, ih, sum_range_succ]
    unfold updateMean
    push_cast
    field_simp
    <;> ring

theorem infinite_travel :
    Tendsto (fun n => ∑ i ∈ range n, stepSize i) atTop atTop := by
  rw [← not_summable_iff_tendsto_nat_atTop_of_nonneg
    (show ∀ i, 0 ≤ stepSize i from fun i => by unfold stepSize; positivity)]
  have h := mt (summable_nat_add_iff (f := fun i : ℕ => 1 / (i : ℝ)) 2).mp
    Real.not_summable_one_div_natCast
  simpa only [stepSize, Nat.cast_add, Nat.cast_ofNat] using h

theorem finite_square_cost : Summable (fun i => (stepSize i)^2) := by
  have h := (summable_nat_add_iff (f := fun i : ℕ => 1 / (i : ℝ)^2) 2).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ)))
  simpa only [stepSize, Nat.cast_add, Nat.cast_ofNat, div_pow, one_pow] using h

/-!
Three readings of one pull a prior of three down to one and a half. In the
continuous model of Example 8.10 a constant unit signal has accumulated
area three at the same time. The numerator and the total weight agree.
-/

theorem prior_example : running 3 (fun _ => 1) 3 = 3/2 ∧
    running 3 (fun _ => 1) 3 = (3+3)/(1+3) := by
  norm_num [running, updateMean]

/-!
## A scalar sensor and the cost of a wrong gain

Exercises 24.1 and 24.2, page 619. Work directly with second moments.
Let p and r be the two variances, c their covariance, and k the gain
applied to the centered observation. The mean is put back after scaling.
Expanding the square of the centered estimation error gives the quadratic
below. When the measured variance is positive, the excess over the optimum
is that variance times the square of the gain error. This gives a global
minimum with an equality test. No distributional model is required for
the algebra. The reduction from random variables to moments is explained
here and is outside the formal calculation.
-/

def loss (p r c k : ℝ) : ℝ := p - 2*k*c + k^2*r

def estimate (mx my k y : ℝ) : ℝ := mx + k*(y-my)

theorem complete_square (p r c k : ℝ) (hr : 0 < r) :
    loss p r c k = p - c^2/r + r*(k-c/r)^2 := by
  unfold loss
  field_simp
  <;> ring

theorem best_gain (p r c k : ℝ) (hr : 0 < r) :
    loss p r c (c/r) ≤ loss p r c k ∧
    (loss p r c (c/r) = loss p r c k ↔ k = c/r) := by
  rw [complete_square _ _ _ _ hr, complete_square _ _ _ _ hr, sub_self]
  rw [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero]
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · constructor
    · intro he
      by_contra hn
      have hp : 0 < r * (k - c/r)^2 :=
        mul_pos hr (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
      linarith
    · rintro rfl
      ring

/-!
With independent or merely uncorrelated additive noise of variance v,
the observed variance is p plus v and the cross covariance is p. For
the two noise levels the gains are four fifths and one half. The corresponding
error variances are four fifths and two. The strict comparison uses positive
variances. It would be false with a noiseless sensor.
-/

theorem additive_noise (p v : ℝ) (hp : 0 < p) (hv : 0 < v) :
    loss p (p+v) p (p/(p+v)) = p*v/(p+v) ∧
    p*v/(p+v) < p ∧ p*v/(p+v) < v := by
  have h := add_pos hp hv
  refine ⟨?_, (div_lt_iff₀ h).mpr ?_, (div_lt_iff₀ h).mpr ?_⟩
  · unfold loss
    field_simp
    <;> ring
  · nlinarith [sq_pos_of_pos hp]
  · nlinarith [sq_pos_of_pos hv]

theorem two_noise_levels (y : ℝ) :
    estimate 2 3 (4/(4+1)) y = 2 + 4/5*(y-3) ∧ loss 4 5 4 (4/5) = 4/5 ∧
    estimate 2 3 (4/(4+4)) y = 2 + 1/2*(y-3) ∧ loss 4 8 4 (1/2) = 2 := by
  norm_num [estimate, loss] <;> ring

/-!
For the sum sensor, the cross covariance is three and the observation
variance is five. The best gain makes the error uncorrelated with the
measurement. The resulting error variance is one fifth. The sum retains
direct information about the first component which would be lost if we
kept just the second.
-/

theorem sum_sensor (y : ℝ) :
    estimate 2 (2+1) ((2+1)/(2+2*1+1)) y = 2 + 3/5*(y-3) ∧
    (3 : ℝ) - 3/5*5 = 0 ∧ loss 2 5 3 (3/5) = 1/5 ∧
    loss 2 5 3 (3/5) < loss 2 1 1 1 := by
  norm_num [estimate, loss] <;> ring

/-!
## Three corrections of a random walk

Exercise 25.3, page 644. A pair stores a predicted mean followed by its
variance. Each row returns the gain, corrected mean, corrected variance,
next mean and next variance. The update discounts the innovation according
to the uncertainty in the prior. One unit of fresh process noise is then
added to the variance. In particular, the second measurement pulls the
mean down by three tenths. The gain of three fifths is above one half
because the prior variance exceeds the measurement variance. A noisy
measurement still receives less than full weight.
-/

def filterRow (m p y : ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  let k := p / (p+1)
  let z := m + k*(y-m)
  let v := (1-k)*p
  (k,z,v,z,v+1)

theorem walk_table :
    filterRow 0 1 1 = (1/2,1/2,1/2,1/2,3/2) ∧
    filterRow (1/2) (3/2) 0 = (3/5,1/5,3/5,1/5,8/5) ∧
    filterRow (1/5) (8/5) 2 = (8/13,17/13,8/13,17/13,21/13) := by
  norm_num [filterRow]

theorem correction_size :
    (1/5 : ℝ) - 1/2 = -3/10 ∧ (1/2 : ℝ) < 3/5 ∧ (3/5 : ℝ) < 1 := by
  norm_num

theorem below_equilibrium : (21/13 : ℝ) < (1 + Real.sqrt 5)/2 := by
  have hp := Real.sqrt_nonneg 5
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have h : (29/13 : ℝ) < Real.sqrt 5 := by
    by_contra! contra
    nlinarith [mul_nonneg (sub_nonneg.mpr contra) (show 0 ≤ 29/13 + Real.sqrt 5 by positivity)]
  linarith

/-!
## Moving the update across the prediction

Exercise 26.3, page 668. The two products can have different kernels.
Trying to conjugate by a factor would therefore require an unjustified
inverse. The polynomial identity for swapped products works for singular
factors too. It records multiplicities, including the multiplicity at zero.
Substituting the correction and prediction matrices then identifies both
error spectra. The sensor is allowed to be rectangular.
-/

open Matrix

theorem swap_characteristic {n : ℕ} (E H : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    (Matrix.scalar (Fin n) t - E*H).det = (Matrix.scalar (Fin n) t - H*E).det ∧
    (E*H).charpoly = (H*E).charpoly := by
  refine ⟨?_, Matrix.charpoly_mul_comm E H⟩
  rw [← Matrix.eval_charpoly, ← Matrix.eval_charpoly, Matrix.charpoly_mul_comm E H]

theorem error_spectra {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    ((1 - M*C)*A).charpoly = (A - (A*M)*C).charpoly := by
  rw [Matrix.charpoly_mul_comm, mul_sub, mul_one, Matrix.mul_assoc]

end
end AItoBit.Systems.Filter
