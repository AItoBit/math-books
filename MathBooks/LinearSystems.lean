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
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.Abel
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Convert
import Mathlib.LinearAlgebra.Prod
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Push
import Mathlib.Logic.Function.Iterate
import Mathlib.Analysis.Calculus.Deriv.Inv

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
times its predecessor over two. We will certify both counts after
proving uniqueness of the decomposition.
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
/-!
## Counting the free entries without enumerating pairs

To finish Exercise 1.3, encode a symmetric matrix by its diagonal and a
skew matrix. Copy its strict upper triangle into the skew matrix, put zero
on the diagonal, and fill the lower triangle by negating the transpose.
In the reverse direction keep the same upper triangle but reflect it
without a sign change. These linear coordinates show that the two dimensions
differ by n. The direct sum already proved shows that they add up to the
square of n. Solving these two equations also works for the empty matrix.
-/

noncomputable def foldUpper (n : ℕ) :
    ((Fin n → ℝ) × mirror n (-1)) →ₗ[ℝ] mirror n 1 where
  toFun p := ⟨Matrix.of fun i j =>
    if i = j then p.1 i else p.2.val (min i j) (max i j), by
      intro i j
      simp only [Matrix.of_apply, one_mul]
      by_cases e : i = j
      · subst j
        rfl
      · simp [e, Ne.symm e, min_comm j i, max_comm j i]⟩
  map_add' := by
    intro x y
    apply Subtype.ext
    ext i j
    by_cases h : i = j <;> simp [h]
  map_smul' := by
    intro a x
    apply Subtype.ext
    ext i j
    by_cases h : i = j <;> simp [h]

theorem fold_entries (p : (Fin n → ℝ) × mirror n (-1)) (i j : Fin n) :
    (foldUpper n p).val i j =
      if i = j then p.1 i else p.2.val (min i j) (max i j) := rfl

theorem fold_bijective (n : ℕ) : Function.Bijective (foldUpper n) := by
  constructor
  · intro p q eq
    have same (i j : Fin n) := congrArg (fun M : mirror n 1 => M.val i j) eq
    have upper (i j : Fin n) (h : i < j) : p.2.val i j = q.2.val i j := by
      simpa only [fold_entries, ite_eq_right h.ne, min_eq_left h.le,
        max_eq_right h.le] using same i j
    apply Prod.ext
    · funext i
      simpa [fold_entries] using same i i
    · apply Subtype.ext
      ext i j
      have hp : p.2.val i j = -1 * p.2.val j i := p.2.property j i
      have hq : q.2.val i j = -1 * q.2.val j i := q.2.property j i
      rcases lt_trichotomy i j with h | h | h
      · exact upper i j h
      · subst j
        linarith
      · rw [hp, hq, upper j i h]
  · intro S
    let A : Square n := Matrix.of fun i j =>
      if i < j then S.val i j else if j < i then -S.val j i else 0
    have ha : A ∈ mirror n (-1) := by
      intro i j
      change A j i = -1 * A i j
      rcases lt_trichotomy i j with h | h | h
      · simp [A, h, h.not_gt]
      · subst j
        simp [A]
      · simp [A, h, h.not_gt]
    refine ⟨(fun i => S.val i i, ⟨A, ha⟩), ?_⟩
    apply Subtype.ext
    ext i j
    rw [fold_entries]
    rcases lt_trichotomy i j with h | h | h
    · simp [A, h, h.ne, min_eq_left h.le, max_eq_right h.le]
    · subst j
      simp
    · have hs : S.val i j = 1 * S.val j i := S.property j i
      simp [A, h, h.ne', min_eq_right h.le, max_eq_left h.le, hs]

theorem mirror_dimensions (n : ℕ) :
    finrank ℝ (mirror n 1) = n * (n + 1) / 2 ∧
    finrank ℝ (mirror n (-1)) = n * (n - 1) / 2 := by
  have diff := (LinearEquiv.ofBijective (foldUpper n) (fold_bijective n)).finrank_eq
  rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin] at diff
  have total := Submodule.finrank_sup_add_finrank_inf_eq (mirror n 1) (mirror n (-1))
  rw [(direct_split n).1, (direct_split n).2, finrank_top, finrank_bot, add_zero] at total
  have dim : finrank ℝ (Square n) = n*n := by simp [Square, Module.finrank_matrix]
  rw [dim] at total
  rw [Nat.mul_add, Nat.mul_sub, Nat.mul_one]
  omega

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
## Three ways to price a vector

Exercise 1.9 on page 25. For the peak use Lean's norm on a finite product.
The other two costs are an absolute sum and a root of a sum of squares.
A single coordinate spends all the energy of a spike. For the reverse
direction, imagine all coordinates at their maximum simultaneously.
To compare the total with the energy more sharply, pair the absolute
values against a vector of ones in the Cauchy inequality.

In dimension zero all three numbers are zero. In positive dimension the
unit spike and the constant vector below give equality in every bound
in which they appear. These examples prevent any improvement of the
constants valid for all vectors of the same dimension.
-/

namespace AItoBit.Systems.Cost
open Matrix
noncomputable section

variable {n m : ℕ}

def total (x : Fin n → ℝ) : ℝ := ∑ i, |x i|
def energy (x : Fin n → ℝ) : ℝ := ∑ i, x i ^ 2
def length2 (x : Fin n → ℝ) : ℝ := Real.sqrt (energy x)

theorem peak_energy (x : Fin n → ℝ) : ‖x‖ ≤ length2 x := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr ?_
  intro i
  rw [Real.norm_eq_abs]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact Finset.single_le_sum (f := fun j => x j ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)

theorem energy_total (x : Fin n → ℝ) : length2 x ≤ total x := by
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  simpa [energy, total] using Finset.sum_sq_le_sq_sum_of_nonneg
    (s := Finset.univ) (f := fun i => |x i|) (fun i _ => abs_nonneg _)

theorem total_peak (x : Fin n → ℝ) : total x ≤ (n : ℝ) * ‖x‖ := by
  calc
    total x ≤ ∑ _ : Fin n, ‖x‖ := by
      apply Finset.sum_le_sum
      intro i _
      simpa using norm_le_pi_norm x i
    _ = _ := by simp

theorem energy_peak (x : Fin n → ℝ) : length2 x ≤ Real.sqrt n * ‖x‖ := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc
    energy x ≤ ∑ _ : Fin n, ‖x‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      have h := norm_le_pi_norm x i
      rw [Real.norm_eq_abs] at h
      simpa using pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = _ := by simp

theorem total_energy (x : Fin n → ℝ) : total x ≤ Real.sqrt n * length2 x := by
  simpa [length2, energy, total] using
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin n => 1) (fun i => |x i|)

theorem spike_cost (j : Fin n) :
    let x : Fin n → ℝ := Pi.single j 1
    ‖x‖ = 1 ∧ length2 x = 1 ∧ total x = 1 := by
  intro x
  have ht : total x = 1 := by
    unfold total
    rw [Finset.sum_eq_single j]
    · simp [x]
    · intro i _ hi
      simp [x, Pi.single_apply, hi]
    · simp
  have hp : ‖x‖ = 1 := by simp [x, Pi.norm_single]
  exact ⟨hp, le_antisymm ((energy_total x).trans ht.le)
    (hp.ge.trans (peak_energy x)), ht⟩

theorem constant_cost (n : ℕ) [NeZero n] :
    let x := fun _ : Fin n => (1 : ℝ)
    ‖x‖ = 1 ∧ length2 x = Real.sqrt n ∧ total x = n ∧
      total x = Real.sqrt n * length2 x := by
  simp [length2, total, energy, Real.mul_self_sqrt]

/-!
## A certificate for the exact column cost

Exercise 2.9a, page 48. A bound on every column is sufficient because
each input coefficient scales just one column. It is necessary because a
unit spike isolates any prescribed column. Thus the admissible constants
are exactly the upper bounds of the column costs. A largest column exists
when there is an input. The corresponding spike attains the bound.
-/

def columnCost (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :=
  ∑ i, |A i j|

theorem total_gain (A : Matrix (Fin m) (Fin n) ℝ) (K : ℝ) :
    (∀ x, total (A.mulVec x) ≤ K * total x) ↔ ∀ j, columnCost A j ≤ K := by
  constructor
  · intro h j
    have hc := h (Pi.single j 1)
    rw [Matrix.mulVec_single_one, (spike_cost j).2.2, mul_one] at hc
    exact hc
  · intro h x
    calc
      total (A.mulVec x) ≤ ∑ i, ∑ j, |A i j * x j| :=
        Finset.sum_le_sum fun i _ =>
          Finset.abs_sum_le_sum_abs (fun j => A i j * x j) Finset.univ
      _ = ∑ j, columnCost A j * |x j| := by
        rw [Finset.sum_comm]
        simp only [columnCost, Finset.sum_mul, abs_mul]
      _ ≤ ∑ j, K * |x j| := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (h j) (abs_nonneg _)
      _ = _ := by rw [total, Finset.mul_sum]

theorem maximal_column (A : Matrix (Fin m) (Fin n) ℝ) [NeZero n] :
    ∃ j, (∀ x, total (A.mulVec x) ≤ columnCost A j * total x) ∧
      total (A.mulVec (Pi.single j 1)) = columnCost A j := by
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (columnCost A) Finset.univ_nonempty
  refine ⟨j, (total_gain _ _).mpr (fun i => hj i (Finset.mem_univ _)), ?_⟩
  rw [Matrix.mulVec_single_one]
  rfl

/-!
## A bound obtained one row at a time

Exercise 2.10a. The square of one output is bounded by the energy of
its row times the energy of the input. Summing factors out the input
energy and leaves precisely the sum of all squared entries. The result
bounds every unit input and hence the induced Euclidean norm.
-/

def mass (A : Matrix (Fin m) (Fin n) ℝ) := ∑ i, ∑ j, A i j ^ 2

theorem row_energy (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    energy (A.mulVec x) ≤ mass A * energy x := by
  unfold mass
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) x

theorem frob_bound (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    length2 (A.mulVec x) ≤ Real.sqrt (mass A) * length2 x := by
  rw [length2, length2, ← Real.sqrt_mul (show 0 ≤ mass A by unfold mass; positivity)]
  exact Real.sqrt_le_sqrt (row_energy _ _)

theorem operator_sup (A : Matrix (Fin m) (Fin n) ℝ) :
    sSup {y : ℝ | ∃ x, length2 x ≤ 1 ∧ y = length2 (A.mulVec x)} ≤
      Real.sqrt (mass A) := by
  apply csSup_le
  · exact ⟨_, 0, by simp [length2, energy], rfl⟩
  · rintro y ⟨x, hx, rfl⟩
    exact (frob_bound A x).trans
      (mul_le_of_le_one_right (Real.sqrt_nonneg _) hx)

end
end AItoBit.Systems.Cost

/-!
## Three nested records

Exercise 1.11 on printed page 25. Store each vector as a record of four
real samples. The pairing uses the Euclidean inner product. The first
direction is constant. Removing its component from the second record gives
a vector proportional to the row with entries minus three, one, one, one.
The third record loses both previous directions. Its residual has entries
zero, minus two thirds, one third and one third.

The next checks record the three projection coefficients, the positive
normalization factors, and all six entries on or above the diagonal of
the Gram matrix. Symmetry supplies the remaining three entries.
-/

namespace AItoBit.Systems.Signals

open scoped InnerProductSpace Topology
open Filter

noncomputable section

def signalDot (u v : Fin 4 → ℝ) : ℝ :=
  ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫_ℝ

theorem signalDot_sum (u v : Fin 4 → ℝ) :
    signalDot u v = v 0*u 0 + v 1*u 1 + v 2*u 2 + v 3*u 3 := by
  simp [signalDot, EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_succ]
  <;> ring

def signalV1 : Fin 4 → ℝ := ![1, 1, 1, 1]
def signalV2 : Fin 4 → ℝ := ![0, 1, 1, 1]
def signalV3 : Fin 4 → ℝ := ![0, 0, 1, 1]
def signalQ1 : Fin 4 → ℝ := ![1/2, 1/2, 1/2, 1/2]
def signalQ2 : Fin 4 → ℝ := ![-√3/2, √3/6, √3/6, √3/6]
def signalQ3 : Fin 4 → ℝ := ![0, -√6/3, √6/6, √6/6]

theorem signalCoefficients :
    signalDot signalV2 signalQ1 = 3/2 ∧ signalDot signalV3 signalQ1 = 1 ∧
    signalDot signalV3 signalQ2 = √3/3 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [signalDot_sum, signalV2, signalV3, signalQ1, signalQ2] <;> ring

theorem signalSteps :
    signalQ1 = (1/2 : ℝ) • signalV1 ∧
    signalQ2 = (2*√3/3) • (signalV2 - signalDot signalV2 signalQ1 • signalQ1) ∧
    signalQ3 = (√6/2) • (signalV3 - signalDot signalV3 signalQ1 • signalQ1 -
      signalDot signalV3 signalQ2 • signalQ2) := by
  rw [signalCoefficients.1, signalCoefficients.2.1, signalCoefficients.2.2]
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;>
    norm_num [signalV1, signalV2, signalV3, signalQ1, signalQ2, signalQ3] <;>
    ring_nf <;> norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] <;> ring

theorem signalPositive :
    (0 : ℝ) < 1/2 ∧ (0 : ℝ) < 2*√3/3 ∧ (0 : ℝ) < √6/2 := by
  refine ⟨?_, ?_, ?_⟩ <;> positivity

theorem signalOrthonormal :
    signalDot signalQ1 signalQ1 = 1 ∧ signalDot signalQ2 signalQ2 = 1 ∧
    signalDot signalQ3 signalQ3 = 1 ∧ signalDot signalQ1 signalQ2 = 0 ∧
    signalDot signalQ1 signalQ3 = 0 ∧ signalDot signalQ2 signalQ3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [signalDot_sum, signalQ1, signalQ2, signalQ3] <;> ring_nf <;>
    norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)] <;> ring

/-!
## A Gram matrix built from integrals

For Exercise 1.12 on printed page 25, use the three coefficients of a
quadratic in ascending order. Integrating a product requires moments up
through degree four. We first prove the integration rule with arbitrary
endpoints, since the next exercise needs a moving endpoint.
-/

theorem signalMoments (l h a b c d e : ℝ) :
    (∫ t in l..h, a + b*t + c*t^2 + d*t^3 + e*t^4) =
      a*(h-l) + b*(h^2-l^2)/2 + c*(h^3-l^3)/3 +
      d*(h^4-l^4)/4 + e*(h^5-l^5)/5 := by
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
      intervalIntegral.integral_add, intervalIntegral.integral_add]
  · rw [intervalIntegral.integral_const_mul b (fun t : ℝ => t), integral_id]
    simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      smul_eq_mul, integral_pow]
    norm_num
    <;> ring
  all_goals apply Continuous.intervalIntegrable <;> fun_prop

def signalPoly (p : ℝ × ℝ × ℝ) (t : ℝ) : ℝ := p.1 + p.2.1*t + p.2.2*t^2

def signalPair (p q : ℝ × ℝ × ℝ) : ℝ :=
  ∫ t in (-1 : ℝ)..1, signalPoly p t * signalPoly q t

theorem signalPair_value (a b c d e f : ℝ) :
    signalPair (a,b,c) (d,e,f) =
      2*a*d + 2*(a*f + b*e + c*d)/3 + 2*c*f/5 := by
  have E : (fun t => signalPoly (a,b,c) t * signalPoly (d,e,f) t) =
      (fun t => a*d + (a*e+b*d)*t + (a*f+b*e+c*d)*t^2 +
        (b*f+c*e)*t^3 + c*f*t^4) := by
    funext t
    dsimp [signalPoly]
    ring
  unfold signalPair
  rw [E, signalMoments]
  ring

/-!
Symmetry makes the linear monomial perpendicular to both even monomials.
The mean of the square on this interval is one third. Subtract this mean
before normalizing the last polynomial. The resulting even polynomial is
a positive multiple of three times the square minus one.
-/

def signalP0 : ℝ × ℝ × ℝ := (√2/2, 0, 0)
def signalP1 : ℝ × ℝ × ℝ := (0, √6/2, 0)
def signalP2 : ℝ × ℝ × ℝ := (-√10/4, 0, 3*√10/4)

theorem signalPoly_steps (t : ℝ) :
    signalPoly signalP0 t = √2/2 ∧
    signalPoly signalP1 t = (√6/2)*(t -
      signalPair (0,1,0) signalP0 * signalPoly signalP0 t) ∧
    signalPoly signalP2 t = (3*√10/4)*(t^2 -
      signalPair (0,0,1) signalP0 * signalPoly signalP0 t -
      signalPair (0,0,1) signalP1 * signalPoly signalP1 t) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [signalP0, signalP1, signalP2, signalPair_value, signalPoly] <;>
    ring_nf <;> norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;> ring

theorem signalPoly_gram :
    signalPair signalP0 signalP0 = 1 ∧ signalPair signalP1 signalP1 = 1 ∧
    signalPair signalP2 signalP2 = 1 ∧ signalPair signalP0 signalP1 = 0 ∧
    signalPair signalP0 signalP2 = 0 ∧ signalPair signalP1 signalP2 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [signalP0, signalP1, signalP2, signalPair_value] <;> ring_nf <;>
    norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)] <;> ring

/-!
Take the three inner products to get the expansion coefficients. Rebuilding
an arbitrary quadratic proves spanning. Orthonormality gives independence,
since pairing a vanishing combination with any basis element extracts the
corresponding coefficient. The final calculation uses the requested linear
and quadratic terms with zero constant term.
-/

theorem signalPoly_expand (a b c t : ℝ) :
    signalPair (a,b,c) signalP0 * signalPoly signalP0 t +
    signalPair (a,b,c) signalP1 * signalPoly signalP1 t +
    signalPair (a,b,c) signalP2 * signalPoly signalP2 t =
    a + b*t + c*t^2 := by
  simp only [signalP0, signalP1, signalP2, signalPair_value, signalPoly]
  ring_nf
  norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)] <;> ring

theorem signalPoly_independent (a b c : ℝ)
    (h : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      a*signalPoly signalP0 t + b*signalPoly signalP1 t + c*signalPoly signalP2 t = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hm := h (-1) (by norm_num [Set.mem_Icc])
  have hz := h 0 (by norm_num [Set.mem_Icc])
  have hp := h 1 (by norm_num [Set.mem_Icc])
  norm_num [signalPoly, signalP0, signalP1, signalP2] at hm hz hp
  have ha : a*√2 = 0 := by nlinarith only [hm, hz, hp]
  have hb : b*√6 = 0 := by nlinarith only [hm, hz, hp]
  have hc : c*√10 = 0 := by nlinarith only [hm, hz, hp]
  exact ⟨(mul_eq_zero.mp ha).resolve_right (by positivity),
    (mul_eq_zero.mp hb).resolve_right (by positivity),
    (mul_eq_zero.mp hc).resolve_right (by positivity)⟩

theorem signalPoly_coordinates :
    (signalPair (0,1,1) signalP0, signalPair (0,1,1) signalP1,
     signalPair (0,1,1) signalP2) = (√2/3, √6/3, 2*√10/15) := by
  apply Prod.ext
  · simp only [signalP0, signalPair_value] <;> ring
  · apply Prod.ext <;> simp only [signalP1, signalP2, signalPair_value] <;> ring

/-!
## A peak with shrinking energy

Exercise 1.13 on printed page 26 uses positive integer indices. Extend each
triangle to the whole real line by taking the larger of zero and its sloping
edge. Only values on the unit interval enter either norm. This extension also
defines the harmless index zero, which plays no role in the limit.

At the left endpoint every triangle has height one. No value on the interval
exceeds it. In contrast the integral of the square measures both height and
width. Cutting the integral at the reciprocal of the index isolates a
quadratic part and a zero part.
-/

def signalSpike (k : ℕ) (t : ℝ) := max (1 - (k : ℝ)*t) 0

def signalPeak (f : ℝ → ℝ) : ℝ :=
  sSup ((fun t => |f t|) '' Set.Icc (0 : ℝ) 1)

def signalL2 (f : ℝ → ℝ) : ℝ := Real.sqrt (∫ t in (0 : ℝ)..1, (f t)^2)

theorem signalContinuous (k : ℕ) : Continuous (signalSpike k) := by
  unfold signalSpike
  fun_prop

theorem signalPeak_one (k : ℕ) : signalPeak (signalSpike k) = 1 := by
  let S := (fun t => |signalSpike k t|) '' Set.Icc (0 : ℝ) 1
  have hit : (1 : ℝ) ∈ S := by
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    norm_num [signalSpike]
  have bound : ∀ x ∈ S, x ≤ 1 := by
    rintro x ⟨t, ht, rfl⟩
    change |max (1 - (k : ℝ)*t) 0| ≤ 1
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ (mul_nonneg (Nat.cast_nonneg k) ht.1)) zero_le_one
  exact le_antisymm (csSup_le ⟨1, hit⟩ bound) (le_csSup ⟨1, bound⟩ hit)

theorem signalEnergy (k : ℕ) (hk : 1 ≤ k) :
    (∫ t in (0 : ℝ)..1, signalSpike k t ^ 2) = (1/(k : ℝ))/3 := by
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0 : ℝ) < k := lt_of_lt_of_le zero_lt_one h1
  have hl : (0 : ℝ) ≤ 1/(k : ℝ) := by positivity
  have hr : 1/(k : ℝ) ≤ 1 := (div_le_iff₀ hp).mpr (by simpa using h1)
  have hc : Continuous (fun t => signalSpike k t ^ 2) := (signalContinuous k).pow 2
  have left : (∫ t in (0 : ℝ)..(1/(k : ℝ)), signalSpike k t ^ 2) =
      ∫ t in (0 : ℝ)..(1/(k : ℝ)),
        1 + (-2*(k : ℝ))*t + (k : ℝ)^2*t^2 + 0*t^3 + 0*t^4 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hl] at ht
    have le : t*(k : ℝ) ≤ 1 := (le_div_iff₀ hp).mp ht.2
    have h : 0 ≤ 1-(k : ℝ)*t := sub_nonneg.mpr (by rwa [mul_comm])
    simp only [signalSpike, max_eq_left h]
    ring
  have right : (∫ t in (1/(k : ℝ))..1, signalSpike k t ^ 2) =
      ∫ _ in (1/(k : ℝ))..1, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hr] at ht
    have le : 1 ≤ t*(k : ℝ) := (div_le_iff₀ hp).mp ht.1
    have h : 1-(k : ℝ)*t ≤ 0 := sub_nonpos.mpr (by rwa [mul_comm])
    simp [signalSpike, max_eq_right h]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (μ := MeasureTheory.volume) (hc.intervalIntegrable 0 (1/(k : ℝ)))
    (hc.intervalIntegrable (1/(k : ℝ)) 1), left, right, signalMoments,
    intervalIntegral.integral_const, smul_zero, add_zero]
  field_simp [hp.ne']
  <;> ring

theorem signalL2_value (k : ℕ) (hk : 1 ≤ k) :
    signalL2 (signalSpike k) = Real.sqrt ((1/(k : ℝ))/3) := by
  unfold signalL2
  rw [signalEnergy k hk]

/-!
Continuity of the square root now gives convergence in the integral norm.
If a single constant bounded the peak by a multiple of that norm on all
continuous records, the same comparison would hold along the triangular
sequence. Passing to the limit would put one below zero. This disproves
one of the two bounds required for equivalence of norms.
-/

theorem signalDecay :
    Tendsto (fun k : ℕ => signalL2 (signalSpike k)) atTop (nhds 0) := by
  have h : Tendsto (fun k : ℕ => Real.sqrt ((1/(k : ℝ))/3)) atTop (nhds 0) := by
    have q : Tendsto (fun k : ℕ => 1 / (k : ℝ)) atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    simpa using (q.div_const (3 : ℝ)).sqrt
  apply h.congr'
  exact (eventually_ge_atTop (1 : ℕ)).mono fun k hk => (signalL2_value k hk).symm

theorem signalNoUniformBound :
    ¬ ∃ c : ℝ, ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc (0 : ℝ) 1) →
      signalPeak f ≤ c * signalL2 f := by
  rintro ⟨c, hc⟩
  have step : ∀ k : ℕ, 1 ≤ c * signalL2 (signalSpike k) := by
    intro k
    simpa only [signalPeak_one] using hc (signalSpike k) (signalContinuous k).continuousOn
  have bad : (1 : ℝ) ≤ c*0 := ge_of_tendsto' (signalDecay.const_mul c) step
  norm_num at bad

end
end AItoBit.Systems.Signals

/-!
## When a quadratic observation loses information

Exercises 1.15 and 3.2, pages 26 and 69. A quadratic observation uses the
same vector as input and test. Subtract the observations on two single
coordinate vectors from the observation on their sum. The two off-diagonal
entries survive as a pair, so this procedure recovers their average. The
diagonal entries were already available from the single tests.

For the energy calculation, flatten a matrix into a list of columns. Its
squared length is a sum of squares. A single nonzero entry contributes a
strictly positive term. This argument also handles the empty matrix.
-/

namespace AItoBit.Systems.Frobenius
open Matrix AItoBit.Systems.Spaces
open scoped Matrix
noncomputable section

variable {n : ℕ}

def pairing (X Y : Square n) : ℝ := (Xᵀ * Y).trace

theorem frob_expansion (X Y : Square n) :
    pairing X Y = ∑ j, ∑ i, X i j * Y i j := by
  simp [pairing, Matrix.trace, Matrix.mul_apply]

theorem frob_linear (X Y Z : Square n) (a : ℝ) :
    pairing (a • X + Y) Z = a * pairing X Z + pairing Y Z := by
  simp only [frob_expansion, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

theorem frob_symmetric (X Y : Square n) : pairing X Y = pairing Y X := by
  simp only [frob_expansion, mul_comm]

theorem frob_squares (X : Square n) :
    pairing X X = ∑ j, ∑ i, X i j ^ 2 := by simp [frob_expansion, pow_two]

theorem frob_nonnegative (X : Square n) : 0 ≤ pairing X X := by
  rw [frob_squares]
  positivity

theorem frob_definite (X : Square n) : pairing X X = 0 ↔ X = 0 := by
  constructor
  · intro h
    rw [frob_squares] at h
    ext i j
    have hc := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => Finset.sum_nonneg fun i _ => sq_nonneg (X i j))).mp h j (Finset.mem_univ _)
    have he := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => sq_nonneg (X i j))).mp hc i (Finset.mem_univ _)
    simpa using he
  · rintro rfl
    simp [pairing]

theorem frob_cross (S A : Square n) (hs : Sᵀ = S) (ha : Aᵀ = -A) :
    pairing S A = 0 := by
  have h := frob_symmetric S A
  unfold pairing at *
  rw [hs, ha, neg_mul, trace_neg, trace_mul_comm A S] at h
  rw [hs]
  linarith

theorem frob_split (M : Square n) :
    pairing (average M) (contrast M) = 0 ∧
    Real.sqrt (pairing M M) ^ 2 =
      Real.sqrt (pairing (average M) (average M)) ^ 2 +
      Real.sqrt (pairing (contrast M) (contrast M)) ^ 2 := by
  obtain ⟨hs, ha, hc⟩ := Spaces.split M
  have hz := frob_cross _ _ ((symmetric_test _).mp hs) ((skew_test _).mp ha)
  have plus (X Y Z : Square n) : pairing (X + Y) Z = pairing X Z + pairing Y Z := by
    simpa using frob_linear X Y Z 1
  refine ⟨hz, ?_⟩
  rw [Real.sq_sqrt (frob_nonnegative _), Real.sq_sqrt (frob_nonnegative _),
    Real.sq_sqrt (frob_nonnegative _)]
  calc
    pairing M M = pairing (average M + contrast M) (average M + contrast M) := by rw [hc]
    _ = _ := by
      rw [plus, frob_symmetric (average M) (_ + _), plus,
        frob_symmetric (contrast M) (_ + _), plus,
        frob_symmetric (contrast M) (average M), hz, zero_add, add_zero]

def response (M : Square n) (x : Fin n → ℝ) := dotProduct x (M.mulVec x)

theorem response_pair (M : Square n) (i j : Fin n) :
    let e : Fin n → Fin n → ℝ := fun k => Pi.single k 1
    response M (e i + e j) - response M (e i) - response M (e j) =
      2 * average M i j := by
  intro e
  have cross (k l : Fin n) : dotProduct (e k) (M.mulVec (e l)) = M k l := by
    unfold e
    rw [Matrix.mulVec_single_one, single_dotProduct, one_mul] <;> rfl
  simp only [response, Matrix.mulVec_add, add_dotProduct, dotProduct_add, cross,
    average, Matrix.of_apply]
  ring

theorem response_average (M : Square n) : response M = response (average M) := by
  funext x
  have h : (∑ i, ∑ j, x i * (M j i * x j)) = ∑ i, ∑ j, x i * (M i j * x j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [response, dotProduct, Matrix.mulVec, average, Matrix.of_apply, Finset.mul_sum]
  have term (i j : Fin n) : x i * ((M i j + M j i) / 2 * x j) =
      (x i * (M i j * x j) + x i * (M j i * x j)) / 2 := by ring
  simp only [term, ← Finset.sum_div, Finset.sum_add_distrib]
  linarith

theorem response_iff (M N : Square n) :
    response M = response N ↔ average M = average N := by
  constructor
  · intro h
    ext i j
    have he := response_pair M i j
    rw [h] at he
    linarith [response_pair N i j]
  · intro h
    rw [response_average M, response_average N, h]

theorem response_injective (S T : Square n) (hs : Sᵀ = S) (ht : Tᵀ = T)
    (h : ∀ x, response S x = response T x) : S = T := by
  have he := (response_iff S T).mp (funext h)
  ext i j
  have hij := congrArg (fun M : Square n => M i j) he
  simp only [average, Matrix.of_apply] at hij
  have hS : S j i = S i j := congrArg (fun M : Square n => M i j) hs
  have hT : T j i = T i j := congrArg (fun M : Square n => M i j) ht
  linarith

/-!
## The side of the adjoint matters

Exercise 3.2 continued. Left multiplication acts separately on the columns.
For a right multiplier, cyclic invariance of the trace moves its transpose
to the opposite end of the product. In the numerical check only two entries
of the product are sampled. Their contributions are two and fourteen.
-/

theorem frob_left (M X Y : Square n) : pairing (M * X) Y = pairing X (Mᵀ * Y) := by
  rw [pairing, pairing, transpose_mul, mul_assoc]

theorem frob_right (M X Y : Square n) : pairing (X * M) Y = pairing X (Y * Mᵀ) := by
  rw [pairing, pairing, transpose_mul, mul_assoc, trace_mul_comm, mul_assoc]

theorem frob_example :
    let M : Square 2 := !![1, 2; 3, 4]
    let X : Square 2 := !![1, 0; 1, 1]
    let Y : Square 2 := !![0, 1; 2, 0]
    pairing (M * X) Y = 16 ∧ pairing X (Mᵀ * Y) = 16 := by
  intro M X Y
  rw [← frob_left]
  norm_num [frob_expansion, Fin.sum_univ_two, M, X, Y, Matrix.mul_fin_two]

end
end AItoBit.Systems.Frobenius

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

namespace AItoBit.Systems.CoordinateExtras

open Module

variable {X Y U V : Type*}
variable [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
variable [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]

/-!
## Count the vectors added to a basis

Lemma 2.1 on page 33. Keep the original indices on the left of a disjoint sum.
The indices on the right name the new vectors. Counting the whole basis determines
how many indices belong on the right. Reindexing only that part leaves every
given vector in place, even when the new family is empty.
-/

theorem counted_extension [FiniteDimensional ℝ X] {k : ℕ} (u : Fin k → X)
    (hu : LinearIndependent ℝ u) :
    ∃ b : Basis (Fin k ⊕ Fin (finrank ℝ X - k)) ℝ X, ∀ i, b (Sum.inl i) = u i := by
  classical
  let b := Basis.sumExtend hu
  let J := ↥(Basis.sumExtendIndex hu)
  haveI : Finite (Fin k ⊕ J) := Module.Finite.finite_basis b
  haveI : Finite J :=
    Finite.of_injective (Sum.inr : J → Fin k ⊕ J) (fun _ _ h => Sum.inr.inj h)
  letI := Fintype.ofFinite J
  have hd : finrank ℝ X = Fintype.card (Fin k ⊕ J) := finrank_eq_card_basis b
  rw [Fintype.card_sum, Fintype.card_fin] at hd
  have hc : Fintype.card J = finrank ℝ X - k := by omega
  let e : J ≃ Fin (finrank ℝ X - k) := Fintype.equivFinOfCardEq hc
  refine ⟨b.reindex (Equiv.sumCongr (Equiv.refl _) e), ?_⟩
  intro i
  rw [Basis.reindex_apply]
  change Basis.sumExtend hu (Sum.inl i) = u i
  simp only [Basis.sumExtend, Basis.coe_reindex, Function.comp_apply, Basis.coe_extend] <;> rfl

/-!
## Transport of the two subspaces

Proposition 2.5 on page 38. Compare two maps connected by a change of input and
output coordinates. To test a kernel vector, write it in the old coordinates and
use injectivity of the output change. To lift a range vector, use surjectivity of
the input change to recover a preimage. This argument also applies when the two
coordinate changes are unrelated.
-/

theorem kernel_image (A : X →ₗ[ℝ] Y) (B : U →ₗ[ℝ] V)
    (e : X ≃ₗ[ℝ] U) (d : Y ≃ₗ[ℝ] V) (h : ∀ x, B (e x) = d (A x)) :
    (LinearMap.ker A).map e.toLinearMap = LinearMap.ker B := by
  apply Submodule.ext
  intro z
  constructor
  · rintro ⟨x, hx, rfl⟩
    change B (e x) = 0
    rw [h, LinearMap.mem_ker.mp hx, map_zero]
  · intro hz
    obtain ⟨x, rfl⟩ := e.surjective z
    refine ⟨x, LinearMap.mem_ker.mpr ?_, rfl⟩
    apply d.injective
    rw [← h, map_zero]
    exact LinearMap.mem_ker.mp hz

theorem range_image (A : X →ₗ[ℝ] Y) (B : U →ₗ[ℝ] V)
    (e : X ≃ₗ[ℝ] U) (d : Y ≃ₗ[ℝ] V) (h : ∀ x, B (e x) = d (A x)) :
    (LinearMap.range A).map d.toLinearMap = LinearMap.range B := by
  apply Submodule.ext
  intro z
  constructor
  · rintro ⟨y, ⟨x, rfl⟩, rfl⟩
    exact ⟨e x, h x⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨x, rfl⟩ := e.surjective w
    exact ⟨A x, ⟨x, rfl⟩, (h x).symm⟩

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem coordinate_images (u : Basis I ℝ X) (v : Basis J ℝ Y) (A : X →ₗ[ℝ] Y) :
    (LinearMap.ker A).map u.equivFun.toLinearMap =
      LinearMap.ker (LinearMap.toMatrix u v A).mulVecLin ∧
    (LinearMap.range A).map v.equivFun.toLinearMap =
      LinearMap.range (LinearMap.toMatrix u v A).mulVecLin := by
  have h : ∀ x, (LinearMap.toMatrix u v A).mulVecLin (u.equivFun x) = v.equivFun (A x) := by
    intro x
    rw [Matrix.mulVecLin_apply, Basis.equivFun_apply, Basis.equivFun_apply]
    exact LinearMap.toMatrix_mulVec_repr u v A x
  exact ⟨kernel_image A _ u.equivFun v.equivFun h, range_image A _ u.equivFun v.equivFun h⟩

theorem nullity_in_coordinates (u : Basis I ℝ X) (v : Basis J ℝ Y) (A : X →ₗ[ℝ] Y) :
    finrank ℝ (LinearMap.ker (LinearMap.toMatrix u v A).mulVecLin) =
      finrank ℝ (LinearMap.ker A) := by
  rw [← (coordinate_images u v A).1]
  exact u.equivFun.finrank_map_eq _

/-!
## Independent changes on the left and right

For the final assertion of Proposition 2.5, changing inputs first and then applying
the transformed matrix cancels the inverse on the right. The original matrix followed
by the output change gives the same answer. The two image formulas now give both
dimension equalities without choosing new bases for the subspaces.
-/

noncomputable def coordinateIso (T : Matrix I I ℝ) (hT : IsUnit T) :
    (I → ℝ) ≃ₗ[ℝ] (I → ℝ) :=
  LinearEquiv.ofBijective T.mulVecLin
    ⟨Matrix.mulVec_injective_iff_isUnit.mpr hT, Matrix.mulVec_surjective_iff_isUnit.mpr hT⟩

theorem matrix_change_images (A : Matrix J I ℝ) (S : Matrix J J ℝ) (T : Matrix I I ℝ)
    (hS : IsUnit S) (hT : IsUnit T) :
    (LinearMap.ker A.mulVecLin).map T.mulVecLin = LinearMap.ker (S * A * T⁻¹).mulVecLin ∧
    (LinearMap.range A.mulVecLin).map S.mulVecLin = LinearMap.range (S * A * T⁻¹).mulVecLin := by
  have h : ∀ x, (S * A * T⁻¹).mulVecLin (coordinateIso T hT x) =
      coordinateIso S hS (A.mulVecLin x) := by
    intro x
    change (S * A * T⁻¹).mulVec (T.mulVec x) = S.mulVec (A.mulVec x)
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (S * A),
      T.nonsing_inv_mul (T.isUnit_iff_isUnit_det.mp hT), Matrix.mul_one, Matrix.mulVec_mulVec]
  exact ⟨kernel_image A.mulVecLin (S * A * T⁻¹).mulVecLin
      (coordinateIso T hT) (coordinateIso S hS) h,
    range_image A.mulVecLin (S * A * T⁻¹).mulVecLin
      (coordinateIso T hT) (coordinateIso S hS) h⟩

theorem matrix_change_dimensions (A : Matrix J I ℝ) (S : Matrix J J ℝ) (T : Matrix I I ℝ)
    (hS : IsUnit S) (hT : IsUnit T) :
    (S * A * T⁻¹).rank = A.rank ∧
    finrank ℝ (LinearMap.ker (S * A * T⁻¹).mulVecLin) =
      finrank ℝ (LinearMap.ker A.mulVecLin) := by
  obtain ⟨hk, hr⟩ := matrix_change_images A S T hS hT
  unfold Matrix.rank
  rw [← hr, ← hk]
  exact ⟨(coordinateIso S hS).finrank_map_eq _, (coordinateIso T hT).finrank_map_eq _⟩

end AItoBit.Systems.CoordinateExtras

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
## 2. A shift that remembers the degree

Exercise 2.3 on page 47. Use zero-based indices for coefficients. The
subspace of polynomials of degree at most n is the subspace of degree
strictly below n plus one. We allow two different degree bounds so that
the same construction also gives the rectangular map in Exercise 2.4.

In the differentiation matrix, the input column indexed by j contributes
only to the row just above it. The weight there is j. The constant
column vanishes. The formula below reads the entries directly from the
linear map in the monomial bases.
-/

namespace AItoBit.Systems.PolynomialMaps

open Polynomial

abbrev PolySpace (n : ℕ) := ↥(degreeLT ℝ (n + 1))

theorem poly_diff_bound (m n : ℕ) (h : m ≤ n + 1) (p : PolySpace m) :
    derivative (p : ℝ[X]) ∈ degreeLT ℝ (n + 1) := by
  apply mem_degreeLT.mpr
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  have hp := (degree_lt_iff_coeff_zero _ _).mp (mem_degreeLT.mp p.property)
  rw [coeff_derivative, hp (i+1) (Nat.succ_le_succ (h.trans hi)), zero_mul]

noncomputable def polyDiff (m n : ℕ) (h : m ≤ n + 1) :
    PolySpace m →ₗ[ℝ] PolySpace n :=
  LinearMap.codRestrict _ (derivative.comp (degreeLT ℝ (m + 1)).subtype)
    (poly_diff_bound m n h)

theorem poly_diff_entry (m n : ℕ) (h : m ≤ n + 1) (i : Fin (n+1)) (j : Fin (m+1)) :
    LinearMap.toMatrix (degreeLT.basis ℝ (m+1)) (degreeLT.basis ℝ (n+1))
      (polyDiff m n h) i j = if i.val + 1 = j.val then (i.val : ℝ) + 1 else 0 := by
  rw [LinearMap.toMatrix_apply, degreeLT.basis_repr]
  change (derivative (degreeLT.basis ℝ (m+1) j : ℝ[X])).coeff i.val = _
  rw [degreeLT.basis_val, coeff_derivative, coeff_X_pow]
  split <;> simp

noncomputable def polyEnd (n : ℕ) : Module.End ℝ (PolySpace n) :=
  polyDiff n n (Nat.le_succ n)

theorem poly_diff_cubic :
    LinearMap.toMatrix (degreeLT.basis ℝ 4) (degreeLT.basis ℝ 4) (polyEnd 3) =
      !![0, 1, 0, 0; 0, 0, 2, 0; 0, 0, 0, 3; 0, 0, 0, 0] := by
  ext i j
  rw [polyEnd, poly_diff_entry 3 3 (Nat.le_succ 3) i j]
  fin_cases i <;> fin_cases j <;> norm_num

/-!
## 2. The exact nilpotence index

Every application removes a degree until the polynomial vanishes.
To show that the bound cannot be reduced, apply the preceding power
to the final basis vector. Its value is the constant factorial of n,
which is nonzero over the reals. At degree zero this argument reads
the zeroth power as the identity.
-/

theorem poly_iterate (n k : ℕ) (p : PolySpace n) :
    ((polyEnd n)^[k] p : ℝ[X]) = derivative^[k] (p : ℝ[X]) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' derivative]
    exact congrArg derivative ih

theorem poly_nilpotent (n : ℕ) : (polyEnd n)^(n+1) = 0 := by
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  rw [pow_apply_eq_iterate, poly_iterate]
  exact iterate_derivative_eq_zero_of_degree_lt (mem_degreeLT.mp p.property)

theorem poly_last_survives (n : ℕ) : (polyEnd n)^n ≠ 0 := by
  intro h
  let v := degreeLT.basis ℝ (n+1) (Fin.last n)
  have he : (((polyEnd n)^n) v : ℝ[X]) = 0 := by rw [h] <;> rfl
  rw [pow_apply_eq_iterate, poly_iterate] at he
  have hv : (v : ℝ[X]) = X ^ n := degreeLT.basis_val (Fin.last n)
  rw [hv, iterate_derivative_X_pow_eq_C_mul, Nat.descFactorial_self,
    Nat.sub_self, pow_zero, mul_one] at he
  have hc := congrArg (fun q : ℝ[X] => q.coeff 0) he
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact hn (by simpa using hc)

/-!
## 2. Put all the weights into the basis

Rescale the monomial of degree j by the reciprocal of its factorial.
Every scale is a unit, so these vectors are still a basis. For a
positive degree the factor introduced by differentiation cancels
the last factor of the factorial. The matrix now has ones on its
first superdiagonal and zero everywhere else.
-/

theorem poly_weight_unit (n : ℕ) (i : Fin (n+1)) :
    IsUnit ((i.val.factorial : ℝ)⁻¹) :=
  isUnit_iff_ne_zero.mpr (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i.val)))

noncomputable def polyDivided (n : ℕ) : Module.Basis (Fin (n+1)) ℝ (PolySpace n) :=
  (degreeLT.basis ℝ (n+1)).isUnitSMul
    (w := fun i => (i.val.factorial : ℝ)⁻¹) (poly_weight_unit n)

theorem poly_divided_value (n : ℕ) (i : Fin (n+1)) :
    (polyDivided n i : ℝ[X]) = C ((i.val.factorial : ℝ)⁻¹) * X^i.val := by
  rw [polyDivided, Module.Basis.isUnitSMul_apply]
  change (i.val.factorial : ℝ)⁻¹ • (degreeLT.basis ℝ (n+1) i : ℝ[X]) = _
  rw [degreeLT.basis_val, smul_eq_C_mul]

theorem poly_divided_first (n : ℕ) : polyEnd n (polyDivided n 0) = 0 := by
  apply Subtype.ext
  change derivative (polyDivided n 0 : ℝ[X]) = 0
  rw [poly_divided_value]
  simp

theorem poly_divided_shift (n : ℕ) (j : Fin n) :
    polyEnd n (polyDivided n j.succ) = polyDivided n j.castSucc := by
  apply Subtype.ext
  change derivative (polyDivided n j.succ : ℝ[X]) = (polyDivided n j.castSucc : ℝ[X])
  rw [poly_divided_value, poly_divided_value, derivative_C_mul_X_pow]
  have hw : ((j.val + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  change C (((j.val+1).factorial : ℝ)⁻¹ * ((j.val+1 : ℕ) : ℝ)) * X^j.val =
    C ((j.val.factorial : ℝ)⁻¹) * X^j.val
  rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hw, mul_one]

theorem poly_divided_matrix (n : ℕ) (i j : Fin (n+1)) :
    LinearMap.toMatrix (polyDivided n) (polyDivided n) (polyEnd n) i j =
      if i.val + 1 = j.val then 1 else 0 := by
  rw [LinearMap.toMatrix_apply]
  induction j using Fin.cases with
  | zero => simp [poly_divided_first]
  | succ j =>
    rw [poly_divided_shift, Module.Basis.repr_self, Finsupp.single_apply]
    simp [Fin.ext_iff, eq_comm]

/-!
## 2. Fix the constant of integration

Exercise 2.4 on page 47. Construct a primitive term by term, with zero
constant coefficient. Rather than assume that this realizes the integral,
we differentiate the result and apply the fundamental theorem of calculus.
This also covers a negative upper endpoint.
-/

noncomputable def polyPrimitive (p : ℝ[X]) : ℝ[X] :=
  p.sum fun j a => C (a / ((j : ℝ)+1)) * X^(j+1)

theorem poly_primitive_zero (p : ℝ[X]) : (polyPrimitive p).coeff 0 = 0 := by
  rw [polyPrimitive, coeff_sum, sum_def]
  apply Finset.sum_eq_zero
  intro i _
  rw [coeff_C_mul_X_pow, if_neg (by omega)]

theorem poly_primitive_succ (p : ℝ[X]) (n : ℕ) :
    (polyPrimitive p).coeff (n+1) = p.coeff n / ((n : ℝ)+1) := by
  rw [polyPrimitive, coeff_sum, sum_def, Finset.sum_eq_single n]
  · rw [coeff_C_mul_X_pow, if_pos rfl]
  · intro j _ hj
    rw [coeff_C_mul_X_pow, if_neg (by omega)]
  · intro hn
    have hz : p.coeff n = 0 := by
      by_contra hc
      exact hn (mem_support_iff.mpr hc)
    simp [hz]

noncomputable def polyIntegral : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun := polyPrimitive
  map_add' := by
    intro p q
    apply Polynomial.ext
    intro i
    cases i <;> simp [poly_primitive_zero, poly_primitive_succ, add_div]
  map_smul' := by
    intro a p
    apply Polynomial.ext
    intro i
    cases i <;> simp [poly_primitive_zero, poly_primitive_succ, smul_eq_C_mul,
      coeff_C_mul, mul_div_assoc]

theorem poly_integral_zero (p : ℝ[X]) : (polyIntegral p).coeff 0 = 0 :=
  poly_primitive_zero p

theorem poly_integral_succ (p : ℝ[X]) (i : ℕ) :
    (polyIntegral p).coeff (i+1) = p.coeff i / ((i : ℝ)+1) :=
  poly_primitive_succ p i

theorem poly_diff_integral (p : ℝ[X]) : derivative (polyIntegral p) = p := by
  apply Polynomial.ext
  intro i
  have hi : (i : ℝ) + 1 ≠ 0 := by positivity
  rw [coeff_derivative, poly_integral_succ, div_mul_cancel₀ _ hi]

theorem poly_integral_diff (p : ℝ[X]) :
    polyIntegral (derivative p) = p - C (p.coeff 0) := by
  apply Polynomial.ext
  intro i
  cases i with
  | zero => simp [poly_integral_zero]
  | succ i =>
    have hi : (i : ℝ) + 1 ≠ 0 := by positivity
    rw [poly_integral_succ, coeff_derivative, mul_div_cancel_right₀ _ hi]
    simp

theorem poly_integral_eval (p : ℝ[X]) (x : ℝ) :
    (∫ t in (0 : ℝ)..x, p.eval t) = (polyIntegral p).eval x := by
  have hc : Continuous (fun t : ℝ => p.eval t) :=
    continuous_iff_continuousAt.mpr fun t => (p.hasDerivAt t).continuousAt
  have hd (t : ℝ) : HasDerivAt (fun s => (polyIntegral p).eval s) (p.eval t) t := by
    simpa only [poly_diff_integral] using (polyIntegral p).hasDerivAt t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => (polyIntegral p).eval s) (f' := fun t => p.eval t)
    (fun t _ => hd t) (hc.intervalIntegrable (0 : ℝ) x)
  simpa only [← coeff_zero_eq_eval_zero, poly_integral_zero, sub_zero] using he

/-!
## 2. Integration shifts in the opposite direction

The first row of the integral matrix is zero. Column j contributes
only in row j plus one and has the reciprocal weight there. The bound
on the degree of the input guarantees that the extra row suffices.
-/

theorem poly_integral_bound (n : ℕ) (p : PolySpace n) :
    polyIntegral (p : ℝ[X]) ∈ degreeLT ℝ (n + 2) := by
  apply mem_degreeLT.mpr
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  have hp := (degree_lt_iff_coeff_zero _ _).mp (mem_degreeLT.mp p.property)
  cases i with
  | zero => exact poly_integral_zero _
  | succ i => rw [poly_integral_succ, hp i (Nat.le_of_succ_le_succ hi), zero_div]

noncomputable def polyJ (n : ℕ) : PolySpace n →ₗ[ℝ] PolySpace (n+1) :=
  LinearMap.codRestrict _ (polyIntegral.comp (degreeLT ℝ (n+1)).subtype)
    (poly_integral_bound n)

theorem poly_integral_entry (n : ℕ) (i : Fin (n+2)) (j : Fin (n+1)) :
    LinearMap.toMatrix (degreeLT.basis ℝ (n+1)) (degreeLT.basis ℝ (n+2))
      (polyJ n) i j = if i.val = j.val + 1 then 1 / ((j.val : ℝ)+1) else 0 := by
  rw [LinearMap.toMatrix_apply, degreeLT.basis_repr]
  change (polyIntegral (degreeLT.basis ℝ (n+1) j : ℝ[X])).coeff i.val = _
  rw [degreeLT.basis_val]
  cases i.val with
  | zero => simp [poly_integral_zero]
  | succ k =>
    rw [poly_integral_succ, coeff_X_pow]
    by_cases h : k = j.val <;> simp [h]

theorem poly_bounded_identity (n : ℕ) (p : PolySpace n) :
    polyDiff (n+1) n le_rfl (polyJ n p) = p :=
  Subtype.ext (poly_diff_integral (p : ℝ[X]))

theorem poly_bounded_injective (n : ℕ) : Function.Injective (polyJ n) :=
  (show Function.LeftInverse (polyDiff (n+1) n le_rfl) (polyJ n) from
    poly_bounded_identity n).injective

theorem poly_bounded_range (n : ℕ) (q : PolySpace (n+1)) :
    q ∈ LinearMap.range (polyJ n) ↔ (q : ℝ[X]).coeff 0 = 0 := by
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨p, rfl⟩
    exact poly_integral_zero (p : ℝ[X])
  · intro h
    refine ⟨polyDiff (n+1) n le_rfl q, Subtype.ext ?_⟩
    change polyIntegral (derivative (q : ℝ[X])) = (q : ℝ[X])
    rw [poly_integral_diff, h, map_zero, sub_zero]

theorem poly_bounded_not_onto (n : ℕ) : ¬ Function.Surjective (polyJ n) := by
  intro h
  let v : PolySpace (n+1) := degreeLT.basis ℝ (n+2) 0
  have hv := (poly_bounded_range n v).mp (LinearMap.mem_range.mpr (h v))
  simpa [v, degreeLT.basis_val] using hv

theorem poly_reverse_not_id (n : ℕ) :
    ¬ ∀ q : PolySpace (n+1), polyJ n (polyDiff (n+1) n le_rfl q) = q := by
  intro h
  exact poly_bounded_not_onto n (fun q => ⟨_, h q⟩)

/-!
## 2. Test the two rectangular products

For quadratics the forward integral matrix has four rows and three
columns. The reverse derivative matrix has three rows and four columns.
Differentiating a primitive returns every coefficient, but integrating a
derivative erases the original constant. This gives a projection in one
order and the identity in the other.
-/

noncomputable def polyJ2 : Matrix (Fin 4) (Fin 3) ℝ :=
  !![0,0,0; 1,0,0; 0,1/2,0; 0,0,1/3]

noncomputable def polyD3 : Matrix (Fin 3) (Fin 4) ℝ :=
  !![0,1,0,0; 0,0,2,0; 0,0,0,3]

theorem poly_matrix_J2 :
    LinearMap.toMatrix (degreeLT.basis ℝ 3) (degreeLT.basis ℝ 4) (polyJ 2) = polyJ2 := by
  ext i j
  rw [poly_integral_entry 2 i j]
  fin_cases i <;> fin_cases j <;> norm_num [polyJ2]

theorem poly_matrix_D3 :
    LinearMap.toMatrix (degreeLT.basis ℝ 4) (degreeLT.basis ℝ 3)
      (polyDiff 3 2 le_rfl) = polyD3 := by
  ext i j
  rw [poly_diff_entry 3 2 le_rfl i j]
  fin_cases i <;> fin_cases j <;> norm_num [polyD3]

theorem poly_matrix_identity : polyD3 * polyJ2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [polyD3, polyJ2, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

theorem poly_matrix_projection :
    polyJ2 * polyD3 = !![0,0,0,0; 0,1,0,0; 0,0,1,0; 0,0,0,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [polyD3, polyJ2, Matrix.mul_apply, Fin.sum_univ_succ]

/-!
## 2. Remove the degree ceiling

Exercise 2.13c on page 48. On the full polynomial space the primitive
is a right inverse of differentiation. Consequently differentiation
reaches every polynomial, even though constants disappear. Integration
distinguishes every pair of inputs, yet it misses the constant one.
If the space were finite dimensional, the equivalence between injectivity
and surjectivity for endomorphisms would contradict these facts.
-/

theorem poly_derivative_onto :
    Function.Surjective (derivative : ℝ[X] →ₗ[ℝ] ℝ[X]) :=
  fun p => ⟨polyIntegral p, poly_diff_integral p⟩

theorem poly_derivative_not_injective :
    ¬ Function.Injective (derivative : ℝ[X] →ₗ[ℝ] ℝ[X]) := by
  intro h
  have he : derivative (1 : ℝ[X]) = derivative (0 : ℝ[X]) := by simp
  exact one_ne_zero (h he)

theorem poly_integral_injective : Function.Injective polyIntegral :=
  (show Function.LeftInverse derivative polyIntegral from poly_diff_integral).injective

theorem poly_integral_not_onto : ¬ Function.Surjective polyIntegral := by
  intro h
  obtain ⟨p, hp⟩ := h 1
  have hc := poly_integral_zero p
  rw [hp] at hc
  simp at hc

theorem poly_infinite_dimension : ¬ FiniteDimensional ℝ ℝ[X] := by
  intro h
  letI : FiniteDimensional ℝ ℝ[X] := h
  exact poly_integral_not_onto
    (LinearMap.injective_iff_surjective.mp poly_integral_injective)

end AItoBit.Systems.PolynomialMaps

/-!
## An angle and a second measure of size

Exercise 1.14, page 26. The mixed moment of the two signals is one sixth.
The individual energies are one third and one ninth. The cosine is
therefore the square root of three divided by two. Taking the principal
inverse cosine gives an angle of thirty degrees.

For the absolute integral, continuity enters twice. It makes the integrals
finite on the closed interval. More importantly, it makes a nonzero
reading persist on a set of positive length, even at an endpoint.
A signal supported at a single point would break this implication.
-/

namespace AItoBit.Systems.Interval
open Polynomial
open scoped Real
noncomputable section

theorem signal_angle :
    Real.arccos ((∫ t in (0 : ℝ)..1, t * t ^ 4) /
      (Real.sqrt (∫ t in (0 : ℝ)..1, t ^ 2) *
       Real.sqrt (∫ t in (0 : ℝ)..1, (t ^ 4) ^ 2))) = Real.pi / 6 := by
  have h : (∫ t in (0 : ℝ)..1, t * t ^ 4) = 1 / 6 := by
    simp_rw [← pow_succ']
    norm_num
  have e : (∫ t in (0 : ℝ)..1, (t ^ 4) ^ 2) = 1 / 9 := by
    simp_rw [← pow_mul]
    norm_num
  have f : (∫ t in (0 : ℝ)..1, t ^ 2) = 1 / 3 := by norm_num
  have r : Real.sqrt (1 / 9) = 1 / 3 := by
    rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
  rw [h, e, f, r, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  have hc : (1 / 6) / (1 / Real.sqrt 3 * (1 / 3)) = Real.sqrt 3 / 2 := by
    field_simp
    <;> ring
  rw [hc, ← Real.cos_pi_div_six]
  exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])

abbrev UnitTime := Set.Icc (0 : ℝ) 1
abbrev Record := C(UnitTime, ℝ)
def sample (t : ℝ) : UnitTime := Set.projIcc 0 1 zero_le_one t
def cost (f : Record) := ∫ t in (0 : ℝ)..1, |f (sample t)|

theorem cost_nonnegative (f : Record) : 0 ≤ cost f :=
  intervalIntegral.integral_nonneg zero_le_one (fun _ _ => abs_nonneg _)

theorem sample_continuous (f : Record) :
    Continuous (fun t => |f (sample t)|) :=
  (f.continuous.comp continuous_projIcc).abs

theorem cost_definite (f : Record) : cost f = 0 ↔ f = 0 := by
  constructor
  · intro h
    ext x
    change f x = 0
    by_contra hx
    have hs : sample x.val = x := by simp [sample]
    have hp : 0 < cost f := intervalIntegral.integral_pos zero_lt_one
      (sample_continuous f).continuousOn (fun _ _ => abs_nonneg _)
      ⟨x.val, x.property, by rw [hs]; exact abs_pos.mpr hx⟩
    exact hp.ne' h
  · rintro rfl
    simp [cost]

theorem cost_scale (a : ℝ) (f : Record) : cost (a • f) = |a| * cost f := by
  simp [cost, abs_mul, intervalIntegral.integral_const_mul]

theorem cost_triangle (f g : Record) : cost (f + g) ≤ cost f + cost g := by
  have hf := (sample_continuous f).intervalIntegrable 0 1 (μ := MeasureTheory.volume)
  have hg := (sample_continuous g).intervalIntegrable 0 1 (μ := MeasureTheory.volume)
  unfold cost
  rw [← intervalIntegral.integral_add hf hg]
  exact intervalIntegral.integral_mono_on zero_le_one
    ((sample_continuous (f + g)).intervalIntegrable 0 1) (hf.add hg)
    (fun t _ => abs_add_le (f (sample t)) (g (sample t)))

/-!
## A restriction that forgets no polynomial

A continuous signal on a compact interval need not be a polynomial.
Nevertheless restriction embeds the entire polynomial space. Two
polynomials which agree there agree at infinitely many real numbers,
so their difference vanishes identically. Transport the monomial basis
along this injection. Every finite linear relation between the resulting
signals is trivial. The injection would also make the polynomial space
finite dimensional if the whole space of continuous signals were finite
dimensional, contradicting the differentiation example in Exercise 2.13.
-/

def restrictPoly : ℝ[X] →ₗ[ℝ] Record where
  toFun p := ⟨fun x => p.eval x.val, p.continuous.comp continuous_subtype_val⟩
  map_add' p q := by
    ext x
    change (p + q).eval x.val = p.eval x.val + q.eval x.val
    simp
  map_smul' a p := by
    ext x
    change (a • p).eval x.val = a * p.eval x.val
    simp

theorem restriction_injective : Function.Injective restrictPoly := by
  intro p q h
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.Icc_infinite (show (0 : ℝ) < 1 by norm_num)).mono
  intro x hx
  exact congrArg (fun f : Record => f ⟨x, hx⟩) h

def monomialSignal (n : ℕ) : Record := ⟨fun t => t.val ^ n, continuous_subtype_val.pow n⟩

theorem signal_independent : LinearIndependent ℝ monomialSignal := by
  have h : monomialSignal = restrictPoly ∘ (Polynomial.basisMonomials ℝ) := by
    funext n
    ext t
    change t.val ^ n = ((Polynomial.basisMonomials ℝ) n).eval t.val
    simp [Polynomial.coe_basisMonomials, Polynomial.eval_monomial]
  rw [h]
  exact (Polynomial.basisMonomials ℝ).linearIndependent.map'
    restrictPoly (LinearMap.ker_eq_bot.mpr restriction_injective)

theorem infinitely_many_directions : ¬ FiniteDimensional ℝ Record := by
  intro h
  letI : FiniteDimensional ℝ Record := h
  exact PolynomialMaps.poly_infinite_dimension
    (FiniteDimensional.of_injective restrictPoly restriction_injective)

end
end AItoBit.Systems.Interval

/-!
## How many independent directions survive?

Problem 1.3 on page 13. In three dimensions let one plane discard
the first coordinate and another discard the last. Each plane is the
kernel of an onto scalar measurement and so has dimension two. Every
triple splits into a vector on the first plane and one on the second.
The sum fills space. The dimension identity therefore gives a line of
overlap. Concretely, the free coordinate on that line is the middle one.
-/

namespace AItoBit.Systems.Planes
open Module

abbrev Triple := Fin 3 → ℝ

theorem plane_example :
    let a : Triple →ₗ[ℝ] ℝ := LinearMap.proj 0
    let b : Triple →ₗ[ℝ] ℝ := LinearMap.proj 2
    let U := LinearMap.ker a
    let V := LinearMap.ker b
    finrank ℝ U = 2 ∧ finrank ℝ V = 2 ∧ U ⊔ V = ⊤ ∧ finrank ℝ ↥(U ⊓ V) = 1 := by
  intro a b U V
  have dim (F : Triple →ₗ[ℝ] ℝ) (hf : Function.Surjective F) :
      finrank ℝ (LinearMap.ker F) = 2 := by
    have e := F.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hf] at e
    rw [finrank_top, Module.finrank_self, show finrank ℝ Triple = 3 by simp [Triple]] at e
    exact Nat.add_left_cancel (show 1 + finrank ℝ (LinearMap.ker F) = 1 + 2 from e)
  have ha : finrank ℝ U = 2 := dim a (fun x => ⟨fun _ => x, rfl⟩)
  have hb : finrank ℝ V = 2 := dim b (fun x => ⟨fun _ => x, rfl⟩)
  have hs : U ⊔ V = ⊤ := by
    apply top_unique
    intro x _
    apply Submodule.mem_sup.mpr
    refine ⟨![0, x 1, x 2], ?_, ![x 0, 0, 0], ?_, ?_⟩
    · exact LinearMap.mem_ker.mpr rfl
    · exact LinearMap.mem_ker.mpr rfl
    · funext i
      fin_cases i <;> simp
  refine ⟨ha, hb, hs, ?_⟩
  have e := Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [ha, hb, hs] at e
  rw [finrank_top, show finrank ℝ Triple = 3 by simp [Triple]] at e
  exact Nat.add_left_cancel (show 3 + finrank ℝ ↥(U ⊓ V) = 3 + 1 from e)

end AItoBit.Systems.Planes

/-!
## Selecting a worst input for a peak measurement

Proposition 2.7 on page 45. Pick a row with largest absolute sum.
For each column send one unit with the sign of the selected entry.
At a zero entry either choice costs the same. Every signal with peak
at most one has output bounded by that row sum, while this signal
reaches the bound. Thus the supremum is attained. If the input space
has zero coordinates the only input is zero and the same bound holds.
-/

namespace AItoBit.Systems.Peak
open Matrix
noncomputable section

variable {m n : ℕ}

def rowCost (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) := ∑ j, |A i j|

def signs (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) : Fin n → ℝ :=
  fun j => if A i j < 0 then -1 else 1

theorem signs_cost (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    ‖signs A i‖ ≤ 1 ∧ A.mulVec (signs A i) i = rowCost A i := by
  constructor
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    unfold signs
    split <;> simp
  · change (∑ j, A i j * signs A i j) = ∑ j, |A i j|
    apply Finset.sum_congr rfl
    intro j _
    change A i j * (if A i j < 0 then -1 else 1) = |A i j|
    split
    · next h => simp [abs_of_neg h]
    · next h => simp [abs_of_nonneg (le_of_not_gt h)]

theorem highest_output (A : Matrix (Fin m) (Fin n) ℝ) [NeZero m] :
    ∃ i, (∀ k, rowCost A k ≤ rowCost A i) ∧
      IsGreatest {r : ℝ | ∃ x, ‖x‖ ≤ 1 ∧ r = ‖A.mulVec x‖} (rowCost A i) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (rowCost A) Finset.univ_nonempty
  have hn : 0 ≤ rowCost A i := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have bound (x : Fin n → ℝ) (hx : ‖x‖ ≤ 1) : ‖A.mulVec x‖ ≤ rowCost A i := by
    apply (pi_norm_le_iff_of_nonneg hn).mpr
    intro k
    rw [Real.norm_eq_abs]
    refine le_trans ?_ (hi k (Finset.mem_univ _))
    apply le_trans (Finset.abs_sum_le_sum_abs (fun j => A k j * x j) Finset.univ)
    apply Finset.sum_le_sum
    intro j _
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (by
      simpa only [Real.norm_eq_abs] using (norm_le_pi_norm x j).trans hx)
  obtain ⟨hc, he⟩ := signs_cost A i
  have lb := norm_le_pi_norm (A.mulVec (signs A i)) i
  rw [he, Real.norm_eq_abs, abs_of_nonneg hn] at lb
  refine ⟨i, fun k => hi k (Finset.mem_univ _),
    ⟨signs A i, hc, le_antisymm lb (bound _ hc)⟩, ?_⟩
  rintro r ⟨x, hx, rfl⟩
  exact bound _ hx

theorem peak_sphere (A : Matrix (Fin m) (Fin n) ℝ) [NeZero m] [NeZero n] :
    ∃ i, (∀ k, rowCost A k ≤ rowCost A i) ∧
      IsGreatest {r : ℝ | ∃ x, ‖x‖ = 1 ∧ r = ‖A.mulVec x‖} (rowCost A i) := by
  obtain ⟨i, hi, _, bound⟩ := highest_output A
  obtain ⟨hc, he⟩ := signs_cost A i
  have hn : ‖signs A i‖ = 1 := by
    refine le_antisymm hc ?_
    have e : ‖signs A i 0‖ = 1 := by unfold signs; split <;> simp
    exact e.ge.trans (norm_le_pi_norm _ 0)
  have hlo := norm_le_pi_norm (A.mulVec (signs A i)) i
  have hpos : 0 ≤ rowCost A i := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [he, Real.norm_eq_abs, abs_of_nonneg hpos] at hlo
  refine ⟨i, hi, ⟨signs A i, hn, le_antisymm hlo (bound ⟨_, hc, rfl⟩)⟩, ?_⟩
  rintro r ⟨x, hx, rfl⟩
  exact bound ⟨x, hx.le, rfl⟩

end
end AItoBit.Systems.Peak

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
    rw [Matrix.one_fin_two]
    norm_num [shear, Matrix.mul_fin_two]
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
## Exact gains from a square remainder

Exercises 2.9b to 2.9c and 2.10b on page 48. A two-column matrix gives
three coefficients in its output energy. Call them a, b and d, using
twice b as the mixed coefficient. For a candidate squared gain L greater
than a, the eigenvalue equation is (L-a)(L-d) = b squared. Multiply the
gap between the proposed bound and the actual energy by L-a. It becomes
a single square. The vector with entries b and L-a makes the gap vanish.
This proves maximality and constructs a maximizing direction in one step.
-/

namespace AItoBit.Systems.Cost
open Matrix
open scoped Matrix
noncomputable section

abbrev PairMap := Matrix (Fin 2) (Fin 2) ℝ

def exactGain (A : PairMap) (r : ℝ) : Prop :=
  (∀ x, length2 (A.mulVec x) ≤ r * length2 x) ∧
  ∃ x, x ≠ 0 ∧ length2 (A.mulVec x) = r * length2 x

theorem two_channel (A : PairMap) (a b d L : ℝ) (hp : a < L) (hl : 0 ≤ L)
    (root : (L - a) * (L - d) = b ^ 2)
    (expand : ∀ x, energy (A.mulVec x) =
      a * x 0 ^ 2 + 2 * b * x 0 * x 1 + d * x 1 ^ 2) :
    exactGain A (Real.sqrt L) := by
  have gap (x : Fin 2 → ℝ) :
      (L - a) * (L * energy x - energy (A.mulVec x)) =
        ((L - a) * x 0 - b * x 1) ^ 2 := by
    rw [expand, energy, Fin.sum_univ_two]
    have h := congrArg (fun t : ℝ => t * x 1 ^ 2) root
    linarith only [h]
  constructor
  · intro x
    have h : 0 ≤ L * energy x - energy (A.mulVec x) := by
      apply (mul_nonneg_iff_of_pos_left (sub_pos.mpr hp)).mp
      rw [gap]
      exact sq_nonneg _
    rw [length2, length2, ← Real.sqrt_mul hl]
    exact Real.sqrt_le_sqrt (sub_nonneg.mp h)
  · let x : Fin 2 → ℝ := ![b, L - a]
    refine ⟨x, ?_, ?_⟩
    · intro he
      have hh : L - a = 0 := congrFun he 1
      linarith
    have g := gap x
    have z : (L - a) * x 0 - b * x 1 = 0 := by
      change (L - a) * b - b * (L - a) = 0
      ring
    rw [z, zero_pow (by decide : 2 ≠ 0)] at g
    have h := sub_eq_zero.mp ((mul_eq_zero.mp g).resolve_left (sub_pos.mpr hp).ne')
    rw [length2, length2, ← Real.sqrt_mul hl, h]

def mixer : PairMap := !![1, -2; 3, 4]

theorem mixer_energy : exactGain mixer (Real.sqrt (15 + 5 * Real.sqrt 5)) := by
  apply two_channel mixer 10 10 20 _ (by have := Real.sqrt_nonneg 5; linarith)
    (by positivity)
  · nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  · intro x
    norm_num [mixer, energy, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    <;> ring

/-!
For the same mixer, the column totals are four and six. The second
coordinate vector isolates the expensive column. The row totals are
three and seven. Both coefficients in the larger row are positive,
so two equal inputs attain seven in the peak norm.
-/

theorem mixer_total :
    (∀ x, total (mixer.mulVec x) ≤ 6 * total x) ∧
    total (![0, 1] : Fin 2 → ℝ) = 1 ∧ total (mixer.mulVec ![0, 1]) = 6 := by
  refine ⟨(total_gain _ _).mpr ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> norm_num [columnCost, mixer, Fin.sum_univ_two]
  · norm_num [total, Fin.sum_univ_two]
  · norm_num [total, mixer, Fin.sum_univ_two, Matrix.mulVec, dotProduct]

theorem mixer_peak :
    (∀ x, ‖mixer.mulVec x‖ ≤ 7 * ‖x‖) ∧
    ‖fun _ : Fin 2 => (1 : ℝ)‖ = 1 ∧ ‖mixer.mulVec (fun _ => 1)‖ = 7 := by
  have upper (x : Fin 2 → ℝ) : ‖mixer.mulVec x‖ ≤ 7 * ‖x‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
    intro i
    have h (j : Fin 2) : |x j| ≤ ‖x‖ := by simpa using norm_le_pi_norm x j
    obtain ⟨hl, hu⟩ := abs_le.mp (h 0)
    obtain ⟨kl, ku⟩ := abs_le.mp (h 1)
    rw [Real.norm_eq_abs]
    apply abs_le.mpr
    fin_cases i <;> norm_num [mixer, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      constructor <;> linarith
  refine ⟨upper, by simp, le_antisymm ?_ ?_⟩
  · simpa using upper (fun _ => 1)
  · have h := norm_le_pi_norm (mixer.mulVec (fun _ => 1)) 1
    rw [Real.norm_eq_abs] at h
    convert h using 1
    norm_num [mixer, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-!
Example 2.15 uses a triangular map. Its column energies are one and
thirteen and the cross term comes from an overlap of two. The larger
root is seven plus twice the square root of ten. Both columns together
have energy fourteen. The smaller root is positive, which explains the
strict gap in the Frobenius estimate.
-/

def triangularMap : PairMap := !![1, 2; 0, 3]

theorem triangular_gain :
    exactGain triangularMap (Real.sqrt (7 + 2 * Real.sqrt 10)) := by
  apply two_channel triangularMap 1 2 13 _ (by have := Real.sqrt_nonneg 10; linarith)
    (by positivity)
  · nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]
  · intro x
    norm_num [triangularMap, energy, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    <;> ring

theorem triangular_strict : mass triangularMap = 14 ∧
    Real.sqrt (7 + 2 * Real.sqrt 10) < Real.sqrt (mass triangularMap) := by
  have h : mass triangularMap = 14 := by
    norm_num [mass, triangularMap, Fin.sum_univ_two]
  refine ⟨h, ?_⟩
  rw [h]
  apply Real.sqrt_lt_sqrt (by positivity)
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]

end
end AItoBit.Systems.Cost

/-!
## A rectangular array in its own coordinates

Exercise 2.15, page 48. A sensor has r independent outputs. Split its
input space into a complement of the kernel followed by the kernel,
and split the output space into the image followed by a complement.
The first isomorphism theorem identifies the first input block with
the first output block. Choose the same coordinates on both copies of
the image. In these coordinates the map keeps the first r entries and
writes zero in all other output slots.

Writing the two blocks as a product makes the sizes explicit even when
one block is empty. The change of coordinates on the input side decodes
coordinates. The change on the output side encodes measurements. Reversing
either convention would put the wrong inverse in the matrix formula.
-/

namespace AItoBit.Systems.NormalForm
open Matrix Module
noncomputable section

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Rect (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

variable {m n r : ℕ}

theorem rank_coordinates (A : Rect m n) (hr : A.rank = r) :
    ∃ (U : (Vec r × Vec (n-r)) ≃ₗ[ℝ] Vec n)
      (V : Vec m ≃ₗ[ℝ] (Vec r × Vec (m-r))),
      ∀ x, V (A.mulVecLin (U x)) = (x.1, 0) := by
  let f := A.mulVecLin
  have hr' : finrank ℝ (LinearMap.range f) = r := hr
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker f)
  obtain ⟨D, hD⟩ := Submodule.exists_isCompl (LinearMap.range f)
  let c : C ≃ₗ[ℝ] LinearMap.range f :=
    ((LinearMap.ker f).quotientEquivOfIsCompl C hC).symm.trans f.quotKerEquivRange
  have hc (z : C) : (c z : Vec m) = f z := by
    exact f.quotKerEquivRange_apply_mk z
  let a := C.prodEquivOfIsCompl (LinearMap.ker f) hC.symm
  let b := (LinearMap.range f).prodEquivOfIsCompl D hD
  have hd : finrank ℝ D = m - r := by
    have e := b.finrank_eq
    rw [Module.finrank_prod, hr'] at e
    simp [Vec] at e
    omega
  have hk : finrank ℝ (LinearMap.ker f) = n - r := by
    have e := f.finrank_range_add_finrank_ker
    rw [hr'] at e
    simp [Vec] at e
    omega
  let v : LinearMap.range f ≃ₗ[ℝ] Vec r :=
    LinearEquiv.ofFinrankEq _ _ (by simp [Vec, hr'])
  let w : LinearMap.ker f ≃ₗ[ℝ] Vec (n-r) :=
    LinearEquiv.ofFinrankEq _ _ (by simp [Vec, hk])
  let t : D ≃ₗ[ℝ] Vec (m-r) :=
    LinearEquiv.ofFinrankEq _ _ (by simp [Vec, hd])
  refine ⟨(((v.symm.trans c.symm).prodCongr w.symm).trans a),
    b.symm.trans (v.prodCongr t), ?_⟩
  rintro ⟨y, z⟩
  have hf : f (a (c.symm (v.symm y), w.symm z)) = (v.symm y : Vec m) := by
    change f ((c.symm (v.symm y) : Vec n) + (w.symm z : Vec n)) = _
    rw [map_add, LinearMap.mem_ker.mp (w.symm z).property, add_zero, ← hc,
      c.apply_symm_apply]
  change (v.prodCongr t) (b.symm (f (a (c.symm (v.symm y), w.symm z)))) = (y, 0)
  rw [hf]
  have hb : b.symm (v.symm y : Vec m) = (v.symm y, 0) :=
    Submodule.prodEquivOfIsCompl_symm_apply_left _ _ hD _
  rw [hb, LinearEquiv.prodCongr_apply, v.apply_symm_apply, map_zero]

theorem unit_coordinates (e : Vec n ≃ₗ[ℝ] Vec n) :
    IsUnit (LinearMap.toMatrix' e.toLinearMap) := by
  have h : LinearMap.toMatrix' e.toLinearMap * LinearMap.toMatrix' e.symm.toLinearMap =
      (1 : Rect n n) := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix',
      Matrix.toLin'_one]
    exact LinearMap.ext e.apply_symm_apply
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse h)

/-!
## Comparing two sets of sensors

Once both arrays have the same normal form, use the decoder of the first
after the inverse decoder of the second. Feed its result through the first
array. Encode that output and undo the second output convention. This is
the second array on every vector. Conversely an invertible multiplier
on either side preserves the rank, so unequal ranks are conclusive.
-/

def equivalent (A B : Rect m n) : Prop :=
  ∃ (P : Rect m m) (Q : Rect n n), IsUnit P ∧ IsUnit Q ∧ P * A * Q = B

theorem same_rank_iff (A B : Rect m n) : equivalent A B ↔ A.rank = B.rank := by
  constructor
  · rintro ⟨P, Q, hp, hq, rfl⟩
    rw [Matrix.rank_mul_eq_left_of_isUnit_det Q _ (Q.isUnit_iff_isUnit_det.mp hq),
      Matrix.rank_mul_eq_right_of_isUnit_det P _ (P.isUnit_iff_isUnit_det.mp hp)]
  · intro h
    obtain ⟨ua, va, ha⟩ := rank_coordinates A h
    obtain ⟨ub, vb, hb⟩ := rank_coordinates B rfl
    let p := va.trans vb.symm
    let q := ub.symm.trans ua
    refine ⟨_, _, unit_coordinates p, unit_coordinates q, ?_⟩
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    rw [Matrix.toLin'_mul_apply, Matrix.toLin'_mul_apply, Matrix.toLin'_toMatrix',
      Matrix.toLin'_toMatrix']
    change vb.symm (va (A.mulVecLin (ua (ub.symm x)))) = B.mulVecLin x
    apply vb.injective
    rw [vb.apply_symm_apply, ha, ← hb (ub.symm x), ub.apply_symm_apply]

/-!
## A leading identity block, including rank zero

Truncate the input to r slots, then append zeros to get the output size.
The truncation has a right inverse and the padding has a left inverse.
The range is exactly the padded space. This supplies a fixed rectangular
representative of each class defined by the preceding calculation.
-/

def cut (h : r ≤ n) : Vec n →ₗ[ℝ] Vec r where
  toFun x i := x (Fin.castLE h i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pad (r m : ℕ) : Vec r →ₗ[ℝ] Vec m where
  toFun x i := if hi : i.val < r then x ⟨i.val, hi⟩ else 0
  map_add' x y := by
    funext i
    by_cases h : i.val < r <;> simp [h]
  map_smul' a x := by
    funext i
    by_cases h : i.val < r <;> simp [h]

theorem cut_pad (h : r ≤ n) (x : Vec r) : cut h (pad r n x) = x := by
  funext i
  simp [cut, pad, i.isLt]

def normal (m : ℕ) (h : r ≤ n) : Rect m n :=
  LinearMap.toMatrix' ((pad r m).comp (cut h))

theorem normal_entry (h : r ≤ n) (i : Fin m) (j : Fin n) :
    normal m h i j = if i.val < r ∧ i.val = j.val then 1 else 0 := by
  rw [normal, LinearMap.toMatrix'_apply, LinearMap.comp_apply]
  by_cases hi : i.val < r
  · simp [pad, cut, hi, Pi.single_apply, Fin.ext_iff]
  · simp [pad, hi]

theorem normal_rank (h : r ≤ n) (k : r ≤ m) : (normal m h).rank = r := by
  have inj : Function.Injective (pad r m) :=
    (show Function.LeftInverse (cut k) (pad r m) from cut_pad k).injective
  have sur : Function.Surjective (cut h) := fun x => ⟨pad r n x, cut_pad h x⟩
  have he : (normal m h).mulVecLin = (pad r m).comp (cut h) :=
    Matrix.toLin'_toMatrix' _
  rw [Matrix.rank, he, LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr sur), LinearMap.finrank_range_of_inj inj]
  simp [Vec]

theorem reduce_rectangular (A : Rect m n) : equivalent A (normal m A.rank_le_width) :=
  (same_rank_iff _ _).mpr (normal_rank _ A.rank_le_height).symm

/-!
## Independent instruments have additive ranks

The stacked output of two independent experiments splits into its upper
and lower parts. On the reachable outputs this split is injective, since
it reads every coordinate. It is surjective because two separate inputs
can be joined without changing either measurement. Taking dimensions of
this explicit isomorphism proves the rank formula.
-/

variable {p q : ℕ}

theorem separate_blocks (A : Rect m n) (B : Rect p q)
    (x : (Fin n ⊕ Fin q) → ℝ) :
    (Matrix.fromBlocks A 0 0 B).mulVecLin x =
      Sum.elim (A.mulVecLin (x ∘ Sum.inl)) (B.mulVecLin (x ∘ Sum.inr)) := by
  funext i
  cases i <;> simp [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

theorem block_rank (A : Rect m n) (B : Rect p q) :
    (Matrix.fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  let F := (Matrix.fromBlocks A 0 0 B).mulVecLin
  let splitOutput : LinearMap.range F →ₗ[ℝ]
      LinearMap.range A.mulVecLin × LinearMap.range B.mulVecLin :=
    { toFun := fun y =>
        (⟨y.val ∘ Sum.inl, by
          obtain ⟨x, hx⟩ := y.property
          exact ⟨x ∘ Sum.inl, by rw [← hx]; unfold F; rw [separate_blocks]; rfl⟩⟩,
         ⟨y.val ∘ Sum.inr, by
          obtain ⟨x, hx⟩ := y.property
          exact ⟨x ∘ Sum.inr, by rw [← hx]; unfold F; rw [separate_blocks]; rfl⟩⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have bij : Function.Bijective splitOutput := by
    constructor
    · intro y z h
      apply Subtype.ext
      funext i
      cases i with
      | inl j => exact congrArg (fun t => t.1.val j) h
      | inr j => exact congrArg (fun t => t.2.val j) h
    · rintro ⟨⟨y, x, rfl⟩, ⟨z, w, rfl⟩⟩
      refine ⟨⟨Sum.elim (A.mulVecLin x) (B.mulVecLin w), ?_⟩, rfl⟩
      exact ⟨Sum.elim x w, by unfold F; rw [separate_blocks]; rfl⟩
  have dim := (LinearEquiv.ofBijective splitOutput bij).finrank_eq
  rw [Module.finrank_prod] at dim
  exact dim

end
end AItoBit.Systems.NormalForm

/-!
## Moving an operator across a pairing

A reading companion to the results on printed pages 50 to 55. All inner products
here are real. To identify an adjoint, test a candidate against every pair of
vectors. This both constructs a uniqueness argument and explains why reversing
a chain of maps reverses the order of its adjoints.

The first result treats Definition 3.1 and Proposition 3.1 together. Mathlib
supplies the finite dimensional adjoint. The universal equation is the test
that rules out every other candidate.
-/

namespace AItoBit.Systems.LeastSquares

open scoped InnerProductSpace

section Geometry

variable {X Y Z : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

section Adjoint

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ Z]
variable (A : X →ₗ[ℝ] Y)

theorem one_adjoint :
    ∃! B : Y →ₗ[ℝ] X, ∀ y x, ⟪B y, x⟫_ℝ = ⟪y, A x⟫_ℝ :=
  ⟨A.adjoint, fun y x => A.adjoint_inner_left x y,
    fun B h => (LinearMap.eq_adjoint_iff B A).mpr h⟩

theorem adjoint_laws (B : X →ₗ[ℝ] Y) (C : Y →ₗ[ℝ] Z) (a : ℝ) :
    (A + B).adjoint = A.adjoint + B.adjoint ∧
    (a • A).adjoint = a • A.adjoint ∧
    (C.comp A).adjoint = A.adjoint.comp C.adjoint ∧
    A.adjoint.adjoint = A := by
  refine ⟨by rw [map_add], ?_, C.adjoint_comp A, A.adjoint_adjoint⟩
  symm
  apply (LinearMap.eq_adjoint_iff _ _).mpr
  intro y x
  rw [LinearMap.smul_apply, real_inner_smul_left, LinearMap.smul_apply,
      real_inner_smul_right, LinearMap.adjoint_inner_left]

theorem perpendicular_split (M : Submodule ℝ X) :
    M ⊓ Mᗮ = ⊥ ∧ IsCompl M Mᗮ ∧
    Module.finrank ℝ M + Module.finrank ℝ Mᗮ = Module.finrank ℝ X ∧ Mᗮᗮ = M :=
  ⟨M.inf_orthogonal_eq_bot, M.isCompl_orthogonal,
   M.finrank_add_finrank_orthogonal, M.orthogonal_orthogonal⟩

/-!
## What survives a Gram product

Theorem 3.1 and Corollary 3.1 on printed pages 55 to 58 compare four spaces.
The null space records the directions that the experiment cannot distinguish.
Its perpendicular complement consists precisely of the adjoint images. On the
output side, unseen residuals form the kernel of the adjoint.

The Gram product measures the squared length of the image. A vanishing image
is the only way this quadratic form can vanish. This observation also supplies
the geometric part of Exercise 3.8 on printed page 69.
-/

theorem gram_energy (x : X) :
    ⟪x, A.adjoint (A x)⟫_ℝ = ‖A x‖ ^ 2 := by
  rw [LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]

theorem gram_zero (x : X) :
    0 ≤ ⟪x, A.adjoint (A x)⟫_ℝ ∧ (⟪x, A.adjoint (A x)⟫_ℝ = 0 ↔ A x = 0) := by
  rw [LinearMap.adjoint_inner_right]
  exact ⟨real_inner_self_nonneg, inner_self_eq_zero⟩

theorem gram_symmetric :
    (A.comp A.adjoint).adjoint = A.comp A.adjoint ∧
    (A.adjoint.comp A).adjoint = A.adjoint.comp A := by
  simp only [LinearMap.adjoint_comp, LinearMap.adjoint_adjoint, and_self]

theorem fundamental_pairs :
    A.kerᗮ = A.adjoint.range ∧ A.rangeᗮ = A.adjoint.ker ∧
    IsCompl A.ker A.adjoint.range ∧ IsCompl A.adjoint.ker A.range := by
  refine ⟨A.orthogonal_ker, A.orthogonal_range, ?_, ?_⟩
  · rw [← A.orthogonal_ker]
    exact A.ker.isCompl_orthogonal
  · rw [← A.orthogonal_range]
    exact A.range.isCompl_orthogonal.symm

theorem gram_spaces :
    (A.comp A.adjoint).ker = A.adjoint.ker ∧
    (A.comp A.adjoint).range = A.range ∧
    (A.adjoint.comp A).ker = A.ker ∧
    (A.adjoint.comp A).range = A.adjoint.range :=
  ⟨A.ker_self_comp_adjoint, A.range_self_comp_adjoint,
   A.ker_adjoint_comp_self, A.range_adjoint_comp_self⟩

theorem rank_chain :
    Module.finrank ℝ A.adjoint.range = Module.finrank ℝ A.range ∧
    Module.finrank ℝ (A.comp A.adjoint).range = Module.finrank ℝ A.range ∧
    Module.finrank ℝ (A.adjoint.comp A).range = Module.finrank ℝ A.range ∧
    Module.finrank ℝ A.range + Module.finrank ℝ A.ker = Module.finrank ℝ X := by
  rw [A.range_self_comp_adjoint, A.range_adjoint_comp_self]
  exact ⟨A.finrank_range_adjoint, rfl, A.finrank_range_adjoint,
    A.finrank_range_add_finrank_ker⟩

theorem left_gram :
    Function.Bijective (A.adjoint.comp A) ↔ Function.Injective A := by
  have h := LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := A.adjoint.comp A) rfl
  constructor
  · exact fun hb => A.adjoint_comp_self_injective_iff.mp hb.1
  · intro hi
    have inj := A.adjoint_comp_self_injective_iff.mpr hi
    exact ⟨inj, h.mp inj⟩

theorem right_gram :
    Function.Bijective (A.comp A.adjoint) ↔ Function.Surjective A := by
  have h := LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := A.comp A.adjoint) rfl
  have e : Function.Surjective (A.comp A.adjoint) ↔ Function.Surjective A := by
    rw [← LinearMap.range_eq_top, ← LinearMap.range_eq_top, A.range_self_comp_adjoint]
  exact ⟨fun hb => e.mp hb.2, fun hs => ⟨h.mpr (e.mpr hs), e.mpr hs⟩⟩

end Adjoint

/-!
## The cost of missing the foot of the perpendicular

Theorem 3.3 on printed pages 61 and 62 needs only the target subspace to be
finite dimensional. The ambient space may be much larger. The cost difference
is exactly the squared length of the displacement inside that subspace.
The strict comparison below establishes uniqueness, including the case of the
zero subspace. The last identity gives the coordinates in an orthonormal basis.
-/

variable (M : Submodule ℝ X) [FiniteDimensional ℝ M]

theorem projection_test (x p : X) (hp : p ∈ M) :
    M.starProjection x = p ↔ x - p ∈ Mᗮ := by
  constructor
  · intro e
    rw [← e]
    exact Submodule.sub_starProjection_mem_orthogonal x
  · exact Submodule.eq_starProjection_of_mem_orthogonal hp

theorem projection_gap (x z : X) (hz : z ∈ M) :
    ‖x - z‖ ^ 2 =
      ‖x - M.starProjection x‖ ^ 2 + ‖M.starProjection x - z‖ ^ 2 := by
  have hp := M.sub_mem (M.starProjection_apply_mem x) hz
  have h : ⟪x - M.starProjection x, M.starProjection x - z⟫_ℝ = 0 :=
    Submodule.starProjection_inner_eq_zero x _ hp
  simpa only [sub_add_sub_cancel, pow_two] using
    norm_add_sq_eq_norm_sq_add_norm_sq_real h

theorem projection_strict (x z : X) (hz : z ∈ M) (hne : M.starProjection x ≠ z) :
    ‖x - M.starProjection x‖ ^ 2 < ‖x - z‖ ^ 2 := by
  rw [projection_gap M x z hz]
  exact lt_add_of_pos_right _ (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2)

theorem unique_projection (x : X) :
    ∃! p : X, p ∈ M ∧ ∀ z ∈ M, ‖x - p‖ ≤ ‖x - z‖ := by
  refine ⟨M.starProjection x, ⟨M.starProjection_apply_mem x, ?_⟩, ?_⟩
  · intro z hz
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [projection_gap M x z hz]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · rintro p ⟨hp, h⟩
    by_contra hn
    have e := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (h _ (M.starProjection_apply_mem x))
    exact (not_lt_of_ge e) (projection_strict M x p hp (Ne.symm hn))

theorem basis_projection {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ M) (x : X) :
    M.orthogonalProjectionOnto x = ∑ i, ⟪(b i : X), x⟫_ℝ • b i :=
  b.orthogonalProjectionOnto_apply_eq_sum x

/-!
## Recovering an exact target with the least effort

For Theorem 3.2 on printed pages 58 and 59, turn the bijective output Gram
map into an equivalence. Its inverse is defined everywhere. Pull the resulting
vector back by the adjoint to obtain the desired state.

Exercise 3.9 on printed page 69 asks for the entire solution set. Every feasible
state differs from the preferred state by a kernel vector. Projecting it onto
the range of the adjoint removes that difference. This proves that just one
feasible state lies in the adjoint range.
-/

section Solvers

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] (A : X →ₗ[ℝ] Y)

noncomputable def recovery (h : Function.Surjective A) (y : Y) : X :=
  A.adjoint ((LinearEquiv.ofBijective (A.comp A.adjoint)
    ((right_gram A).mpr h)).symm y)

theorem recovery_exact (h : Function.Surjective A) (y : Y) :
    A (recovery A h y) = y :=
  (LinearEquiv.ofBijective (A.comp A.adjoint) ((right_gram A).mpr h)).apply_symm_apply y

theorem ex39_fibre (h : Function.Surjective A) (y : Y) (x : X) :
    A x = y ↔ x - recovery A h y ∈ A.ker := by
  rw [LinearMap.mem_ker, map_sub, recovery_exact, sub_eq_zero]

theorem ex39_projection (h : Function.Surjective A) (y : Y) (x : X) (hx : A x = y) :
    A.adjoint.range.starProjection x = recovery A h y := by
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact ⟨(LinearEquiv.ofBijective (A.comp A.adjoint) ((right_gram A).mpr h)).symm y, rfl⟩
  · rw [← A.orthogonal_ker, Submodule.orthogonal_orthogonal]
    exact (ex39_fibre A h y x).mp hx

theorem ex39_only (h : Function.Surjective A) (y : Y) (x : X) (hx : A x = y)
    (hr : x ∈ A.adjoint.range) : x = recovery A h y := by
  exact ((Submodule.starProjection_eq_self_iff.mpr hr).symm).trans
    (ex39_projection A h y x hx)

theorem recovery_strict (h : Function.Surjective A) (y : Y) (x : X) (hx : A x = y)
    (hne : x ≠ recovery A h y) : ‖recovery A h y‖ < ‖x‖ := by
  have hn := (ex39_fibre A h y x).mp hx
  have hr : recovery A h y ∈ A.kerᗮ := by
    rw [A.orthogonal_ker]
    exact ⟨(LinearEquiv.ofBijective (A.comp A.adjoint) ((right_gram A).mpr h)).symm y, rfl⟩
  have ho := Submodule.inner_left_of_mem_orthogonal hn hr
  have gap : ‖x‖ ^ 2 = ‖recovery A h y‖ ^ 2 + ‖x - recovery A h y‖ ^ 2 := by
    simpa only [pow_two, add_sub_cancel] using
      norm_add_sq_eq_norm_sq_add_norm_sq_real ho
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [gap]
  exact lt_add_of_pos_right _ (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2)

/-!
## Fitting an unattainable observation

Theorem 3.4 on printed page 62 uses the input Gram map instead. Applying
the adjoint to the residual gives zero by the inverse equation. The fitted
observation is consequently the orthogonal projection. Two distinct
parameters give distinct fitted observations by injectivity. This last step
is precisely where parameter uniqueness enters the argument.
-/

noncomputable def fit (h : Function.Injective A) (y : Y) : X :=
  (LinearEquiv.ofBijective (A.adjoint.comp A)
    ((left_gram A).mpr h)).symm (A.adjoint y)

theorem fit_normal (h : Function.Injective A) (y : Y) :
    A.adjoint (A (fit A h y)) = A.adjoint y :=
  (LinearEquiv.ofBijective (A.adjoint.comp A)
    ((left_gram A).mpr h)).apply_symm_apply (A.adjoint y)

theorem fit_residual (h : Function.Injective A) (y : Y) :
    y - A (fit A h y) ∈ A.rangeᗮ := by
  rw [A.orthogonal_range, LinearMap.mem_ker, map_sub, fit_normal, sub_self]

theorem fit_projection (h : Function.Injective A) (y : Y) :
    A.range.starProjection y = A (fit A h y) :=
  Submodule.eq_starProjection_of_mem_orthogonal ⟨fit A h y, rfl⟩ (fit_residual A h y)

theorem fit_strict (h : Function.Injective A) (y : Y) (x : X) (hne : x ≠ fit A h y) :
    ‖y - A (fit A h y)‖ ^ 2 < ‖y - A x‖ ^ 2 := by
  rw [← fit_projection A h y]
  refine projection_strict A.range y (A x) ⟨x, rfl⟩ ?_
  rw [fit_projection A h y]
  exact fun e => hne (h e.symm)

end Solvers
end Geometry

/-!
## A fitted line and its residual

Exercise 3.5 on printed page 69. The residual must have zero sum and zero
first moment. Thus four times the intercept plus twice the slope equals
eight. Twice the intercept plus six times the slope equals eleven.
Eliminating the intercept gives slope seven fifths and intercept thirteen
tenths. Completing the square gives an independent certificate of optimality.
-/

noncomputable def lineCost (a b : ℝ) :=
  (0 - (a - b))^2 + (1 - a)^2 + (3 - (a+b))^2 + (4 - (a+2*b))^2

theorem ex35_gap (a b : ℝ) :
    lineCost a b = 1/5 + (2*(a - 13/10) + (b - 7/5))^2 + 5*(b - 7/5)^2 := by
  unfold lineCost
  ring

theorem ex35_optimum (a b : ℝ) :
    lineCost a b ≤ 1/5 ↔ a = 13/10 ∧ b = 7/5 := by
  rw [ex35_gap]
  constructor
  · intro h
    have e : (b - 7/5)^2 = 0 := by
      linarith [sq_nonneg (2*(a - 13/10) + (b - 7/5)), sq_nonneg (b - 7/5)]
    have hb : b = 7/5 := sub_eq_zero.mp (sq_eq_zero_iff.mp e)
    have d : (2*(a - 13/10) + (b - 7/5))^2 = 0 := by
      linarith [sq_nonneg (2*(a - 13/10) + (b - 7/5))]
    exact ⟨by linarith [sq_eq_zero_iff.mp d], hb⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

theorem ex35_residual :
    let a : ℝ := 13/10
    let b : ℝ := 7/5
    let r := 0 - (a - b)
    let s := 1 - a
    let t := 3 - (a+b)
    let u := 4 - (a+2*b)
    (r, s, t, u) = (1/10, -3/10, 3/10, -1/10) ∧
    r+s+t+u = 0 ∧ -r+t+2*u = 0 ∧
    Real.sqrt (r^2+s^2+t^2+u^2) = Real.sqrt (1/5) := by
  norm_num

/-!
## A weighted observation and a three step cart

Exercise 3.11 part b on printed page 69 gives the second reading three times
the weight of the first. Its weighted average lies three quarters of the way
from the first reading to the second. The gap vanishes only at that average.

In Exercise 3.12 part c on printed page 70, list the controls in chronological
order. Accelerating on the first step contributes twice to final position,
accelerating on the second contributes once, and accelerating on the third
contributes only to velocity. The two terminal equations leave one free
variable. Eliminating the other two reduces the energy to a single square.
The reversed control stack thus starts with negative one half and ends with
positive one half.
-/

theorem ex311_weighted (x : ℝ) :
    (1-x)^2 + 3*(3-x)^2 = 3 + 4*(x-5/2)^2 := by ring

theorem ex311_optimum (x : ℝ) :
    (1-x)^2 + 3*(3-x)^2 ≤ 3 ↔ x = 5/2 := by
  rw [ex311_weighted]
  constructor
  · intro h
    have e : (x-5/2)^2 = 0 := by linarith [sq_nonneg (x-5/2)]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp e)
  · rintro rfl
    norm_num

theorem ex312_energy (a b c : ℝ) (hp : 2*a+b = 1) (hv : a+b+c = 0) :
    a^2+b^2+c^2 = 1/2 + 6*(a-1/2)^2 := by
  have hb : b = 1-2*a := by linarith
  have hc : c = a-1 := by linarith
  rw [hb, hc]
  ring

theorem ex312_target :
    let a : ℝ := 1/2
    let b : ℝ := 0
    let c : ℝ := -1/2
    (2*a+b, a+b+c) = (1, 0) ∧ a^2+b^2+c^2 = 1/2 := by
  norm_num

theorem ex312_unique (a b c : ℝ) (hp : 2*a+b = 1) (hv : a+b+c = 0)
    (he : a^2+b^2+c^2 ≤ 1/2) : a = 1/2 ∧ b = 0 ∧ c = -1/2 := by
  rw [ex312_energy a b c hp hv] at he
  have e : (a-1/2)^2 = 0 := by linarith [sq_nonneg (a-1/2)]
  have ha := sq_eq_zero_iff.mp e
  constructor
  · linarith
  constructor <;> linarith

end AItoBit.Systems.LeastSquares

namespace AItoBit.Systems.AdjointExamples

/-!
## 3.1 A change of metric

Exercise 3.1 on page 69. The weighted square length is the sum of the squares of the
two coordinates and their sum. This proves positivity and explains why the weight
cannot be dropped when computing the adjoint.

The coefficients of the input coordinates on the two sides of the adjoint identity
must agree. Solving those two equations gives the fractions below. Both pairings vanish
at the prescribed test vectors. The general identity checks every other pair as well.
-/

noncomputable def ch3_weight (x y : ℝ × ℝ) : ℝ :=
  x.1 * (2 * y.1 + y.2) + x.2 * (y.1 + 2 * y.2)

noncomputable def ch3_dot (x y : ℝ × ℝ) : ℝ :=
  x.1 * y.1 + x.2 * y.2

noncomputable def ch3_map (a b c d : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (a * x.1 + b * x.2, c * x.1 + d * x.2)

theorem ch3_symm (x y : ℝ × ℝ) : ch3_weight x y = ch3_weight y x := by
  unfold ch3_weight
  ring

theorem ch3_linear (a b : ℝ) (x y z : ℝ × ℝ) :
    ch3_weight (a • x + b • y) z = a * ch3_weight x z + b * ch3_weight y z := by
  simp [ch3_weight] <;> ring

theorem ch3_pos (x : ℝ × ℝ) : 0 ≤ ch3_weight x x ∧ (ch3_weight x x = 0 ↔ x = 0) := by
  have e : ch3_weight x x = x.1 ^ 2 + x.2 ^ 2 + (x.1 + x.2) ^ 2 := by
    unfold ch3_weight
    ring
  rw [e]
  have h := sq_nonneg (x.1 + x.2)
  have h₁ := sq_nonneg x.1
  have h₂ := sq_nonneg x.2
  refine ⟨by linarith, ?_, ?_⟩
  · intro hz
    apply Prod.ext
    · exact sq_eq_zero_iff.mp (by linarith : x.1 ^ 2 = 0)
    · exact sq_eq_zero_iff.mp (by linarith : x.2 ^ 2 = 0)
  · rintro rfl
    simp

noncomputable def ch3_adjoint (y : ℝ × ℝ) : ℝ × ℝ :=
  ((y.1 - 2 * y.2) / 3, (y.1 + 4 * y.2) / 3)

theorem ch3_adjoint_identity (x y : ℝ × ℝ) :
    ch3_dot (ch3_map 1 1 0 2 x) y = ch3_weight x (ch3_adjoint y) := by
  simp [ch3_dot, ch3_map, ch3_weight, ch3_adjoint] <;> ring

theorem ch3_probe :
    ch3_dot (ch3_map 1 1 0 2 (1, 0)) (0, 1) = 0 ∧
    ch3_weight (1, 0) (ch3_adjoint (0, 1)) = 0 := by
  norm_num [ch3_dot, ch3_map, ch3_weight, ch3_adjoint]

/-!
## When does the transpose work

For the last part of Exercise 3.1, the transpose would have to take values fixed by
the weight. Every fixed vector lies on the line where its coordinates sum to zero.
Thus the two entries of each row of the original matrix must sum to zero.
-/

theorem ch3_transpose_test (a b c d : ℝ) :
    (∀ x y, ch3_dot (ch3_map a b c d x) y = ch3_weight x (ch3_map a c b d y)) ↔
      a + b = 0 ∧ c + d = 0 := by
  constructor
  · intro h
    have h₁ := h (1, 0) (1, 0)
    have h₂ := h (1, 0) (0, 1)
    simp [ch3_dot, ch3_map, ch3_weight] at h₁ h₂
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨ha, hc⟩ x y
    rw [show b = -a by linarith, show d = -c by linarith]
    simp [ch3_dot, ch3_map, ch3_weight] <;> ring

/-!
## 3.3 The four subspaces

Exercise 3.3 on page 69. The smaller Gram matrix has determinant five. Therefore
both Gram matrices and the original matrix have rank two. Rank and nullity then
give the dimension sums of two plus zero and two plus one.
-/

open Matrix

noncomputable def ch3_A : Matrix (Fin 3) (Fin 2) ℝ := !![1, 2; 2, 4; 0, 1]

theorem ch3_small_gram : ch3_Aᵀ * ch3_A = !![5, 10; 10, 21] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [ch3_A, Matrix.mul_apply, Fin.sum_univ_succ]

theorem ch3_large_gram : ch3_A * ch3_Aᵀ = !![5, 10, 2; 10, 20, 4; 2, 4, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [ch3_A, Matrix.mul_apply, Fin.sum_univ_succ]

theorem ch3_rank : ch3_A.rank = 2 := by
  have hd : (ch3_Aᵀ * ch3_A).det ≠ 0 := by
    rw [ch3_small_gram, Matrix.det_fin_two_of]
    norm_num
  rw [← Matrix.rank_transpose_mul_self ch3_A, Matrix.rank_of_det_ne_zero hd,
    Fintype.card_fin]

theorem ch3_gram_ranks :
    (ch3_Aᵀ * ch3_A).rank = 2 ∧ (ch3_A * ch3_Aᵀ).rank = 2 := by
  rw [Matrix.rank_transpose_mul_self, Matrix.rank_self_mul_transpose, ch3_rank]
  exact ⟨rfl, rfl⟩

theorem ch3_dimensions :
    ch3_Aᵀ.rank = 2 ∧ Module.finrank ℝ (LinearMap.ker ch3_A.mulVecLin) = 0 ∧
    Module.finrank ℝ (LinearMap.ker ch3_Aᵀ.mulVecLin) = 1 := by
  have h := ch3_A.mulVecLin.finrank_range_add_finrank_ker
  have k := ch3_Aᵀ.mulVecLin.finrank_range_add_finrank_ker
  change ch3_A.rank + _ = _ at h
  change ch3_Aᵀ.rank + _ = _ at k
  rw [ch3_rank, Module.finrank_pi, Fintype.card_fin] at h
  rw [Matrix.rank_transpose, ch3_rank, Module.finrank_pi, Fintype.card_fin] at k
  rw [Matrix.rank_transpose, ch3_rank]
  omega

/-!
## Reading off bases

The kernel has the empty basis. The row space is the full plane with the two
standard coordinate vectors as basis. For the column space, use the vectors
with coordinates one, two, zero and zero, zero, one. The first and third entries
recover their coefficients. For the left kernel a single vector with coordinates
negative two, one, zero suffices. Its coefficient is the second entry.
-/

theorem ch3_kernel (v : Fin 2 → ℝ) : ch3_A.mulVec v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have h₀ := congrFun h 0
    have h₂ := congrFun h 2
    simp [ch3_A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h₀ h₂
    funext i
    fin_cases i <;> simp <;> linarith
  · rintro rfl
    simp

theorem ch3_rows : Function.Surjective ch3_Aᵀ.mulVec := by
  apply Matrix.mulVec_surjective_iff_rank_eq_card.mpr
  rw [Matrix.rank_transpose, ch3_rank, Fintype.card_fin]

theorem ch3_columns (v : Fin 3 → ℝ) :
    (∃ u, ch3_A.mulVec u = v) ↔
      v = v 0 • ![(1 : ℝ), 2, 0] + v 2 • ![(0 : ℝ), 0, 1] := by
  constructor
  · rintro ⟨u, rfl⟩
    funext i
    fin_cases i <;> simp [ch3_A, Matrix.mulVec, Matrix.vec2_dotProduct] <;> ring
  · intro h
    refine ⟨![v 0 - 2 * v 2, v 2], ?_⟩
    have h₁ := congrFun h 1
    simp at h₁
    funext i
    fin_cases i <;> simp [ch3_A, Matrix.mulVec, Matrix.vec2_dotProduct] <;> linarith

theorem ch3_left_kernel (v : Fin 3 → ℝ) :
    ch3_Aᵀ.mulVec v = 0 ↔ v = v 1 • ![(-2 : ℝ), 1, 0] := by
  constructor
  · intro h
    have h₀ := congrFun h 0
    have h₁ := congrFun h 1
    simp [ch3_A, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h₀ h₁
    funext i
    fin_cases i <;> simp <;> linarith
  · intro h
    have h₀ := congrFun h 0
    have h₂ := congrFun h 2
    simp at h₀ h₂
    funext i
    fin_cases i <;> simp [ch3_A, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> linarith

theorem ch3_basis_coordinates (a b c : ℝ) :
    let v : Fin 3 → ℝ := a • ![(1 : ℝ), 2, 0] + b • ![(0 : ℝ), 0, 1]
    let w : Fin 3 → ℝ := c • ![(-2 : ℝ), 1, 0]
    v 0 = a ∧ v 2 = b ∧ w 1 = c := by
  simp

theorem ch3_kernel_perp (v : Fin 2 → ℝ) :
    (∀ u, ch3_A.mulVec u = 0 → dotProduct u v = 0) ↔ ∃ z, ch3_Aᵀ.mulVec z = v := by
  constructor
  · intro _
    exact ch3_rows v
  · intro _ u hu
    rw [(ch3_kernel u).mp hu]
    simp

theorem ch3_range_perp (v : Fin 3 → ℝ) :
    (∀ u, dotProduct v (ch3_A.mulVec u) = 0) ↔ ch3_Aᵀ.mulVec v = 0 := by
  constructor
  · intro h
    have h₀ := h ![1, 0]
    have h₁ := h ![0, 1]
    simp [Matrix.vec3_dotProduct, ch3_A, Matrix.mulVec, Matrix.vec2_dotProduct] at h₀ h₁
    funext i
    fin_cases i <;> simp [ch3_A, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> linarith
  · intro h u
    rw [← Matrix.dotProduct_transpose_mulVec, h]
    simp

/-!
## 3.4 A nearest point on a plane

Exercise 3.4 on page 69. Choose the last two coordinates freely and recover the
first from the constraint. The point one third, two thirds, two thirds has length
one. The difference in squared lengths equals the squared distance to this point.
Consequently any change in either free coordinate increases the length.
-/

theorem ch3_plane (x y z : ℝ) :
    x + 2 * y + 2 * z = 3 ↔ x = 3 - 2 * y - 2 * z := by
  constructor <;> intro h <;> linarith

theorem ch3_unit_solution :
    (1 / 3 : ℝ) + 2 * (2 / 3) + 2 * (2 / 3) = 3 ∧
    Real.sqrt ((1 / 3) ^ 2 + (2 / 3) ^ 2 + (2 / 3) ^ 2) = 1 := by
  norm_num [Real.sqrt_one]

theorem ch3_plane_gap (x y z : ℝ) (h : x + 2 * y + 2 * z = 3) :
    x ^ 2 + y ^ 2 + z ^ 2 = 1 + (x - 1 / 3) ^ 2 + (y - 2 / 3) ^ 2 + (z - 2 / 3) ^ 2 := by
  rw [(ch3_plane x y z).mp h]
  ring

theorem ch3_plane_minimum (x y z : ℝ) (h : x + 2 * y + 2 * z = 3) :
    1 ≤ x ^ 2 + y ^ 2 + z ^ 2 ∧
      (x ^ 2 + y ^ 2 + z ^ 2 = 1 ↔ x = 1 / 3 ∧ y = 2 / 3 ∧ z = 2 / 3) := by
  have he := ch3_plane_gap x y z h
  have hx := sq_nonneg (x - 1 / 3)
  have hy := sq_nonneg (y - 2 / 3)
  have hz := sq_nonneg (z - 2 / 3)
  refine ⟨by linarith, ?_, ?_⟩
  · intro hm
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith : (x - 1 / 3) ^ 2 = 0)),
      sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith : (y - 2 / 3) ^ 2 = 0)),
      sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith : (z - 2 / 3) ^ 2 = 0))⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

/-!
## Projection along the normal

Part c of Exercise 3.4 holds in every real inner product space, including Euclidean
space in any finite dimension. Move from the origin along the normal until reaching
the required level. Every feasible displacement from this point is orthogonal to
the normal. The Pythagorean identity therefore proves minimality and uniqueness.
-/

open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def ch3_nearest (a : E) (y : ℝ) : E :=
  (y / ‖a‖ ^ 2) • a

theorem ch3_feasible {a : E} (ha : a ≠ 0) (y : ℝ) :
    ⟪a, ch3_nearest a y⟫_ℝ = y := by
  unfold ch3_nearest
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr ha))]

theorem ch3_normal {a x : E} {y : ℝ} (ha : a ≠ 0) (hx : ⟪a, x⟫_ℝ = y) :
    ⟪ch3_nearest a y, x - ch3_nearest a y⟫_ℝ = 0 := by
  have h : ⟪a, x - ch3_nearest a y⟫_ℝ = 0 := by
    rw [inner_sub_right, hx, ch3_feasible ha y, sub_self]
  unfold ch3_nearest at h ⊢
  rw [real_inner_smul_left, h, mul_zero]

theorem ch3_gap {a x : E} {y : ℝ} (ha : a ≠ 0) (hx : ⟪a, x⟫_ℝ = y) :
    ‖x‖ ^ 2 = ‖ch3_nearest a y‖ ^ 2 + ‖x - ch3_nearest a y‖ ^ 2 := by
  have h := norm_add_sq_real (ch3_nearest a y) (x - ch3_nearest a y)
  rw [show ch3_nearest a y + (x - ch3_nearest a y) = x by rw [add_comm, sub_add_cancel],
    ch3_normal ha hx, mul_zero, add_zero] at h
  exact h

theorem ch3_unique_minimum {a x : E} {y : ℝ} (ha : a ≠ 0) (hx : ⟪a, x⟫_ℝ = y) :
    ‖ch3_nearest a y‖ ≤ ‖x‖ ∧ (‖x‖ = ‖ch3_nearest a y‖ ↔ x = ch3_nearest a y) := by
  have he := ch3_gap ha hx
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [norm_nonneg x, norm_nonneg (ch3_nearest a y), sq_nonneg ‖x - ch3_nearest a y‖]
  · intro h
    rw [h] at he
    have hz : ‖x - ch3_nearest a y‖ ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))
  · intro h
    rw [h]

end AItoBit.Systems.AdjointExamples

/-!
## A cubic observed through two coordinates

Exercise 3.6 on printed page 69. The residual after subtracting a line
should be invisible to the two tests given by a constant and by time.
Integrating the residual against an arbitrary line performs both tests
in a single calculation. We will also use this integration rule to
measure the cost of a candidate and compare it to every competing line.

The square of a cubic with no quadratic term needs the sixth moment but
never the fifth. We integrate exactly the six monomials that occur.
-/

namespace AItoBit.Systems.Approximation

theorem ch36_moments (a b c d e g : ℝ) :
    (∫ t in (0 : ℝ)..1, a + b*t + c*t^2 + d*t^3 + e*t^4 + g*t^6) =
    a + b/2 + c/3 + d/4 + e/5 + g/7 := by
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
      intervalIntegral.integral_add, intervalIntegral.integral_add,
      intervalIntegral.integral_add]
  · rw [intervalIntegral.integral_const_mul b (fun t : ℝ => t), integral_id]
    simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      smul_eq_mul, integral_pow]
    norm_num <;> ring
  all_goals apply Continuous.intervalIntegrable <;> fun_prop

theorem ch36_test (a b u v : ℝ) :
    (∫ t in (0 : ℝ)..1, (t^3 - (a+b*t))*(u+v*t)) =
      u*(1/4 - a - b/2) + v*(1/5 - a/2 - b/3) := by
  have E : (fun t : ℝ => (t^3 - (a+b*t))*(u+v*t)) =
      (fun t => -a*u + (-(a*v+b*u))*t + (-b*v)*t^2 + u*t^3 + v*t^4 + 0*t^6) := by
    funext t
    ring
  rw [E, ch36_moments]
  ring

theorem ch36_normal (a b : ℝ) :
    (∀ u v : ℝ, (∫ t in (0 : ℝ)..1, (t^3 - (a+b*t))*(u+v*t)) = 0) ↔
    a = -1/5 ∧ b = 9/10 := by
  constructor
  · intro h
    have e0 := h 1 0
    have e1 := h 0 1
    rw [ch36_test] at e0 e1
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩ u v
    rw [ch36_test]
    ring

/-!
## Centering the clock

The constant already has unit norm. Time has mean one half, so subtract
one half and multiply the result by twice the square root of three.
The orthonormal directions now have coefficient pairs consisting of one
and zero, and of minus the square root of three and twice its opposite.
The cubic has coordinates one quarter and three twentieths times the
square root of three. Recombining them reproduces the normal equation fit.
-/

theorem ch36_pair (a b u v : ℝ) :
    (∫ t in (0 : ℝ)..1, (a+b*t)*(u+v*t)) = a*u + (a*v+b*u)/2 + b*v/3 := by
  have E : (fun t : ℝ => (a+b*t)*(u+v*t)) =
      (fun t => a*u + (a*v+b*u)*t + (b*v)*t^2 + 0*t^3 + 0*t^4 + 0*t^6) := by
    funext t
    ring
  rw [E, ch36_moments]
  ring

theorem ch36_center (t : ℝ) : -√3 + 2*√3*t = 2*√3*(t-1/2) := by
  ring

theorem ch36_orthogonal :
    (∫ t in (0 : ℝ)..1, (1+0*t)*(1+0*t)) = 1 ∧
    (∫ t in (0 : ℝ)..1, (1+0*t)*(0+1*t)) = 1/2 ∧
    (∫ t in (0 : ℝ)..1, (1+0*t)*(-√3+2*√3*t)) = 0 ∧
    (∫ t in (0 : ℝ)..1, (-√3+2*√3*t)*(-√3+2*√3*t)) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [ch36_pair] <;> ring_nf <;>
    norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

theorem ch36_cubic (u v : ℝ) :
    (∫ t in (0 : ℝ)..1, t^3*(u+v*t)) = u/4 + v/5 := by
  have h := ch36_test 0 0 u v
  simp only [zero_mul, add_zero, sub_zero, zero_div] at h
  rw [h]
  ring

theorem ch36_coordinates :
    (∫ t in (0 : ℝ)..1, t^3*(1+0*t)) = 1/4 ∧
    (∫ t in (0 : ℝ)..1, t^3*(-√3+2*√3*t)) = 3*√3/20 := by
  constructor <;> rw [ch36_cubic] <;> ring

theorem ch36_agreement (t : ℝ) :
    1/4 + (3*√3/20)*(-√3+2*√3*t) = -1/5 + 9/10*t := by
  ring_nf
  norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] <;> ring

/-!
## The error paid for moving away from the best line

The two nonnegative penalties measure a change in mean and a change in
slope. They vanish together only at the best fit. The remaining constant,
nine divided by seven hundred, is the squared distance.
-/

noncomputable def ch36_loss (a b : ℝ) :=
  ∫ t in (0 : ℝ)..1, (t^3 - (a+b*t))^2

theorem ch36_decomposition (a b : ℝ) :
    ch36_loss a b = 9/700 + (a+1/5+(b-9/10)/2)^2 + (b-9/10)^2/12 := by
  have E : (fun t : ℝ => (t^3 - (a+b*t))^2) =
      (fun t => a^2 + (2*a*b)*t + b^2*t^2 + (-2*a)*t^3 + (-2*b)*t^4 + 1*t^6) := by
    funext t
    ring
  unfold ch36_loss
  rw [E, ch36_moments]
  ring

theorem ch36_distance : ch36_loss (-1/5) (9/10) = 9/700 := by
  rw [ch36_decomposition]
  norm_num

theorem ch36_unique (a b : ℝ) :
    ch36_loss a b ≤ 9/700 ↔ a = -1/5 ∧ b = 9/10 := by
  constructor
  · intro h
    rw [ch36_decomposition] at h
    have h1 := sq_nonneg (a+1/5+(b-9/10)/2)
    have h2 := sq_nonneg (b-9/10)
    have e1 : (a+1/5+(b-9/10)/2)^2 = 0 := by linarith
    have e2 : (b-9/10)^2 = 0 := by linarith
    have e := sq_eq_zero_iff.mp e1
    have f := sq_eq_zero_iff.mp e2
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    exact ch36_distance.le

/-!
## Reverse the order of the operations

Exercise 3.7 on printed page 69. In real Euclidean coordinates the adjoint
is transpose. For the composition test take the second matrix after the
first, then run the test in the opposite order as well. This distinction
matters because the two products are different. Each equality below also
gives the numerical matrix, so a wrong order can be detected entry by entry.
-/

open Matrix

noncomputable def ch37_A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 0, 1]
noncomputable def ch37_B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 1]

theorem ch37_sum :
    (ch37_A + ch37_B)ᵀ = ch37_Aᵀ + ch37_Bᵀ ∧
    (ch37_A + ch37_B)ᵀ = !![1, 1; 3, 2] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> norm_num [ch37_A, ch37_B]

theorem ch37_scale :
    ((3 : ℝ) • ch37_A)ᵀ = (3 : ℝ) • ch37_Aᵀ ∧
    ((3 : ℝ) • ch37_A)ᵀ = !![3, 0; 6, 3] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> norm_num [ch37_A]

theorem ch37_product :
    (ch37_B * ch37_A)ᵀ = ch37_Aᵀ * ch37_Bᵀ ∧
    (ch37_B * ch37_A)ᵀ = !![0, 1; 1, 3] ∧
    (ch37_A * ch37_B)ᵀ = ch37_Bᵀ * ch37_Aᵀ ∧
    (ch37_A * ch37_B)ᵀ = !![2, 1; 3, 1] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [ch37_A, ch37_B, Matrix.mul_apply, Fin.sum_univ_succ]

theorem ch37_twice :
    (ch37_Aᵀ)ᵀ = ch37_A ∧ (ch37_Bᵀ)ᵀ = ch37_B :=
  ⟨Matrix.transpose_transpose _, Matrix.transpose_transpose _⟩

/-!
For the identity operator the defining inner product equation is reflexive.
For an invertible operator, call the inverse B. Take adjoints of the two
inverse equations. Since the adjoint reverses composition, the left inverse
equation becomes the right one and conversely. This gives both invertibility
and the inverse formula, without choosing coordinates.
-/

section Inverse

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

theorem ch37_identity : (LinearMap.id : X →ₗ[ℝ] X).adjoint = LinearMap.id := by
  symm
  apply (LinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  rfl

theorem ch37_inverse (A : X →ₗ[ℝ] Y) (B : Y →ₗ[ℝ] X)
    (hX : B.comp A = LinearMap.id) (hY : A.comp B = LinearMap.id) :
    B.adjoint.comp A.adjoint = LinearMap.id ∧
    A.adjoint.comp B.adjoint = LinearMap.id := by
  constructor
  · rw [← LinearMap.adjoint_comp, hY, ch37_identity]
  · rw [← LinearMap.adjoint_comp, hX, ch37_identity]

end Inverse

/-!
## A Gram matrix preserves exactly the independent directions

Exercise 3.8 on printed page 69. Multiply out the quadratic form once.
It becomes the Euclidean squared length of the image. A sum of real
squares is nonnegative, and if it vanishes every component vanishes.
The two null spaces agree because a vector killed by the Gram matrix
makes the quadratic form zero. The opposite inclusion follows by applying
the transpose to zero.

Rank follows by subtracting the common nullity from the dimension of
the domain. To finish, a square matrix is a unit exactly when its action
on column vectors is injective. For the original rectangular matrix,
injectivity expresses independence of its columns.
-/

section Gram

variable {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)

theorem ch38_energy (x : n → ℝ) :
    dotProduct x ((Aᵀ * A) *ᵥ x) = dotProduct (A *ᵥ x) (A *ᵥ x) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

theorem ch38_positive (x : n → ℝ) :
    0 ≤ dotProduct x ((Aᵀ * A) *ᵥ x) ∧ (dotProduct x ((Aᵀ * A) *ᵥ x) = 0 ↔ A *ᵥ x = 0) := by
  rw [ch38_energy]
  constructor
  · unfold dotProduct
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg ((A *ᵥ x) i)
  · exact dotProduct_self_eq_zero

theorem ch38_kernel :
    LinearMap.ker (Aᵀ * A).mulVecLin = LinearMap.ker A.mulVecLin := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
  constructor
  · intro hx
    apply (ch38_positive A x).2.mp
    rw [hx, dotProduct_zero]
  · intro hx
    rw [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]

theorem ch38_rank : (Aᵀ * A).rank = A.rank := by
  have h := (Aᵀ * A).mulVecLin.finrank_range_add_finrank_ker
  rw [ch38_kernel A] at h
  exact Nat.add_right_cancel (h.trans A.mulVecLin.finrank_range_add_finrank_ker.symm)

theorem ch38_columns [DecidableEq n] : IsUnit (Aᵀ * A) ↔ LinearIndependent ℝ A.col := by
  rw [← Matrix.mulVec_injective_iff_isUnit, ← Matrix.mulVec_injective_iff]
  change Function.Injective (Aᵀ * A).mulVecLin ↔ Function.Injective A.mulVecLin
  rw [← LinearMap.ker_eq_bot, ← LinearMap.ker_eq_bot, ch38_kernel]

end Gram

end AItoBit.Systems.Approximation

/-!
## A metric changes which residual is invisible

Exercise 3.11 on page 69. A symmetric positive definite weight changes
the normal equation. A residual is now acceptable precisely when its
weighted version is invisible to every column of the design. To prove
that the solution is unique, compare the cost at a candidate with the
cost at a competitor. The linear term vanishes by that equation. What
remains is the positive cost of the change in predicted output.

We first record that a positive quadratic form has a trivial nullspace.
This lets the calculation use the genuine inverse even in a library
where inversion is a total function.
-/

namespace AItoBit.Systems.Weighted
open Matrix
open scoped Matrix
noncomputable section

abbrev V (n : ℕ) := Fin n → ℝ
abbrev Arr (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ
variable {m n : ℕ}

def positive (W : Arr m m) := ∀ z : V m, z ≠ 0 → 0 < dotProduct z (W.mulVec z)
def objective (A : Arr m n) (W : Arr m m) (y : V m) (x : V n) :=
  dotProduct (y - A.mulVec x) (W.mulVec (y - A.mulVec x))
def answer (A : Arr m n) (W : Arr m m) (y : V m) :=
  ((Aᵀ * W * A)⁻¹).mulVec (Aᵀ.mulVec (W.mulVec y))

theorem weighted_unit (A : Arr m n) (W : Arr m m)
    (ha : Function.Injective A.mulVec) (hw : positive W) :
    IsUnit (Aᵀ * W * A) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y he
  by_contra hn
  have hnz : A.mulVec (x-y) ≠ 0 := by
    intro hz
    exact hn (sub_eq_zero.mp (ha (hz.trans (Matrix.mulVec_zero A).symm)))
  have hz : (Aᵀ * W * A).mulVec (x-y) = 0 := by rw [Matrix.mulVec_sub, he, sub_self]
  have h := congrArg (dotProduct (x-y)) hz
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec,
    dotProduct_zero, dotProduct_comm] at h
  exact (hw _ hnz).ne' h

theorem weighted_normal (A : Arr m n) (W : Arr m m) (y : V m)
    (ha : Function.Injective A.mulVec) (hw : positive W) :
    Aᵀ.mulVec (W.mulVec (y - A.mulVec (answer A W y))) = 0 := by
  have h := (Matrix.isUnit_iff_isUnit_det _).mp (weighted_unit A W ha hw)
  rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, answer, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ h, Matrix.one_mulVec, Matrix.mulVec_mulVec, sub_self]

theorem weighted_gap (A : Arr m n) (W : Arr m m) (y : V m) (u x : V n)
    (hs : Wᵀ = W) (hu : Aᵀ.mulVec (W.mulVec (y - A.mulVec u)) = 0) :
    objective A W y x = objective A W y u +
      dotProduct (A.mulVec (u-x)) (W.mulVec (A.mulVec (u-x))) := by
  let r := y - A.mulVec u
  let d := A.mulVec (u-x)
  have he : y - A.mulVec x = r + d := by
    unfold r d
    rw [Matrix.mulVec_sub]
    abel
  have h1 : dotProduct (W.mulVec r) d = 0 := by
    unfold d
    rw [← Matrix.dotProduct_transpose_mulVec]
    change dotProduct (u-x) (Aᵀ.mulVec (W.mulVec (y - A.mulVec u))) = 0
    rw [hu, dotProduct_zero]
  have h2 : dotProduct r (W.mulVec d) = 0 := by
    have e := Matrix.dotProduct_transpose_mulVec W r d
    rw [hs, dotProduct_comm d, h1] at e
    exact e
  unfold objective
  rw [he, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    h2, dotProduct_comm d (W.mulVec r), h1, add_zero, zero_add]

theorem weighted_strict (A : Arr m n) (W : Arr m m) (y : V m)
    (ha : Function.Injective A.mulVec) (hs : Wᵀ = W) (hw : positive W)
    (x : V n) (hx : x ≠ answer A W y) :
    objective A W y (answer A W y) < objective A W y x := by
  rw [weighted_gap A W y _ x hs (weighted_normal A W y ha hw)]
  apply lt_add_of_pos_right
  apply hw
  intro hz
  exact hx (sub_eq_zero.mp (ha (hz.trans (Matrix.mulVec_zero A).symm))).symm

end
end AItoBit.Systems.Weighted

/-!
## Recovering three taps from five readings

Exercise 3.13, page 70. Zero input before the first sample makes the
design matrix lower triangular in its first three rows. Its columns
are the original input, a delay by one, and a delay by two. The first
two observations reveal two coefficients. Subtract the first reading
from the third to recover the last coefficient in the noise-free case.

With noise, all five rows matter. The normal matrix has diagonal
entries three, three and two. Every off-diagonal entry is one.
Multiplying the changes in the three coefficients by 120 gives
13, minus 5 and minus 10, respectively. The estimate
below is certified by an exact expression for its excess cost at
every competing triple.
-/

namespace AItoBit.Systems.Sampling
open Matrix
open scoped Matrix
noncomputable section

abbrev V (n : ℕ) := Fin n → ℝ
abbrev ArrayMap (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

def taps : ArrayMap 5 3 := !![1,0,0; 0,1,0; 1,0,1; 1,1,0; 0,1,1]
def trial : V 5 := ![1,0,1,1,0]
def truth : V 3 := ![1,2,-1]
def measured : V 5 := ![11/10,19/10,0,31/10,9/10]
def estimate : V 3 := ![133/120,235/120,-130/120]
def leftover : V 5 := ![-1/120,-7/120,-3/120,4/120,3/120]

theorem delayed_inputs (i : Fin 5) (j : Fin 3) :
    taps i j = if h : j.val ≤ i.val then trial ⟨i.val-j.val, by omega⟩ else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [taps, trial]

theorem tap_injection : Function.Injective taps.mulVec := by
  intro x y he
  have h (i : Fin 5) := congrFun he i
  have a := h 0
  have b := h 1
  have c := h 2
  norm_num [taps, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at a b c
  funext i
  fin_cases i <;> norm_num <;> linarith

theorem noiseless_fit :
    taps.mulVec truth = ![1,2,0,3,1] ∧
    ∀ x, taps.mulVec x = ![1,2,0,3,1] → x = truth := by
  have h : taps.mulVec truth = ![1,2,0,3,1] := by
    funext i
    fin_cases i <;> norm_num [truth, taps, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  exact ⟨h, fun _ e => tap_injection (e.trans h.symm)⟩

theorem tap_residual :
    measured - taps.mulVec estimate = leftover ∧ tapsᵀ.mulVec leftover = 0 ∧
    estimate - truth = ![13/120,-5/120,-10/120] := by
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;>
    norm_num [taps, measured, truth, estimate, leftover, Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ]

theorem tap_gap (x : V 3) :
    Cost.energy (measured - taps.mulVec x) =
      7 / 1200 + Cost.energy (taps.mulVec (x - estimate)) := by
  norm_num [Cost.energy, measured, taps, estimate, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ]
  <;> ring

/-!
## Distinguishing polynomials from samples

Exercise 3.14 on page 70. Column j records the jth power of the
observation time. Multiplying the design by the coefficient vector
evaluates a polynomial at every time. The objective is the sum of
squared differences between those evaluations and the readings.

Select the first p plus one samples. Distinct times make this square
Vandermonde matrix invertible. Additional samples preserve injectivity.
With at most p samples the kernel contains a nonzero vector, so adding
that vector leaves every prediction unchanged.

The five-point example has normal matrix with rows (5,0,10), (0,10,0)
and (10,0,34). The right side is (16,2,48). The odd term is immediately
one fifth. Solving the remaining two equations gives the constant and
quadratic terms. The residual is orthogonal to every sampled monomial.
-/

variable {m p : ℕ}

def design (p : ℕ) (t : V m) : ArrayMap m (p+1) :=
  Matrix.of fun i j => t i ^ j.val

theorem sample_cost (t y : V m) (x : V (p+1)) :
    Cost.energy (y - (design p t).mulVec x) =
      ∑ i, (y i - ∑ j, t i ^ j.val * x j) ^ 2 := by
  rfl

theorem distinct_times (t : V m) (ht : Function.Injective t) (h : p+1 ≤ m) :
    Function.Injective (design p t).mulVec := by
  let u := fun j : Fin (p+1) => t (Fin.castLE h j)
  have hu : Function.Injective u := by
    intro i j e
    exact Fin.ext (congrArg (fun k : Fin m => k.val) (ht e))
  have hd := Matrix.det_vandermonde_ne_zero_iff.mpr hu
  have hi := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.vandermonde u).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hd))
  intro x y e
  apply hi
  funext i
  exact congrFun e (Fin.castLE h i)

theorem too_few_times (t : V m) (h : m ≤ p) :
    ∃ z : V (p+1), z ≠ 0 ∧ ∀ x : V (p+1), (design p t).mulVec (x + z) =
      (design p t).mulVec x := by
  obtain ⟨z, hz, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Maps.too_many_inputs (design p t).mulVecLin (by simp [V]; omega)).1
  refine ⟨z, hn, fun x => ?_⟩
  have he : (design p t).mulVec z = 0 := LinearMap.mem_ker.mp hz
  rw [Matrix.mulVec_add, he, add_zero]

def times : V 5 := ![-2,-1,0,1,2]
def values : V 5 := ![5,2,1,2,6]
def fitted : V 3 := ![32/35,1/5,8/7]
def errors : V 5 := ![-3/35,5/35,3/35,-9/35,4/35]

theorem sample_residual :
    values - (design 2 times).mulVec fitted = errors ∧
    (design 2 times)ᵀ.mulVec errors = 0 ∧ Cost.energy errors = 4/35 := by
  refine ⟨?_, ?_, ?_⟩
  · funext i
    fin_cases i <;> norm_num [design, times, values, fitted, errors,
      Matrix.vecHead, Matrix.vecTail, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · funext i
    fin_cases i <;> norm_num [design, times, errors, Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ]
  · norm_num [Cost.energy, errors, Fin.sum_univ_succ]

theorem sample_gap (x : V 3) :
    Cost.energy (values - (design 2 times).mulVec x) =
      4/35 + Cost.energy ((design 2 times).mulVec (x - fitted)) := by
  norm_num [Cost.energy, values, times, design, fitted, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ]
  <;> ring

end
end AItoBit.Systems.Sampling

/-!
## Fitting and discarding a component

Exercise 3.10, page 69. The fitted vector is unchanged by a second
fit. The discarded part is invisible to every column, since applying
the transposed design to either the data or their fit gives the same
answer. These two identities establish the two range descriptions and
give an energy audit on every input.

The algebra below uses the ordinary dot product. The function called
energy is the square of the Euclidean length. Vectors are stored as
functions on finite sets to allow literal matrix multiplication.
-/

namespace AItoBit.Systems.Fit
open Matrix
open scoped Matrix
open Weighted
noncomputable section

variable {m n : ℕ}

theorem eye_positive (n : ℕ) : positive (1 : Arr n n) := by
  intro z hz
  rw [Matrix.one_mulVec]
  exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (z i))
    (Ne.symm (mt dotProduct_self_eq_zero.mp hz))

theorem euclidean_fit (A : Arr m n) (ha : Function.Injective A.mulVec) (y : V m) :
    ∃ u, ∀ x, x ≠ u → Cost.energy (y - A.mulVec u) < Cost.energy (y - A.mulVec x) := by
  refine ⟨Weighted.answer A 1 y, ?_⟩
  intro x hx
  have h := weighted_strict A 1 y ha (by simp) (eye_positive _) x hx
  simpa only [objective, Matrix.one_mulVec, Cost.energy, pow_two, dotProduct] using h

theorem single_fit {p : ℕ} (t y : V m) (ht : Function.Injective t) (h : p+1 ≤ m) :
    ∃ u, ∀ x, x ≠ u → Cost.energy (y - (Sampling.design p t).mulVec u) <
      Cost.energy (y - (Sampling.design p t).mulVec x) :=
  euclidean_fit _ (Sampling.distinct_times t ht h) y

def proj (A : Arr m n) := A * (Aᵀ * A)⁻¹ * Aᵀ

theorem proj_symmetric (A : Arr m n) : (proj A)ᵀ = proj A := by
  simp only [proj, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, Matrix.mul_assoc]

theorem proj_left (A : Arr m n) (h : Function.Injective A.mulVec) :
    proj A * A = A := by
  have hu : IsUnit (Aᵀ * A) := by simpa using weighted_unit A 1 h (eye_positive _)
  rw [proj, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _
    ((Aᵀ * A).isUnit_iff_isUnit_det.mp hu), Matrix.mul_one]

theorem proj_right (A : Arr m n) (h : Function.Injective A.mulVec) :
    Aᵀ * proj A = Aᵀ := by
  have e := congrArg Matrix.transpose (proj_left A h)
  rwa [Matrix.transpose_mul, proj_symmetric] at e

theorem proj_idempotent (A : Arr m n) (h : Function.Injective A.mulVec) :
    proj A * proj A = proj A := by
  change proj A * (A * (Aᵀ * A)⁻¹ * Aᵀ) = _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, proj_left A h]
  rfl

theorem proj_spaces (A : Arr m n) (h : Function.Injective A.mulVec) :
    LinearMap.range (proj A).mulVecLin = LinearMap.range A.mulVecLin ∧
    LinearMap.ker (proj A).mulVecLin = LinearMap.ker Aᵀ.mulVecLin := by
  constructor
  · apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      refine ⟨((Aᵀ * A)⁻¹).mulVec (Aᵀ.mulVec y), ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec]
      rfl
    · rintro _ ⟨x, rfl⟩
      exact ⟨A.mulVec x, by
        rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, proj_left A h]; rfl⟩
  · ext y
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · intro he
      rw [← proj_right A h, ← Matrix.mulVec_mulVec, he, Matrix.mulVec_zero]
    · intro he
      rw [proj, ← Matrix.mulVec_mulVec, he, Matrix.mulVec_zero]

theorem residual_projection (A : Arr m n) (h : Function.Injective A.mulVec) :
    (1 - proj A) * (1 - proj A) = 1 - proj A ∧
    (1 - proj A)ᵀ = 1 - proj A ∧
    LinearMap.range (1 - proj A).mulVecLin = LinearMap.ker Aᵀ.mulVecLin := by
  refine ⟨?_, by rw [Matrix.transpose_sub, Matrix.transpose_one, proj_symmetric], ?_⟩
  · rw [mul_sub, mul_one, sub_mul, one_mul, proj_idempotent A h, sub_self, sub_zero]
  · apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
        Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, proj_right A h,
        sub_self, Matrix.zero_mulVec]
    · intro y hy
      rw [← (proj_spaces A h).2, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hy
      exact ⟨y, by rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
        hy, sub_zero]⟩

theorem orthogonal_test (A : Arr m n) (y : V m) :
    Aᵀ.mulVec y = 0 ↔ ∀ x, dotProduct y (A.mulVec x) = 0 := by
  constructor
  · intro h x
    rw [← Matrix.dotProduct_transpose_mulVec, h, dotProduct_zero]
  · intro h
    apply dotProduct_self_eq_zero.mp
    rw [Matrix.dotProduct_transpose_mulVec, h]

theorem proj_energy (A : Arr m n) (h : Function.Injective A.mulVec) (y : V m) :
    let a := (proj A).mulVec y
    let b := (1 - proj A).mulVec y
    y = a + b ∧ dotProduct b a = 0 ∧
      Cost.energy y = Cost.energy a + Cost.energy b := by
  intro a b
  have e : y = a + b := by
    unfold a b
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    abel
  have hz : dotProduct b a = 0 := by
    have hb : b ∈ LinearMap.ker Aᵀ.mulVecLin := by
      rw [← (residual_projection A h).2.2]
      exact ⟨y, rfl⟩
    have ha : a ∈ LinearMap.range A.mulVecLin := by
      rw [← (proj_spaces A h).1]
      exact ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := ha
    rw [← hx]
    exact (orthogonal_test A b).mp (LinearMap.mem_ker.mp hb) x
  refine ⟨e, hz, ?_⟩
  have cost (x : V m) : Cost.energy x = dotProduct x x := by simp [Cost.energy, dotProduct, sq]
  rw [cost, cost, cost, e, add_dotProduct, dotProduct_add, dotProduct_add, hz,
    dotProduct_comm a b, hz, zero_add, add_zero]

/-!
## The four-point line projector

For Example 3.8 the determinant of the two by two normal matrix is
twenty. Its inverse has diagonal entries fourteen and four divided
by twenty, and both off-diagonal entries are minus six divided by
twenty. Check the inverse by multiplication before forming the four
by four array. Its first row, for example, gives the intercept as a
linear combination of all four readings.
-/

def columns : Arr 4 2 := !![1,0; 1,1; 1,2; 1,3]
def hat : Arr 4 4 :=
  !![7/10,4/10,1/10,-2/10; 4/10,3/10,2/10,1/10;
     1/10,2/10,3/10,4/10; -2/10,1/10,4/10,7/10]

theorem four_point_fit : proj columns = hat ∧ hat * hat = hat ∧ hatᵀ = hat := by
  have hinv : (columnsᵀ * columns)⁻¹ = !![7/10,-3/10; -3/10,1/5] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [columns, Matrix.mul_apply,
      Matrix.one_apply, Fin.sum_univ_succ]
  refine ⟨?_, ?_, ?_⟩
  · rw [proj, hinv]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [columns, hat, Matrix.mul_apply, Fin.sum_univ_succ]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [hat, Matrix.mul_apply, Fin.sum_univ_succ]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [hat]

end
end AItoBit.Systems.Fit

/-!
## Why the newest input comes first

Exercise 3.12, page 70. One more step multiplies every previous response
by the state matrix and adds one fresh input. The first column thus
belongs to the most recent control. The calculation uses a vector whose
zeroth entry is the newest input, so taking the tail removes that step.
This convention includes the empty horizon.

For the minimum energy argument, transpose the reachability matrix.
Full row rank makes its transpose injective. The input constructed
from the inverse row Gram matrix reaches the target. Every competing
input differs from it by a vector annihilated by that same reachability
matrix. Orthogonality then measures the precise energy penalty.
-/

namespace AItoBit.Systems.Drive
open Matrix Weighted
open scoped Matrix
noncomputable section

variable {m n : ℕ}

def control (A : Arr m m) (b : V m) (N : ℕ) : Arr m N :=
  Matrix.of fun i j => ((A ^ j.val).mulVec b) i

def afterStep (A : Arr m m) (b : V m) : (N : ℕ) → V N → V m
  | 0, _ => 0
  | N+1, u => A.mulVec (afterStep A b N (fun i => u i.succ)) + u 0 • b

theorem control_sum (A : Arr m m) (b : V m) (N : ℕ) (u : V N) :
    (control A b N).mulVec u = ∑ j : Fin N, u j • (A ^ j.val).mulVec b := by
  funext i
  simp [control, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

theorem unfold_controls (A : Arr m m) (b : V m) (N : ℕ) (u : V N) :
    afterStep A b N u = (control A b N).mulVec u := by
  induction N with
  | zero =>
    rw [control_sum]
    simp [afterStep]
  | succ N ih =>
    rw [afterStep, ih, control_sum, control_sum, Fin.sum_univ_succ, add_comm]
    simp only [Fin.val_zero, pow_zero, Matrix.one_mulVec, Fin.val_succ, pow_succ']
    congr 1
    rw [← Matrix.mulVecLin_apply, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]

def command (C : Arr m n) (y : V m) := Cᵀ.mulVec (((C * Cᵀ)⁻¹).mulVec y)

theorem row_unit (C : Arr m n) (h : C.rank = m) : IsUnit (C * Cᵀ) := by
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  apply Matrix.mulVec_surjective_iff_rank_eq_card.mpr
  rw [Matrix.rank_self_mul_transpose, h, Fintype.card_fin]

theorem reaches_target (C : Arr m n) (h : C.rank = m) (y : V m) :
    C.mulVec (command C y) = y := by
  have hd := (C * Cᵀ).isUnit_iff_isUnit_det.mp (row_unit C h)
  rw [command, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hd,
    Matrix.one_mulVec]

theorem command_gap (C : Arr m n) (h : C.rank = m) (y : V m) (u : V n)
    (hu : C.mulVec u = y) :
    Cost.energy u = Cost.energy (command C y) + Cost.energy (u - command C y) := by
  let d := u - command C y
  have hd : C.mulVec d = 0 := by
    rw [show d = u - command C y from rfl, Matrix.mulVec_sub, hu, reaches_target C h, sub_self]
  have hz : dotProduct d (command C y) = 0 := by
    rw [command, Matrix.dotProduct_transpose_mulVec, hd, dotProduct_zero]
  have he : u = command C y + d := by unfold d; abel
  have cost (x : V n) : Cost.energy x = dotProduct x x := by simp [Cost.energy, dotProduct, sq]
  change Cost.energy u = Cost.energy (command C y) + Cost.energy d
  rw [cost, cost, cost, he, add_dotProduct, dotProduct_add, dotProduct_add, hz,
    dotProduct_comm (command C y) d, hz, zero_add, add_zero]

theorem least_command (C : Arr m n) (h : C.rank = m) (y : V m) (u : V n)
    (hu : C.mulVec u = y) (hne : u ≠ command C y) :
    Cost.energy (command C y) < Cost.energy u := by
  rw [command_gap C h y u hu]
  apply lt_add_of_pos_right
  have he := Fit.eye_positive n (u - command C y) (sub_ne_zero.mpr hne)
  simpa only [Matrix.one_mulVec, Cost.energy, pow_two, dotProduct] using he

end
end AItoBit.Systems.Drive

/-!
## Learning a law from a closed loop

Exercise 3.15, page 70. Stack the current outputs and inputs in two
columns. Here y records current outputs and u records the inputs.
The response z records the next outputs. The Gram
matrix sums a two by two outer product from every observation. Full
column rank gives a unique estimate. If the columns are dependent,
a nonzero null vector can be added to any minimizer.

Under fixed feedback only one combination of the two gains survives.
When y is nonzero its estimate is the correlation with the next
output divided by the energy of the present output. All points on
the resulting affine line are optimal. If every current sample is
zero then every parameter pair is optimal. A probe restores the
two gains when its samples and the current output are independent.
-/

namespace AItoBit.Systems.Feedback
open Matrix Weighted
open scoped Matrix
noncomputable section

variable {m : ℕ}

def stack (y u : V m) : Arr m 2 := Matrix.of fun i => ![y i, u i]

theorem gram_sum (y u : V m) (i j : Fin 2) :
    ((stack y u)ᵀ * stack y u) i j =
      ∑ k, (![y k, u k] : V 2) i * (![y k, u k] : V 2) j := by
  rfl

theorem predict (y u : V m) (x : V 2) (i : Fin m) :
    (stack y u).mulVec x i = y i * x 0 + u i * x 1 := by
  simp [stack, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem identify (y u z : V m) (h : Function.Injective (stack y u).mulVec) :
    let A := stack y u
    let x := ((Aᵀ * A)⁻¹).mulVec (Aᵀ.mulVec z)
    ∀ w, w ≠ x → Cost.energy (z - A.mulVec x) < Cost.energy (z - A.mulVec w) := by
  intro A x w hw
  have he : answer A 1 z = x := by simp [answer, x]
  have e := weighted_strict A 1 z h (by simp) (Fit.eye_positive _) w (by rwa [he])
  rw [he] at e
  simpa only [objective, Matrix.one_mulVec, Cost.energy, pow_two, dotProduct] using e

theorem ambiguous (A : Arr m 2) (h : ¬ Function.Injective A.mulVec) (x : V 2) :
    ∃ w, w ≠ x ∧ A.mulVec w = A.mulVec x := by
  have hk : LinearMap.ker A.mulVecLin ≠ ⊥ := fun e => h (LinearMap.ker_eq_bot.mp e)
  obtain ⟨v, hv, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have hz : A.mulVec v = 0 := LinearMap.mem_ker.mp hv
  exact ⟨x + v, by simpa using hn, by rw [Matrix.mulVec_add, hz, add_zero]⟩

def closed (K : ℝ) (x : V 2) : ℝ := x 0 + K * x 1

theorem single_channel (y : V m) (K : ℝ) (x : V 2) :
    (stack y (K • y)).mulVec x = closed K x • y := by
  funext i
  rw [predict]
  simp [closed]
  <;> ring

theorem feedback_rank (y : V m) (K : ℝ) : (stack y (K • y)).rank ≤ 1 := by
  let L : Arr m 1 := Matrix.of fun i _ => y i
  let R : Arr 1 2 := !![1,K]
  have e : stack y (K • y) = L * R := by
    ext i j
    fin_cases j <;> simp [stack, L, R, Matrix.mul_apply, mul_comm]
  rw [e]
  exact (Matrix.rank_mul_le_left L R).trans L.rank_le_width

def factor (y z : V m) : ℝ := dotProduct y z / dotProduct y y

theorem feedback_gap (y z : V m) (K : ℝ) (x : V 2) (hy : y ≠ 0) :
    Cost.energy (z - (stack y (K • y)).mulVec x) =
      Cost.energy (z - factor y z • y) +
      (closed K x - factor y z) ^ 2 * dotProduct y y := by
  have hn : dotProduct y y ≠ 0 := mt dotProduct_self_eq_zero.mp hy
  have eq (w : V m) : Cost.energy w = dotProduct w w := by simp [Cost.energy, sq, dotProduct]
  rw [single_channel, eq, eq]
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_comm z y, factor]
  field_simp
  <;> ring

theorem feedback_optima (y z : V m) (K : ℝ) (x : V 2) (hy : y ≠ 0) :
    (∀ w : V 2, Cost.energy (z - (stack y (K • y)).mulVec x) ≤
      Cost.energy (z - (stack y (K • y)).mulVec w)) ↔ closed K x = factor y z := by
  have hp : 0 < dotProduct y y := by
    simpa only [Matrix.one_mulVec] using Fit.eye_positive m y hy
  constructor
  · intro h
    let w : V 2 := ![factor y z, 0]
    have hw : closed K w = factor y z := by simp [closed, w]
    have hh := h w
    rw [feedback_gap y z K x hy, feedback_gap y z K w hy, hw, sub_self] at hh
    by_contra hn
    have pos := mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)) hp
    linarith
  · intro he w
    rw [feedback_gap y z K x hy, feedback_gap y z K w hy, he, sub_self]
    linarith [mul_nonneg (sq_nonneg (closed K w - factor y z)) hp.le]

theorem closed_family (s K b : ℝ) : closed K ![s - K*b, b] = s := by
  simp [closed]

theorem no_excitation (z : V m) (K : ℝ) (x : V 2) :
    Cost.energy (z - (stack 0 (K • (0 : V m))).mulVec x) = Cost.energy z := by
  rw [single_channel]
  simp

theorem exact_closed_law (y : V m) (hy : y ≠ 0) (K : ℝ) (x : V 2) :
    factor y ((stack y (K • y)).mulVec x) = closed K x := by
  have hn : dotProduct y y ≠ 0 := mt dotProduct_self_eq_zero.mp hy
  rw [single_channel, factor, dotProduct_smul, smul_eq_mul, mul_div_cancel_right₀ _ hn]

theorem probe_recovers (y v : V m) (K : ℝ) (h : Function.Injective (stack y v).mulVec) :
    Function.Injective (stack y (K • y + v)).mulVec := by
  intro x w he
  let changePair := fun a : V 2 => (![closed K a, a 1] : V 2)
  have hc (a : V 2) : (stack y v).mulVec (changePair a) =
      (stack y (K • y + v)).mulVec a := by
    funext i
    rw [predict, predict]
    simp [changePair, closed]
    <;> ring
  have hpair := h ((hc x).trans (he.trans (hc w).symm))
  have h1 : x 1 = w 1 := congrFun hpair 1
  have h0 : closed K x = closed K w := congrFun hpair 0
  unfold closed at h0
  rw [h1] at h0
  funext i
  fin_cases i
  · exact add_right_cancel h0
  · exact h1

theorem probe_rank (y v : V m) (K : ℝ) (h : Function.Injective (stack y v).mulVec) :
    (stack y (K • y + v)).rank = 2 := by
  rw [Matrix.rank, LinearMap.finrank_range_of_inj (probe_recovers y v K h)]
  simp

end
end AItoBit.Systems.Feedback

/-!
## Two ways to undo a rectangular map

Corollaries 3.2 and 3.3 on pages 59 and 62. In the first case compose
on the right with the least-energy command and the output is recovered
exactly. In the second case the reverse map undoes the original input.
In the other order it returns the fitted component. The earlier energy
identities quantify what is lost in each operation.
-/

namespace AItoBit.Systems.Inverses
open Matrix Weighted
open scoped Matrix
noncomputable section

variable {m n : ℕ}

theorem right_recovery (A : Arr m n) (h : A.rank = m) :
    A * (Aᵀ * (A * Aᵀ)⁻¹) = 1 ∧
    ∀ y, (Aᵀ * (A * Aᵀ)⁻¹).mulVec y = Drive.command A y := by
  constructor
  · rw [← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((A * Aᵀ).isUnit_iff_isUnit_det.mp (Drive.row_unit A h))]
  · intro y
    rw [Drive.command, Matrix.mulVec_mulVec]

theorem left_recovery (A : Arr m n) (h : Function.Injective A.mulVec) :
    let T := (Aᵀ * A)⁻¹ * Aᵀ
    T * A = 1 ∧ A * T = Fit.proj A ∧ ∀ y x, x ≠ T.mulVec y →
      Cost.energy (y - A.mulVec (T.mulVec y)) < Cost.energy (y - A.mulVec x) := by
  intro T
  have hu : IsUnit (Aᵀ * A) := by simpa using weighted_unit A 1 h (Fit.eye_positive _)
  refine ⟨?_, ?_, ?_⟩
  · unfold T
    rw [Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((Aᵀ * A).isUnit_iff_isUnit_det.mp hu)]
  · exact (Matrix.mul_assoc _ _ _).symm
  · intro y x hx
    have e : answer A 1 y = T.mulVec y := by simp [answer, T, Matrix.mulVec_mulVec]
    have s := weighted_strict A 1 y h (by simp) (Fit.eye_positive _) x (by rwa [e])
    rw [e] at s
    simpa only [objective, Matrix.one_mulVec, Cost.energy, pow_two, dotProduct] using s

end
end AItoBit.Systems.Inverses

/-!
## 4. Finding a chain that can actually be lifted

Exercise 4.6 on page 100. Subtract the eigenvalue minus one from the
diagonal. The three rows of the resulting operator coincide. Its image
is the line through (1, 1, 1), and it kills every vector on that line.
The vector (1, 1, 0) belongs to its kernel but has no predecessor.
Starting with (0, 1, 0) instead gives the correct chain endpoint.
Complete the basis with (0, 0, 1).

The determinant calculation gives a triple root. The coordinate map and
its inverse below certify a basis. Conjugation gives one block of size
two and one block of size one. This also shows that the geometric
multiplicity is two.
-/

namespace AItoBit.Systems.Analysis

abbrev Coord3 := ℝ × ℝ × ℝ
abbrev Coord2 := ℝ × ℝ

noncomputable def ch4_motion (p : Coord3) : Coord3 :=
  (-2*p.1 + p.2.1, -p.1, -p.1 + p.2.1 - p.2.2)

noncomputable def ch4_basis (p : Coord3) : Coord3 :=
  (p.1, p.1 + p.2.1, p.1 + p.2.2)

noncomputable def ch4_coords (p : Coord3) : Coord3 :=
  (p.1, p.2.1 - p.1, p.2.2 - p.1)

theorem ch4_characteristic (s : ℝ) :
    Matrix.det !![s+2, -1, 0; 1, s, 0; 1, -1, s+1] = (s+1)^3 := by
  rw [Matrix.det_fin_three]
  change (s+2)*s*(s+1) - (s+2)*0*(-1) - (-1)*1*(s+1) +
    (-1)*0*1 + 0*1*(-1) - 0*s*1 = (s+1)^3
  ring

theorem ch4_only_root (s : ℝ) : (s+1)^3 = 0 ↔ s = -1 := by
  constructor
  · intro h
    have hz : s + 1 = 0 := by
      by_contra hn
      exact pow_ne_zero 3 hn h
    linarith
  · rintro rfl
    norm_num

theorem ch4_basis_inverse (p : Coord3) :
    ch4_coords (ch4_basis p) = p ∧ ch4_basis (ch4_coords p) = p := by
  constructor <;> ext <;> simp [ch4_coords, ch4_basis] <;> ring

theorem ch4_jordan (a b c : ℝ) :
    ch4_coords (ch4_motion (ch4_basis (a,b,c))) = (-a+b, -b, -c) := by
  ext <;> simp [ch4_coords, ch4_basis, ch4_motion] <;> ring

theorem ch4_chain_obstruction :
    ch4_motion (1,1,0) = (-1,-1,0) ∧
    ¬ ∃ p : Coord3, ch4_motion p + p = (1,1,0) := by
  constructor
  · norm_num [ch4_motion]
  · rintro ⟨⟨x,y,z⟩, h⟩
    change (-2*x+y+x, -x+y, -x+y-z+z) = ((1 : ℝ), (1 : ℝ), (0 : ℝ)) at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨_,h₂,h₃⟩ := h
    linarith

/-!
## 5. Encode a recurrence and check the fitted system

Exercise 5.1 on page 126. Use the output and successive derivatives
as state coordinates for the third order equation. The first two rows
shift the coordinates. The final row solves for the highest derivative.

In discrete time, store two consecutive observations. The first output
coordinate is read directly, with no instantaneous input term. The next
coordinate pair matches the shifted observations exactly when the
scalar recurrence holds. The fitted coefficients of Example 5.16 give
a second row with two halves and input coefficient one.
-/

theorem ch5_third_order (y dy ddy dddy u : ℝ) :
    dddy + 6*ddy + 11*dy + 6*y = 2*u ↔
      (dy, ddy, dddy) = (dy, ddy, -6*y - 11*dy - 6*ddy + 2*u) := by
  simp
  constructor <;> intro h <;> linarith

noncomputable def ch5_step (a b c : ℝ) (p : Coord2) (u : ℝ) : Coord2 :=
  (p.2, -a*p.1 - b*p.2 + c*u)

theorem ch5_recurrence (a b c : ℝ) (y u : ℕ → ℝ) :
    (∀ n, y (n+2) + b*y (n+1) + a*y n = c*u n) ↔
    (∀ n, (y (n+1), y (n+2)) = ch5_step a b c (y n, y (n+1)) (u n)) := by
  apply forall_congr'
  intro n
  simp [ch5_step]
  constructor <;> intro h <;> linarith

theorem ch5_fitted (x y u : ℝ) :
    ch5_step (-1/2) (-1/2) 1 (x,y) u = (y, x/2 + y/2 + u) := by
  simp [ch5_step] <;> ring

/-!
## 5. Why the cruise controller leaves an offset

Exercise 5.2 on page 126. In the closed loop the gap derivative fixes
the follower speed at the lead speed. The speed error then contributes
nothing to the engine command. A positive gap error must supply the
force balancing drag at a positive cruising speed. Our model uses the
gap and speed as the two states, with lead speed and desired gap as
independent external inputs. We read both states directly, so the output
matrix is the identity and the direct feedthrough vanishes.
-/

theorem ch5_closed_loop (d v lead goal : ℝ) :
    (lead-v, -v/10 + ((d-goal)/2 + (lead-v))) =
      (-v + lead, d/2 - 11*v/10 + lead - goal/2) := by
  simp only [Prod.mk.injEq]
  constructor <;> ring

theorem ch5_equilibrium (d v lead goal : ℝ) :
    (-v + lead = 0 ∧ d/2 - 11*v/10 + lead - goal/2 = 0) ↔
      d = goal + lead/5 ∧ v = lead := by
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

end AItoBit.Systems.Analysis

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
  | succ s => rw [transport, ite_eq_right (by omega : ¬ s + 1 ≤ s)]

theorem transport_step {s t : ℕ} (h : s ≤ t) :
    transport A s (t + 1) = (A t).comp (transport A s t) := by
  rw [transport, ite_eq_left h]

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
      rw [ite_eq_left h, ih, e, pow_succ', Module.End.mul_eq_comp]
    · have e : t + 1 - s = 0 := by omega
      rw [ite_eq_right h, e, pow_zero]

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

namespace AItoBit.Systems.Analysis

/-!
## 7. A step response without overshoot

Exercise 7.7 on page 186. The constant particular solution is one half
with zero velocity. The two decaying modes have rates one and two.
Combining them to start at rest gives half the square of one minus
the slower exponential. Starting at unit displacement instead reflects
the position about one half and reverses the velocity. We check the
two differential equations and initial data for each response.

The squared factor increases from zero to one. The final value equals
the static displacement obtained by setting both derivatives to zero.

Here is the calculation using the exponential from Exercise 6.15. Put e
equal to the exponential of negative time. The line interpolating the
exponential at the two eigenvalues has intercept twice e less its square
and slope e less its square. Evaluate that line at the state matrix to
obtain the action below. Subtract the static equilibrium, propagate the
difference, then add the equilibrium back. We check the resulting formulas
independently by differentiation. The static check also evaluates the
negative inverse applied to the input vector.
-/

open Filter
open scoped Topology

noncomputable def ch7_pos (t : ℝ) : ℝ :=
  (1/2) * ((1 - Real.exp (-t)) * (1 - Real.exp (-t)))

noncomputable def ch7_vel (t : ℝ) : ℝ :=
  (1 - Real.exp (-t)) * Real.exp (-t)

noncomputable def ch7_flow (t : ℝ) (x v : ℝ) : ℝ × ℝ :=
  let e := Real.exp (-t)
  ((2*e-e^2)*x + (e-e^2)*v, (-2*e+2*e^2)*x + (-e+2*e^2)*v)

theorem ch7_interpolation (t x v : ℝ) :
    let e := Real.exp (-t)
    (2*e-e^2) + (e-e^2)*(-1) = e ∧
    (2*e-e^2) + (e-e^2)*(-2) = Real.exp (-2*t) ∧
    ch7_flow t x v = (2*e-e^2) • (x,v) + (e-e^2) • (v,-2*x-3*v) := by
  dsimp only
  refine ⟨by ring, ?_, ?_⟩
  · rw [show -2*t = -t + -t by ring, Real.exp_add]
    ring
  · apply Prod.ext <;> simp [ch7_flow] <;> ring

theorem ch7_step_formula (t : ℝ) :
    ((1/2,0) : ℝ × ℝ) + ch7_flow t (-1/2) 0 = (ch7_pos t, ch7_vel t) ∧
    ((1/2,0) : ℝ × ℝ) + ch7_flow t (1/2) 0 = (1-ch7_pos t, -ch7_vel t) := by
  constructor <;> apply Prod.ext <;> simp [ch7_flow, ch7_pos, ch7_vel] <;> ring

theorem ch7_inverse (q v : ℝ) :
    let inv := fun x y : ℝ => (-(3*x+y)/2,x)
    inv v (-2*q-3*v) = (q,v) ∧ -inv 0 1 = ((1/2,0) : ℝ × ℝ) := by
  norm_num [Prod.mk.injEq] <;> ring

theorem ch7_decay (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
  convert! (hasDerivAt_id t).neg.exp using 1 <;> simp

theorem ch7_position_derivative (t : ℝ) :
    HasDerivAt ch7_pos (ch7_vel t) t := by
  have h := (ch7_decay t).const_sub (1 : ℝ)
  convert! (h.mul h).const_mul ((1 : ℝ)/2) using 1 <;> simp [ch7_vel, ch7_pos] <;> ring

theorem ch7_velocity_derivative (t : ℝ) :
    HasDerivAt ch7_vel (-2*ch7_pos t - 3*ch7_vel t + 1) t := by
  have h := ch7_decay t
  convert! (h.const_sub 1).mul h using 1 <;> simp [ch7_vel, ch7_pos] <;> ring

theorem ch7_initial : ch7_pos 0 = 0 ∧ ch7_vel 0 = 0 := by
  simp [ch7_pos, ch7_vel]

theorem ch7_no_overshoot : MonotoneOn ch7_pos (Set.Ici 0) := by
  intro s hs t _ hst
  have hs' : 0 ≤ s := hs
  have h₀ : 0 ≤ 1 - Real.exp (-s) :=
    sub_nonneg.mpr (by simpa using Real.exp_le_exp.mpr (neg_nonpos.mpr hs'))
  have h₁ : 1 - Real.exp (-s) ≤ 1 - Real.exp (-t) :=
    sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hst)) 1
  unfold ch7_pos
  exact mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₁ h₀ (h₀.trans h₁)) (by norm_num)

theorem ch7_limit : Tendsto ch7_pos atTop (nhds (1/2)) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub Real.tendsto_exp_neg_atTop_nhds_zero
  have hh := (tendsto_const_nhds (x := (1 : ℝ)/2)).mul (h.mul h)
  change Tendsto (fun t : ℝ => (1/2) * ((1-Real.exp (-t)) * (1-Real.exp (-t))))
    atTop (nhds (1/2))
  simpa using hh

theorem ch7_static (q v : ℝ) :
    (v = 0 ∧ -2*q - 3*v + 1 = 0) ↔ q = 1/2 ∧ v = 0 := by
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

theorem ch7_unit_start (t : ℝ) :
    (1 - ch7_pos 0 = 1 ∧ -ch7_vel 0 = 0) ∧
    HasDerivAt (fun s => 1 - ch7_pos s) (-ch7_vel t) t ∧
    HasDerivAt (fun s => -ch7_vel s) (-2*(1 - ch7_pos t) - 3*(-ch7_vel t) + 1) t := by
  refine ⟨by simp [ch7_initial.1, ch7_initial.2],
    (ch7_position_derivative t).const_sub 1, ?_⟩
  rw [show -2*(1 - ch7_pos t) - 3*(-ch7_vel t) + 1 =
    -(-2*ch7_pos t - 3*ch7_vel t + 1) by ring]
  exact (ch7_velocity_derivative t).neg

end AItoBit.Systems.Analysis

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

namespace AItoBit.Systems.Estimation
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
    rw [transition, ite_eq_left ht, ih]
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
    Filter.Tendsto (fun n => ∑ i ∈ range n, stepSize i) Filter.atTop Filter.atTop := by
  rw [← not_summable_iff_tendsto_nat_atTop_of_nonneg
    (show ∀ i, 0 ≤ stepSize i from fun i => by unfold stepSize; positivity)]
  have h := mt (summable_nat_add_iff (f := fun i : ℕ => 1 / (i : ℝ)) 2).mp
    Real.not_summable_one_div_natCast
  change ¬ Summable (fun n : ℕ => 1 / ((n : ℝ) + 2))
  simpa only [Nat.cast_add, Nat.cast_ofNat] using h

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

end
end AItoBit.Systems.Estimation

namespace AItoBit.Systems.Analysis

open Filter
open scoped Topology

/-!
## 9. Find the equilibria before choosing an energy

Exercise 9.1 on page 242. Linear dependence gives a line of equilibria
in the first model. A factored cubic gives three isolated states in the
second. In discrete time we solve a fixed point equation. For a varying
matrix a constant state must work at every time, so testing time zero
already forces both coordinates to vanish. Finally translate the
positive equilibrium of the cubic system by writing the position as
one plus a new displacement.
-/

theorem ch9_line (x y : ℝ) :
    (x + 2*y = 0 ∧ 2*x + 4*y = 0) ↔ x = -2*y := by
  constructor
  · rintro ⟨h,_⟩
    linarith
  · intro h
    constructor <;> linarith

theorem ch9_cubic (x y : ℝ) :
    (y = 0 ∧ -x + x^3 = 0) ↔ y = 0 ∧ (x = 0 ∨ x = 1 ∨ x = -1) := by
  rw [show -x + x^3 = x * ((x-1)*(x+1)) by ring, mul_eq_zero, mul_eq_zero,
    sub_eq_zero, show (x+1 = 0) ↔ x = -1 by constructor <;> intro h <;> linarith]

theorem ch9_fixed (x : ℝ) : x^2 = x ↔ x = 0 ∨ x = 1 := by
  rw [← sub_eq_zero, show x^2-x = x*(x-1) by ring, mul_eq_zero, sub_eq_zero]

theorem ch9_all_times (x y : ℝ) :
    (∀ t : ℝ, 0 ≤ t → Real.cos t*x = 0 ∧ y = 0) ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    simpa using h 0 le_rfl
  · rintro ⟨rfl,rfl⟩ t _
    simp

theorem ch9_translate (z v : ℝ) :
    (v, -(1+z) + (1+z)^3) = (v, 2*z + 3*z^2 + z^3) := by
  simp <;> ring

/-!
## 10. A diagonal energy misses a direction

Exercise 10.2 on page 267. With diagonal weights p and r the symmetric
Lyapunov matrix has zero upper left entry, off-diagonal entries p minus
twice r, and lower right entry minus six times r. The first coordinate
axis rules out strict decrease. Choosing weights two and one kills the
mixed term. This is a stability certificate by Theorem 10.1.

The non-diagonal choice from Example 10.4 adds a mixed term. Completing
the square proves positivity, and now the energy decreases strictly at
each nonzero state. The same theorem gives exponential stability.
-/

noncomputable def ch10_rate (p q r x y : ℝ) : ℝ :=
  2*(p*x + q*y)*y + 2*(q*x + r*y)*(-2*x - 3*y)

theorem ch10_diagonal (p r x y : ℝ) :
    ch10_rate p 0 r x y = 2*(p - 2*r)*x*y - 6*r*y^2 := by
  unfold ch10_rate
  ring

theorem ch10_obstruction (p r : ℝ) :
    ¬ ∀ x y, (x ≠ 0 ∨ y ≠ 0) → ch10_rate p 0 r x y < 0 := by
  intro h
  have he := h 1 0 (Or.inl one_ne_zero)
  norm_num [ch10_rate] at he

theorem ch10_weak (x y : ℝ) (h : x ≠ 0 ∨ y ≠ 0) :
    0 < 2*x^2 + y^2 ∧ ch10_rate 2 0 1 x y ≤ 0 := by
  rw [ch10_diagonal]
  constructor
  · rcases h with hx | hy
    · nlinarith [sq_pos_of_ne_zero hx, sq_nonneg y]
    · nlinarith [sq_pos_of_ne_zero hy, sq_nonneg x]
  · nlinarith [sq_nonneg y]

theorem ch10_strict (x y : ℝ) (h : x ≠ 0 ∨ y ≠ 0) :
    0 < 5/4*x^2 + 1/2*x*y + 1/4*y^2 ∧
      ch10_rate (5/4) (1/4) (1/4) x y = -(x^2 + y^2) ∧ -(x^2 + y^2) < 0 := by
  have hp : 0 < x^2 + y^2 := by
    rcases h with hx | hy
    · nlinarith [sq_pos_of_ne_zero hx, sq_nonneg y]
    · nlinarith [sq_pos_of_ne_zero hy, sq_nonneg x]
  refine ⟨?_, by unfold ch10_rate; ring, by linarith⟩
  nlinarith [sq_nonneg (2*x + y), sq_nonneg x]

/-!
## 11. One certificate for every positive speed

Exercise 11.6 on page 294. Call the two controller gains k and d. Write
the symmetric energy matrix as three entries p, q, r in row order.
The first diagonal equation fixes q, the second fixes r, and the
mixed equation fixes p. Substitution checks all three equations
without approximating either gain.

For gains two and three this is precisely the strict certificate in the
previous section. The speed profile two plus cosine is at least one,
so the energy derivative is bounded above by minus the squared norm.
Using the eigenvalue bounds from Example 11.5 in Theorem 11.5 gives
overshoot factor (3 + sqrt(5)) / 2 and rate 2 / (3 + sqrt(5)). The distance
estimate in Example 11.4 gives rate one and factor 2 sqrt(10). The common
energy bound controls every direction at once and sacrifices decay
rate in return for a smaller prefactor.
-/

theorem ch11_robot (k d : ℝ) (hk : 0 < k) (hd : 0 < d) :
    let q := 1/(2*k)
    let r := (1+k)/(2*k*d)
    let p := d*q + k*r
    (-2*k*q = -1 ∧ p - d*q - k*r = 0 ∧ 2*q - 2*d*r = -1) := by
  have hk' := ne_of_gt hk
  have hd' := ne_of_gt hd
  dsimp
  constructor
  · field_simp <;> ring
  · constructor
    · ring
    · field_simp <;> ring

theorem ch11_specialization :
    let q : ℝ := 1/(2*2)
    let r : ℝ := (1+2)/(2*2*3)
    let p := 3*q + 2*r
    (p,q,r) = ((5/4 : ℝ), (1/4 : ℝ), (1/4 : ℝ)) := by
  norm_num

theorem ch11_speed_bound (t x y : ℝ) :
    (2 + Real.cos t) * ch10_rate (5/4) (1/4) (1/4) x y ≤ -(x^2 + y^2) := by
  have he : ch10_rate (5/4) (1/4) (1/4) x y = -(x^2 + y^2) := by
    unfold ch10_rate
    ring
  rw [he]
  have hv : 0 ≤ 1 + Real.cos t := by linarith [Real.neg_one_le_cos t]
  have hs : 0 ≤ x^2 + y^2 := add_nonneg (sq_nonneg x) (sq_nonneg y)
  linarith [mul_nonneg hv hs]

/-!
## 12. Energy gain and the feedback denominator

Exercise 12.12 on page 320. Work with norms of signals on a finite
interval. The first two proofs use only norm inequalities, so they also
apply to square-integrable signals on each observation interval. A series
connection multiplies the bounds. A parallel connection uses the
triangle inequality before adding them.

For a stable scalar pole with decay rate a, the sharp candidate is
one over a. Completing the square in the storage coefficient p shows
that every smaller positive gain leaves a strictly positive residual.
No choice of storage coefficient can repair that failure.

Finally substitute the two error estimates into one another. The product
of the gains must be strictly below one so that division preserves the
inequality. Applying the estimates on every finite interval gives a
uniform bound there. The passage to an infinite interval uses monotone
convergence of the squared norms.
-/

section Gains
variable {E F G : Type*}
variable [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]

theorem ch12_series (f : E → F) (g : F → G) (a b : ℝ) (hb : 0 ≤ b)
    (hf : ∀ x, ‖f x‖ ≤ a * ‖x‖) (hg : ∀ y, ‖g y‖ ≤ b * ‖y‖) (x : E) :
    ‖g (f x)‖ ≤ (a*b) * ‖x‖ := by
  calc
    ‖g (f x)‖ ≤ b * ‖f x‖ := hg _
    _ ≤ b * (a * ‖x‖) := mul_le_mul_of_nonneg_left (hf x) hb
    _ = (a*b) * ‖x‖ := by ring

theorem ch12_parallel (f g : E → F) (a b : ℝ)
    (hf : ∀ x, ‖f x‖ ≤ a * ‖x‖) (hg : ∀ x, ‖g x‖ ≤ b * ‖x‖) (x : E) :
    ‖f x + g x‖ ≤ (a+b)*‖x‖ := by
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf x) (hg x))

end Gains

theorem ch12_sharp (a : ℝ) (ha : 0 < a) :
    -2*a*(1/a) + 1 + (1/a)^2/(1/a)^2 = 0 := by
  have ha' := ne_of_gt ha
  field_simp <;> ring

theorem ch12_impossible (a g p : ℝ) (ha : 0 < a) (hg : 0 < g) (ht : g < 1/a) :
    0 < -2*a*p + 1 + p^2/g^2 := by
  have hl : 0 < 1 - a*g := by linarith [(lt_div_iff₀ ha).mp ht]
  have he : -2*a*p + 1 + p^2/g^2 =
      (p - a*g^2)^2/g^2 + (1 - a*g)*(1 + a*g) := by
    have hg' := ne_of_gt hg
    field_simp <;> ring
  rw [he]
  exact add_pos_of_nonneg_of_pos (div_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_pos hl (by positivity))

theorem ch12_feedback (a b e f r s : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hprod : a*b < 1) (he : e ≤ r + b*f) (hf : f ≤ s + a*e) :
    e ≤ (r + b*s)/(1 - a*b) ∧ f ≤ (s + a*r)/(1 - a*b) := by
  have hp := sub_pos.mpr hprod
  constructor
  · apply (le_div_iff₀ hp).mpr
    linarith [mul_le_mul_of_nonneg_left hf hb]
  · apply (le_div_iff₀ hp).mpr
    linarith [mul_le_mul_of_nonneg_left he ha]

end AItoBit.Systems.Analysis

/-!
## Build the reachability columns before testing them

A control designer asks whether independent input amplitudes can generate
a specified displacement. The Kalman matrix collects the direction supplied
directly by the actuator and its successive images under the dynamics.
Its action takes one amplitude block per power in increasing order.

For Exercise 13.1 on page 347, we compute this action directly using real
tuples. Surjectivity proves full row rank by exhibiting coefficients for
every target. In each deficient case an equation describes the entire range,
and an excluded target shows that the equation is a genuine restriction.
The interpretation for continuous trajectories invokes Theorem 13.6 on
page 336. The formal proofs here establish the algebraic tests. They do
not derive the continuous trajectory theorem from the differential equation.
-/

namespace AItoBit.Systems.Kalman

abbrev Pair := ℝ × ℝ
abbrev Triple := ℝ × ℝ × ℝ

def columnsTwo {X U : Type*} [Add X] (A : X → X) (B : U → X) (p : U × U) : X :=
  B p.1 + A (B p.2)

def columnsThree {X U : Type*} [Add X] (A : X → X) (B : U → X)
    (p : U × U × U) : X :=
  B p.1 + A (B p.2.1) + A (A (B p.2.2))

noncomputable def decay (p : Pair) : Pair := (-p.1, -2*p.2)
noncomputable def repeatDecay (p : Pair) : Pair := (-p.1, -p.2)
noncomputable def coupled (p : Pair) : Pair := (p.1 + p.2, p.2)
noncomputable def shared (a : ℝ) : Pair := (a, a)
noncomputable def horizontal (a : ℝ) : Pair := (a, 0)

theorem reach_a : Function.Surjective (columnsTwo decay shared) := by
  rintro ⟨x, y⟩
  refine ⟨(2*x - y, x - y), ?_⟩
  change (2*x - y + -(x - y), 2*x - y + -2*(x - y)) = (x,y)
  simp only [Prod.mk.injEq]
  constructor <;> ring

/-!
## Two distinct causes of rank loss

In part b both entries of every column agree. Any point on the diagonal
is produced by the first column alone. In part c the actuator lies along
an invariant axis. Mixing columns can never supply the second coordinate.
-/

theorem reach_b_range (x y : ℝ) :
    (∃ p, columnsTwo repeatDecay shared p = (x,y)) ↔ x = y := by
  constructor
  · rintro ⟨⟨a,b⟩, h⟩
    change (a + -b, a + -b) = (x,y) at h
    rw [Prod.mk.injEq] at h
    exact h.1.symm.trans h.2
  · intro h
    refine ⟨(x,0), ?_⟩
    change (x + -(0 : ℝ), x + -(0 : ℝ)) = (x,y)
    simp [h]

theorem reach_b : ¬ Function.Surjective (columnsTwo repeatDecay shared) := by
  intro h
  exact one_ne_zero ((reach_b_range 1 0).mp (h (1,0)))

theorem reach_c_range (x y : ℝ) :
    (∃ p, columnsTwo coupled horizontal p = (x,y)) ↔ y = 0 := by
  constructor
  · rintro ⟨⟨a,b⟩, h⟩
    change (a + (b + 0), (0 : ℝ) + 0) = (x,y) at h
    simpa using (congrArg Prod.snd h).symm
  · rintro rfl
    refine ⟨(x,0), ?_⟩
    change (x + (0 + 0), (0 : ℝ) + 0) = (x, (0 : ℝ))
    simp

theorem reach_c : ¬ Function.Surjective (columnsTwo coupled horizontal) := by
  intro h
  exact one_ne_zero ((reach_c_range 0 1).mp (h (0,1)))

/-!
## Solving backwards in three dimensions

In part d the last column is the only one with a nonzero first entry.
Its coefficient must therefore be the requested first coordinate.
The next two equations give the other coefficients without division.
Part e supplies six coefficients for a vector of length three. Three
suffice. We leave the last three at zero and solve for the rest.
-/

noncomputable def chainMotion (p : Triple) : Triple :=
  (p.2.1, p.2.2, -6*p.1 - 11*p.2.1 - 6*p.2.2)

noncomputable def lastAxis (u : ℝ) : Triple := (0, 0, u)

noncomputable def threeRates (p : Triple) : Triple := (-p.1, -p.2.1, -2*p.2.2)

noncomputable def paired (u : Pair) : Triple := (u.1, u.2, u.1 + u.2)

theorem reach_d : Function.Surjective (columnsThree chainMotion lastAxis) := by
  rintro ⟨x,y,z⟩
  refine ⟨(z + 6*y + 11*x, y + 6*x, x), ?_⟩
  ext <;> simp [columnsThree, chainMotion, lastAxis] <;> ring

theorem reach_e : Function.Surjective (columnsThree threeRates paired) := by
  rintro ⟨x,y,z⟩
  refine ⟨((2*x + y - z, y), (x + y - z, 0), (0,0)), ?_⟩
  ext <;> simp [columnsThree, threeRates, paired] <;> ring

/-!
## Reconstruct a state from the rows

Exercise 14.1 on page 377 reverses the question. Stack the readings of the
state and its successive images. These rows act on a single unknown state.
Injectivity tests full column rank. For continuous time the rows represent
successive derivatives at zero, as discussed on pages 364 and 365. The
algebraic computations below use the rank criterion of Theorem 14.6.

In part a, subtracting two records gives two equations with distinct
weights. In part b only the sum can be measured, so every pair with
opposite coordinates is silent. In part c every pair on the first axis
is silent. In either deficient case we also display a collision.
-/

def rowsTwo {X Y : Type*} (A : X → X) (C : X → Y) (s : X) : Y × Y :=
  (C s, C (A s))

def rowsThree {X Y : Type*} (A : X → X) (C : X → Y) (s : X) : Y × Y × Y :=
  (C s, C (A s), C (A (A s)))

noncomputable def total (p : Pair) : ℝ := p.1 + p.2

theorem sense_a : Function.Injective (rowsTwo decay total) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  simp only [rowsTwo, decay, total, Prod.mk.injEq] at h ⊢
  obtain ⟨h₁,h₂⟩ := h
  constructor <;> linarith

theorem sense_b_kernel (x y : ℝ) :
    rowsTwo repeatDecay total (x,y) = (0,0) ↔ x + y = 0 := by
  simp only [rowsTwo, repeatDecay, total, Prod.mk.injEq]
  exact ⟨And.left, fun h => ⟨h, by linarith⟩⟩

theorem sense_b : ¬ Function.Injective (rowsTwo repeatDecay total) := by
  intro h
  have he := h (((sense_b_kernel 1 (-1)).mpr (by norm_num)).trans
    ((sense_b_kernel 0 0).mpr (by norm_num)).symm)
  exact one_ne_zero (congrArg Prod.fst he : (1 : ℝ) = 0)

theorem sense_c_kernel (x y : ℝ) :
    rowsTwo coupled Prod.snd (x,y) = (0,0) ↔ y = 0 := by
  simp [rowsTwo, coupled]

theorem sense_c : ¬ Function.Injective (rowsTwo coupled Prod.snd) := by
  intro h
  have he := h (show rowsTwo coupled Prod.snd (1,0) =
      rowsTwo coupled Prod.snd (0,0) from rfl)
  exact one_ne_zero (congrArg Prod.fst he : (1 : ℝ) = 0)

/-!
## When a repeated rate remains visible

In part d, read the first coordinate, then use it to eliminate the known
term from the next row. The third row completes the reconstruction.
In part e the first two readings contain a common unknown. The faster
decay of that common term lets us isolate it using just one additional
reading. Hence the two sensors resolve all three coordinates.
-/

noncomputable def sensorMotion (p : Triple) : Triple :=
  (-6*p.1 + p.2.1, -11*p.1 + p.2.2, -6*p.1)

noncomputable def twoSensors (p : Triple) : Pair :=
  (p.1 + p.2.2, p.2.1 + p.2.2)

theorem sense_d : Function.Injective (rowsThree sensorMotion Prod.fst) := by
  rintro ⟨x,y,z⟩ ⟨u,v,w⟩ h
  simp only [rowsThree, sensorMotion, Prod.mk.injEq] at h ⊢
  obtain ⟨h₁,h₂,h₃⟩ := h
  exact ⟨h₁, by linarith, by linarith⟩

theorem sense_e : Function.Injective (rowsThree threeRates twoSensors) := by
  rintro ⟨x,y,z⟩ ⟨u,v,w⟩ h
  simp only [rowsThree, threeRates, twoSensors, Prod.mk.injEq] at h ⊢
  obtain ⟨⟨h₁,h₂⟩, ⟨h₃,_⟩, _⟩ := h
  exact ⟨by linarith, by linarith, by linarith⟩

/-!
## The role of invertible dynamics

Exercises 13.4 and 14.6 on pages 347 and 377. At a fixed horizon the
state consists of free motion plus the response from rest. We derive
this identity by induction. An invertible state update makes free motion
onto, so the ability to cancel every free endpoint supplies every target
from rest. In the sensing problem only injectivity of free motion is
needed. If equal records imply equal endpoints, invertibility forces
equal starting states.
-/

section Horizon

variable {X U Y : Type*}

def drive [Add X] (A : X → X) (B : U → X) (s : X) (u : ℕ → U) : ℕ → X
  | 0 => s
  | t + 1 => A (drive A B s u t) + B (u t)

def record (A : X → X) (C : X → Y) (N : ℕ) (s : X) (t : Fin N) : Y :=
  C (A^[t.val] s)

theorem final_vs_initial (A : X → X) (C : X → Y) (N : ℕ)
    (hi : Function.Injective A) :
    (∀ x y, record A C N x = record A C N y → A^[N] x = A^[N] y) ↔
      Function.Injective (record A C N) := by
  constructor
  · intro h x y he
    exact hi.iterate N (h x y he)
  · intro h x y he
    exact congrArg (A^[N]) (h he)

variable [AddCommGroup X] [Module ℝ X]

theorem split_motion (A : X →ₗ[ℝ] X) (B : U → X) (s : X) (u : ℕ → U) (N : ℕ) :
    drive A B s u N = A^[N] s + drive A B 0 u N := by
  induction N with
  | zero => exact (add_zero s).symm
  | succ N ih =>
    change A (drive A B s u N) + B (u N) =
      A^[N.succ] s + (A (drive A B 0 u N) + B (u N))
    rw [ih, Function.iterate_succ_apply', map_add, add_assoc]

theorem null_vs_reach (A : X →ₗ[ℝ] X) (B : U → X) (N : ℕ)
    (ha : Function.Surjective A) :
    (∀ x, ∃ u, drive A B x u N = 0) ↔
      (∀ y, ∃ u, drive A B 0 u N = y) := by
  constructor
  · intro h y
    obtain ⟨x, hx⟩ := ha.iterate N (-y)
    obtain ⟨u, hu⟩ := h x
    rw [split_motion, hx] at hu
    exact ⟨u, add_left_cancel (hu.trans (neg_add_cancel y).symm)⟩
  · intro h x
    obtain ⟨u, hu⟩ := h (-(A^[N] x))
    exact ⟨u, by rw [split_motion, hu, add_neg_cancel]⟩

end Horizon

/-!
## A singular update that forgets everything

Take the zero transition on the plane. The actuator writes its scalar
input to the first coordinate, and the sensor reads that coordinate.
Both devices respond to a unit signal. Two zero inputs erase any state,
yet starting from rest can never produce a nonzero second coordinate.
Every free endpoint after two updates is zero. Initial states differing
only in the second coordinate produce the same record at every horizon.
-/

noncomputable def reset (_ : Pair) : Pair := (0,0)

theorem active_devices :
    horizontal 1 ≠ 0 ∧ ((1,0) : Pair).1 ≠ 0 := by
  exact ⟨fun h => one_ne_zero (congrArg Prod.fst h : (1 : ℝ) = 0), one_ne_zero⟩

theorem reset_stops (s : Pair) :
    drive reset horizontal s (fun _ => 0) 2 = 0 := by
  change (0 : Pair) + 0 = 0
  exact zero_add _

theorem reset_misses (N : ℕ) (u : ℕ → ℝ) :
    drive reset horizontal 0 u N ≠ (0,1) := by
  have h : (drive reset horizontal 0 u N).2 = 0 := by
    cases N with
    | zero => rfl
    | succ t => exact zero_add (0 : ℝ)
  intro he
  rw [he] at h
  exact one_ne_zero h

theorem reset_reconstructible (x y : Pair)
    (_he : record reset Prod.fst 2 x = record reset Prod.fst 2 y) :
    reset^[2] x = reset^[2] y := by
  rfl

theorem reset_hidden (N : ℕ) : ¬ Function.Injective (record reset Prod.fst N) := by
  intro hi
  have he : record reset Prod.fst N (0,1) = record reset Prod.fst N (0,0) := by
    funext t
    unfold record
    cases t.val with
    | zero => rfl
    | succ k => simp only [Function.iterate_succ_apply', reset]
  exact one_ne_zero (congrArg Prod.snd (hi he) : (1 : ℝ) = 0)

end AItoBit.Systems.Kalman

/-!
## A sensor that misses one decaying mode

Exercise 15.6 on printed page 402. Use coordinates in the order of the
two visible directions followed by the hidden one. The first two columns
are the first and third standard vectors. The last column is the vector
with entries one, minus one and minus one. The inverse coordinate map
below recovers the three coefficients from a physical state.

In these coordinates the dynamics are diagonal. The sensor adds the first
two coordinates. A zero reading together with a zero first derivative
already forces both visible coordinates to vanish. The second derivative
adds no constraint. The remaining eigenvalue is minus two, so the pair
is detectable even though the last coordinate cannot be recovered.
-/

namespace AItoBit.Systems.Feedback

noncomputable section

def ch15_plant (x : ℝ × ℝ × ℝ) :=
  (-x.1 + x.2.1, -2*x.2.1, x.2.1 - 3*x.2.2)

def ch15_read (x : ℝ × ℝ × ℝ) := x.1 + x.2.2

def ch15_basis (z : ℝ × ℝ × ℝ) := (z.1 + z.2.2, -z.2.2, z.2.1 - z.2.2)

def ch15_coords (x : ℝ × ℝ × ℝ) := (x.1 + x.2.1, x.2.2 - x.2.1, -x.2.1)

theorem ch15_inverse (x : ℝ × ℝ × ℝ) :
    ch15_basis (ch15_coords x) = x ∧ ch15_coords (ch15_basis x) = x := by
  constructor
  · apply Prod.ext
    · dsimp [ch15_basis, ch15_coords] <;> ring
    · apply Prod.ext <;> dsimp [ch15_basis, ch15_coords] <;> ring
  · apply Prod.ext
    · dsimp [ch15_basis, ch15_coords] <;> ring
    · apply Prod.ext <;> dsimp [ch15_basis, ch15_coords] <;> ring

theorem ch15_blocks (a b c : ℝ) :
    ch15_coords (ch15_plant (ch15_basis (a,b,c))) = (-a,-3*b,-2*c) ∧
    ch15_read (ch15_basis (a,b,c)) = a+b := by
  constructor
  · apply Prod.ext
    · dsimp [ch15_coords, ch15_plant, ch15_basis]
      ring
    · apply Prod.ext <;> dsimp [ch15_coords, ch15_plant, ch15_basis] <;> ring
  · dsimp [ch15_read, ch15_basis]
    ring

theorem ch15_unseen (a b c : ℝ) :
    let x := ch15_basis (a,b,c)
    (ch15_read x = 0 ∧ ch15_read (ch15_plant x) = 0 ∧
      ch15_read (ch15_plant (ch15_plant x)) = 0) ↔ a = 0 ∧ b = 0 := by
  dsimp [ch15_read, ch15_plant, ch15_basis]
  constructor
  · rintro ⟨h, j, _⟩
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, ?_, ?_⟩ <;> ring

theorem ch15_hidden_mode (c : ℝ) :
    ch15_plant (ch15_basis (0,0,c)) = ch15_basis (0,0,-2*c) ∧ (-2 : ℝ) < 0 := by
  constructor
  · apply Prod.ext
    · dsimp [ch15_plant, ch15_basis]
      ring
    · apply Prod.ext <;> dsimp [ch15_plant, ch15_basis] <;> ring
  · norm_num

/-!
## Two states recovered from six measurements

Exercise 16.5 on printed page 428 uses the data of Example 16.2 on page
411. In each Hankel array, the last row is minus twice the first row minus
three times the second row. The leading minor of the unshifted array is
minus four. That gives two independent rows and a recipe for a full rank
factorization.

Use the first two rows for the reachability factor. The observation
factor appends the dependent third row. Its left inverse drops the third
coordinate. For a right inverse of the reachability factor, solve the
leading two equations with the last input fixed to zero. Checking the
maps on arbitrary vectors verifies the complete matrix identities.
-/

def ch16_reach (z : ℝ × ℝ × ℝ) :=
  (2*z.2.1 - 6*z.2.2, 2*z.1 - 6*z.2.1 + 14*z.2.2)

def ch16_observe (x : ℝ × ℝ) := (x.1, x.2, -2*x.1 - 3*x.2)

def ch16_left (z : ℝ × ℝ × ℝ) := (z.1, z.2.1)

def ch16_right (x : ℝ × ℝ) := ((3*x.1 + x.2)/2, x.1/2, (0 : ℝ))

def ch16_shift (z : ℝ × ℝ × ℝ) :=
  (2*z.1 - 6*z.2.1 + 14*z.2.2, -6*z.1 + 14*z.2.1 - 30*z.2.2,
    14*z.1 - 30*z.2.1 + 62*z.2.2)

def ch16_update (x : ℝ × ℝ) := (x.2, -2*x.1 - 3*x.2)

theorem ch16_hankel (a b c : ℝ) :
    ch16_observe (ch16_reach (a,b,c)) =
      (2*b-6*c, 2*a-6*b+14*c, -6*a+14*b-30*c) := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · dsimp [ch16_observe, ch16_reach]
      ring

theorem ch16_inverses (x : ℝ × ℝ) :
    ch16_left (ch16_observe x) = x ∧ ch16_reach (ch16_right x) = x := by
  refine ⟨rfl, ?_⟩
  apply Prod.ext <;> dsimp [ch16_reach, ch16_right] <;> ring

theorem ch16_compress (x : ℝ × ℝ) :
    ch16_left (ch16_shift (ch16_right x)) = ch16_update x := by
  apply Prod.ext <;> dsimp [ch16_left, ch16_shift, ch16_right, ch16_update] <;> ring

theorem ch16_shifted (z : ℝ × ℝ × ℝ) :
    ch16_observe (ch16_update (ch16_reach z)) = ch16_shift z := by
  apply Prod.ext
  · rfl
  · apply Prod.ext <;>
      dsimp [ch16_observe, ch16_update, ch16_reach, ch16_shift] <;> ring

/-!
Read the input column from the reachability factor and the output row
from the observation factor. To compare with the tank model, reconstruct
the average tank level by adding half the second coordinate to the first.
The first coordinate alone gives the sump level. The intertwining identity
checks the dynamics, and the final two tests check the input and readout.
-/

def ch16_tanks (x : ℝ × ℝ) := (-x.1, 2*x.1 - 2*x.2)
def ch16_toTanks (x : ℝ × ℝ) := (x.1 + x.2/2, x.1)
def ch16_fromTanks (x : ℝ × ℝ) := (x.2, 2*x.1 - 2*x.2)

theorem ch16_change (x : ℝ × ℝ) :
    ch16_toTanks (ch16_fromTanks x) = x ∧ ch16_fromTanks (ch16_toTanks x) = x := by
  constructor <;> apply Prod.ext <;> dsimp [ch16_toTanks, ch16_fromTanks] <;> ring

theorem ch16_similarity (x : ℝ × ℝ) :
    ch16_tanks (ch16_toTanks x) = ch16_toTanks (ch16_update x) := by
  apply Prod.ext <;> dsimp [ch16_tanks, ch16_toTanks, ch16_update] <;> ring

theorem ch16_io (x : ℝ × ℝ) :
    ch16_reach (1,0,0) = (0,2) ∧ ch16_toTanks (0,2) = (1,0) ∧
    (ch16_observe x).1 = (ch16_toTanks x).2 := by
  norm_num [ch16_reach, ch16_observe, ch16_toTanks]

/-!
## Keeping one pole fixed

Exercise 17.1 on printed page 456. Expand the determinant after adding
the same feedback row to both rows of the diagonal plant. Testing at
minus two kills every term except the one in the first gain. The second
test at zero fixes the other gain. Substitution then checks the polynomial
at every argument.

For the independent calculation by Ackermann's formula, the last row of
the inverse reachability matrix must send the input to zero and its first
image to one. The desired polynomial on the original diagonal plant has
diagonal entries zero and the square of nineteen tenths. Negating
the row product recovers the same gain.
-/

def ch17_poly (p q s : ℝ) :=
  (s+2-p)*(s+1/10-q) - p*q

theorem ch17_at_pole (p q : ℝ) : ch17_poly p q (-2) = 19*p/10 := by
  unfold ch17_poly
  ring

theorem ch17_repeated (p q : ℝ) :
    (∀ s : ℝ, ch17_poly p q s = (s+2)^2) ↔ p = 0 ∧ q = -19/10 := by
  constructor
  · intro h
    have e := h (-2)
    rw [ch17_at_pole] at e
    have hp : p = 0 := by linarith
    have f := h 0
    rw [hp] at f
    unfold ch17_poly at f
    exact ⟨hp, by linarith⟩
  · rintro ⟨rfl, rfl⟩ s
    unfold ch17_poly
    ring

theorem ch17_ackermann :
    let a : ℝ := -10/19
    let b : ℝ := 10/19
    a+b = 0 ∧ -2*a-b/10 = 1 ∧
      (-(a*(-2+2)^2), -(b*(-1/10+2)^2)) = (0, -19/10) := by
  norm_num

/-!
## A sign condition on proportional feedback

Exercise 17.2 on printed page 456 uses position and velocity in that
order. Their derivatives are velocity and the applied force minus position
minus one fifth of velocity. This is the companion form with the input
in the last coordinate. The two feedback gains change the constant and
linear coefficients independently.

Part d needs a qualification. With a nonnegative proportional gain, the
natural frequency cannot decrease and the damping ratio cannot increase
when the derivative gain is zero. Allowing a negative proportional gain
changes the answer. Taking minus three quarters leaves positive stiffness
and doubles the damping ratio. The last check records that counterexample.
-/

def ch17_oscillator (p d s : ℝ) := s*(s+1/5+d) + (1+p)

theorem ch17_state (x v p d : ℝ) :
    (v, -x-v/5 + (-p*x-d*v)) = (v, -(1+p)*x - (1/5+d)*v) := by
  apply Prod.ext
  · rfl
  · dsimp
    ring

theorem ch17_design (w z s : ℝ) :
    ch17_oscillator (w^2-1) (2*z*w-1/5) s = s^2+2*z*w*s+w^2 := by
  unfold ch17_oscillator
  ring

theorem ch17_specification (s : ℝ) :
    ch17_oscillator 3 (9/5) s = s^2 + 2*(1/2)*2*s + 2^2 := by
  unfold ch17_oscillator
  ring

theorem ch17_ratio (p w z : ℝ) (hp : 0 ≤ p) (hw : 0 < w)
    (hf : w^2 = 1+p) (hz : 2*z*w = 1/5) : z ≤ 1/10 := by
  have hw1 : 1 ≤ w := by
    by_contra h
    nlinarith [mul_pos (sub_pos.mpr (lt_of_not_ge h)) (show 0 < 1+w by linarith)]
  by_contra h
  nlinarith [mul_pos (sub_pos.mpr (lt_of_not_ge h)) hw]

theorem ch17_counterexample (s : ℝ) :
    ch17_oscillator (-3/4) 0 s = s^2 + 2*(1/5)*(1/2)*s + (1/2)^2 ∧
    (0 : ℝ) < 1/2 ∧ (1/10 : ℝ) < 1/5 := by
  constructor
  · unfold ch17_oscillator
    ring
  · norm_num

/-!
## What does one extra measurement buy?

Exercise 18.7 on printed page 481 uses the sampled cart of Example 18.7
on page 479. The error is the estimate minus the state. If the new
measurement is already available, first predict and then subtract the
predicted position error from both components. The current observer gain
therefore has both entries equal to one. The remaining velocity
error is the negative of the previous position error. One more update
removes it.

For the prediction observer, subtract the correction before moving to the
next measurement. The determinant test at zero and one fixes the two
gains for a repeated pole at one half.
-/

def ch18_current (e : ℝ × ℝ) :=
  let r := e.1 + e.2
  (r-r, e.2-r)

theorem ch18_current_error (q v : ℝ) :
    ch18_current (q,v) = (0,-q) ∧ ch18_current (ch18_current (q,v)) = (0,0) := by
  constructor <;> apply Prod.ext <;> dsimp [ch18_current] <;> ring

def ch18_predictionPoly (a b s : ℝ) := (s-1+a)*(s-1)+b

theorem ch18_prediction_gain (a b : ℝ) :
    (∀ s : ℝ, ch18_predictionPoly a b s = (s-1/2)^2) ↔ a = 1 ∧ b = 1/4 := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    unfold ch18_predictionPoly at h0 h1
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩ s
    unfold ch18_predictionPoly
    ring

/-!
The four entries of a record are position, velocity and the two error
components. The feedback uses the estimated state. A zero estimate delays
the first move by one tick. At the second tick the estimate is exact but
the state still needs two moves. With the true state available from the
beginning the same regulator needs only two moves in total.
-/

def ch18_control (z : ℝ × ℝ × ℝ × ℝ) :=
  -(z.1 + z.2.2.1) - 3/2*(z.2.1 + z.2.2.2)

def ch18_step (z : ℝ × ℝ × ℝ × ℝ) :=
  let u := ch18_control z
  let e := z.2.2.2 - z.2.2.1
  (z.1 + z.2.1 + u/2, z.2.1 + u, e, e)

theorem ch18_estimated :
    let z := ((1 : ℝ), (0 : ℝ), (-1 : ℝ), (0 : ℝ))
    ch18_control z = 0 ∧ ch18_step z = (1,0,1,1) ∧
    ch18_control (1,0,1,1) = -7/2 ∧ ch18_step (1,0,1,1) = (-3/4,-7/2,0,0) ∧
    ch18_control (-3/4,-7/2,0,0) = 6 ∧ ch18_step (-3/4,-7/2,0,0) = (-5/4,5/2,0,0) ∧
    ch18_control (-5/4,5/2,0,0) = -5/2 ∧ ch18_step (-5/4,5/2,0,0) = (0,0,0,0) := by
  norm_num [ch18_step, ch18_control]

theorem ch18_full_state :
    ch18_control (1,0,0,0) = -1 ∧ ch18_step (1,0,0,0) = (1/2,-1,0,0) ∧
    ch18_control (1/2,-1,0,0) = 1 ∧ ch18_step (1/2,-1,0,0) = (0,0,0,0) := by
  norm_num [ch18_step, ch18_control]

/-!
## A controller that remembers an offset

Exercise 19.2 on printed page 509. With no disturbance, holding the cart
at the reference requires zero velocity and zero input. Position feedback
of minus one therefore requires a feedforward gain of one. A constant
force shifts the resulting equilibrium by exactly that force. In particular,
the reference minus the observed position equals the negative of the force.

Use the integral of position minus reference as the third state, following
Definition 19.3 on page 492. Before feedback the drift takes position,
velocity and integral to velocity, zero and position. Its successive images
of the input column permute the coordinate basis. The reachability map
is therefore its own inverse.
-/

theorem ch19_regulator (q v u r : ℝ) :
    ((v, u, q) = (0, 0, r)) ↔ q = r ∧ v = 0 ∧ u = 0 := by
  constructor
  · intro e
    exact ⟨congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) e,
           congrArg Prod.fst e, congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) e⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

theorem ch19_feedforward (n : ℝ) :
    (∀ r : ℝ, -r - 2*0 + n*r = 0) ↔ n = 1 := by
  constructor
  · intro h
    linarith [h 1]
  · rintro rfl r
    ring

theorem ch19_offset (q v r d : ℝ) :
    (v = 0 ∧ -q-2*v+r+d = 0) ↔ v = 0 ∧ r-q = -d := by
  constructor <;> rintro ⟨hv, h⟩ <;> exact ⟨hv, by linarith⟩

def ch19_drift (x : ℝ × ℝ × ℝ) := (x.2.1, (0 : ℝ), x.1)

theorem ch19_columns :
    let b := ((0 : ℝ), (1 : ℝ), (0 : ℝ))
    ch19_drift b = (1,0,0) ∧ ch19_drift (ch19_drift b) = (0,0,1) :=
  ⟨rfl, rfl⟩

theorem ch19_reachable (q v s : ℝ) :
    ∃ a b c : ℝ, a • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
      b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
      c • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) = (q,v,s) := by
  refine ⟨v,q,s,?_⟩
  simp [Prod.smul_mk, Prod.mk_add_mk]

/-!
Expand the characteristic determinant along its first row. Matching the
cube with root minus one gives gains minus three on position and velocity
and minus one on the integral. The integrator stops changing only at
the reference. Its equilibrium stores the correction that balances both
the unknown force and the position term of the feedback.
-/

def ch19_det (p v i s : ℝ) := s*((s-v)*s) + ((-p)*s - (-i)*(-1))

theorem ch19_placement (s : ℝ) : ch19_det (-3) (-3) (-1) s = (s+1)^3 := by
  unfold ch19_det
  ring

theorem ch19_equilibrium (q v z r d : ℝ) :
    (v = 0 ∧ -3*q-3*v-z+d = 0 ∧ q-r = 0) ↔
      q = r ∧ v = 0 ∧ z = d-3*r := by
  constructor
  · rintro ⟨hv, hu, hi⟩
    exact ⟨by linarith, hv, by linarith⟩
  · rintro ⟨hq, hv, hz⟩
    exact ⟨hv, by linarith, by linarith⟩

end
end AItoBit.Systems.Feedback

/-!
## A finite regulator with an independent cost check

Exercise 20.3, page 526. Let p denote the value coefficient at the next
time. Holding the current state fixed leaves a scalar quadratic in the
control. Completing the square gives both the minimizing gain and the
coefficient to pass to the preceding time. The multiplier on the square
is strictly positive even if the terminal state costs nothing.

Start the recursion at the terminal weight. The first lemma ensures that
nonnegative weights keep every iterate nonnegative. For two decisions we
work backwards from terminal coefficient one. This
gives three at the intermediate time and four at the start. In forward
time the first input is negative three halves and the second is negative
one half. A separate identity decomposes the total cost for every pair
of inputs, providing a check on the direction of the recursion.
-/

namespace AItoBit.Systems.Regulation
noncomputable section

def valueStep (a q r p : ℝ) : ℝ := q + a^2*r*p/(r+p)
def gainStep (a r p : ℝ) : ℝ := -a*p/(r+p)

theorem value_nonnegative (a q r p : ℝ) (hq : 0 ≤ q) (hr : 0 < r) (hp : 0 ≤ p) :
    0 ≤ valueStep a q r p := by
  unfold valueStep
  positivity

theorem one_stage (a q r p x u : ℝ) (hr : 0 < r) (hp : 0 ≤ p) :
    q*x^2 + r*u^2 + p*(a*x+u)^2 =
      valueStep a q r p * x^2 + (r+p)*(u-gainStep a r p*x)^2 := by
  have h := add_pos_of_pos_of_nonneg hr hp
  unfold valueStep gainStep
  field_simp
  <;> ring

theorem unique_decision (a q r p x u : ℝ) (hr : 0 < r) (hp : 0 ≤ p) :
    q*x^2 + r*u^2 + p*(a*x+u)^2 ≤ valueStep a q r p * x^2 ↔
      u = gainStep a r p*x := by
  rw [one_stage a q r p x u hr hp]
  constructor
  · intro h
    by_contra hn
    have := mul_pos (add_pos_of_pos_of_nonneg hr hp)
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
    linarith
  · intro h
    rw [h, sub_self]
    simp

theorem backward_pass :
    valueStep 2 1 1 1 = 3 ∧ valueStep 2 1 1 3 = 4 ∧
    gainStep 2 1 1 = -1 ∧ gainStep 2 1 3 = -3/2 := by
  norm_num [valueStep, gainStep]

def twoStepCost (u v : ℝ) : ℝ :=
  1 + u^2 + (2+u)^2 + v^2 + (2*(2+u)+v)^2

theorem direct_check :
    (2 + (-3/2) : ℝ) = 1/2 ∧ gainStep 2 1 1 * (1/2) = -1/2 ∧
    (2*(1/2) - 1/2 : ℝ) = 1/2 ∧ twoStepCost (-3/2) (-1/2) = 4 := by
  norm_num [gainStep, twoStepCost]

theorem two_step_gap (u v : ℝ) :
    twoStepCost u v = 4 + 4*(u+3/2)^2 + 2*(v+2+u)^2 := by
  unfold twoStepCost
  ring

/-!
## Two algebraic roots lead to different dynamics

Exercise 21.1, page 548. Keep the denominator visible when clearing it.
The feedback equation is only defined on the domain where that factor
is nonzero. Its quadratic has positive leading coefficient and negative
constant term. We first prove the root selection rule for this general
sign pattern. Completing the square gives two candidates. The radical
exceeds the absolute value of the linear coefficient, leaving precisely
one positive candidate.

In the numerical system the roots straddle zero, and both satisfy the
algebraic equation. Substitution into the state update distinguishes
them. The negative root produces a multiplier above one.
-/

theorem root_selection (d e f : ℝ) (hd : 0 < d) (hf : 0 < f) :
    ∃! p : ℝ, 0 < p ∧ d*p^2 + e*p - f = 0 := by
  let z := Real.sqrt (e^2 + 4*d*f)
  have hz : z^2 = e^2 + 4*d*f := Real.sq_sqrt (by positivity)
  have h0 : 0 ≤ z := Real.sqrt_nonneg _
  have lt : |e| < z := by
    apply (sq_lt_sq₀ (abs_nonneg _) h0).mp
    rw [sq_abs, hz]
    linarith [mul_pos hd hf]
  have h1 : e < z := (le_abs_self e).trans_lt lt
  have h2 : -e < z := (neg_le_abs e).trans_lt lt
  refine ⟨(z-e)/(2*d), ⟨div_pos (sub_pos.mpr h1) (by positivity), ?_⟩, ?_⟩
  · field_simp
    <;> nlinarith [hz]
  · rintro p ⟨hp, he⟩
    have fact : (2*d*p + e - z) * (2*d*p + e + z) = 0 := by
      linarith only [hz, congrArg (fun y : ℝ => 4*d*y) he]
    have hpos : 0 < 2*d*p + e + z := by linarith [mul_pos hd hp]
    have heq := (mul_eq_zero.mp fact).resolve_right hpos.ne'
    apply (eq_div_iff (by positivity : 2*d ≠ 0)).mpr
    linarith

def fixedPoint (a b q r p : ℝ) : Prop :=
  p = q + a^2*p - (a*b*p)^2/(r+b^2*p)

theorem scalar_dare (a b q r p : ℝ) (h : r+b^2*p ≠ 0) :
    fixedPoint a b q r p ↔ b^2*p^2 + (r-q*b^2-a^2*r)*p - q*r = 0 := by
  unfold fixedPoint
  have rearrange (x y z : ℝ) : x = y - z ↔ z = y - x := by
    constructor <;> intro he <;> linarith
  rw [rearrange, div_eq_iff h]
  constructor <;> intro he <;> linarith

theorem positive_value (a b q r : ℝ) (hb : b ≠ 0) (hq : 0 < q) (hr : 0 < r) :
    ∃! p : ℝ, 0 < p ∧ fixedPoint a b q r p := by
  obtain ⟨p, ⟨hp, he⟩, only⟩ := root_selection (b^2) (r-q*b^2-a^2*r) (q*r)
    (sq_pos_of_ne_zero hb) (mul_pos hq hr)
  refine ⟨p, ⟨hp, (scalar_dare a b q r p (by positivity)).mpr he⟩, ?_⟩
  rintro t ⟨ht, ht'⟩
  exact only t ⟨ht, (scalar_dare a b q r t (by positivity)).mp ht'⟩

theorem multiplier (a b r p : ℝ) (h : r+b^2*p ≠ 0) :
    a + b * (-(a*b*p)/(r+b^2*p)) = a*r/(r+b^2*p) := by
  field_simp
  <;> ring

theorem two_branches :
    let z := Real.sqrt 5
    fixedPoint 2 1 1 1 (2+z) ∧ fixedPoint 2 1 1 1 (2-z) ∧
    2-z < 0 ∧ 2/(3+z) = (3-z)/2 ∧ 2/(3-z) = (3+z)/2 ∧
    0 < (3-z)/2 ∧ (3-z)/2 < 1 ∧ 1 < (3+z)/2 := by
  let z := Real.sqrt 5
  have hz : z^2 = 5 := Real.sq_sqrt (by norm_num)
  have hn : 0 ≤ z := Real.sqrt_nonneg _
  have h2 : 2 < z := (sq_lt_sq₀ (by norm_num) hn).mp (by linarith)
  have h3 : z < 3 := (sq_lt_sq₀ hn (by norm_num)).mp (by linarith)
  change fixedPoint 2 1 1 1 (2+z) ∧ fixedPoint 2 1 1 1 (2-z) ∧
    2-z < 0 ∧ 2/(3+z) = (3-z)/2 ∧ 2/(3-z) = (3+z)/2 ∧
    0 < (3-z)/2 ∧ (3-z)/2 < 1 ∧ 1 < (3+z)/2
  rw [scalar_dare _ _ _ _ _ (by linarith), scalar_dare _ _ _ _ _ (by linarith)]
  rw [div_eq_iff (show 3 + z ≠ 0 by linarith), div_eq_iff (show 3 - z ≠ 0 by linarith)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-!
## A differential equation read backwards

Exercise 22.1, page 566. In continuous time the value coefficient ends at
the terminal weight. Its negative derivative is the state weight plus
twice the drift times the coefficient, less the squared coefficient
divided by the input weight. The feedback gain is minus the coefficient
divided by the input weight. The first identity is the scalar completion
of the square along a trajectory, with the derivative expanded.

For unit drift, weight three on the state and unit input weight, write
the solution in terms of an exponential of the remaining time. We check
the derivative and terminal condition directly. The optimality conclusion
uses Theorem 22.1 of the reference. Over the unit interval the input is
the negative of the displayed coefficient times the current state. The
minimum cost is the initial coefficient times the initial state squared.
The passage from the differential identity to the general integral
optimality theorem is outside this calculation.
-/

theorem differential_square (a q r p x u : ℝ) (hr : 0 < r) :
    q*x^2 + r*u^2 - (q + 2*a*p - p^2/r)*x^2 + 2*p*x*(a*x+u) =
      r*(u + p/r*x)^2 := by
  field_simp
  <;> ring

def horizonValue (T t : ℝ) : ℝ :=
  3*(1 - Real.exp (-4*(T-t))) / (1 + 3*Real.exp (-4*(T-t)))

theorem terminal_zero (T : ℝ) : horizonValue T T = 0 := by
  simp [horizonValue]

theorem value_derivative (T t : ℝ) :
    HasDerivAt (horizonValue T)
      (-(3 + 2*horizonValue T t - horizonValue T t ^ 2)) t := by
  have he : HasDerivAt (fun s : ℝ => Real.exp (-4*(T-s)))
      (Real.exp (-4*(T-t)) * 4) t := by
    convert (((hasDerivAt_id' t).const_sub T).const_mul (-4)).exp using 1
    <;> ring
  have hd : 1 + 3*Real.exp (-4*(T-t)) ≠ 0 := by positivity
  have hn := (he.const_sub 1).const_mul 3
  have hb := (he.const_mul 3).const_add 1
  unfold horizonValue
  convert hn.div hb hd using 1
  <;> field_simp <;> ring

theorem unit_interval (x₀ : ℝ) :
    horizonValue 1 0 * x₀^2 =
      3*(1 - Real.exp (-4))/(1+3*Real.exp (-4))*x₀^2 := by
  simp [horizonValue]

open Filter Topology

theorem long_horizon :
    Tendsto (fun T => horizonValue T 0) atTop (nhds 3) := by
  have h : Tendsto (fun T : ℝ => Real.exp (-(4*T))) atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4))
  have g : Tendsto (fun z : ℝ => 3*(1-z)/(1+3*z)) (nhds 0) (nhds 3) := by
    have hc : ContinuousAt (fun z : ℝ => 3*(1-z)/(1+3*z)) 0 := by
      fun_prop (disch := norm_num)
    simpa using hc.tendsto
  simpa only [Function.comp_def, horizonValue, sub_zero, neg_mul] using g.comp h

theorem stabilizing_limit :
    (3 : ℝ) + 2*1*3 - 3^2/1 = 0 ∧ (-3/1 : ℝ) = -3 ∧
    (1 : ℝ) + (-3) = -2 ∧ (-2 : ℝ) < 0 ∧ (0 : ℝ) < 1 := by norm_num

end
end AItoBit.Systems.Regulation

/-!
## A three-outcome experiment

Exercise 23.1, page 596. Each coordinate has mean zero. We compute four
entries, in row order, so the second moment and the covariance can be
checked against one another. The sum of the two diagonal entries must
match the average squared length. The difference of the two coordinates
has variance equal to the sum of those entries less both cross terms.
Computing it from the three observations gives an independent check.
-/

namespace AItoBit.Systems.Moments
noncomputable section

abbrev Sample := ℝ × ℝ

def avg (f : Sample → ℝ) : ℝ := (f (2,0) + f (0,2) + f (-2,-2))/3
def cov (f g : Sample → ℝ) : ℝ :=
  avg (fun z => (f z - avg f)*(g z - avg g))

theorem sample_moments :
    (avg Prod.fst, avg Prod.snd) = (0,0) ∧
    (avg (fun z => z.1*z.1), avg (fun z => z.1*z.2),
     avg (fun z => z.2*z.1), avg (fun z => z.2*z.2)) = (8/3,4/3,4/3,8/3) ∧
    (cov Prod.fst Prod.fst, cov Prod.fst Prod.snd,
     cov Prod.snd Prod.fst, cov Prod.snd Prod.snd) = (8/3,4/3,4/3,8/3) := by
  norm_num [avg, cov]

theorem sample_energy :
    avg (fun z => z.1^2 + z.2^2) = 16/3 ∧
    avg (fun z => z.1^2 + z.2^2) = cov Prod.fst Prod.fst + cov Prod.snd Prod.snd := by
  norm_num [avg, cov]

theorem difference_variance :
    let d := fun z : Sample => z.1 - z.2
    avg d = 0 ∧ cov d d = 8/3 ∧
    cov d d = cov Prod.fst Prod.fst - cov Prod.fst Prod.snd -
      cov Prod.snd Prod.fst + cov Prod.snd Prod.snd := by
  norm_num [avg, cov]

end
end AItoBit.Systems.Moments

namespace AItoBit.Systems.Estimation
noncomputable section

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
end AItoBit.Systems.Estimation
