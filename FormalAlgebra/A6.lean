import Math3.A6

/-!
# Modules — formal edition

Modules extend linear algebra from fields to rings. Relations among generators now carry information that dimension alone cannot capture. The chapters develop maps, exact sequences and constructions that preserve this information.

Editorial reading guide by AItoBit Mathematics Series. Formal source by Duc-Tam Nguyen and contributors, Math 3.0, Apache 2.0. The chapter code below is a reading copy with comments removed. Follow each source link for the complete original file and its notices. Coverage follows the pinned formal corpus. Exercises outside that corpus remain to be audited.
-/

/-!
## A6 Chapter 1: Modules over rings

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A6/Ch01ModulesOverRings.lean) · 20 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves results of Chapter 1 of the volume A6.

* Left and right modules, the opposite ring, bimodules and modules over `ℤ/n`.
* Modules over `k[x, y]`, over a group algebra and over the Weyl algebra.
* The endomorphism ring, `End_R(R) ≅ Rᵐᵒᵖ` and `End_R(R^n) ≅ M_n(Rᵐᵒᵖ)`.
* Direct summands and idempotents.
* Representations of quivers, and the counts for one arrow.
* Invariant basis number: matrices, division rings, commutative rings, and a ring `R ≅ R^2`.

Not stated here: parts 2 and 3 of `prop:lmod-commuting-pairs`, the converse direction of
`prop:lmod-group-action`, the path algebra and `prop:lmod-quiver-modules` (Mathlib has no path
algebra of a quiver), the direct sum splitting of `prop:lmod-two-vertex`, the loops of the
algorithms `alg:lmod-submodules` and `alg:lmod-commutant`, and the vector space of countable
dimension of `prop:lmod-no-ibn`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
import Mathlib.LinearAlgebra.InvariantBasisNumber
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Combinatorics.Quiver.Basic
import Math3.Core

 

namespace Math3.A6

open Module

section ZMod

 

@[book "prop:lmod-zn-modules"]
theorem zn_modules_book (n : ℕ) (A : Type*) [AddCommGroup A] :
    (∀ [Module (ZMod n) A] (a : A), n • a = 0) ∧
    (∀ [Module (ZMod n) A] (k : ℤ) (a : A), (k : ZMod n) • a = k • a) ∧
    ∀ _ : ∀ a : A, n • a = 0, ∃ P : Module (ZMod n) A,
      ∀ (k : ℤ) (a : A), (letI := P; (k : ZMod n) • a) = k • a := by
  refine ⟨?_, ?_, fun h => ⟨AddCommGroup.zmodModule h, fun k a => ?_⟩⟩
  · intro _ a
    rw [← Nat.cast_smul_eq_nsmul (ZMod n), ZMod.natCast_self, zero_smul]
  · intro _ k a
    exact Int.cast_smul_eq_zsmul (ZMod n) k a
  · let _ := AddCommGroup.zmodModule h
    exact Int.cast_smul_eq_zsmul (ZMod n) k a

end ZMod

section CommutingPairs

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

 

theorem commuting_pairs_book [Module (MvPolynomial (Fin 2) k) V]
    [IsScalarTower k (MvPolynomial (Fin 2) k) V] :
    Algebra.lsmul k k V (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) *
        Algebra.lsmul k k V (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) =
      Algebra.lsmul k k V (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) *
        Algebra.lsmul k k V (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) := by
  rw [← map_mul, ← map_mul, mul_comm]

end CommutingPairs

section Basic

 

@[book "def:lmod-left-module"]
abbrev LeftModuleBook (R M : Type*) [Ring R] [AddCommGroup M] := Module R M

 

@[book "def:lmod-group-algebra"]
abbrev GroupAlgebraBook (k G : Type*) [Field k] [Group G] := MonoidAlgebra k G

theorem GroupAlgebraBook.single_mul_single {k G : Type*} [Field k] [Group G] (g h : G)
    (a b : k) :
    (MonoidAlgebra.single g a * MonoidAlgebra.single h b : GroupAlgebraBook k G) =
      MonoidAlgebra.single (g * h) (a * b) :=
  MonoidAlgebra.single_mul_single g h a b

 

theorem group_action_book {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) :
    (∀ (g : G) (v : V),
      ρ.asModuleEquiv.symm (ρ g v) = MonoidAlgebra.of k G g • ρ.asModuleEquiv.symm v) ∧
    ∀ (r : MonoidAlgebra k G) (x : ρ.asModule),
      ρ.asModuleEquiv (r • x) = ρ.asAlgebraHom r (ρ.asModuleEquiv x) :=
  ⟨ρ.asModuleEquiv_symm_map_rho, ρ.asModuleEquiv_map_smul⟩

end Basic

section Weyl

variable (k : Type*) [Field k]

 

@[book "def:lmod-weyl-algebra"]
noncomputable def WeylAlgebraBook : Subalgebra k (Module.End k (Polynomial k)) :=
  Algebra.adjoin k {LinearMap.mulLeft k Polynomial.X, Polynomial.derivative}

 
theorem weyl_relation_book :
    (Polynomial.derivative : Module.End k (Polynomial k)) * LinearMap.mulLeft k Polynomial.X -
      LinearMap.mulLeft k Polynomial.X * Polynomial.derivative = 1 := by
  refine LinearMap.ext fun p => ?_
  simp [Polynomial.derivative_mul]

 
noncomputable def WeylAlgebraBook.x : WeylAlgebraBook k :=
  ⟨LinearMap.mulLeft k Polynomial.X, Algebra.subset_adjoin (by simp)⟩

 
noncomputable def WeylAlgebraBook.d : WeylAlgebraBook k :=
  ⟨Polynomial.derivative, Algebra.subset_adjoin (by simp)⟩

theorem WeylAlgebraBook.d_mul_x_sub :
    WeylAlgebraBook.d k * WeylAlgebraBook.x k - WeylAlgebraBook.x k * WeylAlgebraBook.d k = 1 :=
  Subtype.ext (weyl_relation_book k)

 

theorem no_finite_weyl_pair_book {V : Type*} [CharZero k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [Nontrivial V] (D Y : Module.End k V) : D * Y - Y * D ≠ 1 := by
  intro h
  have h1 := congrArg (LinearMap.trace k V) h
  rw [map_sub, LinearMap.trace_mul_comm k D Y, sub_self, LinearMap.trace_one] at h1
  exact (Nat.cast_ne_zero.mpr Module.finrank_pos.ne') h1.symm

 

@[book "prop:lmod-weyl-no-finite"]
theorem weyl_no_finite_book {V : Type*} [CharZero k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [Nontrivial V] (φ : WeylAlgebraBook k →+* Module.End k V) :
    False := by
  apply no_finite_weyl_pair_book k (φ (WeylAlgebraBook.d k)) (φ (WeylAlgebraBook.x k))
  rw [← map_mul, ← map_mul, ← map_sub, WeylAlgebraBook.d_mul_x_sub, map_one]

end Weyl

section RightModules

 

@[book "def:lmod-right-module"]
abbrev RightModuleBook (R M : Type*) [Ring R] [AddCommGroup M] := Module Rᵐᵒᵖ M

 

@[book "def:lmod-opposite-ring"]
abbrev OppositeRingBook (R : Type*) := Rᵐᵒᵖ

theorem OppositeRingBook.op_mul_op {R : Type*} [Ring R] (r s : R) :
    (MulOpposite.op r * MulOpposite.op s : OppositeRingBook R) = MulOpposite.op (s * r) :=
  rfl

 
structure RightActionBook (R M : Type*) [Ring R] [AddCommGroup M] where
   
  act : M → R → M
  add_act : ∀ m n r, act (m + n) r = act m r + act n r
  act_add : ∀ m r s, act m (r + s) = act m r + act m s
  act_mul : ∀ m r s, act m (r * s) = act (act m r) s
  act_one : ∀ m, act m 1 = m

variable {R M : Type*} [Ring R] [AddCommGroup M]

 
@[instance_reducible]
def RightActionBook.toModule (A : RightActionBook R M) : Module Rᵐᵒᵖ M where
  smul r m := A.act m r.unop
  one_smul m := A.act_one m
  mul_smul r s m := by
    change A.act m (r * s).unop = A.act (A.act m s.unop) r.unop
    rw [MulOpposite.unop_mul, A.act_mul]
  smul_zero r := by
    change A.act 0 r.unop = 0
    simpa using A.add_act 0 0 r.unop
  smul_add r m n := A.add_act m n r.unop
  add_smul r s m := by
    change A.act m (r + s).unop = A.act m r.unop + A.act m s.unop
    rw [MulOpposite.unop_add, A.act_add]
  zero_smul m := by
    change A.act m 0 = 0
    simpa using A.act_add m 0 0

 
def RightActionBook.ofModule [Module Rᵐᵒᵖ M] : RightActionBook R M where
  act m r := MulOpposite.op r • m
  add_act m n r := smul_add _ m n
  act_add m r s := by rw [MulOpposite.op_add, add_smul]
  act_mul m r s := by rw [MulOpposite.op_mul, mul_smul]
  act_one m := by rw [MulOpposite.op_one, one_smul]

 

@[book "prop:lmod-right-is-left"]
theorem right_is_left_book :
    (∀ (A : RightActionBook R M) (r : R) (m : M),
      (letI := A.toModule; MulOpposite.op r • m) = A.act m r) ∧
    ∀ P : Module Rᵐᵒᵖ M,
      (letI := P; (RightActionBook.ofModule (R := R) (M := M)).toModule) = P := by
  refine ⟨fun A r m => rfl, fun P => ?_⟩
  refine Module.ext' _ _ fun r m => ?_
  change (letI := P; MulOpposite.op r.unop • m) = (letI := P; r • m)
  rw [MulOpposite.op_unop]

 

@[book "def:lmod-bimodule"]
abbrev IsBimoduleBook (R S M : Type*) [Ring R] [Ring S] [AddCommGroup M] [Module R M]
    [Module Sᵐᵒᵖ M] : Prop :=
  SMulCommClass R Sᵐᵒᵖ M

theorem IsBimoduleBook.smul_comm {S : Type*} [Ring S] [Module R M] [Module Sᵐᵒᵖ M]
    (h : IsBimoduleBook R S M) (r : R) (s : S) (m : M) :
    r • (MulOpposite.op s • m) = MulOpposite.op s • (r • m) :=
  @SMulCommClass.smul_comm R Sᵐᵒᵖ M _ _ h r (MulOpposite.op s) m

end RightModules

section Endomorphisms

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

 
def spanStepBook (N : Submodule R M) (m : M) : Submodule R M :=
  N ⊔ Submodule.span R {m}

 

theorem spanStepBook_le_iff (N P : Submodule R M) (m : M) :
    spanStepBook N m ≤ P ↔ N ≤ P ∧ m ∈ P := by
  simp [spanStepBook, Submodule.span_singleton_le_iff_mem]

 

@[book "def:lmod-endomorphism-ring"]
abbrev EndRingBook (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] := Module.End R M

theorem EndRingBook.mul_apply (φ ψ : EndRingBook R M) (m : M) : (φ * ψ) m = φ (ψ m) :=
  rfl

 
def commutantMapBook {k n ι : Type*} [Field k] [Fintype n] [DecidableEq n]
    (A : ι → Matrix n n k) : Matrix n n k →ₗ[k] (ι → Matrix n n k) :=
  LinearMap.pi fun i => LinearMap.mulRight k (A i) - LinearMap.mulLeft k (A i)

 

theorem mem_ker_commutantMapBook {k n ι : Type*} [Field k] [Fintype n] [DecidableEq n]
    (A : ι → Matrix n n k) (X : Matrix n n k) :
    X ∈ LinearMap.ker (commutantMapBook A) ↔ ∀ i, X * A i = A i * X := by
  simp [commutantMapBook, funext_iff, sub_eq_zero]

 

@[book "thm:lmod-end-of-r"]
theorem end_of_r_book (R : Type*) [Ring R] :
    ∃ e : Rᵐᵒᵖ ≃+* Module.End R R, ∀ a r : R, e (MulOpposite.op a) r = r * a :=
  ⟨RingEquiv.moduleEndSelf R, fun _ _ => rfl⟩

 

@[book "thm:lmod-end-free"]
theorem end_free_book (R ι : Type*) [Ring R] [Fintype ι] :
    Nonempty (Module.End R (ι → R) ≃+* Matrix ι ι Rᵐᵒᵖ) := by
  classical
  exact ⟨(endVecRingEquivMatrixEnd ι R R).trans (RingEquiv.moduleEndSelf R).symm.mapMatrix⟩

 

@[book "thm:lmod-summands-idempotents"]
theorem summands_idempotents_book :
    (∀ e : Module.End R M, IsIdempotentElem e →
      IsCompl (LinearMap.range e) (LinearMap.ker e) ∧
        LinearMap.range (1 - e) = LinearMap.ker e) ∧
    (∀ (N K : Submodule R M) (h : IsCompl N K), IsIdempotentElem (N.projection K h) ∧
      LinearMap.range (N.projection K h) = N ∧ LinearMap.ker (N.projection K h) = K) ∧
    ∀ (e : Module.End R M) (he : IsIdempotentElem e),
      e = (LinearMap.range e).projection (LinearMap.ker e)
        (LinearMap.IsIdempotentElem.isCompl he) :=
  ⟨fun _ he => ⟨LinearMap.IsIdempotentElem.isCompl he,
      (LinearMap.IsIdempotentElem.ker_eq_range_one_sub he).symm⟩,
    fun _ _ h => ⟨Submodule.isIdempotentElem_projection h, Submodule.range_projection h,
      Submodule.ker_projection h⟩,
    fun _ he => LinearMap.IsIdempotentElem.eq_projection he⟩

end Endomorphisms

section Quivers

universe u v w t

 

@[book "def:lmod-quiver-representation"]
structure QuiverRepBook (Q : Type u) [Quiver.{v} Q] (k : Type w) [Field k] where
   
  obj : Q → Type t
  [addCommGroup : ∀ i, AddCommGroup (obj i)]
  [module : ∀ i, Module k (obj i)]
   
  map : ∀ {i j : Q}, (i ⟶ j) → obj i →ₗ[k] obj j

attribute [instance] QuiverRepBook.addCommGroup QuiverRepBook.module

variable {Q : Type u} [Quiver.{v} Q] {k : Type w} [Field k]

 
structure QuiverRepBook.Hom (V W : QuiverRepBook.{u, v, w, t} Q k) where
   
  app : ∀ i, V.obj i →ₗ[k] W.obj i
  comm : ∀ {i j : Q} (a : i ⟶ j), app j ∘ₗ V.map a = W.map a ∘ₗ app i

 
noncomputable def QuiverRepBook.dimVector (V : QuiverRepBook.{u, v, w, t} Q k) (i : Q) : ℕ :=
  Module.finrank k (V.obj i)

end Quivers

section TwoVertex

variable {k V₁ V₂ : Type*} [Field k] [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂]
  [Module k V₂] [FiniteDimensional k V₁] [FiniteDimensional k V₂]

 

theorem two_vertex_book (A : V₁ →ₗ[k] V₂) :
    finrank k (LinearMap.ker A) = finrank k V₁ - finrank k (LinearMap.range A) ∧
      finrank k (V₂ ⧸ LinearMap.range A) = finrank k V₂ - finrank k (LinearMap.range A) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker A
  have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.range A)
  omega

end TwoVertex

section IBN

 

@[book "prop:lmod-iso-matrices"]
theorem iso_matrices_book (R : Type*) [Ring R] (m n : ℕ) :
    Nonempty ((Fin m → R) ≃ₗ[R] (Fin n → R)) ↔
      ∃ (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin m) R), A * B = 1 ∧ B * A = 1 := by
  constructor
  · rintro ⟨e⟩
    have h1 : (e.symm : (Fin n → R) →ₗ[R] Fin m → R) ∘ₗ (e : (Fin m → R) →ₗ[R] Fin n → R) =
        LinearMap.id := LinearMap.ext e.symm_apply_apply
    have h2 : (e : (Fin m → R) →ₗ[R] Fin n → R) ∘ₗ (e.symm : (Fin n → R) →ₗ[R] Fin m → R) =
        LinearMap.id := LinearMap.ext e.apply_symm_apply
    refine ⟨LinearMap.toMatrixRight' (e : (Fin m → R) →ₗ[R] Fin n → R),
      LinearMap.toMatrixRight' (e.symm : (Fin n → R) →ₗ[R] Fin m → R), ?_, ?_⟩
    · rw [← LinearMap.toMatrixRight'_comp, h1, LinearMap.toMatrixRight'_id]
    · rw [← LinearMap.toMatrixRight'_comp, h2, LinearMap.toMatrixRight'_id]
  · rintro ⟨A, B, hAB, hBA⟩
    exact ⟨Matrix.toLinearEquivRight'OfInv hBA hAB⟩

 

@[book "def:lmod-ibn"]
def HasIBNBook (R : Type*) [Ring R] : Prop :=
  ∀ m n : ℕ, Nonempty ((Fin m → R) ≃ₗ[R] (Fin n → R)) → m = n

theorem hasIBNBook_iff (R : Type*) [Ring R] : HasIBNBook R ↔ InvariantBasisNumber R :=
  ⟨fun h => ⟨fun e => h _ _ ⟨e⟩⟩, fun _ _ _ ⟨e⟩ => eq_of_fin_equiv R e⟩

 

@[book "thm:lmod-ibn-division"]
theorem ibn_division_book {R D : Type*} [Ring R] [DivisionRing D] (φ : R →+* D) :
    InvariantBasisNumber R := by
  rw [invariantBasisNumber_iff_matrix]
  intro n m f g hfg hgf
  have h1 : f.map φ * g.map φ = 1 := by
    rw [← Matrix.map_mul, hfg, Matrix.map_one φ φ.map_zero φ.map_one]
  have h2 : g.map φ * f.map φ = 1 := by
    rw [← Matrix.map_mul, hgf, Matrix.map_one φ φ.map_zero φ.map_one]
  simpa using Matrix.square_of_invertible _ _ h1 h2

 

@[book "cor:lmod-ibn-commutative"]
theorem ibn_commutative_book (R : Type*) [CommRing R] [Nontrivial R] :
    InvariantBasisNumber R :=
  invariantBasisNumber_of_nontrivial_of_commRing

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

 

def noIbnEquivBook (e : V ≃ₗ[k] V × V) :
    Module.End k V ≃ₗ[Module.End k V] Module.End k V × Module.End k V where
  toFun f := (f ∘ₗ (e.symm : V × V →ₗ[k] V) ∘ₗ LinearMap.inl k V V,
    f ∘ₗ (e.symm : V × V →ₗ[k] V) ∘ₗ LinearMap.inr k V V)
  invFun p := p.1 ∘ₗ LinearMap.fst k V V ∘ₗ (e : V →ₗ[k] V × V) +
    p.2 ∘ₗ LinearMap.snd k V V ∘ₗ (e : V →ₗ[k] V × V)
  map_add' f g := Prod.ext (LinearMap.add_comp ..) (LinearMap.add_comp ..)
  map_smul' g f := rfl
  left_inv f := by
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.inl_apply,
      LinearMap.inr_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearEquiv.coe_coe]
    rw [← map_add, ← map_add, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta,
      LinearEquiv.symm_apply_apply]
  right_inv p := by
    refine Prod.ext (LinearMap.ext fun v => ?_) (LinearMap.ext fun v => ?_) <;> simp

 

@[book "prop:lmod-no-ibn"]
theorem no_ibn_book (e : V ≃ₗ[k] V × V) :
    Nonempty (Module.End k V ≃ₗ[Module.End k V] Module.End k V × Module.End k V) :=
  ⟨noIbnEquivBook e⟩

end IBN

end Math3.A6
```
-/

/-!
## A6 Chapter 2: Exact sequences

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A6/Ch02ExactSequences.lean) · 13 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves results of Chapter 2 of the volume A6.

* Commutative squares, the short five lemma and the five lemma.
* The snake lemma and the formula for its connecting map.
* Short exact sequences over a division ring split. Extensions of modules.
* The index of a map, and the orders in a short exact sequence of finite modules.
* Chain complexes, homology and the long exact sequence of homology.

Not stated here: the long alternating product of `lem:exsq-alternating-product` (only the
short exact case is stated), the exactness of the snake sequence at `ker a`, `ker b`,
`coker b` and `coker c`, the search steps of the algorithm `alg:exsq-snake`, and the five rows
of the chapter that the sort marks as not now.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Module.SnakeLemma
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Quotient.Card
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Math3.Core

 

namespace Math3.A6

open Function

section Diagrams

variable {R : Type*} [Ring R] {A B C D : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B]
  [Module R B] [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]

 

@[book "def:exsq-commutative-diagram"]
def SquareCommutesBook (f : A →ₗ[R] B) (g : B →ₗ[R] D) (h : A →ₗ[R] C) (k : C →ₗ[R] D) :
    Prop :=
  g ∘ₗ f = k ∘ₗ h

end Diagrams

section Five

variable {R : Type*} [Ring R]
  {A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ : Type*}
  [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂] [AddCommGroup A₃] [Module R A₃]
  [AddCommGroup A₄] [Module R A₄] [AddCommGroup A₅] [Module R A₅]
  [AddCommGroup B₁] [Module R B₁] [AddCommGroup B₂] [Module R B₂] [AddCommGroup B₃] [Module R B₃]
  [AddCommGroup B₄] [Module R B₄] [AddCommGroup B₅] [Module R B₅]

 

@[book "thm:exsq-five"]
theorem five_book (f₁ : A₁ →ₗ[R] A₂) (f₂ : A₂ →ₗ[R] A₃) (f₃ : A₃ →ₗ[R] A₄) (f₄ : A₄ →ₗ[R] A₅)
    (g₁ : B₁ →ₗ[R] B₂) (g₂ : B₂ →ₗ[R] B₃) (g₃ : B₃ →ₗ[R] B₄) (g₄ : B₄ →ₗ[R] B₅)
    (α : A₁ →ₗ[R] B₁) (β : A₂ →ₗ[R] B₂) (γ : A₃ →ₗ[R] B₃) (δ : A₄ →ₗ[R] B₄) (ε : A₅ →ₗ[R] B₅)
    (hc₁ : g₁ ∘ₗ α = β ∘ₗ f₁) (hc₂ : g₂ ∘ₗ β = γ ∘ₗ f₂) (hc₃ : g₃ ∘ₗ γ = δ ∘ₗ f₃)
    (hc₄ : g₄ ∘ₗ δ = ε ∘ₗ f₄)
    (hf₁ : Exact f₁ f₂) (hf₂ : Exact f₂ f₃) (hf₃ : Exact f₃ f₄)
    (hg₁ : Exact g₁ g₂) (hg₂ : Exact g₂ g₃) (hg₃ : Exact g₃ g₄) :
    (Injective β → Injective δ → Surjective α → Injective γ) ∧
    (Surjective β → Surjective δ → Injective ε → Surjective γ) := by
  refine ⟨fun hβ hδ hα => ?_, fun hβ hδ hε => ?_⟩
  · exact AddMonoidHom.injective_of_surjective_of_injective_of_injective
      f₁.toAddMonoidHom f₂.toAddMonoidHom f₃.toAddMonoidHom g₁.toAddMonoidHom g₂.toAddMonoidHom
      g₃.toAddMonoidHom α.toAddMonoidHom β.toAddMonoidHom γ.toAddMonoidHom δ.toAddMonoidHom
      (AddMonoidHom.ext fun x => LinearMap.congr_fun hc₁ x)
      (AddMonoidHom.ext fun x => LinearMap.congr_fun hc₂ x)
      (AddMonoidHom.ext fun x => LinearMap.congr_fun hc₃ x) hf₁ hf₂ hg₁ hα hβ hδ
  · exact AddMonoidHom.surjective_of_surjective_of_surjective_of_injective
      f₂.toAddMonoidHom f₃.toAddMonoidHom f₄.toAddMonoidHom g₂.toAddMonoidHom g₃.toAddMonoidHom
      g₄.toAddMonoidHom β.toAddMonoidHom γ.toAddMonoidHom δ.toAddMonoidHom ε.toAddMonoidHom
      (AddMonoidHom.ext fun x => LinearMap.congr_fun hc₂ x)
      (AddMonoidHom.ext fun x => LinearMap.congr_fun hc₃ x)
      (AddMonoidHom.ext fun x => LinearMap.congr_fun hc₄ x) hf₃ hg₂ hg₃ hβ hδ hε

 

@[book "thm:exsq-five"]
theorem five_iso_book (f₁ : A₁ →ₗ[R] A₂) (f₂ : A₂ →ₗ[R] A₃) (f₃ : A₃ →ₗ[R] A₄)
    (f₄ : A₄ →ₗ[R] A₅) (g₁ : B₁ →ₗ[R] B₂) (g₂ : B₂ →ₗ[R] B₃) (g₃ : B₃ →ₗ[R] B₄)
    (g₄ : B₄ →ₗ[R] B₅) (α : A₁ →ₗ[R] B₁) (β : A₂ →ₗ[R] B₂) (γ : A₃ →ₗ[R] B₃)
    (δ : A₄ →ₗ[R] B₄) (ε : A₅ →ₗ[R] B₅)
    (hc₁ : g₁ ∘ₗ α = β ∘ₗ f₁) (hc₂ : g₂ ∘ₗ β = γ ∘ₗ f₂) (hc₃ : g₃ ∘ₗ γ = δ ∘ₗ f₃)
    (hc₄ : g₄ ∘ₗ δ = ε ∘ₗ f₄)
    (hf₁ : Exact f₁ f₂) (hf₂ : Exact f₂ f₃) (hf₃ : Exact f₃ f₄)
    (hg₁ : Exact g₁ g₂) (hg₂ : Exact g₂ g₃) (hg₃ : Exact g₃ g₄) :
    Function.Bijective α → Function.Bijective β → Function.Bijective δ →
      Function.Bijective ε → Function.Bijective γ := fun hα hβ hδ hε =>
  have h := five_book f₁ f₂ f₃ f₄ g₁ g₂ g₃ g₄ α β γ δ ε hc₁ hc₂ hc₃ hc₄ hf₁ hf₂ hf₃ hg₁ hg₂ hg₃
  ⟨h.1 hβ.1 hδ.1 hα.2, h.2 hβ.2 hδ.2 hε.1⟩

variable {A B C A' B' C' : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B']
  [AddCommGroup C'] [Module R C']

 

@[book "prop:exsq-short-five"]
theorem short_five_book (f : A →ₗ[R] B) (g : B →ₗ[R] C) (f' : A' →ₗ[R] B') (g' : B' →ₗ[R] C')
    (a : A →ₗ[R] A') (b : B →ₗ[R] B') (c : C →ₗ[R] C')
    (hfg : Exact f g) (hf : Injective f) (hg : Surjective g)
    (hfg' : Exact f' g') (hf' : Injective f') (hg' : Surjective g')
    (h₁ : f' ∘ₗ a = b ∘ₗ f) (h₂ : g' ∘ₗ b = c ∘ₗ g) (ha : Bijective a) (hc : Bijective c) :
    Bijective b := by
  have H := five_book (0 : PUnit.{1} →ₗ[R] A) f g (0 : C →ₗ[R] PUnit.{1})
    (0 : PUnit.{1} →ₗ[R] A') f' g' (0 : C' →ₗ[R] PUnit.{1})
    (0 : PUnit.{1} →ₗ[R] PUnit.{1}) a b c (0 : PUnit.{1} →ₗ[R] PUnit.{1})
    (by simp) h₁ h₂ (by simp)
    ((LinearMap.exact_zero_iff_injective _ f).mpr hf) hfg
    ((LinearMap.exact_zero_iff_surjective _ g).mpr hg)
    ((LinearMap.exact_zero_iff_injective _ f').mpr hf') hfg'
    ((LinearMap.exact_zero_iff_surjective _ g').mpr hg')
  exact ⟨H.1 ha.1 hc.1 (fun _ => ⟨0, Subsingleton.elim _ _⟩),
    H.2 ha.2 hc.2 (fun _ _ _ => Subsingleton.elim _ _)⟩

end Five

section Snake

variable {R : Type*} [CommRing R] {A B C A' B' C' : Type*} [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] [AddCommGroup A'] [Module R A']
  [AddCommGroup B'] [Module R B'] [AddCommGroup C'] [Module R C']

 
def snakeKerMapBook (b : B →ₗ[R] B') (c : C →ₗ[R] C') (g : B →ₗ[R] C) (g' : B' →ₗ[R] C')
    (h₂ : g' ∘ₗ b = c ∘ₗ g) : LinearMap.ker b →ₗ[R] LinearMap.ker c :=
  g.restrict fun x hx => by
    simpa [LinearMap.mem_ker.mp hx] using (LinearMap.congr_fun h₂ x).symm

 
def snakeCokerMapBook (a : A →ₗ[R] A') (b : B →ₗ[R] B') (f : A →ₗ[R] B) (f' : A' →ₗ[R] B')
    (h₁ : f' ∘ₗ a = b ∘ₗ f) : (A' ⧸ LinearMap.range a) →ₗ[R] (B' ⧸ LinearMap.range b) :=
  (LinearMap.range a).mapQ (LinearMap.range b) f' fun _ hx => by
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx
    exact Submodule.mem_comap.mpr (LinearMap.mem_range.mpr ⟨f y, (LinearMap.congr_fun h₁ y).symm⟩)

 
noncomputable def snakeDeltaBook (a : A →ₗ[R] A') (b : B →ₗ[R] B') (c : C →ₗ[R] C')
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (f' : A' →ₗ[R] B') (g' : B' →ₗ[R] C')
    (hf : Exact f g) (hg : Surjective g) (hf' : Exact f' g') (hi : Injective f')
    (h₁ : f' ∘ₗ a = b ∘ₗ f) (h₂ : g' ∘ₗ b = c ∘ₗ g) :
    LinearMap.ker c →ₗ[R] A' ⧸ LinearMap.range a :=
  SnakeLemma.δ' (i₁ := a) (i₂ := b) (i₃ := c) (f₁ := f) (f₂ := g) (hf := hf) (g₁ := f')
    (g₂ := g') (hg := hf') (h₁ := h₁) (h₂ := h₂) (ι₃ := (LinearMap.ker c).subtype)
    (hι₃ := LinearMap.exact_subtype_ker_map c) (π₁ := (LinearMap.range a).mkQ)
    (hπ₁ := LinearMap.exact_map_mkQ_range a) (hf₂ := hg) (hg₁ := hi)

 

@[book "thm:exsq-snake"]
theorem snake_book (a : A →ₗ[R] A') (b : B →ₗ[R] B') (c : C →ₗ[R] C')
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (f' : A' →ₗ[R] B') (g' : B' →ₗ[R] C')
    (hf : Exact f g) (hg : Surjective g) (hf' : Exact f' g') (hi : Injective f')
    (h₁ : f' ∘ₗ a = b ∘ₗ f) (h₂ : g' ∘ₗ b = c ∘ₗ g) :
    Exact (snakeKerMapBook b c g g' h₂) (snakeDeltaBook a b c f g f' g' hf hg hf' hi h₁ h₂) ∧
      Exact (snakeDeltaBook a b c f g f' g' hf hg hf' hi h₁ h₂)
        (snakeCokerMapBook a b f f' h₁) := by
  refine ⟨?_, ?_⟩
  · exact SnakeLemma.exact_δ'_right (i₁ := a) (i₂ := b) (i₃ := c) (f₁ := f) (f₂ := g) (hf := hf)
      (g₁ := f') (g₂ := g') (hg := hf') (h₁ := h₁) (h₂ := h₂) (ι₂ := (LinearMap.ker b).subtype)
      (hι₂ := LinearMap.exact_subtype_ker_map b) (ι₃ := (LinearMap.ker c).subtype)
      (hι₃ := LinearMap.exact_subtype_ker_map c) (π₁ := (LinearMap.range a).mkQ)
      (hπ₁ := LinearMap.exact_map_mkQ_range a) (hf₂ := hg) (hg₁ := hi)
      (F := snakeKerMapBook b c g g' h₂) (hF := LinearMap.ext fun _ => rfl)
      (h := Subtype.val_injective)
  · exact SnakeLemma.exact_δ'_left (i₁ := a) (i₂ := b) (i₃ := c) (f₁ := f) (f₂ := g) (hf := hf)
      (g₁ := f') (g₂ := g') (hg := hf') (h₁ := h₁) (h₂ := h₂) (ι₃ := (LinearMap.ker c).subtype)
      (hι₃ := LinearMap.exact_subtype_ker_map c) (π₁ := (LinearMap.range a).mkQ)
      (hπ₁ := LinearMap.exact_map_mkQ_range a) (π₂ := (LinearMap.range b).mkQ)
      (hπ₂ := LinearMap.exact_map_mkQ_range b) (hf₂ := hg) (hg₁ := hi)
      (G := snakeCokerMapBook a b f f' h₁) (hF := LinearMap.ext fun _ => rfl)
      (h := Submodule.mkQ_surjective _)

 

@[book "alg:exsq-snake"]
theorem snakeDeltaBook_eq (a : A →ₗ[R] A') (b : B →ₗ[R] B') (c : C →ₗ[R] C')
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (f' : A' →ₗ[R] B') (g' : B' →ₗ[R] C')
    (hf : Exact f g) (hg : Surjective g) (hf' : Exact f' g') (hi : Injective f')
    (h₁ : f' ∘ₗ a = b ∘ₗ f) (h₂ : g' ∘ₗ b = c ∘ₗ g) (z : LinearMap.ker c) (y : B)
    (hy : g y = z) (x : A') (hx : f' x = b y) :
    snakeDeltaBook a b c f g f' g' hf hg hf' hi h₁ h₂ z = Submodule.Quotient.mk x :=
  SnakeLemma.δ'_eq (i₁ := a) (i₂ := b) (i₃ := c) (f₁ := f) (f₂ := g) (hf := hf) (g₁ := f')
    (g₂ := g') (hg := hf') (h₁ := h₁) (h₂ := h₂) (ι₃ := (LinearMap.ker c).subtype)
    (hι₃ := LinearMap.exact_subtype_ker_map c) (π₁ := (LinearMap.range a).mkQ)
    (hπ₁ := LinearMap.exact_map_mkQ_range a) (hf₂ := hg) (hg₁ := hi) (x := z) (y := y)
    (hy := hy) (z := x) (hz := hx)

end Snake

section Split

variable {D N M P : Type*} [DivisionRing D] [AddCommGroup N] [Module D N] [AddCommGroup M]
  [Module D M] [AddCommGroup P] [Module D P]

 

@[book "prop:exsq-division-ring-splits"]
theorem division_ring_splits_book (f : N →ₗ[D] M) (g : M →ₗ[D] P) (h : Exact f g)
    (hf : Injective f) (hg : Surjective g) :
    ∃ e : M ≃ₗ[D] N × P, f = e.symm ∘ₗ LinearMap.inl D N P ∧ g = LinearMap.snd D N P ∘ₗ e :=
  ((h.split_tfae hf hg).out 2 3).mp
    (f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf))

end Split

section Extensions

variable {R : Type*} [Ring R]

 

@[book "def:exsq-module-extension"]
structure ExtensionBook (R A E C : Type*) [Ring R] [AddCommGroup A] [Module R A]
    [AddCommGroup E] [Module R E] [AddCommGroup C] [Module R C] where
   
  f : A →ₗ[R] E
   
  g : E →ₗ[R] C
  injective : Injective f
  surjective : Surjective g
  exact : Exact f g

 

def ExtensionBook.Equiv {A E E' C : Type*} [AddCommGroup A] [Module R A] [AddCommGroup E]
    [Module R E] [AddCommGroup E'] [Module R E'] [AddCommGroup C] [Module R C]
    (X : ExtensionBook R A E C) (Y : ExtensionBook R A E' C) : Prop :=
  ∃ φ : E →ₗ[R] E', φ ∘ₗ X.f = Y.f ∧ Y.g ∘ₗ φ = X.g

end Extensions

section Index

variable {R : Type*} [Ring R] {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]

 

@[book "def:exsq-index"]
noncomputable def IndexBook (f : M →ₗ[R] N) : ℚ :=
  (Nat.card (N ⧸ LinearMap.range f) : ℚ) / Nat.card (LinearMap.ker f)

 

theorem alternating_product_book {P : Type*} [AddCommGroup P] [Module R P] (f : M →ₗ[R] N)
    (g : N →ₗ[R] P) (h : Exact f g) (hf : Injective f) (hg : Surjective g) :
    Nat.card N = Nat.card M * Nat.card P := by
  rw [Submodule.card_eq_card_quotient_mul_card (LinearMap.range f),
    Nat.card_congr (h.linearEquivOfSurjective hg).toEquiv,
    ← Nat.card_congr (LinearEquiv.ofInjective f hf).toEquiv]

theorem indexBook_eq [Finite M] [Finite N] (f : M →ₗ[R] N) :
    IndexBook f = (Nat.card N : ℚ) / Nat.card M := by
  have h1 := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker f)
  have h2 := Submodule.card_eq_card_quotient_mul_card (LinearMap.range f)
  have h3 : Nat.card (M ⧸ LinearMap.ker f) = Nat.card (LinearMap.range f) :=
    Nat.card_congr f.quotKerEquivRange.toEquiv
  have hr : (Nat.card (LinearMap.range f) : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [IndexBook, h2, h1, h3, Nat.cast_mul, Nat.cast_mul,
    mul_comm (Nat.card (LinearMap.ker f) : ℚ), mul_div_mul_left _ _ hr]

 

@[book "prop:exsq-index-endomorphism"]
theorem index_endomorphism_book [Finite M] [Finite N] (f : M →ₗ[R] N) :
    IndexBook f = (Nat.card N : ℚ) / Nat.card M ∧ ∀ e : M →ₗ[R] M, IndexBook e = 1 := by
  refine ⟨indexBook_eq f, fun e => ?_⟩
  rw [indexBook_eq e, div_self]
  exact_mod_cast Nat.card_pos.ne'

end Index

section Homology

open CategoryTheory

universe u v

 

@[book "def:exsq-chain-complex"]
abbrev ChainComplexBook (R : Type u) [Ring R] := ChainComplex (ModuleCat.{v} R) ℤ

 
noncomputable abbrev ChainComplexBook.homologyBook {R : Type u} [Ring R]
    (C : ChainComplexBook.{u, v} R) (k : ℤ) : ModuleCat.{v} R :=
  C.homology k

 

@[book "thm:exsq-long-exact"]
theorem long_exact_book {C ι : Type*} [Category C] [Abelian C] {c : ComplexShape ι}
    {S : ShortComplex (HomologicalComplex C c)} (hS : S.ShortExact) (i j : ι)
    (hij : c.Rel i j) :
    (ShortComplex.mk (HomologicalComplex.homologyMap S.f i)
      (HomologicalComplex.homologyMap S.g i) (by rw [← HomologicalComplex.homologyMap_comp,
        S.zero, HomologicalComplex.homologyMap_zero])).Exact ∧
    (ShortComplex.mk _ _ (hS.comp_δ i j hij)).Exact ∧
    (ShortComplex.mk _ _ (hS.δ_comp i j hij)).Exact :=
  ⟨hS.homology_exact₂ i, hS.homology_exact₃ i j hij, hS.homology_exact₁ i j hij⟩

end Homology

end Math3.A6
```
-/

/-!
## A6 Chapter 3: Projective modules

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A6/Ch03ProjectiveModules.lean) · 11 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves results of Chapter 3 of the volume A6.

* Maps out of a free module lift. Projective modules and their equivalent forms.
* Direct sums of projective modules, and the summands `3R` and `4R` of `R = Z/6`.
* Finitely generated projective modules over a principal ideal domain are free.
* Idempotent matrices: the summand `R^n e`, and the trace of an idempotent over a field.
* Stably free modules, projective resolutions, and the free resolution of a cokernel over a
  principal ideal domain.

Not stated here: the bound `F = R^n` for a module with `n` generators in
`thm:proj-equivalent`, parts 1 and 3 of `thm:proj-idempotent`, the conjugacy part of
`prop:proj-trace-rank`, the steps of the algorithms `alg:proj-idempotent` and
`alg:proj-resolution`, and the rows of the chapter that the sort marks as not now.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Projection
import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.TFAE
import Math3.Core

 

namespace Math3.A6

open Function
open scoped Matrix

universe u v

section Lift

 

@[book "lem:proj-free-lift"]
theorem free_lift_book {R : Type*} [Ring R] {F M N : Type*} [AddCommGroup F] [Module R F]
    [Module.Free R F] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (p : M →ₗ[R] N) (hp : Surjective p) (f : F →ₗ[R] N) : ∃ g : F →ₗ[R] M, p ∘ₗ g = f :=
  Module.projective_lifting_property p f hp

 

@[book "def:proj-projective"]
def IsProjectiveBook (R : Type u) [Ring R] (P : Type u) [AddCommGroup P] [Module R P] : Prop :=
  ∀ (M N : Type u) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (p : M →ₗ[R] N) (f : P →ₗ[R] N), Surjective p → ∃ g : P →ₗ[R] M, p ∘ₗ g = f

 
theorem isProjectiveBook_iff {R : Type u} [Ring R] {P : Type u} [AddCommGroup P]
    [Module R P] : IsProjectiveBook R P ↔ Module.Projective R P := by
  constructor
  · intro h
    exact Module.Projective.of_lifting_property fun f g hf => h _ _ f g hf
  · intro _ M N _ _ _ _ p f hp
    exact Module.projective_lifting_property p f hp

 
theorem summand_projective_book {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [Module.Projective R M] {p q : Submodule R M} (h : IsCompl p q) :
    Module.Projective R p :=
  Module.Projective.of_split p.subtype (p.projectionOnto q h)
    (LinearMap.ext fun x => by simp [Submodule.projectionOnto_apply_left])

 

@[book "thm:proj-equivalent"]
theorem equivalent_book {R : Type u} [Ring R] {P : Type u} [AddCommGroup P] [Module R P] :
    List.TFAE [Module.Projective R P,
      ∀ (M : Type u) [AddCommGroup M] [Module R M] (p : M →ₗ[R] P), Surjective p →
        ∃ s : P →ₗ[R] M, p ∘ₗ s = LinearMap.id,
      ∃ (F : Type u) (_ : AddCommGroup F) (_ : Module R F) (_ : Module.Free R F)
        (i : P →ₗ[R] F) (s : F →ₗ[R] P), s ∘ₗ i = LinearMap.id,
      ∃ (F : Type u) (_ : AddCommGroup F) (_ : Module R F) (_ : Module.Free R F)
        (e : F →ₗ[R] F), IsIdempotentElem e ∧ Nonempty (P ≃ₗ[R] LinearMap.range e)] := by
  tfae_have 1 → 2 := by
    intro _ M _ _ p hp
    exact Module.projective_lifting_property p LinearMap.id hp
  tfae_have 2 → 3 := by
    intro h
    obtain ⟨s, hs⟩ := h (P →₀ R) (Finsupp.linearCombination R id)
      (fun x => ⟨Finsupp.single x 1, by simp⟩)
    exact ⟨P →₀ R, inferInstance, inferInstance, inferInstance, s, _, hs⟩
  tfae_have 3 → 4 := by
    rintro ⟨F, _, _, _, i, s, H⟩
    have H' : ∀ y, s (i y) = y := fun y => LinearMap.congr_fun H y
    have hi : Injective i := fun a b hab => by simpa [H'] using congrArg s hab
    have hs : LinearMap.range s = ⊤ := LinearMap.range_eq_top.mpr fun y => ⟨i y, H' y⟩
    refine ⟨F, inferInstance, inferInstance, inferInstance, i ∘ₗ s, ?_, ?_⟩
    · exact LinearMap.ext fun x => by simp [H']
    · exact ⟨(LinearEquiv.ofInjective i hi).trans
        (LinearEquiv.ofEq _ _ (LinearMap.range_comp_of_range_eq_top i hs).symm)⟩
  tfae_have 4 → 1 := by
    rintro ⟨F, _, _, _, e, he, ⟨φ⟩⟩
    have := summand_projective_book (LinearMap.IsIdempotentElem.isCompl he)
    exact Module.Projective.of_split φ.toLinearMap φ.symm.toLinearMap
      (LinearMap.ext fun x => φ.symm_apply_apply x)
  tfae_finish

 

@[book "prop:proj-direct-sum"]
theorem direct_sum_book {R : Type*} [Ring R] {ι : Type*} (M : ι → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] :
    Module.Projective R (DirectSum ι M) ↔ ∀ i, Module.Projective R (M i) :=
  Module.Projective.directSum_iff

end Lift

section ZModSix

 
theorem not_free_of_smul_book {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (r : R) (hr : r ≠ 0) (hM : ∀ m : M, r • m = 0) (m₀ : M) (hm₀ : m₀ ≠ 0) :
    ¬ Module.Free R M := by
  intro _
  let b := Module.Free.chooseBasis R M
  obtain ⟨i, -⟩ := DFunLike.ne_iff.mp ((b.repr.map_ne_zero_iff).mpr hm₀)
  apply hr
  simpa using congrArg (fun x => b.repr x i) (hM (b i))

 

@[book "prop:proj-crt-summands"]
theorem crt_summands_book :
    IsCompl (Submodule.span (ZMod 6) {(3 : ZMod 6)}) (Submodule.span (ZMod 6) {(4 : ZMod 6)}) ∧
      Module.Projective (ZMod 6) (Submodule.span (ZMod 6) {(3 : ZMod 6)}) ∧
      Module.Projective (ZMod 6) (Submodule.span (ZMod 6) {(4 : ZMod 6)}) ∧
      ¬ Module.Free (ZMod 6) (Submodule.span (ZMod 6) {(3 : ZMod 6)}) ∧
      ¬ Module.Free (ZMod 6) (Submodule.span (ZMod 6) {(4 : ZMod 6)}) := by
  have k1 : ∀ a b : ZMod 6, b * 4 = a * 3 → a * 3 = 0 := by decide
  have k2 : ∀ x : ZMod 6, x * 3 + x * 4 = x := by decide
  have k3 : ∀ a : ZMod 6, 2 * (a * 3) = 0 := by decide
  have k4 : ∀ a : ZMod 6, 3 * (a * 4) = 0 := by decide
  have k5 : (3 : ZMod 6) ≠ 0 := by decide
  have k6 : (4 : ZMod 6) ≠ 0 := by decide
  have hc : IsCompl (Submodule.span (ZMod 6) {(3 : ZMod 6)})
      (Submodule.span (ZMod 6) {(4 : ZMod 6)}) := by
    refine ⟨Submodule.disjoint_def.mpr fun x hx hy => ?_, codisjoint_iff.mpr ?_⟩
    · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hy
      exact k1 a b hb
    · refine Submodule.eq_top_iff'.mpr fun x => Submodule.mem_sup.mpr ⟨x * 3, ?_, x * 4, ?_, ?_⟩
      · exact Submodule.mem_span_singleton.mpr ⟨x, rfl⟩
      · exact Submodule.mem_span_singleton.mpr ⟨x, rfl⟩
      · exact k2 x
  refine ⟨hc, summand_projective_book hc, summand_projective_book hc.symm, ?_, ?_⟩
  · refine not_free_of_smul_book (2 : ZMod 6) (by decide) (fun m => ?_)
      ⟨3, Submodule.mem_span_singleton_self 3⟩ (fun h => k5 (congrArg Subtype.val h))
    obtain ⟨x, hx⟩ := m
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact Subtype.ext (k3 a)
  · refine not_free_of_smul_book (3 : ZMod 6) k5 (fun m => ?_)
      ⟨4, Submodule.mem_span_singleton_self 4⟩ (fun h => k6 (congrArg Subtype.val h))
    obtain ⟨x, hx⟩ := m
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact Subtype.ext (k4 a)

end ZModSix

section PID

 

@[book "thm:proj-pid-free"]
theorem pid_free_book {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {P : Type*} [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P] :
    Module.Free R P :=
  Module.free_of_finite_type_torsion_free'

 

theorem resolution_book {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {n m : ℕ} (A : Matrix (Fin n) (Fin m) R) :
    ∃ (r : ℕ) (d : (Fin r → R) →ₗ[R] (Fin n → R)), Injective d ∧
      LinearMap.range d = LinearMap.range A.mulVecLin ∧
      Exact d (LinearMap.range A.mulVecLin).mkQ := by
  obtain ⟨r, b⟩ := Submodule.basisOfPid (Pi.basisFun R (Fin n)) (LinearMap.range A.mulVecLin)
  have hr : LinearMap.range
      ((LinearMap.range A.mulVecLin).subtype ∘ₗ b.equivFun.symm.toLinearMap) =
      LinearMap.range A.mulVecLin := by
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _), Submodule.range_subtype]
  refine ⟨r, (LinearMap.range A.mulVecLin).subtype ∘ₗ b.equivFun.symm.toLinearMap, ?_, hr, ?_⟩
  · exact (Submodule.injective_subtype _).comp b.equivFun.symm.injective
  · rw [LinearMap.exact_iff, Submodule.ker_mkQ, hr]

end PID

section Idempotent

 

theorem idempotent_book {R : Type*} [Ring R] {n : ℕ} (e : Matrix (Fin n) (Fin n) R)
    (he : IsIdempotentElem e) :
    IsCompl (LinearMap.range e.vecMulLinear) (LinearMap.range (1 - e).vecMulLinear) ∧
      Module.Projective R (LinearMap.range e.vecMulLinear) := by
  have hf : IsIdempotentElem e.vecMulLinear := by
    change e.vecMulLinear * e.vecMulLinear = e.vecMulLinear
    refine LinearMap.ext fun u => ?_
    change (u ᵥ* e) ᵥ* e = u ᵥ* e
    rw [Matrix.vecMul_vecMul, he.eq]
  have h1 : (1 - e).vecMulLinear = 1 - e.vecMulLinear := by
    refine LinearMap.ext fun u => ?_
    simp [Matrix.vecMul_one]
  have hc : IsCompl (LinearMap.range e.vecMulLinear)
      (LinearMap.range (1 - e).vecMulLinear) := by
    rw [h1, ← LinearMap.IsIdempotentElem.ker_eq_range_one_sub hf]
    exact LinearMap.IsIdempotentElem.isCompl hf
  exact ⟨hc, summand_projective_book hc⟩

variable {k : Type*} [Field k] {n : Type*} [Fintype n]

 

@[book "prop:proj-trace-rank"]
theorem trace_rank_book (e : Matrix n n k) (he : IsIdempotentElem e) :
    e.trace = (e.rank : k) := by
  classical
  have hf : IsIdempotentElem e.mulVecLin := by
    change e.mulVecLin * e.mulVecLin = e.mulVecLin
    refine LinearMap.ext fun u => ?_
    change e *ᵥ (e *ᵥ u) = e *ᵥ u
    rw [Matrix.mulVec_mulVec, he.eq]
  rw [Matrix.rank, ← (LinearMap.IsIdempotentElem.isProj_range _ hf).trace,
    ← Matrix.trace_toLin'_eq, Matrix.toLin'_apply']

 

noncomputable def idempotentTestBook (e : Matrix n n k) : Option (k × ℕ) := by
  classical
  exact if e * e = e then some (e.trace, e.rank) else none

 

@[book "alg:proj-idempotent"]
theorem idempotentTestBook_spec {e : Matrix n n k} {t : k} {r : ℕ}
    (h : idempotentTestBook e = some (t, r)) : IsIdempotentElem e ∧ t = r := by
  classical
  unfold idempotentTestBook at h
  by_cases he : e * e = e
  · simp only [eq_true he, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨he, trace_rank_book e he⟩
  · simp [he] at h

end Idempotent

section Resolutions

 

@[book "def:proj-stably-free"]
def IsStablyFreeBook (R : Type*) [Ring R] (P : Type*) [AddCommGroup P] [Module R P] : Prop :=
  ∃ m n : ℕ, Nonempty ((P × (Fin m → R)) ≃ₗ[R] (Fin n → R))

 

@[book "def:proj-resolution"]
abbrev ProjectiveResolutionBook (R : Type u) [Ring R] (M : ModuleCat.{v} R) : Type _ :=
  CategoryTheory.ProjectiveResolution M

 
def ProjectiveResolutionBook.IsFree {R : Type u} [Ring R] {M : ModuleCat.{v} R}
    (P : ProjectiveResolutionBook R M) : Prop :=
  ∀ i, Module.Free R (P.complex.X i)

 
def ProjectiveResolutionBook.HasLength {R : Type u} [Ring R] {M : ModuleCat.{v} R}
    (P : ProjectiveResolutionBook R M) (t : ℕ) : Prop :=
  Nontrivial (P.complex.X t) ∧ ∀ i, t < i → Subsingleton (P.complex.X i)

end Resolutions

end Math3.A6
```
-/

/-!
## A6 Chapter 4: Modules over a principal ideal domain

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A6/Ch04PIDModules.lean) · 5 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves results of Chapter 4 of the volume A6.

* The Hermite normal form of an integer matrix.
* Linear systems: the change of variables by invertible matrices `P` and `Q`.
* Chip firing on a graph and the critical group.
* A module killed by a product of pairwise coprime polynomials splits into its parts.
* Linear recurrences: the space of solutions splits along the factors of the polynomial.
* In the ideal `(x, y)` of `k[x, y]` any two elements are linearly dependent.

Not stated here: parts 2 and 3 of `thm:pidm-integer-systems` (the solutions from the Smith
normal form), parts 2 and 3 of `thm:pidm-recurrence`, the facts that `(x, y)` is not free, is
indecomposable and is not a direct sum of cyclic modules, and the rows of the chapter that the
sort marks as not now.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Ring
import Math3.Core

 

namespace Math3.A6

open Function Polynomial
open scoped Matrix

section Systems

 

@[book "def:pidm-hermite-form"]
def IsHermiteFormBook {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  ∃ (r : ℕ) (hr : r ≤ m) (j : Fin r → Fin n), StrictMono j ∧
    (∀ i : Fin m, r ≤ i.val → H i = 0) ∧
    (∀ i : Fin r, 0 < H (Fin.castLE hr i) (j i) ∧
      ∀ c, c < j i → H (Fin.castLE hr i) c = 0) ∧
    ∀ i k : Fin r, k < i →
      0 ≤ H (Fin.castLE hr k) (j i) ∧ H (Fin.castLE hr k) (j i) < H (Fin.castLE hr i) (j i)

 

theorem integer_systems_book {R : Type*} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (b : Fin m → R) (P : Matrix (Fin m) (Fin m) R)
    (Q : Matrix (Fin n) (Fin n) R) (hP : IsUnit P.det) (hQ : IsUnit Q.det) :
    ((∃ x, A *ᵥ x = b) ↔ ∃ y, (P * A * Q) *ᵥ y = P *ᵥ b) ∧
      ∀ y, (P * A * Q) *ᵥ y = P *ᵥ b → A *ᵥ (Q *ᵥ y) = b := by
  have key : ∀ y, (P * A * Q) *ᵥ y = P *ᵥ b → A *ᵥ (Q *ᵥ y) = b := by
    intro y hy
    have h := congrArg (P⁻¹ *ᵥ ·) hy
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP,
      Matrix.one_mul, Matrix.one_mulVec] at h
    rw [Matrix.mulVec_mulVec]
    exact h
  refine ⟨⟨fun ⟨x, hx⟩ => ⟨Q⁻¹ *ᵥ x, ?_⟩, fun ⟨y, hy⟩ => ⟨Q *ᵥ y, key y hy⟩⟩, key⟩
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQ, Matrix.mul_one,
    ← Matrix.mulVec_mulVec, hx]

end Systems

section Chips

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

 

@[book "def:pidm-chip-firing"]
noncomputable def FireBook (v : V) (c : V → ℤ) : V → ℤ :=
  c - G.lapMatrix ℤ *ᵥ Pi.single v 1

 
noncomputable def FireListBook (l : List V) (c : V → ℤ) : V → ℤ :=
  l.foldl (fun d v => FireBook G v d) c

 

@[book "def:pidm-critical-group"]
abbrev CriticalGroupBook (q : V) : Type _ :=
  ({v // v ≠ q} → ℤ) ⧸ LinearMap.range ((G.lapMatrix ℤ).submatrix
    (fun v : {v // v ≠ q} => v.1) (fun v : {v // v ≠ q} => v.1)).mulVecLin

end Chips

section Torsion

 

@[book "lem:pidm-primary"]
theorem primary_book {F : Type*} [Field F] {M : Type*} [AddCommGroup M] [Module F[X] M]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → F[X])
    (hf : (s : Set ι).Pairwise fun i j => IsCoprime (f i) (f j))
    (hM : Module.IsTorsionBy F[X] M (∏ i ∈ s, f i)) :
    DirectSum.IsInternal fun i : s => Submodule.torsionBy F[X] M (f i) :=
  Submodule.torsionBy_isInternal hf hM

 
def shiftBook (k : Type*) [Field k] : Module.End k (ℕ → k) where
  toFun s n := s (n + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

 

noncomputable abbrev SolSpaceBook (k : Type*) [Field k] (f : k[X]) :
    Submodule k[X] (Module.AEval' (shiftBook k)) :=
  Submodule.torsionBy k[X] (Module.AEval' (shiftBook k)) f

 
theorem coprime_pow_book {k : Type*} [Field k] {ι : Type*} (s : Finset ι) (lam : ι → k)
    (hlam : Set.InjOn lam s) (m : ι → ℕ) :
    (s : Set ι).Pairwise fun i j => IsCoprime ((X - C (lam i)) ^ m i) ((X - C (lam j)) ^ m j) := by
  intro i hi j hj hij
  exact (isCoprime_X_sub_C_of_isUnit_sub
    (sub_ne_zero.mpr fun h => hij (hlam hi hj h)).isUnit).pow

 

theorem recurrence_book {k : Type*} [Field k] {M : Type*} [AddCommGroup M] [Module k[X] M]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (lam : ι → k) (hlam : Set.InjOn lam s)
    (m : ι → ℕ) :
    DirectSum.IsInternal fun i : s => Submodule.torsionBy k[X]
      (Submodule.torsionBy k[X] M (∏ j ∈ s, (X - C (lam j)) ^ m j)) ((X - C (lam i)) ^ m i) := by
  exact primary_book s (fun j => (X - C (lam j)) ^ m j) (coprime_pow_book s lam hlam m)
    (Submodule.torsionBy_isTorsionBy _)

end Torsion

section Ideal

 

theorem xy_dependent_book {k : Type*} [Field k]
    (a b : (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} :
      Ideal (MvPolynomial (Fin 2) k))) :
    ¬ LinearIndependent (MvPolynomial (Fin 2) k) ![a, b] := by
  intro h
  have h2 := LinearIndependent.pair_iff.mp h
  by_cases ha : a = 0
  · exact one_ne_zero (h2 1 0 (by simp [ha])).1
  · refine ha (Subtype.ext (neg_eq_zero.mp (h2 (b : MvPolynomial (Fin 2) k)
      (-(a : MvPolynomial (Fin 2) k)) ?_).2))
    apply Subtype.ext
    simp only [Submodule.coe_add, Submodule.coe_smul, smul_eq_mul, Submodule.coe_zero]
    ring

end Ideal

end Math3.A6
```
-/

/-!
## A6 Chapter 5: Tensor products of modules

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A6/Ch05TensorModules.lean) · 19 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves results of Chapter 5 of the volume A6.

* Balanced maps, the tensor product and its universal property, the module and bimodule
  structures, and the units `R ⊗ N ≅ N` and `M ⊗ R ≅ M`.
* The groups `Z/m ⊗ Z/n ≅ Z/gcd(m, n)` and `Q ⊗ T = 0` for a torsion group `T`.
* `R/I ⊗ M ≅ M/IM`, right exactness, direct sums and free modules.
* Extension of scalars, algebras, the tensor product of algebras, matrix algebras and
  `C ⊗_R C ≅ C × C`.

Not stated here: the tensor product over a noncommutative ring (Mathlib builds `M ⊗[R] N` over
a commutative ring), item 2 of `thm:tnsm-universal`, item 2 of `prop:tnsm-bimodule`, the merge
of the gcds into invariant factors in `alg:tnsm-groups`, and the rows of the chapter that the
sort marks as not now.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.MatrixAlgebra
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.GCD
import Math3.Core

 

namespace Math3.A6

open Function TensorProduct

section Balanced

 

@[book "def:tnsm-balanced-map"]
structure BalancedMapBook (R M N A : Type*) [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
    [AddCommGroup N] [Module R N] [AddCommGroup A] where
   
  toFun : M → N → A
   
  add_left : ∀ m m' n, toFun (m + m') n = toFun m n + toFun m' n
   
  add_right : ∀ m n n', toFun m (n + n') = toFun m n + toFun m n'
   
  smul_mid : ∀ (r : R) m n, toFun (MulOpposite.op r • m) n = toFun m (r • n)

end Balanced

section Commutative

variable (R : Type*) [CommRing R] (M N P : Type*) [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

 

@[book "def:tnsm-tensor-product"]
abbrev TensorProductBook : Type _ := M ⊗[R] N

variable {R M N P}

 

@[book "thm:tnsm-universal"]
theorem universal_book (f : M →ₗ[R] N →ₗ[R] P) :
    ∃! g : M ⊗[R] N →ₗ[R] P, ∀ m n, g (m ⊗ₜ n) = f m n :=
  ⟨lift f, fun m n => lift.tmul m n,
    fun g hg => ext' fun m n => by rw [hg, lift.tmul]⟩

 

@[book "prop:tnsm-commutative"]
theorem commutative_book :
    (∀ (r : R) (m : M) (n : N), (r • m) ⊗ₜ[R] n = m ⊗ₜ[R] (r • n) ∧
      r • (m ⊗ₜ[R] n) = (r • m) ⊗ₜ[R] n) ∧
    ∀ f : M →ₗ[R] N →ₗ[R] P, ∃! g : M ⊗[R] N →ₗ[R] P, (mk R M N).compr₂ g = f :=
  ⟨fun r m n => ⟨smul_tmul r m n, smul_tmul' r m n⟩,
    fun f => ⟨lift f, LinearMap.ext₂ fun m n => by simp,
      fun g hg => by rw [← hg, lift_mk_compr₂]⟩⟩

 

@[book "prop:tnsm-bimodule"]
theorem bimodule_book {S : Type*} [Semiring S] [Module S M] [SMulCommClass R S M] (s : S)
    (m : M) (n : N) : s • (m ⊗ₜ[R] n) = (s • m) ⊗ₜ[R] n :=
  smul_tmul' s m n

 

@[book "prop:tnsm-unit"]
theorem unit_book :
    (∀ (r : R) (n : N), TensorProduct.lid R N (r ⊗ₜ n) = r • n) ∧
    (∀ n : N, (TensorProduct.lid R N).symm n = 1 ⊗ₜ n) ∧
    ∀ (m : M) (r : R), TensorProduct.rid R M (m ⊗ₜ r) = r • m :=
  ⟨fun r n => by simp, fun n => by simp, fun m r => by simp⟩

end Commutative

section Groups

variable (m n : ℕ)

 
noncomputable def gcdMapBook : ZMod m ⊗[ℤ] ZMod n →+ ZMod (Nat.gcd m n) :=
  liftAddHom ((AddMonoidHom.mul.comp
      (ZMod.castHom (Nat.gcd_dvd_left m n) (ZMod (Nat.gcd m n))).toAddMonoidHom).compl₂
      (ZMod.castHom (Nat.gcd_dvd_right m n) (ZMod (Nat.gcd m n))).toAddMonoidHom)
    (fun c a b => by
      change ZMod.castHom (Nat.gcd_dvd_left m n) (ZMod (Nat.gcd m n)) (c • a) *
          ZMod.castHom (Nat.gcd_dvd_right m n) (ZMod (Nat.gcd m n)) b =
        ZMod.castHom (Nat.gcd_dvd_left m n) (ZMod (Nat.gcd m n)) a *
          ZMod.castHom (Nat.gcd_dvd_right m n) (ZMod (Nat.gcd m n)) (c • b)
      rw [map_zsmul, map_zsmul, smul_mul_assoc, mul_smul_comm])

 
theorem gcd_smul_book : ((Nat.gcd m n : ℕ) : ℤ) • ((1 : ZMod m) ⊗ₜ[ℤ] (1 : ZMod n)) = 0 := by
  have h1 : ((m : ℕ) : ℤ) • ((1 : ZMod m) ⊗ₜ[ℤ] (1 : ZMod n)) = 0 := by
    rw [smul_tmul', zsmul_eq_mul, mul_one, Int.cast_natCast, ZMod.natCast_self, zero_tmul]
  have h2 : ((n : ℕ) : ℤ) • ((1 : ZMod m) ⊗ₜ[ℤ] (1 : ZMod n)) = 0 := by
    rw [← tmul_smul, zsmul_eq_mul, mul_one, Int.cast_natCast, ZMod.natCast_self, tmul_zero]
  rw [Nat.gcd_eq_gcd_ab, add_smul, mul_smul, mul_smul, smul_comm ((m : ℕ) : ℤ),
    smul_comm ((n : ℕ) : ℤ), h1, h2]
  simp only [smul_zero, add_zero]

 
noncomputable def gcdInvBook : ZMod (Nat.gcd m n) →+ ZMod m ⊗[ℤ] ZMod n :=
  ZMod.lift (Nat.gcd m n) ⟨zmultiplesHom _ ((1 : ZMod m) ⊗ₜ[ℤ] (1 : ZMod n)),
    by rw [zmultiplesHom_apply]; exact gcd_smul_book m n⟩

theorem gcdMapBook_tmul (i j : ℤ) :
    gcdMapBook m n ((i : ZMod m) ⊗ₜ[ℤ] (j : ZMod n)) = ((i * j : ℤ) : ZMod (Nat.gcd m n)) := by
  rw [gcdMapBook, liftAddHom_tmul]
  change ZMod.castHom (Nat.gcd_dvd_left m n) (ZMod (Nat.gcd m n)) (i : ZMod m) *
      ZMod.castHom (Nat.gcd_dvd_right m n) (ZMod (Nat.gcd m n)) (j : ZMod n) = _
  rw [ZMod.castHom_apply, ZMod.castHom_apply, ZMod.cast_intCast (Nat.gcd_dvd_left m n),
    ZMod.cast_intCast (Nat.gcd_dvd_right m n), Int.cast_mul]

theorem gcdInvBook_intCast (k : ℤ) :
    gcdInvBook m n (k : ZMod (Nat.gcd m n)) = k • ((1 : ZMod m) ⊗ₜ[ℤ] (1 : ZMod n)) := by
  rw [gcdInvBook, ZMod.lift_coe, zmultiplesHom_apply]

theorem gcdInvBook_gcdMapBook (x : ZMod m ⊗[ℤ] ZMod n) : gcdInvBook m n (gcdMapBook m n x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    obtain ⟨i, rfl⟩ := ZMod.intCast_surjective a
    obtain ⟨j, rfl⟩ := ZMod.intCast_surjective b
    rw [gcdMapBook_tmul, gcdInvBook_intCast, mul_smul, ← tmul_smul, smul_tmul', zsmul_eq_mul,
      mul_one, zsmul_eq_mul, mul_one]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem gcdMapBook_gcdInvBook (x : ZMod (Nat.gcd m n)) : gcdMapBook m n (gcdInvBook m n x) = x := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  rw [gcdInvBook_intCast, map_zsmul, ← Int.cast_one (R := ZMod m), ← Int.cast_one (R := ZMod n),
    gcdMapBook_tmul, mul_one, zsmul_eq_mul, Int.cast_one, mul_one]

 
noncomputable def gcdEquivBook : ZMod m ⊗[ℤ] ZMod n ≃+ ZMod (Nat.gcd m n) where
  toFun := gcdMapBook m n
  invFun := gcdInvBook m n
  left_inv := gcdInvBook_gcdMapBook m n
  right_inv := gcdMapBook_gcdInvBook m n
  map_add' := map_add (gcdMapBook m n)

 

@[book "prop:tnsm-cyclic-groups"]
theorem cyclic_groups_book :
    (∀ i j : ℤ, gcdEquivBook m n ((i : ZMod m) ⊗ₜ[ℤ] (j : ZMod n)) =
      ((i * j : ℤ) : ZMod (Nat.gcd m n))) ∧
    (Nat.Coprime m n → Subsingleton (ZMod m ⊗[ℤ] ZMod n)) := by
  refine ⟨gcdMapBook_tmul m n, fun h => ?_⟩
  have : Subsingleton (ZMod (Nat.gcd m n)) := by
    rw [Nat.Coprime.gcd_eq_one h]
    infer_instance
  exact (gcdEquivBook m n).toEquiv.subsingleton_congr.mpr this

 

theorem groups_step_book (a b : ℕ) :
    Nonempty (ZMod a ⊗[ℤ] ZMod b ≃+ ZMod (Nat.gcd a b)) :=
  ⟨gcdEquivBook a b⟩

 

@[book "prop:tnsm-q-torsion"]
theorem q_torsion_book {T : Type*} [AddCommGroup T]
    (hT : ∀ t : T, ∃ k : ℤ, k ≠ 0 ∧ k • t = 0) (x : ℚ ⊗[ℤ] T) : x = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul q t =>
    obtain ⟨k, hk, ht⟩ := hT t
    have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk
    have hq : q = k • (q / k) := by
      rw [zsmul_eq_mul, mul_div_cancel₀ q hk']
    rw [hq, smul_tmul, ht, tmul_zero]
  | add x y hx hy => rw [hx, hy, add_zero]

end Groups

section Exactness

variable {R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

 

@[book "thm:tnsm-quotient"]
theorem quotient_book (I : Ideal R) :
    ∃ e : (R ⧸ I) ⊗[R] M ≃ₗ[R] M ⧸ (I • ⊤ : Submodule R M), ∀ (r : R) (x : M),
      e (Ideal.Quotient.mk I r ⊗ₜ x) = Submodule.Quotient.mk (r • x) :=
  ⟨quotTensorEquivQuotSMul M I, quotTensorEquivQuotSMul_mk_tmul I⟩

 

@[book "thm:tnsm-right-exact"]
theorem right_exact_book {M' M'' : Type*} [AddCommGroup M'] [Module R M'] [AddCommGroup M'']
    [Module R M''] {f : M' →ₗ[R] M} {g : M →ₗ[R] M''} (hfg : Exact f g) (hg : Surjective g) :
    Exact (f.rTensor N) (g.rTensor N) ∧ Surjective (g.rTensor N) :=
  ⟨rTensor_exact N hfg hg, LinearMap.rTensor_surjective N hg⟩

 

@[book "prop:tnsm-direct-sums"]
theorem direct_sums_book {ι : Type*} [DecidableEq ι] (A : ι → Type*) [∀ i, AddCommGroup (A i)]
    [∀ i, Module R (A i)] :
    ∃ e : (DirectSum ι A) ⊗[R] N ≃ₗ[R] DirectSum ι (fun i => A i ⊗[R] N),
      ∀ i (x : A i) (y : N), e (DirectSum.lof R ι A i x ⊗ₜ y) =
        DirectSum.lof R ι (fun i => A i ⊗[R] N) i (x ⊗ₜ y) :=
  ⟨directSumLeft R R A N, fun i x y => by rw [directSumLeft_tmul_lof]⟩

 

@[book "thm:tnsm-free"]
theorem free_book (n : ℕ) {ι κ E F : Type*} [AddCommGroup E] [Module R E] [AddCommGroup F]
    [Module R F] (b : Module.Basis ι R E) (c : Module.Basis κ R F) :
    Nonempty (M ⊗[R] (Fin n → R) ≃ₗ[R] (Fin n → M)) ∧
    ∃ d : Module.Basis (ι × κ) R (E ⊗[R] F), ∀ i j, d (i, j) = b i ⊗ₜ c j :=
  ⟨⟨piScalarRight R R M (Fin n)⟩, b.tensorProduct c, fun i j => b.tensorProduct_apply c i j⟩

end Exactness

section Algebras

 

@[book "def:tnsm-extension-of-scalars"]
abbrev ExtendScalarsBook (R S M : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] : Type _ := S ⊗[R] M

 

@[book "def:tnsm-algebra"]
def IsAlgebraBook (R A : Type*) [CommRing R] [Ring A] (ι : R →+* A) : Prop :=
  ∀ (r : R) (a : A), ι r * a = a * ι r

theorem isAlgebraBook_algebraMap (R A : Type*) [CommRing R] [Ring A] [Algebra R A] :
    IsAlgebraBook R A (algebraMap R A) :=
  Algebra.commutes

variable {R : Type*} [CommRing R]

 

@[book "thm:tnsm-algebra"]
theorem algebra_book {A B C : Type*} [Ring A] [Algebra R A] [Ring B] [Algebra R B] [CommRing C]
    [Algebra R C] (f : A →ₐ[R] C) (g : B →ₐ[R] C) :
    (∀ (a a' : A) (b b' : B), (a ⊗ₜ[R] b) * (a' ⊗ₜ[R] b') = (a * a') ⊗ₜ (b * b')) ∧
    (1 : A ⊗[R] B) = 1 ⊗ₜ 1 ∧
    (∀ a : A, (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] B) a = a ⊗ₜ 1) ∧
    (∀ b : B, (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B) b = 1 ⊗ₜ b) ∧
    (∀ (a : A) (b : B), Commute (a ⊗ₜ[R] (1 : B)) ((1 : A) ⊗ₜ[R] b)) ∧
    (∀ μ : A ⊗[R] B →ₗ[R] A ⊗[R] B →ₗ[R] A ⊗[R] B,
      (∀ (a a' : A) (b b' : B), μ (a ⊗ₜ b) (a' ⊗ₜ b') = (a * a') ⊗ₜ (b * b')) →
        μ = LinearMap.mul R (A ⊗[R] B)) ∧
    ∃! h : A ⊗[R] B →ₐ[R] C, ∀ a b, h (a ⊗ₜ b) = f a * g b := by
  refine ⟨Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    fun a b => ?_, fun μ hμ => ?_, Algebra.TensorProduct.productMap f g,
    Algebra.TensorProduct.productMap_apply_tmul f g, fun h hh => ?_⟩
  · change (a ⊗ₜ[R] (1 : B)) * ((1 : A) ⊗ₜ[R] b) = ((1 : A) ⊗ₜ[R] b) * (a ⊗ₜ[R] (1 : B))
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  · exact TensorProduct.ext' fun a b => TensorProduct.ext' fun a' b' => by
      rw [hμ, LinearMap.mul_apply', Algebra.TensorProduct.tmul_mul_tmul]
  · exact Algebra.TensorProduct.ext' fun a b => by
      rw [hh, Algebra.TensorProduct.productMap_apply_tmul]

 

@[book "thm:tnsm-algebra"]
theorem algebra_comm_book {A B : Type*} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    (x y : A ⊗[R] B) : x * y = y * x :=
  mul_comm x y

 

@[book "prop:tnsm-matrix-algebras"]
theorem matrix_algebras_book (m n : Type*) [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] :
    ∃ e : (Matrix m m R ⊗[R] Matrix n n R) ≃ₐ[R] Matrix (m × n) (m × n) R,
      ∀ A B, e (A ⊗ₜ B) = Matrix.kronecker A B :=
  ⟨Matrix.kroneckerAlgEquiv m n R, fun _ _ => rfl⟩

open Complex ComplexConjugate

 
noncomputable def ccMapBook : ℂ ⊗[ℝ] ℂ →ₐ[ℝ] ℂ × ℂ :=
  Algebra.TensorProduct.productMap ((AlgHom.id ℝ ℂ).prod (AlgHom.id ℝ ℂ))
    ((AlgHom.id ℝ ℂ).prod conjAe.toAlgHom)

theorem ccMapBook_tmul (z w : ℂ) : ccMapBook (z ⊗ₜ w) = (z * w, z * conj w) := by
  simp [ccMapBook, Algebra.TensorProduct.productMap_apply_tmul]

theorem ccMapBook_surjective : Surjective ccMapBook := by
  intro p
  refine ⟨(p.1 / 2) ⊗ₜ 1 - (p.1 / 2 * I) ⊗ₜ I + (p.2 / 2) ⊗ₜ 1 + (p.2 / 2 * I) ⊗ₜ I, ?_⟩
  simp only [map_add, map_sub, ccMapBook_tmul]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.fst_sub]
    linear_combination (p.2 / 2 - p.1 / 2) * I_mul_I
  · simp only [Prod.snd_add, Prod.snd_sub, map_one, conj_I]
    linear_combination (p.1 / 2 - p.2 / 2) * I_mul_I

 
noncomputable def ccE1Book : ℂ ⊗[ℝ] ℂ := (1 / 2 : ℝ) • ((1 : ℂ) ⊗ₜ[ℝ] (1 : ℂ) - I ⊗ₜ I)

 
noncomputable def ccE2Book : ℂ ⊗[ℝ] ℂ := (1 / 2 : ℝ) • ((1 : ℂ) ⊗ₜ[ℝ] (1 : ℂ) + I ⊗ₜ I)

theorem ccMapBook_e1 : ccMapBook ccE1Book = (1, 0) := by
  norm_num [ccE1Book, ccMapBook_tmul, Prod.ext_iff]

theorem ccMapBook_e2 : ccMapBook ccE2Book = (0, 1) := by
  norm_num [ccE2Book, ccMapBook_tmul, Prod.ext_iff]

 

@[book "prop:tnsm-cc"]
theorem cc_book : ∃ e : ℂ ⊗[ℝ] ℂ ≃ₐ[ℝ] ℂ × ℂ, (∀ z w, e (z ⊗ₜ w) = (z * w, z * conj w)) ∧
    e ccE1Book = (1, 0) ∧ e ccE2Book = (0, 1) ∧ ccE1Book + ccE2Book = 1 ∧
    IsIdempotentElem ccE1Book ∧ IsIdempotentElem ccE2Book ∧ ccE1Book * ccE2Book = 0 := by
  have hrank : Module.finrank ℝ (ℂ ⊗[ℝ] ℂ) = Module.finrank ℝ (ℂ × ℂ) := by
    rw [Module.finrank_tensorProduct, Module.finrank_prod, finrank_real_complex]
  have hinj : Injective ccMapBook :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank
      (f := ccMapBook.toLinearMap)).mpr ccMapBook_surjective
  refine ⟨AlgEquiv.ofBijective ccMapBook ⟨hinj, ccMapBook_surjective⟩, ccMapBook_tmul,
    ccMapBook_e1, ccMapBook_e2, hinj ?_, hinj ?_, hinj ?_, hinj ?_⟩
  · rw [map_add, ccMapBook_e1, ccMapBook_e2, map_one]
    exact Prod.ext (by simp) (by simp)
  · rw [map_mul, ccMapBook_e1]
    exact Prod.ext (by simp) (by simp)
  · rw [map_mul, ccMapBook_e2]
    exact Prod.ext (by simp) (by simp)
  · rw [map_mul, ccMapBook_e1, ccMapBook_e2, map_zero]
    exact Prod.ext (by simp) (by simp)

end Algebras

end Math3.A6
```
-/

/-!
## A6 Chapter 6: Hom and the tensor-hom adjunction

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A6/Ch06HomAdjunction.lean) · 13 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves results of Chapter 6 of the volume A6.

* `Hom(R/I, N)`, Hom out of sums and into products, and the left exactness of Hom.
* Projective modules by the functor `Hom(P, -)`.
* Dual modules, the double dual, and `M* ⊗ N ≅ Hom(M, N)` for finite projective `M`.
* The tensor-hom adjunction, extension of scalars, induced modules and Frobenius reciprocity.
* Tensoring is right exact and keeps direct sums.

Not stated here: part 2 of `prop:hadj-cyclic-hom`, sums and products of families with more
than two members in `prop:hadj-sums-products`, part 3 of `prop:hadj-double-dual`, the
bimodule form and the naturality of `thm:hadj-adjunction`, parts 1 and 2 of
`prop:hadj-left-adjoint`, and the rows of the chapter that the sort marks as not now.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.RepresentationTheory.Induced
import Mathlib.Tactic.TFAE
import Math3.Core

 

namespace Math3.A6

open Function TensorProduct

universe u

section HomBasics

variable {R : Type*} [Ring R] {N : Type*} [AddCommGroup N] [Module R N]

 

@[book "prop:hadj-cyclic-hom"]
theorem cyclic_hom_book (I : Submodule R R) :
    (∀ f : (R ⧸ I) →ₗ[R] N, ∀ a ∈ I, a • f (I.mkQ 1) = 0) ∧
    Injective (fun f : (R ⧸ I) →ₗ[R] N => f (I.mkQ 1)) ∧
    ∀ n : N, (∀ a ∈ I, a • n = 0) → ∃ f : (R ⧸ I) →ₗ[R] N, f (I.mkQ 1) = n := by
  refine ⟨fun f a ha => ?_, fun f g h => Submodule.linearMap_qext I (LinearMap.ext_ring h),
    fun n hn => ?_⟩
  · have h0 : a • I.mkQ (1 : R) = 0 := by
      rw [← map_smul, smul_eq_mul, mul_one, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact ha
    rw [← map_smul, h0, map_zero]
  · have hle : I ≤ LinearMap.ker (LinearMap.toSpanSingleton R N n) := fun a ha =>
      LinearMap.mem_ker.mpr (by rw [LinearMap.toSpanSingleton_apply]; exact hn a ha)
    refine ⟨I.liftQ (LinearMap.toSpanSingleton R N n) hle, ?_⟩
    rw [Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, one_smul]

end HomBasics

section Exactness

variable {R : Type*} [Ring R]

 

@[book "thm:hadj-left-exact"]
theorem left_exact_book {A B C : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] [AddCommGroup C] [Module R C] (M N : Type*) [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {f : A →ₗ[R] B} {g : B →ₗ[R] C} (hfg : Exact f g) :
    (Injective f → Injective (fun u : M →ₗ[R] A => f ∘ₗ u) ∧
      Exact (fun u : M →ₗ[R] A => f ∘ₗ u) (fun v : M →ₗ[R] B => g ∘ₗ v)) ∧
    (Surjective g → Injective (fun w : C →ₗ[R] N => w ∘ₗ g) ∧
      Exact (fun w : C →ₗ[R] N => w ∘ₗ g) (fun v : B →ₗ[R] N => v ∘ₗ f)) := by
  refine ⟨fun hf => ⟨fun u u' h => LinearMap.ext fun x => hf (LinearMap.congr_fun h x),
    fun v => ⟨fun hv => ?_, ?_⟩⟩, fun hg => ⟨fun w w' h => (LinearMap.cancel_right hg).mp h,
    fun v => ⟨fun hv => ?_, ?_⟩⟩⟩
  · have hmem : ∀ x, v x ∈ LinearMap.range f := fun x =>
      LinearMap.mem_range.mpr ((hfg (v x)).mp (LinearMap.congr_fun hv x))
    have key : ∀ y : LinearMap.range f, f ((LinearEquiv.ofInjective f hf).symm y) = y :=
      fun y => by rw [← LinearEquiv.ofInjective_apply (h := hf), LinearEquiv.apply_symm_apply]
    exact ⟨(LinearEquiv.ofInjective f hf).symm.toLinearMap ∘ₗ
      v.codRestrict (LinearMap.range f) hmem, LinearMap.ext fun x => key _⟩
  · rintro ⟨u, rfl⟩
    change g ∘ₗ (f ∘ₗ u) = 0
    rw [← LinearMap.comp_assoc, hfg.linearMap_comp_eq_zero, LinearMap.zero_comp]
  · have hle : LinearMap.ker g ≤ LinearMap.ker v := fun b hb => by
      obtain ⟨a, rfl⟩ := (hfg b).mp (LinearMap.mem_ker.mp hb)
      exact LinearMap.mem_ker.mpr (LinearMap.congr_fun hv a)
    refine ⟨(LinearMap.ker g).liftQ v hle ∘ₗ (g.quotKerEquivOfSurjective hg).symm.toLinearMap,
      LinearMap.ext fun b => ?_⟩
    change (LinearMap.ker g).liftQ v hle ((g.quotKerEquivOfSurjective hg).symm (g b)) = v b
    rw [(LinearEquiv.symm_apply_eq _).mpr (LinearMap.quotKerEquivOfSurjective_apply_mk g hg b).symm,
      Submodule.liftQ_apply]
  · rintro ⟨w, rfl⟩
    change (w ∘ₗ g) ∘ₗ f = 0
    rw [LinearMap.comp_assoc, hfg.linearMap_comp_eq_zero, LinearMap.comp_zero]

 

@[book "thm:hadj-projective"]
theorem projective_book {R : Type u} [Ring R] (P : Type u) [AddCommGroup P] [Module R P] :
    List.TFAE [Module.Projective R P,
      ∀ (B C : Type u) [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
        (p : B →ₗ[R] C), Surjective p → Surjective (fun u : P →ₗ[R] B => p ∘ₗ u),
      ∀ (A B C : Type u) [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
        [AddCommGroup C] [Module R C] (f : A →ₗ[R] B) (g : B →ₗ[R] C), Injective f →
        Exact f g → Surjective g → Injective (fun u : P →ₗ[R] A => f ∘ₗ u) ∧
          Exact (fun u : P →ₗ[R] A => f ∘ₗ u) (fun v : P →ₗ[R] B => g ∘ₗ v) ∧
          Surjective (fun v : P →ₗ[R] B => g ∘ₗ v)] := by
  tfae_have 1 → 2 := by
    intro h B C _ _ _ _ p hp w
    exact Module.projective_lifting_property p w hp
  tfae_have 2 → 1 := fun h => Module.Projective.of_lifting_property (fun f g hf => h _ _ f hf g)
  tfae_have 2 → 3 := by
    intro h A B C _ _ _ _ _ _ f g hf hfg hg
    exact ⟨((left_exact_book P P hfg).1 hf).1, ((left_exact_book P P hfg).1 hf).2,
      h B C g hg⟩
  tfae_have 3 → 2 := by
    intro h B C _ _ _ _ p hp
    exact (h (LinearMap.ker p) B C (LinearMap.ker p).subtype p (Submodule.injective_subtype _)
      (LinearMap.exact_subtype_ker_map p) hp).2.2
  tfae_finish

end Exactness

section Duals

variable {R : Type*} [CommRing R] {M N P : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

 

@[book "prop:hadj-sums-products"]
theorem sums_products_book {M₁ M₂ N₁ N₂ : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂]
    [Module R N₂] :
    Nonempty (((M₁ →ₗ[R] N) × (M₂ →ₗ[R] N)) ≃ₗ[R] (M₁ × M₂ →ₗ[R] N)) ∧
    Nonempty (((M →ₗ[R] N₁) × (M →ₗ[R] N₂)) ≃ₗ[R] (M →ₗ[R] N₁ × N₂)) :=
  ⟨⟨LinearMap.coprodEquiv (S := R)⟩, ⟨LinearMap.prodEquiv (S := R)⟩⟩

variable (R M) in
 

@[book "def:hadj-dual-module"]
abbrev DualBook : Type _ := Module.Dual R M

 

@[book "prop:hadj-double-dual"]
theorem double_dual_book (f : M →ₗ[R] N) :
    f.dualMap.dualMap ∘ₗ Module.Dual.eval R M = Module.Dual.eval R N ∘ₗ f ∧
    ∀ [Module.Finite R M] [Module.Projective R M], Bijective (Module.Dual.eval R M) := by
  refine ⟨LinearMap.ext fun x => LinearMap.ext fun φ => rfl, ?_⟩
  intro _ _
  apply Module.bijective_dual_eval

 

@[book "thm:hadj-dual-tensor"]
theorem dual_tensor_book :
    (∃! θ : Module.Dual R M ⊗[R] N →ₗ[R] M →ₗ[R] N, ∀ φ n m, θ (φ ⊗ₜ n) m = φ m • n) ∧
    ∀ [Module.Finite R M] [Module.Projective R M], Bijective (dualTensorHom R M N) := by
  refine ⟨⟨dualTensorHom R M N, fun φ n m => dualTensorHom_apply φ m n,
    fun θ hθ => ext' fun φ n => LinearMap.ext fun m => by rw [hθ, dualTensorHom_apply]⟩, ?_⟩
  intro _ _
  apply dualTensorHom_bijective

 

@[book "thm:hadj-adjunction"]
theorem adjunction_book :
    ∃ Φ : (M ⊗[R] N →ₗ[R] P) ≃ₗ[R] (N →ₗ[R] M →ₗ[R] P), ∀ f n m, Φ f n m = f (m ⊗ₜ n) :=
  ⟨((TensorProduct.comm R M N).arrowCongr (LinearEquiv.refl R P)).trans
    (TensorProduct.lift.equiv (RingHom.id R) N M P).symm, fun f n m => by simp⟩

 

@[book "thm:hadj-scalars"]
theorem scalars_book {S : Type*} [CommRing S] [Algebra R S] [Module S N] [IsScalarTower R S N]
    (g : M →ₗ[R] N) : ∃! h : S ⊗[R] M →ₗ[S] N, ∀ m, h (1 ⊗ₜ m) = g m := by
  refine ⟨g.liftBaseChange S, fun m => by simp, fun h hh => ?_⟩
  refine TensorProduct.AlgebraTensorModule.ext fun s m => ?_
  have hs : s ⊗ₜ[R] m = s • ((1 : S) ⊗ₜ[R] m) := by rw [smul_tmul', smul_eq_mul, mul_one]
  rw [hs, map_smul, map_smul, hh, LinearMap.liftBaseChange_tmul, one_smul]

 

@[book "prop:hadj-left-adjoint"]
theorem left_adjoint_book {N' N'' : Type*} [AddCommGroup N'] [Module R N'] [AddCommGroup N'']
    [Module R N''] {f : N' →ₗ[R] N} {g : N →ₗ[R] N''} (hfg : Exact f g) (hg : Surjective g)
    {ι : Type*} [DecidableEq ι] (Q : ι → Type*) [∀ i, AddCommGroup (Q i)] [∀ i, Module R (Q i)] :
    (Exact (f.lTensor M) (g.lTensor M) ∧ Surjective (g.lTensor M)) ∧
    ∃ e : M ⊗[R] DirectSum ι Q ≃ₗ[R] DirectSum ι (fun i => M ⊗[R] Q i),
      ∀ (x : M) i (y : Q i), e (x ⊗ₜ DirectSum.lof R ι Q i y) =
        DirectSum.lof R ι (fun i => M ⊗[R] Q i) i (x ⊗ₜ y) :=
  ⟨⟨lTensor_exact M hfg hg, LinearMap.lTensor_surjective M hg⟩, directSumRight R R M Q,
    fun x i y => by rw [directSumRight_tmul_lof]⟩

end Duals

section Induced

variable {k G : Type u} [CommRing k] [Group G]

 

@[book "def:hadj-induced-module"]
noncomputable abbrev InducedBook (H : Subgroup G) (V : Rep.{u} k H) : Rep.{u} k G :=
  Rep.ind H.subtype V

 

@[book "prop:hadj-frobenius-reciprocity"]
theorem frobenius_reciprocity_book (H : Subgroup G) (V : Rep.{u} k H) (W : Rep.{u} k G) :
    Nonempty ((InducedBook H V ⟶ W) ≃ₗ[k] (V ⟶ Rep.res H.subtype W)) :=
  ⟨Rep.indResHomEquiv H.subtype V W⟩

end Induced

end Math3.A6
```
-/

/-!
## A6 Chapter 7: Injective and flat modules

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A6/Ch07InjectiveFlat.lean) · 18 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves results of Chapter 7 of the volume A6.

* Injective modules, Baer's criterion, divisible modules and the Prüfer groups.
* Character modules and the embedding of each module in an injective module.
* Flat modules: projective modules are flat, flat means torsion free over a PID, and the
  character module test of Lambek.
* Localized modules, localization as a tensor product, exactness, and local to global tests.

Not stated here: part 2 of `prop:injf-injective-forms`, the splitting `B = j(E) ⊕ ker r` of
part 3, parts 2 and 3 of `prop:injf-prufer`, part 1 of `thm:injf-enough-injectives`, the
right module structure of `def:injf-character-module` over a ring that is not commutative,
and the rows of the chapter that the sort marks as not now.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.Algebra.Module.Projective
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.Tensor
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.LocalProperties.Exactness
import Mathlib.RingTheory.LocalProperties.Submodule
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Instances.AddCircle.Defs
import Math3.Core

 

namespace Math3.A6

open Function TensorProduct DirectSum

universe u v w

section Injective

variable {R : Type u} [Ring R] {E : Type v} [AddCommGroup E] [Module R E]

 

@[book "def:injf-injective"]
abbrev InjectiveBook (R : Type u) [Ring R] (E : Type v) [AddCommGroup E] [Module R E] : Prop :=
  Module.Injective R E

 
theorem injectiveBook_iff : InjectiveBook R E ↔
    ∀ ⦃A B : Type v⦄ [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B]
      (i : A →ₗ[R] B), Injective i → ∀ f : A →ₗ[R] E, ∃ g : B →ₗ[R] E, g ∘ₗ i = f := by
  constructor
  · intro h A B _ _ _ _ i hi f
    have : Module.Injective R E := h
    obtain ⟨g, hg⟩ := Module.Injective.out i hi f
    exact ⟨g, LinearMap.ext hg⟩
  · intro h
    refine ⟨?_⟩
    intro A B _ _ _ _ i hi f
    obtain ⟨g, hg⟩ := h i hi f
    exact ⟨g, fun x => LinearMap.congr_fun hg x⟩

 

theorem injective_forms_book [Module.Injective R E] {B : Type v} [AddCommGroup B] [Module R B]
    (j : E →ₗ[R] B) (hj : Injective j) : ∃ r : B →ₗ[R] E, r ∘ₗ j = LinearMap.id := by
  obtain ⟨r, hr⟩ := Module.Injective.out j hj LinearMap.id
  exact ⟨r, LinearMap.ext hr⟩

 

@[book "thm:injf-baer"]
theorem baer_book [Small.{v} R] :
    (Module.Injective R E ↔ Module.Baer R E) ∧
    (Module.Baer R E ↔ ∀ (I : Ideal R) (f : I →ₗ[R] E), ∃ e : E,
      ∀ (a : R) (ha : a ∈ I), f ⟨a, ha⟩ = a • e) := by
  refine ⟨Module.Baer.iff_injective.symm, fun h I f => ?_, fun h I f => ?_⟩
  · obtain ⟨g, hg⟩ := h I f
    refine ⟨g 1, fun a ha => ?_⟩
    rw [← hg a ha, ← map_smul, smul_eq_mul, mul_one]
  · obtain ⟨e, he⟩ := h I f
    exact ⟨LinearMap.toSpanSingleton R E e, fun a ha => by
      rw [LinearMap.toSpanSingleton_apply, he a ha]⟩

end Injective

section Divisible

 

@[book "def:injf-divisible"]
def IsDivisibleBook (R : Type*) [CommRing R] (D : Type*) [AddCommGroup D] [Module R D] : Prop :=
  ∀ r : R, r ≠ 0 → ∀ d : D, ∃ x : D, r • x = d

variable {R : Type u} [CommRing R]

 

@[book "thm:injf-pid-divisible"]
theorem pid_divisible_book [IsDomain R] {E : Type u} [AddCommGroup E] [Module R E] :
    (Module.Injective R E → IsDivisibleBook R E) ∧
    (IsPrincipalIdealRing R → IsDivisibleBook R E → Module.Injective R E) := by
  refine ⟨fun _ r hr d => ?_, fun hpid hd => ?_⟩
  · have hinj : Injective (LinearMap.toSpanSingleton R R r) := fun x y hxy =>
      mul_right_cancel₀ hr (by simpa using hxy)
    obtain ⟨h, hh⟩ := Module.Injective.out _ hinj (LinearMap.toSpanSingleton R E d)
    refine ⟨h 1, ?_⟩
    have h1 := hh 1
    simp only [LinearMap.toSpanSingleton_apply, one_smul] at h1
    rw [← h1, ← map_smul, smul_eq_mul, mul_one]
  · refine Module.Baer.injective fun I g => ?_
    rcases hpid.principal I with ⟨m, rfl⟩
    obtain rfl | h0 := eq_or_ne m 0
    · refine ⟨0, fun n hn => ?_⟩
      rw [Submodule.span_zero_singleton, Submodule.mem_bot] at hn
      subst hn
      exact (map_zero g).symm
    · obtain ⟨x, hx⟩ := hd m h0 (g ⟨m, Submodule.subset_span (Set.mem_singleton _)⟩)
      refine ⟨LinearMap.toSpanSingleton R E x, fun n hn => ?_⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hn
      rw [LinearMap.toSpanSingleton_apply, smul_assoc, hx, ← map_smul]
      rfl

 

@[book "def:injf-prufer-group"]
def PruferBook (p : ℕ) [hp : Fact p.Prime] : AddSubgroup (AddCircle (1 : ℚ)) where
  carrier := {x | ∃ (a : ℤ) (k : ℕ), x = (((a : ℚ) / (p : ℚ) ^ k : ℚ) : AddCircle (1 : ℚ))}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    rintro _ _ ⟨a, k, rfl⟩ ⟨b, l, rfl⟩
    refine ⟨a * p ^ l + b * p ^ k, k + l, ?_⟩
    rw [← AddCircle.coe_add]
    congr 1
    push_cast
    rw [div_add_div _ _ (pow_ne_zero _ hp0) (pow_ne_zero _ hp0), pow_add]
    ring
  neg_mem' := by
    rintro _ ⟨a, k, rfl⟩
    refine ⟨-a, k, ?_⟩
    rw [← AddCircle.coe_neg]
    congr 1
    push_cast
    ring

 
theorem addCircle_coe_eq_of_sub_int {q₁ q₂ : ℚ} (z : ℤ) (h : q₁ = q₂ + z) :
    (q₁ : AddCircle (1 : ℚ)) = q₂ := by
  have h0 : ((z : ℚ) : AddCircle (1 : ℚ)) = 0 :=
    (AddCircle.coe_eq_zero_iff (p := (1 : ℚ))).mpr ⟨z, by simp⟩
  rw [h, AddCircle.coe_add, h0, add_zero]

 

theorem prufer_book (p : ℕ) [hp : Fact p.Prime] : IsDivisibleBook ℤ (PruferBook p) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have key : ∀ n : ℕ, n ≠ 0 → ∀ d : PruferBook p, ∃ x : PruferBook p, (n : ℤ) • x = d := by
    rintro n hn ⟨_, a, k, rfl⟩
    obtain ⟨e, m, hpm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.out.ne_one
    have hcop : IsCoprime (m : ℤ) ((p : ℤ) ^ (k + e)) := by
      rw [← Nat.cast_pow, Nat.isCoprime_iff_coprime]
      exact Nat.Coprime.pow_right _
        (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hpm))
    obtain ⟨u, w, huw⟩ := hcop
    have huwQ : (u : ℚ) * m + w * (p : ℚ) ^ (k + e) = 1 := by exact_mod_cast huw
    refine ⟨⟨_, a * u, k + e, rfl⟩, Subtype.ext ?_⟩
    change ((p ^ e * m : ℕ) : ℤ) • ((((a * u : ℤ) : ℚ) / (p : ℚ) ^ (k + e) : ℚ) :
      AddCircle (1 : ℚ)) = (((a : ℚ) / (p : ℚ) ^ k : ℚ) : AddCircle (1 : ℚ))
    rw [← AddCircle.coe_zsmul]
    refine addCircle_coe_eq_of_sub_int (-(a * w * (p : ℤ) ^ e)) ?_
    have hq : (p : ℚ) ^ k * ((p : ℚ) ^ k)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hp0)
    have hr : (p : ℚ) ^ e * ((p : ℚ) ^ e)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hp0)
    rw [zsmul_eq_mul]
    push_cast
    linear_combination (a * ((p : ℚ) ^ k)⁻¹ * m * u) * hr + (a * ((p : ℚ) ^ k)⁻¹) * huwQ -
      (a * w * (p : ℚ) ^ e) * hq
  intro r hr d
  have hn : r.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hr
  obtain ⟨x, hx⟩ := key r.natAbs hn d
  rcases Int.natAbs_eq r with h | h
  · exact ⟨x, by rw [h]; exact hx⟩
  · exact ⟨-x, by rw [h, neg_smul_neg]; exact hx⟩

end Divisible

section Character

variable {R : Type u} [CommRing R]

 

@[book "def:injf-character-module"]
abbrev CharacterModuleBook (M : Type*) [AddCommGroup M] : Type _ := CharacterModule M

 

@[book "prop:injf-character"]
theorem character_book {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] :
    (∀ m : M, m ≠ 0 → ∃ φ : CharacterModuleBook M, φ m ≠ 0) ∧
    ∀ u : M →ₗ[R] N, Injective u ↔ Surjective (CharacterModule.dual u) :=
  ⟨fun _ hm => CharacterModule.exists_character_apply_ne_zero_of_ne_zero hm,
    fun _ => CharacterModule.dual_surjective_iff_injective.symm⟩

end Character

 

@[book "thm:injf-enough-injectives"]
theorem enough_injectives_book {R : Type u} [Ring R] [Small.{v} R] (M : Type v)
    [AddCommGroup M] [Module R M] :
    ∃ (Q : Type v) (_ : AddCommGroup Q) (_ : Module R Q) (f : M →ₗ[R] Q),
      Module.Injective R Q ∧ Injective f := by
  let X : ModuleCat.{v} R := ModuleCat.of R M
  let Y : ModuleCat.{v} R := CategoryTheory.Injective.under X
  have : CategoryTheory.Injective (ModuleCat.of R Y) :=
    (inferInstance : CategoryTheory.Injective (CategoryTheory.Injective.under X))
  exact ⟨Y, inferInstance, inferInstance, (CategoryTheory.Injective.ι X).hom,
    Module.injective_module_of_injective_object R Y,
    (ModuleCat.mono_iff_injective (CategoryTheory.Injective.ι X)).mp inferInstance⟩

section Flat

variable {R : Type u} [CommRing R]

 

@[book "def:injf-flat"]
abbrev FlatBook (R : Type u) [CommRing R] (N : Type v) [AddCommGroup N] [Module R N] : Prop :=
  Module.Flat R N

 
theorem flatBook_iff {N : Type v} [AddCommGroup N] [Module R N] : FlatBook R N ↔
    ∀ ⦃A B : Type (max u v)⦄ [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B]
      (f : A →ₗ[R] B), Injective f → Injective (f.rTensor N) :=
  Module.Flat.iff_rTensor_preserves_injective_linearMap

 

@[book "prop:injf-projective-flat"]
theorem projective_flat_book :
    Module.Flat R R ∧
    (∀ {ι : Type v} (N : ι → Type w) [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)],
      Module.Flat R (⨁ i, N i) ↔ ∀ i, Module.Flat R (N i)) ∧
    (∀ (P : Type v) [AddCommGroup P] [Module R P], Module.Free R P → Module.Flat R P) ∧
    (∀ (P : Type v) [AddCommGroup P] [Module R P], Module.Projective R P → Module.Flat R P) :=
  ⟨inferInstance, fun _ _ _ => Module.Flat.directSum_iff .., fun _ _ _ _ => inferInstance,
    fun _ _ _ _ => inferInstance⟩

 

@[book "thm:injf-flat-torsion-free"]
theorem flat_torsion_free_book [IsDomain R] {N : Type v} [AddCommGroup N] [Module R N] :
    (Module.Flat R N → Submodule.torsion R N = ⊥) ∧
    (IsPrincipalIdealRing R → Submodule.torsion R N = ⊥ → Module.Flat R N) :=
  ⟨fun _ => Module.Flat.torsion_eq_bot,
    fun _ h => Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr h⟩

 
theorem rat_to_int_eq_zero (φ : ℚ →ₗ[ℤ] ℤ) : φ = 0 := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = (φ x).natAbs + 1 := ⟨_, rfl⟩
  have hq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hx : x = (n : ℤ) • (x / n) := by
    rw [zsmul_eq_mul, Int.cast_natCast, mul_div_cancel₀ x hq]
  have key : φ x = (n : ℤ) * φ (x / n) := by
    conv_lhs => rw [hx]
    rw [map_zsmul, smul_eq_mul]
  rw [LinearMap.zero_apply]
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨_, key⟩ (by rw [Int.natAbs_natCast, hn]; omega)

 

@[book "prop:injf-q-not-projective"]
theorem q_not_projective_book :
    Module.Flat ℤ ℚ ∧ Module.Injective ℤ ℚ ∧ ¬ Module.Projective ℤ ℚ := by
  have hdiv : IsDivisibleBook ℤ ℚ := fun r hr d => by
    have hr' : (r : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hr
    exact ⟨d / r, by rw [zsmul_eq_mul, mul_div_cancel₀ d hr']⟩
  refine ⟨IsLocalization.flat ℚ (nonZeroDivisors ℤ),
    (pid_divisible_book (R := ℤ) (E := ℚ)).2 inferInstance hdiv, fun hP => ?_⟩
  obtain ⟨s, hs⟩ := Module.projective_def'.mp hP
  have h1 : s 1 = 0 := Finsupp.ext fun i => by
    simpa using LinearMap.congr_fun (rat_to_int_eq_zero (Finsupp.lapply i ∘ₗ s)) 1
  have h2 := LinearMap.congr_fun hs 1
  rw [LinearMap.comp_apply, h1, map_zero, LinearMap.id_apply] at h2
  exact one_ne_zero h2.symm

 

@[book "prop:injf-lambek"]
theorem lambek_book [Small.{v} R] {N : Type v} [AddCommGroup N] [Module R N] :
    Module.Flat R N ↔ Module.Injective R (CharacterModuleBook N) :=
  Module.Flat.iff_characterModule_injective

end Flat

section Localization

variable {R : Type u} [CommRing R]

 

@[book "def:injf-localized-module"]
abbrev LocalizedModuleBook (S : Submonoid R) (M : Type*) [AddCommGroup M] [Module R M] :
    Type _ :=
  LocalizedModule S M

 

@[book "thm:injf-localization-tensor"]
theorem localization_tensor_book (S : Submonoid R) (M : Type*) [AddCommGroup M]
    [Module R M] :
    ∃ e : Localization S ⊗[R] M ≃ₗ[Localization S] LocalizedModuleBook S M,
      (∀ (r : R) (s : S) (m : M),
        e (Localization.mk r s ⊗ₜ m) = LocalizedModule.mk (r • m) s) ∧
      ∀ (m : M) (s : S), e.symm (LocalizedModule.mk m s) = Localization.mk 1 s ⊗ₜ m := by
  refine ⟨(LocalizedModule.equivTensorProduct S M).symm, fun r s m => ?_, fun m s => ?_⟩
  · rw [LocalizedModule.equivTensorProduct_symm_apply_tmul, LocalizedModule.smul'_mk]
  · rw [LinearEquiv.symm_symm, ← LinearEquiv.eq_symm_apply,
      LocalizedModule.equivTensorProduct_symm_apply_tmul, one_smul]

 

@[book "prop:injf-localization-exact"]
theorem localization_exact_book (S : Submonoid R) {A B C : Type*} [AddCommGroup A]
    [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (hfg : Exact f g) :
    Exact (IsLocalizedModule.map S (LocalizedModule.mkLinearMap S A)
        (LocalizedModule.mkLinearMap S B) f)
      (IsLocalizedModule.map S (LocalizedModule.mkLinearMap S B)
        (LocalizedModule.mkLinearMap S C) g) ∧
    Module.Flat R (Localization S) :=
  ⟨LocalizedModule.map_exact S f g hfg, IsLocalization.flat _ S⟩

 

@[book "thm:injf-local-global"]
theorem local_global_book {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] :
    ((∀ (J : Ideal R) [J.IsMaximal], Subsingleton (LocalizedModule J.primeCompl M)) →
      Subsingleton M) ∧
    ∀ f : M →ₗ[R] N,
      (Injective f ↔
        ∀ (J : Ideal R) [J.IsMaximal], Injective (LocalizedModule.map J.primeCompl f)) ∧
      (Surjective f ↔
        ∀ (J : Ideal R) [J.IsMaximal], Surjective (LocalizedModule.map J.primeCompl f)) :=
  ⟨fun h => Module.subsingleton_of_localization_maximal
      (fun J _ => LocalizedModule J.primeCompl M)
      (fun J _ => LocalizedModule.mkLinearMap J.primeCompl M) h,
    fun f => ⟨⟨fun hf _ _ => LocalizedModule.map_injective _ f hf,
      injective_of_localized_maximal f⟩,
      ⟨fun hf _ _ => LocalizedModule.map_surjective _ f hf,
      surjective_of_localized_maximal f⟩⟩⟩

end Localization

end Math3.A6
```
-/

/-!
## A6 Chapter 8: Tensor, symmetric and exterior algebras

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A6/Ch08TensorAlgebras.lean) · 17 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves results of Chapter 8 of the volume A6.

* Tensor powers of free modules, the tensor algebra, the free algebra and the universal
  property of the tensor algebra.
* The symmetric algebra and polynomial rings, the exterior algebra and its basis.
* Determinants, the adjugate, Cayley-Hamilton, and onto endomorphisms of finitely generated
  modules.
* Fitting ideals, Clifford algebras and the quaternions.

Not stated here: the formula on the top exterior power in `prop:talg-det-top`, the rank of
`S^k(M)` in `thm:talg-polynomials`, the ranks of `Λ^k(M)` in `thm:talg-exterior-basis`, the
basis of products `e_S` in `thm:talg-clifford-dimension`, and the rows of the chapter that the
sort marks as not now.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Algebra.QuaternionBasis
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.CliffordAlgebra.Equivs
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FreeAlgebra
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.LinearAlgebra.TensorAlgebra.ToTensorPower
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.OrzechProperty
import Math3.Core

 

namespace Math3.A6

open Function Module TensorProduct PiTensorProduct

section TensorAlgebras

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

 

@[book "lem:talg-words"]
theorem words_book {n : ℕ} (b : Basis (Fin n) R M) (k : ℕ) :
    ∃ B : Basis (Fin k → Fin n) R (⨂[R]^k M), (∀ p, B p = ⨂ₜ[R] i, b (p i)) ∧
      Fintype.card (Fin k → Fin n) = n ^ k :=
  ⟨Basis.piTensorProduct fun _ => b, fun p => Basis.piTensorProduct_apply _ p, by simp⟩

 

@[book "def:talg-tensor-algebra"]
abbrev TensorAlgebraBook (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M] :
    Type _ :=
  TensorAlgebra R M

 

@[book "def:talg-free-algebra"]
abbrev FreeAlgebraBook (R : Type*) [CommRing R] (X : Type*) : Type _ :=
  FreeAlgebra R X

 

@[book "thm:talg-universal"]
theorem universal_algebra_book {A : Type*} [Semiring A] [Algebra R A] (f : M →ₗ[R] A) :
    (∃! F : TensorAlgebraBook R M →ₐ[R] A, ∀ x, F (TensorAlgebra.ι R x) = f x) ∧
    ∀ F : TensorAlgebraBook R M →ₐ[R] A, (∀ x, F (TensorAlgebra.ι R x) = f x) →
      ∀ l : List M, F (l.map (TensorAlgebra.ι R)).prod = (l.map f).prod := by
  refine ⟨⟨TensorAlgebra.lift R f, TensorAlgebra.lift_ι_apply f, fun F hF =>
    TensorAlgebra.hom_ext (LinearMap.ext fun x => by simp [hF])⟩, fun F hF l => ?_⟩
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.prod_cons, map_mul, hF, ih]

 

@[book "def:talg-symmetric-algebra"]
abbrev SymmetricAlgebraBook (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M]
    [Module R M] : Type _ :=
  SymmetricAlgebra R M

 

@[book "thm:talg-polynomials"]
theorem polynomials_book :
    (∀ {A : Type*} [CommRing A] [Algebra R A] (f : M →ₗ[R] A),
      ∃! F : SymmetricAlgebraBook R M →ₐ[R] A, ∀ x, F (SymmetricAlgebra.ι R M x) = f x) ∧
    ∀ {κ : Type*} (b : Basis κ R M), ∃ e : SymmetricAlgebraBook R M ≃ₐ[R] MvPolynomial κ R,
      ∀ i, e (SymmetricAlgebra.ι R M (b i)) = MvPolynomial.X i :=
  ⟨fun f => ⟨SymmetricAlgebra.lift f, SymmetricAlgebra.lift_ι_apply f, fun F hF =>
      SymmetricAlgebra.algHom_ext (LinearMap.ext fun x => by simp [hF])⟩,
    fun b => ⟨SymmetricAlgebra.equivMvPolynomial b,
      SymmetricAlgebra.equivMvPolynomial_ι_apply b⟩⟩

 

@[book "def:talg-exterior-algebra"]
abbrev ExteriorAlgebraBook (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M]
    [Module R M] : Type _ :=
  ExteriorAlgebra R M

 

@[book "thm:talg-exterior-basis"]
theorem exterior_basis_book {I : Type*} [LinearOrder I] (b : Basis I R M) :
    (∀ k : ℕ, ∃ B : Basis (Set.powersetCard I k) R (⋀[R]^k M),
      ∀ s, B s = exteriorPower.ιMulti_family R k b s) ∧
    ∀ [Nontrivial R] [Fintype I], finrank R (ExteriorAlgebraBook R M) = 2 ^ Fintype.card I := by
  refine ⟨fun k => ⟨b.exteriorPower k, fun s => by simp⟩, ?_⟩
  intro _ _
  rw [finrank_eq_card_basis b.ExteriorAlgebra, Fintype.card_finset]

end TensorAlgebras

section Matrices

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

 

theorem det_top_book (A B : Matrix n n R) : (A * B).det = A.det * B.det :=
  Matrix.det_mul A B

 

@[book "prop:talg-adjugate"]
theorem adjugate_book (A : Matrix n n R) :
    A * A.adjugate = A.det • (1 : Matrix n n R) ∧ A.adjugate * A = A.det • (1 : Matrix n n R) :=
  ⟨Matrix.mul_adjugate A, Matrix.adjugate_mul A⟩

 

@[book "prop:talg-det-unit"]
theorem det_unit_book (A : Matrix n n R) :
    (IsUnit A ↔ IsUnit A.det) ∧ A⁻¹ = Ring.inverse A.det • A.adjugate :=
  ⟨Matrix.isUnit_iff_isUnit_det A, Matrix.inv_def A⟩

 

@[book "thm:talg-cayley-hamilton"]
theorem cayley_hamilton_book (A : Matrix n n R) : Polynomial.aeval A A.charpoly = 0 :=
  Matrix.aeval_self_charpoly A

end Matrices

section Modules

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

 

@[book "prop:talg-surjective-injective"]
theorem surjective_injective_book [Module.Finite R M] (f : M →ₗ[R] M) (hf : Surjective f) :
    Bijective f :=
  ⟨OrzechProperty.injective_of_surjective_endomorphism f hf, hf⟩

 

@[book "def:talg-fitting-ideal"]
def FittingIdealBook {n : ℕ} (m : Fin n → M) (j : ℕ) : Ideal R :=
  if n ≤ j then ⊤ else
    Ideal.span {d | ∃ (p : ℕ) (A : Matrix (Fin n) (Fin p) R) (rows : Fin (n - j) → Fin n)
      (cols : Fin (n - j) → Fin p), (∀ c, ∑ i, A i c • m i = 0) ∧
        d = (A.submatrix rows cols).det}

 

@[book "def:talg-clifford-algebra"]
abbrev CliffordAlgebraBook (Q : QuadraticForm R M) : Type _ :=
  CliffordAlgebra Q

end Modules

 

@[book "prop:talg-clifford-quaternions"]
theorem clifford_quaternions_book :
    ∃ e : CliffordAlgebraBook (CliffordAlgebraQuaternion.Q (-1 : ℝ) (-1)) ≃ₐ[ℝ]
      QuaternionAlgebra ℝ (-1) 0 (-1),
      e (CliffordAlgebra.ι _ (1, 0)) = ⟨0, 1, 0, 0⟩ ∧
      e (CliffordAlgebra.ι _ (0, 1)) = ⟨0, 0, 1, 0⟩ ∧
      e (CliffordAlgebra.ι _ (1, 0) * CliffordAlgebra.ι _ (0, 1)) = ⟨0, 0, 0, 1⟩ := by
  refine ⟨CliffordAlgebraQuaternion.equiv, ?_, ?_, ?_⟩
  · simp
  · simp
  · rw [map_mul]
    simp only [CliffordAlgebraQuaternion.equiv_apply, CliffordAlgebraQuaternion.toQuaternion_ι]
    ext <;> simp

 

@[book "thm:talg-clifford-dimension"]
theorem clifford_dimension_book {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (Q : QuadraticForm F V) (h2 : (2 : F) ≠ 0) :
    finrank F (CliffordAlgebraBook Q) = 2 ^ finrank F V := by
  let _ : Invertible (2 : F) := invertibleOfNonzero h2
  rw [(CliffordAlgebra.equivExterior Q).finrank_eq,
    finrank_eq_card_basis (Module.finBasis F V).ExteriorAlgebra, Fintype.card_finset,
    Fintype.card_fin]

end Math3.A6
```
-/

/-!
## A6 Chapter 9: Length and the Krull-Schmidt theorem

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A6/Ch09LengthKrullSchmidt.lean) · 17 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves results of Chapter 9 of the volume A6.

* Artinian and Noetherian modules, and the chain conditions on a ring.
* Composition series, the Jordan-Hölder theorem, and the length of a module.
* Fitting's lemma, indecomposable modules and local rings.

Not stated here: part 2 of `thm:flen-jordan-holder` on strict chains, the chain bound of
`prop:flen-vector-space`, the nilpotent and invertible parts in `thm:flen-fitting`, the rank
loop of `alg:flen-fitting`, and the rows of the chapter that the sort marks as not now.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Algebra.Module.Opposite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Order.JordanHolder
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.FiniteLength
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.SimpleModule.Basic
import Math3.Core

 

namespace Math3.A6

open Function Filter

section ChainConditions

variable (R : Type*) [Ring R] (M : Type*) [AddCommGroup M] [Module R M]

 

@[book "def:flen-artinian-module"]
abbrev IsArtinianBook : Prop :=
  IsArtinian R M

 

theorem isArtinianBook_iff :
    IsArtinianBook R M ↔ ∀ f : ℕ →o (Submodule R M)ᵒᵈ, ∃ n, ∀ m, n ≤ m → f n = f m :=
  (monotone_stabilizes_iff_artinian).symm

variable {R M}

 

@[book "lem:flen-modular"]
theorem modular_book (N A B : Submodule R M) (h : A ≤ B) (hi : A ⊓ N = B ⊓ N)
    (hs : A ⊔ N = B ⊔ N) : A = B :=
  eq_of_le_of_inf_le_of_sup_le h hi.ge hs.ge

 

@[book "prop:flen-extension"]
theorem extension_book (N : Submodule R M) :
    (IsArtinian R M ↔ IsArtinian R N ∧ IsArtinian R (M ⧸ N)) ∧
      (IsNoetherian R M ↔ IsNoetherian R N ∧ IsNoetherian R (M ⧸ N)) :=
  ⟨isArtinian_iff_submodule_quotient N, isNoetherian_iff_submodule_quotient N⟩

 

@[book "cor:flen-finitely-generated"]
theorem finitely_generated_book [Module.Finite R M] :
    (IsArtinianRing R → IsArtinian R M) ∧ (IsNoetherianRing R → IsNoetherian R M) :=
  ⟨fun _ => inferInstance, fun _ => inferInstance⟩

variable (R) in
 

@[book "def:flen-left-artinian"]
def ChainConditionBook (left noetherian : Bool) : Prop :=
  match left, noetherian with
  | true, true => IsNoetherianRing R
  | true, false => IsArtinianRing R
  | false, true => IsNoetherianRing Rᵐᵒᵖ
  | false, false => IsArtinianRing Rᵐᵒᵖ

end ChainConditions

section Length

variable (R : Type*) [Ring R] (M : Type*) [AddCommGroup M] [Module R M]

 

@[book "def:flen-composition-series"]
abbrev CompositionSeriesBook : Type _ :=
  {s : CompositionSeries (Submodule R M) // s.head = ⊥ ∧ s.last = ⊤}

variable {R M}

 
theorem compositionSeriesBook_factor_simple (s : CompositionSeries (Submodule R M))
    (i : Fin s.length) :
    IsSimpleModule R (s i.succ ⧸ (s (Fin.castSucc i)).comap (s i.succ).subtype) := by
  have h : s (Fin.castSucc i) ⋖ s i.succ := s.step i
  exact (covBy_iff_quot_is_simple h.le).mp h

 

@[book "thm:flen-jordan-holder"]
theorem jordan_holder_book (s₁ s₂ : CompositionSeriesBook R M) :
    s₁.1.length = s₂.1.length ∧ ∃ f : Fin s₁.1.length ≃ Fin s₂.1.length, ∀ i,
      Nonempty ((s₁.1 i.succ ⧸ (s₁.1 (Fin.castSucc i)).comap (s₁.1 i.succ).subtype) ≃ₗ[R]
        (s₂.1 (f i).succ ⧸ (s₂.1 (Fin.castSucc (f i))).comap (s₂.1 (f i).succ).subtype)) := by
  obtain ⟨f, hf⟩ := CompositionSeries.jordan_holder s₁.1 s₂.1 (s₁.2.1.trans s₂.2.1.symm)
    (s₁.2.2.trans s₂.2.2.symm)
  exact ⟨by simpa using Fintype.card_congr f, f, fun i => ⟨(hf i).linearEquiv⟩⟩

variable (R M) in
 

@[book "def:flen-length"]
noncomputable abbrev LengthBook : ℕ∞ :=
  Module.length R M

 
theorem lengthBook_eq (s : CompositionSeriesBook R M) : LengthBook R M = s.1.length :=
  (Module.length_compositionSeries s.1 s.2.1 s.2.2).symm

 

@[book "thm:flen-finite-length"]
theorem finite_length_book :
    Nonempty (CompositionSeriesBook R M) ↔ IsNoetherian R M ∧ IsArtinian R M := by
  rw [← isFiniteLength_iff_isNoetherian_isArtinian, isFiniteLength_iff_exists_compositionSeries]
  exact ⟨fun ⟨s⟩ => ⟨s.1, s.2⟩, fun ⟨s, hs⟩ => ⟨⟨s, hs⟩⟩⟩

 

@[book "thm:flen-length-additive"]
theorem length_additive_book {A C : Type*} [AddCommGroup A] [Module R A] [AddCommGroup C]
    [Module R C] (f : A →ₗ[R] M) (g : M →ₗ[R] C) (hf : Injective f) (hg : Surjective g)
    (H : Exact f g) :
    (IsFiniteLength R M ↔ IsFiniteLength R A ∧ IsFiniteLength R C) ∧
      Module.length R M = Module.length R A + Module.length R C := by
  have h := Module.length_eq_add_of_exact f g hf hg H
  refine ⟨?_, h⟩
  rw [← Module.length_ne_top_iff, ← Module.length_ne_top_iff, ← Module.length_ne_top_iff, h,
    ne_eq, ENat.add_eq_top, not_or]

 

@[book "cor:flen-length-rules"]
theorem length_rules_book {N : Type*} [AddCommGroup N] [Module R N] [IsNoetherian R M]
    [IsArtinian R M] :
    Module.length R (M × N) = Module.length R M + Module.length R N ∧
      (∀ P : Submodule R M, Module.length R P = Module.length R M → P = ⊤) ∧
      ∀ f : M →ₗ[R] M, (Injective f ↔ Surjective f) ∧ (Surjective f ↔ Bijective f) := by
  refine ⟨Module.length_prod R M N, fun P hP => ?_, fun f => ?_⟩
  · by_contra hne
    exact (Submodule.length_lt hne).ne hP
  · refine ⟨⟨IsArtinian.surjective_of_injective_endomorphism f,
      IsNoetherian.injective_of_surjective_endomorphism f⟩, ⟨fun h => ?_, fun h => h.2⟩⟩
    exact ⟨IsNoetherian.injective_of_surjective_endomorphism f h, h⟩

end Length

 

@[book "prop:flen-vector-space"]
theorem vector_space_book (D : Type*) [DivisionRing D] :
    IsSimpleModule D D ∧ (∀ n : ℕ, Module.length D (Fin n → D) = n) ∧
      ∀ m n : ℕ, Nonempty ((Fin m → D) ≃ₗ[D] (Fin n → D)) → m = n := by
  have h : ∀ n : ℕ, Module.length D (Fin n → D) = n := fun n => by
    rw [Module.length_eq_finrank, Module.finrank_fin_fun]
  refine ⟨inferInstance, h, fun m n ⟨e⟩ => ?_⟩
  have := e.length_eq
  rw [h, h] at this
  exact_mod_cast this

section Fitting

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]

 

@[book "thm:flen-fitting"]
theorem fitting_book [IsNoetherian R M] [IsArtinian R M] (f : Module.End R M) :
    ∃ n : ℕ, IsCompl (LinearMap.ker (f ^ n)) (LinearMap.range (f ^ n)) :=
  f.eventually_isCompl_ker_pow_range_pow.exists

 

theorem fitting_algorithm_book {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) :
    ∃ n : ℕ, IsCompl (LinearMap.ker (Matrix.toLin' A ^ n))
      (LinearMap.range (Matrix.toLin' A ^ n)) :=
  fitting_book (Matrix.toLin' A)

variable (R M) in
 

@[book "def:flen-indecomposable"]
def IsIndecomposableBook : Prop :=
  Nontrivial M ∧ ∀ N K : Submodule R M, IsCompl N K → N = ⊥ ∨ K = ⊥

 

@[book "cor:flen-nilpotent-or-unit"]
theorem nilpotent_or_unit_book [IsNoetherian R M] [IsArtinian R M]
    (h : IsIndecomposableBook R M) (f : Module.End R M) : IsNilpotent f ∨ IsUnit f := by
  obtain ⟨n, hn, h1⟩ :=
    (f.eventually_isCompl_ker_pow_range_pow.and (eventually_ge_atTop 1)).exists
  rcases h.2 _ _ hn with hk | hr
  · right
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hi : Injective (f ^ (m + 1)) := LinearMap.ker_eq_bot.mp hk
    rw [pow_succ, Module.End.mul_eq_comp, LinearMap.coe_comp] at hi
    have hf : Injective f := hi.of_comp
    exact (Module.End.isUnit_iff f).mpr
      ⟨hf, IsArtinian.surjective_of_injective_endomorphism f hf⟩
  · left
    exact ⟨n, LinearMap.range_eq_bot.mp hr⟩

end Fitting

 

@[book "def:flen-local-ring"]
def IsLocalRingBook (R : Type*) [Ring R] : Prop :=
  Nontrivial R ∧ ∀ a b : R, a ∈ nonunits R → b ∈ nonunits R → a + b ∈ nonunits R

 
theorem isLocalRingBook_iff (R : Type*) [Ring R] : IsLocalRingBook R ↔ IsLocalRing R := by
  refine ⟨fun ⟨_, h⟩ => IsLocalRing.of_nonunits_add h, fun _ => ⟨inferInstance, ?_⟩⟩
  exact fun a b ha hb => IsLocalRing.nonunits_add ha hb

end Math3.A6
```
-/

/-!
## A6 Chapter 10: Semisimple modules

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A6/Ch10SemisimpleModules.lean) · 18 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves results of Chapter 10 of the volume A6.

* Simple modules, Schur's lemma, and simple modules over matrix rings.
* Semisimple modules, complements, isotypic components and the socle.
* Semisimple operators, the group algebra of a cyclic group, and semisimple rings.

Not stated here: the column module of `prop:ssm-matrix-simple`, the choice of the summands in
`lem:ssm-complement`, the converse of `thm:ssm-cyclic-group` and its part 3, the formula for
`M_S` in `prop:ssm-isotypic`, the finite count in `cor:ssm-ring-finite`, and the rows of the
chapter that the sort marks as not now.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.RepresentationTheory.AlgebraRepresentation.Basic
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import Mathlib.RingTheory.SimpleModule.Isotypic
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.SimpleRing.Matrix
import Math3.Core

 

namespace Math3.A6

open Function

section Simple

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]

variable (R M) in
 

@[book "def:ssm-simple-module"]
abbrev IsSimpleModuleBook : Prop :=
  IsSimpleModule R M

 

@[book "prop:ssm-simple-cyclic"]
theorem simple_cyclic_book :
    (IsSimpleModule R M ↔ ∃ I : Ideal R, I.IsMaximal ∧ Nonempty (M ≃ₗ[R] R ⧸ I)) ∧
      ∀ [IsSimpleModule R M] (s : M), s ≠ 0 →
        Ideal.IsMaximal (LinearMap.ker (LinearMap.toSpanSingleton R M s)) ∧
        Nonempty ((R ⧸ LinearMap.ker (LinearMap.toSpanSingleton R M s)) ≃ₗ[R] M) := by
  refine ⟨isSimpleModule_iff_quot_maximal, fun s hs => ?_⟩
  exact ⟨IsSimpleModule.ker_toSpanSingleton_isMaximal R hs,
    ⟨LinearMap.quotKerEquivOfSurjective _ (IsSimpleModule.toSpanSingleton_surjective R hs)⟩⟩

 

theorem matrix_simple_book (D : Type*) [DivisionRing D] {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (S T : Type*) [AddCommGroup S] [Module (Matrix ι ι D) S] [AddCommGroup T]
    [Module (Matrix ι ι D) T] [IsSimpleModule (Matrix ι ι D) S]
    [IsSimpleModule (Matrix ι ι D) T] : Nonempty (S ≃ₗ[Matrix ι ι D] T) :=
  IsSimpleRing.nonempty_linearEquiv_of_isSimpleModule (Matrix ι ι D) S T

 

@[book "cor:ssm-simple-quotient"]
theorem simple_quotient_book [Nontrivial M] (m : M) (hm : Submodule.span R {m} = ⊤) :
    ∃ K : Submodule R M, IsSimpleModule R (M ⧸ K) := by
  have : Module.Finite R M := ⟨⟨{m}, by simpa using hm⟩⟩
  obtain ⟨K, hK, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule R M)).resolve_left bot_ne_top
  exact ⟨K, (isSimpleModule_iff_isCoatom).mpr hK⟩

 

@[book "thm:ssm-schur"]
theorem schur_book {S T : Type*} [AddCommGroup S] [Module R S] [AddCommGroup T] [Module R T]
    [IsSimpleModule R S] [IsSimpleModule R T] :
    (∀ f : S →ₗ[R] T, Bijective f ∨ f = 0) ∧ (IsEmpty (S ≃ₗ[R] T) → ∀ f : S →ₗ[R] T, f = 0) ∧
      Nonempty (DivisionRing (Module.End R S)) := by
  refine ⟨LinearMap.bijective_or_eq_zero, fun h f => ?_, ⟨inferInstance⟩⟩
  exact (LinearMap.bijective_or_eq_zero f).resolve_left fun hb =>
    h.false (LinearEquiv.ofBijective f hb)

 

@[book "prop:ssm-schur-closed"]
theorem schur_closed_book (k : Type*) [Field k] [IsAlgClosed k] [Algebra k R] {S : Type*}
    [AddCommGroup S] [Module k S] [Module R S] [IsScalarTower k R S] [IsSimpleModule R S]
    [FiniteDimensional k S] :
    (∀ f : Module.End R S, ∃ c : k, f = c • LinearMap.id) ∧
      Bijective (algebraMap k (Module.End R S)) := by
  have hb := IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed (A := R) (V := S) k
  refine ⟨fun f => ?_, hb⟩
  obtain ⟨c, hc⟩ := hb.2 f
  exact ⟨c, by rw [← hc, Algebra.algebraMap_eq_smul_one, Module.End.one_eq_id]⟩

end Simple

section Semisimple

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]

variable (R M) in
 

@[book "def:ssm-semisimple-module"]
def IsSemisimpleModuleBook : Prop :=
  sSup {m : Submodule R M | IsSimpleModule R m} = ⊤

 
theorem isSemisimpleModuleBook_iff : IsSemisimpleModuleBook R M ↔ IsSemisimpleModule R M :=
  sSup_simples_eq_top_iff_isSemisimpleModule

 

theorem complement_book (F : Set (Submodule R M)) (hF : ∀ S ∈ F, IsSimpleModule R S)
    (htop : sSup F = ⊤) (N : Submodule R M) :
    ∃ J : Set (Submodule R M), sSupIndep J ∧ IsCompl N (sSup J) ∧
      ∀ S ∈ J, IsSimpleModule R S := by
  have h1 : sSup {m : Submodule R M | IsSimpleModule R m} = ⊤ :=
    top_unique (htop ▸ sSup_le_sSup fun S hS => hF S hS)
  have h2 : {m : Submodule R M | IsSimpleModule R m} = {a | IsAtom a} :=
    Set.ext fun _ => isSimpleModule_iff_isAtom
  obtain ⟨J, hi, hc, ha⟩ := exists_sSupIndep_isCompl_sSup_atoms (h2 ▸ h1) N
  exact ⟨J, hi, hc, fun S hS => isSimpleModule_iff_isAtom.mpr (ha hS)⟩

 

@[book "thm:ssm-equivalent"]
theorem semisimple_equivalent_book :
    (sSup {m : Submodule R M | IsSimpleModule R m} = ⊤ ↔ IsSemisimpleModule R M) ∧
      (IsSemisimpleModule R M ↔ ∃ (s : Set (Submodule R M)) (_ : M ≃ₗ[R] Π₀ m : s, m.1),
        ∀ m : s, IsSimpleModule R m.1) ∧
      (IsSemisimpleModule R M ↔ ∀ N : Submodule R M, ∃ N', IsCompl N N') :=
  ⟨sSup_simples_eq_top_iff_isSemisimpleModule,
    isSemisimpleModule_iff_exists_linearEquiv_dfinsupp,
    (isSemisimpleModule_iff R M).trans ⟨fun h => h.exists_isCompl, fun h => ⟨h⟩⟩⟩

 

@[book "prop:ssm-sub-quotient"]
theorem sub_quotient_book :
    (∀ [IsSemisimpleModule R M] (N : Submodule R M),
      IsSemisimpleModule R N ∧ IsSemisimpleModule R (M ⧸ N)) ∧
    ∀ {ι : Type*} (p : ι → Submodule R M), (∀ i, IsSemisimpleModule R (p i)) →
      ⨆ i, p i = ⊤ → IsSemisimpleModule R M := by
  refine ⟨fun N => ⟨inferInstance, inferInstance⟩, fun p hp h => ?_⟩
  exact isSemisimpleModule_of_isSemisimpleModule_submodule (s := Set.univ) (fun i _ => hp i)
    (by simpa using h)

variable (R M) in
 

@[book "def:ssm-isotypic"]
abbrev IsotypicComponentBook (S : Type*) [AddCommGroup S] [Module R S] : Submodule R M :=
  isotypicComponent R M S

 

@[book "prop:ssm-isotypic"]
theorem isotypic_book [IsSemisimpleModule R M] :
    sSupIndep (isotypicComponents R M) ∧ sSup (isotypicComponents R M) = ⊤ :=
  ⟨sSupIndep_isotypicComponents R M, sSup_isotypicComponents R M⟩

 

@[book "thm:ssm-end-isotypic"]
theorem end_isotypic_book [IsSemisimpleModule R M] [Module.Finite R M] :
    ∃ (r : ℕ) (S : Fin r → Submodule R M) (d : Fin r → ℕ),
      (∀ i, IsSimpleModule R (S i)) ∧ (∀ i, NeZero (d i)) ∧
      Nonempty (Module.End R M ≃+* Π i, Matrix (Fin (d i)) (Fin (d i)) (Module.End R (S i))) :=
  IsSemisimpleModule.exists_end_ringEquiv_pi_matrix_end R M

variable (R M) in
 

@[book "def:ssm-socle"]
def SocleBook : Submodule R M :=
  sSup {m : Submodule R M | IsSimpleModule R m}

end Semisimple

section Operators

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

 

@[book "thm:ssm-operator"]
theorem operator_book [FiniteDimensional K V] (f : Module.End K V) :
    f.IsSemisimple ↔ Squarefree (minpoly K f) :=
  ⟨fun h => h.minpoly_squarefree, fun h =>
    Module.End.isSemisimple_of_squarefree_aeval_eq_zero h (minpoly.aeval K f)⟩

 

@[book "alg:ssm-test"]
theorem semisimple_test_book {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    Module.End.IsSemisimple (Matrix.toLin' A) ↔ Squarefree (minpoly ℚ (Matrix.toLin' A)) :=
  operator_book (Matrix.toLin' A)

 

theorem cyclic_group_book (k : Type*) [Field k] (n : ℕ) [NeZero n] (h : (n : k) ≠ 0) :
    IsSemisimpleRing (MonoidAlgebra k (Multiplicative (ZMod n))) ∧
      ∀ (W : Type*) [AddCommGroup W] [Module (MonoidAlgebra k (Multiplicative (ZMod n))) W],
        IsSemisimpleModule (MonoidAlgebra k (Multiplicative (ZMod n))) W := by
  have : NeZero (Nat.card (Multiplicative (ZMod n)) : k) := by
    refine ⟨?_⟩
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    exact h
  exact ⟨inferInstance, fun W _ _ => inferInstance⟩

end Operators

section Rings

 

@[book "def:ssm-semisimple-ring"]
abbrev IsSemisimpleRingBook (R : Type*) [Ring R] : Prop :=
  IsSemisimpleRing R

universe u

 

@[book "thm:ssm-ring-modules"]
theorem ring_modules_book (R : Type u) [Ring R] :
    (IsSemisimpleRing R ↔ ∀ (M : Type u) [AddCommGroup M] [Module R M], IsSemisimpleModule R M) ∧
      (IsSemisimpleRing R ↔
        ∀ (M : Type u) [AddCommGroup M] [Module R M], Module.Projective R M) := by
  refine ⟨⟨fun _ _ _ _ => inferInstance, fun h => h R⟩,
    fun _ M _ _ => Module.projective_of_isSemisimpleRing R M, fun h => ?_⟩
  refine (isSemisimpleModule_iff R R).2 ⟨fun I => ?_⟩
  have := h (R ⧸ I)
  obtain ⟨g, hg⟩ := Module.projective_lifting_property I.mkQ LinearMap.id I.mkQ_surjective
  have hc := LinearMap.isCompl_of_proj (f := (LinearMap.id - g ∘ₗ I.mkQ).codRestrict I fun x => by
    have hx : I.mkQ (g (I.mkQ x)) = I.mkQ x := LinearMap.congr_fun hg (I.mkQ x)
    refine (Submodule.Quotient.mk_eq_zero I).1 ?_
    change I.mkQ _ = 0
    rw [LinearMap.sub_apply, map_sub, LinearMap.comp_apply, hx, LinearMap.id_apply,
      sub_self]) (p := I) fun x => by
      ext
      have : I.mkQ (x : R) = 0 := (Submodule.Quotient.mk_eq_zero I).2 x.2
      simp [this]
  exact ⟨_, hc⟩

 

theorem ring_finite_book {R : Type*} [Ring R] [IsSemisimpleRing R] {M : Type*} [AddCommGroup M]
    [Module R M] [IsSimpleModule R M] :
    ∃ I : Ideal R, IsSimpleModule R I ∧ Nonempty (M ≃ₗ[R] I) := by
  obtain ⟨I, ⟨e⟩⟩ := IsSemisimpleRing.exists_linearEquiv_ideal_of_isSimpleModule (R := R) (M := M)
  exact ⟨I, e.isSimpleModule_iff.mp inferInstance, ⟨e⟩⟩

 

@[book "prop:ssm-matrix-ring"]
theorem matrix_ring_book :
    (∀ (D : Type*) [DivisionRing D] (n : ℕ), IsSemisimpleRing (Matrix (Fin n) (Fin n) D)) ∧
      ∀ {ι : Type*} [Finite ι] (R : ι → Type*) [∀ i, Ring (R i)] [∀ i, IsSemisimpleRing (R i)],
        IsSemisimpleRing (Π i, R i) :=
  ⟨fun _ _ _ => inferInstance, fun _ _ _ => inferInstance⟩

end Rings

end Math3.A6
```
-/

/-!
## A6 Chapter 11: The Artin-Wedderburn theorem

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A6/Ch11ArtinWedderburn.lean) · 12 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves results of Chapter 11 of the volume A6.

* Minimal left ideals, simple rings, and the ideals of matrix rings.
* Wedderburn's theorem and the Artin-Wedderburn theorem, and the form over an algebraically
  closed field.
* Semisimple rings by nilpotent ideals, the group algebra `ℂ[G]`, and commutative semisimple
  rings.

Not stated here: right Artinian and the column module in `thm:artw-matrix-simple`, `R ≅ L^n`
in `lem:artw-minimal-semisimple`, the uniqueness parts of `thm:artw-wedderburn`,
`thm:artw-artin-wedderburn` and `thm:artw-commutative`, the count `r` and the class sums in
`thm:artw-sum-of-squares`, the converse in `thm:artw-no-nilpotent`, part 3 of
`thm:artw-commutative`, and the rows of the chapter that the sort marks as not now.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Ideal
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Jacobson.Semiprimary
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.SimpleRing.Matrix
import Math3.Core

 

namespace Math3.A6

universe u

section Ideals

variable {R : Type*} [Ring R]

variable (R) in
 

@[book "def:artw-minimal-left-ideal"]
abbrev IsMinimalLeftIdealBook (L : Ideal R) : Prop :=
  IsAtom L

variable (R) in
 

@[book "def:artw-simple-ring"]
abbrev IsSimpleRingBook : Prop :=
  IsSimpleRing R

 

@[book "thm:artw-matrix-simple"]
theorem matrix_simple_ring_book (D : Type*) [DivisionRing D] {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] :
    IsSimpleRing (Matrix ι ι D) ∧ IsArtinianRing (Matrix ι ι D) ∧
      IsSemisimpleRing (Matrix ι ι D) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

 

@[book "prop:artw-matrix-ideals"]
theorem matrix_ideals_book {n : Type*} [Fintype n] [Nonempty n] :
    (∃ e : TwoSidedIdeal R ≃o TwoSidedIdeal (Matrix n n R),
      ∀ (I : TwoSidedIdeal R) (A : Matrix n n R), A ∈ e I ↔ ∀ i j, A i j ∈ I) ∧
    (IsSimpleRing (Matrix n n R) ↔ IsSimpleRing R) := by
  classical
  refine ⟨⟨TwoSidedIdeal.orderIsoMatrix, fun _ _ => Iff.rfl⟩, ?_⟩
  rw [isSimpleRing_iff, isSimpleRing_iff]
  exact (TwoSidedIdeal.orderIsoMatrix (R := R) (n := n)).isSimpleOrder_iff.symm

end Ideals

section Wedderburn

variable {R : Type u} [Ring R]

 

@[book "lem:artw-minimal-semisimple"]
theorem minimal_semisimple_book [IsSimpleRing R] (L : Ideal R) (hL : IsAtom L) :
    IsSemisimpleRing R ∧ ∀ (M : Type*) [AddCommGroup M] [Module R M] [IsSimpleModule R M],
      Nonempty (M ≃ₗ[R] L) := by
  have hI : ∃ I : Ideal R, IsAtom I := ⟨L, hL⟩
  have h3 : IsSemisimpleRing R := ((IsSimpleRing.tfae (R := R)).out 3 1).mp hI
  have : IsArtinianRing R := ((IsSimpleRing.tfae (R := R)).out 3 2).mp hI
  have : IsSimpleModule R L := isSimpleModule_iff_isAtom.mpr hL
  exact ⟨h3, fun M _ _ _ => IsSimpleRing.nonempty_linearEquiv_of_isSimpleModule R M L⟩

 

@[book "thm:artw-wedderburn"]
theorem wedderburn_book [IsSimpleRing R] [IsArtinianRing R] :
    ∃ (n : ℕ) (_ : NeZero n) (D : Type u) (_ : DivisionRing D),
      Nonempty (R ≃+* Matrix (Fin n) (Fin n) D) :=
  IsSimpleRing.exists_ringEquiv_matrix_divisionRing R

 

@[book "thm:artw-artin-wedderburn"]
theorem artin_wedderburn_book :
    (IsSemisimpleRing R → ∃ (r : ℕ) (D : Fin r → Type u) (d : Fin r → ℕ)
      (_ : ∀ i, DivisionRing (D i)), (∀ i, NeZero (d i)) ∧
        Nonempty (R ≃+* Π i, Matrix (Fin (d i)) (Fin (d i)) (D i))) ∧
    ∀ (r : ℕ) (D : Fin r → Type u) (d : Fin r → ℕ) [∀ i, DivisionRing (D i)],
      IsSemisimpleRing (Π i, Matrix (Fin (d i)) (Fin (d i)) (D i)) :=
  ⟨fun _ => IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing R,
    fun _ _ _ _ => inferInstance⟩

end Wedderburn

 

@[book "cor:artw-closed"]
theorem closed_book (k R : Type*) [Field k] [IsAlgClosed k] [Ring R] [Algebra k R]
    [IsSemisimpleRing R] [FiniteDimensional k R] :
    ∃ (r : ℕ) (d : Fin r → ℕ), (∀ i, NeZero (d i)) ∧
      Nonempty (R ≃ₐ[k] Π i, Matrix (Fin (d i)) (Fin (d i)) k) ∧
      Module.finrank k R = ∑ i, d i ^ 2 := by
  obtain ⟨r, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed k R
  refine ⟨r, d, hd, ⟨e⟩, ?_⟩
  rw [e.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
  simp [Module.finrank_matrix, sq]

 

@[book "thm:artw-no-nilpotent"]
theorem no_nilpotent_book {R : Type*} [Ring R] [IsArtinianRing R]
    (h : ∀ I : Ideal R, IsNilpotent I → I = ⊥) : IsSemisimpleRing R :=
  IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (h _ (IsArtinianRing.isNilpotent_jacobson R))

 

@[book "thm:artw-sum-of-squares"]
theorem sum_of_squares_book (G : Type*) [Group G] [Fintype G] :
    ∃ (r : ℕ) (d : Fin r → ℕ), (∀ i, NeZero (d i)) ∧
      Nonempty (MonoidAlgebra ℂ G ≃ₐ[ℂ] Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ) ∧
      Fintype.card G = ∑ i, d i ^ 2 := by
  have : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  have e0 := MonoidAlgebra.coeffLinearEquiv ℂ (S := ℂ) (M := G)
  have : FiniteDimensional ℂ (MonoidAlgebra ℂ G) := Module.Finite.equiv e0.symm
  obtain ⟨r, d, hd, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ (MonoidAlgebra ℂ G)
  refine ⟨r, d, hd, ⟨e⟩, ?_⟩
  rw [← Module.finrank_finsupp_self (R := ℂ), ← e0.finrank_eq, e.toLinearEquiv.finrank_eq,
    Module.finrank_pi_fintype]
  simp [Module.finrank_matrix, sq]

 

@[book "thm:artw-commutative"]
theorem artw_commutative_book (R : Type u) [CommRing R] :
    (IsArtinianRing R → IsReduced R → ∃ (ι : Type u) (_ : Finite ι) (K : ι → Type u)
      (_ : ∀ i, Field (K i)), Nonempty (R ≃+* Π i, K i)) ∧
    (IsSemisimpleRing R → ∃ (ι : Type u) (_ : Finite ι) (K : ι → Type u)
      (_ : ∀ i, Field (K i)), Nonempty (R ≃+* Π i, K i)) := by
  have h2 : IsArtinianRing R → IsReduced R → ∃ (ι : Type u) (_ : Finite ι) (K : ι → Type u)
      (_ : ∀ i, Field (K i)), Nonempty (R ≃+* Π i, K i) := fun _ _ =>
    ⟨MaximalSpectrum R, inferInstance, fun I => R ⧸ I.asIdeal,
      fun I => have := I.isMaximal; Ideal.Quotient.field I.asIdeal,
      ⟨(IsArtinianRing.equivPi R).toRingEquiv⟩⟩
  exact ⟨h2, fun _ => h2 inferInstance inferInstance⟩

end Math3.A6
```
-/

/-!
## A6 Chapter 12: The Jacobson radical

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A6/Ch12JacobsonRadical.lean) · 15 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves results of Chapter 12 of the volume A6.

* The Jacobson radical, its test by left inverses, and the radical of a quotient.
* Nil and nilpotent ideals, Nakayama's lemma, and generators modulo the radical.
* The radical of an Artinian ring, the Hopkins-Levitzki theorem, and lifting idempotents.

Not stated here: conditions 2, 4 and 5 of `thm:jrad-characterizations` and the right ideals,
part 2 of `prop:jrad-unit-criterion`, the count `d` in `prop:jrad-minimal-generators`, local
rings that are not commutative in `prop:jrad-minimal-generators` and `prop:jrad-local-free`,
the length `|A|` in `lem:jrad-semisimple-chains`, the iteration in
`thm:jrad-lifting-idempotents`, and the rows of the chapter that the sort marks as not now.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.FiniteLength
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.Jacobson.Radical
import Mathlib.RingTheory.Jacobson.Semiprimary
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.Tactic.NoncommRing
import Math3.Core

 

namespace Math3.A6

section Radical

variable {R : Type*} [Ring R]

variable (R) in
 

@[book "def:jrad-jacobson-radical"]
def JacobsonRadicalBook : Ideal R :=
  sInf {I : Ideal R | I.IsMaximal}

variable (R) in
theorem jacobsonRadicalBook_eq : JacobsonRadicalBook R = Ring.jacobson R :=
  (Ring.jacobson_eq_sInf_isMaximal R).symm

 

theorem jrad_characterizations_book :
    (∀ x : R, x ∈ Ring.jacobson R ↔ ∀ r : R, ∃ z : R, z * (1 - r * x) = 1) ∧
      (Ring.jacobson R).IsTwoSided := by
  refine ⟨fun x => ?_, inferInstance⟩
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  refine ⟨fun h r => ?_, fun h y => ?_⟩
  · obtain ⟨z, hz⟩ := h (-r)
    refine ⟨z, ?_⟩
    rw [Ideal.mem_bot] at hz
    calc z * (1 - r * x) = z * -r * x + z - 1 + 1 := by noncomm_ring
      _ = 1 := by rw [hz, zero_add]
  · obtain ⟨z, hz⟩ := h (-y)
    refine ⟨z, ?_⟩
    rw [Ideal.mem_bot]
    calc z * y * x + z - 1 = z * (1 - -y * x) - 1 := by noncomm_ring
      _ = 0 := by rw [hz, sub_self]

 

theorem jrad_unit_criterion_book {x : R} (hx : IsNilpotent x) : IsUnit (1 - x) :=
  hx.isUnit_one_sub

 

@[book "prop:jrad-quotient"]
theorem jrad_quotient_book {R' : Type*} [Ring R'] (f : R →+* R') (hf : Function.Surjective f) :
    (∀ x ∈ Ring.jacobson R, f x ∈ Ring.jacobson R') ∧
    (∀ (I : Ideal R) [I.IsTwoSided], I ≤ Ring.jacobson R →
      Ring.jacobson (R ⧸ I) =
        Submodule.map (Ideal.Quotient.mk I).toSemilinearMap (Ring.jacobson R)) ∧
    Ring.jacobson (R ⧸ Ring.jacobson R) = ⊥ := by
  have : RingHomSurjective f := ⟨hf⟩
  refine ⟨fun x hx => Ring.map_jacobson_le f (Submodule.mem_map_of_mem hx),
    fun I _ hI => Ring.jacobson_quotient_of_le hI, Ring.jacobson_quotient_jacobson R⟩

 

@[book "def:jrad-nil-ideal"]
def IsNilIdealBook (I : Ideal R) : Prop :=
  ∀ x ∈ I, IsNilpotent x

 

@[book "prop:jrad-nil-in-radical"]
theorem jrad_nil_in_radical_book (I : Ideal R) (hI : IsNilIdealBook I) :
    I ≤ Ring.jacobson R := by
  intro x hx
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  intro y
  have hn : IsNilpotent (-(y * x)) := (hI _ (I.mul_mem_left y hx)).neg
  obtain ⟨u, hu⟩ := hn.isUnit_one_sub
  refine ⟨↑u⁻¹, ?_⟩
  rw [Ideal.mem_bot]
  have h1 : (↑u⁻¹ : R) * (1 - -(y * x)) = 1 := by rw [← hu, Units.inv_mul]
  calc (↑u⁻¹ : R) * y * x + ↑u⁻¹ - 1 = ↑u⁻¹ * (1 - -(y * x)) - 1 := by noncomm_ring
    _ = 0 := by rw [h1, sub_self]

end Radical

section Nakayama

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

 

@[book "thm:jrad-nakayama"]
theorem jrad_nakayama_book [Module.Finite R M] :
    (Ring.jacobson R • (⊤ : Submodule R M) = ⊤ → (⊤ : Submodule R M) = ⊥) ∧
    ∀ N : Submodule R M, N ⊔ Ring.jacobson R • ⊤ = ⊤ → N = ⊤ := by
  refine ⟨fun h => Submodule.FG.eq_bot_of_le_jacobson_smul Module.Finite.fg_top h.ge,
    fun N hN => ?_⟩
  have hQ : Ring.jacobson R • (⊤ : Submodule R (M ⧸ N)) = ⊤ := by
    have h := congrArg (Submodule.map N.mkQ) hN
    rwa [Submodule.map_sup, Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ,
      Submodule.mkQ_map_self, bot_sup_eq] at h
  have h2 : (⊤ : Submodule R (M ⧸ N)) = ⊥ :=
    Submodule.FG.eq_bot_of_le_jacobson_smul Module.Finite.fg_top hQ.ge
  rw [eq_top_iff]
  intro m _
  have hm : N.mkQ m ∈ (⊥ : Submodule R (M ⧸ N)) := h2 ▸ Submodule.mem_top
  rwa [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hm

 

@[book "cor:jrad-lift-generators"]
theorem jrad_lift_generators_book [Module.Finite R M] {n : ℕ} (m : Fin n → M)
    (h : Submodule.span R (Set.range ((Ring.jacobson R • (⊤ : Submodule R M)).mkQ ∘ m)) = ⊤) :
    Submodule.span R (Set.range m) = ⊤ := by
  apply (jrad_nakayama_book (R := R) (M := M)).2
  rw [sup_comm, ← Submodule.map_mkQ_eq_top, Submodule.map_span, ← Set.range_comp]
  exact h

end Nakayama

 

theorem jrad_minimal_generators_book {R M : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] (s : Set M) :
    Submodule.span R ((IsLocalRing.maximalIdeal R • (⊤ : Submodule R M)).mkQ '' s) = ⊤ ↔
      Submodule.span R s = ⊤ := by
  rw [← Submodule.map_span]
  exact IsLocalRing.map_mkQ_eq_top

 

@[book "prop:jrad-local-free"]
theorem jrad_local_free_book {R P : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup P]
    [Module R P] [Module.Finite R P] [Module.Projective R P] : Module.Free R P :=
  Module.free_of_flat_of_isLocalRing

section Artinian

variable {R : Type*} [Ring R]

 

@[book "thm:jrad-artinian-nilpotent"]
theorem jrad_artinian_nilpotent_book [IsArtinianRing R] :
    IsNilpotent (Ring.jacobson R) ∧
    (∀ I : Ideal R, IsNilpotent I → I ≤ Ring.jacobson R) ∧
    IsNilIdealBook (Ring.jacobson R) ∧
    ∀ I : Ideal R, IsNilIdealBook I → I ≤ Ring.jacobson R := by
  have nil_of : ∀ I : Ideal R, IsNilpotent I → IsNilIdealBook I := by
    rintro I ⟨n, hn⟩ x hx
    refine ⟨n, ?_⟩
    have h := Ideal.pow_mem_pow hx n
    rwa [hn, Ideal.zero_eq_bot, Ideal.mem_bot] at h
  have hJ := IsArtinianRing.isNilpotent_jacobson R
  exact ⟨hJ, fun I hI => jrad_nil_in_radical_book I (nil_of I hI), nil_of _ hJ,
    jrad_nil_in_radical_book⟩

 

@[book "thm:jrad-semisimple-quotient"]
theorem jrad_semisimple_quotient_book [IsArtinianRing R] :
    IsSemisimpleRing (R ⧸ Ring.jacobson R) ∧ (IsSemisimpleRing R ↔ Ring.jacobson R = ⊥) :=
  ⟨inferInstance, IsArtinianRing.isSemisimpleRing_iff_jacobson⟩

 

@[book "lem:jrad-semisimple-chains"]
theorem jrad_semisimple_chains_book {M : Type*} [AddCommGroup M] [Module R M]
    [IsSemisimpleModule R M] :
    (IsArtinian R M ↔ IsNoetherian R M) ∧
    (IsNoetherian R M ↔ ∃ s : Set (Submodule R M), s.Finite ∧ sSupIndep s ∧
      sSup s = ⊤ ∧ ∀ m ∈ s, IsSimpleModule R m) :=
  ⟨IsSemisimpleModule.finite_tfae.out 3 2, IsSemisimpleModule.finite_tfae.out 2 5⟩

 

@[book "thm:jrad-hopkins-levitzki"]
theorem jrad_hopkins_levitzki_book [IsArtinianRing R] (M : Type*) [AddCommGroup M]
    [Module R M] :
    (IsArtinian R M ↔ IsNoetherian R M) ∧ (IsNoetherian R M → IsFiniteLength R M) ∧
      IsNoetherianRing R :=
  ⟨(IsArtinianRing.tfae R M).out 3 2, ((IsArtinianRing.tfae R M).out 2 4).mp, inferInstance⟩

 

@[book "thm:jrad-lifting-idempotents"]
theorem jrad_lifting_idempotents_book (N : Ideal R) [N.IsTwoSided] (hN : IsNilIdealBook N)
    (a : R) (ha : a ^ 2 - a ∈ N) : ∃ e : R, IsIdempotentElem e ∧ e - a ∈ N := by
  have hk : ∀ x ∈ RingHom.ker (Ideal.Quotient.mk N), IsNilpotent x := by
    intro x hx
    rw [Ideal.mk_ker] at hx
    exact hN x hx
  have hi : IsIdempotentElem (Ideal.Quotient.mk N a) := by
    change Ideal.Quotient.mk N a * Ideal.Quotient.mk N a = Ideal.Quotient.mk N a
    rw [← map_mul, Ideal.Quotient.eq, ← sq]
    exact ha
  obtain ⟨e, he, he'⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent (Ideal.Quotient.mk N) hk
    _ (RingHom.mem_range.mpr ⟨a, rfl⟩) hi
  exact ⟨e, he, Ideal.Quotient.eq.mp he'⟩

 

@[book "prop:jrad-lift-orthogonal"]
theorem jrad_lift_orthogonal_book (N : Ideal R) [N.IsTwoSided] (hN : IsNilIdealBook N) {r : ℕ}
    (e : Fin r → R ⧸ N) (he : CompleteOrthogonalIdempotents e) :
    ∃ e' : Fin r → R, CompleteOrthogonalIdempotents e' ∧
      ∀ i, Ideal.Quotient.mk N (e' i) = e i := by
  have hk : ∀ x ∈ RingHom.ker (Ideal.Quotient.mk N), IsNilpotent x := by
    intro x hx
    rw [Ideal.mk_ker] at hx
    exact hN x hx
  obtain ⟨e', he', h⟩ := CompleteOrthogonalIdempotents.lift_of_isNilpotent_ker
    (Ideal.Quotient.mk N) hk he (fun i => RingHom.mem_range.mpr (Ideal.Quotient.mk_surjective _))
  exact ⟨e', he', fun i => congrFun h i⟩

 

@[book "def:jrad-principal-indecomposable"]
def IsPrimitiveIdempotentBook (e : R) : Prop :=
  IsIdempotentElem e ∧ e ≠ 0 ∧ ∀ a b : R, IsIdempotentElem a → IsIdempotentElem b →
    a * b = 0 → b * a = 0 → a + b = e → a = 0 ∨ b = 0

 
def IsPrincipalIndecomposableBook (L : Ideal R) : Prop :=
  ∃ e : R, IsPrimitiveIdempotentBook e ∧ L = Submodule.span R {e}

end Artinian

end Math3.A6
```
-/

/-!
## A6 Chapter 13: Central simple algebras

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A6/Ch13CentralSimpleAlgebras.lean) · 10 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves results of Chapter 13 of the volume A6.

* Quaternion algebras `(a, b)_k`, their maps, conjugation and norm, and the product in
  coordinates.
* Central simple algebras, commuting images, centralizers and Brauer equivalence.
* Wedderburn's little theorem and splitting fields.

Not stated here: parts 2 and 3 of `prop:csa-quaternion-norm`, the inverse step of
`alg:csa-quaternion`, and the rows of the chapter that the sort marks as not now.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.BrauerGroup.Defs
import Mathlib.Algebra.Central.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.QuaternionBasis
import Mathlib.LinearAlgebra.CliffordAlgebra.Equivs
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import Math3.Core

 

namespace Math3.A6

open scoped Quaternion TensorProduct

section Quaternion

variable {k : Type*} [Field k]

variable (k) in
 

@[book "def:csa-quaternion-algebra"]
abbrev QuaternionAlgebraBook (a b : k) : Type _ :=
  CliffordAlgebra (CliffordAlgebraQuaternion.Q a b)

theorem quaternionAlgebraBook_equiv (a b : k) :
    Nonempty (QuaternionAlgebraBook k a b ≃ₐ[k] ℍ[k,a,0,b]) :=
  ⟨CliffordAlgebraQuaternion.equiv (c₁ := a) (c₂ := b)⟩

 

@[book "lem:csa-quaternion-maps"]
theorem csa_quaternion_maps_book {B : Type*} [Ring B] [Algebra k B] (a b : k) (u w : B)
    (hu : u * u = algebraMap k B a) (hw : w * w = algebraMap k B b)
    (huw : w * u = -(u * w)) :
    ∃! φ : ℍ[k,a,0,b] →ₐ[k] B,
      φ (QuaternionAlgebra.Basis.self k).i = u ∧ φ (QuaternionAlgebra.Basis.self k).j = w := by
  let q : QuaternionAlgebra.Basis B a 0 b :=
    { i := u
      j := w
      k := u * w
      i_mul_i := by rw [hu, zero_smul, add_zero, Algebra.algebraMap_eq_smul_one]
      j_mul_j := by rw [hw, Algebra.algebraMap_eq_smul_one]
      i_mul_j := rfl
      j_mul_i := by rw [huw, zero_smul, zero_sub] }
  refine ⟨QuaternionAlgebra.lift q, ⟨?_, ?_⟩, fun φ hφ => ?_⟩
  · change (QuaternionAlgebra.lift.symm (QuaternionAlgebra.lift q)).i = u
    rw [Equiv.symm_apply_apply]
  · change (QuaternionAlgebra.lift.symm (QuaternionAlgebra.lift q)).j = w
    rw [Equiv.symm_apply_apply]
  · exact (Equiv.symm_apply_eq _).mp (QuaternionAlgebra.Basis.ext hφ.1 hφ.2)

 

theorem csa_quaternion_norm_book {a b : k} (x y : ℍ[k,a,0,b]) :
    star (x * y) = star y * star x ∧ star (x * y) * (x * y) = star x * x * (star y * y) := by
  refine ⟨star_mul x y, ?_⟩
  have hc : star x * x = ((star x * x).re : ℍ[k,a,0,b]) := x.star_mul_eq_coe
  calc star (x * y) * (x * y) = star y * (star x * x) * y := by simp only [star_mul, mul_assoc]
    _ = star y * ((star x * x).re : ℍ[k,a,0,b]) * y := by rw [← hc]
    _ = ((star x * x).re : ℍ[k,a,0,b]) * (star y * y) := by
        rw [← QuaternionAlgebra.coe_commutes, mul_assoc]
    _ = star x * x * (star y * y) := by rw [← hc]

 

@[book "alg:csa-quaternion"]
theorem csa_quaternion_book (a b x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : k) :
    (⟨x₀, x₁, x₂, x₃⟩ : ℍ[k,a,0,b]) * ⟨y₀, y₁, y₂, y₃⟩ =
      ⟨x₀ * y₀ + a * x₁ * y₁ + b * x₂ * y₂ - a * b * x₃ * y₃,
        x₀ * y₁ + x₁ * y₀ - b * x₂ * y₃ + b * x₃ * y₂,
        x₀ * y₂ + a * x₁ * y₃ + x₂ * y₀ - a * x₃ * y₁,
        x₀ * y₃ + x₁ * y₂ - x₂ * y₁ + x₃ * y₀⟩ ∧
    star (⟨x₀, x₁, x₂, x₃⟩ : ℍ[k,a,0,b]) * ⟨x₀, x₁, x₂, x₃⟩ =
      ⟨x₀ ^ 2 - a * x₁ ^ 2 - b * x₂ ^ 2 + a * b * x₃ ^ 2, 0, 0, 0⟩ := by
  refine ⟨?_, ?_⟩ <;> ext <;> simp <;> ring

end Quaternion

section Central

variable (k A : Type*) [Field k] [Ring A] [Algebra k A]

 

@[book "def:csa-central-simple"]
def IsCentralSimpleBook : Prop :=
  Algebra.IsCentral k A ∧ IsSimpleRing A ∧ FiniteDimensional k A

 

def IsDivisionAlgebraBook : Prop :=
  FiniteDimensional k A ∧ Nontrivial A ∧ ∀ x : A, x ≠ 0 → IsUnit x

 

@[book "lem:csa-commuting"]
theorem csa_commuting_book {B C : Type*} [Ring B] [Algebra k B] [Ring C] [Algebra k C]
    (f : A →ₐ[k] C) (g : B →ₐ[k] C) (hfg : ∀ a b, f a * g b = g b * f a) :
    ∃! h : A ⊗[k] B →ₐ[k] C, ∀ a b, h (a ⊗ₜ b) = f a * g b :=
  have hc : ∀ a b, Commute (f a) (g b) := hfg
  ⟨Algebra.TensorProduct.lift f g hc, fun a b => Algebra.TensorProduct.lift_tmul f g hc a b,
    fun h hh => Algebra.TensorProduct.ext' fun a b => by
      rw [hh, Algebra.TensorProduct.lift_tmul]⟩

variable {k A} in
 

@[book "def:csa-centralizer"]
abbrev CentralizerBook (B : Subalgebra k A) : Subalgebra k A :=
  Subalgebra.centralizer k (B : Set A)

variable {k A} in
theorem centralizerBook_mem_iff (B : Subalgebra k A) (x : A) :
    x ∈ CentralizerBook B ↔ ∀ b ∈ B, x * b = b * x := by
  rw [Subalgebra.mem_centralizer_iff]
  exact forall₂_congr fun _ _ => eq_comm

variable {k} in
 

@[book "def:csa-brauer-equivalence"]
abbrev IsBrauerEquivalentBook (A B : CSA k) : Prop :=
  IsBrauerEquivalent A B

 

@[book "thm:csa-little-wedderburn"]
theorem csa_little_wedderburn_book (D : Type*) [DivisionRing D] [Finite D] : IsField D := by
  let _ : Field D := littleWedderburn D
  exact Field.toIsField D

 

@[book "def:csa-splitting-field"]
def SplitsBook (K : Type*) [Field K] [Algebra k K] : Prop :=
  ∃ n : ℕ, Nonempty (K ⊗[k] A ≃ₐ[K] Matrix (Fin n) (Fin n) K)

end Central

end Math3.A6
```
-/

/-!
## A6 Chapter 14: Morita equivalence

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A6/Ch14MoritaEquivalence.lean) · 6 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves results of Chapter 14 of the volume A6.

* Modules over a matrix ring, Morita equivalence, and what an equivalence keeps.
* Generators and progenerators, the module `Re`, and basic rings.

Not stated here: the explicit maps of `thm:mrt-matrix` and its parts on submodules, parts 2 to 5
of `thm:mrt-keeps`, parts 2 and 3 of `prop:mrt-full-idempotent`, and the rows of the chapter
that the sort marks as not now.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Module.Projective
import Mathlib.CategoryTheory.Functor.EpiMono
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.Morita.Basic
import Mathlib.RingTheory.Morita.Matrix
import Math3.A6.Ch12JacobsonRadical

 

namespace Math3.A6

open CategoryTheory

universe w

 

@[book "thm:mrt-matrix"]
theorem mrt_matrix_book (R : Type*) [Ring R] {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) :
    Nonempty (ModuleCat.{w} R ≌ ModuleCat.{w} (Matrix ι ι R)) :=
  ⟨ModuleCat.matrixEquivalence R i⟩

 

@[book "def:mrt-equivalence"]
abbrev IsMoritaEquivalentBook (k : Type*) [CommRing k] (R S : Type*) [Ring R] [Algebra k R]
    [Ring S] [Algebra k S] : Prop :=
  IsMoritaEquivalent k R S

 

theorem mrt_keeps_book {R S : Type*} [Ring R] [Ring S] (F : ModuleCat.{w} R ≌ ModuleCat.{w} S)
    {M M' : ModuleCat.{w} R} (f : M ⟶ M') :
    (Function.Injective f ↔ Function.Injective (F.functor.map f)) ∧
    (Function.Surjective f ↔ Function.Surjective (F.functor.map f)) := by
  rw [← ModuleCat.mono_iff_injective, ← ModuleCat.mono_iff_injective,
    ← ModuleCat.epi_iff_surjective, ← ModuleCat.epi_iff_surjective,
    F.functor.mono_map_iff_mono, F.functor.epi_map_iff_epi]
  exact ⟨Iff.rfl, Iff.rfl⟩

section Generators

variable (R : Type*) [Ring R]

 

@[book "def:mrt-generator"]
def IsGeneratorBook (P : Type*) [AddCommGroup P] [Module R P] : Prop :=
  ∃ (n : ℕ) (_ : 0 < n) (i : R →ₗ[R] (Fin n → P)) (p : (Fin n → P) →ₗ[R] R),
    p ∘ₗ i = LinearMap.id

 

@[book "def:mrt-progenerator"]
def IsProgeneratorBook (P : Type*) [AddCommGroup P] [Module R P] : Prop :=
  Module.Finite R P ∧ Module.Projective R P ∧ IsGeneratorBook R P

variable {R} in
 

theorem mrt_full_idempotent_book {e : R} (he : IsIdempotentElem e) (M : Type*)
    [AddCommGroup M] [Module R M] :
    let E : Submodule.span R {e} := ⟨e, Submodule.mem_span_singleton_self e⟩
    (∀ f g : Submodule.span R {e} →ₗ[R] M, f E = g E → f = g) ∧
    (∀ f : Submodule.span R {e} →ₗ[R] M, ∃ m : M, f E = e • m) ∧
    (∀ m : M, ∃ f : Submodule.span R {e} →ₗ[R] M, f E = e • m) := by
  intro E
  have key : ∀ x : Submodule.span R {e}, x = (x : R) • E := by
    rintro ⟨x, hx⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact Subtype.ext (by
      change a • e = (a • e) * e
      rw [smul_eq_mul, mul_assoc, he.eq])
  have hE : e • E = E := (key E).symm
  refine ⟨fun f g h => LinearMap.ext fun x => ?_, fun f => ⟨f E, ?_⟩, fun m => ⟨
    (LinearMap.toSpanSingleton R M (e • m)).comp (Submodule.span R {e}).subtype, ?_⟩⟩
  · rw [key x, map_smul, map_smul, h]
  · rw [← f.map_smul, hE]
  · change e • (e • m) = e • m
    rw [smul_smul, he.eq]

 

@[book "def:mrt-basic-algebra"]
def IsBasicRingBook : Prop :=
  IsArtinianRing R ∧ ∃ (m : ℕ) (e : Fin m → R), CompleteOrthogonalIdempotents e ∧
    (∀ i, IsPrimitiveIdempotentBook (e i)) ∧
    ∀ i j, Nonempty (Submodule.span R {e i} ≃ₗ[R] Submodule.span R {e j}) → i = j

end Generators

end Math3.A6
```
-/
