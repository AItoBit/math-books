import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

noncomputable section
namespace X8

/-!
# Homogeneous Dynamics

A study edition on right translations of a coset space, 2026

A homogeneous space records group elements up to a subgroup
relation. Right translation then gives a family of dynamical
systems on that space. This edition develops the algebra of the
translations and characterizes their periodic points. The
measure-theoretic and representation-theoretic aspects of
homogeneous dynamics remain open in this draft.
-/

/-!
# 1. Right cosets

Let Γ be a subgroup of G. Two representatives x and y describe
the same right coset when y x inverse lies in Γ. We first verify
that this relation is an equivalence relation.

Exercise 1. Check reflexivity, symmetry and transitivity.
-/
variable {G : Type} [Group G]

def cosetRel (Γ : Subgroup G) : Setoid G where
  r x y := y * x⁻¹ ∈ Γ
  iseqv := by
    constructor
    · intro x
      simp
    · intro x y h
      simpa using Γ.inv_mem h
    · intro x y z h k
      have hh := Γ.mul_mem k h
      simpa [mul_assoc] using hh

abbrev Space (Γ : Subgroup G) := Quotient (cosetRel Γ)

/-!
# 2. Right translation

The difference between two representatives is unchanged by
multiplying both on the right by the same element. This allows
right translation to descend to the quotient.

Exercise 2. Prove well-definedness.
-/
theorem translate_respects (Γ : Subgroup G) (g x y : G)
    (h : (cosetRel Γ).r x y) :
    (cosetRel Γ).r (x*g) (y*g) := by
  change (y*g) * (x*g)⁻¹ ∈ Γ
  change y*x⁻¹ ∈ Γ at h
  simpa [mul_inv_rev, mul_assoc] using h

def translate (Γ : Subgroup G) (g : G) : Space Γ → Space Γ :=
  Quotient.map (fun x : G => x*g) (fun {x y} h => translate_respects Γ g x y h)

theorem translate_mk (Γ : Subgroup G) (g x : G) :
    translate Γ g (Quotient.mk _ x) = Quotient.mk _ (x*g) := rfl

/-!
# 3. Composition

Two right translations compose in the order in which the group
elements are multiplied. The identity element acts as identity.

Exercise 3. Establish both laws on representatives.
-/
theorem translate_one (Γ : Subgroup G) (q : Space Γ) :
    translate Γ 1 q = q := by
  induction q using Quotient.inductionOn with
  | _ x =>
    change Quotient.mk _ (x*1) = Quotient.mk _ x
    rw [mul_one]

theorem translate_comp (Γ : Subgroup G) (g h : G) (q : Space Γ) :
    translate Γ h (translate Γ g q) = translate Γ (g*h) q := by
  induction q using Quotient.inductionOn with
  | _ x =>
    change Quotient.mk _ ((x*g)*h) = Quotient.mk _ (x*(g*h))
    rw [mul_assoc]

theorem translate_inverse (Γ : Subgroup G) (g : G) (q : Space Γ) :
    translate Γ g⁻¹ (translate Γ g q) = q := by
  rw [translate_comp, mul_inv_cancel, translate_one]

/-!
# 4. Return times

A point represented by x returns under g precisely when
x g x inverse belongs to the subgroup. The criterion depends on
the conjugate of g determined by the representative.

Exercise 4. Derive the return criterion.
-/
theorem return_iff (Γ : Subgroup G) (g x : G) :
    Quotient.mk (cosetRel Γ) x = translate Γ g (Quotient.mk _ x) ↔
      x*g*x⁻¹ ∈ Γ := by
  change (Quotient.mk (cosetRel Γ) x = Quotient.mk _ (x*g)) ↔ _
  exact Quotient.eq

theorem return_identity (Γ : Subgroup G) (g : G) :
    Quotient.mk (cosetRel Γ) 1 = translate Γ g (Quotient.mk _ 1) ↔
      g ∈ Γ := by
  simpa using (return_iff Γ g 1)

/-!
# 5. Iteration

Repeated application of a translation corresponds to a power of
the group element. This connects the quotient dynamics to the
algebra of powers.

Exercise 5. Prove the formula by induction.
-/
theorem translate_iterate (Γ : Subgroup G) (g : G) (n : ℕ) (q : Space Γ) :
    (translate Γ g)^[n] q = translate Γ (g^n) q := by
  induction n with
  | zero => simp [translate_one]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, translate_comp, pow_succ]

theorem periodic_iff (Γ : Subgroup G) (g x : G) (n : ℕ) :
    Quotient.mk (cosetRel Γ) x = (translate Γ g)^[n] (Quotient.mk _ x) ↔
      x*g^n*x⁻¹ ∈ Γ := by
  rw [translate_iterate, return_iff]

/-!
# 6. Periods and powers

If a point returns after n steps, it also returns after any
multiple of n steps. The subgroup property supplies closure
under powers.

Exercise 6. Establish the multiple-period property.
-/
theorem multiple_return (Γ : Subgroup G) (g x : G) (n k : ℕ)
    (h : x*g^n*x⁻¹ ∈ Γ) : x*g^(n*k)*x⁻¹ ∈ Γ := by
  have he (t : ℕ) : (x*g^n*x⁻¹)^t = x*g^(n*t)*x⁻¹ := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ, ih, Nat.mul_succ, pow_add]
      simp [mul_assoc]
  rw [← he k]
  exact Γ.pow_mem h k

theorem periodic_multiple (Γ : Subgroup G) (g x : G) (n k : ℕ)
    (h : Quotient.mk (cosetRel Γ) x = (translate Γ g)^[n] (Quotient.mk _ x)) :
    Quotient.mk (cosetRel Γ) x = (translate Γ g)^[n*k] (Quotient.mk _ x) := by
  apply (periodic_iff Γ g x (n*k)).2
  exact multiple_return Γ g x n k ((periodic_iff Γ g x n).1 h)

/-!
# 7. A normal subgroup

When Γ is normal, conjugation preserves membership. In
particular, every point represented by x returns under an
element of Γ. This direction follows directly from normality.

Exercise 7. Show that subgroup elements fix each coset.
-/
theorem normal_fixes (Γ : Subgroup G) [Γ.Normal] (g x : G) (hg : g ∈ Γ) :
    Quotient.mk (cosetRel Γ)  x = translate Γ g (Quotient.mk _ x) := by
  apply (return_iff Γ g x).2
  exact (inferInstance : Γ.Normal).conj_mem g hg x


/-!
# 8. Stabilizers of representatives

The stabilizer of the coset represented by x is the subgroup
of elements g for which x g x inverse belongs to Γ. This is the
inverse image of Γ under conjugation by x.

Exercise 8. Identify the stabilizer with this subgroup.

Solution. Membership in the inverse image is exactly the return
criterion from Chapter 4.
-/
def stabilizer (Γ : Subgroup G) (x : G) : Subgroup G :=
  Γ.comap (MulAut.conj x).toMonoidHom

theorem stabilizer_iff (Γ : Subgroup G) (x g : G) :
    g ∈ stabilizer Γ x ↔ Quotient.mk (cosetRel Γ) x =
      translate Γ g (Quotient.mk _ x) := by
  exact (return_iff Γ g x).symm

/-!
# 9. Closure of the stabilizer

Elements fixing a coset are closed under multiplication and
inversion. The subgroup construction provides these operations.

Exercise 9. Show closure under products and inverses.

Solution. Use the subgroup laws for the conjugation preimage.
-/
theorem stabilizer_mul (Γ : Subgroup G) (x g h : G)
    (hg : g ∈ stabilizer Γ x) (hh : h ∈ stabilizer Γ x) :
    g*h ∈ stabilizer Γ x := by
  exact (stabilizer Γ x).mul_mem hg hh

theorem stabilizer_inv (Γ : Subgroup G) (x g : G)
    (hg : g ∈ stabilizer Γ x) : g⁻¹ ∈ stabilizer Γ x := by
  exact (stabilizer Γ x).inv_mem hg

/-!
# 10. Observables on the quotient

A function on the group descends to the space of right cosets
when it is invariant under left multiplication by elements of Γ.
If y x inverse lies in Γ, write y as (y x inverse) x.

Exercise 10. Construct the descended function and evaluate it
on a representative.

Solution. Apply the invariance hypothesis to the element y x
inverse. Cancellation identifies its product with x as y.
-/
def descend {A : Type*} (Γ : Subgroup G) (f : G → A)
    (hf : ∀ γ ∈ Γ, ∀ x, f (γ*x) = f x) : Space Γ → A :=
  Quotient.lift f (by
    intro x y h
    change y*x⁻¹ ∈ Γ at h
    have he : (y*x⁻¹)*x = y := by simp [mul_assoc]
    simpa only [he] using (hf (y*x⁻¹) h x).symm)

theorem descend_mk {A : Type*} (Γ : Subgroup G) (f : G → A)
    (hf : ∀ γ ∈ Γ, ∀ x, f (γ*x) = f x) (x : G) :
    descend Γ f hf (Quotient.mk _ x) = f x := by
  rfl

/-!
# 11. Pullback of an observable

Right translation acts on observables by precomposition.
The order of composition reverses when acting on functions.

Exercise 11. Compute the pullback of two translations.

Solution. Evaluate at a coset and use the composition law for
right translations.
-/
def pullback {A : Type*} (Γ : Subgroup G) (g : G) (f : Space Γ → A) :
    Space Γ → A := fun q => f (translate Γ g q)

theorem pullback_comp {A : Type*} (Γ : Subgroup G) (g h : G)
    (f : Space Γ → A) :
    pullback Γ g (pullback Γ h f) = pullback Γ (g*h) f := by
  funext q
  exact congrArg f (translate_comp Γ g h q)

/-!
# 12. Scope

This edition establishes algebraic facts about coset dynamics.
Invariant measures, ergodicity and mixing require a topology or
measurable structure and additional hypotheses.

Exercise 12. Show that the identity acts trivially on observables.

Solution. Evaluate at each coset and use the identity translation.
-/
theorem pullback_one {A : Type*} (Γ : Subgroup G) (f : Space Γ → A) :
    pullback Γ 1 f = f := by
  funext q
  exact congrArg f (translate_one Γ q)

end X8
