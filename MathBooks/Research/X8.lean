import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group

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
the same right coset Γx when y times the inverse of x lies in Γ.
Indeed y = γx for some γ in Γ precisely when y times the inverse
of x equals γ. The subgroup acts on the left, leaving right
multiplication available for the dynamics.

Exercise 1. Check reflexivity, symmetry and transitivity.

Solution. The identity in Γ relates x to itself. Inverting the
witness for x and y gives a witness for y and x. For transitivity
multiply the witness for y and z by the witness for x and y.
The middle factors cancel, leaving z times the inverse of x.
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

Solution. For related x and y the element y times the inverse of x lies in Γ. After multiplying both representatives on the right by g the new element is (yg)(xg)⁻¹. Expand the inverse in reverse order. The middle g and its inverse cancel, recovering the original element of Γ.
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

Solution. Write the point as Γx. Right multiplication by the identity leaves x fixed. Applying g and then h gives the representative (xg)h = x(gh). Taking h to be the inverse of g also proves the cancellation law.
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

Solution. The image of Γx under g has representative xg. The test in Exercise 1 compares it to x by asking whether (xg)x⁻¹ belongs to Γ. At x equal to the identity this is simply membership of g in Γ.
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

Solution. At time zero the iterate is the identity, which corresponds to the zeroth power. For the successor step translate once more by g. Exercise 3 combines the old power with g on its right, giving the next power. Apply Exercise 4 to that power for the period test.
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

Solution. Write the power with exponent n times k as the kth power of the nth power. Conjugation preserves powers. If the conjugate of the nth power is in Γ then so is its kth power. This proves return at each multiple without any assumption that n is minimal.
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

Solution. Let g belong to Γ. Normality gives membership of every conjugate xgx⁻¹ in Γ. Apply the return test at the arbitrary representative x. Here normality is exactly what permits conjugating by elements outside Γ.
-/
theorem normal_fixes (Γ : Subgroup G) [Γ.Normal] (g x : G) (hg : g ∈ Γ) :
    Quotient.mk (cosetRel Γ)  x = translate Γ g (Quotient.mk _ x) := by
  apply (return_iff Γ g x).2
  exact (inferInstance : Γ.Normal).conj_mem g hg x

/-!
# 8. Products of returning elements

For a fixed representative x, the elements that return its coset
form a subgroup. The product law follows by inserting x inverse
between the two factors and using closure of the subgroup.

Exercise 8. Prove closure under products of returning translations.

Solution. The two return conditions put the conjugates of g and h
in Γ. Multiplying them cancels the middle inverse pair, so the
conjugate of gh belongs to Γ. The criterion in Section 4 then
gives the return for gh in precisely that order.
-/
theorem return_product (Γ : Subgroup G) (x g h : G)
    (hg : Quotient.mk (cosetRel Γ) x = translate Γ g (Quotient.mk _ x))
    (hh : Quotient.mk (cosetRel Γ) x = translate Γ h (Quotient.mk _ x)) :
    Quotient.mk (cosetRel Γ) x = translate Γ (g*h) (Quotient.mk _ x) := by
  apply (return_iff Γ (g*h) x).2
  have he : x*(g*h)*x⁻¹ = (x*g*x⁻¹)*(x*h*x⁻¹) := by group
  rw [he]
  exact Γ.mul_mem ((return_iff Γ g x).1 hg) ((return_iff Γ h x).1 hh)

/-!
# 9. Inverse returns

Reversing a translation that fixes a point also fixes that point.
The conjugate of the inverse is the inverse of the conjugate.

Exercise 9. Use closure under inverses in the subgroup.

Solution. The inverse of the conjugate of g by x is the
conjugate of the inverse of g by x. Since Γ contains the first
conjugate, it also contains its inverse. Apply Section 4 again.
-/
theorem return_inverse (Γ : Subgroup G) (x g : G)
    (hg : Quotient.mk (cosetRel Γ) x = translate Γ g (Quotient.mk _ x)) :
    Quotient.mk (cosetRel Γ) x = translate Γ g⁻¹ (Quotient.mk _ x) := by
  apply (return_iff Γ g⁻¹ x).2
  have he : x*g⁻¹*x⁻¹ = (x*g*x⁻¹)⁻¹ := by group
  rw [he]
  exact Γ.inv_mem ((return_iff Γ g x).1 hg)

/-!
# 10. Changing representatives

The return test is independent of the representative of the coset.
If x and y represent the same coset, y x inverse lies in Γ.
Conjugating the return test by this element preserves membership.

Exercise 10. Transfer a return from x to y.

Solution. Write y as γx. The conjugate by y is γ times the
conjugate by x times the inverse of γ. Each factor belongs to Γ.
Only conjugation by an element of Γ occurs, so the argument works
for a subgroup that is not normal in G.
-/
theorem return_change_representative (Γ : Subgroup G) (x y g : G)
    (hxy : (cosetRel Γ).r x y) (hx : x*g*x⁻¹ ∈ Γ) : y*g*y⁻¹ ∈ Γ := by
  change y*x⁻¹ ∈ Γ at hxy
  have he : y*g*y⁻¹ = (y*x⁻¹)*(x*g*x⁻¹)*(y*x⁻¹)⁻¹ := by group
  rw [he]
  exact Γ.mul_mem (Γ.mul_mem hxy hx) (Γ.inv_mem hxy)

/-!
# 11. Right translations are bijections

Translation by the inverse undoes translation by a group element.
The two inverse identities give injectivity and surjectivity on
the quotient, even when the subgroup is not normal.

Exercise 11. Prove that translation is bijective.

Solution. Apply the inverse translation to an equality for
injectivity. For surjectivity, choose the inverse translate of
the desired point as its preimage.
-/
theorem translate_bijective (Γ : Subgroup G) (g : G) :
    Function.Bijective (translate Γ g) := by
  constructor
  · intro x y h
    have hh := congrArg (translate Γ g⁻¹) h
    simpa only [translate_inverse] using hh
  · intro q
    refine ⟨translate Γ g⁻¹ q, ?_⟩
    rw [translate_comp, inv_mul_cancel, translate_one]

/-!
# 12. Iterates of the identity

The quotient construction describes algebraic translations.
Topology on G and the quotient, invariant measures, ergodicity
and mixing require additional structure. These are separate
questions for a homogeneous dynamical system.

Exercise 12. Check the identity translation on representatives.

Solution. Every natural power of the identity is the identity.
Its conjugate belongs to Γ, including at time zero.
-/
theorem identity_period (Γ : Subgroup G) (x : G) (n : ℕ) :
    Quotient.mk (cosetRel Γ) x = (translate Γ 1)^[n] (Quotient.mk _ x) := by
  rw [periodic_iff]
  simp

/-!
# 13. Stabilizers of representatives

The stabilizer of the coset represented by x is the subgroup
of elements g for which x g x inverse belongs to Γ. This is the
inverse image of Γ under conjugation by x.

Exercise 13. Identify the stabilizer with this subgroup.

Solution. The conjugation map sends g to xgx⁻¹. Its inverse
image of Γ consists precisely of the elements in the return
criterion from Chapter 4. In particular it fixes the point Γx.
Changing x to y in the same coset preserves this subgroup.
For each g the two membership tests say that the same point
is fixed. The equality of the subgroups follows by extensionality.
-/
def stabilizer (Γ : Subgroup G) (x : G) : Subgroup G :=
  Γ.comap (MulAut.conj x).toMonoidHom

theorem stabilizer_iff (Γ : Subgroup G) (x g : G) :
    g ∈ stabilizer Γ x ↔ Quotient.mk (cosetRel Γ) x =
      translate Γ g (Quotient.mk _ x) := by
  exact (return_iff Γ g x).symm

theorem stabilizer_equal (Γ : Subgroup G) (x y : G) (h : (cosetRel Γ).r x y) :
    stabilizer Γ x = stabilizer Γ y := by
  have he : Quotient.mk (cosetRel Γ) x = Quotient.mk _ y := Quotient.sound h
  apply Subgroup.ext
  intro g
  rw [stabilizer_iff, stabilizer_iff, he]

/-!
# 14. Closure of the stabilizer

Elements fixing a coset are closed under multiplication and
inversion. The subgroup construction provides these operations.

Exercise 14. Show closure under products and inverses.

Solution. For a product, conjugation gives the product of the
two conjugates. For an inverse it gives the inverse of the
conjugate. Membership is preserved in each case by the subgroup
laws in Γ. The inverse image construction packages both facts.
Compare this proof with the explicit calculations of Chapters 8
and 9.
-/
theorem stabilizer_mul (Γ : Subgroup G) (x g h : G)
    (hg : g ∈ stabilizer Γ x) (hh : h ∈ stabilizer Γ x) :
    g*h ∈ stabilizer Γ x := by
  exact (stabilizer Γ x).mul_mem hg hh

theorem stabilizer_inv (Γ : Subgroup G) (x g : G)
    (hg : g ∈ stabilizer Γ x) : g⁻¹ ∈ stabilizer Γ x := by
  exact (stabilizer Γ x).inv_mem hg

/-!
# 15. Observables on the quotient

A function on the group descends to the space of right cosets
when it is invariant under left multiplication by elements of Γ.
If y x inverse lies in Γ, write y as (y x inverse) x.

Exercise 15. Construct the descended function and evaluate it
on a representative.

Solution. Apply the invariance hypothesis to the element y x
inverse. Cancellation identifies its product with x as y.
The equality of the values at x and y is exactly the condition
needed for a function on equivalence classes. It also makes the
extension unique. Any two proposed extensions agree at the
class of each representative, and every class has one.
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

theorem descend_unique {A : Type*} (Γ : Subgroup G) (f : G → A)
    (hf : ∀ γ ∈ Γ, ∀ x, f (γ*x) = f x) (F : Space Γ → A)
    (agrees : ∀ x, F (Quotient.mk _ x) = f x) : F = descend Γ f hf := by
  funext q
  exact Quotient.inductionOn q (fun x => (agrees x).trans (descend_mk Γ f hf x).symm)

/-!
# 16. Pullback of an observable

Right translation acts on observables by precomposition.
The order of composition reverses when acting on functions.

Exercise 16. Compute the pullback of two translations.

Solution. Evaluate at a coset q. Pulling back first by h and then by
g reads the value of the original observable at the point obtained by
moving q first by g and then by h. On a representative x this point
is Γ((xg)h) = Γ(x(gh)). The order matters for a noncommutative
group. The product in the displayed formula is gh.
-/
def pullback {A : Type*} (Γ : Subgroup G) (g : G) (f : Space Γ → A) :
    Space Γ → A := fun q => f (translate Γ g q)

theorem pullback_comp {A : Type*} (Γ : Subgroup G) (g h : G)
    (f : Space Γ → A) :
    pullback Γ g (pullback Γ h f) = pullback Γ (g*h) f := by
  funext q
  exact congrArg f (translate_comp Γ g h q)

/-!
# 17. Scope

This edition establishes algebraic facts about coset dynamics.
Invariant measures, ergodicity and mixing require a topology or
measurable structure and additional hypotheses.

Exercise 17. Show that the identity acts trivially on observables.

Solution. At every coset the identity translation fixes the input,
so precomposing with it preserves the value. In particular, pulling
back by g and then by its inverse returns the original function.
The two compositions cancel in either order. These conclusions
concern arbitrary functions and require no measure on the space.
-/
theorem pullback_one {A : Type*} (Γ : Subgroup G) (f : Space Γ → A) :
    pullback Γ 1 f = f := by
  funext q
  exact congrArg f (translate_one Γ q)

theorem pullback_inverse {A : Type*} (Γ : Subgroup G) (g : G) (f : Space Γ → A) :
    pullback Γ g⁻¹ (pullback Γ g f) = f ∧ pullback Γ g (pullback Γ g⁻¹ f) = f := by
  simp only [pullback_comp, inv_mul_cancel, mul_inv_cancel, pullback_one, and_self]

end X8
