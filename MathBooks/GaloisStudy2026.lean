import Mathlib.FieldTheory.Galois.Basic

/-!
# Galois theory through fixed fields

A study edition of selected topics in Duc-Tam Nguyen, *Math 3.0*,
Volume A5, *Galois Theory*, version 0.1.93 (2026).
The source and this adaptation are distributed under CC BY-NC-SA 4.0.
The exposition and exercises in this edition are newly written.
This is a work in progress. The scope is finite extensions and their
automorphisms, with selected results also stated without finiteness.
-/

namespace AItoBit.GaloisStudy2026

open IntermediateField Module

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-!
## 1. Symmetries over a base field

A field automorphism over F preserves the arithmetic of E and leaves
every element coming from F unchanged. To show that a constructed
element is fixed, first express it using operations whose preservation
is already known. This technique works even when the extension is infinite.
-/
theorem fixesBase (s : Gal(E/F)) (a : F) :
    s (algebraMap F E a) = algebraMap F E a := s.commutes a

theorem fixesSum (s : Gal(E/F)) {x y : E} (hx : s x = x) (hy : s y = y) :
    s (x + y) = x + y := by rw [map_add, hx, hy]

theorem fixesProduct (s : Gal(E/F)) {x y : E} (hx : s x = x) (hy : s y = y) :
    s (x * y) = x * y := by rw [map_mul, hx, hy]

theorem fixesDifference (s : Gal(E/F)) {x y : E} (hx : s x = x) (hy : s y = y) :
    s (x - y) = x - y := by rw [map_sub, hx, hy]

theorem fixesPower (s : Gal(E/F)) {x : E} (hx : s x = x) (n : ℕ) :
    s (x ^ n) = x ^ n := by rw [map_pow, hx]

theorem fixesInverse (s : Gal(E/F)) {x : E} (hx : s x = x) :
    s x⁻¹ = x⁻¹ := by simp [hx]

theorem fixesQuotient (s : Gal(E/F)) {x y : E} (hx : s x = x) (hy : s y = y) :
    s (x / y) = x / y := by simp [hx, hy]

/-! Exercise. If two elements are fixed, their quadratic expression is
fixed as well. Expand only the outer operations. -/
theorem exerciseQuadratic (s : Gal(E/F)) {x y : E}
    (hx : s x = x) (hy : s y = y) :
    s ((x + y)^2 - x*y) = (x + y)^2 - x*y := by
  rw [map_sub, map_pow, map_add, map_mul, hx, hy]

/-!
## 2. Fixed fields and fixing subgroups

For a subgroup H of automorphisms, its fixed field consists of the
elements fixed by every member of H. Conversely, an intermediate field
K determines the subgroup of automorphisms fixing K pointwise. Inclusion
reverses in both constructions.
-/
theorem fieldAntitone {H J : Subgroup Gal(E/F)} (h : H ≤ J) :
    fixedField J ≤ fixedField H := fixedField_le h

theorem subgroupAntitone {K L : IntermediateField F E} (h : K ≤ L) :
    L.fixingSubgroup ≤ K.fixingSubgroup := fixingSubgroup_le h

theorem adjunction (H : Subgroup Gal(E/F)) (K : IntermediateField F E) :
    K ≤ fixedField H ↔ H ≤ K.fixingSubgroup :=
  le_fixedField_iff_le_fixingSubgroup H K

theorem fieldInsideClosure (K : IntermediateField F E) :
    K ≤ fixedField K.fixingSubgroup :=
  (adjunction K.fixingSubgroup K).2 le_rfl

theorem subgroupInsideClosure (H : Subgroup Gal(E/F)) :
    H ≤ (fixedField H).fixingSubgroup :=
  (adjunction H (fixedField H)).1 le_rfl

theorem fieldClosureMonotone {K L : IntermediateField F E} (h : K ≤ L) :
    fixedField K.fixingSubgroup ≤ fixedField L.fixingSubgroup :=
  fixedField_le (fixingSubgroup_le h)

theorem subgroupClosureMonotone {H J : Subgroup Gal(E/F)} (h : H ≤ J) :
    (fixedField H).fixingSubgroup ≤ (fixedField J).fixingSubgroup :=
  fixingSubgroup_le (fixedField_le h)

/-!
## 3. The finite correspondence

For a finite Galois extension, taking fixed fields and fixing subgroups
recovers the starting object. The finiteness and Galois assumptions
matter when recovering an arbitrary intermediate field. The first
closure inclusion in the preceding section did not require them.
-/
variable [FiniteDimensional F E] [IsGalois F E]

theorem recoverField (K : IntermediateField F E) :
    fixedField K.fixingSubgroup = K :=
  IsGalois.fixedField_fixingSubgroup K

theorem recoverSubgroup (H : Subgroup Gal(E/F)) :
    (fixedField H).fixingSubgroup = H :=
  fixingSubgroup_fixedField H

theorem fieldOrder (K L : IntermediateField F E) :
    K ≤ L ↔ L.fixingSubgroup ≤ K.fixingSubgroup := by
  constructor
  · exact subgroupAntitone
  · intro h
    have hh := fixedField_le h
    simpa only [recoverField] using hh

theorem subgroupOrder (H J : Subgroup Gal(E/F)) :
    H ≤ J ↔ fixedField J ≤ fixedField H := by
  constructor
  · exact fieldAntitone
  · intro h
    have hh := fixingSubgroup_le h
    simpa only [recoverSubgroup] using hh

theorem fixedFieldInjective {H J : Subgroup Gal(E/F)}
    (h : fixedField H = fixedField J) : H = J := by
  have hh := congrArg (fun K : IntermediateField F E => K.fixingSubgroup) h
  simpa only [recoverSubgroup] using hh

theorem fixingSubgroupInjective {K L : IntermediateField F E}
    (h : K.fixingSubgroup = L.fixingSubgroup) : K = L := by
  have hh := congrArg (fun H : Subgroup Gal(E/F) => fixedField H) h
  simpa only [recoverField] using hh

/-! Exercise. Equality of fixing subgroups forces equality of the fields.
The preceding theorem gives one direction. For the other, use congruence. -/
theorem exerciseEquality (K L : IntermediateField F E) :
    K.fixingSubgroup = L.fixingSubgroup ↔ K = L := by
  constructor
  · exact fixingSubgroupInjective
  · intro h
    rw [h]

/-!
## 4. Counting symmetries

The number of automorphisms of a finite Galois extension equals the
vector-space degree. For an intermediate field, the subgroup fixing it
has order equal to the degree above that field. These identities use
natural cardinalities and do not require choosing an enumeration.
-/
theorem automorphismCount : Nat.card Gal(E/F) = finrank F E :=
  IsGalois.card_aut_eq_finrank F E

theorem fixedFieldDegree (H : Subgroup Gal(E/F)) :
    finrank (fixedField H) E = Nat.card H :=
  finrank_fixedField_eq_card H

theorem stabilizerDegree (K : IntermediateField F E) :
    Nat.card K.fixingSubgroup = finrank K E :=
  IsGalois.card_fixingSubgroup_eq_finrank K

theorem degreeRecoversField (K : IntermediateField F E) :
    finrank (fixedField K.fixingSubgroup) E = finrank K E := by
  rw [recoverField]

theorem baseMembership (x : E) :
    x ∈ Set.range (algebraMap F E) ↔ ∀ s : Gal(E/F), s x = x :=
  IsGalois.mem_range_algebraMap_iff_fixed x

/-! Exercise. A point outside the base field must be moved by some
automorphism. Negate the fixed-point criterion. -/
theorem exerciseMoved (x : E) (hx : x ∉ Set.range (algebraMap F E)) :
    ∃ s : Gal(E/F), s x ≠ x := by
  classical
  by_contra h
  apply hx
  apply (baseMembership x).2
  intro s
  by_contra hs
  exact h ⟨s, hs⟩

end AItoBit.GaloisStudy2026
