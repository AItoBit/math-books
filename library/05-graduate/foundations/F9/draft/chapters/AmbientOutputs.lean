import MathBooks.Forcing

set_option warningAsError true
set_option doc.verso.suggestions false

namespace MathBooks.Forcing

variable {P : Type} [Preorder P]
variable {T U : Set (NameTree P)} {A : P → Prop}
variable {t : NameTree P} {f : Formula} {v : Nat → NameTree P}

/-!
### 16.81  Carry an output position into the ambient domain

A position in Section 10.62 consists of an input slot and a
condition below its label, together with evidence that the
relation has a forced output there. Fix nested name domains
T and U, with T closed under children, and assume that T
densely reflects witnesses from U. To move a T-position into
U, keep the input slot and condition. Lift its witness by
inclusion. Applying Section 16.73 to the assignment with
both registers overwritten transfers the formula test. The
ambient construction can now choose its own name at this
position, even though we used a T-name to prove eligibility.

**Lemma.** For an admitted input and assignment this
operation preserves the input slot and condition. There is
no claim about the child chosen by the ambient construction.
-/

def outputPositionInAmbient (sub : T ⊆ U)
    (reflection : DenseWitnessReflection T U) (closed : ClosedNames T)
    (ht : t ∈ T) (hv : OnDomain T v) (d : OutputSlot T t f v) :
    OutputSlot U t f v := by
  have witness : ∃ s ∈ U, forcesFormula U f
      (assign (assign v 0 (childAt t d.1)) 1 s) d.2.val := by
    obtain ⟨s, hs, test⟩ := d.2.property.2
    have on := assign_domain (assign_domain hv 0 (closed t ht d.1)) 1 hs
    have lifted :=
      ((dense_reflection_iff_forcing_agrees sub).mp reflection f _ on d.2.val).mp test
    exact ⟨s, sub hs, lifted⟩
  exact ⟨d.1, d.2.val, d.2.property.1, witness⟩

theorem output_position_in_ambient_keeps_indices (sub : T ⊆ U)
    (reflection : DenseWitnessReflection T U) (closed : ClosedNames T)
    (ht : t ∈ T) (hv : OnDomain T v) (d : OutputSlot T t f v) :
    (outputPositionInAmbient sub reflection closed ht hv d).1 = d.1 ∧
      (outputPositionInAmbient sub reflection closed ht hv d).2.val = d.2.val :=
  ⟨rfl, rfl⟩

/-!
### 16.82  Recover the chosen ambient name through child closure

Suppose the whole ambient output tree belongs to T. Every
child of this tree belongs to T by closure under children.
At any eligible ambient position, the child is exactly the
ambient choice. Thus the source child and the chosen output
are both admitted, and the two overwrites of the assignment
stay inside T.

**Lemma.** When the condition at the position is accepted by
a filter with uniform truth for T, the chosen ambient child
represents an object in the value domain of T and the
relation holds there. Use Section 16.73 to transfer the
ambient forcing test back to T. Uniform truth converts that
test at the accepted condition to the interpreted relation.
-/

theorem selected_ambient_output (sub : T ⊆ U)
    (reflection : DenseWitnessReflection T U) (good : UniformTruth T A)
    (closed : ClosedNames T) (ht : t ∈ T) (hv : OnDomain T v)
    (built : outputTree U t f v ∈ T) (d : OutputSlot U t f v) (hd : A d.2.val) :
    value A (pickOutput d) ∈ valueDomain A T ∧
      Relates (valueDomain A T) f (value A ∘ v)
        (value A (childAt t d.1)) (value A (pickOutput d)) := by
  have child : pickOutput d ∈ T := closed (outputTree U t f v) built d
  have on := assign_domain (assign_domain hv 0 (closed t ht d.1)) 1 child
  have localTest := ((dense_reflection_iff_forcing_agrees sub).mp
    reflection f _ on d.2.val).mpr (picked d).2
  have reading := (good f _ on).mp ⟨d.2.val, hd, localTest⟩
  unfold TrueAt at reading
  rw [value_assign, value_assign] at reading
  exact ⟨⟨pickOutput d, child, rfl⟩, reading⟩

/-!
### 16.83  Exercise. Read both directions of the ambient image

**Problem.** Suppose the ambient output tree and its input
belong to T. Use the hypotheses of Section 16.82 and the
filter laws. Show that its value is the exact image when the
relation is single valued on the source value.

**Difficulty.** ★★★★★

**Conceptual hint.** Use a selected ambient edge in the
forward direction. In the reverse direction, first find a
position using only the smaller domain.

**Strategy.** Move that position into U without changing its
condition. Apply single-valuedness inside T to the ambient
choice and the desired output.

**Solution.** Membership in the ambient output value gives a
selected position. Upward closure of the filter accepts the
weaker source label, so the input child gives a source
member. Section 16.82 places the chosen output in the value
domain and verifies the relation. Conversely, for a related
input and output, Section 10.65 supplies a T-position with
an accepted condition. Section 16.81 keeps the same
condition and input child in U. The chosen ambient output
represents a T-object related to the same input by Section
16.82. Single-valuedness identifies that value with the
desired output. This selected position witnesses membership.
-/

theorem ambient_output_image (sub : T ⊆ U)
    (reflection : DenseWitnessReflection T U) (ha : ForcingFilter A)
    (good : UniformTruth T A) (closed : ClosedNames T)
    (ht : t ∈ T) (hv : OnDomain T v) (built : outputTree U t f v ∈ T)
    (uniq : SingleOn (valueDomain A T) f (value A ∘ v) (value A t)) :
    IsImage (valueDomain A T) f (value A ∘ v) (value A t)
      (value A (outputTree U t f v)) := by
  intro y
  constructor
  · intro hy
    obtain ⟨d, active, same⟩ := (value_mem A _ _).mp hy
    change OutputSlot U t f v at d
    change A d.2.val at active
    change value A (pickOutput d) = y at same
    have read := selected_ambient_output sub reflection good closed ht hv built d active
    have input := ha.2.1 _ _ active d.2.property.1
    rw [← same]
    exact ⟨read.1, _, (value_mem A t _).mpr ⟨d.1, input, rfl⟩, read.2⟩
  · rintro ⟨hy, x, hx, rel⟩
    obtain ⟨d, active, source⟩ := output_slot ha good closed ht hv hy hx rel
    let a := outputPositionInAmbient sub reflection closed ht hv d
    obtain ⟨slot, condition⟩ :=
      output_position_in_ambient_keeps_indices sub reflection closed ht hv d
    have a_active : A a.2.val := by
      change A (outputPositionInAmbient sub reflection closed ht hv d).2.val
      rw [condition]
      exact active
    obtain ⟨member, read⟩ :=
      selected_ambient_output sub reflection good closed ht hv built a a_active
    have a_source : value A (childAt t a.1) = x := by
      change value A (childAt t (outputPositionInAmbient sub reflection closed ht hv d).1) = x
      rw [slot]
      exact source
    rw [a_source] at read
    exact (value_mem A _ _).mpr ⟨a, a_active, uniq x hx _ member y hy read rel⟩

/-!
### 16.84  Two constructions can give one image

**Corollary.** Under the hypotheses of Section 16.83,
evaluating the ambient output tree and evaluating the
output tree computed over T give the same set. Both values
are exact images for the relation interpreted in T.
Section 10.60 identifies any two sets with that membership
test. This compares values and leaves open equality of the
presentations and membership of the T-output tree in T.
-/

theorem ambient_output_value_agrees (sub : T ⊆ U)
    (reflection : DenseWitnessReflection T U) (ha : ForcingFilter A)
    (good : UniformTruth T A) (closed : ClosedNames T)
    (ht : t ∈ T) (hv : OnDomain T v) (built : outputTree U t f v ∈ T)
    (uniq : SingleOn (valueDomain A T) f (value A ∘ v) (value A t)) :
    value A (outputTree U t f v) = value A (outputTree T t f v) :=
  image_unique
    (ambient_output_image sub reflection ha good closed ht hv built uniq)
    (output_image ha good closed ht hv uniq)

/-!
### 16.85  Replacement from precomputed ambient outputs

**Definition.** Say that T contains the ambient outputs
from U when every input tree and assignment from T has its
U-output tree in T. The relation formula is arbitrary.

**Theorem.** Under inclusion, dense reflection, child
closure, and uniform truth for a filter, containing the
ambient outputs suffices for the Replacement scheme in the
value domain of T. Given parameters in that domain, lift
them to an assignment of names using Section 10.29. Lift the
input set to one admitted name. Its ambient output tree
belongs to T by hypothesis and represents an object in
the value domain. Section 16.83 verifies that this object
is the exact image of the input under the given relation.

To use the theorem with the roster of Section 16.76 we still
have to extend the list of requests to keep these ambient
outputs. The theorem supplies a semantic route without
requiring closure under the output tree computed using the
final roster itself.
-/

def ContainsAmbientOutputs (T U : Set (NameTree P)) : Prop :=
  ∀ t ∈ T, ∀ (f : Formula) (v : Nat → NameTree P),
    OnDomain T v → outputTree U t f v ∈ T

theorem replacement_of_ambient_outputs (sub : T ⊆ U)
    (reflection : DenseWitnessReflection T U) (ha : ForcingFilter A)
    (good : UniformTruth T A) (closed : ClosedNames T)
    (build : ContainsAmbientOutputs T U) : ReplacementScheme (valueDomain A T) := by
  intro f a adm
  obtain ⟨v, hv, rfl⟩ := lift_parameters adm
  rintro _ ⟨t, ht, rfl⟩ uniq
  have ready := build t ht f v hv
  exact ⟨_, ⟨_, ready, rfl⟩,
    ambient_output_image sub reflection ha good closed ht hv ready uniq⟩

end MathBooks.Forcing
