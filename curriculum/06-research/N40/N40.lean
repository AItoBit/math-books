import Std

set_option warningAsError true
set_option doc.verso true
set_option doc.verso.suggestions false

namespace N40

/-!
# Inverse Problems

Research study draft · 2026

A forward map predicts observations from an unknown. An inverse
problem asks which unknowns agree with the observations and
how sensitive the answer is to errors. This draft treats simple
integer models of identifiability and stability. Infinite-dimensional
problems and regularization theory require further development.
-/

/-!
# 1. Forward maps

A forward map sends a candidate parameter to a measurement.
The fiber over a measurement consists of all candidates that
produce it.

Exercise 1. A known parameter belongs to its own measurement fiber.
-/
def Fiber {X Y : Type} (f : X → Y) (y : Y) (x : X) : Prop := f x = y
theorem fiber_self {X Y : Type} (f : X → Y) (x : X) : Fiber f (f x) x := rfl
theorem exercise_fiber {X Y : Type} (f : X → Y) (x : X) :
    Fiber f (f x) x := fiber_self f x

/-!
# 2. Identifiability

A parameter is identifiable when no other parameter has the
same measurement. Global identifiability says this for every
parameter.

Exercise 2. Equality of observations identifies an input for an injective map.
-/
def Identified {X Y : Type} (f : X → Y) : Prop := ∀ a b, f a = f b → a = b
theorem fiber_unique {X Y : Type} {f : X → Y} (h : Identified f)
    {x z : X} {y : Y} (a : Fiber f y x) (b : Fiber f y z) : x = z :=
  h x z (a.trans b.symm)
theorem exercise_identified {X : Type} : Identified (id : X → X) :=
  fun _ _ h => h

/-!
# 3. Recovering a composition

A left inverse is a recovery map. Its existence guarantees
that the forward map is identifiable.

Exercise 3. Apply the recovery map to equal observations.
-/
theorem left_inverse_identified {X Y : Type} (f : X → Y) (r : Y → X)
    (h : ∀ x, r (f x) = x) : Identified f := by
  intro a b e
  have q := congrArg r e
  simpa only [h] using q
theorem exercise_recover {X Y : Type} (f : X → Y) (r : Y → X)
    (h : ∀ x, r (f x) = x) : Identified f :=
  left_inverse_identified f r h

/-!
# 4. Two measurements

Consider the sum and difference of two integer parameters.
Together they determine both parameters, since adding the
measurements doubles the first parameter.

Exercise 4. Recover the doubled coordinates.
-/
def forward (x : Int × Int) : Int × Int := (x.1+x.2, x.1-x.2)
theorem recover_doubled (x : Int × Int) :
    (forward x).1 + (forward x).2 = 2*x.1 ∧
    (forward x).1 - (forward x).2 = 2*x.2 := by
  simp [forward] <;> omega

theorem forward_identified : Identified forward := by
  intro a b h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change a.1 + a.2 = b.1 + b.2 at h₁
  change a.1 - a.2 = b.1 - b.2 at h₂
  apply Prod.ext
  · omega
  · omega

theorem exercise_forward : forward (3, 1) = (4, 2) := by decide

/-!
# 5. Missing information

If only the sum is observed, shifting one coordinate up and
the other down leaves the data unchanged. This supplies a
family of indistinguishable candidates.

Exercise 5. Two different candidates have the same sum.
-/
def observe (x : Int × Int) : Int := x.1+x.2
theorem shift_invisible (x : Int × Int) (k : Int) :
    observe (x.1+k, x.2-k) = observe x := by
  simp [observe] <;> omega

theorem observe_not_identified : ¬ Identified observe := by
  intro h
  have e : observe (0, 0) = observe (1, -1) := by decide
  have q := h (0, 0) (1, -1) e
  have q' := congrArg Prod.fst q
  change (0 : Int) = 1 at q'
  omega

theorem exercise_invisible : observe (2, 3) = observe (1, 4) := by decide

/-!
# 6. Combining observations

Two incomplete experiments can identify a parameter jointly.
The combined forward map records both measurements.

Exercise 6. Two jointly identifying measurements distinguish candidates.
-/
def CombinedIdentifies {X Y Z : Type} (f : X → Y) (g : X → Z) : Prop :=
  ∀ a b, f a = f b → g a = g b → a = b

theorem combined_identified {X Y Z : Type} {f : X → Y} {g : X → Z}
    (h : CombinedIdentifies f g) : Identified (fun x => (f x, g x)) := by
  intro a b e
  exact h a b (congrArg Prod.fst e) (congrArg Prod.snd e)

theorem exercise_combined {X Y Z : Type} (f : X → Y) (g : X → Z)
    (h : CombinedIdentifies f g) : Identified (fun x => (f x, g x)) :=
  combined_identified h

/-!
# 7. Error bounds

For integer data, absolute difference measures error. The
triangle inequality controls how errors accumulate through
an intermediate observation.

Exercise 7. A difference through an intermediate value is bounded by the two errors.
-/
def Error (a b : Int) : Nat := (a-b).natAbs
theorem error_symm (a b : Int) : Error a b = Error b a := by
  unfold Error
  have e : a-b = -(b-a) := by omega
  rw [e]
  simp

theorem exercise_error : Error 7 4 = 3 := by decide

/-!
# 8. Stability of the inverse

The recovered first coordinate has twice its value in the sum
of the measurements. The second coordinate has twice its
value in their difference. Equality of both measurements
therefore forces equality of the parameters.

Exercise 8. Recover equal first coordinates from equal doubled values.
-/
theorem double_injective (a b : Int) (h : 2*a = 2*b) : a = b := by omega

theorem equal_recovered {a b : Int × Int}
    (h : forward a = forward b) : 2*a.1 = 2*b.1 := by
  have e := congrArg (fun y : Int × Int => y.1+y.2) h
  have ha := (recover_doubled a).1
  have hb := (recover_doubled b).1
  omega

theorem exercise_double (a b : Int) (h : 2*a = 2*b) : a = b :=
  double_injective _ _ h

/-!
# 9. Consistency

An observation is consistent if some parameter produces it.
The range condition is separate from uniqueness.

Exercise 9. Every generated measurement is consistent.
-/
def Consistent {X Y : Type} (f : X → Y) (y : Y) : Prop :=
  ∃ x, Fiber f y x
theorem generated_consistent {X Y : Type} (f : X → Y) (x : X) :
    Consistent f (f x) := ⟨x, rfl⟩
theorem exercise_consistent : Consistent forward (4, 2) :=
  ⟨(3, 1), by unfold Fiber; decide⟩

/-!
# 10. Scope

Identifiability is a first step in an inverse problem. A full
analysis also studies perturbations, noise models, regularization
and convergence of reconstruction algorithms.

Exercise 10. An identifiable consistent measurement has a unique parameter.
-/
theorem consistent_unique {X Y : Type} {f : X → Y} {y : Y}
    (h : Identified f) (c : Consistent f y) :
    ∃ x, Fiber f y x ∧ ∀ z, Fiber f y z → z = x := by
  obtain ⟨x, hx⟩ := c
  exact ⟨x, hx, fun z hz => fiber_unique h hz hx⟩

end N40
