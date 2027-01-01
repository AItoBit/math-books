import Std

set_option warningAsError true
set_option doc.verso true
set_option doc.verso.suggestions false

namespace G43

/-!
# Set-Theoretic Topology

Research study draft · 2026

A topology specifies which subsets are open. This draft uses predicates
for sets and proves basic facts about interior, continuity and subspaces.
The theory of cardinal invariants and forcing applications needs further
chapters.
-/

/-!
# 1. Sets as predicates

A subset is a predicate on the ambient type. Inclusion is implication
at each point. We use explicit operations to keep the statements
independent of a library's set notation.

Exercise 1. Inclusion is reflexive.
-/
abbrev SetP (X : Type) := X → Prop
def Sub {X : Type} (a b : SetP X) : Prop := ∀ x, a x → b x
def Inter {X : Type} (a b : SetP X) : SetP X := fun x => a x ∧ b x
def Union {X : Type} (f : SetP (SetP X)) : SetP X :=
  fun x => ∃ u, f u ∧ u x
def Pre {X Y : Type} (f : X → Y) (a : SetP Y) : SetP X := fun x => a (f x)

theorem sub_refl {X : Type} (a : SetP X) : Sub a a := fun _ h => h
theorem sub_trans {X : Type} {a b c : SetP X}
    (h : Sub a b) (k : Sub b c) : Sub a c := fun x hx => k x (h x hx)
theorem exercise_refl {X : Type} (a : SetP X) : Sub a a := sub_refl a

/-!
# 2. Open sets

The open sets include the empty set and the whole space and are
closed under binary intersections and arbitrary unions. Arbitrary
unions are expressed using a predicate on sets.

Exercise 2. Every member of a family is contained in its union.
-/
structure Top (X : Type) where
  IsOpen : SetP X → Prop
  empty : IsOpen (fun _ => False)
  whole : IsOpen (fun _ => True)
  inter : ∀ {a b}, IsOpen a → IsOpen b → IsOpen (Inter a b)
  union : ∀ f, (∀ a, f a → IsOpen a) → IsOpen (Union f)

theorem member_union {X : Type} {f : SetP (SetP X)} {a : SetP X}
    (h : f a) : Sub a (Union f) := fun _ hx => ⟨a, h, hx⟩
theorem exercise_union {X : Type} {f : SetP (SetP X)} {a : SetP X}
    (h : f a) : Sub a (Union f) := member_union h

/-!
# 3. Extremal examples

In the discrete topology every set is open. In the indiscrete
topology only the empty and whole sets are open. The latter can be
specified by saying that any two points have the same membership.

Exercise 3. Every subset of a discrete space is open.
-/
def discrete (X : Type) : Top X where
  IsOpen := fun _ => True
  empty := True.intro
  whole := True.intro
  inter := fun _ _ => True.intro
  union := fun _ _ => True.intro

def indiscrete (X : Type) : Top X where
  IsOpen := fun a => ∀ x y, a x → a y
  empty := fun _ _ h => h.elim
  whole := fun _ _ _ => True.intro
  inter := fun ha hb x y h => ⟨ha x y h.1, hb x y h.2⟩
  union := fun _ hf x y h => by
    obtain ⟨a, ha, hx⟩ := h
    exact ⟨a, ha, hf a ha x y hx⟩

theorem exercise_discrete {X : Type} (a : SetP X) :
    (discrete X).IsOpen a := True.intro

/-!
# 4. Interior

The interior of a set is the union of all open subsets of it.
Each point in the interior thus has an open neighborhood inside
the original set.

Exercise 4. The interior is contained in the set.
-/
def Interior {X : Type} (t : Top X) (a : SetP X) : SetP X :=
  Union (fun u => t.IsOpen u ∧ Sub u a)

theorem interior_open {X : Type} (t : Top X) (a : SetP X) :
    t.IsOpen (Interior t a) :=
  t.union _ (fun _ h => h.1)

theorem interior_sub {X : Type} (t : Top X) (a : SetP X) :
    Sub (Interior t a) a := by
  intro x h
  obtain ⟨u, hu, hx⟩ := h
  exact hu.2 x hx

theorem sub_interior {X : Type} (t : Top X) {u a : SetP X}
    (ho : t.IsOpen u) (hs : Sub u a) : Sub u (Interior t a) :=
  fun _ hx => ⟨u, ⟨ho, hs⟩, hx⟩

theorem exercise_interior {X : Type} (t : Top X) (a : SetP X) :
    Sub (Interior t a) a := interior_sub t a

/-!
# 5. Interior is monotone and idempotent

Enlarging a set enlarges the family of open subsets available
to its interior. Applying interior twice gives the same set
because the first interior is already open.

Exercise 5. An open set is its own interior.
-/
theorem interior_mono {X : Type} (t : Top X) {a b : SetP X}
    (h : Sub a b) : Sub (Interior t a) (Interior t b) :=
  sub_interior t (interior_open t a) (sub_trans (interior_sub t a) h)

theorem open_sub_interior {X : Type} (t : Top X) (a : SetP X)
    (h : t.IsOpen a) : Sub a (Interior t a) :=
  sub_interior t h (sub_refl a)

theorem interior_idem {X : Type} (t : Top X) (a : SetP X) :
    Interior t (Interior t a) = Interior t a := by
  funext x
  apply propext
  exact ⟨interior_sub t _ x, open_sub_interior t _ (interior_open t a) x⟩

theorem exercise_open {X : Type} (t : Top X) (a : SetP X) (h : t.IsOpen a) :
    Interior t a = a := by
  funext x
  exact propext ⟨interior_sub t a x, open_sub_interior t a h x⟩

/-!
# 6. Continuous maps

A map is continuous when inverse images of open sets are open.
The definition uses the topology on both domain and codomain.

Exercise 6. The identity map is continuous.
-/
def Continuous {X Y : Type} (s : Top X) (t : Top Y) (f : X → Y) : Prop :=
  ∀ a, t.IsOpen a → s.IsOpen (Pre f a)

theorem continuous_id {X : Type} (t : Top X) : Continuous t t id :=
  fun _ h => h

theorem exercise_id {X : Type} (t : Top X) : Continuous t t id :=
  continuous_id t

/-!
# 7. Composition

Inverse images commute with composition. Consequently continuous
maps compose.

Exercise 7. Two continuous self maps have continuous composite.
-/
theorem continuous_comp {X Y Z : Type} {s : Top X} {t : Top Y} {u : Top Z}
    {f : X → Y} {g : Y → Z} (hf : Continuous s t f) (hg : Continuous t u g) :
    Continuous s u (fun x => g (f x)) :=
  fun a ha => hf (Pre g a) (hg a ha)

theorem exercise_comp {X : Type} (t : Top X) (f g : X → X)
    (hf : Continuous t t f) (hg : Continuous t t g) :
    Continuous t t (fun x => g (f x)) := continuous_comp hf hg

/-!
# 8. Constant maps

The inverse image of a set under a constant map is either the
whole domain or the empty set. Both are open.

Exercise 8. A constant map between arbitrary topological spaces is continuous.
-/
theorem continuous_const {X Y : Type} (s : Top X) (t : Top Y) (y : Y) :
    Continuous s t (fun _ => y) := by
  classical
  intro a ha
  by_cases h : a y
  · have e : Pre (fun _ : X => y) a = (fun _ => True) := by
      funext x
      exact propext ⟨fun _ => True.intro, fun _ => h⟩
    rw [e]
    exact s.whole
  · have e : Pre (fun _ : X => y) a = (fun _ => False) := by
      funext x
      exact propext ⟨fun hx => h hx, fun hx => hx.elim⟩
    rw [e]
    exact s.empty

theorem exercise_const {X Y : Type} (s : Top X) (t : Top Y) (y : Y) :
    Continuous s t (fun _ => y) := continuous_const s t y

/-!
# 9. Refinement of topologies

A finer topology has more open sets. The identity from a finer
space to a coarser one is continuous.

Exercise 9. Refinement is transitive.
-/
def Finer {X : Type} (s t : Top X) : Prop :=
  ∀ a, t.IsOpen a → s.IsOpen a

theorem finer_trans {X : Type} {r s t : Top X}
    (h : Finer r s) (k : Finer s t) : Finer r t :=
  fun a ha => h a (k a ha)

theorem finer_identity {X : Type} {s t : Top X} (h : Finer s t) :
    Continuous s t id := fun a ha => h a ha

theorem discrete_finer {X : Type} (t : Top X) : Finer (discrete X) t :=
  fun _ _ => True.intro

/-!
# 10. Subspaces

For a subset of a space, the open sets are intersections with
ambient open sets, restricted to the subtype. The inclusion of
the subspace is continuous.

Exercise 10. The restriction of an ambient open set is open in the subspace.
-/
def subspace {X : Type} (t : Top X) (p : SetP X) : Top {x // p x} where
  IsOpen := fun a => ∃ u, t.IsOpen u ∧ ∀ x, a x = u x.val
  empty := ⟨fun _ => False, t.empty, fun _ => rfl⟩
  whole := ⟨fun _ => True, t.whole, fun _ => rfl⟩
  inter := by
    intro a b ha hb
    obtain ⟨u, hu, eu⟩ := ha
    obtain ⟨v, hv, ev⟩ := hb
    exact ⟨Inter u v, t.inter hu hv, fun x => by
      change (a x ∧ b x) = (u x.val ∧ v x.val)
      rw [eu x, ev x]⟩
  union := by
    intro f hf
    let family : SetP (SetP X) := fun u =>
      t.IsOpen u ∧ ∃ a, f a ∧ ∀ x : {x // p x}, a x = u x.val
    refine ⟨Union family, t.union _ (fun _ h => h.1), ?_⟩
    intro x
    apply propext
    constructor
    · intro h
      obtain ⟨a, ha, hx⟩ := h
      obtain ⟨u, hu, eu⟩ := hf a ha
      exact ⟨u, ⟨hu, a, ha, eu⟩, (eu x).mp hx⟩
    · intro h
      obtain ⟨u, ⟨hu, a, ha, eu⟩, hx⟩ := h
      exact ⟨a, ha, (eu x).mpr hx⟩

theorem subspace_inclusion {X : Type} (t : Top X) (p : SetP X) :
    Continuous (subspace t p) t (fun x => x.val) :=
  fun a ha => ⟨a, ha, fun _ => rfl⟩

theorem exercise_subspace {X : Type} (t : Top X) (p a : SetP X)
    (h : t.IsOpen a) : (subspace t p).IsOpen (fun x => a x.val) :=
  subspace_inclusion t p a h

/-!
# 11. Restricting a continuous map

A continuous map remains continuous when its domain is restricted
to a subspace. This follows by composing with the inclusion.

Exercise 11. Restrict a continuous map to a predicate.
-/
theorem continuous_restrict {X Y : Type} {s : Top X} {t : Top Y}
    {f : X → Y} (h : Continuous s t f) (p : SetP X) :
    Continuous (subspace s p) t (fun x => f x.val) :=
  continuous_comp (subspace_inclusion s p) h

/-!
# 12. Scope

These constructions provide the language for studying cardinal
properties of spaces. Compactness, separation axioms, products,
covering properties and cardinal invariants require further work.

Exercise 12. Restrict the identity map.
-/
theorem exercise_restrict_id {X : Type} (t : Top X) (p : SetP X) :
    Continuous (subspace t p) t (fun x => id x.val) :=
  continuous_restrict (continuous_id t) p

end G43
