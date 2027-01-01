import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.Tactic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

namespace T15

/-!
# Iwasawa Theory

A study edition on inverse systems of rings, 2026

Iwasawa algebras can be constructed as inverse limits of
finite group rings. The transition homomorphisms encode the
quotient maps between successive finite levels. This draft
develops the inverse-limit construction for a general tower
of commutative rings. Arithmetic applications and noncommutative
variants require further chapters.
-/

variable {R : ℕ → Type*} [∀ n, CommRing (R n)]

/-!
# 1. Compatible sequences

A transition map goes from level n + 1 to level n.
A sequence is compatible if each transition recovers its
previous component.

Exercise 1. Show that compatible sequences form a subring.
-/
def limit (π : ∀ n, R (n+1) →+* R n) : Subring (∀ n, R n) where
  carrier := {x | ∀ n, π n (x (n+1)) = x n}
  zero_mem' := by
    intro n
    exact map_zero (π n)
  one_mem' := by
    intro n
    exact map_one (π n)
  add_mem' := by
    intro x y hx hy n
    change π n (x (n+1) + y (n+1)) = x n + y n
    rw [map_add, hx n, hy n]
  mul_mem' := by
    intro x y hx hy n
    change π n (x (n+1) * y (n+1)) = x n * y n
    rw [map_mul, hx n, hy n]
  neg_mem' := by
    intro x hx n
    change π n (-(x (n+1))) = -(x n)
    rw [map_neg, hx n]

theorem compatibility (π : ∀ n, R (n+1) →+* R n)
    (x : limit π) (n : ℕ) : π n (x.val (n+1)) = x.val n :=
  x.property n

/-!
# 2. Evaluation

Every compatible sequence has a component at each level.
Evaluation is a ring homomorphism, and consecutive
evaluations commute with the transition map.

Exercise 2. Construct the evaluation homomorphism.
-/
def evaluate (π : ∀ n, R (n+1) →+* R n) (n : ℕ) :
    (limit π) →+* R n where
  toFun x := x.val n
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem evaluate_transition (π : ∀ n, R (n+1) →+* R n)
    (x : limit π) (n : ℕ) :
    π n (evaluate π (n+1) x) = evaluate π n x :=
  compatibility π x n

theorem evaluate_ext (π : ∀ n, R (n+1) →+* R n)
    {x y : limit π} (h : ∀ n, evaluate π n x = evaluate π n y) :
    x = y := by
  apply Subtype.ext
  funext n
  exact h n

/-!
# 3. Ideals of vanishing components

The kernel of evaluation is an ideal. If an element vanishes
at a level, it also vanishes at the previous level. This gives
a decreasing family of ideals as the level increases.

Exercise 3. Prove the inclusion of consecutive kernels.
-/
def vanishing (π : ∀ n, R (n+1) →+* R n) (n : ℕ) :
    Ideal (limit π) := RingHom.ker (evaluate π n)

theorem mem_vanishing (π : ∀ n, R (n+1) →+* R n)
    (n : ℕ) (x : limit π) :
    x ∈ vanishing π n ↔ evaluate π n x = 0 := Iff.rfl

theorem vanishing_step (π : ∀ n, R (n+1) →+* R n) (n : ℕ) :
    vanishing π (n+1) ≤ vanishing π n := by
  intro x hx
  apply (mem_vanishing π n x).2
  have h := (mem_vanishing π (n+1) x).1 hx
  rw [← evaluate_transition π x n, h, map_zero]

theorem vanishing_antitone (π : ∀ n, R (n+1) →+* R n) :
    Antitone (vanishing π) := by
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact le_trans (vanishing_step π j) ih

theorem vanish_all (π : ∀ n, R (n+1) →+* R n)
    (x : limit π) (h : ∀ n, x ∈ vanishing π n) : x = 0 := by
  apply evaluate_ext π
  intro n
  simpa using (mem_vanishing π n x).1 (h n)

/-!
# 4. Constant towers

For a fixed ring with identity transition maps, compatibility
forces every component to equal the component at zero.

Exercise 4. Prove the assertion by induction on the level.
-/
def constantTransition (A : Type*) [CommRing A] (n : ℕ) :
    (fun _ : ℕ => A) (n+1) →+* (fun _ : ℕ => A) n :=
  RingHom.id A

abbrev constantLimit (A : Type*) [CommRing A] :=
  limit (R := fun _ : ℕ => A) (constantTransition A)

theorem constant_components {A : Type*} [CommRing A]
    (x : constantLimit A) (n : ℕ) :
    x.val n = x.val 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := compatibility (R := fun _ : ℕ => A) (constantTransition A) x n
    change x.val (n+1) = x.val n at h
    exact h.trans ih

def constantSequence {A : Type*} [CommRing A] (a : A) :
    constantLimit A :=
  ⟨fun _ => a, by intro n; rfl⟩

theorem constant_reconstruction {A : Type*} [CommRing A]
    (x : constantLimit A) :
    constantSequence (x.val 0) = x := by
  apply Subtype.ext
  funext n
  exact (constant_components x n).symm

/-!
# 5. Scope

For a profinite group one studies towers of finite quotient
group rings with suitable coefficients. The kernel filtration
above is a filtration by ideals of the limit. The relationship
with adic topologies and arithmetic modules requires additional
hypotheses and is not established in this draft.
-/

end T15
