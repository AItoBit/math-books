import Std

set_option warningAsError true
set_option doc.verso true
set_option doc.verso.suggestions false

namespace N31

/-!
# Kinetic Theory

Research study draft · 2026

Kinetic models describe distributions of particle velocities.
This draft treats finite populations and collision invariants
in a simple integer velocity model. Continuous collision
operators, entropy production and hydrodynamic limits need
further development.
-/

/-!
# 1. Velocities and moments

In two dimensions a velocity has two components. Its squared
speed gives twice the kinetic energy in units of unit mass.

Exercise 1. Compute the squared speed of a 3–4 velocity.
-/
abbrev Vel := Int × Int
def speedSq (v : Vel) : Int := v.1*v.1 + v.2*v.2
theorem exercise_speed : speedSq (3,4) = 25 := by decide

/-!
# 2. A collision

Consider a collision that exchanges the horizontal components
of two velocities. The vertical components stay with their
original particles. This is one particular elastic collision.

Exercise 2. Exchange the horizontal components.
-/
def collide (v w : Vel) : Vel × Vel := ((w.1,v.2), (v.1,w.2))
theorem collide_twice (v w : Vel) :
    collide (collide v w).1 (collide v w).2 = (v,w) := by
  cases v
  cases w
  rfl
theorem exercise_collision : collide (1,2) (3,4) = ((3,2),(1,4)) := rfl

/-!
# 3. Momentum

The sum of the two velocities is the total momentum for equal
unit masses. The collision preserves each component.

Exercise 3. Check conservation of the horizontal component.
-/
def momentum (v w : Vel) : Vel := (v.1+w.1, v.2+w.2)
theorem momentum_collision (v w : Vel) :
    momentum (collide v w).1 (collide v w).2 = momentum v w := by
  cases v
  cases w
  simp [momentum, collide, Int.add_comm]
theorem exercise_momentum (v w : Vel) :
    (momentum (collide v w).1 (collide v w).2).1 = (momentum v w).1 :=
  congrArg Prod.fst (momentum_collision v w)

/-!
# 4. Energy

The squared speeds are also conserved in total, since exchanging
one component merely exchanges two terms in their sum.

Exercise 4. Verify the total energy of a collision.
-/
theorem energy_collision (v w : Vel) :
    speedSq (collide v w).1 + speedSq (collide v w).2 =
      speedSq v + speedSq w := by
  simp [speedSq, collide] <;> omega
theorem exercise_energy :
    speedSq (collide (1,2) (3,4)).1 + speedSq (collide (1,2) (3,4)).2 = 30 := by
  decide

/-!
# 5. Collision invariants

An observable is a collision invariant when its sum over the
two particles is unchanged by the collision. Momentum components
and squared speed give examples.

Exercise 5. Establish the horizontal invariant.
-/
def Invariant (q : Vel → Int) : Prop :=
  ∀ v w, q (collide v w).1 + q (collide v w).2 = q v + q w
theorem speed_invariant : Invariant speedSq := energy_collision
theorem horizontal_invariant : Invariant (fun v => v.1) :=
  fun v w => congrArg Prod.fst (momentum_collision v w)
theorem exercise_vertical : Invariant (fun v => v.2) :=
  fun v w => congrArg Prod.snd (momentum_collision v w)

/-!
# 6. Combining invariants

Sums and scalar multiples of invariants remain invariant.
This allows conserved quantities to be combined.

Exercise 6. A constant observable is invariant.
-/
theorem invariant_const (k : Int) : Invariant (fun _ => k) :=
  fun _ _ => rfl
theorem invariant_add (a b : Vel → Int) (ha : Invariant a) (hb : Invariant b) :
    Invariant (fun v => a v + b v) := by
  intro v w
  have x := ha v w
  have y := hb v w
  simp only at *
  omega
theorem exercise_sum_invariant :
    Invariant (fun v => speedSq v + v.1) :=
  invariant_add _ _ speed_invariant horizontal_invariant

/-!
# 7. Population totals

A finite population is a list of velocities. The total of an
observable counts each particle once, including repeated velocities.

Exercise 7. Sum the squared speeds of two particles.
-/
def aggregate (q : Vel → Int) : List Vel → Int
  | [] => 0
  | v :: vs => q v + aggregate q vs
theorem exercise_aggregate : aggregate speedSq [(1,0),(0,2)] = 5 := by decide

theorem aggregate_append (q : Vel → Int) (vs ws : List Vel) :
    aggregate q (vs ++ ws) = aggregate q vs + aggregate q ws := by
  induction vs with
  | nil => simp [aggregate]
  | cons v vs ih =>
    simp only [List.cons_append, aggregate, ih]
    omega

/-!
# 8. Local collisions and global totals

Replacing two particles inside a population preserves every
collision invariant. The particles outside the pair are unchanged.

Exercise 8. Check a collision at the front of a population.
-/
theorem collision_total (q : Vel → Int) (h : Invariant q)
    (v w : Vel) (tail : List Vel) :
    aggregate q ((collide v w).1 :: (collide v w).2 :: tail) =
      aggregate q (v :: w :: tail) := by
  simp only [aggregate]
  have e := h v w
  omega

theorem collision_in_context (q : Vel → Int) (h : Invariant q)
    (pre post : List Vel) (v w : Vel) :
    aggregate q (pre ++ (collide v w).1 :: (collide v w).2 :: post) =
      aggregate q (pre ++ v :: w :: post) := by
  rw [aggregate_append, aggregate_append, collision_total q h]

/-!
# 9. Repeated collisions

A sequence of pair replacements preserves the same total at
every step. The proof uses transitivity of equality.

Exercise 9. Two collisions at the same pair restore the population.
-/
theorem exercise_pair (v w : Vel) (tail : List Vel) :
    (collide (collide v w).1 (collide v w).2).1 ::
      (collide (collide v w).1 (collide v w).2).2 :: tail = v :: w :: tail := by
  rw [collide_twice]

theorem two_collisions (q : Vel → Int) (h : Invariant q)
    (a b c d : Vel) (tail : List Vel) :
    aggregate q ((collide a b).1 :: (collide a b).2 ::
      (collide c d).1 :: (collide c d).2 :: tail) =
      aggregate q (a :: b :: c :: d :: tail) := by
  simp only [aggregate]
  have e := h a b
  have f := h c d
  omega

/-!
# 10. Scope

This collision rule illustrates conservation in a finite model.
General elastic scattering admits more directions and continuous
velocity distributions. A kinetic equation requires a collision
kernel and a treatment of entropy.

Exercise 10. The total squared speed is unchanged by a pair replacement.
-/
theorem exercise_population_energy (v w : Vel) (tail : List Vel) :
    aggregate speedSq ((collide v w).1 :: (collide v w).2 :: tail) =
      aggregate speedSq (v :: w :: tail) :=
  collision_total speedSq speed_invariant v w tail

end N31
