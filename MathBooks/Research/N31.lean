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


namespace CollisionStudy

abbrev Velocity := N31.Vel

def energy (a : Velocity) : Int := a.1 ^ 2 + a.2 ^ 2

def pairEnergy (a b : Velocity) : Int := energy a + energy b

def sumX : List Velocity → Int
  | [] => 0
  | a :: xs => a.1 + sumX xs

def sumY : List Velocity → Int
  | [] => 0
  | a :: xs => a.2 + sumY xs

def sumE : List Velocity → Int
  | [] => 0
  | a :: xs => energy a + sumE xs


theorem energy_collision (a b : Velocity) :
    pairEnergy (collide a b).1 (collide a b).2 = pairEnergy a b := by
  simp only [pairEnergy, energy, collide]
  omega

theorem energy_nonneg (a : Velocity) : 0 ≤ energy a := by
  exact Int.add_nonneg (Int.sq_nonneg a.1) (Int.sq_nonneg a.2)

/-!
# 11. Concatenation of populations

Joining two populations adds their moments. Induction on the first list reduces the assertion to associativity of addition. This permits independent calculations on batches of particles.

Exercise 11. Prove the energy identity by induction. The empty case is immediate and the nonempty case rearranges three terms.
-/

theorem sumX_append (xs ys : List Velocity) :
    sumX (xs ++ ys) = sumX xs + sumX ys := by
  induction xs with
  | nil => simp [sumX]
  | cons a xs ih => simp only [List.cons_append, sumX, ih]; omega

theorem sumY_append (xs ys : List Velocity) :
    sumY (xs ++ ys) = sumY xs + sumY ys := by
  induction xs with
  | nil => simp [sumY]
  | cons a xs ih => simp only [List.cons_append, sumY, ih]; omega

theorem sumE_append (xs ys : List Velocity) :
    sumE (xs ++ ys) = sumE xs + sumE ys := by
  induction xs with
  | nil => simp [sumE]
  | cons a xs ih => simp only [List.cons_append, sumE, ih]; omega

/-!
# 12. Colliding the first pair

A population with at least two particles admits a collision at its first two positions. A shorter population stays unchanged. This simple operation is a building block for a sequence of collisions.

Exercise 12. Show that all three population moments are preserved. In the two-particle case, use pair conservation and leave the tail unchanged.
-/

def collideHead : List Velocity → List Velocity
  | a :: b :: xs => (collide a b).1 :: (collide a b).2 :: xs
  | xs => xs

theorem head_twice (xs : List Velocity) : collideHead (collideHead xs) = xs := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    cases xs with
    | nil => rfl
    | cons b xs => cases a; cases b; rfl

theorem head_sumX (xs : List Velocity) : sumX (collideHead xs) = sumX xs := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    cases xs with
    | nil => rfl
    | cons b xs => simp only [collideHead, collide, sumX]; omega

theorem head_sumY (xs : List Velocity) : sumY (collideHead xs) = sumY xs := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    cases xs with
    | nil => rfl
    | cons b xs => rfl

theorem head_sumE (xs : List Velocity) : sumE (collideHead xs) = sumE xs := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    cases xs with
    | nil => rfl
    | cons b xs =>
      simp only [collideHead, sumE]
      have h := energy_collision a b
      simp only [pairEnergy] at h
      omega

/-!
# 13. Repeated collisions

Repeated application at the same pair alternates between two states. A finite number of steps preserves each moment. This statement concerns exact dynamics and supplies no convergence claim.

Exercise 13. Use induction on the number of steps to prove energy conservation. The induction step applies the one-step result.
-/

def steps : Nat → List Velocity → List Velocity
  | 0, xs => xs
  | n+1, xs => collideHead (steps n xs)

theorem steps_sumX (n : Nat) (xs : List Velocity) : sumX (steps n xs) = sumX xs := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [steps, head_sumX, ih]

theorem steps_sumY (n : Nat) (xs : List Velocity) : sumY (steps n xs) = sumY xs := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [steps, head_sumY, ih]

theorem steps_sumE (n : Nat) (xs : List Velocity) : sumE (steps n xs) = sumE xs := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [steps, head_sumE, ih]

/-!
# 14. Particle count

A collision changes velocities without creating or removing particles. The count is independent of the moment values. Proving this separate fact is important when interpreting a population average.

Exercise 14. Show that the length is preserved in one step and after any number of steps.
-/

theorem head_length (xs : List Velocity) : (collideHead xs).length = xs.length := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    cases xs with
    | nil => rfl
    | cons b xs => rfl

theorem steps_length (n : Nat) (xs : List Velocity) :
    (steps n xs).length = xs.length := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [steps, head_length, ih]

/-!
# 15. Bounds from energy

Every squared coordinate is nonnegative. Hence the twice-kinetic energy of a particle is nonnegative. The proof uses the elementary fact that the product of an integer with itself is nonnegative.

Exercise 15. Establish nonnegativity for each component and for a population. Addition preserves nonnegativity.
-/

theorem sumE_nonneg (xs : List Velocity) : 0 ≤ sumE xs := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    exact Int.add_nonneg (energy_nonneg a) ih

theorem pairEnergy_nonneg (a b : Velocity) : 0 ≤ pairEnergy a b := by
  exact Int.add_nonneg (energy_nonneg a) (energy_nonneg b)

/-!
# 16. Collision invariants

A collision invariant is a quantity whose total is unchanged by an allowed collision. Here the two momentum coordinates and energy are examples. These identities are the finite-model counterparts of the conserved moments in kinetic equations.

Exercise 16. Show that any integer linear combination of the three conserved population moments is itself conserved. Substitute the three one-step identities.
-/

def moment (u v w : Int) (xs : List Velocity) : Int :=
  u * sumX xs + v * sumY xs + w * sumE xs

theorem moment_head (u v w : Int) (xs : List Velocity) :
    moment u v w (collideHead xs) = moment u v w xs := by
  simp only [moment, head_sumX, head_sumY, head_sumE]

theorem moment_steps (u v w : Int) (n : Nat) (xs : List Velocity) :
    moment u v w (steps n xs) = moment u v w xs := by
  simp only [moment, steps_sumX, steps_sumY, steps_sumE]

/-!
# 17. What conservation does not imply

Conserved moments do not specify the full distribution. For example, exchanging the second components of two particles can leave the sums unchanged while changing which coordinates occur together. A proof of conservation alone cannot establish equilibration.

Exercise 17. Compare two populations with equal moments and different velocity lists. Direct evaluation gives a counterexample to uniqueness from these moments.
-/

theorem distinct_populations :
    ([(0, 0), (1, 1)] : List Velocity) ≠ [(0, 1), (1, 0)] := by
  decide

theorem same_x : sumX [(0, 0), (1, 1)] = sumX [(0, 1), (1, 0)] := by
  decide

theorem same_y : sumY [(0, 0), (1, 1)] = sumY [(0, 1), (1, 0)] := by
  decide

theorem same_energy : sumE [(0, 0), (1, 1)] = sumE [(0, 1), (1, 0)] := by
  decide

/-!
# 18. Collisions inside a population

A collision can occur after an arbitrary prefix. The prefix and suffix represent particles that do not participate. The append identities show that their contributions cancel in the conservation comparison.

Exercise 18. Verify momentum and energy conservation for a collision at an arbitrary position.
-/

def localCollision (pre : List Velocity) (a b : Velocity) (post : List Velocity) :
    List Velocity := pre ++ (collide a b).1 :: (collide a b).2 :: post

theorem local_sumX (pre : List Velocity) (a b : Velocity) (post : List Velocity) :
    sumX (localCollision pre a b post) = sumX (pre ++ a :: b :: post) := by
  simp only [localCollision, sumX_append, sumX, collide]
  omega

theorem local_sumY (pre : List Velocity) (a b : Velocity) (post : List Velocity) :
    sumY (localCollision pre a b post) = sumY (pre ++ a :: b :: post) := by
  simp only [localCollision, sumY_append, sumY, collide]

theorem local_sumE (pre : List Velocity) (a b : Velocity) (post : List Velocity) :
    sumE (localCollision pre a b post) = sumE (pre ++ a :: b :: post) := by
  simp only [localCollision, sumE_append, sumE]
  have h := energy_collision a b
  simp only [pairEnergy] at h
  omega

/-!
# 19. A bound on a single particle

Since every particle energy is nonnegative, the energy of any particle is bounded by the energy of the whole population. The membership assumption is essential.

Exercise 19. Prove the bound by induction on the population. In the tail case, use nonnegativity of the head.
-/

theorem energy_member_le (a : Velocity) (xs : List Velocity) (h : a ∈ xs) :
    energy a ≤ sumE xs := by
  induction xs with
  | nil => simp at h
  | cons b xs ih =>
    simp only [List.mem_cons] at h
    cases h with
    | inl h =>
      subst b
      have hn := sumE_nonneg xs
      simp only [sumE]
      omega
    | inr h =>
      have hb := energy_nonneg b
      have ht := ih h
      simp only [sumE]
      omega

/-!
# 20. A component bound

The square of each coordinate is bounded by the particle energy. Together with the population bound, this gives a coordinate estimate for every member of a finite population.

Exercise 20. Derive the first-coordinate estimate from nonnegativity of the second square.
-/

theorem x_square_le_energy (a : Velocity) : a.1 ^ 2 ≤ energy a := by
  have h := Int.sq_nonneg a.2
  simp only [energy]
  omega

theorem y_square_le_energy (a : Velocity) : a.2 ^ 2 ≤ energy a := by
  have h := Int.sq_nonneg a.1
  simp only [energy]
  omega

theorem x_square_le_population (a : Velocity) (xs : List Velocity) (h : a ∈ xs) :
    a.1 ^ 2 ≤ sumE xs := by
  have h₁ := x_square_le_energy a
  have h₂ := energy_member_le a xs h
  omega

/-!
# 21. Counting coordinate values

For a fixed integer v, count how many particles have first coordinate v. This marginal count discards information about second coordinates. The collision exchanges first coordinates, so it leaves the count unchanged.

Exercise 21. Check the collision identity. The two indicator terms occur in the opposite order.
-/

def countX (v : Int) : List Velocity → Nat
  | [] => 0
  | a :: xs => (if a.1 = v then 1 else 0) + countX v xs

def countY (v : Int) : List Velocity → Nat
  | [] => 0
  | a :: xs => (if a.2 = v then 1 else 0) + countY v xs

theorem head_countX (v : Int) (xs : List Velocity) :
    countX v (collideHead xs) = countX v xs := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    cases xs with
    | nil => rfl
    | cons b xs => simp only [collideHead, collide, countX]; omega

theorem head_countY (v : Int) (xs : List Velocity) :
    countY v (collideHead xs) = countY v xs := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    cases xs with
    | nil => rfl
    | cons b xs => rfl

/-!
# 22. Marginals over time

The same marginal identities hold after any number of steps. For this restricted collision model they are stronger than total momentum conservation. General collision angles need not preserve coordinate marginals.

Exercise 22. Prove the time-dependent statements by induction.
-/

theorem steps_countX (v : Int) (n : Nat) (xs : List Velocity) :
    countX v (steps n xs) = countX v xs := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [steps, head_countX, ih]

theorem steps_countY (v : Int) (n : Nat) (xs : List Velocity) :
    countY v (steps n xs) = countY v xs := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [steps, head_countY, ih]

/-!
# 23. Counts and population size

A marginal count cannot exceed the number of particles. Each particle contributes either zero or one. This elementary bound is useful when turning counts into empirical frequencies.

Exercise 23. Prove the bound by splitting on whether the first coordinate equals the selected value.
-/

theorem countX_le_length (v : Int) (xs : List Velocity) :
    countX v xs ≤ xs.length := by
  induction xs with
  | nil => simp [countX]
  | cons a xs ih =>
    by_cases h : a.1 = v <;> simp only [countX, List.length_cons, h, ↓reduceIte] <;> omega

theorem countY_le_length (v : Int) (xs : List Velocity) :
    countY v xs ≤ xs.length := by
  induction xs with
  | nil => simp [countY]
  | cons a xs ih =>
    by_cases h : a.2 = v <;> simp only [countY, List.length_cons, h, ↓reduceIte] <;> omega

/-!
# 24. Combining counts

When two batches are joined, their marginal counts add. A count is therefore an additive statistic of the population. The statement follows by induction on the first batch.

Exercise 24. Establish additivity of the first-coordinate count.
-/

theorem countX_append (v : Int) (xs ys : List Velocity) :
    countX v (xs ++ ys) = countX v xs + countX v ys := by
  induction xs with
  | nil => simp [countX]
  | cons a xs ih => simp only [List.cons_append, countX, ih]; omega

theorem countY_append (v : Int) (xs ys : List Velocity) :
    countY v (xs ++ ys) = countY v xs + countY v ys := by
  induction xs with
  | nil => simp [countY]
  | cons a xs ih => simp only [List.cons_append, countY, ih]; omega

/-!
# 25. Limits of the discrete model

Two populations may have identical coordinate counts and moments while pairing coordinates differently. The populations in Chapter 17 demonstrate that the joint distribution contains information absent from its marginals. An equilibrium theorem requires assumptions about the allowed collisions and the distribution.

Exercise 25. Check that the first-coordinate counts in the example agree for every selected value. Both lists have the same first coordinates.
-/

theorem example_countX (v : Int) :
    countX v [(0, 0), (1, 1)] = countX v [(0, 1), (1, 0)] := by
  rfl

theorem example_countY (v : Int) :
    countY v [(0, 0), (1, 1)] = countY v [(0, 1), (1, 0)] := by
  simp only [countY]
  omega

end CollisionStudy

end N31
