import Std

set_option warningAsError true
set_option doc.verso true
set_option doc.verso.suggestions false

namespace N31

/-!
# Kinetic Theory

Research study edition · 2026

This working volume begins with a discrete equal-mass collision model. Its
first chapters establish exact conservation laws and elementary properties of
particle moments. They provide a foundation for the continuous Boltzmann
equation, whose analytic theory remains to be developed in this edition.

The models use integer velocities in two dimensions so that all displayed
conservation identities can be checked exactly. A collision with normal along
the first coordinate exchanges the first components of two velocities.
General collision angles require a richer velocity space.

The source uses Lean 4.36.0 and Std. Each chapter contains worked exercises
with named proofs. Independent review and the remaining chapters are open.
-/

/-!
# 1. A velocity and its coordinates

A particle has a velocity with two components. We use integer coordinates to keep the arithmetic exact. The ordered pair records the two components, so changing their order can change the velocity.

Exercise 1. Recover both coordinates after exchanging the components twice. The second exchange reverses the first.
-/

abbrev Velocity := Int × Int

def turn (a : Velocity) : Velocity := (a.2, a.1)

theorem turn_twice (a : Velocity) : turn (turn a) = a := by
  cases a
  rfl

/-!
# 2. A collision along one axis

For equal masses, an elastic collision along the first coordinate exchanges that coordinate between the particles. The second coordinates remain unchanged. Particle labels are retained throughout.

Exercise 2. Apply the same collision twice. The two original velocities return to their starting positions.
-/

def collide (a b : Velocity) : Velocity × Velocity :=
  ((b.1, a.2), (a.1, b.2))

theorem collide_twice (a b : Velocity) :
    collide (collide a b).1 (collide a b).2 = (a, b) := by
  cases a
  cases b
  rfl

theorem collide_reverses (a b : Velocity) :
    collide b a = ((collide a b).2, (collide a b).1) := by
  rfl

/-!
# 3. Momentum of a pair

With unit mass, momentum equals velocity. Total momentum is the componentwise sum. Exchanging the first components preserves their sum and leaves the second sum unchanged.

Exercise 3. Check conservation component by component. Commutativity of integer addition handles the exchanged components.
-/

def momentum (a b : Velocity) : Velocity := (a.1 + b.1, a.2 + b.2)

theorem momentum_collision (a b : Velocity) :
    momentum (collide a b).1 (collide a b).2 = momentum a b := by
  apply Prod.ext
  · simp only [momentum, collide]
    omega
  · rfl

theorem momentum_exchange (a b : Velocity) : momentum a b = momentum b a := by
  apply Prod.ext <;> simp only [momentum] <;> omega

/-!
# 4. Kinetic energy

We measure twice the kinetic energy of a unit-mass particle. This convention removes the factor one half. Squared components add, so a coordinate exchange merely rearranges the terms in the pair energy.

Exercise 4. Verify that energy is invariant under the coordinate exchange. Expand the definitions and collect the same squared terms.
-/

def energy (a : Velocity) : Int := a.1 ^ 2 + a.2 ^ 2

def pairEnergy (a b : Velocity) : Int := energy a + energy b

theorem energy_collision (a b : Velocity) :
    pairEnergy (collide a b).1 (collide a b).2 = pairEnergy a b := by
  simp only [pairEnergy, energy, collide]
  omega

theorem energy_turn (a : Velocity) : energy (turn a) = energy a := by
  simp only [energy, turn]
  omega

theorem energy_exchange (a b : Velocity) : pairEnergy a b = pairEnergy b a := by
  simp only [pairEnergy]
  omega

/-!
# 5. An explicit collision

Take velocities (3,1) and (-1,2). After collision they become (-1,1) and (3,2). The total momentum is (2,3) and twice the total energy is 15. The computation can be checked by direct evaluation.

Exercise 5. Compute the collision and its energy using the definitions.
-/

theorem example_collision : collide (3, 1) (-1, 2) = ((-1, 1), (3, 2)) := by
  decide

theorem example_momentum : momentum (3, 1) (-1, 2) = (2, 3) := by
  decide

theorem example_energy : pairEnergy (3, 1) (-1, 2) = 15 := by
  decide

/-!
# 6. A population of particles

A finite population is a list of velocities. The first and second momentum components and the energy can be summed independently. The empty population has zero values for each sum.

Exercise 6. Compute the moments of a population with two particles. Each recursive step adds the contribution of the head.
-/

def sumX : List Velocity → Int
  | [] => 0
  | a :: xs => a.1 + sumX xs

def sumY : List Velocity → Int
  | [] => 0
  | a :: xs => a.2 + sumY xs

def sumE : List Velocity → Int
  | [] => 0
  | a :: xs => energy a + sumE xs

theorem population_example : sumE [(3, 1), (-1, 2)] = 15 := by
  decide

theorem population_momentum_example : sumX [(3, 1), (-1, 2)] = 2 := by
  decide

/-!
# 7. Concatenation of populations

Joining two populations adds their moments. Induction on the first list reduces the assertion to associativity of addition. This permits independent calculations on batches of particles.

Exercise 7. Prove the energy identity by induction. The empty case is immediate and the nonempty case rearranges three terms.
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
# 8. Colliding the first pair

A population with at least two particles admits a collision at its first two positions. A shorter population stays unchanged. This simple operation is a building block for a sequence of collisions.

Exercise 8. Show that all three population moments are preserved. In the two-particle case, use pair conservation and leave the tail unchanged.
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
# 9. Repeated collisions

Repeated application at the same pair alternates between two states. A finite number of steps preserves each moment. This statement concerns exact dynamics and supplies no convergence claim.

Exercise 9. Use induction on the number of steps to prove energy conservation. The induction step applies the one-step result.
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
# 10. Particle count

A collision changes velocities without creating or removing particles. The count is independent of the moment values. Proving this separate fact is important when interpreting a population average.

Exercise 10. Show that the length is preserved in one step and after any number of steps.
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
# 11. Bounds from energy

Every squared coordinate is nonnegative. Hence the twice-kinetic energy of a particle is nonnegative. The proof uses the elementary fact that the product of an integer with itself is nonnegative.

Exercise 11. Establish nonnegativity for each component and for a population. Addition preserves nonnegativity.
-/

theorem energy_nonneg (a : Velocity) : 0 ≤ energy a := by
  exact Int.add_nonneg (Int.sq_nonneg a.1) (Int.sq_nonneg a.2)

theorem sumE_nonneg (xs : List Velocity) : 0 ≤ sumE xs := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    exact Int.add_nonneg (energy_nonneg a) ih

theorem pairEnergy_nonneg (a b : Velocity) : 0 ≤ pairEnergy a b := by
  exact Int.add_nonneg (energy_nonneg a) (energy_nonneg b)

/-!
# 12. Collision invariants

A collision invariant is a quantity whose total is unchanged by an allowed collision. Here the two momentum coordinates and energy are examples. These identities are the finite-model counterparts of the conserved moments in kinetic equations.

Exercise 12. Show that any integer linear combination of the three conserved population moments is itself conserved. Substitute the three one-step identities.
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
# 13. What conservation does not imply

Conserved moments do not specify the full distribution. For example, exchanging the second components of two particles can leave the sums unchanged while changing which coordinates occur together. A proof of conservation alone cannot establish equilibration.

Exercise 13. Compare two populations with equal moments and different velocity lists. Direct evaluation gives a counterexample to uniqueness from these moments.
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
# 14. Collisions inside a population

A collision can occur after an arbitrary prefix. The prefix and suffix represent particles that do not participate. The append identities show that their contributions cancel in the conservation comparison.

Exercise 14. Verify momentum and energy conservation for a collision at an arbitrary position.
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
# 15. A bound on a single particle

Since every particle energy is nonnegative, the energy of any particle is bounded by the energy of the whole population. The membership assumption is essential.

Exercise 15. Prove the bound by induction on the population. In the tail case, use nonnegativity of the head.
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
# 16. A component bound

The square of each coordinate is bounded by the particle energy. Together with the population bound, this gives a coordinate estimate for every member of a finite population.

Exercise 16. Derive the first-coordinate estimate from nonnegativity of the second square.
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
# 17. Counting coordinate values

For a fixed integer v, count how many particles have first coordinate v. This marginal count discards information about second coordinates. The collision exchanges first coordinates, so it leaves the count unchanged.

Exercise 17. Check the collision identity. The two indicator terms occur in the opposite order.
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
# 18. Marginals over time

The same marginal identities hold after any number of steps. For this restricted collision model they are stronger than total momentum conservation. General collision angles need not preserve coordinate marginals.

Exercise 18. Prove the time-dependent statements by induction.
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
# 19. Counts and population size

A marginal count cannot exceed the number of particles. Each particle contributes either zero or one. This elementary bound is useful when turning counts into empirical frequencies.

Exercise 19. Prove the bound by splitting on whether the first coordinate equals the selected value.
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
# 20. Combining counts

When two batches are joined, their marginal counts add. A count is therefore an additive statistic of the population. The statement follows by induction on the first batch.

Exercise 20. Establish additivity of the first-coordinate count.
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
# 21. Limits of the discrete model

Two populations may have identical coordinate counts and moments while pairing coordinates differently. The populations in Chapter 13 demonstrate that the joint distribution contains information absent from its marginals. An equilibrium theorem requires assumptions about the allowed collisions and the distribution.

Exercise 21. Check that the first-coordinate counts in the example agree for every selected value. Both lists have the same first coordinates.
-/

theorem example_countX (v : Int) :
    countX v [(0, 0), (1, 1)] = countX v [(0, 1), (1, 0)] := by
  rfl

theorem example_countY (v : Int) :
    countY v [(0, 0), (1, 1)] = countY v [(0, 1), (1, 0)] := by
  simp only [countY]
  omega

end N31
