import Std

set_option warningAsError true
set_option doc.verso true
set_option doc.verso.suggestions false

namespace P13

/-!
# Interacting Particles and KPZ Universality

Research study draft · 2026

A simple exclusion process moves particles into vacant sites.
This draft proves conservation and local update properties for
a totally asymmetric nearest-neighbor move. Random update
rates, scaling limits and KPZ universality require further work.
-/

/-!
# 1. Occupation variables

A site is either occupied or vacant. We associate one unit of
mass with an occupied site.

Exercise 1. Count an occupied site.
-/
def mass : Bool → Nat
  | false => 0
  | true => 1
theorem exercise_mass : mass true = 1 ∧ mass false = 0 := by decide

/-!
# 2. A directed bond

A particle may jump right if the destination is vacant.
A pair of sites is unchanged when the jump is blocked.

Exercise 2. Move a particle into an empty site.
-/
def jump : Bool × Bool → Bool × Bool
  | (true, false) => (false, true)
  | p => p

theorem exercise_jump : jump (true,false) = (false,true) := rfl
theorem blocked (b : Bool) : jump (b,true) = (b,true) := by
  cases b <;> decide
theorem empty_stays : jump (false,false) = (false,false) := rfl

/-!
# 3. Conservation on a bond

The number of particles on the two sites is unchanged by
the jump. This is the local conservation law.

Exercise 3. Check all four occupation pairs.
-/
def pairMass (p : Bool × Bool) : Nat := mass p.1 + mass p.2
theorem jump_mass (p : Bool × Bool) : pairMass (jump p) = pairMass p := by
  cases p with
  | mk a b => cases a <;> cases b <;> decide
theorem exercise_conserve : pairMass (jump (true,false)) = 1 := by decide

/-!
# 4. Current

The current across the bond is one exactly when a jump occurs.
The mass lost by the left site equals that gained by the right.

Exercise 4. A blocked bond has zero current.
-/
def current : Bool × Bool → Nat
  | (true, false) => 1
  | _ => 0
theorem left_balance (p : Bool × Bool) :
    mass (jump p).1 + current p = mass p.1 := by
  cases p with
  | mk a b => cases a <;> cases b <;> decide
theorem right_balance (p : Bool × Bool) :
    mass (jump p).2 = mass p.2 + current p := by
  cases p with
  | mk a b => cases a <;> cases b <;> decide
theorem exercise_current : current (true,true) = 0 := rfl

/-!
# 5. Finite configurations

A finite line is a list of occupation variables. Its mass is
the sum of the individual occupations.

Exercise 5. Count two particles in a four-site line.
-/
def total : List Bool → Nat
  | [] => 0
  | b :: bs => mass b + total bs
theorem exercise_total : total [true,false,true,false] = 2 := by decide

theorem total_append (a b : List Bool) : total (a ++ b) = total a + total b := by
  induction a with
  | nil => simp [total]
  | cons c a ih =>
    simp only [List.cons_append, total, ih]
    omega

/-!
# 6. Updating a neighboring pair

A local update leaves every site outside its bond unchanged.
The following result allows arbitrary fixed surroundings.

Exercise 6. Preserve mass when a pair jumps at the front.
-/
theorem front_mass (p : Bool × Bool) (tail : List Bool) :
    total ((jump p).1 :: (jump p).2 :: tail) = total (p.1 :: p.2 :: tail) := by
  simp only [total]
  have h := jump_mass p
  unfold pairMass at h
  omega

theorem context_mass (pre tail : List Bool) (p : Bool × Bool) :
    total (pre ++ (jump p).1 :: (jump p).2 :: tail) =
      total (pre ++ p.1 :: p.2 :: tail) := by
  rw [total_append, total_append, front_mass]

/-!
# 7. A height increment

A height representation records occupation through increments
of plus or minus one. Summing increments gives the net height
change across a finite line.

Exercise 7. Compute the height increment for an occupied site.
-/
def slope (b : Bool) : Int := 2*(mass b : Int)-1
def height : List Bool → Int
  | [] => 0
  | b :: bs => slope b + height bs
theorem exercise_slope : slope true = 1 ∧ slope false = -1 := by decide

theorem height_total (xs : List Bool) :
    height xs = 2*(total xs : Int) - (xs.length : Int) := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    simp only [height, total, List.length_cons, Nat.cast_add, Nat.cast_succ, ih, slope]
    omega

/-!
# 8. Conservation of net height

A local jump preserves the total occupation and the length
of the line. It therefore preserves the net height difference
between its endpoints.

Exercise 8. Check the net height after a jump.
-/
theorem jump_height (p : Bool × Bool) (tail : List Bool) :
    height ((jump p).1 :: (jump p).2 :: tail) = height (p.1 :: p.2 :: tail) := by
  rw [height_total, height_total, front_mass] <;> rfl

theorem exercise_height :
    height ((jump (true,false)).1 :: (jump (true,false)).2 :: [true]) = 1 := by
  decide

/-!
# 9. Repeated local moves

A sequence of mass-preserving updates preserves total mass.
The particular choice of the next bond can vary with time.

Exercise 9. Prove conservation for any sequence of such updates.
-/
def evolve (step : List Bool → List Bool) (xs : List Bool) : Nat → List Bool
  | 0 => xs
  | n+1 => step (evolve step xs n)
theorem evolve_mass (step : List Bool → List Bool)
    (h : ∀ xs, total (step xs) = total xs) (xs : List Bool) (n : Nat) :
    total (evolve step xs n) = total xs := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change total (step (evolve step xs n)) = total xs
    rw [h, ih]

/-!
# 10. Scope

Exclusion and conservation are basic features of interacting
particle systems. A stochastic model also specifies the law
of update times. KPZ scaling requires additional asymptotic
analysis.

Exercise 10. Net mass is independent of the number of updates.
-/
theorem exercise_evolve (step : List Bool → List Bool)
    (h : ∀ xs, total (step xs) = total xs) (xs : List Bool) :
    total (evolve step xs 10) = total xs := evolve_mass _ h _ _

end P13
