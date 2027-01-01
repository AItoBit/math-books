import Std

set_option warningAsError true
set_option doc.verso true
set_option doc.verso.suggestions false

attribute [local simp] Int.neg_mul Int.mul_neg Int.neg_neg

namespace C38

/-!
# Quantum Computation

Research study draft · 2026

A quantum circuit acts linearly on amplitudes. We begin with the
computational basis and gates on one or two bits. Integer pairs suffice
for the algebraic identities in this draft. The Hadamard operation is
kept unnormalized until its square is computed. General measurement
and complexity theory require further development.
-/

/-!
# 1. Basis amplitudes

A one-qubit state has two amplitudes. We use integer amplitudes to
exhibit identities without introducing real-number normalization.

Exercise 1. The zero state has amplitude one at zero.
-/
structure Pair where
  zero : Int
  one : Int
  deriving DecidableEq, Repr

def ket0 : Pair := ⟨1, 0⟩
def ket1 : Pair := ⟨0, 1⟩
def scale (k : Int) (v : Pair) : Pair := ⟨k * v.zero, k * v.one⟩
def add (v w : Pair) : Pair := ⟨v.zero + w.zero, v.one + w.one⟩
theorem exercise_basis : ket0.zero = 1 := rfl
theorem scale_one (v : Pair) : scale 1 v = v := by
  cases v
  simp [scale]
theorem scale_zero (v : Pair) : scale 0 v = ⟨0, 0⟩ := by
  simp [scale]

/-!
# 2. The bit-flip gate

The X gate exchanges the two basis amplitudes. Applying it twice
restores the original state.

Exercise 2. X sends the zero basis vector to the one basis vector.
-/
def gateX (v : Pair) : Pair := ⟨v.one, v.zero⟩
theorem x_twice (v : Pair) : gateX (gateX v) = v := by
  cases v
  rfl
theorem x_basis : gateX ket0 = ket1 := rfl
theorem x_scale (k : Int) (v : Pair) : gateX (scale k v) = scale k (gateX v) := rfl
theorem x_add (v w : Pair) : gateX (add v w) = add (gateX v) (gateX w) := rfl

/-!
# 3. The phase-flip gate

The Z gate changes the sign of the amplitude at one. Two sign
changes cancel.

Exercise 3. Z fixes the zero basis vector.
-/
def gateZ (v : Pair) : Pair := ⟨v.zero, -v.one⟩
theorem z_twice (v : Pair) : gateZ (gateZ v) = v := by
  cases v
  simp [gateZ]
theorem z_basis : gateZ ket0 = ket0 := by decide
theorem z_scale (k : Int) (v : Pair) : gateZ (scale k v) = scale k (gateZ v) := by
  cases v
  simp [gateZ, scale]
theorem z_add (v w : Pair) : gateZ (add v w) = add (gateZ v) (gateZ w) := by
  cases v
  cases w
  simp [gateZ, add] <;> omega

/-!
# 4. Anticommutation

The order of X and Z matters. Reversing the order introduces an
overall minus sign.

Exercise 4. Check the relation on the zero basis vector.
-/
theorem xz_anticommute (v : Pair) :
    gateX (gateZ v) = scale (-1) (gateZ (gateX v)) := by
  cases v
  simp [gateX, gateZ, scale]
theorem exercise_xz : gateX (gateZ ket0) = scale (-1) (gateZ (gateX ket0)) :=
  xz_anticommute _

/-!
# 5. The Hadamard numerator

The two output amplitudes of the Hadamard numerator are the sum
and difference of the input amplitudes. The normalized gate divides
these by the square root of two.

Exercise 5. Two applications multiply both amplitudes by two.
-/
def hadNum (v : Pair) : Pair := ⟨v.zero + v.one, v.zero - v.one⟩
theorem had_square (v : Pair) : hadNum (hadNum v) = scale 2 v := by
  cases v with
  | mk a b =>
    simp [hadNum, scale]
    omega
theorem had_zero : hadNum ket0 = ⟨1, 1⟩ := by decide
theorem had_one : hadNum ket1 = ⟨1, -1⟩ := by decide

/-!
# 6. Interchanging X and Z

The Hadamard numerator exchanges bit and phase flips under
conjugation. The common scaling factor is two.

Exercise 6. Verify the conjugation on a basis state.
-/
theorem hxh (v : Pair) : hadNum (gateX (hadNum v)) = scale 2 (gateZ v) := by
  cases v with
  | mk a b =>
    simp [hadNum, gateX, gateZ, scale]
    omega
theorem hzh (v : Pair) : hadNum (gateZ (hadNum v)) = scale 2 (gateX v) := by
  cases v with
  | mk a b =>
    simp [hadNum, gateX, gateZ, scale]
    omega
theorem exercise_hxh : hadNum (gateX (hadNum ket1)) = scale 2 (gateZ ket1) :=
  hxh _

/-!
# 7. Squared norm

For integer amplitudes the squared norm is the sum of squares.
X and Z preserve it. The Hadamard numerator doubles it.

Exercise 7. The unnormalized Hadamard image of zero has norm squared two.
-/
def normSq (v : Pair) : Int := v.zero * v.zero + v.one * v.one
theorem x_norm (v : Pair) : normSq (gateX v) = normSq v := by
  simp [normSq, gateX, Int.add_comm]
theorem z_norm (v : Pair) : normSq (gateZ v) = normSq v := by
  simp [normSq, gateZ]
theorem exercise_hnorm : normSq (hadNum ket0) = 2 := by decide

/-!
# 8. Two-qubit basis states

A pair of bits labels a computational basis state. Controlled X
flips the second bit when the first is true.

Exercise 8. Controlled X sends the basis state 10 to 11.
-/
structure Bits where
  control : Bool
  target : Bool
  deriving DecidableEq, Repr

def cnot (b : Bits) : Bits :=
  ⟨b.control, if b.control then !b.target else b.target⟩
theorem cnot_twice (b : Bits) : cnot (cnot b) = b := by
  cases b with
  | mk a t => cases a <;> cases t <;> decide
theorem cnot_control (b : Bits) : (cnot b).control = b.control := rfl
theorem exercise_cnot : cnot ⟨true, false⟩ = ⟨true, true⟩ := by decide

/-!
# 9. Reversible circuits

A gate with an involutive action is a bijection. The proof uses
its own action as the inverse.

Exercise 9. Equal CNOT outputs imply equal inputs.
-/
theorem cnot_injective (a b : Bits) (h : cnot a = cnot b) : a = b := by
  have e := congrArg cnot h
  simpa only [cnot_twice] using e
theorem cnot_surjective (b : Bits) : ∃ a, cnot a = b :=
  ⟨cnot b, cnot_twice b⟩

/-!
# 10. Composition and order

A circuit is a list of operations applied in sequence. Reversing
a sequence of involutions inverts the circuit.

Exercise 10. Two successive applications of a self-inverse gate cancel.
-/
def run {α : Type} : List (α → α) → α → α
  | [], x => x
  | f :: fs, x => run fs (f x)

theorem run_append {α : Type} (fs gs : List (α → α)) (x : α) :
    run (fs ++ gs) x = run gs (run fs x) := by
  induction fs generalizing x with
  | nil => rfl
  | cons f fs ih => exact ih (f x)

theorem exercise_circuit (x : Bits) : run [cnot, cnot] x = x :=
  cnot_twice x

/-!
# 11. Basis permutations

A reversible gate cannot identify distinct basis states. This
property is necessary for a basis permutation.

Exercise 11. CNOT distinguishes 00 and 10.
-/
theorem exercise_distinct : cnot ⟨false, false⟩ ≠ cnot ⟨true, false⟩ := by
  decide

/-!
# 12. Scope

These calculations cover integer identities for basis gates and
their action on real amplitudes. A full treatment must introduce
complex Hilbert spaces, tensor products, measurement probabilities,
universality and computational complexity.

Exercise 12. The phase gate and bit gate are each their own inverse.
-/
theorem exercise_involutions (v : Pair) :
    gateX (gateX v) = v ∧ gateZ (gateZ v) = v :=
  ⟨x_twice v, z_twice v⟩

end C38
