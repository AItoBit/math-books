import Std

set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true

namespace A26

/-!
# Representations of Finite Groups of Lie Type

Start with the projective line over the field with three elements. Its points are three affine coordinates and a point at infinity. The elementary matrices that add one coordinate to another act by permutations. When we assign a coordinate to every point and let those permutations reorder the coordinates, we obtain a first model of a representation.

# 1. The action of a unipotent matrix

Write the affine point x as the line through the vector with coordinates x and one. Write infinity for the line through the vector with coordinates one and zero. We will use only the upper triangular matrix that adds the second coordinate to the first and leaves the second unchanged. On an affine point this adds one to x, using arithmetic modulo three. It fixes infinity. In the code we name each point directly, so its action is given by four clauses.

A column is an assignment of an integer to each point. Pulling a column back by a permutation means that at each point we read the old column at the moved point. Let U be the operation on columns corresponding to the given matrix. The pointwise notation is useful because we will compare columns by their value at every point.
-/

inductive P1 where
  | zero | one | two | infinity
  deriving DecidableEq

open P1

def shift : P1 → P1
  | zero => one
  | one => two
  | two => zero
  | infinity => infinity

abbrev Column := P1 → Int

def U (w : Column) : Column := fun p => w (shift p)

/-!
**Theorem 1.1 · An element of order three.** Applying U three times returns every column to itself. Neither a single application nor two applications fix every column.

**Proof.** At each of the three affine points, the shift passes through the other two and returns to the first. At infinity every shift is trivial. Thus at any point the value after three operations is the original value. To distinguish the first and second powers from the identity, use the column with a one at zero and a zero elsewhere. At zero both powers read a zero, whereas the original column reads one. The same single column witnesses both strict inequalities.
-/

theorem orderThree :
    (∀ w, U (U (U w)) = w) ∧
      ∃ w, U w ≠ w ∧ U (U w) ≠ w := by
  constructor
  · intro w
    funext p
    cases p <;> rfl
  · refine ⟨fun p => if p = zero then 1 else 0, ?_, ?_⟩
    all_goals
      intro h
      have atZero : (0 : Int) = 1 := congrFun h zero
      exact (by decide : (0 : Int) ≠ 1) atZero

/-!
**Exercise 1.2 · Fixed columns.** Show that a column is fixed by U exactly when its three affine values are equal. Explain what the theorem requires at infinity.

**Solution.** Evaluating a fixed column at zero identifies the values at one and zero, and evaluating at one identifies those at two and one. For the converse check each point. At zero and one use the two equalities in reverse. At two use their composition to compare the value at zero with that at two. At infinity both sides just evaluate the same column at infinity, so no equation with an affine value is required. This describes the space fixed by the indicated element. Other matrices can impose additional conditions.
-/

theorem fixed (w : Column) :
    U w = w ↔ w zero = w one ∧ w one = w two := by
  constructor
  · intro h
    exact ⟨(congrFun h zero).symm, (congrFun h one).symm⟩
  · rintro ⟨h01,h12⟩
    funext p
    cases p with
    | zero => exact h01.symm
    | one => exact h12.symm
    | two => exact h01.trans h12
    | infinity => rfl

end A26
