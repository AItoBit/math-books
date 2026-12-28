import Std

set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true

namespace A12

/-!
# Geometric Representation Theory

Draw three points on a sheet of paper. Give an assistant permission to exchange the first two points or the last two. Suppose an observer scores each ordered pair of points, and the scores never change when the assistant moves both entries together. How many numbers should the observer write down?

Our route into geometric representation theory begins with relative position. A flag records nested subspaces. Two flags have a relative position that survives a simultaneous change of coordinates. We will first study this question in a finite configuration, where we can see every entry of the table. Later we will connect the table to lines in a plane and to operators that count paths.

We assume familiarity with functions and natural numbers, including zero. An ordered pair distinguishes the source from the target. A kernel here is just an assignment of a natural number to each ordered pair. Keeping counts nonnegative lets us study incidence before introducing scalar subtraction.

# 1. What survives relabeling?

Let X consist of points a, b and c. Let s exchange a and b and let t exchange b and c, leaving the remaining point in place each time. A kernel K is invariant when applying either move simultaneously to its two arguments preserves its value. A diagonal entry uses a point twice. Every other entry is called off the diagonal.
-/

inductive X where
  | a | b | c
  deriving DecidableEq

open X
abbrev Kernel := X → X → Nat

def s : X → X | a => b | b => a | c => c
def t : X → X | a => a | b => c | c => b

def Invariant (K : Kernel) : Prop :=
  (∀ i j, K (s i) (s j) = K i j) ∧ (∀ i j, K (t i) (t j) = K i j)

/-!
**Theorem 1.1 · Two readings suffice.** If K is invariant, every diagonal entry equals K at the pair a,a and every off-diagonal entry equals K at a,b.

**Proof.** The diagonal moves from a to b by s and on to c by t. For pairs of distinct points, start at a,b. The move s gives b,a. Applying t to these two pairs gives a,c and c,a. Applying s to the last two gives b,c and c,b. This lists all six oriented pairs. Every step preserves the reading, so each list has a common value.
-/

theorem positions (K : Kernel) (h : Invariant K) (i j : X) :
    K i j = if i = j then K a a else K a b := by
  have bb : K b b = K a a := h.1 a a
  have cc : K c c = K b b := h.2 b b
  have ba : K b a = K a b := h.1 a b
  have ac : K a c = K a b := h.2 a b
  have ca : K c a = K b a := h.2 b a
  have bc : K b c = K a c := h.1 a c
  have cb : K c b = K c a := h.1 c a
  cases i <;> cases j <;> simp [bb, cc, ba, ac, ca, bc, cb]

/-!
**Exercise 1.2 · Are the readings independent?** Given arbitrary natural numbers d and e, construct an invariant kernel whose readings at a,a and a,b are respectively d and e.

**Solution.** Assign d when the inputs coincide and e otherwise. For each exchange the three equal pairs remain equal and the six unequal pairs remain unequal. Evaluating the two requested entries gives d and e in that order. We check the exchanges directly, so the reasoning does not depend on an unproved classification of permutations.
-/

theorem realize (d e : Nat) :
    ∃ K, Invariant K ∧ K a a = d ∧ K a b = e := by
  refine ⟨fun i j => if i = j then d else e, ?_, rfl, rfl⟩
  constructor <;> intro i j <;> cases i <;> cases j <;> rfl

end A12
