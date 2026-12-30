import Std

/-!
# Two-strand braids over Laurent coefficients

This module formalizes the two-strand bracket computation of X12, Chapters
6–13 and 17–18. It proves a normal form for the action of *every* signed
word on *every* two-strand input, and detects the exponent sum from the
image of a single through diagram. Closure and the writhe correction then
descend to the same integer parameter.

An integer-indexed coefficient function represents a Laurent polynomial
when it vanishes off an interval. All operations below use finite sums of
translations, so they also make sense on unrestricted functions. We prove
a support bound for the computed bracket. No product of infinite series
is used. Geometric Reidemeister and Markov theorems are outside this model.
-/

set_option warningAsError true

namespace X12.Formalization

/-- The coefficient of A raised to n is read at index n. -/
abbrev Series := Int → Int

/-- Multiply by a monomial of degree k. -/
def shift (k : Int) (p : Series) : Series := fun n => p (n-k)

/-- The Laurent monomial of degree k. -/
def monomial (k : Int) : Series := fun n => if n = k then 1 else 0

/-- Remove an extra circle with weight δ = −A² − A⁻². -/
def loop (p : Series) : Series := fun n => -p (n-2) - p (n+2)

/-- An open diagram has a through coefficient and a paired coefficient. -/
structure Box where
  through : Series
  paired : Series

/-- The vertical identity matching, with no closed circles. -/
def vertical : Box := ⟨monomial 0, fun _ => 0⟩

/-- Close the two strands, setting aside the first circle factor.
The through pairing closes to two circles and the paired one to one. -/
def close (b : Box) : Series := fun n => loop b.through n + b.paired n

/-- Right multiplication by the paired matching e. Its square is δe. -/
def turn (b : Box) : Box :=
  ⟨fun _ => 0, fun n => b.through n + loop b.paired n⟩

/-- Two successive turns supply one more circle in the paired coefficient. -/
theorem turn_squared (b : Box) :
    turn (turn b) = ⟨fun _ => 0, loop (turn b).paired⟩ := by
  simp [turn]

/-- Multiply by A times the identity plus A⁻¹ times e. -/
def positive (b : Box) : Box :=
  ⟨shift 1 b.through,
   fun n => b.through (n+1) - b.paired (n+3)⟩

/-- Multiply by A⁻¹ times the identity plus A times e. -/
def negative (b : Box) : Box :=
  ⟨shift (-1) b.through,
   fun n => b.through (n-1) - b.paired (n-3)⟩

/-- Derive the positive recurrence from the two smoothing choices. -/
theorem positive_skein (b : Box) :
    (positive b).paired =
      fun n => shift 1 b.paired n + shift (-1) (turn b).paired n := by
  funext n
  simp only [positive, shift, turn, loop]
  rw [show n - -1 = n+1 by omega, show n+1-2 = n-1 by omega,
      show n+1+2 = n+3 by omega]
  omega

/-- Derive the negative recurrence from the opposite smoothing weights. -/
theorem negative_skein (b : Box) :
    (negative b).paired =
      fun n => shift (-1) b.paired n + shift 1 (turn b).paired n := by
  funext n
  simp only [negative, shift, turn, loop]
  rw [show n-1+2 = n - -1 by omega, show n-1-2 = n-3 by omega]
  omega

/-- First order of the second Reidemeister move on arbitrary inputs. -/
@[simp] theorem positive_negative (b : Box) :
    positive (negative b) = b := by
  cases b with
  | mk x y =>
    simp only [positive, negative, shift, Box.mk.injEq]
    constructor
    · funext n
      simp only [shift]
      rw [show n-1 - -1 = n by omega]
    · funext n
      rw [show n+1 - -1 = n+3-1 by omega, show n+3-3 = n by omega]
      omega

/-- Second order of the same move. -/
@[simp] theorem negative_positive (b : Box) :
    negative (positive b) = b := by
  cases b with
  | mk x y =>
    simp only [positive, negative, shift, Box.mk.injEq]
    constructor
    · funext n
      simp only [shift]
      rw [show n - -1 - 1 = n by omega]
    · funext n
      rw [show n-1-1 = n-3+1 by omega, show n-3+3 = n by omega]
      omega

/-- A generator of the two-strand braid group or its inverse. -/
inductive Crossing where
  | pos
  | neg
  deriving DecidableEq, Repr

/-- The diagram operation corresponding to a single signed letter. -/
def step : Crossing → Box → Box
  | .pos => positive
  | .neg => negative

/-- Read a braid word in the order in which its crossings are attached. -/
def act : List Crossing → Box → Box
  | [], b => b
  | c :: w, b => act w (step c b)

/-- Exponent sum of a signed word, equal to writhe of its braid diagram. -/
def writhe : List Crossing → Int
  | [] => 0
  | .pos :: w => writhe w + 1
  | .neg :: w => writhe w - 1

/-- Composition for a cut at an arbitrary height of the braid. -/
theorem act_append (u v : List Crossing) (b : Box) :
    act (u ++ v) b = act v (act u b) := by
  induction u generalizing b with
  | nil => rfl
  | cons c u ih => exact ih (step c b)

/-- Both cancellations can be inserted between arbitrary prefix and suffix. -/
theorem cancellation (u v : List Crossing) (b : Box) :
    act (u ++ .pos :: .neg :: v) b = act (u ++ v) b ∧
    act (u ++ .neg :: .pos :: v) b = act (u ++ v) b := by
  simp only [act_append, act, step, positive_negative, negative_positive,
    and_self]

/-- Iterate a single crossing, appending the newest step on the outside. -/
def repeatStep (f : Box → Box) : Nat → Box → Box
  | 0, b => b
  | n+1, b => f (repeatStep f n b)

/-- The canonical action of an integer exponent. -/
def power : Int → Box → Box
  | .ofNat n => repeatStep positive n
  | .negSucc n => repeatStep negative (n+1)

/-- Crossing the zero exponent from either direction is included. -/
theorem power_succ (z : Int) (b : Box) :
    positive (power z b) = power (z+1) b := by
  cases z with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero => exact positive_negative b
    | succ n => exact positive_negative (repeatStep negative (n+1) b)

/-- Lowering a signed exponent is inverse to raising it. -/
theorem power_pred (z : Int) (b : Box) :
    negative (power z b) = power (z-1) b := by
  have h := power_succ (z-1) b
  rw [show z-1+1 = z by omega] at h
  rw [← h, negative_positive]


/-- A word translates any initial exponent by its writhe. -/
theorem act_power (w : List Crossing) (z : Int) (b : Box) :
    act w (power z b) = power (z + writhe w) b := by
  induction w generalizing z with
  | nil => simp [act, writhe]
  | cons c w ih =>
    cases c with
    | pos =>
      rw [act, step, power_succ, ih, writhe,
          show z+1+writhe w = z+(writhe w+1) by omega]
    | neg =>
      rw [act, step, power_pred, ih, writhe,
          show z-1+writhe w = z+(writhe w-1) by omega]

/-- All two-strand bracket operators factor through the exponent sum. -/
theorem normal_form (w : List Crossing) (b : Box) :
    act w b = power (writhe w) b := by
  have h := act_power w 0 b
  rw [Int.zero_add] at h
  exact h

/-- The vertical component retains a monomial translation of the input. -/
theorem through_action (w : List Crossing) (b : Box) (n : Int) :
    (act w b).through n = b.through (n - writhe w) := by
  induction w generalizing b with
  | nil => simp [act, writhe]
  | cons c w ih =>
    cases c with
    | pos =>
      rw [act, ih, writhe]
      simp only [step, positive, shift]
      congr 1
      omega
    | neg =>
      rw [act, ih, writhe]
      simp only [step, negative, shift]
      congr 1
      omega

/-- On the identity the through coefficient detects the exponent exactly. -/
theorem detect_writhe (w : List Crossing) (n : Int) :
    (act w vertical).through n = 1 ↔ n = writhe w := by
  rw [through_action]
  simp only [vertical, monomial]
  split <;> omega

/-- Equality on the vertical input is a complete test for this action. -/
theorem equal_on_vertical_iff (u v : List Crossing) :
    act u vertical = act v vertical ↔ writhe u = writhe v := by
  constructor
  · intro h
    have h₁ := (detect_writhe u (writhe u)).2 rfl
    rw [h] at h₁
    exact (detect_writhe v (writhe u)).1 h₁
  · intro h
    rw [normal_form, normal_form v, h]

/-- The Laurent bracket action is faithful on the integer braid powers. -/
theorem action_iff (u v : List Crossing) :
    act u = act v ↔ writhe u = writhe v := by
  constructor
  · intro h
    exact (equal_on_vertical_iff u v).1 (congrFun h vertical)
  · intro h
    funext b
    rw [normal_form, normal_form v, h]

/-- Finite support expressed by a symmetric interval of integral radius. -/
def Bounded (p : Series) (r : Int) : Prop :=
  ∀ n, n < -r ∨ r < n → p n = 0

/-- A common support interval for the two open coefficients. -/
def Box.BoundedBy (b : Box) (r : Int) : Prop :=
  Bounded b.through r ∧ Bounded b.paired r

/-- One crossing enlarges the support radius by at most three. -/
theorem step_bound (c : Crossing) (b : Box) (r : Int)
    (h : b.BoundedBy r) : (step c b).BoundedBy (r+3) := by
  obtain ⟨hx,hy⟩ := h
  cases c <;> constructor <;> intro n hn
  · exact hx (n-1) (by omega)
  · change b.through (n+1) - b.paired (n+3) = 0
    rw [hx _ (by omega), hy _ (by omega)]
    decide
  · exact hx (n - -1) (by omega)
  · change b.through (n-1) - b.paired (n-3) = 0
    rw [hx _ (by omega), hy _ (by omega)]
    decide

/-- Support bound after reading a whole word on a bounded input. -/
theorem act_bound (w : List Crossing) (b : Box) (r : Int)
    (h : b.BoundedBy r) :
    (act w b).BoundedBy (r + 3*(w.length:Int)) := by
  induction w generalizing b r with
  | nil => simpa [act] using h
  | cons c w ih =>
    rw [act, List.length_cons,
      show r + 3*((w.length+1:Nat):Int) = r+3+3*(w.length:Int)
        by omega]
    exact ih _ _ (step_bound c b r h)

/-- Bracket with value one on a single crossingless circle. -/
def bracket (w : List Crossing) : Series := close (act w vertical)

/-- Every two-strand bracket actually has finite Laurent support. -/
theorem bracket_bound (w : List Crossing) :
    Bounded (bracket w) (3*(w.length:Int)+2) := by
  have base : vertical.BoundedBy 0 := by
    constructor
    · intro n hn
      simp only [vertical, monomial]
      split <;> omega
    · intro n _
      rfl
  obtain ⟨hx,hy⟩ := act_bound w vertical 0 base
  intro n hn
  unfold bracket close loop
  rw [hx _ (by omega), hx _ (by omega), hy _ (by omega)]
  decide


/-- Writhe correction by the inverse writhe power of −A³. -/
def correct (z : Int) (p : Series) : Series := fun n =>
  if z%2 = 0 then p (n+3*z) else -p (n+3*z)

/-- Jones polynomial expressed in A with t = A⁻⁴. -/
def jones (w : List Crossing) : Series := correct (writhe w) (bracket w)

/-- Closure and normalization preserve the integer factorization. -/
theorem jones_of_writhe_eq (u v : List Crossing)
    (h : writhe u = writhe v) : jones u = jones v := by
  unfold jones bracket
  rw [(action_iff u v).2 h, h]

/-- The corrected bracket is still a Laurent polynomial. -/
theorem jones_bound (w : List Crossing) :
    Bounded (jones w) (3*(w.length:Int)+2+3*(writhe w).natAbs) := by
  intro n hn
  have hh := bracket_bound w (n+3*writhe w) (by omega)
  unfold jones correct
  rw [hh]
  split <;> rfl

/-- Reverse every crossing to form the mirror braid. -/
def flip : Crossing → Crossing
  | .pos => .neg
  | .neg => .pos

/-- Inverting the Laurent variable negates the degree index. -/
def reflect (p : Series) : Series := fun n => p (-n)

/-- Reflection of a two-strand smoothing fixes both basis matchings. -/
def mirror (b : Box) : Box := ⟨reflect b.through, reflect b.paired⟩

/-- A mirrored crossing intertwines reflection of its input and output. -/
theorem mirror_step (c : Crossing) (b : Box) :
    step (flip c) (mirror b) = mirror (step c b) := by
  cases c <;>
    simp only [step, flip, mirror, positive, negative, Box.mk.injEq] <;>
    constructor <;> funext n <;> simp only [shift, reflect]
  · rw [show -(n - -1) = -n-1 by omega]
  · rw [show -(n-1) = -n+1 by omega, show -(n-3) = -n+3 by omega]
  · rw [show -(n-1) = -n - -1 by omega]
  · rw [show -(n+1) = -n-1 by omega, show -(n+3) = -n-3 by omega]

/-- Reflection commutes with processing arbitrary words after sign reversal. -/
theorem mirror_act (w : List Crossing) (b : Box) :
    act (w.map flip) (mirror b) = mirror (act w b) := by
  induction w generalizing b with
  | nil => rfl
  | cons c w ih => rw [List.map_cons, act, mirror_step, ih, act]

/-- The vertical initial condition is reflection invariant. -/
theorem mirror_vertical : mirror vertical = vertical := by
  simp only [mirror, vertical, Box.mk.injEq]
  constructor
  · funext n
    simp only [reflect, monomial]
    split <;> split <;> omega
  · rfl

/-- Closure commutes with reflection since the loop is reciprocal. -/
theorem mirror_close (b : Box) :
    close (mirror b) = reflect (close b) := by
  funext n
  simp only [close, mirror, loop, reflect]
  rw [show -(n-2) = -n+2 by omega, show -(n+2) = -n-2 by omega]
  omega

/-- The uncorrected bracket of the mirror has the reciprocal coefficients. -/
theorem mirror_bracket (w : List Crossing) :
    bracket (w.map flip) = reflect (bracket w) := by
  have h := mirror_act w vertical
  rw [mirror_vertical] at h
  unfold bracket
  rw [h, mirror_close]

/-- Mirroring negates the writhe. -/
theorem mirror_writhe (w : List Crossing) :
    writhe (w.map flip) = -writhe w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    cases c <;> simp only [List.map_cons, flip, writhe, ih] <;> omega

/-- The Jones polynomial of the mirror is obtained by inverting A. -/
theorem mirror_jones (w : List Crossing) :
    jones (w.map flip) = reflect (jones w) := by
  unfold jones
  rw [mirror_bracket, mirror_writhe]
  funext n
  simp only [correct, reflect]
  rw [show -(n+3*(-writhe w)) = -n+3*writhe w by omega]
  split <;> split <;> omega


/-- Either one-crossing closure is the writhe-corrected unknot. -/
theorem stabilization (c : Crossing) : jones [c] = monomial 0 := by
  funext n
  cases c <;>
    simp [jones, writhe, correct, bracket, close, loop, act, step,
      positive, negative, shift, vertical, monomial] <;> grind

/-- The positive trefoil is the closure of three positive generators. -/
def trefoil : List Crossing := [.pos, .pos, .pos]

/-- Full coefficient formula for the positive trefoil, t + t³ − t⁴.
The theorem applies in every integral degree, including absent degrees. -/
theorem trefoil_formula (n : Int) :
    jones trefoil n =
      monomial (-4) n + monomial (-12) n - monomial (-16) n := by
  simp [trefoil, jones, writhe, correct, bracket, close, loop,
    act, step, positive, shift, vertical, monomial]
  grind

/-- Degree −4 separates the trefoil word from its mirror after closure. -/
theorem trefoil_mirror_distinct : jones trefoil ≠ jones (trefoil.map flip) := by
  intro h
  have test := congrFun h (-4)
  rw [mirror_jones, reflect, trefoil_formula, trefoil_formula] at test
  revert test
  decide



/-- Writhe is additive under concatenation. -/
theorem writhe_append (u v : List Crossing) :
    writhe (u ++ v) = writhe u + writhe v := by
  induction u with
  | nil => simp [writhe]
  | cons c u ih =>
    cases c <;> simp only [List.cons_append, writhe, ih] <;> omega

/-- After closing a positive crossing, one through term cancels. -/
theorem close_positive (b : Box) (n : Int) :
    close (positive b) n = -b.through (n-3) - b.paired (n+3) := by
  simp only [close, positive, loop, shift]
  rw [show n-2-1 = n-3 by omega, show n+2-1 = n+1 by omega]
  omega

/-- The negative crossing gives the reflected closure rule. -/
theorem close_negative (b : Box) (n : Int) :
    close (negative b) n = -b.through (n+3) - b.paired (n-3) := by
  simp only [close, negative, loop, shift]
  rw [show n-2 - -1 = n-1 by omega, show n+2 - -1 = n+3 by omega]
  omega

/-- The local Jones relation before accounting for the exterior writhe. -/
theorem close_skein (b : Box) (m : Int) :
    close (negative b) (m+1) - close (positive b) (m-1) =
      close b (m+2) - close b (m-2) := by
  rw [close_negative, close_positive]
  simp only [close, loop]
  rw [show m+1+3 = m+2+2 by omega,
      show m+1-3 = m-2 by omega,
      show m-1-3 = m-2-2 by omega,
      show m-1+3 = m+2 by omega,
      show m+2-2 = m-2+2 by omega]
  omega

/-- The exterior writhe correction restores the oriented signs. -/
theorem corrected_skein (b : Box) (w n : Int) :
    correct (w+1) (close (positive b)) (n-4) -
    correct (w-1) (close (negative b)) (n+4) =
    correct w (close b) (n+2) - correct w (close b) (n-2) := by
  have h := close_skein b (n+3*w)
  unfold correct
  rw [show n-4+3*(w+1) = n+3*w-1 by omega,
      show n+4+3*(w-1) = n+3*w+1 by omega,
      show n+2+3*w = n+3*w+2 by omega,
      show n-2+3*w = n+3*w-2 by omega]
  split <;> split <;> split <;> omega

/-- The Jones skein relation for a crossing at *any* position in a two-strand
word. In the variable t = A⁻⁴ the left side is t⁻¹V₊ − tV₋ and the right
side is (A⁻² − A²)V₀. The smoothing simply omits the indicated letter. -/
theorem jones_skein (u v : List Crossing) (n : Int) :
    jones (u ++ .pos :: v) (n-4) - jones (u ++ .neg :: v) (n+4) =
    jones (u ++ v) (n+2) - jones (u ++ v) (n-2) := by
  have hp : writhe (u ++ .pos :: v) = writhe (u ++ v) + 1 := by
    rw [writhe_append, writhe_append, writhe]
    omega
  have hm : writhe (u ++ .neg :: v) = writhe (u ++ v) - 1 := by
    rw [writhe_append, writhe_append, writhe]
    omega
  unfold jones bracket
  rw [normal_form, normal_form (u ++ .neg :: v), normal_form (u ++ v),
      hp, hm, ← power_succ, ← power_pred]
  exact corrected_skein _ _ _

end X12.Formalization
