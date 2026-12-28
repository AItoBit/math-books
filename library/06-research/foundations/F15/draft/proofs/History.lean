import Std

/-!
# History of Modern Mathematics
Modern reconstructions for the thirty-three readings.
Numbers refer to the reading and laboratory pair in the English edition.
-/

namespace History

-- 01
theorem locus (x y : Int) :
    (x - 2)^2 + y^2 = (x + 2)^2 + y^2 ↔ x = 0 := by
  constructor <;> intro h <;> grind

-- 02
theorem increment (x h : Int) :
    (x+h)^3 - x^3 = h * (3*x^2 + 3*x*h + h^2) := by
  grind

-- 03
def tri : Nat → Nat
  | 0 => 0
  | n+1 => tri n + (n+1)

theorem twiceTri (n : Nat) : 2 * tri n = n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tri, Nat.mul_add, ih]
    grind

-- 04
theorem twoViews {A B C : Type} (p q : A × B × C)
    (front : (p.1, p.2.1) = (q.1, q.2.1))
    (side : (p.2.1, p.2.2) = (q.2.1, q.2.2)) :
    p = q := by
  rcases p with ⟨a,b,c⟩; rcases q with ⟨d,e,f⟩
  simp_all

-- 05
theorem saddle (x y : Int) :
    let f := fun a b : Int => a^2 - b^2
    f (x+1) y + f (x-1) y + f x (y+1) +
      f x (y-1) = 4 * f x y := by
  dsimp
  grind

-- 06
theorem twoStarts (event a b : Nat)
    (ha : a ≤ event) (hb : event < b) :
    a ≤ event ∧ ¬ b ≤ event := by
  omega

-- 07
theorem squaresModFour (n : Nat) :
    n^2 % 4 = 0 ∨ n^2 % 4 = 1 := by
  have h : n^2 = (n%2)^2 + 4*((n/2)^2 + n/2*(n%2)) := by
    have e : n = n%2 + 2*(n/2) := by omega
    conv => lhs; rw [e]
    grind
  rw [h, Nat.add_mul_mod_self_left]
  have h' : n%2 = 0 ∨ n%2 = 1 := by omega
  rcases h' with h0 | h1
  · left; rw [h0]
  · right; rw [h1]

-- 08
theorem noReducedRoot (m n : Nat)
    (reduced : m%2 = 1 ∨ n%2 = 1) :
    m^2 ≠ 2*n^2 := by
  intro he
  have hm := squaresModFour m
  have hn := squaresModFour n
  have odd (k : Nat) (hk : k%2 = 1) : k^2%2 = 1 := by
    rw [Nat.pow_two, Nat.mul_mod, hk]
  rcases reduced with h | h
  · have := odd m h
    omega
  · have := odd n h
    omega

-- 09
theorem complexNorm (a b c d : Int) :
    (a*c-b*d)^2 + (a*d+b*c)^2 =
    (a^2+b^2)*(c^2+d^2) := by
  grind

-- 10
def I (p : Int × Int × Int) :=
  (-p.2.1, p.1, p.2.2)
def J (p : Int × Int × Int) :=
  (p.1, -p.2.2, p.2.1)

theorem turnsDoNotCommute :
    (fun p => I (J p)) ≠ (fun p => J (I p)) := by
  intro h
  have h' := congrFun h (1,0,0)
  revert h'
  decide

-- 11
theorem splitQuadratic (r s x : Int) :
    x^2 - (r+s)*x + r*s = (x-r)*(x-s) := by
  grind

-- 12
theorem inverseUnique {A : Type} (f g h : A → A)
    (left : ∀ x, g (f x) = x)
    (right : ∀ x, f (h x) = x) : g = h := by
  funext x
  calc
    g x = g (f (h x)) := congrArg g (right x).symm
    _ = h x := left (h x)

-- 13
theorem shear (a b c d t : Int) :
    (a+t*c)*d - (b+t*d)*c = a*d - b*c := by
  grind

-- 14
theorem discriminant (a b c t : Int) :
    (2*a*t+b)^2 - 4*a*(a*t^2+b*t+c) =
      b^2 - 4*a*c := by
  grind

-- 15
def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fact n

def gammaStep : Nat → Nat
  | 0 => 0
  | n+1 => fact n

theorem recurrence (n : Nat) :
    gammaStep (n+2) = (n+1)*gammaStep (n+1) := by
  rfl

theorem shifted : gammaStep 3 ≠ fact 3 := by decide

-- 16
theorem discreteUniqueness (u v : Nat → Int)
    (init : u 0 = v 0)
    (law : ∀ n, u (n+1) - u n = v (n+1) - v n) :
    u = v := by
  funext n
  induction n with
  | zero => exact init
  | succ n ih =>
    have := law n
    omega

-- 17
def geo (x : Int) : Nat → Int
  | 0 => 0
  | n+1 => geo x n + x^n

theorem remainder (x : Int) (n : Nat) :
    (1-x)*geo x n = 1-x^n := by
  induction n with
  | zero => simp [geo]
  | succ n ih =>
    rw [geo, Int.mul_add, ih, Int.pow_succ]
    grind

-- 18
theorem evenFactors (f : Int → Int)
    (even : ∀ x, f (-x) = f x) :
    ∃ g : Nat → Int, ∀ x, f x = g x.natAbs := by
  refine ⟨fun k => f k, ?_⟩
  intro x
  cases x with
  | ofNat n => rfl
  | negSucc n => exact even (Int.ofNat (n+1))

-- 19
theorem fitTwo (a b t : Int) :
    2*((a-t)^2+(b-t)^2) =
      (a-b)^2 + (2*t-a-b)^2 := by
  grind

-- 20
theorem lineCircle (t : Int) :
    (1-t^2)^2 + (2*t)^2 = (1+t^2)^2 := by
  grind

-- 21
theorem projectiveScale (a b c d k : Int)
    (h : a*d = b*c) : (k*a)*d = (k*b)*c := by
  rw [Int.mul_assoc, Int.mul_assoc, h]

-- 22
theorem median (a b : Int) :
    (a+b)^2 + (a-b)^2 = 2*(a^2+b^2) := by
  grind

-- 23
theorem parallelLines (b c : Int) :
    (∀ x : Int, x+b ≠ x+c) ↔ b ≠ c := by
  constructor
  · intro h e
    exact h 0 (by rw [e])
  · intro h x he
    exact h (Int.add_left_cancel he)

-- 24
theorem translateProof {A B : Type}
    (f : A → B) (g : B → A) (undo : ∀ a, g (f a) = a)
    (P : A → Prop) (h : ∀ b, P (g b)) : ∀ a, P a := by
  intro a
  have step := h (f a)
  rwa [undo] at step

-- 25
theorem regroup (a b c : Nat) : (a+b)+c = a+(b+c) := by
  induction c with
  | zero => rfl
  | succ c ih => exact congrArg Nat.succ ih

-- 26
theorem taxicab : ∃ p q : Nat × Nat,
    p ≠ q ∧ p.1+p.2 = 1 ∧ q.1+q.2 = 1 ∧
    p.1 ≤ 1 ∧ p.2 ≤ 1 ∧ q.1 ≤ 1 ∧ q.2 ≤ 1 := by
  exact ⟨(1,0), (0,1), by decide⟩

-- 27
theorem finiteEvidence (N : Nat) :
    ∃ f g : Nat → Nat, (∀ n, n ≤ N → f n = g n) ∧
      f (N+1) ≠ g (N+1) := by
  refine ⟨fun _ => 0, fun n => if n ≤ N then 0 else 1, ?_, ?_⟩
  · intro n hn; simp [hn]
  · simp

-- 28
theorem naturality {A B : Type} (f : A → B) (s : A → A)
    (t : B → B) (h : ∀ x, f (s x) = t (f x)) (x : A) :
    f (s (s x)) = t (t (f x)) := by
  rw [h, h]

-- 29
theorem checkCandidate (a b c : Int) :
    (a+b+c)^3 - a^3 - b^3 - c^3 =
      3*(a+b)*(b+c)*(c+a) := by
  grind

-- 30
theorem diagonal {A : Type} (list : A → A → Prop) :
    ¬ (∀ p : A → Prop, ∃ i, list i = p) := by
  intro all
  obtain ⟨i, hi⟩ := all (fun a => ¬ list a a)
  have e : list i i ↔ ¬ list i i := iff_of_eq (congrFun hi i)
  have no : ¬ list i i := fun h => e.mp h h
  exact no (e.mpr no)

-- 31
theorem noWitness :
    ¬ ∃ a b : Int, 6*a + 10*b = 7 := by
  rintro ⟨a, b, h⟩
  omega

-- 32
theorem positiveForm (x y : Int) :
    0 ≤ x^2 + 2*x*y + 2*y^2 := by
  have h : x^2 + 2*x*y + 2*y^2 = (x+y)^2 + y^2 := by grind
  rw [h]
  have sq (a : Int) : a^2 = a*a := by grind
  rw [sq, sq]
  have nn (z : Int) : 0 ≤ z*z := by
    by_cases hz : 0 ≤ z
    · exact Int.mul_nonneg hz hz
    · rw [← Int.neg_mul_neg]
      exact Int.mul_nonneg (by omega) (by omega)
  exact Int.add_nonneg (nn _) (nn _)

-- 33
theorem boundary (a b u v : Int)
    (hu : 2*u = a+v) (hv : 2*v = u+b) :
    3*u = 2*a+b ∧ 3*v = a+2*b := by
  omega

end History
