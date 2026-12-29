import Std

/-!
# Integral convolution and a panel Hecke relation

A companion to Chapters 15–16 and 19 of A12. A finite set is presented
by a duplicate-free exhaustive list. We prove that integral convolution
does not depend on this presentation. Transport along bijections then
shows that convolution preserves simultaneous symmetries.

For any map from complete to partial flags, the fiber kernel counts
steps staying in one panel. If every fiber has size q + 1, subtracting
the diagonal gives a kernel T satisfying T² = (q − 1)T + qI.
The proof uses no field operations or assumptions on a flag variety.
-/

set_option warningAsError true

namespace A12.Formalization

universe u v w z

variable {X : Type u} {Y : Type v} {Z : Type w} {W : Type z}

/-- Explicit finite presentation, including the empty set. -/
structure Enumeration (X : Type u) where
  points : List X
  unique : points.Nodup
  covers : ∀ x, x ∈ points

/-- Canonical enumeration of the standard finite type. -/
def fin (n : Nat) : Enumeration (Fin n) :=
  ⟨List.finRange n, List.nodup_finRange n, List.mem_finRange⟩

/-- Sum an integer weight over a list, retaining multiplicities. -/
def total (xs : List X) (f : X → Int) : Int := (xs.map f).sum

@[simp] theorem total_nil (f : X → Int) :
    total [] f = 0 := rfl

@[simp] theorem total_cons (x : X) (xs : List X) (f : X → Int) :
    total (x :: xs) f = f x + total xs f := rfl

theorem total_zero (xs : List X) :
    total xs (fun _ => 0) = 0 := by
  induction xs <;> simp_all

theorem total_add (xs : List X) (f g : X → Int) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total_cons, ih]; omega

theorem total_sub (xs : List X) (f g : X → Int) :
    total xs (fun x => f x - g x) = total xs f - total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total_cons, ih]; omega

theorem total_mul (xs : List X) (f : X → Int) (b : Int) :
    total xs (fun x => f x * b) = total xs f * b := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [total_cons, ih, total_cons, Int.add_mul]

theorem mul_total (xs : List X) (b : Int) (f : X → Int) :
    total xs (fun x => b * f x) = b * total xs f := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [total_cons, ih, total_cons, Int.mul_add]

/-- Finite Fubini with arbitrary, possibly repeated, row and column lists. -/
theorem total_exchange (xs : List X) (ys : List Y) (f : X → Y → Int) :
    total xs (fun x => total ys (f x)) =
      total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [total_zero]
  | cons x xs ih => simp only [total_cons, ih, total_add]

theorem total_perm {xs ys : List X} (h : xs.Perm ys) (f : X → Int) :
    total xs f = total ys f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [total_cons, total_cons, ih]
  | swap => simp only [total_cons]; omega
  | trans _ _ ih jk => exact ih.trans jk

/-- Two enumerations of the same type describe identical summation. -/
theorem total_independent (e d : Enumeration X) (f : X → Int) :
    total e.points f = total d.points f := by
  apply total_perm
  apply (List.perm_ext_iff_of_nodup e.unique d.unique).mpr
  exact fun x => ⟨fun _ => d.covers x, fun _ => e.covers x⟩

private theorem map_distinct (s : X → Y) (hs : Function.Injective s)
    (xs : List X) (h : xs.Nodup) : (xs.map s).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih ht⟩
    intro hmem
    obtain ⟨y, hy, k⟩ := List.mem_map.mp hmem
    exact hx ((hs k) ▸ hy)

/-- Change variables along an injective and surjective function. -/
theorem total_transport (e : Enumeration X) (d : Enumeration Y)
    (s : X → Y) (hin : Function.Injective s)
    (hon : Function.Surjective s) (f : Y → Int) :
    total e.points (fun x => f (s x)) = total d.points f := by
  have cover : ∀ y, y ∈ e.points.map s := by
    intro y
    obtain ⟨x, hx⟩ := hon y
    exact List.mem_map.mpr ⟨x, e.covers x, hx⟩
  let a : Enumeration Y :=
    ⟨e.points.map s, map_distinct s hin _ e.unique, cover⟩
  simpa [total, a, List.map_map, Function.comp_def] using
    total_independent a d f

/-- A rectangular integral kernel. -/
abbrev Kernel (X : Type u) (Y : Type v) := X → Y → Int

/-- Compose kernels by summing over the shared boundary. -/
def conv (e : Enumeration Y) (K : Kernel X Y) (L : Kernel Y Z) :
    Kernel X Z := fun x z => total e.points (fun y => K x y * L y z)

theorem conv_independent (e d : Enumeration Y)
    (K : Kernel X Y) (L : Kernel Y Z) : conv e K L = conv d K L := by
  funext x z
  exact total_independent e d (fun y => K x y * L y z)

/-- Associativity for four independently typed boundary spaces. -/
theorem conv_assoc (e : Enumeration Y) (d : Enumeration Z)
    (K : Kernel X Y) (L : Kernel Y Z) (M : Kernel Z W) :
    conv d (conv e K L) M = conv e K (conv d L M) := by
  funext x u
  unfold conv
  simp only [← total_mul, ← mul_total, Int.mul_assoc]
  exact total_exchange d.points e.points
    (fun z y => K x y * (L y z * M z u))

/-- Pull back both indices of a square kernel. -/
def pull (s : X → Y) (K : Kernel Y Y) : Kernel X X :=
  fun i j => K (s i) (s j)

theorem conv_transport (e : Enumeration X) (d : Enumeration Y)
    (s : X → Y) (hin : Function.Injective s)
    (hon : Function.Surjective s) (K L : Kernel Y Y) :
    conv e (pull s K) (pull s L) = pull s (conv d K L) := by
  funext i j
  exact total_transport e d s hin hon
    (fun y => K (s i) y * L y (s j))

/-- Simultaneously invariant kernels are closed under convolution. -/
theorem conv_invariant (e : Enumeration X) (s : X → X)
    (hin : Function.Injective s) (hon : Function.Surjective s)
    (K L : Kernel X X) (hk : pull s K = K) (hl : pull s L = L) :
    pull s (conv e K L) = conv e K L := by
  rw [← conv_transport e e s hin hon, hk, hl]

/-- Diagonal kernel on a type with decidable equality. -/
def diagonal [DecidableEq X] : Kernel X X :=
  fun x y => if x = y then 1 else 0

private theorem point_sum [DecidableEq X] (xs : List X) (h : xs.Nodup)
    (a : X) (f : X → Int) :
    total xs (fun x => diagonal a x * f x) =
      if a ∈ xs then f a else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp h
    rw [total_cons, ih ht]
    by_cases k : a = x
    · subst a
      simp [diagonal, hx]
    · simp [diagonal, k]

/-- Exhaustiveness supplies the matching entry, uniqueness ensures one copy. -/
theorem diagonal_left [DecidableEq X] (e : Enumeration X)
    (K : Kernel X Y) : conv e diagonal K = K := by
  funext x y
  exact (point_sum e.points e.unique x (fun i => K i y)).trans
    (ite_eq_left (e.covers x))

/-- The same unit works on the right of a rectangular kernel. -/
theorem diagonal_right [DecidableEq Y] (e : Enumeration Y)
    (K : Kernel X Y) : conv e K diagonal = K := by
  funext x y
  have flip : (fun i => K x i * diagonal i y) =
      (fun i => diagonal y i * K x i) := by
    funext i
    rw [Int.mul_comm]
    simp [diagonal, eq_comm]
  unfold conv
  rw [flip, point_sum e.points e.unique, ite_eq_left (e.covers y)]

theorem conv_sub_left (e : Enumeration Y)
    (K L : Kernel X Y) (M : Kernel Y Z) :
    conv e (fun x y => K x y - L x y) M =
      fun x z => conv e K M x z - conv e L M x z := by
  funext x z
  simp only [conv, Int.sub_mul, total_sub]

theorem conv_sub_right (e : Enumeration Y)
    (K : Kernel X Y) (L M : Kernel Y Z) :
    conv e K (fun y z => L y z - M y z) =
      fun x z => conv e K L x z - conv e K M x z := by
  funext x z
  simp only [conv, Int.mul_sub, total_sub]

/-! ## Forgetful maps and uniform panels -/

variable [DecidableEq Y]

/-- One exactly when the two flags lie over the same partial flag. -/
def panel (p : X → Y) : Kernel X X := pull p diagonal

/-- Cardinality of the fiber through a given flag. Empty fibers do not enter. -/
def panelSize (e : Enumeration X) (p : X → Y) (x : X) : Int :=
  total e.points (panel p x)

/-- A pair in a common fiber may use any member as an intermediate flag. -/
theorem panel_square (e : Enumeration X) (p : X → Y) (x z : X) :
    conv e (panel p) (panel p) x z = panelSize e p x * panel p x z := by
  unfold conv panelSize
  rw [← total_mul]
  apply congrArg (total e.points)
  funext y
  by_cases h : p x = p y
  · simp [panel, pull, diagonal, h]
  · simp [panel, pull, diagonal, h]

variable [DecidableEq X]

/-- The off-diagonal relation in the panel of a partial flag. -/
def adjacent (p : X → Y) : Kernel X X :=
  fun x y => panel p x y - diagonal x y

theorem adjacent_entry (p : X → Y) (x y : X) :
    adjacent p x y = if p x = p y ∧ x ≠ y then 1 else 0 := by
  by_cases h : x = y
  · subst y
    simp [adjacent, panel, pull, diagonal]
  · simp [adjacent, panel, pull, diagonal, h]

/-- The row-wise Hecke law, even for fibers of different sizes. -/
theorem adjacent_square (e : Enumeration X) (p : X → Y) (x z : X) :
    conv e (adjacent p) (adjacent p) x z =
      (panelSize e p x - 2) * adjacent p x z +
      (panelSize e p x - 1) * diagonal x z := by
  unfold adjacent
  rw [conv_sub_left, conv_sub_right, diagonal_left,
    diagonal_right]
  simp only [panel_square, Int.sub_mul, Int.mul_sub, Int.one_mul]
  omega

/-- The usual panel relation T² = (q − 1)T + qI as equality of kernels.
Only uniformity of the fibers is assumed. -/
theorem hecke_relation (e : Enumeration X) (p : X → Y) (q : Int)
    (size : ∀ x, panelSize e p x = q + 1) :
    conv e (adjacent p) (adjacent p) =
      fun x z => (q - 1) * adjacent p x z + q * diagonal x z := by
  funext x z
  rw [adjacent_square, size, show q + 1 - 2 = q - 1 by omega,
    show q + 1 - 1 = q by omega]

/-- Four flags in each of two panels. The quotient records their parity. -/
def parityPanels (x : Fin 8) : Nat := x.val % 2

theorem parity_size : ∀ x, panelSize (fin 8) parityPanels x = 3 + 1 := by
  decide

/-- A concrete q = 3 model, with sixteen ordered pairs per panel. -/
theorem parity_hecke :
    conv (fin 8) (adjacent parityPanels) (adjacent parityPanels) =
      fun x z => 2 * adjacent parityPanels x z + 3 * diagonal x z :=
  hecke_relation (fin 8) parityPanels 3 parity_size

/-- Equal endpoints, distinct neighbors, and endpoints in different panels. -/
theorem parity_counts :
    let T := adjacent parityPanels
    let S := conv (fin 8) T T
    S 0 0 = 3 ∧ S 0 2 = 2 ∧ S 0 1 = 0 := by
  decide

end A12.Formalization
