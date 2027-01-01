import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false
noncomputable section

/-!
# Geometric Group Theory

## Shortest words

Let f map an alphabet into a group G. A word is a finite list of letters, evaluated by multiplying their images in order. For a represented element g, its word length is the least natural number among the lengths of words evaluating to g. Representability is essential for the existence of a shortest word.

### Argument

Concatenation evaluates to multiplication. Concatenate shortest words for g and h to obtain a word for gh. Its length is the sum of their lengths, so the minimum for gh is at most that sum. Define d(g,h) as the word length of g⁻¹h. Left multiplication cancels in this expression.

### Worked exercise

Prove d(ag,ah) = d(g,h).

### Solution

The group identity (ag)⁻¹(ah) = g⁻¹a⁻¹ah = g⁻¹h gives equality after applying word length. To obtain a metric on all of G, require a symmetric generating alphabet and prove symmetry as well.

## Scope and next work

The full development remains to be written and formalized. Topics include Quasi-isometries, growth, hyperbolicity, Bass–Serre theory, amenability and property (T).

## Attribution

Adapted in subject and scope from Duc-Tam Nguyen, *Math 3.0, G17: Geometric Group Theory*, version 0.1.93 (2026), [CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/). This study edition contains newly written exposition and selected Lean examples. It is an incomplete pilot and retains the same license.
-/
namespace MathBooks.Graduate.G17
variable {A G : Type*} [Group G]

def value (f : A → G) (w : List A) : G := (w.map f).prod

def lengths (f : A → G) (g : G) : Set ℕ :=
  {n | ∃ w : List A, w.length = n ∧ value f w = g}

def wordLength (f : A → G) (g : G) : ℕ := sInf (lengths f g)

def Represented (f : A → G) (g : G) : Prop := ∃ w : List A, value f w = g

theorem value_append (f : A → G) (u v : List A) :
    value f (u ++ v) = value f u * value f v := by
  simp [value, List.map_append, List.prod_append]

theorem length_le_word (f : A → G) (w : List A) :
    wordLength f (value f w) ≤ w.length := by
  exact Nat.sInf_le ⟨w, rfl, rfl⟩

theorem shortest_word (f : A → G) {g : G} (hg : Represented f g) :
    ∃ w : List A, w.length = wordLength f g ∧ value f w = g := by
  obtain ⟨w, hw⟩ := hg
  have hn : (lengths f g).Nonempty := ⟨w.length, w, rfl, hw⟩
  exact Nat.sInf_mem hn

theorem length_one (f : A → G) : wordLength f 1 = 0 := by
  have h : wordLength f 1 ≤ 0 := Nat.sInf_le ⟨[], rfl, by simp [value]⟩
  exact Nat.eq_zero_of_le_zero h

theorem length_eq_zero (f : A → G) {g : G} (hg : Represented f g)
    (h : wordLength f g = 0) : g = 1 := by
  obtain ⟨w, hw, hv⟩ := shortest_word f hg
  have he : w = [] := List.length_eq_zero_iff.mp (hw.trans h)
  simpa [he, value] using hv.symm

theorem length_mul_le (f : A → G) {g h : G}
    (hg : Represented f g) (hh : Represented f h) :
    wordLength f (g * h) ≤ wordLength f g + wordLength f h := by
  obtain ⟨u, hu, hv⟩ := shortest_word f hg
  obtain ⟨v, hw, hx⟩ := shortest_word f hh
  have hle : wordLength f (g * h) ≤ (u ++ v).length :=
    Nat.sInf_le ⟨u ++ v, rfl, by rw [value_append, hv, hx]⟩
  simpa [List.length_append, hu, hw] using hle

def distance (f : A → G) (g h : G) : ℕ := wordLength f (g⁻¹ * h)

theorem distance_left (f : A → G) (a g h : G) :
    distance f (a*g) (a*h) = distance f g h := by
  simp [distance, mul_inv_rev, mul_assoc]

theorem distance_self (f : A → G) (g : G) : distance f g g = 0 := by
  simp [distance, length_one]

theorem distance_triangle (f : A → G) (g h k : G)
    (hgh : Represented f (g⁻¹*h)) (hhk : Represented f (h⁻¹*k)) :
    distance f g k ≤ distance f g h + distance f h k := by
  have he : (g⁻¹*h) * (h⁻¹*k) = g⁻¹*k := by simp [mul_assoc]
  simpa [distance, he] using (length_mul_le f hgh hhk)

theorem exercise_zero_distance (f : A → G) (g h : G)
    (hr : Represented f (g⁻¹*h)) (hz : distance f g h = 0) : g = h := by
  have he : g⁻¹*h = 1 := length_eq_zero f hr hz
  exact (inv_mul_eq_one.mp he)


/-!
## Reversing words

Suppose each letter has an inverse letter. The inverse word reverses
the order of the letters and replaces each by its inverse. This is
the missing symmetry argument for the word distance.
-/

def inverseWord (inv : A → A) : List A → List A
  | [] => []
  | a :: w => inverseWord inv w ++ [inv a]

theorem inverseWord_length (inv : A → A) (w : List A) :
    (inverseWord inv w).length = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [inverseWord, ih]

theorem value_cons (f : A → G) (a : A) (w : List A) :
    value f (a :: w) = f a * value f w := by
  simp [value]

theorem value_inverseWord (f : A → G) (inv : A → A)
    (hi : ∀ a, f (inv a) = (f a)⁻¹) (w : List A) :
    value f (inverseWord inv w) = (value f w)⁻¹ := by
  induction w with
  | nil => simp [inverseWord, value]
  | cons a w ih =>
    rw [inverseWord, value_append, ih, value_cons f a w, mul_inv_rev]
    simp [value, hi]

theorem represented_inverse (f : A → G) (inv : A → A)
    (hi : ∀ a, f (inv a) = (f a)⁻¹) {g : G}
    (hg : Represented f g) : Represented f g⁻¹ := by
  obtain ⟨w, hw⟩ := hg
  exact ⟨inverseWord inv w, by rw [value_inverseWord f inv hi, hw]⟩

theorem length_inverse_le (f : A → G) (inv : A → A)
    (hi : ∀ a, f (inv a) = (f a)⁻¹) {g : G}
    (hg : Represented f g) : wordLength f g⁻¹ ≤ wordLength f g := by
  obtain ⟨w, hw, hv⟩ := shortest_word f hg
  have h := length_le_word f (inverseWord inv w)
  rw [value_inverseWord f inv hi, hv, inverseWord_length, hw] at h
  exact h

theorem length_inverse (f : A → G) (inv : A → A)
    (hi : ∀ a, f (inv a) = (f a)⁻¹) {g : G}
    (hg : Represented f g) : wordLength f g⁻¹ = wordLength f g := by
  apply le_antisymm (length_inverse_le f inv hi hg)
  simpa using (length_inverse_le f inv hi (represented_inverse f inv hi hg))

theorem distance_symm (f : A → G) (inv : A → A)
    (hi : ∀ a, f (inv a) = (f a)⁻¹) (g h : G)
    (hh : Represented f (g⁻¹*h)) :
    distance f g h = distance f h g := by
  have he : (g⁻¹*h)⁻¹ = h⁻¹*g := by simp
  unfold distance
  rw [← he, length_inverse f inv hi hh]

end MathBooks.Graduate.G17
