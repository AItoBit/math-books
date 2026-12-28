import Mathlib.Logic.Function.Basic

/-!
# Cantor and the missing row

A row assigns one of two letters to each column. We write false for m
and true for w. The first index selects a row, the second a column.
The sequence case uses zero-based positions. The omitted row is a new
function and has no reserved position on the list.
-/

namespace Historical.Cantor

universe u
variable {I : Type u}

def missing (rows : I → I → Bool) (i : I) : Bool :=
  !(rows i i)

theorem differentAt (rows : I → I → Bool) (i : I) :
    missing rows i ≠ rows i i := by
  unfold missing
  cases rows i i <;> decide

theorem omitted (rows : I → I → Bool) (i : I) :
    missing rows ≠ rows i := by
  intro equal
  exact differentAt rows i (congrFun equal i)

theorem sequence (rows : Nat → Nat → Bool) :
    ∃ b : Nat → Bool, ∀ n, b ≠ rows n := by
  refine ⟨@missing Nat rows, ?_⟩
  intro n
  exact @omitted Nat rows n

/-!
## From sequences to arbitrary index sets

If the listing were onto, some row would equal the missing function.
Evaluating at its own index gives a contradiction. Conversely each
index determines the indicator function of its singleton.
-/

theorem notSurjective (rows : I → I → Bool) :
    ¬ Function.Surjective rows := by
  intro onto
  obtain ⟨i, hi⟩ := onto (missing rows)
  exact omitted rows i hi.symm

noncomputable def point (i j : I) : Bool := by
  classical
  exact if i = j then true else false

theorem pointInjective : Function.Injective (point (I := I)) := by
  classical
  intro i j h
  by_contra hij
  have e := congrFun h j
  simp [point, hij] at e

theorem noEncoding (encode : (I → Bool) → I) :
    ¬ Function.Injective encode := by
  classical
  intro inj
  let decode : I → I → Bool := fun i =>
    if h : ∃ f, encode f = i then Classical.choose h else fun _ => false
  apply notSurjective decode
  intro f
  refine ⟨encode f, ?_⟩
  have h : ∃ g, encode g = encode f := ⟨f, rfl⟩
  dsimp only [decode]
  rw [dite_eq_left h]
  exact inj (Classical.choose_spec h)

theorem strictGrowth (J : Type u) :
    (∃ f : J → (J → Bool), Function.Injective f) ∧
    ¬ ∃ g : (J → Bool) → J, Function.Injective g := by
  refine ⟨⟨point, pointInjective⟩, ?_⟩
  rintro ⟨g, hg⟩
  exact noEncoding g hg

/-!
## Why two letters matter

An exercise in testing the hypothesis. With only one letter and a
nonempty index type even a constant family lists every row.
-/

theorem oneLetter (i : I) :
    Function.Surjective (fun _ : I => fun _ : I => ()) := by
  intro f
  refine ⟨i, ?_⟩
  funext j
  exact Subsingleton.elim _ _

end Historical.Cantor
