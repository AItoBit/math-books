/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Mathlib.Algebra.Exact.Basic
import Math3.Core

section


namespace Math3.Exercises.A10

 

@[book "exr:dbcx-lean"]
def DbcxLean : Prop :=
  ∀ (A B : Type) [AddCommGroup A] [AddCommGroup B] (d : A →+ A) (e : B →+ B) (f : A →+ B),
    Function.Exact d d → Function.Exact e e → (∀ a, f (d a) = e (f a)) →
      Function.Exact (fun x : A × B => (-d x.1, f x.1 + e x.2))
        (fun x : A × B => (-d x.1, f x.1 + e x.2))

 


end Math3.Exercises.A10

end

section
namespace Math3.Solutions.A10

open Math3.Exercises.A10

 

@[book "exr:dbcx-lean"]
theorem dbcxLean : DbcxLean := by
  delta DbcxLean
  intro A B _ _ d e f hd he hf
  rintro ⟨a, b⟩
  constructor
  · intro h
    have h1 : d a = 0 := by simpa using congrArg Prod.fst h
    have h2 : f a + e b = 0 := congrArg Prod.snd h
    obtain ⟨u, rfl⟩ := (hd a).1 h1
    obtain ⟨v, hv⟩ := (he (b + f u)).1 (by
      rw [map_add, ← hf, add_comm]; exact h2)
    exact ⟨(-u, v), by simp [hv]⟩
  · rintro ⟨⟨u, v⟩, h⟩
    have ha : a = -d u := (congrArg Prod.fst h).symm
    have hb : b = f u + e v := (congrArg Prod.snd h).symm
    have h1 : d (d u) = 0 := (hd _).2 ⟨u, rfl⟩
    have h2 : e (e v) = 0 := (he _).2 ⟨v, rfl⟩
    simp [ha, hb, h1, h2, hf]

end Math3.Solutions.A10

end
