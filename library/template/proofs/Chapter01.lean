import Std

set_option doc.verso true

namespace BookDraft.Chapter01

/-!
# Recovering an input

## Theorem 1.1

A function with a left inverse is injective. Apply the left inverse to an
equality of outputs. Each side then reduces to the corresponding input.
-/

theorem recover {X Y : Type} (f : X → Y) (g : Y → X)
    (left : ∀ x, g (f x) = x) : Function.Injective f := by
  intro x y h
  calc
    x = g (f x) := (left x).symm
    _ = g (f y) := congrArg g h
    _ = y := left y

/-!
## Exercise 1.1

Pair each input with a fixed value. Projection onto the first coordinate
recovers the input, so the pairing is injective.
-/

theorem pair_fixed {X Y : Type} (b : Y) :
    Function.Injective (fun x : X => (x, b)) :=
  recover _ Prod.fst (fun _ => rfl)

end BookDraft.Chapter01
