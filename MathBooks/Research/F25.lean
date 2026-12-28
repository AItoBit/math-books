import Std

set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true

namespace F25

/-!
# Tensor Categories

When a calculation uses four factors, mathematicians often erase the parentheses. What makes this safe? If reassociation changes the type of an expression, we should at least compare two different sequences of changes that lead to the same destination.

We begin with a model in which every component can be inspected. The objects are types, the arrows are functions, the identity returns its input and composition applies one function after another. We use the product as a tensor operation. This is a laboratory for monoidal structure. Questions about linearity and duals require separate attention before passing to tensor categories.

The only prerequisites are functions and ordered pairs. In Lean the first and second entries of a pair p are written p.1 and p.2. Function equality can be proved by giving equal outputs at each input. This principle is called function extensionality.

# 1. Reading the pentagon

For types A and B their product consists of pairs with one entry of each type, in that order. For arrows f and g the product arrow acts separately on the two entries. Reassociation sends a left-nested triple to a right-nested triple without permuting its entries. We write α for that arrow in prose and assoc in code.
-/

variable {A B C D : Type}

def pairMap (f : A → B) (g : C → D) (p : A × C) : B × D :=
  (f p.1, g p.2)

def assoc (p : (A × B) × C) : A × (B × C) :=
  (p.1.1, p.1.2, p.2)

/-!
**Theorem 1.1 · The pentagon.** From the fully left-nested product of A, B, C and D to the fully right-nested one, two outer reassociations equal the route that reassociates the first three entries, then the outside, then the last three.

**Proof.** Write the input as three pairs nested to the left. The short route first groups c with d, then separates a from b. The long route first groups b with c, next separates a from the remaining triple and finally groups c with d inside that triple. Each output has a at the root, b at the next level and the pair of c and d at the bottom. Equality at every input gives equality of arrows. The name counts the two edges on the short route together with the three on the long one.
-/

theorem pentagon :
    (fun p : ((A × B) × C) × D => assoc (assoc p)) =
    (fun p => pairMap id assoc (assoc (pairMap assoc id p))) := by
  funext p
  rfl

/-!
**Exercise 1.2 · The triangle.** Use the one-element type Unit as the unit object. The left unitor drops the first entry of a pair beginning with Unit. The right unitor drops the last entry of a pair ending in Unit. For a triple with Unit in the middle and parentheses on the left, compare applying the right unitor inside with reassociating and then applying the left unitor inside.

**Solution.** The first map retains the first entry of the inner pair and carries the outer last entry along unchanged. The second carries the first entry along and retains the second entry of the new inner pair. In both cases the result is precisely the two outside entries in order.
-/

theorem triangle :
    (fun p : (A × Unit) × B => pairMap Prod.fst id p) =
    (fun p => pairMap id Prod.snd (assoc p)) := by
  funext p
  rfl

end F25
