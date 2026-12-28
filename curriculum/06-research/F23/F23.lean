import Std

set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true

namespace F23

/-!
# Univalent Foundations

Give a child two identical boxes and a pair of labels. Ask her to put the labels back after swapping the boxes. Someone interested only in how many boxes are on the table might never notice the swap. Someone tracking a particular label will care very much.

In a foundation for mathematics, what information should an identification carry? We begin by studying the operation that moves labels. Our laboratory is Lean with its native equality. We will take particular care to state which observations depend on that choice of foundation.

We assume familiarity with functions. A type specifies what may be supplied as an input. A term of that type supplies an input. A family B on A assigns a type B x to each x of A. A section chooses an element of B x for every x. In a dependent function type the variable bound on the left may occur in the type on the right.

# 1. Moving between fibers

The type B x is called the fiber over x. A proof p that x equals y licenses a change of fiber. The rule for defining such a change is equality induction. With x fixed, allow both y and p to vary. Specify the operation for y equal to x and p the reflexive proof. The equality eliminator supplies the operation for general y and p.

For transport the reflexive operation simply returns its input. The letters u and v below specify universe levels, allowing the base and the fibers to have different sizes.
-/

universe u v
variable {A : Type u} {x y z : A}

def move (B : A → Type v) (p : x = y) (b : B x) : B y := by
  cases p
  exact b

/-!
**Theorem 1.1 · Following a section.** For any family B, section s and identification p from x to y, transporting s at x along p yields s at y.

**Proof.** Hold x, B and the whole section fixed. Induct on the identification, so the endpoint becomes x. The transport operation on a reflexive identification returns its argument. Both sides now specify the identical term s at x.
-/

theorem sectionLaw (B : A → Type v) (s : (a : A) → B a)
    (p : x = y) : move B p (s x) = s y := by
  cases p
  rfl

/-!
**Exercise 1.2 · Two tickets.** Let p go from x to y and q from y to z. Show that moving any element first along p and then along q gives the same result as moving along their composite. Which ticket should be eliminated first if the route is read from the left?

**Solution.** Eliminate p while allowing the starting point of q to vary with its endpoint y. The first leg disappears. Eliminate q next. The composite of the two reflexive identifications reduces to reflexivity, and all three occurrences of transport now return their inputs. This proof works without choosing a section through the given element.
-/

theorem itinerary (B : A → Type v) (p : x = y) (q : y = z)
    (b : B x) : move B q (move B p b) = move B (p.trans q) b := by
  cases p
  cases q
  rfl

end F23
