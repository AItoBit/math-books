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


/-!
# 2. A string that will not straighten

Reassociation is only one demand on a tensor. To see another, imagine bending a strand labeled A into a cup and then a cap. Give the returning strand a label B. Algebraically the cup creates a pair from the unit, and the cap consumes a pair in reverse order. Straightening asks for two composites to be identities.

With product as tensor, the cup is a function from Unit to A times B and the cap goes from B times A to Unit. In the first composite, create a pair to the left of an input a, then feed the second entry and a to the cap. In the other, start with b on the left and feed it and the first entry to the cap. Dropping the final unit implements the appropriate unitor.
-/

def leftWire (cup : Unit → A × B) (cap : B × A → Unit) (a : A) : A :=
  let p := cup ()
  Prod.fst (p.1, cap (p.2, a))

def rightWire (cup : Unit → A × B) (cap : B × A → Unit) (b : B) : B :=
  let p := cup ()
  Prod.snd (cap (b, p.1), p.2)

def DualPair (A B : Type) : Prop :=
  ∃ (cup : Unit → A × B) (cap : B × A → Unit),
    (∀ a, leftWire cup cap a = a) ∧ (∀ b, rightWire cup cap b = b)

def Singleton (A : Type) : Prop := ∃ a : A, ∀ x, x = a

/-!
**Theorem 2.1 · Rigidity in the product model.** A and B form a dual pair for this tensor exactly when each is a singleton, meaning that it has a chosen element equal to every element.

**Proof.** Evaluate the cup at the unique input. Its first coordinate is the output of the left wire for every a, since the cap contributes only a discarded unit. Straightening identifies this fixed coordinate with every a. The second coordinate plays the same role for every b. Conversely take the two chosen elements as the output of the cup and let the cap return the unique unit. Each wire returns its chosen element, which equals its input by the singleton hypothesis. The existence of a chosen element matters even before asking for uniqueness.
-/

theorem rigidity : DualPair A B ↔ Singleton A ∧ Singleton B := by
  constructor
  · rintro ⟨cup, cap, l, r⟩
    exact ⟨⟨(cup ()).1, fun a => (l a).symm⟩,
      ⟨(cup ()).2, fun b => (r b).symm⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨fun _ => (a,b), fun _ => (), fun x => (ha x).symm,
      fun y => (hb y).symm⟩

/-!
**Exercise 2.2 · Two ways to fail.** Show that neither the empty type nor the type of Booleans can have a right partner in a dual pair. Which half of the singleton condition causes each failure?

**Solution.** A singleton witness for the empty type would provide an element, impossible by emptiness. A Boolean singleton would equate false with its chosen point and true with that point. Transitivity would identify two distinct constructors. Thus the first type lacks existence and the second lacks uniqueness.
-/

theorem noPartners (B : Type) : ¬ DualPair Empty B ∧ ¬ DualPair Bool B := by
  constructor
  · intro h
    obtain ⟨a, _⟩ := (rigidity.mp h).1
    cases a
  · intro h
    obtain ⟨_, all⟩ := (rigidity.mp h).1
    cases (all false).trans (all true).symm

/-!
# 3. Multiplicities and a fusion rule

We change models. Think of two labels I and X for basic pieces of an object. Keep only their multiplicities, recorded as an ordered pair of natural numbers in that order. Adding pairs coordinate by coordinate models taking a direct sum. Declare I to act as the tensor unit and prescribe that two X pieces together produce one I and one X. This is the Fibonacci fusion rule.

For multiplication we count all choices of one piece on each side. Two unit pieces contribute to the first coordinate. A mixed pair contributes to the second. A pair of X pieces contributes once to each coordinate. We take the resulting formula as the definition below. This calculation takes place at the level of multiplicities. It does not construct associativity isomorphisms between objects or verify a pentagon for a category realizing the rule.
-/

abbrev Mult := Nat × Nat
def I : Mult := (1,0)
def X : Mult := (0,1)
def add (p q : Mult) : Mult := (p.1 + q.1, p.2 + q.2)
def fuse (p q : Mult) : Mult :=
  (p.1*q.1 + p.2*q.2, p.1*q.2 + p.2*q.1 + p.2*q.2)

/-!
**Proposition 3.1 · Reading the table.** Multiplying by I on either side fixes every multiplicity pair, and the square of X is the sum of I and X.

**Proof.** For left multiplication the products with zero vanish and the products with one retain the corresponding coordinates. The same reductions apply with the factors interchanged. At X the only nonzero product uses both second coordinates, giving one in each output coordinate.
-/

theorem table (p : Mult) :
    fuse I p = p ∧ fuse p I = p ∧ fuse X X = add I X := by
  cases p
  simp [fuse, I, X, add]

/-!
**Theorem 3.2 · Associativity of multiplicities.** For any three multiplicity pairs the two associations of fusion are equal.

**Proof.** Expand each coordinate by distributivity. Group a term according to the three input coordinates it uses, retaining their left-to-right order. The first output contains the all-unit term, each term with exactly two X choices and the all-X term, once each. The second contains each term with one or two X choices once, and the all-X term twice. These lists are the same for either association. Reordering the summands and reassociating each product gives equality in both coordinates.
-/

theorem associative (p q r : Mult) :
    fuse (fuse p q) r = fuse p (fuse q r) := by
  apply Prod.ext <;>
    simp only [fuse, Nat.mul_add, Nat.add_mul, Nat.mul_assoc] <;> ac_rfl

/-!
To study repeated fusion, start with I and append X on the right once per step. Write power n for the result after n steps.
-/

def power : Nat → Mult
  | 0 => I
  | n+1 => fuse (power n) X

/-!
**Exercise 3.3 · A recurrence from tensor powers.** Define the zeroth tensor power to be I and multiply on the right by X for each new power. Show that the second multiplicities at indices n, n plus one and n plus two satisfy the Fibonacci recurrence. Determine the two initial values as well.

**Solution.** Multiplication by X sends a pair with entries a and b to the pair with entries b and a plus b. At the next multiplication the second entry is therefore b plus the preceding sum. This is the sum of the previous two second entries. At the unit the second entry is zero and after one multiplication it is one.
-/

theorem recurrence :
    (power 0).2 = 0 ∧ (power 1).2 = 1 ∧
    ∀ n, (power (n+2)).2 = (power n).2 + (power (n+1)).2 := by
  refine ⟨rfl, rfl, ?_⟩
  intro n
  simp [power, fuse, X]


/-!
# 4. Recovering a missing factor

Suppose a calculation has retained only the multiplicities after tensoring on the right by X. The original object is no longer available. Can its multiplicities be recovered? If so, does this force X to have a tensor inverse?

We work entirely within the arithmetic model of Chapter 3. Call the right multiplication function R. It acts on pairs of natural numbers, so a reconstruction that uses subtraction must take care that the result remains nonnegative. The orienting question will be which pairs could ever appear as outputs.
-/

def R (p : Mult) : Mult := fuse p X

/-!
**Lemma 4.1 · The coordinate change.** For every pair with entries a and b, R returns the pair with entries b and a plus b.

**Proof.** In the first coordinate multiplication by the zero in X removes the contribution of a, and multiplication by one keeps b. In the second coordinate a and b each occur once, with the remaining product zero. This isolates the step behind the recurrence of Chapter 3.
-/

theorem change (a b : Nat) : R (a,b) = (b,a+b) := by
  simp [R, fuse, X]

/-!
**Theorem 4.2 · The image and its fibers.** A pair with entries u and v has a preimage under R exactly when u is at most v. Whenever a preimage exists it is unique, with entries v minus u and u.

**Proof.** A preimage with entries a and b must satisfy b equal to u and a plus b equal to v. This gives the inequality. Conversely, under that inequality, adding u back to v minus u recovers v, so the proposed pair works. For any other preimage the first output forces the second input to be u. The sum equation then forces the first input to be v minus u. No cancellation of an object in a category has been assumed.
-/

theorem fibers (u v : Nat) :
    ((∃ p, R p = (u,v)) ↔ u ≤ v) ∧
    (∀ p, R p = (u,v) → p = (v-u,u)) := by
  constructor
  · constructor
    · rintro ⟨⟨a,b⟩, h⟩
      rw [change, Prod.mk.injEq] at h
      omega
    · intro h
      exact ⟨(v-u,u), by rw [change, Nat.sub_add_cancel h]⟩
  · rintro ⟨a,b⟩ h
    rw [change, Prod.mk.injEq] at h
    rw [Prod.mk.injEq]
    omega

/-!
**Exercise 4.3 · Cancellation without an inverse.** Prove that equal outputs under R force equal inputs, yet there is no multiplicity pair p whose fusion with X on the right equals I.

**Solution.** Name the coordinates of the common output. The fiber theorem identifies both inputs with the same reconstructed pair, proving cancellation. The unit has coordinates one and zero. A preimage of that pair would force one to be at most zero. Thus a factor can be recoverable on the image even when there is no way to divide the unit by that factor.
-/

theorem cancelOnly :
    (∀ p q, R p = R q → p = q) ∧ ¬ ∃ p, fuse p X = I := by
  constructor
  · intro p q h
    have uniq := (fibers (R q).1 (R q).2).2
    exact (uniq p h).trans (uniq q rfl).symm
  · intro h
    have impossible := (fibers 1 0).1.mp h
    omega

end F25
